# Copyright 2026 Arkhip A. Dmitriev
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""ArchytasZX stages of one run (docs/manual, benchmark chapter), in the calling process.

decide runs the equation script line by line in one fresh session, as ``archytaszx FILE``
runs it (concrete axioms on); certificate runs ``certificate kernel``; lean_export runs
``certificate lean FILE``; lean_check runs the Lean runner on FILE. Each stage is timed and
held to its own CPU limit by a profiling timer.
"""

from __future__ import annotations

import re
import resource
import signal
import time
import traceback
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

STAGES = ("decide", "certificate", "lean_export", "lean_check")


class StageTimeout(Exception):
    """A stage used up its CPU limit; ``bench_fields`` holds the stage fields known then."""

    def __init__(self, fields: dict[str, Any] | None = None) -> None:
        super().__init__()
        if fields is not None:
            self.bench_fields = fields


_OWN = ("status", "detail", "cpu", "wall", "peak_mb")


def _carried(exc: BaseException) -> dict[str, Any]:
    """The ``bench_fields`` attached to ``exc`` but the keys of _OWN."""
    fields = getattr(exc, "bench_fields", None)
    if not isinstance(fields, dict):
        return {}
    return {k: v for k, v in fields.items() if k not in _OWN}


_expired = [False]
_at_timeout: list[list[dict[str, Any]] | None] = [None]


def _alarm(signum: int, frame: Any) -> None:
    """Raises StageTimeout, re-armed every 0.5 s CPU; the first one keeps the span snapshot."""
    if not _expired[0]:
        from archytaszx import trace

        _at_timeout[0] = trace.snapshot() if trace.ON else None
    _expired[0] = True
    signal.setitimer(signal.ITIMER_PROF, 0.5)
    raise StageTimeout()


def peak_mb() -> float:
    """The process's peak resident memory in MiB."""
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024


_ALLOC = re.compile(r"RuntimeError: [^\n]*?error: (?:MemoryError\b|Unable to allocate )")
"""An engine error wrapping a MemoryError or a numpy allocation failure."""


def _alloc_failed(detail: str) -> bool:
    """Whether an engine error ``detail`` is a wrapped MemoryError or numpy allocation failure."""
    return bool(_ALLOC.match(detail))


def timed(fn: Callable[[], dict[str, Any]], limit: float | None) -> dict[str, Any]:
    """``fn()`` under a CPU limit of ``limit`` seconds: its fields plus ``status`` (ok,
    timeout, oom, error), ``cpu``, ``wall`` and ``peak_mb``; on a timeout also
    ``spans_at_timeout`` (trace.snapshot when the limit was reached) and ``open_span``; the
    ``bench_fields`` a raised exception carries (StageTimeout, lean.carry) come first."""
    from archytaszx import trace

    old = signal.signal(signal.SIGPROF, _alarm)
    _expired[0] = False
    _at_timeout[0] = None
    if limit:
        signal.setitimer(signal.ITIMER_PROF, limit)
    trace.reset()
    c0, w0 = time.process_time(), time.perf_counter()
    out: dict[str, Any]
    kept: dict[str, Any] = {}
    try:
        out = {"status": "ok", **fn()}
    except StageTimeout as exc:
        kept = _carried(exc)
        out = {**kept, "status": "timeout"}
    except MemoryError as exc:
        kept = _carried(exc)
        out = {**kept, "status": "oom", "detail": "MemoryError"}
    except Exception as exc:  # noqa: BLE001
        kept = _carried(exc)
        detail = traceback.format_exception_only(exc)[-1].strip()[:500]
        out = {**kept, "status": "oom" if _alloc_failed(detail) else "error", "detail": detail}
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
        signal.signal(signal.SIGPROF, old)
    if _expired[0]:
        out = {**kept, "status": "timeout", "detail": out.get("detail", "")}
    out["cpu"] = time.process_time() - c0
    out["wall"] = time.perf_counter() - w0
    out["peak_mb"] = round(peak_mb(), 1)
    if trace.ON:
        out["spans"] = trace.tree()
        snap = _at_timeout[0]
        if out["status"] == "timeout" and snap is not None:
            out["spans_at_timeout"] = snap
            out["open_span"] = "/".join(trace.open_path(snap)) or None
    return out


def logical_lines(script: str) -> list[str]:
    """The script's command lines, as the shell joins them."""
    from archytaszx.repl.shell import _logical_lines

    return [ln for ln in _logical_lines(script.splitlines()) if ln.split("#", 1)[0].strip()]


@dataclass
class Run:
    """One fresh session and every executed line with its outcome."""

    session: Any
    outcomes: list[Any] = field(default_factory=list)


def new_run(base: str = "") -> Run:
    """A fresh session with concrete axioms on, as the shell starts."""
    from archytaszx.repl.commands import Session
    from archytaszx.rewrite import match_template

    match_template.CONCRETE_AXIOMS = True
    return Run(Session(base=base))


def execute(run_: Run, text: str) -> Any:
    """One command line in the run's session, with the parser bounds lifted."""
    from archytaszx.repl.commands import run
    from archytaszx.repl.parser import lifted_bounds

    with lifted_bounds():
        out = run(run_.session, text)
    run_.outcomes.append(out)
    return out


def text_of(outcome: Any) -> str:
    """The outcome's text blocks."""
    from archytaszx.repl.commands import Text

    return "\n".join(b.text for b in outcome.blocks if isinstance(b, Text))


def diagrams(script: str) -> tuple[Any, Any]:
    """The loaded circuit diagram and ``@rhs`` of an equation script (lines before decide)."""
    run_ = new_run()
    for line in logical_lines(script):
        if line.startswith(("decide", "prove")):
            break
        out = execute(run_, line)
        if not out.ok:
            raise RuntimeError(f"{line.splitlines()[0]}: {text_of(out)[:300]}")
    return run_.session.current, run_.session.names["rhs"]


def verdict_fields(outcome: Any) -> dict[str, Any]:
    """``verdict`` (equal, unequal, equal_uncertified, unequal_uncertified, unknown),
    ``certified``, ``method``, ``inner_method``, ``reason`` (outcomes.clip_reason), ``rungs``
    (outcomes.stop_codes of the Decision's stops, else outcomes.rung_codes of the whole
    reason), ``derivation_steps``, ``samples`` and ``assumptions`` of a decide outcome."""
    from archytaszx.repl.commands import _Pair
    from archytaszx.semantics.decide import Decision
    from benchmarks.outcomes import clip_reason, rung_codes, stop_codes

    detail = outcome.detail
    if not isinstance(detail, _Pair) or not isinstance(detail.payload, Decision):
        raise RuntimeError(text_of(outcome)[:300] or "no decision")  # noqa: TRY004
    dec = detail.payload
    steps = sum(len(c.steps) for c in dec.certificates) if dec.certificates else None
    if steps is None and dec.induction is not None:
        steps = getattr(dec.induction, "length", None)
    return {
        "verdict": dec.verdict.value,
        "certified": dec.decided,
        "method": dec.method.value,
        "inner_method": dec.inner_method.value if dec.inner_method is not None else None,
        "reason": clip_reason(str(dec.reason)),
        "rungs": stop_codes(dec.stops)
        if getattr(dec, "stops", ())
        else rung_codes(str(dec.reason)),
        "derivation_steps": steps,
        "samples": dec.samples_checked,
        "assumptions": len(dec.assumptions),
        "family_holds": dec.family_holds,
    }


def decide_stage(run_: Run, script: str) -> dict[str, Any]:
    """Every line of ``script`` in the run's session; a failing load line is an error."""
    fields: dict[str, Any] = {}
    for line in logical_lines(script):
        out = execute(run_, line)
        if out.command == "decide":
            fields = verdict_fields(out)
        elif not out.ok:
            raise RuntimeError(f"{line.splitlines()[0]}: {text_of(out)[:300]}")
    if not fields:
        raise RuntimeError("the script has no decide line")
    return fields


def certificate_stage(run_: Run) -> dict[str, Any]:
    """``certificate kernel``: ``kernel`` (theorem, symbolic, refutation, rejected), the number
    of inferences, the inference kinds and the certificate's pickled bytes."""
    from archytaszx.semantics import kernel

    out = execute(run_, "certificate kernel")
    detail = out.detail
    fields: dict[str, Any] = {"inferences": None, "inference_kinds": None, "rules": None}
    if not out.ok:
        fields["kernel"] = "rejected"
        fields["detail"] = text_of(out)[-300:]
    elif isinstance(detail, kernel.Theorem):
        fields["kernel"] = "theorem"
        fields["inferences"] = detail.size()
        fields["inference_kinds"] = _kinds(detail)
        fields["rules"] = len(detail.axioms())
    elif isinstance(detail, kernel.Symbolic):
        fields["kernel"] = "symbolic"
    elif isinstance(detail, kernel.Refutation):
        fields["kernel"] = "refutation"
    else:
        fields["kernel"] = type(detail).__name__
    return fields


def certificate_bytes(run_: Run) -> int | None:
    """The bytes of the stored certificate as ``certificate show`` prints it."""
    out = execute(run_, "certificate show")
    return len(text_of(out).encode()) if out.ok else None


def _kinds(t: Any) -> dict[str, int]:
    out: dict[str, int] = {}
    stack = [t]
    while stack:
        x = stack.pop()
        k = x.inference.kind
        out[k] = out.get(k, 0) + 1
        stack.extend(x.inference.premises)
    return out


def lean_export_stage(run_: Run, path: Path) -> dict[str, Any]:
    """``certificate lean notexts PATH``, the export without ``main_text``, as in the recorded
    times: the file's bytes and lines, the shell's semantics line and
    ``lean_encoding_only`` (the final theorem not over the diagrams) and ``lean_point`` (the
    point a pinned refutation names, else None)."""
    from archytaszx.semantics.kernel import ENCODING_ONLY_LINE
    from archytaszx.semantics.lean_refute import pinned_point

    out = execute(run_, f"certificate lean notexts {path}")
    if not out.ok:
        raise RuntimeError(text_of(out)[-300:])
    lines = [t for t in text_of(out).splitlines() if t.startswith("lean: ")]
    semantics = next((t for t in lines if not t.startswith("lean: wrote")), "")
    if not path.exists():
        raise RuntimeError("no Lean file written")
    head, lines_ = b"", 1
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 22):
            head = head or chunk[:4096]
            lines_ += chunk.count(b"\n")
    return {
        "lean_semantics": semantics.removeprefix("lean: ")[:200],
        "lean_bytes": path.stat().st_size,
        "lean_lines": lines_,
        "lean_encoding_only": ENCODING_ONLY_LINE in lines,
        "lean_point": pinned_point(head.decode("utf-8", "replace")),
    }


def lean_check_stage(path: Path, limit: float | None, memory_fraction: float) -> dict[str, Any]:
    """The Lean runner on ``path``; a file Lean does not accept is an error, a Lean timeout a
    StageTimeout carrying the runner's fields."""
    from benchmarks import lean

    res = lean.check(path, timeout=limit, memory_fraction=memory_fraction)
    if res["lean_status"] == "timeout":
        raise StageTimeout(res)
    if res["lean_status"] != "accepted":
        res["status"] = "oom" if res["lean_status"] == "oom" else "error"
        res["detail"] = res.get("lean_detail")
    return res


def _lean_child(conn: Any, path: str, limit: float | None, memory_fraction: float) -> None:
    """Sends :func:`timed` of :func:`lean_check_stage` through ``conn``."""
    try:
        conn.send(timed(lambda: lean_check_stage(Path(path), limit, memory_fraction), None))
    finally:
        conn.close()


def lean_check_fresh(path: Path, limit: float | None, memory_fraction: float) -> dict[str, Any]:
    """:func:`timed` of :func:`lean_check_stage` in a spawned process (the caller's limits, a fresh
    address space); an error record when it ends without a result."""
    import multiprocessing as mp

    ctx = mp.get_context("spawn")
    recv, send = ctx.Pipe(duplex=False)
    proc = ctx.Process(target=_lean_child, args=(send, str(path), limit, memory_fraction))
    proc.start()
    send.close()
    try:
        out = recv.recv()
    except EOFError:
        out = None
    proc.join()
    if out is None:
        return {"status": "error", "detail": f"lean_check process exit {proc.exitcode}"}
    return dict(out)


def not_run(reason: str) -> dict[str, Any]:
    """The record of a stage that could not run."""
    return {"status": "not_run", "detail": reason}
