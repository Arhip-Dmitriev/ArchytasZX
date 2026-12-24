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

"""Run outcomes, stages and cause codes (docs/manual, benchmark chapter), and the classifier that
gives every run record its ``outcome``, ``stage``, ``cause`` and ``cause_message``.

:func:`classify` reads only a record's fields, so it applies to new records (the runner) and to
logged ones (benchmarks/reclassify.py) alike.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from typing import Any

OUTCOMES = (
    "ok",
    "uncertified",
    "wrong",
    "wrong (uncertified)",
    "unknown",
    "unsupported",
    "timeout",
    "oom",
    "error",
    "harness_error",
    "invalid_point",
)
STAGES = ("generate", "decide", "certificate", "lean_export", "lean_check", "prepare", "rival")
NOT_SCORED = ("harness_error", "invalid_point")
VERDICT_OUTCOMES = ("ok", "uncertified", "wrong", "wrong (uncertified)", "unknown")
WRONG_OUTCOMES = ("wrong", "wrong (uncertified)")
EXACT_TOOLS = ("archytaszx", "pyzx", "quizx", "cirq", "qiskit")
UP_TO_SCALAR_TOOLS = ("qcec", "dizx", "feynman", "autoq_para", "quantomatic")
SCALAR_KINDS = ("scalar_small_one", "global_phase", "box_boundary")
FLOAT_SIMS = ("qiskit", "cirq")
BREAK_FLOOR = 1e-6
ENGINE_STAGES = ("generate", "decide", "certificate", "lean_export", "lean_check")
ALLOC_FAILURES = (
    "out of memory",
    "Heap exhausted",
    "memory allocation of",
    "std::bad_alloc",
    "MemoryError",
    "OutOfMemoryError",
    "failed to map segment from shared object",
    "cannot allocate memory",
    "Cannot allocate memory",
    "Memory allocation still failed",
    "Unable to allocate",
)


def allocation_failure(text: str) -> bool:
    """Whether a tool's or worker's output reports a failed memory allocation (ALLOC_FAILURES)."""
    return any(p in text for p in ALLOC_FAILURES)


UNSUPPORTED: dict[str, str] = {
    "register_count_mismatch": "gate across registers of different counts",
    "phase_table_on_register": "a phase table on a register",
    "phase_table_dims": "a phase table needs literal concrete dimensions",
    "phase_table_bound": "above the engine loader's bound of",
    "phase_table_irrational": "a phase table entry is not a rational number of turns",
    "controlled_mixed_dims": "a controlled gate between wires of different dimensions",
    "multi_controlled_dims": "a multi-controlled gate needs literal concrete dimensions",
    "oracle_dims": "an oracle needs literal concrete dimensions",
    "dense_gate_no_zxw": "a dense reference gate has no ZXW translation",
    "permutation_on_register": "a permutation on a register",
    "permutation_dims": "a permutation needs literal concrete dimensions",
    "no_general_form": "the circuit has no general form in n",
    "needs_concrete_d": "the equation needs a concrete dimension",
    "symbolic_point": "no symbolic n or d",
    "qubits_only": "qubits only",
    "odd_prime_only": "odd prime d only",
    "fixed_dimension": "fixed dimension",
    "channel": "measurement or discard (a channel, not a pure map)",
    "wire_dim_not_d": "a wire of dimension other than d",
    "mixed_wire_dims": "wires of mixed dimensions",
    "gate_unsupported": "gate ",
    "scalar_modulus": "a circuit scalar of modulus other than 1",
    "circuit_scalar": "a circuit scalar",
    "spec_mixed": "a mixed specification",
    "spec_axes": "the specification has more than",
    "spec_too_large": "the specification tensor is too large",
    "spec_generator": "generator ",
    "spec_weighted": "a weighted spider",
    "spec_no_wires": "the specification has no wires",
    "spec_zero_state": "the specification is the zero state",
    "spec_isometry": "the specification is an isometry, not a unitary",
    "spec_not_unitary": "the specification is not unitary",
    "no_reference": "no gate-level reference circuit for this equation",
    "gate_set": "not expressible in the gate set",
    "tensor_axes": " tensor axes: above numpy's",
    "einsum_subscripts": "-qudit gate: above numpy.einsum's",
    "too_large_to_simulate": ": too large to simulate",
    "post_selected": "post-selected wires",
    "phase_not_pi4": "a phase that is not a multiple of pi/4",
    "not_clifford_t": " outside Clifford+T",
    "not_dizx_clifford": " is not a DiZX Clifford gate",
    "width_mismatch": "circuit and reference differ in width",
    "autoq_amplitude": "an amplitude outside sqrt2 powers and eighth turns",
    "states_only": "only states (every wire initialised, none post-selected)",
    "zero_state": "the zero state",
    "no_public_release": "symbolic n needs AutoQ-Para, which has no public release",
    "quantomatic_bang_boxes": "symbolic n through Quantomatic's own !-boxes is not built",
    "mixed_diagram": "a mixed diagram",
    "hadamard_arity": "a hadamard vertex of arity other than 2",
    "published_once": "published proofs are checked once, at their stated size",
    "stated_outside": "the published proof's stated size lies outside the domain",
    "proof_file_missing": " proof file ",
    "not_installed": "not installed",
    "qubit_cap": "Requested too many qubits from package",
    "input_size": "the input format is intractable at this size",
}

CAUSES: dict[str, str] = {
    "verdict": "verdict.<verdict>: the run's verdict (ok, uncertified, wrong)",
    "pair_equal_at_point": "the F pair is equal at this point (benchmarks.differs)",
    "break_below_float_tolerance": "a float simulator (qiskit, cirq) measured the F break below "
    "BREAK_FLOOR, 100 x its tolerance",
    "false_record_mismatch": "the F record's edit is not a variant of the equation's current form"
    " (benchmarks.breaks.mismatch)",
    "rival.no_verdict": "the rival returned no verdict",
    "kill.stage_timer": "the runner's wall timer killed the worker",
    "kill.sigkill": "the worker died of SIGKILL or exit 137",
    "kill.cgroup_oom_kill": "the scope's memory.events oom_kill rose",
    "kill.exit": "the worker died with another exit code",
    "limit.stage_cpu": "a stage used up its CPU limit",
    "limit.generate_cpu": "ArchytasZX script generation (the harness's translator) used up its CPU "
    "limit (timeout)",
    "limit.prepare_cpu": "a rival's preparation used up its CPU limit (timeout)",
    "limit.rival_cpu": "the rival used up its CPU limit",
    "limit.rival_wall": "the rival used up its wall limit",
    "memory.error": "MemoryError or a failed allocation in the worker",
    "memory.rival": "the rival was killed for memory or raised MemoryError",
    "memory.lean": "Lean was killed for memory",
    "rival.exception": "an exception raised in the rival's library",
    "rival.exit": "the rival's binary or driver exited nonzero",
    "engine.load_refused": "a load line of the script failed in the engine",
    "limit.load_size": "the engine's parser refused a load line by a size bound (a power or "
    "product too large, a leg count above the bound)",
    "engine.exception": "an exception in an ArchytasZX stage",
    "lean.rejected": "Lean did not accept the exported file",
    "lean.crash": "Lean died of SIGABRT before a verdict on the exported file",
    "lean.off_point": "the Lean refutation is not at the claimed point or in the claimed domain",
    "harness.prepare": "an exception in the worker while preparing a rival's input",
    "harness.spec_bound": "the engine's loader refused a rival's specification script",
    "harness.driver": "an exception raised in the harness's own driver code",
    "harness.generate": "an exception while generating the ArchytasZX script",
    "unsupported.<code>": "a code of UNSUPPORTED",
    "unsupported.input_size": "a MemoryError or memory kill while generating the ArchytasZX "
    "script outside the engine's input spans",
    "unknown.<rung code>": "the last rung tried and its stop code (RUNGS)",
}

RUNGS: tuple[tuple[str, str], ...] = (
    ("normal_form.differ", r"normal forms differ"),
    ("normal_form.agree", r"normal forms agree"),
    ("oracle.refused", r"\d+ sample\(s\) refused"),
    ("oracle.no_mismatch", r"no oracle mismatch in \d+ sample"),
    ("oracle.none_evaluated", r"no oracle sample evaluated"),
    ("oracle.mismatch", r"oracle mismatch at"),
    ("saturation.iteration_limit", r"saturation: .*stopped by iteration_limit"),
    ("saturation.enode_limit", r"saturation: .*stopped by enode_limit"),
    ("saturation.saturated", r"saturation: .*stopped by saturated"),
    (
        "symbolic.declined.box_meets_wire",
        (
            r"symbolic: symbolic contraction declined: SymbolicContractionUnsupportedError: "
            r"bang box \d+ has symbolic multiplicity \w+ and meets the rest"
        ),
    ),
    ("symbolic.declined.scalar_budget", r"symbolic: symbolic contraction declined: ScalarBudget"),
    ("symbolic.declined.other", r"symbolic: symbolic contraction declined"),
    ("symbolic.indeterminate.replicated_factors", r"symbolic: indeterminate: the replicated fact"),
    ("symbolic.indeterminate", r"symbolic: indeterminate"),
    ("symbolic.entries_differ", r"symbolic: entries differ"),
    ("symbolic.differ", r"symbolic contractions differ"),
    ("induction.base_not_proved", r"induction: base case \S+ not proved"),
    ("induction.step_not_discharged", r"induction: step case over \w+ not proved: no discharge"),
    ("induction_reversed.base_not_proved", r"reversed: base case"),
    ("induction_reversed.step_not_discharged", r"reversed: step c"),
    (
        "refutation.recheck_failed",
        (
            r"uncertified: (?:no Lean refutation \((?:residue|numeric) recheck failed"
            r"|interface recheck failed)"
        ),
    ),
    ("refutation.no_lean", r"(?:not reported unequal|uncertified): no Lean refutation"),
)
_RUNG_RE = [(code, re.compile(pat)) for code, pat in RUNGS]
_RUNG_HEAD = re.compile(r"(?:doubled, \w+: )?([a-z_]+):")
_DOUBLED = re.compile(r"doubled, \w+: ")
_AFTER_INDUCTION = ("induction", "induction_reversed", "refutation", "reversed")
_FRAME = re.compile(r'(?:File ")?([^"\n]*)", line \d+, in ([^\n]+)\n\s*([^\n]*)')
_PANIC = re.compile(
    r"pyo3_runtime\.PanicException|^thread '[^\n]*' (?:\(\d+\) )?panicked at", re.MULTILINE
)
DRIVER_OWN = ("number", "_build", "_identity", "add", "scalar_parts", "norm_identity")
RIVAL_PACKAGES: dict[str, tuple[str, ...]] = {
    "pyzx": ("pyzx",),
    "quizx": ("quizx",),
    "qcec": ("mqt", "QuantumComputation", "verify("),
    "cirq": ("cirq",),
    "qiskit": ("qiskit", "qasm2", "Operator"),
    "tket": ("pytket", "FullPeepholeOptimise", "circuit_from_qasm_str"),
    "dizx": ("dizx", "clifford_simp"),
}


REASON_HEAD = 4000
"""The characters of a decide reason's head kept by clip_reason."""

REASON_TAIL = 12000
"""The characters of a decide reason's tail kept by clip_reason."""

_REASON_CUT = re.compile(r" \[\.\.\. \d+ characters cut \.\.\.\] ")


def clip_reason(reason: str) -> str:
    """``reason`` whole when at most REASON_HEAD + REASON_TAIL characters, else its head and
    tail joined by `` [... K characters cut ...] ``."""
    if len(reason) <= REASON_HEAD + REASON_TAIL:
        return reason
    cut = len(reason) - REASON_HEAD - REASON_TAIL
    return f"{reason[:REASON_HEAD]} [... {cut} characters cut ...] {reason[-REASON_TAIL:]}"


def rung_codes(reason: str) -> list[str]:
    """The stop code of every rung note (``; ``-separated) in a decide reason, in order; a note
    no pattern matches is ``<rung>.other``; a note holding a clip_reason cut, and the last note
    of a reason of 399 or 400 characters without one (records cut at 400), is
    ``<rung>.truncated``; after an induction note only induction, reversed and refutation notes
    are read (the rest is the base case's own decision)."""
    out: list[str] = []
    segs = [s.strip() for s in reason.split("; ") if s.strip()]
    old_cut = 399 <= len(reason) <= 400 and _REASON_CUT.search(reason) is None
    nested = False
    for i, seg in enumerate(segs):
        body = _DOUBLED.sub("", seg, count=1)
        prefix = "doubled." if body != seg else ""
        code = next((c for c, rx in _RUNG_RE if rx.match(body)), None)
        if code is None:
            head = _RUNG_HEAD.match(seg)
            if head is None:
                continue
            code = f"{head.group(1)}.other"
        rung = code.split(".", 1)[0]
        if nested and rung not in _AFTER_INDUCTION:
            continue
        if (i == len(segs) - 1 and old_cut) or _REASON_CUT.search(seg):
            code = f"{rung}.truncated"
        nested = nested or rung in ("induction", "induction_reversed")
        code = prefix + code
        if not out or out[-1] != code:
            out.append(code)
    return out


def stop_codes(stops: Sequence[tuple[str, str]]) -> list[str]:
    """``rung.code`` of every (rung, code) in a Decision's stops, those after
    ("doubled", "doubled") prefixed ``doubled.``; another doubled stop is ``doubled.CODE``."""
    out: list[str] = []
    doubled = False
    for rung, code in stops:
        if rung == "doubled":
            if code == "doubled":
                doubled = True
            else:
                out.append(f"doubled.{code}")
            continue
        out.append(("doubled." if doubled else "") + f"{rung}.{code}")
    return out


def unsupported_code(message: str) -> str:
    """The UNSUPPORTED code whose message the text contains, else ``other``."""
    text = re.sub(r"^[\w.]*Unsupported: ", "", message.strip())
    best = ""
    for code, frag in UNSUPPORTED.items():
        if frag in text and len(frag) > len(UNSUPPORTED.get(best, "")):
            best = code
    return best or "other"


def _frame_cause(tool: str, detail: str) -> str:
    """harness.driver or rival.exception from a driver traceback: rival.exception for a panic
    of the rival's native code (_PANIC: a Rust panic message or pyo3's PanicException), wherever
    it surfaced; else harness.driver when the deepest driver frame is a DRIVER_OWN helper (the
    harness's own use of the rival's objects), or is the deepest frame and its line calls none
    of the rival's names; rival.exception otherwise; rival.exit without a traceback."""
    frames = _FRAME.findall(detail or "")
    if _PANIC.search(detail or ""):
        return "rival.exception"
    if not frames:
        return "rival.exit"
    ours = [f for f in frames if "/tools/drivers/" in f[0]]
    if ours and ours[-1][1].strip() in DRIVER_OWN:
        return "harness.driver"
    path, _, code = frames[-1]
    if "/tools/drivers/" in path:
        names = RIVAL_PACKAGES.get(tool, (tool,))
        return "rival.exception" if any(nm in code for nm in names) else "harness.driver"
    return "rival.exception"


def _first_failed(stages: dict[str, Any]) -> tuple[str | None, dict[str, Any]]:
    for s in ENGINE_STAGES:
        st = stages.get(s)
        if st and st.get("status") not in ("ok", "not_run"):
            return s, st
    return None, {}


def _engine_input(open_span: str | None) -> bool:
    """Whether an open span chain lies in the engine reading its input (input.*)."""
    return bool(open_span) and str(open_span).startswith("input.")


def _killed(rec: dict[str, Any], tool: str) -> tuple[str, str | None, str]:
    """(outcome, stage, cause) of a record the runner wrote for a worker without a result."""
    oc = rec.get("outcome")
    stage = rec.get("killed_in")
    stage = None if stage in (None, "start") else stage
    kill = rec.get("kill")
    code = rec.get("exit")
    if rec.get("limit") == "prepare_cpu" or "PrepareTimeout" in str(rec.get("detail") or ""):
        return "timeout", "prepare", "limit.prepare_cpu"
    if kill == "stage timer" or (kill is None and oc == "timeout"):
        if stage == "generate" and not _engine_input(rec.get("open_span")):
            return "timeout", stage, "limit.generate_cpu"
        return "timeout", stage, "kill.stage_timer"
    span = rec.get("open_span")
    memory = kill in ("cgroup oom_kill", "SIGKILL") or rec.get("journal_oom_kill")
    memory = memory or code in (-9, 137) or oc == "oom"
    memory = memory or allocation_failure(str(rec.get("detail") or ""))
    if memory and stage == "generate" and span and not _engine_input(span):
        return "unsupported", stage, "unsupported.input_size"
    if kill == "cgroup oom_kill" or rec.get("journal_oom_kill"):
        return "oom", stage, "kill.cgroup_oom_kill"
    if kill == "SIGKILL" or code in (-9, 137):
        return "oom", stage, "kill.sigkill"
    if oc == "oom" or allocation_failure(str(rec.get("detail") or "")):
        return "oom", stage, "memory.error"
    return "error", stage, "kill.exit"


_LOAD_SIZE = re.compile(
    r"error: (?:power \([^\n]*\)\^\([^\n]*\) is too large|product is too large"
    r"|[^\n]*leg count above the bound of )"
)
"""A load refusal by one of the engine parser's size bounds."""

NULL_RETURN = "error return without exception set"
"""The SystemError text of a C extension returning NULL with no exception set."""

NULL_RETURN_CALL = "returned NULL without setting an exception"
"""The SystemError text of a C call returning NULL with no exception set."""

DEFAULT_CAP_MB = 3481
"""The worker memory cap (MiB) of a record that carries no ``memory_cap_mb``."""

NEAR_CAP = 0.9
"""The fraction of the worker memory cap from which a peak counts as at the cap."""


MESSAGE_CHARS = 300
"""The most characters of a cause_message."""


def clip(message: str) -> str:
    """``message`` cut to MESSAGE_CHARS: its tail when it holds a traceback frame, else its
    head."""
    if len(message) <= MESSAGE_CHARS:
        return message
    if _FRAME.search(message):
        return message[-MESSAGE_CHARS:]
    return message[:MESSAGE_CHARS]


def is_wrong(outcome: object) -> bool:
    """Whether ``outcome`` is a wrong verdict, certified or not (WRONG_OUTCOMES)."""
    return outcome in WRONG_OUTCOMES


def null_return(detail: str) -> bool:
    """Whether ``detail`` holds a C extension's NULL return with no exception set."""
    return NULL_RETURN in detail or NULL_RETURN_CALL in detail


def near_cap(peak_mb: object, rec: dict[str, Any]) -> bool:
    """Whether ``peak_mb`` is at least NEAR_CAP of the record's worker memory cap."""
    cap = rec.get("memory_cap_mb") or DEFAULT_CAP_MB
    return isinstance(peak_mb, (int, float)) and peak_mb >= NEAR_CAP * float(cap)


def off_point(rec: dict[str, Any]) -> bool:
    """Whether a certified unequal point-claim run's Lean export records (``lean_point``) a
    refutation not pinned at the run's n and d; False for a record without ``lean_point``."""
    st = rec.get("stages") or {}
    exp = st.get("lean_export") or {}
    if rec.get("verdict") != "unequal" or "lean_point" not in exp:
        return False
    if not (st.get("generate") or {}).get("point_claim"):
        return False
    got = exp["lean_point"]
    if not isinstance(got, dict):
        return True
    return any(k in got and str(got[k]).strip() != str(rec.get(k)) for k in ("n", "d"))


def outside_domain(inst: Any, rec: dict[str, Any]) -> bool:
    """Whether the Lean refutation of a certified unequal run is at an n or d the run left
    symbolic and the instance's domain does not hold: the point of ``lean_point``, else of the
    shell's semantics line."""
    exp = (rec.get("stages") or {}).get("lean_export") or {}
    if rec.get("tool") != "archytaszx" or rec.get("verdict") != "unequal":
        return False
    at = exp.get("lean_point")
    if not isinstance(at, dict):
        said = re.search(r"refuted (?:exactly|by ball arithmetic) at (.*)", _semantics(exp))
        at = dict(re.findall(r"(\w+) = (\d+)", said[1])) if said else {}
    has = {"n": inst.domain.has_n, "d": inst.domain.has_d}
    return any(
        rec.get(k) is None and str(at.get(k, "")).strip().isdigit() and not has[k](int(at[k]))
        for k in has
    )


def _semantics(exp: dict[str, Any]) -> str:
    return str(exp.get("lean_semantics") or "")


def _archytaszx(rec: dict[str, Any], outside: bool = False) -> tuple[str, str | None, str, str]:
    st = rec.get("stages") or {}
    oc = rec.get("outcome") or "error"
    dec = st.get("decide") or {}
    if oc in ("ok", "uncertified", "wrong", "wrong (uncertified)", "unknown"):
        reason = str(dec.get("reason") or "")
        if oc == "unknown":
            rungs = dec.get("rungs") or rung_codes(reason)
            return oc, "decide", "unknown." + (rungs[-1] if rungs else "none"), reason
        if outside or off_point(rec):
            oc2 = "uncertified" if oc == "ok" else "wrong (uncertified)"
            exp = st.get("lean_export") or {}
            got = exp.get("lean_point") or _semantics(exp)
            return oc2, "lean_export", "lean.off_point", f"refuted at {got}"
        return oc, "decide", f"verdict.{rec.get('verdict')}", str(dec.get("method") or "")
    s, failed = _first_failed(st)
    detail = str(failed.get("detail") or rec.get("detail") or "")
    if s is None:
        return "error", None, "engine.exception", detail
    status = failed.get("status")
    if status == "timeout":
        if failed.get("open_span"):
            detail = f"open span {failed['open_span']}" + (f"; {detail}" if detail else "")
        if s == "generate" and not _engine_input(failed.get("open_span")):
            return "timeout", s, "limit.generate_cpu", detail
        return "timeout", s, "limit.stage_cpu", detail
    if status == "oom":
        if s == "generate" and not _engine_input(failed.get("open_span")):
            return "unsupported", s, "unsupported.input_size", detail
        return "oom", s, "memory.lean" if s == "lean_check" else "memory.error", detail
    if s == "generate":
        return "harness_error", s, "harness.generate", detail
    if s == "lean_check":
        if failed.get("lean_status") == "crash":
            return "error", s, "lean.crash", detail
        return "error", s, "lean.rejected", detail
    if re.match(r"RuntimeError: [^\n]*?error: (?:MemoryError\b|Unable to allocate )", detail):
        return "oom", s, "memory.error", detail
    if null_return(detail) and near_cap(failed.get("peak_mb"), rec):
        return "oom", s, "memory.error", detail
    if s == "decide" and re.match(r"RuntimeError: [^\n]*?(?:load|@\w+ =): error:", detail):
        if _LOAD_SIZE.search(detail):
            return "oom", s, "limit.load_size", detail
        return "error", s, "engine.load_refused", detail
    return "error", s, "engine.exception", detail


def _rival(rec: dict[str, Any], tool: str) -> tuple[str, str | None, str, str]:
    oc = rec.get("outcome") or "error"
    st = rec.get("stages") or {}
    check = st.get("check") or {}
    if not st:
        detail = str(rec.get("detail") or "")
        if oc == "oom":
            return "oom", "prepare", "memory.error", detail
        if oc in ("error", "harness_error"):
            head = detail.split(":", 1)[0]
            mapped = head in ("ImportError", "OSError") and allocation_failure(detail)
            if "MemoryError" in head or mapped:
                return "oom", "prepare", "memory.error", detail
            if rec.get("harness_cause") == "spec_bound":
                return "harness_error", "prepare", "harness.spec_bound", detail
            return "harness_error", "prepare", "harness.prepare", detail
        return oc, "prepare", "unknown.none", detail
    detail = str(check.get("detail") or "")
    status = check.get("status")
    if oc in ("ok", "uncertified", "wrong", "wrong (uncertified)"):
        return oc, "rival", f"verdict.{rec.get('verdict')}", ""
    if oc == "unknown":
        return oc, "rival", "rival.no_verdict", str(check.get("equivalence") or "")
    if status == "timeout":
        cause = check.get("limit") or ("wall" if "detail" not in check else "cpu")
        code = "limit.stage_cpu" if cause == "stage_cpu" else f"limit.rival_{cause}"
        return "timeout", "rival", code, detail
    if status == "oom" or (status == "error" and allocation_failure(detail)):
        return "oom", "rival", "memory.rival", detail
    if status == "error" and null_return(detail) and near_cap(check.get("peak_mb"), rec):
        return "oom", "rival", "memory.rival", detail
    if status == "error" and UNSUPPORTED["qubit_cap"] in detail:
        return "unsupported", "rival", "unsupported.qubit_cap", detail
    cause = _frame_cause(tool, detail)
    oc = "harness_error" if cause.startswith("harness.") else "error"
    return oc, "rival", cause, detail


FREE_RANGE = range(65)


def free_axes(inst: Any, rec: dict[str, Any]) -> tuple[str, ...]:
    """The axes a run decides over beyond its own point: none for a rival; for ArchytasZX n
    unless it is fixed (an unrolled circuit or no size parameter) and d unless it is literal
    (no general d, or a literal script); none when the script claims only its point
    (generate's point_claim)."""
    if rec.get("tool") != "archytaszx":
        return ()
    if ((rec.get("stages") or {}).get("generate") or {}).get("point_claim"):
        return ()
    n_fixed = (
        rec.get("n") is None
        or inst.equation.form == "unrolled"
        or inst.subject.size_parameter is None
    )
    gen = (rec.get("stages") or {}).get("generate") or {}
    d_fixed = not inst.subject.general_d or bool(gen.get("literal"))
    return tuple(a for a, fixed in (("n", n_fixed), ("d", d_fixed)) if not fixed)


def equal_region(false: dict[str, Any], n: int | None, d: int, free: tuple[str, ...]) -> bool:
    """Whether the F pair is provably equal (benchmarks.differs.equal_at True) at (n, d) and at
    every value in FREE_RANGE of each free axis."""
    from benchmarks.differs import equal_at

    ns = list(FREE_RANGE) if "n" in free else [n]
    ds = [v for v in FREE_RANGE if v >= 1] if "d" in free else [d]
    return equal_at(false, n, d) is True and all(
        equal_at(false, a, b) is True for a in ns for b in ds
    )


def instances(catalogue: str = "benchmarks/subjects") -> dict[str, Any]:
    """Every S instance of the catalogue by id."""
    from benchmarks import subject

    return {i.id: i for i in subject.instances(list(subject.catalogue(catalogue)))}


def reclassify_record(
    rec: dict[str, Any], insts: dict[str, Any], falses: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """:func:`classify` of a logged run record, its F record and instance looked up by equation
    id (an F id ``EQ!`` uses EQ's instance); a run of an unknown instance has no free axis."""
    from benchmarks.breaks import mismatch

    eq = str(rec.get("equation") or "")
    inst = insts.get(eq.removesuffix("!"))
    free = () if inst is None else free_axes(inst, rec)
    false = falses.get(eq)
    stale = false is not None and inst is not None and mismatch(false, inst) is not None
    outside = inst is not None and outside_domain(inst, rec)
    return classify(rec, false, free, stale, outside)


def scalar_only(false: dict[str, Any]) -> bool:
    """Whether an F record's break changes only the circuit's scalar: its witness's
    ``proportional`` flag when set, else the kind (SCALAR_KINDS, and beyond_N in its boxed sign
    form)."""
    flag = (false.get("witness") or {}).get("proportional")
    if flag is not None:
        return bool(flag)
    kind = false.get("kind")
    return kind in SCALAR_KINDS or (
        kind == "beyond_N" and "index" not in (false.get("params") or {})
    )


def scalar_tag(false: dict[str, Any]) -> str | None:
    """``global_phase`` or ``scalar_factor`` for an F record whose break changes only the
    scalar (by the witness's left/right ratio when both are given, else by its kind); None
    otherwise."""
    if not scalar_only(false):
        return None
    witness = false.get("witness") or {}
    left, right = witness.get("left"), witness.get("right")
    if isinstance(left, list) and isinstance(right, list) and len(left) == len(right) == 2:
        num, den = complex(left[0], left[1]), complex(right[0], right[1])
        if num != 0 and den != 0:
            return "global_phase" if abs(abs(num / den) - 1) <= 1e-9 else "scalar_factor"
    return "global_phase" if false.get("kind") == "global_phase" else "scalar_factor"


def below_float_floor(rec: dict[str, Any], tool: str) -> bool:
    """Whether a FLOAT_SIMS run's normalised gap (its check's max_rel_diff) is below
    BREAK_FLOOR."""
    if tool not in FLOAT_SIMS:
        return False
    diff = ((rec.get("stages") or {}).get("check") or {}).get("max_rel_diff")
    return diff is not None and float(diff) < BREAK_FLOOR


def classify(
    rec: dict[str, Any],
    false: dict[str, Any] | None = None,
    free: tuple[str, ...] = (),
    stale: bool = False,
    outside: bool = False,
) -> dict[str, Any]:
    """``rec`` with ``outcome``, ``stage``, ``cause`` and ``cause_message`` set from its fields
    (``raw_outcome`` keeps a replaced outcome); ``false`` is the F record of an F run. When its
    pair is equal on the run's region (its point and its ``free`` axes, :func:`free_axes`), a
    run with a verdict becomes invalid_point and any other run is flagged ``point_invalid``; so
    does every run of a ``stale`` F record (benchmarks.breaks.mismatch); a FLOAT_SIMS run with a
    verdict of an F equation whose measured gap is below BREAK_FLOOR becomes invalid_point."""
    tool = str(rec.get("tool") or "")
    oc = rec.get("outcome")
    if "killed_in" in rec and not rec.get("stages"):
        oc2, stage, cause = _killed(rec, tool)
        msg = str(rec.get("detail") or "")
        if rec.get("open_span"):
            msg = f"open span {rec['open_span']}" + (f"; {msg}" if msg else "")
    elif oc == "unsupported":
        oc2, msg = "unsupported", str(rec.get("detail") or "")
        stage = "generate" if tool == "archytaszx" else "prepare"
        cause = "unsupported." + (rec.get("unsupported_code") or unsupported_code(msg))
    elif tool == "archytaszx":
        oc2, stage, cause, msg = _archytaszx(rec, outside)
    else:
        oc2, stage, cause, msg = _rival(rec, tool)
    d = rec.get("d")
    invalid = (
        false is not None and d is not None and equal_region(false, rec.get("n"), int(d), free)
    )
    if stale and false is not None and oc2 in VERDICT_OUTCOMES:
        oc2, cause = "invalid_point", "false_record_mismatch"
    elif invalid and oc2 in VERDICT_OUTCOMES:
        oc2, cause = "invalid_point", "pair_equal_at_point"
    elif false is not None and oc2 in VERDICT_OUTCOMES and below_float_floor(rec, tool):
        oc2, cause = "invalid_point", "break_below_float_tolerance"
    invalid = invalid or (stale and false is not None)
    out = {**rec, "outcome": oc2, "stage": stage, "cause": cause, "cause_message": clip(msg)}
    tag = None if false is None else scalar_tag(false)
    if tag is not None:
        out["tags"] = sorted({*(rec.get("tags") or ()), tag})
    if invalid:
        out["point_invalid"] = True
    if oc2 != oc and "raw_outcome" not in rec:
        out["raw_outcome"] = oc
    if "wrong" in rec or is_wrong(oc2):
        out["wrong"] = is_wrong(oc2)
    return out


def counted(rec: dict[str, Any]) -> bool:
    """Whether the run counts as the tool's success or failure (not a harness_error, an
    invalid_point or a run flagged ``point_invalid``)."""
    return rec.get("outcome") not in NOT_SCORED and not rec.get("point_invalid")


__all__ = [
    "CAUSES",
    "NOT_SCORED",
    "OUTCOMES",
    "RUNGS",
    "STAGES",
    "UNSUPPORTED",
    "VERDICT_OUTCOMES",
    "WRONG_OUTCOMES",
    "below_float_floor",
    "classify",
    "clip_reason",
    "counted",
    "equal_region",
    "free_axes",
    "instances",
    "is_wrong",
    "reclassify_record",
    "rung_codes",
    "scalar_only",
    "scalar_tag",
    "stop_codes",
    "unsupported_code",
]
