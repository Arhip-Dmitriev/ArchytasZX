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

"""One run in a fresh process: ``python -m benchmarks.worker JOB_JSON_FILE``.

The job names the equation, version, tool, point, repeat and the resolved config. The worker
prints ``@@STAGE`` before each stage and ``@@RESULT`` with the run's fields at the end, so the
parent can tell which stage a killed run was in. Each stage runs under a soft RLIMIT_CPU of the
process CPU at its start plus its CPU limit plus CPU_GRACE (``@@CPULIMIT`` names that stage
budget); past it the kernel ends the worker with SIGXCPU.
"""

from __future__ import annotations

import json
import os
import signal
import sys
from typing import Any

STAGE = "@@STAGE "
RESULT = "@@RESULT "
OOMKILL = "@@OOMKILL "
SPANS = "@@SPANS "
CPULIMIT = "@@CPULIMIT "
CPU_GRACE = 60.0
"""CPU seconds past a stage's limit before its RLIMIT_CPU ends the worker."""
_cpu: dict[str, float] = {"stage": 0.0}
SNAPSHOT_SECONDS = 30.0
RESERVE_BYTES = 32 << 20
_reserve: list[bytearray] = []
_oom_start: int | None = None
_prepare: dict[str, Any] = {"on": False, "expired": False, "limit": 0.0, "used": 0.0, "t0": 0.0}
PREPARE_TIMEOUT = {
    "outcome": "timeout",
    "killed_in": "prepare",
    "limit": "prepare_cpu",
    "reason": "prepare: CPU limit",
}


class PrepareTimeout(Exception):
    """A rival's preparation used up its CPU limit."""


def cpu_cap(seconds: float) -> None:
    """Sets the soft RLIMIT_CPU to the process CPU now plus ``seconds`` plus CPU_GRACE and prints
    ``@@CPULIMIT``; nothing before :func:`main` enables the stage limit."""
    import resource
    import time

    if _cpu["stage"] <= 0:
        return
    budget = seconds + CPU_GRACE
    soft = int(time.process_time() + budget) + 1
    hard = resource.getrlimit(resource.RLIMIT_CPU)[1]
    if hard != resource.RLIM_INFINITY:
        soft = min(soft, hard)
    resource.setrlimit(resource.RLIMIT_CPU, (soft, hard))
    print(f"{CPULIMIT}{budget:g}", flush=True)


def _prepare_alarm(signum: int, frame: Any) -> None:
    """Raises PrepareTimeout, re-armed every 0.5 s CPU until it escapes."""
    if not _prepare["on"]:
        return
    _prepare["expired"] = True
    signal.setitimer(signal.ITIMER_PROF, 0.5)
    raise PrepareTimeout()


def start_prepare(limit: float) -> None:
    """Arms a CPU timer of ``limit`` seconds over a rival's preparation."""
    import time

    _prepare.update(on=True, expired=False, limit=limit, used=0.0, t0=time.process_time())
    cpu_cap(limit)
    signal.signal(signal.SIGPROF, _prepare_alarm)
    signal.setitimer(signal.ITIMER_PROF, limit)


def end_prepare() -> None:
    """Pauses the preparation timer, adding the CPU spent since it was armed to the budget used;
    raises PrepareTimeout when it had expired."""
    import time

    was = _prepare["on"]
    _prepare["on"] = False
    signal.setitimer(signal.ITIMER_PROF, 0)
    if was:
        _prepare["used"] += time.process_time() - _prepare["t0"]
    if was and _prepare["expired"]:
        raise PrepareTimeout()


def resume_prepare() -> None:
    """Re-arms a paused preparation timer and its RLIMIT_CPU with the budget left, announcing
    the prepare stage again; raises PrepareTimeout when none is left; nothing outside a rival's
    preparation."""
    import time

    if _prepare["on"] or _prepare["limit"] <= 0:
        return
    left = _prepare["limit"] - _prepare["used"]
    if left <= 0:
        _prepare["expired"] = True
        raise PrepareTimeout()
    _prepare.update(on=True, t0=time.process_time())
    print(STAGE + "prepare", flush=True)
    cpu_cap(left)
    signal.setitimer(signal.ITIMER_PROF, left)


def mark(stage: str) -> None:
    """Announces the stage about to start and sets its RLIMIT_CPU (:func:`cpu_cap`)."""
    print(STAGE + stage, flush=True)
    cpu_cap(_cpu["stage"])


def instance(job: dict[str, Any]) -> Any:
    """The S or F instance a job names."""
    from benchmarks import breaks, subject

    cfg = job["config"]
    sc = cfg["subjects"]
    subjects = subject.select(
        subject.catalogue(sc["catalogue"]), sc["include"], sc["exclude"], sc["categories"]
    )
    insts = {i.id: i for i in subject.instances(subjects)}
    if job.get("false") is not None:
        return breaks.false_instance(job["false"], insts)
    return insts[job["equation"]]


def oom_kills() -> int | None:
    """The oom_kill counter of this process's own systemd scope (cgroup v2 memory.events),
    None outside a scope."""
    try:
        with open("/proc/self/cgroup", encoding="ascii") as fh:
            path = next(ln.split("::", 1)[1].strip() for ln in fh if ln.startswith("0::"))
        if not path.endswith(".scope"):
            return None
        with open(f"/sys/fs/cgroup{path}/memory.events", encoding="ascii") as fh:
            return next(int(ln.split()[1]) for ln in fh if ln.startswith("oom_kill "))
    except (OSError, StopIteration, ValueError, IndexError):
        return None


def _spans() -> list[dict[str, Any]] | None:
    """The engine's span snapshot (archytaszx.trace.snapshot), None when tracing is off or the
    engine is not loaded."""
    trace = sys.modules.get("archytaszx.trace")
    if trace is None or not trace.ON:
        return None
    try:
        return list(trace.snapshot())
    except Exception:  # noqa: BLE001
        return None


def _snapshots(path: str, stop: Any) -> None:
    """Writes the span snapshot to ``path`` every SNAPSHOT_SECONDS until ``stop`` is set."""
    while not stop.wait(SNAPSHOT_SECONDS):
        spans = _spans()
        if spans is None:
            continue
        tmp = f"{path}.tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump({"spans": spans}, fh)
            os.replace(tmp, path)
        except OSError:
            continue


def _terminate(signum: int, frame: Any) -> None:
    """Writes the scope's oom_kill rise since start and the open span snapshot, kills the
    running Lean checks, then exits."""
    now = oom_kills()
    if now is not None and _oom_start is not None:
        os.write(1, f"{OOMKILL}{now - _oom_start}\n".encode())
    spans = _spans()
    line = None if spans is None else encode_spans(spans)
    if line is not None:
        data = (line + "\n").encode()
        while data:
            data = data[os.write(1, data) :]
    lean = sys.modules.get("benchmarks.lean")
    if lean is not None:
        lean.kill_active()
    os._exit(128 + signum)


def failure(tool: str, exc: BaseException) -> dict[str, Any]:
    """The record of an exception raised in the worker: unsupported for a translate or rival
    Unsupported, oom for MemoryError, error for ArchytasZX, harness_error for a rival, whose
    own call runs in a subprocess (reason "spec bound: ..." when the loader refused the
    specification, else "prepare: ...")."""
    import traceback

    from benchmarks import translate
    from benchmarks.tools import common, rival

    if isinstance(exc, (translate.Unsupported, rival.Unsupported)):
        return common.unsupported(str(exc))
    msg = traceback.format_exception_only(exc)[-1].strip()[:500]
    if isinstance(exc, MemoryError):
        return {"outcome": "oom", "killed_in": "prepare", "detail": msg}
    if tool == "archytaszx":
        return {"outcome": "error", "detail": msg}
    if isinstance(exc, rival.SpecBound):
        return {
            "outcome": "harness_error",
            "reason": f"spec bound: {exc}",
            "harness_cause": "spec_bound",
            "detail": msg,
        }
    return {"outcome": "harness_error", "reason": f"prepare: {msg}", "detail": msg}


def encode_spans(spans: list[Any]) -> str | None:
    """The @@SPANS line of ``spans``, the memory reserve released first; None on a MemoryError
    while encoding (the runner then reads the snapshot file)."""
    import gc

    _reserve.clear()
    gc.collect()
    try:
        return SPANS + json.dumps(spans)
    except MemoryError:
        return None


def encode_result(out: dict[str, Any]) -> str:
    """The @@RESULT line of ``out``: the memory reserve released first; on a MemoryError while
    encoding, ``out`` without its span trees, else only its fields whose JSON is under 4 KB,
    either with ``result_encode: MemoryError``."""
    import gc

    def bare(v: Any) -> Any:
        if isinstance(v, dict):
            return {k: bare(x) for k, x in v.items() if k not in ("spans", "spans_at_timeout")}
        return v

    _reserve.clear()
    gc.collect()
    try:
        return RESULT + json.dumps(out, default=str)
    except MemoryError:
        gc.collect()
    try:
        return RESULT + json.dumps({**bare(out), "result_encode": "MemoryError"}, default=str)
    except MemoryError:
        gc.collect()
        small: dict[str, Any] = {"result_encode": "MemoryError"}
        for k, v in out.items():
            try:
                text = json.dumps(v, default=str)
            except MemoryError:
                continue
            if len(text) < 4096:
                small[k] = v
        return RESULT + json.dumps(small, default=str)


def main() -> None:
    global _oom_start
    _reserve.append(bytearray(RESERVE_BYTES))
    sys.set_int_max_str_digits(0)
    if not os.environ.get("BENCH_MEMORY_MB"):
        _oom_start = oom_kills()
    signal.signal(signal.SIGTERM, _terminate)
    with open(sys.argv[1], encoding="utf-8") as fh:
        job = json.load(fh)
    os.environ["ARCHYTASZX_TRACE"] = "1" if job.get("trace") else "0"
    side = os.environ.get("BENCH_SPAN_FILE")
    if side and job.get("trace") and job["tool"] == "archytaszx":
        import threading

        stop = threading.Event()
        threading.Thread(target=_snapshots, args=(side, stop), daemon=True).start()
    import resource

    cap = os.environ.get("BENCH_MEMORY_MB")
    if cap:
        resource.setrlimit(resource.RLIMIT_AS, (int(cap) * 2**20, resource.RLIM_INFINITY))
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    from benchmarks import tools

    inst = instance(job)
    adapter = tools.adapter(job["tool"])
    rival = job["tool"] != "archytaszx"
    st = job["config"]["stages"]
    _cpu["stage"] = float(st["timeout_seconds"])
    if rival:
        mark("prepare")
        start_prepare(float(st.get("prepare_timeout_seconds", st["timeout_seconds"])))
    try:
        out = adapter.run(inst, job)
        if rival:
            end_prepare()
    except PrepareTimeout:
        out = dict(PREPARE_TIMEOUT)
    except Exception as exc:  # noqa: BLE001
        out = failure(job["tool"], exc)
    finally:
        _prepare.update(on=False, limit=0.0)
        signal.setitimer(signal.ITIMER_PROF, 0)
    if rival and _prepare["expired"]:
        out = dict(PREPARE_TIMEOUT)
    print(encode_result(out), flush=True)


if __name__ == "__main__":
    sys.modules.setdefault("benchmarks.worker", sys.modules[__name__])
    main()
