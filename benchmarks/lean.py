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

"""Lean runner: ``lake env lean FILE`` in archytaszx/lean, at most :func:`slots` at a time across
every worker of a job, each check under a memcap.Cap of OLEAN_MB plus :func:`budget_mb` (a
systemd scope, a cgroup, or a Slurm step whose wrapper's stats replace the rusage CPU and peak
memory). Outside a Slurm step a check is also killed when its anonymous memory passes
:func:`budget_mb`; in a Slurm step its only limit is the step cap of OLEAN_MB plus
:func:`budget_mb` over anonymous and file pages together (``lean_limit_mb``,
``lean_anon_budget`` false).

The file is checked as a probe copy with ``set_option profiler true``, a ``#print`` marker
before every declaration and ``#print axioms`` of the final theorem appended. The runner
reports ``lean_status`` (accepted, rejected, crash, timeout, oom), CPU and wall seconds, peak
memory, file bytes and lines, ``decl_ms`` (profiler milliseconds per declaration), ``axiom_class``
(clean: only propext, Classical.choice and Quot.sound; unproved: some ``unproved_*`` axiom;
opaque: no ``import ArchytasZX`` or opaque diagrams; other: any other axiom; else the
``lean_status``) and
``statement_level`` (source, diagram, network, opaque).

A file whose header imports ArchytasZX is first checked with that line replaced by
``import ArchytasZX.Light``; when that attempt is rejected with an unknown name or a missing
import (:func:`light_miss`), or accepted without the final theorem's axioms printed, the file
as written is checked and gives the result; a light attempt that times out or runs out of
memory is the result. ``lean_attempts`` lists each
attempt (import, lean_status, CPU, wall, ``lean_slot_wait`` (seconds waited for a slot, outside
the wall), peak memory, lean_kill, lean_detail) and
``lean_import`` names the one reported (light or full). An attempt that is not accepted also
keeps ``lean_stderr_tail`` when Lean wrote to stderr.

An exception raised in the harness during a check (a StageTimeout, a MemoryError) kills the
running Lean process group and carries, as ``bench_fields``, the fields known so far: the
file fields, ``lean_attempts`` ending with the interrupted attempt (``lean_status`` timeout, oom
or error, ``lean_kill`` harness, ``lean_detail`` the exception type, ``lean_phase`` read,
prepare, lean or parse) and that attempt's budget, cap, CPU, wall, peak memory, peak anonymous
memory and stderr tail.
"""

from __future__ import annotations

import fcntl
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from benchmarks import memcap

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "archytaszx" / "lean"
OLEAN_MB = 5120
"""The memory-mapped .olean files of one check (file pages, shared by concurrent checks)."""
LEAN_WORK_MB = 8192
"""The smallest anonymous-memory budget of one check."""
WORKER_RESERVE_MB = 1024
"""The memory kept per worker outside the Lean slots."""
MAX_SLOTS = 5
WATCH_SECONDS = 0.25
SHM = Path("/dev/shm")
SLOT_DIR = SHM if SHM.is_dir() and os.access(SHM, os.W_OK) else Path(tempfile.gettempdir())
_OOM_TEXT = re.compile(r"out of memory|std::bad_alloc|Cannot allocate memory")
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_DECL = re.compile(r"^(?:private\s+)?(?:theorem|lemma)\s+([^\s(:{\[]+)", re.MULTILINE)
_ANY_DECL = re.compile(
    r"^(?:(?:/--(?>[\s\S]*?-/)|set_option[^\n]*\sin)[ \t]*\n)*"
    r"(?:@\[[^\]]*\]\s*)?(?:private\s+|noncomputable\s+|protected\s+)*"
    r"(theorem|lemma|def|abbrev|instance|example)\b\s*([^\s(:{\[]*)",
    re.MULTILINE,
)
_AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")
_TOOK = re.compile(r"^(.*?) took ([0-9.]+)(ms|s)$")
MARK = "@@DECL "
FULL_IMPORT = "import ArchytasZX"
LIGHT_IMPORT = "import ArchytasZX.Light"
_SEP = re.compile("[\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029]")
_IMPORT_LINE = re.compile(r"^import ", re.MULTILINE)
_FULL_LINE = re.compile(r"^[^\S\n]*import ArchytasZX[^\S\n]*$", re.MULTILINE)
_NS_LINE = re.compile(r"^[^\S\n]*(namespace|end)[^\S\n]+(\S+)", re.MULTILINE)
CHUNK = 1 << 20
"""The characters per piece written or encoded at once."""


def cgroups() -> bool:
    """True when ``systemd-run --user --scope`` can hold a process to a memory cap."""
    return memcap.systemd_ok()


def slurm_memory_mb() -> float | None:
    """The Slurm job's memory allocation in MiB (SLURM_MEM_PER_NODE, else SLURM_MEM_PER_CPU
    times SLURM_CPUS_PER_TASK), None outside Slurm."""
    node = os.environ.get("SLURM_MEM_PER_NODE")
    if node:
        return float(node)
    per_cpu, cpus = os.environ.get("SLURM_MEM_PER_CPU"), os.environ.get("SLURM_CPUS_PER_TASK")
    return float(per_cpu) * int(cpus) if per_cpu and cpus else None


def cgroup_memory_mb(
    root: Path = Path("/sys/fs/cgroup"), proc: Path = Path("/proc/self/cgroup")
) -> float | None:
    """The smallest memory limit in MiB of this process's memory cgroup and its ancestors
    (cgroup v2 memory.max, v1 memory.limit_in_bytes), None when there is none."""
    try:
        lines = proc.read_text(encoding="ascii").splitlines()
    except OSError:
        return None
    best: float | None = None
    for ln in lines:
        parts = ln.split(":", 2)
        if len(parts) != 3:
            continue
        _, ctrl, rel = parts
        if ctrl == "":
            base, name = root, "memory.max"
        elif "memory" in ctrl.split(","):
            base, name = root / "memory", "memory.limit_in_bytes"
        else:
            continue
        path = Path(rel.lstrip("/"))
        for anc in (path, *path.parents):
            try:
                text = (base / anc / name).read_text(encoding="ascii").strip()
            except OSError:
                continue
            if text.isdigit() and int(text) < 2**60:
                mb = int(text) / 2**20
                best = mb if best is None else min(best, mb)
    return best


def total_memory_mb() -> float:
    """MemTotal in MiB, at most the Slurm allocation and the cgroup memory limit."""
    with open("/proc/meminfo", encoding="ascii") as fh:
        total = next(int(ln.split()[1]) for ln in fh if ln.startswith("MemTotal:")) / 1024
    for cap in (slurm_memory_mb(), cgroup_memory_mb()):
        if cap:
            total = min(total, cap)
    return total


def cap_mb(fraction: float, budget: float | None = None) -> int:
    """The cgroup cap of one check: ``fraction`` of the total memory, at most OLEAN_MB plus
    ``budget``."""
    cap = int(fraction * total_memory_mb())
    return min(cap, int(OLEAN_MB + budget)) if budget is not None else cap


def scoped(cmd: list[str], fraction: float, budget: float | None = None) -> list[str]:
    """``cmd`` in a systemd scope of its own capped at ``fraction`` of the total memory and at
    OLEAN_MB plus ``budget``, outside the calling worker's scope; ``cmd`` itself without
    systemd."""
    if not cgroups():
        return cmd
    cap = cap_mb(fraction, budget)
    return [
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--collect",
        "-p",
        f"MemoryMax={cap}M",
        *cmd,
    ]


_ACTIVE: set[int] = set()


def _child_limits(cpu: float | None) -> Callable[[], None]:
    """A preexec function: the soft RLIMIT_AS raised to the hard limit (the worker's cap is soft
    only) and RLIMIT_CPU at ``cpu`` seconds per process."""

    def apply() -> None:
        import resource

        hard = resource.getrlimit(resource.RLIMIT_AS)[1]
        resource.setrlimit(resource.RLIMIT_AS, (hard, hard))
        if cpu:
            c = max(1, int(cpu))
            resource.setrlimit(resource.RLIMIT_CPU, (c, c + 5))

    return apply


def _children(pid: int) -> list[int]:
    """The child pids of every thread of ``pid`` (/proc/PID/task/TID/children)."""
    out: list[int] = []
    try:
        tids = os.listdir(f"/proc/{pid}/task")
    except OSError:
        return out
    for tid in tids:
        try:
            with open(f"/proc/{pid}/task/{tid}/children", encoding="ascii") as fh:
                out.extend(int(c) for c in fh.read().split())
        except OSError:
            continue
    return out


def _cpu_ticks(pid: int) -> int:
    """utime + stime + cutime + cstime of ``pid`` in clock ticks (/proc/PID/stat), 0 when gone."""
    try:
        with open(f"/proc/{pid}/stat", encoding="ascii", errors="replace") as fh:
            fields = fh.read().rsplit(")", 1)[1].split()
    except (OSError, IndexError):
        return 0
    return sum(int(f) for f in fields[11:15])


def tree_usage(pid: int) -> tuple[float, float]:
    """(RssAnon in MiB, CPU seconds with reaped children) summed over ``pid`` and its
    descendants."""
    anon, ticks, stack, seen = 0, 0, [pid], set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        try:
            with open(f"/proc/{p}/status", encoding="ascii", errors="replace") as fh:
                anon += next((int(ln.split()[1]) for ln in fh if ln.startswith("RssAnon:")), 0)
        except OSError:
            continue
        ticks += _cpu_ticks(p)
        stack.extend(_children(p))
    return anon / 1024, ticks / os.sysconf("SC_CLK_TCK")


def tree_anon_mb(pid: int) -> float:
    """RssAnon in MiB summed over ``pid`` and its descendants."""
    return tree_usage(pid)[0]


def watch(
    pid: int,
    limit_mb: float,
    done: threading.Event,
    kill: Callable[[], None],
    stats: dict[str, float] | None = None,
) -> threading.Event:
    """A daemon thread that calls ``kill`` once the tree RssAnon of ``pid`` passes ``limit_mb``,
    polled every WATCH_SECONDS until ``done``; the returned event is set on that kill.
    ``stats`` gets ``peak_anon_mb`` and ``cpu_tree``, the largest tree RssAnon and tree CPU
    seconds seen over the polls."""
    over = threading.Event()
    seen = stats if stats is not None else {}
    seen.setdefault("peak_anon_mb", 0.0)
    seen.setdefault("cpu_tree", 0.0)

    def loop() -> None:
        while not done.wait(WATCH_SECONDS):
            anon, cpu = tree_usage(pid)
            seen["peak_anon_mb"] = max(seen["peak_anon_mb"], anon)
            seen["cpu_tree"] = max(seen["cpu_tree"], cpu)
            if anon > limit_mb:
                over.set()
                kill()
                return

    threading.Thread(target=loop, daemon=True).start()
    return over


def kill_active() -> None:
    """SIGKILL to the process group of every running Lean check."""
    for pg in list(_ACTIVE):
        try:
            os.killpg(pg, signal.SIGKILL)
        except OSError:
            pass


def lake() -> str:
    """The ``lake`` executable: on PATH, else elan's."""
    return shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")


def plan(total_mb: float, jobs: int, fixed: int | None = None) -> tuple[int, int]:
    """(slots, per-check budget in MiB): the pool is ``total_mb`` less OLEAN_MB and
    WORKER_RESERVE_MB per worker; slots = floor(pool / LEAN_WORK_MB) between 1 and MAX_SLOTS
    (``fixed`` when given), budget = max(LEAN_WORK_MB, floor(pool / slots))."""
    pool = total_mb - OLEAN_MB - max(1, jobs) * WORKER_RESERVE_MB
    n = max(1, fixed) if fixed else max(1, min(MAX_SLOTS, int(pool // LEAN_WORK_MB)))
    return n, max(LEAN_WORK_MB, int(pool // n))


def limit_text(budget: int, fraction: float, mech: str | None = None) -> str:
    """The memory limit of one check for the run banner: :func:`cap_mb`, over anonymous and file
    pages in a Slurm step (``mech`` srun, default memcap.mechanism), else with the anonymous
    budget beside it."""
    cap = cap_mb(fraction, budget)
    if (mech or memcap.mechanism()) == "srun":
        return f"{cap} MiB (Slurm step cap over anonymous and file pages, no anon budget)"
    return f"{cap} MiB (anon budget {budget} MiB)"


def _env_int(name: str) -> int | None:
    value = os.environ.get(name)
    return int(value) if value else None


def slots(jobs: int | None = None) -> int:
    """Concurrent Lean checks per job: :func:`plan` of the total memory and ``jobs`` workers
    (BENCH_JOBS, else 1); BENCH_LEAN_SLOTS overrides."""
    fixed = _env_int("BENCH_LEAN_SLOTS")
    if fixed:
        return max(1, fixed)
    return plan(total_memory_mb(), jobs or _env_int("BENCH_JOBS") or 1)[0]


def budget_mb(jobs: int | None = None) -> int:
    """The anonymous-memory budget in MiB of one Lean check: :func:`plan`'s for :func:`slots`
    slots; BENCH_LEAN_BUDGET_MB overrides."""
    fixed = _env_int("BENCH_LEAN_BUDGET_MB")
    if fixed:
        return fixed
    n_jobs = jobs or _env_int("BENCH_JOBS") or 1
    return plan(total_memory_mb(), n_jobs, slots(n_jobs))[1]


def threads(jobs: int | None = None) -> int:
    """Lean threads of one check: the CPUs this process may run on (SLURM_CPUS_PER_TASK,
    else its affinity) over :func:`slots`, at least 1; BENCH_LEAN_THREADS overrides."""
    fixed = _env_int("BENCH_LEAN_THREADS")
    if fixed:
        return max(1, fixed)
    cpus = _env_int("SLURM_CPUS_PER_TASK") or len(os.sched_getaffinity(0))
    return max(1, cpus // slots(jobs))


def lean_args() -> list[str]:
    """The options of every check: :func:`threads` threads and synchronous elaboration."""
    return [f"-j{threads()}", "-DElab.async=false"]


def _slot_scope() -> str:
    """The slot pool's name: the Slurm job and array task (each has its own allocation), else
    the machine's single pool."""
    job = os.environ.get("SLURM_JOB_ID")
    return f"{job}-{os.environ.get('SLURM_ARRAY_TASK_ID', '0')}" if job else "local"


def slot_path(k: int) -> Path:
    """The lock file of slot ``k`` of this job's pool."""
    return SLOT_DIR / f"archytaszx-bench-lean-{_slot_scope()}-{k}.lock"


def _slot() -> Any:
    """An exclusive lock on one of :func:`slots` slot files, waited for."""
    n = slots()
    while True:
        for k in range(n):
            fh = open(slot_path(k), "w")  # noqa: SIM115
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                fh.close()
                continue
            return fh
        time.sleep(0.5)


def final_theorem(source: str) -> str | None:
    """The full name of the last theorem declared in ``source``."""
    last: tuple[int, str] | None = None
    for m in _DECL.finditer(source):
        last = (m.start(), m.group(1))
    if last is None:
        return None
    stack: list[str] = []
    heads: Iterator[list[str]]
    if _SEP.search(source) is None:
        heads = (list(m.groups()) for m in _NS_LINE.finditer(source, 0, last[0]))
    else:
        heads = (ln.split(None, 2) for ln in source[: last[0]].splitlines())
    for words in heads:
        if len(words) >= 2 and words[0] == "namespace":
            stack.append(words[1])
        elif len(words) >= 2 and words[0] == "end" and stack and words[1] == stack[-1]:
            stack.pop()
    return ".".join([*stack, last[1]])


def statement(source: str) -> str:
    """The final theorem's statement: from its name to ``:=``."""
    starts = [m.start() for m in _DECL.finditer(source)]
    if not starts:
        return ""
    end = source.find(":=", starts[-1])
    return source[starts[-1] : end] if end >= 0 else source[starts[-1] :]


def _opaque(source: str) -> bool:
    """Whether the final theorem is over opaque diagrams."""
    return "import ArchytasZX" not in source or "namespace ArchytasZX.Opaque" in source


def statement_level(source: str) -> str:
    """source, diagram, network or opaque (see the module docstring)."""
    if _opaque(source):
        return "opaque"
    text = statement(source)
    if '"' in text or re.search(r"\b(elab\w*|parse\w*|Src\w*|src\w*|source\w*)\b", text):
        return "source"
    if re.search(r"\bDEqual\w*\b", text):
        return "diagram"
    return "network"


CRASH_TAIL = 3000
"""The characters of Lean stderr kept on a crash (``lean_stderr_tail``)."""


def aborted(code: int | None) -> bool:
    """Whether exit code ``code`` is a SIGABRT death, direct or through srun (128 + 6)."""
    return code in (-signal.SIGABRT, 128 + signal.SIGABRT)


def classify(axioms: list[str] | None, source: str) -> str:
    """The axiom class of the final theorem's axioms (see the module docstring); ``unknown``
    when no axiom list was printed."""
    if _opaque(source):
        return "opaque"
    if axioms is None:
        return "unknown"
    rest = [a for a in axioms if a not in STANDARD_AXIOMS]
    if not rest:
        return "clean"
    if all(a.rsplit(".", 1)[-1].startswith("unproved_") for a in rest):
        return "unproved"
    return "other"


def parse_axioms(output: str, name: str) -> list[str] | None:
    """The axioms ``#print axioms name`` printed, or None when absent."""
    flat = " ".join(output.split())
    for m in _AXIOMS.finditer(flat):
        if m.group(1) == name:
            return [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in _NO_AXIOMS.finditer(flat):
        if m.group(1) == name:
            return []
    return None


def _pieces(source: str, start: int, end: int) -> Iterator[str]:
    """``source[start:end]`` in slices of at most CHUNK characters."""
    for a in range(start, end, CHUNK):
        yield source[a : min(a + CHUNK, end)]


def utf8_len(source: str) -> int:
    """The UTF-8 length of ``source`` in bytes, encoded CHUNK characters at a time."""
    if source.isascii():
        return len(source)
    return sum(len(p.encode("utf-8")) for p in _pieces(source, 0, len(source)))


def read_source(path: Path) -> str:
    """The text of ``path`` as UTF-8 with universal newlines, decoded from one bytes read."""
    data = path.read_bytes()
    text = data.decode("utf-8")
    del data
    if "\r" in text:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
    return text


def _last_import(source: str) -> re.Match[str] | None:
    """The last line of ``source`` that starts with ``import``."""
    last = None
    for last in _IMPORT_LINE.finditer(source):
        pass
    return last


def _light_span(source: str) -> tuple[int, int] | None:
    """The span of the header line ``import ArchytasZX`` of a ``source`` whose only line
    separator is newline, without its newline; None when there is none."""
    last, m = _last_import(source), _FULL_LINE.search(source)
    if last is None or m is None or m.start() > last.start():
        return None
    return m.span()


def has_light(source: str) -> bool:
    """Whether :func:`light_source` of ``source`` is not None."""
    if _SEP.search(source) is None:
        return _light_span(source) is not None
    return light_source(source) is not None


def instrument(source: str, name: str | None, light: bool = False) -> Iterator[str]:
    """The pieces of ``source`` (of :func:`light_source` of it when ``light``) with the profiler
    on after its imports, a marker before every declaration and ``#print axioms name``
    appended."""
    tail = f'\n#print "{MARK}end _"\n' + (f"#print axioms {name}\n" if name else "")
    profiler = "set_option profiler true\nset_option profiler.threshold 0\n"
    if _SEP.search(source) is not None:
        if light:
            source = light_source(source) or source
        lines = source.splitlines()
        head = max((i + 1 for i, ln in enumerate(lines) if ln.startswith("import ")), default=0)
        body = _ANY_DECL.sub(
            lambda m: f'#print "{MARK}{m.group(1)} {m.group(2) or "_"}"\n{m.group(0)}',
            "\n".join(lines[head:]),
        )
        yield "\n".join(lines[:head]) + "\n" + profiler + body + tail
        return
    end = len(source) - source.endswith("\n")
    last = _last_import(source)
    stop = pos = 0
    if last is not None:
        nl = source.find("\n", last.start())
        stop = end if nl < 0 or nl > end else nl
        pos = stop + 1
    span = _light_span(source) if light else None
    if span is None:
        yield from _pieces(source, 0, stop)
    else:
        yield from _pieces(source, 0, span[0])
        yield LIGHT_IMPORT
        yield from _pieces(source, span[1], stop)
    yield "\n" + profiler
    if pos <= end:
        for m in _ANY_DECL.finditer(source, pos, end):
            yield from _pieces(source, pos, m.start())
            yield f'#print "{MARK}{m.group(1)} {m.group(2) or "_"}"\n'
            pos = m.start()
        yield from _pieces(source, pos, end)
    yield tail


def declaration_times(output: str) -> list[dict[str, Any]]:
    """Per marked declaration: ``kind``, ``name`` and the profiler milliseconds that follow its
    marker, by category and in total."""
    out: list[dict[str, Any]] = []
    cur: dict[str, Any] | None = None
    for raw in output.splitlines():
        line = raw.strip()
        if line.startswith(MARK):
            kind, _, name = line[len(MARK) :].partition(" ")
            cur = None if kind == "end" else {"kind": kind, "name": name, "ms": 0.0, "by": {}}
            if cur is not None:
                out.append(cur)
            continue
        m = _TOOK.match(line)
        if m and cur is not None:
            ms = float(m.group(2)) * (1000.0 if m.group(3) == "s" else 1.0)
            cat = re.sub(r" of .*$", "", m.group(1))
            cur["ms"] += ms
            cur["by"][cat] = cur["by"].get(cat, 0.0) + ms
    return out


def _decode(data: bytes) -> str:
    """``data`` as UTF-8, each invalid byte replaced."""
    return data.decode("utf-8", errors="replace")


def _drain(stream: Any, chunks: list[bytes]) -> None:
    """Appends every chunk read from ``stream`` to ``chunks`` until its end."""
    if stream is None:
        return
    chunks.extend(iter(lambda: stream.read(65536), b""))


def light_source(source: str) -> str | None:
    """``source`` with its header line ``import ArchytasZX`` replaced by LIGHT_IMPORT, None when
    its header has no such line."""
    if _SEP.search(source) is None:
        span = _light_span(source)
        if span is None:
            return None
        return "".join([source[: span[0]], LIGHT_IMPORT, source[span[1] :]])
    lines = source.splitlines(keepends=True)
    head = max((i + 1 for i, ln in enumerate(lines) if ln.startswith("import ")), default=0)
    for i in range(head):
        if lines[i].strip() == FULL_IMPORT:
            end = lines[i][len(lines[i].rstrip("\r\n")) :]
            return "".join([*lines[:i], LIGHT_IMPORT + end, *lines[i + 1 :]])
    return None


def carry(exc: BaseException, fields: dict[str, Any]) -> None:
    """Attaches ``fields`` to ``exc`` as ``bench_fields``."""
    try:
        exc.bench_fields = fields  # type: ignore[attr-defined]
    except (AttributeError, TypeError):
        pass


def carried(exc: BaseException) -> dict[str, Any]:
    """The ``bench_fields`` attached to ``exc``, else an empty dict."""
    fields = getattr(exc, "bench_fields", None)
    return fields if isinstance(fields, dict) else {}


def _exc_status(exc: BaseException) -> str:
    """oom for a MemoryError, timeout for a StageTimeout, else error."""
    if isinstance(exc, MemoryError):
        return "oom"
    return "timeout" if type(exc).__name__ == "StageTimeout" else "error"


def _reap(proc: subprocess.Popen[bytes], cap: memcap.Cap, wait: float = 10.0) -> Any:
    """Kills the process group of ``proc`` through ``cap`` and reaps it within ``wait`` seconds:
    its rusage, None when it is not reaped."""
    cap.kill_group(proc.pid)
    end = time.monotonic() + wait
    while time.monotonic() < end:
        try:
            pid, _, usage = os.wait4(proc.pid, os.WNOHANG)
        except ChildProcessError:
            return None
        if pid:
            proc.returncode = -signal.SIGKILL
            return usage
        time.sleep(0.05)
    return None


def _interrupted(exc: BaseException, run: dict[str, Any]) -> dict[str, Any]:
    """The fields of an attempt ended by ``exc`` raised in the harness: the run's budget and cap
    fields, ``lean_phase``, ``lean_status`` (:func:`_exc_status`), ``lean_kill`` harness,
    ``lean_detail`` (the exception's type), and the CPU, wall, peak memory and stderr tail known
    when it was raised."""
    out: dict[str, Any] = dict(run.get("out") or {})
    out |= {
        "lean_phase": run["phase"],
        "lean_status": _exc_status(exc),
        "lean_kill": "harness",
        "lean_detail": type(exc).__name__,
    }
    if "s0" in run and "lean_slot_wait" not in out:
        out["lean_slot_wait"] = round(time.perf_counter() - run["s0"], 2)
    proc, cap = run.get("proc"), run.get("cap")
    if proc is None or cap is None:
        return out
    usage = _reap(proc, cap) if proc.returncode is None else run.get("usage")
    reader = run.get("reader")
    if reader is not None:
        reader.join(5.0)
    stats: dict[str, float] = dict(run.get("stats") or {})
    step = cap.usage()
    cpu = usage.ru_utime + usage.ru_stime if usage is not None else 0.0
    peak_kb: float | None = usage.ru_maxrss if usage is not None else None
    if step is not None:
        if step.get("code") is not None:
            cpu, peak_kb = step.get("cpu", cpu), step.get("maxrss_kb", peak_kb)
        for k in ("peak_anon_mb", "cpu_tree"):
            stats[k] = max(stats.get(k, 0.0), step.get(k, 0.0))
    out |= {
        "lean_cpu": max(cpu, stats.get("cpu_tree", 0.0)),
        "lean_cpu_rusage": cpu,
        "lean_cpu_tree": round(stats.get("cpu_tree", 0.0), 2),
        "lean_wall": time.perf_counter() - run["w0"],
        "lean_peak_mb": round(peak_kb / 1024, 1) if peak_kb is not None else None,
        "lean_peak_anon_mb": round(stats.get("peak_anon_mb", 0.0), 1),
        "lean_stderr_tail": _decode(b"".join(run.get("err") or [])).strip()[-CRASH_TAIL:],
    }
    return out


def _attempt(
    path: Path,
    source: str,
    name: str | None,
    timeout: float | None,
    memory_fraction: float,
    light: bool = False,
) -> dict[str, Any]:
    """One Lean run on an instrumented copy of ``source`` (of :func:`light_source` of it when
    ``light``) next to ``path``: lean_status, CPU, wall, peak memory, decl_ms, lean_detail and
    lean_kill when set, and the axioms of ``name``. An exception raised in the harness kills the
    run and carries :func:`_interrupted`."""
    probe = path.with_name(path.stem + "_probe.lean")
    run: dict[str, Any] = {"phase": "prepare", "w0": time.perf_counter(), "light": light}
    try:
        return _attempt_run(probe, source, name, timeout, memory_fraction, run)
    except BaseException as exc:
        try:
            carry(exc, _interrupted(exc, run))
        except BaseException:  # noqa: BLE001, S110
            pass
        raise
    finally:
        timer = run.get("timer")
        if timer is not None:
            timer.cancel()
        cap = run.get("cap")
        if cap is not None:
            cap.close()
            cap.discard()
        done = run.get("done")
        if done is not None:
            done.set()
        proc = run.get("proc")
        if proc is not None:
            _ACTIVE.discard(proc.pid)
        slot = run.get("slot")
        if slot is not None:
            slot.close()
        probe.unlink(missing_ok=True)


def _attempt_run(
    probe: Path,
    source: str,
    name: str | None,
    timeout: float | None,
    memory_fraction: float,
    run: dict[str, Any],
) -> dict[str, Any]:
    """The body of :func:`_attempt`; ``run`` holds its state (phase, cap, slot, process, watch
    stats, stderr chunks) for :func:`_interrupted` and the cleanup."""
    with probe.open("w", encoding="utf-8") as fh:
        fh.writelines(instrument(source, name, run["light"]))
    budget = budget_mb()
    cap = memcap.Cap(cap_mb(memory_fraction, budget), tag="lean", no_swap=False)
    run["cap"] = cap
    out: dict[str, Any] = {
        "lean_budget_mb": budget,
        "lean_memcap": cap.mech,
        "lean_limit_mb": cap.limit_mb,
        "lean_anon_budget": cap.mech != "srun",
    }
    run["out"] = out
    run["s0"] = time.perf_counter()
    run["slot"] = _slot()
    out["lean_slot_wait"] = round(time.perf_counter() - run["s0"], 2)
    done = threading.Event()
    run["done"] = done
    stats: dict[str, float] = {}
    run["stats"] = stats
    err_chunks: list[bytes] = []
    run["err"] = err_chunks
    run["phase"] = "lean"
    w0 = time.perf_counter()
    run["w0"] = w0
    proc = subprocess.Popen(
        cap.command([lake(), "env", "lean", *lean_args(), str(probe)]),
        cwd=LEAN_DIR,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
        preexec_fn=memcap.chain(cap.preexec(), _child_limits(timeout)),  # noqa: PLW1509
    )
    run["proc"] = proc
    err_reader = threading.Thread(target=_drain, args=(proc.stderr, err_chunks), daemon=True)
    err_reader.start()
    run["reader"] = err_reader
    pgid = proc.pid
    _ACTIVE.add(pgid)
    killed = threading.Event()

    def killpg() -> None:
        cap.kill_group(pgid)

    def kill() -> None:
        killed.set()
        killpg()

    over = watch(pgid, budget, done, killpg, stats)
    cap.watch(pgid, killpg)
    timer = threading.Timer(timeout, kill) if timeout else None
    if timer is not None:
        run["timer"] = timer
        timer.start()
    raw = proc.stdout.read() if proc.stdout is not None else b""
    _, status, usage = os.wait4(proc.pid, 0)
    proc.returncode = os.waitstatus_to_exitcode(status)
    run["usage"] = usage
    if timer is not None:
        timer.cancel()
    wall = time.perf_counter() - w0
    run["phase"] = "parse"
    err_reader.join()
    messages = _decode(raw)
    errors_text = _decode(b"".join(err_chunks))
    text = messages + ("\n" + errors_text if errors_text else "")
    code = proc.returncode
    cgroup_oom = cap.oom(code, text)
    step = cap.usage()
    rusage_cpu = usage.ru_utime + usage.ru_stime
    maxrss_kb: float = usage.ru_maxrss
    if step is not None:
        if step.get("code") is not None:
            rusage_cpu, maxrss_kb = step["cpu"], step["maxrss_kb"]
        for k in ("peak_anon_mb", "cpu_tree"):
            stats[k] = max(stats.get(k, 0.0), step.get(k, 0.0))
    out |= {
        "lean_cpu": max(rusage_cpu, stats.get("cpu_tree", 0.0)),
        "lean_cpu_rusage": rusage_cpu,
        "lean_cpu_tree": round(stats.get("cpu_tree", 0.0), 2),
        "lean_wall": wall,
        "lean_peak_mb": round(maxrss_kb / 1024, 1),
        "lean_peak_anon_mb": round(stats.get("peak_anon_mb", 0.0), 1),
        "decl_ms": declaration_times(messages),
    }
    if over.is_set():
        out["lean_status"] = "oom"
        out["lean_kill"] = "budget"
    elif cgroup_oom:
        out["lean_status"] = "oom"
        out["lean_kill"] = f"memcap.{cap.mech}"
    elif killed.is_set():
        out["lean_status"] = "timeout"
        out["lean_kill"] = "timeout"
    elif code in (-signal.SIGXCPU, 128 + signal.SIGXCPU):
        out["lean_status"] = "timeout"
        out["lean_kill"] = "rlimit_cpu"
    elif code in (-signal.SIGKILL, 128 + signal.SIGKILL):
        out["lean_status"] = "oom"
    elif aborted(code):
        out["lean_status"] = "crash"
        out["lean_detail"] = (text.strip()[-300:] or f"exit code {code}")[:300]
        out["lean_stderr_tail"] = errors_text.strip()[-CRASH_TAIL:]
    elif code == 0 and not re.search(r"(^|\s)error:", text):
        out["lean_status"] = "accepted"
    elif _OOM_TEXT.search(text):
        out["lean_status"] = "oom"
        out["lean_detail"] = text.strip()[-300:]
    else:
        out["lean_status"] = "rejected"
        errors = [ln for ln in text.splitlines() if "error" in ln]
        out["lean_detail"] = (errors[0] if errors else text.strip()[-300:])[:300]
    if out["lean_status"] != "accepted" and errors_text.strip():
        out.setdefault("lean_stderr_tail", errors_text.strip()[-CRASH_TAIL:])
    out["axioms"] = parse_axioms(text, name) if name and out["lean_status"] == "accepted" else None
    return out


ATTEMPT_FIELDS = (
    "lean_status",
    "lean_cpu",
    "lean_wall",
    "lean_slot_wait",
    "lean_peak_mb",
    "lean_peak_anon_mb",
    "lean_kill",
    "lean_detail",
    "lean_stderr_tail",
    "lean_phase",
)
INTERRUPTED_HIDDEN = ("lean_status", "lean_kill", "lean_detail")
"""The fields of an interrupted attempt kept in ``lean_attempts`` only."""


_LIGHT_MISS = re.compile(
    r"[Uu]nknown (identifier|constant|namespace|module)|object file .* does not exist"
)
"""Lean errors of a name or module the light import does not provide."""


def light_miss(res: dict[str, Any]) -> bool:
    """Whether a light attempt was rejected with an unknown name or a missing import."""
    if res["lean_status"] not in ("rejected", "crash"):
        return False
    text = f"{res.get('lean_detail') or ''}\n{res.get('lean_stderr_tail') or ''}"
    return _LIGHT_MISS.search(text) is not None


def check(
    path: Path, *, timeout: float | None = None, memory_fraction: float = 0.85
) -> dict[str, Any]:
    """Runs Lean on ``path`` with the light import first, when its header imports ArchytasZX,
    and on the file as written when that attempt misses a name or import (:func:`light_miss`) or
    prints no axioms of an accepted final theorem;
    returns the runner's fields of the final attempt (see the module docstring). An exception
    raised in the harness carries (:func:`carry`) the file fields, ``lean_attempts`` with the
    interrupted attempt last, ``lean_import`` and that attempt's fields but INTERRUPTED_HIDDEN."""
    run: dict[str, Any] = {"meta": {}, "attempts": [], "import": None}
    try:
        return _check(path, timeout, memory_fraction, run)
    except BaseException as exc:
        try:
            partial = carried(exc) or {"lean_phase": "read", "lean_status": _exc_status(exc)}
            used = run["import"]
            attempts = run["attempts"]
            if used is not None:
                part = {k: partial[k] for k in ATTEMPT_FIELDS if k in partial}
                attempts.append({"import": used, **part})
            fields = {k: v for k, v in partial.items() if k not in INTERRUPTED_HIDDEN}
            extra = {"lean_import": used, "lean_attempts": attempts}
            carry(exc, run["meta"] | fields | extra)
        except BaseException:  # noqa: BLE001, S110
            pass
        raise


def _check(
    path: Path, timeout: float | None, memory_fraction: float, run: dict[str, Any]
) -> dict[str, Any]:
    """The body of :func:`check`; ``run`` holds the file fields, the finished attempts and the
    import of the running one."""
    source = read_source(path)
    name = final_theorem(source)
    meta: dict[str, Any] = run["meta"]
    meta |= {
        "file_bytes": utf8_len(source),
        "file_lines": source.count("\n") + 1,
        "final_theorem": name,
        "statement_level": statement_level(source),
        "unproved_declared": len(re.findall(r"^axiom unproved_", source, re.MULTILINE)),
    }
    attempts: list[dict[str, Any]] = run["attempts"]
    res: dict[str, Any] | None = None
    if has_light(source):
        run["import"] = "light"
        res = _attempt(path, source, name, timeout, memory_fraction, True)
        run["import"] = None
        attempts.append({"import": "light", **{k: res[k] for k in ATTEMPT_FIELDS if k in res}})
        if light_miss(res) or (res["lean_status"] == "accepted" and name and res["axioms"] is None):
            res = None
    used = "light"
    if res is None:
        used = "full"
        run["import"] = "full"
        res = _attempt(path, source, name, timeout, memory_fraction)
        run["import"] = None
        attempts.append({"import": "full", **{k: res[k] for k in ATTEMPT_FIELDS if k in res}})
    out = meta | res | {"lean_import": used, "lean_attempts": attempts}
    axioms = out["axioms"]
    out["axiom_class"] = (
        classify(axioms, source) if out["lean_status"] == "accepted" else out["lean_status"]
    )
    out["unproved"] = (
        sum(1 for a in axioms if a.rsplit(".", 1)[-1].startswith("unproved_"))
        if axioms is not None
        else None
    )
    return out
