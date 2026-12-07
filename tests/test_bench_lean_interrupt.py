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

"""lean_check stage records on a Lean timeout, a stage-timer kill and a harness MemoryError,
the memcap_step stats on SIGTERM and the run banner's Lean limit text."""

from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any

import pytest

from benchmarks import lean, memcap, stages

SOURCE = "theorem t : True := trivial\n"
FAKE_LAKE = """echo $$ > "{pid}"
echo "lean stderr line" >&2
exec sleep 30
"""


def _export(tmp: Path) -> Path:
    path = tmp / "export.lean"
    path.write_text(SOURCE, encoding="utf-8")
    return path


def test_lean_timeout_keeps_fields(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def attempt(*args: Any) -> dict[str, Any]:
        return {
            "lean_status": "timeout",
            "lean_cpu": 4680.0,
            "lean_wall": 3600.0,
            "lean_peak_mb": 15000.0,
            "lean_peak_anon_mb": 9000.0,
            "lean_limit_mb": 14848,
            "lean_anon_budget": False,
            "axioms": None,
            "decl_ms": [],
        }

    monkeypatch.setattr(lean, "_attempt", attempt)
    path = _export(tmp_path)
    out = stages.timed(lambda: stages.lean_check_stage(path, 3600.0, 0.85), None)
    assert out["status"] == "timeout"
    assert "detail" not in out
    assert out["lean_peak_anon_mb"] == 9000.0
    assert out["lean_limit_mb"] == 14848
    assert out["lean_anon_budget"] is False
    assert [a["lean_status"] for a in out["lean_attempts"]] == ["timeout"]
    assert out["cpu"] < 100


def _fake_lake(tmp: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    pid = tmp / "lean.pid"
    (tmp / "env").write_text(FAKE_LAKE.format(pid=pid), encoding="ascii")
    monkeypatch.setattr(lean, "lake", lambda: "/bin/sh")
    monkeypatch.setattr(lean, "LEAN_DIR", tmp)
    monkeypatch.setattr(lean, "SLOT_DIR", tmp)
    monkeypatch.setenv("BENCH_MEMCAP", "watchdog")
    monkeypatch.setenv("BENCH_LEAN_SLOTS", "1")
    monkeypatch.setenv("BENCH_LEAN_BUDGET_MB", "8192")
    return pid


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    stat = Path(f"/proc/{pid}/stat")
    return not stat.exists() or stat.read_text().rsplit(")", 1)[1].split()[0] != "Z"


def test_stage_timer_kill_writes_attempt(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    pid_file = _fake_lake(tmp_path, monkeypatch)
    path = _export(tmp_path)

    def fire() -> None:
        end = time.monotonic() + 20
        while not pid_file.exists() and time.monotonic() < end:
            time.sleep(0.05)
        time.sleep(0.5)
        os.kill(os.getpid(), signal.SIGPROF)

    threading.Thread(target=fire, daemon=True).start()
    out = stages.timed(lambda: stages.lean_check_stage(path, None, 0.85), None)
    assert out["status"] == "timeout"
    assert out["lean_phase"] == "lean"
    assert "lean_status" not in out
    (att,) = out["lean_attempts"]
    assert att["lean_status"] == "timeout"
    assert att["lean_kill"] == "harness"
    assert att["lean_detail"] == "StageTimeout"
    assert "lean stderr line" in att["lean_stderr_tail"]
    assert out["lean_wall"] >= 0.5
    assert "lean_peak_anon_mb" in out
    assert not _alive(int(pid_file.read_text()))


def test_memory_error_before_lean(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def boom(*args: Any) -> str:
        raise MemoryError

    monkeypatch.setattr(lean, "instrument", boom)
    path = _export(tmp_path)
    out = stages.timed(lambda: stages.lean_check_stage(path, 60.0, 0.85), None)
    assert out["status"] == "oom"
    assert out["detail"] == "MemoryError"
    assert out["file_bytes"] == len(SOURCE)
    assert out["lean_phase"] == "prepare"
    (att,) = out["lean_attempts"]
    assert (att["import"], att["lean_status"], att["lean_kill"]) == ("full", "oom", "harness")


def test_harness_error_keeps_no_lean_status(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def boom(*args: Any) -> str:
        raise RuntimeError("probe")

    monkeypatch.setattr(lean, "instrument", boom)
    path = _export(tmp_path)
    out = stages.timed(lambda: stages.lean_check_stage(path, 60.0, 0.85), None)
    assert out["status"] == "error"
    assert out["detail"] == "RuntimeError: probe"
    assert "lean_status" not in out
    assert out["lean_attempts"][0]["lean_status"] == "error"


def test_step_wrapper_writes_stats_on_sigterm(tmp_path: Path) -> None:
    stats = tmp_path / "stats.json"
    cmd = [sys.executable, "-I", str(memcap.STEP), str(stats), "sleep", "30"]
    proc = subprocess.Popen(cmd)
    time.sleep(1.0)
    proc.send_signal(signal.SIGTERM)
    assert proc.wait(timeout=10) == 128 + signal.SIGTERM
    row = json.loads(stats.read_text(encoding="utf-8"))
    assert row["code"] == 128 + signal.SIGTERM
    assert {"cpu", "maxrss_kb", "peak_anon_mb", "cpu_tree"} <= set(row)


SIGKILLED_SRUN = """#!/bin/sh
while [ "${1#-}" != "$1" ]; do shift; done
trap '' TERM
"$@"
"""
HOLDER = """echo $$ > "{pid}"
exec {py} -c "import time; b = b'\\\\x01' * (120 << 20); time.sleep(60)"
"""


def test_srun_timeout_keeps_kill_and_peak_anon(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    shim_dir = Path(tempfile.mkdtemp(dir=Path.home() / ".cache"))
    shim = shim_dir / "srun"
    shim.write_text(SIGKILLED_SRUN, encoding="ascii")
    shim.chmod(0o755)
    pid_file = tmp_path / "lean.pid"
    (tmp_path / "env").write_text(HOLDER.format(pid=pid_file, py=sys.executable), "ascii")
    monkeypatch.setattr(lean, "lake", lambda: "/bin/sh")
    monkeypatch.setattr(lean, "LEAN_DIR", tmp_path)
    monkeypatch.setattr(lean, "SLOT_DIR", tmp_path)
    monkeypatch.setenv("PATH", f"{shim_dir}:{os.environ.get('PATH', '')}")
    monkeypatch.setenv("SLURM_JOB_ID", "4242")
    monkeypatch.setenv("BENCH_MEMCAP", "srun")
    monkeypatch.setenv("BENCH_LEAN_SLOTS", "1")
    monkeypatch.setenv("BENCH_LEAN_BUDGET_MB", "8192")
    try:
        out = lean.check(_export(tmp_path), timeout=4.0)
    finally:
        if pid_file.exists():
            try:
                os.kill(int(pid_file.read_text()), signal.SIGKILL)
            except ProcessLookupError:
                pass
        shim.unlink()
        shim_dir.rmdir()
    assert out["lean_memcap"] == "srun", out
    assert (out["lean_status"], out["lean_kill"]) == ("timeout", "timeout"), out
    assert out["lean_peak_anon_mb"] >= 100, out
    assert out["lean_attempts"][-1]["lean_kill"] == "timeout"


def test_limit_text(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lean, "total_memory_mb", lambda: 64000.0)
    assert lean.limit_text(9728, 0.85, "srun").startswith("14848 MiB (Slurm step cap")
    assert lean.limit_text(9728, 0.85, "systemd") == "14848 MiB (anon budget 9728 MiB)"


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if not name.startswith("test_"):
            continue
        with tempfile.TemporaryDirectory() as tmp, pytest.MonkeyPatch.context() as mp:
            args: dict[str, Any] = {}
            if "tmp_path" in fn.__code__.co_varnames[: fn.__code__.co_argcount]:
                args["tmp_path"] = Path(tmp)
            if "monkeypatch" in fn.__code__.co_varnames[: fn.__code__.co_argcount]:
                args["monkeypatch"] = mp
            fn(**args)
        print("ok", name)
