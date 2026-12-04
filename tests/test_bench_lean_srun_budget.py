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

"""benchmarks.lean under srun with the step outside the worker's process tree: a check over its
anonymous-memory budget (and under the step's --mem) is killed in the step as oom with
lean_kill budget and its step peak recorded."""

from __future__ import annotations

import os
import shutil
import sys
import tempfile
import time
from pathlib import Path

import pytest

from benchmarks import lean

DETACHED_SRUN = """#!/bin/bash
while [ $# -gt 0 ] && [ "${1#-}" != "$1" ]; do shift; done
rc=$(mktemp "$FAKE_SRUN_DIR/rc.XXXXXX")
( setsid bash -c '"$@"; echo $? > "$0"' "$rc" "$@" & )
while [ ! -s "$rc" ]; do sleep 0.1; done
exit $(cat "$rc")
"""


def test_an_srun_lean_check_over_the_budget_is_killed_in_the_step(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    sh = shutil.which("sh")
    assert sh is not None
    shim = tmp_path / "srun"
    shim.write_text(DETACHED_SRUN, encoding="utf-8")
    shim.chmod(0o755)
    child = "import time; b = b'x' * (256 << 20); time.sleep(20)"
    (tmp_path / "env").write_text(f'exec "{sys.executable}" -c "{child}"\n', encoding="utf-8")
    path = tmp_path / "probe.lean"
    path.write_text("theorem t : True := trivial\n", encoding="utf-8")
    monkeypatch.setenv("PATH", f"{tmp_path}:{os.environ.get('PATH', '')}")
    monkeypatch.setenv("FAKE_SRUN_DIR", str(tmp_path))
    monkeypatch.setenv("SLURM_JOB_ID", "4242")
    monkeypatch.setenv("BENCH_MEMCAP", "srun")
    monkeypatch.setenv("BENCH_LEAN_SLOTS", "1")
    monkeypatch.setenv("BENCH_LEAN_BUDGET_MB", "64")
    monkeypatch.setattr(lean, "SLOT_DIR", tmp_path)
    monkeypatch.setattr(lean, "LEAN_DIR", tmp_path)
    monkeypatch.setattr(lean, "lake", lambda: sh)
    t0 = time.perf_counter()
    out = lean._attempt(path, path.read_text(encoding="utf-8"), None, 60, 0.85)
    assert out["lean_memcap"] == "srun", out
    assert out["lean_status"] == "oom", out
    assert out["lean_kill"] == "budget", out
    assert out["lean_peak_anon_mb"] > 64, out
    assert time.perf_counter() - t0 < 15


if __name__ == "__main__":
    home = Path.home() / ".cache" / "archytaszx-tests"
    home.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=home) as tmp:
        mp = pytest.MonkeyPatch()
        try:
            test_an_srun_lean_check_over_the_budget_is_killed_in_the_step(Path(tmp), mp)
        finally:
            mp.undo()
    print("ok")
