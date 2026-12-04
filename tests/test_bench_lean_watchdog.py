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

"""benchmarks.lean under the watchdog mechanism: a check over its memcap.Cap limit (and under
its budget) is killed as oom with lean_kill memcap.watchdog."""

from __future__ import annotations

import shutil
import sys
import time
from pathlib import Path

import pytest

from benchmarks import lean


def test_a_watchdog_lean_check_over_the_cap_is_killed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    sh = shutil.which("sh")
    assert sh is not None
    child = "import time; b = b'x' * (256 << 20); time.sleep(20)"
    (tmp_path / "env").write_text(f'exec "{sys.executable}" -c "{child}"\n', encoding="utf-8")
    path = tmp_path / "probe.lean"
    path.write_text("theorem t : True := trivial\n", encoding="utf-8")
    monkeypatch.setenv("BENCH_MEMCAP", "watchdog")
    monkeypatch.setenv("BENCH_LEAN_SLOTS", "1")
    monkeypatch.setenv("BENCH_LEAN_BUDGET_MB", "1000000")
    monkeypatch.setattr(lean, "SLOT_DIR", tmp_path)
    monkeypatch.setattr(lean, "LEAN_DIR", tmp_path)
    monkeypatch.setattr(lean, "lake", lambda: sh)
    monkeypatch.setattr(lean, "cap_mb", lambda fraction, budget=None: 64)
    t0 = time.perf_counter()
    out = lean._attempt(path, path.read_text(encoding="utf-8"), None, 60, 0.85)
    assert out["lean_memcap"] == "watchdog", out
    assert out["lean_status"] == "oom", out
    assert out["lean_kill"] == "memcap.watchdog", out
    assert time.perf_counter() - t0 < 15
