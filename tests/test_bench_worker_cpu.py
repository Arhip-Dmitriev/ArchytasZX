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

"""Per-stage RLIMIT_CPU of benchmarks.worker: a stage stuck in one C call past its limit dies of
SIGXCPU, and the runner's record of it classifies as that stage's CPU timeout."""

from __future__ import annotations

import os
import signal
import subprocess
import sys
from pathlib import Path

import pytest

from benchmarks import outcomes, runner

ROOT = Path(__file__).resolve().parent.parent
CHILD = """
import signal
from benchmarks import worker

def alarm(signum, frame):
    raise RuntimeError("cooperative")

worker.CPU_GRACE = 0.0
worker._cpu["stage"] = 1.0
worker.mark("decide")
signal.signal(signal.SIGPROF, alarm)
signal.setitimer(signal.ITIMER_PROF, 0.5)
sum(range(10**13))
"""


def test_a_stage_held_in_c_dies_of_sigxcpu() -> None:
    env = {**os.environ, "PYTHONPATH": str(ROOT) + os.pathsep + os.environ.get("PYTHONPATH", "")}
    proc = subprocess.run(
        [sys.executable, "-c", CHILD],
        capture_output=True,
        text=True,
        timeout=60,
        env=env,
        check=False,
    )
    assert proc.returncode == -signal.SIGXCPU, (proc.returncode, proc.stderr[-300:])
    assert proc.stdout.splitlines() == ["@@STAGE decide", "@@CPULIMIT 1"]
    assert runner.killed_status(False, proc.returncode, 0) == ("timeout", "SIGXCPU")
    assert runner.killed_status(False, 128 + signal.SIGXCPU, 0) == ("timeout", "SIGXCPU")


@pytest.mark.parametrize(
    ("tool", "stage", "want"),
    [
        ("archytaszx", "decide", ("timeout", "decide", "limit.stage_cpu")),
        ("archytaszx", "lean_export", ("timeout", "lean_export", "limit.stage_cpu")),
        ("archytaszx", "generate", ("timeout", "generate", "limit.generate_cpu")),
        ("quizx", "prepare", ("timeout", "prepare", "limit.prepare_cpu")),
        ("quizx", "rival", ("timeout", "rival", "limit.stage_cpu")),
    ],
)
def test_a_sigxcpu_record_classifies_as_its_stage_timeout(
    tool: str, stage: str, want: tuple[str, str, str]
) -> None:
    rec = {
        "tool": tool,
        "outcome": "timeout",
        "killed_in": stage,
        "exit": -signal.SIGXCPU,
        "kill": "SIGXCPU",
        **runner.cpu_timeout(stage, 3660.0),
    }
    out = outcomes.classify(rec)
    assert (out["outcome"], out["stage"], out["cause"]) == want
