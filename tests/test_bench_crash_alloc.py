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

"""Lean SIGABRT deaths and wrapped allocation failures in the benchmark classifier."""

from __future__ import annotations

import signal
from typing import Any


def test_sigabrt_is_an_abort() -> None:
    """Exit code 134 (srun) and -6 (direct) are SIGABRT; 1 and -9 are not."""
    from benchmarks import lean

    assert lean.aborted(128 + signal.SIGABRT)
    assert lean.aborted(-signal.SIGABRT)
    assert not lean.aborted(1)
    assert not lean.aborted(-signal.SIGKILL)


def test_lean_crash_cause() -> None:
    """A failed lean_check with lean_status crash is lean.crash, else lean.rejected."""
    from benchmarks import outcomes

    def cause(status: str) -> str:
        rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error"}
        rec["stages"] = {
            "generate": {"status": "ok"},
            "lean_check": {"status": "error", "lean_status": status, "detail": "exit code 134"},
        }
        return str(outcomes.classify(rec)["cause"])

    assert cause("crash") == "lean.crash"
    assert cause("rejected") == "lean.rejected"


def test_wrapped_allocation_failure_is_oom() -> None:
    """cuccaro_adder/main n = 16: a numpy allocation failure inside the engine is stage oom."""
    from benchmarks import stages

    def numpy_fail() -> dict[str, Any]:
        raise RuntimeError("error: Unable to allocate 7.92 MiB for an array with shape (1037564,)")

    def other_fail() -> dict[str, Any]:
        raise RuntimeError("error: normal forms differ")

    assert stages.timed(numpy_fail, None)["status"] == "oom"
    assert stages.timed(other_fail, None)["status"] == "error"
