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

"""benchmarks.runner.equal_on_d_range: an F pair that differs on no d line of a tool's range is
found without scanning points."""

from __future__ import annotations

from typing import Any

import pytest

from benchmarks import points, runner

BV: dict[str, Any] = {
    "equation": "bernstein_vazirani/main",
    "kind": "scalar_small_one",
    "params": {"factor": "1 + (d-1)*(d-2)*(d-3)*(d-4)"},
    "differs_at": [[0, 2, False], [1, 2, False], [0, 5, True]],
}
HS: dict[str, Any] = {
    "equation": "hidden_shift/main",
    "kind": "wrong_phase",
    "params": {"index": 6},
    "differs_at": [[1, 2, False], [1, 3, True], [2, 4, True]],
}


def _ax(d_lo: int, d_hi: int, n: bool = True) -> points.Axes:
    return points.Axes(
        0 if n else None, 10**6 if n else None, d_lo, d_hi, lambda n: True, lambda d: True
    )


@pytest.mark.parametrize(
    ("false", "ax", "want"),
    [
        (BV, _ax(2, 2), True),
        (BV, _ax(2, 4), True),
        (BV, _ax(2, 5), False),
        (BV, _ax(2, 2, n=False), True),
        ({**BV, "differs_at": [[3, 2, True]]}, _ax(2, 2), False),
        ({**BV, "params": {"factor": "1 + (n-1)*(d-2)"}}, _ax(2, 2), False),
        ({**BV, "params": {}}, _ax(2, 2), False),
        ({**BV, "kind": "qubit_only", "params": {}}, _ax(2, 2), True),
        ({**BV, "kind": "qubit_only", "params": {}}, _ax(2, 3), False),
        (HS, _ax(2, 2), True),
        (HS, _ax(2, 3), False),
        ({**HS, "kind": "off_by_one_n"}, _ax(2, 2), False),
        (None, _ax(2, 2), False),
    ],
)
def test_equal_on_d_range(false: dict[str, Any] | None, ax: points.Axes, want: bool) -> None:
    assert runner.equal_on_d_range(false, ax) is want
