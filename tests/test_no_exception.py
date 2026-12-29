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

"""decide, certificate verify and certificate lean on texts that once ended in an exception or in
a reason that was not true."""

from __future__ import annotations

from pathlib import Path

import pytest

from archytaszx.repl.commands import ErrorDetail, Session, format_outcome, run

RING = (
    "count n; v = X(1 -> 2, {0}); repeat j<n as V: v; link v.out0[j] -> v.in0[j+1] when j+1<n; "
    "link v.out0[n-1] -> v.in0[0] when n>=1; outputs v.out1[j]"
)


def said(left: str, right: str, clause: str, path: Path) -> list[str]:
    """The outcomes of decide, certificate verify and certificate lean, none an error."""
    session = Session()
    out = []
    for line in (
        f"define @r = {right}",
        f"load {left}",
        f"decide against @r{clause}",
        "certificate verify",
        f"certificate lean {path / 'x.lean'}",
    ):
        outcome = run(session, line)
        assert not isinstance(outcome.detail, ErrorDetail), format_outcome(outcome)
        out.append(format_outcome(outcome))
    return out[2:]


@pytest.mark.parametrize("dim", ["2", "d", "literal 2", "2^n"])
def test_a_general_box_over_an_undeclared_dimension_has_an_export(dim: str, tmp_path: Path) -> None:
    ring = RING.format(dim)
    decided, verified, _ = said(ring, ring, "", tmp_path)
    assert decided.startswith("decide: equal by") and "no Lean export" not in decided
    assert "certificate lean exports it" in verified
