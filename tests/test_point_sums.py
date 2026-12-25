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
"""The comparison of path sums at the dimension a claim fixes."""

from __future__ import annotations

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, run
from archytaszx.semantics import decide
from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict, decide_equal

TWICE = (
    "    a = F(d)\n    b = F(d)\n    wire a.out0 -- b.in0\n    inputs a.in0\n    outputs b.out0\n"
)
WIRE = "    a = Z(1 -> 1, d)\n    inputs a.in0\n    outputs a.out0\n"
ONCE = "    a = F(d)\n    inputs a.in0\n    outputs a.out0\n"


def _pair(left: str, right: str) -> tuple[Diagram, Diagram]:
    """The diagrams of ``left`` and ``right``."""
    session = Session()
    for text in (f"@rhs =\n{right}", f"load\n{left}"):
        out = run(session, text)
        assert out.ok, out
    assert session.current is not None
    return session.current, session.names["rhs"]


@pytest.mark.parametrize(
    ("right", "clause", "verdict"),
    [
        (WIRE, "d = 2", EqualityVerdict.EQUAL),
        (WIRE, "d = 3", EqualityVerdict.UNEQUAL),
        (ONCE, "d = 2", EqualityVerdict.UNEQUAL),
    ],
)
def test_a_large_pair_is_compared_at_the_dimension_asked(
    right: str, clause: str, verdict: EqualityVerdict, monkeypatch: pytest.MonkeyPatch
) -> None:
    left, right_side = _pair(TWICE, right)
    below = decide_equal(left, right_side, restrict=clause)
    calls: list[int] = []
    kept = decide._point_sums
    monkeypatch.setattr(decide, "EARLY_NODES", 0)
    monkeypatch.setattr(decide, "_point_sums", lambda *a: calls.append(1) or kept(*a))
    decided = decide_equal(left, right_side, restrict=clause)
    assert calls and decided.verdict is below.verdict is verdict
    assert decided.restriction is not None and decided.restriction.instance
    assert "path sum" in decided.reason
    if verdict is EqualityVerdict.EQUAL:
        assert decided.method is DecisionMethod.PATH_SUM
    else:
        assert decided.witness is not None
        assert decided.witness.left != decided.witness.right


def test_a_small_pair_is_not_compared_first() -> None:
    left, right = _pair(TWICE, WIRE)
    from archytaszx.semantics.restrict import parse_restriction, validate

    restriction = validate(parse_restriction("d = 2"), left, right)
    assert decide._point_sums(left, right, restriction) is None
