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

"""Bounds on a multiplicity that also stands in a phase or a leg dimension."""

from __future__ import annotations

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, run
from archytaszx.semantics.check import compare
from archytaszx.semantics.decide import Decision, EqualityVerdict, decide_equal
from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate


def _pair(left: str, right: str) -> tuple[Diagram, Diagram]:
    """The diagrams of ``left`` and ``right``."""
    session = Session()
    for text in (f"@rhs =\n{right}", f"load\n{left}"):
        out = run(session, text)
        assert out.ok, out
    assert session.current is not None
    return session.current, session.names["rhs"]


def _side(phase: str, dim: str = "2") -> str:
    """``n`` fresh qubits beside a node of dimension ``dim`` with ``phase`` at 1."""
    return (
        "    count n\n    a = Z(0 -> 1, literal 2)\n"
        f"    z = Z(0 -> 1, literal {dim}) phase{{1: {phase}}}\n"
        "    repeat n: a\n    outputs a.out0, z.out0\n"
    )


def _refuted_n(decided: Decision) -> int:
    """The ``n`` of a counterexample, read back from a substituted ``m = n - 1``."""
    at = decided.counterexample
    assert at is not None
    return int(at["n"]) if "n" in at else int(at["m"]) + 1


@pytest.mark.parametrize("dim", ["2", "2^n"])
def test_a_bound_reaches_phases_and_leg_dimensions(dim: str) -> None:
    left, right = _pair(_side("n/8", dim), _side("n/8 + 1/3", dim))
    shifted = subst_pair(left, right, validate(parse_restriction("n >= 1"), left, right))
    for m in (0, 1, 2):
        assert not compare(shifted[0], shifted[1], {"m": m}).matched
    decided = decide_equal(left, right, restrict="n >= 1")
    assert decided.verdict is EqualityVerdict.UNEQUAL
    assert _refuted_n(decided) >= 1


def test_a_claim_true_only_below_the_bound() -> None:
    left, right = _pair(_side("n/8"), _side("0"))
    assert decide_equal(left, right, restrict="n = 0").verdict is EqualityVerdict.EQUAL
    decided = decide_equal(left, right, restrict="n >= 1")
    assert decided.verdict is EqualityVerdict.UNEQUAL
    assert _refuted_n(decided) >= 1


def test_an_equal_family_stays_equal_under_a_bound() -> None:
    left, right = _pair(_side("n/8"), _side("n/4 - n/8"))
    assert decide_equal(left, right, restrict="n >= 1").verdict is EqualityVerdict.EQUAL


def test_a_box_without_peeling_keeps_its_multiplicity() -> None:
    aligned = (
        "    count n\n    a = Z(1 -> 1, literal 2)\n    b = Z(0 -> 1, literal 2)\n"
        "    repeat n as A: a\n    repeat n as B: b\n    align B with A\n"
        "    inputs a.in0\n    outputs a.out0, b.out0\n"
    )
    left, right = _pair(aligned, aligned)
    shifted = subst_pair(left, right, validate(parse_restriction("n >= 1"), left, right))
    counts = [str(box.multiplicity) for box in shifted[0].bang_boxes.values()]
    assert counts == ["m + 1", "m + 1"], counts
    assert decide_equal(left, right, restrict="n >= 1").verdict is EqualityVerdict.EQUAL
