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

"""Refutations at a size read from the terms of an undecided pair."""

from __future__ import annotations

from dataclasses import replace

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import constructed
from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict, decide_equal
from archytaszx.semantics.lean_refute import _Refuter

KICKBACK = """
dim d
z = Z(1 -> 1, d) phase{k: -k/d}
y = Z(0 -> 1, d) phase{k: k/d}
inputs z.in0
outputs z.out0, y.out0
scalar d^(-1/2)
"""

KICKBACK_CIRCUIT = """
dim d
g0 = X(0 -> 1, d) phase{k: -k/d}
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = X(2 -> 1, d)
g4 = Z(1 -> 1, d)PHASE
wire g0.out0 -- g1.in0, g1.out0 -- g3.in0, g2.out1 -- g3.in1, g3.out0 -- g4.in0
inputs g2.in0
outputs g2.out0, g4.out0
"""

FROM_FIVE = " phase{k: k*(d - 4)*(d - 3)*(d - 2)*(d - 1)/d}"


def _circuit(phase: str) -> Diagram:
    return parse_dsl(KICKBACK_CIRCUIT.replace("PHASE", phase))


def test_a_phase_that_first_shows_at_dimension_five_is_refuted_there() -> None:
    decision = decide_equal(_circuit(FROM_FIVE), parse_dsl(KICKBACK))
    assert decision.verdict is EqualityVerdict.UNEQUAL
    assert decision.method is DecisionMethod.SYMBOLIC_WITNESS
    assert dict(decision.counterexample or {}) == {"d": 5}
    assert decision.refutation is not None
    assert "the sides differ at d = 5, with every boundary value 1;" in decision.reason


def test_an_equal_pair_is_not_refuted() -> None:
    left, right = _circuit(""), parse_dsl(KICKBACK)
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL
    undecided = replace(decision, verdict=EqualityVerdict.UNKNOWN, method=DecisionMethod.NONE)
    assert constructed.refuted(left, right, undecided) is None


def test_a_whole_turn_at_every_dimension_is_not_refuted() -> None:
    left = _circuit(" phase{k: k*(d - 1)*d/d}")
    decision = decide_equal(left, parse_dsl(KICKBACK))
    assert decision.verdict in (EqualityVerdict.EQUAL, EqualityVerdict.UNKNOWN)
    undecided = replace(decision, verdict=EqualityVerdict.UNKNOWN, method=DecisionMethod.NONE)
    assert constructed.refuted(left, parse_dsl(KICKBACK), undecided) is None


def test_the_values_of_a_repeated_wire_are_listed_per_copy() -> None:
    left = parse_dsl("count n\nrepeat n: Z(0 -> 1, literal 3)")
    right = parse_dsl("count n\nrepeat n: X(0 -> 1, literal 3)")
    refuter = _Refuter(left, right, {"n": 3}, None)
    refuter.run("main")
    assert refuter.sigma is not None
    values = refuter.slot_values(refuter.sigma)
    assert len(values) == 3 and all(0 <= v < 3 for v in values)
    refuter.hint = values
    bnd = refuter.a.net.bnd
    assert refuter.hinted(bnd) == [tuple(refuter.sigma[x] for x in bnd)]


def test_a_scalar_that_first_changes_at_count_four_gives_that_size() -> None:
    body = "count n\nrepeat n: Z(0 -> 1, literal 2)\n"
    left = parse_dsl(body + "scalar 1 + n*(n - 1)*(n - 2)*(n - 3)")
    assert constructed.sizes(left, parse_dsl(body), None, []) == ({"n": 4},)
    assert constructed.sizes(parse_dsl(body), parse_dsl(body), None, []) == ()
