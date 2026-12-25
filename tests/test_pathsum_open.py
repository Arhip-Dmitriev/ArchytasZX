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

"""Reduced path sums compared with their check equations unsubstituted."""

from __future__ import annotations

from fractions import Fraction

import pytest

from archytaszx.algebra import pathsum as ps
from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics.pathsum_open import open_difference, sum_difference

HALF = Fraction(1, 2)


def _affine(*variables: int, one: bool = False) -> frozenset[frozenset[int]]:
    return frozenset([frozenset({v}) for v in variables] + ([frozenset()] if one else []))


def _sum(
    checks: list[frozenset[frozenset[int]]], *terms: tuple[tuple[int, ...], Fraction]
) -> PathSum:
    phase = PhasePoly()
    for mono, c in terms:
        phase.add(frozenset(mono), c)
    return PathSum((0, 1, 2, 3), set(), phase, Cyclo.rational(1), 0, checks)


def test_checks_in_another_order_or_basis_are_equal() -> None:
    a, b = _affine(0, 1), _affine(1, 2, one=True)
    term = ((0, 3), Fraction(1, 4))
    left = _sum([a, b], term)
    assert sum_difference(left, _sum([b, a], term)) == ("equal", None)
    assert sum_difference(left, _sum([_affine(0, 2, one=True), b], term)) == ("equal", None)


def test_a_term_that_is_0_on_the_support_is_dropped() -> None:
    checks = [_affine(0, 1, one=True)]
    zero = ((0, 1), HALF)
    assert sum_difference(_sum(checks, zero), _sum(checks)) == ("equal", None)
    status, point = sum_difference(_sum(checks, zero, ((0, 2, 3), HALF)), _sum(checks))
    assert status == "unequal"
    assert point == {0: 1, 1: 0, 2: 1, 3: 1}


def test_terms_that_agree_at_the_built_value_give_no_answer() -> None:
    checks = [_affine(0, 1)]
    left = _sum(checks, ((0,), HALF), ((1,), HALF))
    assert sum_difference(left, _sum(checks)) == ("unknown", None)


def test_other_supports_and_constants() -> None:
    left = _sum([_affine(0, 1)])
    assert sum_difference(left, _sum([_affine(0, 2)])) == ("unknown", None)
    other = _sum([_affine(0, 1)])
    other.const = Cyclo.rational(2)
    assert sum_difference(left, other) == ("unequal", {0: 0, 1: 0, 2: 0, 3: 0})


@pytest.mark.parametrize(("width", "verdict"), [(2, "equal"), (3, "unequal")])
def test_a_long_product_is_not_expanded(
    width: int, verdict: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(ps, "XOR_LIFT_TERMS", 8)
    k = 7
    checks = [_affine(k + i, *((i + j) % k for j in range(width))) for i in range(k)]
    phase = PhasePoly()
    phase.add(frozenset(range(k, 2 * k)), HALF)
    boundary = tuple(range(k, 2 * k)) + tuple(range(k))
    left = PathSum(boundary, set(), phase, Cyclo.rational(1), 0, checks)
    right = PathSum(boundary, set(), PhasePoly(), Cyclo.rational(1), 0, checks[::-1])
    status, point = sum_difference(left, right)
    assert status == verdict
    assert point is None or all(point[v] for v in range(k, 2 * k))


def test_diagrams() -> None:
    plain = "a = Z(1 -> 1, literal 2)"
    phased = "a = Z(1 -> 1, literal 2) phase{1: 1/4}"
    found = open_difference(parse_diagram(phased), parse_diagram(plain))
    assert found is not None and found.status == "unequal"
    assert found.index == (1, 1) and found.left != found.right
    twice = "a = F(literal 2); b = F(literal 2); wire a.out0 -- b.in0"
    same = open_difference(parse_diagram(twice), parse_diagram(plain))
    assert same is not None and same.status == "equal"
    odd = parse_diagram("a = Z(1 -> 1, literal 3)")
    assert open_difference(odd, odd) is None
