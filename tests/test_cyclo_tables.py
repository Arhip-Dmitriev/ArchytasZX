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

"""Tables over Z_p with cyclotomic values: Fourier transforms, inverses, roots of unity."""

from __future__ import annotations

import cmath
from fractions import Fraction

import pytest

from archytaszx.algebra import pathsum as P
from archytaszx.algebra.pathsum import Cyclo, Surd
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.decide import EqualityVerdict, _refuted_at, decide_equal
from tests.test_aligned_peel import DOWN, UP, _chain

ONE, ZERO = Cyclo.rational(1), Cyclo.rational(0)
EIGHTH = Cyclo.root(Fraction(1, 8))
FULL = Cyclo(15, {3 * e: Fraction(1) for e in range(5)})
"""Zero, written as the sum of the fifth roots of unity."""
HALVES = Cyclo(12, {1: Fraction(1, 2), 3: Fraction(-2)})
"""A number that is no rational times a root of unity."""


@pytest.mark.parametrize(
    "table",
    [
        [ONE, EIGHTH, ONE, ONE, ONE],
        [ZERO, ZERO, HALVES, ZERO, ZERO],
        [FULL, EIGHTH, HALVES, ONE, ZERO],
        [Cyclo.root(Fraction(k * k, 5)) for k in range(5)],
    ],
    ids=["one label", "zeros", "mixed", "square"],
)
def test_a_table_and_its_fourier_transform(table: list[Cyclo]) -> None:
    found = P.dft_table(table, 5)
    assert found is not None
    for t in range(5):
        terms = [Cyclo.root(Fraction(u * t, 5)) * table[u] for u in range(5)]
        assert found[t] == sum(terms, ZERO)


def _sqrt(r: int, turn: Fraction = Fraction(0)) -> Surd:
    return Surd(Fraction(1), turn, r)


@pytest.mark.parametrize("p", [2, 3, 5, 7])
@pytest.mark.parametrize("r", [2, 3, 5, 6, 13, 15, 21])
def test_the_fourier_transform_of_square_roots(p: int, r: int) -> None:
    root, turned = _sqrt(r), _sqrt(r, Fraction(1, 3))
    assert root._written().n == root.n
    assert turned._written().n == turned.n
    for often, once in ((root, ONE), (ONE, root), (turned, root), (root, -root), (turned, HALVES)):
        table = [often] * (p - 1) + [once]
        found = P.dft_table(table, p)
        assert found is not None
        for t in range(p):
            wanted = sum(
                cmath.exp(2j * cmath.pi * u * t / p) * table[u].to_complex() for u in range(p)
            )
            assert abs(found[t].to_complex() - wanted) < 1e-9


def test_a_fourier_transform_of_square_root_weights_is_equal() -> None:
    left = """a = Z(0 -> 1, 3) weight{1: 1/sqrt(5), 2: 1/sqrt(5)}
f = F(3)
wire a.out0 -- f.in0
outputs f.out0
"""
    right = """a = Z(0 -> 1, 3) weight{1: (sqrt(5)-1)/(sqrt(5)+2), 2: (sqrt(5)-1)/(sqrt(5)+2)}
outputs a.out0
scalar (1+2/sqrt(5))/sqrt(3)
"""
    assert decide_equal(parse_dsl(left), parse_dsl(right)).verdict is EqualityVerdict.EQUAL


def test_a_table_with_too_many_terms_is_not_transformed(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(P, "TABLE_TERMS", 4)
    assert P.dft_table([ONE, EIGHTH, ONE, ONE, ONE], 5) is None
    assert P.dft_table([ONE] * 5, 5) is not None


@pytest.mark.parametrize("x", [ONE, EIGHTH, HALVES, Cyclo(20, {5: Fraction(3)}), P.SQRT2])
def test_the_inverse_of_a_number(x: Cyclo) -> None:
    assert x * x.inverse() == ONE


@pytest.mark.parametrize("x", [ZERO, FULL])
def test_zero_has_no_inverse(x: Cyclo) -> None:
    with pytest.raises(P.PathSumError):
        x.inverse()


def test_the_inverse_in_a_large_field_with_a_small_part() -> None:
    x = Cyclo(8 * 4099, {5: Fraction(1), 5 + 4099: Fraction(1)})
    assert x * x.inverse() == ONE


@pytest.mark.parametrize("p", [3, 5, 7])
def test_the_exponent_of_a_root_of_unity(p: int) -> None:
    for e in range(p):
        x = Cyclo.root(Fraction(e, p))
        assert P._root_exponent(x, p) == e
        assert P._root_exponent(x.lift(12 * p), p) == e
        others = Cyclo(p, {k: Fraction(-1) for k in range(p) if k != e})
        assert P._root_exponent(others, p) == e
    for x in (ZERO, FULL, EIGHTH, HALVES, Cyclo.rational(-1), Cyclo.root(Fraction(1, p)).scale(2)):
        assert P._root_exponent(x, p) is None


def test_a_false_pair_too_large_for_the_value_check_is_refuted() -> None:
    left, right = _chain("chain", UP, 1031, False), _chain("one", DOWN, 1031, False)
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.UNEQUAL
    assert found.witness is not None
    assert dict(found.witness.assignment) == {"n": 2}
    assert found.witness.index == (0, 0)
    sides = [1 + (cmath.exp(2j * cmath.pi * k / 8) - 1) / 1031 for k in (1, 2)]
    assert abs(found.witness.left - sides[0]) < 1e-12
    assert abs(found.witness.right - sides[1]) < 1e-12


def test_exact_entries_refute_only_where_the_value_check_is_refused_for_size() -> None:
    left, right = _chain("chain", UP, 17, False), _chain("one", DOWN, 17, False)
    refused = _refuted_at(left, right, "n", 2, 1e-9, 1)
    assert refused is not None
    assert refused[0] is EqualityVerdict.UNEQUAL
    assert "witness" in refused[3]
    checked = _refuted_at(left, right, "n", 2, 1e-9, 10_000_000)
    assert checked is not None
    assert "witness" not in checked[3]
    assert _refuted_at(left, right, "n", 2, 10.0, 10_000_000) is None
