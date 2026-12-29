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

"""A power ``b^(c x)`` with a large ``c`` is combined without writing out ``b^c`` (F299)."""

from __future__ import annotations

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

N = sp.Symbol("n", integer=True, nonnegative=True)
C = 10**15
R = C * sp.sqrt(2)


def state(scalar: sp.Expr) -> Diagram:
    diagram = parse_diagram("a = Z(0 -> 1, literal 2)")
    diagram.set_scalar(Scalar(scalar))
    return diagram


@pytest.mark.parametrize(
    ("one", "two"),
    [
        (2**R * 2 ** (3 * R), 2 ** (4 * R)),
        (4 * 2 ** (C * N), 2 ** (C * N + 2)),
        (2**R * 3**R, 6**R),
        (2**R * 2 ** (1 - R), sp.Integer(2)),
        (sp.Integer(-2) ** (C * N) * sp.Integer(-2) ** (C * N), sp.Integer(2) ** (2 * C * N)),
        (2 ** (50000 * sp.sqrt(2)) * 2 ** (90000 * sp.sqrt(2)), 2 ** (140000 * sp.sqrt(2))),
    ],
)
def test_large_powers_are_combined(one: sp.Expr, two: sp.Expr) -> None:
    assert Scalar(one) == Scalar(two)


@pytest.mark.parametrize(
    "expr",
    [
        2 ** (C * sp.I) * 4 ** (3 * sp.I),
        2 ** (C * sp.I) * 6 ** (1000 * sp.I),
        sp.Rational(3, 2) ** (C * sp.I) * 6 ** (131070 * sp.sqrt(2)),
        sp.Rational(3, 2) ** (C * sp.I) * sp.Integer(-6) ** (sp.S.Half + 131070 * sp.sqrt(2)),
    ],
)
def test_powers_with_different_coefficients_are_not_written_out(expr: sp.Expr) -> None:
    found = Scalar(expr).to_sympy()
    assert max(abs(int(a.p)).bit_length() for a in found.atoms(sp.Rational)) < 100
    assert abs(sp.N(found / expr, 30, maxn=2000) - 1) < 1e-15


def test_a_small_power_keeps_its_form() -> None:
    assert Scalar(2 ** (50 * sp.sqrt(2))).to_sympy() == sp.Integer(2**50) ** sp.sqrt(2)


def test_a_large_imaginary_power_has_its_value() -> None:
    expr = 2 ** (sp.I * R)
    assert abs(Scalar(expr).to_complex() - complex(sp.N(expr, 80))) < 1e-15


@pytest.mark.parametrize("power", [2 ** (sp.I * R), 2**R, 2 ** (-R)])
def test_decide_with_a_large_power(power: sp.Expr) -> None:
    assert decide_equal(state(power), state(power)).verdict is EqualityVerdict.EQUAL
    other = decide_equal(state(power), state(3 * power))
    assert other.verdict in (EqualityVerdict.UNEQUAL, EqualityVerdict.UNEQUAL_UNCERTIFIED)


def test_the_values_shown_for_a_large_power_are_right() -> None:
    reason = decide_equal(state(2**R), state(3 * 2**R)).reason
    assert "1.59260e+425720702549116 vs 4.77781e+425720702549116" in reason
