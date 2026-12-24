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

"""Powers in a Scalar on the principal branch, against complex arithmetic on the text itself."""

from __future__ import annotations

import cmath
import random

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp, simplify, split_bases
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.mixed import double
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.kernel import Theorem, lean

Q = cmath.sqrt
CASES = [
    ("sqrt(1+I)*I", Q(1 + 1j) * 1j),
    ("sqrt((1+I))^3", Q(1 + 1j) ** 3),
    ("sqrt(I)*(sqrt(2)/2-sqrt(2)*I/2)", 1),
    ("I*sqrt(1-sqrt(2))", 1j * Q(1 - 2**0.5)),
    ("I*sqrt(sqrt(2)-1)", 1j * Q(2**0.5 - 1)),
    ("sqrt(1-sqrt(2))^3", Q(1 - 2**0.5) ** 3),
    ("sqrt(1+I)*sqrt(-1-I)", Q(1 + 1j) * Q(-1 - 1j)),
    ("(-1+I/10^12)^(1/3)*(-1-I)^(1/3)", (-1 + 1e-12j) ** (1 / 3) * (-1 - 1j) ** (1 / 3)),
    ("(-1-I/10^12)^(1/3)*(-1+I)^(1/3)", (-1 - 1e-12j) ** (1 / 3) * (-1 + 1j) ** (1 / 3)),
    ("(1+2*I)^(2/3)*(-3+4*I)^(2/3)", (1 + 2j) ** (2 / 3) * (-3 + 4j) ** (2 / 3)),
]
SYMBOLIC = ["(-1)^(2/d)", "(-2)^(3/d)", "(-1)^(2/d)*(1+I)^(1/d)", "I*sqrt(1-d)", "I*sqrt(t)"]


def scalar(text: str) -> Scalar:
    return parse_dsl(f"a = Z(0 -> 1, 3); scalar {text}").scalar


def value(expr: sp.Expr, **at: complex) -> complex:
    return complex(sp.N(expr.xreplace({s: sp.sympify(at[str(s)]) for s in expr.free_symbols}), 30))


@pytest.mark.parametrize("text,want", CASES)
def test_constant(text: str, want: complex) -> None:
    assert abs(scalar(text).to_complex() - want) < 1e-12


@pytest.mark.parametrize("text,want", CASES)
def test_weight_and_box_scalar(text: str, want: complex) -> None:
    node = parse_dsl(f"a = Z(0 -> 1, 3) weight{{1: {text}}}").nodes
    box = parse_dsl(f"a = Z(0 -> 1, 3)\nrepeat 2 as b: a\ncopy scalar b: {text}").bang_boxes
    phase = next(iter(node.values())).phase
    copy = next(iter(box.values())).copy_scalar
    assert phase is not None and isinstance(copy, Scalar)
    for s in (phase.weight(1), copy):
        assert abs(s.to_complex() - want) < 1e-12


@pytest.mark.parametrize("text", SYMBOLIC)
def test_symbolic(text: str) -> None:
    expr = scalar(text).to_sympy()
    for d in (2, 3, 5):
        for t in (-2, 1.5 + 1j, -1 - 0.25j):
            want = eval(text.replace("^", "**"), {"I": 1j, "sqrt": Q, "d": d, "t": t})
            assert abs(value(expr, d=d, t=t) - want) < 1e-12


def test_forms_kept() -> None:
    assert str(scalar("I*sqrt(sqrt(2)-1)")) == "sqrt(1 - sqrt(2))"
    assert str(scalar("sqrt(2)*sqrt(1+I)")) == "sqrt(2 + 2*I)"
    assert str(scalar("(1+I)^(2/d)")) == "((1 + I)**2)**(1/d)"


def test_doubled_scalar() -> None:
    doubled = double(parse_dsl("a = G(1 -> 0, 2); scalar sqrt(1+I)")).scalar
    assert abs(doubled.to_complex() - 2**0.5) < 1e-12


ATOMS = {
    "(1+I)": 1 + 1j,
    "(-1+I)": -1 + 1j,
    "(-1-I)": -1 - 1j,
    "(1-2*I)": 1 - 2j,
    "I": 1j,
    "3": 3,
    "(1-sqrt(2))": 1 - 2**0.5,
}


def product(rng: random.Random, depth: int) -> tuple[str, complex]:
    if depth == 0:
        return rng.choice(list(ATOMS.items()))
    if rng.random() < 0.5:
        (a, x), (b, y) = product(rng, depth - 1), product(rng, depth - 1)
        return f"{a}*{b}", x * y
    text, x = product(rng, depth - 1)
    if x.real < 0 and abs(complex(x).imag) < 1e-9 * abs(x):
        x = complex(x.real, 0.0)
    p, q = rng.choice([(1, 2), (-1, 2), (3, 2), (1, 3), (2, 3)])
    return f"({text})^({p}/{q})", complex(x) ** (p / q)


def test_random_products() -> None:
    rng = random.Random(172)
    for _ in range(150):
        text, want = product(rng, 3)
        got = scalar(text)
        assert abs(got.to_complex() - want) < 1e-9 * abs(want), text
        square = got * got
        assert abs(square.to_complex() - want**2) < 1e-9 * abs(want) ** 2, text


def test_sympy_calls() -> None:
    z = sp.sqrt(1 + sp.I) * sp.sqrt(-1 - sp.I)
    t = sp.Symbol("t", complex=True)
    for f in (powsimp, simplify, split_bases):
        assert abs(value(f(z)) - value(z)) < 1e-12
    split = split_bases(((1 + sp.I) * (-1 + 2 * sp.I) * t) ** sp.Rational(1, 2))
    want = cmath.sqrt((1 + 1j) * (-1 + 2j) * (-1 + 1j))
    assert abs(value(split, t=-1 + 1j) - want) < 1e-12


def test_split_bases_of_a_sum() -> None:
    k, x = sp.Symbol("k", integer=True), sp.Symbol("x")
    for body in ((2 * x) ** k, sp.sqrt(x) * sp.sqrt(-x) * k):
        total = sp.Sum(body, (k, 0, 3))
        found = split_bases(total)
        point = {x: sp.Rational(-3, 7) + sp.I}
        assert abs(sp.N((found - total).doit().subs(point))) < 1e-9


def test_split_bases_reads_the_input() -> None:
    x, a = sp.Symbol("x"), sp.Symbol("a", real=True)
    u, v = sp.symbols("u v", negative=True)
    third = sp.Rational(1, 3)
    cases = [
        (sp.sqrt(x) * sp.sqrt(-x), {"x": sp.Rational(-37, 77) + 4 * sp.I / 5}),
        (a**third * (-a) ** (2 * third), {"a": sp.Rational(-265, 119)}),
        (sp.sqrt(a) * sp.sqrt(-a), {"a": sp.Integer(-2)}),
        (sp.sqrt(sp.Mul(u, v, evaluate=False)), {"u": sp.Integer(-2), "v": sp.Integer(-3)}),
        ((1 + sp.sqrt(x) * sp.sqrt(-x)) ** 2, {"x": sp.Integer(-1) + sp.I}),
    ]
    for expr, at in cases:
        for f in (split_bases, powsimp):
            assert abs(value(f(expr), **at) - value(expr, **at)) < 1e-12, (f, expr)


@pytest.mark.parametrize(
    "left,right,equal",
    [
        ("sqrt(I)*(sqrt(2)/2-sqrt(2)*I/2)", "1", True),
        ("sqrt(I)*(sqrt(2)/2-sqrt(2)*I/2)", "I", False),
        ("(-1)^(2/d)", "exp(2*pi*I/d)", True),
        ("(-1)^(2/d)", "1", False),
    ],
)
def test_decide(left: str, right: str, equal: bool) -> None:
    a, b = (parse_dsl(f"a = Z(0 -> 1, d); scalar {s}") for s in (left, right))
    assert (decide_equal(a, b).verdict is EqualityVerdict.EQUAL) is equal


def test_export_binds_an_opaque_scalar() -> None:
    a, b = (parse_dsl(f"a = Z(0 -> 1, d); scalar {s}") for s in ("sqrt(t)*2", "sqrt(4*t)"))
    proof = decide_equal(a, b).proof
    assert isinstance(proof, Theorem)
    source = lean(proof)
    assert "(E d opaque_1)" in source
    assert "(E d)" not in source
