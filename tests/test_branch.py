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

from archytaszx.algebra.branch import conjugate_powers, powsimp, radsimp, simplify, split_bases
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar, ScalarGrammarError
from archytaszx.diagram.mixed import double
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.kernel import Theorem, lean
from archytaszx.semantics.lean_chainnode import export_chain_node
from archytaszx.semantics.lean_refute import _close_scalar, _close_weights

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


CONJUGATES = [
    ("(1+2*I)^(2/3)", (1 + 2j) ** (2 / 3)),
    ("(-3+4*I)^(1/5)*sqrt(3)", (-3 + 4j) ** 0.2 * 3**0.5),
    ("(-1-I/10^12)^(2/3)", (-1 - 1e-12j) ** (2 / 3)),
    ("(-8)^(1/3)", (-8 + 0j) ** (1 / 3)),
    ("(1-sqrt(2))^(1/3)", (1 - 2**0.5 + 0j) ** (1 / 3)),
    ("sqrt(1+sqrt(1+2*I))", Q(1 + Q(1 + 2j))),
    ("(1+2*I)^I", (1 + 2j) ** 1j),
    ("(-2)^(I/3)", (-2 + 0j) ** (1j / 3)),
]


@pytest.mark.parametrize("text,want", CONJUGATES)
def test_conjugate_of_a_root(text: str, want: complex) -> None:
    found = scalar(text)
    assert abs(found.conjugate().to_complex() - want.conjugate()) < 1e-12
    assert abs(Scalar(conjugate_powers(found.to_sympy())).to_complex() - want.conjugate()) < 1e-12
    doubled = double(parse_dsl(f"a = G(1 -> 0, 2); scalar {text}")).scalar
    assert abs(doubled.to_complex() - abs(want) ** 2) < 1e-12


def test_conjugate_of_a_symbolic_root() -> None:
    d = Dim("d").to_sympy()
    for base in (1 - d, 2 + sp.I * d, sp.I * d - 1):
        found = Scalar(base ** sp.Rational(1, 3)).conjugate().to_sympy()
        for k in (2, 3, 5):
            want = value(base, d=k) ** (1 / 3)
            assert abs(value(found, d=k) - want.conjugate()) < 1e-12
    x, y = sp.symbols("x y", real=True)
    kept = Scalar(sp.sqrt(x + sp.I * y)).conjugate().to_sympy()
    assert kept == sp.conjugate(sp.sqrt(x + sp.I * y))
    for at in ({"x": -1, "y": 0}, {"x": -1, "y": -1}):
        assert abs(value(kept, **at) - Q(complex(at["x"], at["y"])).conjugate()) < 1e-12


def test_conjugate_refused_where_the_side_is_open() -> None:
    j, k = (sp.Symbol(f"_k{i}", integer=True, nonnegative=True) for i in range(2))
    total = sp.Sum(sp.I * j, (j, 0, 63), (k, 0, 63))
    with pytest.raises(ScalarGrammarError, match="negative real axis"):
        Scalar(sp.sqrt(total)).conjugate()


@pytest.mark.parametrize("text", ["sqrt((-2)^(d/2))", "sqrt((1-sqrt(2))^(d/2))"])
def test_conjugate_refused_over_a_half_integer_power(text: str) -> None:
    with pytest.raises(ScalarGrammarError, match="negative real axis"):
        scalar(text).conjugate()


def test_conjugate_at_a_value() -> None:
    root = Scalar(sp.sqrt(Scalar.symbol("t").to_sympy())).conjugate()
    at = root.substitute({"t": Scalar(1 + 2 * sp.I)})
    assert abs(at.to_complex() - Q(1 + 2j).conjugate()) < 1e-12


def summed(rng: random.Random) -> tuple[Scalar, complex]:
    """A root of a sum of roots over an index, times a root."""
    size, z, w = rng.randint(2, 4), *(rng.choice(list(ATOMS.values())) for _ in range(2))
    p, q = (rng.choice([(1, 2), (-1, 2), (1, 3), (2, 3)]) for _ in range(2))
    a, b = (sp.nsimplify(v) if v != 1 - 2**0.5 else 1 - sp.sqrt(2) for v in (z, w))
    inner = Scalar.index_sum(
        Dim(size), lambda k: Scalar((a + k.to_sympy() * sp.I) ** sp.Rational(*p) * b)
    )
    total = sum((z + 1j * k) ** (p[0] / p[1]) * w for k in range(size))
    want = complex(total) ** (q[0] / q[1]) * complex(w) ** 0.5
    return Scalar(inner.to_sympy() ** sp.Rational(*q) * sp.sqrt(b)), want


def test_random_sums() -> None:
    rng = random.Random(174)
    for _ in range(25):
        found, want = summed(rng)
        for got, ref in (
            (found, want),
            (found.conjugate(), want.conjugate()),
            (found.simplify(), want),
        ):
            assert abs(got.to_complex() - ref) < 1e-9 * abs(want), found


def test_radsimp_and_simplify_keep_the_value() -> None:
    a, b = sp.sqrt(1 + sp.I), sp.sqrt(-1 - sp.I)
    for e in (1 / (a + sp.I * a), sp.sqrt((-1 - sp.I) * (1 - sp.sqrt(2))) * b, a / (a + b)):
        for f in (radsimp, simplify):
            assert abs(value(f(e)) - value(e)) < 1e-12
    t = sp.Symbol("t", complex=True)
    for x in (t ** sp.Rational(-3, 2), 1 / sp.sqrt(t ** sp.Rational(3, 2))):
        for at in (sp.Rational(1, 3) - 3 * sp.I, sp.Integer(-2)):
            assert abs(value(radsimp(x), t=at) - value(x, t=at)) < 1e-12


def test_simplify_with_roots_of_symbols() -> None:
    t, d = sp.Symbol("t", complex=True), sp.Symbol("d", integer=True, positive=True)
    ratio = (d - 1) * (1 - t) ** sp.Rational(3, 2) * sp.sqrt(d - 1) / sp.sqrt(sp.I * t)
    for x in (ratio * sp.sqrt(1 - d), sp.sqrt(t) * sp.sqrt(-t), sp.sqrt(1 - t) * sp.sqrt(t - 1)):
        for at in (sp.Rational(-13, 10) + sp.I / 3, sp.Rational(1, 3) - 3 * sp.I, sp.Integer(-2)):
            assert abs(value(simplify(x), t=at, d=3) - value(x, t=at, d=3)) < 1e-9
    r = sp.sqrt(t)
    assert simplify((t + r) / (r * (1 + r))) == 1


def test_a_refutation_keeps_the_diagram_scalar() -> None:
    text = "exp(-2*pi*I/3)*(-1-I)^(1/2)/((-1-I)^(1/2)+2*(1+I)^(-1/2))"
    diagram = parse_dsl(f"a = Z(0 -> 1, 3); scalar {text}")
    want = diagram.scalar.to_complex()
    _close_scalar(diagram)
    assert abs(diagram.scalar.to_complex() - want) < 1e-12


def test_a_refutation_keeps_a_weight() -> None:
    text = "1/(exp(-2*pi*I/3)+(-1+I)^(1/2)*exp(-2*pi*I/3)/(-1-I)^(1/2))"
    diagram = parse_dsl(f"a = Z(0 -> 1, literal 2) weight{{1: {text}}}")

    def weight() -> complex:
        (node,) = diagram.nodes.values()
        assert node.phase is not None
        return node.phase.weights()[1].to_complex()

    want = weight()
    _close_weights(diagram)
    assert abs(weight() - want) < 1e-12


UNLIKE_ONE = "I/(1+(-1-I)^(1/2)*(1+I)^(1/2))"
"""(-1 + 2i)/5, which sympy.simplify takes to 1."""

START = """dim d
count n
a = Z(1 -> 1, d)
b = Z(1 -> 1, d)
repeat n as c: a, b
chain c: b.out0 -> b.in0
inputs b.in0, a.in0
outputs a.out0, b.out0
scalar """

GOAL = """dim d
count n
a = Z(1 -> 1, d)
b = Z(1 -> 1, d)
repeat n as c: b
inputs a.in0, b.in0
outputs b.out0, a.out0
scalar """


def test_the_chain_node_theorem_needs_scalar_one() -> None:
    one = "(1+I)^(1/2)*(1-I)^(1/2)/2^(1/2)"
    assert export_chain_node(parse_dsl(START + one), parse_dsl(GOAL + one)) is not None
    assert export_chain_node(parse_dsl(START + UNLIKE_ONE), parse_dsl(GOAL + UNLIKE_ONE)) is None


def test_a_nested_root_of_a_sum() -> None:
    k = sp.Symbol("_k0", integer=True, nonnegative=True)
    turn = sp.exp(2 * sp.pi * sp.I * k / 3)

    def nested(total: sp.Expr) -> sp.Expr:
        inner = sp.Pow(total, sp.Rational(3, 2), evaluate=False)
        return sp.Pow(inner, sp.Rational(1, 2), evaluate=False)

    for tiny in (0, sp.I / 10**12, -sp.I / 10**12, sp.I):
        total = sp.Sum(turn - 1 + tiny, (k, 0, 3))
        found = Scalar(nested(total))
        want = cmath.sqrt(value(total.doit()) ** 1.5)
        assert abs(found.to_complex() - want) < 1e-9
        assert abs(found.conjugate().to_complex() - want.conjugate()) < 1e-9
    d = sp.Symbol("d", integer=True, positive=True)
    for total in (sp.Sum(-turn, (k, 0, d - 1)), sp.Sum(turn - 1, (k, 0, 5000))):
        with pytest.raises(ScalarGrammarError, match="is not settled"):
            Scalar(nested(total))
        Scalar(sp.sqrt(total))
