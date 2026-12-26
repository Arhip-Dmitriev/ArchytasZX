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

"""Checks the integer-polynomial paths of ModDelta, _reduce_mod, _linear_form and _integer_slope
against sympy expansion."""

from __future__ import annotations

import math
import random

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import (
    ModDelta,
    _expand,
    _FreeSymbols,
    _integer_slope,
    _integer_terms,
    _linear_form,
    _reduce_mod,
    _terms_expr,
    _xreplace_symbol,
)

A, B, C, E = (sp.Symbol(f"_i{k}", integer=True, nonnegative=True) for k in range(4))
X = sp.Symbol("x")


def reference_reduce(expr: sp.Expr, modulus: int) -> sp.Expr:
    """Each coefficient of the expanded ``expr`` taken into ``(-modulus/2, modulus/2]``."""
    symbols = sorted(expr.free_symbols, key=lambda s: str(s.name))
    out = []
    for monomial, c in sp.Poly(expr, *symbols).terms():
        r = int(c) % modulus
        r = r - modulus if 2 * r > modulus else r
        if r:
            out.append(r * sp.Mul(*(s**e for s, e in zip(symbols, monomial))))
    return sp.expand(sp.Add(*out))


CARRY = A * B + A * C + B * C + A * B * C * E


@pytest.mark.parametrize(
    "expr,modulus",
    [
        (CARRY.xreplace({B: A + C + 1}), 2),
        (3 * A * B - 5 * C + 7, 4),
        ((A + B) ** 3 - A * (B + 2) ** 2, 5),
        (A**2 * B - A * A * B + C, 3),
    ],
)
def test_reduce_mod_matches_expansion(expr: sp.Expr, modulus: int) -> None:
    assert _reduce_mod(expr, modulus) == reference_reduce(expr, modulus)


def test_moddelta_takes_reduced_argument() -> None:
    expr = CARRY.xreplace({B: A + C + 1})
    assert ModDelta(expr, 2).args[0] == reference_reduce(expr, 2)
    assert ModDelta(2 * A - 2 * A + 3, 2) == 0
    assert ModDelta(A - A, 2) == 1


def test_integer_terms_refuses_rationals_and_functions() -> None:
    assert _integer_terms(A / 2 + B) is None
    assert _integer_terms(sp.exp(A) + B) is None
    assert _integer_terms(A**3 * B) == {frozenset({(A, 3), (B, 1)}): 1}


def test_linear_form_and_slope() -> None:
    assert _linear_form(2 * A - B + 3) == {A: 2, B: -1}
    assert _linear_form(A * B + C) is None
    assert _linear_form((A + B) ** 2 - A**2 - B**2 - 2 * A * B + A - C) == {A: 1, B: 0, C: -1}
    assert _integer_slope(CARRY, A) is True
    assert _integer_slope(A * X + B, A) is False
    assert _integer_slope(A / 2 + B, A) is False


def reference_canonical(expr: sp.Expr, modulus: int) -> sp.Expr:
    """The residue of ``+-expr`` ModDelta keeps: both built, a sign-free one first, then the
    least by sort key."""
    candidates = [reference_reduce(expr, modulus), reference_reduce(-expr, modulus)]
    preferred = [c for c in candidates if not c.could_extract_minus_sign()] or candidates
    return min(preferred, key=sp.default_sort_key)


def test_moddelta_sign_choice_is_the_built_one() -> None:
    rng = random.Random(31)
    symbols = [A, B, C, E]
    for _ in range(400):
        expr = sp.Integer(rng.randint(-5, 5))
        for _t in range(rng.randint(1, 6)):
            mono = sp.Mul(
                *(s ** rng.choice((1, 1, 2)) for s in rng.sample(symbols, rng.randint(1, 3)))
            )
            expr += rng.randint(-9, 9) * mono
        if not expr.free_symbols:
            continue
        modulus = rng.choice((2, 3, 4, 5, 6, 8, 12))
        want = reference_canonical(expr, modulus)
        got = ModDelta(expr, modulus)
        if want.free_symbols:
            assert same_tree(got, ModDelta(want, modulus, evaluate=False))
        else:
            assert got == (1 if int(want) % modulus == 0 else 0)


def same_tree(a: sp.Expr, b: sp.Expr) -> bool:
    """Same class, value, hash and arguments in the same order, recursively."""
    if type(a) is not type(b) or a != b or hash(a) != hash(b) or str(a) != str(b):
        return False
    return len(a.args) == len(b.args) and all(same_tree(x, y) for x, y in zip(a.args, b.args))


def test_terms_expr_is_the_flattened_sum() -> None:
    rng = random.Random(41)
    symbols = [A, B, C, E, X, sp.Symbol("d", integer=True, positive=True)]
    for _ in range(400):
        terms = {}
        for _t in range(rng.randint(0, 10)):
            mono = frozenset(
                (s, rng.choice((1, 1, 2, 3))) for s in rng.sample(symbols, rng.randint(0, 4))
            )
            terms[mono] = rng.choice((1, -1, 2, -2, 3, -7))
        want = sp.Add(
            *(
                c * sp.Mul(*(s**e for s, e in sorted(mono, key=lambda item: str(item[0].name))))
                for mono, c in terms.items()
            )
        )
        assert same_tree(_terms_expr(terms), want)


def random_polynomial(rng: random.Random, symbols: list[sp.Symbol]) -> sp.Expr:
    """An expanded integer polynomial of up to six terms in ``symbols``."""
    expr = sp.Integer(rng.randint(-3, 3))
    for _t in range(rng.randint(1, 6)):
        mono = sp.Mul(*(s ** rng.choice((1, 1, 2)) for s in rng.sample(symbols, rng.randint(1, 3))))
        expr += rng.randint(-5, 5) * mono
    return sp.expand(expr)


def test_delta_substitution_is_xreplace() -> None:
    rng = random.Random(53)
    symbols = [A, B, C, E]
    frees = _FreeSymbols()
    for _ in range(300):
        modulus = rng.choice((2, 3, 4, 6))
        factors = [ModDelta(random_polynomial(rng, symbols), modulus) for _f in range(3)]
        product = sp.Mul(*factors, sp.exp(sp.I * sp.pi * A / 3))
        var = rng.choice(symbols)
        value = random_polynomial(rng, [s for s in symbols if s != var])
        got = _xreplace_symbol(product, var, value, frees)
        assert same_tree(got, product.xreplace({var: value}))


def test_fixed_expand_is_sympy_expand() -> None:
    rng = random.Random(59)
    symbols = [A, B, C, E]
    for _ in range(200):
        deltas = [ModDelta(random_polynomial(rng, symbols), 2) for _f in range(3)]
        for expr in (
            sp.Mul(*deltas),
            deltas[0] ** 2 * deltas[1] - 3 * deltas[2] * A,
            deltas[0] * (deltas[1] + 1),
            sp.exp(sp.I * sp.pi * (A + B) / 2) * deltas[0],
        ):
            assert same_tree(_expand(expr), sp.expand(expr))


def test_radix_split_of_a_large_concrete_modulus_walks_its_divisors() -> None:
    from archytaszx.algebra.scalar import _radix_moduli, _radix_split_concrete

    big = 30**6
    ranges = {A: sp.Integer(30**5), B: sp.Integer(30)}
    split = _radix_split_concrete(30 * A + B, big, ranges)
    assert split == ModDelta(B, 30) * ModDelta(A, 30**5)
    assert _radix_split_concrete(A + B, big, ranges) is None
    d = sp.Symbol("d", positive=True, integer=True)
    assert _radix_moduli(12 * d) == [d, 2 * d, 3 * d, 4 * d, 6 * d, 12, 6, 4, 3, 2]


def _units_by_search(x: sp.Expr, y: sp.Expr, modulus: int) -> bool:
    for unit in range(1, modulus):
        if math.gcd(unit, modulus) == 1:
            coefficients = sp.Poly(sp.expand(x - unit * y), A, B).coeffs()
            if all(int(c) % modulus == 0 for c in coefficients):
                return True
    return False


def test_unit_multiple_solves_the_congruences_a_search_would() -> None:
    from archytaszx.algebra.scalar import _unit_multiple

    rng = random.Random(83)
    for _ in range(300):
        modulus = rng.randint(2, 40)
        ys = [rng.randint(-50, 50) for _k in range(3)]
        unit = rng.randint(0, 50)
        xs = [unit * c + (rng.random() < 0.2) for c in ys] if rng.random() < 0.6 else ys[::-1]
        x, y = xs[0] * A + xs[1] * B + xs[2], ys[0] * A + ys[1] * B + ys[2]
        assert _unit_multiple(x, y, (A, B), modulus) == _units_by_search(x, y, modulus)
    assert _unit_multiple(A / 2, B, (A, B), 4) is None


def test_implied_and_carried_deltas_at_a_large_modulus() -> None:
    from archytaszx.algebra.scalar import _carried_frequency, _implies

    big = 3**30
    assert _implies(ModDelta(2 * A + 4 * B, 3 * big), ModDelta(A + 2 * B, big))
    assert not _implies(ModDelta(A + B, 3 * big), ModDelta(A + 2 * B, big))
    found = _carried_frequency(ModDelta(A + 2 * B, big), (A + 2 * B) / big)
    assert found == (A + 2 * B, big)
    assert _carried_frequency(ModDelta(A + 2 * B, big), (A + B) / big) is None
    other = sp.Symbol("other", integer=True)
    assert _carried_frequency(ModDelta(A + other, big), A / big) is None
    half = ModDelta(A / 2 + B / 2, 5**20)
    assert _carried_frequency(half, (3 * A + 3 * B) / 5**20) == (3 * A + 3 * B, 5**20)


def test_poly_coeffs_is_poly_coeffs_without_the_dense_form() -> None:
    from archytaszx.algebra.scalar import poly_coeffs

    d = sp.Symbol("d", positive=True)
    w = sp.Function("g")(X)
    for expr, gens in (
        ((d + 1) / d * w * A + 3 * A * B - sp.sqrt(2) * B + d, (w, A, B)),
        (A / (d + 1) + A / (d - 1) + sp.I * B / 2, (A, B)),
        (sp.Integer(0) * A, (A,)),
    ):
        assert [sp.srepr(c) for c in poly_coeffs(expr, gens)] == [
            sp.srepr(c) for c in sp.Poly(expr, *gens).coeffs()
        ]
    many = [sp.Symbol(f"_i{k}", integer=True) for k in range(1100)]
    assert poly_coeffs(sp.Add(*many) / d + 7, tuple(many)) == [1 / d] * 1100 + [7]


def test_monomial_ratio_is_the_cancelled_quotient() -> None:
    """_ratio of two plain monomials is sp.cancel of their quotient (qudit_toric_family
    symbolic-d deltas); a symbolic ModDelta built twice gives the same object."""
    from archytaszx.algebra.scalar import ModDelta, _ratio

    d, e = sp.symbols("d e", positive=True, integer=True)
    i, k = sp.symbols("_i0 _k1", integer=True, nonnegative=True)
    rng = random.Random(2)

    def mono() -> sp.Expr:
        m = sp.Rational(rng.randint(-12, 12) or 1, rng.randint(1, 6))
        for s in (d, e, i, k):
            if rng.random() < 0.5:
                m *= s ** rng.randint(1, 3)
        return m

    for _ in range(500):
        a, m = mono(), mono()
        assert _ratio(a, m) == sp.cancel(a / m)
    assert _ratio(i + d, d) == sp.cancel((i + d) / d)
    assert ModDelta(i + d * k, d**2) is ModDelta(i + d * k, d**2)


def test_bit_echelon_matches_sympy_path(monkeypatch: pytest.MonkeyPatch) -> None:
    """_parity_echelon on bit-polynomial rows gives the same term through _bit_echelon as
    through the sympy expansion path."""
    from archytaszx.algebra import scalar

    bits = sp.symbols("_b0:6", integer=True, nonnegative=True)
    ranges = {b: sp.Integer(2) for b in bits}
    rng = random.Random(7)

    def row() -> sp.Expr:
        out = sp.Integer(rng.randint(0, 1))
        for _ in range(rng.randint(2, 4)):
            m = sp.Integer(rng.choice([1, 1, -1, 2, 3]))
            for b in rng.sample(bits, rng.randint(1, 2)):
                m *= b ** rng.randint(1, 2)
            out += m
        return out

    for _ in range(60):
        rows = [row() for _ in range(rng.randint(2, 4))]
        rows.append(bits[0] * bits[1] + bits[2])
        term = sp.Mul(*(ModDelta(r, 2) for r in rows))
        fast = scalar._parity_echelon(term, ranges)
        with monkeypatch.context() as m:
            m.setattr(scalar, "_bit_echelon", lambda _rows: None)
            slow = scalar._parity_echelon(term, ranges)
        assert fast == slow
