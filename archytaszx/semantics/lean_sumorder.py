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
"""lean_sumorder: the two entries of a path-sum refutation over a root of unity of large order, as
their nonzero terms alone (``refute_resT``)."""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from fractions import Fraction

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import Cyclo
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_scalar import Om

PRIMES = 4
"""Primes tried for a residue of the two scaled entries that differs."""
TERMS_SIMP = (
    "tv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono_nil, add_zero, mul_one"
)
"""The lemmas that write a sum of terms as a sum of powers."""
Row = list[tuple[int, int]]
"""The nonzero coefficients of a sum of powers of the root, each with its exponent."""


def _folded(value: Cyclo) -> dict[int, Fraction]:
    """The nonzero coefficients of ``value`` with ``zeta^(n/2) = -1`` used for an even order n."""
    half = value.n // 2 if value.n % 2 == 0 else value.n
    out: dict[int, Fraction] = {}
    for e, v in value.c.items():
        out[e % half] = out.get(e % half, Fraction(0)) + (v if e < half else -v)
    return {e: v for e, v in out.items() if v}


def sparse_rows(values: Sequence[Cyclo], m: int) -> tuple[Fraction, list[Row]]:
    """The positive rational ``c`` and, for each value, the integers ``f_e != 0`` with
    ``c value = sum f_e zeta_m^e``, by exponent, without a common factor."""
    rows = [_folded(value.lift(m)) for value in values]
    entries = [v for row in rows for v in row.values()]
    if not entries:
        raise NetUnsupported("both sides are zero")
    low = math.lcm(*(v.denominator for v in entries))
    scale = Fraction(low, math.gcd(*(int(v * low) for v in entries)))
    return scale, [[(int(v * scale), e) for e, v in sorted(row.items())] for row in rows]


def sparse_prime(rows: Sequence[Row], terms: Sequence[Row], m: int) -> tuple[int, int, list[int]]:
    """A prime, an element of order ``m`` and the residues of the sums ``terms``, the products
    with ``rows`` different modulo it; raises NetUnsupported when they agree at the first
    :data:`PRIMES`."""
    from archytaszx.semantics.lean_refute import _primes

    for p, w in itertools.islice(_primes(m), PRIMES):
        res = [sum(c * pow(w, e, p) for c, e in side) % p for side in terms]
        ends = [
            sum(c * pow(w, e, p) for c, e in row) * r % p for row, r in zip(rows, res, strict=True)
        ]
        if ends[0] != ends[1]:
            return p, w, res
    raise NetUnsupported("the two entries agree")


def row_value(row: Row, m: int) -> sp.Expr:
    """The sum ``row`` with each power of ``zeta_m`` over the root of its own order."""
    terms = []
    for c, e in row:
        g = math.gcd(e, m) if e else m
        terms.append(c * Om(sp.Integer(m // g)) ** (e // g) if g < m else sp.Integer(c))
    return sp.Add(*terms)


def own_orders(expr: sp.Expr) -> sp.Expr:
    """``expr`` with each power of a root of unity over the root of the power's own order."""

    def own(base: sp.Expr, e: sp.Expr) -> sp.Expr:
        q = int(base.args[0])
        g = math.gcd(int(e), q)
        return Om(sp.Integer(q // g)) ** (int(e) // g) if g < q else sp.Integer(1)

    return expr.replace(
        lambda x: x.is_Pow and isinstance(x.base, Om) and x.exp.is_Integer and x.exp > 0,
        lambda x: own(x.base, x.exp),
    )


def row_goal(sides: Sequence[sp.Expr], m: int) -> list[str]:
    """The proof of a goal ``lhs = tv (om m) [] row`` from ``key``, the equation of ``sides``:
    each root of a smaller order a power of ``om m`` in both (``om_sub``)."""
    orders = sorted({int(r.args[0]) for side in sides for r in side.atoms(Om)} - {m})
    subs = ", ".join(f"om_sub {m} {q} {m // q} (by norm_num) (by norm_num)" for q in orders)
    return [
        *([f"    simp only [{subs}] at key ⊢"] if orders else []),
        f"    simp only [{TERMS_SIMP}]",
        "    push_cast",
        "    linear_combination key",
    ]


def row_text(row: Row) -> str:
    """The Lean ``Terms`` of ``row``."""
    return "[" + ", ".join(f"({c}, {e}, [])" for c, e in row) + "]"


__all__ = ["own_orders", "row_goal", "row_text", "row_value", "sparse_prime", "sparse_rows"]
