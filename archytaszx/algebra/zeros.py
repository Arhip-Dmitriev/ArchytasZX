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

"""Whether an expression can be 0 where its symbols' assumptions hold."""

from __future__ import annotations

import math
from typing import TYPE_CHECKING

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp
from archytaszx.algebra.phase import INDEX, INDEX2

if TYPE_CHECKING:
    from archytaszx.algebra.scalar import Scalar

__all__ = ["can_vanish"]


def _rational(poly: sp.Poly) -> bool:
    """Whether the coefficients of ``poly`` are rational numbers."""
    return bool(poly.domain.is_ZZ or poly.domain.is_QQ)


def _factors(base: sp.Expr) -> list[sp.Expr]:
    """The factors of ``base`` that can be 0 where its symbols' assumptions hold."""
    if base.is_zero:
        return [sp.Integer(0)]
    if base.is_zero is False:
        return []
    try:
        parts = [sp.sympify(f) for f, _ in sp.factor_list(sp.together(base).as_numer_denom()[0])[1]]
    except (sp.PolynomialError, NotImplementedError):
        parts = [base]
    out = []
    for f in parts:
        if f.is_zero is False:
            continue
        found = f.free_symbols
        if len(found) == 1:
            (x,) = found
            if x.is_integer and f.is_polynomial(x):
                poly = sp.Poly(f, x)
                if _rational(poly) and not any(_allowed(x, r) for r in poly.ground_roots()):
                    continue
            zeros = _exponential_zeros(f, x) if x.is_integer and x.is_nonnegative else None
            if zeros is not None:
                out += [x - z for z in zeros]
                continue
        out.append(-f if f.could_extract_minus_sign() else f)
    return out


def can_vanish(scalar: Scalar) -> bool:
    """Whether ``scalar`` can be 0 where its symbols' assumptions hold."""
    value = scalar.to_sympy()
    if value.is_zero is None and not value.free_symbols:
        return value.equals(0) is not False
    return bool(_factors(value))


_ZERO_SEARCH = 32


def _exponential_zeros(e: sp.Expr, x: sp.Symbol) -> list[int] | None:
    """The zeros of a sum of terms ``c b^x`` over the integers ``x`` at least 0, None when the
    form is another or no term outgrows the others."""
    terms = []
    for term in sp.Add.make_args(sp.expand(e)):
        ratio = powsimp(sp.expand(term.xreplace({x: x + 1}) / term, power_exp=True))
        first = term.subs(x, 0)
        if ratio.free_symbols or first.free_symbols:
            return None
        terms.append((abs(complex(ratio)), abs(complex(first))))
    terms.sort(reverse=True)
    (growth, size), rest = terms[0], terms[1:]
    if not all(0 < b < math.inf for b, _ in terms):
        return None
    for low in range(_ZERO_SEARCH):
        if size * growth**low > sum(c * b**low for b, c in rest) * (1 + 1e-9):
            values = [sp.expand_complex(e.subs(x, v)) for v in range(low)]
            return [v for v, value in enumerate(values) if value.equals(0) is not False]
    return None


def _allowed(x: sp.Symbol, value: sp.Expr) -> bool:
    """Whether ``value`` is an integer meeting ``x``'s assumptions."""
    return bool(value.is_Integer) and not (
        ((x.is_positive or x in (INDEX, INDEX2)) and value <= 0) or (x.is_nonnegative and value < 0)
    )
