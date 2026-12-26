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

"""The ranges of a general box with as many copies as a count written as a formula."""

from __future__ import annotations

import re
from collections.abc import Collection

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.links import Range
from archytaszx.diagram.ranges import RangeError
from archytaszx.repl.parser import (
    ParseError,
    _Const,
    _Expr,
    _Name,
    _Neg,
    _Num,
    _parse_expr,
    _Pow,
    _Prod,
    _Sum,
)
from archytaszx.repl.rangetext import read_range

_MAX_POWER = 4
_MAX_EXPONENT = 64


class _NoRange(Exception):
    """A count without a range, with its obstacle."""


def _value(node: _Expr) -> sp.Expr:
    if isinstance(node, _Num):
        return sp.Integer(node.value)
    if isinstance(node, _Name | _Const):
        return sp.Symbol(node.name, integer=True, nonnegative=True)
    if isinstance(node, _Neg):
        return -_value(node.arg)
    if isinstance(node, _Sum):
        return sp.Add(*((-1 if negated else 1) * _value(term) for negated, term in node.terms))
    if isinstance(node, _Prod):
        return sp.Mul(*(_value(f) ** (-1 if divided else 1) for divided, f in node.factors))
    if isinstance(node, _Pow):
        base, exponent = _value(node.base), _value(node.exponent)
        if exponent.is_Integer and abs(exponent) > _MAX_EXPONENT:
            raise _NoRange("the power is too large")
        out = base**exponent
        power = out.as_base_exp()[1]
        if not base.is_Integer and power.is_Integer and abs(power) > _MAX_POWER:
            raise _NoRange(f"a power above {_MAX_POWER} has no short range")
        return out
    raise _NoRange("it is not built from numbers, counts, +, -, *, / and ^")


def _linear(expr: sp.Expr) -> bool:
    """``expr`` is linear in its names with integer coefficients."""
    names = sorted(expr.free_symbols, key=str)
    if not expr.is_polynomial(*names):
        return False
    poly = sp.Poly(expr, *names) if names else None
    return bool(expr.is_Integer if poly is None else poly.total_degree() <= 1 and poly.domain.is_ZZ)


def _text(expr: sp.Expr) -> str:
    """``expr`` as program text, positive terms first."""
    terms = sorted(
        sp.Add.make_args(expr), key=lambda t: (t.could_extract_minus_sign(), t.is_number, str(t))
    )
    out: str = "+".join(str(t) for t in terms).replace("+-", "-")
    return out.replace("**", "^").replace(" ", "")


class _Writer:
    """The ranges of one product, index names handed out in order."""

    def __init__(self, taken: Collection[str]) -> None:
        self.taken = set(taken)
        self.signed: list[str] = []

    def index(self, choices: str) -> str:
        names: list[str] = [*choices, *(f"{choices[0]}{i}" for i in range(len(self.taken) + 1))]
        name = next(n for n in names if n not in self.taken)
        self.taken.add(name)
        return name

    def signs(self, expr: sp.Expr) -> None:
        if any(c < 0 for c in expr.as_coefficients_dict().values()):
            self.signed = list(dict.fromkeys([*self.signed, _text(expr)]))

    def below(self, expr: sp.Expr) -> str:
        """One index with ``expr`` values."""
        self.signs(expr)
        name = self.index("ijkl")
        less = [(s, c) for s, c in expr.as_coefficients_dict().items() if c < 0]
        more = expr - sum(s * c for s, c in less)
        if less and all(s != 1 for s, _ in less) and more != 0:
            return f"{_text(sum(-c * s for s, c in less))}<={name}<{_text(more)}"
        return f"{name}<{_text(expr)}"

    def word(self, base: sp.Expr, length: sp.Expr) -> str:
        """One word index with ``base^length`` values."""
        if not (base.is_Symbol or base.is_Integer):
            raise _NoRange(f"the base {_text(base)} of a power is a number or one name")
        if not _linear(length):
            raise _NoRange(f"the exponent {_text(length)} is not linear in the counts")
        self.signs(length)
        size = _text(length)
        return f"{self.index('wuv')} in {_text(base)}^{size if size.isalnum() else f'({size})'}"

    def product(self, expr: sp.Expr) -> str:
        """The ranges of a product of linear factors and powers."""
        if expr.is_zero:
            return self.below(expr)
        scale, rest = sp.factor(expr).as_coeff_Mul()
        linear: list[sp.Expr] = []
        words: list[tuple[sp.Expr, sp.Expr]] = []
        for factor in sp.Mul.make_args(rest):
            base, exponent = factor.as_base_exp()
            if factor == 1:
                continue
            if exponent.is_Integer and _linear(base) and 0 < exponent <= _MAX_POWER:
                linear += [base] * int(exponent)
            elif factor.is_Add:
                raise _NoRange("a sum with a product or a power in it")
            elif exponent.is_number:
                raise _NoRange(f"{_text(factor)} is no product of linear counts")
            else:
                words.append((base, exponent))
        parts: list[str] = []
        if scale.q > 1:
            parts.append(self.chain(linear, scale.q))
        if scale.p < 0:
            raise _NoRange("it is negative")
        if scale.p > 1:
            if linear:
                linear[0] = sp.expand(scale.p * linear[0])
            else:
                linear.append(sp.Integer(scale.p))
        linear.sort(key=lambda e: (len(e.free_symbols), len(str(e)), str(e)))
        parts += [self.below(factor) for factor in linear]
        parts += [self.word(*word) for word in words]
        return ", ".join(parts)

    def chain(self, linear: list[sp.Expr], divisor: int) -> str:
        """``i<j<n`` for ``n*(n-1)/2``, ``i<j<k<n`` for ``n*(n-1)*(n-2)/6``; its factors leave
        ``linear``."""
        size = {2: 2, 6: 3}.get(divisor, 0)
        for top in linear:
            run = [sp.expand(top - i) for i in range(size)]
            if size and all(linear.count(step) for step in run):
                for step in run:
                    linear.remove(step)
                names = [self.index("ijkl") for _ in run]
                if size == 2 and top.as_coeff_Add()[0] == 1:
                    return f"{names[0]}<={names[1]}<{_text(top - 1)}"
                self.signs(run[-1])
                return f"{'<'.join(names)}<{_text(top)}"
        raise _NoRange(f"a division by {divisor} is not always a whole number")


def _terms(expr: sp.Expr, taken: Collection[str]) -> list[str]:
    """The ranges of each term of a sum of products."""
    out = []
    for term in sp.Add.make_args(sp.expand(expr)):
        if term.could_extract_minus_sign():
            raise _NoRange("a product or a power in a difference")
        out.append(_Writer(taken).product(term))
    return out


def range_hint(text: str) -> str:
    """The end of a refusal: the range with ``text`` copies, or what rules one out."""
    names = set(re.findall(r"[^\W\d]\w*", text)) - {"literal"}
    writer = _Writer(names)
    try:
        try:
            expr = _value(_parse_expr(text, "multiplicity"))
        except ParseError:
            if "//" not in text and "%" not in text:
                return ""
            found = f"{writer.index('jikl')}<{text.strip()}"
        else:
            if expr.is_number and not (expr.is_Integer and expr >= 0):
                raise _NoRange("a count is a whole number, 0 or more")
            quotient = sp.together(expr)
            top, bottom = quotient.as_numer_denom()
            if bottom.is_Integer and bottom > 1 and _linear(top):
                bound = _text(top) if top.is_Symbol else f"({_text(top)})"
                name = writer.index("jikl")
                whole = f"{name}<{bound}//{bottom}"
                read_range(whole, Range(), names)
                return f"; the range 'repeat {whole}' has this count rounded down"
            if bottom.free_symbols:
                raise _NoRange("a division by a count is not always a whole number")
            if expr.is_Add and sp.factor(expr).is_Add and not _linear(sp.expand(expr)):
                each = _terms(expr, names)
                for item in each:
                    read_range(item, Range(), names)
                listed = " and ".join(f"'repeat {item}'" for item in each)
                return f"; as one range for each term: {listed}"
            found = writer.product(expr)
        read_range(found, Range(), names)
    except _NoRange as exc:
        return f"; no range to name for it: {exc}"
    except RangeError:
        return ""
    signed = " or ".join(writer.signed)
    note = f" (no copies where {signed} is negative)" if signed else ""
    return f"; the range 'repeat {found}' has this count{note}"


__all__ = ["range_hint"]
