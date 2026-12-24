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

"""Combining the powers of a product on the principal branch.

``x^e = exp(e log x)`` with ``-pi < arg x <= pi``. The steps ``x^e y^e -> (x y)^e`` and
``x^(c t) -> (x^c)^t`` of ``sympy.powsimp(force=True)`` hold up to a factor
``exp(2 pi i k e)``, ``k`` an integer read from the arguments of the bases. :func:`powsimp`
multiplies by that factor when the arguments are known, and leaves the powers apart when they
are not.
"""

from __future__ import annotations

import functools
from fractions import Fraction
from typing import cast

import mpmath as mp  # type: ignore[import-untyped]
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

_DIGITS = 60
_EXACT = sp.Float("1e-35")
_MAX_ROOT_ORDER = 1 << 24
_ROUNDS = 4


def _principal(base: sp.Expr, exponent: sp.Expr) -> bool:
    """Whether ``base^exponent`` follows the laws of exponents whatever the branch."""
    return bool(exponent.is_integer or base.is_nonnegative or base is sp.E)


def _branched(term: sp.Expr) -> bool:
    """Whether combining the powers of ``term`` can leave the principal branch: a factor is a
    non-integer power of a base not known to be nonnegative, one constant power of -1 apart."""
    signs = 0
    for factor in sp.Mul.make_args(term):
        if factor.is_Add:
            if any(_branched(t) for t in factor.args):
                return True
            continue
        base, exponent = factor.as_base_exp()
        if _principal(base, exponent):
            continue
        if base == -1 and exponent.is_Rational and not signs:
            signs = 1
            continue
        return True
    return False


@functools.lru_cache(maxsize=1 << 14)
def _number_log(value: sp.Expr) -> mp.mpc | None:
    """The principal logarithm of a constant, None when it vanishes or its side of the negative
    axis is not settled."""
    try:
        z = sp.N(value, _DIGITS, strict=True)
        re, im = z.as_real_imag()
        if not (re.is_Float or re.is_Rational) or not (im.is_Float or im.is_Rational):
            return None
    except (sp.core.evalf.PrecisionExhausted, TypeError, ValueError, ZeroDivisionError):
        return None
    if re == 0 and im == 0:
        return None
    if re < 0 and abs(im) < _EXACT * abs(re):
        if value.is_real is not True and sp.expand_complex(value).as_real_imag()[1] != 0:
            return None
        im = sp.Integer(0)
    with mp.workdps(_DIGITS):
        return mp.log(mp.mpc(mp.mpf(re._to_mpmath(200)), mp.mpf(im._to_mpmath(200))))


class _Log:
    """A logarithm of a product of powers, modulo ``2 pi i``: a constant part by symbolic
    monomial and the total exponent of each base whose logarithm is not a known constant."""

    def __init__(self, term: sp.Expr) -> None:
        self.constant: dict[sp.Expr, mp.mpc] = {}
        self.size = mp.mpf(1)
        self.exponents: dict[sp.Expr, sp.Expr] = {}
        self.known = True
        for factor in sp.Mul.make_args(term):
            self._power(*factor.as_base_exp())
        for base in [b for b in self.exponents if b.is_Mul or b.is_Pow or isinstance(b, sp.exp)]:
            total = sp.expand(self.exponents[base])
            if total.is_integer:
                del self.exponents[base]
                self._power(base, total)

    def _constant(self, exponent: sp.Expr, log: mp.mpc) -> None:
        """Add ``exponent * log``."""
        for term in sp.Add.make_args(sp.expand(exponent)):
            number, monomial = term.as_independent(*term.free_symbols, as_Add=False)
            try:
                value = sp.N(number, _DIGITS, strict=True)
                re, im = (mp.mpf(x._to_mpmath(200)) for x in value.as_real_imag())
            except (sp.core.evalf.PrecisionExhausted, AttributeError, TypeError, ValueError):
                self.known = False
                return
            step = mp.mpc(re, im) * log
            self.size += abs(step)
            self.constant[monomial] = self.constant.get(monomial, mp.mpc(0)) + step

    def _atom(self, base: sp.Expr, exponent: sp.Expr) -> None:
        """Add ``exponent * log(base)`` for a symbolic ``base``, its positive rational content
        apart."""
        content, rest = base.primitive() if base.is_Add else (sp.Integer(1), base)
        if content != 1:
            self._constant(exponent, _number_log(content))
        self.exponents[rest] = self.exponents.get(rest, sp.Integer(0)) + exponent

    def _power(self, base: sp.Expr, exponent: sp.Expr) -> None:
        """Add ``exponent * log(base)``, factor by factor where that is exact."""
        if base is sp.E:
            self._constant(exponent, mp.mpc(1))
            return
        whole = exponent.is_integer
        if not base.free_symbols:
            log = _number_log(base)
            if log is not None:
                self._constant(exponent, log)
                return
        if base.is_Mul:
            self._product(base, exponent, bool(whole))
            return
        inner, power = base.as_base_exp()
        near = power.is_Rational and -1 < power < 1
        if power != 1 and (whole or near or inner.is_nonnegative and power.is_real):
            self._power(inner, sp.expand(exponent * power))
        elif base.free_symbols and base.is_nonnegative:
            self._atom(base, exponent)
        elif base.free_symbols and base.is_nonpositive:
            self._constant(exponent, mp.mpc(0, mp.pi))
            self._atom(-base, exponent)
        else:
            self._atom(base, exponent)

    def _product(self, base: sp.Expr, exponent: sp.Expr, whole: bool) -> None:
        """Add ``exponent * log(base)`` for a product ``base``: its nonnegative factors apart,
        the signs of the nonpositive ones and the constants together."""
        number, unknown = sp.Integer(1), []
        for factor in base.args:
            if whole or factor.is_nonnegative:
                self._power(factor, exponent)
            elif not factor.free_symbols:
                number = number * factor
            elif factor.is_nonpositive:
                number = -number
                self._atom(-factor, exponent)
            else:
                unknown.append(factor)
        if number.is_Rational and number != 0:
            self._power(abs(number), exponent)
            number = sp.sign(number)
        if number == 1 and len(unknown) == 1:
            self._power(unknown[0], exponent)
        elif unknown or _number_log(number) is None:
            self._atom(sp.Mul(number, *unknown), exponent)
        elif number != 1:
            self._power(number, exponent)


def _excess(left: sp.Expr, right: sp.Expr) -> sp.Expr | None:
    """``t`` with ``left = right exp(2 pi i t)``, None when no such ``t`` is shown."""
    if left == right:
        return sp.Integer(0)
    with mp.workdps(_DIGITS):
        a, b = _Log(left), _Log(right)
        if not (a.known and b.known):
            return None
        for base in {**a.exponents, **b.exponents}:
            if sp.expand(a.exponents.get(base, 0) - b.exponents.get(base, 0)) != 0:
                return None
        turns: sp.Expr = sp.Integer(0)
        close = mp.mpf(10) ** -35 * (a.size + b.size)
        if close > mp.mpf(10) ** -15:
            return None
        for monomial in {**a.constant, **b.constant}:
            gap = a.constant.get(monomial, mp.mpc(0)) - b.constant.get(monomial, mp.mpc(0))
            turn = gap.imag / (2 * mp.pi)
            sign, man, power, _bits = turn._mpf_
            exact = Fraction((-1) ** sign * int(man)) * Fraction(2) ** int(power)
            near = exact.limit_denominator(_MAX_ROOT_ORDER)
            if (
                abs(gap.real) > close
                or abs(turn - mp.mpf(near.numerator) / near.denominator) > close
            ):
                return None
            if near.denominator == 1 and monomial.is_integer:
                continue
            turns += sp.Rational(near.numerator, near.denominator) * monomial
    return turns


@functools.lru_cache(maxsize=1 << 16)
def _combined(term: sp.Expr) -> sp.Expr:
    """``sympy.powsimp(term, force=True)`` times the root of unity that makes it equal to
    ``term``; the powers stay apart when that root is not shown."""
    if not _branched(term):
        return cast(sp.Expr, sp.powsimp(term, force=True))
    current = term
    for _ in range(_ROUNDS):
        merged = sp.powsimp(current, force=True)
        turns = _excess(current, merged)
        if turns is None:
            break
        if turns == 0:
            return cast(sp.Expr, merged)
        turned = merged * sp.exp(2 * sp.pi * sp.I * turns)
        if turned == current:
            return cast(sp.Expr, turned)
        current = turned
    apart = sp.powsimp(term)
    return cast(sp.Expr, apart if _excess(term, apart) == 0 else term)


def powsimp(expr: sp.Expr) -> sp.Expr:
    """The powers of each term of ``expr`` combined (:func:`_combined`), and those of the product
    a sum collapses to."""
    if not expr.is_Add:
        return _combined(expr)
    out = sp.Add(*(powsimp(term) for term in expr.args))
    return out if out.is_Add else _combined(out)


def split_bases(expr: sp.Expr) -> sp.Expr:
    """``expr`` with the power of each product written as a product of powers, where that is
    shown to keep its value."""
    split = sp.expand_power_base(expr, force=True)
    settled = not any(
        isinstance(t, sp.Expr) and _branched(t)
        for e in (expr, split)
        for t in sp.preorder_traversal(e)
    )
    if settled or _excess(expr, split) == 0:
        return cast(sp.Expr, split)
    split = sp.expand_power_base(expr)
    return cast(sp.Expr, split if _excess(expr, split) == 0 else expr)


def _off_axis_root(expr: sp.Expr) -> bool:
    """Whether ``expr`` holds a non-integer power of a base known to be neither positive nor
    negative; ``sympy.simplify`` can put ``sqrt(z) sqrt(-z)`` on the wrong branch for one."""
    return any(
        not p.exp.is_integer
        and p.base is not sp.E
        and p.base.is_positive is False
        and not p.base.is_nonpositive
        for p in expr.atoms(sp.Pow)
    )


def simplify(expr: sp.Expr) -> sp.Expr:
    """``sympy.simplify(expr)``; with an off-axis root (:func:`_off_axis_root`) only where the
    values agree to 40 digits, else ``sympy.expand(expr)``."""
    expr = sp.sympify(expr)
    if not _off_axis_root(expr):
        return cast(sp.Expr, sp.simplify(expr))
    if not expr.free_symbols:
        found = sp.simplify(expr)
        try:
            gap = abs(sp.N(found - expr, _DIGITS))
            if gap < sp.Float("1e-40") * (1 + abs(sp.N(expr, _DIGITS))):
                return cast(sp.Expr, found)
        except TypeError:
            pass
    return cast(sp.Expr, sp.expand(expr))
