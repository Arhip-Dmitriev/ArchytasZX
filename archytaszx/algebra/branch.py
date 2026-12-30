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
are not. :func:`conjugate` takes a conjugate into a power by the same reading of arguments.
"""

from __future__ import annotations

import functools
from collections.abc import Callable
from fractions import Fraction
from typing import cast

import mpmath as mp  # type: ignore[import-untyped]
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

_DIGITS = 60
_EXACT = sp.Float("1e-35")
_MAX_ROOT_ORDER = 1 << 24
_ROUNDS = 4
_MAX_TERMS = 1 << 10
_POLAR = (sp.re, sp.im, sp.arg, sp.Abs, sp.atan, sp.atan2)


_MAX_EXPONENT_DIGITS = 10_000
"""The most digits before the point of an exponent that :func:`numeric` evaluates."""


def _exponent_digits(expr: sp.Expr) -> int:
    """The digits before the point of the largest ``|w log b|`` over the powers ``b^w`` of the
    constant ``expr`` with ``w`` not rational; 0 when none is above 100. Raises ValueError past
    `_MAX_EXPONENT_DIGITS`."""
    size = sp.Integer(0)
    for power in sp.sympify(expr).atoms(sp.Pow, sp.exp):
        base, exponent = power.as_base_exp()
        if exponent.is_Rational or power.free_symbols:
            continue
        found = sp.N(abs(exponent), 5)
        if base is not sp.E:
            found *= 1 + abs(sp.N(sp.log(base), 5))
        if found.is_Float and found > size:
            size = found
    if size <= 100:
        return 0
    digits = int(sp.log(size, 10).evalf(5)) + 2
    if digits > _MAX_EXPONENT_DIGITS:
        raise ValueError(f"an exponent of {digits} digits has no numeric value here")
    return digits


def numeric(expr: sp.Expr, digits: int, *, maxn: int = 100, strict: bool = False) -> sp.Expr:
    """``sp.N(expr, digits)``, with the digits of the largest exponent added to the precision."""
    more = _exponent_digits(expr)
    limit = max(maxn, digits + 40) + more if more else maxn
    return sp.N(expr, digits + more, maxn=limit, strict=strict)


def to_complex(expr: sp.Expr) -> complex:
    """The constant ``expr`` as a Python complex, by :func:`numeric` past an exponent of 100."""
    return complex(numeric(expr, 17) if _exponent_digits(expr) else expr)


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
        z = numeric(value, _DIGITS, strict=True)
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
                value = numeric(number, _DIGITS, strict=True)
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


_POWER_BITS = 1 << 17
"""The largest size of a ``b^c`` that :func:`_held_powers` lets sympy write out for ``b^(c x)``."""


def _bits(value: sp.Rational) -> int:
    """The bit size of the larger of numerator and denominator."""
    return max(abs(int(value.p)), int(value.q)).bit_length()


def _open_angles(expr: sp.Expr) -> tuple[sp.Expr, dict[sp.Expr, sp.Expr]]:
    """``expr`` with each integer symbol in the exponent of an ``exp`` with ``I`` as a real one,
    in all of a sum that binds it, and the way back. ``sympy.powsimp`` reads
    ``exp(r pi I m)`` as ``exp(pi I m)^r``, a power of -1 for an odd ``m``."""
    angles = [e for e in expr.atoms(sp.exp) if e.args[0].has(sp.I)]
    whole = {s for e in angles for s in e.args[0].free_symbols if s.is_integer}
    if not whole:
        return expr, {}
    signs = ("positive", "negative", "nonnegative", "nonpositive", "nonzero")
    real = {
        s: sp.Dummy(str(s), real=True, **{k: True for k in signs if getattr(s, f"is_{k}")})
        for s in whole
    }

    def opened(node: sp.Basic) -> sp.Basic:
        if isinstance(node, sp.exp) and node.args[0].has(sp.I):
            return node.xreplace(real)
        if not node.args or not node.has(sp.exp):
            return node
        if isinstance(node, sp.concrete.expr_with_limits.ExprWithLimits):
            node = node.xreplace({x: real[x] for x in node.bound_symbols if x in real})
        return node.func(*(opened(a) for a in node.args))

    return cast(sp.Expr, opened(expr)), {dummy: symbol for symbol, dummy in real.items()}


def _held(expr: sp.Expr, rewrite: Callable[[sp.Expr], sp.Expr]) -> sp.Expr:
    """:func:`_held_powers` with the angles of ``expr`` open (:func:`_open_angles`)."""
    opened, back = _open_angles(expr)
    if not back:
        return _held_powers(expr, rewrite)
    found = _held_powers(opened, rewrite)
    return expr if found == opened else cast(sp.Expr, found.xreplace(back))


def _held_powers(expr: sp.Expr, rewrite: Callable[[sp.Expr], sp.Expr]) -> sp.Expr:
    """``rewrite(expr)``, with the rational bases of powers ``b^(c x)`` whose ``b^c`` is above
    `_POWER_BITS` held as symbols; ``expr`` itself when the result holds such a ``b^c``."""
    held: dict[sp.Expr, sp.Dummy] = {}
    powers = expr.atoms(sp.Pow)
    for power in powers:
        base, exponent = power.args
        if not base.is_Rational or exponent.is_Rational or abs(base) == 1:
            continue
        steps = max(abs(t.as_coeff_Mul()[0]) for t in sp.Add.make_args(exponent))
        if steps.is_Rational and steps * (_bits(base) - 1) > _POWER_BITS:
            held[base] = sp.Dummy(positive=bool(base > 0), negative=bool(base < 0))
    if not held:
        return rewrite(expr)
    symbols = {p: held[p.args[0]] ** p.args[1] for p in powers if p.args[0] in held}
    back = {symbol: base for base, symbol in held.items()}
    found = rewrite(expr.xreplace(symbols))
    for power in found.atoms(sp.Pow):
        base, exponent = power.args
        written = base in back and exponent.is_Rational
        if written and abs(exponent) * _bits(back[base]) > _POWER_BITS:
            return expr
    return cast(sp.Expr, found.xreplace(back))


def _sympy_powsimp(term: sp.Expr, *, force: bool = False) -> sp.Expr:
    """``sympy.powsimp`` by :func:`_held`."""
    return _held(term, lambda e: cast(sp.Expr, sp.powsimp(e, force=force)))


@functools.lru_cache(maxsize=1 << 16)
def _combined(term: sp.Expr) -> sp.Expr:
    """``sympy.powsimp(term, force=True)`` times the root of unity that makes it equal to
    ``term``; the powers stay apart when that root is not shown."""
    if not _branched(term):
        return cast(sp.Expr, _sympy_powsimp(term, force=True))
    current = term
    for _ in range(_ROUNDS):
        merged = _sympy_powsimp(current, force=True)
        turns = _excess(current, merged)
        if turns is None:
            break
        if turns == 0:
            return cast(sp.Expr, merged)
        turned = merged * sp.exp(2 * sp.pi * sp.I * turns)
        if turned == current:
            return cast(sp.Expr, turned)
        current = turned
    apart = _sympy_powsimp(term)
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


def agrees(found: sp.Expr, expr: sp.Expr) -> bool:
    """Whether two constants agree to 40 digits."""
    try:
        gap = abs(numeric(found - expr, _DIGITS))
        return bool(gap < sp.Float("1e-40") * (1 + abs(numeric(expr, _DIGITS))))
    except (TypeError, ValueError):
        return False


class _Roots:
    """Expressions rewritten as rational functions of the roots they hold: ``b^(m p/q)`` as
    ``g^p`` for a symbol ``g`` standing for ``b^(m/q)``, and a symbol ``b`` with a root as
    ``g^q``; sums and other non-integer powers are symbols too."""

    def __init__(self, *exprs: sp.Expr) -> None:
        self.orders: dict[tuple[sp.Expr, sp.Expr], int] = {}
        self.symbols: dict[sp.Expr, sp.Dummy] = {}
        for expr in exprs:
            for power in expr.atoms(sp.Pow):
                if not _principal(power.base, power.exp):
                    number, rest = power.exp.as_coeff_Mul(rational=True)
                    key = (power.base, rest)
                    self.orders[key] = sp.ilcm(self.orders.get(key, 1), number.q)

    def _symbol(self, value: sp.Expr) -> sp.Dummy:
        return self.symbols.setdefault(value, sp.Dummy("root"))

    def encode(self, expr: sp.Expr) -> sp.Expr:
        """``expr`` in the root symbols."""
        order = self.orders.get((expr, sp.Integer(1)), 1) if expr.is_Symbol else 1
        if order != 1:
            return self._symbol(expr ** sp.Rational(1, order)) ** order
        if isinstance(expr, sp.Sum):
            return self._symbol(expr)
        if expr.is_Pow and not _principal(expr.base, expr.exp):
            number, rest = expr.exp.as_coeff_Mul(rational=True)
            order = self.orders[(expr.base, rest)]
            return self._symbol(expr.base ** (rest / order)) ** (number * order)
        if not expr.args:
            return expr
        return cast(sp.Expr, expr.func(*(self.encode(a) for a in expr.args)))

    def decode(self, expr: sp.Expr) -> sp.Expr:
        """``expr`` with each root symbol replaced by its root."""
        return cast(sp.Expr, expr.xreplace({g: root for root, g in self.symbols.items()}))


def simplify(expr: sp.Expr) -> sp.Expr:
    """``sympy.simplify(expr)``; for a constant with an off-axis root (:func:`_off_axis_root`)
    only where the values agree to 40 digits, else ``sympy.expand(expr)``; for a symbolic
    ``expr`` with a root of a base not known to be nonnegative only where both are the same
    rational function of their roots (:class:`_Roots`), else that function simplified."""
    expr = sp.sympify(expr)
    if not expr.free_symbols:
        found = _held(expr, sp.simplify)
        if not _off_axis_root(expr) or agrees(found, expr):
            return cast(sp.Expr, found)
        return cast(sp.Expr, sp.expand(expr))
    found = _held(expr, sp.simplify)
    if all(_principal(p.base, p.exp) for p in expr.atoms(sp.Pow)):
        return cast(sp.Expr, found)
    roots = _Roots(expr, found)
    encoded = roots.encode(expr)
    if sp.cancel(sp.together(roots.encode(found) - encoded)) == 0:
        return cast(sp.Expr, found)
    return roots.decode(_held(encoded, sp.simplify))


def radsimp(expr: sp.Expr) -> sp.Expr:
    """``sympy.radsimp(expr)``; with a non-integer power of a base not known to be nonnegative
    only where the values agree to 40 digits, else ``expr``."""
    expr = sp.sympify(expr)
    if all(_principal(p.base, p.exp) for p in expr.atoms(sp.Pow)):
        return _held(expr, sp.radsimp)
    if not expr.free_symbols:
        found = sp.radsimp(expr)
        if agrees(found, expr):
            return cast(sp.Expr, found)
    return expr


class UnsettledBranch(ValueError):
    """A power whose base is not shown to lie on or off the negative real axis."""


def _summed(value: sp.Expr) -> sp.Expr:
    """The constant ``value`` with its sums written out when they have at most
    :data:`_MAX_TERMS` terms together."""
    terms = 1
    for total in value.atoms(sp.Sum):
        for _index, low, high in total.limits:
            if not (low.is_Integer and high.is_Integer):
                return value
            terms *= max(int(high - low) + 1, 1)
    return cast(sp.Expr, value.doit()) if value.has(sp.Sum) and terms <= _MAX_TERMS else value


def settle_sums(expr: sp.Expr) -> sp.Expr:
    """``expr`` with the sums in ``b`` of each ``(... b^e ...)^f`` written out as numbers, ``f``
    not an integer and ``e`` neither an integer nor in ``(-1, 1)``; raises
    :class:`UnsettledBranch` for a sum there with a free symbol or more than
    :data:`_MAX_TERMS` terms."""
    if not expr.args or not expr.has(sp.Sum):
        return expr

    def factor(node: sp.Expr) -> sp.Expr:
        if node.is_Mul:
            return cast(sp.Expr, node.func(*(factor(a) for a in node.args)))
        if not node.is_Pow or _principal(node.base, node.exp) or not node.base.has(sp.Sum):
            return settle_sums(node)
        base = factor(node.base)
        if not (node.exp.is_Rational and abs(node.exp) < 1):
            base = _summed(base)
            if base.has(sp.Sum):
                raise UnsettledBranch(
                    f"a root of {node} is not settled: a sum there needs constant terms, at most "
                    f"{_MAX_TERMS} of them"
                )
        return cast(sp.Expr, sp.Pow(base, node.exp, evaluate=base != node.base))

    if expr.is_Pow and not _principal(expr.base, expr.exp):
        base = factor(expr.base)
        return expr if base == expr.base else cast(sp.Expr, sp.Pow(base, expr.exp))
    args = tuple(settle_sums(a) if isinstance(a, sp.Expr) else a for a in expr.args)
    return expr if args == expr.args else cast(sp.Expr, expr.func(*args))


def _on_negative_axis(base: sp.Expr) -> bool | None:
    """Whether ``base`` is negative (True), or off the negative real axis (False); None when
    neither is shown. sympy's assumptions are not read for a base holding a power like
    ``(-2)^(d/2)``, which sympy calls imaginary at every integer ``d``."""
    if not base.free_symbols:
        log = _number_log(_summed(base))
        if log is not None:
            with mp.workdps(_DIGITS):
                return bool(log.imag == +mp.pi)
    if any(p.exp.free_symbols and not _principal(p.base, p.exp) for p in base.atoms(sp.Pow)):
        return None
    if base.is_nonpositive is not None:
        return bool(base.is_nonpositive)
    if sp.re(base).is_positive or sp.im(base).is_zero is False:
        return False
    return None


def conjugate(expr: sp.Expr) -> sp.Expr:
    """``sympy.conjugate(expr)``, by :func:`conjugate_powers` when that is in polar form or
    leaves the conjugate of a constant power."""
    found = sp.conjugate(expr)
    held = any(c.args[0].is_Pow and not c.free_symbols for c in found.atoms(sp.conjugate))
    return conjugate_powers(expr) if held or found.has(*_POLAR) else cast(sp.Expr, found)


def replaced(expr: sp.Expr, replace: Callable[[sp.Expr], sp.Expr]) -> sp.Expr:
    """``replace(expr)`` for a substitution ``replace``; when that is in polar form, with each
    conjugate in ``expr`` retaken by :func:`conjugate` from its substituted argument."""
    found = replace(expr)
    return retaken(expr, replace) if found.has(*_POLAR) else found


def retaken(expr: sp.Expr, replace: Callable[[sp.Expr], sp.Expr]) -> sp.Expr:
    """``replace(expr)``, each conjugate in ``expr`` retaken by :func:`conjugate` from its
    substituted argument."""
    holes: dict[sp.Expr, sp.Dummy] = {}

    def cut(node: sp.Expr) -> sp.Expr:
        if isinstance(node, sp.conjugate):
            return holes.setdefault(node, sp.Dummy("conjugate"))
        if not node.args or not node.has(sp.conjugate):
            return node
        return cast(sp.Expr, node.func(*(cut(a) for a in node.args)))

    staged = replace(cut(expr))
    return cast(
        sp.Expr,
        staged.xreplace({h: conjugate(retaken(c.args[0], replace)) for c, h in holes.items()}),
    )


def conjugate_powers(expr: sp.Expr) -> sp.Expr:
    """The complex conjugate of ``expr`` taken into its powers: ``conj(b)^conj(e)`` for ``b^e``
    off the negative real axis, ``(-b)^conj(e) exp(-pi i conj(e))`` on it; raises
    :class:`UnsettledBranch` when the side of ``b`` is not shown."""
    if expr.is_Add or expr.is_Mul or isinstance(expr, sp.exp):
        return cast(sp.Expr, expr.func(*(conjugate_powers(a) for a in expr.args)))
    if isinstance(expr, sp.Sum):
        return cast(sp.Expr, expr.func(conjugate_powers(expr.function), *expr.limits))
    if not expr.is_Pow:
        return cast(sp.Expr, sp.conjugate(expr))
    base, exponent = expr.as_base_exp()
    turned = conjugate_powers(exponent)
    if _principal(base, exponent):
        return cast(sp.Expr, conjugate_powers(base) ** turned)
    negative = _on_negative_axis(base)
    if negative is None:
        whole = sp.conjugate(expr)
        if isinstance(whole, sp.conjugate):
            return cast(sp.Expr, whole)
        raise UnsettledBranch(
            f"the conjugate of {expr} is not settled: {base} is not shown to lie on or off the "
            "negative real axis"
        )
    if negative:
        return cast(sp.Expr, (-base) ** turned * sp.exp(-sp.pi * sp.I * turned))
    return cast(sp.Expr, conjugate_powers(base) ** turned)
