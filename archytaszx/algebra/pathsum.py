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

"""Path sums over Boolean variables: cyclotomic constants, multilinear phase polynomials, the
reduction rules [Elim], [HH] and [omega], and the canonical form of a reduced sum.

A :class:`PathSum` denotes ``E(i) = c * sqrt(2)^k * [constraints(i) = 0] * Sum_{y in Z_2^m}
exp(2 pi i P(i, y))`` over its boundary variables ``i`` and path variables ``y``. ``P`` is a
:class:`PhasePoly`, a multilinear polynomial with coefficients in Q/Z (turns); every constraint
is a polynomial over F_2, a set of monomials read as their XOR. Python integers and Fractions,
long XOR lifts and substitutions over integer numpy arrays of bitmask monomials; no sum is ever
enumerated.
"""

from __future__ import annotations

import math
import weakref
from bisect import bisect_left
from collections import Counter
from collections.abc import Callable, Collection, Hashable, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from typing import Any, cast

Mono = frozenset[int]
F2Poly = frozenset[Mono]
EMPTY: Mono = frozenset()
QMono = tuple[tuple[int, int], ...]
"""A monomial over Z_p: sorted (variable, exponent) pairs, every exponent in 1 .. p-1."""


class PathSumError(Exception):
    """Base class for every error raised by the path-sum modules."""


class PathSumUnsupported(PathSumError):
    """A diagram or a sum outside the class the path-sum calculus covers."""


# -- cyclotomic constants -----------------------------------------------------------------------


def _poly_divmod(num: list[int], den: list[int]) -> tuple[list[int], list[int]]:
    """Integer polynomial division by a monic ``den``, coefficient lists lowest degree first."""
    num = list(num)
    q = [0] * max(1, len(num) - len(den) + 1)
    for i in range(len(num) - len(den), -1, -1):
        c = num[i + len(den) - 1]
        q[i] = c
        if c:
            for j, dc in enumerate(den):
                num[i + j] -= c * dc
    return q, num[: len(den) - 1]


@lru_cache(maxsize=256)
def cyclotomic(n: int) -> tuple[int, ...]:
    """The coefficients of the n-th cyclotomic polynomial, lowest degree first."""
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly, rest = _poly_divmod(poly, list(cyclotomic(d)))
            if any(rest):
                raise PathSumError(f"cyclotomic({n}): inexact division by Phi_{d}")
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


@lru_cache(maxsize=256)
def _primes(n: int) -> tuple[int, ...]:
    """The distinct primes dividing ``n``, increasing."""
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return (*out, n) if n > 1 else tuple(out)


def _radical(n: int) -> int:
    """The product of the distinct primes dividing ``n``."""
    return math.prod(_primes(n))


def _prime_coordinates(
    primes: tuple[int, ...], terms: Mapping[int, Fraction]
) -> dict[tuple[int, ...], Fraction]:
    """The nonzero coordinates of ``sum v zeta_r^e`` (r the product of ``primes``) over the
    basis of tuples ``(j_p)``, ``j_p < p - 1``: ``e`` read as ``(e mod p)`` per prime, each
    ``p - 1`` replaced by minus the sum of ``0 .. p - 2``."""
    out: dict[tuple[int, ...], Fraction] = {}
    for e, v in terms.items():
        options = [
            ((e % p, 1),) if e % p != p - 1 else tuple((j, -1) for j in range(p - 1))
            for p in primes
        ]
        for combo in product(*options):
            key = tuple(j for j, _s in combo)
            w = v * math.prod(s for _j, s in combo)
            s = out.get(key, Fraction(0)) + w
            if s:
                out[key] = s
            else:
                out.pop(key, None)
    return out


@lru_cache(maxsize=4096)
def _mu_over_phi(o: int) -> Fraction:
    """mu(o) / phi(o)."""
    mu, phi, m, p = 1, 1, o, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return Fraction(0)
            mu, phi = -mu, phi * (p - 1)
        p += 1
    if m > 1:
        mu, phi = -mu, phi * (m - 1)
    return Fraction(mu, phi)


class Cyclo:
    """An element of Q(zeta_n) as rational coefficients over zeta_n^0 .. zeta_n^(n-1)."""

    __slots__ = ("_zero", "c", "n")

    def __init__(self, n: int, c: Mapping[int, Fraction] | None = None) -> None:
        """Build from exponent -> coefficient, exponents taken mod ``n``."""
        self.n = n
        self._zero: bool | None = None
        self.c: dict[int, Fraction] = {}
        for e, v in (c or {}).items():
            k = e % n
            s = self.c.get(k, Fraction(0)) + v
            if s:
                self.c[k] = s
            else:
                self.c.pop(k, None)

    @staticmethod
    def rational(v: Fraction | int) -> Cyclo:
        """The rational ``v``."""
        return Cyclo(1, {0: Fraction(v)})

    @staticmethod
    def root(turns: Fraction) -> Cyclo:
        """``exp(2 pi i turns)``."""
        t = Fraction(turns) % 1
        return Cyclo(t.denominator, {t.numerator: Fraction(1)})

    def lift(self, m: int) -> Cyclo:
        """The same number over zeta_m, ``m`` a multiple of ``n``."""
        f = m // self.n
        return Cyclo(m, {e * f: v for e, v in self.c.items()})

    def _common(self, other: Cyclo) -> tuple[Cyclo, Cyclo]:
        m = self.n * other.n // math.gcd(self.n, other.n)
        return self.lift(m), other.lift(m)

    def __add__(self, other: Cyclo) -> Cyclo:
        a, b = self._common(other)
        out = dict(a.c)
        for e, v in b.c.items():
            out[e] = out.get(e, Fraction(0)) + v
        return Cyclo(a.n, out)

    def __neg__(self) -> Cyclo:
        return Cyclo(self.n, {e: -v for e, v in self.c.items()})

    def __sub__(self, other: Cyclo) -> Cyclo:
        return self + (-other)

    def __mul__(self, other: Cyclo) -> Cyclo:
        a, b = self._common(other)
        out: dict[int, Fraction] = {}
        for e1, v1 in a.c.items():
            for e2, v2 in b.c.items():
                k = (e1 + e2) % a.n
                out[k] = out.get(k, Fraction(0)) + v1 * v2
        return Cyclo(a.n, out)

    def scale(self, v: Fraction | int) -> Cyclo:
        """This number times the rational ``v``."""
        return Cyclo(self.n, {e: x * v for e, x in self.c.items()})

    def conj(self) -> Cyclo:
        """The complex conjugate."""
        return Cyclo(self.n, {-e: v for e, v in self.c.items()})

    def inverse(self) -> Cyclo:
        """The inverse of this nonzero number: a root of unity apart, ``x`` over the powers of
        the least ``zeta_m`` that carries the rest, solving ``rest * x = 1`` by Gaussian
        elimination."""
        first = min(self.c, default=0)
        step = math.gcd(self.n, *(e - first for e in self.c))
        if first or step > 1:
            rest = Cyclo(self.n // step, {(e - first) // step: v for e, v in self.c.items()})
            return rest.inverse() * Cyclo.root(Fraction(-first, self.n))
        deg = len(cyclotomic(self.n)) - 1
        cols = [(self * Cyclo(self.n, {i: Fraction(1)})).reduced() for i in range(deg)]
        rows = [[cols[i][r] for i in range(deg)] + [Fraction(int(r == 0))] for r in range(deg)]
        for c in range(deg):
            p = next((r for r in range(c, deg) if rows[r][c]), None)
            if p is None:
                raise PathSumError("the inverse of zero")
            rows[c], rows[p] = rows[p], rows[c]
            lead = rows[c][c]
            rows[c] = [x / lead for x in rows[c]]
            for r in range(deg):
                if r != c and rows[r][c]:
                    f = rows[r][c]
                    rows[r] = [x - f * y for x, y in zip(rows[r], rows[c], strict=True)]
        return Cyclo(self.n, {i: rows[i][deg] for i in range(deg)})

    def reduced(self, m: int | None = None) -> tuple[Fraction, ...]:
        """The coefficients over zeta_m^0 .. zeta_m^(phi(m)-1) modulo Phi_m."""
        x = self if m is None else self.lift(m)
        phi = cyclotomic(x.n)
        deg = len(phi) - 1
        poly = [Fraction(0)] * max(x.n, deg)
        for e, v in x.c.items():
            poly[e] += v
        for i in range(len(poly) - 1, deg - 1, -1):
            c = poly[i]
            if c:
                for j, p in enumerate(phi):
                    poly[i - deg + j] -= c * p
        return tuple(poly[:deg])

    def sparse_reduced(self) -> dict[int, dict[tuple[int, ...], Fraction]]:
        """The nonzero coordinates over the basis zeta_n^s times the prime-coordinate basis of
        Q(zeta_r) (r the radical of n, 0 <= s < n / r; see :func:`_prime_coordinates`): per s,
        the exponents e = q (n / r) + s read as zeta_r^q."""
        primes = _primes(self.n)
        m = self.n // math.prod(primes)
        groups: dict[int, dict[int, Fraction]] = {}
        for e, v in self.c.items():
            groups.setdefault(e % m, {})[e // m] = v
        out = {}
        for s, g in groups.items():
            red = _prime_coordinates(primes, g)
            if red:
                out[s] = red
        return out

    @property
    def is_zero(self) -> bool:
        """Whether this number is zero, computed once."""
        if self._zero is None:
            self._zero = not self.sparse_reduced()
        return self._zero

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Cyclo):
            return NotImplemented
        a, b = self._common(other)
        return a.sparse_reduced() == b.sparse_reduced()

    def __hash__(self) -> int:
        """Hash of the normalised trace sum_e c_e mu(o_e) / phi(o_e), o_e the order of zeta_n^e."""
        total = Fraction(0)
        for e, v in self.c.items():
            total += v * _mu_over_phi(self.n // math.gcd(self.n, e))
        return hash(total)

    def to_complex(self) -> complex:
        """The value as a complex float."""
        import cmath

        return sum(
            (float(v) * cmath.exp(2j * math.pi * e / self.n) for e, v in self.c.items()),
            complex(0),
        )

    def __repr__(self) -> str:
        return f"Cyclo({self.n}, {dict(sorted(self.c.items()))})"


SQRT2 = Cyclo(8, {1: Fraction(1), 7: Fraction(1)})
"""sqrt(2) = zeta_8 + zeta_8^-1."""

GAUSS_TERMS = 1 << 20
"""Most terms of the product of the quadratic Gauss sums that write a square root, and the
largest prime under one."""


@lru_cache(maxsize=64)
def _root_sum(r: int) -> Cyclo:
    """``sqrt(r)``, ``r`` squarefree: the product of its odd primes' quadratic Gauss sums and
    :data:`SQRT2` for an even ``r``; PathSumUnsupported above ``GAUSS_TERMS`` terms."""
    if math.prod(max(p - 1, 1) for p in _primes(r)) > GAUSS_TERMS:
        raise PathSumUnsupported(f"the Gauss sums of sqrt({r}) are too long")
    out = Cyclo.rational(1)
    for p in _primes(r):
        if p == 2:
            continue
        g = Cyclo(
            p,
            {a: Fraction(1 if pow(a, (p - 1) // 2, p) == 1 else -1) for a in range(1, p)},
        )
        if p % 4 == 3:
            g = g * Cyclo.root(Fraction(-1, 4))
        out = out * g
    return out if r % 2 else out * SQRT2


class Surd(Cyclo):
    """``q exp(2 pi i t) sqrt(r)`` for a rational ``q > 0`` and a squarefree ``r > 1``, written
    over roots of unity only when its terms are read."""

    __slots__ = ("_sum", "q", "r", "t")

    def __init__(self, q: Fraction, t: Fraction, r: int) -> None:
        """Hold ``q``, ``t`` modulo 1 and ``r``."""
        self.q, self.t, self.r = q, t % 1, r
        self._sum: Cyclo | None = None

    @staticmethod
    def of(q: Fraction, t: Fraction, r: int) -> Cyclo:
        """``q exp(2 pi i t) sqrt(r)`` for a rational ``q`` and a squarefree ``r``."""
        if q < 0:
            q, t = -q, t + Fraction(1, 2)
        if r == 1 or not q:
            return Cyclo.root(t).scale(q)
        return Surd(q, t, r)

    def _written(self) -> Cyclo:
        """This number over roots of unity."""
        if self._sum is None:
            root = _root_sum(self.r)
            self._sum = (root * Cyclo.root(self.t) if self.t else root).scale(self.q)
        return self._sum

    @property
    def n(self) -> int:  # type: ignore[override]
        """The order of the roots of unity it is written over."""
        odd = [p for p in _primes(self.r) if p > 2]
        level = 4 if any(p % 4 == 3 for p in odd) else 1
        return math.lcm(self.t.denominator, level, 1 if self.r % 2 else 8, *odd)

    @property
    def c(self) -> dict[int, Fraction]:  # type: ignore[override]
        """Its coefficients over ``zeta_n^0 .. zeta_n^(n-1)``."""
        return self._written().c

    def __reduce__(self) -> tuple[Any, ...]:
        return Surd, (self.q, self.t, self.r)

    def __mul__(self, other: Cyclo) -> Cyclo:
        if isinstance(other, Surd):
            g = math.gcd(self.r, other.r)
            q = self.q * other.q * g
            return Surd.of(q, self.t + other.t, self.r * other.r // (g * g))
        if len(other.c) == 1:
            ((e, v),) = other.c.items()
            return Surd.of(self.q * v, self.t + Fraction(e, other.n), self.r)
        return self._written() * other

    __rmul__ = __mul__

    def __add__(self, other: Cyclo) -> Cyclo:
        if not isinstance(other, Surd):
            return self._written() + other
        if other.r == self.r and (other.t - self.t) % Fraction(1, 2) == 0:
            sign = 1 if other.t == self.t else -1
            return Surd.of(self.q + sign * other.q, self.t, self.r)
        return self._written() + other._written()

    __radd__ = __add__

    def __neg__(self) -> Cyclo:
        return self.scale(-1)

    def scale(self, v: Fraction | int) -> Cyclo:
        """This number times the rational ``v``."""
        return Surd.of(self.q * v, self.t, self.r)

    def conj(self) -> Cyclo:
        """The complex conjugate."""
        return Surd(self.q, -self.t, self.r)

    def inverse(self) -> Cyclo:
        """The inverse."""
        return Surd(1 / (self.q * self.r), -self.t, self.r)

    @property
    def is_zero(self) -> bool:
        """False."""
        return False

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Surd):
            return (self.q, self.t, self.r) == (other.q, other.t, other.r)
        if not isinstance(other, Cyclo):
            return NotImplemented
        if len(other.c) < 2:
            return False
        if len(other.c) ** 2 > self.n:
            return Cyclo.__eq__(self, other)
        if other * other.conj() != Cyclo.rational(self.q**2 * self.r):
            return False
        turned = other * Cyclo.root(-self.t)
        return turned == turned.conj() and turned.to_complex().real > 0

    def __hash__(self) -> int:
        return hash(Fraction(0)) if self.t % Fraction(1, 2) == 0 else Cyclo.__hash__(self)

    def to_complex(self) -> complex:
        """The value as a complex float."""
        import cmath

        return cmath.exp(2j * math.pi * float(self.t)) * (float(self.q) * math.sqrt(self.r))

    def __repr__(self) -> str:
        return f"Surd({self.q}, {self.t}, {self.r})"


def with_sqrt2(c: Cyclo, k: int) -> Cyclo:
    """``c * sqrt(2)^k`` as one cyclotomic number."""
    out = c
    if k % 2:
        out = out * (Surd(Fraction(1), Fraction(0), 2) if isinstance(out, Surd) else SQRT2)
        k -= 1
    half = k // 2
    return out.scale(Fraction(2) ** half)


def _sqrt_integer(n: int) -> tuple[Cyclo, int]:
    """sqrt(n) as (cyclotomic number, power of sqrt 2), the odd part under the root a
    :class:`Surd`; PathSumUnsupported when a prime above `GAUSS_TERMS` is left under it."""
    q, r, m, p = 1, 1, n, 2
    while m > 1:
        if p > GAUSS_TERMS:
            raise PathSumUnsupported(f"the Gauss sums of sqrt({n}) are too long")
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        q *= p ** (e // 2)
        r *= p ** (e % 2)
        p += 1
    return Surd.of(Fraction(q), Fraction(0), r if r % 2 else r // 2), 1 - r % 2


def _cyclo_sqrt(square: Cyclo, approx: complex) -> Cyclo | None:
    """A cyclotomic r with r * r == square exactly and r near ``approx``, searched among
    a z^i + b z^j over z = zeta_M, M a multiple of square's order up to 8 times it, a and b
    rationals of denominator at most 64 fitted to ``approx``."""
    import cmath

    for factor in (1, 2, 4, 8):
        m = math.lcm(square.n, 8) * factor
        roots = [cmath.exp(2j * math.pi * e / m) for e in range(m)]
        for i in range(m):
            for j in range(i, m):
                u, v = roots[i], roots[j]
                det = (u.conjugate() * v).imag
                if abs(det) < 1e-12:
                    if i != j:
                        continue
                    a = (approx / u).real
                    cand = Cyclo(m, {i: Fraction(a).limit_denominator(64)})
                else:
                    a = (approx.conjugate() * v).imag / det
                    b = (u.conjugate() * approx).imag / det
                    cand = Cyclo(
                        m,
                        {
                            i: Fraction(a).limit_denominator(64),
                            j: Fraction(b).limit_denominator(64),
                        },
                    )
                if _nearer(cand.to_complex(), approx) and cand * cand == square:
                    return cand
    return None


def _nearer(value: complex, approx: complex) -> bool:
    """Whether ``value`` is within 1e-6 of ``approx``, relative to ``approx``."""
    return abs(value - approx) < 1e-6 * abs(approx)


def _cyclo_inverse(c: Cyclo) -> Cyclo | None:
    """:meth:`Cyclo.inverse` of c; None when c is zero."""
    try:
        return c.inverse()
    except PathSumError:
        return None


def exact(expr: Any) -> Any:
    """``expr`` in the shorter form ``nsimplify`` recognises when that form equals it exactly
    (:func:`equal_constants`), else ``expr``: a rational, an expression with symbols and one
    with floats are returned unchanged."""
    import sympy as sp  # type: ignore[import-untyped]

    expr = cast(Any, sp.sympify(expr))
    if expr.is_Rational or expr.free_symbols or expr.atoms(sp.Float):
        return expr
    found = sp.nsimplify(expr)
    return found if found == expr or equal_constants(expr, found) else expr


def point_value(value: Any) -> Any:
    """The sample value ``value`` as a sympy number, a float read by ``nsimplify``."""
    import sympy as sp

    return sp.nsimplify(value) if isinstance(value, (float, sp.Float)) else exact(value)


def equal_constants(a: Any, b: Any) -> bool:
    """Whether the constants ``a`` and ``b`` are equal, as cyclotomic numbers when both are
    ones, else by ``simplify`` of their difference; False when neither shows it."""
    import sympy as sp

    from archytaszx.algebra.branch import simplify

    difference = sp.expand(a - b)
    if difference == 0:
        return True
    if apart(difference):
        return False
    try:
        return with_sqrt2(*constant(difference)).is_zero
    except (PathSumUnsupported, ValueError, TypeError, ZeroDivisionError):
        return bool(simplify(difference) == 0)


def apart(expr: Any) -> bool:
    """Whether the constant ``expr`` evaluates to more than 1e-40 in modulus at 60 digits."""
    import sympy as sp

    from archytaszx.algebra.branch import numeric

    try:
        value = numeric(expr, 60, strict=True)
        return bool(sp.Abs(value) > sp.Float("1e-40", 60))
    except (sp.core.evalf.PrecisionExhausted, TypeError, ValueError, ArithmeticError):
        return False


ROOT_PRIME = 1000
"""The largest odd prime to an odd power under a rational square root written by its Gauss sum."""


INVERSE_LEVEL = 120
"""The largest order of the roots of unity of a sum :func:`constant` inverts."""


def _positive_rational(c: Cyclo) -> Fraction | None:
    """The value of ``c`` when it is a positive rational, else None."""
    if isinstance(c, Surd):
        return None
    first, *rest = c.reduced()
    return first if first > 0 and not any(rest) else None


def _rational_root(square: Cyclo, up: bool) -> tuple[Cyclo, int] | None:
    """``sqrt(square)``, or its inverse without ``up``, for a positive rational ``square`` whose
    squarefree part has an odd prime factor, not only 3 where the order of ``square`` is a
    multiple of 3, and none over :data:`ROOT_PRIME`, else None."""
    value = _positive_rational(square)
    if value is None:
        return None
    value = value if up else 1 / value
    m, large = value.numerator * value.denominator, False
    for p in range(2, ROOT_PRIME + 1):
        odd = False
        while m % p == 0:
            m //= p
            odd = not odd
        large = large or (odd and p > 2 and (p > 3 or square.n % 3 != 0))
    if m > 1 or not large:
        return None
    root, k = _sqrt_integer(value.numerator * value.denominator)
    return root.scale(Fraction(1, value.denominator)), k


def _paired_roots(args: Sequence[Any]) -> list[Any]:
    """``args`` with each ``x^(1/2)`` and ``conjugate(x^(1/2))``, ``x`` closed and of positive
    rational value, together replaced by that value."""
    import sympy as sp

    out = list(args)
    for conj in args:
        if not (isinstance(conj, sp.conjugate) and conj.args[0] in out and conj in out):
            continue
        root = cast(Any, conj.args[0])
        if not (root.is_Pow and root.args[1] == sp.Rational(1, 2) and root.is_number):
            continue
        try:
            value = _positive_rational(with_sqrt2(*constant(root.args[0])))
        except PathSumUnsupported:
            continue
        if value is not None:
            out.remove(conj)
            out[out.index(root)] = sp.Rational(value.numerator, value.denominator)
    return out


def constant(expr: Any) -> tuple[Cyclo, int]:
    """A diagram scalar as (cyclotomic number, power of sqrt 2); raises when it is not one."""
    import sympy as sp

    expr = cast(Any, sp.sympify(expr))
    if expr.is_Rational:
        return Cyclo.rational(Fraction(int(expr.p), int(expr.q))), 0
    if expr == sp.I:
        return Cyclo.root(Fraction(1, 4)), 0
    if isinstance(expr, sp.exp):
        t = exact(sp.expand(expr.args[0] / (2 * sp.pi * sp.I))) if expr.args[0].is_number else None
        if t is not None and t.is_Rational:
            return Cyclo.root(Fraction(int(t.p), int(t.q))), 0
    if expr.is_Mul:
        c, k = Cyclo.rational(1), 0
        for arg in _paired_roots(expr.args):
            ca, ka = constant(arg)
            c, k = c * ca, k + ka
        return c, k
    if expr.is_Add:
        total = Cyclo.rational(0)
        for arg in expr.args:
            ca, ka = constant(arg)
            total = total + with_sqrt2(ca, ka)
        return total, 0
    if expr.is_Pow:
        base, exp = expr.args
        if (
            base.is_Integer
            and int(base) > 2
            and exp.is_Rational
            and (2 * exp).is_Integer
            and not exp.is_Integer
        ):
            root, k = _sqrt_integer(int(base))
            c, kk = Cyclo.rational(Fraction(int(base)) ** (int(2 * exp) // 2)), 0
            if int(2 * exp) < 0:
                c = Cyclo.rational(Fraction(1, int(base)) ** ((-int(2 * exp) + 1) // 2))
                return c * root, k
            return c * root, k + kk
        if base == 2 and exp.is_Rational and (2 * exp).is_Integer:
            return Cyclo.rational(1), int(2 * exp)
        if base == -1 and exp.is_Rational:
            return Cyclo.root(Fraction(int(exp.p), 2 * int(exp.q))), 0
        if base == sp.I and exp.is_Rational:
            return Cyclo.root(Fraction(int(exp.p), 4 * int(exp.q))), 0
        if base.is_Rational and exp.is_Integer:
            return Cyclo.rational(Fraction(int(base.p), int(base.q)) ** int(exp)), 0
        if exp.is_Rational and abs(exp) == sp.Rational(1, 2) and not base.is_Integer:
            cb, kb = constant(base)
            square = with_sqrt2(cb, kb)
            rational = _rational_root(square, exp > 0)
            if rational is not None:
                return rational
            half_power = _cyclo_sqrt(square, complex(sp.N(sp.sqrt(base), 30)))
            if half_power is not None:
                if exp < 0:
                    inv = _cyclo_inverse(half_power)
                    if inv is None:
                        raise PathSumUnsupported(f"the scalar {expr} has no inverse found")
                    half_power = inv
                return half_power, 0
        if exp.is_Integer:
            cb, kb = constant(base)
            if int(exp) < 0:
                if not isinstance(cb, Surd) and len(cb.c) > 1 and cb.n > INVERSE_LEVEL:
                    raise PathSumUnsupported(f"the inverse of {base}, over zeta_{cb.n}")
                inv = _cyclo_inverse(cb)
                if inv is None:
                    raise PathSumUnsupported(f"{expr} divides by zero")
                cb, kb = inv, -kb
            c, k = Cyclo.rational(1), 0
            for _ in range(abs(int(exp))):
                c, k = c * cb, k + kb
            return c, k
    if isinstance(expr, sp.conjugate):
        c, k = constant(expr.args[0])
        return c.conj(), k
    raise PathSumUnsupported(
        f"the scalar {expr} is not a cyclotomic number times a power of sqrt 2"
    )


# -- phase polynomials ----------------------------------------------------------------------------


def _mod1(v: Fraction) -> Fraction:
    return v % 1


@dataclass
class PhasePoly:
    """A multilinear polynomial ``Sum_S c_S prod_{v in S} v`` with every ``c_S`` in [0, 1)."""

    terms: dict[Mono, Fraction] = field(default_factory=dict)

    def copy(self) -> PhasePoly:
        """An independent copy."""
        return PhasePoly(dict(self.terms))

    def add(self, mono: Iterable[int], coeff: Fraction) -> None:
        """Add ``coeff * prod(mono)``."""
        key = frozenset(mono)
        v = _mod1(self.terms.get(key, Fraction(0)) + coeff)
        if v:
            self.terms[key] = v
        else:
            self.terms.pop(key, None)

    def variables(self) -> set[int]:
        """Every variable some term carries."""
        out: set[int] = set()
        for m in self.terms:
            out |= m
        return out

    def substitute(self, var: int, value: F2Poly) -> None:
        """Replace ``var`` by the Boolean lift of the F_2 polynomial ``value``; unchanged when
        the lift raises."""
        terms = self.terms
        indexed = terms if type(terms) is _Indexed else None
        if indexed is not None:
            hit = [(m, dict.__getitem__(terms, m)) for m in indexed.index.get(var, ())]
        else:
            hit = [(m, c) for m, c in terms.items() if var in m]
        if not hit:
            return
        dens = math.lcm(*(c.denominator for _m, c in hit))
        names, raw = _xor_lift_masks(sorted(value, key=_mono_key), dens)
        lift = _decode_all(raw, names)
        for m, _c in hit:
            del terms[m]
        if indexed is not None:
            g = math.lcm(dens, *indexed.dens)
            nonzero = not indexed.zeros
        else:
            g = math.lcm(dens, *{c.denominator for c in terms.values()})
            nonzero = all(terms.values())
        bit = {v: 1 << i for i, v in enumerate(names)}
        top = len(names)
        rows: list[tuple[Mono, int, int, int]] = []
        kept: dict[int, list[tuple[Mono, int, int]]] = {}
        for m, c in hit:
            rest = m - {var}
            rmask = 0
            for v in rest:
                b = bit.get(v)
                if b is None:
                    b = bit[v] = 1 << top
                    top += 1
                rmask |= b
            den = c.denominator
            rows.append((rest, rmask, den, c.numerator * (g // den)))
            if den not in kept:
                kept[den] = [t for t in lift if t[2] % den]
        pairs = sum(len(kept[den]) for _r, _m, den, _a in rows)
        if pairs >= SUBSTITUTE_ARRAY_PAIRS and top < 63 and g < 1 << 31 and nonzero:
            _substitute_array(terms, rows, kept, g)
            return
        num: dict[int, list[Any]] = {}
        zero = Fraction(0)
        for rest, rmask, den, a in rows:
            items = kept[den]
            for mono, mmask, k in items:
                slot = num.get(rmask | mmask)
                if slot is None:
                    key = rest | mono
                    old = terms.get(key)
                    cur = 0 if old is None else old.numerator * (g // old.denominator)
                    slot = num[rmask | mmask] = [key, cur]
                else:
                    key, cur = slot
                v = (cur + a * k) % g
                slot[1] = v
                if v:
                    if not cur:
                        terms[key] = zero
                elif cur:
                    del terms[key]
        for key, v in num.values():
            if v:
                terms[key] = Fraction(v, g)

    def assign(self, values: Mapping[int, int]) -> None:
        """Set each variable of ``values`` to its 0 or 1."""
        old = self.terms
        self.terms = {}
        for m, c in old.items():
            if any(values.get(v, 1) == 0 for v in m if v in values):
                continue
            self.add(m - set(values), c)


def _mono_key(m: Mono) -> tuple[int, tuple[int, ...]]:
    return (len(m), tuple(sorted(m)))


def _xor_lift(items: Sequence[Mono], modulus: int) -> dict[Mono, int]:
    """The integer multilinear polynomial equal to the XOR of ``items`` on Booleans, coefficients
    mod ``modulus``."""
    names, out = _xor_lift_masks(items, modulus)
    return {_decode(k, names): a for k, a in out.items() if a}


def _xor_lift_masks(items: Sequence[Mono], modulus: int) -> tuple[list[int], dict[int, int]]:
    """:func:`_xor_lift` over bitmask monomials (bit i the i-th variable of the sorted names),
    zero coefficients kept: ``T + m - 2 T m`` folded over the items; a long fold by
    :func:`_xor_fold_array`, recent ones read from :data:`_FOLDS`."""
    names = sorted({v for m in items for v in m})
    bit = {v: 1 << i for i, v in enumerate(names)}
    masks = [sum(bit[v] for v in m) for m in items]
    limit = _lift_limit()
    if len(masks) >= LIFT_ARRAY_ITEMS and len(names) < 63 and modulus < 1 << 31:
        seq = (tuple(masks), modulus)
        folded = _FOLDS.get(seq)
        if folded is None:
            folded = _xor_fold_array(masks, modulus)
            if len(folded) <= FOLD_CACHE_TERMS:
                while _FOLDS and sum(map(len, _FOLDS.values())) + len(folded) > FOLD_CACHE_TERMS:
                    del _FOLDS[next(iter(_FOLDS))]
                _FOLDS[seq] = folded
        if len(folded) > limit:
            raise PathSumUnsupported(f"an XOR lift of more than {limit} terms")
        return names, folded
    out: dict[int, int] = {}
    get = out.get
    for mask in masks:
        prev = [(k, b) for k, a in out.items() if (b := 2 * a % modulus)]
        out[mask] = (get(mask, 0) + 1) % modulus
        for k, b in prev:
            key = k | mask
            out[key] = (get(key, 0) - b) % modulus
        if len(out) > limit:
            raise PathSumUnsupported(f"an XOR lift of more than {limit} terms")
    return names, out


LIFT_ARRAY_ITEMS = 48
"""The fewest items :func:`_xor_lift_masks` folds with :func:`_xor_fold_array`."""

FOLD_CACHE_TERMS = 1 << 20
"""The most terms the folds :func:`_xor_lift_masks` keeps in :data:`_FOLDS` hold together."""

_FOLDS: dict[tuple[tuple[int, ...], int], dict[int, int]] = {}
"""Recent :func:`_xor_fold_array` results by (bitmask sequence, modulus), oldest first."""


def _xor_fold_array(masks: Sequence[int], modulus: int) -> dict[int, int]:
    """The fold of :func:`_xor_lift_masks` over bitmasks below 2^63 in numpy arrays: terms in
    insertion order, sorted copies of their keys for lookup (a large one and a small one merged
    into it as it grows); each step adds ``-2 a`` at ``k | mask`` for every term with ``2 a``
    nonzero, new keys appended in first-touch order."""
    import numpy as np

    limit = _lift_limit()
    size = 0
    keys = np.zeros(1024, dtype=np.int64)
    vals = np.zeros(1024, dtype=np.int64)
    live = np.zeros(1024, dtype=bool)
    index = [np.zeros(0, dtype=np.int64) for _ in range(4)]
    one = np.ones(1, dtype=np.int64)
    for mask in masks:
        at_live = np.flatnonzero(live[:size])
        touched = np.concatenate((np.array([mask], dtype=np.int64), keys[at_live] | mask))
        delta = np.concatenate((one, -(2 * vals[at_live] % modulus)))
        hit = np.full(len(touched), -1, dtype=np.int64)
        for sorted_keys, sorted_at in (index[0:2], index[2:4]):
            if len(sorted_keys):
                pos = np.searchsorted(sorted_keys, touched)
                found = pos < len(sorted_keys)
                found[found] = sorted_keys[pos[found]] == touched[found]
                hit[found] = sorted_at[pos[found]]
        found = hit >= 0
        if found.any():
            at_hit = hit[found]
            np.add.at(vals, at_hit, delta[found])
            vals[at_hit] %= modulus
            live[at_hit] = 2 * vals[at_hit] % modulus != 0
        fresh = ~found
        if fresh.any():
            fresh_keys = touched[fresh]
            by_key = np.argsort(fresh_keys, kind="stable")
            grouped = fresh_keys[by_key]
            starts = np.flatnonzero(np.concatenate(([True], grouped[1:] != grouped[:-1])))
            new = grouped[starts]
            sums = np.add.reduceat(delta[fresh][by_key], starts)
            order = np.argsort(by_key[starts])
            at = np.empty(len(new), dtype=np.int64)
            at[order] = np.arange(size, size + len(new))
            sums = sums[order] % modulus
            end = size + len(new)
            if end > len(keys):
                grow = max(end, 2 * len(keys)) - len(keys)
                keys = np.concatenate((keys, np.zeros(grow, dtype=np.int64)))
                vals = np.concatenate((vals, np.zeros(grow, dtype=np.int64)))
                live = np.concatenate((live, np.zeros(grow, dtype=bool)))
            keys[size:end] = new[order]
            vals[size:end] = sums
            live[size:end] = 2 * sums % modulus != 0
            size = end
            slots = np.searchsorted(index[2], new)
            index[2] = np.insert(index[2], slots, new)
            index[3] = np.insert(index[3], slots, at)
            if len(index[2]) > max(1024, len(index[0]) >> 3):
                slots = np.searchsorted(index[0], index[2])
                index[0] = np.insert(index[0], slots, index[2])
                index[1] = np.insert(index[1], slots, index[3])
                index[2] = index[3] = np.zeros(0, dtype=np.int64)
        if size > limit:
            raise PathSumUnsupported(f"an XOR lift of more than {limit} terms")
    return dict(zip(keys[:size].tolist(), vals[:size].tolist(), strict=True))


SUBSTITUTE_ARRAY_PAIRS = 1 << 15
"""The fewest (hit term, lift term) pairs :meth:`PhasePoly.substitute` adds with
:func:`_substitute_array`."""

SUBSTITUTE_CHUNK = 1 << 21
"""The most pairs :func:`_substitute_array` holds in one array."""


def _substitute_array(
    terms: dict[Mono, Fraction],
    rows: Sequence[tuple[Mono, int, int, int]],
    kept: Mapping[int, Sequence[tuple[Mono, int, int]]],
    g: int,
) -> None:
    """The pair loop of :meth:`PhasePoly.substitute` in numpy arrays, by chunks of hit terms:
    each key's running numerator mod ``g`` is a cumulative sum over its pairs in loop order; a
    key keeps its place when it never reaches zero, else it is (re)inserted at the pair after
    its last zero, the keys moved or new appended in that order."""
    import numpy as np

    arrays = {
        den: (
            np.array([t[1] for t in items], dtype=np.int64),
            np.array([t[2] for t in items], dtype=np.int64),
        )
        for den, items in kept.items()
    }
    monos: dict[int, Mono] = {}
    skeys = np.zeros(0, dtype=np.int64)
    sval = np.zeros(0, dtype=np.int64)
    sins = np.zeros(0, dtype=np.int64)
    base = 0
    i = 0
    while i < len(rows):
        key_parts: list[Any] = []
        inc_parts: list[Any] = []
        first_row = i
        offsets = [0]
        while i < len(rows) and (
            offsets[-1] == 0 or offsets[-1] + len(kept[rows[i][2]]) <= SUBSTITUTE_CHUNK
        ):
            _rest, rmask, den, a = rows[i]
            mm, ks = arrays[den]
            key_parts.append(mm | rmask)
            inc_parts.append(a * ks % g)
            offsets.append(offsets[-1] + len(mm))
            i += 1
        keys = np.concatenate(key_parts)
        inc = np.concatenate(inc_parts)
        order = np.argsort(keys, kind="stable")
        grouped = keys[order]
        start = np.flatnonzero(np.concatenate(([True], grouped[1:] != grouped[:-1])))
        uk = grouped[start]
        first = order[start]
        counts = np.diff(np.append(start, len(keys)))
        at = np.searchsorted(skeys, uk)
        known = at < len(skeys)
        known[known] = skeys[at[known]] == uk[known]
        if not known.all():
            new = uk[~known]
            new_first = first[~known]
            new_row = np.searchsorted(np.array(offsets), new_first, side="right") - 1
            cur = np.zeros(len(new), dtype=np.int64)
            ins = np.full(len(new), -2, dtype=np.int64)
            for j, (k, p, r) in enumerate(
                zip(new.tolist(), new_first.tolist(), new_row.tolist(), strict=True)
            ):
                rest, _rmask, den, _a = rows[first_row + r]
                mono = monos[k] = rest | kept[den][p - offsets[r]][0]
                old = terms.get(mono)
                if old is not None:
                    cur[j] = old.numerator * (g // old.denominator)
                    ins[j] = -1
            slots = np.searchsorted(skeys, new)
            skeys = np.insert(skeys, slots, new)
            sval = np.insert(sval, slots, cur)
            sins = np.insert(sins, slots, ins)
            at = np.searchsorted(skeys, uk)
        inc_s = inc[order]
        pos_s = order + base
        end = start + counts - 1
        total = np.cumsum(inc_s)
        before = total[start] - inc_s[start]
        s0 = sval[at]
        run = (np.repeat(s0 - before, counts) + total) % g
        index = np.arange(len(run))
        last_zero = np.maximum.reduceat(np.where(run == 0, index, -1), start)
        after = np.minimum(last_zero + 1, end)
        ins = np.where(
            last_zero >= 0,
            np.where(last_zero < end, pos_s[after], -2),
            np.where(s0 == 0, pos_s[start], sins[at]),
        )
        sval[at] = run[end]
        sins[at] = ins
        base += len(keys)
    moved: list[tuple[int, Mono, int]] = []
    for k, v, t in zip(skeys.tolist(), sval.tolist(), sins.tolist(), strict=True):
        mono = monos[k]
        if v == 0:
            terms.pop(mono, None)
        elif t == -1:
            terms[mono] = Fraction(v, g)
        else:
            terms.pop(mono, None)
            moved.append((t, mono, v))
    moved.sort(key=lambda item: item[0])
    for _t, mono, v in moved:
        terms[mono] = Fraction(v, g)


def _decode_all(raw: Mapping[int, int], names: Sequence[int]) -> list[tuple[Mono, int, int]]:
    """(monomial, bitmask, coefficient) of each nonzero term of ``raw``, as :func:`_decode`
    builds it, read a byte of the bitmask at a time from tables."""
    if len(raw) < 1024:
        return [(_decode(k, names), k, a) for k, a in raw.items() if a]
    tables = [
        [
            tuple(names[8 * j + i] for i in range(8) if b >> i & 1 and 8 * j + i < len(names))
            for b in range(256)
        ]
        for j in range((len(names) + 7) // 8)
    ]
    out = []
    for k, a in raw.items():
        if not a:
            continue
        found: tuple[int, ...] = ()
        rest = k
        for table in tables:
            if not rest:
                break
            found += table[rest & 255]
            rest >>= 8
        out.append((frozenset(found), k, a))
    return out


def _decode(k: int, names: Sequence[int]) -> Mono:
    """The monomial of the bitmask ``k`` over ``names``, variables ascending."""
    out = []
    while k:
        low = k & -k
        out.append(names[low.bit_length() - 1])
        k ^= low
    return frozenset(out)


XOR_LIFT_TERMS = 1 << 20
"""The most terms :func:`_xor_lift` holds before it refuses the lift."""
LIFT_GROWTH = 8
"""The most terms of a lift per term of a :func:`term_limit`."""


def _lift_limit() -> int:
    """:data:`XOR_LIFT_TERMS`, under a :func:`term_limit` at most :data:`LIFT_GROWTH` times it."""
    bound = _TERM_LIMIT.get()
    return XOR_LIFT_TERMS if bound is None else min(XOR_LIFT_TERMS, bound[2])


def _lift_bound(items: int, modulus: int) -> int:
    """An upper bound on the terms of the XOR lift of ``items`` monomials mod ``modulus``: the
    unions of at most j of them, j the products whose coefficient (-2)^(j-1) is nonzero."""
    two = (modulus & -modulus).bit_length() - 1
    if modulus >> two != 1 or two >= items:
        return 1 << items
    return sum(math.comb(items, j) for j in range(1, two + 1))


def _lift_terms(items: Sequence[Mono], coeff: Fraction) -> list[tuple[Mono, Fraction]]:
    """``coeff`` times the Boolean lift of the XOR of ``items``, terms whose coefficient is an
    integer dropped."""
    den, a = coeff.denominator, coeff.numerator
    lift = _xor_lift(items, den)
    return [(m, Fraction(a * k % den, den)) for m, k in lift.items() if a * k % den]


def f2_add(a: F2Poly, b: F2Poly) -> F2Poly:
    """The XOR of two F_2 polynomials."""
    return frozenset(a ^ b)


def f2_sum(monos: Iterable[Mono]) -> F2Poly:
    """The sum mod 2 of monomials given with repetition."""
    out: set[Mono] = set()
    for m in monos:
        out ^= {m}
    return frozenset(out)


def f2_substitute(p: F2Poly, var: int, value: F2Poly) -> F2Poly:
    """``p`` with ``var`` replaced by ``value``, over F_2."""
    hit = [m for m in p if var in m]
    if not hit:
        return p if isinstance(p, frozenset) else frozenset(p)
    out = {m for m in p if var not in m}
    add, remove = out.add, out.remove
    for m in hit:
        rest = m - {var}
        for v in value:
            k = rest | v
            if k in out:
                remove(k)
            else:
                add(k)
    return frozenset(out)


def f2_mul(a: F2Poly, b: F2Poly) -> F2Poly:
    """The product of two F_2 polynomials, multilinear."""
    out: set[Mono] = set()
    for m1 in a:
        for m2 in b:
            out ^= {m1 | m2}
    return frozenset(out)


ONE: F2Poly = frozenset({EMPTY})


def f2_disjoint(a: F2Poly, b: F2Poly) -> bool:
    """Whether the product of two F_2 polynomials is 0: not when both are 1 at the point 0 or
    at one with a single 1, else by the product over bit masks."""
    ones = []
    for p in (a, b):
        single = {v for m in p if len(m) == 1 for v in m}
        ones.append((EMPTY in p, single))
    (ca, sa), (cb, sb) = ones
    if (ca and cb) or (sa - sb if cb else sb - sa if ca else sa & sb):
        return False
    bit = {v: 1 << i for i, v in enumerate({v for p in (a, b) for m in p for v in m})}
    left, right = ([sum(bit[v] for v in m) for m in p] for p in (a, b))
    out: set[int] = set()
    for x in left:
        for y in right:
            z = x | y
            if z in out:
                out.remove(z)
            else:
                out.add(z)
    return not out


def int_lift(p: F2Poly, modulus: int) -> dict[Mono, int]:
    """The integer multilinear polynomial equal to the F_2 polynomial ``p`` on Booleans,
    coefficients mod ``modulus``."""
    return _xor_lift(sorted(p, key=_mono_key), modulus)


def f2_assign(p: F2Poly, values: Mapping[int, int]) -> F2Poly:
    """``p`` with each variable of ``values`` set."""
    out: set[Mono] = set()
    for m in p:
        if any(values.get(v, 1) == 0 for v in m if v in values):
            continue
        out ^= {m - set(values)}
    return frozenset(out)


# -- path sums -------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Step:
    """One rule application of a reduction: its rule, variable, pivot and substitution; a
    dyadic step also lists its digit group, fresh variables, digit polynomials and its S (each
    monomial's coefficient mod 2^k), a qudit step its F_p polynomial."""

    rule: str
    var: int
    pivot: int | None = None
    value: F2Poly | None = None
    group: tuple[int, ...] = ()
    fresh: tuple[int, ...] = ()
    values: tuple[F2Poly, ...] = ()
    poly: tuple[tuple[QMono, int], ...] = ()


@dataclass
class PathSum:
    """``const * sqrt(2)^sqrt2 * [constraints = 0] * Sum_path exp(2 pi i phase) * Prod a^F``,
    each amplitude atom ``a^F`` a cyclotomic base to the power of an F_2 polynomial."""

    boundary: tuple[int, ...]
    path: set[int]
    phase: PhasePoly
    const: Cyclo
    sqrt2: int = 0
    constraints: list[F2Poly] = field(default_factory=list)
    trace: list[Step] = field(default_factory=list)
    amps: list[tuple[Cyclo, F2Poly]] = field(default_factory=list)

    def copy(self) -> PathSum:
        """An independent copy."""
        return PathSum(
            self.boundary,
            set(self.path),
            self.phase.copy(),
            self.const,
            self.sqrt2,
            list(self.constraints),
            list(self.trace),
            list(self.amps),
        )

    def amp_vars(self) -> set[int]:
        """Every variable an amplitude exponent carries."""
        return {v for _a, f in self.amps for m in f for v in m}

    @property
    def is_zero(self) -> bool:
        """Whether the constant is zero or a constraint is the constant one."""
        return self.const.is_zero or any(c == frozenset({EMPTY}) for c in self.constraints)


class _Indexed(dict[Mono, Fraction]):
    """Phase terms with each variable's monomials in term order, a version per variable bumped
    by every change to its terms, and the live occurrence views copied on write; ``absent``
    holds the variables whose last monomial went, ``inner`` and ``outer`` those outside
    ``boundary`` with every coefficient 1/2, without and with a boundary variable beside them,
    as of the last :meth:`halves`."""

    def __init__(self, terms: Mapping[Mono, Fraction], boundary: Iterable[int] = ()) -> None:
        super().__init__()
        self.boundary = frozenset(boundary)
        self.absent: set[int] = set()
        self.changed: set[int] = set()
        self.inner: list[int] = []
        self.outer: list[int] = []
        self.index: dict[int, dict[Mono, None]] = {}
        self.version: dict[int, int] = {}
        self.views: weakref.WeakSet[_OccView] = weakref.WeakSet()
        self.quotients: dict[int, tuple[int, F2Poly | None]] = {}
        self.dens: dict[int, int] = {}
        self.zeros = 0
        for m, c in terms.items():
            self[m] = c

    def _count(self, value: Fraction, step: int) -> None:
        """Adds ``step`` to the count of ``value``'s denominator, or of zero values."""
        if not value:
            self.zeros += step
            return
        den = value.denominator
        left = self.dens.get(den, 0) + step
        if left:
            self.dens[den] = left
        else:
            del self.dens[den]

    def _touch(self, key: Mono, fresh: bool, gone: bool) -> None:
        for view in self.views:
            view.freeze(key)
        version = self.version
        self.changed.update(key)
        for v in key:
            version[v] = version.get(v, 0) + 1
            if fresh:
                self.index.setdefault(v, {})[key] = None
                self.absent.discard(v)
            elif gone:
                monos = self.index[v]
                del monos[key]
                if not monos:
                    del self.index[v]
                    self.absent.add(v)

    def halves(self) -> tuple[list[int], list[int]]:
        """``inner`` and ``outer`` in ascending order, the variables of ``changed`` sorted in
        again."""
        changed = self.changed - self.boundary
        self.changed = set()
        if len(changed) << 4 > len(self.inner) + len(self.outer):
            self.inner = [v for v in self.inner if v not in changed]
            self.outer = [v for v in self.outer if v not in changed]
        else:
            for v in changed:
                for held in (self.inner, self.outer):
                    at = bisect_left(held, v)
                    if at < len(held) and held[at] == v:
                        del held[at]
        found: tuple[list[int], list[int]] = ([], [])
        half = Fraction(1, 2)
        for v in changed:
            monos = self.index.get(v)
            if monos and all(dict.__getitem__(self, m) == half for m in monos):
                found[any(not self.boundary.isdisjoint(m) for m in monos)].append(v)
        for held, new in zip((self.inner, self.outer), found, strict=True):
            held += new
            held.sort()
        return self.inner, self.outer

    def __setitem__(self, key: Mono, value: Fraction) -> None:
        old = dict.get(self, key)
        if old is not None:
            self._count(old, -1)
        self._count(value, 1)
        self._touch(key, old is None, False)
        super().__setitem__(key, value)

    def __delitem__(self, key: Mono) -> None:
        self._count(dict.__getitem__(self, key), -1)
        self._touch(key, False, True)
        super().__delitem__(key)

    def pop(self, key: Mono, *default: Any) -> Any:
        if key in self:
            self._count(dict.__getitem__(self, key), -1)
            self._touch(key, False, True)
        return super().pop(key, *default)

    def reset(self, terms: Mapping[Mono, Fraction]) -> None:
        """Replace every term by ``terms``, in their order."""
        for key in list(self):
            del self[key]
        for m, c in terms.items():
            self[m] = c

    def setdefault(self, key: Mono, default: Any = None) -> Any:
        raise NotImplementedError("indexed phase terms take item assignment only")

    def update(self, *args: Any, **kwargs: Any) -> None:
        raise NotImplementedError("indexed phase terms take item assignment only")

    def popitem(self) -> tuple[Mono, Fraction]:
        raise NotImplementedError("indexed phase terms take item assignment only")

    def clear(self) -> None:
        raise NotImplementedError("indexed phase terms take item assignment only")


class _OccView(Mapping[int, list[tuple[Mono, Fraction]]]):
    """:func:`_occurrences` over indexed terms, each variable's list read on first access, or
    when its terms change before that."""

    def __init__(self, terms: _Indexed, path: set[int] | None) -> None:
        self.terms = terms
        self.path = None if path is None else set(path)
        self.frozen: dict[int, list[tuple[Mono, Fraction]] | None] = {}
        terms.views.add(self)

    __hash__ = object.__hash__

    def __eq__(self, other: object) -> bool:
        return self is other

    def _read(self, v: int) -> list[tuple[Mono, Fraction]] | None:
        monos = self.terms.index.get(v)
        if not monos:
            return None
        terms = self.terms
        return [(m, dict.__getitem__(terms, m)) for m in monos]

    def freeze(self, key: Mono) -> None:
        """Keep the lists of ``key``'s variables as they are now."""
        for v in key:
            if v not in self.frozen and (self.path is None or v in self.path):
                self.frozen[v] = self._read(v)

    def _get(self, v: int) -> list[tuple[Mono, Fraction]] | None:
        if self.path is not None and v not in self.path:
            return None
        if v in self.frozen:
            return self.frozen[v]
        return self._read(v)

    def __getitem__(self, v: int) -> list[tuple[Mono, Fraction]]:
        out = self._get(v)
        if out is None:
            raise KeyError(v)
        return out

    def __contains__(self, v: object) -> bool:
        if not isinstance(v, int) or (self.path is not None and v not in self.path):
            return False
        if v in self.frozen:
            return self.frozen[v] is not None
        return bool(self.terms.index.get(v))

    def get(self, v: int, default: Any = None) -> Any:
        out = self._get(v)
        return default if out is None else out

    def __iter__(self) -> Iterator[int]:
        raise NotImplementedError("occurrence views are read by variable")

    def __len__(self) -> int:
        raise NotImplementedError("occurrence views are read by variable")

    def quotient(self, y: int) -> F2Poly | None:
        """:func:`_hh_quotient` of ``y``'s terms, kept per term version of ``y``."""
        if y in self.frozen:
            return _hh_quotient(y, self.frozen[y] or [])
        version = self.terms.version.get(y, 0)
        hit = self.terms.quotients.get(y)
        if hit is not None and hit[0] == version:
            return hit[1]
        q = _hh_quotient(y, self._get(y) or [])
        self.terms.quotients[y] = (version, q)
        return q


def _occurrences(
    phase: PhasePoly, path: set[int] | None = None
) -> Mapping[int, list[tuple[Mono, Fraction]]]:
    """Each variable's terms in term order; with ``path``, the path variables' only."""
    if type(phase.terms) is _Indexed:
        return _OccView(phase.terms, path)
    out: dict[int, list[tuple[Mono, Fraction]]] = {}
    for m, c in phase.terms.items():
        for v in m:
            if path is None or v in path:
                out.setdefault(v, []).append((m, c))
    return out


def _quotient(occ: Mapping[int, list[tuple[Mono, Fraction]]], y: int) -> F2Poly | None:
    """:func:`_hh_quotient` of ``y``'s terms in ``occ``."""
    if isinstance(occ, _OccView):
        return occ.quotient(y)
    return _hh_quotient(y, occ.get(y, []))


def _restore(phase: PhasePoly, saved: dict[Mono, Fraction]) -> None:
    """``phase``'s terms set back to ``saved``, indexed when they were."""
    if isinstance(phase.terms, _Indexed):
        phase.terms.reset(saved)
    else:
        phase.terms = saved


def _listed(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """Whether ``occ`` shows the terms and path of ``ps`` as they are and its terms know the
    boundary, so :attr:`_Indexed.absent` and :meth:`_Indexed.halves` can be read."""
    return (
        isinstance(occ, _OccView)
        and not occ.frozen
        and occ.path is not None
        and len(occ.path) == len(ps.path)
        and occ.terms is ps.phase.terms
        and occ.terms.boundary == frozenset(ps.boundary)
    )


def _try_elim(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    if _listed(ps, occ):
        assert isinstance(occ, _OccView)
        free = occ.terms.absent & ps.path
        candidates: Iterable[int] = (min(free),) if free else ()
    elif isinstance(occ, _OccView) and not occ.frozen:
        free = ps.path.difference(occ.terms.index)
        if occ.path is not None:
            free |= ps.path - occ.path
        candidates = (min(free),) if free else ()
    else:
        candidates = sorted(ps.path)
    for y in candidates:
        if y not in occ:
            ps.path.discard(y)
            ps.sqrt2 += 2
            ps.trace.append(Step("elim", y))
            return True
    return False


def _hh_quotient(y: int, terms: Sequence[tuple[Mono, Fraction]]) -> F2Poly | None:
    """The F_2 polynomial Q with the y-terms equal to y Q / 2, or None."""
    half = Fraction(1, 2)
    if any(c != half for _m, c in terms):
        return None
    return frozenset(m - {y} for m, _c in terms)


def _pivot(q: F2Poly, path: set[int], y: int) -> int | None:
    count: dict[int, int] = {}
    for m in q:
        for v in m:
            count[v] = count.get(v, 0) + 1
    for z in sorted(v for m in q if len(m) == 1 for v in m):
        if z != y and z in path and count[z] == 1:
            return z
    return None


def _drop_terms(ps: PathSum, terms: Sequence[tuple[Mono, Fraction]]) -> None:
    for m, _c in terms:
        ps.phase.terms.pop(m, None)


def _pivot_cost(
    y: int, z: int, value: F2Poly, occ: Mapping[int, list[tuple[Mono, Fraction]]]
) -> int:
    """An upper bound on the (hit term, lift term) pairs substituting ``z`` by ``value`` costs
    once the ``y`` terms are dropped."""
    size = len(value)
    out = 0
    for m, c in occ.get(z, []):
        if y not in m:
            out += min(_lift_bound(size, c.denominator), 1 << 40)
    return out


def _hh_choice(
    ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]
) -> tuple[int, int, F2Poly] | None:
    """The [HH] (y, pivot, value): the lowest y whose quotient reads only path variables with
    a pivot of :func:`_pivot_cost` at most :data:`PIVOT_COST`, its lowest such pivot; else the
    lowest y with a pivot, its lowest pivot; else None."""
    path = ps.path
    found: list[tuple[int, F2Poly]] = []
    rest: list[int] = []
    order: Iterable[int]
    if _listed(ps, occ):
        assert isinstance(occ, _OccView)
        inner, outer = occ.terms.halves()
        order = (y for y in inner if y in path)
        rest = [y for y in outer if y in path]
    else:
        order = sorted(path)
    for y in order:
        q = _quotient(occ, y)
        if q is None:
            continue
        found.append((y, q))
        if not all(v in path for m in q for v in m):
            continue
        count: dict[int, int] = {}
        for m in q:
            for v in m:
                count[v] = count.get(v, 0) + 1
        for z in sorted(v for m in q if len(m) == 1 for v in m):
            if z != y and count[z] == 1:
                value = frozenset(q - {frozenset({z})})
                if _pivot_cost(y, z, value, occ) <= PIVOT_COST:
                    return y, z, value
    if rest:
        found += [(y, q) for y in rest if (q := _quotient(occ, y)) is not None]
        found.sort(key=lambda item: item[0])
    for y, q in found:
        pivot = _pivot(q, path, y)
        if pivot is not None:
            return y, pivot, frozenset(q - {frozenset({pivot})})
    return None


PIVOT_COST = 1 << 12
"""The most :func:`_pivot_cost` a pivot of the first pass of :func:`_hh_choice` has."""


def _try_hh_pivot(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    choice = _hh_choice(ps, occ)
    if choice is not None:
        y, z, value = choice
        terms = occ.get(y, [])
        _drop_terms(ps, terms)
        ps.phase.substitute(z, value)
        ps.constraints = [f2_substitute(c, z, value) for c in ps.constraints]
        ps.path.discard(y)
        ps.path.discard(z)
        ps.sqrt2 += 2
        ps.trace.append(Step("hh_pivot", y, z, value))
        return True
    return False


def _try_omega(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    quarter, three = Fraction(1, 4), Fraction(3, 4)
    for y in sorted(ps.path):
        terms = occ.get(y, [])
        single = frozenset({y})
        lin = [c for m, c in terms if m == single]
        if not lin or lin[0] not in (quarter, three):
            continue
        rest = [(m, c) for m, c in terms if m != single]
        q = _hh_quotient(y, rest) if rest else frozenset()
        if q is None:
            continue
        _drop_terms(ps, terms)
        sign = -1 if lin[0] == quarter else 1
        for mono, coeff in _lift_terms(sorted(q, key=_mono_key), Fraction(sign, 4)):
            ps.phase.add(mono, coeff)
        ps.const = ps.const * Cyclo.root(Fraction(1 if sign < 0 else -1, 8))
        ps.sqrt2 += 1
        ps.path.discard(y)
        ps.trace.append(Step("omega" if sign < 0 else "omega_conj", y, None, q))
        return True
    return False


def _try_hh_gen(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[HHgen]: y Q / 2 with Q = z A + B, z a path variable, (1 + A)(1 + B) = 0: z := B."""
    for y in sorted(ps.path):
        q = _quotient(occ, y)
        if not q:
            continue
        for z in sorted({v for m in q for v in m} & ps.path):
            a = frozenset(m - {z} for m in q if z in m)
            if a == ONE:
                continue
            b = frozenset(m for m in q if z not in m)
            if not f2_disjoint(f2_add(ONE, a), f2_add(ONE, b)):
                continue
            ps.phase.substitute(z, b)
            ps.constraints = [f2_substitute(c, z, b) for c in ps.constraints]
            ps.path.discard(z)
            ps.trace.append(Step("hh_gen", y, z, b))
            return True
    return False


def _dyadic_denominator(terms: Sequence[tuple[Mono, Fraction]]) -> int:
    """The least common denominator of the coefficients when it is a power of two, else 0."""
    den = math.lcm(*(c.denominator for _m, c in terms))
    return 0 if den & (den - 1) else den


def _dyadic_group(
    y: int, ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]
) -> tuple[list[int], dict[Mono, int], int] | None:
    """The digit group ``Y_0 = y, Y_1, ..`` with phase ``Y S / 2^k`` and S's integer
    coefficients mod 2^k, or None."""
    terms = occ.get(y, [])
    if not terms:
        return None
    den = _dyadic_denominator(terms)
    if den < 4:
        return None
    k = den.bit_length() - 1
    s0 = {m - {y}: int(c * den) % den for m, c in terms}
    inside = {v for m in s0 for v in m}
    digits = [y]
    for a in range(1, k):
        expected = {m: Fraction((s << a) % den, den) for m, s in s0.items() if (s << a) % den}
        hit = None
        for z in sorted(ps.path - set(digits) - inside):
            zt = occ.get(z, [])
            if len(zt) == len(expected) and all(expected.get(m - {z}) == c for m, c in zt):
                hit = z
                break
        if hit is None:
            return None
        digits.append(hit)
    return digits, s0, k


def _boundary_pivot(ps: PathSum, b0: F2Poly) -> int | None:
    """The lowest boundary variable that is a monomial of ``b0``, in no other monomial of it,
    no constraint and no amplitude exponent, or None."""
    taken = {v for c in ps.constraints for m in c for v in m} | ps.amp_vars()
    taken |= {v for m in b0 if len(m) > 1 for v in m}
    return next((v for v in sorted(ps.boundary) if frozenset({v}) in b0 and v not in taken), None)


def _try_low_digit(
    ps: PathSum,
    occ: Mapping[int, list[tuple[Mono, Fraction]]],
    digits: Sequence[int],
    s: Mapping[Mono, int],
) -> bool:
    """For a dyadic group whose S mod 2 (b0) reads only boundary variables: [BSub] (a boundary
    variable u replaced in the phase by c + u, c a constraint) on each u of S in exactly one
    constraint, as its pivot, c + u reading only boundary variables above u; when there is
    none, :func:`_try_columns` on a group of at least :data:`COLUMN_DIGITS` digits, else [HH] on
    the top digit and [BSub] on a boundary pivot of b0."""
    b0 = frozenset(m for m, c in s.items() if c % 2)
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    if any(v in ps.path for m in b0 for v in m) or cons_vars & set(digits):
        return False
    pre: list[tuple[int, F2Poly]] = []
    for u in sorted({u for m in s for u in m} & set(ps.boundary)):
        single = frozenset({u})
        held = [c for c in ps.constraints if any(u in m for m in c)]
        if len(held) != 1 or single not in held[0] or any(u in m for m in held[0] - {single}):
            continue
        value = frozenset(held[0] - {single})
        if all(w not in ps.path and w > u for m in value for w in m):
            pre.append((u, value))
    pre = [(u, b) for u, b in pre if not any(w in {x for x, _b in pre} for m in b for w in m)]
    if pre:
        done = 0
        for u, value in pre:
            try:
                ps.phase.substitute(u, value)
            except PathSumUnsupported:
                break
            ps.trace.append(Step("bsub", u, None, value))
            done += 1
        return done > 0
    if _COLUMNS.get() and len(digits) >= COLUMN_DIGITS and _try_columns(ps, occ, digits, s):
        return True
    v = _boundary_pivot(ps, b0)
    if v is None:
        return False
    top = digits[-1]
    hit = [c.denominator for m, c in ps.phase.terms.items() if v in m and top not in m]
    saved = None
    if hit and _lift_bound(len(b0) - 1, math.lcm(*hit)) > XOR_LIFT_TERMS:
        saved = dict(ps.phase.terms)
    _drop_terms(ps, occ[top])
    value = frozenset(b0 - {frozenset({v})})
    try:
        ps.phase.substitute(v, value)
    except PathSumUnsupported:
        if saved is None:
            raise
        _restore(ps.phase, saved)
        return False
    ps.constraints.append(b0)
    ps.path.discard(top)
    ps.sqrt2 += 2
    ps.trace.append(Step("hh_constraint", top, None, b0))
    ps.trace.append(Step("bsub", v, None, value))
    return True


COLUMN_DIGITS = 8
"""The fewest digits of a group :func:`_try_low_digit` sums by :func:`_try_columns`."""

_COLUMNS: ContextVar[bool] = ContextVar("pathsum_columns", default=False)
"""Whether :func:`_try_low_digit` may take :func:`_try_columns`."""


@contextmanager
def dyadic_columns() -> Iterator[None]:
    """A scope in which :func:`reduce` sums dyadic groups of at least :data:`COLUMN_DIGITS`
    digits by :func:`_try_columns`."""
    token = _COLUMNS.set(True)
    try:
        yield
    finally:
        _COLUMNS.reset(token)


def _column_digits(columns: list[list[F2Poly]]) -> list[F2Poly]:
    """The binary digits, as F_2 polynomials, of ``Sum_i 2^i (sum of the 0/1 items of column
    i)`` below ``2^len(columns)``: digit i is the XOR of column i, and digit j of its count, the
    elementary symmetric polynomial e_(2^j) over F_2, joins column i + j."""
    k = len(columns)
    cols = [list(c) for c in columns]
    out: list[F2Poly] = []
    for i in range(k):
        items = [x for x in cols[i] if x]
        top = 0
        while i + top + 1 < k and 1 << (top + 1) <= len(items):
            top += 1
        e: list[F2Poly] = [ONE] + [frozenset()] * (1 << top)
        for x in items:
            for t in range(len(e) - 1, 0, -1):
                if e[t - 1]:
                    e[t] = f2_add(e[t], f2_mul(e[t - 1], x))
        out.append(e[1])
        for j in range(1, top + 1):
            if e[1 << j]:
                cols[i + j].append(e[1 << j])
    return out


def _try_columns(
    ps: PathSum,
    occ: Mapping[int, list[tuple[Mono, Fraction]]],
    digits: Sequence[int],
    s: Mapping[Mono, int],
) -> bool:
    """[Dyadic] as constraints: Sum_Y exp(2 pi i Y S / 2^k) = 2^k [S = 0 mod 2^k]. With S =
    +-C + R, C = Sum_i 2^i c_i over boundary variables c_i in no other monomial of S, phase term,
    constraint or amplitude exponent, the sum is 2^k Prod_i [c_i = digit i of -+R]
    (:func:`_column_digits` of R's coefficients mod 2^k by binary digit); False when a digit
    reads a path variable."""
    k = len(digits)
    mod = 1 << k
    group = {m for d in digits for m, _c in occ.get(d, [])}
    taken = {v for c in ps.constraints for m in c for v in m} | ps.amp_vars()
    taken |= {v for m in ps.phase.terms if m not in group for v in m}
    taken |= {v for m in s if len(m) > 1 for v in m}
    for sign in (1, -1):
        chosen: list[int] = []
        for i in range(k):
            want = (sign << i) % mod
            c = next(
                (
                    u
                    for u in sorted(ps.boundary)
                    if s.get(frozenset({u}), 0) % mod == want and u not in taken and u not in chosen
                ),
                None,
            )
            if c is None:
                break
            chosen.append(c)
        if len(chosen) < k:
            continue
        picked = {frozenset({c}) for c in chosen}
        columns: list[list[F2Poly]] = [[] for _ in range(k)]
        for m in sorted(s, key=_mono_key):
            if m in picked:
                continue
            t = (-sign * s[m]) % mod
            for j in range(k):
                if t >> j & 1:
                    columns[j].append(frozenset({m}))
        rows = [
            f2_add(d, frozenset({frozenset({c})}))
            for c, d in zip(chosen, _column_digits(columns), strict=True)
        ]
        if any(v in ps.path for r in rows for m in r for v in m):
            return False
        for d in digits:
            _drop_terms(ps, occ.get(d, []))
            ps.path.discard(d)
        ps.constraints.extend(rows)
        ps.sqrt2 += 2 * k
        ps.trace.append(
            Step("dyadic_columns", digits[0], None, None, tuple(digits), (), tuple(rows))
        )
        return True
    return False


def _try_dyadic(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Dyadic]: Sum_{Y in Z_2^k} exp(2 pi i Y S / 2^k) = Sum_{y' in Z_2^k} (-1)^(Sum_j y'_j
    b_j), b_j the j-th binary digit of S as an F_2 polynomial; :func:`_try_low_digit` first."""
    for y in sorted(ps.path):
        found = _dyadic_group(y, ps, occ)
        if found is None:
            continue
        digits, s, k = found
        if _try_low_digit(ps, occ, digits, s):
            return True
        poly = tuple(sorted((tuple((v, 1) for v in sorted(m)), c) for m, c in s.items() if c))
        bits: list[F2Poly] = []
        for j in range(k):
            mod = 1 << (k - j)
            b = frozenset(m for m, c in s.items() if c % 2)
            bits.append(b)
            lift = int_lift(b, mod)
            rest: dict[Mono, int] = {}
            for m in set(s) | set(lift):
                v = (s.get(m, 0) - lift.get(m, 0)) % mod
                if v % 2:
                    raise PathSumError("dyadic digit: an odd remainder")
                if v // 2:
                    rest[m] = v // 2
            s = rest
        for z in digits:
            _drop_terms(ps, occ.get(z, []))
            ps.path.discard(z)
        taken = [*ps.boundary, *ps.path, *digits, *ps.phase.variables(), *_carried_vars(ps)]
        top = max(taken) + 1
        fresh = tuple(range(top, top + k))
        half = Fraction(1, 2)
        for f, b in zip(fresh, bits, strict=True):
            ps.path.add(f)
            if isinstance(ps.phase.terms, _Indexed):
                ps.phase.terms.absent.add(f)
            for m in b:
                ps.phase.add(m | {f}, half)
        ps.trace.append(Step("dyadic", y, None, None, tuple(digits), fresh, tuple(bits), poly))
        return True
    return False


def _try_rem(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Rem] for a monomial quotient: y m / 2 forces m = 0, so terms divisible by m drop."""
    for y in sorted(ps.path):
        q = _quotient(occ, y)
        if q is None or len(q) != 1:
            continue
        (m,) = q
        if not m:
            continue
        hit = [t for t in ps.phase.terms if m <= t and y not in t]
        if not hit:
            continue
        for t in hit:
            del ps.phase.terms[t]
        ps.trace.append(Step("rem", y, None, q))
        return True
    return False


def _try_hh_constraint(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    for y in sorted(ps.path):
        terms = occ.get(y, [])
        q = _hh_quotient(y, terms)
        if q is None or not q:
            continue
        if any(v in ps.path for m in q for v in m):
            continue
        _drop_terms(ps, terms)
        mono = next((m for m in q if m), EMPTY)
        if len(q) == 2 and EMPTY in q and len(mono) > 1:
            ps.constraints.extend(frozenset({EMPTY, frozenset({v})}) for v in sorted(mono))
        else:
            ps.constraints.append(q)
        ps.path.discard(y)
        ps.sqrt2 += 2
        ps.trace.append(Step("hh_constraint", y, None, q))
        return True
    return False


PAIR_MONOS = 64
"""The longest [HHnl] value :func:`reduce` takes before it tries the gated reduction."""


GATE_MONOS = 4096
"""The most monomials of the amplitude exponents, and of a product of a context's polynomials,
in the gated reduction."""


class _LongPair(Exception):
    """An [HHnl] value or the amplitude exponents above their limit."""


def _try_hh_nl(
    ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]], limit: float = math.inf
) -> bool:
    """[HHnl]: y Q / 2 + y' Q' / 2, y and y' in neither quotient: y' := y + y Q, factor 2;
    _LongPair for a value of more than ``limit`` monomials."""
    forms = {}
    for y in sorted(ps.path):
        q = _quotient(occ, y)
        if q:
            forms[y] = q
    for y, q in forms.items():
        qv = {v for m in q for v in m}
        for y2, q2 in forms.items():
            if y2 <= y or y2 in qv or y in {v for m in q2 for v in m}:
                continue
            value = frozenset({frozenset({y})} ^ {m | {y} for m in q})
            if len(value) > limit:
                raise _LongPair
            ps.phase.substitute(y2, value)
            ps.path.discard(y2)
            ps.sqrt2 += 2
            ps.trace.append(Step("hh_nl", y, y2, value))
            return True
    return False


def _fold_amps(ps: PathSum) -> None:
    """Amplitude atoms with a constant exponent into the constant; a zero base with an exponent
    free of path variables into the constraint ``F = 0``."""
    keep = []
    for a, f in ps.amps:
        if not f:
            continue
        if f == ONE:
            ps.const = ps.const * a
        elif a.is_zero and not any(v in ps.path for m in f for v in m):
            ps.constraints.append(f)
        else:
            keep.append((a, f))
    ps.amps = keep


def _try_average(ps: PathSum) -> bool:
    """[Average]: y in no phase term or constraint, its atoms alpha^(f (1 + y)) and
    beta^(f y), f free of y: Sum_y = 2 ((alpha + beta) / 2)^f."""
    phase_vars = ps.phase.variables()
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    for y in sorted(ps.path & ps.amp_vars() - phase_vars - cons_vars):
        alpha, beta = Cyclo.rational(1), Cyclo.rational(1)
        guard: F2Poly | None = None
        hit = []
        ok = True
        for i, (a, f) in enumerate(ps.amps):
            if not any(y in m for m in f):
                continue
            quotient = frozenset(m - {y} for m in f if y in m)
            rest = frozenset(m for m in f if y not in m)
            if guard is None:
                guard = quotient
            if quotient != guard or rest not in (frozenset(), guard):
                ok = False
                break
            if rest:
                alpha = alpha * a
            else:
                beta = beta * a
            hit.append(i)
        if not ok or guard is None:
            continue
        ps.amps = [t for i, t in enumerate(ps.amps) if i not in hit]
        ps.amps.append(((alpha + beta).scale(Fraction(1, 2)), guard))
        ps.path.discard(y)
        ps.sqrt2 += 2
        ps.trace.append(Step("average", y, None, guard))
        _fold_amps(ps)
        return True
    return False


def _try_pin(ps: PathSum) -> bool:
    """[Pin]: a path variable y in a constraint ``y + B``, B free of y: y := B throughout, the
    constraint dropped."""
    for y in sorted(ps.path):
        single = frozenset({y})
        for c in ps.constraints:
            if single not in c or any(y in m for m in c if m != single):
                continue
            value = frozenset(c - {single})
            ps.constraints.remove(c)
            ps.phase.substitute(y, value)
            ps.constraints = [f2_substitute(q, y, value) for q in ps.constraints]
            ps.amps = [(a, f2_substitute(f, y, value)) for a, f in ps.amps]
            ps.path.discard(y)
            ps.trace.append(Step("pin", y, None, value))
            _fold_amps(ps)
            return True
    return False


def _try_average_half(ps: PathSum) -> bool:
    """[Average] through a half phase: y in no constraint, its phase terms y Q / 2 with Q free
    of path variables, its atoms alpha^(1 + y) and beta^y: Sum_y = 2 ((alpha + beta) /
    2)^(1 + Q) ((alpha - beta) / 2)^Q."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    occ = _occurrences(ps.phase, ps.path)
    for y in sorted(ps.path & ps.amp_vars() - cons_vars):
        q = _quotient(occ, y)
        if not q or any(v in ps.path for m in q for v in m):
            continue
        alpha, beta = Cyclo.rational(1), Cyclo.rational(1)
        hit = []
        for i, (a, f) in enumerate(ps.amps):
            if not any(y in m for m in f):
                continue
            if f == frozenset({EMPTY, frozenset({y})}):
                alpha = alpha * a
            elif f == frozenset({frozenset({y})}):
                beta = beta * a
            else:
                break
            hit.append(i)
        else:
            _drop_terms(ps, occ[y])
            ps.amps = [t for i, t in enumerate(ps.amps) if i not in hit]
            ps.amps.append(((alpha + beta).scale(Fraction(1, 2)), f2_add(ONE, q)))
            ps.amps.append(((alpha - beta).scale(Fraction(1, 2)), q))
            ps.path.discard(y)
            ps.sqrt2 += 2
            ps.trace.append(Step("average_half", y, None, q))
            _fold_amps(ps)
            return True
    return False


_INDICATORS: ContextVar[bool] = ContextVar("pathsum_indicators", default=False)
"""Whether :func:`reduce` may take :func:`_try_indicator`."""

_SIGNS: ContextVar[bool] = ContextVar("pathsum_signs", default=False)
"""Whether :func:`_try_indicator` writes its sign into the phase, not as an atom."""


@contextmanager
def zero_indicators(signs: bool = False) -> Iterator[None]:
    """A scope in which :func:`reduce` sums path variables of zero-base atoms by
    :func:`_try_indicator`, with ``signs`` its sign ``(-1)^F`` as the phase ``F / 2``."""
    token, held = _INDICATORS.set(True), _SIGNS.set(signs)
    try:
        yield
    finally:
        _SIGNS.reset(held)
        _INDICATORS.reset(token)


def _f2_or(polys: Iterable[F2Poly]) -> F2Poly:
    """The F_2 polynomial of the disjunction of ``polys``."""
    out = ONE
    for p in polys:
        out = f2_mul(out, f2_add(ONE, p))
    return f2_add(ONE, out)


def _try_indicator(ps: PathSum) -> bool:
    """[Indicator]: y in no constraint, its phase terms y L / 2, its atoms zero-base
    ``0^(y q + r)``, q and r free of y: with R the disjunction of the r and Q that of the q + r,
    Sum_y = 0^(R Q or (1 + R)(1 + Q) L) 2^((1 + R)(1 + Q)(1 + L)) (-1)^(R (1 + Q) L)."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    occ = _occurrences(ps.phase, ps.path)
    for y in sorted(ps.path & ps.amp_vars() - cons_vars):
        terms = occ.get(y, [])
        if any(c != Fraction(1, 2) for _m, c in terms):
            continue
        hit = [i for i, (_a, f) in enumerate(ps.amps) if any(y in m for m in f)]
        if not all(ps.amps[i][0].is_zero for i in hit):
            continue
        rs, qrs = [], []
        for i in hit:
            f = ps.amps[i][1]
            q = frozenset(m - {y} for m in f if y in m)
            r = frozenset(m for m in f if y not in m)
            rs.append(r)
            qrs.append(f2_add(q, r))
        big_l = frozenset(m - {y} for m, _c in terms)
        big_r, big_q = _f2_or(rs), _f2_or(qrs)
        both = f2_mul(f2_add(ONE, big_r), f2_add(ONE, big_q))
        _drop_terms(ps, terms)
        ps.amps = [t for i, t in enumerate(ps.amps) if i not in hit]
        ps.amps += [
            (Cyclo.rational(0), _f2_or((f2_mul(big_r, big_q), f2_mul(both, big_l)))),
            (Cyclo.rational(2), f2_mul(both, f2_add(ONE, big_l))),
        ]
        sign = f2_mul(f2_mul(big_r, f2_add(ONE, big_q)), big_l)
        if _SIGNS.get():
            for m in sign:
                ps.phase.add(m, Fraction(1, 2))
        else:
            ps.amps.append((Cyclo.rational(-1), sign))
        ps.path.discard(y)
        ps.trace.append(Step("indicator", y, None, big_l))
        _fold_amps(ps)
        return True
    return False


QUARTER_BASE = (Cyclo.rational(1) + Cyclo.root(Fraction(1, 4))).scale(Fraction(1, 2))
"""(1 + i) / 2, the atom base of [Quarter]."""


def quarter_digits(s: Mapping[Mono, int]) -> tuple[F2Poly, F2Poly]:
    """The F_2 polynomials ``b0``, ``b1`` with ``S = b0 + 2 b1`` mod 4 on Booleans, ``S`` an
    integer multilinear polynomial."""
    b0 = frozenset(m for m, c in s.items() if c % 2)
    lift = int_lift(b0, 4)
    b1: set[Mono] = set()
    for m in set(s) | set(lift):
        v = (s.get(m, 0) - lift.get(m, 0)) % 4
        if v % 2:
            raise PathSumError("quarter digit: an odd remainder")
        if v == 2:
            b1.add(m)
    return b0, frozenset(b1)


def _try_quarter(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Quarter]: y in no constraint, its phase terms y S / 4 with S free of path variables, S =
    b0 + 2 b1 mod 4: Sum_y = 2 ((1 + i) / 2)^b0 i^(3 b0 b1) [(1 + b0) b1 = 0]."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    for y in sorted(ps.path - cons_vars):
        terms = occ.get(y, [])
        if not terms or any(4 % c.denominator for _m, c in terms):
            continue
        if any(v in ps.path for m, _c in terms for v in m if v != y):
            continue
        sum_quarter(ps, y, terms)
        return True
    return False


def sum_quarter(ps: PathSum, y: int, terms: Sequence[tuple[Mono, Fraction]]) -> None:
    """[Quarter] on ``y`` with its phase terms ``terms`` of denominators dividing 4."""
    b0, b1 = quarter_digits({m - {y}: int(c * 4) % 4 for m, c in terms})
    _drop_terms(ps, terms)
    for mono, coeff in _lift_terms(sorted(f2_mul(b0, b1), key=_mono_key), Fraction(3, 4)):
        ps.phase.add(mono, coeff)
    ps.constraints.append(f2_mul(f2_add(ONE, b0), b1))
    ps.amps.append((QUARTER_BASE, b0))
    ps.path.discard(y)
    ps.sqrt2 += 2
    ps.trace.append(Step("quarter", y, None, None, values=(b0, b1)))
    _fold_amps(ps)


def turn_digits(s: Mapping[Mono, int], k: int) -> tuple[F2Poly, ...]:
    """The F_2 polynomials ``b_0 .. b_(k-1)`` with ``S = Sum_i 2^i b_i`` mod 2^k on Booleans,
    ``S`` an integer multilinear polynomial."""
    out: list[F2Poly] = []
    cur = {m: c % (1 << k) for m, c in s.items() if c % (1 << k)}
    for i in range(k):
        mod = 1 << (k - i)
        b = frozenset(m for m, c in cur.items() if c % 2)
        lift = int_lift(b, mod)
        nxt: dict[Mono, int] = {}
        for m in set(cur) | set(lift):
            v = (cur.get(m, 0) - lift.get(m, 0)) % mod
            if v % 2:
                raise PathSumError("turn digit: an odd remainder")
            if v:
                nxt[m] = v // 2
        out.append(b)
        cur = nxt
    return tuple(out)


def turn_values(k: int) -> list[int]:
    """The values ``s`` in ``[1, 2^k)`` other than ``2^(k-1)``, increasing."""
    return [s for s in range(1, 1 << k) if s != 1 << (k - 1)]


def turn_base(s: int, k: int) -> Cyclo:
    """``(1 + exp(2 pi i s / 2^k)) / 2``."""
    return (Cyclo.rational(1) + Cyclo.root(Fraction(s, 1 << k))).scale(Fraction(1, 2))


def turn_indicator(bs: Sequence[F2Poly], s: int) -> F2Poly:
    """The F_2 polynomial that is 1 exactly where the digits ``bs``, low digit first, spell
    ``s``: ``Prod_i (b_i + 1 + s_i)``."""
    out = ONE
    for i, b in enumerate(bs):
        out = f2_mul(out, b if (s >> i) & 1 else f2_add(ONE, b))
    return out


def turn_indicators(bs: Sequence[F2Poly]) -> list[F2Poly]:
    """``turn_indicator(bs, s)`` for every ``s`` in ``[0, 2^len(bs))``, indexed by ``s``, the
    last few digit lists memoised."""
    return list(_turn_table(tuple(bs)))


@lru_cache(maxsize=8)
def _turn_table(bs: tuple[F2Poly, ...]) -> tuple[F2Poly, ...]:
    """The table of :func:`turn_indicators`: the products over each prefix of the digits taken
    largest polynomial first shared, monomials as bitmasks."""
    names = sorted({v for b in bs for m in b for v in m})
    bit = {v: 1 << i for i, v in enumerate(names)}

    def enc(p: F2Poly) -> set[int]:
        out: set[int] = set()
        for m in p:
            out ^= {sum(bit[v] for v in m)}
        return out

    prods: dict[int, set[int]] = {0: {0}}
    for i in sorted(range(len(bs)), key=lambda i: (-len(bs[i]), i)):
        one, zero = enc(bs[i]), enc(f2_add(ONE, bs[i]))
        nxt: dict[int, set[int]] = {}
        for s, prod in prods.items():
            nxt[s] = _bmul(prod, zero) if prod else set()
            nxt[s | 1 << i] = _bmul(prod, one) if prod else set()
        prods = nxt
    decoded: dict[int, Mono] = {}

    def dec(k: int) -> Mono:
        mono = decoded.get(k)
        if mono is None:
            mono = decoded[k] = frozenset(v for i, v in enumerate(names) if k >> i & 1)
        return mono

    return tuple(frozenset(dec(k) for k in prods[s]) for s in range(1 << len(bs)))


def _try_turn(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Turn]: y in no constraint, its phase terms y S / 2^k (k >= 3) with S free of path
    variables, digits b_i: Sum_y = 2 Prod_s ((1 + zeta^s) / 2)^[b = s] [b != 2^(k-1)], s over
    turn_values(k), zeta = exp(2 pi i / 2^k)."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    for y in sorted(ps.path - cons_vars):
        terms = occ.get(y, [])
        if not terms:
            continue
        den = _dyadic_denominator(terms)
        if den < 8:
            continue
        if any(v in ps.path for m, _c in terms for v in m if v != y):
            continue
        k = den.bit_length() - 1
        bs = turn_digits({m - {y}: int(c * den) % den for m, c in terms}, k)
        _drop_terms(ps, terms)
        table = turn_indicators(bs)
        ps.constraints.append(table[1 << (k - 1)])
        ps.amps.extend((turn_base(s, k), table[s]) for s in turn_values(k))
        ps.path.discard(y)
        ps.sqrt2 += 2
        ps.trace.append(Step("turn", y, None, None, values=bs))
        _fold_amps(ps)
        return True
    return False


def _try_turn_held(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Turn] with S reading path variables: y in no constraint or amplitude exponent, its phase
    terms y S / 2^k (k >= 3), digits b_i: Sum_y = 2 0^[b = 2^(k-1)] Prod_s ((1 + zeta^s) /
    2)^[b = s], s over turn_values(k); the zero atom a constraint when it reads only boundary
    variables."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    for y in sorted(ps.path - cons_vars - ps.amp_vars()):
        terms = occ.get(y, [])
        if not terms:
            continue
        den = _dyadic_denominator(terms)
        if den < 8:
            continue
        k = den.bit_length() - 1
        bs = turn_digits({m - {y}: int(c * den) % den for m, c in terms}, k)
        _drop_terms(ps, terms)
        table = turn_indicators(bs)
        zero = table[1 << (k - 1)]
        if all(v in ps.boundary for m in zero for v in m):
            ps.constraints.append(zero)
        else:
            ps.amps.append((Cyclo.rational(0), zero))
        for s in turn_values(k):
            f = table[s]
            if f == ONE:
                ps.const = ps.const * turn_base(s, k)
            elif f:
                ps.amps.append((turn_base(s, k), f))
        ps.path.discard(y)
        ps.sqrt2 += 2
        ps.trace.append(Step("turn_held", y, None, None, values=bs))
        return True
    return False


def ctx_value(g: F2Poly, ctx: Sequence[F2Poly], n: int) -> int | None:
    """The value of ``g`` where the polynomials ``ctx`` take the bits of ``n``, low bit first,
    or None when ``g`` is not 0, 1, a ``ctx`` entry or one plus it."""
    const = 1 if EMPTY in g else 0
    rest = frozenset(m for m in g if m)
    if not rest:
        return const
    if rest not in ctx:
        return None
    return const ^ ((n >> ctx.index(rest)) & 1)


def _try_gate(ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]]) -> bool:
    """[Turn] with one digit: y in no constraint or amplitude exponent, its phase terms y Q / 2:
    Sum_y = 2 0^Q, for the y whose Q reads the fewest variables."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    best: tuple[int, int, int] | None = None
    for y in ps.path - cons_vars - ps.amp_vars():
        q = _quotient(occ, y)
        if not q:
            continue
        key = (len({v for m in q for v in m}), len(q), y)
        if best is None or key < best:
            best = key
    if best is None:
        return False
    y = best[2]
    q = _quotient(occ, y) or frozenset()
    _drop_terms(ps, occ[y])
    ps.amps.append((Cyclo.rational(0), q))
    ps.path.discard(y)
    ps.sqrt2 += 2
    ps.trace.append(Step("turn_held", y, None, None, values=(q,)))
    return True


type _CtxParts = list[tuple[int, Cyclo, F2Poly, F2Poly]]


def _ctx_plan(
    ps: PathSum, occ: Mapping[int, list[tuple[Mono, Fraction]]], y: int, inner: bool
) -> tuple[F2Poly, _CtxParts, list[F2Poly]] | None:
    """The quotient Q of ``y``, its atoms (index, base, exponent at y = 0, at y = 1) and its
    context for :func:`_try_average_ctx`, or None when the rule does not apply."""
    terms = occ.get(y, [])
    q = _hh_quotient(y, terms) if terms else frozenset()
    if q is None:
        return None
    parts = []
    for i, (a, f) in enumerate(ps.amps):
        if any(y in m for m in f):
            f0 = frozenset(m for m in f if y not in m)
            parts.append((i, a, f0, f2_add(f0, frozenset(m - {y} for m in f if y in m))))
    read = [q] + [g for _i, _a, f0, f1 in parts for g in (f0, f1)]
    if not inner and any(v in ps.path for g in read for m in g for v in m):
        return None
    ctx: list[F2Poly] = []
    for g in read:
        rest = frozenset(m for m in g if m)
        if rest and rest not in ctx:
            ctx.append(rest)
    if len(ctx) > 4 or inner and math.prod(len(g) + 1 for g in ctx) > GATE_MONOS:
        return None
    return q, parts, ctx


def _try_average_ctx(ps: PathSum, inner: bool = False) -> bool:
    """[Average] on a context: y in no constraint, its phase terms y Q / 2 (or none), its atoms
    alpha^(F0 + y F1), Q, F0, F1 free of path variables and each 0, 1, C_i or 1 + C_i for at most
    four polynomials C_i: Sum_y = 2 Prod_N ((v0(N) + (-1)^Q(N) v1(N)) / 2)^[C = N], v_b(N) the
    product of the atoms on 1 at y = b and C = N; with ``inner`` Q, F0, F1 may read path
    variables, and the y of the shortest context is taken."""
    cons_vars = {v for c in ps.constraints for m in c for v in m}
    occ = _occurrences(ps.phase, ps.path)
    best: tuple[int, int, int] | None = None
    plan = None
    for y in sorted(ps.path & ps.amp_vars() - cons_vars):
        found = _ctx_plan(ps, occ, y, inner)
        if found is None:
            continue
        key = (len(found[2]), len({v for g in found[2] for m in g for v in m}), y)
        if best is None or key < best:
            best, plan = key, found
        if not inner:
            break
    if best is None or plan is None:
        return False
    y, (q, parts, ctx) = best[2], plan
    new: list[tuple[Cyclo, F2Poly]] = []
    for n in range(1 << len(ctx)):
        v0, v1 = Cyclo.rational(1), Cyclo.rational(1)
        for _i, a, f0, f1 in parts:
            if ctx_value(f0, ctx, n):
                v0 = v0 * a
            if ctx_value(f1, ctx, n):
                v1 = v1 * a
        tot = v0 - v1 if ctx_value(q, ctx, n) else v0 + v1
        new.append((tot.scale(Fraction(1, 2)), turn_indicator(ctx, n)))
    hit = {i for i, *_ in parts}
    _drop_terms(ps, occ.get(y, []))
    ps.amps = [t for i, t in enumerate(ps.amps) if i not in hit] + new
    ps.path.discard(y)
    ps.sqrt2 += 2
    ps.trace.append(Step("average_ctx", y, None, q, values=tuple(ctx)))
    _fold_amps(ps)
    return True


def reduce(ps: PathSum) -> PathSum:
    """``ps`` with [Elim], [HH] on a path pivot, [HHgen], [omega], [Dyadic] (or [BSub] and [HH]
    for a boundary low digit), [Rem], [HH] on a boundary constraint, [HHnl], [Quarter] and
    [Average] applied to a fixpoint, in that order, the lowest variable first, and [Turn] when
    none applies; variables in an amplitude exponent take only [Pin], [Average] and [Average]
    through a half phase ([Indicator] in :func:`zero_indicators`), and substitutions reach the
    exponents. When path variables are left,
    the reduction again with [Turn] on S reading path variables tried first and [Average] on a
    context, then with [Turn] on one digit in place of [HHnl], each taken when it leaves none;
    an [HHnl] value above PAIR_MONOS puts these two first."""
    out: PathSum | None = None
    try:
        out = _reduce(ps, False, limit=PAIR_MONOS)
    except _LongPair:
        pass
    if out is None or (out.path and not out.is_zero):
        paired = out is None or any(step.rule == "hh_nl" for step in out.trace)
        for start, gated in ((ps, False), (ps if out is None or paired else out, True)):
            try:
                alt = _reduce(start, not gated, gated, PAIR_MONOS)
            except _LongPair:
                continue
            if not alt.path:
                return alt
    return _reduce(ps, False) if out is None else out


def _reduce(ps: PathSum, held: bool, gated: bool = False, limit: float = math.inf) -> PathSum:
    """reduce's rules to a fixpoint, with ``held`` [Turn] on S reading path variables first and
    [Average] on a context, with ``gated`` _try_gate in place of [HHnl], whose values have at
    most ``limit`` monomials."""
    out = ps.copy()
    out.phase.terms = terms = _Indexed(out.phase.terms, out.boundary)
    terms.absent = out.path.difference(terms.index)
    _fold_amps(out)
    try:
        _reduce_loop(out, held, gated, limit)
    finally:
        out.phase.terms = dict(out.phase.terms)
    return out


def _reduce_loop(out: PathSum, held: bool, gated: bool, limit: float) -> None:
    """:func:`_reduce`'s rounds on ``out`` in place, the path variables of amplitude exponents
    and constraints kept from the balanced rules."""
    carried = bool(out.path & _carried_vars(out))
    bound = _TERM_LIMIT.get()
    most = None if bound is None else max(bound[0], bound[1] * len(out.phase.terms))
    while out.path and not out.is_zero:
        if most is not None and len(out.phase.terms) > most:
            raise PathSumUnsupported(f"over {most} phase terms in reduction")
        if isinstance(out.phase.terms, _Indexed):
            out.phase.terms.absent &= out.path
        if out.amps or carried:
            carried = True
            if gated and sum(len(f) for _a, f in out.amps) > GATE_MONOS:
                raise _LongPair
            blocked = out.path & _carried_vars(out)
            out.path -= blocked
            before = (frozenset(out.path), len(out.trace))
            _reduce_round(out, held, gated, limit)
            stepped = len(out.trace) != before[1]
            out.path |= blocked
            if stepped:
                last = out.trace[-1]
                for sub in ("hh_pivot", "hh_gen"):
                    if last.rule == sub and last.pivot is not None and last.value is not None:
                        out.amps = [
                            (a, f2_substitute(f, last.pivot, last.value)) for a, f in out.amps
                        ]
                _fold_amps(out)
                continue
            if _try_pin(out) or _try_average(out) or _try_average_half(out):
                continue
            if _INDICATORS.get() and _try_indicator(out):
                continue
            if (held or gated) and _try_average_ctx(out, gated):
                continue
            if _turn_round(out):
                continue
            break
        if not _reduce_round(out, held, gated, limit) and not _turn_round(out):
            break
        carried = out.trace[-1].rule == "turn_held"


def _carried_vars(ps: PathSum) -> set[int]:
    """The variables of the amplitude exponents and the constraints."""
    return ps.amp_vars() | {v for c in ps.constraints for m in c for v in m}


def _turn_round(out: PathSum) -> bool:
    """[Turn] on a path variable no amplitude exponent or constraint carries, those carried
    counted off the path, or False."""
    blocked = out.path & _carried_vars(out)
    out.path -= blocked
    try:
        return bool(out.path) and _try_turn(out, _occurrences(out.phase, out.path))
    finally:
        out.path |= blocked


def _reduce_round(
    out: PathSum, held: bool = False, gated: bool = False, limit: float = math.inf
) -> bool:
    """One rule application of reduce's balanced rules, with ``held`` [Turn] on S reading path
    variables first, with ``gated`` _try_gate in place of [HHnl], or False."""
    if not out.path:
        return False
    occ = _occurrences(out.phase, out.path)
    return (
        (held and _try_turn_held(out, occ))
        or _try_elim(out, occ)
        or _try_hh_pivot(out, occ)
        or _try_hh_gen(out, occ)
        or _try_omega(out, occ)
        or _try_dyadic(out, occ)
        or _try_rem(out, occ)
        or _try_hh_constraint(out, occ)
        or (_try_gate(out, occ) if gated else _try_hh_nl(out, occ, limit))
        or _try_quarter(out, occ)
    )


# -- canonical form ----------------------------------------------------------------------


@dataclass(frozen=True)
class Canon:
    """A reduced path sum with no path variable: ``const * exp(2 pi i phase) * [rows]``. Each
    row sets a pivot boundary variable to an F_2 polynomial (monomials, XOR) of the free
    variables; the phase is over the free variables; ``support``, when not empty, is the
    indicator (an F_2 polynomial) the free variables must satisfy; ``parity`` holds phase terms
    ``c [g]`` kept unlifted, g an F_2 polynomial of boundary variables, pivots read through the
    rows."""

    zero: bool
    rows: tuple[tuple[int, tuple[tuple[int, ...], ...]], ...]
    phase: tuple[tuple[tuple[int, ...], Fraction], ...]
    const: Cyclo
    boundary: tuple[int, ...]
    support: tuple[tuple[int, ...], ...] = ()
    amps: tuple[tuple[tuple[tuple[int, ...], ...], Cyclo], ...] = ()
    parity: tuple[tuple[tuple[tuple[int, ...], ...], Fraction], ...] = ()

    def same(self, other: Canon) -> bool:
        """Whether both forms carry the same data, so denote one function."""
        if self.zero or other.zero:
            return self.zero and other.zero
        return (
            self.boundary == other.boundary
            and self.rows == other.rows
            and self.support == other.support
            and len(self.amps) == len(other.amps)
            and all(
                a[0] == b[0] and a[1] == b[1] for a, b in zip(self.amps, other.amps, strict=True)
            )
            and self.phase == other.phase
            and self.parity == other.parity
            and self.const == other.const
        )

    def value(self, values: Mapping[int, int]) -> Cyclo:
        """The entry at a full boundary assignment."""
        if self.zero:
            return Cyclo.rational(0)
        if self.support and _f2_eval(self.support, values) != 1:
            return Cyclo.rational(0)
        scale = Cyclo.rational(1)
        for expo, base in self.amps:
            if _f2_eval(expo, values):
                scale = scale * base
        for pivot, rest in self.rows:
            if values[pivot] != _f2_eval(rest, values):
                return Cyclo.rational(0)
        turns = sum(
            (c for m, c in self.phase if all(values[v] for v in m)),
            Fraction(0),
        )
        for g, c in self.parity:
            if _f2_eval(g, values):
                turns += c
        return scale * self.const * Cyclo.root(turns)

    def support_point(self) -> dict[int, int]:
        """The support point with every free variable 0."""
        return self.complete({})

    def complete(self, free: Mapping[int, int]) -> dict[int, int]:
        """The support point with the given free values, the rest of the free variables 0."""
        pivots = {p for p, _r in self.rows}
        values = {v: int(free.get(v, 0)) for v in self.boundary if v not in pivots}
        for pivot, rest in self.rows:
            values[pivot] = _f2_eval(rest, values)
        return values

    @property
    def affine(self) -> bool:
        """Whether every row is affine."""
        return all(len(m) <= 1 for _p, rest in self.rows for m in rest)


def _f2_eval(rest: Iterable[Iterable[int]], values: Mapping[int, int]) -> int:
    return sum(1 for m in rest if all(values[v] for v in m)) % 2


def eliminate(
    constraints: Iterable[F2Poly], boundary: Sequence[int]
) -> list[tuple[int, F2Poly]] | list[None] | None:
    """Gauss-Jordan elimination over F_2 polynomials, in passes over the variables ascending
    until no pivot is found: each pivot is a variable occurring in a constraint only as a
    degree-one monomial, substituted out of every other constraint and row. Returns (pivot,
    polynomial) rows, ``[None]`` when a constraint is the constant one, and None when a
    constraint is left without a pivot."""
    work = sorted({c for c in constraints if c}, key=lambda c: sorted(_mono_key(m) for m in c))
    rows: list[tuple[int, F2Poly]] = []
    if any(c == frozenset({EMPTY}) for c in work):
        return [None]
    progress = True
    while work and progress:
        progress = False
        for v in sorted(set(boundary) - {q for q, _r in rows}):
            single = frozenset({v})
            hit = next(
                (c for c in work if single in c and not any(v in m for m in c if m != single)),
                None,
            )
            if hit is None:
                continue
            work.remove(hit)
            rest = frozenset(hit - {single})
            work = [f2_substitute(c, v, rest) for c in work]
            rows = [(q, f2_substitute(r, v, rest)) for q, r in rows]
            rows.append((v, rest))
            work = [c for c in work if c]
            progress = True
            if any(c == frozenset({EMPTY}) for c in work):
                return [None]
    if work:
        return None
    return sorted(rows, key=lambda r: r[0])


def _bmul(a: set[int], b: set[int]) -> set[int]:
    """The product of two F_2 polynomials over bitmask monomials."""
    out: set[int] = set()
    for x in a:
        for y in b:
            k = x | y
            if k in out:
                out.remove(k)
            else:
                out.add(k)
    return out


def _f2_substitute_all(
    polys: Sequence[F2Poly], pivots: Sequence[tuple[int, F2Poly]]
) -> list[F2Poly]:
    """Each of ``polys`` with every pivot replaced by its polynomial in turn, over bitmask
    monomials."""
    if not polys or not pivots:
        return list(polys)
    names = sorted(
        {v for p in polys for m in p for v in m}
        | {v for q, r in pivots for v in (q, *(u for m in r for u in m))}
    )
    bit = {v: 1 << i for i, v in enumerate(names)}

    def enc(p: F2Poly) -> set[int]:
        out: set[int] = set()
        for m in p:
            out ^= {sum(bit[v] for v in m)}
        return out

    work = [enc(p) for p in polys]
    for q, r in pivots:
        b, value = bit[q], enc(r)
        work = [_bsub(p, b, value) if any(x & b for x in p) else p for p in work]
    decoded: dict[int, Mono] = {}

    def dec(k: int) -> Mono:
        mono = decoded.get(k)
        if mono is None:
            mono = decoded[k] = frozenset(v for i, v in enumerate(names) if k >> i & 1)
        return mono

    return [frozenset(dec(k) for k in p) for p in work]


def _bsub(p: set[int], bit: int, value: set[int]) -> set[int]:
    """``p`` with the variable at ``bit`` replaced by ``value``, over bitmask monomials."""
    out: set[int] = set()
    for x in p:
        for k in ((x & ~bit) | y for y in value) if x & bit else (x,):
            if k in out:
                out.remove(k)
            else:
                out.add(k)
    return out


def boolean_eliminate(
    constraints: Iterable[F2Poly], boundary: Sequence[int]
) -> tuple[list[tuple[int, F2Poly]], F2Poly]:
    """Rows and residual indicator of nonlinear F_2 constraints: the support indicator g =
    Prod (1 + c) (the Boolean ideal of the constraints is the principal ideal of 1 + g); each
    variable v ascending with g = v A + B and B (A + B) = 0 is determined, v = A + B on the
    support, and is substituted out of g and the rows. An empty indicator is the empty
    support. Monomials are bitmasks internally."""
    cons = [c for c in constraints if c]
    names = sorted({v for c in cons for m in c for v in m} | set(boundary))
    bit = {v: 1 << i for i, v in enumerate(names)}

    def enc(p: F2Poly) -> set[int]:
        out: set[int] = set()
        for m in p:
            k = sum(bit[v] for v in m)
            if k in out:
                out.remove(k)
            else:
                out.add(k)
        return out

    def dec(p: set[int]) -> F2Poly:
        return frozenset(frozenset(v for v in names if k & bit[v]) for k in p)

    g: set[int] = {0}
    for c in cons:
        g = _bmul(g, {0} ^ enc(c))
        if not g:
            return [], frozenset()
    rows: list[tuple[int, set[int]]] = []
    for v in sorted(boundary):
        b_v = bit[v]
        a = {k & ~b_v for k in g if k & b_v}
        if not a:
            continue
        b = {k for k in g if not k & b_v}
        value = a ^ b
        if _bmul(b, value):
            continue
        g = _bsub(g, b_v, value)
        rows = [(q, _bsub(r, b_v, value)) for q, r in rows]
        rows.append((v, value))
    return sorted(((q, dec(r)) for q, r in rows), key=lambda r: r[0]), dec(g)


def _zero_canon(boundary: tuple[int, ...]) -> Canon:
    return Canon(True, (), (), Cyclo.rational(0), boundary)


def canonical(
    ps: PathSum, parity: bool = False, pivots: Collection[int] | None = None
) -> Canon | None:
    """The canonical form of a reduced path sum, solved for variables of ``pivots`` (default the
    boundary); None when a path variable remains. Constraints without a degree-one pivot go
    through boolean_eliminate; atoms of one base on complementary exponents go into the
    constant, and phase monomials zero on the support are dropped. With ``parity``, once a
    pivot's XOR lift raises, every term on that pivot or a later one is kept unsubstituted as a
    parity term, and so is an atom whose lift raises."""
    if ps.is_zero:
        return _zero_canon(ps.boundary)
    if ps.path:
        return None
    if ps.amps:
        ps = ps.copy()
        _fold_amps(ps)
        if ps.is_zero:
            return _zero_canon(ps.boundary)
    rows = eliminate(ps.constraints, ps.boundary if pivots is None else sorted(pivots))
    support: F2Poly = ONE
    if rows is None:
        rows, support = boolean_eliminate(ps.constraints, ps.boundary)
        if not support:
            return _zero_canon(ps.boundary)
    if rows and rows[0] is None:
        return _zero_canon(ps.boundary)
    solved = cast(list[tuple[int, F2Poly]], rows)

    phase = ps.phase.copy()
    held: dict[F2Poly, Fraction] = {}
    for i, (pivot, rest) in enumerate(solved):
        if not parity:
            phase.substitute(pivot, rest)
            continue
        try:
            phase.substitute(pivot, rest)
        except PathSumUnsupported:
            raw = {p for p, _r in solved[i:]}
            for m, c in [(m, c) for m, c in phase.terms.items() if m & raw]:
                del phase.terms[m]
                _parity_add(held, frozenset({m}), c)
            break
    amps = list(zip((a for a, _f in ps.amps), _f2_substitute_all([f for _a, f in ps.amps], solved)))
    const = with_sqrt2(ps.const, ps.sqrt2)
    merged: dict[F2Poly, Cyclo] = {}
    for a, f in amps:
        if not f:
            continue
        if f == ONE:
            const = const * a
            continue
        terms = [(e, q) for e, q in a.c.items() if q]
        if len(terms) == 1 and abs(terms[0][1]) == 1:
            ((e, q),) = terms
            turns = (Fraction(e, a.n) + (Fraction(1, 2) if q < 0 else 0)) % 1
            try:
                lifted = _lift_terms(sorted(f, key=_mono_key), turns)
            except PathSumUnsupported:
                if not parity:
                    raise
                _parity_add(held, f, turns)
                continue
            for mono, coeff in lifted:
                phase.add(mono, coeff)
            continue
        merged[f] = merged[f] * a if f in merged else a
    for f in sorted(merged, key=lambda p: sorted(_mono_key(m) for m in p)):
        g = f2_add(ONE, f)
        if f in merged and g in merged and merged[f] == merged[g]:
            const = const * merged.pop(f)
            del merged[g]
    if support != ONE:
        for mono in [m for m in phase.terms if m and not f2_mul(frozenset({m}), support)]:
            del phase.terms[mono]
    c0 = phase.terms.pop(EMPTY, Fraction(0)) + held.pop(ONE, Fraction(0))
    if c0:
        const = const * Cyclo.root(c0)
    if const.is_zero:
        return _zero_canon(ps.boundary)
    amp_key = tuple(
        sorted(
            ((tuple(sorted(tuple(sorted(m)) for m in f)), a) for f, a in merged.items()),
            key=lambda t: t[0],
        )
    )
    return Canon(
        False,
        tuple((p, tuple(sorted(tuple(sorted(m)) for m in rest))) for p, rest in solved),
        tuple(sorted(((tuple(sorted(m)), c) for m, c in phase.terms.items()))),
        const,
        ps.boundary,
        () if support == ONE else tuple(sorted(tuple(sorted(m)) for m in support)),
        amp_key,
        _parity_key(held),
    )


def _parity_add(held: dict[F2Poly, Fraction], g: F2Poly, c: Fraction) -> None:
    """Add the parity term ``c [g]`` to ``held``, coefficients mod 1."""
    if not g:
        return
    v = _mod1(held.get(g, Fraction(0)) + c)
    if v:
        held[g] = v
    else:
        held.pop(g, None)


def _parity_key(
    held: Mapping[F2Poly, Fraction],
) -> tuple[tuple[tuple[tuple[int, ...], ...], Fraction], ...]:
    """Parity terms as sorted (sorted monomials, coefficient) pairs."""
    return tuple(sorted((tuple(sorted(tuple(sorted(m)) for m in g)), c) for g, c in held.items()))


def support_lift(support: F2Poly) -> tuple[Mono, Mono] | None:
    """``(a, b)`` with the constraint ``1 + support`` equal to ``a + a b``, ``b`` nonempty and
    disjoint from ``a``; None otherwise."""
    q = sorted(ONE ^ support, key=len)
    if len(q) != 2 or not q[0] < q[1]:
        return None
    return q[0], q[1] - q[0]


@dataclass(frozen=True)
class Residual:
    """A reduced path sum with its path variables renamed canonically: constant, support
    rows (or the raw constraints when they have no pivots), phase over boundary and renamed
    path variables ``len(boundary) ..``."""

    rows: tuple[tuple[int, tuple[tuple[int, ...], ...]], ...]
    raw: tuple[tuple[tuple[int, ...], ...], ...]
    phase: tuple[tuple[tuple[int, ...], Fraction], ...]
    const: Cyclo
    boundary: tuple[int, ...]
    paths: int

    def same(self, other: Residual) -> bool:
        """Whether both forms carry the same data, so denote one function."""
        return (
            self.boundary == other.boundary
            and self.paths == other.paths
            and self.rows == other.rows
            and self.raw == other.raw
            and self.phase == other.phase
            and self.const == other.const
        )


RESIDUAL_ORDERINGS = 5040
"""The most orderings of colour-tied path variables residual_form compares."""


def _refine(phase: PhasePoly, path: Sequence[int]) -> dict[int, int]:
    """Colour refinement of path variables by the terms they carry, colours as ranks."""
    colour = {v: 0 for v in path}
    occ = _occurrences(phase)
    for _ in range(len(path) + 1):
        sig = {
            v: (
                colour[v],
                tuple(
                    sorted(
                        (
                            c,
                            tuple(sorted(u for u in m if u not in colour)),
                            tuple(sorted(colour[u] for u in m if u in colour and u != v)),
                        )
                        for m, c in occ.get(v, [])
                    )
                ),
            )
            for v in path
        }
        ranks = {s: i for i, s in enumerate(sorted(set(sig.values())))}
        new = {v: ranks[sig[v]] for v in path}
        if len(set(new.values())) == len(set(colour.values())):
            return new
        colour = new
    return colour


def residual_form(ps: PathSum) -> Residual | None:
    """The residual form of a reduced, nonzero path sum: support rows substituted, path
    variables renamed by colour refinement and the least encoding over tied orderings; None
    when the tied orderings exceed RESIDUAL_ORDERINGS, or an amplitude exponent or a constraint
    reads a path variable."""
    if ps.amps or ps.path & _carried_vars(ps):
        return None
    rows = eliminate(ps.constraints, ps.boundary)
    phase = ps.phase.copy()
    raw: tuple[tuple[tuple[int, ...], ...], ...] = ()
    pivots: list[tuple[int, F2Poly]] = []
    if rows is None:
        raw = tuple(
            sorted({tuple(sorted(tuple(sorted(m)) for m in c)) for c in ps.constraints if c})
        )
    elif rows and rows[0] is None:
        return None
    else:
        pivots = cast(list[tuple[int, F2Poly]], rows)
    for pivot, rest in pivots:
        phase.substitute(pivot, rest)
    const = with_sqrt2(ps.const, ps.sqrt2)
    c0 = phase.terms.pop(EMPTY, Fraction(0))
    if c0:
        const = const * Cyclo.root(c0)
    path = sorted(ps.path)
    colour = _refine(phase, path)
    classes: dict[int, list[int]] = {}
    for v in path:
        classes.setdefault(colour[v], []).append(v)
    count = 1
    for members in classes.values():
        count *= math.factorial(len(members))
        if count > RESIDUAL_ORDERINGS:
            return None
    base = max(ps.boundary, default=-1) + 1
    ordered = [classes[c] for c in sorted(classes)]
    best: tuple[tuple[tuple[int, ...], Fraction], ...] | None = None
    for choice in product(*(permutations(m) for m in ordered)):
        name: dict[int, int] = {}
        for group in choice:
            for v in group:
                name[v] = base + len(name)
        enc = tuple(
            sorted((tuple(sorted(name.get(u, u) for u in m)), c) for m, c in phase.terms.items())
        )
        if best is None or enc < best:
            best = enc
    assert best is not None
    return Residual(
        tuple((p, tuple(sorted(tuple(sorted(m)) for m in rest))) for p, rest in pivots),
        raw,
        best,
        const,
        ps.boundary,
        len(path),
    )


def dyadic_groups(ps: PathSum) -> list[tuple[list[int], dict[Mono, int], int]]:
    """The :func:`_dyadic_group` of each path variable in no group before it."""
    occ = _occurrences(ps.phase, ps.path)
    out: list[tuple[list[int], dict[Mono, int], int]] = []
    seen: set[int] = set()
    for y in sorted(ps.path):
        found = None if y in seen else _dyadic_group(y, ps, occ)
        if found is not None:
            out.append(found)
            seen |= set(found[0])
    return out


def finest_groups(ps: PathSum) -> list[tuple[list[int], dict[Mono, int], int]]:
    """Disjoint :func:`_dyadic_group` of the path variables, the finest denominators first."""
    occ = _occurrences(ps.phase, ps.path)
    out: list[tuple[list[int], dict[Mono, int], int]] = []
    seen: set[int] = set()
    for y in sorted(ps.path, key=lambda v: (-_dyadic_denominator(occ.get(v, [])), v)):
        found = None if y in seen else _dyadic_group(y, ps, occ)
        if found is not None and seen.isdisjoint(found[0]):
            out.append(found)
            seen |= set(found[0])
    return out


def has_digit_group(ps: PathSum, least: int) -> bool:
    """Whether a path variable in a term of denominator 2^least or finer is the lowest digit of a
    :func:`_dyadic_group`."""
    occ = _occurrences(ps.phase, ps.path)
    fine = [y for y in sorted(ps.path) if _dyadic_denominator(occ.get(y, [])) >> least]
    return any(_dyadic_group(y, ps, occ) is not None for y in fine[:FINE_TRIED])


FINE_TRIED = 64
"""The most variables :func:`has_digit_group` tries."""


def linear_rounds(ps: PathSum) -> PathSum:
    """``ps`` with only [Elim], [HH] on a path pivot, [omega] and, for a path variable of a
    constraint, [Pin] applied to a fixpoint; PathSumUnsupported over :func:`term_limit`."""
    out = ps.copy()
    bound = _TERM_LIMIT.get()
    limit = math.inf if bound is None else max(bound[0], bound[1] * len(out.phase.terms))
    while out.path and not out.is_zero:
        if len(out.phase.terms) > limit:
            raise PathSumUnsupported(f"over {limit} phase terms in reduction")
        if out.path & _carried_vars(out):
            if not _try_pin(out):
                break
            continue
        occ = _occurrences(out.phase, out.path)
        if not (_try_elim(out, occ) or _try_hh_pivot(out, occ) or _try_omega(out, occ)):
            break
    return out


_TERM_LIMIT: ContextVar[tuple[int, int, int] | None] = ContextVar(
    "pathsum_term_limit", default=None
)
"""The most phase terms of a sum in reduction and that number per term at its start, the larger
of the two holding, and the most terms of a lift; None without a bound."""


@contextmanager
def term_limit(terms: int, growth: int = 0) -> Iterator[None]:
    """:func:`reduce` raises :class:`PathSumUnsupported` once a phase has over ``terms`` terms
    and over ``growth`` times those it starts with."""
    token = _TERM_LIMIT.set((terms, growth, LIFT_GROWTH * terms))
    try:
        yield
    finally:
        _TERM_LIMIT.reset(token)


@contextmanager
def pair_limit(*sums: PathSum) -> Iterator[None]:
    """The :func:`term_limit` in force with its growth counted from the largest of ``sums`` for
    every reduction."""
    bound = _TERM_LIMIT.get()
    if bound is not None:
        largest = max(len(ps.phase.terms) for ps in sums)
        bound = (max(bound[0], bound[1] * largest), *bound[1:])
    token = _TERM_LIMIT.set(bound)
    try:
        yield
    finally:
        _TERM_LIMIT.reset(token)


def restrict_boundary(ps: PathSum, values: Mapping[int, int]) -> PathSum:
    """``ps`` with the boundary variables of ``values`` set to them and off its boundary."""
    out = ps.copy()
    out.phase.assign(values)
    out.constraints = [q for q in (f2_assign(c, values) for c in out.constraints) if q]
    out.amps = [(a, f2_assign(f, values)) for a, f in out.amps]
    out.boundary = tuple(v for v in ps.boundary if v not in values)
    return out


def entry_at(ps: PathSum, values: Mapping[int, int]) -> Cyclo:
    """The entry at one boundary assignment: the boundary substituted, then reduced; raises
    :class:`PathSumUnsupported` when a path variable remains."""
    at = ps.copy()
    at.phase.assign(values)
    at.constraints = [f2_assign(c, values) for c in at.constraints]
    at.amps = [(a, f2_assign(f, values)) for a, f in at.amps]
    if any(c == frozenset({EMPTY}) for c in at.constraints):
        return Cyclo.rational(0)
    at = reduce(at)
    if at.is_zero:
        return Cyclo.rational(0)
    if at.path:
        raise PathSumUnsupported(f"{len(at.path)} path variable(s) left at this entry")
    if any(c for c in at.constraints):
        return Cyclo.rational(0)
    turns = at.phase.terms.get(EMPTY, Fraction(0))
    return with_sqrt2(at.const, at.sqrt2) * Cyclo.root(turns)


def entry_enumerated(ps: PathSum, values: Mapping[int, int], max_paths: int) -> Cyclo | None:
    """The entry at one boundary assignment: the boundary substituted and reduced, then the
    sum over every assignment of each path variable left (at most ``max_paths`` of them)
    evaluated exactly; None when more remain."""
    at = ps.copy()
    at.phase.assign(values)
    at.constraints = [f2_assign(c, values) for c in at.constraints]
    at.amps = [(a, f2_assign(f, values)) for a, f in at.amps]
    if any(c == frozenset({EMPTY}) for c in at.constraints):
        return Cyclo.rational(0)
    at = reduce(at)
    if at.is_zero:
        return Cyclo.rational(0)
    path = sorted(at.path)
    if len(path) > max_paths:
        return None
    total = Cyclo.rational(0)
    for bits in range(1 << len(path)):
        point = {v: (bits >> j) & 1 for j, v in enumerate(path)}
        if any(f2_assign(c, point) == frozenset({EMPTY}) for c in at.constraints):
            continue
        term = Cyclo.root(_phase_at(at.phase, point))
        for base, exponent in at.amps:
            if f2_assign(exponent, point) == frozenset({EMPTY}):
                term = term * base
        total = total + term
    return with_sqrt2(at.const, at.sqrt2) * total


def _phase_at(phase: PhasePoly, values: Mapping[int, int]) -> Fraction:
    """The phase polynomial's value in turns at an assignment of all its variables."""
    return sum((c for m, c in phase.terms.items() if all(values.get(v, 0) for v in m)), Fraction(0))


def rref(rows: Iterable[tuple[set[int], int]]) -> list[tuple[int, set[int], int]] | None:
    """Reduced row echelon form over F_2 with the variables in ascending order, as (pivot,
    other variables, constant); None when the system has no solution. Rows are bitmasks, bit i
    the i-th variable and the top bit the constant."""
    work = [(set(v), b) for v, b in rows]
    columns = sorted(set().union(*(v for v, _b in work))) if work else []
    bit = {v: 1 << i for i, v in enumerate(columns)}
    top = 1 << len(columns)
    basis: dict[int, int] = {}
    pivots = 0
    for v, b in work:
        row = sum(bit[x] for x in v) | (top if b else 0)
        while hit := row & pivots:
            row ^= basis[hit & -hit]
        if row == top:
            return None
        if not row:
            continue
        low = row & -row
        for pivot, other in basis.items():
            if other & low:
                basis[pivot] = other ^ row
        basis[low] = row
        pivots |= low
    out = []
    for low, row in sorted(basis.items()):
        rest = (row ^ low) & (top - 1)
        names = set()
        while rest:
            names.add(columns[(rest & -rest).bit_length() - 1])
            rest &= rest - 1
        out.append((columns[low.bit_length() - 1], names, int(row >= top)))
    return out


def parity_difference(a: Canon, b: Canon) -> PhasePoly | None:
    """The phase of ``a`` minus that of ``b``, parity terms included (equal terms cancel first),
    the shared rows' pivots substituted and monomials zero on the support dropped; None when the
    forms differ in rows, support or atoms, or a lift raises."""
    if a.zero or b.zero or (a.rows, a.support, a.amps) != (b.rows, b.support, b.amps):
        return None
    diff = PhasePoly()
    for x, sign in ((a, 1), (b, -1)):
        for m, c in x.phase:
            diff.add(m, sign * c)
        for g, c in x.parity:
            if len(g) == 1:
                diff.add(g[0], sign * c)
                continue
            try:
                items = sorted((frozenset(m) for m in g), key=_mono_key)
                lifted = _lift_terms(items, _mod1(sign * c))
            except PathSumUnsupported:
                return None
            for mono, coeff in lifted:
                diff.add(mono, coeff)
    try:
        for pivot, rest in a.rows:
            diff.substitute(pivot, frozenset(frozenset(m) for m in rest))
    except PathSumUnsupported:
        return None
    if a.support:
        support = frozenset(frozenset(m) for m in a.support)
        for mono in [m for m in diff.terms if m and not f2_mul(frozenset({m}), support)]:
            del diff.terms[mono]
    return diff


def _low_lift(g: F2Poly, modulus: int, degree: int) -> tuple[dict[Mono, int], bool]:
    """The coefficients of the Boolean lift of ``g`` (mod ``modulus`` when it is not 0) at the
    monomials of at most ``degree`` variables, and whether a longer one was dropped; raises
    :class:`PathSumUnsupported` over :data:`LOW_LIFT_TERMS` terms."""
    out: dict[Mono, int] = {}
    dropped = False
    for m in sorted(g, key=_mono_key):
        for k, c in [(m, 1), *((k | m, -2 * c) for k, c in out.items())]:
            if len(k) > degree:
                dropped = True
                continue
            v = out.get(k, 0) + c
            if v := v % modulus if modulus else v:
                out[k] = v
            else:
                out.pop(k, None)
        if len(out) > LOW_LIFT_TERMS:
            raise PathSumUnsupported(f"a lift of more than {LOW_LIFT_TERMS} terms")
    return out, dropped


LOW_LIFT_TERMS = 1 << 16
"""The most terms of a :func:`_low_lift`."""


def _cyclo_power(base: Cyclo, e: int) -> Cyclo:
    """``base ** e`` for ``e >= 0``, by squaring."""
    out = Cyclo.rational(1)
    while e:
        if e & 1:
            out = out * base
        base, e = base * base, e >> 1
    return out


def difference_point(a: Canon, b: Canon) -> dict[int, int] | None:
    """The point built from the first difference of two canonical forms, None when they are one
    function: 1 at the variables of the least monomial of a polynomial over the free variables,
    0 at the other free ones. The polynomial is the support of one form times what a condition
    of the other becomes on it; for equal supports the support times the exponents of the
    quotient of the two forms, a monomial counted when its factor is not 1. Raises
    :class:`PathSumUnsupported` when a lift of an exponent is too long."""
    on = []
    for x in (a, b):
        support = frozenset(map(frozenset, x.support)) or ONE
        for f, base in x.amps:
            if base.is_zero:
                support = f2_mul(support, f2_add(ONE, frozenset(map(frozenset, f))))
        on.append(support)

    def at(x: Canon, monos: Iterable[Iterable[int]]) -> dict[int, int]:
        found = sorted((sorted(m) for m in monos), key=lambda m: (len(m), m))
        return x.complete(dict.fromkeys(found[0], 1))

    def through(x: Canon, g: F2Poly) -> F2Poly:
        for p, rest in x.rows:
            g = f2_substitute(g, p, frozenset(map(frozenset, rest)))
        return g

    live = [bool(s) and not x.zero for x, s in zip((a, b), on, strict=True)]
    if not all(live):
        return at(a, on[0]) if live[0] else at(b, on[1]) if live[1] else None
    for x, y, support, other in ((a, b, on[0], on[1]), (b, a, on[1], on[0])):
        rows = [(p, frozenset(map(frozenset, rest))) for p, rest in y.rows]
        broken = [f2_add(frozenset({frozenset({p})}), rest) for p, rest in rows]
        for left in (*broken, f2_add(ONE, other)):
            if hit := f2_mul(support, through(x, left)):
                return at(x, hit)
    first = at(a, on[0])
    if a.value(first) != b.value(first):
        return first
    turns: dict[F2Poly, Fraction] = {}
    bases: dict[tuple[Cyclo, F2Poly], int] = {}
    for form, sign in ((a, 1), (b, -1)):
        parts = [(frozenset({frozenset(m)}), c) for m, c in form.phase]
        parts += [(frozenset(map(frozenset, g)), c) for g, c in form.parity]
        for g, c in parts:
            g = through(a, g)
            turns[g] = turns.get(g, Fraction(0)) + sign * c
        powered = [(frozenset(map(frozenset, f)), c) for f, c in form.amps if not c.is_zero]
        for g, base in (*powered, *([(ONE, form.const)] if a.const != b.const else [])):
            key = (base, through(a, g))
            bases[key] = bases.get(key, 0) + sign
    phases = [(f2_mul(on[0], g), c % 1) for g, c in turns.items() if c % 1]
    amps = [(f2_mul(on[0], g), base, e) for (base, g), e in bases.items() if e]
    degree, more = 0, True
    while more:
        more = False
        phase: dict[Mono, Fraction] = {}
        powers: dict[Mono, list[tuple[Cyclo, int]]] = {}
        for g, c in phases:
            lift, dropped = _low_lift(g, c.denominator, degree)
            more |= dropped
            for m, k in lift.items():
                phase[m] = (phase.get(m, Fraction(0)) + c * k) % 1
        for g, base, e in amps:
            lift, dropped = _low_lift(g, 0, degree)
            more |= dropped
            for m, k in lift.items():
                powers.setdefault(m, []).append((base, e * k))
        for m in sorted((m for m in {*phase, *powers} if len(m) == degree), key=_mono_key):
            over, under = Cyclo.root(phase.get(m, Fraction(0))), Cyclo.rational(1)
            for base, e in powers.get(m, ()):
                if e > 0:
                    over = over * _cyclo_power(base, e)
                else:
                    under = under * _cyclo_power(base, -e)
            if over != under:
                return at(a, [m])
        degree += 1
    return None


# -- odd prime d ------------------------------------------------------------------------------

ONE_Q: QMono = ()


def _qmono_mul(a: QMono, b: QMono, p: int) -> QMono:
    """The product of two monomials with x^p = x."""
    exps = dict(a)
    for v, e in b:
        exps[v] = exps.get(v, 0) + e
    return tuple(sorted((v, (e - 1) % (p - 1) + 1) for v, e in exps.items()))


@dataclass
class ModPoly:
    """A polynomial over F_p in reduced form, each exponent below p, coefficients mod p."""

    p: int
    terms: dict[QMono, int] = field(default_factory=dict)

    def copy(self) -> ModPoly:
        """An independent copy."""
        return ModPoly(self.p, dict(self.terms))

    @staticmethod
    def const(p: int, c: int) -> ModPoly:
        """The constant ``c``."""
        return ModPoly(p, {ONE_Q: c % p} if c % p else {})

    def add(self, mono: QMono, coeff: int) -> None:
        """Add ``coeff * mono``."""
        v = (self.terms.get(mono, 0) + coeff) % self.p
        if v:
            self.terms[mono] = v
        else:
            self.terms.pop(mono, None)

    def __add__(self, other: ModPoly) -> ModPoly:
        out = self.copy()
        for m, c in other.terms.items():
            out.add(m, c)
        return out

    def scale(self, c: int) -> ModPoly:
        """This polynomial times the constant ``c``."""
        return ModPoly(self.p, {m: v * c % self.p for m, v in self.terms.items() if v * c % self.p})

    def __mul__(self, other: ModPoly) -> ModPoly:
        out = ModPoly(self.p)
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                out.add(_qmono_mul(m1, m2, self.p), c1 * c2)
        return out

    def power(self, e: int) -> ModPoly:
        """This polynomial to the power ``e``."""
        out = ModPoly.const(self.p, 1)
        for _ in range(e):
            out = out * self
        return out

    def variables(self) -> set[int]:
        """Every variable some term carries."""
        return {v for m in self.terms for v, _e in m}

    def degree_in(self, var: int) -> int:
        """The largest exponent of ``var``."""
        return max((e for m in self.terms for v, e in m if v == var), default=0)

    def coefficient(self, var: int, e: int) -> ModPoly:
        """The polynomial multiplying ``var^e``."""
        out = ModPoly(self.p)
        for m, c in self.terms.items():
            if (var, e) in m:
                out.add(tuple(t for t in m if t[0] != var), c)
        return out

    def without(self, var: int) -> ModPoly:
        """The terms free of ``var``."""
        return ModPoly(
            self.p, {m: c for m, c in self.terms.items() if all(v != var for v, _e in m)}
        )

    def substitute(self, var: int, value: ModPoly) -> ModPoly:
        """``var`` replaced by ``value``."""
        out = self.without(var)
        powers: dict[int, ModPoly] = {}
        for m, c in self.terms.items():
            e = next((e for v, e in m if v == var), 0)
            if not e:
                continue
            if e not in powers:
                powers[e] = value.power(e)
            rest = ModPoly(self.p, {tuple(t for t in m if t[0] != var): c})
            out = out + rest * powers[e]
        return out

    def assign(self, values: Mapping[int, int]) -> ModPoly:
        """Each variable of ``values`` set to its value."""
        out = ModPoly(self.p)
        for m, c in self.terms.items():
            coeff = c
            rest = []
            for v, e in m:
                if v in values:
                    coeff = coeff * pow(values[v], e, self.p) % self.p
                else:
                    rest.append((v, e))
            if coeff:
                out.add(tuple(rest), coeff)
        return out

    def value(self, values: Mapping[int, int]) -> int:
        """The value at a full assignment, mod p."""
        return self.assign(values).terms.get(ONE_Q, 0)

    def key(self) -> tuple[tuple[QMono, int], ...]:
        """The sorted terms."""
        return tuple(sorted(self.terms.items()))


def legendre(a: int, p: int) -> int:
    """The Legendre symbol (a / p), p an odd prime."""
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def gauss_sum(a: int, p: int) -> Cyclo:
    """``Sum_{y in Z_p} omega^(a y^2)`` = (a/p) epsilon_p sqrt(p), as the Legendre-weighted sum
    of the p-th roots."""
    g = Cyclo(p, {b: Fraction(legendre(b, p)) for b in range(1, p)})
    return g.scale(legendre(a, p))


def sqrt_prime(p: int) -> Cyclo:
    """sqrt(p) for an odd prime p."""
    return _sqrt_integer(p)[0]


@dataclass
class QuditPathSum:
    """``const * [constraints = 0] * Sum_{path in Z_p^m} omega_p^phase * Prod f(arg)``, the
    constraints, the phase and each atom's argument polynomials over F_p, each atom table ``f``
    its p values in Q(zeta)."""

    p: int
    boundary: tuple[int, ...]
    path: set[int]
    phase: ModPoly
    const: Cyclo
    constraints: list[ModPoly] = field(default_factory=list)
    trace: list[Step] = field(default_factory=list)
    atoms: list[tuple[ModPoly, tuple[Cyclo, ...]]] = field(default_factory=list)
    katoms: list[tuple[tuple[ModPoly, ...], tuple[Cyclo, ...]]] = field(default_factory=list)

    def copy(self) -> QuditPathSum:
        """An independent copy."""
        return QuditPathSum(
            self.p,
            self.boundary,
            set(self.path),
            self.phase.copy(),
            self.const,
            [c.copy() for c in self.constraints],
            list(self.trace),
            [(a.copy(), t) for a, t in self.atoms],
            [(tuple(c.copy() for c in a), t) for a, t in self.katoms],
        )

    def atom_vars(self) -> set[int]:
        """Every variable some atom argument carries."""
        return {v for a, _t in self.atoms for v in a.variables()} | {
            v for args, _t in self.katoms for a in args for v in a.variables()
        }

    def constraint_vars(self) -> set[int]:
        """Every variable some constraint reads."""
        return {v for c in self.constraints for v in c.variables()}

    @property
    def is_zero(self) -> bool:
        """Whether the constant is zero or a constraint is a nonzero constant."""
        return self.const.is_zero or any(
            bool(c.terms) and set(c.terms) == {ONE_Q} for c in self.constraints
        )


def _q_linear_pivot(q: ModPoly, candidates: set[int], y: int) -> tuple[int, int] | None:
    """A candidate variable z in Q only as ``a z``, a a constant, with its a; lowest first."""
    for z in sorted(q.variables() & candidates):
        if z == y:
            continue
        hits = [(m, c) for m, c in q.terms.items() if any(v == z for v, _e in m)]
        if len(hits) == 1 and hits[0][0] == ((z, 1),):
            return z, hits[0][1]
    return None


def _q_step(rule: str, y: int, pivot: int | None, poly: ModPoly) -> Step:
    """A qudit trace step with its F_p polynomial."""
    return Step(rule, y, pivot, poly=poly.key())


def _q_fold_atoms(ps: QuditPathSum) -> None:
    """Atoms whose argument is a constant multiplied into the constant, and the tables of k-ary
    atoms read at their constant components."""
    keep = []
    for arg, table in ps.atoms:
        if arg.variables():
            keep.append((arg, table))
        else:
            ps.const = ps.const * table[arg.terms.get(ONE_Q, 0) % ps.p]
    ps.atoms = keep
    p = ps.p
    kkeep = []
    for args, table in ps.katoms:
        live = [j for j, a in enumerate(args) if a.variables()]
        fixed = {j: a.terms.get(ONE_Q, 0) % p for j, a in enumerate(args) if j not in live}
        if len(live) == len(args) >= 2:
            kkeep.append((args, table))
            continue
        base = sum(fixed[j] * p**j for j in fixed)
        read = tuple(
            table[base + sum(idx // p**n % p * p**j for n, j in enumerate(live))]
            for idx in range(p ** len(live))
        )
        if not live:
            ps.const = ps.const * read[0]
        elif len(live) == 1:
            ps.atoms.append((args[live[0]], read))
        else:
            kkeep.append((tuple(args[j] for j in live), read))
    ps.katoms = kkeep


def _q_try_elim(ps: QuditPathSum) -> bool:
    used = ps.phase.variables() | ps.atom_vars() | ps.constraint_vars()
    for y in sorted(ps.path):
        if y not in used:
            ps.path.discard(y)
            ps.const = ps.const.scale(ps.p)
            ps.trace.append(_q_step("q_elim", y, None, ModPoly(ps.p)))
            return True
    return False


def _q_try_hh_pivot(ps: QuditPathSum) -> bool:
    for y in sorted(ps.path - ps.atom_vars() - ps.constraint_vars()):
        if ps.phase.degree_in(y) != 1:
            continue
        q = ps.phase.coefficient(y, 1)
        found = _q_linear_pivot(q, ps.path, y)
        if found is None:
            continue
        z, a = found
        rest = q + ModPoly(ps.p, {((z, 1),): -a % ps.p})
        value = rest.scale(-pow(a, -1, ps.p))
        ps.phase = ps.phase.without(y).substitute(z, value)
        ps.constraints = [c.substitute(z, value) for c in ps.constraints]
        ps.atoms = [(a.substitute(z, value), t) for a, t in ps.atoms]
        ps.katoms = [(tuple(c.substitute(z, value) for c in a), t) for a, t in ps.katoms]
        _q_fold_atoms(ps)
        ps.path.discard(y)
        ps.path.discard(z)
        ps.const = ps.const.scale(ps.p)
        ps.trace.append(_q_step("q_hh_pivot", y, z, value))
        return True
    return False


def _q_try_gauss(ps: QuditPathSum) -> bool:
    for y in sorted(ps.path - ps.atom_vars() - ps.constraint_vars()):
        if ps.phase.degree_in(y) != 2:
            continue
        sq = ps.phase.coefficient(y, 2)
        if set(sq.terms) != {ONE_Q}:
            continue
        a = sq.terms[ONE_Q]
        q = ps.phase.coefficient(y, 1)
        ps.phase = ps.phase.without(y) + (q * q).scale(-pow(4 * a, -1, ps.p))
        ps.const = ps.const * gauss_sum(a, ps.p)
        ps.path.discard(y)
        ps.trace.append(_q_step("q_gauss", y, a, q))
        return True
    return False


def _q_try_hh_constraint(ps: QuditPathSum) -> bool:
    for y in sorted(ps.path - ps.atom_vars() - ps.constraint_vars()):
        if ps.phase.degree_in(y) != 1:
            continue
        q = ps.phase.coefficient(y, 1)
        if q.variables() & ps.path:
            continue
        ps.phase = ps.phase.without(y)
        ps.constraints.append(q)
        ps.path.discard(y)
        ps.const = ps.const.scale(ps.p)
        ps.trace.append(_q_step("q_hh_constraint", y, None, q))
        return True
    return False


TABLE_TERMS = 1 << 21
"""The most terms of a table that :func:`dft_table` writes."""


def dft_table(table: Sequence[Cyclo], p: int) -> tuple[Cyclo, ...] | None:
    """``t -> Sum_u zeta_p^(u t) f(u)``: ``p c`` at 0 for the most frequent value c of f plus one
    root of unity per term of ``f(u) - c`` elsewhere; None over :data:`TABLE_TERMS` terms."""
    counts = Counter(entries := [(x.n, frozenset(x.c.items())) for x in table])
    top = max(counts.values())
    base = table[next(u for u, e in enumerate(entries) if counts[e] == top)]
    same = (base.n, frozenset(base.c.items()))
    odd = [(u, x - base) for u, x in enumerate(table) if entries[u] != same]
    m = math.lcm(p, *(x.n for _u, x in odd))
    terms = [(e * (m // x.n), u * (m // p), v) for u, x in odd for e, v in x.c.items()]
    if p * len(terms) > TABLE_TERMS:
        return None
    out = []
    for t in range(p):
        entry: dict[int, Fraction] = {}
        for e, step, v in terms:
            k = (e + step * t) % m
            entry[k] = entry[k] + v if k in entry else v
        out.append(Cyclo(m, entry))
    out[0] = out[0] + base.scale(p)
    return tuple(out)


def _q_try_fourier(ps: QuditPathSum) -> bool:
    """[Fourier]: y of degree at most one in the phase, y Q, and in one atom f(a y + c), a a
    unit constant: Sum_y omega^(y Q) f(a y + c) = omega^(-Q c / a) f^(Q / a), f^ the DFT of f."""
    cons_vars = ps.constraint_vars()
    kvars = {v for args, _t in ps.katoms for a in args for v in a.variables()}
    for y in sorted(ps.path - cons_vars - kvars):
        if ps.phase.degree_in(y) > 1:
            continue
        hits = [i for i, (a, _t) in enumerate(ps.atoms) if y in a.variables()]
        if len(hits) != 1:
            continue
        arg, table = ps.atoms[hits[0]]
        if arg.degree_in(y) != 1:
            continue
        lin = arg.coefficient(y, 1)
        if set(lin.terms) != {ONE_Q}:
            continue
        image = dft_table(table, ps.p)
        if image is None:
            continue
        inv = pow(lin.terms[ONE_Q], -1, ps.p)
        q = ps.phase.coefficient(y, 1)
        c = arg.without(y)
        ps.phase = ps.phase.without(y) + (q * c).scale(-inv)
        ps.atoms = [t for i, t in enumerate(ps.atoms) if i != hits[0]]
        ps.atoms.append((q.scale(inv), image))
        ps.path.discard(y)
        _q_fold_atoms(ps)
        ps.trace.append(_q_step("q_fourier", y, lin.terms[ONE_Q], arg))
        return True
    return False


def _q_try_hh_atom(ps: QuditPathSum) -> bool:
    """[HH] into an atom: y of degree one, y Q, Q with a path variable and no pivot, y in no
    atom: Sum_y omega^(y Q) = p delta(Q), the atom (Q, delta)."""
    p = ps.p
    delta = tuple(Cyclo.rational(1 if t == 0 else 0) for t in range(p))
    for y in sorted(ps.path - ps.atom_vars() - ps.constraint_vars()):
        if ps.phase.degree_in(y) != 1:
            continue
        q = ps.phase.coefficient(y, 1)
        if not q.variables() & ps.path:
            continue
        ps.phase = ps.phase.without(y)
        ps.atoms.append((q, delta))
        ps.path.discard(y)
        ps.const = ps.const.scale(p)
        ps.trace.append(_q_step("q_hh_atom", y, None, q))
        return True
    return False


def _q_try_convolve(ps: QuditPathSum) -> bool:
    """[Convolve]: x in no constraint, in the phase only through terms in x alone, in atoms on
    x alone (product A, the phase terms absorbed) and at most one atom g(a x + M), a a unit
    constant: Sum_x A(x) g(a x + M) = H(M), H(m) = Sum_v A(v) g(a v + m)."""
    p = ps.p
    cons_vars = ps.constraint_vars()
    kvars = {v for args, _t in ps.katoms for a in args for v in a.variables()}
    for x in sorted(ps.path - cons_vars - kvars):
        mixed = [m for m in ps.phase.terms if any(v == x for v, _e in m) and len(m) > 1]
        if mixed:
            continue
        alone = [i for i, (a, _t) in enumerate(ps.atoms) if a.variables() == {x}]
        other = [i for i, (a, _t) in enumerate(ps.atoms) if x in a.variables() and i not in alone]
        if not alone and not other:
            continue
        if len(other) > 1:
            continue
        table = [Cyclo.rational(1)] * p
        for i in alone:
            arg, t = ps.atoms[i]
            table = [table[v] * t[arg.value({x: v})] for v in range(p)]
        own = ModPoly(p, {m: c for m, c in ps.phase.terms.items() if any(u == x for u, _e in m)})
        table = [table[v] * Cyclo.root(Fraction(own.value({x: v}), p)) for v in range(p)]
        if other:
            arg, g = ps.atoms[other[0]]
            if arg.degree_in(x) != 1:
                continue
            lin = arg.coefficient(x, 1)
            if set(lin.terms) != {ONE_Q}:
                continue
            a = lin.terms[ONE_Q]
            rest = arg.without(x)
            h = tuple(
                sum((table[v] * g[(a * v + m) % p] for v in range(p)), Cyclo.rational(0))
                for m in range(p)
            )
            new_atoms = [(rest, h)]
        else:
            ps.const = ps.const * sum(table, Cyclo.rational(0))
            new_atoms = []
        ps.phase = ps.phase.without(x)
        drop = set(alone) | set(other)
        ps.atoms = [t for i, t in enumerate(ps.atoms) if i not in drop] + new_atoms
        ps.path.discard(x)
        _q_fold_atoms(ps)
        ps.trace.append(_q_step("q_convolve", x, None, ModPoly(p)))
        return True
    return False


def _kslot(ps: QuditPathSum, y: int) -> tuple[int, int, int] | None:
    """The one k-ary atom and component carrying ``y``, linearly with a unit constant
    coefficient, with that coefficient; None otherwise."""
    found = [
        (i, j)
        for i, (args, _t) in enumerate(ps.katoms)
        for j, a in enumerate(args)
        if y in a.variables()
    ]
    if len(found) != 1:
        return None
    i, j = found[0]
    arg = ps.katoms[i][0][j]
    if arg.degree_in(y) != 1:
        return None
    lin = arg.coefficient(y, 1)
    if set(lin.terms) != {ONE_Q}:
        return None
    return i, j, lin.terms[ONE_Q]


def _axis_map(
    table: Sequence[Cyclo],
    k: int,
    j: int,
    p: int,
    fn: Callable[[Callable[[int], Cyclo], int], Cyclo],
) -> tuple[Cyclo, ...]:
    """A new k-ary table whose entry at t is ``fn(g, t_j)``, g reading the old table along
    axis j with the other coordinates of t."""
    out = []
    for idx in range(p**k):
        tj = idx // p**j % p
        base = idx - tj * p**j

        def read(u: int, base: int = base) -> Cyclo:
            return cast(Cyclo, table[base + (u % p) * p**j])

        out.append(fn(read, tj))
    return tuple(out)


def _q_try_kfourier(ps: QuditPathSum) -> bool:
    """[Fourier] along one component of a k-ary atom: y of degree at most one in the phase,
    in no constraint or unary atom, in one component a y + c."""
    p = ps.p
    cons_vars = ps.constraint_vars()
    unary = {v for a, _t in ps.atoms for v in a.variables()}
    for y in sorted(ps.path - cons_vars - unary):
        if ps.phase.degree_in(y) > 1:
            continue
        slot = _kslot(ps, y)
        if slot is None:
            continue
        i, j, a = slot
        args, table = ps.katoms[i]
        if any(y in b.variables() for jj, b in enumerate(args) if jj != j):
            continue
        inv = pow(a, -1, p)
        q = ps.phase.coefficient(y, 1)
        c = args[j].without(y)
        ps.phase = ps.phase.without(y) + (q * c).scale(-inv)
        new_args = tuple(q.scale(inv) if jj == j else b for jj, b in enumerate(args))

        def dft(g: Callable[[int], Cyclo], t: int) -> Cyclo:
            return sum((Cyclo.root(Fraction(u * t, p)) * g(u) for u in range(p)), Cyclo.rational(0))

        new_table = _axis_map(table, len(args), j, p, dft)
        ps.katoms[i] = (new_args, new_table)
        ps.path.discard(y)
        _q_fold_atoms(ps)
        ps.trace.append(_q_step("q_kfourier", y, a, args[j]))
        return True
    return False


def _q_try_kconvolve(ps: QuditPathSum) -> bool:
    """[Convolve] along one component of a k-ary atom: x in no constraint, in the phase only
    through terms in x alone, in unary atoms on x alone and in one component a x + M."""
    p = ps.p
    cons_vars = ps.constraint_vars()
    for x in sorted(ps.path - cons_vars):
        if any(any(v == x for v, _e in m) and len(m) > 1 for m in ps.phase.terms):
            continue
        if any(x in a.variables() and a.variables() != {x} for a, _t in ps.atoms):
            continue
        slot = _kslot(ps, x)
        if slot is None:
            continue
        i, j, a = slot
        args, g = ps.katoms[i]
        if any(x in b.variables() for jj, b in enumerate(args) if jj != j):
            continue
        alone = [n for n, (b, _t) in enumerate(ps.atoms) if b.variables() == {x}]
        table = [Cyclo.rational(1)] * p
        for n in alone:
            b, t = ps.atoms[n]
            table = [table[v] * t[b.value({x: v})] for v in range(p)]
        own = ModPoly(p, {m: c for m, c in ps.phase.terms.items() if any(u == x for u, _e in m)})
        table = [table[v] * Cyclo.root(Fraction(own.value({x: v}), p)) for v in range(p)]
        rest = args[j].without(x)
        weights = list(table)

        def conv(
            read: Callable[[int], Cyclo], m: int, weights: list[Cyclo] = weights, a: int = a
        ) -> Cyclo:
            return sum((weights[v] * read(a * v + m) for v in range(p)), Cyclo.rational(0))

        new_table = _axis_map(g, len(args), j, p, conv)
        ps.phase = ps.phase.without(x)
        ps.atoms = [t for n, t in enumerate(ps.atoms) if n not in alone]
        ps.katoms[i] = (tuple(rest if jj == j else b for jj, b in enumerate(args)), new_table)
        ps.path.discard(x)
        _q_fold_atoms(ps)
        ps.trace.append(_q_step("q_kconvolve", x, a, ModPoly(p)))
        return True
    return False


def reduce_qudit(ps: QuditPathSum) -> QuditPathSum:
    """``ps`` with [Elim], [HH] on a path pivot (z := -Q'/a), [Gauss], [HH] on a boundary
    constraint, [Fourier], [HH] into an atom and [Convolve] applied to a fixpoint over Z_p, in
    that order, the lowest variable first; variables in an atom take only the last three, and a
    variable a constraint reads is never summed."""
    out = ps.copy()
    _q_fold_atoms(out)
    while out.path and not out.is_zero:
        if not (
            _q_try_elim(out)
            or _q_try_hh_pivot(out)
            or _q_try_gauss(out)
            or _q_try_hh_constraint(out)
            or _q_try_fourier(out)
            or _q_try_hh_atom(out)
            or _q_try_convolve(out)
            or _q_try_kfourier(out)
            or _q_try_kconvolve(out)
        ):
            break
    return out


QRow = tuple[int, tuple[tuple[QMono, int], ...]]


@dataclass(frozen=True)
class QuditCanon:
    """A reduced qudit path sum with no path variable: ``const * omega_p^phase * [rows]``, each
    row setting a pivot boundary variable to a polynomial of the free variables."""

    p: int
    zero: bool
    rows: tuple[QRow, ...]
    phase: tuple[tuple[QMono, int], ...]
    const: Cyclo
    boundary: tuple[int, ...]
    atoms: tuple[tuple[tuple[tuple[QMono, int], ...], tuple[Cyclo, ...]], ...] = ()
    katoms: tuple[tuple[tuple[tuple[tuple[QMono, int], ...], ...], tuple[Cyclo, ...]], ...] = ()

    def same(self, other: QuditCanon) -> bool:
        """Whether both forms carry the same data, so denote one function."""
        if self.zero or other.zero:
            return self.zero and other.zero
        return (
            self.p == other.p
            and self.boundary == other.boundary
            and self.rows == other.rows
            and self.phase == other.phase
            and self.const == other.const
            and len(self.atoms) == len(other.atoms)
            and all(
                a[0] == b[0] and all(x == y for x, y in zip(a[1], b[1], strict=True))
                for a, b in zip(self.atoms, other.atoms, strict=True)
            )
            and len(self.katoms) == len(other.katoms)
            and all(
                a[0] == b[0] and all(x == y for x, y in zip(a[1], b[1], strict=True))
                for a, b in zip(self.katoms, other.katoms, strict=True)
            )
        )

    def value(self, values: Mapping[int, int]) -> Cyclo:
        """The entry at a full boundary assignment."""
        if self.zero:
            return Cyclo.rational(0)
        for pivot, rest in self.rows:
            if values[pivot] % self.p != ModPoly(self.p, dict(rest)).value(values):
                return Cyclo.rational(0)
        e = ModPoly(self.p, dict(self.phase)).value(values)
        out = self.const * Cyclo.root(Fraction(e, self.p))
        for arg, table in self.atoms:
            out = out * table[ModPoly(self.p, dict(arg)).value(values)]
        for args, table in self.katoms:
            idx = sum(
                ModPoly(self.p, dict(a)).value(values) * self.p**j for j, a in enumerate(args)
            )
            out = out * table[idx]
        return out

    def complete(self, free: Mapping[int, int]) -> dict[int, int]:
        """The support point with the given free values, the rest of the free variables 0."""
        pivots = {q for q, _r in self.rows}
        values = {v: int(free.get(v, 0)) % self.p for v in self.boundary if v not in pivots}
        for pivot, rest in self.rows:
            values[pivot] = ModPoly(self.p, dict(rest)).value(values)
        return values

    @property
    def affine(self) -> bool:
        """Whether every row is affine."""
        return all(sum(e for _v, e in m) <= 1 for _q, rest in self.rows for m, _c in rest)


def eliminate_qudit(
    constraints: Iterable[ModPoly], boundary: Sequence[int]
) -> list[tuple[int, ModPoly]] | list[None] | None:
    """Gauss-Jordan elimination over F_p polynomials in passes over the variables ascending,
    each pivot a variable occurring in a constraint only as ``a v`` with a constant: rows,
    ``[None]`` when a constraint is a nonzero constant, None when one has no pivot."""
    work = sorted((c for c in constraints if c.terms), key=lambda c: c.key())
    rows: list[tuple[int, ModPoly]] = []
    progress = True
    while work and progress:
        if any(set(c.terms) == {ONE_Q} for c in work):
            return [None]
        progress = False
        for v in sorted(set(boundary) - {q for q, _r in rows}):
            hit = None
            for c in work:
                found = _q_linear_pivot(c, {v}, -1)
                if found is not None:
                    hit = (c, found[1])
                    break
            if hit is None:
                continue
            c, a = hit
            work.remove(c)
            value = (c + ModPoly(c.p, {((v, 1),): -a % c.p})).scale(-pow(a, -1, c.p))
            work = [w.substitute(v, value) for w in work]
            work = [w for w in work if w.terms]
            rows = [(q, r.substitute(v, value)) for q, r in rows]
            rows.append((v, value))
            progress = True
            if any(set(w.terms) == {ONE_Q} for w in work):
                return [None]
    if work:
        return None
    return sorted(rows, key=lambda r: r[0])


def canonical_qudit(ps: QuditPathSum) -> QuditCanon | None:
    """The canonical form of a reduced qudit path sum; None when a path variable remains or a
    constraint has no pivot."""
    zero = QuditCanon(ps.p, True, (), (), Cyclo.rational(0), ps.boundary)
    if ps.is_zero:
        return zero
    if ps.path:
        return None
    rows = eliminate_qudit(ps.constraints, ps.boundary)
    if rows is None:
        return None
    if rows and rows[0] is None:
        return zero
    pivots = cast(list[tuple[int, ModPoly]], rows)
    phase = ps.phase.copy()
    hold = ps.copy()
    for pivot, rest in pivots:
        phase = phase.substitute(pivot, rest)
        hold.atoms = [(a.substitute(pivot, rest), t) for a, t in hold.atoms]
        hold.katoms = [(tuple(c.substitute(pivot, rest) for c in a), t) for a, t in hold.katoms]
    hold.const = ps.const
    _q_fold_atoms(hold)
    phase, const, canon_atoms = _canon_atoms(hold.atoms, phase, hold.const, ps.p)
    phase, const, canon_katoms = _canon_katoms(hold.katoms, phase, const, ps.p)
    c0 = phase.terms.pop(ONE_Q, 0)
    if c0:
        const = const * Cyclo.root(Fraction(c0, ps.p))
    if const.is_zero or any(all(v.is_zero for v in t) for _a, t in (*canon_atoms, *canon_katoms)):
        return zero
    return QuditCanon(
        ps.p,
        False,
        tuple((q, r.key()) for q, r in pivots),
        phase.key(),
        const,
        ps.boundary,
        canon_atoms,
        canon_katoms,
    )


def _canon_katoms(
    katoms: Sequence[tuple[tuple[ModPoly, ...], tuple[Cyclo, ...]]],
    phase: ModPoly,
    const: Cyclo,
    p: int,
) -> tuple[
    ModPoly,
    Cyclo,
    tuple[tuple[tuple[tuple[tuple[QMono, int], ...], ...], tuple[Cyclo, ...]], ...],
]:
    """k-ary atoms with each component monic and constant-free (axes permuted), components
    sorted, equal argument tuples merged, a root-of-unity table written back as phase and
    constant, and every other table scaled to 1 at its first nonzero entry."""
    merged: dict[tuple[tuple[tuple[QMono, int], ...], ...], list[Cyclo]] = {}
    for args, table0 in katoms:
        k = len(args)
        table = list(table0)
        keys = []
        for j, arg in enumerate(args):
            lead = min(m for m in arg.terms if m)
            a = arg.terms[lead]
            c0 = arg.terms.get(ONE_Q, 0)
            monic = (arg + ModPoly.const(p, -c0)).scale(pow(a, -1, p))

            def shift(read: Callable[[int], Cyclo], t: int, a: int = a, c0: int = c0) -> Cyclo:
                return read(a * t + c0)

            table = list(_axis_map(table, k, j, p, shift))
            keys.append(monic.key())
        order = sorted(range(k), key=lambda j: keys[j])
        new = []
        for idx in range(p**k):
            coords = [idx // p**n % p for n in range(k)]
            old = sum(coords[n] * p ** order[n] for n in range(k))
            new.append(table[old])
        key = tuple(keys[j] for j in order)
        if key in merged:
            merged[key] = [x * y for x, y in zip(merged[key], new, strict=True)]
        else:
            merged[key] = new
    out = []
    for key in sorted(merged):
        tab = merged[key]
        k = len(key)
        if all(not v.is_zero for v in tab):
            inv0 = _inverse_or_none(tab[0])
            exps = [_root_exponent(v * inv0, p) for v in tab]
            if all(e is not None for e in exps):
                const = const * tab[0]
                e_poly = ModPoly(p)
                for idx, e in enumerate(exps):
                    if not e:
                        continue
                    term = ModPoly.const(p, int(e))
                    for n in range(k):
                        t = idx // p**n % p
                        holder = -1 - n
                        shifted = ModPoly(
                            p, {((holder, 1),): 1, (): -t % p} if t else {((holder, 1),): 1}
                        )
                        term = term * (ModPoly.const(p, 1) + shifted.power(p - 1).scale(-1))
                    e_poly = e_poly + term
                for n in range(k):
                    e_poly = e_poly.substitute(-1 - n, ModPoly(p, dict(key[n])))
                phase = phase + e_poly
                continue
        if all(v.is_zero for v in tab):
            const = Cyclo.rational(0)
            continue
        lead_value = next(v for v in tab if not v.is_zero)
        inv = _inverse_or_none(lead_value)
        const = const * lead_value
        out.append((key, tuple(v * inv for v in tab)))
    return phase, const, tuple(out)


def _interp_mod(values: Sequence[int], var: int, p: int) -> ModPoly:
    """The F_p polynomial in ``var`` taking ``values[c]`` at c (Lagrange indicators)."""
    out = ModPoly(p)
    for c, e in enumerate(values):
        if e % p:
            shifted = ModPoly(p, {((var, 1),): 1, (): -c % p} if c else {((var, 1),): 1})
            out = out + (ModPoly.const(p, 1) + shifted.power(p - 1).scale(-1)).scale(e)
    return out


def _normal_key(x: Cyclo) -> frozenset[tuple[int, frozenset[tuple[tuple[int, ...], Fraction]]]]:
    """:meth:`Cyclo.sparse_reduced` as a key."""
    return frozenset((s, frozenset(g.items())) for s, g in x.sparse_reduced().items())


@lru_cache(maxsize=16)
def _root_keys(p: int, n: int) -> dict[Hashable, int]:
    """The exponent of each p-th root of unity by its normal form over zeta_n."""
    return {_normal_key(Cyclo.root(Fraction(e, p)).lift(n)): e for e in range(p)}


def _root_exponent(ratio: Cyclo, p: int) -> int | None:
    """The e with ratio = zeta_p^e, or None."""
    n = math.lcm(ratio.n, p)
    return _root_keys(p, n).get(_normal_key(ratio.lift(n)))


def _canon_atoms(
    atoms: Sequence[tuple[ModPoly, tuple[Cyclo, ...]]], phase: ModPoly, const: Cyclo, p: int
) -> tuple[ModPoly, Cyclo, tuple[tuple[tuple[tuple[QMono, int], ...], tuple[Cyclo, ...]], ...]]:
    """Atoms with arguments made monic and constant-free (tables permuted), equal arguments
    merged, a single-variable atom absorbing the phase terms in that variable alone, a table
    that is a constant times p-th roots of unity written back as phase and constant, and every
    other table scaled to 1 at its first nonzero entry."""
    merged: dict[tuple[tuple[QMono, int], ...], list[Cyclo]] = {}
    for arg, table in atoms:
        if not arg.variables():
            const = const * table[arg.terms.get(ONE_Q, 0) % p]
            continue
        lead = min(m for m in arg.terms if m)
        a = arg.terms[lead]
        c0 = arg.terms.get(ONE_Q, 0)
        monic = (arg + ModPoly.const(p, -c0)).scale(pow(a, -1, p))
        permuted = [table[(a * t + c0) % p] for t in range(p)]
        key = monic.key()
        if key in merged:
            merged[key] = [x * y for x, y in zip(merged[key], permuted, strict=True)]
        else:
            merged[key] = permuted
    phase = phase.copy()
    out: list[tuple[tuple[tuple[QMono, int], ...], tuple[Cyclo, ...]]] = []
    for key in sorted(merged):
        tab = merged[key]
        if len(key) == 1 and key[0][1] == 1 and len(key[0][0]) == 1 and key[0][0][0][1] == 1:
            x = key[0][0][0][0]
            alone = {m: c for m, c in phase.terms.items() if m and all(v == x for v, _e in m)}
            for m in alone:
                del phase.terms[m]
            poly = ModPoly(p, alone)
            tab = [tab[t] * Cyclo.root(Fraction(poly.value({x: t}), p)) for t in range(p)]
        if all(not v.is_zero for v in tab):
            inv = _inverse_or_none(tab[0])
            exps = [_root_exponent(v * inv, p) for v in tab]
            if all(e is not None for e in exps):
                const = const * tab[0]
                arg = ModPoly(p, dict(key))
                placeholder = -1
                e_poly = _interp_mod([int(e) for e in exps if e is not None], placeholder, p)
                phase = phase + e_poly.substitute(placeholder, arg)
                continue
        if all(v.is_zero for v in tab):
            const = Cyclo.rational(0)
            continue
        lead_value = next(v for v in tab if not v.is_zero)
        inv = _inverse_or_none(lead_value)
        const = const * lead_value
        out.append((key, tuple(v * inv for v in tab)))
    return phase, const, tuple(out)


def _inverse_or_none(c: Cyclo) -> Cyclo:
    """1 / c for a nonzero cyclotomic c."""
    inv = _cyclo_inverse(c)
    if inv is None:
        raise PathSumError(f"{c} has no inverse")
    return inv


def _clear(
    row: tuple[dict[int, int], int], col: int, a: Mapping[int, int], b: int, p: int
) -> tuple[dict[int, int], int]:
    """``row`` minus the multiple of the pivot row ``(a, b)`` that clears ``col``."""
    ra, rb = row
    f = ra.get(col, 0)
    if not f:
        return row
    out = dict(ra)
    for v, c in a.items():
        out[v] = (out.get(v, 0) - f * c) % p
    return {v: c for v, c in out.items() if c}, (rb - f * b) % p


def nonzero_point(f: ModPoly) -> dict[int, int]:
    """Values of the variables of the nonzero ``f`` with ``f != 0``: the variables outside a
    least variable set of a monomial are 0, then each variable in turn is the least value that is
    no root of the first nonzero coefficient, a polynomial in it alone."""
    keep = min(({v for v, _e in m} for m in f.terms), key=lambda s: (len(s), sorted(s)))
    terms = {m: c for m, c in f.terms.items() if {v for v, _e in m} <= keep}
    out: dict[int, int] = {}
    for v in sorted(keep):
        by_rest: dict[QMono, dict[int, int]] = {}
        for m, c in terms.items():
            e = dict(m).get(v, 0)
            by_rest.setdefault(tuple(x for x in m if x[0] != v), {})[e] = c
        alone = by_rest[min(by_rest)]
        out[v] = next(
            t for t in range(f.p) if sum(c * pow(t, e, f.p) for e, c in alone.items()) % f.p
        )
        terms = {
            m: c
            for m, row in by_rest.items()
            if (c := sum(c * pow(out[v], e, f.p) for e, c in row.items()) % f.p)
        }
    return out


_Factor = tuple[tuple[ModPoly, ...], tuple[Cyclo, ...]]
"""A table read at the base-p number its arguments make, least digit first."""


def _through_rows(x: QuditCanon, f: ModPoly) -> ModPoly:
    """``f`` with the pivots of ``x`` replaced by their rows."""
    for pivot, value in x.rows:
        f = f.substitute(pivot, ModPoly(x.p, dict(value)))
    return f


def _factors(x: QuditCanon, over: QuditCanon) -> list[_Factor]:
    """The tables of ``x``, their arguments over the free variables of ``over``."""
    tables = [*(((arg,), table) for arg, table in x.atoms), *x.katoms]
    return [
        (tuple(_through_rows(over, ModPoly(x.p, dict(arg))) for arg in args), table)
        for args, table in tables
    ]


SUPPORT_TERMS = 4096
"""The most terms of a polynomial of :func:`_table_support`."""


def _table_support(p: int, factors: Iterable[_Factor]) -> ModPoly:
    """A polynomial that is nonzero where no table of ``factors`` is zero: the product over the
    zeros of each table of ``1 - prod_j (1 - (arg_j - z_j)^(p-1))``; raises
    :class:`PathSumUnsupported` over :data:`SUPPORT_TERMS` terms."""
    one = ModPoly.const(p, 1)
    out = one
    for args, table in factors:
        for index, value in enumerate(table):
            if not value.is_zero:
                continue
            here = one
            for j, arg in enumerate(args):
                off = arg + ModPoly.const(p, -(index // p**j))
                here = here * (one + off.power(p - 1).scale(p - 1))
            out = out * (one + here.scale(p - 1))
            if len(out.terms) > SUPPORT_TERMS:
                raise PathSumUnsupported(f"a table support of more than {SUPPORT_TERMS} terms")
    return out


def _quotient_point(a: QuditCanon, b: QuditCanon) -> dict[int, int] | None:
    """Free values where two forms with the same rows and table supports differ, away from the
    zeros of the tables they share. With no other table, the least point, or that of the phase
    difference minus its value there. Else the first index where two tables differ, each the
    product of one side's factors: in one variable, the others of a monomial it is in at 1 and
    the rest at 0, then in the variables of one table of the forms. None when there is no
    difference; raises :class:`PathSumUnsupported` when no such table shows one."""
    p = a.p
    phase = _through_rows(a, ModPoly(p, dict(a.phase)))
    phase = phase + _through_rows(a, ModPoly(p, dict(b.phase))).scale(p - 1)
    over, under = _factors(a, a), _factors(b, a)
    shared: list[_Factor] = []
    for factor in [*over]:
        if factor in under:
            over.remove(factor)
            under.remove(factor)
            shared.append(factor)
    support = _table_support(p, shared)
    args = [arg for factors, _t in (*over, *under) for arg in factors]
    monos = {frozenset(v for v, _e in m) for f in (phase, *args) for m in f.terms}
    zero = dict.fromkeys(a.boundary, 0)

    def differ(free: Mapping[int, int]) -> bool:
        at = {**zero, **free}
        if not support.value(at):
            return False
        sides = [a.const * Cyclo.root(Fraction(phase.value(at), p)), b.const]
        for side, tables in enumerate((over, under)):
            for factors, table in tables:
                index = sum(arg.value(at) * p**j for j, arg in enumerate(factors))
                sides[side] = sides[side] * table[index]
        return sides[0] != sides[1]

    if not over and not under:
        least = nonzero_point(support)
        if differ(least):
            return least
        left = support * (phase + ModPoly.const(p, -phase.value({**zero, **least})))
        return nonzero_point(left) if left.terms else None
    axes = {(len(m), v, tuple(sorted(m - {v}))) for m in monos for v in m}
    axes |= {(1, v, ()) for m in monos for v in m}
    tables: list[tuple[tuple[int, ...], dict[int, int]]] = [((), {})]
    tables += [((v,), dict.fromkeys(others, 1)) for _n, v, others in sorted(axes)]
    for factors, table in (*over, *under):
        used = tuple(sorted({v for arg in factors for v in arg.variables()}))
        if 1 < len(used) and p ** len(used) <= len(table):
            tables.append((used, {}))
    for used, fixed in tables:
        for digits in product(range(p), repeat=len(used)):
            free = {**fixed, **dict(zip(used, digits, strict=True))}
            if differ(free):
                return free
    raise PathSumUnsupported("tables that differ in no single variable")


def difference_point_qudit(a: QuditCanon, b: QuditCanon) -> dict[int, int] | None:
    """The point built from the first difference of two canonical forms over Z_p, None when they
    are one function: :func:`nonzero_point` of the support of the tables of one form times what
    a row or the table support of the other becomes on it, or with equal supports
    :func:`_quotient_point`. Raises :class:`PathSumUnsupported` when the forms differ in no
    table read there, or a table support is too long."""
    p = a.p
    on = [ModPoly(p) if x.zero else _table_support(p, _factors(x, x)) for x in (a, b)]
    if not on[0].terms or not on[1].terms:
        live = [x.complete(nonzero_point(s)) for x, s in zip((a, b), on, strict=True) if s.terms]
        return live[0] if live else None
    for x, y, support, other in ((a, b, on[0], on[1]), (b, a, on[1], on[0])):
        rows = [ModPoly(p, dict(rest)) + ModPoly(p, {((q, 1),): p - 1}) for q, rest in y.rows]
        for broken in (*rows, ModPoly.const(p, 1) + other.scale(p - 1)):
            hit = support * _through_rows(x, broken)
            if hit.terms:
                return x.complete(nonzero_point(hit))
    free = _quotient_point(a, b)
    return None if free is None else a.complete(free)


def entry_enumerated_qudit(
    ps: QuditPathSum, values: Mapping[int, int], max_paths: int
) -> Cyclo | None:
    """The entry at one boundary assignment: the boundary substituted and reduced, then the
    sum over every assignment in Z_p of each path variable left (at most ``max_paths`` of
    them) evaluated exactly; None when more remain."""
    at = ps.copy()
    at.phase = at.phase.assign(values)
    at.constraints = [c.assign(values) for c in at.constraints]
    at.atoms = [(a.assign(values), t) for a, t in at.atoms]
    at.katoms = [(tuple(c.assign(values) for c in a), t) for a, t in at.katoms]
    if any(set(c.terms) == {ONE_Q} for c in at.constraints):
        return Cyclo.rational(0)
    at = reduce_qudit(at)
    if at.is_zero:
        return Cyclo.rational(0)
    path = sorted(at.path)
    if len(path) > max_paths:
        return None
    p = at.p
    total = Cyclo.rational(0)
    for digits in product(range(p), repeat=len(path)):
        point = dict(zip(path, digits, strict=True))
        if any(c.value(point) for c in at.constraints):
            continue
        term = Cyclo.root(Fraction(at.phase.value(point), p))
        for arg, table in at.atoms:
            term = term * table[arg.value(point)]
        for args, table in at.katoms:
            term = term * table[sum(a.value(point) * p**j for j, a in enumerate(args))]
        total = total + term
    return at.const * total


def entry_at_qudit(ps: QuditPathSum, values: Mapping[int, int]) -> Cyclo:
    """The entry at one boundary assignment: the boundary substituted, then reduced; raises
    :class:`PathSumUnsupported` when a path variable remains."""
    at = ps.copy()
    at.phase = at.phase.assign(values)
    at.constraints = [c.assign(values) for c in at.constraints]
    at.atoms = [(a.assign(values), t) for a, t in at.atoms]
    at.katoms = [(tuple(c.assign(values) for c in a), t) for a, t in at.katoms]
    at = reduce_qudit(at)
    if at.is_zero:
        return Cyclo.rational(0)
    if at.path:
        raise PathSumUnsupported(f"{len(at.path)} path variable(s) left at this entry")
    if any(c.terms for c in at.constraints):
        return Cyclo.rational(0)
    return at.const * Cyclo.root(Fraction(at.phase.terms.get(ONE_Q, 0), at.p))


__all__ = [
    "SQRT2",
    "Canon",
    "Cyclo",
    "ModPoly",
    "PathSum",
    "PathSumError",
    "PathSumUnsupported",
    "PhasePoly",
    "QuditCanon",
    "QuditPathSum",
    "Residual",
    "Step",
    "Surd",
    "boolean_eliminate",
    "canonical",
    "canonical_qudit",
    "constant",
    "cyclotomic",
    "dft_table",
    "difference_point",
    "difference_point_qudit",
    "dyadic_groups",
    "eliminate",
    "eliminate_qudit",
    "entry_at",
    "entry_at_qudit",
    "entry_enumerated_qudit",
    "gauss_sum",
    "legendre",
    "nonzero_point",
    "pair_limit",
    "parity_difference",
    "reduce",
    "reduce_qudit",
    "residual_form",
    "restrict_boundary",
    "sqrt_prime",
    "term_limit",
    "with_sqrt2",
]
