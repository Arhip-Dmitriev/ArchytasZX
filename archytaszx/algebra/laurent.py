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

"""Exact Laurent polynomials over Q(zeta_M) in the variables ``z_a = e^{2 pi i a / s}`` of the
symbolic phases ``a`` (in turns): :class:`LaurentRing` and its elements :class:`Laurent`. A
Laurent polynomial is zero for all real ``a`` exactly when every coefficient is zero."""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from functools import lru_cache

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import Cyclo, PathSumError, Surd, constant, cyclotomic, with_sqrt2

Key = tuple[int, ...]
Vec = tuple[int, ...]


class LaurentError(Exception):
    """A value outside the ring."""


@lru_cache(maxsize=64)
def _powers(m: int) -> tuple[Vec, ...]:
    """``zeta_m^k`` for ``k < m`` over ``1 .. zeta^(phi(m) - 1)``."""
    phi = cyclotomic(m)
    deg = len(phi) - 1
    row = [1] + [0] * (deg - 1)
    out = []
    for _ in range(m):
        out.append(tuple(row))
        top = row[-1]
        row = [0, *row[:-1]]
        if top:
            row = [x - top * c for x, c in zip(row, phi, strict=False)]
    return tuple(out)


class Laurent:
    """An element: exponent tuple to integer coefficient vector over one denominator."""

    __slots__ = ("den", "ring", "terms")

    def __init__(self, ring: LaurentRing, terms: dict[Key, Vec], den: int = 1) -> None:
        self.ring = ring
        self.terms = terms
        self.den = den

    def __bool__(self) -> bool:
        return bool(self.terms)

    def _clean(self, terms: dict[Key, Vec], den: int) -> Laurent:
        terms = {k: v for k, v in terms.items() if any(v)}
        if den != 1:
            g = math.gcd(den, *(x for v in terms.values() for x in v))
            if g > 1:
                terms = {k: tuple(x // g for x in v) for k, v in terms.items()}
                den //= g
        return Laurent(self.ring, terms, den)

    def __add__(self, other: Laurent) -> Laurent:
        if not self.terms:
            return other
        if not other.terms:
            return self
        den = math.lcm(self.den, other.den)
        f, g = den // self.den, den // other.den
        out = self.terms if f == 1 else {k: tuple(f * x for x in v) for k, v in self.terms.items()}
        out = dict(out)
        for k, v in other.terms.items():
            old = out.get(k)
            out[k] = (
                tuple(g * x for x in v)
                if old is None
                else tuple(x + g * y for x, y in zip(old, v, strict=True))
            )
        return self._clean(out, den)

    def __neg__(self) -> Laurent:
        return Laurent(
            self.ring, {k: tuple(-x for x in v) for k, v in self.terms.items()}, self.den
        )

    def __sub__(self, other: Laurent) -> Laurent:
        return self + (-other)

    def __mul__(self, other: Laurent) -> Laurent:
        if not self.terms or not other.terms:
            return self.ring.zero
        one = self.ring.one
        if self is one:
            return other
        if other is one:
            return self
        powers, m, deg = self.ring.powers, self.ring.m, self.ring.degree
        out: dict[Key, list[int]] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                acc = out.setdefault(tuple(x + y for x, y in zip(k1, k2, strict=True)), [0] * deg)
                for i, x in enumerate(v1):
                    if not x:
                        continue
                    for j, y in enumerate(v2):
                        if not y:
                            continue
                        e, c = (i + j) % m, x * y
                        if e < deg:
                            acc[e] += c
                        else:
                            for t, w in enumerate(powers[e]):
                                if w:
                                    acc[t] += c * w
        return self._clean({k: tuple(v) for k, v in out.items()}, self.den * other.den)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Laurent):
            return NotImplemented
        return self.den == other.den and self.terms == other.terms

    def __hash__(self) -> int:
        return hash((self.den, frozenset(self.terms.items())))

    @property
    def is_unit(self) -> bool:
        """Whether this element is one monomial times a nonzero number."""
        return len(self.terms) == 1

    @property
    def is_number(self) -> bool:
        """Whether no variable occurs."""
        return all(not any(k) for k in self.terms)

    def inverse(self) -> Laurent:
        """The inverse of a unit."""
        if not self.is_unit:
            raise LaurentError("not a unit")
        ((key, vec),) = self.terms.items()
        back = tuple(-e for e in key)
        support = [i for i, x in enumerate(vec) if x]
        ring = self.ring
        if len(support) == 1:
            i = support[0]
            x = vec[i]
            sign = 1 if x > 0 else -1
            power = ring.powers[-i % ring.m]
            return self._clean({back: tuple(sign * self.den * w for w in power)}, abs(x))
        inv = Cyclo(ring.m, {i: Fraction(x, self.den) for i, x in enumerate(vec) if x}).inverse()
        return ring.cyclo(inv) * Laurent(ring, {back: ring.powers[0]})

    def cyclo(self) -> Cyclo:
        """The number as a :class:`Cyclo`."""
        if not self.is_number:
            raise LaurentError("a variable occurs")
        vec = next(iter(self.terms.values()), ())
        return Cyclo(self.ring.m, {i: Fraction(x, self.den) for i, x in enumerate(vec) if x})

    def at(self, turns: Mapping[str, Fraction]) -> Cyclo:
        """The value with each symbol at a rational number of turns."""
        total = Cyclo.rational(0)
        for key, vec in self.terms.items():
            angle = Fraction(0)
            for e, a in zip(key, self.ring.names, strict=True):
                angle += Fraction(e, self.ring.scale) * turns[a]
            part = Cyclo(self.ring.m, {i: Fraction(x, self.den) for i, x in enumerate(vec) if x})
            total = total + part * Cyclo.root(angle)
        return total

    def __repr__(self) -> str:
        return f"Laurent({self.terms}, {self.den})"


class LaurentRing:
    """Q(zeta_m)[z_a, z_a^-1] for the symbols ``names``, ``z_a = e^{2 pi i a / scale}``."""

    def __init__(self, m: int, names: Sequence[str] = (), scale: int = 1) -> None:
        self.m = m
        self.names = tuple(names)
        self.scale = scale
        self.key = (m, self.names, scale)
        self.powers = _powers(m)
        self.degree = len(self.powers[0])
        self.zero = Laurent(self, {})
        self.one = Laurent(self, {(0,) * len(self.names): self.powers[0]})

    def number(self, value: Fraction | int) -> Laurent:
        """A rational number."""
        v = Fraction(value)
        if not v:
            return self.zero
        if v == 1:
            return self.one
        vec = (v.numerator, *([0] * (self.degree - 1)))
        return Laurent(self, {(0,) * len(self.names): vec}, v.denominator)

    def root(self, turns: Fraction, symbols: Mapping[str, Fraction] | None = None) -> Laurent:
        """``e^{2 pi i (turns + sum c_a a)}`` for ``symbols`` = the ``c_a``."""
        t = turns % 1
        if self.m % t.denominator:
            raise LaurentError(f"e^(2 pi i {t}) is outside Q(zeta_{self.m})")
        key = []
        for name in self.names:
            c = (symbols or {}).get(name, Fraction(0)) * self.scale
            if c.denominator != 1:
                raise LaurentError(f"{c / self.scale} {name} is no power of the ring's variable")
            key.append(int(c))
        k = int(t * self.m)
        if not k and not any(key):
            return self.one
        return Laurent(self, {tuple(key): self.powers[k]})

    def cyclo(self, value: Cyclo) -> Laurent:
        """The number ``value``."""
        if self.m % value.n:
            raise LaurentError(f"Q(zeta_{value.n}) is outside Q(zeta_{self.m})")
        step = self.m // value.n
        den = math.lcm(1, *(v.denominator for v in value.c.values()))
        acc = [0] * self.degree
        for e, v in value.c.items():
            c = int(v * den)
            for t, w in enumerate(self.powers[e * step % self.m]):
                acc[t] += c * w
        return self.zero._clean({(0,) * len(self.names): tuple(acc)}, den)


@lru_cache(maxsize=256)
def root_of(r: int) -> Cyclo:
    """``sqrt(r)`` for a positive integer ``r``, by Gauss sums."""
    out = Cyclo.rational(1)
    p = 2
    while r > 1:
        while r % (p * p) == 0:
            r //= p * p
            out = out.scale(p)
        if r % p == 0:
            r //= p
            if p == 2:
                part = Cyclo(8, {1: Fraction(1), 7: Fraction(1)})
            else:
                terms: dict[int, Fraction] = {}
                for k in range(p):
                    e = k * k % p
                    terms[e] = terms.get(e, Fraction(0)) + 1
                part = Cyclo(p, terms)
                if p % 4 == 3:
                    part = part * Cyclo.root(Fraction(-1, 4))
            out = out * part
        p += 1
    return out


def as_cyclo(expr: sp.Expr) -> Cyclo:
    """The number ``expr`` as a :class:`Cyclo`; :class:`LaurentError` when it is none."""
    try:
        c, k = constant(expr)
    except PathSumError as exc:
        raise LaurentError(str(exc)) from exc
    value = with_sqrt2(c, k)
    if isinstance(value, Surd):
        return Cyclo.root(value.t).scale(value.q) * root_of(value.r)
    return value


def least(value: Cyclo) -> Cyclo:
    """``value`` over the smallest order that its reduced exponents allow."""
    red = value.reduced()
    g = math.gcd(value.n, *(i for i, x in enumerate(red) if x))
    return Cyclo(value.n // g, {i // g: x for i, x in enumerate(red) if x})


Split = tuple[Fraction, dict[str, Fraction]]
"""A phase in turns: a rational number and the rational multiple of each symbol."""


def split_turns(expr: sp.Expr) -> Split:
    """The :data:`Split` of a phase in turns; :class:`LaurentError` when it has none."""
    const = Fraction(0)
    parts: dict[str, Fraction] = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        c, rest = term.as_coeff_Mul(rational=True)
        if not c.is_Rational:
            raise LaurentError(f"the phase {expr} is not rational")
        q = Fraction(int(c.p), int(c.q))
        if rest == 1:
            const += q
        elif rest.is_Symbol and not rest.is_integer:
            name = str(rest.name)
            parts[name] = parts.get(name, Fraction(0)) + q
        else:
            raise LaurentError(f"the phase {expr} is not linear in its symbols")
    return const, {a: c for a, c in parts.items() if c}


Terms = list[tuple[Cyclo, dict[str, Fraction]]]
"""A sum of numbers times ``e^{2 pi i (sum c_a a)}``."""


def scalar_terms(expr: sp.Expr) -> Terms:
    """The :data:`Terms` of a scalar; :class:`LaurentError` when it has none."""
    expr = sp.sympify(expr)
    if not expr.free_symbols:
        return [(as_cyclo(expr), {})]
    if expr.is_Add:
        return [t for arg in expr.args for t in scalar_terms(arg)]
    if expr.is_Mul:
        out: Terms = [(Cyclo.rational(1), {})]
        for arg in expr.args:
            out = _product(out, scalar_terms(arg))
        return out
    if isinstance(expr, sp.exp):
        const, parts = split_turns(expr.args[0] / (2 * sp.pi * sp.I))
        return [(Cyclo.root(const), parts)]
    if expr.is_Pow and expr.exp.is_Integer and int(expr.exp) > 0:
        out = [(Cyclo.rational(1), {})]
        base = scalar_terms(expr.base)
        for _ in range(int(expr.exp)):
            out = _product(out, base)
        return out
    raise LaurentError(f"the scalar {expr} is outside the ring")


def _product(a: Terms, b: Terms) -> Terms:
    out: Terms = []
    for ca, pa in a:
        for cb, pb in b:
            parts = {x: pa.get(x, Fraction(0)) + pb.get(x, Fraction(0)) for x in {*pa, *pb}}
            out.append((ca * cb, {x: c for x, c in parts.items() if c}))
    return out


def common_ring(numbers: Iterable[Cyclo], splits: Iterable[Split], order: int = 1) -> LaurentRing:
    """The ring holding ``numbers``, the exponentials of ``splits`` and ``zeta_order``."""
    m, scale = order, 1
    names: set[str] = set()
    for value in numbers:
        m = math.lcm(m, value.n)
    for const, parts in splits:
        m = math.lcm(m, const.denominator)
        for name, c in parts.items():
            names.add(name)
            scale = math.lcm(scale, c.denominator)
    return LaurentRing(m, sorted(names), scale)


__all__ = [
    "Laurent",
    "LaurentError",
    "LaurentRing",
    "Split",
    "Terms",
    "as_cyclo",
    "common_ring",
    "least",
    "root_of",
    "scalar_terms",
    "split_turns",
]
