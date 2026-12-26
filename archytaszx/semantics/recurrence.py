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

"""A short linear recurrence of ``v, T v, T^2 v, ...`` over a Laurent ring.

:func:`recurrence` returns ``[c_0, ..., c_(r-1)]`` with ``T^r v = sum c_i T^i v``. Candidates are
the least one over the numbers (:func:`_of_numbers`, by elimination modulo a prime) and a product
of characteristic polynomials of the strongly connected parts of ``T`` (:func:`_of_parts`); each
is checked by exact arithmetic before it is returned.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Hashable, Mapping, Sequence
from fractions import Fraction
from typing import Any

from sympy import isprime  # type: ignore[import-untyped]

from archytaszx.algebra.laurent import Laurent, LaurentRing
from archytaszx.algebra.pathsum import Cyclo

Vector = dict[Any, Laurent]
Poly = list[Laurent]
"""The coefficients of a monic polynomial from the constant one, without the leading one."""

MAX_PART = 16
"""The most elements of a part whose characteristic polynomial is computed."""


def _axpy(v: Vector, c: Laurent, w: Mapping[Hashable, Laurent]) -> Vector:
    """``v + c w``."""
    out = dict(v)
    for k, x in w.items():
        value = out[k] + c * x if k in out else c * x
        if value.terms:
            out[k] = value
        else:
            out.pop(k, None)
    return out


def _apply(step: Callable[[Vector], Vector], f: Poly, v: Vector, one: Laurent) -> Vector:
    """``f(T) v``."""
    out: Vector = {}
    for c in f:
        out = _axpy(out, c, v)
        v = step(v)
    return _axpy(out, one, v)


def _times(f: Poly, g: Poly, ring: LaurentRing) -> Poly:
    """The product of two monic polynomials."""
    a, b = [*f, ring.one], [*g, ring.one]
    out = [ring.zero] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return out[:-1]


def _characteristic(ring: LaurentRing, a: list[list[Laurent]]) -> Poly:
    """The characteristic polynomial of ``a`` (Faddeev and LeVerrier)."""
    n = len(a)
    out: Poly = []
    m = [[ring.one if i == j else ring.zero for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        am = [
            [sum((a[i][t] * m[t][j] for t in range(n)), ring.zero) for j in range(n)]
            for i in range(n)
        ]
        c = sum((am[i][i] for i in range(n)), ring.zero) * ring.number(Fraction(-1, k))
        out.append(c)
        m = [[am[i][j] + c if i == j else am[i][j] for j in range(n)] for i in range(n)]
    return out[::-1]


def _parts(images: Mapping[Hashable, Vector]) -> list[list[Hashable]]:
    """The strongly connected parts of the graph of ``images``."""
    reach: dict[Hashable, set[Hashable]] = {}
    for x in images:
        seen, todo = {x}, [x]
        while todo:
            fresh = set(images[todo.pop()]) - seen
            seen |= fresh
            todo += fresh
        reach[x] = seen
    out: list[list[Hashable]] = []
    for x in images:
        if not any(x in part for part in out):
            out.append([y for y in images if y in reach[x] and x in reach[y]])
    return out


def _values(ring: LaurentRing, p: int, z: int) -> Callable[[Laurent], int]:
    """The map to the numbers mod ``p`` with ``zeta_m`` at ``z`` and each variable at one value."""
    powers = [pow(z, k, p) for k in range(ring.degree)]
    points = [pow(2 * i + 3, 65537, p) for i in range(len(ring.names))]

    def value(x: Laurent) -> int:
        total = 0
        for key, vec in x.terms.items():
            part = sum(a * b for a, b in zip(vec, powers, strict=True))
            for point, e in zip(points, key, strict=True):
                part = part * pow(point, e, p) % p
            total += part
        return total * pow(x.den, -1, p) % p

    return value


def _of_parts(ring: LaurentRing, step: Callable[[Vector], Vector], v: Vector) -> Poly | None:
    """A product of characteristic polynomials of parts of ``T`` that maps ``v`` to zero."""
    images: dict[Hashable, Vector] = {}
    todo = list(v)
    while todo:
        x = todo.pop()
        if x not in images:
            images[x] = step({x: ring.one})
            todo += images[x]
    found: list[Poly] = []
    for part in _parts(images):
        if len(part) > MAX_PART:
            return None
        rows = [[images[y].get(x, ring.zero) for y in part] for x in part]
        found.append(_characteristic(ring, rows))
    distinct = sorted((f for i, f in enumerate(found) if f not in found[:i]), key=len)
    p = _prime(ring.m)
    value = _values(ring, p, _root(ring.m, p))
    table = {x: {y: value(c) for y, c in im.items()} for x, im in images.items()}
    factors = [[*map(value, f), 1] for f in distinct]

    def applied(which: Sequence[int]) -> dict[Any, int]:
        w = {x: value(c) for x, c in v.items()}
        for i in which:
            total: dict[Any, int] = {}
            for c in factors[i]:
                for x, e in w.items():
                    total[x] = (total.get(x, 0) + c * e) % p
                moved: dict[Any, int] = {}
                for x, e in w.items():
                    for y, k in table[x].items():
                        moved[y] = (moved.get(y, 0) + e * k) % p
                w = moved
            w = {x: e for x, e in total.items() if e}
        return w

    used: list[int] = []
    while applied(used):
        used += range(len(factors))
    for i in used[::-1]:
        fewer = list(used)
        fewer.remove(i)
        if not applied(fewer):
            used = fewer
    out: Poly = []
    for i in used:
        out = _times(out, distinct[i], ring)
    return [-c for c in out]


def _prime(m: int) -> int:
    """A prime above ``2^400`` that is 1 mod ``m``."""
    p = (1 << 400) // m * m + 1
    while not isprime(p):
        p += m
    return p


def _root(m: int, p: int) -> int:
    """An element of order ``m`` mod ``p``."""
    for g in range(2, p):
        z = pow(g, (p - 1) // m, p)
        if all(pow(z, m // q, p) != 1 for q in range(2, m + 1) if m % q == 0):
            return z
    raise ArithmeticError


def _least(p: int, columns: list[dict[Any, int]]) -> list[int] | None:
    """``c`` with the first column that depends on those before it as their sum by ``c``."""
    rows: list[tuple[Hashable, dict[Any, int], dict[Any, int]]] = []
    for n, column in enumerate(columns):
        v, how = {k: x for k, x in column.items() if x}, {n: 1}
        for pivot, row, made in rows:
            q = v.get(pivot, 0)
            if q:
                for target, source in ((v, row), (how, made)):
                    for k, x in source.items():
                        target[k] = (target.get(k, 0) - q * x) % p
                v = {k: x for k, x in v.items() if x}
        if not v:
            return [-how.get(i, 0) % p for i in range(n)]
        pivot = next(iter(v))
        inv = pow(v[pivot], -1, p)
        row, made = ({k: x * inv % p for k, x in part.items()} for part in (v, how))
        rows.append((pivot, row, made))
    return None


def _rational(x: int, p: int) -> Fraction:
    """The fraction of least height that is ``x`` mod ``p``."""
    a, b, s, t = p, x % p, 0, 1
    bound = math.isqrt(p // 2)
    while b > bound:
        q = a // b
        a, b, s, t = b, a - q * b, t, s - q * t
    return Fraction(b, t)


def _of_numbers(
    ring: LaurentRing, step: Callable[[Vector], Vector], v: Vector, most: int
) -> Poly | None:
    """The least recurrence when no variable occurs, of at most ``most`` terms."""
    vectors = [v]
    for _ in range(most):
        vectors.append(step(vectors[-1]))
    p = _prime(ring.m)
    z = _root(ring.m, p)
    found: list[list[int]] = []
    units = [j for j in range(1, ring.m + 1) if math.gcd(j, ring.m) == 1]
    for j in units:
        value = _values(ring, p, pow(z, j, p))
        c = _least(p, [{k: value(x) for k, x in w.items()} for w in vectors])
        if c is None or (found and len(c) != len(found[0])):
            return None
        found.append(c)
    basis: list[dict[Any, int]] = [{j: pow(z, j * k, p) for j in units} for k in range(ring.degree)]
    out: Poly = []
    for i in range(len(found[0])):
        cs = _least(p, [*basis, {j: c[i] for j, c in zip(units, found, strict=True)}])
        if cs is None:
            return None
        cs += [0] * (ring.degree - len(cs))
        fractions = [_rational(x, p) for x in cs]
        out.append(ring.cyclo(Cyclo(ring.m, {k: x for k, x in enumerate(fractions) if x})))
    return out


def recurrence(
    ring: LaurentRing, step: Callable[[Vector], Vector], v: Vector, most: int
) -> Poly | None:
    """``c`` with ``T^r v = sum c_i T^i v`` for ``T = step`` and ``r = len(c) <= most``, None when
    none was found."""
    images = [v]
    for _ in range(min(most, 3)):
        images.append(step(images[-1]))
    numbers = all(x.is_number for w in images for x in w.values())
    c = _of_numbers(ring, step, v, most) if numbers else _of_parts(ring, step, v)
    if c is None or len(c) > most:
        return None
    return None if _apply(step, [-x for x in c], v, ring.one) else c


__all__ = ["Vector", "recurrence"]
