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

"""Lean 4 proofs of equalities over symbolic dimensions by the verified normaliser of
``ArchytasZX.SymNet``.

:func:`export_symbolic` writes both diagrams as networks, their dimensions as monomials in
the dimension symbols (``DT``), their phases as roots of unity times atoms ``ex g`` (``PT``),
their scalars as constant expressions (``S0``, ``S1``) and proves ``Equal`` by ``equal_sym``:
the kernel normalises the scaled difference of the two networks' expressions to nothing
(``decide +kernel``), for every value of the dimension symbols and phase parameters.

The functions below the exporter mirror their Lean namesakes on tuples, so that
:func:`sym_check` predicts ``symCheck``: ``DMon`` is ``(c, e)``, ``IPoly`` a tuple of
``(monomial, coefficient)``, ``CMon`` ``(q, r, sq, rc, am, gc)``, a factor ``(DMon, IPoly)``
and a term ``(CMon, sums, dels, phs)``.
"""

from __future__ import annotations

import contextlib
import contextvars
import functools
import gc
import heapq
import itertools
import math
import operator
import pickle
import re
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from fractions import Fraction
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp, simplify
from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_lin import lin_source
from archytaszx.semantics.lean_net import (
    NetTooLarge,
    NetUnsupported,
    _Export,
    _join,
    _klean,
    _paren,
    _split_list,
    batched,
    rule_polynomial,
    scalar_counts,
)
from archytaszx.semantics.lean_scalar import (
    II,
    NC,
    Ex,
    Inv,
    Om,
    Rt,
    ScalarUnsupported,
    raised_power,
)
from archytaszx.semantics.lean_stated import bound

DMon = tuple[int, tuple[int, ...]]
IPoly = tuple[tuple[tuple[int, ...], int], ...]
Fac = tuple[DMon, IPoly]
CMon = tuple[
    Fraction,
    Fraction,
    tuple[int, ...],
    tuple[int, ...],
    tuple[int, ...],
    tuple[tuple[int, DMon], ...],
]
STm = tuple[CMon, tuple[tuple[int, DMon], ...], tuple[Fac, ...], tuple[Fac, ...]]

OFF = 1000000
ROUNDS = 3
FULL_TERMS = 4096
BS_NODES = False
"""Whether the translation writes binder and splitter nodes (``bsTerm``)."""
COLLAPSE_NODES = 256
"""The fewest nodes of both networks from which :meth:`_SymExport.collapse_plan` is tried."""

BS_SMALL = 64
"""The most nodes of both networks for which :func:`export_symbolic` writes binder and
splitter nodes with BS_NODES off."""
_BS_ON = False
"""Whether the current export writes binder and splitter nodes."""
_FOLD = False
"""Whether the compact check folds binder, compact spider and splitter blocks (``trNetK``)."""
BLOCK_MAX = 8
"""The most nodes of one ``trBlockM`` theorem."""
BLOCK_TERMS = 24
"""The most nodes times terms of the largest stated expression in one ``trBlockM`` theorem."""
TR_BLOCK = 32
"""The most nodes of one ``trBlockM`` theorem of an unnormalised translation (``trNetG`` with
the identity)."""
TR_BLOCK_L = 4
"""TR_BLOCK on the rule-19 route (:func:`rx_cert_l`)."""
NORM_TERMS = 1 << 14
"""The most terms :func:`sym_check` multiplies out in the unnormalised translations."""


ID_CACHE = 1 << 17
"""The most argument objects an :func:`_by_id` table holds."""


def _by_id(f: Any) -> Any:
    """The ``lru_cache`` function ``f`` of one argument with a table keyed by the identity of the
    argument in front, emptied at ``ID_CACHE`` objects."""
    table: dict[int, tuple[Any, Any]] = {}

    @functools.wraps(f)
    def get(x: Any) -> Any:
        hit = table.get(id(x))
        if hit is not None:
            return hit[1]
        out = f(x)
        if len(table) >= ID_CACHE:
            table.clear()
        table[id(x)] = (x, out)
        return out

    def clear() -> None:
        table.clear()
        f.cache_clear()

    get.cache_clear = clear  # type: ignore[attr-defined]
    get.cache_info = f.cache_info  # type: ignore[attr-defined]
    return get


def _emod(a: int, b: int) -> int:
    """Lean's ``Int`` remainder: nonnegative, ``a`` itself for ``b = 0``."""
    return a if b == 0 else a % abs(b)


def _ediv(a: int, b: int) -> int:
    """Lean's ``Int`` division, ``a = b q + r`` with ``0 ≤ r < |b|``."""
    return 0 if b == 0 else (a - _emod(a, b)) // b


# dense vectors


def nadd(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n))


def nsub(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    return tuple(max(0, a[i] - (b[i] if i < len(b) else 0)) for i in range(len(a)))


def nle(a: Sequence[int], b: Sequence[int]) -> bool:
    return all(x <= (b[i] if i < len(b) else 0) for i, x in enumerate(a))


def trim(a: Sequence[int]) -> tuple[int, ...]:
    out = list(a)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


# dimension monomials


def dm_mul(a: DMon, b: DMon) -> DMon:
    return (a[0] * b[0], trim(nadd(a[1], b[1])))


def dm_dvd(a: DMon, b: DMon) -> bool:
    return a[0] != 0 and b[0] % a[0] == 0 and nle(a[1], b[1])


def dm_div(b: DMon, a: DMon) -> DMon:
    return (b[0] // a[0] if a[0] else 0, trim(nsub(b[1], a[1])))


def dm_const(m: DMon) -> bool:
    return all(x == 0 for x in m[1])


def dm_den(m: DMon, dv: Callable[[int], int]) -> int:
    out = m[0]
    for i, e in enumerate(m[1]):
        out *= dv(i) ** e
    return out


# polynomials


def im_ins(x: int, m: Sequence[int]) -> tuple[int, ...]:
    out = list(m)
    for i, y in enumerate(out):
        if x <= y:
            return tuple(out[:i] + [x] + out[i:])
    return tuple(out + [x])


def im_mul(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    out = tuple(a)
    for x in reversed(b):
        out = im_ins(x, out)
    return out


def ip_ins(m: tuple[int, ...], c: int, p: IPoly) -> IPoly:
    out = list(p)
    for i, (m2, c2) in enumerate(out):
        if m == m2:
            if c + c2 == 0:
                return tuple(out[:i] + out[i + 1 :])
            return tuple(out[:i] + [(m, c + c2)] + out[i + 1 :])
        if m < m2:
            if c == 0:
                return tuple(out)
            return tuple(out[:i] + [(m, c)] + out[i:])
    return tuple(out + ([(m, c)] if c != 0 else []))


def _strict(p: IPoly) -> bool:
    """Whether the monomials of ``p`` strictly increase."""
    ms = [s[0] for s in p]
    return all(map(operator.lt, ms, ms[1:]))


_WORK: list[int] | None = None
"""The monomials left to read under :func:`work_limit`; None without a limit."""


def _charge(monomials: int) -> None:
    """``monomials`` off :data:`_WORK`; :class:`OutOfWork` below zero."""
    assert _WORK is not None
    _WORK[0] -= monomials
    if _WORK[0] < 0:
        raise OutOfWork("the normaliser's work exceeds its limit")


def ip_add(p: IPoly, q: IPoly) -> IPoly:
    """``q``'s terms inserted into ``p`` by :func:`ip_ins`, last first; a merge when both
    strictly increase."""
    if _WORK is not None:
        _charge(len(p) + len(q))
    if len(q) < 2 or not (_strict(p) and _strict(q)):
        acc = p
        for m, c in reversed(q):
            acc = ip_ins(m, c, acc)
        return acc
    out: list[tuple[tuple[int, ...], int]] = []
    i = j = 0
    while i < len(p) and j < len(q):
        m, c = p[i]
        m2, c2 = q[j]
        if m == m2:
            if c + c2:
                out.append((m, c + c2))
            i += 1
            j += 1
        elif m < m2:
            out.append(p[i])
            i += 1
        else:
            if c2:
                out.append(q[j])
            j += 1
    out.extend(p[i:])
    out.extend(s for s in q[j:] if s[1])
    return tuple(out)


def ip_smul(k: int, p: IPoly) -> IPoly:
    return () if k == 0 else tuple((m, k * c) for m, c in p)


def ip_mul(p: IPoly, q: IPoly) -> IPoly:
    if _WORK is not None:
        _charge(len(p) * len(q))
    acc: IPoly = ()
    for m, c in reversed(p):
        for m2, c2 in reversed(q):
            acc = ip_ins(im_mul(m, m2), c * c2, acc)
    return acc


def ip_c(c: int) -> IPoly:
    return ip_ins((), c, ())


def ip_v(x: int) -> IPoly:
    return (((x,), 1),)


def ip_sub(p: IPoly, q: IPoly) -> IPoly:
    return ip_add(p, ip_smul(-1, q))


def ip_pow(r: IPoly, k: int) -> IPoly:
    out = ip_c(1)
    for _ in range(k):
        out = ip_mul(r, out)
    return out


@_by_id
@functools.lru_cache(maxsize=1 << 18)
def ip_varset(p: IPoly) -> frozenset[int]:
    """The variables of ``p``."""
    return frozenset(x for m, _ in p for x in m)


def ip_subst(x: int, r: IPoly, p: IPoly) -> IPoly:
    if x not in ip_varset(p):
        return p
    acc: IPoly = ()
    for m, c in reversed(p):
        rest = tuple(y for y in m if y != x)
        acc = ip_add(acc, ip_mul(ip_smul(c, ((rest, 1),)), ip_pow(r, m.count(x))))
    return acc


def ip_has(x: int, p: IPoly) -> bool:
    return x in ip_varset(p)


def ip_lin(x: int, p: IPoly) -> tuple[IPoly, IPoly] | None:
    if _WORK is not None:
        _charge(len(p))
    if not all(m.count(x) <= 1 for m, _ in p):
        return None
    if _strict(p):
        la: list[tuple[tuple[int, ...], int]] = []
        lb: list[tuple[tuple[int, ...], int]] = []
        for m, c in p:
            if not c:
                continue
            if x in m:
                mm = list(m)
                mm.remove(x)
                la.append((tuple(mm), c))
            else:
                lb.append((m, c))
        la.sort()
        return tuple(la), tuple(lb)
    a: IPoly = ()
    b: IPoly = ()
    for m, c in reversed(p):
        if x in m:
            mm = list(m)
            mm.remove(x)
            a = ip_ins(tuple(mm), c, a)
        else:
            b = ip_ins(m, c, b)
    return a, b


def ip_const(p: IPoly) -> int | None:
    if not p:
        return 0
    if len(p) == 1 and p[0][0] == ():
        return p[0][1]
    return None


def ip_modc(k: int, p: IPoly) -> IPoly:
    """``p``'s coefficients by :func:`_emod`, inserted by :func:`ip_ins` last first; a filter
    when its monomials strictly increase."""
    if not _strict(p):
        acc: IPoly = ()
        for m, c in reversed(p):
            acc = ip_ins(m, _emod(c, k), acc)
        return acc
    out = []
    for m, c in p:
        e = _emod(c, k)
        if e:
            out.append((m, e))
    return tuple(out)


@functools.lru_cache(maxsize=1 << 16)
def _modc_pm(k: int, p: IPoly) -> tuple[IPoly, IPoly]:
    """``p`` and ``-p`` modulo ``k``."""
    return ip_modc(k, p), ip_modc(k, ip_smul(-1, p))


def ip_divby(k: int, p: IPoly) -> bool:
    return all(_emod(c, k) == 0 for _, c in p)


def ip_divc(k: int, p: IPoly) -> IPoly:
    acc: IPoly = ()
    for m, c in reversed(p):
        acc = ip_ins(m, _ediv(c, k), acc)
    return acc


def ip_sign(p: IPoly) -> IPoly:
    if p and p[0][1] < 0:
        return ip_smul(-1, p)
    return p


def ip_vars(p: IPoly) -> list[int]:
    return [x for m, _ in p for x in m]


# coefficient monomials


def rnorm(q: Fraction, r: Fraction) -> tuple[Fraction, Fraction]:
    r2 = r - math.floor(r)
    if Fraction(1, 2) <= r2:
        return -q, r2 - Fraction(1, 2)
    return q, r2


def rc_ins(c: int, lst: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    out = list(lst)
    for i, x in enumerate(out):
        if c == x:
            return c, tuple(out[:i] + out[i + 1 :])
        if c < x:
            return 1, tuple(out[:i] + [c] + out[i:])
    return 1, tuple(out + [c])


def rc_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    f, lst = 1, a
    for c in reversed(b):
        g, lst = rc_ins(c, lst)
        f = g * f
    return f, lst


def gc_key(g: tuple[int, DMon]) -> tuple[int, int, tuple[int, ...]]:
    return (g[0], g[1][0], g[1][1])


def gc_ins(g: tuple[int, DMon], lst: tuple[tuple[int, DMon], ...]) -> tuple[tuple[int, DMon], ...]:
    out = list(lst)
    for i, h in enumerate(out):
        if not gc_key(h) < gc_key(g):
            return tuple(out[:i] + [g] + out[i:])
    return tuple(out + [g])


def cm_mul(a: CMon, b: CMon) -> CMon:
    q, r = rnorm(a[0] * b[0], a[1] + b[1])
    f, rc = rc_mul(a[3], b[3])
    gc = a[5]
    for g in reversed(b[5]):
        gc = gc_ins(g, gc)
    return (q * f, r, trim(nadd(a[2], b[2])), rc, trim(nadd(a[4], b[4])), gc)


def of_q(q: Fraction | int) -> CMon:
    return (Fraction(q), Fraction(0), (), (), (), ())


def _isqrt_exact(c: int) -> bool:
    s = math.isqrt(c)
    return s * s == c


def rt_c(c: int, k: int) -> CMon:
    half = _ediv(k, 2)
    if _emod(k, 2) == 0:
        return of_q(Fraction(c) ** half)
    if _isqrt_exact(c):
        return of_q(Fraction(c) ** half * math.isqrt(c))
    return (Fraction(c) ** half, Fraction(0), (), (c,), (), ())


def rt_d(d: DMon, k: int) -> CMon:
    m = rt_c(d[0], k)
    return (m[0], m[1], trim(tuple(k * x for x in d[1])), m[3], m[4], m[5])


def gcd_a(a: int, d: DMon) -> CMon:
    if dm_const(d) or abs(a) == 1:
        return of_q(math.gcd(abs(a), d[0]))
    return (Fraction(1), Fraction(0), (), (), (), ((abs(a), d),))


def ex_q(r: Fraction) -> CMon:
    q, r2 = rnorm(Fraction(1), r)
    return (q, r2, (), (), (), ())


def atom_p(j: int, k: int) -> CMon:
    return (Fraction(1), Fraction(0), (), (), trim((0,) * j + (k,)), ())


# terms


def fac_vars(f: Fac) -> list[int]:
    return ip_vars(f[1])


def _tm_vars(t: STm) -> Iterator[int]:
    """The variable occurrences of ``t``'s factors, in order."""
    flat = itertools.chain.from_iterable
    first, second = operator.itemgetter(0), operator.itemgetter(1)
    return flat(map(first, flat(map(second, itertools.chain(t[2], t[3])))))


def tm_vars(t: STm) -> list[int]:
    return list(_tm_vars(t))


def bvs(t: STm) -> list[int]:
    return [x for x, _ in t[1]]


def tm_mul(s: STm, t: STm) -> STm:
    return (cm_mul(s[0], t[0]), s[1] + t[1], s[2] + t[2], s[3] + t[3])


def mul_ok(s: STm, t: STm) -> bool:
    bs, bt = set(bvs(s)), set(bvs(t))
    return (not bs or bs.isdisjoint(_tm_vars(t))) and (not bt or bt.isdisjoint(_tm_vars(s)))


def fac_has(x: int, f: Fac) -> bool:
    return x in ip_varset(f[1])


def fac_sub(x: int, v: IPoly, f: Fac) -> Fac:
    p = ip_subst(x, v, f[1])
    return f if p is f[1] else (f[0], p)


def pin_val(s: int, b: IPoly) -> IPoly:
    return ip_smul(-s, b)


def _splits(lst: Sequence[Any]) -> list[tuple[tuple[Any, ...], Any, tuple[Any, ...]]]:
    return [(tuple(lst[:i]), lst[i], tuple(lst[i + 1 :])) for i in range(len(lst))]


# eliminations


def elim_unused(
    x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    if d[0] != 0 and all(not fac_has(x, f) for f in (*ds, *ps)):
        return rt_d(d, 2), ds, ps
    return None


def elim_delta1(
    x: int, d: DMon, pre: tuple[Fac, ...], f: Fac, post: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    a, b = lin
    s = ip_const(a)
    if s is None:
        return None
    if (
        (s in (1, -1))
        and d[0] != 0
        and dm_dvd(f[0], d)
        and all(not fac_has(x, g) or dm_dvd(g[0], f[0]) for g in (*pre, *post, *ps))
    ):
        v = pin_val(s, b)
        return (
            rt_d(dm_div(d, f[0]), 2),
            tuple(fac_sub(x, v, g) for g in (*pre, *post)),
            tuple(fac_sub(x, v, g) for g in ps),
        )
    return None


def elim_delta(x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> Any:
    for i, f in enumerate(ds):
        if x not in ip_varset(f[1]):
            continue
        e = elim_delta1(x, d, ds[:i], f, ds[i + 1 :], ps)
        if e is not None:
            return e
    return None


def char_data(x: int, d: DMon, lst: tuple[Fac, ...]) -> tuple[IPoly, IPoly] | None:
    """``charData``, folded from the last factor."""
    big_a: IPoly = ()
    big_b: IPoly = ()
    for f in reversed(lst):
        if not fac_has(x, f):
            continue
        if f[0] != d:
            return None
        lin = ip_lin(x, f[1])
        if lin is None:
            return None
        big_a, big_b = ip_add(big_a, lin[0]), ip_add(big_b, lin[1])
    return big_a, big_b


def elim_char(x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> Any:
    if d[0] != 0 and all(not fac_has(x, f) for f in ds):
        cd = char_data(x, d, ps)
        if cd is not None:
            big_a, big_b = cd
            return (
                rt_d(d, 2),
                ds + ((d, big_a),),
                tuple(f for f in ps if not fac_has(x, f)) + ((d, big_b),),
            )
    return None


def elim_gcd1(
    x: int, d: DMon, pre: tuple[Fac, ...], f: Fac, post: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> Any:
    if f[0] == d and d[0] != 0 and all(not fac_has(x, g) for g in (*pre, *post, *ps)):
        lin = ip_lin(x, f[1])
        if lin is None:
            return None
        a, b = lin
        alpha = ip_const(a)
        if alpha is None:
            return None
        if ip_divby(alpha, b):
            return gcd_a(alpha, d), pre + post, ps
    return None


def elim_gcd(x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> Any:
    for pre, f, post in _splits(ds):
        e = elim_gcd1(x, d, pre, f, post, ps)
        if e is not None:
            return e
    return None


@functools.lru_cache(maxsize=1 << 18)
def elim_var(x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> Any:
    for fn in (elim_unused, elim_delta, elim_char, elim_gcd):
        e = fn(x, d, ds, ps)
        if e is not None:
            return e
    return None


def ip_quo(k: int, p: IPoly) -> IPoly:
    return tuple((m, c // k) for m, c in p)


def split_del(r: Sequence[tuple[int, DMon]], y: int, d: DMon, f: Fac) -> tuple[Fac, Fac] | None:
    """``splitDel``: the deltas ``[D | L]`` and ``[M / D | U + m]`` of ``f``."""
    rv = [x for x, _ in r]
    if not (dm_const(d) and d[0] >= 2 and dm_dvd(d, f[0]) and rv.count(y) == 1 and (y, d) in r):
        return None
    lin = ip_lin(y, f[1])
    if lin is None:
        return None
    s = ip_const(lin[0])
    if s not in (1, -1):
        return None
    b = lin[1]
    k = d[0]
    c = sum(t[1] for t in b if not t[0])
    rest = tuple(t for t in b if t[0])
    zs = [t[0][0] for t in rest if t[1] == -s and len(t[0]) == 1]
    for z in zs:
        if (
            z != y
            and rv.count(z) == 1
            and (z, d) in r
            and [t for t in rest if t[0] == (z,)] == [((z,), -s)]
        ):
            rem = tuple(t for t in rest if t[0] != (z,))
            if ip_divby(k, rem) and c % k == 0:
                return (
                    (d, ip_add(ip_smul(s, ip_v(y)), ip_smul(-s, ip_v(z)))),
                    (dm_div(f[0], d), ip_add(ip_quo(k, rem), ip_c(c // k))),
                )
            return None
    if not ip_divby(k, rest):
        return None
    cp = c % k
    m = 1 if (s == 1 and cp != 0) else 0
    return (
        (d, ip_add(ip_smul(s, ip_v(y)), ip_c(cp))),
        (dm_div(f[0], d), ip_add(ip_quo(k, rest), ip_c((c - cp) // k + m))),
    )


def split_step(t: STm) -> STm | None:
    """``splitStep``: the first delta split by a bound variable, in place."""
    for i, f in enumerate(t[2]):
        vs = ip_varset(f[1])
        for y, d in t[1]:
            if y not in vs:
                continue
            got = split_del(t[1], y, d, f)
            if got is not None:
                return (t[0], t[1], (*t[2][:i], got[0], got[1], *t[2][i + 1 :]), t[3])
    return None


def elim_step(t: STm) -> STm | None:
    """``elimStep``, through :func:`elim_choice`."""
    got = elim_choice(t)
    return None if got is None else got[0]


def elim_all(n: int, t: STm, hints: list[tuple[int, int, int]] | None = None) -> STm:
    """``n`` rounds of :func:`elim_step` from ``t``, up to the first that fails: rules 0 to 3 by
    :class:`_ElimIx`, rule 4 by :func:`_split_choice` on the term it gives back; the choice of
    each round appended to ``hints``."""
    while n > 0 and t[1]:
        ix = _ElimIx(t)
        n = ix.run(n, hints)
        t = ix.term()
        if n == 0:
            return t
        got = _split_choice(t)
        if got is None:
            return t
        t = got[0]
        if hints is not None:
            hints.append(got[1])
        n -= 1
    return t


class _ElimIx:
    """A term with the factors reading each sum variable indexed, for rules 0 to 3 of
    :func:`elim_choice`: each round takes the first sum variable whose rules succeed, a
    variable whose rules failed tried again only after a factor reading it changes."""

    def __init__(self, t: STm) -> None:
        self.coef = t[0]
        self.sums = list(t[1])
        self.alive = [True] * len(self.sums)
        counts = Counter(x for x, _ in self.sums)
        self.pos = {x: i for i, (x, _) in enumerate(self.sums) if counts[x] == 1}
        self.dfac: dict[int, Fac] = {}
        self.pfac: dict[int, Fac] = {}
        self.dvar: dict[int, set[int]] = {}
        self.pvar: dict[int, set[int]] = {}
        self.uid = 0
        self.last = (0, 0)
        self.heap = sorted(self.pos.values())
        self.queued = set(self.heap)
        for fac, var, fs in ((self.dfac, self.dvar, t[2]), (self.pfac, self.pvar, t[3])):
            for f in fs:
                fac[self.uid] = f
                vs = ip_varset(f[1])
                if not vs.isdisjoint(self.pos):
                    for v in vs & self.pos.keys():
                        var.setdefault(v, set()).add(self.uid)
                self.uid += 1

    def touch(self, v: int) -> None:
        i = self.pos.get(v)
        if i is not None and self.alive[i] and i not in self.queued:
            self.queued.add(i)
            heapq.heappush(self.heap, i)

    def add(self, fac: dict[int, Fac], var: dict[int, set[int]], f: Fac) -> None:
        u = self.uid
        self.uid += 1
        fac[u] = f
        for v in ip_varset(f[1]) & self.pos.keys():
            var.setdefault(v, set()).add(u)
            self.touch(v)

    def drop(self, fac: dict[int, Fac], var: dict[int, set[int]], u: int) -> None:
        for v in ip_varset(fac.pop(u)[1]) & self.pos.keys():
            var[v].discard(u)
            self.touch(v)

    def put(self, fac: dict[int, Fac], var: dict[int, set[int]], u: int, f: Fac) -> None:
        old = fac[u]
        if f is old:
            return
        for v in ip_varset(old[1]) & self.pos.keys():
            var[v].discard(u)
            self.touch(v)
        fac[u] = f
        for v in ip_varset(f[1]) & self.pos.keys():
            var.setdefault(v, set()).add(u)
            self.touch(v)

    def rules(self, x: int, d: DMon) -> CMon | None:
        """Rules 0 to 3 of :func:`elim_choice` at ``x``, applied when one succeeds, its rule and
        delta (its index among the deltas by :meth:`delta_at`) left in ``last``."""
        js = sorted(self.dvar.get(x, ()))
        xps = sorted(self.pvar.get(x, ()))
        if not js and not xps and d[0] != 0:
            self.last = (0, 0)
            return rt_d(d, 2)
        mods = [self.dfac[u][0] for u in js] + [self.pfac[u][0] for u in xps]
        for u in js:
            f = self.dfac[u]
            if not all(dm_dvd(m, f[0]) for m in mods):
                continue
            lin = ip_lin(x, f[1])
            if lin is None:
                continue
            s = ip_const(lin[0])
            if s in (1, -1) and d[0] != 0 and dm_dvd(f[0], d):
                v = pin_val(s, lin[1])
                self.last = (1, u)
                self.drop(self.dfac, self.dvar, u)
                for w in js:
                    if w != u:
                        self.put(self.dfac, self.dvar, w, fac_sub(x, v, self.dfac[w]))
                for w in xps:
                    self.put(self.pfac, self.pvar, w, fac_sub(x, v, self.pfac[w]))
                return rt_d(dm_div(d, f[0]), 2)
        if not js and d[0] != 0:
            cd = char_data(x, d, tuple(self.pfac[u] for u in xps))
            if cd is not None:
                self.last = (2, 0)
                self.add(self.dfac, self.dvar, (d, cd[0]))
                for w in xps:
                    self.drop(self.pfac, self.pvar, w)
                self.add(self.pfac, self.pvar, (d, cd[1]))
                return rt_d(d, 2)
        if len(js) == 1 and not xps:
            f = self.dfac[js[0]]
            if f[0] == d and d[0] != 0:
                lin = ip_lin(x, f[1])
                alpha = None if lin is None else ip_const(lin[0])
                if lin is not None and alpha is not None and ip_divby(alpha, lin[1]):
                    self.last = (3, js[0])
                    self.drop(self.dfac, self.dvar, js[0])
                    return gcd_a(alpha, d)
        return None

    def delta_at(self) -> tuple[int, int]:
        """``last`` with its delta, dropped since, as its index among the deltas."""
        rule, u = self.last
        return rule, sum(w < u for w in self.dfac)

    def run(self, n: int, hints: list[tuple[int, int, int]] | None = None) -> int:
        """Up to ``n`` rounds of rules 0 to 3, each choice appended to ``hints``; the rounds left
        when one fails, else 0."""
        while n > 0:
            while self.heap:
                i = heapq.heappop(self.heap)
                self.queued.discard(i)
                if not self.alive[i]:
                    continue
                x, d = self.sums[i]
                c = self.rules(x, d)
                if c is not None:
                    self.coef = cm_mul(self.coef, c)
                    if hints is not None:
                        hints.append((sum(self.alive[:i]), *self.delta_at()))
                    self.alive[i] = False
                    break
            else:
                return n
            n -= 1
        return 0

    def term(self) -> STm:
        sums = tuple(s for s, a in zip(self.sums, self.alive, strict=True) if a)
        ds = tuple(self.dfac[u] for u in sorted(self.dfac))
        ps = tuple(self.pfac[u] for u in sorted(self.pfac))
        return (self.coef, sums, ds, ps)


# canonical forms


def _pick(p: IPoly, ok: Callable[[int], bool]) -> tuple[int, int, IPoly] | None:
    acc: tuple[int, int, IPoly] | None = None
    for x in ip_vars(p):
        lin = ip_lin(x, p)
        if lin is None:
            continue
        c = ip_const(lin[0])
        if c is None or not ok(c):
            continue
        if acc is None or acc[0] < x:
            acc = (x, c, lin[1])
    return acc


def pivot_of(p: IPoly) -> tuple[int, int, IPoly] | None:
    return _pick(p, lambda c: c in (1, -1))


@functools.lru_cache(maxsize=1 << 16)
def div_of(p: IPoly) -> tuple[int, int, IPoly] | None:
    return _pick(p, lambda c: c != 0)


def piv_sub(m: DMon, x: int, v: IPoly, g: Fac) -> Fac:
    return fac_sub(x, v, g) if dm_dvd(g[0], m) else g


def div_sub(m: DMon, x: int, c: int, b: IPoly, g: Fac) -> Fac:
    if not dm_dvd(g[0], m):
        return g
    lin = ip_lin(x, g[1])
    if lin is None:
        return g
    ag, bg = lin
    if ip_divby(c, ag):
        return (g[0], ip_sub(bg, ip_mul(ip_divc(c, ag), b)))
    return g


@_by_id
@functools.lru_cache(maxsize=1 << 16)
def _step(f: Fac) -> tuple[Any, ...] | None:
    """``stepOf f`` as data: ``(True, m, x, v)`` for a pivot, ``(False, m, x, c, b)`` for a
    division."""
    q = pivot_of(f[1])
    if q is not None:
        return (True, f[0], q[0], pin_val(q[1], q[2]))
    q2 = div_of(f[1])
    if q2 is not None:
        return (False, f[0], q2[0], q2[1], q2[2])
    return None


def _apply(st: tuple[Any, ...], g: Fac) -> Fac:
    """:func:`piv_sub` or :func:`div_sub` of a :func:`_step`; a pivot leaves a factor without
    its variable as it is."""
    if st[0]:
        if st[2] not in ip_varset(g[1]):
            return g
        return piv_sub(st[1], st[2], st[3], g)
    return div_sub(st[1], st[2], st[3], st[4], g)


def step_of(f: Fac) -> Callable[[Fac], Fac] | None:
    st = _step(f)
    return None if st is None else functools.partial(_apply, st)


def piv_pass(
    ds: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> tuple[tuple[Fac, ...], tuple[Fac, ...], int]:
    """``pivPass`` of every delta of ``ds`` in turn, with the mask of the steps that changed a
    factor; a pivot of ``ds`` visits only the factors indexed at its variable, one that the
    pass brings up every factor."""
    nd = len(ds)
    fs = [*ds, *ps]
    at: dict[int, list[int]] = {st[2]: [] for st in map(_step, ds) if st is not None and st[0]}
    keys = at.keys()
    for j, g in enumerate(fs):
        for v in ip_varset(g[1]) & keys:
            at[v].append(j)
    used = 0
    for i in range(nd):
        st = _step(fs[i])
        if st is None:
            continue
        hit = False
        for j in tuple(at[st[2]]) if st[0] and st[2] in at else range(len(fs)):
            old = fs[j]
            if j == i:
                continue
            g = _apply(st, old)
            if g is old or g == old:
                continue
            fs[j] = g
            hit = True
            for v in (ip_varset(g[1]) & keys) - ip_varset(old[1]):
                at[v].append(j)
        if hit:
            used |= 1 << i
    return tuple(fs[:nd]), tuple(fs[nd:]), used


def flv(fl: Sequence[int], i: int) -> int:
    return fl[i] if i < len(fl) else 0


def sym_mod(c: int, k: int) -> int:
    r = _emod(c, k)
    return r - k if 2 * r > k else r


def ip_mods(k: int, p: IPoly) -> IPoly:
    acc: IPoly = ()
    for m, c in reversed(p):
        acc = ip_ins(m, sym_mod(c, k), acc)
    return acc


def ip_sign_k(k: int, p: IPoly) -> IPoly:
    """``ipSignK``: ``p`` negated and reduced by :func:`ip_mods` when its first coefficient
    ``c`` with ``2c`` not divisible by ``k`` is negative."""
    for _, c in p:
        if _emod(2 * c, k):
            return ip_mods(k, ip_smul(-1, p)) if c < 0 else p
    return p


def del_poly(f: Fac) -> IPoly:
    k = f[0][0]
    return ip_sign_k(k, ip_mods(k, f[1])) if dm_const(f[0]) else ip_sign(f[1])


_ZERO = object()


def norm_del(fl: Sequence[int], f: Fac) -> Any:
    """``None`` when the delta vanishes, ``()`` when it is one, else the factor."""
    p = del_poly(f)
    c = ip_const(p)
    if c is not None:
        if c == 0:
            return ()
        if dm_const(f[0]):
            return () if _emod(c, f[0][0]) == 0 else None
        if abs(c) < dm_den(f[0], lambda i: flv(fl, i)):
            return None
    return f if p is f[1] else (f[0], p)


def norm_dels(fl: Sequence[int], lst: tuple[Fac, ...]) -> tuple[Fac, ...] | None:
    out = []
    for f in lst:
        r = norm_del(fl, f)
        if r is None:
            return None
        if r != ():
            out.append(r)
    return tuple(out)


def norm_ph(f: Fac) -> tuple[CMon, Fac | None]:
    if dm_const(f[0]) and f[0][0] != 0:
        p = ip_modc(f[0][0], f[1])
        c = ip_const(p)
        if c is not None:
            return ex_q(Fraction(c, f[0][0])), None
        return of_q(1), (f[0], p)
    if not f[1]:
        return of_q(1), None
    return of_q(1), f


def norm_phs(lst: tuple[Fac, ...]) -> tuple[CMon, tuple[Fac, ...]]:
    """``normPhs``, folded from the last factor."""
    k = of_q(1)
    kept: list[Fac] = []
    for f in reversed(lst):
        k1, g = norm_ph(f)
        k = cm_mul(k1, k)
        if g is not None:
            kept.append(g)
    kept.reverse()
    return k, tuple(kept)


def ph_ins(f: Fac, lst: tuple[Fac, ...]) -> tuple[Fac, ...]:
    out = list(lst)
    for i, g in enumerate(out):
        if g[0] == f[0]:
            out[i] = (g[0], ip_add(g[1], f[1]))
            return tuple(out)
    return tuple(out + [f])


def ph_merge(ps: tuple[Fac, ...]) -> tuple[Fac, ...]:
    acc: tuple[Fac, ...] = ()
    for f in ps:
        acc = ph_ins(f, acc)
    return acc


def _fkey(f: Fac) -> tuple[Any, ...]:
    return (f[0][0], f[0][1], f[1])


RBASE = 2000000


def ren_one(t: STm, x: int, y: int) -> STm | None:
    b = bvs(t)
    if b.count(x) == 1 and y not in b and y not in tm_vars(t):
        v = ip_v(y)
        return (
            t[0],
            tuple((y, p[1]) if p[0] == x else p for p in t[1]),
            tuple(fac_sub(x, v, f) for f in t[2]),
            tuple(fac_sub(x, v, f) for f in t[3]),
        )
    return None


@_by_id
@functools.lru_cache(maxsize=1 << 16)
def _normal(p: IPoly) -> bool:
    """Whether ``p`` has sorted monomials, strictly increasing, with nonzero coefficients."""
    return _strict(p) and all(c and all(map(operator.le, m, m[1:])) for m, c in p)


def _ren_poly(p: IPoly, sub: Mapping[int, int]) -> IPoly:
    """``p`` with each variable renamed by ``sub``, normalised."""
    acc: dict[tuple[int, ...], int] = {}
    for m, c in p:
        m2 = tuple(sorted(sub.get(v, v) for v in m))
        acc[m2] = acc.get(m2, 0) + c
    return tuple(sorted((m, c) for m, c in acc.items() if c))


def ren_list(t: STm, k: int, xs: Sequence[int]) -> STm:
    """:func:`ren_one` by ``RBASE + k``, ``RBASE + k + 1``, ... over ``xs`` in turn; the renames
    decided on the names alone and applied in one pass when every factor is normalised."""
    if not xs:
        return t
    if all(_normal(f[1]) for f in (*t[2], *t[3])):
        cnt = Counter(bvs(t))
        fv = set(tm_vars(t))
        inv: dict[int, list[int]] = {}
        sub: dict[int, int] = {}
        for x in xs:
            y = RBASE + k
            k += 1
            if cnt[x] != 1 or cnt[y] or y in fv:
                continue
            del cnt[x]
            cnt[y] = 1
            if x in fv:
                fv.discard(x)
                fv.add(y)
            origs = inv.pop(x, [x] if x not in sub else [])
            for o in origs:
                sub[o] = y
            inv[y] = origs
        if not sub:
            return t
        moved = set(sub)
        return (
            t[0],
            tuple((sub[v], d) if v in moved else (v, d) for v, d in t[1]),
            tuple((f[0], _ren_poly(f[1], sub)) if ip_varset(f[1]) & moved else f for f in t[2]),
            tuple((f[0], _ren_poly(f[1], sub)) if ip_varset(f[1]) & moved else f for f in t[3]),
        )
    for x in xs:
        r = ren_one(t, x, RBASE + k)
        t = t if r is None else r
        k += 1
    return t


def canon_tm(fl: Sequence[int], t: STm) -> STm | None:
    t = ren_list(t, 0, bvs(t))
    return _canon_rest(fl, t, *piv_pass(t[2], t[3])[:2])


def _canon_rest(
    fl: Sequence[int], t: STm, ds0: tuple[Fac, ...], ps0: tuple[Fac, ...]
) -> STm | None:
    """:func:`canon_tm` after its pivot pass, whose deltas and phases are ``ds0`` and ``ps0``."""
    ds = norm_dels(fl, ds0)
    if ds is None:
        return None
    k, ps = norm_phs(ph_merge(ps0))
    dsort = tuple(f for f, _ in itertools.groupby(sorted(ds, key=_fkey)))
    return (cm_mul(t[0], k), t[1], dsort, tuple(sorted(ps, key=_fkey)))


def norm_tm(fl: Sequence[int], r: int, t: STm) -> STm | None:
    """``r`` rounds of :func:`elim_all` then :func:`canon_tm`, stopping at a fixed point."""
    for _ in range(r):
        t2 = canon_tm(fl, elim_all(len(t[1]) + 1, t))
        if t2 is None:
            return None
        if t2 == t:
            return t
        t = t2
    return t


def shape(t: STm) -> STm:
    c = t[0]
    return ((Fraction(0), c[1], c[2], c[3], c[4], c[5]), t[1], t[2], t[3])


def with_q(t: STm, q: Fraction) -> STm:
    c = t[0]
    return ((q, c[1], c[2], c[3], c[4], c[5]), t[1], t[2], t[3])


def tm_add(t: STm, lst: tuple[STm, ...]) -> tuple[STm, ...]:
    out = list(lst)
    st = shape(t)
    for i, u in enumerate(out):
        if shape(u) == st:
            q = u[0][0] + t[0][0]
            if q == 0:
                return tuple(out[:i] + out[i + 1 :])
            out[i] = with_q(u, q)
            return tuple(out)
    return tuple(out + ([t] if t[0][0] != 0 else []))


def _norm_cached(fl: tuple[int, ...], t: STm) -> STm | None:
    return norm_tm(fl, ROUNDS, t)


def nf_ex(fl: Sequence[int], e: Sequence[STm]) -> tuple[STm, ...]:
    """``tm_add`` folded over the normalised terms."""
    key = tuple(fl)
    return _nf_sum(_norm_cached(key, t) for t in e)


def _nf_sum(norms: Iterable[STm | None]) -> tuple[STm, ...]:
    """``tm_add`` folded over normalised terms, by a shape-keyed dict in insertion order."""
    acc: dict[STm, STm] = {}
    for n in norms:
        if n is None:
            continue
        st = shape(n)
        u = acc.get(st)
        if u is None:
            if n[0][0] != 0:
                acc[st] = n
            continue
        q = u[0][0] + n[0][0]
        if q == 0:
            del acc[st]
        else:
            acc[st] = with_q(u, q)
    return tuple(acc.values())


# characters of sum-free residuals (SymFourier)

FZCert = tuple[
    tuple[int, ...],
    tuple[int, ...],
    tuple[tuple[tuple[int, ...], IPoly, int, int, Fraction], ...],
]


def _fz_mod(e: Sequence[STm]) -> int | None:
    """The modulus N of :func:`fz_cert`: the lcm of the constant moduli and the denominators of
    the constant phases; None when a term has a sum, a symbolic modulus or another constant."""
    n = 1
    for t in e:
        c = t[0]
        if t[1] or c[2] or c[3] or c[4] or c[5]:
            return None
        for f in (*t[2], *t[3]):
            if not dm_const(f[0]) or f[0][0] <= 0:
                return None
            n = math.lcm(n, f[0][0])
        n = math.lcm(n, Fraction(c[1]).denominator)
    return n


def exp_term(n: int, t: STm) -> list[tuple[Fraction, IPoly]] | None:
    """``expTerm``: a sum-free term as characters ``w omega_N^P``."""
    c = t[0]
    if t[1] or c[2] or c[3] or c[4] or c[5]:
        return None
    if not all(dm_const(f[0]) and f[0][0] > 0 and n % f[0][0] == 0 for f in (*t[2], *t[3])):
        return None
    rn = Fraction(c[1]) * n
    if rn.denominator != 1:
        return None
    out = [(Fraction(c[0]), ip_c(rn.numerator))]
    for f in reversed(t[2]):
        m = f[0][0]
        out = [(w / m, ip_add(p, ip_smul(k * (n // m), f[1]))) for w, p in out for k in range(m)]
    for f in reversed(t[3]):
        m = f[0][0]
        out = [(w, ip_add(p, ip_smul(n // m, f[1]))) for w, p in out]
    return out


def _cycle_cert(n: int, v: dict[int, Fraction]) -> tuple[tuple[int, int, Fraction], ...] | None:
    """Coefficients of the cycles ``Sum_{i<p} omega_N^(a + i N/p)`` (primes ``p | N``, ``a <
    N/p``) summing to the vector ``v``; None when there are none."""
    rels = [(p, a) for p in sp.primefactors(n) for a in range(n // p)]
    if not rels:
        return () if not any(v.values()) else None
    mat = sp.zeros(n, len(rels))
    for col, (p, a) in enumerate(rels):
        for i in range(p):
            mat[a + i * (n // p), col] = 1
    rhs = sp.Matrix([sp.Rational(v.get(j, Fraction(0))) for j in range(n)])
    try:
        sol, params = mat.gauss_jordan_solve(rhs)
    except ValueError:
        return None
    sol = sol.subs({s: 0 for s in params})
    out = []
    for (p, a), x in zip(rels, sol, strict=True):
        q = Fraction(int(sp.fraction(x)[0]), int(sp.fraction(x)[1]))
        if q:
            out.append((p, a, q))
    return tuple(out)


def _cdel(f: Fac) -> bool | None:
    """``cdel``: whether a delta with a constant argument over a positive constant modulus
    holds; None for any other delta."""
    c = ip_const(f[1])
    if c is None or not (dm_const(f[0]) and f[0][0] > 0):
        return None
    return c % f[0][0] == 0


def _prune(t: STm) -> STm | None:
    """``pruneTm``."""
    if any(_cdel(f) is False for f in t[2]):
        return None
    return (t[0], t[1], tuple(f for f in t[2] if _cdel(f) is not True), t[3])


def _explode(
    n: int, pv: Sequence[int], vv: tuple[int, ...], e: Sequence[STm]
) -> list[tuple[tuple[int, ...], STm]]:
    """``explode``: every pinned label split into its residues mod ``n``."""
    if not pv:
        return [(vv, t) for t in e]
    x, rest = pv[0], pv[1:]
    out: list[tuple[tuple[int, ...], STm]] = []
    for v in range(n):
        sub = []
        for t in e:
            s = (
                t[0],
                t[1],
                tuple(fac_sub(x, ip_c(v), f) for f in t[2]),
                tuple(fac_sub(x, ip_c(v), f) for f in t[3]),
            )
            p = _prune(s)
            if p is not None:
                sub.append(p)
        out += _explode(n, rest, (*vv, v), sub)
    return out


def _pinned(e: Sequence[STm]) -> list[int]:
    """The labels some delta pins alone: ``[s x + c]`` with ``s = +-1``."""
    out = set()
    for t in e:
        for _m, p in t[2]:
            xs = {m[0] for m, _c in p if m}
            if len(xs) == 1 and all(len(m) <= 1 and (not m or abs(c) == 1) for m, c in p):
                out |= xs
    return sorted(out)


def fz_cert(e: Sequence[STm]) -> tuple[int, FZCert] | None:
    """``fzOK``'s modulus and certificate for a sum-free expression: the labels pinned alone
    split into residues, the rest as characters grouped by residues and non-constant exponent
    mod N, each group vanishing by cycles; None otherwise."""
    if not e:
        return None
    n = _fz_mod(e)
    if n is None or n < 2:
        return None
    pv = _pinned(e)
    groups: dict[tuple[tuple[int, ...], IPoly], dict[int, Fraction]] = {}
    for vv, t in _explode(n, pv, (), e):
        chars = exp_term(n, t)
        if chars is None:
            return None
        for w, p in chars:
            if any(len(m) > 1 for m, _c in p):
                return None
            key = ip_modc(n, tuple(s for s in p if s[0]))
            idx = _emod(sum(c for m, c in p if not m), n)
            g = groups.setdefault((vv, key), {})
            g[idx] = g.get(idx, Fraction(0)) + w
    rows = []
    for (vv, key), v in groups.items():
        cyc = _cycle_cert(n, v)
        if cyc is None:
            return None
        rows += [(vv, key, p, a, q) for p, a, q in cyc]
    vs = tuple(sorted({m[0] for _vv, key in groups for m, _c in key}))
    return n, (tuple(pv), vs, tuple(rows))


def _lean_cert(cert: FZCert) -> str:
    """A certificate literal."""
    rows = ", ".join(
        f"({_lean_ints(list(vv))}, {_lean_ip(k)}, {_rn(p)}, {_rn(a)}, {_rq(q)})"
        for vv, k, p, a, q in cert[2]
    )
    return f"(({_lean_ints(list(cert[0]))}, {_lean_ints(list(cert[1]))}, [{rows}]) : FzCert)"


# residuals vanishing on the labels' ranges (SymRange)

RgCert = tuple[int, tuple[tuple[int, int], ...], tuple[tuple[int, FZCert], ...]]
RG_CASES = 729
"""The most cases :func:`rg_cert` splits the labels into."""
RG_WORK = 1 << 16
"""The most cases times residual terms :func:`rg_cert` normalises."""
RG_FUEL = 256
"""The most pins and eliminations :func:`rg_cert` runs on one term."""
_NO_CERT: FZCert = ((), (), ())


def elim_pin1(
    x: int, d: DMon, pre: tuple[Fac, ...], f: Fac, post: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    """``elimPin1``: ``x`` of constant range ``D`` held by ``[D | s x + c]`` at ``(-s c) mod D``."""
    if not (f[0] == d and dm_const(d) and d[0] > 0):
        return None
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    s, c = ip_const(lin[0]), ip_const(lin[1])
    if s not in (1, -1) or c is None:
        return None
    v = ip_c((-s * c) % d[0])
    return (
        of_q(1),
        tuple(fac_sub(x, v, g) for g in (*pre, *post)),
        tuple(fac_sub(x, v, g) for g in ps),
    )


def elim_var_r(x: int, d: DMon, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> Any:
    """``elimVarR``: a pin by range first, else :func:`elim_var`."""
    for pre, f, post in _splits(ds):
        e = elim_pin1(x, d, pre, f, post, ps)
        if e is not None:
            return e
    return elim_var(x, d, ds, ps)


def split_step_r(t: STm) -> STm | None:
    """``splitStepR``: :func:`split_step` without splits of a delta whose modulus is the
    variable's range."""
    for pre, f, post in _splits(t[2]):
        for y, d in t[1]:
            got = None if f[0] == d else split_del(t[1], y, d, f)
            if got is not None:
                return (t[0], t[1], (*pre, got[0], got[1], *post), t[3])
    return None


def elim_step_r(t: STm) -> STm | None:
    """``elimStepR``: the first elimination by :func:`elim_var_r`, else
    :func:`split_step_r`."""
    for pre, (x, d), post in _splits(t[1]):
        if x in [y for y, _ in (*pre, *post)]:
            continue
        e = elim_var_r(x, d, t[2], t[3])
        if e is not None:
            return (cm_mul(t[0], e[0]), pre + post, e[1], e[2])
    return split_step_r(t)


def _pin_count(t: STm) -> tuple[STm, int]:
    """The term after :func:`elim_step_r` to a fixed point within RG_FUEL, and the steps."""
    for k in range(RG_FUEL):
        t2 = elim_step_r(t)
        if t2 is None:
            return t, k
        t = t2
    return t, RG_FUEL


def sub_tm(x: int, v: int, t: STm) -> STm:
    """``subTm``."""
    w = ip_c(v)
    return (
        t[0],
        t[1],
        tuple(fac_sub(x, w, f) for f in t[2]),
        tuple(fac_sub(x, w, f) for f in t[3]),
    )


def rsplit(r: Sequence[tuple[int, int]], e: Sequence[STm]) -> list[list[STm]]:
    """``rsplit``: each label of ``r`` substituted by each value of its range."""
    if not r:
        return [list(e)]
    (x, d), rest = r[0], r[1:]
    return [c for v in range(d) for c in rsplit(rest, [sub_tm(x, v, t) for t in e])]


def lab_ranges(
    labs: Mapping[int, int], dt: Callable[[int], DMon], ix: Sequence[int], bnd: Sequence[int]
) -> dict[int, int]:
    """The boundary labels ``labOK`` accepts, each with its constant dimension."""
    out = {}
    for lab in bnd:
        i = labs.get(lab, 0)
        m = dt(i)
        if i in ix and dm_const(m):
            out[lab] = m[0]
    return out


def rg_cert(e: Sequence[STm], ranges: Mapping[int, int]) -> RgCert | None:
    """``rgOK``'s certificate for a residual: pins to sum-free terms, the labels some character
    reads with a period beyond their range (possibly none) split over ``ranges``, each case's
    normal form empty
    or certified by :func:`fz_cert` after :func:`_prune`; None otherwise."""
    if not e:
        return None
    pinned, fuel = [], 1
    for t in e:
        u, k = _pin_count(t)
        if u[1]:
            return None
        pinned.append(u)
        fuel = max(fuel, k)
    split: set[int] = set()
    for t in pinned:
        for m, p in (*t[2], *t[3]):
            if not (dm_const(m) and m[0] > 0):
                return None
            for mon, c in p:
                if len(mon) == 1 and mon[0] in ranges and (c * ranges[mon[0]]) % m[0]:
                    split.add(mon[0])
    r = tuple((x, ranges[x]) for x in sorted(split))
    cases = math.prod(d for _x, d in r)
    if cases > RG_CASES or cases * len(pinned) > RG_WORK:
        return None
    certs = []
    for case in rsplit(r, pinned):
        rest = [p for p in (_prune(t) for t in case) if p is not None]
        if not rest:
            certs.append((0, _NO_CERT))
            continue
        got = fz_cert(rest)
        if got is None:
            return None
        certs.append(got)
    return fuel, r, tuple(certs)


def _lean_rg(rc: RgCert) -> str:
    """A range certificate literal."""
    labs = ", ".join(f"({x}, {d})" for x, d in rc[1])
    cases = ", ".join(f"({n}, {_lean_cert(c)})" for n, c in rc[2])
    return f"(({rc[0]}, [{labs}], [{cases}]) : RgCert)"


# geometric sums and pins by the labels' ranges (SymRange)

RX_ROUNDS = 256
"""The most rounds :func:`rx_hints` runs on one residual term."""
RX_STEPS = 32
"""The most steps of one round of :func:`rx_hints` (one ``decide`` each in the export)."""


def geo_data(x: int, big_l: int, lst: Sequence[Fac]) -> tuple[IPoly, IPoly] | None:
    """``geoData``."""
    big_a: IPoly = ()
    big_b: IPoly = ()
    for f in reversed(lst):
        if not fac_has(x, f):
            continue
        if not (dm_const(f[0]) and f[0][0] > 0 and big_l % f[0][0] == 0):
            return None
        lin = ip_lin(x, f[1])
        if lin is None:
            return None
        k = big_l // f[0][0]
        big_a, big_b = ip_add(big_a, ip_smul(k, lin[0])), ip_add(big_b, ip_smul(k, lin[1]))
    return big_a, big_b


def _lin_x(x: int, p: IPoly) -> IPoly | None:
    """The first entry of ``ip_lin x p`` for ``p`` whose monomials strictly increase."""
    out = []
    for m, c in p:
        if x not in m:
            continue
        if m.count(x) > 1:
            return None
        if c:
            out.append((tuple(y for k, y in enumerate(m) if k != m.index(x)), c))
    return tuple(sorted(out))


@functools.lru_cache(maxsize=1 << 16)
def _geo_am(x: int, k: int, big_l: int, lst: tuple[Fac, ...]) -> IPoly | None:
    """The first entry of :func:`geo_data` modulo ``k``; None when there is none."""
    big_a: IPoly = ()
    for f in reversed(lst):
        if not fac_has(x, f):
            continue
        if not (dm_const(f[0]) and f[0][0] > 0 and big_l % f[0][0] == 0):
            return None
        if _strict(f[1]):
            a = _lin_x(x, f[1])
        else:
            lin = ip_lin(x, f[1])
            a = None if lin is None else lin[0]
        if a is None:
            return None
        big_a = ip_add(big_a, ip_smul(big_l // f[0][0], a))
    return ip_modc(k, big_a)


def _lin_all(p: IPoly) -> dict[int, IPoly | None]:
    """:func:`_lin_x` of ``p`` for every variable of ``p``, for ``p`` whose monomials strictly
    increase."""
    acc: dict[int, list[tuple[tuple[int, ...], int]] | None] = {}
    for m, c in p:
        for k, y in enumerate(m):
            if k and m[k - 1] == y:
                continue
            if y in acc and acc[y] is None:
                continue
            if m.count(y) > 1:
                acc[y] = None
                continue
            lst = acc.setdefault(y, [])
            if c and lst is not None:
                lst.append((m[:k] + m[k + 1 :], c))
    return {y: None if v is None else tuple(sorted(v)) for y, v in acc.items()}


def _geo_am_t(k: int, big_l: int, terms: Sequence[tuple[DMon, IPoly | None]]) -> IPoly | None:
    """:func:`_geo_am` from the :func:`_geo_terms` of its factors."""
    big_a: IPoly = ()
    for m, a in terms:
        if not (dm_const(m) and m[0] > 0 and big_l % m[0] == 0):
            return None
        if a is None:
            return None
        big_a = ip_add(big_a, ip_smul(big_l // m[0], a))
    return ip_modc(k, big_a)


def elim_geo1(
    x: int, d: DMon, pre: tuple[Fac, ...], f: Fac, post: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    """``elimGeo1``."""
    if not (dm_const(d) and d[0] > 0 and dm_const(f[0]) and f[0][0] > 0):
        return None
    if any(fac_has(x, g) for g in (*pre, f, *post)):
        return None
    k = f[0][0]
    big_l = k * d[0]
    got = geo_data(x, big_l, ps)
    if got is None:
        return None
    big_a, big_b = got
    am = ip_modc(k, big_a)
    if ip_modc(k, f[1]) != am and ip_modc(k, ip_smul(-1, f[1])) != am:
        return None
    lm = (big_l, ())
    return (
        rt_d(d, 2),
        (*pre, (lm, big_a), *post),
        tuple(g for g in ps if not fac_has(x, g)) + ((lm, big_b),),
    )


def _lookup(rg: Sequence[tuple[int, DMon]], u: int) -> DMon | None:
    for v, m in rg:
        if v == u:
            return m
    return None


def ivl(rg: Sequence[tuple[int, DMon]], p: IPoly) -> tuple[int, int] | None:
    """``ivl``."""
    lo = hi = 0
    for m, c in p:
        if not m:
            lo, hi = lo + c, hi + c
        elif len(m) == 1:
            dm = _lookup(rg, m[0])
            if dm is None or not (dm_const(dm) and dm[0] > 0):
                return None
            w = c * (dm[0] - 1)
            lo, hi = lo + min(0, w), hi + max(0, w)
        else:
            return None
    return lo, hi


def elim_xpin1(
    rg: Sequence[tuple[int, DMon]],
    x: int,
    d: DMon,
    pre: tuple[Fac, ...],
    f: Fac,
    post: tuple[Fac, ...],
    ps: tuple[Fac, ...],
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    """``elimXpin1``."""
    if not (f[0] == d and dm_const(d) and d[0] > 0):
        return None
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    s = ip_const(lin[0])
    if s not in (1, -1):
        return None
    v = pin_val(s, lin[1])
    iv = ivl(rg, v)
    if iv is None:
        return None
    lo, hi = iv
    k = _ediv(lo, d[0]) * d[0]
    if not hi < k + d[0]:
        return None
    val = ip_add(v, ip_c(-k))
    return (
        of_q(1),
        tuple(fac_sub(x, val, g) for g in (*pre, *post)),
        tuple(fac_sub(x, val, g) for g in ps),
    )


def rg_of(
    r: Sequence[tuple[int, int]], sums: Sequence[tuple[int, DMon]]
) -> tuple[tuple[int, DMon], ...]:
    """``rgOf``."""
    names = {v for v, _ in sums}
    return tuple(sums) + tuple((lab, (d, ())) for lab, d in r if lab not in names)


class _XIdx:
    """The deltas and roots of unity of the last term :func:`x_choice` saw, by variable, with
    the outcome of the rule-5 test of each variable and the rule-20 test of each delta; updated
    by the factors and sums added and removed since."""

    def __init__(self, r: tuple[tuple[int, int], ...]) -> None:
        self.r = r
        self.dfac: dict[int, Fac] = {}
        self.pfac: dict[int, Fac] = {}
        self.sent: dict[int, tuple[int, DMon]] = {}
        self.porder: list[int] = []
        self.dorder: list[int] = []
        self.elim: dict[int, bool] = {}
        self.plin: dict[int, dict[int, IPoly | None] | None] = {}
        self.dvar: dict[int, set[int]] = {}
        self.pvar: dict[int, set[int]] = {}
        self.at: dict[tuple[int, IPoly], set[int]] = {}
        self.dkeys: dict[int, tuple[tuple[int, IPoly], ...]] = {}
        self.kcount: Counter[int] = Counter()
        self.watch: dict[tuple[int, IPoly], set[int]] = {}
        self.geo: dict[int, str] = {}
        self.pin: dict[int, bool] = {}
        self.pin_todo: set[int] = set()
        self.pin_true: set[int] = set()

    def lin_a(self, g: int, x: int) -> IPoly | None:
        """The first entry of ``ip_lin x`` of the root of unity ``g``'s polynomial; None when
        there is none."""
        p = self.pfac[g][1]
        if g not in self.plin:
            self.plin[g] = _lin_all(p) if _strict(p) else None
        got = self.plin[g]
        if got is not None:
            return got[x]
        lin = ip_lin(x, p)
        return None if lin is None else lin[0]

    def update(self, t: STm) -> bool:
        """Moves the indices to ``t``; False when ``t`` holds one object twice."""
        ds, ps, sums = t[2], t[3], t[1]
        dnew = {id(f): f for f in ds}
        pnew = {id(f): f for f in ps}
        snew = {id(s): s for s in sums}
        if len(dnew) != len(ds) or len(pnew) != len(ps) or len(snew) != len(sums):
            return False
        sdirty: set[int] = set()
        ddirty: set[int] = set()
        pdirty: set[int] = set()
        wdirty: set[int] = set()
        k_new = False
        for i in self.dfac.keys() - dnew.keys():
            f = self.dfac.pop(i)
            vs = ip_varset(f[1])
            ddirty |= vs
            for v in vs:
                self.dvar[v].discard(i)
            for key in self.dkeys.pop(i):
                self.at[key].discard(i)
            if dm_const(f[0]) and f[0][0] > 0:
                self.kcount[f[0][0]] -= 1
            self.pin.pop(i, None)
            self.pin_todo.discard(i)
            self.pin_true.discard(i)
        for i in dnew.keys() - self.dfac.keys():
            f = dnew[i]
            self.dfac[i] = f
            vs = ip_varset(f[1])
            ddirty |= vs
            for v in vs:
                self.dvar.setdefault(v, set()).add(i)
            keys: tuple[tuple[int, IPoly], ...] = ()
            if dm_const(f[0]) and f[0][0] > 0:
                k = f[0][0]
                keys = tuple((k, q) for q in set(_modc_pm(k, f[1])))
                k_new |= self.kcount[k] == 0
                self.kcount[k] += 1
            self.dkeys[i] = keys
            for key in keys:
                self.at.setdefault(key, set()).add(i)
                wdirty |= self.watch.pop(key, set())
            self.pin_todo.add(i)
        for i in self.pfac.keys() - pnew.keys():
            vs = ip_varset(self.pfac.pop(i)[1])
            self.plin.pop(i, None)
            pdirty |= vs
            for v in vs:
                self.pvar[v].discard(i)
        for i in pnew.keys() - self.pfac.keys():
            f = pnew[i]
            self.pfac[i] = f
            vs = ip_varset(f[1])
            pdirty |= vs
            for v in vs:
                self.pvar.setdefault(v, set()).add(i)
        p_moved = _moved(self.porder, pnew)
        d_moved = _moved(self.dorder, dnew)
        self.porder = list(pnew)
        self.dorder = list(dnew)
        for i in self.sent.keys() - snew.keys():
            sdirty.add(self.sent.pop(i)[0])
        for i in snew.keys() - self.sent.keys():
            self.sent[i] = snew[i]
            sdirty.add(snew[i][0])
        if p_moved or d_moved:
            self.elim.clear()
        else:
            for v in ddirty | pdirty | sdirty:
                self.elim.pop(v, None)
        if k_new or p_moved:
            self.geo.clear()
            self.watch.clear()
        else:
            for v in pdirty | sdirty | wdirty:
                self.geo.pop(v, None)
            for v in ddirty:
                if self.geo.get(v) == "dd" and not self.dvar.get(v):
                    del self.geo[v]
        for v in sdirty:
            for i in self.dvar.get(v, ()):
                if i in self.pin:
                    del self.pin[i]
                    self.pin_true.discard(i)
                    self.pin_todo.add(i)
        return True


def _moved(old: Sequence[int], new: Mapping[int, Any]) -> bool:
    """Whether the entries of ``old`` that ``new`` keeps change their order."""
    olds = set(old)
    return [i for i in new if i in olds] != [i for i in old if i in new]


def _sub_at(x: int, v: IPoly, lst: tuple[Fac, ...], at: Sequence[int]) -> list[Fac]:
    """``lst`` with ``x`` replaced by ``v`` in the factors at the positions ``at``."""
    out = list(lst)
    for k in at:
        out[k] = fac_sub(x, v, out[k])
    return out


_XI: list[_XIdx] = []
"""The index :func:`x_choice` keeps, at most one."""


def _xidx(r: Sequence[tuple[int, int]], t: STm) -> _XIdx | None:
    """The index moved to ``t`` for the labels' ranges ``r``; None when it cannot hold ``t``."""
    rt = tuple(r)
    if not _XI or _XI[0].r != rt:
        _XI[:] = [_XIdx(rt)]
    held = _XI.pop()
    if held.update(t):
        _XI.append(held)
        return held
    return None


def x_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepX`` and its hint: a geometric sum, else a pin by ranges, else
    :func:`elim_choice`. A geometric sum (rule 5) is tried only for variables no delta reads; a
    pin (rule 20, the ranges ``rgLoc``) only by deltas reading the variable."""
    ix = _xidx(r, t)
    if ix is None:
        return _x_choice_full(r, t)
    ds, ps = t[2], t[3]
    dpos = {id(f): j for j, f in enumerate(ds)}
    names = [v for v, _ in t[1]]
    spos: dict[int, int] = {}
    for i, v in enumerate(names):
        spos.setdefault(v, i)
    ppos = {i: k for k, i in enumerate(ix.porder)}
    if len(spos) == len(names):
        ks = sorted(k for k, c in ix.kcount.items() if c)
        cand = [v for v, s in ix.pvar.items() if s and v in spos and v not in ix.geo]
        for x in sorted(cand, key=spos.__getitem__):
            i = spos[x]
            d = t[1][i][1]
            if ix.dvar.get(x):
                ix.geo[x] = "dd"
                continue
            if not (dm_const(d) and d[0] > 0):
                ix.geo[x] = "fail"
                continue
            terms = tuple(
                (ix.pfac[g][0], ix.lin_a(g, x))
                for g in sorted(ix.pvar[x], key=ppos.__getitem__, reverse=True)
            )
            js: set[int] = set()
            for k in ks:
                am = _geo_am_t(k, k * d[0], terms)
                if am is not None:
                    key = (k, am)
                    ix.watch.setdefault(key, set()).add(x)
                    js.update(dpos[g] for g in ix.at.get(key, ()))
            for j in sorted(js):
                e = elim_geo1(x, d, ds[:j], ds[j], ds[j + 1 :], ps)
                if e is not None:
                    rest = t[1][:i] + t[1][i + 1 :]
                    return (cm_mul(t[0], e[0]), rest, e[1], e[2]), (i, 5, j)
            ix.geo[x] = "fail"
    counts = Counter(names)
    first: dict[int, DMon] = {}
    for v, m in t[1]:
        first.setdefault(v, m)
    labs: dict[int, DMon] = {}
    for lab, dv in r:
        if lab not in first:
            labs.setdefault(lab, (dv, ()))
    rng = {v: m for v, m in first.items() if counts[v] == 1}
    pos = {x: i for i, (x, _) in enumerate(t[1]) if counts[x] == 1}

    def pin_at(j: int) -> tuple[STm, tuple[int, int, int]] | None:
        f = ds[j]
        if not (dm_const(f[0]) and f[0][0] > 0):
            return None
        vs = ip_varset(f[1])
        for i in sorted(pos[x] for x in vs if x in pos):
            x, d = t[1][i]
            if d != f[0]:
                continue
            rgs = tuple(rng.get(y, labs.get(y)) for y in sorted(vs) if y != x)
            val = _xpin_val(x, d, f[1], rgs)
            if val is None:
                continue
            dl = _sub_at(x, val, ds, [dpos[g] for g in ix.dvar[x] if dpos[g] != j])
            del dl[j]
            pl = _sub_at(x, val, ps, [ppos[g] for g in ix.pvar.get(x, ())])
            rest = t[1][:i] + t[1][i + 1 :]
            return (cm_mul(t[0], of_q(1)), rest, tuple(dl), tuple(pl)), (i, 20, j)
        return None

    for g in ix.pin_todo:
        ok = _pin_ok(ds[dpos[g]], pos, t[1], rng, labs)
        ix.pin[g] = ok
        if ok:
            ix.pin_true.add(g)
    ix.pin_todo.clear()
    if ix.pin_true:
        got = pin_at(min(dpos[g] for g in ix.pin_true))
        if got is not None:
            return got
    return _elim_choice_ix(t, ix, dpos, ppos)


def _pin_ok(
    f: Fac,
    pos: Mapping[int, int],
    sums: Sequence[tuple[int, DMon]],
    rng: Mapping[int, DMon],
    labs: Mapping[int, DMon],
) -> bool:
    """Whether :func:`x_choice` pins a variable by the delta ``f`` (rule 20)."""
    if not (dm_const(f[0]) and f[0][0] > 0):
        return False
    vs = ip_varset(f[1])
    for x in vs:
        if x not in pos or sums[pos[x]][1] != f[0]:
            continue
        rgs = tuple(rng.get(y, labs.get(y)) for y in sorted(vs) if y != x)
        if _xpin_val(x, f[0], f[1], rgs) is not None:
            return True
    return False


def _x_choice_full(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """:func:`x_choice` without the index."""
    dd, pp = _occ(t)
    names = [v for v, _ in t[1]]
    ds, ps = t[2], t[3]
    if len(set(names)) == len(names):
        xs = [
            (i, x, d)
            for i, (x, d) in enumerate(t[1])
            if x in pp and x not in dd and dm_const(d) and d[0] > 0
        ]
        if xs:
            at: dict[tuple[int, IPoly], list[int]] = {}
            for j, f in enumerate(ds):
                if dm_const(f[0]) and f[0][0] > 0:
                    k = f[0][0]
                    for q in set(_modc_pm(k, f[1])):
                        at.setdefault((k, q), []).append(j)
            ks = sorted({k for k, _ in at})
            px: dict[int, list[Fac]] = {}
            for g in ps:
                for v in ip_varset(g[1]):
                    px.setdefault(v, []).append(g)
            for i, x, d in xs:
                js: set[int] = set()
                sub = tuple(px[x])
                for k in ks:
                    am = _geo_am(x, k, k * d[0], sub)
                    if am is not None:
                        js.update(at.get((k, am), ()))
                for j in sorted(js):
                    e = elim_geo1(x, d, ds[:j], ds[j], ds[j + 1 :], ps)
                    if e is not None:
                        rest = t[1][:i] + t[1][i + 1 :]
                        return (cm_mul(t[0], e[0]), rest, e[1], e[2]), (i, 5, j)
    counts = Counter(names)
    first: dict[int, DMon] = {}
    for v, m in t[1]:
        first.setdefault(v, m)
    labs: dict[int, DMon] = {}
    for lab, dv in r:
        if lab not in first:
            labs.setdefault(lab, (dv, ()))
    rng = {v: m for v, m in first.items() if counts[v] == 1}
    pos = {x: i for i, (x, _) in enumerate(t[1]) if counts[x] == 1}
    for j, f in enumerate(ds):
        if not (dm_const(f[0]) and f[0][0] > 0):
            continue
        vs = ip_varset(f[1])
        for i in sorted(pos[x] for x in vs if x in pos):
            x, d = t[1][i]
            if d != f[0]:
                continue
            rgs = tuple(rng.get(y, labs.get(y)) for y in sorted(vs) if y != x)
            if _xpin_val(x, d, f[1], rgs) is None:
                continue
            e = _xpin_fast(rng, labs, x, d, ds[:j], f, ds[j + 1 :], ps)
            if e is not None:
                rest = t[1][:i] + t[1][i + 1 :]
                return (cm_mul(t[0], e[0]), rest, e[1], e[2]), (i, 20, j)
    return elim_choice(t, (dd, pp))


def _xpin_fast(
    rng: Mapping[int, DMon],
    labs: Mapping[int, DMon],
    x: int,
    d: DMon,
    pre: tuple[Fac, ...],
    f: Fac,
    post: tuple[Fac, ...],
    ps: tuple[Fac, ...],
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    """:func:`elim_xpin1` with ``rg_of`` read through dictionaries (the sums without
    duplicates, ``x`` absent from the pin's value)."""
    vs = ip_varset(f[1])
    val = _xpin_val(x, d, f[1], tuple(rng.get(y, labs.get(y)) for y in sorted(vs) if y != x))
    if val is None:
        return None
    return (
        of_q(1),
        tuple(fac_sub(x, val, g) for g in (*pre, *post)),
        tuple(fac_sub(x, val, g) for g in ps),
    )


@functools.lru_cache(maxsize=1 << 16)
def _xpin_val(x: int, d: DMon, p: IPoly, rgs: tuple[DMon | None, ...]) -> IPoly | None:
    """The value :func:`_xpin_fast` pins ``x`` to in the delta ``p`` of range ``d``, given the
    ranges ``rgs`` of ``p``'s other variables in increasing order; None when it pins nothing."""
    lin = ip_lin(x, p)
    if lin is None:
        return None
    s = ip_const(lin[0])
    if s not in (1, -1):
        return None
    v = pin_val(s, lin[1])
    others = sorted(y for y in ip_varset(p) if y != x)
    rg = dict(zip(others, rgs, strict=True))
    lo = hi = 0
    for m, c in v:
        if not m:
            lo, hi = lo + c, hi + c
            continue
        if len(m) != 1 or m[0] == x:
            return None
        dm = rg.get(m[0])
        if dm is None or not (dm_const(dm) and dm[0] > 0):
            return None
        w = c * (dm[0] - 1)
        lo, hi = lo + min(0, w), hi + max(0, w)
    k = _ediv(lo, d[0]) * d[0]
    if not hi < k + d[0]:
        return None
    return ip_add(v, ip_c(-k))


PIN_STEPS = 64
"""The most pins by ranges (rule 20) of one ``elimPins`` chunk in the export."""
PIN_LEAST = 4
"""The least consecutive pins that make an ``elimPins`` chunk."""
PIN_WORK = 1 << 20
"""The most of one ``elimPins`` chunk of more than one pin: the sum over its pins of the square
of the longest polynomial after the pin."""
CHUNK_WORK = 8192
"""The most steps times factors of one ``elimAllFS`` chunk that has more than one step."""


def chunk_ends(
    es: Sequence[tuple[int, int, int]], size: Callable[[int], int], longest: Callable[[int], int]
) -> list[int]:
    """The ends of a folded round's chunks: runs of PIN_LEAST or more pins by PIN_STEPS and
    PIN_WORK, the steps between them by RX_STEPS and by CHUNK_WORK, ``size`` the factors and
    ``longest`` the monomials of the longest polynomial before a step."""
    ends: list[int] = []
    a = 0
    while a < len(es):
        b = a
        while b < len(es) and es[b][1] == 20:
            b += 1
        if b - a >= PIN_LEAST:
            work = 0
            for i in range(a, b):
                more = longest(i + 1) ** 2
                if i > a and (i - a == PIN_STEPS or work + more > PIN_WORK):
                    ends.append(i)
                    a, work = i, 0
                work += more
            ends.append(b)
        else:
            top = min(len(es), a + max(1, min(RX_STEPS, CHUNK_WORK // max(size(a), 1))))
            b = a + 1
            while b < top and not (
                b + PIN_LEAST <= len(es) and all(h[1] == 20 for h in es[b : b + PIN_LEAST])
            ):
                b += 1
            ends.append(b)
        a = ends[-1]
    return ends or [0]


def rx_hints(
    fl: Sequence[int],
    r: Sequence[tuple[int, int]],
    t: STm,
    choice: Callable[[Sequence[tuple[int, int]], STm], Any] | None = None,
    steps: int = 0,
    mids: list[list[tuple[int, STm]]] | None = None,
    pins: bool = False,
) -> tuple[STm | None, list[tuple[int, list[tuple[int, int, int]]]], list[STm]]:
    """``normTmX``'s rounds for ``t`` (``normTmC``'s with ``choice`` :func:`c_choice`): each
    the pivot hint and at most ``steps`` (RX_STEPS when 0) steps; the result (None when it
    vanishes) and the term before each round. With ``mids``, each round's chunks appended to
    it, a chunk its end and the term there: every RX_STEPS steps, with ``pins`` by
    :func:`chunk_ends`."""
    choice = choice or x_choice
    steps = steps or RX_STEPS
    hints: list[tuple[int, list[tuple[int, int, int]]]] = []
    terms = [t]
    for _ in range(RX_ROUNDS):
        t1, es = t, []
        seen = [t]
        for _ in range(steps):
            got = choice(r, t1)
            if got is None:
                break
            t1, h = got
            es.append(h)
            seen.append(t1)
        t2 = canon_tm(fl, t1)
        if mids is not None and t2 != t:
            sizes = [sum(map(len, u[1:])) for u in seen]
            tops = [max((len(f[1]) for f in (*u[2], *u[3])), default=0) for u in seen]
            ends = (
                chunk_ends(es, sizes.__getitem__, tops.__getitem__)
                if pins
                else [*range(RX_STEPS, len(es), RX_STEPS), len(es)]
            )
            mids.append([(b, seen[b]) for b in ends])
        if t2 == t:
            break
        hints.append((canon_hint(t1), es))
        if t2 is None:
            return None, hints, terms
        t = t2
        terms.append(t)
    return t, hints, terms


RxCert = tuple[
    tuple[tuple[int, int], ...],
    list[list[tuple[int, list[tuple[int, int, int]]]]],
    list[tuple[list[STm], STm | None]],
]


RX_MEMO = 4
"""The most results of :func:`rx_cert` kept for repeated inputs."""
_RX_MEMO: dict[Any, RxCert | None] = {}


def _rx_copy(rc: Any) -> Any:
    """A copy of a result of :func:`rx_cert` with fresh lists."""
    if rc is None:
        return None
    out: tuple[Any, ...] = (
        rc[0],
        [[(c, list(es)) for c, es in h] for h in rc[1]],
        [(list(terms), got) for terms, got in rc[2]],
    )
    if len(rc) > 3 and isinstance(rc[3], tuple):
        out += ((rc[3][0], [[list(c) for c in mids] for mids in rc[3][1]]),)
    elif len(rc) > 3:
        out += ([[list(c) for c in mids] for mids in rc[3]],)
    return out


def rx_cert(fl: Sequence[int], e: Sequence[STm], ranges: Mapping[int, int]) -> RxCert | None:
    """``rxNf``'s labels and rounds for a residual whose terms, normalised with the labels'
    ranges, cancel, with each term's path (the term before each round, the result); None
    otherwise."""
    if not e or not ranges:
        return None
    r = tuple(sorted(ranges.items()))
    key = (tuple(fl), tuple(e), r)
    if key not in _RX_MEMO:
        if len(_RX_MEMO) >= RX_MEMO:
            del _RX_MEMO[next(iter(_RX_MEMO))]
        _RX_MEMO[key] = _rx_cert(fl, e, r) or rx_cert_l(fl, e, ranges)
    return _rx_copy(_RX_MEMO[key])  # type: ignore[no-any-return]


def _rx_cert(fl: Sequence[int], e: Sequence[STm], r: tuple[tuple[int, int], ...]) -> RxCert | None:
    """:func:`rx_cert` for the labels' ranges ``r``."""
    acc: tuple[STm, ...] = ()
    hs = []
    paths: list[tuple[list[STm], STm | None]] = []
    for t in e:
        got, h, terms = rx_hints(fl, r, t)
        hs.append(h)
        paths.append((terms, got))
        if got is not None:
            acc = tm_add(got, acc)
    if not acc:
        return (r, hs, paths)
    return rx_cert_c(fl, e, r)


def rx_cert_c(fl: Sequence[int], e: Sequence[STm], r: tuple[tuple[int, int], ...]) -> RxCert | None:
    """``rxNfC``'s labels, rounds and paths as :func:`rx_cert`'s, and as a fourth entry each
    round's terms after every RX_STEPS steps (rounds of at most C_STEPS steps), for a residual
    whose terms, normalised with the carry steps of :func:`c_choice`, cancel; None otherwise."""
    acc: tuple[STm, ...] = ()
    hs = []
    paths: list[tuple[list[STm], STm | None]] = []
    cuts: list[list[list[tuple[int, STm]]]] = []
    for t in e:
        mids: list[list[tuple[int, STm]]] = []
        got, h, terms = rx_hints(fl, r, t, c_choice, C_STEPS, mids)
        hs.append(h)
        paths.append((terms, got))
        cuts.append(mids)
        if got is not None:
            acc = tm_add(got, acc)
    return (r, hs, paths, cuts) if not acc else None  # type: ignore[return-value]


C_STEPS = 4096
"""The most steps of one round of :func:`rx_cert_c` (RX_STEPS steps per ``decide`` in the
export)."""


def carry17(i: int, pre: tuple[Fac, ...], f: Fac, post: tuple[Fac, ...]) -> Fac | None:
    """``carry17``: ``f = [M ∣ p]`` as ``[M ∣ (p - c s q) mod M]`` beside the delta
    ``[m ∣ q]`` at ``i`` of ``pre + post``, ``q = s x + b`` at its pivot ``x``, ``c`` the
    coefficient of ``x`` in ``p``, ``M ∣ c s m``."""
    rest = pre + post
    if i >= len(rest):
        return None
    g = rest[i]
    if not (dm_const(g[0]) and dm_const(f[0]) and f[0][0] > 0):
        return None
    pv = pivot_of(g[1])
    if pv is None:
        return None
    lin = ip_lin(pv[0], f[1])
    if lin is None:
        return None
    c = ip_const(lin[0])
    if c is None or (c * pv[1] * g[0][0]) % f[0][0]:
        return None
    return (f[0], ip_modc(f[0][0], ip_add(f[1], ip_smul(-(c * pv[1]), g[1]))))


def _c17(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 17 at the first delta whose pivot is a sum read by another delta with a coefficient
    that the moduli allow to clear."""
    ds = t[2]
    names = {v for v, _ in t[1]}
    for j, f in enumerate(ds):
        if not (dm_const(f[0]) and f[0][0] > 1):
            continue
        rest = _without(ds, j)
        for i, g in enumerate(rest):
            pv = pivot_of(g[1])
            if pv is None or pv[0] not in names or not fac_has(pv[0], f):
                continue
            got = carry17(i, ds[:j], f, ds[j + 1 :])
            if got is not None and not fac_has(pv[0], got):
                return (t[0], t[1], (*ds[:j], got, *ds[j + 1 :]), t[3]), (i, 17, j)
    return None


def ph_split(t: STm, i: int, j: int) -> STm | None:
    """``phSplit``: the root of unity ``[M ∣ p]`` at ``i`` as ``[M ∣ p₀]`` in place and
    ``[d ∣ p₁ / k]`` appended, ``x`` the sum at ``j`` of constant range ``d``, ``M = k d``, ``p₁``
    the monomials reading ``x``."""
    if i >= len(t[3]) or j >= len(t[1]):
        return None
    g, (x, d) = t[3][i], t[1][j]
    if not (dm_const(d) and d[0] > 0 and dm_const(g[0]) and g[0][0] > 0 and g[0][0] % d[0] == 0):
        return None
    k = g[0][0] // d[0]
    with_x = tuple(m for m in g[1] if x in m[0])
    if any(c % k for _, c in with_x):
        return None
    without = tuple(m for m in g[1] if x not in m[0])
    phs = (*t[3][:i], (g[0], without), *t[3][i + 1 :], (d, tuple((m, c // k) for m, c in with_x)))
    return (t[0], t[1], t[2], phs)


def _c18(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 18 at the first root of unity of a modulus above ``d`` reading a sum ``x`` of range
    ``d`` that no delta reads and that every root reading it allows to split."""
    names = [v for v, _ in t[1]]
    if len(set(names)) != len(names):
        return None
    dd, pp = _occ(t)
    for j, (x, d) in enumerate(t[1]):
        if x in dd or x not in pp or not (dm_const(d) and d[0] > 1):
            continue
        cand = None
        for i, g in enumerate(t[3]):
            if not fac_has(x, g) or g[0] == d:
                continue
            if ph_split(t, i, j) is None:
                cand = None
                break
            if cand is None:
                cand = i
        if cand is not None:
            u = ph_split(t, cand, j)
            if u is not None:
                return u, (cand, 18, j)
    return None


def ph_lift(t: STm, i: int, j: int) -> STm | None:
    """``phLift``: the root of unity ``[m ∣ p]`` at ``i`` as ``[M ∣ (M / m) p]``, ``M`` the
    constant modulus of the root at ``j``, ``m ∣ M``."""
    if i >= len(t[3]) or j >= len(t[3]):
        return None
    g, h = t[3][i], t[3][j]
    if not (dm_const(g[0]) and g[0][0] > 0 and dm_const(h[0]) and h[0][0] > 0):
        return None
    if h[0][0] % g[0][0]:
        return None
    phs = (*t[3][:i], (h[0], ip_smul(h[0][0] // g[0][0], g[1])), *t[3][i + 1 :])
    return (t[0], t[1], t[2], phs)


def _c19(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 19 at the first root of unity whose constant modulus properly divides another's."""
    ps = t[3]
    for i, g in enumerate(ps):
        if not (dm_const(g[0]) and g[0][0] > 0):
            continue
        for j, h in enumerate(ps):
            if dm_const(h[0]) and h[0][0] > g[0][0] and h[0][0] % g[0][0] == 0:
                u = ph_lift(t, i, j)
                if u is not None:
                    return u, (i, 19, j)
    return None


def rc_sq(t: STm, i: int, s: int) -> STm | None:
    """``rcSq``: the square root ``i`` of the coefficient, ``c = s² m``, as ``s`` times the
    square root of ``m``."""
    c = t[0]
    if i >= len(c[3]) or s < 1 or c[3][i] % (s * s):
        return None
    f, rc = rc_ins(c[3][i] // (s * s), (*c[3][:i], *c[3][i + 1 :]))
    return ((c[0] * (s * f), c[1], c[2], rc, c[4], c[5]), t[1], t[2], t[3])


def _c21(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 21 at the first square root of the coefficient with a square factor."""
    for i, c in enumerate(t[0][3]):
        s = math.prod(int(p) ** (k // 2) for p, k in sp.factorint(c).items())
        if s > 1:
            u = rc_sq(t, i, s)
            if u is not None:
                return u, (i, 21, s)
    return None


def _c19x(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 19 at the first sum of constant range ``d`` that no delta reads and whose roots of
    unity have moduli dividing ``d``, one of them ``d``: the first root below ``d`` lifted."""
    dd, pp = _occ(t)
    for x, d in t[1]:
        if x in dd or x not in pp or not (dm_const(d) and d[0] > 0):
            continue
        at = [i for i, g in enumerate(t[3]) if fac_has(x, g)]
        if not all(dm_const(t[3][i][0]) and t[3][i][0][0] > 0 for i in at):
            continue
        tops = [i for i in at if t[3][i][0] == d]
        low = [i for i in at if t[3][i][0] != d]
        if not tops or not low or any(d[0] % t[3][i][0][0] for i in low):
            continue
        u = ph_lift(t, low[0], tops[0])
        if u is not None:
            return u, (low[0], 19, tops[0])
    return None


def m_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepF`` and its hint: :func:`c_choice`, else rule 19 at the roots of one
    sum (:func:`_c19x`), else rule 21."""
    for fn in (c_choice, _c19x, _c21):
        got: tuple[STm, tuple[int, int, int]] | None = fn(r, t)
        if got is not None:
            return got
    return None


def l_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepF`` and its hint: :func:`c_choice`, else rule 19, else rule 21."""
    for fn in (c_choice, _c19, _c21):
        got: tuple[STm, tuple[int, int, int]] | None = fn(r, t)
        if got is not None:
            return got
    return None


def f_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepF`` and its hint: :func:`x_choice`, else rule 17, else rule 18."""
    for fn in (x_choice, _c17, _c18):
        got: tuple[STm, tuple[int, int, int]] | None = fn(r, t)
        if got is not None:
            return got
    return None


def _c_split0(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """:func:`_c_split` on a term without sums."""
    return None if t[1] else _c_split(r, t)


def _c19top(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 19 on a term without sums whose roots of unity below the largest modulus have
    distinct constant moduli: the first that divides the largest lifted to it."""
    ps = t[3]
    if t[1] or len(ps) < 2 or not all(dm_const(g[0]) and g[0][0] > 0 for g in ps):
        return None
    j = max(range(len(ps)), key=lambda i: ps[i][0][0])
    low = [i for i, g in enumerate(ps) if g[0] != ps[j][0]]
    if len({ps[i][0] for i in low}) != len(low):
        return None
    for i in low:
        if ps[j][0][0] % ps[i][0][0] == 0:
            u = ph_lift(t, i, j)
            if u is not None:
                return u, (i, 19, j)
    return None


def k_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepF`` and its hint: :func:`f_choice`, else rule 19 at the roots of one
    sum (:func:`_c19x`), else rule 21, else rule 12 on a term without sums, else
    :func:`_c19top`."""
    for fn in (f_choice, _c19x, _c21, _c_split0, _c19top):
        got: tuple[STm, tuple[int, int, int]] | None = fn(r, t)
        if got is not None:
            return got
    return None


FOLD_BLOCK = 48
"""The nodes of one ``decide`` of the folded product in the export."""
FOLD_SUMS = 0
"""The least sums of a folded residual :func:`rx_cert_k` tries :func:`k_choice` on."""


def rx_cert_k(fl: Sequence[int], e: Sequence[STm], ranges: Mapping[int, int]) -> RxCert | None:
    """:func:`rx_cert_f`, else with :func:`k_choice` for terms of FOLD_SUMS sums or more."""
    got = rx_cert_f(fl, e, ranges)
    if got is None and sum(len(t[1]) for t in e) >= FOLD_SUMS:
        got = rx_cert_f(fl, e, ranges, k_choice, (C_STEPS,))
    return got


def rx_cert_l(fl: Sequence[int], e: Sequence[STm], ranges: Mapping[int, int]) -> RxCert | None:
    """:func:`rx_cert_f` with :func:`l_choice`, else with :func:`m_choice`, rounds of at most
    C_STEPS steps."""
    return rx_cert_f(fl, e, ranges, l_choice, (C_STEPS,)) or rx_cert_f(
        fl, e, ranges, m_choice, (C_STEPS,)
    )


def rx_cert_f(
    fl: Sequence[int],
    e: Sequence[STm],
    ranges: Mapping[int, int],
    choice: Callable[[Sequence[tuple[int, int]], STm], Any] | None = None,
    sizes: tuple[int, ...] = (C_STEPS, RX_STEPS),
) -> RxCert | None:
    """``rxNfF``'s labels, rounds and paths as :func:`rx_cert`'s, for a residual whose terms,
    normalised with :func:`f_choice`, cancel; None otherwise. The fourth entry is ``("F",
    cuts)`` for rounds of at most C_STEPS steps with each round's chunks by :func:`chunk_ends`,
    tried first, else ``"F"`` for rounds of RX_STEPS steps."""
    if not e or not ranges:
        return None
    r = tuple(sorted(ranges.items()))
    for steps in sizes:
        acc: tuple[STm, ...] = ()
        hs = []
        paths: list[tuple[list[STm], STm | None]] = []
        cuts: list[list[list[tuple[int, STm]]]] = []
        for t in e:
            mids: list[list[tuple[int, STm]]] = []
            got, h, terms = rx_hints(fl, r, t, choice or f_choice, steps, mids, True)
            hs.append(h)
            paths.append((terms, got))
            cuts.append(mids)
            if got is not None:
                acc = tm_add(got, acc)
        if not acc:
            mark = ("F", cuts) if steps == C_STEPS else "F"
            return (r, hs, paths, mark)  # type: ignore[return-value]
    return None


# carry steps over the labels' ranges (SymCarry)


def _nvars(p: IPoly) -> int:
    return len(ip_varset(p))


def _without(lst: Sequence[Any], j: int) -> tuple[Any, ...]:
    return tuple(lst[:j]) + tuple(lst[j + 1 :])


def c_fac(
    r: Sequence[tuple[int, int]], t: STm, i: int, rule: int, j: int
) -> tuple[tuple[Fac, ...], tuple[Fac, ...]] | None:
    """``carryFac``: the deltas and roots of unity after step ``(i, rule, j)``, rules 7 to 14,
    at the delta ``j``."""
    ds, ps = t[2], t[3]
    if j >= len(ds):
        return None
    pre, f, post = ds[:j], ds[j], ds[j + 1 :]
    rest = pre + post
    fc = dm_const(f[0]) and f[0][0] > 0
    if rule == 7:
        if i >= len(t[1]) or not fc:
            return None
        x = t[1][i][0]
        lin = ip_lin(x, f[1])
        if lin is None:
            return None
        s = ip_const(lin[0])
        if s not in (1, -1):
            return None
        g = (f[0], ip_sub(ip_v(x), ip_modc(f[0][0], pin_val(s, lin[1]))))
        return (*pre, g, *post), ps
    if rule in (8, 9):
        if i >= len(rest) or rest[i][0] != f[0] or not fc:
            return None
        o = rest[i][1]
        q = ip_add(f[1], ip_smul(1 if rule == 8 else -1, o))
        return (*pre, (f[0], ip_modc(f[0][0], q)), *post), ps
    if rule == 10:
        if i >= len(t[1]):
            return None
        d = t[1][i][1]
        if not (dm_const(d) and d[0] > 0 and dm_const(f[0]) and f[0][0] % d[0] == 0):
            return None
        return (*pre, f, (d, ip_modc(d[0], f[1])), *post), ps
    if rule == 11:
        if i >= len(rest):
            return None
        g = rest[i]
        if not (dm_const(g[0]) and g[0][0] > 0 and fc and g[0][0] % f[0][0] == 0):
            return None
        k = f[0][0]
        fm = ip_modc(k, f[1])
        if ip_modc(k, g[1]) != fm and ip_modc(k, ip_smul(-1, g[1])) != fm:
            return None
        return rest, ps
    if rule == 12:
        rg = rg_u(r, t[1], i, f)
        dy = _lookup(rg, i)
        if dy is None:
            return None
        got = None if f[0] == dy else split_del(rg, i, dy, f)
        if got is None:
            return None
        return (*pre, got[0], got[1], *post), ps
    if rule == 13:
        pv = pivot_of(f[1])
        if i >= len(ps) or pv is None or not fc:
            return None
        g = ps[i]
        if not (dm_const(g[0]) and g[0][0] > 0):
            return None
        x, m, big = pv[0], f[0][0], g[0][0]
        if not all(x not in mon or (c * m) % big == 0 for mon, c in g[1]):
            return None
        return ds, (*ps[:i], fac_sub(x, pin_val(pv[1], pv[2]), g), *ps[i + 1 :])
    if rule == 14:
        return (*pre, (f[0], ip_smul(-1, f[1])), *post), ps
    if rule == 16:
        rg = rg_u(r, t[1], i, f)
        x, dx = i, _lookup(rg, i)
        if dx is None or not (f[0] == dx and dm_const(dx) and dx[0] > 0):
            return None
        lin = ip_lin(x, f[1])
        if lin is None:
            return None
        s = ip_const(lin[0])
        if s not in (1, -1):
            return None
        v = pin_val(s, lin[1])
        iv = ivl(rg, v)
        if iv is None:
            return None
        k = _ediv(iv[0], dx[0]) * dx[0]
        if not iv[1] < k + dx[0]:
            return None
        val = ip_add(v, ip_c(-k))
        return (
            (*(fac_sub(x, val, g) for g in pre), f, *(fac_sub(x, val, g) for g in post)),
            tuple(fac_sub(x, val, g) for g in ps),
        )
    return None


def c_rc(t: STm, i: int, j: int) -> STm | None:
    """``rcStep``: the square roots ``i`` and ``j`` of the coefficient merged when their
    product is a square."""
    c = t[0]
    rc = list(c[3])
    if i >= len(rc) or j >= len(rc):
        return None
    a, b = rc[i], rc[j]
    rc.remove(a)
    if b not in rc or not _isqrt_exact(a * b):
        return None
    rc.remove(b)
    return ((c[0] * math.isqrt(a * b), c[1], c[2], tuple(rc), c[4], c[5]), t[1], t[2], t[3])


@functools.lru_cache(maxsize=64)
def _rg_maps(
    r: tuple[tuple[int, int], ...], sums: tuple[tuple[int, DMon], ...]
) -> tuple[dict[int, DMon], dict[int, int], dict[int, int]]:
    """The first sum of each variable of ``sums``, the count of its sums, and the first range
    of each label of ``r``."""
    first: dict[int, DMon] = {}
    counts: dict[int, int] = {}
    for v, m in sums:
        first.setdefault(v, m)
        counts[v] = counts.get(v, 0) + 1
    labs: dict[int, int] = {}
    for lab, dv in r:
        labs.setdefault(lab, dv)
    return first, counts, labs


def rg_loc(
    r: Sequence[tuple[int, int]], sums: Sequence[tuple[int, DMon]], x: int, f: Fac
) -> list[tuple[int, DMon]]:
    """``rgLoc``: for each variable of ``f`` other than ``x``, in order, its sum when ``sums``
    binds it once, else its label range in ``r``."""
    first, counts, labs = _rg_maps(tuple(r), tuple(sums))
    out: list[tuple[int, DMon]] = []
    for mon, _c in f[1]:
        for u in mon:
            if u == x:
                continue
            if u in first:
                if counts[u] == 1:
                    out.append((u, first[u]))
            elif u in labs:
                out.append((u, (labs[u], ())))
    return out


def rg_u(
    r: Sequence[tuple[int, int]], sums: Sequence[tuple[int, DMon]], y: int, f: Fac
) -> list[tuple[int, DMon]]:
    """``rgU``: the range of ``y``, then :func:`rg_loc` of ``f`` without ``y``."""
    return rg_loc(r, sums, y + 1, ((0, ()), (((y,), 1),))) + rg_loc(r, sums, y, f)


def c_step(r: Sequence[tuple[int, int]], t: STm, i: int, rule: int, j: int) -> STm | None:
    """``elimStepC`` for the rules 7 to 16."""
    if rule == 15:
        return c_rc(t, i, j)
    got = c_fac(r, t, i, rule, j)
    return None if got is None else (t[0], t[1], got[0], got[1])


def _c_try(
    r: Sequence[tuple[int, int]], t: STm, i: int, rule: int, j: int
) -> tuple[STm, tuple[int, int, int]] | None:
    u = c_step(r, t, i, rule, j)
    return None if u is None else (u, (i, rule, j))


def _c_pin(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 7 at a delta of a sum's range that rule 20 then pins."""
    counts = Counter(v for v, _ in t[1])
    dd = _occ(t)[0]
    for i, (x, d) in enumerate(t[1]):
        if counts[x] != 1:
            continue
        for j in dd.get(x, ()):
            f = t[2][j]
            if f[0] != d:
                continue
            got = _c_try(r, t, i, 7, j)
            if got is None or got[0][2][j] == f:
                continue
            g = got[0][2][j]
            rg = rg_loc(r, t[1], x, g)
            if elim_xpin1(rg, x, d, t[2][:j], g, t[2][j + 1 :], t[3]) is not None:
                return got
    return None


def _c_rc(r: Sequence[tuple[int, int]], t: STm) -> Any:
    n = len(t[0][3])
    for i in range(n):
        for j in range(i + 1, n):
            got = _c_try(r, t, i, 15, j)
            if got is not None:
                return got
    return None


def _c_phase(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 13 at a root of unity reading a delta's pivot, the root's modulus not dividing the
    delta's."""
    for j, f in enumerate(t[2]):
        if not (dm_const(f[0]) and f[0][0] > 1):
            continue
        pv = pivot_of(f[1])
        if pv is None:
            continue
        for i, g in enumerate(t[3]):
            if fac_has(pv[0], g) and not dm_dvd(g[0], f[0]):
                got = _c_try(r, t, i, 13, j)
                if got is not None:
                    return got
    return None


def _c_tie(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 14 at a delta whose leading coefficient is half its modulus and whose next one is
    negative."""
    for j, f in enumerate(t[2]):
        if not (dm_const(f[0]) and f[0][0] > 2 and f[0][0] % 2 == 0):
            continue
        k = f[0][0]
        cs = [c for _, c in ip_mods(k, f[1]) if c % k]
        if cs and cs[0] == k // 2:
            nxt = [c for c in cs[1:] if 2 * c not in (k, -k)]
            if nxt and nxt[0] < 0:
                return _c_try(r, t, 0, 14, j)
    return None


def _c_row(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 8 or 9 at the first delta a delta of its modulus thins."""
    for j, f in enumerate(t[2]):
        if not (dm_const(f[0]) and f[0][0] > 1):
            continue
        vf = ip_varset(f[1])
        whole = ip_varset(ip_modc(f[0][0], f[1])) == vf
        for i, g in enumerate(_without(t[2], j)):
            if g[0] != f[0] or (whole and not vf & ip_varset(g[1])):
                continue
            for rule in (8, 9):
                got = _c_try(r, t, i, rule, j)
                if got is not None and _nvars(got[0][2][j][1]) < _nvars(f[1]):
                    return got
    return None


def _c_absorb(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 11 at a delta that a delta of a larger modulus implies."""
    for j, f in enumerate(t[2]):
        if not (dm_const(f[0]) and f[0][0] > 1):
            continue
        for i, g in enumerate(_without(t[2], j)):
            if dm_const(g[0]) and g[0][0] > f[0][0]:
                got = _c_try(r, t, i, 11, j)
                if got is not None:
                    return got
    return None


def _c_split(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 12 by a label's range."""
    names = {v for v, _ in t[1]}
    labs = [lab for lab, _d in r if lab not in names]
    for j in range(len(t[2])):
        vs = ip_varset(t[2][j][1])
        for y in labs:
            if y not in vs:
                continue
            got = _c_try(r, t, y, 12, j)
            if got is not None:
                return got
    return None


def _c_lpin(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 16 at a delta's greatest variable of the delta's range read by another factor."""
    for j, f in enumerate(t[2]):
        vs = ip_varset(f[1])
        if not (dm_const(f[0]) and f[0][0] > 0) or not vs:
            continue
        x = max(vs)
        if not any(fac_has(x, g) for k, g in enumerate((*t[2], *t[3])) if k != j):
            continue
        if _lookup(rg_u(r, t[1], x, f), x) == f[0]:
            got = _c_try(r, t, x, 16, j)
            if got is not None:
                return got
    return None


def _c_weaken(r: Sequence[tuple[int, int]], t: STm) -> Any:
    """Rule 10 at a delta reading a sum of a smaller range with coefficient ±1, when a delta of
    that range then thins the new one."""
    ds = t[2]
    for j, f in enumerate(ds):
        if not (dm_const(f[0]) and f[0][0] > 1):
            continue
        for i, (x, d) in enumerate(t[1]):
            if not (dm_const(d) and 1 < d[0] < f[0][0] and f[0][0] % d[0] == 0):
                continue
            lin = ip_lin(x, f[1])
            if lin is None or ip_const(lin[0]) not in (1, -1):
                continue
            k = d[0]
            q = ip_modc(k, f[1])
            if any(
                g[0] == d and q in (ip_modc(k, g[1]), ip_modc(k, ip_smul(-1, g[1]))) for g in ds
            ):
                continue
            if not any(
                g[0] == d
                and min(_nvars(ip_modc(k, ip_add(q, g[1]))), _nvars(ip_modc(k, ip_sub(q, g[1]))))
                < _nvars(q)
                for g in ds
            ):
                continue
            got = _c_try(r, t, i, 10, j)
            if got is not None:
                return got
    return None


def c_choice(r: Sequence[tuple[int, int]], t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """A step of ``elimStepC`` and its hint: a geometric sum or a pin by ranges, else rule 7
    before such a pin, else :func:`elim_choice`, else a carry step (rules 15, 13, 14, 8 or 9,
    11, 12, 16, 10)."""
    got = x_choice(r, t)
    if got is not None and got[1][1] in (5, 20):
        return got
    pin: tuple[STm, tuple[int, int, int]] | None = _c_pin(r, t)
    if pin is not None:
        return pin
    if got is not None:
        return got
    for fn in (_c_rc, _c_phase, _c_tie, _c_row, _c_absorb, _c_split, _c_lpin, _c_weaken):
        step: tuple[STm, tuple[int, int, int]] | None = fn(r, t)
        if step is not None:
            return step
    return None


def _lean_rx(rc: RxCert) -> tuple[str, str]:
    """The labels' ranges and the rounds as literals."""
    labs = "[" + ", ".join(f"({x}, {d})" for x, d in rc[0]) + "]"
    terms = ", ".join(
        "["
        + ", ".join(
            f"({_rn(c)}, [" + ", ".join(f"({_rn(i)}, {_rn(k)}, {_rn(j)})" for i, k, j in es) + "])"
            for c, es in rounds
        )
        + "]"
        for rounds in rc[1]
    )
    return labs, f"([{terms}] : List (List RHint))"


# dimension variables and symbolic-modulus steps (SymDig)

DV0 = 3000000
DG_ROUNDS = 64
"""The most steps :func:`dg_cert` takes on one term before ``nf``."""

DgOp = tuple[Any, ...]
DgStep = tuple[Any, ...]
DgCert = tuple[tuple[tuple[int, DMon], ...], tuple[DgStep, ...]]


def dvar(i: int) -> int:
    return DV0 + i


def unit_d(i: int) -> DMon:
    return (1, (0,) * i + (1,))


def _lookup2(rg: Sequence[tuple[int, DMon]], a: int) -> DMon | None:
    for v, m in rg:
        if v == a:
            return m
    return None


def _nth(lst: Sequence[Any], k: int) -> Any:
    return lst[k] if 0 <= k < len(lst) else None


def sums_ok(r: Sequence[tuple[int, DMon]], s: Sequence[tuple[int, DMon]]) -> bool:
    vs = [x for x, _ in s]
    return len(set(vs)) == len(vs) and all(x < DV0 for x in vs) and all(p[0] not in vs for p in r)


def ip_drop_v(v: int, p: IPoly) -> IPoly:
    return tuple(t for t in p if v not in t[0])


def ip_take_v(v: int, p: IPoly) -> IPoly:
    out = []
    for m, c in p:
        if v in m:
            mm = list(m)
            mm.remove(v)
            out.append((tuple(mm), c))
    return tuple(out)


def op_pin(r: Sequence[tuple[int, DMon]], p: int, j: int, t: STm) -> STm | None:
    """``opPin``."""
    sp_, f = _nth(t[1], p), _nth(t[2], j)
    if sp_ is None or f is None:
        return None
    x, d = sp_
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    s = ip_const(lin[0])
    if s is None:
        return None
    v = pin_val(s, lin[1])
    if len(v) != 1 or len(v[0][0]) != 1 or v[0][1] != 1:
        return None
    y = v[0][0][0]
    if not (s in (1, -1) and f[0] == d and y != x and d[0] != 0):
        return None
    if _lookup2((*r, *t[1]), y) != d:
        return None
    vy = ip_v(y)
    return (
        t[0],
        t[1][:p] + t[1][p + 1 :],
        tuple(fac_sub(x, vy, g) for g in t[2]),
        tuple(fac_sub(x, vy, g) for g in t[3]),
    )


def op_comb(j: int, k: int, c: int, t: STm) -> STm | None:
    """``opComb``."""
    f, g = _nth(t[2], j), _nth(t[2], k)
    if f is None or g is None or j == k or f[0] != g[0]:
        return None
    ds = list(t[2])
    ds[j] = (f[0], ip_add(f[1], ip_smul(c, g[1])))
    return (t[0], t[1], tuple(ds), t[3])


def op_merge(j: int, i: int, t: STm) -> STm | None:
    """``opMerge``."""
    f = _nth(t[3], j)
    if f is None or f[0][0] == 0:
        return None
    ps = list(t[3])
    ps[j] = (dm_mul(f[0], unit_d(i)), ip_mul(ip_v(dvar(i)), f[1]))
    return (t[0], t[1], t[2], tuple(ps))


def op_pchar(p: int, i: int, k: int, t: STm) -> STm | None:
    """``opPchar``."""
    sp_, g = _nth(t[1], p), _nth(t[2], k)
    if sp_ is None or g is None:
        return None
    x, m = sp_
    if m[0] == 0 or g[0] != unit_d(i) or any(fac_has(x, f) for f in t[2]):
        return None
    mq = dm_mul(m, unit_d(i))
    cd = char_data(x, mq, t[3])
    if cd is None:
        return None
    a, b = cd
    if not all(dvar(i) in u[0] for u in ip_sub(a, g[1])):
        return None
    return (
        cm_mul(t[0], rt_d(m, 2)),
        t[1][:p] + t[1][p + 1 :],
        (*t[2], (mq, a)),
        (*(f for f in t[3] if not fac_has(x, f)), (mq, b)),
    )


def small_b(rg: Sequence[tuple[int, DMon]], q: DMon, p: IPoly) -> bool:
    """``smallB``."""
    if not p:
        return True
    if len(p) == 1 and len(p[0][0]) == 1:
        return p[0][1] in (1, -1) and _lookup2(rg, p[0][0][0]) == q
    if len(p) == 2 and len(p[0][0]) == 1 and len(p[1][0]) == 1:
        return (
            p[0][1] in (1, -1)
            and p[0][1] + p[1][1] == 0
            and _lookup2(rg, p[0][0][0]) == q
            and _lookup2(rg, p[1][0][0]) == q
        )
    return False


def op_split(r: Sequence[tuple[int, DMon]], j: int, i: int, t: STm) -> STm | None:
    """``opSplit``."""
    f = _nth(t[2], j)
    if f is None or f[0][0] == 0 or not dm_dvd(unit_d(i), f[0]):
        return None
    b = ip_drop_v(dvar(i), f[1])
    if not small_b((*r, *t[1]), unit_d(i), b):
        return None
    ds = list(t[2])
    ds[j] = (unit_d(i), b)
    ds.append((dm_div(f[0], unit_d(i)), ip_take_v(dvar(i), f[1])))
    return (t[0], t[1], tuple(ds), t[3])


def op_impl(j: int, i: int, t: STm) -> STm | None:
    """``opImpl``."""
    f = _nth(t[2], j)
    if f is None or not dm_dvd(unit_d(i), f[0]):
        return None
    return (t[0], t[1], (*t[2], (unit_d(i), ip_drop_v(dvar(i), f[1]))), t[3])


BIT: DMon = (2, ())


def par_p(c: int, ys: Sequence[int]) -> IPoly:
    """``parP``."""
    r = ip_c(c % 2)
    for y in ys:
        v = ip_v(y)
        r = ip_sub(ip_add(r, v), ip_smul(2, ip_mul(r, v)))
    return r


def bits_of(b: IPoly) -> tuple[int, list[int]] | None:
    """``bitsOf``."""
    c = 0
    ys: list[int] = []
    for m, k in reversed(b):
        if not m:
            c += k
        elif len(m) == 1 and k in (1, -1):
            ys.insert(0, m[0])
        else:
            return None
    return c, ys


def pos_b(rg: Sequence[tuple[int, DMon]], p: IPoly) -> int | None:
    """``posB``."""
    h = 0
    for m, k in p:
        if k < 0:
            return None
        if not m:
            h += k
        elif len(m) == 1:
            q = _lookup2(rg, m[0])
            if q is None or q[1]:
                return None
            h += k * (q[0] - 1)
        else:
            return None
    return h


def _pin_parts(p: int, j: int, t: STm) -> tuple[int, DMon, Fac, int, IPoly] | None:
    sp_, f = _nth(t[1], p), _nth(t[2], j)
    if sp_ is None or f is None:
        return None
    x, d = sp_
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    s = ip_const(lin[0])
    if s not in (1, -1) or f[0] != d:
        return None
    return x, d, f, s, lin[1]


def _pin_to(t: STm, p: int, x: int, r: IPoly) -> STm:
    return (
        t[0],
        t[1][:p] + t[1][p + 1 :],
        tuple(fac_sub(x, r, g) for g in t[2]),
        tuple(fac_sub(x, r, g) for g in t[3]),
    )


def op_par(r: Sequence[tuple[int, DMon]], p: int, j: int, t: STm) -> STm | None:
    """``opPar``."""
    got = _pin_parts(p, j, t)
    if got is None or got[1] != BIT:
        return None
    x, _, _, _, b = got
    bits = bits_of(b)
    if bits is None:
        return None
    rest = (*r, *(t[1][:p] + t[1][p + 1 :]))
    if any(_lookup2(rest, y) != BIT for y in bits[1]):
        return None
    return _pin_to(t, p, x, par_p(*bits))


def op_bpin(r: Sequence[tuple[int, DMon]], p: int, j: int, t: STm) -> STm | None:
    """``opBpin``."""
    got = _pin_parts(p, j, t)
    if got is None:
        return None
    x, d, _, s, b = got
    v = pin_val(s, b)
    h = pos_b((*r, *(t[1][:p] + t[1][p + 1 :])), v)
    if h is None or d[1] or h >= d[0]:
        return None
    return _pin_to(t, p, x, v)


def im_idem(bits: Callable[[int], bool], m: tuple[int, ...]) -> tuple[int, ...]:
    """``imIdem``."""
    out: list[int] = []
    for i, x in enumerate(m):
        if i + 1 < len(m) and m[i + 1] == x and bits(x):
            continue
        out.append(x)
    return tuple(out)


def ip_idem(bits: Callable[[int], bool], p: IPoly) -> IPoly:
    """``ipIdem``."""
    acc: IPoly = ()
    for m, c in reversed(p):
        acc = ip_ins(im_idem(bits, m), c, acc)
    return acc


def op_idem(r: Sequence[tuple[int, DMon]], t: STm) -> STm | None:
    """``opIdem``."""
    rng = (*r, *t[1])

    def bits(x: int) -> bool:
        return _lookup2(rng, x) == BIT

    return (
        t[0],
        t[1],
        tuple((f[0], ip_idem(bits, f[1])) for f in t[2]),
        tuple((f[0], ip_idem(bits, f[1])) for f in t[3]),
    )


def op_lower(j: int, x: int, g: int, t: STm) -> STm | None:
    """``opLower``."""
    f = _nth(t[3], j)
    if f is None or f[0][1] or g <= 0 or f[0][0] % g or f[0][0] == 0:
        return None
    take = tuple(u for u in f[1] if x in u[0])
    if any(c % g for _, c in take):
        return None
    ps = list(t[3])
    ps[j] = (f[0], tuple(u for u in f[1] if x not in u[0]))
    ps.append(((f[0][0] // g, ()), tuple((m, c // g) for m, c in take)))
    return (t[0], t[1], t[2], tuple(ps))


def op_raise(j: int, k: int, t: STm) -> STm | None:
    """``opRaise``."""
    f, g = _nth(t[3], j), _nth(t[3], k)
    if f is None or g is None or j == k or f[0][1] or g[0][1] or f[0][0] == 0 or g[0][0] == 0:
        return None
    if g[0][0] % f[0][0]:
        return None
    ps = list(t[3])
    ps[j] = (f[0], ())
    ps[k] = (g[0], ip_add(g[1], ip_smul(g[0][0] // f[0][0], f[1])))
    return (t[0], t[1], t[2], tuple(ps))


def op_dsub(r: Sequence[tuple[int, DMon]], j: int, u: int, t: STm) -> STm | None:
    """``opDsub``."""
    f = _nth(t[2], j)
    if f is None or f[0] != BIT:
        return None
    lin = ip_lin(u, f[1])
    if lin is None or ip_const(lin[0]) not in (1, -1):
        return None
    bits = bits_of(lin[1])
    rng = (*r, *t[1])
    if bits is None or _lookup2(rng, u) != BIT or any(_lookup2(rng, y) != BIT for y in bits[1]):
        return None
    v = par_p(*bits)
    return (
        t[0],
        t[1],
        (f, *(fac_sub(u, v, g) for g in t[2])),
        tuple(fac_sub(u, v, g) for g in t[3]),
    )


def _dg_bit_step(r: Sequence[tuple[int, DMon]], t: STm) -> tuple[list[DgOp], STm] | None:
    """The first of: bit idempotence, for a term with sums a lowering of a sum variable's
    roots of unity, for a sum-free term a merge of a root of unity into a larger constant
    modulus or a label substitution from a parity delta."""
    got = op_idem(r, t)
    if got is not None and got != t:
        return [("idem",)], got
    if t[1]:
        for x, _ in t[1]:
            for j, f in enumerate(t[3]):
                if f[0][1] or not f[0][0]:
                    continue
                cs = [c for m, c in f[1] if x in m]
                if not cs:
                    continue
                g = math.gcd(f[0][0], *cs)
                if g > 1:
                    got = op_lower(j, x, g, t)
                    if got is not None:
                        return [("lower", j, x, g)], got
        return None
    mods = [(f[0][0], j) for j, f in enumerate(t[3]) if not f[0][1] and f[0][0] and f[1]]
    if len(mods) > 1:
        top, k = max(mods)
        for m, j in mods:
            if j != k and top % m == 0:
                got = op_raise(j, k, t)
                if got is not None:
                    return [("raise", j, k)], got
    rng = (*r, *t[1])
    for j, f in enumerate(t[2]):
        if f[0] != BIT:
            continue
        cand = [
            m[0] for m, c in f[1] if len(m) == 1 and c in (1, -1) and _lookup2(rng, m[0]) == BIT
        ]
        for u in sorted(cand, reverse=True)[:1]:
            if not any(fac_has(u, g) for g in t[2] if g != f) and not any(
                fac_has(u, g) for g in t[3]
            ):
                continue
            got = op_dsub(r, j, u, t)
            if got is not None:
                return [("dsub", j, u)], got
            break
    return None


def op_rad(s: int, m: int, t: STm) -> STm | None:
    """``opRad``."""
    c = t[0]
    if math.prod(c[3]) != s * s * m:
        return None
    return ((c[0] * s, c[1], c[2], () if m == 1 else (m,), c[4], c[5]), *t[1:])


def _dg_rad_step(t: STm) -> tuple[DgOp, STm] | None:
    """The constant square roots of the coefficient as a multiple of one squarefree root, when
    that changes them."""
    whole = math.prod(t[0][3])
    s = math.prod(int(p) ** (k // 2) for p, k in sp.factorint(whole).items())
    if s == 1 and len(t[0][3]) < 2:
        return None
    got = op_rad(s, whole // (s * s), t)
    return None if got is None else (("rad", s, whole // (s * s)), got)


def dg_op(r: Sequence[tuple[int, DMon]], o: DgOp, t: STm) -> STm | None:
    """``dgOp``."""
    if o[0] == "par":
        return op_par(r, o[1], o[2], t)
    if o[0] == "bpin":
        return op_bpin(r, o[1], o[2], t)
    if o[0] == "idem":
        return op_idem(r, t)
    if o[0] == "lower":
        return op_lower(o[1], o[2], o[3], t)
    if o[0] == "raise":
        return op_raise(o[1], o[2], t)
    if o[0] == "dsub":
        return op_dsub(r, o[1], o[2], t)
    if o[0] == "csplit":
        return op_csplit(r, o[1], o[2], t)
    if o[0] == "prod1":
        return op_prod1(r, o[1], t)
    if o[0] == "rad":
        return op_rad(o[1], o[2], t)
    if o[0] == "pin":
        return op_pin(r, o[1], o[2], t)
    if o[0] == "comb":
        return op_comb(o[1], o[2], o[3], t)
    if o[0] == "merge":
        return op_merge(o[1], o[2], t)
    if o[0] == "pchar":
        return op_pchar(o[1], o[2], o[3], t)
    if o[0] == "dsplit":
        return op_split(r, o[1], o[2], t)
    return op_impl(o[1], o[2], t)


def split_tm(q: IPoly, t: STm) -> tuple[STm, STm]:
    """``splitTm``."""
    return (
        (t[0], t[1], (*t[2], (BIT, q)), t[3]),
        (t[0], t[1], (*t[2], (BIT, ip_add(q, ip_c(1)))), t[3]),
    )


def phsplit_tm(j: int, t: STm) -> tuple[STm, STm] | None:
    """``phsplitTm``."""
    f = _nth(t[3], j)
    if f is None or f[0] != BIT:
        return None
    ps = list(t[3])
    ps[j] = (BIT, ())
    return (
        (t[0], t[1], (*t[2], (BIT, f[1])), tuple(ps)),
        with_q((t[0], t[1], (*t[2], (BIT, ip_add(f[1], ip_c(1)))), tuple(ps)), -t[0][0]),
    )


def bsum_tm(p: int, t: STm) -> tuple[STm, STm, STm] | None:
    """``bsumTm``."""
    s = _nth(t[1], p)
    if s is None or s[1] != BIT:
        return None
    x = s[0]
    if any(fac_has(x, f) for f in t[2]):
        return None
    big_f: IPoly = ()
    ps: list[Fac] = []
    for f in t[3]:
        if not fac_has(x, f):
            ps.append(f)
            continue
        if f[0][1] or f[0][0] not in (2, 4, 8):
            return None
        b = ip_take_v(x, f[1])
        if ip_has(x, b):
            return None
        if f[0][0] == 8:
            if any(c % 2 for _, c in b):
                return None
            big_f = ip_add(big_f, tuple((m, c // 2) for m, c in b))
        else:
            big_f = ip_add(big_f, ip_smul(4 // f[0][0], b))
        ps.append((f[0], ip_drop_v(x, f[1])))
    rest = (*t[1][:p], *t[1][p + 1 :])
    r2 = cm_mul(t[0], rt_c(2, 1))
    four: DMon = (4, ())
    return (
        (
            cm_mul(r2, ex_q(Fraction(1, 8))),
            rest,
            (*t[2], (four, ip_sub(big_f, ip_c(1)))),
            tuple(ps),
        ),
        (
            cm_mul(r2, ex_q(Fraction(-1, 8))),
            rest,
            (*t[2], (four, ip_add(big_f, ip_c(1)))),
            tuple(ps),
        ),
        (cm_mul(t[0], of_q(2)), rest, (*t[2], (four, big_f)), tuple(ps)),
    )


def s_bnd(rg: Sequence[tuple[int, DMon]], p: IPoly) -> tuple[int, int] | None:
    """``sBnd``."""
    lo = hi = 0
    for m, k in p:
        if not m:
            lo += k
            hi += k
            continue
        if len(m) != 1:
            return None
        q = _lookup2(rg, m[0])
        if q is None or q[1]:
            return None
        lo += min(0, k * (q[0] - 1))
        hi += max(0, k * (q[0] - 1))
    return lo, hi


def op_csplit(r: Sequence[tuple[int, DMon]], j: int, q: IPoly, t: STm) -> STm | None:
    """``opCsplit``."""
    f = _nth(t[2], j)
    if f is None or f[0][1] or f[0][0] < 2 or f[0][0] % 2:
        return None
    d = ip_sub(f[1], q)
    b = s_bnd((*r, *t[1]), q)
    if b is None or not (-2 < b[0] and b[1] < 2) or any(c % 2 for _, c in d):
        return None
    ds = list(t[2])
    ds[j] = (BIT, q)
    ds.append(((f[0][0] // 2, ()), tuple((m, c // 2) for m, c in d)))
    return (t[0], t[1], tuple(ds), t[3])


def op_prod1(r: Sequence[tuple[int, DMon]], j: int, t: STm) -> STm | None:
    """``opProd1``."""
    f = _nth(t[2], j)
    if f is None or f[0] != BIT or len(f[1]) != 2:
        return None
    (m0, c), (ys, k) = f[1]
    rng = (*r, *t[1])
    if (
        m0
        or c % 2 == 0
        or k not in (1, -1)
        or len(ys) < 2
        or any(_lookup2(rng, y) != BIT for y in ys)
    ):
        return None
    ds = list(t[2])
    ds[j] = (BIT, ())
    ds += [(BIT, ip_sub(ip_v(y), ip_c(1))) for y in ys]
    return (t[0], t[1], tuple(ds), t[3])


def _bit_mono(rng: Sequence[tuple[int, DMon]], m: tuple[int, ...]) -> bool:
    return len(m) > 1 and all(_lookup2(rng, y) == BIT for y in m)


def _dg_free_step(r: Sequence[tuple[int, DMon]], t: STm) -> tuple[list[DgOp], STm] | None:
    """For a sum-free term, the first of: a constant-modulus delta split into a parity and a
    halved delta, a product of bits pinned to one, a parity delta's bit monomial cancelled
    by another delta's, a bit step (:func:`_dg_bit_step`)."""
    rng = (*r, *t[1])
    for j, f in enumerate(t[2]):
        if f[0][1] or f[0][0] < 4 or f[0][0] % 2:
            continue
        odd = [(m, c) for m, c in f[1] if c % 2]
        if len(odd) > 3:
            continue
        for signs in itertools.product((1, -1), repeat=len(odd)):
            q: IPoly = ()
            for (m, _), s in zip(reversed(odd), reversed(signs), strict=True):
                q = ip_ins(m, s, q)
            got = op_csplit(r, j, q, t)
            if got is not None:
                return [("csplit", j, q)], got
    for j in range(len(t[2])):
        got = op_prod1(r, j, t)
        if got is not None:
            return [("prod1", j)], got
    for j, f in enumerate(t[2]):
        if f[0] != BIT:
            continue
        for m, a in f[1]:
            if not _bit_mono(rng, m) or len(f[1]) < 2:
                continue
            for k, g in enumerate(t[2]):
                if k == j or g[0] != BIT or len(g[1]) > 2:
                    continue
                b = dict(g[1]).get(m)
                if b not in (1, -1) or any(u for u, _ in g[1] if u != m and u):
                    continue
                got = op_comb(j, k, -a * b, t)
                if got is not None:
                    return [("comb", j, k, -a * b)], got
    return _dg_bit_step(r, t)


def _split_mono(r: Sequence[tuple[int, DMon]], e: Sequence[STm], used: set[IPoly]) -> IPoly | None:
    for t in e:
        rng = (*r, *t[1])
        for f in t[2]:
            if f[0] != BIT:
                continue
            for m, _ in f[1]:
                q = ((m, 1),)
                if _bit_mono(rng, m) and q not in used:
                    return q
    return None


def dg_run(
    fl: Sequence[int], r: Sequence[tuple[int, DMon]], steps: Sequence[DgStep], e: Sequence[STm]
) -> tuple[STm, ...] | None:
    """``dgRun``."""
    out = tuple(e)
    for st in steps:
        if st[0] == "nf":
            out = nf_ex(fl, out)
            continue
        if st[0] in ("split", "phsplit"):
            t = _nth(out, st[1])
            if t is None:
                return None
            pair = (split_tm if st[0] == "split" else phsplit_tm)(st[2], t)
            if pair is None:
                return None
            out = (*out[: st[1]], pair[0], *out[st[1] + 1 :], pair[1])
            continue
        t = _nth(out, st[1])
        if t is None or not sums_ok(r, t[1]):
            return None
        if st[0] == "bsum":
            tri = bsum_tm(st[2], t)
            if tri is None:
                return None
            out = (*out[: st[1]], tri[0], *out[st[1] + 1 :], tri[1], tri[2])
            continue
        t2 = dg_op(r, st[2], t)
        if t2 is None:
            return None
        out = (*out[: st[1]], t2, *out[st[1] + 1 :])
    return out


def _syms(t: STm) -> list[int]:
    n = max((len(m[1]) for m, _ in (*t[2], *t[3])), default=0)
    n = max([n, *(len(d[1]) for _, d in t[1])])
    return list(range(n))


def _dg_sum_step(r: Sequence[tuple[int, DMon]], t: STm) -> tuple[list[DgOp], STm] | None:
    """The first of: a pin, a pin after a combination, a merge of a root of unity into a
    larger modulus a bound variable also reads, a partial character sum, a parity pin, a
    bounded pin."""
    for p in range(len(t[1])):
        for j in range(len(t[2])):
            got = op_pin(r, p, j, t)
            if got is not None:
                return [("pin", p, j)], got
    for p, (x, d) in enumerate(t[1]):
        for j, f in enumerate(t[2]):
            if f[0] != d or not fac_has(x, f):
                continue
            for k, g in enumerate(t[2]):
                if k == j or g[0] != d or fac_has(x, g):
                    continue
                for c in (-1, 1):
                    u = op_comb(j, k, c, t)
                    got = None if u is None else op_pin(r, p, j, u)
                    if got is not None:
                        return [("comb", j, k, c), ("pin", p, j)], got
    for i in _syms(t):
        for p in range(len(t[1])):
            for k in range(len(t[2])):
                got = op_pchar(p, i, k, t)
                if got is not None:
                    return [("pchar", p, i, k)], got
    for x, _d in t[1]:
        mods = {f[0] for f in t[3] if fac_has(x, f)}
        for j, f in enumerate(t[3]):
            if not fac_has(x, f):
                continue
            for i in _syms(t):
                if dm_mul(f[0], unit_d(i)) in mods:
                    got = op_merge(j, i, t)
                    if got is not None:
                        return [("merge", j, i)], got
    for name, op in (("par", op_par), ("bpin", op_bpin)):
        for p in range(len(t[1])):
            for j in range(len(t[2])):
                got = op(r, p, j, t)
                if got is not None:
                    return [(name, p, j)], got
    return None


def _dg_split_step(r: Sequence[tuple[int, DMon]], t: STm) -> tuple[DgOp, STm] | None:
    for j, f in enumerate(t[2]):
        for i in _syms(t):
            if any(dvar(i) in m for m, _ in f[1]):
                got = op_split(r, j, i, t)
                if got is not None:
                    return ("dsplit", j, i), got
    return None


def dg_cert(fl: Sequence[int], e: Sequence[STm], r: Sequence[tuple[int, DMon]]) -> DgCert | None:
    """``dgOK``'s certificate: on each term, pins, merges and partial character sums
    (:func:`_dg_sum_step`), ``nf``, then on each term every delta split (``dsplit``), ``nf``,
    every implied delta of a symbol variable (``impl``), ``nf``; None unless that leaves
    nothing. Failing that, the same with the sum steps and ``nf`` repeated while a sum step
    applies, at most DG_PASSES times, then the constant square roots of what is left combined
    (``rad``); None when that takes more than DG_MAX_STEPS steps."""
    if any(x >= DV0 for t in e for x in tm_vars(t)):
        return None
    got = _dg_cert(fl, e, r, 1) or _dg_cert(fl, e, r, DG_PASSES)
    if got is None or len(got[1]) > DG_MAX_STEPS:
        return None
    return got


DG_PASSES = 8
"""The most rounds of sum steps and ``nf`` of the second try of :func:`dg_cert`."""

DG_MAX_STEPS = 900
"""The most steps of a :func:`dg_cert` certificate."""

DG_FREE = 64
"""The most rounds of :func:`_dg_free`."""


def _dg_free(
    fl: Sequence[int], r: Sequence[tuple[int, DMon]], cur: list[STm], steps: list[DgStep]
) -> list[STm]:
    """Rounds on every term: :func:`_dg_sum_step` or :func:`_dg_free_step` on each, ``nf``,
    then a sum-free term's mod-2 root of unity split into its two parity cases (``phsplit``),
    else every term split on a new bit monomial of a parity delta (``split``); at most
    DG_FREE rounds, ended once ``steps`` exceeds DG_MAX_STEPS."""
    used: set[IPoly] = set()
    for _ in range(DG_FREE):
        moved = False
        for k in range(len(cur)):
            if len(steps) > DG_MAX_STEPS:
                return cur
            if not sums_ok(r, cur[k][1]):
                continue
            for _ in range(DG_ROUNDS):
                got = _dg_sum_step(r, cur[k]) or _dg_free_step(r, cur[k])
                if got is None:
                    break
                steps += [("op", k, o) for o in got[0]]
                cur[k] = got[1]
                moved = True
        steps.append(("nf",))
        cur = list(nf_ex(fl, cur))
        if not cur:
            break
        for k, t in enumerate(cur):
            if t[1]:
                continue
            for j, f in enumerate(t[3]):
                m0 = f[0][0]
                if f[0][1] or m0 <= 2 or not f[1]:
                    continue
                xs = set(f[1][0][0]).intersection(*(m for m, _ in f[1]))
                if not xs or math.gcd(m0, *(c for _, c in f[1])) != m0 // 2:
                    continue
                low = op_lower(j, min(xs), m0 // 2, t)
                if low is not None:
                    steps.append(("op", k, ("lower", j, min(xs), m0 // 2)))
                    cur[k] = t = low
        sp = next(
            (
                (k, j)
                for k, t in enumerate(cur)
                if not t[1]
                for j, f in enumerate(t[3])
                if f[0] == BIT and f[1]
            ),
            None,
        )
        if sp is not None:
            pair = phsplit_tm(sp[1], cur[sp[0]])
            assert pair is not None
            steps.append(("phsplit", *sp))
            cur = [*cur[: sp[0]], pair[0], *cur[sp[0] + 1 :], pair[1]]
            continue
        bs = next(
            (
                (k, p, tri)
                for k, t in enumerate(cur)
                if sums_ok(r, t[1])
                for p in range(len(t[1]))
                if (tri := bsum_tm(p, t)) is not None
            ),
            None,
        )
        if bs is not None:
            k, p, tri = bs
            steps.append(("bsum", k, p))
            cur = [*cur[:k], tri[0], *cur[k + 1 :], tri[1], tri[2]]
            continue
        q = _split_mono(r, cur, used)
        if q is not None:
            used.add(q)
            for k in range(len(cur)):
                pair2 = split_tm(q, cur[k])
                steps.append(("split", k, q))
                cur[k] = pair2[0]
                cur.append(pair2[1])
            continue
        if not moved:
            break
    return cur


def _dg_cert(
    fl: Sequence[int], e: Sequence[STm], r: Sequence[tuple[int, DMon]], passes: int
) -> DgCert | None:
    """One try of :func:`dg_cert`; with ``passes`` above 1, None once the steps exceed
    DG_MAX_STEPS."""
    steps: list[DgStep] = []
    cur = list(e)
    for _ in range(passes):
        moved = False
        for k in range(len(cur)):
            if passes > 1 and len(steps) > DG_MAX_STEPS:
                return None
            for _ in range(DG_ROUNDS):
                if not sums_ok(r, cur[k][1]):
                    break
                got = _dg_sum_step(r, cur[k])
                if got is None and passes > 1:
                    got = _dg_bit_step(r, cur[k])
                if got is None:
                    break
                steps += [("op", k, o) for o in got[0]]
                cur[k] = got[1]
                moved = True
        steps.append(("nf",))
        cur = list(nf_ex(fl, cur))
        if not moved:
            break
    if passes > 1:
        cur = _dg_free(fl, r, cur, steps)
        if len(steps) > DG_MAX_STEPS:
            return None
    for k in range(len(cur)):
        for _ in range(DG_ROUNDS):
            if not sums_ok(r, cur[k][1]):
                break
            got2 = _dg_split_step(r, cur[k])
            if got2 is None:
                break
            steps.append(("op", k, got2[0]))
            cur[k] = got2[1]
    steps.append(("nf",))
    cur = list(nf_ex(fl, cur))
    for k in range(len(cur)):
        t = cur[k]
        if not sums_ok(r, t[1]):
            continue
        for j, f in enumerate(t[2]):
            for i in _syms(t):
                if any(dvar(i) in m for m, _ in f[1]) and dm_dvd(unit_d(i), f[0]):
                    got3 = op_impl(j, i, cur[k])
                    if got3 is not None:
                        steps.append(("op", k, ("impl", j, i)))
                        cur[k] = got3
    steps.append(("nf",))
    if passes > 1:
        cur = list(nf_ex(fl, cur))
        for k in range(len(cur)):
            got4 = _dg_rad_step(cur[k]) if sums_ok(r, cur[k][1]) else None
            if got4 is not None:
                steps.append(("op", k, got4[0]))
                cur[k] = got4[1]
        if cur:
            steps.append(("nf",))
    if not steps or dg_run(fl, r, steps, e) != ():
        return None
    return tuple(r), tuple(steps)


def dg_ranges(
    labs: Mapping[int, int], dt: Callable[[int], DMon], ix: Sequence[int], bnd: Sequence[int]
) -> tuple[tuple[int, DMon], ...]:
    """The boundary labels ``labOKD`` accepts, each with its dimension."""
    out = []
    for lab in bnd:
        i = labs.get(lab, 0)
        if i in ix and lab < DV0:
            out.append((lab, dt(i)))
    return tuple(out)


def _lean_arg(a: Any) -> str:
    if isinstance(a, tuple):
        return f"({_lean_ip(a)} : IPoly)"
    return f"({a})" if a < 0 else str(a)


def _lean_dgop(o: DgOp) -> str:
    args = " ".join(_lean_arg(a) for a in o[1:])
    return f"DgOp.{o[0]} {args}"


def _lean_step(s: DgStep) -> str:
    if s[0] == "nf":
        return "DgStep.nf"
    if s[0] in ("split", "phsplit", "bsum"):
        return f"DgStep.{s[0]} {s[1]} {_lean_arg(s[2])}"
    return f"DgStep.op {s[1]} ({_lean_dgop(s[2])})"


DG_CHUNK = 32


def _dg_chunks(steps: Sequence[DgStep]) -> list[list[DgStep]]:
    """The steps in runs of ``DG_CHUNK``."""
    return [list(steps[i : i + DG_CHUNK]) for i in range(0, len(steps), DG_CHUNK)] or [[]]


def _lean_dg(dc: DgCert) -> tuple[str, str]:
    """The labels' ranges and the steps of a step certificate, as list literals."""
    labs = ", ".join(f"({x}, ({_lean_dm(m)} : DMon))" for x, m in dc[0])
    steps = ", ".join(_lean_step(s) for s in dc[1])
    return f"[{labs}]", f"[{steps}]"


# networks


def sum_l(ls: Sequence[int]) -> IPoly:
    acc: IPoly = ()
    for x in reversed(ls):
        acc = ip_add(acc, ip_v(x))
    return acc


def z_legs(d: DMon, s: int, ls: Sequence[int]) -> tuple[Fac, ...]:
    return tuple((d, ip_sub(ip_v(x), ip_v(s))) for x in ls)


def spider(
    k: CMon,
    d: DMon,
    s: int,
    pt: Sequence[tuple[int, CMon]],
    ds: tuple[Fac, ...],
    ps: tuple[Fac, ...],
) -> list[STm]:
    out: list[STm] = [(k, ((s, d),), ds, ps)]
    for j, a in pt:
        delta = (d, ip_sub(ip_v(s), ip_c(j)))
        out.append((cm_mul(k, a), ((s, d),), (delta,) + ds, ps))
        out.append((cm_mul(k, of_q(-1)), ((s, d),), (delta,) + ds, ps))
    return out


def w_zeros(d: DMon, os: Sequence[int]) -> tuple[Fac, ...]:
    return tuple((d, ip_v(o)) for o in os)


def w_s(d: DMon, i: int, acc: tuple[Fac, ...], os: Sequence[int]) -> list[STm]:
    out: list[STm] = []
    for p, o in enumerate(os):
        out.append(
            (of_q(1), (), acc + ((d, ip_sub(ip_v(o), ip_v(i))),) + w_zeros(d, os[p + 1 :]), ())
        )
        acc = acc + ((d, ip_v(o)),)
    return out


class PhRow(list):  # type: ignore[type-arg]
    """A phase vector's stored entries, with its rule ``(DMon, coefficients)`` or None."""

    rule: tuple[DMon, tuple[int, ...]] | None = None


def r_poly(s: int, cs: Sequence[int]) -> IPoly:
    """``rPoly``."""
    out: IPoly = ()
    for c in reversed(cs):
        out = ip_add(ip_c(c), ip_mul(ip_v(s), out))
    return out


def r_f(s: int, rule: tuple[DMon, tuple[int, ...]] | None) -> tuple[Fac, ...]:
    """``rF``."""
    if rule is None or not rule[1]:
        return ()
    return ((rule[0], r_poly(s, rule[1])),)


CP_MARK: DMon = (0, ())
"""The modulus of a rule marking a compact table (``cpData``)."""
CP_BASE = 3000000
"""``cpX s = CP_BASE + 2 s``."""

CpData = tuple[int, int, int, int]
CP_ROW_MIN = 256
"""The fewest entries of a compact table stored as ``cpRow`` instead of entry by entry."""


def cp_data(r: tuple[DMon, tuple[int, ...]] | None) -> CpData | None:
    """``cpData``: kind, modulus, coefficient and digit range of a marking rule."""
    if r is None or r[0] != CP_MARK or len(r[1]) != 4:
        return None
    k, m, c, d = r[1]
    return max(k, 0), max(m, 0), c, max(d, 0)


class CpRow(Sequence[Any]):
    """``cpRow`` entries ``(j, phC, value)`` (``(j, phC)`` when ``pairs``), generated on
    iteration from ``big_d`` and ``q``."""

    rule: tuple[DMon, tuple[int, ...]] | None = None

    def __init__(self, big_d: int, q: CpData, pairs: bool = False) -> None:
        self.big_d, self.q, self.pairs = big_d, q, pairs
        self._len: int | None = None
        self._res: dict[int, tuple[CMon, sp.Expr]] = {}

    def __iter__(self) -> Iterator[Any]:
        m, res = self.q[1], self._res
        for j in range(self.big_d):
            n = cp_num(self.q, j)
            if _emod(n, m):
                r = n % m
                got = res.get(r)
                if got is None:
                    got = res[r] = (ph_c(Fraction(r, m), ()), sp.Rational(r, m))
                yield (j, got[0]) if self.pairs else (j, *got)

    def __len__(self) -> int:
        if self._len is None:
            self._len = sum(1 for _ in self)
        return self._len

    def __bool__(self) -> bool:
        return any(True for _ in self)

    def __getitem__(self, i: Any) -> Any:
        return list(self)[i]

    def __eq__(self, other: object) -> bool:
        return list(self) == list(other) if isinstance(other, Sequence) else NotImplemented

    __hash__ = None  # type: ignore[assignment]


def cp_row(big_d: int, q: CpData) -> CpRow:
    """``cpRow``: the entries off multiples of the modulus, each phase with its value reduced
    mod 1."""
    return CpRow(big_d, q)


def cp_text(big_d: int, q: CpData) -> str:
    """``cpNum q k % M`` below ``big_d``, else ``0``, as a Lean integer in ``k``."""
    c, m, d = q[2], q[1], q[3]
    num = "(k : ℤ)" if q[0] == 1 else f"((k / {d} : ℕ) : ℤ) * ((k % {d} : ℕ) : ℤ)"
    return f"if k < {big_d} then ({c} : ℤ) * {num} % {m} else 0"


def cp_num(q: CpData, j: int) -> int:
    """``cpNum``."""
    if q[0] == 1:
        return q[2] * j
    d = q[3]
    return q[2] * (j // d if d else 0) * (j % d if d else j)


def pt_ok(lst: Sequence[int], c: int, pt: Sequence[tuple[int, CMon]]) -> bool:
    """``ptOK``."""
    keys = {j for j, _ in pt}
    if c <= 0 or len(keys) != len(pt):
        return False
    if not all(m == ph_c(Fraction(lst[j] if j < len(lst) else 0, c), ()) for j, m in pt):
        return False
    return all(_emod(v, c) == 0 or i in keys for i, v in enumerate(lst))


def _nz_run(e: int, n: int, m: int) -> int:
    """The number of ``b < n`` with ``e * b`` not a multiple of ``m``."""
    p = m // math.gcd(e % m, m)
    return n - (n + p - 1) // p


def cp_nonzero(big_d: int, q: CpData) -> int:
    """The number of ``j < big_d`` with ``cpNum q j`` not a multiple of the modulus, counted
    per residue of the coefficient's factor modulo the modulus."""
    kind, m, c, d = q
    if kind == 1:
        return _nz_run(c, big_d, m)
    if not d:
        return 0
    blocks, tail = divmod(big_d, d)
    total = _nz_run(c * blocks, tail, m)
    for r in range(min(blocks, m)):
        total += ((blocks - r + m - 1) // m) * _nz_run(c * r, d, m)
    return total


def pt_ok_cp(big_d: int, q: CpData, pt: Sequence[Sequence[Any]]) -> bool:
    """``ptOK ((List.range big_d).map (cpNum q)) q.2.1 pt``, from the table's entries and
    :func:`cp_nonzero`."""
    m = q[1]
    if m <= 0:
        return False
    prev = -1
    for e in pt:
        if e[0] <= prev:
            if len({e[0] for e in pt}) != len(pt):
                return False
            break
        prev = e[0]
    hit = 0
    for e in pt:
        j, mon = e[0], e[1]
        v = cp_num(q, j) if j < big_d else 0
        if mon != ph_c(Fraction(v, m), ()):
            return False
        hit += j < big_d and _emod(v, m) != 0
    return hit == cp_nonzero(big_d, q)


def cp_terms(
    k: CMon, d: DMon, s: int, q: CpData, ds: tuple[Fac, ...], ps: tuple[Fac, ...]
) -> list[STm]:
    """``cpTerms``."""
    if q[0] == 1:
        return [(k, ((s, d),), ds, ps + (((q[1], ()), ip_smul(q[2], ip_v(s))),))]
    x, y = CP_BASE + 2 * s, CP_BASE + 2 * s + 1
    delta = (d, ip_sub(ip_sub(ip_v(s), ip_smul(q[3], ip_v(x))), ip_v(y)))
    phase = ((q[1], ()), ip_smul(q[2], ip_mul(ip_v(x), ip_v(y))))
    return [(k, ((s, d), (x, (q[3], ())), (y, (q[3], ()))), ds + (delta,), ps + (phase,))]


def cp_n(q: CpData) -> int:
    """``cpN``."""
    return q[3] if q[0] == 1 else q[3] * q[3]


def cp_chk(d: DMon, q: CpData, s: int, ds: tuple[Fac, ...], ps: tuple[Fac, ...]) -> bool:
    """``cpChk``."""
    if not (dm_const(d) and d[0] > 0 and q[1] > 0 and cp_n(q) == d[0]):
        return False
    if q[0] == 1:
        return True
    x = CP_BASE + 2 * s
    return not any(fac_has(x, f) or fac_has(x + 1, f) for f in (*ds, *ps))


def spider_c(
    k: CMon,
    d: DMon,
    s: int,
    pt: Sequence[tuple[int, CMon]],
    r: tuple[DMon, tuple[int, ...]] | None,
    ds: tuple[Fac, ...],
    ps: tuple[Fac, ...],
) -> list[STm]:
    """``spiderC``."""
    q = cp_data(r)
    if q is not None and cp_chk(d, q, s, ds, ps):
        return cp_terms(k, d, s, q, ds, ps)
    return spider(k, d, s, pt, ds, ps + r_f(s, r))


def tr_node(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    s: int,
    kind: Any,
    os: Sequence[int],
    is_: Sequence[int],
    dim: int,
    ph: int,
) -> list[STm] | None:
    d = dt(dim)
    if not isinstance(kind, str):
        return zp_term(d, kind[3], (*os, *is_)) if kind[0] == "ZP" else None
    rule = getattr(pt(ph), "rule", None)
    if kind == "Z":
        return spider_c(of_q(1), d, s, pt(ph), rule, z_legs(d, s, (*os, *is_)), ())
    if kind == "X":
        poly = ip_mul(ip_v(s), ip_sub(sum_l(os), sum_l(is_)))
        return spider_c(rt_d(d, -(len(os) + len(is_))), d, s, pt(ph), rule, (), ((d, poly),))
    if kind == "F" and len(os) == 1 and len(is_) == 1:
        return [(rt_d(d, -1), (), (), ((d, ip_mul(ip_v(os[0]), ip_v(is_[0]))),))]
    if kind == "T" and len(os) == 1 and len(is_) == 1:
        o, i = os[0], is_[0]
        return [
            (of_q(1), (), ((d, ip_v(o)),), ()),
            (of_q(1), (), ((d, ip_sub(ip_v(o), ip_v(i))),), ()),
            (of_q(-1), (), ((d, ip_v(o)), (d, ip_v(i))), ()),
        ]
    if kind == "Ti" and len(os) == 1 and len(is_) == 1:
        o, i = os[0], is_[0]
        return [
            (of_q(1), (), ((d, ip_sub(ip_v(o), ip_v(i))),), ()),
            (of_q(-1), (), ((d, ip_v(o)),), ()),
            (of_q(1), (), ((d, ip_v(o)), (d, ip_v(i))), ()),
        ]
    if kind == "W" and len(is_) == 1:
        i = is_[0]
        return w_s(d, i, (), os) + [(of_q(1 - len(os)), (), ((d, ip_v(i)),) + w_zeros(d, os), ())]
    if kind == "I" and len(os) == 1 and len(is_) == 1:
        return [(of_q(1), (), ((d, ip_sub(ip_v(os[0]), ip_v(is_[0]))),), ())]
    if (BS_NODES or _BS_ON) and kind == "B" and len(os) == 1 and len(is_) == 2:
        return bs_term(d, dt(ph), os[0], is_[0], is_[1], s)
    if (BS_NODES or _BS_ON) and kind == "S" and len(os) == 2 and len(is_) == 1:
        return bs_term(d, dt(ph), is_[0], os[0], os[1], s)
    return None


def zp_term(d: DMon, c: int, legs: Sequence[int]) -> list[STm] | None:
    """``zpTerm``."""
    if len(legs) != 2:
        return None
    return [(of_q(1), (), (), ((d, ip_mul(ip_c(c), ip_mul(ip_v(legs[0]), ip_v(legs[1])))),))]


def bs_term(ds: DMon, dt_: DMon, k: int, a: int, b: int, s: int) -> list[STm] | None:
    """``bsTerm``."""
    if dt_[1]:
        st = dm_mul(ds, dt_)
        return [
            (
                rt_d(st, -2),
                ((s, st),),
                (),
                (
                    (st, ip_mul(ip_v(s), ip_sub(ip_v(k), ip_v(b)))),
                    (ds, ip_mul(ip_c(-1), ip_mul(ip_v(s), ip_v(a)))),
                ),
            )
        ]
    poly = ip_sub(ip_sub(ip_v(k), ip_mul(ip_c(dt_[0]), ip_v(a))), ip_v(b))
    return [(of_q(1), (), ((dm_mul(ds, dt_), poly),), ())]


def leg_dms(
    dt: Callable[[int], DMon], kind: Any, os: Sequence[int], is_: Sequence[int], dim: int, ph: int
) -> list[DMon]:
    """``legDMs``."""
    if not isinstance(kind, str) and kind[0] == "ZP":
        return [dt(kind[1]), dt(kind[2])]
    if kind == "B" and len(os) == 1 and len(is_) == 2:
        return [dm_mul(dt(dim), dt(ph)), dt(dim), dt(ph)]
    if kind == "S" and len(os) == 2 and len(is_) == 1:
        return [dt(dim), dt(ph), dm_mul(dt(dim), dt(ph))]
    return [dt(dim)] * (len(os) + len(is_))


def ex_mul(a: Sequence[STm], b: Sequence[STm]) -> list[STm]:
    return [tm_mul(s, t) for s in a for t in b]


def ex_mul_ok(a: Sequence[STm], b: Sequence[STm]) -> bool:
    return all(mul_ok(s, t) for s in a for t in b)


def _first_met(
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    pre: Sequence[int] = (),
) -> dict[int, list[int]]:
    """Node index to the labels of ``internal``, in order, first met at that node after
    ``pre``."""
    seen: dict[int, int] = dict.fromkeys(pre, -1)
    for k, node in enumerate(nodes):
        for lab in (*node[1], *node[2]):
            seen.setdefault(lab, k)
    opens: dict[int, list[int]] = {}
    for lab in internal:
        k0 = seen.get(lab, -1)
        if k0 >= 0:
            opens.setdefault(k0, []).append(lab)
    return opens


StepMemo = dict[Any, tuple[list["STm"], list["STm"], list["STm | None"]]]
STEP_KEEP = 16
"""The most products a step may have for its normal forms to be kept."""
_ONE_EX: list[STm] = [(of_q(1), (), (), ())]


def _tr_step(
    fl: Sequence[int],
    a: Sequence[STm],
    first: tuple[tuple[int, DMon], ...],
    b: list[STm],
    memo: StepMemo | None,
) -> tuple[list[STm], list[STm | None]] | None:
    """The normalised product of a node's terms ``a`` and the tail's ``b`` with the labels
    ``first`` summed, and the normal form of each of its terms; kept in ``memo`` by the
    identity of ``b`` up to ``STEP_KEEP`` terms."""
    key = (tuple(fl), first, tuple(a), id(b))
    if memo is not None and key in memo:
        return memo[key][1:]
    if not ex_mul_ok(a, b):
        return None
    norms = [_norm_cached(key[0], (t[0], first + t[1], t[2], t[3])) for t in ex_mul(a, b)]
    out = list(_nf_sum(norms))
    if memo is not None and len(norms) <= STEP_KEEP:
        memo[key] = (b, out, norms)
    return out, norms


def tr_nodes(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    internal: Sequence[int],
    pre: tuple[int, ...],
    i: int,
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    budget: list[int] | None = None,
    memo: StepMemo | None = None,
) -> list[STm] | None:
    """``trNodesB``, iterated from the last node; :class:`NetUnsupported` once the terms
    normalised, less one a step, exceed ``budget[0]``; each step through :func:`_tr_step`
    with ``memo``."""
    steps = [tr_node(dt, pt, OFF + i + k, *node) for k, node in enumerate(nodes)]
    opens = _first_met(nodes, internal, pre)
    b = _ONE_EX
    for k in range(len(steps) - 1, -1, -1):
        a = steps[k]
        if a is None:
            return None
        if budget is not None:
            budget[0] -= max(len(a) * len(b) - 1, 0)
            if budget[0] < 0:
                raise NetUnsupported(f"the normaliser's expansion exceeds {NORM_TERMS} terms")
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
        got = _tr_step(fl, a, first, b, memo)
        if got is None:
            return None
        b = got[0]
    return b


def tr_nodes_full(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    i: int,
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
) -> list[STm] | None:
    """``trNodesF``, iterated from the last node."""
    parts = [tr_node(dt, pt, OFF + i + k, *node) for k, node in enumerate(nodes)]
    b: list[STm] | None = [(of_q(1), (), (), ())]
    for a in reversed(parts):
        if a is None or b is None or not ex_mul_ok(a, b):
            return None
        b = ex_mul(a, b)
    return b


def tr_net_full(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
) -> list[STm] | None:
    """``trNetF``."""
    e = tr_nodes_full(dt, pt, 0, nodes)
    if e is None:
        return None
    sums = tuple((lab, lab_dm(dt, labs, lab)) for lab in internal)
    return [(t[0], sums + t[1], t[2], t[3]) for t in e]


def tr_net_id(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
) -> list[STm] | None:
    """``trNetG`` with the identity normaliser: each node's terms times the tail's, the labels
    first met at the node summed there."""
    opens = _first_met(nodes, internal)
    b: list[STm] = [(of_q(1), (), (), ())]
    for k in range(len(nodes) - 1, -1, -1):
        node = nodes[k]
        a = tr_node(dt, pt, OFF + k, *node)
        if a is None or not ex_mul_ok(a, b):
            return None
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
        b = [(t[0], first + t[1], t[2], t[3]) for t in ex_mul(a, b)]
    used = {lab for n in nodes for lab in (*n[1], *n[2])}
    sums = tuple((lab, lab_dm(dt, labs, lab)) for lab in internal if lab not in used)
    return [(t[0], sums + t[1], t[2], t[3]) for t in b]


Node = tuple[str, Sequence[int], Sequence[int], int, int]


def fold_bzs(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    n1: Node,
    n2: Node,
    n3: Node,
) -> tuple[STm, int, int] | None:
    """``foldBZS``: the term ``[d ∣ a' - a] [d ∣ b' - b] ω_M^(c a b)`` of ``B (a, b) → k``,
    ``Z k → k'`` with a compact table of kind 2 on ``d²`` and ``S k' → (a', b')``, with ``k``,
    ``k'``."""
    if not (len(n1[1]) == 1 and len(n1[2]) == 2 and len(n2[1]) == 1 and len(n2[2]) == 1):
        return None
    if not (len(n3[1]) == 2 and len(n3[2]) == 1):
        return None
    q = cp_data(getattr(pt(n2[4]), "rule", None))
    if q is None:
        return None
    (k,), (a, b), (k1,), (k2,), (a1, b1), (k3,) = n1[1], n1[2], n2[1], n2[2], n3[1], n3[2]
    d, big = dt(n1[3]), dt(n2[3])
    labels = [k, k1, a, b, a1, b1]
    if not (
        (n1[0], n2[0], n3[0]) == ("B", "Z", "S")
        and k2 == k
        and k3 == k1
        and len(set(labels)) == len(labels)
        and dt(n1[4]) == d
        and dt(n3[3]) == d
        and dt(n3[4]) == d
        and dm_const(d)
        and dm_const(big)
        and big[0] == d[0] * d[0]
        and q[0] == 2
        and q[3] == d[0]
        and q[1] > 0
    ):
        return None
    dels = ((d, ip_sub(ip_v(a1), ip_v(a))), (d, ip_sub(ip_v(b1), ip_v(b))))
    phs = (((q[1], ()), ip_smul(q[2], ip_mul(ip_v(a), ip_v(b)))),)
    return (of_q(1), (), dels, phs), k, k1


def fold_steps(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    nodes: Sequence[Node],
    internal: Sequence[int],
) -> list[tuple[int, int, tuple[STm, int, int] | None]]:
    """``trNodesK``'s steps from the first node: start, nodes taken, the folded block or None
    for one node."""
    first: dict[int, int] = {}
    last: dict[int, int] = {}
    for j, n in enumerate(nodes):
        for lab in (*n[1], *n[2]):
            first.setdefault(lab, j)
            last[lab] = j
    times = Counter(internal)
    out: list[tuple[int, int, tuple[STm, int, int] | None]] = []
    i = 0
    while i < len(nodes):
        got = None
        if i + 2 < len(nodes):
            got = fold_bzs(dt, pt, nodes[i], nodes[i + 1], nodes[i + 2])
            if got is not None and not all(
                first[k] >= i and last[k] <= i + 2 and times[k] == 1 for k in got[1:]
            ):
                got = None
        span = 1 if got is None else 3
        out.append((i, span, got))
        i += span
    return out


def k_terms(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[Node],
    internal: Sequence[int],
) -> dict[int, list[STm]] | None:
    """``trNodesK`` from the start of each step of :func:`fold_steps` and from the end, by its
    first node."""
    opens = _first_met(nodes, internal)
    at = {lab: j for j, lab in enumerate(internal)}
    b: list[STm] = [(of_q(1), (), (), ())]
    out = {len(nodes): b}
    for i, span, got in reversed(fold_steps(dt, pt, nodes, internal)):
        a = tr_node(dt, pt, OFF + i, *nodes[i]) if got is None else [got[0]]
        if a is None or not ex_mul_ok(a, b):
            return None
        met = {lab for j in range(i, i + span) for lab in opens.get(j, ())}
        if got is not None:
            met -= {got[1], got[2]}
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in sorted(met, key=at.__getitem__))
        b = [(t[0], first + t[1], t[2], t[3]) for t in ex_mul(a, b)]
        out[i] = b
    return out


def tr_net_k(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[Node],
    internal: Sequence[int],
) -> list[STm] | None:
    """``trNetK``: :func:`tr_net_id` with each block of :func:`fold_steps` one term."""
    got = k_terms(dt, pt, labs, nodes, internal)
    if got is None:
        return None
    used = {lab for n in nodes for lab in (*n[1], *n[2])}
    sums = tuple((lab, lab_dm(dt, labs, lab)) for lab in internal if lab not in used)
    return [(t[0], sums + t[1], t[2], t[3]) for t in got[0]]


def fold_marks(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    nodes: Sequence[Node],
    internal: Sequence[int],
    block: int,
) -> list[int]:
    """Ends of blocks of about ``block`` nodes at which no three nodes across the end fold,
    from 0 to the length; without inner ends when a single node starts three that fold."""
    m = len(nodes)
    single = [i for i, _, got in fold_steps(dt, pt, nodes, internal) if got is None]
    if any(i + 2 < m and fold_bzs(dt, pt, *nodes[i : i + 3]) is not None for i in single):
        return [0, m]
    marks = [0]
    for i, _, _ in fold_steps(dt, pt, nodes, internal):
        if i - marks[-1] >= block:
            marks.append(i)
    return [*marks, m] if m else [0]


def lab_dm(dt: Callable[[int], DMon], labs: dict[int, int], lab: int) -> DMon:
    return dt(labs.get(lab, 0))


def _product_terms(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    nodes: Sequence[Node],
    internal: Sequence[int],
) -> int:
    """The term count of :func:`tr_net_id` on ``nodes``, of :func:`tr_net_k` under ``_FOLD``: the
    product of each node's count, a folded block counting one."""
    if not _FOLD:
        return _full_terms(dt, pt, nodes)
    steps = fold_steps(dt, pt, nodes, internal)
    return _full_terms(dt, pt, [nodes[i] for i, _, got in steps if got is None])


def tr_net(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    memo: StepMemo | None = None,
) -> list[STm] | None:
    e = tr_nodes(fl, dt, pt, labs, internal, (), 0, nodes, [NORM_TERMS], memo)
    if e is None:
        return None
    used = {lab for n in nodes for lab in (*n[1], *n[2])}
    sums = tuple((lab, lab_dm(dt, labs, lab)) for lab in internal if lab not in used)
    return [(t[0], sums + t[1], t[2], t[3]) for t in e]


def node_chk(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    dim: int,
    ph: int,
) -> bool:
    d = dt(dim)
    bound = dm_den(d, lambda i: flv(fl, i))
    q = cp_data(getattr(pt(ph), "rule", None))
    if q is not None:
        return d[0] != 0 and cp_n(q) <= bound
    return d[0] != 0 and all(j < bound for j, _ in pt(ph))


def net_chk(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    ix: Sequence[int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    bnd: Sequence[int],
) -> bool:
    for kind, os, is_, dim, ph in nodes:
        if not node_chk(fl, dt, pt, dim, ph) or dim not in ix:
            return False
        if kind in ("B", "S") and ph not in ix:
            return False
        for lab in (*os, *is_):
            if not (lab < OFF and (lab in bnd or lab in internal) and labs.get(lab, 0) in ix):
                return False
        for lab, dm in zip((*os, *is_), leg_dms(dt, kind, os, is_, dim, ph), strict=False):
            if lab_dm(dt, labs, lab) != dm:
                return False
    return all(labs.get(lab, 0) in ix for lab in internal)


def ex_neg(e: Sequence[STm]) -> list[STm]:
    return [with_q(t, -t[0][0]) for t in e]


def ex_const(e: Sequence[STm]) -> bool:
    return all(not t[1] and not t[2] and not tm_vars(t) for t in e)


def _full_terms(
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
) -> int:
    """The term count of ``tr_nodes_full`` on ``nodes``: the product of each node's count."""
    total = 1
    for i, node in enumerate(nodes):
        terms = tr_node(dt, pt, OFF + i, *node)
        total *= 0 if terms is None else len(terms)
    return total


def sym_check(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    ix: Sequence[int],
    n0: Any,
    n1: Any,
    s0: Sequence[STm],
    s1: Sequence[STm],
    fz: list[tuple[int, FZCert]] | None = None,
    rg: list[RgCert] | None = None,
    rx: list[RxCert] | None = None,
    dg: list[DgCert] | None = None,
    memo: StepMemo | None = None,
) -> bool:
    """``symCheck``; a network is ``(nodes, internal, boundary)``. With ``fz``, a sum-free
    residual whose characters vanish (:func:`fz_cert`) also passes (``symCheckF``), its
    modulus and certificate appended to ``fz``; with ``rg``, failing that, a residual
    vanishing on the labels' ranges (:func:`rg_cert`, ``symCheckR``), its certificate
    appended to ``rg``; with ``rx``, failing that, a residual cancelling under the labels'
    ranges (:func:`rx_cert`), its labels and rounds appended to ``rx``; with ``dg``, failing
    those, a difference the steps of :func:`dg_cert` cancel (``symCheckD``), its certificate
    appended to ``dg``. ``memo`` keeps the steps of :func:`tr_net`."""
    if sorted(n0[2]) != sorted(n1[2]):
        return False
    if not (BS_NODES or _BS_ON) and any(n[0] in ("B", "S") for n in (*n0[0], *n1[0])):
        return False
    if not (net_chk(fl, dt, pt, labs, ix, *n0) and net_chk(fl, dt, pt, labs, ix, *n1)):
        return False
    if not (ex_const(s0) and ex_const(s1)):
        return False
    if rx is not None:
        if max(_product_terms(dt, pt, n[0], n[1]) for n in (n0, n1)) > NORM_TERMS:
            return False
        trx = tr_net_k if _FOLD else tr_net_id
        a0 = trx(dt, pt, labs, n0[0], n0[1])
        a1 = trx(dt, pt, labs, n1[0], n1[1])
        neg = ex_neg(s1)
        if a0 is None or a1 is None or not (ex_mul_ok(s0, a0) and ex_mul_ok(neg, a1)):
            return False
        cert = rx_cert_k if _FOLD else rx_cert
        got_x = cert(fl, ex_mul(s0, a0) + ex_mul(neg, a1), lab_ranges(labs, dt, ix, n0[2]))
        if got_x is None:
            return False
        rx.append(got_x)
        return True
    tr_b = functools.partial(tr_net, memo=memo)
    for tr in (tr_b, tr_net_full):
        if tr is tr_net_full and max(_full_terms(dt, pt, n[0]) for n in (n0, n1)) > FULL_TERMS:
            continue
        try:
            e0 = tr(fl, dt, pt, labs, n0[0], n0[1])
            e1 = tr(fl, dt, pt, labs, n1[0], n1[1])
        except NetUnsupported:
            if tr is tr_net_full:
                raise
            continue
        if e0 is None or e1 is None:
            continue
        neg = ex_neg(s1)
        if not (ex_mul_ok(s0, e0) and ex_mul_ok(neg, e1)):
            continue
        rest = nf_ex(fl, ex_mul(s0, e0) + ex_mul(neg, e1))
        if not rest:
            return True
        if fz is not None:
            got = fz_cert(rest)
            if got is not None:
                fz.append(got)
                return True
        if rg is not None:
            got_r = rg_cert(rest, lab_ranges(labs, dt, ix, n0[2]))
            if got_r is not None:
                rg.append(got_r)
                return True
        if dg is not None and tr is tr_b:
            got_d = dg_cert(fl, ex_mul(s0, e0) + ex_mul(neg, e1), dg_ranges(labs, dt, ix, n0[2]))
            if got_d is not None:
                dg.append(got_d)
                return True
    return False


def tr_steps(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    memo: StepMemo | None = None,
) -> tuple[list[list[STm]], list[list[STm | None] | None]] | None:
    """``trNodesB`` on every suffix of ``nodes``: entry ``k`` the expression of ``nodes[k:]``
    after the labels of ``nodes[:k]``; and the normal form of each term of step ``k``, None
    past ``STEP_KEEP`` terms."""
    opens = _first_met(nodes, internal)
    b = _ONE_EX
    out = [b]
    norms: list[list[STm | None] | None] = []
    for k in range(len(nodes) - 1, -1, -1):
        node = nodes[k]
        a = tr_node(dt, pt, OFF + k, *node)
        if a is None:
            return None
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
        got = _tr_step(fl, a, first, b, memo)
        if got is None:
            return None
        b = got[0]
        out.append(b)
        norms.append(got[1] if len(got[1]) <= STEP_KEEP else None)
    out.reverse()
    norms.reverse()
    return out, norms


def step_factors(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    limit: int,
    memo: StepMemo,
) -> int:
    """The distinct factors in the expressions of :func:`tr_steps` at every ``BLOCK_MAX``-th
    node, counted up to the first count over ``limit``, a step of ``BLOCK_TERMS`` terms or a
    step without expression."""
    opens = _first_met(nodes, internal)
    b = _ONE_EX
    seen: set[Fac] = set()
    for k in range(len(nodes) - 1, -1, -1):
        a = tr_node(dt, pt, OFF + k, *nodes[k])
        if a is None or len(a) * len(b) >= BLOCK_TERMS:
            break
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
        got = _tr_step(fl, a, first, b, memo)
        if got is None:
            break
        b = got[0]
        if k % BLOCK_MAX == 0:
            for t in b:
                seen.update(t[2], t[3])
            if len(seen) > limit:
                break
    return len(seen)


def canon_hint(t: STm) -> int:
    """The hint ``canonTmH`` takes for ``t``: the mask of the pivot steps that change a
    factor."""
    r = ren_list(t, 0, bvs(t))
    return piv_pass(r[2], r[3])[2]


def elim_choice(
    t: STm, occ: tuple[dict[int, list[int]], set[int]] | None = None
) -> tuple[STm, tuple[int, int, int]] | None:
    """``elim_step`` with its choice as ``elimStepH`` reads it: sum index, rule (0 unused,
    1 delta, 2 characters, 3 gcd, 4 split) and delta index. Only the deltas reading a variable
    are tried for it (a delta without it pins, divides and splits nothing). ``occ`` is
    :func:`_occ` of ``t`` when known."""
    dd, pp = occ or _occ(t)
    names = [y for y, _ in t[1]]
    counts = Counter(names)
    ds, ps = t[2], t[3]
    pm: dict[int, list[DMon]] | None = None
    for i, (x, d) in enumerate(t[1]):
        if counts[x] > 1:
            continue
        js = dd.get(x, [])
        e, r, j = None, 0, 0
        if not js and x not in pp:
            e = elim_unused(x, d, ds, ps)
        if e is None:
            mods = [ds[k][0] for k in js]
            if x in pp:
                if pm is None:
                    pm = {}
                    for g in ps:
                        for v in ip_varset(g[1]):
                            pm.setdefault(v, []).append(g[0])
                mods += pm.get(x, [])
            for j in js:
                fm = ds[j][0]
                if not all(dm_dvd(m, fm) for m in mods):
                    continue
                e = elim_delta1(x, d, ds[:j], ds[j], ds[j + 1 :], ps)
                if e is not None:
                    r = 1
                    break
        if e is None and not js:
            e, r, j = elim_char(x, d, ds, ps), 2, 0
        if e is None and len(js) == 1 and x not in pp:
            j = js[0]
            e = elim_gcd1(x, d, ds[:j], ds[j], ds[j + 1 :], ps)
            r = 3
        if e is not None:
            return (cm_mul(t[0], e[0]), t[1][:i] + t[1][i + 1 :], e[1], e[2]), (i, r, j)
    return _split_choice(t)


def _split_choice(t: STm) -> tuple[STm, tuple[int, int, int]] | None:
    """Rule 4 of :func:`elim_choice`."""
    ds = t[2]
    for j, f in enumerate(ds):
        vs = ip_varset(f[1])
        for i, (y, d) in enumerate(t[1]):
            if y not in vs:
                continue
            got = split_del(t[1], y, d, f)
            if got is not None:
                return (t[0], t[1], (*ds[:j], got[0], got[1], *ds[j + 1 :]), t[3]), (i, 4, j)
    return None


def _elim_choice_ix(
    t: STm, ix: _XIdx, dpos: Mapping[int, int], ppos: Mapping[int, int]
) -> tuple[STm, tuple[int, int, int]] | None:
    """:func:`elim_choice` reading the deltas and roots of unity of each variable from ``ix``,
    skipping the variables whose rules 0 to 3 failed and whose factors and sum are unchanged."""
    names = [y for y, _ in t[1]]
    counts = Counter(names)
    ds, ps = t[2], t[3]
    for i, (x, d) in enumerate(t[1]):
        if counts[x] > 1 or ix.elim.get(x) is False:
            continue
        js = sorted(dpos[g] for g in ix.dvar.get(x, ()))
        pj = sorted(ppos[g] for g in ix.pvar.get(x, ()))
        e: Any = None
        r, j = 0, 0
        if not js and not pj and d[0] != 0:
            e = (rt_d(d, 2), ds, ps)
        if e is None:
            mods = [ds[k][0] for k in js] + [ps[k][0] for k in pj]
            for j in js:
                fm = ds[j][0]
                if not all(dm_dvd(m, fm) for m in mods):
                    continue
                e = _delta_ix(x, d, j, ds, ps, js, pj)
                if e is not None:
                    r = 1
                    break
        if e is None and not js:
            r, j = 2, 0
            if d[0] != 0:
                cd = char_data(x, d, tuple(ps[k] for k in pj))
                if cd is not None:
                    drop = set(pj)
                    e = (
                        rt_d(d, 2),
                        ds + ((d, cd[0]),),
                        tuple(f for k, f in enumerate(ps) if k not in drop) + ((d, cd[1]),),
                    )
        if e is None and len(js) == 1 and not pj:
            j = js[0]
            r = 3
            g = elim_gcd1(x, d, (), ds[j], (), ())
            if g is not None:
                e = (g[0], ds[:j] + ds[j + 1 :], ps)
        if e is not None:
            return (cm_mul(t[0], e[0]), t[1][:i] + t[1][i + 1 :], e[1], e[2]), (i, r, j)
        ix.elim[x] = False
    return _split_choice(t)


def _delta_ix(
    x: int,
    d: DMon,
    j: int,
    ds: tuple[Fac, ...],
    ps: tuple[Fac, ...],
    js: Sequence[int],
    pj: Sequence[int],
) -> tuple[CMon, tuple[Fac, ...], tuple[Fac, ...]] | None:
    """:func:`elim_delta1` at ``ds[j]``, given the positions ``js`` of the deltas and ``pj`` of
    the roots of unity reading ``x``."""
    f = ds[j]
    lin = ip_lin(x, f[1])
    if lin is None:
        return None
    a, b = lin
    s = ip_const(a)
    if s is None:
        return None
    if not (s in (1, -1) and d[0] != 0 and dm_dvd(f[0], d)):
        return None
    if not all(dm_dvd(ds[k][0], f[0]) for k in js if k != j):
        return None
    if not all(dm_dvd(ps[k][0], f[0]) for k in pj):
        return None
    v = pin_val(s, b)
    dl = _sub_at(x, v, ds, [k for k in js if k != j])
    del dl[j]
    return rt_d(dm_div(d, f[0]), 2), tuple(dl), tuple(_sub_at(x, v, ps, pj))


def _occ(t: STm) -> tuple[dict[int, list[int]], set[int]]:
    """The deltas reading each variable, in order, and the variables the roots of unity read."""
    dd: dict[int, list[int]] = {}
    for j, f in enumerate(t[2]):
        for x in ip_varset(f[1]):
            dd.setdefault(x, []).append(j)
    pp: set[int] = set()
    for f in t[3]:
        pp |= ip_varset(f[1])
    return dd, pp


Rounds = list[tuple[int, list[tuple[int, int, int]]]]


def norm_hints(fl: Sequence[int], t: STm) -> tuple[STm | None, Rounds]:
    """``norm_tm`` at ``ROUNDS`` with the hints of each round: the mask of the pivot steps that
    change a factor and the eliminations; the rounds from the first one that keeps the term
    left out."""
    rounds: Rounds = []
    for _ in range(ROUNDS):
        es: list[tuple[int, int, int]] = []
        t1 = elim_all(len(t[1]) + 1, t, es)
        t1 = ren_list(t1, 0, bvs(t1))
        ds, ps, used = piv_pass(t1[2], t1[3])
        t2 = _canon_rest(fl, t1, ds, ps)
        if t2 == t:
            return t, rounds
        rounds.append((used, es))
        if t2 is None:
            return None, rounds
        t = t2
    return t, rounds


def _mask(labels: Iterable[int]) -> int:
    """The bit mask with bit ``l`` set for each label ``l`` (``maskOf``)."""
    m = 0
    for lab in labels:
        m |= 1 << lab
    return m


THint = tuple[int, int, list[tuple[int, list[tuple[int, int, int]]]]]


def ilv_mask(a: Sequence[Fac], b: Sequence[Fac], out: Sequence[Fac]) -> int | None:
    """The mask with which ``ilv`` interleaves ``a`` and ``b`` into ``out``, if one does."""
    i = j = 0
    m = 0
    for pos, g in enumerate(out):
        if i < len(a) and a[i] == g:
            m |= 1 << pos
            i += 1
        elif j < len(b) and b[j] == g:
            j += 1
        else:
            return None
    return m if i == len(a) and j == len(b) else None


def term_hint(fl: Sequence[int], t: STm, full: STm | None) -> THint:
    """``normTmK``'s hint for ``t`` of normal form ``full``: the mask of the
    deltas set aside, those without a summed variable that the full normalisation keeps, the
    mask interleaving them back, and the rounds of the rest; empty masks when that does not
    give the full result."""
    if full is not None:
        sv = {x for x, _ in t[1]}
        kept = set(full[2])
        idx = [j for j, g in enumerate(t[2]) if g in kept and not (ip_varset(g[1]) & sv)]
        if idx:
            iset = set(idx)
            keep = tuple(t[2][j] for j in idx)
            tw = (t[0], t[1], tuple(g for j, g in enumerate(t[2]) if j not in iset), t[3])
            r, rounds = norm_hints(fl, tw)
            if r is not None and (r[0], r[1], r[3]) == (full[0], full[1], full[3]):
                rv = {x for x, _ in r[1]}
                m = ilv_mask(keep, r[2], full[2])
                if m is not None and not any(ip_varset(g[1]) & rv for g in keep):
                    return _mask(idx), m, rounds
    return 0, 0, norm_hints(fl, t)[1]


def tr_hints(
    fl: Sequence[int],
    dt: Callable[[int], DMon],
    pt: Callable[[int], Sequence[tuple[int, CMon]]],
    labs: dict[int, int],
    nodes: Sequence[tuple[str, Sequence[int], Sequence[int], int, int]],
    internal: Sequence[int],
    steps: Sequence[Sequence[STm]],
    norms: Sequence[Sequence[STm | None] | None],
) -> list[list[THint]]:
    """For node ``k``, the hints of each term of its product with ``steps[k + 1]``, of normal
    forms ``norms[k]`` when kept."""
    opens = _first_met(nodes, internal)
    out = []
    for k, node in enumerate(nodes):
        a = tr_node(dt, pt, OFF + k, *node)
        assert a is not None
        first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
        prods = [(t[0], first + t[1], t[2], t[3]) for t in ex_mul(a, steps[k + 1])]
        full = norms[k] or (_norm_cached(tuple(fl), t) for t in prods)
        out.append([term_hint(fl, t, n) for t, n in zip(prods, full, strict=True)])
    return out


def _rn(x: int) -> str:
    """A natural number as a raw literal."""
    return f"nat_lit {x}"


def _lean_th(h: THint) -> str:
    """A term hint on raw literals."""
    rounds = ", ".join(
        f"({_rn(c)}, [" + ", ".join(f"({_rn(i)}, {_rn(r)}, {_rn(j)})" for i, r, j in es) + "])"
        for c, es in h[2]
    )
    return f"({_rn(h[0])}, {_rn(h[1])}, [{rounds}])"


def _rz(x: int) -> str:
    """An integer through its constructors on raw literals."""
    return f"Int.ofNat ({_rn(x)})" if x >= 0 else f"Int.negSucc ({_rn(-x - 1)})"


def _rq(q: Fraction) -> str:
    """A rational as ``mkRat`` of raw literals."""
    return f"mkRat ({_rz(q.numerator)}) ({_rn(q.denominator)})"


def _rdm(m: DMon) -> str:
    return f"⟨{_rn(m[0])}, [{', '.join(_rn(e) for e in m[1])}]⟩"


def _lean_cm(c: CMon) -> str:
    gc = ", ".join(f"({_rz(g)}, {_rdm(d)})" for g, d in c[5])
    return (
        f"⟨{_rq(c[0])}, {_rq(c[1])}, [{', '.join(_rz(x) for x in c[2])}], "
        f"[{', '.join(_rn(x) for x in c[3])}], [{', '.join(_rz(x) for x in c[4])}], [{gc}]⟩"
    )


def _lean_ip(p: IPoly) -> str:
    return "[" + ", ".join(f"([{', '.join(_rn(x) for x in m)}], {_rz(c)})" for m, c in p) + "]"


def _lean_fac(f: Fac) -> str:
    return f"({_rdm(f[0])}, {_lean_ip(f[1])})"


def _lean_facs(fs: Sequence[Fac], name: Callable[[Fac], str] | None = None) -> str:
    return "[" + ", ".join((name or _lean_fac)(f) for f in fs) + "]"


def _lean_tm(t: STm, name: Callable[[Fac], str] | None = None) -> str:
    sums = ", ".join(f"({_rn(x)}, {_rdm(d)})" for x, d in t[1])
    return f"⟨{_lean_cm(t[0])}, [{sums}], {_lean_facs(t[2], name)}, {_lean_facs(t[3], name)}⟩"


def _lean_ex(e: Sequence[STm], name: Callable[[Fac], str] | None = None) -> str:
    """An expression literal; with ``name``, each factor written as ``name`` gives it."""
    return "([" + ", ".join(_lean_tm(t, name) for t in e) + "] : List STm)"


# the export


def _dmon(e: sp.Expr, syms: Sequence[sp.Symbol]) -> DMon:
    """A dimension expression as ``c Π d_i^e_i``."""
    e = sp.expand(sp.sympify(e))
    if e.has(sp.pi):
        raise NetUnsupported("a phase that is not a rational number of turns (a real angle)")
    c, rest = e.as_coeff_Mul()
    if not c.is_Integer or int(c) <= 0:
        raise NetUnsupported(f"the dimension {e} is not a monomial")
    exps = [0] * len(syms)
    for f in sp.Mul.make_args(rest):
        if f == 1:
            continue
        if f in syms:
            exps[syms.index(f)] += 1
            continue
        base, k = f.as_base_exp()
        if base not in syms or not k.is_Integer or int(k) < 0:
            raise NetUnsupported(f"the dimension {e} is not a monomial")
        exps[syms.index(base)] += int(k)
    return (int(c), trim(exps))


def _lean_dm(m: DMon) -> str:
    return f"⟨{m[0]}, [{', '.join(map(str, m[1]))}]⟩"


def _lean_q(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"(({q.numerator} : ℚ) / {q.denominator})"


def _lean_ints(xs: Sequence[int]) -> str:
    return "[" + ", ".join(f"({x} : ℤ)" if x < 0 else str(x) for x in xs) + "]"


class _Atoms:
    """Phase values split as a rational plus integer multiples of atoms ``b / L``; in a phase
    entry, integer multiples of integer symbols drop out."""

    def __init__(self, values: Sequence[sp.Expr], phases: Sequence[sp.Expr] = ()) -> None:
        dens: dict[sp.Expr, int] = {}
        seen: set[tuple[sp.Expr, bool]] = set()
        for v, drop in [(v, False) for v in values] + [(v, True) for v in phases]:
            if (v, drop) in seen:
                continue
            seen.add((v, drop))
            for b, c in self.split(v, drop)[1].items():
                dens[b] = math.lcm(dens.get(b, 1), int(c.q))
        self.bases = sorted(dens, key=str)
        self.scale = [dens[b] for b in self.bases]

    @staticmethod
    def split(
        v: sp.Expr, drop: bool = False
    ) -> tuple[sp.Rational, dict[sp.Expr, sp.Rational], sp.Expr]:
        if isinstance(v, sp.Rational):
            return v, {}, sp.Integer(0)
        q = sp.Integer(0)
        parts: dict[sp.Expr, sp.Rational] = {}
        for term in sp.Add.make_args(sp.expand(v)):
            if term.is_Rational:
                q += term
                continue
            c, b = term.as_coeff_Mul()
            if not c.is_Rational or not b.free_symbols:
                raise NetUnsupported(f"the phase term {term}")
            parts[b] = parts.get(b, sp.Integer(0)) + sp.Rational(c)
        z = sp.Integer(0)
        if drop:
            for b in list(parts):
                if b.is_Symbol and b.is_integer:
                    n = sp.floor(parts[b])
                    z += n * b
                    parts[b] -= n
                    if parts[b] == 0:
                        del parts[b]
        return sp.Rational(q), parts, z

    def ks(self, v: sp.Expr, drop: bool = False) -> tuple[Fraction, list[int], sp.Expr]:
        q, parts, z = self.split(v, drop)
        ks = [int(parts.get(b, 0) * L) for b, L in zip(self.bases, self.scale, strict=True)]
        return Fraction(int(q.p), int(q.q)), ks, z


def ph_c(q: Fraction, ks: Sequence[int]) -> CMon:
    """``phC``."""
    a, r = rnorm(Fraction(1), q)
    return (a, r, (), (), trim(ks), ())


def _unnest(d: Diagram) -> tuple[Diagram, dict[str, str]]:
    """``d`` with each box nested in boxes of its own multiplicity symbol given a fresh symbol
    per depth, and each fresh symbol's original."""
    from archytaszx.diagram.bangbox import Mult

    out = d.copy()
    alias: dict[str, str] = {}
    for bid, box in sorted(d.bang_boxes.items()):
        m = box.multiplicity.to_sympy()
        if m.is_number:
            continue
        depth, b = 0, box.parent
        while b is not None:
            if d.bang_boxes[b].multiplicity.to_sympy() == m:
                depth += 1
            b = d.bang_boxes[b].parent
        if depth:
            fresh = "_".join(sorted(map(str, m.free_symbols))) + f"_nest{depth}"
            while fresh in alias and alias[fresh] != str(m):
                fresh += "_"
            out.set_bang_box_multiplicity(bid, Mult(fresh))
            alias[fresh] = str(m)
    return out, alias


def _family_mults(left: Diagram, right: Diagram) -> list[sp.Expr]:
    """The multiplicities of the port boxes and of the node boxes, each node box meeting the
    rest only at the boundary or at wires into Z or X spiders, bare symbols first;
    :class:`NetUnsupported` for any other box."""
    from archytaszx.diagram.bangbox import crossing_wires

    names = set()
    for d in (left, right):
        for box in d.bang_boxes.values():
            if box.is_node_scope and not all(
                d.nodes[(w.b if w.a.node_id in box.node_scope else w.a).node_id].generator_type.name
                in ("Z", "X")
                for w in crossing_wires(d, box.node_scope)
            ):
                raise NetUnsupported("a box meeting the rest at a wire")
            names.add(box.multiplicity.to_sympy())
    return sorted(names, key=lambda m: (not m.is_Symbol, str(m)))


def _no_negative_powers(model: sp.Expr) -> sp.Expr:
    """``model`` with every ``a^(-k)`` written as ``Inv(a)^k`` and ``Inv(a)^(-k)`` as ``a^k``."""

    def flip(e: sp.Expr) -> sp.Expr:
        base, k = e.args[0], -int(e.args[1])
        return base.args[0] ** k if isinstance(base, Inv) else Inv(base) ** k

    return sp.sympify(model).replace(
        lambda e: e.is_Pow and e.args[1].is_Integer and e.args[1] < 0 and not e.args[0].is_Number,
        flip,
    )


def _peeled(split: Any, net: Any) -> Any:
    """The nodes, summed and boundary labels of ``split`` that ``net`` lacks."""
    from archytaszx.semantics.lean_net import LNet

    rest = list(split.nodes)
    for n in net.nodes:
        if n not in rest:
            raise NetUnsupported("the split network does not contain the network")
        rest.remove(n)
    return LNet(
        tuple(rest),
        tuple(x for x in split.summed if x not in net.summed),
        tuple(x for x in split.bnd if x not in net.bnd),
    )


def _split_ok(m: int, h: int, t: str) -> str:
    """A proof of ``Spec.splitOK`` at the family from the kernel's check at ``SpC m``."""
    return (
        f"(Spec.splitOK_struct _ {m} _ _ {h} {t} "
        f"(by decide +kernel : Spec.splitOK (SpC {m}) {h} {t} = true))"
    )


def _port_legs(net: Any, m: int, isb: Callable[[int], bool]) -> list[tuple[int, int]] | None:
    """Python mirror of ``Net.ports`` when ``Spec.portNet`` holds, else None."""
    from archytaszx.semantics.lean_net import _tail

    def legs(c: int, tl: Sequence[int], cs: Sequence[Any]) -> list[tuple[int, int]]:
        return [(x, c) for x, ch in zip(tl, cs, strict=False) if tuple(ch[:1]) == (m,)]

    def nested(cs: Sequence[Any]) -> bool:
        return any(tuple(c[:1]) == (m,) and tuple(c) != (m,) for c in cs)

    ports: list[tuple[int, int]] = []
    for n in net.nodes:
        h = n.kind if isinstance(n.kind, str) else n.kind[0]
        plain = all(not isb(lab) for lab in n.labels())
        if h == "ZB":
            cs = n.kind[1]
            if nested(cs):
                return None
            ports += legs(0, _tail(n.ins, cs), cs)
        elif h == "XB":
            co, ci = n.kind[1], n.kind[2]
            if nested((*co, *ci)):
                return None
            ports += legs(1, _tail(n.outs, co), co) + legs(1, _tail(n.ins, ci), ci)
        elif h == "WB":
            cs = n.kind[1]
            if nested(cs):
                return None
            ports += legs(2, _tail(n.outs, cs), cs)
        elif h == "Bun":
            if n.kind[1] == m or not plain:
                return None
        elif not plain:
            return None
    labels = [lab for lab, _ in ports]
    if len(set(labels)) != len(labels) or any(isb(lab) for lab in net.summed):
        return None
    return ports


# the engine's mct V-chain networks (McxEng.engL / McxEng.engR)

_MNode = tuple[str, tuple[int, ...], tuple[int, ...], int, int]


def _tmpl(spec: str) -> list[_MNode]:
    """Template nodes from ``kind outs ins ph`` items separated by ``;``."""
    nodes = []
    for item in spec.split(";"):
        k, o, i, p = item.split()
        nodes.append((k, tuple(map(int, o.split(","))), tuple(map(int, i.split(","))), 0, int(p)))
    return nodes


_TOF2 = _tmpl(
    "F 6 5 0;Z 7,8 4 0;X 9 6,8 0;Z 10 9 1;Z 11,12 3 0;X 13 10,12 0;Z 14 13 2;Z 15,16 7 0;"
    "X 17 14,16 0;Z 18 17 1;Z 19,20 11 0;X 21 18,20 0;Z 22 15 2;Z 23 21 2;Z 24,25 19 0;"
    "X 26 22,25 0;Z 27 24 2;Z 28 26 1;Z 0,29 27 0;X 1 28,29 0;F 2 23 0"
)
_TOFR2 = _tmpl(
    "F 6 5 0;Z 7,8 3 0;X 9 4,8 0;Z 10 9 1;Z 11 7 2;Z 12,13 11 0;X 14 10,13 0;Z 15 6 2;"
    "Z 16 14 2;Z 17,18 12 0;X 19 15,18 0;Z 20 19 1;Z 21,22 16 0;X 23 20,22 0;Z 24 23 2;"
    "Z 0,25 17 0;X 26 24,25 0;Z 27 26 1;Z 1,28 21 0;X 29 27,28 0;F 2 29 0"
)


def _gate(
    t: list[_MNode],
    fin: Callable[[int], bool],
    out: Callable[[int], int],
    i0: int,
    i1: int,
    i2: int,
    base: int,
) -> list[_MNode]:
    """``McxEng.gate``: the template's nodes relabelled."""
    order = [x for nd in t for x in nd[1] if not (x < 3 and fin(x))]

    def f(x: int) -> int:
        if x in (3, 4, 5):
            return (i0, i1, i2)[x - 3]
        if x < 3 and fin(x):
            return out(x)
        return base + order.index(x)

    return [(k, tuple(map(f, o)), tuple(map(f, i)), d, p) for k, o, i, d, p in t]


def _pin(lo: int, hi: int) -> Callable[[int], int]:
    """Label 0 to ``lo``, every other to ``hi``."""
    return lambda x: lo if x == 0 else hi


def mct_nets(n: int) -> tuple[tuple[list[_MNode], tuple[int, ...], tuple[int, ...]], ...]:
    """``McxEng.engL n`` and ``McxEng.engR n`` as (nodes, summed, boundary), ``n ≥ 3``."""

    def cb(g: int) -> int:
        return 4 * n - 2 + 27 * g

    lb = cb(n - 2)

    def ub(k: int) -> int:
        return lb + 25 + 25 * (n - 3 - k)

    rb = ub(0) + 24

    def init(o: int) -> list[_MNode]:
        return [("X", (o + i,), (), 0, 0) for i in range(n - 2)]

    def no(x: int) -> bool:
        return False

    def ends(x: int) -> bool:
        return x in (0, 2)

    left = init(3 * n)
    for g in range(n - 2):
        ins = (2 * n - 1, 2 * n) if g == 0 else (2 * n + g, cb(g - 1) + 26)
        left += _gate(_TOF2, no, lambda x: x, *ins, 3 * n + g, cb(g))
    left += _gate(
        _TOF2, ends, lambda x: n - 1 if x == 0 else n, 3 * n - 2, cb(n - 3) + 26, 3 * n - 1, lb
    )
    for k in reversed(range(n - 2)):
        i2 = lb + 24 if k == n - 3 else ub(k + 1) + 22
        if k == 0:
            left += _gate(
                _TOFR2,
                lambda x: True,
                lambda x: n + 1 if x == 2 else x,
                cb(0) + 23,
                cb(0) + 25,
                i2,
                ub(0),
            )
        else:
            left += _gate(_TOFR2, ends, _pin(k + 1, n + 1 + k), cb(k) + 23, cb(k) + 25, i2, ub(k))
    b = rb

    def hi(j: int) -> int:
        return b + n + 2 if j + 1 == n else b + 2 * n + 2 - j

    right = init(n + 1) + [("F", (b,), (3 * n - 1,), 0, 0)]
    right += [
        ("B", (b + 1 + j,), (2 * n - 1 if j == 0 else b + j, 2 * n + j if j + 1 < n else b), j, 0)
        for j in range(n)
    ]
    right += [("Z", (b + n + 1,), (b + n,), n, 3)]
    right += [
        (
            "S",
            (j if j == 0 else hi(j), b + n + 3 if j + 1 == n else j + 1),
            (b + n + 1 if j + 1 == n else hi(j + 1),),
            j,
            0,
        )
        for j in reversed(range(n))
    ]
    right += [
        ("F", (b + 2 * n + 2,), (b + n + 3,), 0, 0),
        ("F", (b + 2 * n + 3,), (b + 2 * n + 2,), 0, 0),
        ("F", (n,), (b + 2 * n + 3,), 0, 0),
    ]
    bnd = tuple(range(3 * n))
    return (
        (left, tuple(range(3 * n, rb)), bnd),
        (right, tuple(range(rb, rb + 2 * n + 4)), bnd),
    )


_LK_RUN = """theorem lk_run (t : List (ℕ × ℕ)) : ∀ (m s l : ℕ), s ≤ l → l < s + m →
    (((List.range' s m).map fun i => (i, 0)) ++ t).lookup l = some 0
  | 0, _, _, h1, h2 => by omega
  | m + 1, s, l, h1, h2 => by
    rw [List.range'_succ, List.map_cons, List.cons_append]
    by_cases h : l = s
    · subst h; simp [List.lookup]
    · have ih := lk_run t m (s + 1) l (by omega) (by omega)
      simp only [List.lookup, ih]; split <;> rfl

theorem lk_skip (t : List (ℕ × ℕ)) : ∀ (m s l : ℕ), s + m ≤ l →
    (((List.range' s m).map fun i => (i, 0)) ++ t).lookup l = t.lookup l
  | 0, _, _, _ => rfl
  | m + 1, s, l, h => by
    rw [List.range'_succ, List.map_cons, List.cons_append]
    have hb : (l == s) = false := by simp; omega
    simp only [List.lookup, hb]
    exact lk_skip t m (s + 1) l (by omega)

def labsT : List (ℕ × ℕ) := TAIL

theorem labs_run : labs = ((List.range' 0 RUN).map fun i => (i, 0)) ++ labsT := by
  decide +kernel

"""


def mct_env(env: str, n: int) -> str:
    """The theorem ``hE`` that ``env`` meets ``McxEvery.EOk`` at ``n``, with RUN for the length
    of the leading run of ``labs``."""
    return (
        f"theorem hE : McxEvery.EOk {env} {n} where\n"
        "  hdim := by intro j hj; interval_cases j <;> rfl\n"
        "  hph := by\n    intro j hj; funext k\n"
        "    interval_cases j <;> simp only [E, Φ, McxTof2.E, McxTof2.Φ] <;>\n"
        "      rcases k with _ | _ | k <;> norm_num\n"
        f"  hφ := by intro m; simp only [E, Φ]; {raised_power(n + 1)}norm_num\n"
        "  hL := by\n    intro l hl\n"
        f"    have hr : McxEng.rb {n} ≤ RUN := by decide\n"
        "    simp only [labDim, E]\n"
        "    rw [labs_run, lk_run _ RUN 0 l (Nat.zero_le _) (by omega)]\n    rfl\n"
        "  hD := by\n"
        "    have hT : ∀ l ∈ McxFam.P "
        f"{n} (McxEng.rb {n}), Δ ((labsT.lookup l).getD 0) =\n"
        f"        McxFam.pdim {n} (McxEng.rb {n}) l := by decide +kernel\n"
        f"    have hr : RUN ≤ McxEng.rb {n} + 1 := by decide\n"
        "    intro l hl\n"
        "    have hge : RUN ≤ l := by\n"
        "      simp only [McxFam.P, List.mem_range'] at hl; omega\n"
        "    simp only [labDim, E]\n"
        "    rw [labs_run, lk_skip _ RUN 0 l (by omega)]\n    exact hT l hl\n"
        "  hD2 := by decide +kernel"
    )


def mct_run_hl(src: str, n: int) -> str:
    """``src`` with RUN set to the length of the leading ``(i, 0)`` run of ``labs`` (or its
    chunks ``labs_k``, in order), the rest ``labsT`` and the lemmas ``lk_run``, ``lk_skip``,
    ``labs_run`` placed before ``hE``."""
    rows = re.findall(r"^def labs(?:_\d+)? : List \(ℕ × ℕ\) := \[([^\n]*)\]", src, re.MULTILINE)
    pairs = [p for row in rows for p in re.findall(r"\((\d+), (\d+)\)", row)]
    run = 0
    while run < len(pairs) and pairs[run] == (str(run), "0"):
        run += 1
    tail = "[" + ", ".join(f"({a}, {b})" for a, b in pairs[run:]) + "]"
    src = src.replace("theorem hE :", _LK_RUN.replace("TAIL", tail) + "theorem hE :", 1)
    return src.replace("RUN", str(run))


class OutOfWork(NetTooLarge):
    """The monomials of :func:`work_limit` used up."""


@contextlib.contextmanager
def work_limit(monomials: int) -> Iterator[list[int]]:
    """At most ``monomials`` monomials read by :func:`ip_add`, :func:`ip_mul` (each product one)
    and :func:`ip_lin` in the block, from empty certificate memos, the number left in the list;
    :class:`OutOfWork` past them."""
    global _WORK
    saved = _WORK
    _RX_MEMO.clear()
    _WORK = left = [monomials]
    try:
        yield left
    finally:
        _WORK = saved


class Expansion(NetUnsupported):
    """A product of more than ``NORM_TERMS`` terms left to the compact check's normalising pass."""


_CLOSE_I = (
    " <;> (try (simp only [show ex (4 : ℝ)⁻¹ = Complex.I from (ex_of 4 1 0 (by decide) "
    "(by norm_num)).trans (I_sub 4 1 (by decide) rfl).symm] <;> try ring_nf))"
)
"""The closing step of a scalar proof that reads ``ex (1/4)`` as ``Complex.I``."""

_CLOSE_OM = (
    " <;> (try (simp only [show ∀ m : ℕ, om m = ex ((1 : ℝ) / m) from fun m => by "
    "rw [← pow_one (om m), om_eq_ex]; norm_num, ex_npow] <;> norm_num))"
)
"""The closing step of a scalar proof that reads ``om m`` as ``ex (1/m)``."""

_CLOSE_QUARTER = (
    " <;> (try (simp only [one_div, show ex (4 : ℝ)⁻¹ = Complex.I from (ex_of 4 1 0 (by decide) "
    "(by norm_num)).trans (I_sub 4 1 (by decide) rfl).symm] <;> try ring_nf)) <;> (try simp)"
)
"""The closing step of a scalar proof left with ``ex (1 / 4)`` for ``Complex.I``."""

_CLOSE_OR = " <;> (try simp)"
"""The closing step of a scalar proof left with ``True ∨ d = 0``."""


_CLOSE_HALF = (
    " <;> (try (simp (disch := norm_num) only [ex_hi] <;> norm_num [ex_zero] <;> ring_nf))"
)
"""The closing step of a scalar proof left with a turn of a half or more."""


def _over_half(e: sp.Expr) -> bool:
    """Whether ``e`` holds a power of a root ``Om m`` of half a turn or more."""
    return any(
        isinstance(p.base, Om) and p.base.args[0].is_number and bool(2 * p.exp >= p.base.args[0])
        for p in e.atoms(sp.Pow)
        if p.exp.is_number
    )


def _one_scaled_i(e: sp.Expr) -> bool:
    """Whether one term of ``e`` alone has ``I``, with a size as a factor."""
    turned = [t for t in sp.Add.make_args(sp.expand(e)) if t.has(II)]
    return len(turned) == 1 and bool(turned[0].free_symbols - {II})


def _close_turned(e: sp.Expr) -> str:
    """The last closing step of a scalar ``e`` with ``I`` that `_CLOSE_I` leaves open."""
    if not e.has(II):
        return ""
    if any(isinstance(p.base, Om) for p in e.atoms(sp.Pow)):
        return _CLOSE_QUARTER
    return _CLOSE_OR if _one_scaled_i(e) and not e.has(Om) else ""


def _bare_om(e: sp.Expr) -> bool:
    """Whether ``e`` holds a root ``Om m`` that is not the base of a power."""
    if isinstance(e, Om):
        return True
    args = e.args[1:] if isinstance(e, sp.Pow) and isinstance(e.base, Om) else e.args
    return any(_bare_om(x) for x in args)


class _SymExport:
    """The tables, networks and proof of one symbolic export."""

    cp_rows: dict[int, tuple[int, CpData]]
    cp_forms: dict[int, str]
    rx: list[RxCert]
    fold: bool = False
    brief: bool = False
    joined: bool = False

    def __init__(
        self,
        left: Diagram,
        right: Diagram,
        describe: Callable[[Diagram], str] | None,
        floors: Mapping[str, int],
        roots: bool = False,
        joined: Any = None,
        phases: Sequence[PhaseVector] = (),
    ) -> None:
        out = _Export(describe or (lambda d: f"a diagram of {len(d.nodes)} nodes"))
        out.mixed_ok, out.mixed = True, set()
        self.out = out
        for pv in phases:
            out.phase(pv)
        left, alias_l = _unnest(left)
        right, alias_r = _unnest(right)
        self.alias = {**alias_l, **alias_r}
        dim_syms = {
            x
            for d in (left, right)
            for n in d.nodes.values()
            for p in (*n.inputs, *n.outputs)
            for x in p.dim.to_sympy().free_symbols
        }
        out.sym.counts = scalar_counts(left, right)
        for d in (left, right):
            for n in d.nodes.values():
                if n.phase is None:
                    continue
                for ph in n.phase.entries().values():
                    for x in sorted(ph.to_sympy_turns().free_symbols, key=str):
                        if x.is_integer and x not in dim_syms:
                            out.sym.name(x, "ℕ" if str(x) in out.sym.counts else "ℤ")
        for m in _family_mults(left, right):
            out.mult_of(m)
        self.mults = [n for n, bare in zip(out.mult_ix, out.mult_bare, strict=True) if bare]
        self.a = out.labelled(left)
        self.b = out.labelled(right)
        out.register(left)
        out.register(right)
        out.set_range(left, right)
        out.from_zero |= out.nonzero_counts
        out.no_range_mults()
        self.joined = joined is not None
        if joined is not None:
            own = [n.phase for d in (left, right) for n in d.nodes.values()]
            out.poly_of.update({pv: None for pv in own if pv is not None})
            out.poly_phases = True
            out.labelled(joined.lhs)
            out.labelled(joined.rhs)
            out.collect(joined)
        m0, m1 = out.scalar(left.scalar), out.scalar(right.scalar)
        if roots:
            m0, m1 = (self.with_roots(m, dim_syms) for m in (m0, m1))
        self.tables(m0, m1, floors)

    def phase_value(self, v: sp.Expr) -> sp.Expr:
        """A phase entry as the atoms read it."""
        return v

    def tables(self, m0: Any, m1: Any, floors: Mapping[str, int]) -> None:
        """The scalars ``m0``, ``m1`` and the dimension, phase and atom tables of ``self.out``."""
        self.step_memo: StepMemo = {}
        out = self.out
        self.m0, self.m1 = m0, m1
        self.common: Any = None
        opaque = {v[0] for v in out.sc.opaques.values()}
        varying = set(out.mult_exprs)
        m0, m1 = sp.sympify(self.m0), sp.sympify(self.m1)
        if (m0.free_symbols | m1.free_symbols) & (opaque | varying) and m1 != 0:
            ratio = _no_negative_powers(simplify(powsimp(m0 / m1)))
            if not ratio.free_symbols & (opaque | varying):
                self.common = m1
                self.stated = (_paren(out.text(m0)), _paren(out.text(m1)))
                self.stated_models = (m0, m1)
                self.m0, self.m1 = ratio, sp.Integer(1)
        if out.sc.opaques and self.common is None:
            raise NetUnsupported("the diagrams' scalars differ by a factor outside the exact model")
        if out.family and not self.mults:
            raise NetUnsupported("bang boxes")
        out.set_params()
        params = [
            (raw, n, ty)
            for raw, (n, ty) in out.sym.params.items()
            if raw != "k_lean_index" and raw not in out.mults
        ]
        self.params = params

        def atom(e: sp.Expr) -> bool:
            e = sp.sympify(e)
            return bool(e.is_Pow and e.args[0].is_Symbol and not e.args[1].is_number)

        dsyms = sorted(
            {
                x
                for e in out.dim_exprs
                for x in ({sp.sympify(e).args[0]} if atom(e) else sp.sympify(e).free_symbols)
            },
            key=str,
        )
        self.nsym = len(dsyms)
        dsyms += [sp.sympify(e) for e in out.dim_exprs if atom(e)]
        self.dsyms = dsyms
        self.dnames = [
            out.sym.name(x, "ℕ") if x.is_Symbol else _paren(out.sym.render(x, "ℕ", "ℕ"))
            for x in dsyms
        ]
        self.dt = [_dmon(e, dsyms) for e in out.dim_exprs]
        self.constraints: list[str] = []
        for iq, ip in sorted(out.mixed):
            self.dt[iq] = self.dt[ip]
            self.constraints.append(f"{_paren(out.dims[ip])} = {_paren(out.dims[iq])}")
        if self.constraints and out.family:
            raise NetUnsupported("a family whose nodes' legs differ in dimension")
        values: list[sp.Expr] = []
        self.rules: list[tuple[DMon, tuple[int, ...]] | None] = []
        self.unread: list[int] = []
        specs = list(out.phase_specs)
        if self.joined:
            reads = set(self.reads())
            self.unread = [
                p
                for p, (entries, rule) in enumerate(specs)
                if p not in reads and (entries or rule is not None)
            ]
            specs = [({}, None) if p in self.unread else x for p, x in enumerate(specs)]
        for entries, rule in specs:
            self.rules.append(None if rule is None else self.rule_of(rule))
            values += [self.phase_value(v) for v in entries.values()]
        self.exs: list[sp.Expr] = []
        for model in (self.m0, self.m1):
            for x in sp.preorder_traversal(sp.sympify(model)):
                if isinstance(x, Ex):
                    self.exs.append(sp.expand(x.args[0] / (2 * sp.pi * sp.I)))
        self.atoms = _Atoms(self.exs, values)
        self.pt: list[Sequence[tuple[int, CMon, sp.Expr]]] = []
        mons: dict[sp.Expr, CMon] = {}
        for entries, _ in specs:
            row = []
            for j, v0 in sorted(entries.items()):
                v = self.phase_value(v0)
                mon = mons.get(v)
                if mon is None:
                    q, ks, _ = self.atoms.ks(v, True)
                    mon = mons[v] = ph_c(q, ks)
                row.append((int(j), mon, v))
            self.pt.append(row)
        fl = {str(k): int(v) for k, v in floors.items()}
        for nd in (*self.a.net.nodes, *self.b.net.nodes):
            if nd.kind in ("Z", "X") and nd.ph < len(self.pt) and self.pt[nd.ph]:
                need = max(j for j, _, _ in self.pt[nd.ph]) + 1
                c, e = self.dt[nd.dim]
                if sum(e) == 1 and c == 1:
                    name = str(dsyms[e.index(1)])
                    fl[name] = max(fl.get(name, 1), need)
        self.fl = trim([fl.get(str(x), 0) if fl.get(str(x), 0) > 1 else 0 for x in dsyms])
        msyms = set(out.mult_exprs)
        mult_varies = any(sp.sympify(m).free_symbols & msyms for m in (self.m0, self.m1))
        self.s0 = None if mult_varies else self.scalar_terms(self.m0)
        self.s1 = None if mult_varies else self.scalar_terms(self.m1)
        self.stabs: dict[str, tuple[str, str, list[STm]]] = {}
        self.stab_decls: list[str] = []
        self.ix = [i for i in range(len(self.dt)) if i not in out.bund_of]
        self.fam_decls: list[str] = []
        self.g_args: dict[str, str] = {}
        self.net_decls: list[str] = []
        self.planned: bool | None = None
        self.shift: tuple[str, int] | None = None
        self.shifted: Any = None
        self.fixed: Sequence[tuple[str, int] | tuple[str, int, bool]] | None = None
        self.factors: int | None = None
        self.fixed_steps: Any = None
        self.q: Any = None
        self.forced: tuple[Any, Any, list[int], int, int] | None = None
        self.fz: list[tuple[int, FZCert]] = []
        self.rg: list[RgCert] = []
        self.dg: list[DgCert] = []
        self.g_lemma: dict[str, str] = {}

    # tables as Python

    def dtf(self, i: int) -> DMon:
        return self.dt[i] if i < len(self.dt) else (1, ())

    def ptf(self, i: int) -> Sequence[tuple[int, CMon]]:
        src = self.pt[i] if i < len(self.pt) else None
        row: Any
        if isinstance(src, CpRow):
            row = CpRow(src.big_d, src.q, pairs=True)
        else:
            row = PhRow((j, c) for j, c, _ in src) if src is not None else PhRow()
        row.rule = self.rules[i] if i < len(self.rules) else None
        return row  # type: ignore[no-any-return]

    def rule_of(self, turns: sp.Expr) -> tuple[DMon, tuple[int, ...]]:
        """A phase rule ``p(k) / D`` as ``D`` and the integer coefficients of ``p``."""
        from archytaszx.algebra.phase import INDEX

        found = rule_polynomial(turns)
        if found is None:
            raise NetUnsupported(f"the phase rule {turns} is no integer polynomial")
        poly, den = found
        cs = [poly.coeff_monomial(INDEX**i) for i in range(poly.degree() + 1)]
        return _dmon(den, self.dsyms), tuple(int(c) for c in cs)

    @staticmethod
    def net(
        lnet: Any,
    ) -> tuple[
        list[tuple[str, tuple[int, ...], tuple[int, ...], int, int]],
        tuple[int, ...],
        tuple[int, ...],
    ]:
        nodes = []
        for n in lnet.nodes:
            if not isinstance(n.kind, str) and n.kind[0] != "ZP":
                raise NetUnsupported(f"the kind {n.kind}")
            nodes.append((n.kind, n.outs, n.ins, n.dim, n.ph))
        return nodes, lnet.summed, lnet.bnd

    def q_plan(self) -> bool:
        """Whether the F_2 checker of ``ArchytasZX.SymF2`` proves the pair: every dimension 2,
        no phase, Z, X and F nodes only, scalars ``a / b √2^K``, equal final terms; each side's
        order, hints and blocks, and the scalars, in ``self.q``."""
        from archytaszx.semantics import lean_f2 as Q

        out = self.out
        if self.mults or self.constraints or self.params or self.common is not None:
            return False
        if out.sc.opaques:
            return False
        if self.dt != [(2, ())] or any(self.pt) or any(r is not None for r in self.rules):
            return False
        if any(v != 0 for v in out.labs.values()):
            return False
        try:
            nets = [self.net(self.a.net), self.net(self.b.net)]
        except NetUnsupported:
            return False
        if sorted(nets[0][2]) != sorted(nets[1][2]):
            return False
        for nodes, _, _ in nets:
            if any(nd[3] != 0 or Q.tr_q(nd[0], nd[1], nd[2]) is None for nd in nodes):
                return False
        s0, s1 = Q.scalar_of(self.m0), Q.scalar_of(self.m1)
        if s0 is None or s1 is None:
            return False
        plans = [Q.plan(n[0], n[1]) for n in nets]
        if plans[0] is None or plans[1] is None:
            return False
        if not Q.cmp_q(s0, s1, plans[0][2][0], plans[1][2][0]):
            return False
        self.q = ([(p[0], p[1], p[2][1], p[2][0]) for p in plans], (s0, s1))
        return True

    def collapse_plan(self, least: int | None = None) -> bool:
        """Whether ``ArchytasZX.Collapse`` proves the pair, for a pair of at least ``least``
        (:data:`COLLAPSE_NODES`) nodes over one concrete dimension: every summed label forced and
        equal factors; the readings, the edges' matching, the zero phase's index and the power
        of the dimension between the scalars in ``self.forced``."""
        from archytaszx.semantics import lean_collapse as C

        out = self.out
        if self.mults or self.constraints or self.params or self.common is not None:
            return False
        if out.sc.opaques or len(self.dt) != 1 or self.dt[0][1] or any(out.labs.values()):
            return False
        nodes = len(self.a.net.nodes) + len(self.b.net.nodes)
        if nodes < (COLLAPSE_NODES if least is None else least):
            return False
        zero = [
            i
            for i, pt in enumerate(self.pt)
            if not pt and (i >= len(self.rules) or self.rules[i] is None)
        ]
        if not zero:
            return False
        try:
            nets = [self.net(self.a.net), self.net(self.b.net)]
        except NetUnsupported:
            return False
        if any(
            net[1] != tuple(range(net[1][0], net[1][0] + len(net[1]))) for net in nets if net[1]
        ):
            return False
        z, d = zero[0], self.dt[0][0]
        a, b = C.read(nets[0], z), C.read(nets[1], z)
        if a is None or b is None or nets[0][2] != nets[1][2]:
            return False
        order = C.matching(a, b)
        half = a.up + b.down - b.up - a.down
        if order is None or half % 2:
            return False
        if simplify(sp.sympify(self.m0) * sp.Integer(d) ** (half // 2) - self.m1) != 0:
            return False
        self.forced = (a, b, order, z, half // 2)
        return True

    def compact_rules(self) -> bool:
        """Marks with a ``cpData`` rule each phase vector without a rule whose stored phases
        are a compact table at every Z or X node reading it (kind 1 ``c j / M``, else for Z
        nodes on ``d²`` kind 2 ``c (j / d) (j % d) / M``); whether one was marked."""
        nets = [self.net(self.a.net), self.net(self.b.net)]
        uses: dict[int, list[tuple[str, DMon, tuple[int, ...]]]] = {}
        for nodes, _, _ in nets:
            for k, (kind, os, is_, dim, ph) in enumerate(nodes):
                if kind in ("Z", "X"):
                    uses.setdefault(ph, []).append((kind, self.dtf(dim), (*os, *is_)))
                elif ph < len(self.pt) and self.pt[ph] and kind not in ("B", "S"):
                    uses.setdefault(ph, []).append(("", (0, ()), ()))
        marked = False
        for p, row in enumerate(self.pt):
            if p >= len(self.rules) or self.rules[p] is not None or not row or p not in uses:
                continue
            seen: dict[CMon, Fraction] = {}
            for _, c, _ in row:
                if c[0] not in (1, -1) or c[2] or c[3] or c[4] or c[5]:
                    break
                if c not in seen:
                    seen[c] = (Fraction(c[1]) + (Fraction(1, 2) if c[0] == -1 else 0)) % 1
            else:

                def turn(k: int, row: Any = row, seen: dict[CMon, Fraction] = seen) -> Fraction:
                    got = Fraction(0)
                    for j, c, _ in row:
                        if j == k:
                            got = seen[c]
                    return got

                dims = {dm for _, dm, _ in uses[p]}
                if len(dims) != 1 or any(kind == "" for kind, _, _ in uses[p]):
                    continue
                (dm,) = dims
                if not dm_const(dm) or dm[0] < 2:
                    continue
                big_d = dm[0]
                m = 1
                for v in seen.values():
                    m = math.lcm(m, v.denominator)
                d = math.isqrt(big_d)
                cands = [(1, m, int(turn(1) * m) % m, big_d)]
                if d * d == big_d and d > 1 and all(kind == "Z" for kind, _, _ in uses[p]):
                    cands.append((2, m, int(turn(d + 1) * m) % m, d))
                for q in cands:
                    if pt_ok_cp(big_d, q, row) and cp_chk(dm, q, OFF, (), ()):
                        self.rules[p] = (CP_MARK, q)
                        self.pt[p] = cp_row(big_d, q)
                        if big_d > CP_ROW_MIN or self.cp_exact(p, big_d, q):
                            self.cp_rows[p] = (big_d, q)
                        marked = True
                        break
        return marked

    def chained_gadgets(self) -> bool:
        """Whether a splitter output of either network is a binder input."""
        for lnet in (self.a.net, self.b.net):
            nodes = self.net(lnet)[0]
            outs = {lab for kind, os, _, _, _ in nodes if kind == "S" for lab in os}
            if any(lab in outs for kind, _, is_, _, _ in nodes if kind == "B" for lab in is_):
                return True
        return False

    def long_rows(self) -> bool:
        """Whether a phase vector without a rule has a table of more than ``CP_ROW_MIN``
        entries."""
        tabs = getattr(self.out, "phase_tables", {})
        return any(
            len(tabs[p][0]) > CP_ROW_MIN and (p >= len(self.rules) or self.rules[p] is None)
            for p in tabs
        )

    def compact_rows(self) -> bool:
        """Whether :meth:`compact_rules` marks a phase vector whose phases are exactly the kind-2
        table ``c (j / d) (j % d) % M / M`` (:meth:`cp_exact`); rules and tables left
        unchanged."""
        saved, saved_pt, saved_cp = list(self.rules), list(self.pt), dict(self.cp_rows)
        try:
            return self.compact_rules() and any(
                q[0] == 2 and self.cp_exact(p, big_d, q) for p, (big_d, q) in self.cp_rows.items()
            )
        finally:
            self.rules, self.pt, self.cp_rows = saved, saved_pt, saved_cp

    def cp_exact(self, p: int, big_d: int, q: CpData) -> bool:
        """Whether phase vector ``p`` has no rule or weights and its phase at each index ``j``
        is ``(cpNum q j % M) / M`` below ``big_d`` and ``0`` from ``big_d`` on."""
        out = self.out
        m = q[1]
        if p == 0 or p >= len(out.phases) or q[0] not in (1, 2) or q[3] < 1 or m < 1:
            return False
        if p in getattr(out, "weight_tab", {}) or p in getattr(out, "phase_polys", {}):
            return False
        tab = getattr(out, "phase_tables", {}).get(p)
        if tab is not None:
            return (
                tab[1] == m
                and len(tab[0]) == big_d
                and all(a == cp_num(q, j) % m for j, a in enumerate(tab[0]))
            )
        specs = getattr(out, "phase_specs", [])
        if p >= len(specs) or specs[p][1] is not None:
            return False
        ents = specs[p][0]
        if any(not (0 <= j < big_d) or not sp.sympify(v).is_Rational for j, v in ents.items()):
            return False
        return all(
            Fraction(int(sp.Rational(ents.get(j, 0)).p), int(sp.Rational(ents.get(j, 0)).q))
            == Fraction(cp_num(q, j) % m, m)
            for j in range(big_d)
        )

    def compact_check(self, args: tuple[Any, ...]) -> bool:
        """The compact check: the tables marked by :meth:`compact_rules`, binder and splitter
        nodes on, the difference cancelled by ``rx_cert``; the rules, tables and node setting
        restored when it fails."""
        saved = list(self.rules)
        saved_pt = list(self.pt)
        self.cp_rows = {}
        if not self.compact_rules():
            return False
        self.fz, self.rg, self.dg = [], [], []
        global _BS_ON
        bs = _BS_ON
        _BS_ON = True
        try:
            if self._compact_run(args):
                return True
        except NetUnsupported:
            _BS_ON = bs
            self.rules = saved
            self.pt = saved_pt
            self.cp_rows = {}
            self.rx = []
            raise
        _BS_ON = bs
        self.rules = saved
        self.pt = saved_pt
        self.cp_rows = {}
        self.rx = []
        return False

    def _compact_run(self, args: tuple[Any, ...]) -> bool:
        """The folded, then the plain :func:`sym_check` of :meth:`compact_check`, then the plain
        one with the step certificate (``dg``); :class:`Expansion` before the plain ones when
        ``brief`` is set and the product exceeds ``NORM_TERMS`` terms."""
        fl, dtf, ptf, labs, ix, n0, n1, s0, s1 = args
        global _FOLD
        if any(
            got is not None
            for nodes, internal, _ in (n0, n1)
            for _, _, got in fold_steps(dtf, ptf, nodes, internal)
        ):
            _FOLD = True
            try:
                if sym_check(fl, dtf, ptf, labs, ix, n0, n1, s0, s1, None, None, self.rx):
                    self.fold = True
                    return True
            finally:
                _FOLD = False
            self.rx = []
        if self.brief and max(_full_terms(dtf, ptf, n[0]) for n in (n0, n1)) > NORM_TERMS:
            raise Expansion(f"the unnormalised product exceeds {NORM_TERMS} terms")
        if sym_check(fl, dtf, ptf, labs, ix, n0, n1, s0, s1, None, None, self.rx):
            return True
        self.rx, self.dg = [], []
        return bool(sym_check(fl, dtf, ptf, labs, ix, n0, n1, s0, s1, None, None, None, self.dg))

    def room(self, limit: int) -> None:
        """:class:`NetTooLarge` when the stated sums of both networks hold more than ``limit``
        factors."""
        labs, count = dict(self.out.labs), 0
        for net in (self.a.net,) if self.a.name == self.b.name else (self.a.net, self.b.net):
            nodes, internal, _ = self.net(net)
            count += step_factors(
                self.fl, self.dtf, self.ptf, labs, nodes, internal, limit - count, self.step_memo
            )
            if count > limit:
                raise NetTooLarge(f"over {limit} factors in the stated sums")

    def check(self) -> bool:
        if not self.mults:
            assert self.s0 is not None and self.s1 is not None
            if self.collapse_plan() or self.q_plan():
                return True
            if self.factors is not None and not any(self.pt):
                self.room(self.factors)
            self.fz = []
            self.rg = []
            self.dg = []
            self.rx = []
            args = (
                self.fl,
                self.dtf,
                self.ptf,
                dict(self.out.labs),
                self.ix,
                self.net(self.a.net),
                self.net(self.b.net),
                self.s0,
                self.s1,
            )
            self.cp_rows = {}
            first = self.chained_gadgets() or self.long_rows() or self.compact_rows()
            if first and self.compact_check(args):
                return True
            self.fz, self.rg, self.dg = [], [], []
            try:
                if sym_check(*args, self.fz, self.rg, None, self.dg, self.step_memo):
                    return True
                failed: NetUnsupported | None = None
            except NetUnsupported as exc:
                failed = exc
            if not first and self.compact_check(args):
                return True
            if failed is not None:
                raise failed
            return False
        if self.planned is None:
            try:
                self.texts()
                if self.fixed:
                    self.plan_fixed()
                elif self.shift is not None:
                    self.plan_shift()
                else:
                    self.fam(
                        self.a.net,
                        self.a.name,
                        self.b.net,
                        self.b.name,
                        (sp.sympify(self.m0), sp.sympify(self.m1), self.s0t, self.s1t),
                    )
                self.planned = True
            except NetUnsupported as exc:
                self.planned, self.why = False, str(exc)
        return self.planned

    def plan_shift(self) -> None:
        """The family lemma for both networks split ``c`` times along the shifted index, its
        scalars at ``n + c``; the splits' texts and offsets in ``shifted``."""
        from archytaszx.semantics.lean_net import _split_net

        assert self.shift is not None
        out = self.out
        sym_name, c = self.shift
        if self.common is not None:
            raise NetUnsupported("a shifted family with a common scalar")
        if sym_name not in out.mult_ix:
            raise NetUnsupported("the shifted symbol carries no box")
        j = out.mult_ix[sym_name]
        isb = out.isb(j)
        H = self.offset_base()
        offs = [H << t for t in range(c)]
        nets = [(self.a.net, self.a.name, self.b.net, self.b.name)]
        for off in offs:
            x, xt, y, yt = nets[-1]
            self.peel_regs((x, y), j, off)
            spc = f"(SpC {j})"
            nets.append(
                (
                    _split_net(x, j, isb, off),
                    f"(Net.split {spc} {off} {xt})",
                    _split_net(y, j, isb, off),
                    f"(Net.split {spc} {off} {yt})",
                )
            )
        sym = self.mult_sym(j)
        name = self.var_names()[j]
        if sym is None:
            raise NetUnsupported("the shifted index is not a bare multiplicity")
        m0 = sp.sympify(self.m0).subs(sym, sym + c)
        m1 = sp.sympify(self.m1).subs(sym, sym + c)
        t0 = self.retext(self.s0t, name, f"({name} + {c})")
        t1 = self.retext(self.s1t, name, f"({name} + {c})")
        x, xt, y, yt = nets[-1]
        self.fam(x, xt, y, yt, (m0, m1, t0, t1))
        self.shifted = (j, c, offs, nets)

    def offset_base(self) -> int:
        """The first split offset: a power of two above every label of both networks."""
        labels = [
            lb
            for net in (self.a.net, self.b.net)
            for lb in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels()))
        ]
        return 1 << max(16, max(labels, default=0).bit_length())

    def peel_regs(self, nets: Sequence[Any], j: int, off: int) -> None:
        """Declare the copies at ``off`` of the labels of ``nets`` bundled along ``j``."""
        for net in nets:
            for lab in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels())):
                if self.out.label_chain(lab)[:1] == (j,):
                    self.out.peel_reg(lab, off)

    def plan_fixed(self) -> None:
        """The family lemma for both networks, along each clause of ``fixed`` in turn split
        ``c`` times, and zeroed at ``n = c``, its scalars at the clauses' values (``n + c`` at
        ``n >= c``, ``n`` standing for the step); the steps in ``fixed_steps``."""
        from archytaszx.semantics.lean_net import _split_net, _zero_net

        assert self.fixed is not None
        out = self.out
        if self.common is not None:
            raise NetUnsupported("a fixed family with a common scalar")
        js = []
        for sym_name, *_ in self.fixed:
            if sym_name not in out.mult_ix:
                raise NetUnsupported("a fixed symbol carries no box")
            js.append(out.mult_ix[sym_name])
        fixed = {j: bool(f[2]) if len(f) > 2 else True for j, f in zip(js, self.fixed)}
        depth = dict.fromkeys(js, 0)
        for net in (self.a.net, self.b.net):
            for lab in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels())):
                inner = [j for j in out.label_chain(lab) if j in depth]
                for pos, j in enumerate(inner):
                    depth[j] = max(depth[j], pos)
                if any(not fixed[j] for j in inner[:-1]):
                    raise NetUnsupported("a lifted box inside a box at n >= c")
        order = sorted(range(len(js)), key=lambda q: depth[js[q]])
        H = self.offset_base()
        t_off = 0
        x, xt, y, yt = self.a.net, self.a.name, self.b.net, self.b.name
        cur = {j: c for j, (_, c, *_) in zip(js, self.fixed, strict=True)}
        steps: list[tuple[str, int, int, dict[int, int], str, str]] = []
        m0, m1, t0, t1 = sp.sympify(self.m0), sp.sympify(self.m1), self.s0t, self.s1t
        names = self.var_names()
        for j, (_, c, *_) in ((js[q], self.fixed[q]) for q in order):
            isb = out.isb(j)
            spc = f"(SpC {j})"
            for _ in range(c):
                off = H << t_off
                t_off += 1
                self.peel_regs((x, y), j, off)
                cur[j] -= 1
                steps.append(("split", j, off, dict(cur), xt, yt))
                x, y = _split_net(x, j, isb, off), _split_net(y, j, isb, off)
                xt, yt = f"(Net.split {spc} {off} {xt})", f"(Net.split {spc} {off} {yt})"
            sym = self.mult_sym(j)
            if sym is None:
                raise NetUnsupported("a fixed index is not a bare multiplicity")
            if not fixed[j]:
                if c:
                    m0, m1 = m0.subs(sym, sym + c), m1.subs(sym, sym + c)
                    t0 = self.retext(t0, names[j], f"({names[j]} + {c})")
                    t1 = self.retext(t1, names[j], f"({names[j]} + {c})")
                continue
            off = H << t_off
            t_off += 1
            self.peel_regs((x, y), j, off)
            steps.append(("zero", j, off, dict(cur), xt, yt))
            x, xt = _zero_net(x, j, isb), f"(Net.zero {spc} {xt})"
            y, yt = _zero_net(y, j, isb), f"(Net.zero {spc} {yt})"
            m0, m1 = m0.subs(sym, c), m1.subs(sym, c)
            t0, t1 = self.retext(t0, names[j], str(c)), self.retext(t1, names[j], str(c))
        self.fam(x, xt, y, yt, (m0, m1, t0, t1))
        self.fixed_steps = (js, steps, cur, fixed)

    def fixed_proof(self, vals: Sequence[str]) -> tuple[list[str], str]:
        """The values at the clauses and the proof lifting the split and zeroed nets' lemma
        there by ``Equal.of_zero_at`` and ``Equal.of_split_at``, one per step."""
        js, steps, zero, fixed = self.fixed_steps
        args = self.args
        fam = f"(F {args})" if args else "F"
        hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        fpos = f"(Fpos {_join(args, hyp0)} _)" if (args or hyp0) else "(Fpos _)"

        def one(q: int, t: int) -> str:
            if fixed[q]:
                return str(t)
            return vals[q] if t == 0 else f"({vals[q].strip('()')} + {t})"

        def at(cur: dict[int, int]) -> list[str]:
            return [one(q, cur[q]) if q in cur else v for q, v in enumerate(vals)]

        proof = self.call(self.top, *at(zero))
        for kind, j, off, cur, xt, yt in reversed(steps):
            lst = ", ".join(at(cur))
            oks = f"{_split_ok(j, off, xt)} {_split_ok(j, off, yt)}"
            if kind == "zero":
                proof = (
                    f"(Equal.of_zero_at {fam} {j} {off} [{lst}] (by simp) {xt} {yt} {oks} "
                    f"(by decide) {proof})"
                )
            else:
                proof = (
                    f"(Equal.of_split_at {fam} {j} {off} {one(j, cur[j])} [{lst}] (by simp) "
                    f"{xt} {yt} {oks} (fun _ _ _ => Fam.dimv_pos _ _ _ {fpos}) {proof})"
                )
        final = {j: c for j, (_, c, *_) in zip(js, self.fixed or (), strict=True)}
        return at(final), proof

    def shift_proof(self, vals: Sequence[str]) -> tuple[list[str], str]:
        """The values at ``n + c`` and the proof lifting the split family lemma there by
        ``Equal.of_split_at`` once per split."""
        j, c, offs, nets = self.shifted
        name = vals[j]
        args = self.args
        fam = f"(F {args})" if args else "F"
        hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        fpos = f"(Fpos {_join(args, hyp0)} _)" if (args or hyp0) else "(Fpos _)"

        def plus(t: int) -> str:
            return name if t == 0 else f"({name} + {t})"

        proof = self.call(self.top, *vals)
        for level in range(c - 1, -1, -1):
            t = c - 1 - level
            lst = [plus(t) if q == j else v for q, v in enumerate(vals)]
            xt, yt = nets[level][1], nets[level][3]
            proof = (
                f"(Equal.of_split_at {fam} {j} {offs[level]} {plus(t)} [{', '.join(lst)}] "
                f"(by simp) {xt} {yt} {_split_ok(j, offs[level], xt)} "
                f"{_split_ok(j, offs[level], yt)} (fun _ _ _ => Fam.dimv_pos _ _ _ {fpos}) "
                f"{proof})"
            )
        return [plus(c) if q == j else v for q, v in enumerate(vals)], proof

    # scalars

    def scalar_terms(self, model: sp.Expr) -> list[STm]:
        """The scalar as constant terms, each with its Lean constructor in ``self.texts_of``."""
        terms: list[STm] = []
        self.texts_of: dict[STm, str] = getattr(self, "texts_of", {})
        for term in sp.Add.make_args(sp.expand(sp.sympify(model))):
            rest, phs = self.root_facs(term)
            cm, text = self.monomial(rest)
            t: STm = (cm, (), (), phs)
            terms.append(t)
            self.texts_of[t] = text
        return terms

    def root_facs(self, term: sp.Expr) -> tuple[sp.Expr, tuple[Fac, ...]]:
        """``term`` without its roots of unity of symbolic order (``Om(M)^c``, ``M`` a
        monomial in the dimension symbols), and those roots as constant phase factors
        ``(M, c)``."""
        rest: list[sp.Expr] = []
        phs: tuple[Fac, ...] = ()
        for f in sp.Mul.make_args(term):
            base, k = f.as_base_exp()
            sign = -1 if isinstance(base, Inv) else 1
            inner = base.args[0] if sign == -1 else base
            if isinstance(inner, Om) and not inner.args[0].is_number and k.is_Integer:
                phs += ((_dmon(inner.args[0], self.dsyms), ip_c(sign * int(k))),)
                continue
            rest.append(f)
        return sp.Mul(*rest), phs

    @staticmethod
    def with_roots(model: sp.Expr, dims: Iterable[sp.Symbol]) -> sp.Expr:
        """``model`` with each ``Ex(2 pi i c / M)`` (``c`` an integer, ``M`` a monomial in the
        dimension symbols) written ``Om(M)^c``."""

        def root(x: sp.Expr) -> sp.Expr:
            turns = x.args[0].replace(lambda e: isinstance(e, Inv), lambda e: 1 / e.args[0])
            c, mm = sp.fraction(sp.factor(sp.expand(turns / (2 * sp.pi * sp.I))))
            syms = sorted(mm.free_symbols, key=str)
            if c.is_Integer and syms and set(syms) <= set(dims):
                try:
                    _dmon(mm, syms)
                except NetUnsupported:
                    return x
                return Om(mm) ** int(c)
            return x

        return _no_negative_powers(sp.sympify(model).replace(lambda e: isinstance(e, Ex), root))

    def scalar_text(self, t: STm) -> str:
        """A constant scalar term as a Lean ``STm``."""
        return f"⟨{self.texts_of[t]}, [], [], {_lean_facs(t[3])}⟩"

    def monomial(self, term: sp.Expr) -> tuple[CMon, str]:
        cm, text = of_q(1), "CMon.ofQ 1"

        def mul(c2: CMon, t2: str) -> None:
            nonlocal cm, text
            cm, text = cm_mul(cm, c2), f"CMon.mul ({text}) ({t2})"

        for f in sp.Mul.make_args(term):
            base, k = f.as_base_exp()
            if not k.is_Integer:
                raise NetUnsupported(f"the scalar factor {f}")
            k = int(k)
            if base.is_Rational:
                q = Fraction(int(base.p), int(base.q)) ** k
                mul(of_q(q), f"CMon.ofQ {_lean_q(q)}")
            elif base == II:
                r = Fraction(k, 4)
                mul(ex_q(r), f"CMon.exQ {_lean_q(r)}")
            elif isinstance(base, Om) and base.args[0].is_Integer:
                r = Fraction(k, int(base.args[0]))
                mul(ex_q(r), f"CMon.exQ {_lean_q(r)}")
            elif isinstance(base, Rt) or (isinstance(base, Inv) and isinstance(base.args[0], Rt)):
                sign = 1 if isinstance(base, Rt) else -1
                inner = base.args[0] if sign == 1 else base.args[0].args[0]
                dm = _dmon(inner, self.dsyms)
                mul(rt_d(dm, sign * k), f"CMon.rtD {_lean_dm(dm)} ({sign * k})")
            elif isinstance(base, Inv) and (
                base.args[0] in self.dsyms or isinstance(base.args[0], NC)
            ):
                inner = base.args[0] if base.args[0] in self.dsyms else base.args[0].args[0]
                dm = _dmon(inner, self.dsyms)
                mul(rt_d(dm, -2 * k), f"dP {_lean_dm(dm)} ({-k})")
            elif base in self.dsyms or isinstance(base, NC):
                dm = _dmon(base if base in self.dsyms else base.args[0], self.dsyms)
                mul(rt_d(dm, 2 * k), f"dP {_lean_dm(dm)} ({k})")
            elif isinstance(base, Ex):
                q, ks, _ = self.atoms.ks(sp.expand(base.args[0] / (2 * sp.pi * sp.I)))
                q, ks = q * k, [k * x for x in ks]
                mul(ph_c(q, ks), f"phC {_lean_q(q)} {_lean_ints(ks)}")
            else:
                raise NetUnsupported(f"the scalar factor {f}")
        return cm, text

    # the source

    def env_at(self, vs: Sequence[str] = ()) -> str:
        """The environment text, at the multiplicities ``vs`` for a family."""
        args = " ".join(n for _, n, _ in self.params)
        if not self.mults:
            return f"(E {args})" if args else "E"
        fam = f"(F {args})" if args else "F"
        return f"({fam}.env (ksOf [{', '.join(vs)}]))"

    def texts(self) -> None:
        """The binder, argument and scalar texts the declarations share."""
        out = self.out
        binders = " ".join(f"({n} : {ty})" for _, n, ty in self.params)
        args = " ".join(n for _, n, _ in self.params)
        out.assumed = []
        hyps = []
        for i, nm in enumerate(self.dnames[: self.nsym]):
            low = self.fl[i] if i < len(self.fl) else 0
            out.assumed.append(bound(f"h_{nm}", nm, self.dsyms[i], "≤", max(low, 1)))
            hyps.append(out.assumed[-1].printed())
        named = [(raw, n) for raw, n, _ in self.params if raw in out.nonzero_counts]
        positive = [n for _, n in named]
        hyps += [f"(hc{j} : {c})" for j, c in enumerate(self.constraints)]
        above = [bound(f"h_{n}", n, raw, "<", 0) for raw, n in named]
        out.assumed += above
        hyps += [h.printed() for h in above]
        where, where_args = out.where_hyps(out.where)
        hyp_args = " ".join(
            [
                *(f"h_{nm}" for nm in self.dnames[: self.nsym]),
                *(f"hc{j}" for j in range(len(self.constraints))),
                *(f"h_{n}" for n in positive),
            ]
        )
        self.binders, self.args = binders, args
        self.bh = _join(binders, *hyps, where)
        self.ah = _join(args, hyp_args, where_args)
        self.rho = f"(ρ {args})" if args else "ρ"
        self.hr = self.call("rhoOK")
        self.s0t, self.s1t = _paren(out.text(self.m0)), _paren(out.text(self.m1))

    def common_wrap(self, proof: str) -> tuple[str | None, str]:
        """A scalar both sides share outside the exact model, multiplied onto ``proof``."""
        if self.common is None:
            return None, proof
        ct = _paren(self.out.text(self.common))
        tactics = []
        for model, stated in zip((self.m0, self.m1), self.stated_models, strict=True):
            try:
                tactics.append(self.out.sc.prove(self.common * model, stated))
            except ScalarUnsupported:
                tactics.append("by ring")
        return ct, f"Equal.congr_s (Equal.smul {ct} ({proof})) ({tactics[0]}) ({tactics[1]})"

    def stated_s(self, side: int) -> str:
        """The scalar the theorem states for ``side``."""
        if self.common is None:
            return self.s0t if side == 0 else self.s1t
        return self.stated[side]

    def call(self, lemma: str, *more: str) -> str:
        text = _join(lemma, self.ah, *more)
        return f"({text})" if " " in text else text

    def sym(
        self,
        envt: str,
        ks: str,
        n0: str,
        n1: str,
        a0: str,
        a1: str,
        chk: str,
        l0: str = "scal0",
        l1: str = "scal1",
    ) -> str:
        """``equal_sym`` at the environment ``envt``, multiplicities ``ks``; ``equal_symS`` on the
        parts of ``chk`` when :meth:`check_decls` wrote it node by node."""
        g = self.g_args.get(chk)
        if g:
            lemma = self.g_lemma.get(chk, "equal_symS")
        else:
            lemma = (
                "equal_symF"
                if self.fz
                else "equal_symR"
                if self.rg
                else "equal_symD"
                if self.dg
                else "equal_sym"
            )
        fzargs = (
            " FZN FZC"
            if self.fz and not g
            else " RGC"
            if self.rg and not g
            else " DGC"
            if self.dg and not g
            else ""
        )
        return (
            f"{lemma} {envt} {self.rho} {self.hr} FL {self.call('flOK')}{fzargs} DT PT RL labs IX "
            f"{self.call('envD', ks)} {self.call('envP', ks)} cpOK rfl {n0} {n1} {a0} {a1} _ _ "
            f"{self.call(l0)} {self.call(l1)} {g or chk}"
        )

    def q_source(self, name: str) -> str:
        """The proof by the F_2 checker: the runs through ``qchain`` checkpoints, ``qCheck`` on
        the final states, and the diagrams bridged by ``bridge_ok``."""
        from archytaszx.semantics import lean_f2 as Q

        out = self.out
        sides, scal = self.q
        nets = (self.a, self.b)
        labels = [lab for lb in nets for lab in (*lb.net.summed, *lb.net.bnd)]
        labels += [lab for lb in nets for n in lb.net.nodes for lab in (*n.outs, *n.ins)]
        top = max([*labels, *out.labs, 0]) + 1
        decls = ["open ArchytasZX.SymF2"]
        revs = []
        combs: list[list[int]] = []
        cdecls: list[str] = []
        for tag, lb, (rev, h, sizes, fin) in zip("01", nets, sides, strict=True):
            n = lb.name
            revs.append("true" if rev else "false")
            hdefs, hterm = _split_list(
                f"H{tag}", "(List ℕ)", ["[" + ", ".join(map(str, x)) + "]" for x in h]
            )
            decls += hdefs
            decls += [
                (
                    f"/-- Each node's labels summed after it. -/\ndef H{tag} : List (List ℕ) := "
                    f"{hterm}"
                ),
                (
                    f"/-- The steps. -/\ndef R{tag} : List (Node × List ℕ) := "
                    f"(ordQ {revs[-1]} {n}).zip H{tag}"
                ),
                (
                    f"/-- The summed labels as a mask. -/\ndef IM{tag} : ℕ := "
                    f"0x{Q.mask_of(lb.net.summed):x}"
                ),
                f"theorem IM{tag}_eq : maskL {n}.int = IM{tag} := by decide +kernel",
                f"/-- The blocks' sizes. -/\ndef KS{tag} : List ℕ := {_lean_ints(sizes)}",
                f"set_option maxHeartbeats 0 in\nqchain q{tag} IM{tag} R{tag} KS{tag}",
            ]
            pdefs, pterm = _split_list(
                f"P{tag}", "(ℕ × ℕ)", [f"({a}, 0x{r:x})" for a, r in Q.piv_rows(fin)]
            )
            decls += pdefs
            decls.append(
                f"/-- The final rows with their pivots. -/\ndef P{tag} : List (ℕ × ℕ) := {pterm}"
            )
            combs.append(Q.comb_rows(fin) if fin and len(fin[2]) >= Q.SPAN_MIN else [])
            cdefs, cterm = _split_list(f"C{tag}", "ℕ", [f"0x{c:x}" for c in combs[-1]])
            cdecls += [
                *cdefs,
                (f"/-- Each final row's deltas, as a mask. -/\ndef C{tag} : List ℕ := {cterm}"),
            ]
        span = any(combs)
        if span:
            decls += cdecls
        A, B = self.a.name, self.b.name
        qck, eqq, cs = ("qCheckC", "equal_qC", " C0 C1") if span else ("qCheck", "equal_q", "")
        nr = len(out.phases)
        cases = " | ".join(["_"] * (nr + 1))
        (a0, b0, k0), (a1, b1, k1) = scal
        sc = f"({a0} : ℤ) {b0} ({k0} : ℤ) ({a1} : ℤ) {b1} ({k1} : ℤ)"
        decls += [
            (
                "/-- Every phase is zero. -/\ntheorem hph : ∀ ph j, E.phase ph j = 0 := by\n"
                f"  intro ph j\n  rcases ph with {cases} <;> first | rfl | simp [E, Φ]"
            ),
            (
                "/-- Every label has dimension index 0. -/\n"
                "theorem hL : E.labs.all (fun p => p.2 == 0) = true := by decide +kernel"
            ),
            (
                "set_option maxHeartbeats 0 in\n/-- The final terms agree. -/\n"
                f"theorem qc : {qck} {A} {B} H0 H1 q0_fin q1_fin {sc} P0 P1{cs} = true := "
                "by decide +kernel"
            ),
        ]
        stated = [self.stated_s(0), self.stated_s(1)]
        form = [f"((({a} : ℤ) : ℂ) / (({b} : ℕ) : ℂ) * rt 2 ^ ({k} : ℤ))" for a, b, k in scal]
        theorem = (
            "/-- The diagrams are equal. -/\n"
            f"theorem {name} :\n    Equal E {stated[0]} {A} {stated[1]} {B} :=\n"
            f"  Equal.congr_s ({eqq} E rfl hph hL {A} {B} {revs[0]} {revs[1]} H0 H1\n"
            f"    q0_fin q1_fin {sc} P0 P1{cs} (by rw [IM0_eq]; exact q0)\n"
            f"    (by rw [IM1_eq]; exact q1) qc)\n"
            f"    (show {form[0]} = {stated[0]} by qscal) (show {form[1]} = {stated[1]} by qscal)"
        )
        lead = "  equality of qubit networks by the verified normaliser over F_2 (ArchytasZX.SymF2)"
        return self.zero_index_source(name, [*decls, theorem], top, lead)

    def collapse_source(self, name: str) -> str:
        """The proof by ``equal_collapse``: one check ``side`` per network, the edges'
        matching and the scalars."""
        from archytaszx.semantics import lean_collapse as C
        from archytaszx.semantics import lean_f2 as Q

        assert self.forced is not None
        a, b, order, z, power = self.forced
        nets = (self.a, self.b)
        nb, d = len(self.a.net.bnd), self.dt[0][0]
        top = max(max(r.code, default=0) for r in (a, b)) + 1
        wd = max(nb.bit_length(), 1)
        depth = max([1, *a.depth.values(), *b.depth.values()]).bit_length()
        keys = {i: (p << wd) + q for i, (p, q) in enumerate(a.edges)}
        decls = [
            "open ArchytasZX.SymF2 (bridgeQ bridge_ok)",
            "open ArchytasZX.Collapse",
            (
                "/-- The first network's edges, packed: the two boundary labels of each. -/\n"
                f"def PA : ℕ := 0x{C.packed(2 * wd, keys):x}"
            ),
            (
                "/-- Every label has dimension index 0. -/\n"
                "theorem hL : E.labs.all (fun p => p.2 == 0) = true := by decide +kernel"
            ),
        ]
        for tag, lb, r in zip("01", nets, (a, b), strict=True):
            net = lb.net
            off = net.summed[0] if net.summed else nb
            qdefs: list[str] = []
            qterm = f"List.range {len(order)}"
            if tag == "1":
                qdefs, qterm = _split_list("Q1", "ℕ", [str(i) for i in order])
            keeps = ", ".join(
                f"⟨{_klean(k)}, {_lean_ints(o)}, {_lean_ints(i)}, {dm}, {ph}⟩"
                for k, o, i, dm, ph in r.keeps
            )
            decls += [
                (
                    f"/-- Each label's boundary label plus one, or 0. -/\ndef R{tag} : ℕ := "
                    f"0x{C.packed(wd, r.code):x}"
                ),
                f"/-- Each label's depth. -/\ndef T{tag} : ℕ := 0x{C.packed(depth, r.depth):x}",
                f"/-- The summed labels. -/\ndef W{tag} : ℕ := 0x{Q.mask_of(net.summed):x}",
                *qdefs,
                f"/-- Each edge's position in `PA`. -/\ndef Q{tag} : List ℕ := {qterm}",
                f"/-- The other nodes on boundary labels. -/\ndef K{tag} : List Node := [{keeps}]",
                (
                    "set_option maxHeartbeats 0 in\n"
                    "/-- Every summed label is forced, and the factors. -/\n"
                    f"theorem side{tag} : side {wd} R{tag} {depth} T{tag} W{tag} {nb} {off} "
                    f"{len(net.summed)} {z} {2 * wd} PA {lb.name} Q{tag} K{tag} {r.up} {r.down} "
                    "= true := by decide +kernel"
                ),
            ]
        s0, s1 = self.stated_s(0), self.stated_s(1)
        close = "by rw [pow_zero, mul_one]" if power == 0 and s0 == s1 else "by qscal"
        lemma, eq = (
            ("scal_up", f"{s0} * (({d} : ℕ) : ℂ) ^ {power} = {s1}")
            if power >= 0
            else ("scal_dn", f"{s1} * (({d} : ℕ) : ℂ) ^ {-power} = {s0}")
        )
        decls.append(
            "/-- The diagrams are equal. -/\n"
            f"theorem {name} :\n    Equal E {s0} {self.a.name} {s1} {self.b.name} :=\n"
            f"  equal_collapse E (show 0 < ({d} : ℕ) by decide) hL (z := {z}) (fun _ => rfl)\n"
            "    side0 side1 (by decide +kernel) (by decide +kernel)\n"
            f"    ({lemma} (d := {d}) (f := {abs(power)}) (by decide)\n"
            f"      (show {eq} from {close}))"
        )
        lead = (
            "  equality of networks with forced sums by the verified normaliser of "
            "ArchytasZX.Collapse"
        )
        return self.zero_index_source(name, decls, top, lead)

    def zero_index_source(self, name: str, decls: Sequence[str], top: int, lead: str) -> str:
        """The export of ``decls``, whose theorem ``name`` states the pair, with the diagrams
        bridged by ``bridge_ok``, every label below ``top`` of dimension index 0."""
        from archytaszx.diagram.graph import Direction
        from archytaszx.semantics import lean_f2 as Q

        out = self.out
        stated = [self.stated_s(0), self.stated_s(1)]
        out.decls += [*decls]
        plain = out.diagram_literal

        def literal(d: Diagram, net: Any, nm: str, own: bool = False) -> tuple[str, int] | None:
            start = len(out.decls)
            got = plain(d, net, nm, own)
            dname = f"D{nm[1:]}"
            if got is None or own or got[0] != dname:
                return got
            off = got[1]
            ports = [
                (int(r.node_id), r.direction is Direction.OUTPUT, r.index)
                for r in [*d.boundary_outputs, *d.boundary_inputs]
            ]
            wires = [
                (
                    (int(w.a.node_id), w.a.direction is Direction.OUTPUT, w.a.index),
                    (int(w.b.node_id), w.b.direction is Direction.OUTPUT, w.b.index),
                )
                for w in sorted(d.wires, key=lambda w: w.sort_key())
            ]
            width = max([1, *(max(len(n.outputs), len(n.inputs)) for n in d.nodes.values())])
            ends = [*ports, *(p for w in wires for p in w)]
            bits = max([1, *(Q.pkey(width, *p).bit_length() for p in ends)])
            wb = Q.pack_w(width, bits, wires)
            args = f"{width} {bits} {off} {top} WB{nm[1:]} {dname} {nm}"
            head = f"def {dname} : Diagram"
            at = next(
                i
                for i in range(start, len(out.decls))
                if out.decls[i].startswith(head) or f"\n{head}" in out.decls[i]
            )
            del out.decls[at + 1 :]
            out.checked.add(dname)
            out.decls += [
                f"/-- {dname}'s wires, packed. -/\ndef WB{nm[1:]} : ℕ := 0x{wb:x}",
                f"theorem {dname}_bq : bridgeQ {args} = true := by decide +kernel",
                (
                    f"theorem {dname}_net : {dname}.toNet {off} = {nm} := "
                    f"(bridge_ok {args} {dname}_bq).2"
                ),
                (
                    f"theorem {dname}_chk : {dname}.check labs {off} = true := "
                    f"(bridge_ok {args} {dname}_bq).1"
                ),
            ]
            return got

        out.diagram_literal = literal  # type: ignore[method-assign,assignment]
        try:
            out.diagram_theorem(name, "", "", stated[0], self.a, stated[1], self.b, env="E")
        finally:
            del out.diagram_literal
        src = out.source(lead=lead)
        return re.sub(
            r"def labs : List \(ℕ × ℕ\) := \[[^\n]*\]",
            f"def labs : List (ℕ × ℕ) := (List.range {top}).map fun l => (l, 0)",
            src,
            count=1,
        )

    def prelude(self) -> list[str]:
        """The tables DT, PT, RL, IX, FL, GS and ρ with rhoOK, flOK, envD and envP (and the
        scalars S0, S1 of a pair without boxes), after :meth:`texts`."""
        out = self.out
        bh, args, rho = self.bh, self.args, self.rho
        dims = "[" + ", ".join(self.dnames) + "]"
        gs = [
            out.sym.render(b / L, "ℝ", "ℝ")
            for b, L in zip(self.atoms.bases, self.atoms.scale, strict=True)
        ]
        gtext = "[" + ", ".join(gs) + "]"
        gsa = f"(GS {args})" if args else "GS"
        family = bool(self.mults)
        kb = "(ks : ℕ → ℕ)" if family else ""
        fam = f"(F {args})" if args else "F"
        env = f"({fam}.env ks)" if family else self.env_at()
        unfold = "Fam.env, F, bundL, Fam.dimv, List.lookup" if family else "E"
        decls = [
            "open ArchytasZX.Sym\n\nset_option linter.unusedSimpArgs false",
            "set_option Elab.async false\nset_option linter.all false",
        ]
        decls.append(
            "/-- Each dimension index as a monomial in the dimension symbols. -/\n"
            "def DT (i : ℕ) : DMon := (["
            + ", ".join(_lean_dm(m) for m in self.dt)
            + "] : List DMon).getD i ⟨1, []⟩"
        )
        rows = []
        for p, row in enumerate(self.pt):
            if p in getattr(self, "cp_rows", {}):
                dd, (k, m, c, d) = self.cp_rows[p]
                rows.append(f"cpRow {dd} (({k}, {m}, {c}, {d}) : ℕ × ℕ × ℤ × ℕ)")
                continue
            items = []
            for j, _, v in row:
                q, ks, _ = self.atoms.ks(v, True)
                items.append(f"({j}, phC {_lean_q(q)} {_lean_ints(ks)})")
            rows.append("[" + ", ".join(items) + "]")
        decls.append(
            "/-- Each phase vector's stored entries. -/\n"
            "def PT (i : ℕ) : List (ℕ × CMon) := (["
            + ", ".join(rows)
            + "] : List (List (ℕ × CMon))).getD i []"
        )
        rl = ", ".join(
            f"({_lean_dm(r[0])}, {_lean_ints(list(r[1]))})" if r is not None else "(⟨1, []⟩, [])"
            for r in self.rules
        )
        decls.append(
            "/-- Each phase vector's rule as a dimension monomial and the coefficients of "
            "its numerator. -/\ndef RL (i : ℕ) : DMon × List ℤ := (["
            + rl
            + "] : List (DMon × List ℤ)).getD i (⟨1, []⟩, [])"
        )
        decls.append(
            "/-- The dimension indices the networks use. -/\ndef IX : List ℕ := "
            + _lean_ints(self.ix)
        )
        decls.append(
            f"/-- Floors of the dimension symbols. -/\ndef FL : List ℕ := "
            f"{_lean_ints(list(self.fl))}"
        )
        decls.append(
            f"/-- The atoms' arguments. -/\nnoncomputable def GS {self.binders} : "
            "List ℝ := "
            f"{gtext}".replace("GS  :", "GS :")
        )
        decls.append(
            "/-- Dimension symbol values and atoms. -/\nnoncomputable def ρ "
            f"{self.binders} : "
            f"Val := ⟨fun i => ({dims} : List ℕ).getD i 1, fun j => ex ({gsa}.getD j 0)⟩".replace(
                "ρ  :", "ρ :"
            )
        )

        def stext(terms: list[STm]) -> str:
            return "[" + ", ".join(self.scalar_text(t) for t in terms) + "]"

        if not family:
            assert self.s0 is not None and self.s1 is not None
            decls.append(f"/-- The left scalar. -/\ndef S0 : List STm := {stext(self.s0)}")
            decls.append(f"/-- The right scalar. -/\ndef S1 : List STm := {stext(self.s1)}")
        nds = len(self.dnames)
        cases = " | ".join(["_"] * (nds + 1))
        decls.append(
            f"theorem rhoOK {bh} : {rho}.OK :=\n  ⟨fun i => by rcases i with {cases} <;> "
            "simp [ρ] <;> first | omega | exact Nat.pos_of_ne_zero (pow_ne_zero _ "
            "(by omega)), fun j => Complex.exp_ne_zero _⟩"
        )
        decls.append(
            f"theorem flOK {bh} : FloorOK FL {rho} := fun i => by\n  rcases i with "
            f"{cases} <;> simp [flv, FL, ρ] <;> omega"
        )
        nix = len(self.ix)
        cases_d = (
            f"\n  obtain {' | '.join(['rfl'] * nix)} := hi <;> "
            f"simp [{unfold}, Δ, DT, ρ, DMon.den, npow"
            + "".join(f", hc{j}" for j in range(len(self.constraints)))
            + "]"
            + (" <;> ring" if any(sum(1 for k in self.dtf(i)[1] if k) > 1 for i in self.ix) else "")
            if nix
            else ""
        )
        decls.append(
            f"theorem envD {_join(bh, kb)} : ∀ i ∈ IX, {env}.dimv i = (DT i).den {rho}.dv := by\n"
            "  intro i hi\n  simp only [IX, List.mem_cons, List.not_mem_nil, or_false] at hi"
            + cases_d
        )
        self.cp_closed()
        nr = len(self.pt)
        ph_lines = [
            f"· {self.rule_pre(p, unfold, rho)}{self.ph_proof(p, row, unfold, rho, gsa)}"
            for p, row in enumerate(self.pt)
        ]
        ph_lines.append(f"· simp [{unfold}, Φ, PT, phF, ex_zero, rV, rEv, RL]")
        decls.append(
            f"theorem envP {_join(bh, kb)} : ∀ ph j, ex ({env}.phase ph j) = phF {rho} (PT ph) j "
            f"* rV {rho} (RL ph) j "
            f":= by\n  intro ph j\n  rcases ph with {' | '.join(['_'] * (nr + 1))}\n"
            + "\n".join("  " + line for line in ph_lines)
        )
        cp_lines = []
        for p in range(nr):
            rule = self.rules[p] if p < len(self.rules) else None
            cq = cp_data(rule)
            if cq is None:
                cp_lines.append(f"· rw [show cpData (RL {p}) = none by decide] at h\n    cases h")
                continue
            qt = f"(({cq[0]}, {cq[1]}, {cq[2]}, {cq[3]}) : ℕ × ℕ × ℤ × ℕ)"
            close = "decide +kernel"
            if p in getattr(self, "cp_rows", {}):
                close = (
                    f"rw [show cpN {qt} = {self.cp_rows[p][0]} by decide]\n    "
                    "simp only [PT, List.getD_cons_succ, List.getD_cons_zero]"
                )
            cp_lines.append(
                f"· obtain rfl := Option.some.inj ((show cpData (RL {p}) = some {qt} by decide)"
                f".symm.trans h)\n    {close}"
            )
        cp_lines.append("· simp [RL, cpData] at h")
        decls.append(
            "theorem cpOK : CpOK PT RL := by\n  intro ph q h\n"
            f"  rcases ph with {' | '.join(['_'] * (nr + 1))}\n"
            + "\n".join("  " + line for line in cp_lines)
        )
        hr = self.hr
        for side, sm, st in (("0", self.m0, self.s0t), ("1", self.m1, self.s1t)):
            if family:
                break
            decls.append(
                f"theorem scal{side} {bh} : {st} = exDen {rho} (fun _ => 0) "
                f"S{side} := by\n  have hρ := {hr}\n  have hg : ∀ j, {rho}.atom j = ex "
                f"({gsa}.getD j 0) := fun j => rfl\n  {self.scalar_proof(sm, rho)}"
            )
        return decls

    def mct_source(self, name: str) -> str | None:
        """The proof by ``McxEvery.mct_scaled`` when the networks are ``McxEng.engL n`` and
        ``McxEng.engR n`` and the scalars differ by ``8 ^ (2n - 3)``, else None."""
        if self.mults:
            return None
        a, b = self.net(self.a.net), self.net(self.b.net)
        n = len(a[2]) // 3
        if n < 3 or (a, b) != mct_nets(n):
            return None
        self.texts()
        if self.bh or self.common is not None:
            return None
        if simplify(sp.sympify(self.m0) - sp.sympify(self.m1) * 8 ** (2 * n - 3)) != 0:
            return None
        self.cp_rows = {}
        self.compact_rules()
        self.cp_closed()
        out, env, A, B = self.out, self.env_at(), self.a.name, self.b.name
        s0, s1 = self.stated_s(0), self.stated_s(1)
        power = raised_power(2 * n - 3, "\n  ")
        decls = [
            f"theorem h{A} : {A} = McxEng.engL {n} := by decide +kernel",
            f"theorem h{B} : {B} = McxEng.engR {n} := by decide +kernel",
            mct_env(env, n),
            (
                "/-- The diagrams are equal for every value of their dimensions and "
                f"phases. -/\ntheorem {name}  :\n    Equal {env} {s0} {A} {s1} {B} := by\n"
                f"  rw [h{A}, h{B}]\n  refine McxEvery.mct_scaled (by norm_num) {env} hE _ _ ?_\n"
                f"  {power}first | (norm_num; done) | (norm_num; ring)"
            ),
        ]
        out.decls += decls
        out.diagram_theorem(name, "", "", s0, self.a, s1, self.b, env=env)
        src = out.source(
            lead="  equality by McxEvery.mct_scaled, the multi-controlled Toffoli V-chain at "
            "every n"
        )
        return mct_run_hl(src, n)

    def source(self, name: str) -> str:
        out = self.out
        self.texts()
        if self.forced is not None:
            return self.collapse_source(name)
        if self.q is not None:
            return self.q_source(name)
        decls = self.prelude()
        bh = self.bh
        family = bool(self.mults)
        env = "" if family else self.env_at()
        A, B = self.a.name, self.b.name
        lead = "  equality over symbolic dimensions by the verified normaliser of ArchytasZX.SymNet"
        if not family:
            decls += self.chk_decls(A, B)
            _, proof = self.common_wrap(self.sym(env, "", A, B, "S0", "S1", "chk"))
            theorem = (
                "/-- The diagrams are equal for every value of their dimensions and "
                f"phases. -/\ntheorem {name} {bh} :\n"
                f"    Equal {env} {self.stated_s(0)} {A} {self.stated_s(1)} {B} :=\n"
                f"  {proof}"
            )
            out.decls += [*decls, theorem]
            decls = []
            out.diagram_theorem(
                name, bh, self.ah, self.stated_s(0), self.a, self.stated_s(1), self.b, env=env
            )
        else:
            if not self.check():
                raise NetUnsupported(self.why)
            keys = list(out.mult_ix)
            names = [
                n
                for k, n, bare in zip(keys, out.mult_names, out.mult_bare, strict=True)
                if bare and k not in self.alias
            ]

            def val(k: str) -> str:
                j = out.mult_ix[self.alias.get(k, k)]
                return _paren(out.mult_names[j])

            vals = [val(k) for k in keys]
            s0, s1 = self.stated_s(0), self.stated_s(1)
            if self.fixed_steps is not None:
                js, fixed = self.fixed_steps[0], self.fixed_steps[3]
                raws = [vals[j].strip("()") for j in js]
                names = [n for n in names if n not in {out.mult_names[j] for j in js if fixed[j]}]
                vals, proof = self.fixed_proof(vals)
                for j, raw in zip(js, raws, strict=True):
                    s0 = self.retext(s0, raw, vals[j])
                    s1 = self.retext(s1, raw, vals[j])
            elif self.shifted is not None:
                j = self.shifted[0]
                raw = vals[j].strip("()")
                vals, proof = self.shift_proof(vals)
                s0 = self.retext(s0, raw, vals[j])
                s1 = self.retext(s1, raw, vals[j])
            else:
                _, proof = self.common_wrap(self.call(self.top, *vals))
            quant = f"∀ {' '.join(names)} : ℕ, " if names else ""
            lam = f"fun {' '.join(names)} => " if names else ""
            theorem = (
                "/-- The families are equal for every multiplicity and every value of "
                f"their dimensions and phases. -/\ntheorem {name} {bh} :\n"
                f"    {quant}Equal {self.env_at(vals)} {s0} "
                f"{A} {s1} {B} :=\n  {lam}{proof}"
            )
            out.decls += [
                *decls,
                *self.stab_decls,
                *self.net_decls,
                *reversed(self.fam_decls),
                theorem,
            ]
            fargs = " ".join(n for _, n, _ in self.params)
            hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
            out.family_diagrams(
                name,
                _join(bh, *(f"({n} : ℕ)" for n in names)),
                _join(self.ah, *names),
                f"(ksOf [{', '.join(vals)}])",
                self.env_at(vals),
                f"(F {fargs})" if fargs else "F",
                _join("Fpos", self.args, hyp0),
                s0,
                self.a,
                s1,
                self.b,
            )
            mm = ", ".join(names)
            if names:
                lead += (
                    f"\n  by induction on the multiplicit{'ies' if len(names) > 1 else 'y'} {mm}, "
                    "one copy peeled per step"
                )
            else:
                lead += "\n  at fixed multiplicities, every copy peeled"
        floors = [
            f"{n} ≥ {self.fl[i]}"
            for i, n in enumerate(self.dnames)
            if i < len(self.fl) and self.fl[i] > 1
        ]
        if floors:
            lead += "\n  assumes the dimension floors " + ", ".join(floors)
        if self.constraints:
            lead += (
                "\n  assumes the dimension constraints "
                + ", ".join(self.constraints)
                + " (hypotheses of the theorem)"
            )
        return out.source(lead=lead, drain=True)

    def reads(self) -> list[int]:
        """The phase indices of the pair's nodes other than binders and splitters."""
        nodes = [nd for x in (self.a, self.b) for nd in x.net.nodes]
        return sorted({nd.ph for nd in nodes if nd.kind not in ("B", "S")})

    def step_entries(self) -> int:
        """The entries of the phase vectors the pair reads and of the tables of the chain's
        other phase vectors, those written as digit polynomials left out."""
        out = self.out
        return sum(len(row) for row in self.pt) + sum(
            len(out.phase_specs[p][0]) for p in self.unread if p not in out.phase_polys
        )

    def own_env(self) -> list[str]:
        """The environment ``EC``: ``E`` with the phase vectors of :attr:`unread` zero."""
        out, a = self.out, self.args
        coef = f", coef := {_join('Ψ', a)}" if out.weight_tab else ""
        rows = "\n".join(
            f"  | {i} => " + ("fun _ => 0" if i in self.unread else t)
            for i, t in enumerate(out.phases)
        )
        return [
            (
                f"/-- The phase vectors the contraction reads. -/\nnoncomputable def ΦC "
                f"{self.binders} : ℕ → ℕ → ℝ\n{rows}\n  | _ => fun _ => 0"
            ),
            (
                f"/-- The contraction's environment. -/\nnoncomputable def EC {self.binders} : "
                f"Env := {{ dimv := {_join('Δ', a)}, phase := {_join('ΦC', a)}, "
                f"labs := labs{coef} }}"
            ),
        ]

    def joined_source(self, theorem: Any, name: str) -> str:
        """The contraction as ``{name}C`` in a section, then the chain of ``theorem`` over it."""
        out = self.out
        self.texts()
        env, (A, B) = self.env_at(), (self.a.name, self.b.name)
        decls = [*self.prelude(), *self.chk_decls(A, B)]
        proof = self.sym(env, "", A, B, "S0", "S1", "chk")
        decls.append(
            "/-- The contraction by the verified normaliser. -/\n"
            f"theorem {_join(name + 'C', self.bh)} :\n"
            f"    Equal {env} {self.s0t} {A} {self.s1t} {B} :=\n  {proof}"
        )
        if self.unread:
            decls = [self.retext(self.retext(d, "E", "EC"), "Φ", "ΦC") for d in decls]
            decls = [*self.own_env(), *decls]
            decls[-1] = decls[-1].replace(f"theorem {name}C", f"theorem {name}CE")
            u = self.reads()
            cases = f"obtain {' | '.join(['rfl'] * len(u))} := hp <;> rfl" if u else "exact hp.elim"
            decls.append(
                f"theorem {_join(name + 'C', self.bh)} :\n"
                f"    Equal {env} {self.s0t} {A} {self.s1t} {B} :=\n"
                f"  Equal.of_phases {env} ({_join('ΦC', self.args)}) {_lean_ints(u)}\n"
                "    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; "
                f"{cases})\n    (by decide) (by decide) {self.call(name + 'CE')}"
            )
        out.decls += ["section", *decls, "end"]
        out.contracted = (self.a, self.b, self.call(f"{name}C"), self.m0, self.m1)
        return out.finish(theorem, name)

    # families

    def var_names(self) -> list[str]:
        """Each multiplicity index's variable in the family lemmas."""
        out = self.out
        keys = list(out.mult_ix)
        return [
            out.mult_names[j] if out.mult_bare[j] and keys[j] not in self.alias else f"v{j}"
            for j in range(len(out.mult_names))
        ]

    def mult_sym(self, j: int) -> sp.Symbol | None:
        """The multiplicity symbol a scalar may read for index ``j``, or None."""
        out = self.out
        keys = list(out.mult_ix)
        if out.mult_bare[j] and keys[j] not in self.alias:
            return out.mult_exprs[j]
        return None

    @staticmethod
    def retext(text: str, name: str, value: str) -> str:
        return re.sub(rf"(?<![\w'.]){re.escape(name)}(?![\w'])", value, text)

    def scal_at(self, sc: Any, j: int, text: str, value: Any) -> Any:
        """The scalars ``sc`` with index ``j`` set to ``value`` (Lean ``text``)."""
        mx, my, tx, ty = sc
        sym = self.mult_sym(j)
        if sym is None:
            return sc
        name = self.var_names()[j]
        return (
            mx.subs(sym, value),
            my.subs(sym, value),
            self.retext(tx, name, text),
            self.retext(ty, name, text),
        )

    def ratio(self, model: Any, j: int) -> Any:
        """The factor ``model`` gains when index ``j`` grows by one."""
        sym = self.mult_sym(j)
        if sym is None or sym not in model.free_symbols:
            return sp.Integer(1)
        if model == 0:
            raise NetUnsupported("a zero scalar depending on a multiplicity")
        r = simplify(powsimp(sp.expand_power_exp(model.subs(sym, sym + 1) / model)))
        if r.free_symbols & set(self.out.mult_exprs):
            raise NetUnsupported("a scalar not geometric in a multiplicity")
        return r

    def stab(self, model: Any, text: str) -> tuple[str, str, list[STm]]:
        """A constant scalar's term table, its proof lemma and terms."""
        key = text
        if key in self.stabs:
            return self.stabs[key]
        if model.free_symbols & set(self.out.mult_exprs):
            raise NetUnsupported("a scalar depending on a multiplicity outside its boxes")
        terms = self.scalar_terms(model)
        n = len(self.stabs)
        name, lem = f"SS{n}", f"scalS{n}"
        body = "[" + ", ".join(self.scalar_text(t) for t in terms) + "]"
        rho, gsa = self.rho, (f"(GS {self.args})" if self.args else "GS")
        self.stab_decls += [
            f"/-- A scalar's terms. -/\ndef {name} : List STm := {body}",
            (
                f"theorem {lem} {self.bh} : {_paren(text)} = exDen {rho} "
                f"(fun _ => 0) {name} := by\n"
                f"  have hρ := {self.hr}\n  have hg : ∀ j, {rho}.atom j = ex ({gsa}.getD j 0) := "
                f"fun j => rfl\n  {self.scalar_proof(model, rho, name)}"
            ),
        ]
        self.stabs[key] = (name, lem, terms)
        return self.stabs[key]

    def fam(self, x: Any, xt: str, y: Any, yt: str, sc: Any) -> str:
        """The name of a lemma ``∀ ks, Equal (F.env (ksOf ks)) sx X sy Y``, ``sc`` the scalars
        as models and Lean texts over the lemma's variables; its declarations in
        ``fam_decls``."""
        out = self.out
        if not hasattr(self, "bh"):
            self.texts()
        i = len(self.fam_decls)
        self.fam_decls.append("")
        mx, my, sxt, syt = sc
        vs = self.var_names()
        vb = " ".join(vs)
        from archytaszx.semantics.lean_net import LNet, _norm

        nx = LNet(tuple(_norm(n) for n in x.nodes), x.summed, x.bnd)
        ny = LNet(tuple(_norm(n) for n in y.nodes), y.summed, y.bnd)
        if nx != x or ny != y:
            na, nb = f"T{i}n", f"T{i}m"
            note = "/-- A network with its unbundled tails plain. -/\ndef"
            self.net_decls += [
                f"{note} {na} : Net := {nx.lean()}",
                f"{note} {nb} : Net := {ny.lean()}",
            ]
            lj = self.fam(nx, na, ny, nb, sc)
            env = self.env_at(vs)

            def iso(a_text: str, a: Any, b_text: str, b: Any) -> str:
                return out.iso_b(env, a_text, a, b_text, b)

            self.fam_decls[i] = (
                f"theorem P{i} {self.bh} : ∀ {vb} : ℕ, Equal {env} {sxt} {xt} {syt} {yt} :=\n"
                f"  fun {vb} => Equal.congr_s (Equal.mul_trans {iso(xt, x, na, nx)}\n"
                f"    (Equal.mul_trans {self.call(lj, *vs)} {iso(nb, ny, yt, y)})) (by ring) "
                "(by ring)"
            )
            if i == 0:
                self.top = f"P{i}"
            return f"P{i}"
        heads: set[int] = set()
        inner: set[int] = set()
        ported: set[int] = set()
        for net in (x, y):
            for lab in (*net.summed, *net.bnd, *(lb for n in net.nodes for lb in n.labels())):
                c = out.label_chain(lab)
                heads |= set(c[:1])
                inner |= set(c[1:])
            for n in net.nodes:
                if not isinstance(n.kind, str) and n.kind[0] in ("ZB", "XB", "WB"):
                    ported |= {c[0] for cs in n.kind[1:] for c in cs if c}
        if not heads:
            sx, lx, tx = self.stab(mx, sxt)
            sy, ly, ty = self.stab(my, syt)
            nodes0, nodes1 = self.net(x), self.net(y)
            labs = dict(out.labs)
            if not sym_check(self.fl, self.dtf, self.ptf, labs, self.ix, nodes0, nodes1, tx, ty):
                raise NetUnsupported("the normal forms of the two networks differ")
            env = self.env_at(vs)
            checks = self.check_decls(
                f"C{i}",
                "/-- The kernel's normalisation. -/\n",
                [(f"C{i}x", xt, x), (f"C{i}y", yt, y)],
                tx,
                ty,
                sx,
                sy,
            )
            self.fam_decls[i] = (
                "\n\n".join(checks)
                + f"\n\ntheorem P{i} {self.bh} : ∀ {vb} : ℕ, Equal {env} {sxt} {xt} "
                f"{syt} {yt} :=\n  fun {vb} => "
                + self.sym(env, f"(ksOf [{', '.join(vs)}])", xt, yt, sx, sy, f"C{i}", lx, ly)
            )
            if i == 0:
                self.top = f"P{i}"
            return f"P{i}"
        cands = sorted(heads - inner - ported) or sorted(heads - inner)
        if not cands:
            raise NetUnsupported("boxes that do not nest")
        m = cands[0]
        top = max(
            (
                lb
                for net in (x, y)
                for lb in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels()))
            ),
            default=0,
        )
        H = 1 << max(16, top.bit_length())
        for net in (x, y):
            for lab in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels())):
                if out.label_chain(lab)[:1] == (m,):
                    out.peel_reg(lab, H)
        from archytaszx.semantics.lean_net import _split_net, _zero_net

        isb = out.isb(m)
        spc = f"(SpC {m})"
        if m in ported:
            try:
                return self.port(i, x, xt, y, yt, sc, m, H, vs)
            except NetUnsupported:
                if not any(isb(lab) for lab in x.summed):
                    raise
        al, be = self.ratio(mx, m), self.ratio(my, m)
        zx, zy = _zero_net(x, m, isb), _zero_net(y, m, isb)
        lz = self.fam(
            zx, f"(Net.zero {spc} {xt})", zy, f"(Net.zero {spc} {yt})", self.scal_at(sc, m, "0", 0)
        )
        sp0, sp1 = _split_net(x, m, isb, H), _split_net(y, m, isb, H)
        try:
            t0, t1 = _peeled(sp0, x), _peeled(sp1, y)
        except NetUnsupported:
            return self.tower(i, x, xt, y, yt, sc, m, H, vs, lz, (al, be))
        if sorted(t0.bnd) != sorted(t1.bnd):
            raise NetUnsupported("the peeled copies have different boundaries")
        ta, tb = f"T{i}a", f"T{i}b"
        alt, bet = _paren(out.text(al)), _paren(out.text(be))
        lt = self.fam(t0, ta, t1, tb, (al, be, alt, bet))
        name = vs[m]
        kvs = [("k_" if j == m else v) for j, v in enumerate(vs)]
        envk = self.env_at(kvs)
        bnd = sp0.bnd
        sk = self.scal_at(sc, m, "k_", sp.Symbol("k_"))
        sk1 = self.scal_at(sc, m, "(k_ + 1)", sp.Symbol("k_") + 1)

        def iso_s(a_text: str, a: Any, b_text: str, b: Any) -> str:
            return out.iso_b(envk, a_text, a, b_text, b)

        p0 = LNet(t0.nodes + x.nodes, t0.summed + x.summed, bnd)
        q0 = LNet(t0.nodes + y.nodes, t0.summed + y.summed, bnd)
        q0r = LNet(y.nodes + t0.nodes, y.summed + t0.summed, bnd)
        q1 = LNet(y.nodes + t1.nodes, y.summed + t1.summed, bnd)
        bl = "[" + ", ".join(map(str, bnd)) + "]"
        tp0 = f"⟨{ta}.nodes ++ {xt}.nodes, {ta}.int ++ {xt}.int, {bl}⟩"
        tq0 = f"⟨{ta}.nodes ++ {yt}.nodes, {ta}.int ++ {yt}.int, {bl}⟩"
        tq0r = f"⟨{yt}.nodes ++ {ta}.nodes, {yt}.int ++ {ta}.int, {bl}⟩"
        tq1 = f"⟨{yt}.nodes ++ {tb}.nodes, {yt}.int ++ {tb}.int, {bl}⟩"
        plug0 = (
            f"(plug {envk} {ta}.nodes {xt}.nodes {yt}.nodes {ta}.int {xt}.int {yt}.int {bl} "
            f"{xt}.bnd {sk[2]} {sk[3]} (Equal.toLocal _ _ _ ih) (by chk) (by chk) (by chk))"
        )
        plug1 = (
            f"(plug {envk} {yt}.nodes {ta}.nodes {tb}.nodes {yt}.int {ta}.int {tb}.int {bl} "
            f"{ta}.bnd {alt} {bet} (Equal.toLocal _ _ _ {self.call(lt, *kvs)}) (by chk) "
            "(by chk) (by chk))"
        )
        chain = (
            f"Equal.congr_s (Equal.mul_trans (Equal.mul_trans (Equal.mul_trans "
            f"(Equal.mul_trans {iso_s(f'(Net.split {spc} {H} {xt})', sp0, tp0, p0)}\n"
            f"    {plug0})\n    {iso_s(tq0, q0, tq0r, q0r)})\n    {plug1})\n"
            f"    {iso_s(tq1, q1, f'(Net.split {spc} {H} {yt})', sp1)}) (by ring) (by ring)"
        )
        ok0, ok1 = _split_ok(m, H, xt), _split_ok(m, H, yt)
        args = self.args
        fam = f"(F {args})" if args else "F"
        hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        fpos = f"(Fpos {_join(args, hyp0)} _)" if (args or hyp0) else "(Fpos _)"
        zvs = [("0" if j == m else v) for j, v in enumerate(vs)]
        kb = " ".join(f"({v} : ℕ)" for v in kvs)
        self.net_decls += [
            f"/-- A peeled copy. -/\ndef {ta} : Net := {t0.lean()}",
            f"/-- A peeled copy. -/\ndef {tb} : Net := {t1.lean()}",
        ]
        self.fam_decls[i] = "\n\n".join(
            [
                (
                    f"theorem Q{i} {self.bh} {kb} (ih : Equal {envk} {sk[2]} {xt} {sk[3]} {yt}) :\n"
                    f"    Equal {envk} {sk1[2]} (Net.split {spc} {H} {xt}) {sk1[3]} "
                    f"(Net.split {spc} {H} {yt}) :=\n  {chain}"
                ),
                (
                    f"theorem P{i} {self.bh} : ∀ {vb} : ℕ, "
                    f"Equal {self.env_at(vs)} {sxt} {xt} {syt} {yt} "
                    f":= by\n  intro {vb}\n  induction {name} with\n"
                    f"  | zero => exact Equal.of_zero_at {fam} {m} {H} [{', '.join(zvs)}] "
                    f"(by simp) {xt} "
                    f"{yt} {ok0} {ok1} (by decide +kernel) (Equal.congr_s {self.call(lz, *zvs)} "
                    "(by ring) (by ring))\n"
                    f"  | succ k_ ih => exact Equal.of_split_at {fam} {m} {H} k_ "
                    f"[{', '.join(kvs)}] "
                    "(by simp) "
                    f"{xt} {yt} {ok0} {ok1} (fun _ _ _ => Fam.dimv_pos _ _ _ {fpos}) "
                    f"{self.call(f'Q{i}', *kvs, 'ih')}"
                ),
            ]
        )
        if i == 0:
            self.top = f"P{i}"
        return f"P{i}"

    def tower_cut(
        self, x: Any, zn: Any, rest: Sequence[Any]
    ) -> tuple[Any, int, tuple[int, ...], str]:
        """The split spider of ``zn`` in ``rest``, the boundary leg of ``zn`` its unfused part
        takes, the legs the split adds and the unfusion's form: ``zout`` (a Z spider's boundary
        output), ``zin`` (a Z spider's plain boundary input) or ``xout`` (an X spider's boundary
        output)."""
        from archytaszx.semantics.lean_net import _head, _tail

        xs = _head(zn.kind) == "XB"
        if xs and zn.kind[1]:
            raise NetUnsupported("an X spider meeting the node box with bundled outputs")
        cs1 = tuple(zn.kind[-1])
        i1 = tuple(zn.ins[: len(zn.ins) - len(cs1)])
        o = next((lab for lab in zn.outs if lab in x.bnd), None)
        mode = "xout" if xs else "zout"
        if o is None and not xs:
            o = next((lab for lab in i1 if lab in x.bnd), None)
            mode = "zin"
        if o is None:
            raise NetUnsupported("the spider meeting the node box has no boundary leg")
        found = [n for n in rest if _head(n.kind) == _head(zn.kind) and n.outs == zn.outs]
        if len(found) != 1:
            raise NetUnsupported("the split spider is not found")
        zs = found[0]
        es = tuple(lab for lab in zs.ins if lab not in zn.ins)
        if not es:
            raise NetUnsupported("the split spider gains no leg")
        t1 = _tail(zn.ins, cs1)
        if tuple(zs.ins) != i1 + tuple(t1) + es or tuple(zs.kind[-1]) != cs1 + ((),) * len(es):
            raise NetUnsupported("the split spider's legs are not the unfused form")
        if xs and zs.kind[1]:
            raise NetUnsupported("the split X spider has bundled outputs")
        return zs, o, es, mode

    @staticmethod
    def tower_leg(x: Any, zn: Any) -> int | None:
        """A boundary output of ``zn``, or for a Z spider a plain boundary input; None if
        neither."""
        from archytaszx.semantics.lean_net import _head

        o = next((lab for lab in zn.outs if lab in x.bnd), None)
        if o is None and _head(zn.kind) == "ZB":
            plain = zn.ins[: len(zn.ins) - len(zn.kind[-1])]
            o = next((lab for lab in plain if lab in x.bnd), None)
        return o

    def tower_target(self, x: Any, zn: Any, spiders: Sequence[Any], held: Sequence[Any]) -> Any:
        """The phaseless spider of ``spiders`` with a boundary leg and ``zn``'s kind that
        phaseless ``zn`` meets at one summed plain leg (:meth:`tower_shared`)."""
        from archytaszx.semantics.lean_net import _head

        for zm in spiders:
            if any(zm is h for h in held) or _head(zm.kind) != _head(zn.kind):
                continue
            if zn.ph or zm.ph or self.tower_shared(zn, zm, x) is None:
                continue
            return zm
        raise NetUnsupported(
            "the spider meeting the node box has no boundary leg and no neighbour of its colour "
            "with one"
        )

    @staticmethod
    def tower_shared(a: Any, b: Any, x: Any) -> int | None:
        """The one summed label joining a plain leg of ``a`` and one of ``b`` (``a``'s output
        and ``b``'s input for X spiders without bundled outputs); None if there is not one."""
        from archytaszx.semantics.lean_net import _head

        if _head(a.kind) == "XB":
            if a.kind[1] or b.kind[1]:
                return None
            ao = tuple(a.outs)
            bi = tuple(b.ins[: len(b.ins) - len(b.kind[2])])
            both = [lab for lab in ao if lab in bi]
        else:
            al = (*a.outs, *a.ins[: len(a.ins) - len(a.kind[1])])
            bl = (*b.outs, *b.ins[: len(b.ins) - len(b.kind[1])])
            both = [lab for lab in al if lab in bl]
        both = [lab for lab in both if lab in x.summed]
        return both[0] if len(both) == 1 else None

    def tower_fuse(self, envk: str, a: Any, b: Any, w: int) -> tuple[Any, str]:
        """The spider fusing phaseless ``a`` and ``b`` along ``w`` and the local equation
        (``fusionZG`` or ``fusionXG``) from the two to it."""
        from archytaszx.semantics.lean_net import LNode, _head, _list, _xk, _zk

        chk = "(by chk)"
        if _head(a.kind) == "ZB":
            c1, c2 = tuple(a.kind[1]), tuple(b.kind[1])
            i1, t1 = tuple(a.ins[: len(a.ins) - len(c1)]), tuple(a.ins[len(a.ins) - len(c1) :])
            i2, t2 = tuple(b.ins[: len(b.ins) - len(c2)]), tuple(b.ins[len(b.ins) - len(c2) :])
            o3 = tuple(lab for lab in (*a.outs, *b.outs) if lab != w)
            i3 = tuple(lab for lab in (*i1, *i2) if lab != w)
            f = LNode(_zk(c1 + c2), o3, i3 + t1 + t2, a.dim, 0)
            iface = tuple(dict.fromkeys(f.labels()))
            text = (
                f"fusionZG {envk} {self.fmt_cs(c1)} {self.fmt_cs(c2)} 0 0 0 {a.dim} {w} "
                f"{_list(a.outs)} {_list(i1)} {_list(t1)} {_list(b.outs)} {_list(i2)} "
                f"{_list(t2)} {_list(o3)} {_list(i3)} {_list(iface)} "
                + " ".join([chk] * 9)
                + " (by phs)"
            )
            return f, text
        ci1, ci2 = tuple(a.kind[2]), tuple(b.kind[2])
        o1, o2 = tuple(a.outs), tuple(b.outs)
        i1, t1 = tuple(a.ins[: len(a.ins) - len(ci1)]), tuple(a.ins[len(a.ins) - len(ci1) :])
        i2, t2 = tuple(b.ins[: len(b.ins) - len(ci2)]), tuple(b.ins[len(b.ins) - len(ci2) :])
        o3 = tuple(lab for lab in o1 if lab != w) + o2
        i3 = i1 + tuple(lab for lab in i2 if lab != w)
        f = LNode(_xk((), ci1 + ci2), o3, i3 + t1 + t2, a.dim, 0)
        iface = tuple(dict.fromkeys(f.labels()))
        hyp_d = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        pos = f"(Fpos {_join(self.args, hyp_d)} _)" if (self.args or hyp_d) else "(Fpos _)"
        text = (
            f"fusionXG {envk} [] {self.fmt_cs(ci1)} [] {self.fmt_cs(ci2)} 0 0 0 {a.dim} {w} "
            f"{_list(o1)} [] {_list(i1)} {_list(t1)} {_list(o2)} [] {_list(i2)} {_list(t2)} "
            f"{_list(o3)} {_list(i3)} {_list(iface)} "
            + " ".join([chk] * 4)
            + f" (Fam.env_dimv_pos _ _ _ {pos}) "
            + " ".join([chk] * 10)
            + " (by phs)"
        )
        return f, text

    def tower_move(
        self,
        envk: str,
        x: Any,
        zn: Any,
        zm: Any,
        rest: Sequence[Any],
        ints: tuple[int, ...],
        others: Sequence[Any],
        nb: tuple[int, ...],
    ) -> tuple[Any, ...]:
        """The legs the split adds to ``zn`` moved onto ``zm`` through the spider fusing the
        two (fused, reordered, unfused): the network before (joining label last), the joining
        label, the fusion step, the fused network, the reordered network, the unfusion step,
        the network after, the two split spiders and ``zm``'s split spider with both spiders'
        added legs."""
        from archytaszx.semantics.lean_net import LNet, LNode, _head, _list

        def split_of(z: Any) -> Any:
            found = [n for n in rest if _head(n.kind) == _head(z.kind) and n.outs == z.outs]
            if len(found) != 1:
                raise NetUnsupported("the split spider is not found")
            return found[0]

        def lit(nodes: Sequence[Any]) -> str:
            return "[" + ", ".join(n.lean() for n in nodes) + "]"

        sn, sm = split_of(zn), split_of(zm)
        w = self.tower_shared(zn, zm, x)
        assert w is not None
        en = tuple(lab for lab in sn.ins if lab not in zn.ins)
        tail = tuple(zn.kind[-1]) + ((),) * len(en)
        if not en or tuple(sn.ins) != tuple(zn.ins) + en or tuple(sn.kind[-1]) != tail:
            raise NetUnsupported("the split spider's legs are not the unfused form")
        kind = list(sm.kind)
        kind[-1] = tuple(sm.kind[-1]) + ((),) * len(en)
        sm2 = LNode(tuple(kind), sm.outs, tuple(sm.ins) + en, sm.dim, sm.ph)
        ctx = tuple(n for n in rest if n is not sn and n is not sm) + tuple(others)
        ic = tuple(lab for lab in ints if lab != w)
        f1, fuse1 = self.tower_fuse(envk, sn, sm, w)
        f2, fuse2 = self.tower_fuse(envk, zn, sm2, w)
        before = LNet(ctx + (sn, sm), ic + (w,), nb)
        fused = LNet(ctx + (f1,), ic, nb)
        refused = LNet(ctx + (f2,), ic, nb)
        after = LNet(ctx + (zn, sm2), ic + (w,), nb)
        bl = _list(nb)
        iface1 = tuple(dict.fromkeys(f1.labels()))
        iface2 = tuple(dict.fromkeys(f2.labels()))
        step1 = (
            f"(plug {envk} {lit(ctx)} {lit([sn, sm])} {lit([f1])} {_list(ic)} [{w}] [] {bl} "
            f"{_list(iface1)} 1 1 (fun τ hτ => ({fuse1}) τ hτ) (by chk) (by chk) (by chk))"
        )
        step2 = (
            f"(plug {envk} {lit(ctx)} {lit([f2])} {lit([zn, sm2])} {_list(ic)} [] [{w}] {bl} "
            f"{_list(iface2)} 1 1 (fun τ hτ => (({fuse2}) τ hτ).symm) (by chk) (by chk) "
            "(by chk))"
        )
        return before, w, step1, fused, refused, step2, after, sn, sm, sm2

    def tower_fusion(
        self, envk: str, zn: Any, zs: Any, o: int, w: int, es: tuple[int, ...], mode: str
    ) -> tuple[Any, Any, str]:
        """``zn`` with its leg ``o`` renamed ``w``, the spider on ``o``, ``w`` and ``es``, and
        the local equation fusing the two into ``zs`` (``fusionZG`` or ``fusionXG``)."""
        from archytaszx.semantics.lean_net import LNode, _list, _tail, _xk, _zk

        cs1 = tuple(zn.kind[-1])
        t1 = _tail(zn.ins, cs1)
        i1 = tuple(zn.ins[: len(zn.ins) - len(cs1)])
        cs2 = self.fmt_cs(((),) * len(es))
        iface = tuple(dict.fromkeys(zs.labels()))
        chk = " ".join(["(by chk)"] * 9)
        if mode == "zin":
            ia = tuple(w if lab == o else lab for lab in i1)
            za = LNode(zn.kind, zn.outs, ia + tuple(t1), zn.dim, zn.ph)
            zb = LNode(_zk(((),) * len(es)), (), (o, w, *es), zs.dim, 0)
            fusion = (
                f"fusionZG {envk} {self.fmt_cs(cs1)} {cs2} {za.ph} {zb.ph} "
                f"{zs.ph} {zs.dim} {w} {_list(zn.outs)} {_list(ia)} {_list(t1)} [] "
                f"{_list((o, w))} {_list(es)} {_list(zs.outs)} {_list(i1)} {_list(iface)} "
                "(by chk) (by chk) (by chk) (by chk) (by chk) (by chk) (by chk) (by chk) "
                "(by chk) (by phs)"
            )
            return za, zb, fusion
        o1 = tuple(w if lab == o else lab for lab in zn.outs)
        za = LNode(zn.kind, o1, zn.ins, zn.dim, zn.ph)
        if mode == "zout":
            zb = LNode(_zk(((),) * len(es)), (o,), (w, *es), zs.dim, 0)
            fusion = (
                f"fusionZG {envk} {self.fmt_cs(cs1)} {cs2} {za.ph} {zb.ph} {zs.ph} "
                f"{zs.dim} {w} {_list(o1)} {_list(i1)} {_list(t1)} {_list(zb.outs)} {_list((w,))} "
                f"{_list(es)} {_list(zs.outs)} {_list(i1)} {_list(iface)} {chk} (by phs)"
            )
            return za, zb, fusion
        zb = LNode(_xk((), ((),) * len(es)), (o,), (w, *es), zs.dim, 0)
        hyp_d = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        pos = f"(Fpos {_join(self.args, hyp_d)} _)" if (self.args or hyp_d) else "(Fpos _)"
        fusion = (
            f"fusionXG {envk} [] {self.fmt_cs(cs1)} [] {cs2} {za.ph} {zb.ph} "
            f"{zs.ph} {zs.dim} {w} {_list(o1)} [] {_list(i1)} {_list(t1)} {_list(zb.outs)} [] "
            f"{_list((w,))} {_list(es)} {_list(zs.outs)} {_list(i1)} {_list(iface)} "
            "(by chk) (by chk) (by chk) (by chk) "
            f"(Fam.env_dimv_pos _ _ _ {pos}) (by chk) (by chk) (by chk) (by chk) (by chk) "
            "(by chk) (by chk) (by chk) (by chk) (by chk) (by phs)"
        )
        return za, zb, fusion

    @staticmethod
    def tower_open_leg(x: Any, zn: Any) -> tuple[int, Any, int] | None:
        """For a Z spider ``zn`` without a boundary leg: a summed plain leg ``u`` of it that is
        the input of an F node of ``x`` whose output is a boundary label, as ``(u, F node,
        that label)``; None if there is none."""
        from archytaszx.semantics.lean_net import _head

        if _head(zn.kind) != "ZB":
            return None
        plain = (*zn.outs, *zn.ins[: len(zn.ins) - len(zn.kind[-1])])
        for u in plain:
            if u not in x.summed:
                continue
            for f in x.nodes:
                if f.kind == "F" and tuple(f.ins) == (u,) and f.outs[0] in x.bnd:
                    return u, f, f.outs[0]
        return None

    def tower_cut_open(
        self, x: Any, zn: Any, u: int, rest: Sequence[Any]
    ) -> tuple[Any, int, tuple[int, ...], str]:
        """:meth:`tower_cut` at the summed leg ``u`` of ``zn`` (``zout`` when ``u`` is an
        output, else ``zin``)."""
        from archytaszx.semantics.lean_net import _head, _tail

        cs1 = tuple(zn.kind[-1])
        i1 = tuple(zn.ins[: len(zn.ins) - len(cs1)])
        mode = "zout" if u in zn.outs else "zin"
        found = [n for n in rest if _head(n.kind) == _head(zn.kind) and n.outs == zn.outs]
        if len(found) != 1:
            raise NetUnsupported("the split spider is not found")
        zs = found[0]
        es = tuple(lab for lab in zs.ins if lab not in zn.ins)
        t1 = _tail(zn.ins, cs1)
        if not es or tuple(zs.ins) != i1 + tuple(t1) + es:
            raise NetUnsupported("the split spider's legs are not the unfused form")
        return zs, u, es, mode

    def tower_opening(
        self, envk: str, kvs: Sequence[str], zb: Any, w: int, f: Any
    ) -> tuple[list[Any], Any, str, Any, Any]:
        """The F chain ``F (w -> w1), F (w1 -> w2), F (w2 -> w3), F (w3 -> w4)`` put before
        ``zb`` on its leg ``w`` (four F boxes are the identity): the first F box, the other
        three, ``zb`` on ``w4``, the local equation from ``zb`` to them (``Equal.toLocal`` of
        the normaliser's proof on the two small networks) and the two networks."""
        from archytaszx.semantics.lean_net import LNet, LNode

        out = self.out
        ws = [out.fresh_like(w) for _ in range(4)]
        chain = [w, *ws]
        fs = [LNode(f.kind, (chain[j + 1],), (chain[j],), f.dim, f.ph) for j in range(4)]
        zb2 = LNode(
            zb.kind,
            tuple(ws[3] if lab == w else lab for lab in zb.outs),
            tuple(ws[3] if lab == w else lab for lab in zb.ins),
            zb.dim,
            zb.ph,
        )
        iface = tuple(dict.fromkeys(zb.labels()))
        a = LNet((zb,), (), iface)
        b = LNet((*fs, zb2), tuple(ws), iface)
        i = len(self.fam_decls)
        at, bt = f"T{i}oa", f"T{i}ob"
        self.net_decls += [
            f"/-- A spider before an opening. -/\ndef {at} : Net := {a.lean()}",
            f"/-- The spider after four F boxes on one leg. -/\ndef {bt} : Net := {b.lean()}",
        ]
        one = sp.Integer(1)
        lj = self.fam(a, at, b, bt, (one, one, "1", "1"))
        eq = f"(Equal.toLocal _ _ _ {self.call(lj, *kvs)})"
        return [fs[0]], (fs[1], fs[2], fs[3], zb2), eq, a, b

    def tower(
        self,
        i: int,
        x: Any,
        xt: str,
        y: Any,
        yt: str,
        sc: Any,
        m: int,
        H: int,
        vs: list[str],
        lz: str,
        ratios: tuple[Any, Any],
    ) -> str:
        """The lemma ``P{i}`` for a node box along ``m`` whose copies meet Z or X spiders of
        ``x`` at their bundled inputs: zero by the zero networks; ``k + 1`` by splitting a copy
        off, unfusing each split spider at a boundary leg (:meth:`tower_fusion`) so that ``x``
        at ``k``, those legs renamed to the new wires, is a region, the induction hypothesis
        plugged there, and the rest normalised against ``y``'s split."""
        from archytaszx.semantics.lean_net import (
            LNet,
            _head,
            _list,
            _pairs,
            _perm_to_bijection,
            _rename_net,
            _split_net,
        )

        out = self.out
        isb = out.isb(m)
        spiders = [
            n
            for n in x.nodes
            if _head(n.kind) in ("ZB", "XB") and any(isb(lab) and lab in x.summed for lab in n.ins)
        ]
        if not spiders:
            raise NetUnsupported("a node box meeting no Z or X spider")
        if any(_head(n.kind) == "Bun" and n.kind[1] != m for n in x.nodes):
            raise NetUnsupported("towers along two multiplicities")
        sp0, sp1 = _split_net(x, m, isb, H), _split_net(y, m, isb, H)
        others = [n for n in x.nodes if all(n is not z for z in spiders)]
        rest = list(sp0.nodes)
        for n in others:
            if n not in rest:
                raise NetUnsupported("the split network does not contain the network")
            rest.remove(n)
        spc = f"(SpC {m})"
        kvs = [("k_" if j == m else v) for j, v in enumerate(vs)]
        envk = self.env_at(kvs)
        sk = self.scal_at(sc, m, "k_", sp.Symbol("k_"))
        sk1 = self.scal_at(sc, m, "(k_ + 1)", sp.Symbol("k_") + 1)
        al, be = ratios
        alt, bet = _paren(out.text(al)), _paren(out.text(be))
        bnd = sp0.bnd
        bl = _list(bnd)

        def iso_s(a_text: str, a: Any, b_text: str, b: Any) -> str:
            return out.iso_b(envk, a_text, a, b_text, b)

        def lit(nodes: Sequence[Any]) -> str:
            return "[" + ", ".join(n.lean() for n in nodes) + "]"

        steps: list[str] = []
        ints = tuple(sp0.summed)
        prev_t, prev = f"(Net.split {spc} {H} {xt})", sp0
        held = [z for z in spiders if self.tower_leg(x, z) is None]
        opened: dict[int, tuple[int, Any, int]] = {}
        for zn in held:
            try:
                self.tower_target(x, zn, spiders, held)
            except NetUnsupported:
                got = self.tower_open_leg(x, zn)
                if got is None:
                    fused = self.tower_prefuse(i, x, xt, y, yt, sc, zn)
                    if fused is None:
                        raise
                    return fused
                opened[id(zn)] = got
        held = [z for z in held if id(z) not in opened]
        for j, zn in enumerate(held):
            zm = self.tower_target(x, zn, spiders, held)
            mv = self.tower_move(envk, x, zn, zm, rest, ints, others, bnd)
            names = [f"T{i}m{j}{c}" for c in "abcd"]
            notes = [
                "A split network before a leg move.",
                "A split network with two spiders fused.",
                "The fused spider with its legs reordered.",
                "A split network after a leg move.",
            ]
            for nm, note, net in zip(names, notes, (mv[0], mv[3], mv[4], mv[6]), strict=True):
                self.net_decls.append(f"/-- {note} -/\ndef {nm} : Net := {net.lean()}")
            steps += [
                iso_s(prev_t, prev, names[0], mv[0]),
                mv[2],
                iso_s(names[1], mv[3], names[2], mv[4]),
                mv[5],
            ]
            prev_t, prev = names[3], mv[6]
            ints = tuple(mv[6].summed)
            rest[:] = [n for n in rest if n is not mv[7] and n is not mv[8]] + [mv[9]]
            others.append(zn)
        cuts = []
        for zn in spiders:
            if any(zn is h for h in held):
                continue
            if id(zn) in opened:
                cut = self.tower_cut_open(x, zn, opened[id(zn)][0], rest)
            else:
                cut = self.tower_cut(x, zn, rest)
            rest.remove(cut[0])
            cuts.append((zn, *cut))
        copy = list(rest)
        one = len(cuts) == 1
        done: tuple[Any, ...] = ()
        mapping: dict[int, int] = {}
        zbs: list[Any] = []
        for j, (zn, zs, o, es, mode) in enumerate(cuts):
            w = out.fresh_like(o)
            mapping[o] = w
            za, zb, fusion = self.tower_fusion(envk, zn, zs, o, w, es, mode)
            zbs.append(zb)
            ctx = tuple(copy) + tuple(others) + done + tuple(c[1] for c in cuts[j + 1 :])
            n1 = LNet(ctx + (zs,), ints, bnd)
            n2 = LNet(ctx + (za, zb), ints + (w,), bnd)
            n1t, n2t = (f"T{i}s", f"T{i}u") if one else (f"T{i}s{j}", f"T{i}u{j}")
            self.net_decls += [
                f"/-- The split network, its spider last. -/\ndef {n1t} : Net := {n1.lean()}",
                (
                    f"/-- The split network with its spider unfused. -/\ndef {n2t} : Net := "
                    f"{n2.lean()}"
                ),
            ]
            iface = tuple(dict.fromkeys(zs.labels()))
            steps.append(iso_s(prev_t, prev, n1t, n1))
            steps.append(
                f"(plug {envk} {lit(ctx)} {lit([zs])} {lit([za, zb])} {_list(ints)} [] "
                f"[{w}] {bl} {_list(iface)} 1 1 (fun τ hτ => (({fusion}) τ hτ).symm) (by chk) "
                "(by chk) (by chk))"
            )
            done += (za, zb)
            ints += (w,)
            prev_t, prev = n2t, n2
            if id(zn) in opened:
                _u, fnode, o_out = opened[id(zn)]
                head, tail, eq, na, nb = self.tower_opening(envk, kvs, zb, w, fnode)
                mapping[o_out] = head[0].outs[0]
                done = done[:-1]
                ctx = tuple(copy) + tuple(others) + done + tuple(c[1] for c in cuts[j + 1 :])
                n5 = LNet(ctx + (zb,), ints, bnd)
                n6 = LNet(ctx + tuple(head) + tail, ints + na.summed + nb.summed, bnd)
                n5t, n6t = f"T{i}o{j}", f"T{i}p{j}"
                self.net_decls += [
                    f"/-- The network before its opening. -/\ndef {n5t} : Net := {n5.lean()}",
                    f"/-- The network after its opening. -/\ndef {n6t} : Net := {n6.lean()}",
                ]
                steps.append(iso_s(prev_t, prev, n5t, n5))
                steps.append(
                    f"(plug {envk} {lit(ctx)} {lit([zb])} {lit([*head, *tail])} {_list(ints)} [] "
                    f"{_list(nb.summed)} {bl} {_list(nb.bnd)} 1 1 {eq} (by chk) (by chk) "
                    "(by chk))"
                )
                done += tuple(head) + tail
                ints += tuple(nb.summed)
                prev_t, prev = n6t, n6
                zbs.pop()
                zbs.extend((*tail, fnode))
        for lab in y.summed:
            mapping.setdefault(lab, out.fresh_like(lab))
        pairs = _perm_to_bijection(mapping)
        pt = _pairs(pairs)
        rx, ry = _rename_net(x, pairs), _rename_net(y, pairs)
        ctx3 = tuple(copy) + tuple(zbs)
        ic3 = tuple(lab for lab in prev.summed if lab not in set(rx.summed))
        n3 = LNet(ctx3 + rx.nodes, ic3 + rx.summed, bnd)
        n4 = LNet(ctx3 + ry.nodes, ic3 + ry.summed, bnd)

        def plug_text(t: str) -> str:
            return (
                f"⟨{lit(ctx3)} ++ (Net.rename {pt} {t}).nodes, {_list(ic3)} ++ "
                f"(Net.rename {pt} {t}).int, {bl}⟩"
            )

        hr = f"(Equal.rename {envk} {pt} {xt} {yt} (by chk) (by chk) ih)"
        plug = (
            f"(plug {envk} {lit(ctx3)} (Net.rename {pt} {xt}).nodes (Net.rename {pt} {yt}).nodes "
            f"{_list(ic3)} (Net.rename {pt} {xt}).int (Net.rename {pt} {yt}).int {bl} "
            f"(Net.rename {pt} {xt}).bnd {sk[2]} {sk[3]} (Equal.toLocal _ _ _ {hr}) (by chk) "
            "(by chk) (by chk))"
        )
        rt = f"T{i}r"
        self.net_decls.append(
            f"/-- The rest after the hypothesis. -/\ndef {rt} : Net := {n4.lean()}"
        )
        lt = self.fam(n4, rt, sp1, f"(Net.split {spc} {H} {yt})", (al, be, alt, bet))
        steps += [
            iso_s(prev_t, prev, plug_text(xt), n3),
            plug,
            iso_s(plug_text(yt), n4, rt, n4),
            self.call(lt, *kvs),
        ]
        chain = steps[0]
        for t in steps[1:]:
            chain = f"(Equal.mul_trans {chain}\n    {t})"
        chain = f"Equal.congr_s {chain} (by ring) (by ring)"
        ok0, ok1 = _split_ok(m, H, xt), _split_ok(m, H, yt)
        args = self.args
        fam = f"(F {args})" if args else "F"
        hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        fpos = f"(Fpos {_join(args, hyp0)} _)" if (args or hyp0) else "(Fpos _)"
        zvs = [("0" if j == m else v) for j, v in enumerate(vs)]
        kb = " ".join(f"({v} : ℕ)" for v in kvs)
        vb = " ".join(vs)
        name = vs[m]
        _mx, _my, sxt, syt = sc
        self.fam_decls[i] = "\n\n".join(
            [
                (
                    f"theorem Q{i} {self.bh} {kb} (ih : Equal {envk} {sk[2]} {xt} {sk[3]} {yt}) :\n"
                    f"    Equal {envk} {sk1[2]} (Net.split {spc} {H} {xt}) {sk1[3]} "
                    f"(Net.split {spc} {H} {yt}) :=\n  {chain}"
                ),
                (
                    f"theorem P{i} {self.bh} : ∀ {vb} : ℕ, "
                    f"Equal {self.env_at(vs)} {sxt} {xt} {syt} {yt} "
                    f":= by\n  intro {vb}\n  induction {name} with\n"
                    f"  | zero => exact Equal.of_zero_at {fam} {m} {H} [{', '.join(zvs)}] "
                    f"(by simp) {xt} "
                    f"{yt} {ok0} {ok1} (by decide +kernel) (Equal.congr_s {self.call(lz, *zvs)} "
                    "(by ring) (by ring))\n"
                    f"  | succ k_ ih => exact Equal.of_split_at {fam} {m} {H} k_ "
                    f"[{', '.join(kvs)}] "
                    "(by simp) "
                    f"{xt} {yt} {ok0} {ok1} (fun _ _ _ => Fam.dimv_pos _ _ _ {fpos}) "
                    f"{self.call(f'Q{i}', *kvs, 'ih')}"
                ),
            ]
        )
        if i == 0:
            self.top = f"P{i}"
        return f"P{i}"

    def tower_prefuse(
        self, i: int, x: Any, xt: str, y: Any, yt: str, sc: Any, zn: Any
    ) -> str | None:
        """The lemma ``P{i}`` through ``fusionZG`` of the phaseless Z spider ``zn`` with a
        phaseless plain Z spider of ``x`` holding a boundary leg and meeting ``zn`` at one summed
        label, then the lemma of the fused network against ``y``; None without such a spider."""
        from archytaszx.semantics.lean_net import LNet, LNode, _head, _list

        if _head(zn.kind) != "ZB" or zn.ph:
            return None
        plain_n = (*zn.outs, *zn.ins[: len(zn.ins) - len(zn.kind[1])])
        zm, w = None, None
        for n in x.nodes:
            if n is zn or n.kind != "Z" or n.ph or n.dim != zn.dim:
                continue
            legs = (*n.outs, *n.ins)
            if not any(lab in x.bnd for lab in legs):
                continue
            both = [lab for lab in plain_n if lab in legs and lab in x.summed]
            if len(both) == 1 and plain_n.count(both[0]) == 1 and legs.count(both[0]) == 1:
                zm, w = n, both[0]
                break
        if zm is None or w is None:
            return None
        vs = self.var_names()
        vb = " ".join(vs)
        env = self.env_at(vs)
        ctx = tuple(n for n in x.nodes if n is not zn and n is not zm)
        ic = tuple(lab for lab in x.summed if lab != w)
        view = LNode(("ZB", ()), zm.outs, zm.ins, zm.dim, zm.ph)
        f, fuse = self.tower_fuse(env, zn, view, w)
        before = LNet((*ctx, zn, zm), (*ic, w), x.bnd)
        fused = LNet((*ctx, f), ic, x.bnd)
        lit = "[" + ", ".join(n.lean() for n in ctx) + "]"
        pair = f"[{zn.lean()}, {zm.lean()}]"
        iface = tuple(dict.fromkeys(f.labels()))
        step = (
            f"(plug {env} {lit} {pair} [{f.lean()}] {_list(ic)} [{w}] [] {_list(x.bnd)} "
            f"{_list(iface)} 1 1 (fun τ hτ => ({fuse}) τ hτ) (by chk) (by chk) (by chk))"
        )
        ta, tb = f"T{i}e", f"T{i}f"
        self.net_decls += [
            (
                f"/-- A network with a bundled spider and its neighbour last. -/\n"
                f"def {ta} : Net := {before.lean()}"
            ),
            f"/-- The network with the two spiders fused. -/\ndef {tb} : Net := {fused.lean()}",
        ]
        lj = self.fam(fused, tb, y, yt, sc)
        _mx, _my, sxt, syt = sc
        iso = self.out.iso_b(env, xt, x, ta, before)
        self.fam_decls[i] = (
            f"theorem P{i} {self.bh} : ∀ {vb} : ℕ, Equal {env} {sxt} {xt} {syt} {yt} :=\n"
            f"  fun {vb} => Equal.congr_s (Equal.mul_trans (Equal.mul_trans {iso}\n"
            f"    {step})\n    {self.call(lj, *vs)}) (by ring) (by ring)"
        )
        if i == 0:
            self.top = f"P{i}"
        return f"P{i}"

    @staticmethod
    def fmt_cs(cs: Sequence[Any]) -> str:
        """Chains as a Lean list of lists."""
        return "[" + ", ".join("[" + ", ".join(map(str, c)) + "]" for c in cs) + "]"

    def port(
        self, i: int, x: Any, xt: str, y: Any, yt: str, sc: Any, m: int, H: int, vs: list[str]
    ) -> str:
        """The lemma ``P{i}`` for a port box along ``m``: zero, one copy by the split's zero,
        more copies by ``Equal.of_port_at`` from the induction hypothesis."""
        from archytaszx.semantics.lean_net import _split_net, _zero_net

        out = self.out
        isb = out.isb(m)
        px, py = _port_legs(x, m, isb), _port_legs(y, m, isb)
        if px is None or py is None or sorted(px) != sorted(py):
            raise NetUnsupported("a port box the port step does not reach")
        mx, my, sxt, syt = sc
        al, be = self.ratio(mx, m), self.ratio(my, m)
        if simplify(al - be) != 0:
            raise NetUnsupported("a port box whose scalars grow unequally")
        alt = _paren(out.text(al))
        spc = f"(SpC {m})"
        zx, zy = _zero_net(x, m, isb), _zero_net(y, m, isb)
        lz = self.fam(
            zx, f"(Net.zero {spc} {xt})", zy, f"(Net.zero {spc} {yt})", self.scal_at(sc, m, "0", 0)
        )
        sx, sy = _split_net(x, m, isb, H), _split_net(y, m, isb, H)
        H2 = 2 * H
        for net in (sx, sy):
            for lab in (*net.summed, *net.bnd, *(q for n in net.nodes for q in n.labels())):
                if out.label_chain(lab)[:1] == (m,):
                    out.peel_reg(lab, H2)
        sxt_, syt_ = f"(Net.split {spc} {H} {xt})", f"(Net.split {spc} {H} {yt})"
        l1 = self.fam(
            _zero_net(sx, m, isb),
            f"(Net.zero {spc} {sxt_})",
            _zero_net(sy, m, isb),
            f"(Net.zero {spc} {syt_})",
            self.scal_at(sc, m, "1", 1),
        )
        args = self.args
        fam = f"(F {args})" if args else "F"
        hyp0 = " ".join(f"(by omega : 0 < {n})" for n in self.dnames)
        fpos = f"(Fpos {_join(args, hyp0)})" if (args or hyp0) else "Fpos"
        name = vs[m]
        zvs = [("0" if j == m else v) for j, v in enumerate(vs)]
        kvs = [("k_" if j == m else v) for j, v in enumerate(vs)]
        jvs = [("(j_ + 1)" if j == m else v) for j, v in enumerate(vs)]
        vb = " ".join(vs)

        def ok(h: int, t: str) -> str:
            return _split_ok(m, h, t)

        self.fam_decls[i] = (
            f"theorem P{i} {self.bh} : ∀ {vb} : ℕ, Equal {self.env_at(vs)} {sxt} {xt} {syt} {yt} "
            f":= by\n  intro {vb}\n  induction {name} with\n"
            f"  | zero => exact Equal.of_zero_at {fam} {m} {H} [{', '.join(zvs)}] (by simp) {xt} "
            f"{yt} {ok(H, xt)} {ok(H, yt)} (by decide +kernel) (Equal.congr_s "
            f"{self.call(lz, *zvs)} (by ring) (by ring))\n"
            f"  | succ k_ ih =>\n    refine Equal.of_split_at {fam} {m} {H} k_ [{', '.join(kvs)}] "
            f"(by simp) {xt} {yt} {ok(H, xt)} {ok(H, yt)} (fun _ _ _ => Fam.dimv_pos _ _ _ "
            f"({fpos} _)) ?_\n    cases k_ with\n"
            f"    | zero => exact Equal.of_zero_at {fam} {m} {H2} [{', '.join(zvs)}] (by simp) "
            f"{sxt_} {syt_} {ok(H2, sxt_)} {ok(H2, syt_)} (by decide +kernel) "
            f"(Equal.congr_s {self.call(l1, *zvs)} (by ring) (by ring))\n"
            f"    | succ j_ => exact Equal.congr_s (Equal.smul {alt} (Equal.of_port_at {fam} {m} "
            f"{H} (j_ + 1) [{', '.join(jvs)}] (by simp) (by omega) {fpos} {xt} {yt} {ok(H, xt)} "
            f"{ok(H, yt)} (Spec.portOK_struct _ {m} _ _ {xt} {yt} "
            f"(by decide +kernel : Spec.portOK {spc} {xt} {yt} = true)) ih)) (by ring) (by ring)"
        )
        if i == 0:
            self.top = f"P{i}"
        return f"P{i}"

    def rule_pre(self, p: int, unfold: str, rho: str) -> str:
        """The tactic lines splitting phase vector ``p``'s rule off its stored entries."""
        rule = self.rules[p] if p < len(self.rules) else None
        if rule is None:
            return f"rw [show rV {rho} (RL {p}) j = 1 by simp [rV, rEv, RL], mul_one]\n    "
        if cp_data(rule) is not None:
            return (
                f"rw [show RL {p} = ({_lean_dm(rule[0])}, {_lean_ints(list(rule[1]))}) from rfl, "
                f"rV_mark, mul_one]\n    "
            )
        from archytaszx.algebra.phase import INDEX

        k = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
        spec = self.out.phase_specs[p][1]
        assert spec is not None
        text = self.out.sym.render(spec.xreplace({INDEX: k}), "ℝ", "ℝ")
        dm, cs = _lean_dm(rule[0]), _lean_ints(list(rule[1]))
        then = " <;> " if rule[0][0] == 1 and not any(rule[0][1]) else "; "
        return (
            f"simp only [{unfold}, Φ]\n    have hr := rule_ex {rho} {dm} {cs} (fun k : ℕ => "
            f"{text}) (fun k => by simp [DMon.den, npow, ρ, rEv]{then}push_cast{then}ring) "
            f"(by decide) j\n    try simp only at hr\n    rw [ex_add, hr, show RL {p} = "
            f"({dm}, {cs}) from rfl]\n    congr 1\n    "
        )

    def cp_closed(self) -> None:
        """Each phase vector of ``cp_rows`` whose phases are ``cpNum q j % M / M`` on its ``D``
        indices (:meth:`cp_exact`) gets the closed form `cp_text` as its ``Φ`` body in place of
        its table or case chain; tables no longer read are dropped. Fills ``cp_forms``."""
        self.cp_forms = {}
        out = self.out
        for p, (big_d, q) in getattr(self, "cp_rows", {}).items():
            if not self.cp_exact(p, big_d, q):
                continue
            g = cp_text(big_d, q)
            self.cp_forms[p] = f"(fun k => {g})"
            out.phases[p] = f"fun k => ((({g} : ℤ) : ℝ) / {q[1]})"
        names = getattr(out, "table_names", {})
        live = "\n".join(out.phases)
        dead = {n for n in names.values() if not re.search(rf"\b{n}\.getD", live)}
        if dead:
            out.table_defs = [
                t
                for t in out.table_defs
                if not any(f"def {n}_" in t or f"def {n} :" in t for n in dead)
            ]

    def tab_row(
        self, p: int, row: Sequence[tuple[int, CMon, sp.Expr]], chunked: bool = False
    ) -> bool:
        """Whether ``ptOK`` holds for phase vector ``p``'s flat table (with ``chunked``, one
        read in chunks) and stored ``row``."""
        from archytaszx.semantics.lean_net import TABLE_CHUNK

        tab = getattr(self.out, "phase_tables", {}).get(p)
        if tab is None or (len(tab[0]) > TABLE_CHUNK) != chunked:
            return False
        nums, den = tab
        keys = {j for j, _, _ in row}
        if len(keys) != len(row):
            return False
        for j, m, _ in row:
            n = nums[j] if j < len(nums) else 0
            if m != ph_c(Fraction(n, den), []):
                return False
        return all(n % den == 0 or i in keys for i, n in enumerate(nums))

    def ph_proof(
        self, p: int, row: Sequence[tuple[int, CMon, sp.Expr]], unfold: str, rho: str, gsa: str
    ) -> str:
        if not row:
            return f"simp [{unfold}, Φ, PT, phF, ex_zero]"
        if p in getattr(self, "cp_forms", {}):
            big_d, cq = self.cp_rows[p]
            qt = f"(({cq[0]}, {cq[1]}, {cq[2]}, {cq[3]}) : ℕ × ℕ × ℤ × ℕ)"
            return (
                f"simp only [{unfold}, Φ]\n    rw [show PT {p} = cpRow {big_d} {qt} by "
                "simp only [PT, List.getD_cons_succ, List.getD_cons_zero]]\n"
                f"    exact cp_phT {rho} {big_d} {qt} (by decide) _ "
                f"(by norm_num) {self.cp_forms[p]} (fun _ => rfl) j"
            )
        if self.tab_row(p, row):
            den = self.out.phase_tables[p][1]
            return (
                f"simp only [{unfold}, Φ]\n    exact tab_ph {rho} _ {den} _ (by norm_num) _ "
                "(by decide +kernel) j"
            )
        rule = self.rules[p] if p < len(self.rules) else None
        if (rule is None or cp_data(rule) is not None) and self.tab_row(p, row, chunked=True):
            from archytaszx.semantics.lean_net import TABLE_CHUNK

            nums, den = self.out.phase_tables[p]
            name = self.out.table_names[tuple(nums)]
            ok = "(by decide +kernel)"
            if p in self.cp_rows and list(nums) == [
                cp_num(self.cp_rows[p][1], j) % self.cp_rows[p][1][1]
                for j in range(self.cp_rows[p][0])
            ]:
                big_d, cq = self.cp_rows[p]
                qt = f"(({cq[0]}, {cq[1]}, {cq[2]}, {cq[3]}) : ℕ × ℕ × ℤ × ℕ)"
                ok = (
                    f"(by rw [beq_iff_eq.mp (show ({name}.flatten == (List.range {big_d}).map "
                    f"fun j => cpNum {qt} j % ({qt}.2.1 : ℤ)) = true by decide +kernel)]; "
                    f"exact ptOK_cpRow_mod {big_d} {qt} (by decide))"
                )
            return (
                f"simp only [{unfold}, Φ]\n    exact tab_phC {rho} {name} {TABLE_CHUNK} "
                f"(by norm_num) {den} _ (by norm_num) _ (by decide +kernel) {ok} j"
            )
        lines = [
            (
                f"simp only [{unfold}, Φ, PT, phF, List.getD_cons_succ, List.getD_cons_zero, "
                "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]"
            )
        ]
        indent = ""
        for idx, (j, _, v) in enumerate(row):
            q, ks, z = self.atoms.ks(v, True)
            theta = self.out.sym.render(v, "ℝ", "ℝ")
            lines.append(f"{indent}by_cases h{idx} : j = {j}")
            others = "".join(
                f"show ((({j} : ℕ) = {k}) ↔ False) from by decide, " for k, _, _ in row if k != j
            )
            lines.append(
                f"{indent}· subst h{idx}; simp only [{others}eq_self_iff_true, if_true, "
                "if_false, add_zero, List.getD_cons_succ, List.getD_cons_zero]"
            )
            if z == 0:
                lines.append(
                    f"{indent}  rw [phC_den {rho} {gsa} (fun _ => rfl) {_lean_q(q)} "
                    f"{_lean_ints(ks)} {_paren(theta)} (by first | (simp [lin, GS]; done) "
                    "| (simp [lin, GS]; push_cast; ring))]; ring"
                )
            else:
                zt = self.out.sym.render(z, "ℤ", "ℤ")
                lines.append(
                    f"{indent}  rw [phC_den_int {rho} {gsa} (fun _ => rfl) {_lean_q(q)} "
                    f"{_lean_ints(ks)} {_paren(theta)} ⟨{zt}, by first | "
                    "(simp [lin, GS]; done) | (simp [lin, GS]; push_cast; ring)⟩]; ring"
                )
            lines.append(f"{indent}· ")
            indent += "  "
        hs = ", ".join(f"h{i}" for i in range(len(row)))
        idxs = "[" + ", ".join(str(j) for j, _, _ in row) + "]"
        lines[-1] += (
            f"first | (simp [{hs}, ex_zero]; done) | (simp [{hs}, ex_zero]; first "
            f"| refine tab_zeroZ _ {idxs} _ j ?_ ?_ | refine tab_zero _ {idxs} _ j ?_ ?_) "
            f"<;> first | decide | simp [{hs}]"
        )
        return "\n    ".join(lines)

    def chk_decls(self, a: str, b: str) -> list[str]:
        """``chk : symCheck .. a b S0 S1 = true`` (see :meth:`check_decls`)."""
        assert self.s0 is not None and self.s1 is not None
        return self.check_decls(
            "chk",
            "/-- The kernel's normalisation of the scaled difference. -/\n",
            [(a, a, self.a.net), (b, b, self.b.net)],
            self.s0,
            self.s1,
            "S0",
            "S1",
        )

    def rx_decls(
        self,
        name: str,
        doc: str,
        own: Mapping[str, tuple[str, Any]],
        na_: tuple[str, str, Any],
        nb_: tuple[str, str, Any],
        s0: Sequence[STm],
        s1: Sequence[STm],
        s0t: str,
        s1t: str,
    ) -> list[str]:
        """The check of an export with compact tables: each network's product unnormalised
        (``trNetG`` with the identity), the scaled difference normalised by ``rxNf`` with the
        labels' ranges."""
        (ta, a, _), (tb, b, nb) = na_, nb_
        labs = dict(self.out.labs)
        out: list[str] = []
        e: dict[str, list[STm]] = {}
        nets_ok: dict[str, str] = {}
        at: list[tuple[int, Any]] = []
        for tag, (text, lnet) in own.items():
            nt = _paren(text)
            nodes, internal, bnd = self.net(lnet)
            fold = self.fold
            got = (tr_net_k if fold else tr_net_id)(self.dtf, self.ptf, labs, nodes, internal)
            if got is None:
                raise NetUnsupported("a compact network whose products capture variables")
            e[tag] = got
            out.append(f"def {tag}X : List STm := {_lean_ex(got)}")
            if fold:
                marks = fold_marks(self.dtf, self.ptf, nodes, internal, FOLD_BLOCK)
                out += self.fold_blocks(tag, nt, lnet, nodes, internal, labs, marks)
            else:
                at.append((len(out), (tag, nt, lnet, nodes, internal, labs)))
            if fold and len(marks) > 2:
                out += self.block_chk(f"{name}c{tag}", tag, nt, nodes, internal, bnd, marks)
                nets_ok[tag] = f"{name}c{tag}"
            elif all(v == 0 for v in labs.values()) and 0 in self.ix:
                out.append(f"def {tag}MK : ℕ := {hex(_mask((*bnd, *internal)))}")
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}c{tag} : netChkF FL DT PT RL "
                    f"labs IX {tag}MK {nt} = true := by decide +kernel"
                )
                nets_ok[tag] = f"(netChkF_ok FL DT PT RL labs IX {tag}MK {nt} {name}c{tag})"
            else:
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}c{tag} : netChk FL DT PT RL "
                    f"labs IX {nt} = true := by decide +kernel"
                )
                nets_ok[tag] = f"{name}c{tag}"
        tb2 = tb if tb in own else ta
        neg = ex_neg(s1)
        if not (ex_mul_ok(s0, e[ta]) and ex_mul_ok(neg, e[tb2])):
            raise NetUnsupported("a compact export whose products capture variables")
        diff = ex_mul(s0, e[ta]) + ex_mul(neg, e[tb2])
        fold = self.fold
        rxs = (rx_cert_k if fold else rx_cert)(
            self.fl, diff, lab_ranges(labs, self.dtf, self.ix, self.net(nb)[2])
        )
        if rxs is None:
            raise NetUnsupported("the compact residual does not cancel")
        mark: Any = rxs[3] if len(rxs) > 3 else None
        block = TR_BLOCK_L if not fold and isinstance(mark, tuple) else TR_BLOCK
        for pos, args in reversed(at):
            tg, nt2, ln, nds, inl, lb = args
            out[pos:pos] = self.id_blocks(tg, nt2, ln, nds, inl, lb, block=block)
        rx_labs, _ = _lean_rx(rxs)
        cx = "X" if mark is None else ("F" if mark == "F" or mark[0] == "F" else "C")
        chunked = cx == "C" or (cx == "F" and mark != "F")
        cuts: list[list[list[tuple[int, STm]]]] = []
        if chunked:
            cuts = list(mark if cx == "C" else mark[1])
        rxn = "rxNf" if cx == "X" else f"rxNf{cx}"
        out.append(f"def {name}RR : List (ℕ × ℕ) := {rx_labs}")
        rr = f"{name}RR"
        term_rows, steps_by = [], []
        for i, (rounds, (terms, last)) in enumerate(zip(rxs[1], rxs[2], strict=True)):
            names = []
            tdefs = [f"def {name}T{i}_{k} : STm := {_lean_tm(t)}" for k, t in enumerate(terms)]
            if chunked:
                out += tdefs
            for k, (c, es) in enumerate(rounds):
                hn = f"{name}H{i}_{k}"
                names.append(hn)
                if chunked:
                    out += self.chunk_decls(name, i, k, c, es, cuts[i][k], cx)
                    continue
                hint = ", ".join(f"({_rn(x)}, {_rn(y)}, {_rn(z)})" for x, y, z in es)
                out.append(f"def {hn} : RHint := ({_rn(c)}, [{hint}])")
            if not chunked:
                out += tdefs
            m = len(rounds)
            for k in range(m):
                res = "none" if last is None and k == m - 1 else f"some {name}T{i}_{k + 1}"
                proof = "by decide +kernel"
                if chunked:
                    proof = (
                        f"by\n  rw [{name}H{i}_{k}, normTm{cx}_one _ _ _ _ _ _ {name}E{i}_{k}]\n"
                        "  decide +kernel"
                    )
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}S{i}_{k} : normTm{cx} {rr} FL "
                    f"[{name}H{i}_{k}] {name}T{i}_{k} = {res} := {proof}"
                )
            row = "[" + ", ".join(names) + "]"
            term_rows.append(row)
            lemma = [
                f"normTm{cx}_{'stop' if last is None and k == m - 1 else 'step'} _ _ _ _ _ "
                + ("" if last is None and k == m - 1 else "_ ")
                + f"{name}S{i}_{k}"
                for k in range(m)
            ]
            res = "none" if last is None else f"some {name}T{i}_{m}"
            proof = f"by rw [{', '.join(lemma)}]; try rfl" if m else "rfl"
            out.append(
                f"theorem {name}N{i} : normTm{cx} {rr} FL {row} {name}T{i}_0 = {res} := {proof}"
            )
            steps_by.append(
                f"nfGo{cx}_{'none' if last is None else 'some'} _ _ _ _ _ _ "
                + ("" if last is None else "_ ")
                + f"_ {name}N{i}"
            )
        out.append(f"def {name}XH : List (List RHint) := [{', '.join(term_rows)}]")
        e0, e1 = f"{ta}X", f"{tb2}X"
        dtext = f"(exMul {s0t} {e0} ++ exMul (exNeg {s1t}) {e1})"
        terms0 = "[" + ", ".join(f"{name}T{i}_0" for i in range(len(rxs[2]))) + "]"
        parts = [
            ("p", f"{a}.bnd.isPerm {b}.bnd"),
            ("k", f"(exConst {s0t} && exConst {s1t})"),
            ("m", f"(exMulOK {s0t} {e0} && exMulOK (exNeg {s1t}) {e1})"),
            ("r", f"labOK labs IX DT {a}.bnd {name}RR"),
        ]
        for sfx, stmt in parts:
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {name}{sfx} : {stmt} = true := "
                "by decide +kernel"
            )
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {name}d : {dtext} = {terms0} := "
            "by decide +kernel"
        )
        out.append(
            f"set_option maxHeartbeats 0 in\n{doc}theorem {name}z : ({rxn} {rr} FL {name}XH "
            f"{dtext}).isEmpty = true := by\n  rw [{name}d]\n  unfold {rxn} {name}XH\n"
            f"  rw [{', '.join(steps_by)}]\n  decide +kernel"
        )
        fl_ok = self.call("flOK")
        self.g_lemma[name] = "equal_symSK" if fold else "equal_symSR"
        nfs = "" if fold else "(fun _ e => e) (fun _ e => e) (fun _ _ _ => rfl) (fun _ _ _ => rfl) "
        self.g_args[name] = (
            f"{nfs}_ _ {ta}R "
            f"{tb2}R {name}p {nets_ok[ta]} {nets_ok[tb2]} {name}k {name}m {name}RR "
            f"({rxn} {name}RR FL {name}XH) (fun e ν hν => {rxn}_den {self.rho} {self.hr} {name}RR "
            f"FL {fl_ok} {name}XH (fun e => e) (fun _ _ => rfl) e ν hν) {name}z {name}r"
        )
        return ["noncomputable section", *out, "end"]

    @staticmethod
    def shared_ex(
        tag: str, k: int, k2: int, e: Sequence[STm], tail: Sequence[STm] | None
    ) -> list[str]:
        """``{tag}E{k}``: a single term's sums, deltas and roots of unity as those of ``{tag}E{k2}``
        after its new ones, other expressions as literals."""
        if len(e) != 1:
            return [f"def {tag}E{k} : List STm := {_lean_ex(e)}"]
        t = e[0]
        old = tail[0] if tail is not None else (t[0], (), (), ())
        rows = []
        for i, (nm, ty) in enumerate((("s", "ℕ × DMon"), ("d", "Sym.Fac"), ("p", "Sym.Fac")), 1):
            new: Sequence[Any] = t[i][: len(t[i]) - len(old[i])]
            assert tuple(t[i][len(new) :]) == tuple(old[i])
            row = (
                _lean_facs(new)
                if i > 1
                else "[" + ", ".join(f"({_rn(x)}, {_rdm(d)})" for x, d in new) + "]"
            )
            rest = "" if tail is None else f" ++ {tag}{nm}{k2}"
            rows.append(f"def {tag}{nm}{k} : List ({ty}) := {row}{rest}")
        ex = f"⟨{_lean_cm(t[0])}, {tag}s{k}, {tag}d{k}, {tag}p{k}⟩"
        return [*rows, f"def {tag}E{k} : List STm := [{ex}]"]

    def fold_blocks(
        self,
        tag: str,
        nt: str,
        lnet: Any,
        nodes: Sequence[Node],
        internal: Sequence[int],
        labs: dict[int, int],
        marks: Sequence[int],
    ) -> list[str]:
        """``{tag}R : trNetK .. = some {tag}X`` through ``trNodesKM_step``: the blocks between
        ``marks``, each one ``decide`` of ``trBlockKM`` on its labels from the product of the
        nodes after it (``{tag}E{k}``)."""
        if len(marks) <= 2:
            return [
                (
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}R : trNetK DT PT RL labs {nt} = "
                    f"some {tag}X := by\n  rw [← trNetKM_eq]\n  decide +kernel"
                )
            ]
        terms = k_terms(self.dtf, self.ptf, labs, nodes, internal)
        assert terms is not None
        m = len(nodes)
        args = "DT PT RL labs"
        texts = [n.lean() for n in lnet.nodes]
        pairs = list(itertools.pairwise(marks))
        own = {k: _mask(lab for n in nodes[k:k2] for lab in (*n[1], *n[2])) for k, k2 in pairs}
        pre, tail = {0: 0}, {m: 0}
        for k, k2 in pairs:
            pre[k2] = pre[k] | own[k]
        for k, k2 in reversed(pairs):
            tail[k] = own[k] | tail[k2]
        out = [f"def {tag}D{m} : List Node := []"]
        for k in marks:
            out.append(f"def {tag}M{k} : ℕ := {hex(pre[k])}")
            out.append(f"def {tag}W{k} : ℕ := {hex(tail[k])}")
        out += self.shared_ex(tag, m, m, terms[m], None)
        out.append(f"theorem {tag}V{m} : maskOf (labelsOf {tag}D{m}) = {tag}W{m} := rfl")
        out.append(
            f"theorem {tag}B{m} : trNodesKM {args} {nt}.int {tag}M{m} {m} {tag}D{m} = "
            f"some {tag}E{m} := rfl"
        )
        for k, k2 in reversed(pairs):
            tab = ", ".join(f"({_rn(x)}, {v})" for x, v in labs.items() if own[k] >> x & 1)
            loc = [lab for lab in internal if own[k] >> lab & 1]
            out += [
                f"def {tag}L{k} : List Node := [{', '.join(texts[k:k2])}]",
                f"def {tag}D{k} : List Node := {tag}L{k} ++ {tag}D{k2}",
                f"def {tag}O{k} : ℕ := {hex(own[k])}",
                f"def {tag}I{k} : List ℕ := [{', '.join(map(_rn, loc))}]",
                f"def {tag}A{k} : List (ℕ × ℕ) := [{tab}]",
                *self.shared_ex(tag, k, k2, terms[k], terms[k2]),
                (
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}G{k} : (labs.filter fun p => "
                    f"{tag}O{k}.testBit p.1) = {tag}A{k} := by decide +kernel"
                ),
                f"theorem {tag}P{k} : maskOf (labelsOf {tag}L{k}) = {tag}O{k} := by decide +kernel",
                (
                    f"theorem {tag}V{k} : maskOf (labelsOf {tag}D{k}) = {tag}W{k} :=\n"
                    f"  maskOf_labels {tag}L{k} {tag}D{k2} {tag}O{k} {tag}W{k2} {tag}W{k} "
                    f"{tag}P{k} {tag}V{k2} (by decide +kernel)"
                ),
                (
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}F{k} : ({nt}.int.filter fun l => "
                    f"{tag}O{k}.testBit l) = {tag}I{k} := by decide +kernel"
                ),
                (
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}T{k} : trBlockKM DT PT RL "
                    f"{tag}A{k} {tag}E{k2} "
                    f"[{', '.join(texts[k2 : k2 + 2])}] {tag}W{k2} {tag}I{k} {tag}M{k} {k} "
                    f"{tag}L{k} "
                    f"= some {tag}E{k} := by decide +kernel"
                ),
                (
                    f"theorem {tag}B{k} : trNodesKM {args} {nt}.int {tag}M{k} {k} {tag}D{k} = "
                    f"some {tag}E{k} :=\n  trNodesKM_step {args} {tag}A{k} {nt}.int "
                    f"{tag}I{k} {tag}E{k2} "
                    f"{tag}E{k} {tag}L{k} {tag}D{k2} _ {tag}M{k} {tag}M{k2} {tag}W{k2} {tag}O{k} "
                    f"{k} {k2} rfl {tag}V{k2} {tag}P{k} {tag}F{k} {tag}G{k} "
                    f"(by decide +kernel) rfl {tag}B{k2} "
                    f"{tag}T{k}"
                ),
            ]
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {tag}R : trNetK {args} {nt} = "
            f"some {tag}X :=\n  trNetK_of {args} {nt} {tag}D0 {tag}E0 {tag}X {tag}W0 rfl "
            f"{tag}B0 {tag}V0 (by decide +kernel)"
        )
        return out

    def block_chk(
        self,
        name: str,
        tag: str,
        nt: str,
        nodes: Sequence[Node],
        internal: Sequence[int],
        bnd: Sequence[int],
        marks: Sequence[int],
    ) -> list[str]:
        """``name : netChk .. = true`` through ``netChk_of``: the labels on the masks
        ``{tag}MK`` (the network's), ``{tag}LM`` (those of ``labs``) and ``{tag}DM`` (each
        dimension index's), the nodes by the blocks of :meth:`fold_blocks`."""
        by: dict[int, list[int]] = {}
        labs = dict(self.out.labs)
        for lab, v in labs.items():
            by.setdefault(v, []).append(lab)
        dm = ", ".join(f"({v}, {hex(_mask(ls))})" for v, ls in by.items())
        m = len(nodes)
        f = f"(nodeChkM FL DT PT RL IX {tag}MK {tag}LM {tag}DM)"
        out = [
            f"def {tag}MK : ℕ := {hex(_mask((*bnd, *internal)))}",
            f"def {tag}LM : ℕ := {hex(_mask(labs))}",
            f"def {tag}DM : List (ℕ × ℕ) := [{dm}]",
            (
                f"set_option maxHeartbeats 0 in\ntheorem {tag}Y : labsChkM labs IX {tag}MK {tag}LM "
                f"{tag}DM {nt}.bnd {nt}.int = true := by decide +kernel"
            ),
            f"theorem {tag}J{m} : {tag}D{m}.all {f} = true := rfl",
        ]
        for k, k2 in reversed(list(itertools.pairwise(marks))):
            out += [
                (
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}C{k} : {tag}L{k}.all {f} = true "
                    ":= by decide +kernel"
                ),
                (
                    f"theorem {tag}J{k} : {tag}D{k}.all {f} = true :=\n"
                    f"  all_app _ {tag}L{k} {tag}D{k2} {tag}C{k} {tag}J{k2}"
                ),
            ]
        out.append(
            f"theorem {name} : netChk FL DT PT RL labs IX {nt} = true :=\n  netChk_of FL DT PT RL "
            f"labs IX {nt} {tag}MK {tag}LM {tag}DM {tag}D0 rfl {tag}Y {tag}J0"
        )
        return out

    def id_blocks(
        self,
        tag: str,
        nt: str,
        lnet: Any,
        nodes: Sequence[Node],
        internal: Sequence[int],
        labs: dict[int, int],
        block: int = TR_BLOCK,
    ) -> list[str]:
        """``{tag}R : trNetG (fun _ e => e) .. = some {tag}X`` through ``trNodesM``: blocks of
        ``block`` nodes, each one ``decide`` of ``trBlockM`` from the stated product of the nodes
        after it (``{tag}E{k}``), the free labels by ``filter_free``."""
        dt, pt = self.dtf, self.ptf
        m = len(nodes)
        b: list[STm] = [(of_q(1), (), (), ())]
        suffix: dict[int, list[STm]] = {m: b}
        marks = sorted({*range(0, m, block), m})
        opens = _first_met(nodes, internal)
        for k in range(m - 1, -1, -1):
            node = nodes[k]
            a = tr_node(dt, pt, OFF + k, *node)
            assert a is not None
            first = tuple((lab, lab_dm(dt, labs, lab)) for lab in opens.get(k, ()))
            b = [(t[0], first + t[1], t[2], t[3]) for t in ex_mul(a, b)]
            if k in marks:
                suffix[k] = b
        args = "(fun _ e => e) DT PT RL labs"
        out = [f"def {tag}n{k} : Node := {n.lean()}" for k, n in enumerate(lnet.nodes)]
        out.append(f"def {tag}D{m} : List Node := []")
        for k in range(m - 1, -1, -1):
            out.append(f"def {tag}D{k} : List Node := {tag}n{k} :: {tag}D{k + 1}")
        pm = 0
        for k in range(m + 1):
            if k in marks:
                out.append(f"def {tag}M{k} : ℕ := {hex(pm)}")
                out.append(f"def {tag}E{k} : List STm := {_lean_ex(suffix[k])}")
            if k < m:
                pm |= _mask((*nodes[k][1], *nodes[k][2]))
        out.append(
            f"theorem {tag}B{m} : trNodesM {args} {nt}.int {tag}M{m} {m} {tag}D{m} = "
            f"some {tag}E{m} := by decide +kernel"
        )
        for k, k2 in reversed(list(itertools.pairwise(marks))):
            xs = "[" + ", ".join(f"{tag}n{j}" for j in range(k, k2)) + "]"
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}T{k} : trBlockM {args} {nt}.int "
                f"{tag}E{k2} {tag}M{k} {k} {xs} = some {tag}E{k} := by decide +kernel"
            )
            out.append(
                f"theorem {tag}B{k} : trNodesM {args} {nt}.int {tag}M{k} {k} {tag}D{k} = "
                f"some {tag}E{k} :=\n  (trNodesM_block {args} {nt}.int {tag}E{k2} {xs} "
                f"{tag}D{k2} {tag}M{k} {tag}M{k2} {k} (by decide +kernel) {tag}B{k2}).trans "
                f"{tag}T{k}"
            )
        used = {lab for n in nodes for lab in (*n[1], *n[2])}
        out.append(f"def {tag}ML : ℕ := {hex(_mask(used))}")
        out.append(
            "set_option maxHeartbeats 0 in\n"
            f"theorem {tag}R : trNetG {args} {nt} = some {tag}X := by\n"
            f"  rw [trNetG_of {args} {nt} {tag}D0 {tag}E0 rfl\n"
            f"    ((trNodesM_eq {args} {nt}.int {tag}D0 [] 0).symm.trans {tag}B0),\n"
            f"    filter_free {nt}.int (labelsOf {nt}.nodes) {tag}ML (by decide +kernel)]\n"
            "  decide +kernel"
        )
        return out

    @staticmethod
    def chunk_decls(
        name: str,
        i: int,
        k: int,
        c: int,
        es: Sequence[tuple[int, int, int]],
        cut: Sequence[tuple[int, STm]],
        cx: str = "C",
    ) -> list[str]:
        """Round ``k`` of term ``i`` of the carry (``cx`` C) or folded (F) route: the hint
        ``{name}H{i}_{k}`` with its steps as chunks ``{name}C{i}_{k}_{c}`` ending as ``cut`` says,
        each run by ``elimAll{cx}S`` from the term before it to the next
        (``{name}K{i}_{k}_{c}``, one ``decide`` each, the terms ``{name}U{i}_{k}_{c}`` from
        ``cut``), and ``{name}E{i}_{k}``: ``elimAll{cx}`` of the round from ``{name}T{i}_{k}``
        to its last term."""
        rr = f"{name}RR"
        chunks = [list(es[a:b]) for a, b in itertools.pairwise([0, *(b for b, _ in cut)])]
        tag = f"{i}_{k}"
        terms = [f"{name}T{tag}"] + [f"{name}U{tag}_{c2 + 1}" for c2 in range(len(chunks))]
        out = [f"def {terms[c2 + 1]} : STm := {_lean_tm(t)}" for c2, (_, t) in enumerate(cut)]
        for c2, ch in enumerate(chunks):
            hint = ", ".join(f"({_rn(x)}, {_rn(y)}, {_rn(z)})" for x, y, z in ch)
            out.append(f"def {name}C{tag}_{c2} : List (ℕ × ℕ × ℕ) := [{hint}]")
            if cx == "F" and ch and all(h[1] == 20 for h in ch):
                at = ", ".join(f"({_rn(x)}, {_rn(z)})" for x, _, z in ch)
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}K{tag}_{c2} : elimAllFS {rr} "
                    f"{name}C{tag}_{c2} {terms[c2]} = some {terms[c2 + 1]} :=\n"
                    f"  elimAllFS_pins {rr} [{at}] _ _ _ rfl (by decide +kernel)"
                )
                continue
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {name}K{tag}_{c2} : elimAll{cx}S {rr} "
                f"{name}C{tag}_{c2} {terms[c2]} = some {terms[c2 + 1]} := by decide +kernel"
            )
        cat = f"{name}C{tag}_{len(chunks) - 1}"
        for c2 in reversed(range(len(chunks) - 1)):
            cat = f"{name}C{tag}_{c2} ++ ({cat})"
        out.append(f"def {name}H{tag} : RHint := ({_rn(c)}, {cat})")
        rws = [f"elimAll{cx}_append _ _ _ _ _ {name}K{tag}_{c2}" for c2 in range(len(chunks) - 1)]
        rws.append(f"elimAll{cx}_of_S _ _ _ _ {name}K{tag}_{len(chunks) - 1}")
        out.append(
            f"theorem {name}E{tag} : elimAll{cx} {rr} ({cat}) {name}T{tag} = {terms[-1]} := by\n"
            f"  rw [{', '.join(rws)}]"
        )
        return out

    def check_decls(
        self,
        name: str,
        doc: str,
        nets: Sequence[tuple[str, str, Any]],
        s0: Sequence[STm],
        s1: Sequence[STm],
        s0t: str,
        s1t: str,
    ) -> list[str]:
        """``name : symCheck .. A B s0t s1t = true`` for ``nets`` = ``[(tag, text, net)]`` of
        ``A`` and ``B``: each network's ``trNodesB`` one node per ``decide`` of ``trStepS``,
        through the stated intermediate expressions, when ``tr_net`` decides the pair; else
        one ``decide`` of the whole check."""
        (ta, a, na), (tb, b, nb) = nets
        dg_defs: list[str] = []
        if self.dg and name == "chk":
            dgr, _ = _lean_dg(self.dg[0])
            cks = _dg_chunks(self.dg[0][1])
            dg_defs = [
                f"/-- The labels' ranges. -/\ndef DGR : List (ℕ × DMon) := {dgr}",
                *(
                    f"def DGS{i} : List DgStep := [" + ", ".join(map(_lean_step, c)) + "]"
                    for i, c in enumerate(cks)
                ),
                "/-- The steps that cancel the difference. -/\ndef DGS : List DgStep := "
                + " ++ (".join(f"DGS{i}" for i in range(len(cks)))
                + ")" * (len(cks) - 1),
                "/-- The step certificate. -/\ndef DGC : DgCert := (DGR, DGS)",
            ]
        if self.fz and name == "chk":
            fzn, fzc = self.fz[0]
            whole = [
                f"/-- The characters' modulus. -/\ndef FZN : ℕ := {fzn}",
                (
                    f"/-- The cycles each character group vanishes by. -/\ndef FZC : "
                    f"FzCert := {_lean_cert(fzc)}"
                ),
                "set_option maxHeartbeats 0 in\n"
                + doc
                + f"theorem {name} : symCheckF FZN FZC FL DT PT RL labs IX {a} {b} {s0t} {s1t} = "
                "true := by decide +kernel",
            ]
        elif self.rg and name == "chk":
            whole = [
                (
                    "/-- The pins, the labels split over their ranges and each case's "
                    f"certificate. -/\ndef RGC : RgCert := {_lean_rg(self.rg[0])}"
                ),
                "set_option maxHeartbeats 0 in\n"
                + doc
                + f"theorem {name} : symCheckR RGC FL DT PT RL labs IX {a} {b} {s0t} {s1t} = "
                "true := by decide +kernel",
            ]
        elif self.dg and name == "chk":
            whole = [
                *dg_defs,
                "set_option maxHeartbeats 0 in\n"
                + doc
                + f"theorem {name} : symCheckD DGC FL DT PT RL labs IX {a} {b} {s0t} {s1t} = "
                "true := by decide +kernel",
            ]
        else:
            whole = [
                "set_option maxHeartbeats 0 in\n"
                + doc
                + f"theorem {name} : symCheck FL DT PT RL labs IX {a} {b} {s0t} {s1t} = true := "
                "by decide +kernel"
            ]
        labs = dict(self.out.labs)
        rx_on = bool(getattr(self, "rx", None)) and name == "chk"
        own = {ta: (a, na)} if a == b else {ta: (a, na), tb: (b, nb)}
        if rx_on:
            return self.rx_decls(name, doc, own, (ta, a, na), (tb, b, nb), s0, s1, s0t, s1t)
        steps: dict[str, list[list[STm]]] = {}
        norms: dict[str, list[list[STm | None] | None]] = {}
        e: dict[str, list[STm]] = {}
        for tag, (_text, lnet) in own.items():
            nodes, internal, _bnd = self.net(lnet)
            got = tr_steps(self.fl, self.dtf, self.ptf, labs, nodes, internal, self.step_memo)
            if got is None:
                return whole
            st, norms[tag] = got
            steps[tag] = st
            used = {lab for n in nodes for lab in (*n[1], *n[2])}
            sums = tuple((lab, lab_dm(self.dtf, labs, lab)) for lab in internal if lab not in used)
            e[tag] = [(t[0], sums + t[1], t[2], t[3]) for t in st[0]]
        eb = e[tb] if tb in e else e[ta]
        neg = ex_neg(s1)
        if not (ex_mul_ok(s0, e[ta]) and ex_mul_ok(neg, eb)):
            return whole
        rest = nf_ex(self.fl, ex_mul(s0, e[ta]) + ex_mul(neg, eb))
        fzs = fz_cert(rest) if rest and self.fz and name == "chk" else None
        rgs = None
        if rest and fzs is None and self.rg and name == "chk":
            rgs = rg_cert(rest, lab_ranges(labs, self.dtf, self.ix, self.net(na)[2]))
        dgz = ex_mul(s0, e[ta]) + ex_mul(neg, eb)
        dg_on = (
            bool(rest)
            and fzs is None
            and rgs is None
            and bool(dg_defs)
            and dg_run(self.fl, self.dg[0][0], self.dg[0][1], dgz) == ()
        )
        if rest and fzs is None and rgs is None and not dg_on:
            return whole
        out: list[str] = list(dg_defs) if dg_on else []
        nfn = "nfHP" if rgs is not None else "nfH"
        if fzs is not None:
            out += [
                f"def {name}FN : ℕ := {fzs[0]}",
                f"def {name}FC : FzCert := {_lean_cert(fzs[1])}",
            ]
        if rgs is not None:
            out.append(f"def {name}RC : RgCert := {_lean_rg(rgs)}")
        texts_e: dict[str, str] = {}
        nets_ok: dict[str, str] = {}
        self.step_memo.clear()
        count = 0
        for tag, (text, lnet) in own.items():
            st = steps.pop(tag)
            nt = _paren(text)
            nodes, internal, bnd = self.net(lnet)
            hints = tr_hints(self.fl, self.dtf, self.ptf, labs, nodes, internal, st, norms.pop(tag))
            table = "[" + ", ".join("[" + ", ".join(map(_lean_th, h)) + "]" for h in hints) + "]"
            out.append(
                f"def {tag}H (i : ℕ) : List THint := (({table} : List (List THint))).getD i []"
            )
            args = f"({nfn} FL {tag}H) DT PT RL labs"
            m = len(lnet.nodes)
            for k, n in enumerate(lnet.nodes):
                out.append(f"def {tag}n{k} : Node := {n.lean()}")
            out.append(f"def {tag}D{m} : List Node := []")
            for k in range(m - 1, -1, -1):
                out.append(f"def {tag}D{k} : List Node := {tag}n{k} :: {tag}D{k + 1}")
            per = min(BLOCK_MAX, max(1, BLOCK_TERMS // max(1, *map(len, st))))
            marks = sorted({*range(0, m, per), m})
            pm = 0
            for k in range(m + 1):
                if k in marks:
                    out.append(f"def {tag}M{k} : ℕ := {hex(pm)}")
                if k < m:
                    pm |= _mask((*nodes[k][1], *nodes[k][2]))
            fac_names: dict[Fac, str] = {}

            def fac_name(f: Fac, tag: str = tag, names: dict[Fac, str] = fac_names) -> str:
                if f not in names:
                    names[f] = f"{tag}F{len(names)}"
                return names[f]

            stated = [_lean_ex(st[k], fac_name) for k in marks]
            del st, hints, table
            count += len(fac_names)
            if self.factors is not None and count > self.factors:
                raise NetTooLarge(f"over {self.factors} factors in the stated sums")
            out += [f"def {n} : ArchytasZX.Sym.Fac := {_lean_fac(f)}" for f, n in fac_names.items()]
            for k, text in zip(marks, stated, strict=True):
                out.append(f"def {tag}E{k} : List STm := {text}")
            out.append(
                f"theorem {tag}B{m} : trNodesM {args} {nt}.int {tag}M{m} {m} {tag}D{m} = "
                f"some {tag}E{m} := by decide +kernel"
            )
            for k, k2 in reversed(list(itertools.pairwise(marks))):
                xs = "[" + ", ".join(f"{tag}n{j}" for j in range(k, k2)) + "]"
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}T{k} : trBlockM {args} {nt}.int "
                    f"{tag}E{k2} {tag}M{k} {k} {xs} = some {tag}E{k} := by decide +kernel"
                )
                out.append(
                    f"theorem {tag}B{k} : trNodesM {args} {nt}.int {tag}M{k} {k} {tag}D{k} = "
                    f"some {tag}E{k} :=\n  (trNodesM_block {args} {nt}.int {tag}E{k2} {xs} "
                    f"{tag}D{k2} {tag}M{k} {tag}M{k2} {k} (by decide +kernel) {tag}B{k2}).trans "
                    f"{tag}T{k}"
                )
            e_text = (
                f"(exSums (labSums DT labs ({nt}.int.filter fun l => "
                f"!(labelsOf {nt}.nodes).contains l)) {tag}E0)"
            )
            out.append(
                f"theorem {tag}R : trNetG {args} {nt} = some {e_text} :=\n"
                f"  trNetG_of {args} {nt} {tag}D0 {tag}E0 rfl\n"
                f"    ((trNodesM_eq {args} {nt}.int {tag}D0 [] 0).symm.trans {tag}B0)"
            )
            used = {lab for n in nodes for lab in (*n[1], *n[2])}
            free = [lab for lab in internal if lab not in used]
            out.append(f"def {tag}ML : ℕ := {hex(_mask(used))}")
            out.append(f"def {tag}X : List STm := exSums (labSums DT labs {free}) {tag}E0")
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}XE : {e_text} = {tag}X := by\n"
                f"  rw [filter_free {nt}.int (labelsOf {nt}.nodes) {tag}ML (by decide +kernel)]\n"
                "  decide +kernel"
            )
            texts_e[tag] = f"{tag}X"
            if all(v == 0 for v in labs.values()) and 0 in self.ix:
                out.append(f"def {tag}MK : ℕ := {hex(_mask((*bnd, *internal)))}")
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}c{tag} : netChkF FL DT PT RL "
                    f"labs IX {tag}MK {nt} = true := by decide +kernel"
                )
                nets_ok[tag] = f"(netChkF_ok FL DT PT RL labs IX {tag}MK {nt} {name}c{tag})"
            else:
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}c{tag} : netChk FL DT PT RL "
                    f"labs IX {nt} = true := by decide +kernel"
                )
                nets_ok[tag] = f"{name}c{tag}"
        tb2 = tb if tb in own else ta
        e0, e1 = texts_e[ta], texts_e[tb2]
        fl = tuple(self.fl)
        zh = [term_hint(fl, t, _norm_cached(fl, t)) for t in dgz]
        out.append(f"def {name}ZH (_ : ℕ) : List THint := [" + ", ".join(map(_lean_th, zh)) + "]")
        fl_ok = self.call("flOK")
        nfz = f"({nfn} FL {name}ZH 0)"
        hnfz = f"({nfn}_den {self.rho} {self.hr} FL {fl_ok} {name}ZH 0)"
        if fzs is not None:
            nfz = f"(fzNf {name}FN {name}FC (nfH FL {name}ZH 0))"
            hnfz = f"(fzNf_den {self.rho} {self.hr} {name}FN {name}FC _ {hnfz})"
        rgx = ""
        if rgs is not None:
            nfz = f"(rgNf {name}RC ({nfn} FL {name}ZH 0))"
            hnfz = f"(rgNf_den {self.rho} {self.hr} {name}RC _ {hnfz})"
        parts = [
            ("p", f"{a}.bnd.isPerm {b}.bnd"),
            ("k", f"(exConst {s0t} && exConst {s1t})"),
            ("m", f"(exMulOK {s0t} {e0} && exMulOK (exNeg {s1t}) {e1})"),
            ("z", f"({nfz[1:-1]} (exMul {s0t} {e0} ++ exMul (exNeg {s1t}) {e1})).isEmpty"),
        ]
        if rgs is not None:
            parts.insert(3, ("r", f"labOK labs IX DT {a}.bnd {name}RC.2.1"))
            rgx = f" {name}RC.2.1"
            self.g_lemma[name] = "equal_symSR"
        zpf = ""
        if dg_on:
            z0 = f"(exMul {s0t} {e0} ++ exMul (exNeg {s1t}) {e1})"
            parts[3] = ("z", f"dgOK FL DGC {z0}")
            parts.append(("r", f"labOKD labs IX DT {a}.bnd DGR"))
            self.g_lemma[name] = "equal_symSD"
            out += self._dg_chunks(dgz, z0, name)
            zpf = f"dgOK_of FL DGC {z0} {name}zv {name}z0"
        for k, (sfx, stmt) in enumerate(parts):
            pf = zpf if sfx == "z" and zpf else "by decide +kernel"
            out.append(
                "set_option maxHeartbeats 0 in\n"
                + (doc if k == len(parts) - 1 else "")
                + f"theorem {name}{sfx} : {stmt} = true := {pf}"
            )
        self.g_args[name] = (
            f"({nfn} FL {ta}H) ({nfn} FL {tb2}H) ({nfn}_den {self.rho} {self.hr} FL {fl_ok} {ta}H) "
            f"({nfn}_den {self.rho} {self.hr} FL {fl_ok} {tb2}H) _ _ "
            f"({ta}R.trans (congrArg some {ta}XE)) ({tb2}R.trans (congrArg some {tb2}XE)) "
            f"{name}p {nets_ok[ta]} {nets_ok[tb2]} {name}k {name}m"
            + (
                f" DGC {name}z {name}r"
                if dg_on
                else f"{rgx} {nfz} {hnfz} {name}z" + (f" {name}r" if rgs is not None else "")
            )
        )
        return ["noncomputable section", *out, "end"]

    def _dg_chunks(self, dgz: Sequence[STm], z0: str, name: str) -> list[str]:
        """``dgRun`` of each chunk ``DGSi`` from the stated ``{name}Zi`` to the next, one
        ``decide`` each, chained by ``dgRun_step``."""
        r, steps = self.dg[0]
        cks = _dg_chunks(steps)
        zs = [z0]
        done = 0
        zv = f"{z0}.all (fun t => (tmVars t).all (· < DV0)) = true"
        out = [f"theorem {name}zv : {zv} := by decide +kernel"]
        for i, c in enumerate(cks[:-1]):
            done += len(c)
            mid = dg_run(self.fl, r, steps[:done], dgz)
            assert mid is not None
            out.append(f"def {name}Z{i + 1} : List STm := {_lean_ex(mid)}")
            zs.append(f"{name}Z{i + 1}")
        zs.append("[]")
        for i in range(len(cks)):
            out.append(
                "set_option maxHeartbeats 0 in\n"
                f"theorem {name}r{i} : dgRun FL DGR DGS{i} {zs[i]} = some {zs[i + 1]} := "
                "by decide +kernel"
            )
        last = len(cks) - 1
        out.append(
            f"theorem {name}z{last} : dgRun FL DGR DGS{last} {zs[last]} = some [] := {name}r{last}"
        )
        for i in range(last - 1, -1, -1):
            tail = " ++ (".join(f"DGS{j}" for j in range(i + 1, len(cks))) + ")" * (last - i - 1)
            out.append(
                f"theorem {name}z{i} : dgRun FL DGR (DGS{i} ++ ({tail})) {zs[i]} = some [] := "
                f"dgRun_step FL DGR _ _ _ _ _ {name}r{i} {name}z{i + 1}"
            )
        return out

    def exponentials(self, model: sp.Expr, rho: str) -> tuple[str, str]:
        """The facts reading each exponential of ``model`` over a parameter off its ``phC`` factor,
        and their names."""
        gsa = f"(GS {self.args})" if self.args else "GS"
        facts, names = "", ""
        for f in sorted(model.atoms(Ex), key=str):
            if not f.free_symbols - {II}:
                continue
            q, ks, _ = self.atoms.ks(sp.expand(f.args[0] / (2 * sp.pi * sp.I)))
            name, at = f"hx{names.count(',')}", f"{_lean_q(q)} {_lean_ints(ks)}"
            facts += (
                f"have {name} : (phC {at}).den {rho} = {self.out.text(f)} := by\n"
                f"    rw [phC_den {rho} {gsa} hg {at} _ rfl] <;> simp [ex, lin, GS] <;> ring_nf\n  "
            )
            names += f"{name}, "
        return facts, names

    def scalar_proof(self, model: sp.Expr, rho: str, tab: str = "S0, S1") -> str:
        """The tactic proving a scalar equal to its constant terms; roots of unity of
        symbolic order (:meth:`root_facs`) read through ``phV``."""
        roots = any(
            isinstance(x, Om) and not x.args[0].is_number for x in sp.preorder_traversal(model)
        )
        more = "phV, ipDen, imDen, List.prod_cons, " if roots else ""
        facts, names = self.exponentials(model, rho)
        return (
            f"{facts}simp (disch := decide) only [{names}{tab}, exDen, List.map_cons, "
            f"List.map_nil, List.sum_cons, List.sum_nil, add_zero, den_zero, bodyOf, "
            f"List.prod_nil, {more}mul_one, CMon.den_mul {rho} hρ, ofQ_den, exQ_den, rtD_den, "
            f"dP_den, phC_den {rho} _ hg] <;> "
            f"simp [DMon.den, npow, ρ, zpow_neg, inv_pow] <;> push_cast <;> ring_nf <;> "
            "(try simp) <;> (try (simp only [om_eq_ex]; norm_num))"
            + (_CLOSE_I if model.has(II) else "")
            + (turned := _close_turned(model))
            + (_CLOSE_OM if _bare_om(model) else "")
            + (" <;> (try ring)" if turned == _CLOSE_QUARTER and _bare_om(model) else "")
            + (_CLOSE_HALF if _over_half(model) else "")
        )


_MEMO: contextvars.ContextVar[dict[bytes, str] | None] = contextvars.ContextVar(
    "lean_sym_memo", default=None
)


@contextlib.contextmanager
def memo() -> Iterator[None]:
    """A scope in which :func:`export_symbolic` re-raises the failure of its normaliser check
    for inputs already checked in the scope; nested scopes share the outermost one."""
    if _MEMO.get() is not None:
        yield
        return
    token = _MEMO.set({})
    try:
        yield
    finally:
        _MEMO.reset(token)


@same_boundary(NetUnsupported)
def export_symbolic(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    floors: Mapping[str, int] | None = None,
    shift: tuple[str, int] | None = None,
    original: tuple[dict[str, int], list[tuple[Diagram, Diagram]]] | None = None,
    fixed: Sequence[tuple[str, int] | tuple[str, int, bool]] | None = None,
    brief: bool = False,
    factors: int | None = None,
    phases: Sequence[PhaseVector] = (),
) -> str:
    """Lean 4 source proving ``left = right`` for every value of the dimensions and phases by
    the verified normaliser, the first phase indices taken by ``phases`` in order, at
    ``n + c`` for every ``n`` when ``shift`` is ``(n, c)``, at each clause ``(n, c, at)`` of
    ``fixed`` (``n = c`` when ``at``, else ``n + c``); with
    ``original``, restated over the original diagrams as in
    :func:`~archytaszx.semantics.lean_net.export`;
    :class:`NetUnsupported` when the normaliser does not reach it, with ``brief`` its subclass
    :class:`Expansion` in place of the compact check's normalising pass on a product of more
    than ``NORM_TERMS`` terms, and its subclass :class:`NetTooLarge` when the stated sums hold
    more than ``factors`` factors."""
    from archytaszx.semantics.decide import dimension_floors

    floors = floors if floors is not None else dimension_floors(left, right)
    _clear_caches(memos=True)
    try:
        try:
            return _export_symbolic(
                left,
                right,
                name,
                describe,
                floors,
                shift,
                original,
                fixed,
                brief=brief,
                factors=factors,
                phases=phases,
            )
        except (Expansion, NetTooLarge):
            raise
        except NetUnsupported:
            if not any(isinstance(x, sp.exp) for d in (left, right) for x in _scalar_parts(d)):
                raise
        return _export_symbolic(
            left,
            right,
            name,
            describe,
            floors,
            shift,
            original,
            fixed,
            True,
            factors=factors,
            phases=phases,
        )
    finally:
        _clear_caches(memos=True)


@same_boundary(NetUnsupported)
def export_forced(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean 4 source proving ``left = right`` over one concrete dimension by
    :meth:`_SymExport.collapse_plan` at any node count; :class:`NetUnsupported` when it does
    not apply."""
    ex = _SymExport(left, right, None, {})
    if not ex.collapse_plan(1):
        raise NetUnsupported("a summed label is free or the factors differ")
    return batched(ex.source(name))


@same_boundary(None)
def export_linear(
    left: Diagram, right: Diagram, name: str, describe: Callable[[Diagram], str] | None, least: int
) -> str | None:
    """The proof by linear forms (:func:`~archytaszx.semantics.lean_lin.lin_source`) of two
    phase-free diagrams with at least ``least`` nodes together, or None."""
    from archytaszx.semantics.decide import dimension_floors

    if len(left.nodes) + len(right.nodes) < least:
        return None
    if any(x.phase is not None for d in (left, right) for x in d.nodes.values()):
        return None
    _clear_caches(memos=True)
    try:
        ex = _SymExport(left, right, describe, dimension_floors(left, right))
        source = lin_source(ex, name, least)
        return None if source is None else batched(source, 1)
    except (NetUnsupported, ScalarUnsupported):
        return None
    finally:
        _clear_caches(memos=True)


def _joinable(t: Any) -> list[Any] | None:
    """The contraction inferences of ``t``, a tree of transitivity and symmetry over
    contractions and phase-table steps; None for any other tree."""
    kind = t.inference.kind
    if kind == "contraction":
        return None if "parts" in t.inference.data else [t]
    if kind in ("refl", "phase_table"):
        return []
    if kind not in ("trans", "symm"):
        return None
    out: list[Any] = []
    for p in t.inference.premises:
        got = _joinable(p)
        if got is None:
            return None
        out += got
    return out


JOINED_ENTRIES = 576
"""The most phase vector entries of a chain (:meth:`_SymExport.step_entries`) for which
:func:`export_joined` writes the joined proof."""


def export_joined(
    theorem: Any, name: str = "main", describe: Callable[[Diagram], str] | None = None
) -> str:
    """Lean 4 source of ``theorem``, a chain of phase-table steps around one contraction: the
    contraction by the normaliser over the networks of the whole chain, the steps by their
    lemmas, joined by ``Equal.mul_trans``; :class:`NetUnsupported` outside that form, past
    :data:`JOINED_ENTRIES` or when the normaliser does not reach the contraction."""
    from archytaszx.semantics.decide import dimension_floors

    found = _joinable(theorem)
    if found is None or len(found) != 1 or theorem.inference.kind == "contraction":
        raise NetUnsupported("not a chain of phase-table steps around one contraction")
    if theorem.variables:
        raise NetUnsupported("a chain with multiplicities")
    left, right = found[0].lhs, found[0].rhs
    global _BS_ON
    saved = _BS_ON
    _clear_caches(memos=True)
    try:
        ex = _SymExport(left, right, describe, dimension_floors(left, right), joined=theorem)
        if ex.mults or ex.common is not None or ex.constraints or any(f > 1 for f in ex.fl):
            raise NetUnsupported("a chain over families, common scalars or floors")
        if ex.step_entries() > JOINED_ENTRIES:
            raise NetUnsupported(f"a chain with over {JOINED_ENTRIES} phase entries")
        _BS_ON = _bs_small(ex)
        if not ex.check() or ex.q is not None or ex.forced is not None:
            raise NetUnsupported(getattr(ex, "why", "the normal forms of the two networks differ"))
        return batched(ex.joined_source(theorem, name))
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    finally:
        _BS_ON = saved
        _clear_caches(memos=True)


def _scalar_parts(d: Diagram) -> Iterable[sp.Expr]:
    """The subexpressions of ``d``'s scalar."""
    return list(sp.preorder_traversal(sp.sympify(d.scalar.to_sympy())))


def _export_symbolic(
    left: Diagram,
    right: Diagram,
    name: str,
    describe: Callable[[Diagram], str] | None,
    floors: Mapping[str, int],
    shift: tuple[str, int] | None,
    original: tuple[dict[str, int], list[tuple[Diagram, Diagram]]] | None,
    fixed: Sequence[tuple[str, int] | tuple[str, int, bool]] | None,
    roots: bool = False,
    brief: bool = False,
    factors: int | None = None,
    phases: Sequence[PhaseVector] = (),
) -> str:
    """:func:`export_symbolic` with ``floors`` given; with ``roots``, scalar roots of unity of
    symbolic order as constant phase factors (:meth:`_SymExport.with_roots`)."""
    memo = _MEMO.get()
    key = None
    if memo is not None:
        try:
            key = pickle.dumps(
                (left, right, sorted(floors.items()), shift, original, fixed, roots, list(phases))
            )
        except (pickle.PicklingError, TypeError, AttributeError):
            key = None
        if key is not None and key in memo:
            raise NetUnsupported(memo[key])
    ex = _SymExport(left, right, describe, floors, roots, phases=phases)
    ex.brief = brief
    ex.shift = shift
    ex.fixed = fixed
    ex.factors = factors
    ex.out.original = original
    if shift is None and fixed is None and (mct := ex.mct_source(name)) is not None:
        return mct
    if shift is None and (lin := lin_source(ex, name)) is not None:
        return batched(lin, 1)
    global _BS_ON
    saved = _BS_ON
    _BS_ON = _bs_small(ex)
    try:
        try:
            ok = ex.check()
            why = getattr(ex, "why", "the normal forms of the two networks differ")
        except (Expansion, NetTooLarge):
            raise
        except (NetUnsupported, ScalarUnsupported) as exc:
            if memo is not None and key is not None:
                memo[key] = str(exc)
            raise
        if not ok:
            if memo is not None and key is not None:
                memo[key] = why
            raise NetUnsupported(why)
        _clear_caches()
        return batched(ex.source(name))
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    finally:
        _BS_ON = saved


def _clear_caches(memos: bool = False) -> None:
    """Empties every ``lru_cache`` of this module, with ``memos`` also the result memos of
    validate, scalar, graph and contract_symbolic, and runs the garbage collector."""
    for f in list(globals().values()):
        if callable(getattr(f, "cache_clear", None)) and hasattr(f, "cache_info"):
            f.cache_clear()
    if memos:
        from archytaszx.algebra import scalar
        from archytaszx.diagram import graph, validate
        from archytaszx.semantics import contract_symbolic

        for mod, names in (
            (
                validate,
                ("_FREE_SYMBOLS", "_NODE_SYMBOLS", "_NODE_CONSTRAINTS", "_NODE_ISSUES", "_REPORTS"),
            ),
            (
                scalar,
                (
                    "_NORMALIZED",
                    "_SIMPLIFIED",
                    "_TERMS",
                    "_FLAT",
                    "_SYMBOLIC_DELTAS",
                    "_RADIX",
                    "_REDUCED",
                ),
            ),
            (contract_symbolic, ("_BILINEAR",)),
        ):
            for nm in names:
                getattr(mod, nm).clear()
        graph.WIRE_KEYS.clear()
    gc.collect()


def _bs_small(ex: _SymExport) -> bool:
    """Whether a pair without multiplicities has binder or splitter nodes and at most BS_SMALL
    nodes in all."""
    if ex.mults:
        return False
    nodes = [n for lnet in (ex.a.net, ex.b.net) for n in ex.net(lnet)[0]]
    return len(nodes) <= BS_SMALL and any(n[0] in ("B", "S") for n in nodes)
