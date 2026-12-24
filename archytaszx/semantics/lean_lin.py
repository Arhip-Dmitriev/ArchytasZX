# Copyright 2026 Arkhip A. Dmitriev
# SPDX-License-Identifier: Apache-2.0
"""Export of large phaseless networks of one dimension by linear forms (``ArchytasZX.SymLin``).

Labels get the types x and z, which change across a Fourier box; the boundary has type z. Each
label's form over free labels of its type is read off the spiders by propagation; the phase sums
of the free x-labels leave one row each, solved for the free z-labels and part of the boundary.
Networks whose spiders tie boundary labels are certified behind two Fourier boxes at each boundary
label (``ArchytasZX.Detach``).
"""

from __future__ import annotations

import re
from collections import Counter, defaultdict, deque
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from math import isqrt
from typing import TYPE_CHECKING, Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.semantics.lean_scalar import Rt

if TYPE_CHECKING:
    from archytaszx.semantics.lean_sym import _SymExport

Form = dict[int, int]

_LONG_RE = re.compile(r"\A((?:/--(?:(?!-/).)*-/\s*)?)def (?=D\w*[nw]_\d+ : List )", re.DOTALL)
"""The chunk definition of a diagram's node or wire list, up to its name."""

LIN_MIN = 512
"""Pairs of networks with at least this many nodes together are tried by linear forms."""
LIN_MOD_MIN = 128
"""Pairs of networks with at least this many nodes together are tried by linear forms modulo a
literal dimension."""
LIN_RUN = 1024
"""Nodes or labels per checked theorem."""
LIN_WORK = 16384
"""Form entries added up per checked theorem of labels, when it has more than one label."""
PACK = 4096
"""Fields per packed number."""
EXP_THRESHOLD = 256
"""Lean's default ``exponentiation.threshold``."""


@dataclass
class Comb:
    """A label's part over the combined labels and the leg of its row at a Z spider that a combined
    label uses; for a combined label (``own``) also the part of its row, and the combination of
    such rows, by their labels, that gives it."""

    part: Form
    own: bool = False
    leg: int = 0
    row: Form = field(default_factory=dict)
    mix: Form = field(default_factory=dict)


@dataclass
class LinNet:
    """A network's certificate: label kinds, ranks, defining nodes and forms; rows of the free
    x-labels; ranks, rows and boundary forms of the free z-labels; ``core`` the nodes and the
    number of summed labels of the network behind two Fourier boxes at each boundary label; the
    rows and boundary forms hold modulo ``mod`` when it is not 0; with ``mixed`` also the forms,
    and ``comb`` and ``comb2`` are the labels and free z-labels over the combined ones."""

    nodes: Sequence[tuple[Any, ...]]
    nb: int
    off: int
    width: int
    kd: dict[int, int] = field(default_factory=dict)
    rk: dict[int, int] = field(default_factory=dict)
    df: dict[int, int] = field(default_factory=dict)
    forms: dict[int, Form] = field(default_factory=dict)
    tu: dict[int, Form] = field(default_factory=dict)
    rows: dict[int, Form] = field(default_factory=dict)
    rk2: dict[int, int] = field(default_factory=dict)
    du: dict[int, int] = field(default_factory=dict)
    ends: dict[int, Form] = field(default_factory=dict)
    core: tuple[Sequence[tuple[Any, ...]], int] | None = None
    mod: int = 0
    mixed: bool = False
    comb: dict[int, Comb] = field(default_factory=dict)
    comb2: dict[int, Comb] = field(default_factory=dict)


def _types(nodes: Sequence[tuple[Any, ...]], nb: int) -> dict[int, bool] | None:
    """Whether each label has type x, or None when the types clash or a label has none."""
    at: dict[int, list[int]] = defaultdict(list)
    for i, n in enumerate(nodes):
        for x in {*n[1], *n[2]}:
            at[x].append(i)
    ty = dict.fromkeys(range(nb), False)
    queue = deque(ty)
    while queue:
        x = queue.popleft()
        for i in at.get(x, ()):
            legs = (*nodes[i][1], *nodes[i][2])
            flip = nodes[i][0] == "F"
            if flip and legs[0] == legs[1]:
                return None
            for y in legs:
                if y == x:
                    continue
                t = ty[x] ^ flip
                if y not in ty:
                    ty[y] = t
                    queue.append(y)
                elif ty[y] != t:
                    return None
    return ty if all(x in ty for x in at) else None


def _combine(parts: Iterable[tuple[int, Form]], mod: int = 0) -> Form:
    """The sum of the forms times their coefficients, reduced to least absolute values modulo
    ``mod`` when it is not 0."""
    out: Counter[int] = Counter()
    for c, f in parts:
        for x, a in f.items():
            out[x] += c * a
    if mod:
        half = mod // 2
        return {x: (a + half) % mod - half for x, a in out.items() if a % mod}
    return {x: a for x, a in out.items() if a}


def _propagate(
    rows: Sequence[Sequence[tuple[int, int]]],
    seeds: Iterable[int],
    mod: int = 0,
) -> tuple[dict[int, Form], dict[int, int], dict[int, int], list[int]]:
    """Forms, ranks and defining rows of the labels of ``rows`` (labels with coefficients, each
    row zero) by solving a row for its last unknown label with a unit coefficient, the first
    unknown seed made free where none is left; and the free labels."""
    at: dict[int, list[int]] = defaultdict(list)
    left = []
    for i, r in enumerate(rows):
        labs = Counter(x for x, _ in r)
        left.append(len(labs))
        for x in labs:
            at[x].append(i)
    form: dict[int, Form] = {}
    rank: dict[int, int] = {}
    by: dict[int, int] = {}
    free = []
    ready = deque(i for i, k in enumerate(left) if k == 1)

    def put(x: int, f: Form) -> None:
        form[x] = f
        rank[x] = len(rank) + 1
        for i in at.get(x, ()):
            left[i] -= 1
            if left[i] == 1:
                ready.append(i)

    def drain() -> None:
        while ready:
            i = ready.popleft()
            open_ = [(x, c) for x, c in rows[i] if x not in form]
            if len(open_) != 1 or abs(open_[0][1]) != 1:
                continue
            x, c = open_[0]
            by[x] = i
            put(x, _combine(((-c * a, form[y]) for y, a in rows[i] if y != x), mod))

    drain()
    for x in seeds:
        if x not in form:
            free.append(x)
            put(x, {x: 1})
            drain()
    return form, rank, by, free


def _vanish(row: Iterable[tuple[int, int]], form: dict[int, Form], mod: int = 0) -> bool:
    return not _combine(((c, form[x]) for x, c in row), mod)


def _mixed(
    rows: Sequence[Sequence[tuple[int, int]]],
    seeds: Iterable[int],
    mod: int,
) -> tuple[dict[int, Form], dict[int, int], dict[int, int], list[int], dict[int, Comb]]:
    """`_propagate` modulo the prime ``mod``, with the rows left over solved for the free labels
    made last; and the labels over those combined ones."""
    form, rank, by, free = _propagate(rows, seeds, mod)
    place = {x: i for i, x in enumerate(free)}
    used = set(by.values())
    lead: dict[int, Form] = {}
    mix: dict[int, Form] = {}
    own: dict[int, tuple[int, Form]] = {}
    for i, r in enumerate(rows):
        f = {} if i in used else _combine(((c, form[x]) for x, c in r), mod)
        start, m = f, {i: 1}
        while hit := [x for x in f if x in lead]:
            u = max(hit, key=place.__getitem__)
            c = -f[u]
            f = _combine(((1, f), (c, lead[u])), mod)
            m = _combine(((1, m), (c, mix[u])), mod)
        if f:
            u = max(f, key=place.__getitem__)
            c = pow(f[u], -1, mod)
            lead[u], mix[u] = _combine([(c, f)], mod), _combine([(c, m)], mod)
            own[u] = (i, start)
    if not lead:
        return form, rank, by, free, {}
    label = {i: u for u, (i, _) in own.items()}
    value: dict[int, Form] = {}
    for u in sorted(lead, key=place.__getitem__):
        rest = [(-c, x) for x, c in lead[u].items() if x != u]
        value[u] = _combine(((c, value.get(x, {x: 1})) for c, x in rest), mod)
        mix[u] = _combine([(1, mix[u]), *((c, mix[x]) for c, x in rest if x in lead)], mod)
    comb = {}
    for x, f in form.items():
        part = {u: c for u, c in f.items() if u in lead}
        if part:
            comb[x] = Comb(part)
            form[x] = _combine(((c, value.get(u, {u: 1})) for u, c in f.items()), mod)
    for u, (i, start) in own.items():
        by[u] = i
        row = {x: c for x, c in start.items() if x in lead}
        comb[u] = Comb({u: 1}, True, 0, row, {label[j]: c for j, c in mix[u].items()})
    return form, rank, by, [x for x in free if x not in lead], comb


def _first(
    nodes: Sequence[tuple[Any, ...]], nb: int, off: int, width: int, mod: int = 0
) -> LinNet | None:
    """The certificate up to the rows of the free x-labels, or None; modulo the prime ``mod``
    with combined labels when it is not 0."""
    ty = _types(nodes, nb)
    if ty is None or any(x not in ty for x in range(off, off + width)):
        return None
    if any(not (x < nb or off <= x < off + width) for x in ty):
        return None
    rows: list[list[tuple[int, int]]] = []
    owner = []
    four = []
    for i, (kind, os, is_, *_) in enumerate(nodes):
        legs = (*os, *is_)
        if kind == "F":
            four.append((i, *(legs if ty[legs[0]] else legs[::-1])))
        elif kind == "Z":
            new = [[(legs[0], 1), (y, -1)] for y in legs[1:]]
            rows += new
            owner += [i] * len(new)
        else:
            rows.append([(x, 1) for x in os] + [(x, -1) for x in is_])
            owner.append(i)
    seeds = [*range(nb), *(a for _, a, _ in four), *(b for _, _, b in four), *sorted(ty)]
    comb: dict[int, Comb] = {}
    if mod:
        form, rank, by, free, comb = _mixed(rows, seeds, mod)
        shared = {owner[by[x]] for x, e in comb.items() if e.own}
        for x, i in by.items():
            if owner[i] in shared and nodes[owner[i]][0] == "Z":
                comb.setdefault(x, Comb({})).leg = rows[i][1][0]
    else:
        form, rank, by, free = _propagate(rows, seeds)
    if not all(x in free for x in range(nb)) or not all(_vanish(r, form, mod) for r in rows):
        return None
    net = LinNet(nodes, nb, off, width, rk=rank, forms=form, mod=mod, mixed=mod > 0, comb=comb)
    is_free = set(free)
    for x, t in ty.items():
        net.kd[x] = (1 if t else 3) if x in is_free else (0 if t else 2)
    net.df = {x: owner[i] for x, i in by.items()}
    parts: dict[int, list[tuple[int, Form]]] = {x: [] for x in free if ty[x]}
    net.tu = {x: {} for x in parts}
    for i, a, b in four:
        for u, c in form[a].items():
            net.tu[u][i] = c
            parts[u].append((c, form[b]))
    net.rows = {u: _combine(p, mod) for u, p in parts.items()}
    return net


def _second(net: LinNet, seeds: Iterable[int]) -> list[int] | None:
    """Solves the rows of ``net`` modulo its ``mod`` from the boundary labels ``seeds``; the free
    boundary labels, or None when a row is left over."""
    keys = sorted(net.rows)
    rows = [sorted(net.rows[u].items()) for u in keys]
    inner = [x for x in range(net.off, net.off + net.width) if net.kd[x] == 3]
    order = [*seeds, *range(net.nb), *inner]
    if net.mixed:
        form, rank, by, free, net.comb2 = _mixed(rows, order, net.mod)
    else:
        form, rank, by, free = _propagate(rows, order, net.mod)
    if any(x >= net.nb for x in free) or not all(_vanish(r, form, net.mod) for r in rows):
        return None
    net.ends, net.rk2 = form, rank
    net.du = {x: keys[i] for x, i in by.items()}
    return free


def _boxed(nodes: Sequence[tuple[Any, ...]], nb: int, top: int) -> list[tuple[Any, ...]]:
    """The nodes of ``SymLin.detach nb top``: Fourier boxes from each boundary label ``l`` to
    ``top + l`` and on to ``top + nb + l``, which stands for ``l`` in ``nodes``."""

    def lift(legs: Sequence[int]) -> tuple[int, ...]:
        return tuple(top + nb + x if x < nb else x for x in legs)

    return [
        *(("F", (x,), (top + x,), 0, 0) for x in range(nb)),
        *(("F", (top + x,), (top + nb + x,), 0, 0) for x in range(nb)),
        *((kind, lift(os), lift(is_), dim, ph) for kind, os, is_, dim, ph in nodes),
    ]


def lin_certs(
    nets: Sequence[tuple[Sequence[tuple[Any, ...]], Sequence[int], Sequence[int]]],
    mod: int = 0,
) -> tuple[LinNet, LinNet] | None:
    """The certificates of two networks (nodes, summed and boundary labels) with the same boundary
    equations, tried over the integers, then modulo ``mod`` when it is not 0 and with combined
    labels when it is prime, or None."""
    parts = []
    for nodes, summed, bnd in nets:
        nb = len(bnd)
        off = summed[0] if summed else nb
        if tuple(bnd) != tuple(range(nb)) or nb > off:
            return None
        if tuple(summed) != tuple(range(off, off + len(summed))):
            return None
        for kind, os, is_, dim, ph in nodes:
            if kind not in ("Z", "X", "F") or dim != 0 or ph != 0 or not (*os, *is_):
                return None
            if kind == "F" and (len(os), len(is_)) != (1, 1):
                return None
        parts.append((nodes, nb, off, len(summed)))
    if parts[0][1] != parts[1][1]:
        return None
    plain = [_first(*p) for p in parts]
    found = _solved(plain)
    if found is not None:
        return found

    def behind(mod: int = 0) -> list[LinNet | None]:
        nets = []
        for nodes, nb, off, w in parts:
            net = _first(_boxed(nodes, nb, off + w), nb, off, w + 2 * nb, mod)
            if net is not None:
                net.core = (nodes, w)
            nets.append(net)
        return nets

    boxed = behind()
    found = _solved(boxed)
    if found is None and mod:
        found = _solved(plain, mod) or _solved(boxed, mod)
        if found is None and sp.isprime(mod):
            found = _solved([_first(*p, mod) for p in parts], mod) or _solved(behind(mod), mod)
    return found


def _solved(firsts: Sequence[LinNet | None], mod: int = 0) -> tuple[LinNet, LinNet] | None:
    """The two certificates completed with the same boundary equations, modulo ``mod`` when it is
    not 0, or None."""
    a, b = firsts
    if a is None or b is None:
        return None
    if mod:
        for net in (a, b):
            net.mod = mod
            net.rows = {u: _combine([(1, f)], mod) for u, f in net.rows.items()}
    for x, y in ((b, a), (a, b)):
        for order in (range(x.nb - 1, -1, -1), range(x.nb)):
            free = _second(x, order)
            if free is None or _second(y, free) != free:
                continue
            if all(a.ends[i] == b.ends[i] for i in range(a.nb)):
                return a, b
    return None


def _powers(net: LinNet) -> tuple[int, int, int]:
    """The exponents of ``√d`` and ``1/√d`` from the nodes and the number of free x-labels."""
    p = sum(2 for n in net.nodes if n[0] == "X")
    q = sum(len(n[1]) + len(n[2]) if n[0] == "X" else n[0] == "F" for n in net.nodes)
    return p, q, sum(k == 1 for k in net.kd.values())


def _exponent(m: Any, d: sp.Expr) -> int | None:
    """``k`` with ``m = √d^k``, negative only at a literal ``d``, or None."""
    m = sp.sympify(m)
    if m == 1:
        return 0
    if d.is_Symbol:
        base, e = m.as_base_exp()
        if base not in (d, Rt(d)) or not e.is_Integer or e < 0:
            return None
        return int(2 * e if base == d else e)
    if d == 1:
        return 0 if m.replace(Rt, lambda _: sp.Integer(1)) == 1 else None
    if not d.is_Integer or d < 2:
        return None
    q, root = m.as_independent(Rt)
    if not q.is_Rational or q <= 0 or not (root == 1 or root.func == Rt):
        return None
    f, n = sp.Integer(1) if root == 1 else root.args[0], int(d)
    k, square = 0, sp.Rational(q * q * f)
    for part, sign in ((int(square.p), 1), (int(square.q), -1)):
        while part % n == 0:
            part //= n
            k += sign
        if part != 1:
            return None
    return None if root != 1 and (k % 2 == 0 or n % int(f)) else k


def _scaled(k: int, b: int, dim: str, s: int = 1, f: int = 1) -> str:
    """The proof that a scalar ``√dim^k`` times ``dim ^ b`` is ``√dim ^ (k + 2 b)``, the scalar
    written with ``s √f`` for ``√dim`` when ``s > 1``."""
    j, odd = divmod(k + 2 * b, 2)
    if not odd:
        return f"rt_pow_two ({dim}) {j} (by push_cast; ring)"
    if s == 1:
        return f"rt_pow_odd ({dim}) {j} (by push_cast; ring)"
    given = f"(d := {dim}) (s := {s})"
    root = f"rt_sq_mul {given} {f}" if f > 1 else f"rt_sq_one {given}"
    return f"rt_pow_odd ({dim}) {j} (by rw [{root} (by norm_num)]; push_cast; ring)"


def _packed(cmd: str, name: str, fields: Sequence[int]) -> str:
    """The table command ``cmd`` on ``fields``."""
    w = max(1, max(fields, default=0).bit_length())
    chunks = []
    for i in range(0, len(fields), PACK):
        n = 0
        for j, x in enumerate(fields[i : i + PACK]):
            n |= x << (w * j)
        chunks.append(hex(n))
    return f"lin_{cmd} {name} {w} {PACK} {len(fields)} [{', '.join(chunks)}]"


def _fields(f: Form) -> list[int]:
    """The length and the entries by label, each coefficient ``c`` as ``2c`` or ``-2c - 1``."""
    out = [len(f)]
    for x, c in sorted(f.items()):
        out += [x, 2 * c if c >= 0 else -2 * c - 1]
    return out


def _runs(
    name: str,
    start: int,
    count: int,
    head: str,
    check: str,
    cat: str,
    sums: Sequence[Callable[[int], int]] = (),
    work: Callable[[int], int] | None = None,
) -> tuple[list[str], tuple[int, ...]]:
    """Theorem ``name`` that ``head`` holds of the first index, the count and the totals of
    ``sums`` over the indices, in runs of at most `LIN_RUN` indices and `LIN_WORK` of ``work``
    proved by ``check`` and joined by ``cat``; and the totals."""
    parts: list[tuple[str, int, int, tuple[int, ...]]] = []
    decls = []

    def stated(a: int, k: int, v: tuple[int, ...]) -> str:
        return head.format(a=a, k=k, v=" ".join(map(str, v)))

    cuts, done = [start], 0
    for i in range(start, start + count):
        w = work(i) if work else 0
        if i > cuts[-1] and (i - cuts[-1] == LIN_RUN or done + w > LIN_WORK):
            cuts.append(i)
            done = 0
        done += w
    for j, (a, b) in enumerate(zip(cuts, [*cuts[1:], start + count], strict=True)):
        k = b - a
        v = tuple(sum(map(f, range(a, a + k))) for f in sums)
        parts.append((f"{name}_0_{j}", a, k, v))
        vs = " ".join(map(str, v))
        decls.append(
            f"theorem {name}_0_{j} : {stated(a, k, v)} :=\n  {check.format(a=a, k=k, v=vs)}"
        )
    level = 0
    while len(parts) > 1:
        level += 1
        merged = []
        for j in range(0, len(parts), 2):
            if j + 1 == len(parts):
                merged.append(parts[j])
                continue
            (p, a, k, v), (q, b, m, u) = parts[j], parts[j + 1]
            t = f"{name}_{level}_{j // 2}"
            z = tuple(x + y for x, y in zip(v, u, strict=True))
            proof = cat.format(p=p, q=q, a=a, b=b, j=k, k=m, n=k + m)
            decls.append(f"theorem {t} : {stated(a, k + m, z)} :=\n  {proof}")
            merged.append((t, a, k + m, z))
        parts = merged
    top, _, _, total = parts[0]
    decls.append(f"theorem {name} : {stated(start, count, total)} := {top}")
    return decls, total


def _all_runs(
    name: str, fn: str, start: int, count: int, work: Callable[[int], int] | None = None
) -> list[str]:
    """Theorem ``name`` that ``allR fn count start`` is true, in runs by ``work``."""
    return _runs(
        name,
        start,
        count,
        f"allR {fn} {{k}} {{a}} = true",
        "by decide +kernel",
        "allR_cat _ {a} {b} {n} {j} {k} rfl rfl {p} {q}",
        work=work,
    )[0]


def _comb_fields(comb: dict[int, Comb]) -> list[int]:
    """The fields of ``lin_comb``."""
    out: list[int] = []
    for x, e in sorted(comb.items()):
        out += [x, int(e.own), e.leg, *_fields(e.part), *_fields(e.row), *_fields(e.mix)]
    return out


def _net_decls(net: LinNet, name: str, doc: str) -> list[str]:
    """The tables, the certificate ``LC{t}``, the network ``name`` it gives with the docstring
    ``doc`` and its checks; for a network behind Fourier boxes ``LC{t}`` holds its nodes only and
    ``LB{t}`` is the checked certificate."""
    t = name[1:]
    labs: list[int] = []
    ends: list[int] = []
    rows: list[int] = []
    for x in sorted(net.kd):
        labs += [x, net.kd[x], net.rk[x], net.df.get(x, 0), *_fields(net.forms[x])]
        if net.kd[x] == 3:
            ends += [x, net.rk2[x], net.du.get(x, 0), *_fields(net.ends[x])]
        elif net.kd[x] == 1:
            rows += [x, *_fields(net.tu[x]), *_fields(net.rows[x])]
    nodes: list[int] = []
    for i, (kind, os, is_, *_) in enumerate(net.nodes if net.core is None else net.core[0]):
        nodes += [i, "ZXF".index(kind), len(os), len(is_), *os, *is_]
    m, lc = len(net.nodes), f"LC{t}"
    make = f"mkCertM {net.mod}" if net.mod else "mkCert"
    sizes = f"{m} {net.nb} {net.off} {net.width}"
    tabs = f"LL{t} LF{t} LR{t}"
    if net.mixed:
        make, tabs = f"mkCertC {net.mod}", f"{tabs} LX{t} LY{t}"
    decls = [
        _packed("labs", f"LL{t}", labs),
        _packed("free", f"LF{t}", ends),
        _packed("rows", f"LR{t}", rows),
        _packed("net", f"LN{t}", nodes),
    ]
    if net.mixed:
        decls += [
            _packed("comb", f"LX{t}", _comb_fields(net.comb)),
            _packed("comb", f"LY{t}", _comb_fields(net.comb2)),
        ]
    if net.core is None:
        decls += [
            (
                f"/-- The certificate of {name}. -/\nnoncomputable def {lc} : Cert :=\n"
                f"  {make} {sizes} LN{t} {tabs}"
            ),
            f"{doc}noncomputable def {name} : Net := {lc}.net",
        ]
    else:
        inner = f"{len(net.core[0])} {net.nb} {net.off} {net.core[1]}"
        decls += [
            (
                f"/-- The nodes and sizes of {name}. -/\nnoncomputable def {lc} : Cert :=\n"
                f"  mkCert {inner} LN{t} .e .e .e"
            ),
            f"{doc}noncomputable def {name} : Net := {lc}.net",
            (
                f"/-- The tables of {name} behind Fourier boxes. -/\n"
                f"noncomputable def LK{t} : Cert :=\n  {make} {sizes} .e {tabs}"
            ),
            (
                f"/-- The certificate of {name} behind Fourier boxes. -/\n"
                f"noncomputable def LB{t} : Cert := LK{t}.back {lc}"
            ),
        ]
        lc, name = f"LB{t}", f"LB{t}.net"

    def x_end(i: int) -> int:
        _, os, is_, *_ = net.nodes[i]
        return int(os[0] if net.kd[os[0]] <= 1 else is_[0])

    def z_end(i: int) -> int:
        _, os, is_, *_ = net.nodes[i]
        return int(is_[0] if net.kd[os[0]] <= 1 else os[0])

    def read(i: int) -> int:
        return len(net.forms[x_end(i)]) if net.nodes[i][0] == "F" else 0

    def power(i: int) -> int:
        return 2 if net.nodes[i][0] == "X" else 0

    def inverse(i: int) -> int:
        kind, os, is_, *_ = net.nodes[i]
        return len(os) + len(is_) if kind == "X" else int(kind == "F")

    new, (_, _, r) = _runs(
        f"{lc}_node",
        0,
        m,
        f"{lc}.NR {{a}} {{k}} {{v}}",
        f"{lc}.runN_ok _ _ _ _ _ (by decide +kernel)",
        "Cert.NR.cat {p} {q} rfl rfl rfl rfl rfl",
        (power, inverse, read),
    )
    decls += new

    def added(x: int) -> int:
        boxes = sum(len(net.forms[z_end(i)]) for i in net.tu.get(x, ()))
        return boxes + sum(len(net.ends[y]) for y in net.rows.get(x, ()))

    new, (r1, _) = _runs(
        f"{lc}_lab",
        net.off,
        net.width,
        f"{lc}.LR {{a}} {{k}} {{v}}",
        f"{lc}.runL_ok _ _ _ _ (by decide +kernel)",
        "Cert.LR.cat {p} {q} rfl rfl rfl rfl",
        (lambda x: len(net.tu.get(x, ())), lambda x: int(net.kd[x] == 1)),
        added,
    )
    decls += new
    if r != r1:
        raise ValueError("the Fourier boxes' entries are not those of the free labels")
    decls += _all_runs(f"{lc}_bnd", f"{lc}.bndB", 0, net.nb)
    com = ""
    if net.mixed:

        def mixing(x: int) -> int:
            e, g = net.comb.get(x), net.comb2.get(x)
            out = sum(len(net.comb[u].row) for u in e.mix) if e else 0
            if x in net.df:
                _, os, is_, *_ = net.nodes[net.df[x]]
                out += sum(len(net.comb[y].part) for y in (*os, *is_) if y in net.comb)
            if g:
                out += sum(len(net.comb2[u].row) for u in g.mix)
            if x in net.du:
                row = net.rows[net.du[x]]
                out += sum(len(net.comb2[y].part) for y in row if y in net.comb2)
            return out

        decls += _all_runs(f"{lc}_com", f"{lc}.comB", net.off, net.width, mixing)
        decls += _all_runs(f"{lc}_cob", f"{lc}.comB", 0, net.nb, mixing)
        com = f" (.inr ⟨{lc}_com, {lc}_cob⟩)"
    decls.append(
        f"theorem {lc}_ok : {lc}.OK {name} :=\n"
        f"  Cert.ok_net {lc} (by decide) {lc}_node {lc}_lab {lc}_bnd{com}"
    )
    return decls


def _drop_net(decls: list[str], name: str) -> str:
    """Removes the definition of the network ``name`` and of its lists from ``decls``; its
    docstring."""
    doc = ""
    kept = []
    for x in decls:
        m = re.match(rf"((?:/--(?:(?!-/).)*-/\s*)?)def {name}((?:[nsb]_\d+)?) : ", x, re.DOTALL)
        if m is None:
            kept.append(x)
        elif not m[2]:
            doc = m[1]
    decls[:] = kept
    return doc


def lin_source(ex: _SymExport, name: str, least: int | None = None) -> str | None:
    """The proof by ``SymLin.equal_lin``, or None when the networks have fewer than ``least``
    nodes together (`LIN_MIN` by default), those with `LIN_MOD_MIN` modulo a literal dimension
    excepted, or are not in reach."""
    out = ex.out
    pair = (ex.a.net, ex.b.net)
    if ex.mults or ex.constraints or ex.common is not None or out.sc.opaques or out.family:
        return None
    least = LIN_MIN if least is None else least
    size = sum(len(n.nodes) for n in pair)
    if size < min(least, LIN_MOD_MIN) or ex.a.name == ex.b.name:
        return None
    if len(out.dims) != 1 or any(out.labs.values()) or ex.pt[0] or ex.rules[0] is not None:
        return None
    d = sp.sympify(out.dim_exprs[0])
    k0, k1 = _exponent(ex.m0, d), _exponent(ex.m1, d)
    if k0 is None or k1 is None:
        return None
    mod = int(d) if d.is_Integer and d > 1 and size >= LIN_MOD_MIN else 0
    if size < least and not mod:
        return None
    certs = lin_certs([ex.net(n) for n in pair], mod)
    if certs is None or (size < least and not certs[0].mod):
        return None
    (p0, q0, u0), (p1, q1, u1) = map(_powers, certs)
    excess = (k0 + p0 + 2 * u0 + q1) - (k1 + p1 + 2 * u1 + q0)
    if d == 1:
        k0, k1 = k0 + max(-excess, 0), k1 + max(excess, 0)
    elif excess:
        return None
    ex.texts()
    A, B = ex.a.name, ex.b.name
    decls: list[str] = []
    for lab, cert in zip((ex.a, ex.b), certs, strict=True):
        decls += _net_decls(cert, lab.name, _drop_net(out.decls, lab.name))
    b0, b1 = (f"LC{x[1:]}" for x in (A, B))
    c0, c1, M0, M1 = b0, b1, A, B
    boxed = certs[0].core is not None
    if boxed:
        c0, c1 = (f"LB{x[1:]}" for x in (A, B))
        M0, M1 = f"{c0}.net", f"{c1}.net"
    env, s0, s1 = ex.env_at(), ex.stated_s(0), ex.stated_s(1)
    dt = out.dims[0]
    same = _all_runs("linC", f"(fun l => eqF ({c0}.C l) ({c1}.C l))", 0, certs[0].nb)
    out.zero_labs = max(c.off + (c.width if c.core is None else c.core[1]) for c in certs)
    lit = d.is_Integer
    low = min(k0, k1)
    shift = (1 - low) // 2 if low < 0 else 0
    split = lit and (low < 0 or k0 % 2 == 1 or k1 % 2 == 1)
    t0, t1, lead = s0, s1, ""
    if d == 1:
        h0 = h1 = "by simp [rt]"
    elif split:
        t0, t1 = (f"({s} * ((({dt} : ℕ) : ℂ)) ^ {shift})" for s in (s0, s1))
        lead = f"equal_lin_div {env} ({dt}) {shift} (by decide) {s0} {s1} {t0} {t1} rfl rfl <|\n  "
        roots = [next(iter(sp.sympify(m).atoms(Rt)), Rt(1)).args[0] for m in (ex.m0, ex.m1)]
        h0, h1 = (
            _scaled(k, shift, dt, isqrt(int(d / f)), int(f))
            for k, f in zip((k0, k1), roots, strict=True)
        )
        k0, k1 = k0 + 2 * shift, k1 + 2 * shift
    else:
        sc = "by first | rfl | (simp; done) | (norm_num; done)"
        h0, h1 = (
            sc if sp.sympify(m).has(Rt) else f"rt_pow_two ({dt}) {k // 2} ({sc})"
            for m, k in ((ex.m0, k0), (ex.m1, k1))
        )
    pos = "(by first | omega | positivity)"
    dims = f"(fun l => congrArg {env}.dimv (DBridge.lookup_labs0 _ l))"
    if boxed:
        lead += (
            f"equal_back (E := {env}) (d := {dt}) {pos} rfl\n    {dims}\n    (c0 := LK{A[1:]}) "
            f"(b0 := {b0}) (c1 := LK{B[1:]}) (b1 := {b1}) (by decide +kernel) "
            f"(by decide +kernel) rfl\n    {c0}_ok {c1}_ok <|\n  "
        )
    thm, over = "equal_lin", ""
    if certs[0].mod:
        thm, over = "equal_linM", " ⟨1, by rfl⟩ ⟨1, by rfl⟩"
    top = max(k0, k1, 2 * shift) // 2 if lit else 0
    power = f"set_option exponentiation.threshold {top} in\n" if top > EXP_THRESHOLD else ""
    decls += [
        *same,
        (
            f"{power}/-- The diagrams are equal for every value of their dimensions and "
            f"phases. -/\ntheorem {name} {ex.bh} :\n    Equal {env} {s0} {A} {s1} {B} :=\n"
            f"  {lead}{thm} {env} ({dt}) {pos} rfl (fun _ => rfl)\n"
            f"    {dims} {c0} {c1} {M0} {M1}{over}\n"
            f"    {c0}_ok {c1}_ok rfl linC\n"
            f"    {p0} {q0} {u0} {p1} {q1} {u1} {c0}_node.pw {c0}_node.qw {c0}_lab.cU\n    "
            f"{c1}_node.pw {c1}_node.qw {c1}_lab.cU\n"
            f"    {t0} {t1} {k0} {k1} ({h0}) ({h1}) rfl"
        ),
    ]
    out.decls += ["open SymLin", *decls]
    out.diagram_theorem(name, ex.bh, ex.ah, s0, ex.a, s1, ex.b, env=env)
    out.decls = [_LONG_RE.sub(r"\1lit_def ", x) for x in out.decls]
    return out.source(
        lead="  equality over symbolic dimensions by linear forms on the labels (ArchytasZX.SymLin)"
    )
