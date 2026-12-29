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

"""Lean export of a pair of bounded width (``ArchytasZX/BoundedWidth.lean``).

:func:`export_bounded` writes both sides as ``FamDiagram`` literals, an open link end or a closed
link behind a phaseless ``Z(1 -> 1)``, and a ``BW.Cert``: the rows that span every pair of
matrices the copies can give, per residue of the count and of the copy. ``BW.bounded_width``
turns its checks, closed by ``decide +kernel``, into the equality at every count."""

from __future__ import annotations

import itertools
import math
import re
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Terms,
    common_ring,
    scalar_terms,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics.defined import needed_conditions
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_stated import (
    Hypothesis,
    LeanText,
    binders,
    bound,
    hypotheses,
    own_symbols,
    typed,
)

Port = tuple[int, bool, int]
"""Node, output or not, place."""

Entries = dict[tuple[int, int, int], Laurent]
"""A pair of matrices: side, row and column to entry."""

MAX_WORK = 200_000
"""The most products of integers that a certificate may ask of the kernel."""

MAX_STEP = 30_000
"""The most products of integers in one theorem of a certificate."""

_KINDS = {k: k for k in ("Z", "X", "F", "W", "T", "Ti", "B", "S")}
_NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9]*\Z")


def _port(ref: PortRef) -> Port:
    return (int(ref.node_id), ref.direction is Direction.OUTPUT, ref.index)


@dataclass
class _Node:
    """A template node: its kind, dimension, second dimension, leg dimensions, and phase per
    residue of the count and of the copy."""

    kind: str
    dim: int
    second: int
    outs: list[int]
    ins: list[int]
    phase: list[list[tuple[Fraction, dict[str, Fraction]]]] | None = None


@dataclass
class _Side:
    """A side as a ``FamDiagram``: nodes, wires, boundary, boxes and links ``(l1, l2, e1, e2)``,
    its scalar at each residue and over one period, its number ``a n + b`` of copies,
    which links are closed, and the nodes that the text does not have."""

    nodes: dict[int, _Node] = field(default_factory=dict)
    wires: list[tuple[Port, Port]] = field(default_factory=list)
    outs: list[Port] = field(default_factory=list)
    ins: list[Port] = field(default_factory=list)
    boxes: list[list[int]] = field(default_factory=list)
    links: list[tuple[Port, Port, Port, Port]] = field(default_factory=list)
    scalars: list[Terms] = field(default_factory=list)
    ratio: Terms = field(default_factory=list)
    a: int = 1
    b: int = 0
    rings: set[int] = field(default_factory=set)
    added: list[int] = field(default_factory=list)

    @property
    def copies(self) -> str:
        """The number of copies in Lean."""
        many = "n" if self.a == 1 else f"{self.a} * n"
        return f"{many} + {self.b}" if self.b else many

    @property
    def number(self) -> str:
        """:attr:`copies` as an argument."""
        return self.copies if self.copies == "n" else f"({self.copies})"

    @property
    def boxed(self) -> set[int]:
        """The nodes in a box."""
        return {x for box in self.boxes for x in box}

    def dim(self, p: Port) -> int:
        """A leg's dimension."""
        node = self.nodes[p[0]]
        return (node.outs if p[1] else node.ins)[p[2]]

    @property
    def cut(self) -> list[int]:
        """The dimensions of the links."""
        return [self.dim(link[0]) for link in self.links]

    def at(self, p: int, q: int, run: int, copy: int) -> int:
        """The place in a phase table of a copy at a count of the residue ``run``."""
        return (self.a * run + self.b) % (self.a * q) * (self.a * p) + copy % (self.a * p)

    def slots(self, boxed: bool) -> list[int]:
        """The dimension of each slot of the nodes in a box or outside, 1 elsewhere."""
        inside = self.boxed
        return [self.dim(p) if (p[0] in inside) == boxed else 1 for p in (*self.outs, *self.ins)]

    def rad(self, boxed: bool) -> int:
        """The number under the square roots of one copy, or of the outside."""
        out, inside = 1, self.boxed
        for x, node in self.nodes.items():
            if (x in inside) == boxed:
                out *= node.dim ** {"X": len(node.outs) + len(node.ins), "F": 1}.get(node.kind, 0)
        return out


def _read(side: bw.Side, p: int, q: int, ratio: Terms) -> _Side:
    """``side`` as a :class:`_Side`."""
    d, out = side.d, _Side()
    copy_index: dict[NodeId, str | None] = {}
    counts = {(item.a, item.b) for item in side.boxes.values()}
    if len(counts) > 1:
        raise NetUnsupported("the boxes of one side differ in their count")
    for out.a, out.b in counts:
        pass
    for _bid, item in sorted(side.boxes.items()):
        box = item.box
        if box.port_scope or side.hubs:
            raise NetUnsupported("a spider outside the boxes has a leg per copy")
        if box.groups or box.sheets:
            raise NetUnsupported("the copies' legs are laid out in groups")
        out.boxes.append(sorted(int(x) for x in box.node_scope))
        for nid in box.node_scope:
            copy_index[nid] = None if box.index is None else str(box.index)
        for w in d.wires:
            if w.a in side.link:
                continue
            owners = {side.owner.get(r.node_id) for r in (w.a, w.b)}
            if len(owners) == 2 and None not in owners:
                raise NetUnsupported("a wire joins two boxes copy by copy")
    for nid, node in sorted(d.nodes.items()):
        kind = _KINDS.get(node.generator_type.name)
        if kind is None:
            raise NetUnsupported(f"generator {node.generator_type.name}")
        outs = [int(x.dim.to_int()) for x in node.outputs]
        ins = [int(x.dim.to_int()) for x in node.inputs]
        phase: Any = node.phase
        dims = outs + ins
        dim = dims[0] if dims else int(phase.dim.to_int())
        second = 0
        if kind in ("B", "S"):
            dim, second = ins if kind == "B" else outs
        new = _Node(kind, dim, second, outs, ins)
        if phase is not None:
            if phase.is_weighted:
                raise NetUnsupported("a spider has weights")
            if not phase.is_zero:
                new.phase = [
                    _turns(
                        phase, dim, _values(side, copy_index.get(nid), (r - out.b) // out.a % q, i)
                    )
                    for r in range(out.a * q)
                    for i in range(out.a * p)
                ]
        out.nodes[int(nid)] = new
    wires = [(w.a, w.b) for w in sorted(d.wires, key=lambda w: w.sort_key())]
    fresh = 1 + max(out.nodes, default=0)

    def held(dim: int) -> int:
        nonlocal fresh
        out.nodes[fresh] = _Node("Z", dim, 0, [dim], [dim])
        out.added.append(fresh)
        fresh += 1
        return fresh - 1

    ends: dict[PortRef, Port] = {}
    taken: set[frozenset[PortRef]] = set()
    boundary = {}
    for a, b in wires:
        if a in side.link and b in side.link:
            x = held(side._dim(a))
            for ref in (a, b):
                ends[ref] = (x, not _port(ref)[1], 0)
            taken.add(frozenset((a, b)))
    for ref in (r for link in side.links for r in (link.p, link.q)):
        other = side.partner.get(ref)
        if other is not None and other not in side.link:
            ends[ref] = _port(other)
            taken.add(frozenset((ref, other)))
    for ref in (*d.boundary_inputs, *d.boundary_outputs):
        if ref in side.link:
            x = held(side._dim(ref))
            towards = not _port(ref)[1]
            ends[ref] = (x, towards, 0)
            boundary[ref] = (x, not towards, 0)
    out.links = [(_port(x.p), _port(x.q), ends[x.p], ends[x.q]) for x in side.links]
    out.wires = [(_port(a), _port(b)) for a, b in wires if frozenset((a, b)) not in taken]
    out.outs = [boundary.get(r) or _port(r) for r in d.boundary_outputs]
    out.ins = [boundary.get(r) or _port(r) for r in d.boundary_inputs]
    out.rings = {t for t, x in enumerate(side.links) if x.cyclic}
    out.scalars, out.ratio = _scalars(side, p, ratio, out.a, out.b)
    return out


def _bare(side: _Side) -> _Side:
    """``side`` without copies: its outside, each open link one wire, each closed link gone."""
    inside = side.boxed
    gone = inside | {side.links[t][2][0] for t in side.rings}
    nodes = {
        x: replace(node, phase=node.phase and node.phase[:1])
        for x, node in side.nodes.items()
        if x not in gone
    }
    wires = [w for w in side.wires if w[0][0] not in inside]
    wires += [(e2, e1) for t, (_p, _q, e1, e2) in enumerate(side.links) if t not in side.rings]
    outs, ins = ([p for p in side_ if p[0] not in inside] for side_ in (side.outs, side.ins))
    return _Side(nodes, wires, outs, ins, added=[x for x in side.added if x in nodes])


def _values(side: bw.Side, index: str | None, run: int, copy: int) -> dict[str, int]:
    values = {side.index: run}
    if index is not None:
        values[index] = copy
    return values


def _turns(phase: Any, d: int, values: Mapping[str, int]) -> list[tuple[Fraction, dict[str, Any]]]:
    """A phase vector's entries in turns at ``values``."""
    if phase.free_symbols & set(values):
        phase = phase.substitute(dict(values))
    return [split_turns(phase.get(k).to_sympy_turns()) for k in range(d)]


def _times(a: Terms, b: Terms) -> Terms:
    return [
        (x * y, {s: u.get(s, Fraction(0)) + v.get(s, Fraction(0)) for s in {*u, *v}})
        for x, u in a
        for y, v in b
    ]


def _scalars(side: bw.Side, p: int, ratio: Terms, a: int, b: int) -> tuple[list[Terms], Terms]:
    """The scalar at the counts below ``p``, and that of ``n + p`` over that of ``n``."""
    exprs = []
    for item in side.boxes.values():
        if item.box.copy_scalar is None:
            continue
        expr = item.box.copy_scalar.to_sympy()
        if any(str(s) == side.index for s in expr.free_symbols):
            raise NetUnsupported("the scalar of a copy reads the count")
        exprs.append((expr, item.box.index))

    def grown(copies: int) -> Terms:
        total: Terms = scalar_terms(sp.Integer(1))
        for c in range(copies):
            for expr, index in exprs:
                at = {s: sp.Integer(c) for s in expr.free_symbols if str(s) == str(index)}
                total = _times(total, scalar_terms(expr.xreplace(at)))
        return total

    out = [_times(bw._scalar(side.d.scalar, {side.index: r}), grown(a * r + b)) for r in range(p)]
    return out, _times(ratio, grown(a * p))


# -- the matrices ---------------------------------------------------------------------------


def _coefficients(node: _Node, at: int) -> list[Terms]:
    one = scalar_terms(sp.Integer(1))
    if node.phase is None:
        return [one] * node.dim
    return [_times(one, [(Cyclo.root(c), parts)]) for c, parts in node.phase[at]]


def _net(side: _Side, boxed: bool, at: int) -> bw.Net:
    """The nodes of one copy, or those outside, at the phases ``at``: slots ``("s", i)``, the cut
    ``("a", t)`` read by the copy or the outside before the copies, ``("z", t)`` after."""
    net, inside = bw.Net(), side.boxed
    label: dict[Port, Any] = {p: ("s", i) for i, p in enumerate((*side.outs, *side.ins))}
    for a, b in side.wires:
        label[a] = label[b] = net.label()
    for t, (l1, l2, e1, e2) in enumerate(side.links):
        label[l2], label[l1] = ("a", t), ("z", t)
        label[e2], label[e1] = ("a", t), ("z", t)
    for x, node in side.nodes.items():
        if (x in inside) != boxed:
            continue
        outs = [label[x, True, i] for i in range(len(node.outs))]
        ins = [label[x, False, i] for i in range(len(node.ins))]
        d = node.dim
        if node.kind == "Z":
            net.spider(d, _coefficients(node, at), (*outs, *ins))
        elif node.kind == "X":
            k = net.label()
            net.spider(d, _coefficients(node, at), (k,))
            for leg in outs:
                net.fourier(d, leg, k, True)
            for leg in ins:
                net.fourier(d, leg, k, False)
        elif node.kind == "F":
            net.fourier(d, outs[0], ins[0], True)
        elif node.kind == "W":
            net.w_node(d, outs, ins[0])
        elif node.kind in ("T", "Ti"):
            entries: dict[tuple[int, ...], Terms] = {(i, i): bw.ONE for i in range(d)}
            for i in range(1, d):
                entries[0, i] = bw.ONE if node.kind == "T" else bw.MINUS
            net.table((d, d), entries, (*outs, *ins))
        else:
            e = node.second
            pairs = [(a, b) for a in range(d) for b in range(e)]
            if node.kind == "B":
                net.table(
                    (d * e, d, e), {(a * e + b, a, b): bw.ONE for a, b in pairs}, (*outs, *ins)
                )
            else:
                net.table(
                    (d, e, d * e), {(a, b, a * e + b): bw.ONE for a, b in pairs}, (*outs, *ins)
                )
    return net


Matrix = dict[tuple[int, int], Laurent]


def _matrices(
    side: _Side, boxed: bool, at: int, ring: LaurentRing
) -> dict[tuple[int, ...], Matrix]:
    """The matrix of one copy, or of the outside, per value of its slots."""
    cut, slots = side.cut, side.slots(boxed)
    count = math.prod(cut)
    keep = [(("a", t), d) for t, d in enumerate(cut)] + [(("z", t), d) for t, d in enumerate(cut)]
    keep += [(("s", i), d) for i, d in enumerate(slots) if d != 1]
    where = [i for i, d in enumerate(slots) if d != 1]
    out: dict[tuple[int, ...], Matrix] = {
        s: {} for s in itertools.product(*(range(d) for d in slots))
    }
    for key, value in _net(side, boxed, at).over(keep, ring).items():
        m = len(cut)
        i = k = 0
        for t, d in enumerate(cut):
            i, k = i * d + key[t], k * d + key[m + t]
        s = [0] * len(slots)
        for x, v in zip(where, key[2 * m :], strict=True):
            s[x] = v
        out[tuple(s)][i, k] = value
    assert all(i < count and k < count for m in out.values() for i, k in m)
    return out


def _block(
    side: _Side, ring: LaurentRing, p: int, q: int, run: int, first: int, count: int
) -> dict[tuple[int, ...], Matrix]:
    """The matrix of ``count`` copies from ``first`` on, per value of the slots of one copy."""
    if count == 1:
        return _matrices(side, True, side.at(p, q, run, first), ring)
    zero = (0,) * len(side.slots(True))
    out: Matrix = {(i, i): ring.one for i in range(math.prod(side.cut))}
    for c in range(first, first + count):
        out = _product(out, _matrices(side, True, side.at(p, q, run, c), ring)[zero])
    return {zero: out}


def _product(a: Matrix, b: Matrix) -> Matrix:
    rows: dict[int, list[tuple[int, Laurent]]] = {}
    for (i, k), v in b.items():
        rows.setdefault(i, []).append((k, v))
    out: Matrix = {}
    for (i, j), v in a.items():
        for k, w in rows.get(j, ()):
            old = out.get((i, k))
            out[i, k] = v * w if old is None else old + v * w
    return {x: v for x, v in out.items() if v}


# -- the rows -------------------------------------------------------------------------------


class _Rows:
    """Vectors, each with a pivot, a sum of entries times numbers that is 1 on it and 0 on the
    others."""

    def __init__(self) -> None:
        self.rows: list[tuple[Entries, Entries]] = []

    def add(self, vector: Entries) -> Entries | None:
        """The part of ``vector`` outside the span, now a row; None when there is none."""
        for value, (_piv, row) in [(_apply(piv, vector), (piv, row)) for piv, row in self.rows]:
            if value:
                vector = _minus(vector, value, row)
        if not vector:
            return None
        piv = _pivot(vector)
        inverse = _apply(piv, vector).inverse()
        vector = {x: v * inverse for x, v in vector.items()}
        self.rows = [(x, _minus(row, _apply(piv, row), vector)) for x, row in self.rows]
        self.rows.append((piv, vector))
        return vector


def _apply(pivot: Entries, vector: Entries) -> Laurent:
    """The value of ``pivot`` on ``vector``."""
    total = next(iter(pivot.values())).ring.zero
    for x, c in pivot.items():
        if x in vector:
            total = total + c * vector[x]
    return total


def _size(v: Laurent) -> tuple[int, int]:
    """The number of coefficients of ``v`` and its largest integer."""
    cs = [abs(c) for vec in v.terms.values() for c in vec if c]
    return len(cs), max(v.den, *cs)


def _pivot(vector: Entries) -> Entries:
    """Numbers with which the entries of ``vector`` add up to a unit, by elimination on their
    monomials."""
    ring = next(iter(vector.values())).ring
    units = [(not v.is_number, *_size(v), x) for x, v in vector.items() if v.is_unit]
    if units:
        return {min(units)[-1]: ring.one}
    rows: list[tuple[Any, dict[Any, Laurent], Entries]] = []

    def reduce(cells: dict[Any, Laurent], combo: Entries) -> tuple[dict[Any, Laurent], Entries]:
        for lead, row, made in rows:
            c = cells.get(lead)
            if c is not None:
                cells, combo = _minus(cells, c, row), _minus(combo, c, made)
        return cells, combo

    for x, v in sorted(vector.items()):
        cells = {k: Laurent(ring, {(0,) * len(k): vec}, v.den) for k, vec in v.terms.items()}
        cells, combo = reduce(cells, {x: ring.one})
        if cells:
            lead = min(cells)
            inverse = cells[lead].inverse()
            rows.append(
                (
                    lead,
                    {k: c * inverse for k, c in cells.items()},
                    {y: c * inverse for y, c in combo.items()},
                )
            )
    for k in sorted({k for v in vector.values() for k in v.terms}):
        cells, combo = reduce({k: ring.one}, {})
        if not cells:
            return {y: -c for y, c in combo.items()}
    raise NetUnsupported("a row of the certificate has no sum of entries that divides the others")


def _minus(vector: dict[Any, Laurent], c: Laurent, row: dict[Any, Laurent]) -> dict[Any, Laurent]:
    if not c:
        return vector
    out = dict(vector)
    for x, v in row.items():
        new = out[x] - c * v if x in out else -(c * v)
        if new:
            out[x] = new
        else:
            out.pop(x, None)
    return out


def _joint(one: Matrix, two: Matrix) -> Entries:
    return {(s, i, k): v for s, m in enumerate((one, two)) for (i, k), v in m.items()}


def _split(v: Entries) -> tuple[Matrix, Matrix]:
    return (
        {(i, k): x for (s, i, k), x in v.items() if s == 0},
        {(i, k): x for (s, i, k), x in v.items() if s == 1},
    )


# -- scalars --------------------------------------------------------------------------------


@dataclass(frozen=True)
class _Factor:
    """``k sqrt(primes)`` for the common factor of two scalars, and their two numbers without it."""

    k: int
    primes: list[int]
    left: Laurent
    right: Laurent


def _square(a: int) -> tuple[int, list[int]]:
    """``(k, primes)`` with ``a = k^2 prod(primes)``."""
    k, primes, p = 1, [], 2
    while a > 1:
        if p * p > a:
            p = a
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        k *= p ** (e // 2)
        if e % 2:
            primes.append(p)
        p += 1
    return k, primes


def _root(ring: LaurentRing, p: int) -> Laurent:
    """``sqrt(p)`` as ``BW.rootP`` writes it."""
    if p == 2:
        return ring.root(Fraction(1, 8)) + ring.root(Fraction(7, 8))
    if p == 3:
        return ring.root(Fraction(1, 12)) + ring.root(Fraction(11, 12))
    two = ring.number(2)
    return ring.one + two * ring.root(Fraction(1, 5)) + two * ring.root(Fraction(4, 5))


def _factor(ring: LaurentRing, a: Laurent, b: Laurent, big_a: int, big_b: int) -> _Factor:
    """The mirror of ``facL`` and ``facR`` for the scalars ``a`` over ``sqrt(big_a)`` and ``b``
    over ``sqrt(big_b)``."""
    k, primes = _square(big_a * big_b)
    left = a * ring.number(a.den * b.den * big_b * k)
    for p in primes:
        left = left * _root(ring, p)
    return _Factor(k, primes, left, b * ring.number(b.den * a.den * big_a * big_b))


# -- Lean text ------------------------------------------------------------------------------


def _list(items: Sequence[Any] | Iterator[str]) -> str:
    return "[" + ", ".join(map(str, items)) + "]"


def _element(v: Laurent | None, times: int = 1) -> str:
    """``times v``, an integer element, as an ``El``."""
    if v is None:
        return "[]"
    parts = []
    for key, vec in sorted(v.terms.items()):
        ks = list(key)
        while ks and not ks[-1]:
            ks.pop()
        cs = [c * times // v.den for c in vec]
        while cs and not cs[-1]:
            cs.pop()
        parts.append(f"({_list(ks)}, {_list(cs)})")
    return _list(parts)


def _matrix(m: Matrix, size: int, times: int) -> str:
    return _list(
        [_list([_element(m.get((i, k)), times) for k in range(size)]) for i in range(size)]
    )


def _lean_port(p: Port) -> str:
    return f"⟨{p[0]}, {'true' if p[1] else 'false'}, {p[2]}⟩"


def _polynomials(m: int) -> tuple[list[int], list[int], list[int], list[int]]:
    """``phi``, ``q``, ``r`` and the primes of ``BW.phiOK`` for ``m``."""
    x = sp.Symbol("x")
    primes = [int(p) for p in sp.primefactors(m)]
    top = sp.Poly(x**m - 1, x)
    phi = sp.Poly(sp.cyclotomic_poly(m, x), x)
    q = top.exquo(phi)
    whole = sp.Poly(1, x)
    for p in primes:
        whole = whole * sp.Poly(x ** (m // p) - 1, x)
    r = whole.exquo(q)
    return (*([int(c) for c in reversed(y.all_coeffs())] for y in (phi, q, r)), primes)  # type: ignore[return-value]


class _Tables:
    """The dimension and phase tables of both sides."""

    def __init__(self, ring: LaurentRing) -> None:
        self.ring = ring
        self.dims: list[int] = []
        self.phases: list[str] = ["[]"]

    def dim(self, d: int) -> int:
        """The index of ``d``."""
        if d not in self.dims:
            self.dims.append(d)
        return self.dims.index(d)

    def phase(self, entries: Sequence[tuple[Fraction, Mapping[str, Fraction]]]) -> int:
        """The index of a phase vector."""
        cells = []
        for c, parts in entries:
            ks = [int(parts.get(a, Fraction(0)) * self.ring.scale) for a in self.ring.names]
            cells.append(f"({int(c % 1 * self.ring.m)}, {_list(ks if any(ks) else [])})")
        text = _list(cells if any(any(p.values()) or c % 1 for c, p in entries) else [])
        if text not in self.phases:
            self.phases.append(text)
        return self.phases.index(text)


def _diagram(side: _Side, tabs: _Tables) -> tuple[str, str]:
    """The template and its phase table as Lean terms."""
    nodes, phases = [], []
    for x, node in sorted(side.nodes.items()):
        ph = tabs.dim(node.second) if node.second else 0
        if node.phase is not None:
            at = [tabs.phase(entries) for entries in node.phase]
            if len(set(at)) == 1:
                ph = at[0]
            else:
                phases.append(f"({x}, {_list(at)})")
        outs, ins = (_list([tabs.dim(d) for d in legs]) for legs in (node.outs, node.ins))
        nodes.append(f"⟨{x}, .{node.kind}, {tabs.dim(node.dim)}, {ph}, {outs}, {ins}⟩")
    wires = [f"({_lean_port(a)}, {_lean_port(b)})" for a, b in side.wires]
    boxes = [f"⟨{b}, 0, none, {_list(scope)}, []⟩" for b, scope in enumerate(side.boxes)]
    links = [f"⟨{', '.join(map(_lean_port, link))}⟩" for link in side.links]
    text = (
        f"  base := {{\n    nodes := {_list(nodes)},\n    wires := {_list(wires)},\n"
        f"    outs := {_list(map(_lean_port, side.outs))},\n"
        f"    ins := {_list(map(_lean_port, side.ins))},\n    boxes := {_list(boxes)} }}\n"
        f"  links := {_list(links)}"
    )
    return text, _list(phases)


def _ring(sides: Sequence[_Side]) -> LaurentRing:
    """The ring of both sides' numbers with every square root that ``BW.okF`` may ask for."""
    order = 1
    numbers: list[Any] = []
    splits: list[Any] = []
    for side in sides:
        for node in side.nodes.values():
            if node.kind in ("X", "F"):
                order = math.lcm(order, node.dim)
            splits += [entry for vec in node.phase or () for entry in vec]
        for terms in (*side.scalars, side.ratio):
            numbers += [c for c, _p in terms]
            splits += [(Fraction(0), parts) for _c, parts in terms]
    for r in (False, True):
        for p in _square(sides[0].rad(r) * sides[1].rad(r))[1]:
            if p > 5:
                raise NetUnsupported(f"the two sides differ by the square root of {p}")
            order = math.lcm(order, {2: 8, 3: 12, 5: 5}[p])
    return common_ring(numbers, splits, order)


def _scalar_text(v: Laurent) -> str:
    return "{}" if v == v.ring.one else f"{{ x := {_element(v, v.den)}, d := {v.den} }}"


@dataclass(frozen=True)
class _Path:
    """The pairs of matrices ``first`` .. ``first + p len(tail) - 1`` copies give, per residue of
    the count, and the numbers ``tail`` that give the next one by those ``p`` copies apart."""

    first: int
    vectors: list[list[Entries]]
    tails: list[list[Laurent]]


def _monic(m: Matrix, size: int, ring: LaurentRing) -> list[Laurent]:
    """The characteristic polynomial of ``m``, lowest coefficient first."""
    out = [ring.one]
    power: Matrix = {(i, i): ring.one for i in range(size)}
    for k in range(1, size + 1):
        made = _product(m, power)
        trace = ring.zero
        for i in range(size):
            trace = trace + made.get((i, i), ring.zero)
        c = trace * ring.number(Fraction(-1, k))
        out.append(c)
        power = made
        for i in range(size):
            power[i, i] = power.get((i, i), ring.zero) + c
    return out[::-1]


def _path(
    steps: Mapping[tuple[int, int], Any],
    size: Sequence[int],
    ring: LaurentRing,
    begin: Sequence[tuple[Matrix, Matrix]],
    p: int,
    q: int,
    lo: int,
) -> _Path:
    """The certificate of a family with one value per copy: the pairs of matrices in turn, up to
    the first that a characteristic polynomial gives by the earlier ones."""
    out = _Path(lo, [], [])
    for run in range(q):
        turn = [steps[run, i][0] for i in range(p)]
        whole: list[Matrix] = [{(i, i): ring.one for i in range(k)} for k in size]
        now = list(begin[run])
        for m in range(lo):
            now = [_product(a, b) for a, b in zip(now, turn[m % p], strict=True)]
        for m in range(lo, lo + p):
            whole = [_product(a, b) for a, b in zip(whole, turn[m % p], strict=True)]
        one, two = (_monic(m, k, ring) for m, k in zip(whole, size, strict=True))
        both = [ring.zero] * (len(one) + len(two) - 1)
        for i, a in enumerate(one):
            for j, b in enumerate(two):
                both[i + j] = both[i + j] + a * b
        vectors = [_joint(now[0], now[1])]
        for m in range(lo, lo + p * (len(both) - 1)):
            now = [_product(a, b) for a, b in zip(now, turn[m % p], strict=True)]
            vectors.append(_joint(now[0], now[1]))
        for poly in sorted((one, two, both), key=len):
            total: Entries = {}
            for j, c in enumerate(poly):
                total = _minus(total, c, vectors[p * j])
            if not total:
                break
        out.vectors.append(vectors[: p * (len(poly) - 1)])
        out.tails.append([-c for c in poly[:-1]])
    return out


@dataclass(frozen=True)
class _Certificate:
    """The fields of ``BW.Cert``."""

    scale: int
    over: int
    ks: list[_Factor]
    kg: _Factor
    rows: list[list[_Rows]]
    path: _Path | None = None


def _closure(
    steps: Mapping[tuple[int, int], Any],
    begin: Sequence[tuple[Matrix, Matrix]],
    p: int,
    q: int,
    lo: int,
) -> list[list[_Rows]]:
    """The rows per residue of the count and of the copy that every value of every copy maps into
    each other, from the first pair of matrices on."""
    rows = [[_Rows() for _ in range(p)] for _ in range(q)]
    for run in range(q):
        todo: list[tuple[int, Entries]] = []

        def grow(i: int, m: tuple[Matrix, Matrix]) -> None:
            new = rows[run][i].add(_joint(*m))  # noqa: B023
            if new is not None:
                todo.append((i, new))  # noqa: B023

        if lo:
            for a, b in steps[run, 0]:
                grow(1 % p, (_product(begin[run][0], a), _product(begin[run][1], b)))
        else:
            grow(0, begin[run])
        while todo:
            i, vector = todo.pop()
            left, right = _split(vector)
            for a, b in steps[run, i]:
                grow((i + 1) % p, (_product(left, a), _product(right, b)))
    return rows


def _load(v: Laurent) -> int:
    """The number of integers that write ``v``."""
    return sum(1 for vec in v.terms.values() for c in vec if c)


def _work(
    steps: Mapping[tuple[int, int], Any],
    rows: Sequence[Sequence[_Rows]],
    path: _Path | None,
    size: Sequence[int],
) -> tuple[int, int]:
    """The products of integers that the check of ``rows``, or of ``path``, asks for: all, and the
    most in one step."""
    p, whole, most = len(rows[0]), 0, 0
    small = sum(k**3 for k in size) // 2
    loads = [[[sum(map(_load, row.values())) for _p, row in rs.rows] for rs in run] for run in rows]
    tails = max((_load(c) for tail in path.tails for c in tail), default=0) if path else 0
    for (run, i), values in steps.items():
        after = (i + 1) % p
        total = len(values) * (len(rows[run][i].rows) + 1) * small
        for pair in values:
            lines: list[dict[int, int]] = [{}, {}]
            for m, line in zip(pair, lines, strict=True):
                for (b, _k), v in m.items():
                    line[b] = line.get(b, 0) + _load(v)
            for _piv, row in rows[run][i].rows:
                total += sum(_load(v) * lines[s].get(b, 0) for (s, _i, b), v in row.items())
                if path is not None:
                    total += tails * max(loads[run][after])
                    continue
                left, right = _split(row)
                image = _joint(_product(left, pair[0]), _product(right, pair[1]))
                for (piv, _row), load in zip(rows[run][after].rows, loads[run][after], strict=True):
                    total += _load(_apply(piv, image)) * load
        whole, most = whole + total, max(most, total)
    return whole, most


def _certificate(
    sides: Sequence[_Side], ring: LaurentRing, p: int, q: int, lo: int, values: Sequence[Any]
) -> _Certificate:
    """The spans of the pairs of matrices, checked against both outsides; a step of a side of
    ``a n + b`` copies is ``a`` of them, after the first ``b``."""
    copy = [s.rad(True) for s in sides]
    out = [s.rad(False) for s in sides]
    kg = _factor(ring, values[0][1], values[1][1], *(c ** (s.a * p) for c, s in zip(copy, sides)))
    ks = [
        _factor(
            ring,
            values[0][0][r],
            values[1][0][r],
            *(o * c ** (s.a * r + s.b) for o, c, s in zip(out, copy, sides)),
        )
        for r in range(p)
    ]
    ends = (kg.left, kg.right)
    size = [math.prod(s.cut) for s in sides]
    letters = math.prod(sides[0].slots(True))
    steps: dict[tuple[int, int], list[tuple[Matrix, Matrix]]] = {}
    for run, i in itertools.product(range(q), range(p)):
        both = [_block(s, ring, p, q, run, s.a * i + s.b, s.a) for s in sides]
        if i == p - 1:
            both = [
                {s: {x: v * e for x, v in m.items()} for s, m in ms.items()}
                for ms, e in zip(both, ends, strict=True)
            ]
        steps[run, i] = [(both[0][s], both[1][s]) for s in both[0]]
    begin = []
    for run in range(q):
        one, two = (_block(s, ring, p, q, run, 0, s.b) for s in sides)
        zero = next(iter(one))
        begin.append((one[zero], two[zero]))
    options: list[tuple[tuple[int, int], list[list[_Rows]], _Path | None]] = []
    failed: NetUnsupported | None = None
    try:
        rows = _closure(steps, begin, p, q, lo)
        options.append((_work(steps, rows, None, size), rows, None))
    except NetUnsupported as exc:
        failed = exc
    if letters == 1:
        path = _path(steps, size, ring, begin, p, q, lo)
        rows = [[_Rows() for _ in range(p)] for _ in range(q)]
        for run, vectors in enumerate(path.vectors):
            for m, vector in enumerate(vectors):
                rows[run][(lo + m) % p].rows.append(({}, vector))
        options.append((_work(steps, rows, path, size), rows, path))
    if not options:
        assert failed is not None
        raise failed
    (work, most), rows, path_used = min(options, key=lambda t: t[0])
    for value, limit, where in ((work, MAX_WORK, ""), (most, MAX_STEP, " in one step")):
        if value > limit:
            raise NetUnsupported(
                f"its certificate asks for {value} products of integers{where} (limit {limit})"
            )
    for r in range(p):
        outer = [_matrices(s, False, s.at(p, q, r % q, 0), ring) for s in sides]
        for s in outer[0]:
            for _piv, row in rows[r % q][r].rows:
                total = ring.zero
                for (side, i, k), v in row.items():
                    c = outer[side][s].get((i, k))
                    if c is not None:
                        c = c * (ks[r].left if side == 0 else -ks[r].right)
                        total = total + c * v
                if total:
                    raise NetUnsupported("the certificate does not close")
    dens = [v.den for run in rows for rs in run for _p, row in rs.rows for v in row.values()]
    over = [v.den for run in rows for rs in run for piv, _r in rs.rows for v in piv.values()]
    return _Certificate(math.lcm(1, *dens), math.lcm(1, *over), ks, kg, rows, path_used)


def _empty(
    sides: Sequence[_Side], ring: LaurentRing, p: int, q: int, values: Sequence[Any]
) -> tuple[list[_Side], _Factor, tuple[Matrix, Matrix]]:
    """Both sides at the count 0, their scalars' factor and the pair of matrices of their copies,
    checked against both outsides."""
    bare = [s if s.b else _bare(s) for s in sides]
    zero = [next(iter(_block(s, ring, p, q, 0, 0, s.b).values())) for s in bare]
    rads = [s.rad(False) * s.rad(True) ** s.b for s in bare]
    both = _factor(ring, values[0][0][0], values[1][0][0], rads[0], rads[1])
    outer = [_matrices(s, False, s.at(p, q, 0, 0) if s.b else 0, ring) for s in bare]
    for at in outer[0]:
        total = ring.zero
        for made, m, c in zip(outer, zero, (both.left, -both.right), strict=True):
            for x, v in m.items():
                total = total + c * made[at].get(x, ring.zero) * v
        if total:
            raise NetUnsupported("the two sides without copies differ")
    return bare, both, (zero[0], zero[1])


_HEADER = """import ArchytasZX.BoundedWidth
import ArchytasZX.StdWireFam

/-!
# A family of bounded width

`{name}`: the two sides, `FL` and `FR`, are the same tensor up to the scalars `scal`, at every
count `n` and all real parameters. Each side is one template with its copies linked in a
chain: `FamDiagram.famExpand n` is the diagram with `n` copies. An open link end, and the closing
wire of a ring, stands behind a phaseless `Z(1 -> 1)`; `{name}` takes these nodes away again
(`thinAll`: the two wires at each made one; a node between two ends of the diagram or wired to
itself stays, which happens only at the count 0).{ring}

`cert` lists rows that span every pair of matrices that `m` copies can give, per residue of `n` and
of `m`; the theorems `shape_ok` to `stop_ok` check by exact arithmetic in `ℚ(ζ)`, one variable per
parameter, that the span holds the start, that every copy maps it into the next one, and that both
outsides agree on it. `BW.bounded_{lemma}` turns that into the equality at every count.
-/

namespace ArchytasZX.Export

open ArchytasZX ArchytasZX.Diagram ArchytasZX.BW

set_option maxRecDepth 100000
"""


def export_bounded(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean source proving ``left = right`` at every count; :class:`NetUnsupported` when the pair
    is outside the Lean model."""
    fam = bw.family(left, right)
    if isinstance(fam, bw.Outside):
        raise NetUnsupported(f"no family of bounded width: {fam}")
    p, q = fam.p, fam.p if fam.reads else 1
    try:
        sides = [
            _read(side, p, q, ratio) for side, ratio in zip(fam.sides, fam.ratios, strict=True)
        ]
        plain = all((s.a, s.b) == (1, 0) for s in sides)
        if not plain and any(x[0] in s.boxed for s in sides for x in (*s.outs, *s.ins)):
            raise NetUnsupported(f"a copy has an open leg and the copies are not {fam.index}")
        ring = _ring(sides)
        values = [
            ([bw.element(ring, t) for t in s.scalars], bw.element(ring, s.ratio)) for s in sides
        ]
        cert = _certificate(sides, ring, p, q, fam.least, values)
        none = _empty(sides, ring, p, q, values) if fam.least else None
    except LaurentError as exc:
        raise NetUnsupported(str(exc)) from exc
    tabs = _Tables(ring)
    names = _names(ring.names)
    lemma = "width" if plain else "counts"
    params = _list([a if ring.scale == 1 else f"{a} / {ring.scale}" for a in names])
    bind = f"({' '.join(names)} : ℝ) " if names else ""
    lines = [
        _HEADER.format(
            name=name,
            lemma=lemma,
            ring="\nAt `n = 0` a side whose ring has no copies is its outside, `FL0` or `FR0`."
            if fam.least
            else "",
        )
    ]
    texts = [_diagram(side, tabs) for side in sides]
    empty = [] if none is None else [_diagram(side, tabs) for side in none[0]]
    phi, quotient, rest, primes = _polynomials(ring.m)
    for tag, word, side, (base, phases) in zip("LR", ("left", "right"), sides, texts, strict=True):
        lines += [
            f"/-- The {word} side's phase indices, per residue of the count and of the copy. -/",
            f"def P{tag} : List (ℕ × List ℕ) := {phases}",
            "",
            f"/-- The {word} side. -/",
            f"def F{tag} : FamDiagram where\n{base}",
            f"  ph := P{tag}.map fun e => (e.1, perIx {side.a * q} {side.a * p} e.2)",
            "",
        ]
    size = [math.prod(s.cut) for s in sides]
    rows = []
    for r, run in enumerate(cert.rows):
        cells = []
        for i, rs in enumerate(run):
            texts_of = []
            for at, (piv, row) in enumerate(rs.rows):
                one, two = _split(row)
                if cert.path is not None:
                    after = _after(cert.path, r, i, at, p, cert.scale)
                    texts_of.append(
                        f"{{\n      l := {_matrix(one, size[0], cert.scale)},\n      "
                        f"r := {_matrix(two, size[1], cert.scale)}, nxt := {after} }}"
                    )
                    continue
                pivot = _list(
                    [
                        f"({_element(c, cert.over)}, {'true' if s == 0 else 'false'}, {i}, {k})"
                        for (s, i, k), c in sorted(piv.items())
                    ]
                )
                texts_of.append(
                    f"⟨{_matrix(one, size[0], cert.scale)},\n      "
                    f"{_matrix(two, size[1], cert.scale)}, {pivot}, []⟩"
                )
            cells.append("[" + ",\n    ".join(texts_of) + "]")
        rows.append("[" + ",\n   ".join(cells) + "]")
    scalars = [
        (
            _list([_scalar_text(v) for v in vs]),
            _scalar_text(g),
            all(v == ring.one for v in (*vs, g)),
        )
        for vs, g in values
    ]
    lines += [
        "/-- The dimensions, and the phase vectors as `(e, ks)`: `e / M` turns and `ks` times the",
        "parameters. -/",
        "def cal : Cal where",
        f"  dims := {_list(tabs.dims)}",
        f"  tab := {_list(tabs.phases)}",
        f"  M := {ring.m}",
        f"  phi := {_list(phi)}",
        "",
        "/-- The scalars per residue of the count and per period, and the rows. -/",
        f"def cert : Cert{'' if plain else '2'} where",
        f"  lo := {fam.least}",
        f"  q := {q}",
        f"  p := {p}",
        f"  D := {cert.scale * cert.over}",
        f"  sL := {scalars[0][0]}",
        f"  gL := {scalars[0][1]}",
        f"  sR := {scalars[1][0]}",
        f"  gR := {scalars[1][1]}",
        f"  ks := {_list([f'({f.k}, {_list(f.primes)})' for f in cert.ks])}",
        f"  kg := ({cert.kg.k}, {_list(cert.kg.primes)})",
        "  rows := [" + ",\n  ".join(rows) + "]",
        *([f"  fst := [{_element(ring.one)}]"] if cert.path else []),
        *(
            []
            if plain
            else [
                f"  {x}{t} := {getattr(s, x)}"
                for t, s in zip("LR", sides, strict=True)
                for x in "ab"
            ]
        ),
        "",
        "theorem shape_ok : cert.shape cal FL FR = true := by decide +kernel",
        "",
        "theorem base_ok : cert.base cal FL FR = true := by decide +kernel",
        "",
        *_each("step", q * p),
        *_each("stop", p),
        *(_none(none, [t for t, _p in empty], ring) if none else []),
    ]
    least = [bound("hn", "n", fam.index, "≤", fam.least)] if fam.least else []
    known = typed({fam.index: "n"}, dict(zip(map(str, ring.names), names, strict=True)))
    more = own_symbols((left, right), known)
    given = hypotheses(needed_conditions(left, right), {**known, **more})
    own = binders(more)
    floor = "".join(f"{h.printed()} " for h in (*least, *([] if none else given)))
    goal = [
        "1" if unit else f"(scal cal {params} cert.s{tag} cert.g{tag} n)"
        for tag, (_s, _g, unit) in zip("LR", scalars, strict=True)
    ]
    polynomials = (
        f"(f := {_list(quotient)}) (g := {_list(rest)})\n"
        f"    (ps := {_list(primes)}) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
    )
    proof = (
        f"bounded_{lemma} cert {params} {polynomials}"
        f"    (per_of rfl) (per_of rfl) shape_ok base_ok step_ok stop_ok n "
        + ("hn" if fam.least else "(Nat.zero_le n)")
    )
    counts = [
        f"  have h{t} : cert.a{t} * n + cert.b{t} = {s.copies} := by\n"
        f"    change {s.a} * n + {s.b} = _\n    omega"
        for t, s in zip("LR", sides, strict=True)
    ]
    ones = [
        f"scal_one cal {params} (t := cert.s{tag}) (g := cert.g{tag}) (by decide +kernel) rfl n"
        for tag, (_s, _g, unit) in zip("LR", scalars, strict=True)
        if unit
    ]
    lines += [
        *(_zero_phase(names, params) if any(s.added for s in sides) else []),
        f"/-- The two sides equal at every count{' from 1 on' if fam.least else ''}. -/",
        f"theorem {name}{'_pos' if none else ''} {bind}(n : ℕ){'' if none else own} {floor}:",
        f"    DEqual (cal.env {params}) {goal[0]} {_written(sides[0], 'FL')}",
        f"      {goal[1]} {_written(sides[1], 'FR')} := by",
        *_cut(sides, names),
        f"  have h := {proof}",
        *([] if plain else [*counts, "  rw [hL, hR] at h"]),
        *([f"  rw [{', '.join(ones)}] at h"] if ones else []),
        "  exact h",
        "",
        *(
            _at_every_count(
                name, bind, names, params, goal, sides, none[0], polynomials, given, own
            )
            if none
            else []
        ),
        "end ArchytasZX.Export",
        "",
    ]
    held = given if none else [*least, *given]
    return LeanText("\n".join(lines), held) if given else "\n".join(lines)


def _written(side: _Side, name: str, number: str | None = None) -> str:
    """The expansion of the Lean side ``name`` without the nodes added to it."""
    whole = f"({name}.famExpand {number or side.number})"
    return f"({whole}.thinAll {_list(side.added)})" if side.added else whole


def _zero_phase(names: Sequence[str], params: str) -> list[str]:
    """The Lean theorem that the phase 0 is zero."""
    bind = f"({' '.join(names)} : ℝ) " if names else ""
    return [
        f"theorem flat_zero {bind}(j : ℕ) : (cal.env {params}).phase 0 j = 0 := by",
        "  simp [Cal.env, Cal.at_, cal]",
        "",
    ]


def _cut(sides: Sequence[_Side], names: Sequence[str]) -> list[str]:
    """The Lean steps from the sides without their added nodes to those with them."""
    zero = " ".join(["flat_zero", *names])
    checks = " ".join(["(by decide +kernel)"] * 3)
    return [
        f"  refine FamDiagram.thin_{way} {checks} ({zero}) ?_"
        for way, side in zip(("left", "right"), sides, strict=True)
        if side.added
    ]


def _none(
    none: tuple[list[_Side], _Factor, tuple[Matrix, Matrix]], texts: list[str], ring: LaurentRing
) -> list[str]:
    """Both sides at the count 0 and their certificate ``cert0``."""
    sides, both, rows = none
    out = []
    for tag, word, side, text in zip("LR", ("left", "right"), sides, texts, strict=True):
        if side.b:
            out += [f"def F{tag}0 : FamDiagram := F{tag}", ""]
        else:
            out += [f"/-- The {word} side without copies. -/"]
            out += [f"def F{tag}0 : FamDiagram where\n{text}", ""]
    one = _element(ring.one)
    l, r = (_matrix(m, math.prod(s.cut), 1) for m, s in zip(rows, sides, strict=True))
    return [
        *out,
        "/-- The scalars and the pair of matrices at the count 0. -/",
        "def cert0 : Cert2 where",
        "  lo := 0",
        "  q := 1",
        "  p := 1",
        "  D := 1",
        "  sL := [cert.sL.getD 0 {}]",
        "  gL := {}",
        "  sR := [cert.sR.getD 0 {}]",
        "  gR := {}",
        f"  ks := [({both.k}, {_list(both.primes)})]",
        "  kg := (1, [])",
        f"  rows := [[[{{ l := {l}, r := {r}, nxt := [{one}] }}]]]",
        f"  fst := [{one}]",
        "  aL := 0",
        f"  bL := {sides[0].b}",
        "  aR := 0",
        f"  bR := {sides[1].b}",
        "",
    ]


def _at_every_count(
    name: str,
    bind: str,
    names: Sequence[str],
    params: str,
    goal: Sequence[str],
    sides: Sequence[_Side],
    bare: Sequence[_Side],
    polynomials: str,
    given: Sequence[Hypothesis],
    own: str,
) -> list[str]:
    """The theorem at every count from those at 0 and above."""
    first = f"{own[1:]} " if own else ""
    zero = [g.replace(" n)", " 0)") for g in goal]
    scalars = [
        f"scal_one cal {params} (t := cert0.s{t}) (g := cert0.g{t}) (by decide +kernel) rfl 0"
        if g == "1"
        else f"← scal_zero cal {params} cert.s{t} cert.g{t}"
        for t, g in zip("LR", goal, strict=True)
    ]
    wide = [
        f"  have h{t} : scal cal {params} cert0.s{t} cert0.g{t} 0 =\n"
        f"      scal cal {params} [cert.s{t}.getD 0 {{}}] {{}} 0 := rfl"
        for t, g in zip("LR", goal, strict=True)
        if g != "1"
    ]
    turned = [
        text if g == "1" else f"h{t}, {text}"
        for t, g, text in zip("LR", goal, scalars, strict=True)
    ]
    checks = (
        "    (per_zero _ _ _) (per_zero _ _ _) (by decide +kernel) (by decide +kernel)\n"
        "    (by decide +kernel) (by decide +kernel) 0 (Nat.zero_le 0)"
    )
    return [
        "/-- The two sides equal at the count 0. -/",
        f"theorem {name}_zero {bind}:",
        f"    DEqual (cal.env {params}) {zero[0]} {_written(bare[0], 'FL0', str(sides[0].b))}",
        f"      {zero[1]} {_written(bare[1], 'FR0', str(sides[1].b))} := by",
        *_cut(bare, names),
        f"  have h := bounded_counts (C := cal) (FL := FL0) (FR := FR0) cert0 {params}",
        f"    {polynomials}{checks}",
        *wide,
        f"  rw [{', '.join(turned)}] at h",
        "  exact h",
        "",
        "/-- The left side at the count `n`. -/",
        "def sideL : ℕ → Diagram",
        f"  | 0 => {_written(bare[0], 'FL0', str(sides[0].b))}",
        f"  | n + 1 => {_written(sides[0], 'FL', _next(sides[0]))}",
        "",
        "/-- The right side at the count `n`. -/",
        "def sideR : ℕ → Diagram",
        f"  | 0 => {_written(bare[1], 'FR0', str(sides[1].b))}",
        f"  | n + 1 => {_written(sides[1], 'FR', _next(sides[1]))}",
        "",
        "/-- The two sides equal at every count. -/",
        f"theorem {name} {bind}{first}(n : ℕ){''.join(f' {h.printed()}' for h in given)} :",
        f"    DEqual (cal.env {params}) {goal[0]} (sideL n)",
        f"      {goal[1]} (sideR n) := by",
        "  cases n with",
        f"  | zero => exact {' '.join([f'{name}_zero', *names])}",
        f"  | succ n => exact {' '.join([f'{name}_pos', *names])} (n + 1) (Nat.succ_pos n)",
        "",
    ]


def _next(side: _Side) -> str:
    """The number of copies at the count ``n + 1`` in Lean."""
    many = "n + 1" if side.a == 1 else f"{side.a} * (n + 1)"
    return f"({many} + {side.b})" if side.b else f"({many})"


def _after(path: _Path, run: int, i: int, at: int, p: int, scale: int) -> str:
    """The image of row ``at`` of the residue ``i`` by the next rows, as ``Row.nxt``."""
    ring = path.tails[run][0].ring
    m = next(m for m in range(p) if (path.first + m) % p == i) + at * p
    if m + 1 < len(path.vectors[run]):
        place = [k for k in range(m + 2) if k % p == (m + 1) % p].index(m + 1)
        return _list(["[]"] * place + [_element(ring.one)])
    return _list([_element(c) for c in path.tails[run]])


def _each(check: str, count: int) -> list[str]:
    """The theorems ``check j = true`` for ``j < count``, one by one and together."""
    out = []
    for j in range(count):
        out += [f"theorem {check}_{j} : cert.{check} cal FL FR {j} = true := by decide +kernel", ""]
    return [
        *out,
        f"theorem {check}_ok : ∀ j < {count}, cert.{check} cal FL FR j = true",
        *(f"  | {j}, _ => {check}_{j}" for j in range(count)),
        f"  | _ + {count}, h => absurd h (by omega)",
        "",
    ]


def _names(symbols: Sequence[str]) -> list[str]:
    """A Lean variable per symbol: a lower-case letter other than d, n and e as it is, a word
    with ``_`` after it."""
    out: list[str] = []
    for k, s in enumerate(symbols):
        if _NAME.match(s) is None:
            out.append(f"a_{k}")
        else:
            out.append(s if len(s) == 1 and s.islower() and s not in "dne" else f"{s}_")
    return out


__all__ = ["MAX_STEP", "MAX_WORK", "export_bounded"]
