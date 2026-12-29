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

"""Two families of nodes with the same copies under other names: a box divided by a condition,
boxes joined to one, a box over several nodes in turn.

A :class:`Piece` sends the copies ``u`` of a node of one side that meet a condition to the copies
``terms(u)`` of a node of the other. :func:`check_match` checks lists of pieces for both
directions.
"""

from __future__ import annotations

import itertools
from collections.abc import Hashable, Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import TypeAlias

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.bangbox import BangBoxDomainError
from archytaszx.diagram.family_moves import (
    MoveError,
    _all_equal,
    _family,
    _own,
    aligned,
    blocks_of,
)
from archytaszx.diagram.general import Family, node_read
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
    Atom,
    Cond,
    Lin,
    RangeError,
    Term,
    Word,
    both,
    conjuncts,
    either,
    equal,
    hidden,
    names_of,
    negated,
    num,
    quotient,
    satisfiable,
    subst_cond,
    subst_term,
    var,
)

MIRRORED = 4
"""The largest number of kinds of indices of which :func:`mirrors` turns some around."""


@dataclass(frozen=True)
class Piece:
    """The copies of node ``source`` where ``cond`` holds are the copies ``terms`` of node
    ``target``; both over the index names of ``source`` and the counts."""

    source: int
    target: int
    cond: Cond
    terms: tuple[Term, ...] = ()


@dataclass(frozen=True)
class LegPiece:
    """:class:`Piece` for the copies of a port of a Z or X spider, over the indices of the port."""

    source: PortRef
    target: PortRef
    cond: Cond
    terms: tuple[Term, ...] = ()


Legs: TypeAlias = tuple[Sequence[LegPiece], Sequence[LegPiece]]


def check_match(
    left: Diagram,
    right: Diagram,
    there: Sequence[Piece],
    back: Sequence[Piece],
    legs: Legs = ((), ()),
) -> None:
    """MoveError unless ``there`` is a one-to-one map of the node copies of ``left`` onto those
    of ``right``, ``back`` its inverse, that keeps node data, links and boundary slots. ``legs``
    maps the port copies of the spiders it names, both ways; other ports keep their place."""
    right = aligned(left, right)
    f, g = _family(left), _family(right)
    for d in (left, right):
        if d.parameters or d.divisors:
            raise MoveError("a parameter with a value, or a divisor")
        if any(b.copy_scalar is not None for b in _family(d).boxes):
            raise MoveError("a scalar per copy")
    if repr(left.scalar) != repr(right.scalar):
        raise MoveError("the scalars differ")
    assumed = f.assumed
    _check_images(assumed, f, g, there)
    _check_images(assumed, g, f, back)
    _check_round(assumed, f, g, there, back)
    _check_round(assumed, g, f, back, there)
    named = _named_spiders(f, legs[0]), _named_spiders(g, legs[1])
    for i, k in {(p.source, p.target) for p in there}:
        if (i in named[0]) != (k in named[1]):
            raise MoveError(f"{f.nodes[i][0]}: legs named on one side alone")
        whole = i not in named[0]
        if not _alike(f, g, there, i, k, whole) and not _alike(g, f, back, k, i, whole):
            raise MoveError(f"{f.nodes[i][0]}: another type, dimension or phase at an image")
    _check_legs(assumed, f, g, there, legs[0], named[0])
    _check_legs(assumed, g, f, back, legs[1], named[1])
    _check_leg_round(assumed, f, g, *legs)
    _check_leg_round(assumed, g, f, *reversed(legs))
    _check_wires(assumed, f, g, there, legs[0], named[0])


def _named_spiders(f: Family, legs: Sequence[LegPiece]) -> frozenset[int]:
    """The nodes whose ports ``legs`` maps; MoveError on another node that has a range of legs."""
    named = frozenset(int(p.source.node_id) for p in legs)
    if not {p.source for p in legs} <= f.ports.keys():
        raise MoveError("no port at this position")
    if any(int(port.node_id) not in named for port, _ in f.legs):
        raise MoveError("a range of legs without an image")
    if any(f.nodes[i][1].generator_type not in (Z_SPIDER, X_SPIDER, W_NODE) for i in named):
        raise MoveError("the legs of a node that is no spider")
    return named


def _check_legs(
    assumed: Cond,
    f: Family,
    g: Family,
    pieces: Sequence[Piece],
    legs: Sequence[LegPiece],
    named: frozenset[int],
) -> None:
    """Every copy of every port of the ``named`` nodes in a piece, every image a copy of a port
    on the same side of the image of its node."""
    known = {*f.counts, *f.dims}
    for port, rng in f.ports.items():
        i = int(port.node_id)
        if i not in named:
            continue
        name = f.port_names[port]
        mine = [p for p in legs if p.source == port]
        if satisfiable(assumed, _own(rng), *(negated(p.cond) for p in mine)):
            raise MoveError(f"{name}: a copy without an image")
        home = rng.vars[: len(f.range_of(f.homes[i]).vars)]
        for p in mine:
            if p.target not in g.ports or p.target.direction is not port.direction:
                raise MoveError(f"{name}: no port of the same direction at its image")
            if not names_of(p.cond).union(*map(names_of, p.terms)) <= known.union(rng.names):
                raise MoveError(f"{name}: a name that is no index of it")
            here = both(assumed, _own(rng), p.cond)
            if satisfiable(here, negated(g.ports[p.target].at(p.terms))):
                raise MoveError(f"{name}: an image outside the range")
            k = int(p.target.node_id)
            top = p.terms[: len(g.range_of(g.homes[k]).vars)]
            values = f.range_of(f.homes[i]).bind(home)
            for q in pieces:
                if q.source != i:
                    continue
                same = _all_equal([subst_term(t, values) for t in q.terms], top)
                met = subst_cond(q.cond, values)
                if satisfiable(here, met, *(() if q.target != k else (negated(same),))):
                    raise MoveError(f"{name}: a leg at another node than the image of its own")


def _check_leg_round(
    assumed: Cond, f: Family, g: Family, there: Sequence[LegPiece], back: Sequence[LegPiece]
) -> None:
    """:func:`_check_round` for ports."""
    for p in there:
        rng = f.ports[p.source]
        values = g.ports[p.target].bind(p.terms)
        for q in back:
            if q.source != p.target:
                continue
            met = both(assumed, _own(rng), p.cond, subst_cond(q.cond, values))
            again = [subst_term(t, values) for t in q.terms]
            wrong = () if q.target != p.source else (negated(_all_equal(again, rng.vars)),)
            if satisfiable(met, *wrong):
                raise MoveError("the way back leads to another leg")


def _check_images(assumed: Cond, f: Family, g: Family, pieces: Sequence[Piece]) -> None:
    """Every copy of every node in a piece, every image a copy."""
    known = {*f.counts, *f.dims}
    for i, ((name, _), home) in enumerate(zip(f.nodes, f.homes, strict=True)):
        rng = f.range_of(home)
        mine = [p for p in pieces if p.source == i]
        for p in mine:
            if not 0 <= p.target < len(g.nodes):
                raise MoveError("no node at this position")
            used = names_of(p.cond).union(*map(names_of, p.terms))
            if not used <= known.union(rng.names):
                raise MoveError(f"{name}: a name that is no index of it")
            inside = g.range_of(g.homes[p.target]).at(p.terms)
            if satisfiable(assumed, _own(rng), p.cond, negated(inside)):
                raise MoveError(f"{name}: an image outside the range")
        if satisfiable(assumed, _own(rng), *(negated(p.cond) for p in mine)):
            raise MoveError(f"{name}: a copy without an image")
    if any(not 0 <= p.source < len(f.nodes) for p in pieces):
        raise MoveError("no node at this position")


def _check_round(
    assumed: Cond, f: Family, g: Family, there: Sequence[Piece], back: Sequence[Piece]
) -> None:
    """The image of the image of a copy is that copy, for every choice of pieces."""
    for p in there:
        rng = f.range_of(f.homes[p.source])
        values = g.range_of(g.homes[p.target]).bind(p.terms)
        for q in back:
            if q.source != p.target:
                continue
            met = both(assumed, _own(rng), p.cond, subst_cond(q.cond, values))
            again = [subst_term(t, values) for t in q.terms]
            if q.target != p.source:
                if satisfiable(met):
                    raise MoveError("the way back leads to another node")
            elif satisfiable(met, negated(_all_equal(again, rng.vars))):
                raise MoveError("the way back leads to another copy")


def _symbols(node: Node) -> set[str]:
    out = set() if node.phase is None else node.phase.free_symbols | node.phase.dim.free_symbols
    return set(out).union(*(p.dim.free_symbols for p in (*node.inputs, *node.outputs)))


def _alike(
    f: Family, g: Family, pieces: Sequence[Piece], i: int, k: int, whole: bool = True
) -> bool:
    """The copies of node ``i`` and their images of node ``k`` have the same data, the ports in
    their places too when ``whole``."""
    mine = [p for p in pieces if (p.source, p.target) == (i, k)]
    try:
        for p in mine:
            _check_node(f, g, p, whole)
    except (MoveError, RangeError, BangBoxDomainError):
        return False
    return bool(mine)


def _check_node(f: Family, g: Family, piece: Piece, whole: bool) -> None:
    """The same type, dimensions and phase at a copy and its image."""
    name, node = f.nodes[piece.source]
    other = g.nodes[piece.target][1]
    mine, its = f.range_of(f.homes[piece.source]), g.range_of(g.homes[piece.target])
    readings = {n for x in (f, g) for n, _ in x.readings}
    if readings & (_symbols(node) | _symbols(other)):
        raise MoveError(f"{name}: a phase that reads digits or a quotient")
    if (_symbols(other) - set(its.names)) & set(mine.names):
        raise MoveError(f"{name}: a symbol of the other side has the name of an index")
    apart: dict[str, Term] = {n: var(hidden("count", k)) for k, n in enumerate(f.counts)}
    values = {n: subst_term(t, apart) for n, t in its.bind(piece.terms).items()}
    node, image = node_read(node, apart), node_read(other, {**apart, **values})
    held = []
    for n in (node, image):
        dims: object = [[repr(p.dim) for p in side] for side in (n.inputs, n.outputs)]
        if not whole:
            dims = {repr(p.dim) for p in (*n.inputs, *n.outputs)}
        held.append((n.generator_type, dims))
    if held[0] != held[1] or not _same_phase(node.phase, image.phase):
        raise MoveError(f"{name}: another type, dimension or phase at its image")


def _same_phase(p: PhaseVector | None, q: PhaseVector | None) -> bool:
    """Equal data, or equal at every index once the difference is expanded."""
    if p is None or q is None:
        other = p if q is None else q
        return other is None or other.is_zero
    if p.digest() == q.digest():
        return True
    if p.dim != q.dim or p.is_weighted or q.is_weighted:
        return False

    def same(x: Phase, y: Phase) -> bool:
        return bool(sp.expand(x.to_sympy_turns() - y.to_sympy_turns()) == 0)

    rules = [x.stored_rule or Phase.zero() for x in (p, q)]
    each = p.entries().keys() | q.entries().keys()
    return same(*rules) and all(same(p.get(i), q.get(i)) for i in each)


def _check_wires(
    assumed: Cond,
    f: Family,
    g: Family,
    there: Sequence[Piece],
    legs: Sequence[LegPiece],
    named: frozenset[int],
) -> None:
    """Every link goes to a link and every boundary slot to the slot in its place."""

    def images(
        end: tuple[PortRef, tuple[Term, ...]],
    ) -> Iterator[tuple[Cond, PortRef, tuple[Term, ...]]]:
        port, terms = end
        i = int(port.node_id)
        if i in named:
            own = f.ports[port].bind(terms)
            for q in legs:
                if q.source == port:
                    found = tuple(subst_term(t, own) for t in q.terms)
                    yield subst_cond(q.cond, own), q.target, found
            return
        values = f.range_of(f.homes[i]).bind(terms)
        for p in there:
            if p.source == i:
                at = tuple(subst_term(t, values) for t in p.terms)
                yield subst_cond(p.cond, values), replace(port, node_id=NodeId(p.target)), at

    links = [w for w in g.wires if w.kind == "link"]
    for w in f.wires:
        if w.kind != "link":
            continue
        for (c0, p0, t0), (c1, p1, t1) in itertools.product(*map(images, w.ends)):
            here = both(assumed, _own(w.range), c0, c1)
            if not satisfiable(here):
                continue
            found = []
            for x, e in itertools.product(links, (0, 1)):
                if (x.ends[e][0], x.ends[1 - e][0]) == (p0, p1):
                    cond, at = member(x, e, t0)
                    far = [subst_term(t, at) for t in x.ends[1 - e][1]]
                    found.append(both(cond, _all_equal(far, t1)))
            if satisfiable(here, *map(negated, found)):
                raise MoveError(f"the image of {w.text!r} is no link")
    items = [[(w, e) for w in x.wires if w.kind != "link" for e in w.ends] for x in (f, g)]
    for (w, end), (v, other) in zip(*items, strict=True):
        if (w.kind, w.range) != (v.kind, v.range):
            raise MoveError(f"{w.text!r} and {v.text!r} are different items")
        for cond, port, terms in images(end):
            here = both(assumed, _own(w.range), cond)
            same = _all_equal(terms, other[1]) if port == other[0] else Cond("or")
            if satisfiable(here, negated(same)):
                raise MoveError(f"the image of {w.text!r} is another slot")


# -- finding the pieces --------------------------------------------------------------------------

_Row: TypeAlias = dict[Hashable, Fraction]
_Rows: TypeAlias = dict[Atom | int, _Row]


class _Solver:
    """Linear equations over fractions, one at a time; key 1 is the constant."""

    def __init__(self) -> None:
        self.rows: dict[Hashable, _Row] = {}

    def reduced(self, row: _Row) -> _Row:
        out = dict(row)
        for key in list(out):
            if key in self.rows and (c := out.pop(key, Fraction(0))):
                for k, x in self.rows[key].items():
                    out[k] = out.get(k, Fraction(0)) + c * x
        return {k: c for k, c in out.items() if c}

    def add(self, rows: Sequence[_Row]) -> bool:
        """The equations ``row = 0`` added, or none of them when one contradicts the others."""
        saved = dict(self.rows)
        for row in rows:
            now = self.reduced(row)
            pivot = next((k for k in now if k != 1), None)
            if pivot is None:
                if now:
                    self.rows = saved
                    return False
                continue
            lead = now.pop(pivot)
            image = {k: -c / lead for k, c in now.items()}
            fresh = {pivot: image}
            for k, old in self.rows.items():
                c = old.get(pivot, Fraction(0))
                rest = {q: x for q, x in old.items() if q != pivot}
                for q, x in image.items():
                    rest[q] = rest.get(q, Fraction(0)) + c * x
                fresh[k] = {q: x for q, x in rest.items() if x}
            self.rows = fresh
        return True

    def value(self, key: Hashable) -> Fraction:
        """The value of an unknown, free ones 0."""
        return self.rows.get(key, {}).get(1, Fraction(0))


def _positions(left: Diagram, right: Diagram) -> dict[tuple[int, int], Lin] | None:
    """Per side and node a linear position, 1 more from the start to the end of a link and the
    same at the two ends of a boundary slot; None when an index is a word."""
    sides = (_family(left), _family(right))
    if any(isinstance(v, Word) for f in sides for b in f.boxes for v in b.range.vars):
        return None
    if any(isinstance(v, Word) for f in sides for w in f.wires for v in w.range.vars):
        return None
    solver = _Solver()
    counts = {*sides[0].counts, *sides[0].dims}
    fixed: dict[Atom | int, None] = {1: None}
    for w in (w for f in sides for w in f.wires):
        for t in (t for _, terms in w.ends for t in terms):
            assert isinstance(t, Lin)
            fixed |= {a: None for a, _ in t.coeffs if names_of(Lin(0, ((a, 1),))) <= counts}

    def at(side: int, end: tuple[PortRef, tuple[Term, ...]]) -> _Rows:
        i = int(end[0].node_id)
        out: _Rows = {}
        for k, t in enumerate(end[1]):
            assert isinstance(t, Lin)
            for atom, c in ((1, t.const), *t.coeffs):
                out.setdefault(atom, {})[(side, i, "slope", k)] = Fraction(c)
        for atom in fixed:
            out.setdefault(atom, {})[(side, i, "start", atom)] = Fraction(1)
        return out

    todo: list[tuple[tuple[int, ...], list[_Row]]] = []

    def equate(x: _Rows, y: _Rows, more: int) -> list[_Row]:
        rows = []
        for atom in {*x, *y}:
            row = dict(x.get(atom, {}))
            for k, c in y.get(atom, {}).items():
                row[k] = row.get(k, Fraction(0)) - c
            if atom == 1:
                row[1] = Fraction(more)
            rows.append(row)
        return rows

    for side, f in enumerate(sides):
        for w in f.wires:
            if w.kind != "link":
                continue
            first, last = w.ends
            if first[0].direction is Direction.INPUT:
                first, last = last, first
            more = int(first[0].direction is not last[0].direction)
            rank = (not w.range.vars, sum(c.kind == "eq" for c in conjuncts(w.range.guard)))
            rows = equate(at(side, first), at(side, last), more)
            todo.append((tuple(map(int, rank)), rows))
    items = [[(w, e) for w in f.wires if w.kind != "link" for e in w.ends] for f in sides]
    for (w, x), (v, y) in zip(*items, strict=True):
        if w.range.names == v.range.names:
            rows = equate(at(0, x), at(1, y), 0)
            todo.append(((-1, 0), rows))
    for _, rows in sorted(todo, key=lambda q: q[0]):
        solver.add(rows)
    out = {}
    for side, f in enumerate(sides):
        for i, home in enumerate(f.homes):
            names = f.range_of(home).names
            parts: list[tuple[Atom | int, Fraction]] = []
            parts += [(n, solver.value((side, i, "slope", k))) for k, n in enumerate(names)]
            parts += [(a, solver.value((side, i, "start", a))) for a in fixed]
            if any(c.denominator != 1 for _, c in parts):
                return None
            total = num(0)
            for atom, c in parts:
                total += int(c) if isinstance(atom, int) else Lin(0, ((atom, int(c)),) if c else ())
            out[side, i] = total
    return out


def find_match(left: Diagram, right: Diagram) -> tuple[list[Piece], list[Piece]] | None:
    """Pieces for :func:`check_match` that send each copy to the one in the same position, or
    None."""
    right = aligned(left, right)
    at = _positions(left, right)
    if at is None:
        return None
    f, g = _family(left), _family(right)
    out: tuple[list[Piece], list[Piece]] = ([], [])
    for side, (x, y) in enumerate(((f, g), (g, f))):
        for i, k in itertools.product(range(len(x.nodes)), range(len(y.nodes))):
            piece = _piece(x, y, i, k, at[side, i], at[1 - side, k])
            if piece is not None:
                out[side].append(piece)
    there, back = out
    pairs = {(p.source, p.target) for p in there}
    good = {(i, k) for i, k in pairs if _alike(f, g, there, i, k) or _alike(g, f, back, k, i)}
    return (
        [p for p in there if (p.source, p.target) in good],
        [p for p in back if (p.target, p.source) in good],
    )


def _piece(f: Family, g: Family, i: int, k: int, here: Lin, there: Lin) -> Piece | None:
    """The copies of node ``i`` at the position of a copy of node ``k``."""
    mine, its = f.range_of(f.homes[i]), g.range_of(g.homes[k])
    if f.nodes[i][1].generator_type is not g.nodes[k][1].generator_type or len(its.vars) > 1:
        return None
    terms: tuple[Term, ...] = ()
    if its.vars:
        (name,) = its.names
        slope = dict(there.coeffs).get(name, 0)
        if not slope:
            return None
        gap = (here - (there - var(name) * slope)) * (1 if slope > 0 else -1)
        by = abs(slope)
        if all(c % by == 0 for _, c in gap.coeffs):
            terms = (Lin(gap.const // by, tuple((a, c // by) for a, c in gap.coeffs)),)
            met = equal(num(gap.const % by), num(0))
        else:
            terms = (quotient(gap, by, False),)
            met = equal(quotient(gap, by, True), num(0))
    else:
        met = equal(here, there)
    cond = both(met, its.at(terms))
    if not satisfiable(f.assumed, _own(mine), cond):
        return None
    return Piece(i, k, cond, terms)


def find_spiders(left: Diagram, right: Diagram) -> tuple[list[Piece], list[Piece], Legs] | None:
    """Pieces for :func:`check_match` between nodes that all have boundary slots: a leg goes to
    the leg at its slot, or to the one at the image of its link. None when a node has none."""
    right = aligned(left, right)
    pairs = list(zip(blocks_of(left), blocks_of(right), strict=True))
    f, g = _family(left), _family(right)
    there = _from_slots(f, g, pairs)
    back = _from_slots(g, f, [(y, x) for x, y in pairs])
    if there is None or back is None:
        return None
    return there[0], back[0], (there[1], back[1])


def _from_slots(
    f: Family, g: Family, items: Sequence[tuple[Wires[PortRef], Wires[PortRef]]]
) -> tuple[list[Piece], list[LegPiece]] | None:
    nodes: dict[tuple[int, int, tuple[Term, ...]], list[Cond]] = {}
    legs: list[LegPiece] = []
    for x, y in items:
        (p, _), (q, slot) = x.ends[0], y.ends[0]
        i, k = int(p.node_id), int(q.node_id)
        rng, home = f.ports[p], f.range_of(f.homes[i])
        cond, found = member(x, 0, rng.vars)
        terms = tuple(subst_term(t, found) for t in slot)
        if not satisfiable(f.assumed, _own(rng), cond):
            continue
        legs.append(LegPiece(p, q, cond, terms))
        top = terms[: len(g.range_of(g.homes[k]).vars)]
        inner = set(rng.names) - set(home.names)
        if any(inner & names_of(t) for t in top):
            return None
        nodes.setdefault((i, k, top), []).append(TRUE if inner else cond)
    if {i for i, _, _ in nodes} != set(range(len(f.nodes))):
        return None
    pieces = [Piece(i, k, either(*conds), top) for (i, k, top), conds in nodes.items()]
    return pieces, [*legs, *_from_links(f, g, pieces, {leg.source for leg in legs})]


def _from_links(
    f: Family, g: Family, pieces: Sequence[Piece], done: set[PortRef]
) -> Iterator[LegPiece]:
    """The legs that no slot gives an image: a single one at its place on the image of its node,
    one that is of a range there or here by its link to such a leg."""
    single = {p for p in g.ports if p not in dict(g.legs)}
    ranged = set(dict(f.legs))
    for port in f.ports:
        images = [q for q in pieces if q.source == int(port.node_id)]
        if any(replace(port, node_id=NodeId(q.target)) not in single for q in images):
            ranged.add(port)
        if port in ranged or port in done:
            continue
        for q in images:
            yield LegPiece(port, replace(port, node_id=NodeId(q.target)), q.cond, q.terms)
    links = [w for w in g.wires if w.kind == "link"]
    for w, e in itertools.product((w for w in f.wires if w.kind == "link"), (0, 1)):
        (port, _), (far, there) = w.ends[e], w.ends[1 - e]
        if port not in ranged or port in done or far in ranged:
            continue
        rng = f.ports[port]
        cond, found = member(w, e, rng.vars)
        values = f.ports[far].bind([subst_term(t, found) for t in there])
        for q in (q for q in pieces if q.source == int(far.node_id)):
            at = [subst_term(t, values) for t in q.terms]
            image = replace(far, node_id=NodeId(q.target))
            for x, d in itertools.product(links, (0, 1)):
                if x.ends[d][0] != image:
                    continue
                met, names = member(x, d, at)
                here = both(cond, subst_cond(q.cond, values), met)
                if satisfiable(f.assumed, _own(rng), here):
                    target, terms = x.ends[1 - d]
                    yield LegPiece(port, target, here, tuple(subst_term(t, names) for t in terms))


def _lengths(f: Family, home: int | None) -> list[Lin] | None:
    """The length of each index of a box, for indices that run from 0; None for another box."""
    rng = f.range_of(home)
    out = []
    for name in rng.names:
        ends = [
            c.term + var(name) * -1
            for c in conjuncts(rng.guard)
            if c.kind == "le" and dict(c.term.coeffs).get(name) == 1
        ]
        if len(ends) != 1 or names_of(ends[0]) & set(rng.names):
            return None
        out.append(num(1) - ends[0])
    return out


def mirrors(left: Diagram, right: Diagram) -> Iterator[tuple[list[Piece], list[Piece], Legs]]:
    """Pieces for :func:`check_match` that send each node to the one at its place in the list, with
    the indices of the same depth and length counted from the other end."""
    right = aligned(left, right)
    f, g = _family(left), _family(right)
    if f.homes != g.homes or f.ports.keys() != g.ports.keys():
        return
    if any(x[1].generator_type is not y[1].generator_type for x, y in zip(f.nodes, g.nodes)):
        return
    spiders = {int(p.node_id) for p, _ in f.legs}
    ports = [p for p in f.ports if int(p.node_id) in spiders]
    homes = [*f.homes, *(dict(f.legs).get(p, f.homes[int(p.node_id)]) for p in ports)]
    sizes = [(_lengths(f, h), _lengths(g, h)) for h in homes]
    kinds: dict[tuple[int, Lin], None] = {}
    for mine, its in sizes:
        if mine is None or mine != its:
            return
        kinds |= dict.fromkeys(enumerate(mine))
    if len(kinds) > MIRRORED:
        return
    for size in range(1, len(kinds) + 1):
        for chosen in itertools.combinations(kinds, size):
            sides: tuple[list[Piece], list[Piece]] = ([], [])
            legs: tuple[list[LegPiece], list[LegPiece]] = ([], [])
            for side, x in enumerate((f, g)):
                for n, (home, (lengths, _)) in enumerate(zip(homes, sizes, strict=True)):
                    assert lengths is not None
                    terms = tuple(
                        length - 1 - var(v) if (k, length) in chosen else var(v)
                        for k, (v, length) in enumerate(
                            zip(x.range_of(home).names, lengths, strict=True)
                        )
                    )
                    if n < len(f.nodes):
                        sides[side].append(Piece(n, n, TRUE, terms))
                    else:
                        port = ports[n - len(f.nodes)]
                        legs[side].append(LegPiece(port, port, TRUE, terms))
            yield *sides, legs


__all__ = ["LegPiece", "Legs", "Piece", "check_match", "find_match", "find_spiders", "mirrors"]
