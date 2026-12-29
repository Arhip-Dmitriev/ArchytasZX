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

"""Diagrams with general boxes made ready for fusion.

:func:`split_condition` names a condition that holds on some copies of a node only, read off a
link at it; :func:`split` gives the copies with it and the copies without it their own nodes;
:func:`unit_pocket` takes the X spiders with one leg on a Fourier box out of a diagram.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Literal, TypeAlias

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.family_glue import Context, Slots
from archytaszx.diagram.family_match import LegPiece, Legs, Piece
from archytaszx.diagram.family_moves import (
    Key,
    _all_equal,
    _draft,
    _family,
    _own,
    aligned,
    blocks_of,
)
from archytaszx.diagram.general import Box, Family, GeneralDiagram
from archytaszx.diagram.generators import FOURIER_BOX, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Term,
    both,
    conjuncts,
    names_of,
    negated,
    satisfiable,
    subst_cond,
    subst_term,
)


def _is_unit(node: Node) -> bool:
    """An X spider with one leg and no phase."""
    return node.generator_type is X_SPIDER and node.phase is None and len(_legs(node)) == 1


def _legs(node: Node) -> tuple[object, ...]:
    return (*node.inputs, *node.outputs)


def hubs(f: Family) -> frozenset[int]:
    """The Z spiders with a boundary item."""
    found = {int(p.node_id) for w in f.wires if w.kind != "link" for p, _ in w.ends}
    return frozenset(i for i in found if f.nodes[i][1].generator_type is Z_SPIDER)


def hub_links(f: Family) -> Iterator[tuple[int, int]]:
    """Each link from a spider of :func:`hubs` to another Z spider, with the end there."""
    kept = hubs(f)
    for k, w in enumerate(f.wires):
        ends = [int(p.node_id) for p, _ in w.ends]
        if w.kind != "link" or (ends[0] in kept) == (ends[1] in kept):
            continue
        far = 1 if ends[0] in kept else 0
        if f.nodes[ends[far]][1].generator_type is Z_SPIDER:
            yield k, far


def _unit_links(f: Family) -> Iterator[tuple[int, int]]:
    """Each link from a unit to a Fourier box, with the end there."""
    for k, w in enumerate(f.wires):
        if w.kind == "link":
            nodes = [f.nodes[int(p.node_id)][1] for p, _ in w.ends]
            for far in (0, 1):
                if _is_unit(nodes[1 - far]) and nodes[far].generator_type is FOURIER_BOX:
                    yield k, far


def split_conditions(diagram: Diagram, units: bool) -> Iterator[tuple[int | None, Cond]]:
    """A node and a condition its copies differ in, per link: that they meet a unit, or a spider
    of :func:`hubs` without ``units``; no node for a condition without indices. Nodes whose
    copies are linked to each other are left out."""
    f = _family(diagram)
    legs = dict(f.legs)
    ends = ({int(p.node_id) for p, _ in w.ends} for w in f.wires if w.kind == "link")
    chained = set[int]().union(*(x for x in ends if len(x) == 1))
    for k, e in _unit_links(f) if units else hub_links(f):
        w = f.wires[k]
        if w.ends[e][0] in legs:
            continue
        i = int(w.ends[e][0].node_id)
        if i in chained:
            continue
        rng = f.range_of(f.homes[i])
        for part in conjuncts(member(w, e, rng.vars)[0]):
            if satisfiable(f.assumed, _own(rng), negated(part)):
                yield (i if names_of(part) & {*rng.names} else None), part
                break


def split(diagram: Diagram, node: int, cond: Cond) -> GeneralDiagram:
    """``diagram`` with the copies of ``node`` where ``cond`` holds and those where it does not
    as two nodes."""
    d, f = _draft(diagram), _family(diagram)
    piece = d.pieces[node]
    assert piece.home is not None
    home = d.boxes[piece.home]
    halves = []
    for half, part in enumerate((cond, negated(cond))):
        d.boxes.append(
            Box(
                f"{home.name}_{half}",
                replace(home.range, guard=both(home.range.guard, part)),
                home.parent,
            )
        )
        ports = [replace(p, key=("half", half, p.key)) for p in piece.ports]
        halves.append(replace(piece, home=len(d.boxes) - 1, ports=ports))
    d.pieces[node] = halves[0]
    d.pieces.insert(node + 1, halves[1])
    wires: list[Wires[object]] = []
    for w in d.wires:
        found: list[Wires[object]] = [w]
        for e in range(len(w.ends)):
            port, terms = w.ends[e]
            if not isinstance(port, PortRef) or int(port.node_id) != node:
                continue
            at = home.range.bind(terms[: len(home.range.vars)])
            found = [
                Wires(
                    x.kind,
                    Range(x.range.vars, both(x.range.guard, subst_cond(part, at))),
                    tuple(
                        (("half", half, port), terms) if k == e else end
                        for k, end in enumerate(x.ends)
                    ),
                    x.text,
                )
                for x in found
                for half, part in enumerate((cond, negated(cond)))
            ]
        wires += [x for x in found if satisfiable(f.assumed, _own(x.range))]
    d.wires = wires
    return d.finish()


Maps: TypeAlias = tuple[list[Piece], list[Piece], Legs]


def renaming(diagram: Diagram, places: Mapping[int, Sequence[tuple[int, Cond]]]) -> Maps:
    """The pieces that send node ``i``, where a condition holds, to node ``k`` for each ``(k,
    condition)`` of ``places[i]``, every index kept; the legs of :func:`hubs` go with them."""
    f = _family(diagram)
    there, back = list[Piece](), list[Piece]()
    legs = list[LegPiece](), list[LegPiece]()
    kept = hubs(f)
    for i, found in places.items():
        rng = f.range_of(f.homes[i])
        for k, cond in found:
            there.append(Piece(i, k, cond, rng.vars))
            back.append(Piece(k, i, TRUE, rng.vars))
    for port, rng in f.ports.items():
        if int(port.node_id) in kept:
            ((k, _),) = places[int(port.node_id)]
            other = replace(port, node_id=NodeId(k))
            legs[0].append(LegPiece(port, other, TRUE, rng.vars))
            legs[1].append(LegPiece(other, port, TRUE, rng.vars))
    return there, back, legs


def same_places(diagram: Diagram) -> dict[int, list[tuple[int, Cond]]]:
    """Each node where it is."""
    return {i: [(i, TRUE)] for i in range(len(_family(diagram).nodes))}


def split_places(diagram: Diagram, node: int, cond: Cond) -> dict[int, list[tuple[int, Cond]]]:
    """Where :func:`split` puts each node."""
    out = {i: [(i + (i > node), TRUE)] for i in range(len(_family(diagram).nodes))}
    out[node] = [(node, cond), (node + 1, negated(cond))]
    return out


@dataclass(frozen=True)
class UnitPocket:
    """Copies of a unit on a Fourier box, the Z spiders they are, and the rest of the diagram."""

    context: Context
    inside: GeneralDiagram
    simple: GeneralDiagram
    places: dict[int, list[tuple[int, Cond]]]
    """Where the nodes are in ``context`` with ``inside`` in it."""


def _side(ref: PortRef) -> Literal["inputs", "outputs"]:
    return "inputs" if ref.direction is Direction.INPUT else "outputs"


def unit_pockets(diagram: Diagram) -> Iterator[UnitPocket]:
    """The units with a link to a Fourier box, copy by copy, and one link behind it."""
    f = _family(diagram)
    at: dict[int, list[tuple[int, int]]] = {}
    for k, w in enumerate(f.wires):
        for e, (p, _) in enumerate(w.ends):
            at.setdefault(int(p.node_id), []).append((k, e))
    for i, (_, node) in enumerate(f.nodes):
        if not _is_unit(node) or len(at.get(i, ())) != 1:
            continue
        k, e = at[i][0]
        w = f.wires[k]
        if w.kind != "link":
            continue
        h = int(w.ends[1 - e][0].node_id)
        if f.nodes[h][1].generator_type is not FOURIER_BOX or len(at[h]) != 2:
            continue
        (m, x) = next(q for q in at[h] if q[0] != k)
        out, near, far = f.wires[m], f.range_of(f.homes[h]), f.range_of(f.homes[i])
        if out.kind != "link" or any(
            satisfiable(f.assumed, _own(r), negated(member(w, z, r.vars)[0]))
            for r, z in ((near, 1 - e), (far, e))
        ):
            continue
        big, small, one = _draft(diagram), _draft(diagram), _draft(diagram)
        small.scalar = one.scalar = Scalar.one()
        for part in (small, one):
            part.boxes = [
                replace(b, range=f.range_of(j), parent=None) for j, b in enumerate(f.boxes)
            ]
        port = out.ends[x][0]
        item: Wires[Key] = Wires(_side(port), near, ((port, near.vars),), "slot")
        small.pieces, small.wires = [small.pieces[i], small.pieces[h]], [small.wires[k], item]
        turned = one.pieces[h]
        turned.ports = [p for p in turned.ports if p.key == port]
        turned.node = replace(turned.node, generator_type=Z_SPIDER, phase=None)
        one.pieces, one.wires = [turned], [item]
        end = out.ends[1 - x]
        big.pieces = [p for j, p in enumerate(big.pieces) if j not in (i, h)]
        big.wires = [q for j, q in enumerate(big.wires) if j not in (k, m)]
        big.wires.append(Wires(_side(end[0]), out.range, (end,), "slot"))
        context = Context(big.finish(False), (Slots(0, out.ends[x][1]),))
        order = [j for j in range(len(f.nodes)) if j not in (i, h)] + [i, h]
        places = {j: [(new, TRUE)] for new, j in enumerate(order)}
        yield UnitPocket(context, small.finish(), one.finish(), places)


def _cut(w: Wires[PortRef], e: int, size: int) -> Wires[PortRef]:
    """``w`` with the first ``size`` terms of end ``e`` alone."""
    return replace(
        w, ends=tuple((p, t[:size]) if k == e else (p, t) for k, (p, t) in enumerate(w.ends))
    )


def _own_ends(f: Family) -> dict[int, list[tuple[int, int]]]:
    """Per node its links, each with the end there."""
    out: dict[int, list[tuple[int, int]]] = {i: [] for i in range(len(f.nodes))}
    for k, w in enumerate(f.wires):
        for e, (p, _) in enumerate(w.ends):
            if w.kind == "link":
                out[int(p.node_id)].append((k, e))
    return out


class _Linked:
    """The copies of a diagram sent to those of another along links from the hubs on."""

    def __init__(self, f: Family, g: Family, hub: Sequence[Piece]) -> None:
        self.f, self.g, self.hub = f, g, list(hub)
        self.at = _own_ends(f), _own_ends(g)

    def through(
        self, i: int, port: tuple[int, int], k: int, other: tuple[int, int]
    ) -> Iterator[tuple[Cond, tuple[Term, ...]]]:
        """The copies of node ``i`` whose link ``port`` leads to a hub copy, and the copies of
        node ``k`` whose link ``other`` leads to its image."""
        (a, e), (b, z) = port, other
        w, v = self.f.wires[a], self.g.wires[b]
        rng = self.f.range_of(self.f.homes[i])
        cond, own = member(w, e, rng.vars)
        near, far = int(w.ends[1 - e][0].node_id), int(v.ends[1 - z][0].node_id)
        home = self.f.range_of(self.f.homes[near])
        at = home.bind([subst_term(t, own) for t in w.ends[1 - e][1][: len(home.vars)]])
        for piece in self.hub:
            if (piece.source, piece.target) != (near, far):
                continue
            image = [subst_term(t, at) for t in piece.terms]
            met, back = member(_cut(v, 1 - z, len(image)), 1 - z, image)
            terms = tuple(subst_term(t, back) for t in v.ends[z][1])
            yield both(cond, subst_cond(piece.cond, at), met), terms

    def options(self, i: int, k: int) -> Iterator[tuple[Cond, tuple[Term, ...]]]:
        """Where the copies of node ``i`` can go among those of node ``k`` by every link of
        theirs; a link to a node that is no hub leads to one of the same type."""
        f, g = self.f, self.g
        hub = ({p.source for p in self.hub}, {p.target for p in self.hub})
        found: list[list[tuple[Cond, tuple[Term, ...] | None]]] = []
        ports: dict[tuple[Direction, int], list[tuple[int, int]]] = {}
        for a, e in self.at[0][i]:
            p = f.wires[a].ends[e][0]
            ports.setdefault((p.direction, p.index), []).append((a, e))
        for (side, index), mine in ports.items():
            row: list[tuple[Cond, tuple[Term, ...] | None]] = []
            for a, e in mine:
                far = int(f.wires[a].ends[1 - e][0].node_id)
                for b, z in self.at[1][k]:
                    q, (other, _) = g.wires[b].ends[z][0], g.wires[b].ends[1 - z]
                    if (q.direction, q.index) != (side, index):
                        continue
                    if far in hub[0] and int(other.node_id) in hub[1]:
                        row += self.through(i, (a, e), k, (b, z))
                    elif far not in hub[0] and int(other.node_id) not in hub[1]:
                        kinds = f.nodes[far][1], g.nodes[int(other.node_id)][1]
                        if kinds[0].generator_type is kinds[1].generator_type:
                            cond = member(f.wires[a], e, f.range_of(f.homes[i]).vars)[0]
                            row.append((cond, None))
            found.append(row)
        for combo in itertools.product(*found):
            terms = next((t for _, t in combo if t is not None), None)
            if terms is not None:
                same = [_all_equal(t, terms) for _, t in combo if t is not None]
                its = g.range_of(g.homes[k])
                yield both(*(c for c, _ in combo), *same, its.at(terms)), terms

    def pieces(self) -> list[Piece] | None:
        """All pieces: nodes that go to one node as a whole first."""
        f, g = self.f, self.g
        hub = {p.source for p in self.hub}, {p.target for p in self.hub}
        rest = [i for i in range(len(f.nodes)) if i not in hub[0]]
        near = [
            i
            for i in rest
            if any(int(f.wires[a].ends[1 - e][0].node_id) in hub[0] for a, e in self.at[0][i])
        ]
        rows = []
        for i in near:
            rng = f.range_of(f.homes[i])
            for k in range(len(g.nodes)):
                if k in hub[1] or f.nodes[i][1].generator_type is not g.nodes[k][1].generator_type:
                    continue
                for cond, terms in self.options(i, k):
                    if satisfiable(f.assumed, _own(rng), cond):
                        whole = not satisfiable(f.assumed, _own(rng), negated(cond))
                        rows.append((not whole, Piece(i, k, cond, terms)))
        out = list(self.hub)
        for _, piece in sorted(rows, key=lambda x: x[0]):
            rng = f.range_of(f.homes[piece.source])
            before = [negated(p.cond) for p in out if p.source == piece.source]
            taken = [self.apart(piece, p) for p in out if p.target == piece.target]
            cond = piece.cond
            if satisfiable(f.assumed, _own(rng), cond, both(*before, *taken)):
                if satisfiable(f.assumed, _own(rng), cond, negated(both(*before, *taken))):
                    cond = both(cond, *before, *taken)
                out.append(replace(piece, cond=cond))
        for i in (i for i in rest if i not in near):
            found = self.behind(i, out)
            if found is None:
                return None
            out += found
        return out

    def apart(self, piece: Piece, other: Piece) -> Cond:
        """No copy that ``other`` sends to the image of ``piece``."""
        its = self.f.range_of(self.f.homes[other.source])
        g = self.g.range_of(self.g.homes[other.target])
        w = Wires(
            "link",
            Range(its.vars, both(its.guard, other.cond)),
            ((_AT, other.terms), (_AT, its.vars)),
            "piece",
        )
        del g
        return negated(member(w, 0, piece.terms)[0])

    def behind(self, i: int, done: Sequence[Piece]) -> list[Piece] | None:
        """A node with one link, to a node in ``done``."""
        if len(self.at[0][i]) != 1:
            return None
        a, e = self.at[0][i][0]
        w = self.f.wires[a]
        rng = self.f.range_of(self.f.homes[i])
        cond, own = member(w, e, rng.vars)
        near, port = int(w.ends[1 - e][0].node_id), w.ends[1 - e][0]
        at = self.f.range_of(self.f.homes[near]).bind(
            [subst_term(t, own) for t in w.ends[1 - e][1]]
        )
        out = []
        for piece in done:
            if piece.source != near:
                continue
            image = [subst_term(t, at) for t in piece.terms]
            for b, z in self.at[1][piece.target]:
                v = self.g.wires[b]
                if (v.ends[z][0].direction, v.ends[z][0].index) != (port.direction, port.index):
                    continue
                met, back = member(v, z, image)
                here = both(cond, subst_cond(piece.cond, at), met)
                if satisfiable(self.f.assumed, _own(rng), here):
                    terms = tuple(subst_term(t, back) for t in v.ends[1 - z][1])
                    out.append(Piece(i, int(v.ends[1 - z][0].node_id), here, terms))
        return out

    def legs(self, pieces: Sequence[Piece]) -> list[LegPiece]:
        """Where the legs of the hubs go, by the nodes at their links."""
        f, g = self.f, self.g
        hub = {p.source for p in self.hub}
        out = []
        for w in f.wires:
            if w.kind != "link":
                continue
            for e in (0, 1):
                port, (far, terms) = w.ends[e][0], w.ends[1 - e]
                if int(port.node_id) not in hub:
                    continue
                rng = f.ports[port]
                cond, own = member(w, e, rng.vars)
                node = int(far.node_id)
                at = f.range_of(f.homes[node]).bind([subst_term(t, own) for t in terms])
                for piece in pieces:
                    if piece.source != node:
                        continue
                    image = [subst_term(t, at) for t in piece.terms]
                    for b, z in self.at[1][piece.target]:
                        v = g.wires[b]
                        q = v.ends[z][0]
                        if (q.direction, q.index) != (far.direction, far.index):
                            continue
                        met, back = member(v, z, image)
                        here = both(cond, subst_cond(piece.cond, at), met)
                        if satisfiable(f.assumed, _own(rng), here):
                            to = v.ends[1 - z]
                            out.append(
                                LegPiece(
                                    port, to[0], here, tuple(subst_term(t, back) for t in to[1])
                                )
                            )
        return out


_AT = PortRef(NodeId(0), Direction.INPUT, 0)


def _inverse(f: Family, g: Family, pieces: Sequence[Piece]) -> list[Piece]:
    """The way back of ``pieces``."""
    out = []
    for p in pieces:
        mine, its = f.range_of(f.homes[p.source]), g.range_of(g.homes[p.target])
        w = Wires(
            "link",
            Range(mine.vars, both(mine.guard, p.cond)),
            ((_AT, p.terms), (_AT, mine.vars)),
            "piece",
        )
        cond, own = member(w, 0, its.vars)
        out.append(Piece(p.target, p.source, cond, tuple(subst_term(t, own) for t in mine.vars)))
    return out


def find_linked(left: Diagram, right: Diagram) -> Maps | None:
    """Pieces for :func:`~archytaszx.diagram.family_match.check_match`: each boundary slot fixes
    the image of its Z spider, a node with links there goes where every link of it does."""
    right = aligned(left, right)
    f, g = _family(left), _family(right)
    pairs = list(zip(blocks_of(left), blocks_of(right), strict=True))
    kept, slots = list[Piece](), (list[LegPiece](), list[LegPiece]())
    for x, y in pairs:
        (p, here), (q, there) = x.ends[0], y.ends[0]
        i, k = int(p.node_id), int(q.node_id)
        if i not in hubs(f) or k not in hubs(g) or any(o.source == i for o in kept):
            return None
        rng = f.range_of(f.homes[i])
        cond, own = member(x, 0, rng.vars)
        kept.append(Piece(i, k, TRUE, tuple(subst_term(t, own) for t in there)))
        slots[0].append(LegPiece(p, q, cond, kept[-1].terms))
        cond, own = member(y, 0, g.range_of(g.homes[k]).vars)
        slots[1].append(LegPiece(q, p, cond, tuple(subst_term(t, own) for t in here)))
    walk = _Linked(f, g, kept)
    pieces = walk.pieces()
    if pieces is None:
        return None
    back = _inverse(f, g, pieces)
    other = _Linked(g, f, [p for p in back if p.source in {q.target for q in kept}])
    return pieces, back, (slots[0] + walk.legs(pieces), slots[1] + other.legs(back))


__all__ = [
    "Maps",
    "UnitPocket",
    "find_linked",
    "hub_links",
    "hubs",
    "renaming",
    "same_places",
    "split",
    "split_conditions",
    "split_places",
    "unit_pockets",
]
