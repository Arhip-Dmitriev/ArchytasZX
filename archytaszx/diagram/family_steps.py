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

"""The context around a smaller copy of a diagram with general boxes.

:func:`around` takes a diagram at larger counts, the same diagram at smaller ones and an image
for each box, and gives the copies left over as a :class:`~archytaszx.diagram.family_glue.Context`
with the match of the larger diagram and the smaller one in that context. An identity spider on
the boundary can be left out of the image: the smaller diagram then keeps its own.
:func:`pocket` takes the copies left over as a diagram inside the larger one, in the place of one
node of the smaller one.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from typing import Literal

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.family_glue import Context, Slots
from archytaszx.diagram.family_match import LegPiece, Legs, Piece
from archytaszx.diagram.family_moves import (
    Key,
    MoveError,
    _draft,
    _family,
    _own,
    _solved,
    blocks_of,
)
from archytaszx.diagram.family_parts import with_wires
from archytaszx.diagram.general import Family, GeneralDiagram
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
    FALSE,
    TRUE,
    Cond,
    Lin,
    Term,
    both,
    negated,
    satisfiable,
    subst_term,
    var,
)


@dataclass(frozen=True)
class Step:
    """``context`` and the positions of the identity spiders of the smaller diagram in it, taken
    out for the match ``there``, ``back``, ``legs`` of the larger diagram."""

    context: Context
    spiders: tuple[int, ...]
    there: list[Piece]
    back: list[Piece]
    legs: Legs


def ends_of(d: Diagram, ranged: bool = False) -> tuple[int, ...]:
    """The phaseless Z spiders of one input and one output, without indices, that one boundary
    item and links meet; with ``ranged`` also those alone in a box that one item meets at every
    copy."""
    f = _family(d)
    legs = {int(p.node_id) for p, _ in f.legs}
    items = blocks_of(d)
    bound = [int(w.ends[0][0].node_id) for w in items]

    def seated(i: int) -> bool:
        home = f.homes[i]
        if home is None:
            return f.range_of(home) == Range()
        shared = f.homes.count(home) > 1 or home in dict(f.legs).values()
        if not ranged or shared or any(b.parent == home for b in f.boxes):
            return False
        rng = f.boxes[home].range
        cond, _ = member(items[bound.index(i)], 0, rng.vars)
        return not satisfiable(f.assumed, _own(rng), negated(cond))

    return tuple(
        i
        for i, (_, n) in enumerate(f.nodes)
        if n.generator_type is Z_SPIDER
        and n.phase is None
        and (len(n.inputs), len(n.outputs)) == (1, 1)
        and bound.count(i) == 1
        and i not in legs
        and seated(i)
    )


def shifts(f: Family, step: int) -> Iterator[tuple[tuple[Term, ...], ...]]:
    """Images of the copies of every box: each number index as it is or plus ``step``, the same
    in boxes that differ in no other way first."""
    roots = [i for i, b in enumerate(f.boxes) if b.parent is None]
    names = [tuple(n for v, n in _pairs(f, i) if isinstance(v, Lin)) for i in roots]
    options = [[(), *((n,) for n in ns), *([ns] if len(ns) > 1 else [])] for ns in names]
    seen = set()
    for choice in itertools.islice(itertools.product(*options), 64):
        up = dict(zip(roots, choice, strict=True))
        maps = []
        for i, b in enumerate(f.boxes):
            top = i
            while (parent := f.boxes[top].parent) is not None:
                top = parent
            at: dict[str, Term] = {n: var(n) + step for n in up[top] if n in b.range.names}
            maps.append(tuple(subst_term(v, at) for v in b.range.vars))
        if tuple(maps) not in seen:
            seen.add(tuple(maps))
            yield tuple(maps)


def _pairs(f: Family, box: int) -> list[tuple[Term, str]]:
    rng = f.boxes[box].range
    return list(zip(rng.vars, rng.names, strict=True))


class _Around:
    """One :func:`around` call."""

    def __init__(
        self,
        big: Diagram,
        small: Diagram,
        maps: Sequence[tuple[Term, ...]],
        ends: Sequence[int],
    ) -> None:
        self.big, self.small = big, small
        self.f, self.g = _family(big), _family(small)
        self.own = len(self.g.nodes)
        self.ends = frozenset(ends)
        self.images = [
            Wires("link", b.range, ((i, tuple(m)),), b.name)
            for i, (b, m) in enumerate(zip(self.g.boxes, maps, strict=True))
        ]
        self.maps = maps
        self.legs = dict(self.f.legs)
        self.items = blocks_of(small)

    def always_new(self, i: int) -> bool:
        """The node at ``i`` is an identity spider on the boundary, of ``big`` or left out."""
        return i >= self.own or i in self.ends

    def old(self, box: int | None, terms: Sequence[Term]) -> tuple[Cond, tuple[Term, ...]]:
        """When the copy ``terms`` over ``box`` is an image, and of which copy."""
        if box is None:
            return TRUE, ()
        cond, found = member(self.images[box], 0, terms)
        return cond, tuple(found[n] for n in self.g.boxes[box].range.names)

    def split(self, port: PortRef, terms: Sequence[Term]) -> tuple[Cond, Cond, tuple[Term, ...]]:
        """When the copy ``terms`` of ``port`` is left over, when it is an image, and of what."""
        i = int(port.node_id)
        if self.always_new(i):
            return TRUE, Cond("or"), ()
        home = self.f.homes[i]
        inside, _ = self.old(home, terms[: len(self.f.range_of(home).vars)])
        cond, at = self.old(self.legs.get(port, home), terms)
        if port in self.legs and satisfiable(
            self.f.assumed, _own(self.f.ports[port]), inside, negated(cond)
        ):
            raise MoveError("an old copy with a new leg")
        return negated(inside), cond, at

    def slots(self, port: PortRef, at: tuple[Term, ...]) -> Iterator[tuple[Cond, Slots]]:
        """The boundary slots of ``small`` at the copy ``at`` of ``port``, or behind an identity
        spider that is left out."""
        for k, w in enumerate(self.items):
            if w.ends[0][0] == port:
                cond, found = member(w, 0, at)
                yield cond, Slots(k, tuple(subst_term(v, found) for v in w.range.vars))
        for w in self.g.wires:
            if w.kind != "link":
                continue
            for e in (0, 1):
                far = int(w.ends[1 - e][0].node_id)
                if w.ends[e][0] == port and far in self.ends:
                    k, x = next(
                        q for q in enumerate(self.items) if int(q[1].ends[0][0].node_id) == far
                    )
                    cond, found = member(w, e, at)
                    there = tuple(subst_term(t, found) for t in w.ends[1 - e][1])
                    meets, item = member(x, 0, there)
                    yield (
                        both(cond, meets),
                        Slots(k, tuple(subst_term(v, item) for v in x.range.vars)),
                    )

    def run(self) -> Step:
        """The context and the match."""
        f, assumed = self.f, self.f.assumed
        if repr(self.big.scalar) != repr(self.small.scalar):
            raise MoveError("the scalar changes with the count")
        d = _draft(self.big)
        keep = [i for i in range(len(f.nodes)) if self.always_new(i) or f.homes[i] is not None]
        homes = {h: i for i, h in enumerate(f.homes) if h is not None}
        homes.update({h: int(p.node_id) for p, h in f.legs})
        for b, box in enumerate(f.boxes):
            if b in homes and not self.always_new(homes[b]):
                top = f.homes[homes[b]]
                inside, _ = self.old(top, box.range.vars[: len(f.range_of(top).vars)])
                rng = Range(box.range.vars, both(box.range.guard, negated(inside)))
                d.boxes[b] = replace(box, range=rng)
        d.pieces = [p for i, p in enumerate(d.pieces) if i in keep]
        d.scalar = Scalar.one()
        outer = [w for w in d.wires if w.kind != "link"]
        inner: list[tuple[Wires[Key], Slots]] = []
        links: list[Wires[Key]] = []
        for w in f.wires:
            if w.kind != "link":
                continue
            parts = [self.split(p, t) for p, t in w.ends]
            both_new = both(w.range.guard, parts[0][0], parts[1][0])
            if satisfiable(assumed, _own(Range(w.range.vars, both_new))):
                links.append(Wires("link", Range(w.range.vars, both_new), w.ends, w.text))
            for e in (0, 1):
                port, terms = w.ends[e]
                guard = both(w.range.guard, parts[e][0], parts[1 - e][1])
                if not satisfiable(assumed, _own(Range(w.range.vars, guard))):
                    continue
                for cond, slot in self.slots(w.ends[1 - e][0], parts[1 - e][2]):
                    rng = Range(w.range.vars, both(guard, cond))
                    if satisfiable(assumed, _own(rng)):
                        end: tuple[Key, tuple[Term, ...]] = (port, terms)
                        inner.append((Wires(_side(port), rng, (end,), w.text), slot))
        d.wires = [*outer, *(w for w, _ in inner), *links]
        context = Context(d.finish(False), tuple(s for _, s in inner))
        return self.match(context, keep)

    def match(self, context: Context, keep: Sequence[int]) -> Step:
        """The pieces between ``big`` and ``small`` in ``context`` without the left out ones."""
        f, g = self.f, self.g
        left = [i for i in range(self.own) if i not in self.ends]
        new = {i: k for k, i in enumerate(keep)}
        old = {i: len(keep) + k for k, i in enumerate(left)}
        there: list[Piece] = []
        back: list[Piece] = []
        ways: tuple[list[LegPiece], list[LegPiece]] = ([], [])
        legged = {int(p.node_id) for p, _ in f.legs}
        for i in range(len(f.nodes)):
            rng = f.range_of(f.homes[i])
            if self.always_new(i):
                there.append(Piece(i, new[i], TRUE, rng.vars))
                back.append(Piece(new[i], i, TRUE, rng.vars))
                continue
            cond, at = self.old(f.homes[i], rng.vars)
            there.append(Piece(i, old[i], cond, at))
            home = g.homes[i]
            back.append(Piece(old[i], i, TRUE, () if home is None else self.maps[home]))
            if i in new:
                there.append(Piece(i, new[i], negated(cond), rng.vars))
                back.append(Piece(new[i], i, TRUE, rng.vars))
            if i not in legged:
                continue
            for port, own in f.ports.items():
                if int(port.node_id) != i:
                    continue
                away, inside, at = self.split(port, own.vars)
                box = self.legs.get(port, f.homes[i])
                image = () if box is None else self.maps[box]
                q = replace(port, node_id=NodeId(old[i]))
                ways[0].append(LegPiece(port, q, inside, at))
                ways[1].append(LegPiece(q, port, TRUE, image))
                if i in new:
                    q = replace(port, node_id=NodeId(new[i]))
                    ways[0].append(LegPiece(port, q, away, own.vars))
                    ways[1].append(LegPiece(q, port, TRUE, own.vars))
        spiders = tuple(len(keep) + i for i in sorted(self.ends))
        return Step(context, spiders, there, back, ways)


def around(
    big: Diagram, small: Diagram, maps: Sequence[tuple[Term, ...]], ends: Sequence[int]
) -> Step:
    """What is left of ``big`` without the image of ``small``: ``big`` is the diagram ``small``
    comes from at other counts, with an identity spider on every boundary item behind its own
    nodes; ``ends`` are the spiders of :func:`ends_of` left out."""
    return _Around(big, small, maps, ends).run()


@dataclass(frozen=True)
class Pocket:
    """The larger diagram is ``inside`` in ``context`` by the match ``first``; with ``simple`` in
    its place it is, by the match ``second``, the smaller one in ``outer``, identity spiders on
    every boundary item."""

    context: Context
    inside: GeneralDiagram
    simple: GeneralDiagram
    outer: Context
    first: tuple[list[Piece], list[Piece]]
    second: tuple[list[Piece], list[Piece]]


class _Pocket(_Around):
    """One :func:`pocket` call: the copies left over and the node at ``seed``, without indices,
    against that node in the smaller diagram."""

    def __init__(
        self, big: Diagram, small: Diagram, maps: Sequence[tuple[Term, ...]], seed: int
    ) -> None:
        super().__init__(big, small, maps, ())
        self.seed = seed
        if self.f.legs or any(b.copy_scalar is not None for b in self.f.boxes):
            raise MoveError("a range of legs, or a scalar per copy")
        if any(b.parent is not None for b in self.f.boxes):
            raise MoveError("a box in a box")

    def sides(self, port: PortRef, terms: Sequence[Term]) -> tuple[Cond, Cond]:
        """When the copy ``terms`` of ``port`` is in the pocket, and when outside."""
        i = int(port.node_id)
        if i == self.seed:
            return TRUE, FALSE
        if i >= self.own or self.f.homes[i] is None:
            return FALSE, TRUE
        cond, _ = self.old(self.f.homes[i], terms)
        return negated(cond), cond

    def seat(self, port: PortRef, terms: Sequence[Term], rng: Range) -> PortRef:
        """The port of the seed that the copy ``terms`` of ``port``, outside the pocket, meets in
        the smaller diagram."""
        own = both(self.f.assumed, _own(rng))
        if int(port.node_id) >= self.own:
            raise MoveError("the pocket meets the boundary")
        _, at = self.old(self.f.homes[int(port.node_id)], terms)
        for w in self.g.wires:
            if w.kind != "link":
                continue
            for e in (0, 1):
                far = w.ends[1 - e][0]
                if w.ends[e][0] != port or int(far.node_id) != self.seed:
                    continue
                if not satisfiable(own, negated(member(w, e, at)[0])):
                    return far
        raise MoveError("the pocket has no place in the smaller diagram")

    def drawn(self, inside: bool) -> GeneralDiagram:
        """The copies inside or outside the pocket, their links, then the links between the two
        as boundary items; outside, the boundary first."""
        f, assumed = self.f, self.f.assumed
        d = _draft(self.big)
        for b in range(len(self.g.boxes)):
            cond, _ = self.old(b, f.boxes[b].range.vars)
            guard = both(f.boxes[b].range.guard, negated(cond) if inside else cond)
            d.boxes[b] = replace(f.boxes[b], range=Range(f.boxes[b].range.vars, guard))
        d.pieces = [d.pieces[i] for i in self.nodes(inside)]
        wires = [] if inside else [w for w in d.wires if w.kind != "link"]
        for w, x, y in self.links():
            here = 0 if inside else 1
            guard = both(w.range.guard, x[here], y[here])
            if satisfiable(assumed, _own(Range(w.range.vars, guard))):
                wires.append(Wires("link", Range(w.range.vars, guard), w.ends, w.text))
        for w, e, rng in self.crossing():
            port, terms = w.ends[e if inside else 1 - e]
            wires.append(Wires(_side(port), rng, ((port, terms),), w.text))
        d.wires = wires
        if inside:
            d.scalar = Scalar.one()
        return d.finish(False)

    def nodes(self, inside: bool) -> list[int]:
        """The nodes with copies inside or outside the pocket."""
        boxed = [i for i in range(self.own) if self.f.homes[i] is not None]
        if inside:
            return sorted([*boxed, self.seed])
        return [i for i in range(len(self.f.nodes)) if i != self.seed]

    def links(self) -> Iterator[tuple[Wires[PortRef], tuple[Cond, Cond], tuple[Cond, Cond]]]:
        """The links with the :meth:`sides` of their ends."""
        for w in self.f.wires:
            if w.kind == "link":
                yield w, self.sides(*w.ends[0]), self.sides(*w.ends[1])

    def crossing(self) -> Iterator[tuple[Wires[PortRef], int, Range]]:
        """The links with the end inside the pocket and the range where the other is outside,
        without indices of one value."""
        for w, *ends in self.links():
            for e in (0, 1):
                guard = both(w.range.guard, ends[e][0], ends[1 - e][1])
                rng = Range(w.range.vars, guard)
                if satisfiable(self.f.assumed, _own(rng)):
                    rng, own = _solved(self.f.assumed, rng)
                    found = tuple((p, tuple(subst_term(t, own) for t in ts)) for p, ts in w.ends)
                    yield Wires("link", rng, found, w.text), e, rng

    def solved(self) -> Pocket:
        """The pocket, its place in the smaller diagram and the two matches."""
        f, g = self.f, self.g
        if repr(self.big.scalar) != repr(self.small.scalar):
            raise MoveError("the scalar changes with the count")
        inside, outside = self.drawn(True), self.drawn(False)
        crossing = list(self.crossing())
        inner = tuple(Slots(m, rng.vars) for m, (_, _, rng) in enumerate(crossing))
        seed = f.nodes[self.seed]
        ends = [self.seat(*w.ends[1 - e], rng) for w, e, rng in crossing]
        items = [
            Wires(_side(p), rng, ((replace(p, node_id=NodeId(0)), ()),), w.text)
            for p, (w, _, rng) in zip(ends, crossing, strict=True)
        ]
        alone = (seed[0], replace(seed[1], id=NodeId(0)))
        family = Family(f.counts, f.dims, f.stated, (alone,), (), (None,), (), tuple(items))
        simple = GeneralDiagram(family, Scalar.one(), {})
        around = with_wires(self.small, range(len(self.items)))
        outer = _spiders(around, self.own)
        near, far = self.nodes(True), self.nodes(False)
        first: tuple[list[Piece], list[Piece]] = ([], [])
        second: tuple[list[Piece], list[Piece]] = ([], [])
        extra = len(f.nodes) - self.own

        def add(to: tuple[list[Piece], list[Piece]], i: int, k: int, *way: object) -> None:
            cond, terms, back = way
            to[0].append(Piece(i, k, cond, terms))  # type: ignore[arg-type]
            to[1].append(Piece(k, i, TRUE, back))  # type: ignore[arg-type]

        for i in range(len(f.nodes)):
            rng = f.range_of(f.homes[i])
            within, without = self.sides(PortRef(NodeId(i), Direction.INPUT, 0), rng.vars)
            if i in near:
                add(first, i, len(far) + near.index(i), within, rng.vars, rng.vars)
            if i not in far:
                add(second, len(far), extra + i, TRUE, (), ())
                continue
            add(first, i, far.index(i), without, rng.vars, rng.vars)
            if i >= self.own:
                add(second, far.index(i), i - self.own, TRUE, rng.vars, rng.vars)
            else:
                box = g.homes[i]
                _, at = self.old(box, rng.vars)
                add(
                    second, far.index(i), extra + i, TRUE, at, () if box is None else self.maps[box]
                )
        return Pocket(Context(outside, inner), inside, simple, outer, first, second)


def _side(port: PortRef) -> Literal["inputs", "outputs"]:
    return "inputs" if port.direction is Direction.INPUT else "outputs"


def _spiders(d: GeneralDiagram, own: int) -> Context:
    """The identity spiders of ``d``, the nodes from ``own`` on, as a context."""
    draft = _draft(d)
    draft.pieces = draft.pieces[own:]
    outer = [w for w in draft.wires if w.kind != "link"]
    inner: list[Wires[Key]] = []
    for w in draft.wires:
        port, terms = w.ends[0]
        assert isinstance(port, PortRef)
        if w.kind == "link" and int(port.node_id) >= own:
            inner.append(Wires(_side(port), w.range, ((port, terms),), w.text))
    draft.wires = [*outer, *inner]
    draft.scalar = Scalar.one()
    slots = tuple(Slots(k, w.range.vars) for k, w in enumerate(inner))
    return Context(draft.finish(False), slots)


def pocket(big: Diagram, small: Diagram, maps: Sequence[tuple[Term, ...]], seed: int) -> Pocket:
    """What is left of ``big`` without the image of ``small``, with the node at ``seed``, as a
    diagram between the image and that node: ``big`` as for :func:`around`."""
    return _Pocket(big, small, maps, seed).solved()


__all__ = ["Pocket", "Step", "around", "ends_of", "pocket", "shifts"]
