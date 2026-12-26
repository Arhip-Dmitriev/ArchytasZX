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
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.family_glue import Context, Slots
from archytaszx.diagram.family_match import LegPiece, Legs, Piece
from archytaszx.diagram.family_moves import Key, MoveError, _draft, _family, _own, blocks_of
from archytaszx.diagram.general import Family
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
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


def ends_of(d: Diagram) -> tuple[int, ...]:
    """The phaseless Z spiders of one input and one output, without indices, that one boundary
    item and links meet."""
    f = _family(d)
    legs = {int(p.node_id) for p, _ in f.legs}
    bound = [int(w.ends[0][0].node_id) for w in blocks_of(d)]
    return tuple(
        i
        for i, (_, n) in enumerate(f.nodes)
        if n.generator_type is Z_SPIDER
        and n.phase is None
        and (len(n.inputs), len(n.outputs)) == (1, 1)
        and f.range_of(f.homes[i]) == Range()
        and bound.count(i) == 1
        and i not in legs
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
                yield cond, Slots(0, k, tuple(subst_term(v, found) for v in w.range.vars))
        for w in self.g.wires:
            if w.kind != "link":
                continue
            for e in (0, 1):
                far = int(w.ends[1 - e][0].node_id)
                if w.ends[e][0] == port and far in self.ends:
                    k = next(
                        k for k, x in enumerate(self.items) if int(x.ends[0][0].node_id) == far
                    )
                    yield member(w, e, at)[0], Slots(0, k)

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
                kind = "inputs" if port.direction is Direction.INPUT else "outputs"
                for cond, slot in self.slots(w.ends[1 - e][0], parts[1 - e][2]):
                    rng = Range(w.range.vars, both(guard, cond))
                    if satisfiable(assumed, _own(rng)):
                        end: tuple[Key, tuple[Term, ...]] = (port, terms)
                        inner.append((Wires(kind, rng, (end,), w.text), slot))  # type: ignore[arg-type]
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


__all__ = ["Step", "around", "ends_of", "shifts"]
