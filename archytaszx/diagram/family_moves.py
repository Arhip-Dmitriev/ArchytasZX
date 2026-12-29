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

"""Diagrams computed from a diagram with general boxes: what is left when the copies of a smaller
count are taken out, a link cut open, one of several parts, one copy, and the tidy form.

:func:`remove` takes the family at ``n`` out of the family at ``n + s`` along an
:class:`Embedding` and computes three conditions for all counts: R1, every link at ``n`` is a
link at ``n + s`` between the images; R2, an old copy with new legs is a Z spider with an open
slot, and the new legs move to a phaseless spider joined to that slot; R3, phases, dimensions
and copy scalars of an image equal those of the copy. What it returns lists every open slot of
the family at ``n`` as a boundary slot, or as kept.
"""

from __future__ import annotations

import itertools
from collections.abc import Hashable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import TypeAlias

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.general import (
    Box,
    Family,
    GeneralDiagram,
    Reading,
    _scalar_read,
    general_issues,
    node_read,
)
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import LinkError, Range, Wires, member
from archytaszx.diagram.ranges import (
    EMPTY,
    TRUE,
    Cond,
    Lin,
    RangeError,
    Term,
    Values,
    Word,
    at_most,
    below,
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
    subst,
    subst_cond,
    subst_term,
    var,
    words_of,
)

Key: TypeAlias = Hashable


class MoveError(Exception):
    """A condition of a move that does not hold, or is not shown."""


class LostLink(MoveError):
    """R1 fails for the link at position ``at`` among the wires."""

    def __init__(self, at: int, text: str) -> None:
        super().__init__(text)
        self.at = at


class NeedsSlot(MoveError):
    """R2 fails for the node at position ``node``."""

    def __init__(self, node: int, text: str) -> None:
        super().__init__(text)
        self.node = node


# -- drafts --------------------------------------------------------------------------------------


@dataclass
class _Port:
    """A port under a key, with the box of its own indices."""

    key: Key
    direction: Direction
    dim: Dim
    box: int | None = None


@dataclass
class _Piece:
    """A node with its home box and its ports."""

    name: str
    node: Node
    home: int | None
    ports: list[_Port]


@dataclass
class _Draft:
    """The parts of a family, ports named by keys."""

    counts: tuple[str, ...]
    dims: tuple[str, ...]
    stated: tuple[Cond, ...]
    pieces: list[_Piece]
    boxes: list[Box]
    wires: list[Wires[Key]]
    readings: tuple[tuple[str, Reading], ...]
    scalar: Scalar
    parameters: Mapping[str, int] = field(default_factory=dict)

    @property
    def assumed(self) -> Cond:
        """Counts at least 0, dimensions at least 1, and the stated conditions."""
        least = [at_most(num(0), var(n)) for n in self.counts]
        least += [at_most(num(1), var(n)) for n in self.dims]
        return both(*least, *self.stated)

    def refs(self) -> dict[Key, PortRef]:
        """The reference of each port in the finished diagram."""
        out: dict[Key, PortRef] = {}
        for i, piece in enumerate(self.pieces):
            at = {Direction.INPUT: 0, Direction.OUTPUT: 0}
            for port in piece.ports:
                out[port.key] = PortRef(NodeId(i), port.direction, at[port.direction])
                at[port.direction] += 1
        return out

    def finish(self, checked: bool = True) -> GeneralDiagram:
        """The diagram; when ``checked``, MoveError on a port copy without exactly one partner."""
        used = {p.home for p in self.pieces} | {q.box for p in self.pieces for q in p.ports}
        used |= {i for i, b in enumerate(self.boxes) if b.copy_scalar is not None}
        for i in reversed(range(len(self.boxes))):
            if i in used:
                used.add(self.boxes[i].parent)
        place = {old: new for new, old in enumerate(sorted(i for i in used if i is not None))}
        boxes = [
            replace(self.boxes[i], parent=None if (p := self.boxes[i].parent) is None else place[p])
            for i in place
        ]
        nodes: list[tuple[str, Node]] = []
        legs: list[tuple[PortRef, int]] = []
        refs = self.refs()
        for i, piece in enumerate(self.pieces):
            sides: dict[Direction, list[Dim]] = {Direction.INPUT: [], Direction.OUTPUT: []}
            for port in piece.ports:
                ref = PortRef(NodeId(i), port.direction, len(sides[port.direction]))
                sides[port.direction].append(port.dim)
                if port.box is not None:
                    legs.append((ref, place[port.box]))
            held = Diagram()
            new = held.add_node(
                piece.node.generator_type,
                sides[Direction.INPUT],
                sides[Direction.OUTPUT],
                piece.node.phase,
            )
            nodes.append((piece.name, replace(held.nodes[new], id=NodeId(i))))
        wires = []
        for w in self.wires:
            if any(k not in refs for k, _ in w.ends):
                raise MoveError(f"{w.text}: an end at a port that is gone")
            wires.append(
                Wires(w.kind, w.range, tuple((refs[k], terms) for k, terms in w.ends), w.text)
            )
        family = Family(
            self.counts,
            self.dims,
            self.stated,
            tuple(nodes),
            tuple(boxes),
            tuple(None if p.home is None else place[p.home] for p in self.pieces),
            tuple(sorted(legs, key=lambda q: _order(q[0]))),
            tuple(wires),
            self.readings,
        )
        out = GeneralDiagram(family, self.scalar, self.parameters)
        if checked and (issues := general_issues(out)):
            raise MoveError("; ".join(issues))
        return out


def _order(ref: PortRef) -> tuple[int, bool, int]:
    return int(ref.node_id), ref.direction is Direction.OUTPUT, ref.index


def _family(diagram: Diagram) -> Family:
    if diagram.family is None:
        raise MoveError("a diagram without general boxes")
    return diagram.family


def _draft(diagram: Diagram) -> _Draft:
    """The parts of ``diagram``, each port under its reference, each boundary item of several
    ends as one item per end."""
    f = _family(diagram)
    if diagram.divisors:
        raise MoveError("a scalar with a divisor")
    legs = dict(f.legs)
    pieces = []
    for i, ((name, node), home) in enumerate(zip(f.nodes, f.homes, strict=True)):
        ports = []
        for side in (Direction.INPUT, Direction.OUTPUT):
            for j, p in enumerate(node.legs(side)):
                ref = PortRef(NodeId(i), side, j)
                ports.append(_Port(ref, side, p.dim, legs.get(ref)))
        pieces.append(_Piece(name, node, home, ports))
    wires: list[Wires[Key]] = []
    for w in f.wires:
        if w.kind == "link":
            wires.append(Wires(w.kind, w.range, w.ends, w.text))
        else:
            wires += [Wires(w.kind, w.range, (end,), w.text) for end in w.ends]
    return _Draft(
        f.counts,
        f.dims,
        f.stated,
        pieces,
        list(f.boxes),
        wires,
        f.readings,
        diagram.scalar,
        dict(diagram.parameters),
    )


def _all_equal(a: Sequence[Term], b: Sequence[Term]) -> Cond:
    return both(*(equal(x, y) for x, y in zip(a, b, strict=True)))


def _own(rng: Range) -> Cond:
    return rng.at(rng.vars)


# -- the tidy form -------------------------------------------------------------------------------


def _reduced(assumed: Cond, guard: Cond) -> Cond:
    """``guard`` without the parts that follow from the others and ``assumed``, and without the
    alternatives they exclude."""
    parts = list(conjuncts(guard))
    for part in tuple(parts):
        rest = [p for p in parts if p is not part]
        if not satisfiable(assumed, *rest, negated(part)):
            parts = rest
        elif part.kind == "or":
            open_parts = [q for q in part.parts if satisfiable(assumed, *rest, q)]
            parts = [either(*open_parts) if p is part else p for p in parts]
    return both(*parts)


def _leaves(cond: Cond) -> Iterable[Lin]:
    if cond.kind in ("and", "or"):
        for part in cond.parts:
            yield from _leaves(part)
    else:
        yield cond.term


def _value_of(assumed: Cond, rng: Range, v: Term) -> Term | None:
    """The one value of the index ``v`` over ``rng`` as a term without it, or None."""
    name = v.name
    assert name is not None
    inside = _own(rng)
    if isinstance(v, Word):
        return None if satisfiable(assumed, inside, below(num(0), v.size)) else EMPTY
    seen: set[Lin] = set()
    for term in _leaves(rng.guard):
        c = dict(term.coeffs).get(name, 0)
        if not c:
            continue
        value = (term - var(name) * c) * (-1 if c > 0 else 1)
        if abs(c) > 1:
            value = quotient(value, abs(c), False)
        if value in seen or name in names_of(value):
            continue
        seen.add(value)
        if not satisfiable(assumed, inside, negated(equal(v, value))):
            return value
    return None


def _solved(assumed: Cond, rng: Range, fixed: int = 0) -> tuple[Range, dict[str, Term]]:
    """``rng`` without the indices past the first ``fixed`` that have one value, and the values."""
    gone: dict[str, Term] = {}
    while True:
        for v in rng.vars[fixed:]:
            value = _value_of(assumed, rng, v)
            if value is not None:
                break
        else:
            return Range(rng.vars, _reduced(assumed, rng.guard)), gone
        rng, gone = _without(rng, gone, {str(v.name): value})


def _without(
    rng: Range, gone: Mapping[str, Term], new: Mapping[str, Term]
) -> tuple[Range, dict[str, Term]]:
    """``rng`` with the indices ``new`` replaced by their values, and the values so far."""
    kept = tuple(subst_term(v, new) for v in rng.vars if v.name not in new)
    after = {k: subst_term(t, new) for k, t in gone.items()}
    return Range(kept, subst_cond(rng.guard, new)), {**after, **new}


def tidy(diagram: Diagram) -> GeneralDiagram:
    """The same diagram without empty ranges, without indices that take one value, and without
    conditions that follow from the others."""
    d = _draft(diagram)
    assumed = d.assumed
    order = [box.range.names for box in d.boxes]
    gone: list[dict[str, Term]] = []
    alive: list[bool] = []
    for i, box in enumerate(d.boxes):
        up = box.parent
        values = {} if up is None else gone[up]
        above = TRUE if up is None else d.boxes[up].range.guard
        rng, held = _without(box.range, {}, values)
        rng = Range(rng.vars, both(above, rng.guard))
        live = (up is None or alive[up]) and satisfiable(assumed, _own(rng))
        if live:
            fixed = 0 if up is None else len(d.boxes[up].range.vars)
            rng, own = _solved(assumed, rng, fixed)
            held = {**{k: subst_term(t, own) for k, t in held.items()}, **own}
        gone.append(held)
        alive.append(live)
        d.boxes[i] = replace(box, range=rng)
    return _with_values(d, order, gone, alive).finish()


def _with_values(
    d: _Draft, order: Sequence[tuple[str, ...]], gone: Sequence[Values], alive: Sequence[bool]
) -> _Draft:
    """``d`` after its boxes, once over the indices ``order``, lost the indices ``gone`` (their
    ranges already without them) and those not ``alive``; wires lose the same positions and
    their own indices of one value."""
    assumed = d.assumed
    old = {}
    for piece in d.pieces:
        for port in piece.ports:
            old[port.key] = port.box if port.box is not None else piece.home
    wires: list[Wires[Key]] = []
    for w in d.wires:
        if not satisfiable(assumed, _own(w.range)):
            continue
        rng, own = _solved(assumed, w.range)
        ends = []
        for key, terms in w.ends:
            box = old[key]
            names = () if box is None else order[box]
            kept = [t for t, n in zip(terms, names, strict=True) if n not in gone[box or 0]]
            ends.append((key, tuple(subst_term(t, own) for t in kept)))
        wires.append(Wires(w.kind, rng, tuple(ends), w.text))
    fresh = _fresh(d, "reading")
    readings = dict(d.readings)

    def reader(symbols: Iterable[str], values: Values) -> dict[str, Term]:
        """``values`` and a new symbol for each reading that names one of them."""
        out = dict(values)
        for name in sorted(set(symbols) & readings.keys()):
            now = _reading(readings[name], values)
            if isinstance(now, Lin) and all(isinstance(a, str) for a, _ in now.coeffs):
                out[name] = now
            elif now != readings[name]:
                same = [
                    n
                    for n, r in readings.items()
                    if r == now and n.startswith(hidden("reading", 0)[:-1])
                ]
                new = same[0] if same else next(fresh)
                readings[new] = now
                out[name] = var(new)
        return out

    pieces = []
    scalar = d.scalar
    for piece in d.pieces:
        home = piece.home
        if home is not None and not alive[home]:
            continue
        node = piece.node
        if home is not None:
            symbols = set[str]() if node.phase is None else node.phase.free_symbols
            node = node_read(node, reader(symbols, gone[home]))
        dims = {(s, j): p.dim for s in Direction for j, p in enumerate(node.legs(s))}
        at = {Direction.INPUT: 0, Direction.OUTPUT: 0}
        ports = []
        for port in piece.ports:
            dim = dims[port.direction, at[port.direction]]
            at[port.direction] += 1
            box = port.box
            if box is not None:
                if not alive[box]:
                    continue
                here = Range() if home is None else d.boxes[home].range
                if len(d.boxes[box].range.vars) == len(here.vars) and not satisfiable(
                    assumed, _own(here), negated(d.boxes[box].range.guard)
                ):
                    box = None
            ports.append(_Port(port.key, port.direction, dim, box))
        plain = home is not None and d.boxes[home].range == Range()
        pieces.append(_Piece(piece.name, node, None if plain else home, ports))
    for i, b in enumerate(d.boxes):
        if b.copy_scalar is not None:
            factor = _scalar_read(b.copy_scalar, reader(b.copy_scalar.free_symbols, gone[i]))
            assert factor is not None
            if not alive[i]:
                factor = None
            elif b.range == Range():
                scalar, factor = scalar * factor, None
            d.boxes[i] = replace(b, copy_scalar=factor)
    for i, b in enumerate(d.boxes):
        if b.parent is not None and d.boxes[b.parent].range == Range():
            d.boxes[i] = replace(b, parent=None)
    used = set[str]()
    for piece in pieces:
        if piece.node.phase is not None:
            used |= piece.node.phase.free_symbols
    for b in d.boxes:
        if b.copy_scalar is not None:
            used |= b.copy_scalar.free_symbols
    used |= scalar.free_symbols
    kept_readings = tuple((n, r) for n, r in readings.items() if n in used)
    return replace(d, pieces=pieces, wires=wires, readings=kept_readings, scalar=scalar)


def reading_parts(reading: Reading) -> tuple[Term, ...]:
    """The terms of a reading."""
    if isinstance(reading, Lin):
        return (reading,)
    return (reading.word, reading.low, reading.high)


def _reading(reading: Reading, values: Values) -> Reading:
    return subst(reading, values) if isinstance(reading, Lin) else reading.given(values)


def _fresh(d: _Draft, stem: str) -> Iterator[str]:
    taken = {*d.counts, *d.dims, *(n for n, _ in d.readings)}
    for b in d.boxes:
        taken |= set(b.range.names) | names_of(b.range.guard)
    for w in d.wires:
        taken |= set(w.range.names)
    return (n for k in itertools.count() if (n := hidden(stem, k)) not in taken)


# -- removal -------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Embedding:
    """Per box of a family the index terms, over the names of that box and the counts, of the
    image of each copy; per hub (a node position) the open slot its new legs move to."""

    maps: tuple[tuple[Term, ...], ...]
    slots: Mapping[int, PortRef] = field(default_factory=dict)


Kept: TypeAlias = dict[int, list[tuple[int, Range, tuple[Term, ...]]]]


@dataclass(frozen=True)
class Removal:
    """``rest`` is what is left. ``tags`` names each of its boundary items: ``("slot", k)`` for
    the slots of item ``k`` at the smaller count, ``("end", k)`` for those of the diagram, items
    counted one per end. ``kept`` maps the other slots at the smaller count to boundary slots
    of the diagram."""

    rest: GeneralDiagram
    tags: tuple[tuple[str, int], ...]
    kept: Kept


def assumed_at_step(family: Family, count: str, step: int, least: int) -> Cond:
    """The conditions on the counts at ``count + step``, those at ``count``, and
    ``count >= least``; MoveError when the second do not follow from the others."""
    after = subst_cond(family.assumed, {count: var(count) + step})
    start = at_most(num(least), var(count))
    if satisfiable(after, start, negated(family.assumed)):
        raise MoveError(f"the conditions at {count} + {step} do not give those at {count}")
    return both(family.assumed, after, start)


def remove(diagram: Diagram, count: str, step: int, least: int, embedding: Embedding) -> Removal:
    """What is left of ``diagram`` at ``count + step`` without the copies of ``diagram`` at
    ``count``, for every ``count >= least``; MoveError when R1, R2, R3 or the embedding fails."""
    try:
        return _Remover(diagram, count, step, least, embedding).run()
    except (LinkError, RangeError) as exc:
        raise MoveError(str(exc)) from exc


class _Remover:
    """One :func:`remove` call. After :meth:`run`, ``draft`` is the rest by port keys, ``met`` has
    per slot of the smaller count in the rest the link, its end there and its indices, and
    ``between`` the link and the port keys of each link of the rest."""

    draft: _Draft

    def __init__(
        self, diagram: Diagram, count: str, step: int, least: int, embedding: Embedding
    ) -> None:
        self.f = f = _family(diagram)
        self.diagram = diagram
        if count not in f.counts or step < 1 or least < 0:
            raise MoveError(f"no step {step} of the count {count} from {least}")
        if count in diagram.scalar.free_symbols or diagram.parameters:
            raise MoveError(f"the scalar reads {count}, or a parameter has a value")
        self.count, self.step, self.least = count, step, least
        self.up: dict[str, Term] = {count: var(count) + step}
        self.assumed = assumed_at_step(f, count, step, least)
        self._check_words()
        self.big = [box.range.given(self.up) for box in f.boxes]
        self.blocks = [(i, w) for w in f.wires if w.kind != "link" for i in range(len(w.ends))]
        self.legs = dict(f.legs)
        self.maps = embedding.maps
        self.slots = dict(embedding.slots)
        self.met: list[tuple[int, int, Values] | None] = []
        self.between: list[tuple[int, Key, Key]] = []
        self._check_maps()

    def _check_words(self) -> None:
        """The size and base of every fixed word the same at both counts."""
        f = self.f
        inner = frozenset(f.indices)
        found: list[tuple[Term | Cond, frozenset[str]]] = [(c, frozenset()) for c in f.stated]
        found += [(b.range.guard, inner) for b in f.boxes]
        for w in f.wires:
            own = inner.union(w.range.names)
            found += [(w.range.guard, own), *((t, own) for _, terms in w.ends for t in terms)]
        for _, reading in f.readings:
            found += [(part, inner) for part in reading_parts(reading)]
        for item, bound in found:
            for word in words_of(item):
                if word.name not in bound and self.count in names_of(word.size) | names_of(
                    word.base
                ):
                    raise MoveError(f"the fixed word {word.name} changes with {self.count}")

    def _check_maps(self) -> None:
        """Images inside the range, no two copies on one image, legs over the image of their
        node."""
        if len(self.maps) != len(self.f.boxes):
            raise MoveError("one list of index terms per box is needed")
        self.images = [
            Wires("link", box.range, ((i, tuple(m)),), f"the image of {box.name}")
            for i, (box, m) in enumerate(zip(self.f.boxes, self.maps, strict=True))
        ]
        for i, box in enumerate(self.f.boxes):
            if len(self.maps[i]) != len(box.range.vars):
                raise MoveError(f"{box.name}: {len(box.range.vars)} index terms are needed")
            above = () if box.parent is None else self.maps[box.parent]
            if tuple(self.maps[i][: len(above)]) != tuple(above):
                raise MoveError(f"{box.name}: the legs do not follow the image of their node")
            own = both(self.assumed, _own(box.range))
            if satisfiable(own, negated(self.big[i].at(self.maps[i]))):
                raise MoveError(f"{box.name}: an image outside the range at {self.count} + step")
            cond, back = self.preimage(i, self.maps[i])
            if satisfiable(own, negated(both(cond, _all_equal(back, box.range.vars)))):
                raise MoveError(f"{box.name}: two copies with one image")

    def preimage(self, box: int, terms: Sequence[Term]) -> tuple[Cond, tuple[Term, ...]]:
        """When the tuple ``terms`` is an image under the map of ``box``, and of which copy."""
        cond, found = member(self.images[box], 0, terms)
        return cond, tuple(found[n] for n in self.f.boxes[box].range.names)

    def box_of(self, port: PortRef) -> int | None:
        """The box whose indices a port has."""
        return self.legs.get(port, self.f.homes[int(port.node_id)])

    def moved(self, port: PortRef, terms: Sequence[Term]) -> tuple[Term, ...]:
        """The image of the copy ``terms`` of ``port``."""
        box = self.box_of(port)
        if box is None:
            return ()
        values = self.f.boxes[box].range.bind(terms)
        return tuple(subst_term(t, values) for t in self.maps[box])

    def places(self, port: PortRef, terms: Sequence[Term]) -> tuple[list[tuple[Cond, Key]], Cond]:
        """Where the copy ``terms`` of ``port`` lies at ``count + step``: per part of the rest
        the condition and its port, and when it is an image that stays."""
        i = int(port.node_id)
        home = self.f.homes[i]
        inside = TRUE
        if home is not None:
            inside, _ = self.preimage(home, terms[: len(self.f.boxes[home].range.vars)])
        found: list[tuple[Cond, Key]] = [(negated(inside), ("new", port))]
        leg = self.legs.get(port)
        if leg is not None:
            image, _ = self.preimage(leg, terms)
            return [*found, (both(inside, negated(image)), ("hub", port))], both(inside, image)
        if self.slots.get(i) == port:
            return [*found, (inside, ("hub", port))], Cond("or")
        return found, inside

    def check_nodes(self) -> dict[int, list[PortRef]]:
        """R3 for every node and scalar, R2 for every node with new legs; those legs."""
        f = self.f
        readings = dict(f.readings)

        def same_readings(symbols: Iterable[str], values: Values, own: Cond, text: str) -> None:
            for name in sorted(set(symbols) & readings.keys()):
                if satisfiable(own, negated(_same_reading(readings[name], values))):
                    raise MoveError(f"R3: {text} reads other digits at its image")

        for i, box in enumerate(f.boxes):
            if box.copy_scalar is None:
                continue
            if i in self.legs.values():
                raise MoveError(f"{box.name}: a scalar per leg")
            values = {**self.up, **box.range.bind(self.maps[i])}
            if repr(_scalar_read(box.copy_scalar, values)) != repr(box.copy_scalar):
                raise MoveError(f"R3: the scalar of {box.name} differs at its image")
            own = both(self.assumed, _own(box.range))
            same_readings(box.copy_scalar.free_symbols, values, own, box.name)
        gained: dict[int, list[PortRef]] = {}
        for i, ((name, node), home) in enumerate(zip(f.nodes, f.homes, strict=True)):
            rng = f.range_of(home)
            own = both(self.assumed, _own(rng))
            values = dict(self.up) | (rng.bind(self.maps[home]) if home is not None else {})
            image = node_read(node, values)
            dims = [[repr(p.dim) for p in (*n.inputs, *n.outputs)] for n in (node, image)]
            phases = [None if n.phase is None else n.phase.digest() for n in (node, image)]
            if dims[0] != dims[1] or phases[0] != phases[1]:
                raise MoveError(f"R3: the phase or a dimension of {name} differs at its image")
            if node.phase is not None:
                same_readings(node.phase.free_symbols, values, own, name)
            new = []
            for port, leg in f.legs:
                if int(port.node_id) != i:
                    continue
                extra = f.boxes[leg].range.names[len(rng.vars) :]
                dim = node.legs(port.direction)[port.index].dim
                if set(extra) & set(dim.free_symbols):
                    raise MoveError(f"{name}: a leg dimension reads the index of the leg")
                terms = self.big[leg].vars
                found, _ = self.places(port, terms)
                if satisfiable(self.assumed, _own(self.big[leg]), found[1][0]):
                    new.append(port)
            if new:
                self._check_hub(i, name, node, own, rng)
                gained[i] = new
        if self.slots.keys() != gained.keys():
            raise MoveError("a slot is given for a node without new legs")
        return gained

    def _check_hub(self, i: int, name: str, node: Node, own: Cond, rng: Range) -> None:
        """R2: a Z spider whose slot is open in every copy."""
        slot = self.slots.get(i)
        if slot is None or node.generator_type is not Z_SPIDER:
            raise NeedsSlot(i, f"R2: {name} has new legs and is no Z spider with an open slot")
        if int(slot.node_id) != i or slot in self.legs or slot not in self.f.ports:
            raise MoveError(f"R2: {name}: the slot is no single port of the node")
        opened = [member(w, e, rng.vars)[0] for e, w in self.blocks if w.ends[e][0] == slot]
        if satisfiable(own, *map(negated, opened)):
            raise MoveError(f"R2: the slot of {name} is not open in every copy")

    def check_links(self) -> None:
        """R1 for every link."""
        links = [w for w in self.f.wires if w.kind == "link"]
        for i, w in enumerate(self.f.wires):
            if w.kind != "link":
                continue
            (p0, t0), (p1, t1) = w.ends
            a, b = self.moved(p0, t0), self.moved(p1, t1)
            found = []
            for big in (x.given(self.up) for x in links):
                for e in (0, 1):
                    if (big.ends[e][0], big.ends[1 - e][0]) != (p0, p1):
                        continue
                    cond, at = member(big, e, a)
                    other = [subst_term(t, at) for t in big.ends[1 - e][1]]
                    found.append(both(cond, _all_equal(other, b)))
            own = both(self.assumed, _own(w.range))
            if satisfiable(own, *map(negated, found)):
                raise LostLink(i, f"R1: the image of {w.text!r} is no link at {self.count} + step")

    def run(self) -> Removal:
        """The rest, once R1, R2 and R3 hold."""
        self.check_links()
        gained = self.check_nodes()
        blocks: list[tuple[tuple[str, int], Wires[Key]]] = []
        kept: Kept = {}
        for k, (i, w) in enumerate(self.blocks):
            found, stay = self._slot(w, i)
            blocks += [(("slot", k), x) for x in found]
            if stay:
                kept[k] = stay
        for k, (i, w) in enumerate(self.blocks):
            big = w.given(self.up)
            port, terms = big.ends[i]
            for cond, key in self.places(port, terms)[0]:
                rng = Range(big.range.vars, both(big.range.guard, cond))
                if satisfiable(self.assumed, _own(rng)):
                    blocks.append((("end", k), Wires(w.kind, rng, ((key, terms),), w.text)))
        links = []
        for i, w in enumerate(x for x in self.f.wires if x.kind == "link"):
            for link in self._link(w.given(self.up)):
                links.append(link)
                self.between.append((i, link.ends[0][0], link.ends[1][0]))
        self.draft = self._draft_of(gained, [*(w for _, w in blocks), *links])
        rest = self.draft.finish(False)
        return Removal(rest, tuple(tag for tag, _ in blocks), kept)

    def _slot(
        self, w: Wires[PortRef], i: int
    ) -> tuple[list[Wires[Key]], list[tuple[int, Range, tuple[Term, ...]]]]:
        """The open slots of end ``i`` of ``w`` at ``count``: the blocks of the rest that meet
        them, and the boundary slots of the diagram they stay."""
        port, terms = w.ends[i]
        image = self.moved(port, terms)
        inside = both(self.assumed, _own(w.range))
        guard = w.range.guard
        out: list[Wires[Key]] = []

        def block(key: Key, side: Direction, at: Sequence[Term], *conds: Cond) -> None:
            kind = "inputs" if side is Direction.INPUT else "outputs"
            rng = Range(w.range.vars, both(guard, *conds))
            out.append(Wires(kind, rng, ((key, tuple(at)),), f"slot {w.text}"))  # type: ignore[arg-type]

        if self.slots.get(int(port.node_id)) == port:
            block(("join", int(port.node_id)), _opposite(port.direction), image)
            self.met.append(None)
            return out, []
        links = (x.given(self.up) for x in self.f.wires if x.kind == "link")
        for n, big in enumerate(links):
            for e in (0, 1):
                if big.ends[e][0] != port:
                    continue
                cond, at = member(big, e, image)
                if not satisfiable(inside, cond):
                    continue
                other, far = big.ends[1 - e]
                there = tuple(subst_term(t, at) for t in far)
                found, stays = self.places(other, there)
                if satisfiable(inside, cond, stays):
                    raise MoveError(f"{big.text!r} joins two open slots at {self.count} + step")
                for part, key in found:
                    if satisfiable(inside, cond, part):
                        block(key, other.direction, there, cond, part)
                        self.met.append((n, e, at))
        stay = []
        for k, (e, x) in enumerate(self.blocks):
            big = x.given(self.up)
            if big.ends[e][0] != port:
                continue
            cond, at = member(big, e, image)
            if satisfiable(inside, cond):
                rng = Range(w.range.vars, both(guard, cond))
                stay.append((k, rng, tuple(at[n] for n in big.range.names)))
        return out, stay

    def _link(self, big: Wires[PortRef]) -> list[Wires[Key]]:
        """The copies of a link at ``count + step`` between two parts of the rest."""
        out: list[Wires[Key]] = []
        (p0, t0), (p1, t1) = big.ends
        for (c0, k0), (c1, k1) in itertools.product(self.places(p0, t0)[0], self.places(p1, t1)[0]):
            rng = Range(big.range.vars, both(big.range.guard, c0, c1))
            if satisfiable(self.assumed, _own(rng)):
                out.append(Wires("link", rng, ((k0, t0), (k1, t1)), big.text))
        return out

    def _draft_of(self, gained: Mapping[int, list[PortRef]], wires: list[Wires[Key]]) -> _Draft:
        """The new copies of each node, and a phaseless spider per copy of a node with new legs."""
        f = self.f
        boxes: list[Box] = []

        def boxed(name: str, rng: Range, parent: int | None, scalar: Scalar | None = None) -> int:
            boxes.append(Box(name, rng, parent, scalar))
            return len(boxes) - 1

        homes: dict[int, int] = {}
        leg_boxes = set(self.legs.values())
        if shared := sorted(leg_boxes & {h for h in f.homes if h is not None}):
            raise MoveError(f"box {f.boxes[shared[0]].name!r} holds nodes and repeats legs")
        inner: dict[int, tuple[Cond, Cond]] = {}
        for i, box in enumerate(f.boxes):
            if i in leg_boxes:
                continue
            cond, _ = self.preimage(i, self.big[i].vars)
            inner[i] = cond, negated(cond)
            rng = Range(self.big[i].vars, both(self.big[i].guard, negated(cond)))
            homes[i] = boxed(box.name, rng, None, _scalar_read(box.copy_scalar, self.up))
        pieces: list[_Piece] = []
        for i, ((name, node), home) in enumerate(zip(f.nodes, f.homes, strict=True)):
            up = node_read(node, self.up)
            if home is not None:
                ports = []
                for port in f.ports:
                    if int(port.node_id) != i:
                        continue
                    leg = self.legs.get(port)
                    at = None
                    if leg is not None:
                        away = self.places(port, self.big[leg].vars)[0][0][0]
                        rng = Range(self.big[leg].vars, both(self.big[leg].guard, away))
                        at = boxed(f.boxes[leg].name, rng, homes[home])
                    dim = up.legs(port.direction)[port.index].dim
                    ports.append(_Port(("new", port), port.direction, dim, at))
                pieces.append(_Piece(name, up, homes[home], ports))
            if i not in gained:
                continue
            slot = self.slots[i]
            dim = up.legs(slot.direction)[slot.index].dim
            here = None
            if home is not None:
                rng = Range(self.big[home].vars, both(self.big[home].guard, inner[home][0]))
                here = boxed(f"{f.boxes[home].name}_old", rng, None)
            ports = [
                _Port(("join", i), _opposite(slot.direction), dim),
                _Port(("hub", slot), slot.direction, dim),
            ]
            for port in gained[i]:
                leg = self.legs[port]
                extra = self.places(port, self.big[leg].vars)[0][1][0]
                rng = Range(self.big[leg].vars, both(self.big[leg].guard, extra))
                at = boxed(f"{f.boxes[leg].name}_new", rng, here)
                dim = up.legs(port.direction)[port.index].dim
                ports.append(_Port(("hub", port), port.direction, dim, at))
            pieces.append(_Piece(f"{name}_hub", replace(up, phase=None), here, ports))
        readings = tuple((n, _reading(r, self.up)) for n, r in f.readings)
        stated = tuple(c for c in conjuncts(self.assumed) if c not in conjuncts(plain_least(f)))
        return _Draft(f.counts, f.dims, stated, pieces, boxes, wires, readings, Scalar.one())


def plain_least(f: Family) -> Cond:
    """Counts at least 0 and dimensions at least 1."""
    least = [at_most(num(0), var(n)) for n in f.counts]
    return both(*least, *(at_most(num(1), var(n)) for n in f.dims))


def _opposite(side: Direction) -> Direction:
    return Direction.INPUT if side is Direction.OUTPUT else Direction.OUTPUT


def _same_reading(reading: Reading, values: Values) -> Cond:
    """``reading`` has the same value after ``values``."""
    now = _reading(reading, values)
    if isinstance(reading, Lin) or isinstance(now, Lin):
        assert isinstance(reading, Lin) and isinstance(now, Lin)
        return equal(reading, now)
    at = var("position'")
    outside = below(at, num(0)), below(reading.high, reading.low + at)
    digits = equal(reading.word.digit(reading.low + at), now.word.digit(now.low + at))
    return both(
        equal(reading.high - reading.low, now.high - now.low),
        equal(reading.word.base, now.word.base),
        either(*outside, digits),
    )


# -- boundary blocks of two diagrams -------------------------------------------------------------


def blocks_of(diagram: Diagram) -> list[Wires[PortRef]]:
    """The boundary items, in order, one per end."""
    d = _draft(diagram)
    return [w for w in d.wires if w.kind != "link"]  # type: ignore[misc]


def aligned(left: Diagram, right: Diagram) -> GeneralDiagram:
    """``right`` with each boundary item over the index names and in the words of the guard of
    the item of ``left`` in its place; MoveError when two are not over the same tuples."""
    a, b = _draft(left), _draft(right)
    if (a.counts, a.dims) != (b.counts, b.dims) or (
        satisfiable(a.assumed, negated(b.assumed)) or satisfiable(b.assumed, negated(a.assumed))
    ):
        raise MoveError("the two sides have different counts or conditions")
    items = [w for w in a.wires if w.kind != "link"]
    mine = [w for w in b.wires if w.kind != "link"]
    if len(items) != len(mine):
        raise MoveError(f"{len(items)} against {len(mine)} boundary items")
    out: list[Wires[Key]] = [w for w in b.wires if w.kind == "link"]
    for x, y in zip(items, mine, strict=True):
        new = _renamed_to(x, y, a.assumed)
        if _slot_dim(a, x) != _slot_dim(b, new):
            raise MoveError(f"{x.text!r} and {y.text!r} have different dimensions")
        out.append(new)
    b.wires = out
    b.stated = a.stated
    return b.finish(False)


def _slot_dim(d: _Draft, w: Wires[Key]) -> str:
    """The dimension at the end of a boundary item, over the indices of the item."""
    port, terms = w.ends[0]
    assert isinstance(port, PortRef)
    piece = d.pieces[int(port.node_id)]
    own = next(p.box for p in piece.ports if p.key == port)
    box = piece.home if own is None else own
    names = () if box is None else d.boxes[box].range.names
    node = node_read(piece.node, dict(zip(names, terms, strict=True)))
    return repr(node.legs(port.direction)[port.index].dim)


def _renamed_to(x: Wires[Key], y: Wires[Key], assumed: Cond) -> Wires[Key]:
    """``y`` over the names and guard of ``x``."""
    if x.kind != y.kind or len(x.range.vars) != len(y.range.vars):
        raise MoveError(f"{x.text!r} and {y.text!r} are different items")
    values: dict[str, Term] = {}
    for u, v in zip(x.range.vars, y.range.vars, strict=True):
        if isinstance(u, Word) != isinstance(v, Word):
            raise MoveError(f"{x.text!r} and {y.text!r} have different indices")
        values[str(v.name)] = u
    guard = subst_cond(y.range.guard, values)
    for u, v in zip(x.range.vars, y.range.vars, strict=True):
        if isinstance(u, Word) and isinstance(v, Word):
            same = both(equal(u.size, subst(v.size, values)), equal(u.base, subst(v.base, values)))
            if satisfiable(assumed, negated(same)) and satisfiable(
                assumed, _own(x.range), negated(same)
            ):
                raise MoveError(f"{x.text!r} and {y.text!r} have words of different sizes")
    if satisfiable(assumed, _own(x.range), negated(guard)) or satisfiable(
        assumed, _own(Range(x.range.vars, guard)), negated(x.range.guard)
    ):
        raise MoveError(f"{x.text!r} and {y.text!r} are over different tuples")
    ends = tuple((k, tuple(subst_term(t, values) for t in terms)) for k, terms in y.ends)
    return Wires(y.kind, x.range, ends, y.text)


def same_kept(left: Removal, right: Removal, assumed: Cond) -> None:
    """MoveError unless both removals keep the same slots in the same places."""
    if left.kept.keys() != right.kept.keys():
        raise MoveError("the two sides keep different slots")
    for key, here in left.kept.items():
        there = right.kept[key]
        if [x[0] for x in here] != [x[0] for x in there]:
            raise MoveError("the two sides keep different slots")
        for (_, r, terms), (_, q, others) in zip(here, there, strict=True):
            values = dict(zip(q.names, r.vars, strict=True))
            guard = subst_cond(q.guard, values)
            moved = [subst_term(t, values) for t in others]
            if satisfiable(assumed, _own(r), negated(both(guard, _all_equal(terms, moved)))) or (
                satisfiable(assumed, _own(Range(r.vars, guard)), negated(r.guard))
            ):
                raise MoveError("the two sides keep a slot in different places")


__all__ = [
    "Embedding",
    "LostLink",
    "MoveError",
    "NeedsSlot",
    "Removal",
    "aligned",
    "assumed_at_step",
    "blocks_of",
    "plain_least",
    "remove",
    "same_kept",
    "tidy",
]
