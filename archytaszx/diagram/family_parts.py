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

"""Pieces of a diagram with general boxes: links cut open, the nodes of one part, the nodes of
one copy, one case of a condition, and the plain diagram once no index is left."""

from __future__ import annotations

import itertools
from collections.abc import Mapping, Sequence
from dataclasses import replace
from typing import Literal, TypeAlias

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.family_moves import (
    Key,
    MoveError,
    _all_equal,
    _Draft,
    _draft,
    _family,
    _own,
    _Piece,
    _Port,
    _with_values,
    _without,
    reading_parts,
)
from archytaszx.diagram.general import (
    Box,
    Family,
    GeneralDiagram,
    Reading,
    _scalar_read,
    node_read,
)
from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import LinkError, Range, Wires, member
from archytaszx.diagram.ranges import (
    MARK,
    TRUE,
    Cond,
    Lin,
    RangeError,
    Term,
    Undecided,
    Word,
    below,
    both,
    conjuncts,
    equal,
    hidden,
    names_of,
    negated,
    num,
    satisfiable,
    shortened,
    subst,
    subst_cond,
    subst_term,
    var,
)

Places: TypeAlias = Mapping[int, tuple[Term, ...]]


def _kind(port: PortRef) -> Literal["inputs", "outputs"]:
    return "inputs" if port.direction is Direction.INPUT else "outputs"


def cut_links(diagram: Diagram, links: Sequence[tuple[int, bool]]) -> GeneralDiagram:
    """``diagram`` without the links at these positions among its wires, both ends of each open:
    two more boundary items per link over its range, the second end first when marked."""
    f = _family(diagram)
    if len({i for i, _ in links}) != len(links):
        raise MoveError("a link is cut twice")
    wires = [w for i, w in enumerate(f.wires) if i not in {j for j, _ in links}]
    for i, turned in links:
        if not 0 <= i < len(f.wires) or f.wires[i].kind != "link":
            raise MoveError("no link at this position")
        w = f.wires[i]
        for port, terms in reversed(w.ends) if turned else w.ends:
            wires.append(Wires(_kind(port), w.range, ((port, terms),), f"cut {w.text}"))
    return GeneralDiagram(replace(f, wires=tuple(wires)), diagram.scalar, diagram.parameters)


def part(diagram: Diagram, nodes: frozenset[int]) -> tuple[GeneralDiagram, tuple[int, ...]]:
    """The nodes at these positions with their wires, scalar 1, and the positions of their
    boundary items; MoveError when a link leaves them."""
    d = _draft(diagram)
    inside = {p.key for i, piece in enumerate(d.pieces) if i in nodes for p in piece.ports}
    homes = {piece.home for piece in d.pieces}
    if any(b.copy_scalar is not None and i not in homes for i, b in enumerate(d.boxes)):
        raise MoveError("a scalar on a box without nodes")
    mine = {d.pieces[i].home for i in nodes}
    for i, b in enumerate(d.boxes):
        shared = i in {p.home for j, p in enumerate(d.pieces) if j not in nodes}
        if b.copy_scalar is not None and (
            i not in mine
            or (shared and min(j for j, p in enumerate(d.pieces) if p.home == i) not in nodes)
        ):
            d.boxes[i] = replace(b, copy_scalar=None)
    wires, tags = [], []
    at = 0
    for w in d.wires:
        held = {key in inside for key, _ in w.ends}
        if len(held) != 1:
            raise MoveError(f"{w.text!r} joins two parts")
        if held == {True}:
            wires.append(w)
            if w.kind != "link":
                tags.append(at)
        at += w.kind != "link"
    d.pieces = [p for i, p in enumerate(d.pieces) if i in nodes]
    d.wires = wires
    d.scalar = Scalar.one()
    return d.finish(False), tuple(tags)


def join_items(diagram: Diagram, groups: Sequence[Sequence[int]]) -> GeneralDiagram:
    """``diagram`` with each group of boundary items, all without indices and at one port, as
    one item without a condition in the place of the first."""
    d = _draft(diagram)
    places = [i for i, w in enumerate(d.wires) if w.kind != "link"]
    drop = set[int]()
    for group in groups:
        at = [places[k] for k in group]
        items = [d.wires[i] for i in at]
        if len(set(at)) != len(at) or drop & set(at) or len({w.ends for w in items}) != 1:
            raise MoveError("the items are not at one port")
        if any(w.range.vars or w.ends[0][1] for w in items):
            raise MoveError("an item with indices")
        d.wires[at[0]] = replace(items[0], range=Range())
        drop |= set(at[1:])
    d.wires = [w for i, w in enumerate(d.wires) if i not in drop]
    return d.finish()


def with_wires(diagram: Diagram, items: Sequence[int]) -> GeneralDiagram:
    """``diagram`` with a phaseless spider of one input and one output, the identity, on every
    slot of these boundary items."""
    d = _draft(diagram)
    f = _family(diagram)
    places = [i for i, w in enumerate(d.wires) if w.kind != "link"]
    for n, k in enumerate(items):
        w = d.wires[places[k]]
        port, terms = w.ends[0]
        assert isinstance(port, PortRef)
        rng = f.ports[port]
        node = node_read(f.nodes[int(port.node_id)][1], rng.bind(terms) if terms else {})
        dim = node.legs(port.direction)[port.index].dim
        held = Diagram()
        new = held.nodes[held.add_node(Z_SPIDER, [dim], [dim])]
        home = None
        if w.range.vars or w.range.guard != TRUE:
            d.boxes.append(Box(f"wire{n}", w.range))
            home = len(d.boxes) - 1
        near, far = Direction.INPUT, Direction.OUTPUT
        if port.direction is Direction.OUTPUT:
            near, far = far, near
        ports = [_Port(("wire", n, s), s, dim) for s in (Direction.INPUT, Direction.OUTPUT)]
        d.pieces.append(_Piece(f"wire{n}", new, home, ports))
        own = w.range.vars
        d.wires[places[k]] = Wires(w.kind, w.range, ((("wire", n, near), own),), w.text)
        ends: tuple[tuple[Key, tuple[Term, ...]], ...] = ((("wire", n, far), own), (port, terms))
        d.wires.append(Wires("link", w.range, ends, f"wire {w.text}"))
    return d.finish()


def without_identities(diagram: Diagram, nodes: Sequence[int]) -> GeneralDiagram:
    """``diagram`` without the nodes at these positions, each a phaseless Z spider of one input
    and one output between two links: the two links joined to one."""
    d = _draft(diagram)
    if len(set(nodes)) != len(nodes):
        raise MoveError("a node is taken out twice")
    for i in nodes:
        if not 0 <= i < len(d.pieces):
            raise MoveError("no node at this position")
        piece = d.pieces[i]
        node = piece.node
        if (
            node.generator_type is not Z_SPIDER
            or node.phase is not None
            or [p.direction for p in piece.ports] != [Direction.INPUT, Direction.OUTPUT]
            or any(p.box is not None for p in piece.ports)
            or repr(node.inputs[0].dim) != repr(node.outputs[0].dim)
        ):
            raise MoveError(f"{piece.name} is no identity spider")
        if piece.home is not None and d.boxes[piece.home].copy_scalar is not None:
            raise MoveError(f"{piece.name}: a scalar on its box")
        keys = [p.key for p in piece.ports]
        met: tuple[list[tuple[Wires[Key], int]], list[tuple[Wires[Key], int]]] = ([], [])
        rest = []
        for w in d.wires:
            at = [
                (side, e) for e, (k, _) in enumerate(w.ends) for side in (0, 1) if k == keys[side]
            ]
            if not at:
                rest.append(w)
            elif w.kind != "link" or len(at) > 1:
                raise MoveError(f"{piece.name}: {w.text!r} is no link to another node")
            else:
                met[at[0][0]].append((w, at[0][1]))
        d.wires = rest + [_joined(d.assumed, *x, *y) for x in met[0] for y in met[1]]
        d.wires = [w for w in d.wires if satisfiable(d.assumed, w.range.at(w.range.vars))]
    d.pieces = [p for i, p in enumerate(d.pieces) if i not in set(nodes)]
    return d.finish()


def straightened(diagram: Diagram, nodes: Sequence[int]) -> GeneralDiagram:
    """``diagram`` with the nodes at these positions, each an X spider without a phase, of one
    input and one output of one dimension, written as Z spiders."""
    d = _draft(diagram)
    if len(set(nodes)) != len(nodes):
        raise MoveError("a node is written anew twice")
    for i in nodes:
        if not 0 <= i < len(d.pieces):
            raise MoveError("no node at this position")
        piece = d.pieces[i]
        if (
            piece.node.generator_type is not X_SPIDER
            or piece.node.phase is not None
            or [p.direction for p in piece.ports] != [Direction.INPUT, Direction.OUTPUT]
            or any(p.box is not None for p in piece.ports)
            or repr(piece.ports[0].dim) != repr(piece.ports[1].dim)
        ):
            raise MoveError(f"{piece.name} is no X spider that is a wire")
        piece.node = replace(piece.node, generator_type=Z_SPIDER)
    return d.finish()


def without_ends(diagram: Diagram, nodes: Sequence[int]) -> GeneralDiagram:
    """``diagram`` without the nodes at these positions, each an identity spider without indices
    between one boundary item and one link, which gives the item its other end."""
    d = _draft(diagram)
    for i in nodes:
        piece = d.pieces[i]
        keys = {p.key for p in piece.ports}
        met = [w for w in d.wires if any(k in keys for k, _ in w.ends)]
        if (
            piece.node.generator_type is not Z_SPIDER
            or piece.node.phase is not None
            or piece.home is not None
            or [p.direction for p in piece.ports] != [Direction.INPUT, Direction.OUTPUT]
            or any(p.box is not None for p in piece.ports)
            or repr(piece.node.inputs[0].dim) != repr(piece.node.outputs[0].dim)
            or sorted(len(w.ends) for w in met) != [1, 2]
            or any(w.range != Range() for w in met)
        ):
            raise MoveError(f"{piece.name} is no identity spider at one boundary item")
        item, link = sorted(met, key=lambda w: len(w.ends))
        end = next(e for e in link.ends if e[0] not in keys)
        d.wires = [replace(w, ends=(end,)) if w is item else w for w in d.wires if w is not link]
    d.pieces = [p for i, p in enumerate(d.pieces) if i not in set(nodes)]
    return d.finish()


def _joined(assumed: Cond, x: Wires[Key], i: int, y: Wires[Key], j: int) -> Wires[Key]:
    """The links ``x`` and ``y`` as one where their ends ``i`` and ``j`` are the same copy: over
    the indices of both, of ``y`` alone when two words are not compared, or none when one of the
    two has none and the other is indexed by the copy."""
    for (one, a), (all_, b) in (((x, i), (y, j)), ((y, j), (x, i))):
        words = any(isinstance(v, Word) for v in all_.range.vars)
        if not words or one.range.vars or all_.ends[b][1] != all_.range.vars:
            continue
        at = all_.range.bind(one.ends[a][1])
        other, terms = all_.ends[1 - b]
        ends = one.ends[1 - a], (other, tuple(subst_term(t, at) for t in terms))
        guard = both(one.range.guard, all_.range.at(one.ends[a][1]))
        text = f"{x.text}; {y.text}"
        return Wires("link", Range((), guard), ends if one is x else ends[::-1], text)
    taken = {*x.range.names, *y.range.names, *names_of(x.range.guard), *names_of(y.range.guard)}
    fresh = (n for k in itertools.count() if (n := hidden("joined", k)) not in taken)
    values: dict[str, Term] = {}
    for v in y.range.vars:
        new = next(fresh) if v.name in x.range.names else str(v.name)
        if isinstance(v, Word):
            values[str(v.name)] = Word(new, subst(v.size, values), subst(v.base, values))
        else:
            values[str(v.name)] = var(new)
    far = [subst_term(t, values) for t in y.ends[j][1]]
    other, terms = y.ends[1 - j]
    last = (other, tuple(subst_term(t, values) for t in terms))
    text, own = f"{x.text}; {y.text}", subst_cond(y.range.guard, values)
    try:
        same = both(*(equal(a, b) for a, b in zip(x.ends[i][1], far, strict=True)))
    except Undecided:
        same, at = member(x, i, far)
        at = {n: shortened(t) for n, t in at.items()}
        first = (x.ends[1 - i][0], tuple(subst_term(t, at) for t in x.ends[1 - i][1]))
        return Wires("link", Range(tuple(values.values()), both(own, same)), (first, last), text)
    guard = both(x.range.guard, own, same)
    ends = (x.ends[1 - i], last)
    return Wires("link", Range((*x.range.vars, *values.values()), guard), ends, text)


def as_family(diagram: Diagram, like: Diagram) -> GeneralDiagram:
    """The plain ``diagram``, without boxes, as a family with the counts and conditions of
    ``like``."""
    f = _family(like)
    if diagram.family is not None or diagram.bang_boxes:
        raise MoveError("the plain side has boxes")
    if diagram.parameters or diagram.divisors:
        raise MoveError("a parameter with a value, or a divisor")
    place = {n: NodeId(i) for i, n in enumerate(diagram.nodes)}

    def end(ref: PortRef) -> tuple[PortRef, tuple[Term, ...]]:
        return replace(ref, node_id=place[ref.node_id]), ()

    wires: list[Wires[PortRef]] = [
        Wires(_kind(ref), Range(), (end(ref),), f"boundary slot {k}")
        for refs in (diagram.boundary_inputs, diagram.boundary_outputs)
        for k, ref in enumerate(refs)
    ]
    wires += [Wires("link", Range(), (end(w.a), end(w.b)), "wire") for w in diagram.sorted_wires()]
    nodes = tuple((f"n{i}", replace(diagram.nodes[n], id=NodeId(i))) for n, i in place.items())
    family = Family(
        f.counts, f.dims, f.stated, nodes, (), (None,) * len(nodes), (), tuple(wires), ()
    )
    return GeneralDiagram(family, diagram.scalar, {})


def with_condition(diagram: Diagram, cond: Cond) -> GeneralDiagram:
    """``diagram`` with one more stated condition."""
    f = _family(diagram)
    family = replace(f, stated=(*f.stated, *conjuncts(cond)))
    return GeneralDiagram(family, diagram.scalar, diagram.parameters)


def names_in(diagram: Diagram) -> frozenset[str]:
    """Every name the family, its phases or its scalars use."""
    f = _family(diagram)
    out = {*f.counts, *f.dims, *f.indices, *diagram.scalar.free_symbols}
    for name, reading in f.readings:
        out = out.union({name}, *map(names_of, reading_parts(reading)))
    for cond in (*f.stated, *(w.range.guard for w in f.wires), *(b.range.guard for b in f.boxes)):
        out |= names_of(cond)
    for w in f.wires:
        out |= set(w.range.names)
        for _, terms in w.ends:
            out = out.union(*map(names_of, terms))
    for _, node in f.nodes:
        out |= set() if node.phase is None else node.phase.free_symbols
        out = out.union(*(leg.dim.free_symbols for leg in (*node.inputs, *node.outputs)))
    for b in f.boxes:
        out |= set() if b.copy_scalar is None else b.copy_scalar.free_symbols
    return frozenset(out)


def with_used_dims(*sides: Diagram) -> tuple[GeneralDiagram, ...]:
    """``sides`` without the family dimensions that none of them uses."""
    held = [(_family(d), d) for d in sides]
    used = frozenset[str]().union(
        *(names_in(GeneralDiagram(replace(f, dims=()), d.scalar, d.parameters)) for f, d in held)
    )
    return tuple(
        GeneralDiagram(
            replace(f, dims=tuple(n for n in f.dims if n in used)), d.scalar, d.parameters
        )
        for f, d in held
    )


def one_copy(
    diagram: Diagram, index: Range, places: Places, names: Sequence[str]
) -> tuple[GeneralDiagram, tuple[tuple[Term, ...], ...]]:
    """The nodes whose place is the tuple ``names`` of ``index``, scalar 1, and the place of the
    end of each boundary item. ``places`` gives per home box the place of a copy; MoveError when
    a place is outside ``index`` or a link joins two places."""
    return _copied(diagram, index, places, names)[:2]


Fixed: TypeAlias = Sequence[Mapping[str, Term]]


def copy_values(
    diagram: Diagram, index: Range, places: Places, names: Sequence[str]
) -> tuple[Fixed, Fixed]:
    """The indices that :func:`one_copy` replaces, with their values, per box and per wire."""
    return _copied(diagram, index, places, names)[2:]


def _copied(
    diagram: Diagram, index: Range, places: Places, names: Sequence[str]
) -> tuple[GeneralDiagram, tuple[tuple[Term, ...], ...], Fixed, Fixed]:
    """:func:`one_copy` and :func:`copy_values`."""
    d = _draft(diagram)
    f = _family(diagram)
    assumed = d.assumed
    if len(names) != len(index.vars) or len(set(names)) != len(names):
        raise MoveError("one name for each index of a copy is needed")
    made = hidden("copy", 0)[:-1]
    if set(names) & names_in(diagram) or any(MARK in n and not n.startswith(made) for n in names):
        raise MoveError("the names of the copy are not fresh")
    tuple_: list[Term] = []
    values: dict[str, Term] = {}
    for v, name in zip(index.vars, names, strict=True):
        new: Term = var(name)
        if isinstance(v, Word):
            held = subst_term(v, values)
            assert isinstance(held, Word)
            new = Word(name, held.size, held.base)
        values[str(v.name)] = new
        tuple_.append(new)
    homes = {p.home for p in d.pieces}
    if None in homes or homes != set(places):
        raise MoveError("a place is needed for every node")
    for i, b in enumerate(d.boxes):
        if b.copy_scalar is not None and i not in homes:
            raise MoveError("a scalar on a box without nodes")
    box_of = {}
    for piece in d.pieces:
        for port in piece.ports:
            box_of[port.key] = piece.home

    def place(end: tuple[Key, tuple[Term, ...]]) -> tuple[Term, ...]:
        home = box_of[end[0]]
        assert home is not None
        rng = f.boxes[home].range
        at = rng.bind(end[1][: len(rng.vars)])
        return tuple(subst_term(t, at) for t in places[home])

    def pinned(rng: Range, at: Sequence[Term]) -> tuple[dict[str, Term], Cond]:
        """The indices of ``rng`` that the place ``at`` fixes, and the other equations."""
        gone: dict[str, Term] = {}
        rest = []
        for term, goal in zip(at, tuple_, strict=True):
            name = term.name
            if (
                name
                and name in rng.names
                and name not in gone
                and not (isinstance(term, Word) and term.steps)
            ):
                gone[name] = goal
            elif isinstance(term, Word) or isinstance(goal, Word):
                raise MoveError("a place that is no bare word")
            else:
                rest.append(equal(term, goal))
        return gone, subst_cond(both(*rest), gone)

    def solved(w: Wires[Key], at: tuple[Term, ...]) -> tuple[dict[str, Term], Cond]:
        """The one tuple of ``w`` with the place ``at`` and when there is one, else as
        ``pinned``."""
        placed = Wires(w.kind, w.range, ((None, at),), w.text)
        try:
            cond, back = member(placed, 0, at)
            same = [equal(back[str(v.name)], v) for v in w.range.vars]
            if not satisfiable(assumed, _own(w.range), negated(both(cond, *same))):
                cond, back = member(placed, 0, tuple_)
                return back, subst_cond(cond, {})
        except (LinkError, RangeError):
            pass
        return pinned(w.range, at)

    order = [b.range.names for b in d.boxes]
    gone: list[dict[str, Term]] = []
    extra: list[Cond] = []
    for i, b in enumerate(d.boxes):
        if i in homes:
            if satisfiable(assumed, _own(b.range), negated(index.at(places[i]))):
                raise MoveError(f"{b.name}: a copy without a place")
            fixed, rest = pinned(b.range, places[i])
        elif b.parent is not None:
            fixed, rest = dict(gone[b.parent]), extra[b.parent]
        else:
            fixed, rest = {}, TRUE
        gone.append(fixed)
        extra.append(rest)
        rng, _ = _without(b.range, {}, fixed)
        outer = () if b.parent is None else d.boxes[b.parent].range.vars
        parent = b.parent if rng.vars[: len(outer)] == outer else None
        d.boxes[i] = replace(b, range=Range(rng.vars, both(rng.guard, rest)), parent=parent)
    wires: list[Wires[Key]] = []
    ends: list[tuple[Term, ...]] = []
    per_wire: list[dict[str, Term]] = []
    for w in d.wires:
        first = place(w.ends[0])
        if w.kind == "link":
            if satisfiable(assumed, _own(w.range), negated(_all_equal(first, place(w.ends[1])))):
                raise MoveError(f"{w.text!r} joins two places")
        else:
            ends.append(first)
        fixed, rest = solved(w, first)
        per_wire.append(fixed)
        rng, _ = _without(w.range, {}, fixed)
        at = tuple((k, tuple(subst_term(t, fixed) for t in terms)) for k, terms in w.ends)
        wires.append(Wires(w.kind, Range(rng.vars, both(rng.guard, rest)), at, w.text))
    d.wires = wires
    d.scalar = Scalar.one()
    d.counts += tuple(n for n, v in zip(names, index.vars, strict=True) if isinstance(v, Lin))
    inside = subst_cond(index.at(tuple_), {})
    if any(isinstance(t, Lin) and satisfiable(assumed, inside, below(t, num(0))) for t in tuple_):
        raise MoveError("an index of the copies can be negative")
    d.stated += conjuncts(inside)
    d.stated = tuple(c for c in d.stated if c != TRUE)
    alive = [True] * len(d.boxes)
    return _with_values(d, order, gone, alive).finish(False), tuple(ends), gone, per_wire


def plain_pair(left: Diagram, right: Diagram) -> tuple[Diagram, Diagram]:
    """Both diagrams without families once no index and no condition is left, a digit that a
    phase reads named by what it reads, alike on both sides."""
    known: list[Reading] = []

    def symbol(reading: Reading, assumed: Cond) -> str:
        if isinstance(reading, Lin) and satisfiable(assumed, below(reading, num(0))):
            raise MoveError("a phase reads a number that can be negative")
        if reading not in known:
            known.append(reading)
        return hidden("digits", known.index(reading))

    def plain(diagram: Diagram) -> Diagram:
        f = _family(diagram)
        if f.boxes or any(w.range != Range() for w in f.wires) or diagram.parameters:
            raise MoveError("an index or a condition is left")
        read = {n: var(symbol(r, f.assumed)) for n, r in f.readings}
        nodes = tuple((name, node_read(node, read)) for name, node in f.nodes)
        family = replace(f, nodes=nodes, readings=(), stated=())
        out, _ = Family.expand(family)
        scalar = _scalar_read(diagram.scalar, read)
        assert scalar is not None
        out.set_scalar(scalar)
        return out

    return plain(left), plain(right)


__all__ = [
    "Places",
    "_Draft",
    "as_family",
    "cut_links",
    "join_items",
    "names_in",
    "one_copy",
    "part",
    "plain_pair",
    "straightened",
    "with_condition",
    "with_wires",
    "without_identities",
]
