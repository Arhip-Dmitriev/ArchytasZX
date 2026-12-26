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

"""The doubled diagram of a diagram with general boxes and discards, and the counts without one.

:func:`doubled` keeps every box and puts the conjugate of each node next to it; a discard becomes
a phase-free Z spider that joins the two copies of its wire. Conjugation is that of
:mod:`archytaszx.diagram.mixed`: ``F`` turns into three ``F`` in a row. Boundary items: the outputs,
their copies, the inputs, their copies.
"""

from __future__ import annotations

from dataclasses import replace

from archytaszx.diagram.family_moves import Key, MoveError, _draft, _family, _Piece, _Port
from archytaszx.diagram.general import GeneralDiagram
from archytaszx.diagram.generators import DISCARD, FOURIER_BOX, PAIR_PHASE, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.mixed import conj_node_phase
from archytaszx.diagram.ranges import (
    FALSE,
    TRUE,
    Cond,
    Word,
    at_most,
    below,
    both,
    conjuncts,
    either,
    names_of,
    negated,
    num,
    satisfiable,
)


def _spider(piece: _Piece, port: _Port) -> _Piece:
    """The spider in place of a discard, its second leg the copy of the first."""
    if port.box is not None:
        raise MoveError("a discard whose leg has a range of its own")
    held = Diagram()
    legs = [port.dim, port.dim]
    ins, outs = (legs, []) if port.direction is Direction.INPUT else ([], legs)
    node = held.nodes[held.add_node(Z_SPIDER, ins, outs)]
    return replace(piece, node=node, ports=[port, replace(port, key=("conj", port.key))])


def _conjugate(piece: _Piece) -> tuple[list[_Piece], list[Wires[Key]]]:
    """The nodes of the conjugate of ``piece``, and the links among them over no range."""
    ports = [replace(p, key=("conj", p.key)) for p in piece.ports]
    name = f"{piece.name}_conj"
    if piece.node.generator_type != FOURIER_BOX:
        phase = conj_node_phase(piece.node)
        return [replace(piece, name=name, node=replace(piece.node, phase=phase), ports=ports)], []
    (first,) = (p for p in ports if p.direction is Direction.INPUT)
    (last,) = (p for p in ports if p.direction is Direction.OUTPUT)
    nodes, links = [], []
    before = first
    for k in range(3):
        after = last if k == 2 else replace(last, key=("fourier", k, last.key))
        nodes.append(replace(piece, name=f"{name}{k}", ports=[before, after]))
        if k < 2:
            before = replace(first, key=("fourier", k, first.key))
            links.append(Wires[Key]("link", Range(), ((after.key, ()), (before.key, ())), name))
    return nodes, links


def doubled(diagram: Diagram) -> GeneralDiagram:
    """``diagram`` next to its conjugate, joined at the discards."""
    d = _draft(diagram)
    if any(p.node.generator_type == PAIR_PHASE for p in d.pieces):
        raise MoveError("a pair phase next to a discard")
    copies: list[_Piece] = []
    links: list[Wires[Key]] = []
    for i, piece in enumerate(d.pieces):
        if piece.node.generator_type == DISCARD:
            (port,) = piece.ports
            d.pieces[i] = _spider(piece, port)
            continue
        nodes, inside = _conjugate(piece)
        copies += nodes
        rng = Range() if piece.home is None else d.boxes[piece.home].range
        links += [
            replace(w, range=rng, ends=tuple((key, rng.vars) for key, _ in w.ends)) for w in inside
        ]
    d.pieces += copies
    sides: dict[str, list[Wires[Key]]] = {"link": [], "outputs": [], "inputs": []}
    for conj in (False, True):
        for w in d.wires:
            if conj:
                w = replace(w, ends=tuple((("conj", key), terms) for key, terms in w.ends))
            sides[w.kind].append(w)
    d.wires = [*sides["link"], *links, *sides["outputs"], *sides["inputs"]]
    d.boxes = [
        b
        if b.copy_scalar is None
        else replace(b, copy_scalar=b.copy_scalar * b.copy_scalar.conjugate())
        for b in d.boxes
    ]
    d.scalar = d.scalar * d.scalar.conjugate()
    return d.finish()


def _empty(rng: Range) -> Cond:
    """The condition on the counts under which ``rng`` has no value; MoveError for a range that is
    no product of ``0 <= j < n`` and words."""
    left = [c for c in conjuncts(rng.guard) if c != TRUE]
    out = []
    names = set(rng.names)
    for v in rng.vars:
        if isinstance(v, Word):
            if not v.base.is_number or v.base.const < 1 or names_of(v.size) & names:
                raise MoveError("a discard over words that are not of one size")
            out.append(below(v.size, num(0)))
            continue
        mine = [c for c in left if v.name in names_of(c)]
        left = [c for c in left if c not in mine]
        tops = [v - c.term for c in mine if c != at_most(num(0), v) and c.kind == "le"]
        if len(mine) != 2 or len(tops) != 1 or names_of(tops[0]) & names:
            raise MoveError("a discard over a range that is not 0 <= j < n")
        out.append(below(tops[0], num(0)))
    if any(names_of(c) & names for c in left):
        raise MoveError("a discard over a range with a condition on its indices")
    return either(*out, *(negated(c) for c in left))


def without_discard(*sides: Diagram) -> Cond:
    """The condition on the counts under which no side has a discard."""
    out = []
    for d in sides:
        f = _family(d)
        for (_, node), home in zip(f.nodes, f.homes, strict=True):
            if node.generator_type == DISCARD:
                out.append(FALSE if home is None else _empty(f.range_of(home)))
    found = both(*out)
    if any(c == FALSE for c in out) or not satisfiable(_family(sides[0]).assumed, found):
        return FALSE
    return found


__all__ = ["doubled", "without_discard"]
