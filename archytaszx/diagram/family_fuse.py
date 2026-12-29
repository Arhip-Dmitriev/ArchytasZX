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

"""Fusion in a diagram with general boxes: every copy of one spider goes into the copy of
another that a link joins it to, and a W node by its only input into another W node.

:func:`fuse` takes the links at one port of the spider. Each of its copies meets one of them, and
one copy of the other spider there. Its other legs become legs of that copy, over the indices of
both; phases are added where the two spiders match copy by copy.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from typing import NamedTuple, TypeAlias

from archytaszx.algebra.phase import PhaseError
from archytaszx.diagram.bangbox import BangBoxDomainError
from archytaszx.diagram.family_moves import (
    Key,
    MoveError,
    _all_equal,
    _draft,
    _family,
    _fresh,
    _own,
    _Port,
)
from archytaszx.diagram.general import Box, Family, GeneralDiagram, node_read
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, Node, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Term,
    Word,
    both,
    negated,
    satisfiable,
    subst,
    subst_cond,
    subst_term,
    var,
)

Joint: TypeAlias = Sequence[tuple[int, int]]
"""Links by their positions among the wires, each with its far end."""


KINDS = (Z_SPIDER, X_SPIDER, W_NODE)
"""The generators that fuse."""


class Fusion(NamedTuple):
    """The diagram after a fusion, and per port of the spider that is left the port that it was."""

    diagram: GeneralDiagram
    ports: tuple[tuple[PortRef, PortRef], ...]


def fuse(diagram: Diagram, joint: Joint) -> GeneralDiagram:
    """``diagram`` with the spider at the far ends of these links, all at one port of it, fused,
    copy by copy, into the one at their other ends."""
    return fusion(diagram, joint).diagram


def one_spider(diagram: Diagram) -> GeneralDiagram | None:
    """One phaseless spider with the boundary of ``diagram``, whose nodes are phaseless of one
    generator and dimension; None for others."""
    d = _draft(diagram)
    kinds = {x.node.generator_type for x in d.pieces}
    dims = {q.dim for x in d.pieces for q in x.ports}
    if len(kinds) != 1 or len(dims) != 1 or not kinds <= set(KINDS):
        return None
    if any(x.node.phase is not None for x in d.pieces) or any(b.copy_scalar for b in d.boxes):
        return None
    f, (dim,) = _family(diagram), dims
    if set(dim.free_symbols) & set(f.indices):
        return None
    hub = replace(d.pieces[0], name="s", home=None, ports=[])
    d.pieces, d.boxes = [hub], []
    items = [w for w in d.wires if w.kind != "link"]
    d.wires = []
    for k, w in enumerate(items):
        side = Direction.INPUT if w.kind == "inputs" else Direction.OUTPUT
        box = None
        if w.range.vars or w.range.guard != TRUE:
            d.boxes.append(Box(f"s_{k}", w.range))
            box = len(d.boxes) - 1
        hub.ports.append(_Port(("leg", k), side, dim, box))
        d.wires.append(Wires(w.kind, w.range, ((("leg", k), w.range.vars),), w.text))
    if not hub.ports:
        return None
    try:
        return d.finish()
    except (MoveError, BangBoxDomainError):
        return None


def with_phase_moved(diagram: Diagram, joint: Joint) -> GeneralDiagram:
    """``diagram`` with the phase of the spider at the far end of this link at the other one."""
    f = _family(diagram)
    d = _draft(diagram)
    ((i, far),) = joint
    w = f.wires[i]
    hub, guest = (d.pieces[int(w.ends[e][0].node_id)] for e in (1 - far, far))
    inside, outside = f.range_of(hub.home), f.range_of(guest.home)
    hub.node = _with_phase(f, w, far, (hub.node, inside), (guest.node, outside))
    guest.node = replace(guest.node, phase=None)
    return d.finish()


def fusion(diagram: Diagram, joint: Joint) -> Fusion:
    """:func:`fuse` with the ports."""
    f = _family(diagram)
    d = _draft(diagram)
    if not joint or len({i for i, _ in joint}) != len(joint):
        raise MoveError("no links, or a link twice")
    for i, far in joint:
        if not 0 <= i < len(f.wires) or f.wires[i].kind != "link" or far not in (0, 1):
            raise MoveError("no link at this position")
    links = [(f.wires[i], far) for i, far in joint]
    text = links[0][0].text
    q = links[0][0].ends[links[0][1]][0]
    near = [w.ends[1 - far][0] for w, far in links]
    if any(w.ends[far][0] != q for w, far in links) or len({p.node_id for p in near}) != 1:
        raise MoveError(f"{text}: the links do not join one port to one node")
    hub, guest = d.pieces[int(near[0].node_id)], d.pieces[int(q.node_id)]
    kind = hub.node.generator_type
    if hub is guest or guest.node.generator_type is not kind or kind not in KINDS:
        raise MoveError(f"{text}: no link between two spiders of one colour or two W nodes")
    if kind is W_NODE and [p.key for p in guest.ports if p.direction is Direction.INPUT] != [q]:
        raise MoveError(f"{text}: a W node goes into another one by its input only")
    if kind is X_SPIDER and guest.node.phase is not None:
        raise MoveError(f"{text}: an X spider with a phase goes into no other one")
    if any(p.direction is q.direction for p in near) or q in dict(f.legs):
        raise MoveError(f"{text}: both ends on one side, or a range of legs at the far end")
    inside, outside = f.range_of(hub.home), f.range_of(guest.home)

    def hosts(at: Sequence[Term]) -> list[tuple[Cond, tuple[Term, ...]]]:
        """Per link when the copy ``at`` of the guest meets it, and the copy of the hub there."""
        out = []
        for w, far in links:
            cond, found = member(w, far, at)
            top = w.ends[1 - far][1][: len(inside.vars)]
            out.append((cond, tuple(subst_term(t, found) for t in top)))
        return out

    met = hosts(outside.vars)
    if satisfiable(d.assumed, _own(outside), *(negated(cond) for cond, _ in met)):
        raise MoveError(f"{text}: a copy of {guest.name} that no link meets")
    for cond, at in met:
        if satisfiable(d.assumed, _own(outside), cond, negated(_all_equal(at, met[0][1]))):
            raise MoveError(f"{text}: links to copies of {hub.name} in different places")

    fresh = _fresh(d, "guest")

    def renamed(rng: Range, values: dict[str, Term]) -> tuple[Term, ...]:
        """New names for the indices of ``rng`` that ``values`` lacks, added there."""
        for name, v in zip(rng.names, rng.vars, strict=True):
            if name not in values:
                new = next(fresh)
                values[name] = (
                    Word(new, subst(v.size, values), subst(v.base, values))
                    if isinstance(v, Word)
                    else var(new)
                )
        return tuple(values[n] for n in rng.names)

    if guest.node.phase is not None:
        if len(links) > 1:
            raise MoveError(f"{text}: a phase at several links")
        hub.node = _with_phase(f, *links[0], (hub.node, inside), (guest.node, outside))
    dim = next(x.dim for x in hub.ports if x.key == near[0])
    if set(dim.free_symbols) & (set(f.indices) - set(inside.names)):
        raise MoveError(f"{text}: a dimension that reads the index of a leg")
    ports: list[_Port] = []
    for port in hub.ports:
        if port.key not in near:
            ports.append(port)
            continue
        rng = f.ports[near[near.index(port.key)]]
        used = [
            negated(member(w, 1 - far, rng.vars)[0])
            for w, far in links
            if w.ends[1 - far][0] == port.key
        ]
        left = Range(rng.vars, both(rng.guard, *used))
        if satisfiable(d.assumed, _own(left)):
            d.boxes.append(Box(f"{hub.name}_rest", left, hub.home))
            ports.append(replace(port, box=len(d.boxes) - 1))
    for port in guest.ports:
        if port.key == q:
            continue
        assert isinstance(port.key, PortRef)
        rng = f.ports[port.key]
        values: dict[str, Term] = {}
        own = renamed(rng, values)
        same = _all_equal(inside.vars, hosts(own[: len(outside.vars)])[0][1])
        guard = both(inside.guard, subst_cond(rng.guard, values), same)
        box = None
        if own or inside.vars or guard != TRUE:
            name = f"{hub.name}_{guest.name}"
            d.boxes.append(Box(name, Range((*inside.vars, *own), guard), hub.home))
            box = len(d.boxes) - 1
        ports.append(_Port(("guest", port.key), port.direction, dim, box))
    if not ports:
        raise MoveError(f"{text}: a spider without legs is left, its dimension is not known")
    hub.ports = ports

    def moved(end: tuple[Key, tuple[Term, ...]]) -> tuple[Key, tuple[Term, ...]]:
        key, terms = end
        if not isinstance(key, PortRef) or key.node_id != q.node_id:
            return end
        return ("guest", key), (*hosts(terms[: len(outside.vars)])[0][1], *terms)

    gone = {i for i, _ in joint}
    order = iter([i for i, x in enumerate(f.wires) if x.kind == "link"])
    d.wires = [
        Wires(x.kind, x.range, tuple(map(moved, x.ends)), x.text)
        for x in d.wires
        if x.kind != "link" or next(order) not in gone
    ]
    d.pieces = [x for x in d.pieces if x is not guest]
    refs = d.refs()
    kept = []
    for port in ports:
        old = port.key if isinstance(port.key, PortRef) else port.key[1]  # type: ignore[index]
        kept.append((old, refs[port.key]))
    return Fusion(d.finish(), tuple(kept))


def _with_phase(
    f: Family,
    w: Wires[PortRef],
    far: int,
    hub: tuple[Node, Range],
    guest: tuple[Node, Range],
) -> Node:
    """The hub with the phase of the one copy of the guest that each of its copies meets."""
    (node, inside), (other, outside) = hub, guest
    assert other.phase is not None
    if other.phase.free_symbols & {n for n, _ in f.readings}:
        raise MoveError(f"{w.text}: a phase that reads digits")
    p, terms = w.ends[1 - far]
    if p in dict(f.legs):
        if outside.vars:
            raise MoveError(f"{w.text}: a phase per leg of one spider")
        found = member(w, far, ())[1]
        met = both(
            outside.guard,
            _all_equal([subst_term(t, found) for t in terms[: len(inside.vars)]], inside.vars),
        )
        at: tuple[Term, ...] = ()
    else:
        met, found = member(w, 1 - far, inside.vars)
        at = tuple(subst_term(t, found) for t in w.ends[far][1])
    if satisfiable(f.assumed, _own(inside), negated(met)):
        raise MoveError(f"{w.text}: a phase that only some copies get")
    try:
        phase = node_read(other, outside.bind(at)).phase
    except BangBoxDomainError as exc:
        raise MoveError(f"{w.text}: {exc}") from exc
    assert phase is not None
    if node.phase is not None:
        if node.phase.is_weighted or phase.is_weighted:
            raise MoveError(f"{w.text}: a sum of phases with weights")
        try:
            phase = node.phase + phase
        except PhaseError as exc:
            raise MoveError(f"{w.text}: {exc}") from exc
    return replace(node, phase=None if phase.is_zero else phase)


__all__ = ["Fusion", "Joint", "fuse", "fusion", "one_spider", "with_phase_moved"]
