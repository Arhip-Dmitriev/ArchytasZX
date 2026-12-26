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

"""Fusion in a diagram with general boxes: every copy of one Z spider goes into the copy of
another that a link joins it to.

:func:`fuse` takes the link at a position among the wires. Each copy of the spider at the far
end has one port there and meets one copy at the near end. Its other legs become legs of that
copy, over the indices of both; phases are added where the two spiders match copy by copy.
"""

from __future__ import annotations

from dataclasses import replace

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
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Node, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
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


def fuse(diagram: Diagram, link: int, far: int) -> GeneralDiagram:
    """``diagram`` with the spider at end ``far`` of the link at this position fused, copy by
    copy, into the one at the other end."""
    f = _family(diagram)
    d = _draft(diagram)
    if not 0 <= link < len(f.wires) or f.wires[link].kind != "link" or far not in (0, 1):
        raise MoveError("no link at this position")
    w = f.wires[link]
    (p, _), (q, _) = w.ends[1 - far], w.ends[far]
    hub, guest = d.pieces[int(p.node_id)], d.pieces[int(q.node_id)]
    if hub is guest or any(x.node.generator_type is not Z_SPIDER for x in (hub, guest)):
        raise MoveError(f"{w.text}: no link between two Z spiders")
    if p.direction is q.direction or q in dict(f.legs):
        raise MoveError(f"{w.text}: both ends on one side, or a range of legs at the far end")
    inside, outside = f.range_of(hub.home), f.range_of(guest.home)
    if satisfiable(d.assumed, _own(outside), negated(member(w, far, outside.vars)[0])):
        raise MoveError(f"{w.text}: a copy of {guest.name} that the link does not meet")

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

    def host(at: tuple[Term, ...]) -> tuple[Term, ...]:
        """The copy of the hub that the copy ``at`` of the guest meets."""
        found = member(w, far, at)[1]
        return tuple(subst_term(t, found) for t in w.ends[1 - far][1][: len(inside.vars)])

    hub.node = _with_phase(f, w, far, (hub.node, inside), (guest.node, outside))
    ports: list[_Port] = []
    for port in hub.ports:
        if port.key != p:
            ports.append(port)
            continue
        rng = f.ports[p]
        left = both(rng.guard, negated(member(w, 1 - far, rng.vars)[0]))
        if satisfiable(d.assumed, _own(Range(rng.vars, left))):
            d.boxes.append(Box(f"{hub.name}_rest", Range(rng.vars, left), hub.home))
            ports.append(replace(port, box=len(d.boxes) - 1))
    dim = next(x.dim for x in hub.ports if x.key == p)
    if set(dim.free_symbols) & (set(f.indices) - set(inside.names)):
        raise MoveError(f"{w.text}: a dimension that reads the index of a leg")
    for port in guest.ports:
        if port.key == q:
            continue
        assert isinstance(port.key, PortRef)
        rng = f.ports[port.key]
        values: dict[str, Term] = {}
        own = renamed(rng, values)
        same = _all_equal(inside.vars, host(own[: len(outside.vars)]))
        guard = both(inside.guard, subst_cond(rng.guard, values), same)
        box = None
        if own or inside.vars or guard != TRUE:
            d.boxes.append(
                Box(f"{hub.name}_{guest.name}", Range((*inside.vars, *own), guard), hub.home)
            )
            box = len(d.boxes) - 1
        ports.append(_Port(("guest", port.key), port.direction, dim, box))
    hub.ports = ports

    def moved(end: tuple[Key, tuple[Term, ...]]) -> tuple[Key, tuple[Term, ...]]:
        key, terms = end
        if not isinstance(key, PortRef) or key.node_id != q.node_id:
            return end
        return ("guest", key), (*host(terms[: len(outside.vars)]), *terms)

    at = [i for i, x in enumerate(d.wires) if x.kind == "link"]
    gone = at[[i for i, x in enumerate(f.wires) if x.kind == "link"].index(link)]
    d.wires = [
        Wires(x.kind, x.range, tuple(map(moved, x.ends)), x.text)
        for i, x in enumerate(d.wires)
        if i != gone
    ]
    d.pieces = [x for x in d.pieces if x is not guest]
    return d.finish()


def _with_phase(
    f: Family,
    w: Wires[PortRef],
    far: int,
    hub: tuple[Node, Range],
    guest: tuple[Node, Range],
) -> Node:
    """The hub with the phase of the one copy of the guest that each of its copies meets."""
    (node, inside), (other, outside) = hub, guest
    if other.phase is None:
        return node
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


__all__ = ["fuse"]
