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

"""Lean output for an induction over a chain box settled by chain_window. export_chain writes
the two families as ``chainNet`` networks (ArchytasZX/ChainInduct.lean): each side's network at
``k = 0`` read off the exposed successor instantiated at ``k = 0``, its copy ``i`` read off the
exposed successor at ``k = i`` with the scalar ratio of the families at ``i + 1`` and ``i``, one
period of copies kept as a table (copy scalars growing by a fixed ratio per period read as the
table entry times the ratio to the power ``i div P``), the base pair and each copy pair proved
equal by their path sums (lean_pathsum.net_body on dimension 2^K, lean_pathsum.qnet_body on an
odd prime), the copy pairs relabelled onto the chain's label scheme, and ``chain_equal`` giving
both families equal at every ``k``. At each checked ``k`` the networks of both sides
instantiated at ``k`` are written out, matched to the chain networks at ``k`` by a label map
found by search, and proved equal (``At{k}.inst``) from ``main k`` by ``Equal.mapL2`` and
permutations checked by ``decide``, with the chain scalars proved equal to the instances', over
the engine's diagrams (``DEqual``) up to :data:`DIAGRAM_NODES` nodes, each checked against its
chain network by ``DBridge.TreeBr`` (ArchytasZX/ChainDiag.lean). An
offset induction (induction_offset) takes its copies at ``k = 0`` and offset ``0 .. P - 1``, and
``main s k`` gives level ``j`` of the chain at ``k`` the copy ``s + k - 1 - j``, for every ``s``
and ``k``; the instances are linked at ``s = 0``. Over mixed qubit wire dimensions
(_export_mixed) each body keeps its own labels' digit counts and ``main`` holds over
``lvEnv E W C B k`` (ArchytasZX/ChainMixed.lean), the instances linked under ``EK``, their
labels' digit counts before ``lvEnv E W C B k``'s.
"""

from __future__ import annotations

import dataclasses
import functools
import itertools
import math
import re
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, cast

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported, constant, exact
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_pathsum import (
    NET_OPTIONS,
    QNET_OPTIONS,
    NetBody,
    _const_model,
    _scalars,
    net_body,
    net_env,
    qnet_body,
)

W = 1 << 20
"""The label stride between chain levels."""

_FREE = 1 << 19
"""The offset of a copy's own boundary labels within its level."""

_BASE = 1 << 18
"""The shift of the base labels in a chain over mixed wire dimensions."""

_ONE = sp.Integer(1)
"""The ratio of copy scalars that repeat."""


@dataclass
class _Split:
    """One side at ``k = 0`` as an open diagram, its copies at ``k = 0 .. P - 1`` (period P),
    the cut ports' boundary positions in the base and in each copy, the copies' link-out
    positions (the link-in ports of a copy meeting the rest at its link-out ports) and the
    ratio of copy ``i + P``'s scalar to copy ``i``'s."""

    base: Diagram
    copies: list[Diagram]
    base_cut: list[int]
    copy_in: list[int]
    copy_out: list[int]
    ratio: sp.Expr = _ONE
    shift: int = 0
    tail: list[int] = dataclasses.field(default_factory=list)


def _sub(
    diagram: Diagram, nodes: frozenset[NodeId], outs: Sequence[PortRef], ins: Sequence[PortRef]
) -> Diagram:
    """The nodes ``nodes`` of ``diagram`` with their internal wires and the boundary lists
    ``outs``, ``ins``."""
    out = Diagram()
    id_map: dict[NodeId, NodeId] = {}
    for nid in sorted(nodes):
        node = diagram.nodes[nid]
        id_map[nid] = out.add_node(
            node.generator_type,
            [p.dim for p in node.inputs],
            [p.dim for p in node.outputs],
            phase=node.phase,
        )
    for wire in sorted(diagram.wires, key=lambda w: w.sort_key()):
        if wire.a.node_id in nodes and wire.b.node_id in nodes:
            out.add_wire(_moved(wire.a, id_map), _moved(wire.b, id_map))
    out.set_boundary_outputs([_moved(r, id_map) for r in outs])
    out.set_boundary_inputs([_moved(r, id_map) for r in ins])
    return out


def _moved(ref: PortRef, id_map: Mapping[NodeId, NodeId]) -> PortRef:
    """``ref`` on its node's image."""
    return PortRef(id_map[ref.node_id], ref.direction, ref.index)


def _key(diagram: Diagram, scalar: bool = True) -> tuple[object, ...]:
    """The nodes, phases, wires, boundary and (with ``scalar``) scalar of ``diagram`` as a
    comparable value."""
    nodes = tuple(
        (
            nid,
            n.generator_type.name,
            tuple(map(str, n.inputs)),
            tuple(map(str, n.outputs)),
            repr(n.phase),
        )
        for nid, n in sorted(diagram.nodes.items())
    )
    wires = tuple(sorted(w.sort_key() for w in diagram.wires))
    bnd = (tuple(diagram.boundary_outputs), tuple(diagram.boundary_inputs))
    return nodes, wires, bnd, str(diagram.scalar.to_sympy()) if scalar else None


MAX_PERIOD = 64
"""The longest copy period export_chain looks for."""


def _copy_map(
    diagram: Diagram, scope: frozenset[NodeId], copy_ids: frozenset[NodeId]
) -> dict[NodeId, NodeId]:
    """The box nodes ``scope`` matched in id order to their peeled copies ``copy_ids``, with the
    same generators, arities and wires inside; raises :class:`PathSumUnsupported` when
    ``copy_ids`` is not such a copy of ``scope``."""
    if len(scope) != len(copy_ids):
        raise PathSumUnsupported("the copy has nodes from outside the chain box")
    found = dict(zip(sorted(scope), sorted(copy_ids), strict=True))

    def shape(nid: NodeId) -> tuple[str, int, int]:
        node = diagram.nodes[nid]
        return node.generator_type.name, len(node.inputs), len(node.outputs)

    def inner(nodes: frozenset[NodeId], id_map: Mapping[NodeId, NodeId]) -> set[frozenset[PortRef]]:
        return {
            frozenset((_moved(w.a, id_map), _moved(w.b, id_map)))
            for w in diagram.wires
            if w.a.node_id in nodes and w.b.node_id in nodes
        }

    if any(shape(a) != shape(b) for a, b in found.items()) or inner(scope, found) != inner(
        copy_ids, {nid: nid for nid in copy_ids}
    ):
        raise PathSumUnsupported("the copy is not the image of the chain box")
    return found


def _split(
    exposed: Diagram,
    family: Diagram,
    copy_ids: frozenset[NodeId],
    values: Mapping[str, int],
    step: str,
    offset: str | None = None,
    ends: bool = False,
) -> _Split:
    """The exposed successor at ``k = 0`` split into the side at ``k = 0`` and the copy, and
    the copies at ``k = 0 .. P - 1`` (with ``offset``, at ``k = 0`` and offset ``0 .. P - 1``),
    P the least period of the copies (each ``k`` raised by ``shift = 1`` when the exposed
    successor at ``k = 0`` is the copy alone); raises
    :class:`PathSumUnsupported` when the copy meets the rest off its link-in ports or has no
    period up to :data:`MAX_PERIOD`. With ``ends``, the copy also meets the rest at its link-out
    ports, wired to the base's tail ports (``tail``, their base boundary positions)."""

    from archytaszx.semantics.check import instantiate

    owners = [b for b, box in exposed.bang_boxes.items() if step in box.multiplicity.free_symbols]
    if len(owners) != 1:
        raise PathSumUnsupported("no single chain box carries the step index")
    box = exposed.bang_boxes[owners[0]]
    if not box.links or box.cyclic:
        raise PathSumUnsupported("the chain box is cyclic or has no links")
    scope_map = _copy_map(exposed, box.node_scope, copy_ids)
    q_ports = [_moved(q, scope_map) for _p, q in box.links]
    p_ports = [_moved(p, scope_map) for p, _q in box.links]

    shift = 0

    def at(j: int) -> dict[str, int]:
        if offset is None:
            return {step: j + shift, **values}
        return {step: 0, offset: j, **values}

    x0 = instantiate(exposed, at(0))
    if not copy_ids <= frozenset(x0.nodes):
        raise PathSumUnsupported("the copy does not survive instantiation at k = 0")
    if frozenset(x0.nodes) == copy_ids and offset is None:
        shift = 1
        x0 = instantiate(exposed, at(0))
        if not copy_ids <= frozenset(x0.nodes):
            raise PathSumUnsupported("the copy does not survive instantiation at k = 1")
    base_ids = frozenset(x0.nodes) - copy_ids
    cut: dict[PortRef, PortRef] = {}
    for wire in x0.wires:
        a_in, b_in = wire.a.node_id in copy_ids, wire.b.node_id in copy_ids
        if a_in != b_in:
            inside, end = (wire.a, wire.b) if a_in else (wire.b, wire.a)
            cut[inside] = end
    met = sorted(cut, key=PortRef.sort_key)
    if ends:
        if met != sorted([*q_ports, *p_ports], key=PortRef.sort_key) or offset is not None:
            raise PathSumUnsupported("the copy meets the rest off its two link sides")
        x1 = instantiate(exposed, at(1))
        on_base = {
            (w.a if w.a.node_id in copy_ids else w.b): (w.b if w.a.node_id in copy_ids else w.a)
            for w in x1.wires
            if (w.a.node_id in copy_ids) != (w.b.node_id in copy_ids)
        }

        def to_base(ports: list[PortRef]) -> bool:
            return all(q in on_base and on_base[q].node_id in base_ids for q in ports)

        if to_base(q_ports) and not to_base(p_ports):
            q_ports, p_ports = p_ports, q_ports
        elif not (to_base(p_ports) and not to_base(q_ports)):
            raise PathSumUnsupported("the two-ended chain has no tail side")
    else:
        if met == sorted(p_ports, key=PortRef.sort_key) and met != sorted(
            q_ports, key=PortRef.sort_key
        ):
            q_ports, p_ports = p_ports, q_ports
        if met != sorted(q_ports, key=PortRef.sort_key):
            raise PathSumUnsupported("the copy meets the rest off its link ports")
    far = [cut[q] for q in q_ports]
    tail_far = [cut[p] for p in p_ports] if ends else []
    b_outs = [r for r in x0.boundary_outputs if r.node_id in base_ids]
    b_ins = [r for r in x0.boundary_inputs if r.node_id in base_ids]
    b_outs += [r for r in (*far, *tail_far) if r.direction is Direction.OUTPUT]
    b_ins += [r for r in (*far, *tail_far) if r.direction is Direction.INPUT]
    base = _sub(x0, base_ids, b_outs, b_ins)
    base.set_scalar(instantiate(family, at(0)).scalar)

    def copy_at(j: int, env: dict[str, int] | None = None) -> tuple[Diagram, list[PortRef]]:
        xj = instantiate(exposed, at(j) if env is None else env)
        if not copy_ids <= frozenset(xj.nodes):
            raise PathSumUnsupported(f"the copy does not survive instantiation at k = {j}")
        c_outs = [r for r in xj.boundary_outputs if r.node_id in copy_ids]
        c_ins = [r for r in xj.boundary_inputs if r.node_id in copy_ids]
        c_outs += [q for q in q_ports if q.direction is Direction.OUTPUT]
        c_ins += [q for q in q_ports if q.direction is Direction.INPUT]
        if ends:
            c_outs += [q for q in p_ports if q.direction is Direction.OUTPUT]
            c_ins += [q for q in p_ports if q.direction is Direction.INPUT]
        copy = _sub(xj, copy_ids, c_outs, c_ins)
        here = instantiate(family, at(j) if env is None else env).scalar.to_sympy()
        if here == 0:
            raise PathSumUnsupported(f"the family at k = {j} has scalar zero")
        copy.set_scalar(Scalar(exact(simplify(xj.scalar.to_sympy() / here))))
        return copy, [*c_outs, *c_ins]

    first, c_bnd = copy_at(0)
    keys = [_key(first, False)]
    copies = [first]
    period = 0

    def more(j: int) -> None:
        cj, bj = copy_at(j)
        if bj != c_bnd:
            raise PathSumUnsupported(f"the copy at k = {j} has another boundary")
        keys.append(_key(cj, False))
        copies.append(cj)

    for j in range(1, 2 * MAX_PERIOD + 1):
        more(j)
        half = (j + 1) // 2
        if (j + 1) % 2 == 0 and keys[:half] == keys[half:]:
            period = next(
                q
                for q in range(1, half + 1)
                if half % q == 0 and all(keys[t] == keys[t % q] for t in range(j + 1))
            )
            break
    if not period:
        raise PathSumUnsupported(f"the copies have no period up to {MAX_PERIOD}")
    while len(copies) < 3 * period + 1:
        more(len(copies))
    ss = [c.scalar.to_sympy() for c in copies]
    ratio = sp.Integer(1)
    if any(simplify(ss[t] - ss[t % period]) != 0 for t in range(len(ss))):
        if ss[0] == 0:
            raise PathSumUnsupported("the first copy has scalar zero")
        ratio = exact(simplify(ss[period] / ss[0]))
        if any(simplify(ss[t + period] - ratio * ss[t]) != 0 for t in range(len(ss) - period)):
            raise PathSumUnsupported("the copy scalars are neither periodic nor geometric")
    if offset is not None:
        moved, m_bnd = copy_at(0, {step: 1, offset: 0, **values})
        if m_bnd != c_bnd or _key(moved) != _key(copies[0]):
            raise PathSumUnsupported("the offset copy depends on k")
    b_bnd = [*b_outs, *b_ins]
    if any(p not in c_bnd for p in p_ports):
        raise PathSumUnsupported("a link-out port is not on the boundary")
    return _Split(
        base,
        copies[:period],
        [b_bnd.index(r) for r in far],
        [c_bnd.index(q) for q in q_ports],
        [c_bnd.index(p) for p in p_ports],
        ratio,
        shift,
        [b_bnd.index(r) for r in tail_far],
    )


def _joined(
    parts: Sequence[Diagram],
    drop: Sequence[tuple[int, PortRef, PortRef]],
    link: Sequence[tuple[tuple[int, PortRef], tuple[int, PortRef]]],
    outs: Sequence[tuple[int, PortRef]],
    ins: Sequence[tuple[int, PortRef]],
) -> tuple[Diagram, list[tuple[int, PortRef]]]:
    """The disjoint union of ``parts`` without the wires ``drop`` and with the wires ``link``,
    each port given with its part's index, on the boundary lists ``outs``, ``ins``, and that
    boundary; its scalar the parts' product."""
    out = Diagram()
    maps: list[dict[NodeId, NodeId]] = []
    scalar = sp.Integer(1)
    for i, d in enumerate(parts):
        ids: dict[NodeId, NodeId] = {}
        for nid in sorted(d.nodes):
            node = d.nodes[nid]
            ids[nid] = out.add_node(
                node.generator_type,
                [p.dim for p in node.inputs],
                [p.dim for p in node.outputs],
                phase=node.phase,
            )
        maps.append(ids)
        gone = {frozenset((a, b)) for j, a, b in drop if j == i}
        for wire in sorted(d.wires, key=lambda w: w.sort_key()):
            if frozenset((wire.a, wire.b)) not in gone:
                out.add_wire(_moved(wire.a, ids), _moved(wire.b, ids))
        scalar *= d.scalar.to_sympy()
    for (i, a), (j, b) in link:
        out.add_wire(_moved(a, maps[i]), _moved(b, maps[j]))
    out.set_boundary_outputs([_moved(r, maps[i]) for i, r in outs])
    out.set_boundary_inputs([_moved(r, maps[i]) for i, r in ins])
    out.set_scalar(Scalar(exact(simplify(scalar))))
    return out, [*outs, *ins]


def _side_of(diagram: Diagram, start: NodeId, cut: frozenset[PortRef]) -> frozenset[NodeId]:
    """The nodes reached from ``start`` in ``diagram`` without the wire between ``cut``."""
    seen, todo = {start}, [start]
    while todo:
        nid = todo.pop()
        for wire in diagram.wires:
            if frozenset((wire.a, wire.b)) == cut:
                continue
            for x, y in ((wire.a, wire.b), (wire.b, wire.a)):
                if x.node_id == nid and y.node_id not in seen:
                    seen.add(y.node_id)
                    todo.append(y.node_id)
    return frozenset(seen)


def _advanced(split: _Split, wire: tuple[PortRef, PortRef] | None = None) -> _Split:
    """``split`` started one copy later, that copy joined to its base. With ``wire``, a wire
    ``(a, b)`` of the one-ended copy between its link-in and its link-out side, the copies are
    also cut there instead: the link leaves at ``a`` and enters at ``b``, and the first copy's
    part past ``b`` is the tail. The open ports in chain order: the base's, the copy's, the
    tail's. Raises :class:`PathSumUnsupported` on a period above 1, a copy scalar ratio other
    than 1, several links or a wire that does not separate the copy."""
    if len(split.copies) != 1 or split.ratio != 1 or len(split.copy_in) != 1:
        raise PathSumUnsupported("a chain with a period, a scalar ratio or several links")
    copy, base = split.copies[0], split.base
    c_bnd = [*copy.boundary_outputs, *copy.boundary_inputs]
    b_bnd = [*base.boundary_outputs, *base.boundary_inputs]
    q, p, far = c_bnd[split.copy_in[0]], c_bnd[split.copy_out[0]], b_bnd[split.base_cut[0]]
    tail_port = b_bnd[split.tail[0]] if split.tail else None
    late: frozenset[NodeId] = frozenset()
    if wire is None:
        if tail_port is None:
            raise PathSumUnsupported("a one-ended chain has no tail")
        a, b = p, tail_port
        tail_ids = _side_of(base, b.node_id, frozenset())
        if far.node_id in tail_ids:
            raise PathSumUnsupported("the tail meets the base")
        ends = (1, a), (0, b)
        drop: list[tuple[int, PortRef, PortRef]] = []
    else:
        if tail_port is not None:
            raise PathSumUnsupported("a two-ended chain is not cut again")
        a, b = wire
        late = _side_of(copy, b.node_id, frozenset(wire))
        early = _side_of(copy, a.node_id, frozenset(wire))
        if late & early or late | early != frozenset(copy.nodes):
            raise PathSumUnsupported("the wire does not separate the copy")
        if q.node_id not in early or p.node_id not in late:
            raise PathSumUnsupported("the wire does not separate the copy's link sides")
        tail_ids = frozenset()
        ends = (1, a), (1, b)
        drop = [(1, a, b)]

    def rank(i: int, r: PortRef) -> int:
        if i == 0:
            return 2 if r.node_id in tail_ids else 0
        return 2 if r.node_id in late else 1

    def lists(refs: list[tuple[int, PortRef]], out: bool) -> list[tuple[int, PortRef]]:
        used = {(0, far), (0, tail_port), (1, q)} | ({(1, p)} if wire is None else set())
        want = Direction.OUTPUT if out else Direction.INPUT
        kept = [x for x in refs if x not in used and x[1].direction is want]
        return sorted(kept, key=lambda x: rank(*x)) + [x for x in ends if x[1].direction is want]

    refs = [*((0, r) for r in b_bnd), *((1, r) for r in c_bnd)]
    joined, bnd = _joined(
        [base, copy], drop, [((0, far), (1, q))], lists(refs, True), lists(refs, False)
    )
    cut_at, tail_at = bnd.index(ends[0]), bnd.index(ends[1])
    if wire is None:
        return dataclasses.replace(
            split, base=joined, base_cut=[cut_at], tail=[tail_at], shift=split.shift + 1
        )
    own = [r for r in c_bnd if r not in (q, p)]
    c_lists = [
        [(0, r) for r in (*own, b, a) if r.direction is want]
        for want in (Direction.OUTPUT, Direction.INPUT)
    ]
    turned, t_bnd = _joined([copy], [(0, a, b)], [((0, p), (0, q))], c_lists[0], c_lists[1])
    return _Split(
        joined,
        [turned],
        [cut_at],
        [t_bnd.index((0, b))],
        [t_bnd.index((0, a))],
        _ONE,
        split.shift + 1,
        [tail_at],
    )


def _relabel(labels: set[int], target: Mapping[int, int]) -> list[tuple[int, int]]:
    """A permutation list ``π`` with ``ren π`` equal to ``target`` on ``labels``."""
    image = {target.get(x, x) for x in labels}
    if len(image) != len(labels):
        raise PathSumUnsupported("the copy relabelling is not injective")
    pairs = [(x, target.get(x, x)) for x in sorted(labels) if target.get(x, x) != x]
    moved_to = sorted(image - labels)
    freed = sorted(labels - image)
    pairs += list(zip(moved_to, freed, strict=True))
    return pairs


NetT = tuple[list[tuple[str, tuple[int, ...], tuple[int, ...], int, int]], list[int], list[int]]
"""A network as nodes (kind, outputs, inputs, dimension index, phase index), summed and boundary
labels."""

_NODE_RE = re.compile(r"⟨(\.\w+), \[([0-9, ]*)\], \[([0-9, ]*)\], (\d+), (\d+)⟩")
_TAIL_RE = re.compile(r"\], \[([0-9, ]*)\], \[([0-9, ]*)\]⟩$")


def _ints(text: str) -> list[int]:
    """The naturals of a comma-separated list."""
    return [int(x) for x in text.split(",") if x.strip()]


def _parse_net(lines: Sequence[str], tag: str) -> NetT:
    """The network ``N{tag}`` of a body's Lean lines."""
    line = next(ln for ln in lines if ln.startswith(f"def N{tag} : Net := "))
    nodes = [
        (m[1], tuple(_ints(m[2])), tuple(_ints(m[3])), int(m[4]), int(m[5]))
        for m in _NODE_RE.finditer(line)
    ]
    tail = _TAIL_RE.search(line)
    assert tail is not None
    return nodes, _ints(tail[1]), _ints(tail[2])


def _ren(pi: Sequence[tuple[int, int]], x: int) -> int:
    """Lean's ``ren pi x``."""
    return next((b for a, b in pi if a == x), x)


def _map_net(net: NetT, f: Callable[[int], int]) -> NetT:
    """Lean's ``Net.mapL f``."""
    nodes, int_, bnd = net
    return (
        [(k, tuple(map(f, o)), tuple(map(f, i)), d, ph) for k, o, i, d, ph in nodes],
        [f(x) for x in int_],
        [f(x) for x in bnd],
    )


def _chain_net(
    cut: Sequence[int], base: NetT, copies: Sequence[NetT], k: int, offset: bool = False
) -> NetT:
    """Lean's ``chainNet W cut base (perIdx copies) k``; with ``offset``, level ``j`` taking
    copy ``k - 1 - j``."""
    net = base
    for level in range(k):
        c_nodes, c_int, c_bnd = _map_net(
            copies[(k - 1 - level if offset else level) % len(copies)],
            functools.partial(int.__add__, level * W),
        )
        cs = [c + level * W for c in cut]
        net = (
            c_nodes + net[0],
            c_int + cs + net[1],
            [x for x in net[2] if x not in cs] + [x for x in c_bnd if x not in cs],
        )
    return net


def _instance_net(
    diagram: Diagram,
    phases: Sequence[tuple[str, int]],
    qudit: bool,
    m: int,
    wire_base: int | None = None,
) -> tuple[list[tuple[str, tuple[int, ...], tuple[int, ...], int, str | None]], list[int], int]:
    """The nodes of ``diagram`` (kind, output and input labels, dimension index, phase vector
    body or None; a weighted spider's kind ends in W and its body is its weights' turns, a W
    node's dimension index is 1), boundary port i labelled i and wire w labelled by
    ``wire_base`` (the boundary size when None) plus w, its summed labels and its boundary
    size."""
    from archytaszx.diagram.generators import FOURIER_BOX, W_NODE, X_SPIDER, Z_SPIDER
    from archytaszx.semantics.pathsum_diagram import _bits, _turns_table, _weights, diagram_base

    if diagram.bang_boxes:
        raise PathSumUnsupported("the instance keeps a bang box")
    names = {Z_SPIDER.name: ".Z", X_SPIDER.name: ".X", FOURIER_BOX.name: ".F", W_NODE.name: ".W"}
    try:
        base_d = diagram_base(diagram)
    except PathSumUnsupported:
        if not qudit:
            raise
        base_d = _one_dim(diagram)
    bnd = [*diagram.boundary_outputs, *diagram.boundary_inputs]
    label = {ref: i for i, ref in enumerate(bnd)}
    summed = []
    for w, wire in enumerate(sorted(diagram.wires, key=lambda w: w.sort_key())):
        first = len(bnd) if wire_base is None else wire_base
        label[wire.a] = label[wire.b] = first + w
        summed.append(first + w)
    out: list[tuple[str, tuple[int, ...], tuple[int, ...], int, str | None]] = []
    for nid in sorted(diagram.nodes):
        node = diagram.nodes[nid]
        kind = names.get(node.generator_type.name)
        if kind is None:
            raise PathSumUnsupported(f"node {nid!r} is a {node.generator_type.name}")
        os_ = tuple(label[PortRef(nid, Direction.OUTPUT, j)] for j in range(len(node.outputs)))
        is_ = tuple(label[PortRef(nid, Direction.INPUT, j)] for j in range(len(node.inputs)))
        ref = (
            PortRef(nid, Direction.OUTPUT, 0) if node.outputs else PortRef(nid, Direction.INPUT, 0)
        )
        k = _bits(diagram, ref, base_d)
        body: str | None = None
        if kind == ".W":
            if qudit:
                raise PathSumUnsupported(f"node {nid!r} is a W on a qudit")
            out.append((kind, os_, is_, 1, None))
            continue
        if kind != ".F":
            size = base_d if qudit else 1 << k
            weighted = node.phase is not None and node.phase.is_weighted
            table = _weights(nid, node, size)[0] if weighted else _turns_table(nid, node, size)
            if any(((t % 1) * m).denominator != 1 for t in table):
                raise PathSumUnsupported(f"a phase of {nid!r} is off the phase modulus")
            ts = [int((t % 1) * m) for t in table]
            body = f"(({ts} : List ℕ).getD v 0 : ℕ)" if any(ts) or weighted else None
            kind += "W" if weighted else ""
        out.append((kind, os_, is_, 0 if qudit else k, body))
    return out, summed, len(bnd)


def _iso(
    chain: NetT,
    inst: list[tuple[str, tuple[int, ...], tuple[int, ...], int, str | None]],
    body_of: Callable[[int], str | None],
    seed: Mapping[int, int] | None = None,
) -> tuple[dict[int, int], list[int]]:
    """A label map from ``chain`` onto the instance, extending ``seed``, and the chain node
    matched to each instance node, nodes matched by kind, dimension, phase vector and legs in
    order, the search started at the nodes on the boundary; raises :class:`PathSumUnsupported`
    when there is none."""
    nodes = chain[0]
    if len(nodes) != len(inst):
        raise PathSumUnsupported("the chain and the instance have different node counts")
    fwd: dict[int, int] = dict(seed or {})
    back: dict[int, int] = {b: a for a, b in fwd.items()}
    used = [False] * len(nodes)
    match: list[int] = []

    def fits(j: int, i: int) -> list[tuple[int, int]] | None:
        k, o, ins, d, ph = nodes[j]
        ik, io, iins, idim, ibody = inst[i]
        if (k, d, body_of(ph)) != (ik, idim, ibody) or len(o) != len(io) or len(ins) != len(iins):
            return None
        new: list[tuple[int, int]] = []
        for a, b in zip((*o, *ins), (*io, *iins), strict=True):
            if fwd.get(a, b) != b or back.get(b, a) != a:
                undo(new)
                return None
            if a not in fwd:
                fwd[a], back[b] = b, a
                new.append((a, b))
        return new

    def undo(new: list[tuple[int, int]]) -> None:
        for a, b in new:
            del fwd[a], back[b]

    at: dict[int, list[int]] = {}
    for b, node in enumerate(inst):
        for x in (*node[1], *node[2]):
            at.setdefault(x, []).append(b)
    order: list[int] = []
    seen: set[int] = set()
    ends = set(chain[2])
    rim = range(len(ends))
    held = [any(x in rim for x in (*node[1], *node[2])) for node in inst]
    for start in sorted(range(len(inst)), key=lambda i: not held[i]):
        if start in seen:
            continue
        queue = deque([start])
        seen.add(start)
        order.append(start)
        while queue:
            a = queue.popleft()
            for x in (*inst[a][1], *inst[a][2]):
                for b in at[x]:
                    if b not in seen:
                        seen.add(b)
                        order.append(b)
                        queue.append(b)
    chain_at: dict[int, list[int]] = {}
    for j, cnode in enumerate(nodes):
        for x in (*cnode[1], *cnode[2]):
            chain_at.setdefault(x, []).append(j)

    def candidates(i: int) -> list[int]:
        for x in (*inst[i][1], *inst[i][2]):
            if x in back:
                return chain_at.get(back[x], [])
        if not held[i]:
            return list(range(len(nodes)))
        return sorted(
            range(len(nodes)),
            key=lambda j: ends.isdisjoint((*nodes[j][1], *nodes[j][2])),
        )

    found: dict[int, int] = {}
    stack: list[tuple[list[int], int, list[tuple[int, int]]]] = []
    t, p, cands = 0, 0, candidates(order[0]) if order else []
    while t < len(order):
        i = order[t]
        new = None
        while p < len(cands):
            new = None if used[cands[p]] else fits(cands[p], i)
            if new is not None:
                break
            p += 1
        if new is not None:
            j = cands[p]
            used[j] = True
            found[i] = j
            stack.append((cands, p, new))
            t += 1
            p, cands = 0, candidates(order[t]) if t < len(order) else []
            continue
        if not stack:
            raise PathSumUnsupported("the chain at k is not the instance's network")
        t -= 1
        cands, p, new = stack.pop()
        del found[order[t]]
        used[cands[p]] = False
        undo(new)
        p += 1
    match[:] = [found[i] for i in range(len(inst))]
    return fwd, match


def _atom_bodies(
    pairs: Sequence[tuple[Diagram, Diagram]],
    names: Sequence[str],
    phases: list[tuple[str, int]],
    coefs: dict[int, str],
    tabs: dict[int, str],
    m_min: int,
    amp: object,
    prefers: Sequence[Mapping[NodeId, int] | None] = (),
) -> list[NetBody]:
    """Qubit-digit bodies of ``pairs``: net_amp_body for a pair whose path sums carry atoms,
    net_quarter_body for one whose reductions take [Quarter] or [Turn] steps, both over the
    coefficients ``amp`` when given, net_body otherwise; pair i's left nodes on the phase
    indices of ``prefers[i]`` when listed."""
    from archytaszx.algebra.pathsum import PathSum
    from archytaszx.semantics.lean_pathsum import _quartered, net_amp_body, net_quarter_body
    from archytaszx.semantics.pathsum_diagram import from_diagram

    out = []
    for i, ((a, b), n) in enumerate(zip(pairs, names, strict=True)):
        pref = prefers[i] if i < len(prefers) else None
        raws = [from_diagram(a, w_nodes=True), from_diagram(b, w_nodes=True)]
        pss = [r for r in raws if isinstance(r, PathSum)]
        if any(r.amps for r in pss):
            out.append(net_amp_body(a, b, n, phases, coefs, tabs, m_min, amp, pref)[0])
        elif len(pss) == 2 and _quartered(*pss):
            out.append(net_quarter_body(a, b, n, phases, coefs, m_min, amp, pref)[0])
        else:
            out.append(net_body(a, b, n, phases, m_min, coefs, pref))
    return out


def _bodies(
    pairs: Sequence[tuple[Diagram, Diagram]],
    names: Sequence[str],
    atoms: bool = False,
    prefers: Sequence[Mapping[NodeId, int] | None] = (),
) -> tuple[list[NetBody], list[tuple[str, int]], bool, dict[int, str]]:
    """The network proofs of ``pairs`` over one environment: qudit bodies on an odd prime, else
    qubit-digit bodies over one phase modulus; whether they are qudit bodies, and the weighted
    spiders' coefficients by phase index. With ``atoms``, pairs with amplitude atoms or
    [Quarter] and [Turn] steps take atom bodies over one coefficient vector ``A``, whose
    definition is the first body's ``head`` and whose atom tables are its ``tabs``, pair i's
    left nodes on the phase indices of ``prefers[i]`` when listed; outside those, symbolic
    bodies (:func:`_sym_bodies`) taken as qudit bodies over their dimension."""
    try:
        return _path_bodies(pairs, names, atoms, prefers)
    except PathSumUnsupported:
        if atoms:
            raise
        bodies = _sym_bodies(pairs, names)
        return bodies, bodies[0].ph_tab, True, {}


def _end_bodies(
    pairs: Sequence[tuple[Diagram, Diagram]], names: Sequence[str]
) -> tuple[list[NetBody], list[tuple[str, int]], bool, dict[int, str]]:
    """:func:`_bodies` of a two-ended chain, atom bodies tried before the symbolic ones."""
    for atoms in (False, True):
        try:
            return _path_bodies(pairs, names, atoms)
        except PathSumUnsupported:
            continue
    return _bodies(pairs, names)


_SYM_MAIN_RE = re.compile(r"^theorem main\s*:\s*\n\s*Equal E (.*) N0 (.*) N1 :=", re.MULTILINE)
"""The statement of a symbolic export's ``main``: its two scalars."""

SYM_LEMMAS = [
    "theorem lkz (L : List (ℕ × ℕ)) (h : ∀ p ∈ L, p.2 = 0) (x : ℕ) :",
    "    (L.lookup x).getD 0 = 0 := by",
    "  induction L with",
    "  | nil => rfl",
    "  | cons p L ih =>",
    "    obtain ⟨a, b⟩ := p",
    "    simp only [List.lookup]",
    "    split",
    "    · simpa using h (a, b) (by simp)",
    "    · exact ih (fun q hq => h q (by simp [hq]))",
    "",
    "theorem symEnv {E' : Env} {s t : ℂ} {A B : Net} (h : Equal E' s A t B) (d : ℕ)",
    "    (hd : ∀ x, E.dimv x = d) (hd' : E'.dimv 0 = d) (hl : ∀ p ∈ E'.labs, p.2 = 0)",
    "    (hph : E'.phase 0 = E.phase 0)",
    "    (hk : ∀ n ∈ A.nodes ++ B.nodes, n.plainKind = true ∧ n.dim = 0 ∧ n.ph = 0) :",
    "    Equal E s A t B :=",
    "  Equal.env h (fun x => by simp only [labDim]; rw [lkz _ hl, hd, hd'])",
    "    (fun n hn => by",
    "      obtain ⟨h1, h2, h3⟩ := hk n hn",
    "      exact ⟨h1, by rw [h2, hd, hd'], by rw [h3, hph]⟩)",
    "",
]
"""Lemmas carrying a symbolic export's equation over plain nodes of dimension and phase index 0
into the chain environment ``E`` of constant dimension."""

SYM_PH_LEMMAS = [
    "theorem symEnvP {E' : Env} {s t : ℂ} {A B : Net} (h : Equal E' s A t B) (d : ℕ)",
    "    (hd : ∀ x, E.dimv x = d) (hd' : E'.dimv 0 = d) (hl : ∀ p ∈ E'.labs, p.2 = 0)",
    "    (hph : E'.phase = E.phase)",
    "    (hk : ∀ n ∈ A.nodes ++ B.nodes, n.plainKind = true ∧ n.dim = 0) :",
    "    Equal E s A t B :=",
    "  Equal.env h (fun x => by simp only [labDim]; rw [lkz _ hl, hd, hd'])",
    "    (fun n hn => by",
    "      obtain ⟨h1, h2⟩ := hk n hn",
    "      exact ⟨h1, by rw [h2, hd, hd'], by rw [hph]⟩)",
    "",
]
"""The lemma carrying a symbolic export's equation over plain nodes of dimension index 0 into
the chain environment ``E`` whose phase vectors are that export's."""

_SYM_PHI_RE = re.compile(r"^  \| (\d+) => fun (\w+) => (.*)$")
_SYM_STEP_RE = re.compile(r"if k = (\d+) then \(\((\d+) : ℝ\) / (\d+)\)")


def _sym_phases(source: str, d: int) -> list[tuple[str, int]]:
    """The phase vector bodies of a symbolic export's ``Φ`` at indices 1, 2, ..., as turn
    tables of length ``d`` over the least common denominator, a multiple of ``d``; raises
    :class:`PathSumUnsupported` on another form."""
    lines = source.splitlines()
    start = lines.index("noncomputable def Φ  : ℕ → ℕ → ℝ")
    rows: dict[int, list[int]] = {}
    end = next(i for i in range(start, len(lines)) if lines[i].startswith("  | _ =>"))
    found = [s for line in lines[start + 1 : end] for s in _SYM_STEP_RE.findall(line)]
    m = math.lcm(d, *(int(den) for _k, _num, den in found))
    for line in lines[start + 1 : end]:
        row = _SYM_PHI_RE.match(line)
        if row is None:
            raise PathSumUnsupported(f"a phase vector of another form: {line}")
        tab = [0] * d
        steps = _SYM_STEP_RE.findall(row[3])
        for k, num, den in steps:
            if int(k) >= d:
                raise PathSumUnsupported("a phase vector past the dimension")
            tab[int(k)] = int(num) * m // int(den) % m
        if not steps and row[3] != "0":
            raise PathSumUnsupported(f"a phase vector of another form: {line}")
        rows[int(row[1])] = tab
    if rows.get(0, [0]) != [0] * d and 0 in rows:
        raise PathSumUnsupported("phase index 0 is not the zero vector")
    return [
        (f"(({rows.get(i, [0] * d)} : List ℕ).getD v 0 : ℕ)", m)
        for i in range(1, max(rows, default=0) + 1)
    ]


def _one_dim(diagram: Diagram) -> int:
    """The one concrete dimension of every leg of ``diagram``; raises
    :class:`PathSumUnsupported` otherwise."""
    dims = {
        leg.dim.to_int() if leg.dim.is_concrete else None
        for node in diagram.nodes.values()
        for direction in (Direction.OUTPUT, Direction.INPUT)
        for leg in node.legs(direction)
    }
    if len(dims) != 1 or None in dims:
        raise PathSumUnsupported(f"the legs carry dimensions {dims}")
    return cast(int, dims.pop())


def _reads_phases(source: str) -> bool:
    """Whether a node of a symbolic export's networks has a phase index other than 0."""
    return any(
        m[5] != "0"
        for ln in source.splitlines()
        if ln.startswith(("def N0 ", "def N1 "))
        for m in _NODE_RE.finditer(ln)
    )


def _phi_text(source: str) -> str:
    """The definition of a symbolic export's ``Φ``."""
    start = source.index("noncomputable def Φ ")
    return source[start : source.index("\n\n", start)]


def _sym_bodies(pairs: Sequence[tuple[Diagram, Diagram]], names: Sequence[str]) -> list[NetBody]:
    """Bodies of ``pairs`` from lean_sym.export_symbolic, each export nested in
    ``ArchytasZX.Export.S<i>`` (the first body's ``pre``) and carried into ``E`` by ``symEnv``;
    ``m`` the dimension."""
    from archytaszx.semantics import lean_sym
    from archytaszx.semantics.kernel import _nest

    out: list[NetBody] = []
    pre: list[str] = []
    for a, b in pairs:
        if _one_dim(a) != _one_dim(b):
            raise PathSumUnsupported("the pair has no one dimension")

    def written(phases: Sequence[PhaseVector] = ()) -> list[str]:
        try:
            return [lean_sym.export_symbolic(a, b, "main", phases=phases) for a, b in pairs]
        except Exception as exc:
            raise PathSumUnsupported(f"no symbolic export: {exc}") from exc

    sources = written()
    phased = [i for i, src in enumerate(sources) if _reads_phases(src)]
    if len(phased) > 1:
        nodes = [n for pair in pairs for x in pair for _, n in sorted(x.nodes.items())]
        sources = written([n.phase for n in nodes if n.phase is not None])
        if len({_phi_text(src) for src in sources}) != 1:
            raise PathSumUnsupported("the symbolic pairs carry different phase tables")
    phi = f"ArchytasZX.Export.S{phased[0]}" if phased else ""
    extra = f", {phi}.Φ" if phi else ""
    rows = _phi_text(sources[phased[0]]).count("\n") if phased else 0
    same = f"(by funext i v; rcases i with {' | '.join(['_'] * rows)} <;> rfl)"
    for i, ((a, _b), name) in enumerate(zip(pairs, names, strict=True)):
        d = _one_dim(a)
        source = sources[i]
        stated = _SYM_MAIN_RE.search(source)
        nets = [
            next((ln for ln in source.splitlines() if ln.startswith(f"def N{t} : Net := ")), "")
            for t in (0, 1)
        ]
        if stated is None or not all(nets):
            raise PathSumUnsupported("the symbolic export has no main over N0 and N1")
        body, _imports, ns = _nest(source, f"S{i}")
        pre += [body, ""]
        lit = [
            line.split(" := ", 1)[1].replace("⟨([", "⟨[", 1).replace("] : List Node), [", "], [", 1)
            for line in nets
        ]
        lines = [
            f"def NL : Net := {lit[0]}",
            f"def NR : Net := {lit[1]}",
            "",
            f"theorem {name} : Equal E ({stated[1]}) NL ({stated[2]}) NR :=",
            *(
                [
                    f"  symEnvP {ns}.main {d} (fun _ => rfl) rfl (by simp only [{ns}.E]; decide)",
                    "    rfl (by decide)" if i == phased[0] else f"    {same} (by decide)",
                ]
                if i in phased
                else [
                    f"  symEnv {ns}.main {d} (fun _ => rfl) rfl (by simp only [{ns}.E]; decide)",
                    f"    (by funext v; simp [{ns}.E, {ns}.Φ, E, Φ{extra}]) (by decide)",
                ]
            ),
            "",
        ]
        labels = _labels(_parse_net(lines, "L")) | _labels(_parse_net(lines, "R"))
        out.append(NetBody(lines, dict.fromkeys(sorted(labels), 0), stated[1], stated[2], d))
    out[0].pre = pre
    if phased:
        out[0].phi = phi
        out[0].ph_tab = _sym_phases(sources[phased[0]], out[0].m)
    return out


def _path_bodies(
    pairs: Sequence[tuple[Diagram, Diagram]],
    names: Sequence[str],
    atoms: bool = False,
    prefers: Sequence[Mapping[NodeId, int] | None] = (),
) -> tuple[list[NetBody], list[tuple[str, int]], bool, dict[int, str]]:
    """:func:`_bodies` by path sums alone."""
    from archytaszx.algebra.pathsum import QuditPathSum
    from archytaszx.semantics.pathsum_diagram import from_diagram

    qudit = isinstance(from_diagram(pairs[0][0]), QuditPathSum)
    phases: list[tuple[str, int]] = []
    coefs: dict[int, str] = {}
    if qudit:
        bodies = [qnet_body(a, b, n, phases) for (a, b), n in zip(pairs, names, strict=True)]
        return bodies, phases, True, coefs
    if atoms:
        from archytaszx.semantics.lean_amp import Coefs

        tabs: dict[int, str] = {}
        first = _atom_bodies(pairs, names, phases, coefs, tabs, 1, None, prefers)
        m = math.lcm(*(body.m for body in first))
        phases, coefs, tabs = [], {}, {}
        amp = Coefs(m)
        bodies = _atom_bodies(pairs, names, phases, coefs, tabs, m, amp, prefers)
        if any(body.m != m for body in bodies):
            raise PathSumUnsupported("the bodies take different phase moduli")
        if amp.values:
            bodies[0].head = amp.lean_def(_scalars())
        bodies[0].tabs = tabs
        return bodies, phases, False, coefs
    bodies = [
        net_body(a, b, n, phases, coefs=coefs) for (a, b), n in zip(pairs, names, strict=True)
    ]
    m = math.lcm(*(body.m for body in bodies))
    if any(body.m != m for body in bodies):
        phases, coefs = [], {}
        bodies = [
            net_body(a, b, n, phases, m, coefs) for (a, b), n in zip(pairs, names, strict=True)
        ]
    return bodies, phases, False, coefs


def export_chain(
    theorem: object,
    values: Mapping[str, int] | None = None,
    name: str = "main",
    checks: Sequence[int] = (2,),
) -> str:
    """Lean 4 source proving, for every ``k``, that the two sides of a chain_window induction are
    equal as ``chainNet`` families (see the module docstring), and at each ``k`` of ``checks``
    that each family's network relabelled is a permutation of the network of the side
    instantiated at ``k`` (instK), the two instances equal; raises :class:`PathSumUnsupported`
    outside that class."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import _peel_step_index, rename_multiplicity
    from archytaszx.semantics.kernel import Theorem
    from archytaszx.semantics.prove import InductionSide, induction_hypothesis, induction_offset

    assert isinstance(theorem, Theorem)
    inf = theorem.inference
    if inf.kind not in ("induction", "induction_offset") or inf.data.get("window") != "cut":
        raise PathSumUnsupported("not an induction settled through a chain cut region")
    data = inf.data
    step = str(data["step"])
    offset = cast("str | None", data.get("offset"))
    vals = dict(values or {})
    exposed = cast(Diagram, data["exposed"])
    own_k, other_k = cast(Diagram, data["own_k"]), cast(Diagram, data["other_k"])
    region = cast("frozenset[NodeId]", data["region"])
    copy_own = frozenset(exposed.nodes) - region
    own_d, other_d = (
        (theorem.lhs, theorem.rhs)
        if data["side"] is InductionSide.START
        else (theorem.rhs, theorem.lhs)
    )
    index = str(data["index"])
    families = (own_k, other_k)
    other_s = other_k
    if offset is not None:
        sym = sp.Symbol(offset, integer=True, nonnegative=True)
        families = (
            induction_hypothesis(own_d, index, step),
            induction_hypothesis(other_d, index, step),
        )
        other_s = induction_offset(families[1], step, sym)
    succ_x = rename_multiplicity(other_s, step, Mult(step) + 1)
    peeled = _peel_step_index(succ_x, step)
    if peeled is None:
        raise PathSumUnsupported("the other side's chain box does not peel")
    exposed_x, copy_oth = peeled
    sp_o = _split(exposed, own_k, copy_own, vals, step, offset)
    sp_x = _split(exposed_x, other_k, copy_oth, vals, step, offset)
    side = "start" if data["side"] is InductionSide.START else "goal"
    other = "goal" if side == "start" else "start"
    return _export_splits(sp_o, sp_x, families, step, vals, checks, name, side, other, offset)


def _closed_ends(family: Diagram) -> tuple[Diagram, int]:
    """``family`` with a phaseless Z(1 -> 1) between each open boundary slot that holds a link
    port of its one chain box and that port, and the number of spiders added."""
    from archytaszx.diagram.generators import Z_SPIDER

    (box,) = family.bang_boxes.values()
    ends = {r for link in box.links for r in link}
    out = family.copy()
    added = 0

    def held(refs: Sequence[PortRef]) -> list[PortRef]:
        nonlocal added
        slots = []
        for ref in refs:
            if ref not in ends:
                slots.append(ref)
                continue
            node = family.nodes[ref.node_id]
            dim = node.legs(ref.direction)[ref.index].dim
            z = out.add_node(Z_SPIDER, [dim], [dim])
            is_out = ref.direction is Direction.OUTPUT
            out.add_wire(ref, PortRef(z, Direction.INPUT if is_out else Direction.OUTPUT, 0))
            slots.append(PortRef(z, ref.direction, 0))
            added += 1
        return slots

    outs, ins = held(family.boundary_outputs), held(family.boundary_inputs)
    out.set_boundary_outputs(outs)
    out.set_boundary_inputs(ins)
    return out, added


def _peeled_split(family: Diagram, step: str, vals: Mapping[str, int], ends: bool) -> _Split:
    """:func:`_split` of ``family`` at the last copy of its one chain box."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import _peel_step_index, rename_multiplicity

    peeled = _peel_step_index(rename_multiplicity(family, step, Mult(step) + 1), step)
    if peeled is None:
        raise PathSumUnsupported("a side's chain box does not peel")
    return _split(peeled[0], family, peeled[1], vals, step, ends=ends)


def _cut_alike(left: _Split, right: _Split) -> list[_Split]:
    """A two-ended and a one-ended split, both started one copy later, the one-ended side's
    copies cut at the first wire where its base and its copy equal the other side's; raises
    :class:`PathSumUnsupported` when no wire does."""
    from archytaszx.semantics.decide import EqualityVerdict, decide_general

    if bool(left.tail) == bool(right.tail):
        raise PathSumUnsupported("not one two-ended and one one-ended chain")
    two = _advanced(left if left.tail else right)
    one = right if left.tail else left
    for wire in sorted(one.copies[0].wires, key=lambda w: w.sort_key()):
        for ends in ((wire.a, wire.b), (wire.b, wire.a)):
            try:
                cut = _advanced(one, ends)
                pairs = ((two.base, cut.base), (two.copies[0], cut.copies[0]))
                if all(decide_general(a, b).verdict is EqualityVerdict.EQUAL for a, b in pairs):
                    return [two, cut] if left.tail else [cut, two]
            except PathSumUnsupported:
                continue
    raise PathSumUnsupported("no wire of the copy cuts the two chains alike")


@same_boundary(PathSumUnsupported)
def export_ends(
    left: Diagram,
    right: Diagram,
    values: Mapping[str, int] | None = None,
    name: str = "main",
    checks: Sequence[int] = (2,),
) -> str:
    """Lean 4 source proving, for every ``k``, that two families, each a chain box of one link
    hung between two outside nodes or open boundary slots (:func:`_closed_ends`, the spiders
    dropped at the instances by ``Equal.dropSpider``), one side's possibly open at its top (both
    then from ``k = 1`` by :func:`_cut_alike`), are equal as ``endsNet`` families
    (ArchytasZX/ChainEnds.lean):
    the base pair and one period of copy pairs by path sums, ``ends_equal`` for every ``k``,
    the identity at the top dropped by ``Equal.dropLink`` and the instances at each ``k`` of
    ``checks`` linked as in :func:`export_chain`; raises :class:`PathSumUnsupported` outside
    that class."""
    vals = dict(values or {})
    steps = set()
    for fam in (left, right):
        if len(fam.bang_boxes) != 1:
            raise PathSumUnsupported("a side has no single chain box")
        (box,) = fam.bang_boxes.values()
        names = {str(x) for x in box.multiplicity.free_symbols}
        if len(names) != 1 or len(box.links) != 1:
            raise PathSumUnsupported("the chain box has no single index or link")
        steps |= names
    if len(steps) != 1:
        raise PathSumUnsupported("the two sides' boxes have different indices")
    (step,) = steps
    closed = [_closed_ends(fam) for fam in (left, right)]

    def written(splits: Sequence[_Split], spiders: tuple[int, int]) -> str:
        if any(k < splits[0].shift for k in checks):
            raise PathSumUnsupported("an instance below the chain's first copy")
        ends = splits[0], splits[1], (left, right), step, vals, checks, name
        return _export_splits(*ends, "left", "right", None, spiders)

    try:
        return written(
            [_peeled_split(fam, step, vals, True) for fam, _n in closed],
            (closed[0][1], closed[1][1]),
        )
    except PathSumUnsupported:
        if not any(n for _fam, n in closed):
            raise
    splits = []
    for fam in (left, right):
        try:
            splits.append(_peeled_split(fam, step, vals, True))
        except PathSumUnsupported:
            splits.append(_peeled_split(fam, step, vals, False))
    return written(_cut_alike(splits[0], splits[1]), (0, 0))


def _export_splits(
    sp_o: _Split,
    sp_x: _Split,
    families: tuple[Diagram, Diagram],
    step: str,
    vals: Mapping[str, int],
    checks: Sequence[int],
    name: str,
    side: str,
    other: str,
    offset: str | None,
    spiders: tuple[int, int] = (0, 0),
) -> str:
    """The Lean source of :func:`export_chain` and :func:`export_ends` from the two sides'
    splits, ``spiders`` of each side's base added by :func:`_closed_ends`."""
    ends = bool(sp_o.tail)
    if (sp_o.base_cut, sp_o.copy_in, sp_o.copy_out, sp_o.tail) != (
        sp_x.base_cut,
        sp_x.copy_in,
        sp_x.copy_out,
        sp_x.tail,
    ):
        raise PathSumUnsupported("the two sides' cut and link positions differ")
    if sp_o.shift != sp_x.shift or any(k < sp_o.shift for k in checks):
        raise PathSumUnsupported("the two sides' chains start at different k")
    period = math.lcm(len(sp_o.copies), len(sp_x.copies))
    ratio = exact(sp_o.ratio ** (period // len(sp_o.copies)))
    if simplify(ratio - sp_x.ratio ** (period // len(sp_x.copies))) != 0:
        raise PathSumUnsupported("the two sides' copy scalars grow at different rates")
    cols = tuple([_scaled(s_, j) for j in range(period)] for s_ in (sp_o, sp_x))
    pairs = [(sp_o.base, sp_x.base), *zip(cols[0], cols[1], strict=True)]
    names = ["baseEq", *("copyEq" for _ in range(period))]
    bodies, phases, qudit, coefs = (_end_bodies if ends else _bodies)(pairs, names)
    base, copies = bodies[0], bodies[1:]
    mixed = False
    if qudit:
        dims = str(base.m)
        labs: dict[int, int] = {}
    else:
        labs = {k: v for body in bodies for k, v in body.labs.items()}
        ks = set(labs.values())
        mixed = len(ks) > 1
        dims = "2 ^ k" if mixed else f"2 ^ {ks.pop() if ks else 1}"
    cut = [c + (_BASE if mixed else 0) for c in sp_o.base_cut]
    n_copy = len(sp_o.copies[0].boundary_outputs) + len(sp_o.copies[0].boundary_inputs)
    target: dict[int, int] = {}
    for t, j in enumerate(sp_o.copy_in):
        target[j] = cut[t]
    for t, j in enumerate(sp_o.copy_out):
        target[j] = cut[t] + W
    for j in range(n_copy):
        target.setdefault(j, W + _FREE + j)
    pis = []
    for body in copies:
        internal = [x for x in body.labs if x >= n_copy]
        tgt = dict(target)
        for x in internal:
            tgt[x] = W + x
        pis.append(_relabel(set(range(n_copy)) | set(internal), tgt))
    sc = _scalars()

    def model(diagram: Diagram) -> sp.Expr:
        if qudit:
            out = sc.model(diagram.scalar.to_sympy())
            if sc.opaques:
                raise PathSumUnsupported(f"the scalar {diagram.scalar} has no exact Lean form")
            return out
        return _const_model(*constant(diagram.scalar.to_sympy()))

    one = Diagram()
    one.set_scalar(Scalar(ratio))
    r_model = model(one) if ratio != 1 else sp.Integer(1)
    grow = f"({sc.text(r_model)}) ^ (i / {period}) * " if ratio != 1 else ""

    def links() -> list[str]:
        models = tuple(
            (model(sp_.base), [model(c) for c in col])
            for sp_, col in zip((sp_o, sp_x), cols, strict=True)
        )
        return _link_lines(
            cut,
            bodies,
            pis,
            phases,
            qudit,
            base.ph_tab[0][1] if base.ph_tab else base.m,
            families,
            step,
            vals,
            checks,
            models,
            model,
            offset is not None,
            mixed,
            r_model,
            sp_o.shift,
            ends_tl,
            spiders,
            tuple([c.scalar.to_sympy() for c in col] for col in cols),
        )

    if ends and (mixed or offset is not None or len(cut) != 1):
        raise PathSumUnsupported("a two-ended chain over mixed dimensions, offset or many links")
    ends_tl: tuple[list[int], int] | None = None
    if ends:
        b_nodes = _parse_net(base.lines, "L")[0]
        ends_tl = (list(sp_o.tail), b_nodes[0][3] if b_nodes else 0)
    if mixed and sp_o.shift:
        raise PathSumUnsupported("a chain over mixed wire dimensions starts past k = 0")
    if mixed:
        return _export_mixed(
            name, side, other, bodies, phases, coefs, cut, pis, offset is not None, links(), grow
        )
    ns = f"ArchytasZX.ChainProof.{name}"
    sem = "QSem" if qudit else "PSem"
    sym = bool(base.pre)
    support = any("finalS" in ln for body in bodies for ln in body.lines)
    chained = any(ln.startswith("run_chain ") for body in bodies for ln in body.lines)
    linked = links()
    lines = [
        "import ArchytasZX.PathSumQuditNet" if qudit else "import ArchytasZX.PathSumNetW",
        *(["import ArchytasZX.PathSumNetAmp"] if base.head or base.tabs else []),
        *(["import ArchytasZX.PathSumSupport"] if ends and support else []),
        *(["import ArchytasZX.PathSumChain"] if ends and chained else []),
        "import ArchytasZX.ChainEnds" if ends else "import ArchytasZX.ChainInduct",
        *(["import ArchytasZX.ChainDiag"] if any("DBridge." in ln for ln in linked) else []),
        *(["import ArchytasZX"] if sym else []),
        "",
        "/-!",
        f"# Chain induction `{name}`",
        "",
        f"The {side} side (peeled) and the {other} side as chain families: their networks at",
        "`k = 0` and one period of copies proved equal by "
        + ("the symbolic normaliser" if sym else "path sums")
        + ", the copies relabelled onto",
        "the chain labels, and `chain_equal` for every `k`.",
        "-/",
        "",
        *base.pre,
        f"namespace {ns}",
        "",
        f"open ArchytasZX ArchytasZX.{sem}",
        "",
        *(QNET_OPTIONS if qudit else NET_OPTIONS),
        "",
        *(
            [f"instance : Fact (Nat.Prime {base.m}) := ⟨by norm_num⟩", ""]
            if qudit and not sym
            else []
        ),
        *base.head,
        *_phi_alias(net_env(phases, labs, dims, base.m, coefs, base.tabs), base.phi),
        "theorem hD : ∀ x y, labDim E x = labDim E y := fun _ _ => rfl",
        "",
        *(SYM_LEMMAS if sym else []),
        *(SYM_PH_LEMMAS if base.phi else []),
        "namespace Base",
        "",
        *base.lines,
        "end Base",
        "",
    ]
    for j, body in enumerate(copies):
        lines += [f"namespace Copy{j}", "", *body.lines, f"end Copy{j}", ""]
    lines += [
        f"def W : ℕ := {W}",
        f"def cut : List ℕ := {cut}",
        *([f"def tl : List ℕ := {ends_tl[0]}", f"def dz : ℕ := {ends_tl[1]}"] if ends_tl else []),
        *(f"def πC{j} : List (ℕ × ℕ) := {pi}" for j, pi in enumerate(pis)),
        "",
        "def cOt : List Net := ["
        + ", ".join(f"Copy{j}.NL.mapL (ren πC{j})" for j in range(period))
        + "]",
        "def cXt : List Net := ["
        + ", ".join(f"Copy{j}.NR.mapL (ren πC{j})" for j in range(period))
        + "]",
        "noncomputable def aOt : List ℂ := [" + ", ".join(f"({b.s_l})" for b in copies) + "]",
        "noncomputable def aXt : List ℂ := [" + ", ".join(f"({b.s_r})" for b in copies) + "]",
        "",
        "def cO (i : ℕ) : Net := perIdx cOt ⟨[], [], []⟩ i",
        "def cX (i : ℕ) : Net := perIdx cXt ⟨[], [], []⟩ i",
        f"noncomputable def aO (i : ℕ) : ℂ := {grow}perIdx aOt 1 i",
        f"noncomputable def aX (i : ℕ) : ℂ := {grow}perIdx aXt 1 i",
        "",
    ]
    if grow:
        lines += [
            "theorem copyS (c : ℂ) {a b : ℂ} {X Y : Net} (h : Equal E a X b Y) :",
            "    Equal E (c * a) X (c * b) Y :=",
            "  ⟨h.1, fun σ hσ => by rw [mul_assoc, h.2 σ hσ, ← mul_assoc]⟩",
            "",
        ]
    for j, body in enumerate(copies):
        lines += [
            (
                f"theorem copyEq{j} : Equal E ({body.s_l}) (Copy{j}.NL.mapL (ren πC{j})) "
                f"({body.s_r}) (Copy{j}.NR.mapL (ren πC{j})) :="
            ),
            (
                f"  Equal.mapL E _ (ren_injective πC{j} (by decide) (by decide)) "
                f"(fun _ => hD _ _) Copy{j}.copyEq"
            ),
            "",
        ]
    lines += [
        "theorem copyEq : ∀ i, Equal E (aO i) (cO i) (aX i) (cX i) := by",
        "  intro i",
        f"  have h := Nat.mod_lt i (show 0 < {period} by norm_num)",
        "  simp only [aO, aX, cO, cX, perIdx, aOt, aXt, cOt, cXt, List.length_cons,",
        "    List.length_nil]",
        f"  generalize i % {period} = j at h ⊢",
        "  interval_cases j",
        *(f"  · exact {'copyS _ ' if grow else ''}copyEq{j}" for j in range(period)),
        "",
        "theorem hcO : ∀ i, copyOK W cut (cO i) = true :=",
        "  perIdx_all cOt _ (fun c => copyOK W cut c = true) (by decide) (by decide)",
        "theorem hcX : ∀ i, copyOK W cut (cX i) = true :=",
        "  perIdx_all cXt _ (fun c => copyOK W cut c = true) (by decide) (by decide)",
        "",
    ]
    if ends_tl:
        lines += [
            f"/-- The {side} and {other} two-ended families agree at every `k`. -/",
            "theorem main : ∀ k, Equal E",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range k, aO i) (endsNet W cut tl dz Base.NL cO k)",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range k, aX i)",
            "    (endsNet W cut tl dz Base.NR cX k) :=",
            "  ends_equal E W cut tl dz _ _ _ _ hD (by decide) hcO (by decide) hcX (by decide)",
            "    (by decide) _ _ _ _ Base.baseEq copyEq",
            "",
        ]
    elif offset is None:
        lines += [
            f"/-- The {side} and {other} families agree at every `k`. -/",
            "theorem main : ∀ k, Equal E",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range k, aO i) (chainNet W cut Base.NL cO k)",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range k, aX i) (chainNet W cut Base.NR cX k) :=",
            "  chain_equal E W cut _ _ _ _ hD (by decide) hcO (by decide) hcX _ _ _ _",
            "    Base.baseEq copyEq",
            "",
        ]
    else:
        lines += [
            f"/-- The {side} and {other} families agree at every `k` with copy index read",
            "as `index + s` for every `s`: level `j` of `k` carries copy `s + k - 1 - j`. -/",
            "theorem main : ∀ s k, Equal E",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range k, aO (s + k - 1 - i))",
            "    (chainNet W cut Base.NL (fun j => cO (s + k - 1 - j)) k)",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range k, aX (s + k - 1 - i))",
            "    (chainNet W cut Base.NR (fun j => cX (s + k - 1 - j)) k) :=",
            "  fun s k => chain_equal E W cut _ (fun j => cO (s + k - 1 - j)) _",
            "    (fun j => cX (s + k - 1 - j)) hD (by decide) (fun _ => hcO _) (by decide)",
            "    (fun _ => hcX _) _ _ (fun j => aO (s + k - 1 - j)) (fun j => aX (s + k - 1 - j))",
            "    Base.baseEq (fun _ => copyEq _) k",
            "",
        ]
    lines += [*linked, f"end {ns}", ""]
    return "\n".join(lines)


def _phi_alias(env: list[str], phi: str) -> list[str]:
    """``env`` with its ``Φ`` replaced by ``phi``'s when ``phi`` is not empty."""
    if not phi:
        return env
    start = env.index("noncomputable def Φ : ℕ → ℕ → ℝ")
    end = env.index("", start)
    return [*env[:start], f"noncomputable def Φ : ℕ → ℕ → ℝ := {phi}.Φ", *env[end:]]


def _scaled(split: _Split, j: int) -> Diagram:
    """Copy ``j`` of ``split``: copy ``j mod P`` with its scalar times the ratio to the power
    ``j div P``."""
    p = len(split.copies)
    copy = split.copies[j % p]
    if j < p or split.ratio == 1:
        return copy
    out = copy.copy()
    out.set_scalar(Scalar(exact(copy.scalar.to_sympy() * split.ratio ** (j // p))))
    return out


def _chain_text(net: NetT) -> str:
    """Lean's ``Net`` literal of ``net``."""
    nodes = ", ".join(f"⟨{k}, {list(o)}, {list(i)}, {d}, {ph}⟩" for k, o, i, d, ph in net[0])
    return f"⟨[{nodes}], {net[1]}, {net[2]}⟩"


def _labels(net: NetT) -> set[int]:
    """Every label of ``net``."""
    return {x for nd in net[0] for x in (*nd[1], *nd[2])} | set(net[1]) | set(net[2])


def _export_mixed(
    name: str,
    side: str,
    other: str,
    bodies: Sequence[NetBody],
    phases: Sequence[tuple[str, int]],
    coefs: Mapping[int, str],
    cut: Sequence[int],
    pis: Sequence[Sequence[tuple[int, int]]],
    offset: bool,
    links: Sequence[str],
    grow: str = "",
) -> str:
    """:func:`export_chain`'s Lean source over mixed qubit wire dimensions
    (ArchytasZX/ChainMixed.lean): each body proved under its own labels' digit counts, the
    base networks shifted by ``_BASE``, the copies relabelled onto the chain labels,
    ``chain_equal_lv`` over ``lvEnv E W C B k`` (C the copy labels in ``[W, 2 W)``, B the base
    labels) for every ``k``, then ``links``; ``grow`` prefixes ``aO i`` and ``aX i``."""
    base, copies = bodies[0], bodies[1:]
    period = len(copies)
    ns = f"ArchytasZX.ChainProof.{name}"
    for body in bodies:
        if any(x >= _BASE for x in body.labs):
            raise PathSumUnsupported("a body label reaches the base shift")
        for tag in ("L", "R"):
            if not _labels(_parse_net(body.lines, tag)) <= set(body.labs):
                raise PathSumUnsupported("a network label has no digit count")
    b_labs = sorted((x + _BASE, d) for x, d in base.labs.items())
    c_labs: dict[int, int] = {}
    c_pis = []
    for body, pi in zip(copies, pis, strict=True):
        moved = sorted((_ren(pi, x), d) for x, d in body.labs.items())
        c_pis.append(moved)
        for x, d in moved:
            if x >= W and c_labs.setdefault(x, d) != d:
                raise PathSumUnsupported("the copies give one chain label two dimensions")
    lines = [
        "import ArchytasZX.PathSumNetW",
        "import ArchytasZX.ChainMixed",
        "",
        "/-!",
        f"# Chain induction `{name}` over mixed wire dimensions",
        "",
        f"The {side} side (peeled) and the {other} side as chain families: each network pair",
        "proved equal by path sums under its own labels, the base shifted and the copies",
        "relabelled onto the chain labels, and `chain_equal_lv` for every `k`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *NET_OPTIONS,
        "",
        *net_env(phases, {}, "2 ^ k", base.m, coefs),
    ]
    for tag, body in [("Base", base), *((f"Copy{j}", b) for j, b in enumerate(copies))]:
        lines += [
            f"namespace {tag}",
            "",
            f"def labsN : List (ℕ × ℕ) := {sorted(body.labs.items())}",
            f"noncomputable def E : Env := {{ {ns}.E with labs := labsN }}",
            "",
            *body.lines,
            f"end {tag}",
            "",
        ]
    lines += [
        f"def W : ℕ := {W}",
        f"def OB : ℕ := {_BASE}",
        f"def cut : List ℕ := {list(cut)}",
        f"def C : List (ℕ × ℕ) := {sorted(c_labs.items())}",
        f"def B : List (ℕ × ℕ) := {b_labs}",
        *(f"def πC{j} : List (ℕ × ℕ) := {pi}" for j, pi in enumerate(pis)),
        *(f"def Cπ{j} : List (ℕ × ℕ) := {m}" for j, m in enumerate(c_pis)),
        "",
        "def bO : Net := Base.NL.mapL (· + OB)",
        "def bX : Net := Base.NR.mapL (· + OB)",
        "def cOt : List Net := ["
        + ", ".join(f"Copy{j}.NL.mapL (ren πC{j})" for j in range(period))
        + "]",
        "def cXt : List Net := ["
        + ", ".join(f"Copy{j}.NR.mapL (ren πC{j})" for j in range(period))
        + "]",
        "noncomputable def aOt : List ℂ := [" + ", ".join(f"({b.s_l})" for b in copies) + "]",
        "noncomputable def aXt : List ℂ := [" + ", ".join(f"({b.s_r})" for b in copies) + "]",
        "",
        "def cO (i : ℕ) : Net := perIdx cOt ⟨[], [], []⟩ i",
        "def cX (i : ℕ) : Net := perIdx cXt ⟨[], [], []⟩ i",
        f"noncomputable def aO (i : ℕ) : ℂ := {grow}perIdx aOt 1 i",
        f"noncomputable def aX (i : ℕ) : ℂ := {grow}perIdx aXt 1 i",
        "",
        "theorem hC : ∀ p ∈ C, W ≤ p.1 ∧ p.1 < 2 * W := by decide",
        "theorem hB : ∀ p ∈ B, p.1 < W := by decide",
        "theorem hcut : ∀ x ∈ cut, x < W ∧",
        "    labDim (lvEnv E W C B 1) (x + W) = labDim (lvEnv E W C B 1) x := by decide",
        "",
        f"theorem baseEq : Equal (lvEnv E W C B 1) ({base.s_l}) bO ({base.s_r}) bX :=",
        "  ((Base.baseEq.relabs (B ++ Base.labsN) (by decide) (by decide)).mapL_on _ (· + OB)",
        "    (fun x y h => by simpa using h) (by decide)).relabs (lvls W C 1 ++ B) (by decide)",
        "    (by decide)",
        "",
    ]
    if grow:
        lines += [
            "theorem copyS (c : ℂ) {F : Env} {a b : ℂ} {X Y : Net} (h : Equal F a X b Y) :",
            "    Equal F (c * a) X (c * b) Y :=",
            "  ⟨h.1, fun σ hσ => by rw [mul_assoc, h.2 σ hσ, ← mul_assoc]⟩",
            "",
        ]
    for j, body in enumerate(copies):
        lines += [
            (
                f"theorem copyEq{j} : Equal (lvEnv E W C B 1) ({body.s_l}) "
                f"(Copy{j}.NL.mapL (ren πC{j})) ({body.s_r}) (Copy{j}.NR.mapL (ren πC{j})) :="
            ),
            f"  ((Copy{j}.copyEq.relabs (Cπ{j} ++ Copy{j}.labsN) (by decide) (by decide)).mapL_on",
            f"    _ (ren πC{j}) (ren_injective πC{j} (by decide) (by decide)) (by decide)).relabs",
            "    (lvls W C 1 ++ B) (by decide) (by decide)",
            "",
        ]
    lines += [
        "theorem copyEq : ∀ i, Equal (lvEnv E W C B 1) (aO i) (cO i) (aX i) (cX i) := by",
        "  intro i",
        f"  have h := Nat.mod_lt i (show 0 < {period} by norm_num)",
        "  simp only [aO, aX, cO, cX, perIdx, aOt, aXt, cOt, cXt, List.length_cons,",
        "    List.length_nil]",
        f"  generalize i % {period} = j at h ⊢",
        "  interval_cases j",
        *(f"  · exact {'copyS _ ' if grow else ''}copyEq{j}" for j in range(period)),
        "",
        "theorem hcO : ∀ i, copyOK W cut (cO i) = true :=",
        "  perIdx_all cOt _ (fun c => copyOK W cut c = true) (by decide) (by decide)",
        "theorem hcX : ∀ i, copyOK W cut (cX i) = true :=",
        "  perIdx_all cXt _ (fun c => copyOK W cut c = true) (by decide) (by decide)",
        "",
    ]
    if not offset:
        lines += [
            f"/-- The {side} and {other} families agree at every `k`. -/",
            "theorem main : ∀ k, Equal (lvEnv E W C B k)",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range k, aO i) (chainNet W cut bO cO k)",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range k, aX i) (chainNet W cut bX cX k) :=",
            "  chain_equal_lv E W cut bO cO bX cX C B hC hB hcut (by decide) hcO (by decide) hcX",
            "    _ _ _ _ baseEq copyEq",
            "",
        ]
    else:
        lines += [
            f"/-- The {side} and {other} families agree at every `k` with copy index read",
            "as `index + s` for every `s`: level `j` of `k` carries copy `s + k - 1 - j`. -/",
            "theorem main : ∀ s k, Equal (lvEnv E W C B k)",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range k, aO (s + k - 1 - i))",
            "    (chainNet W cut bO (fun j => cO (s + k - 1 - j)) k)",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range k, aX (s + k - 1 - i))",
            "    (chainNet W cut bX (fun j => cX (s + k - 1 - j)) k) :=",
            "  fun s k => chain_equal_lv E W cut bO (fun j => cO (s + k - 1 - j)) bX",
            "    (fun j => cX (s + k - 1 - j)) C B hC hB hcut (by decide) (fun _ => hcO _)",
            "    (by decide) (fun _ => hcX _) _ _ (fun j => aO (s + k - 1 - j))",
            "    (fun j => aX (s + k - 1 - j)) baseEq (fun _ => copyEq _) k",
            "",
        ]
    lines += [*links, f"end {ns}", ""]
    return "\n".join(lines)


_COMPILED_NODES = 5000
"""The most nodes of a network literal, or entries of a label tree, compiled as a computable
def."""


def _net_def(name: str, net: str) -> str:
    """The Lean def of the network literal ``net``, noncomputable above :data:`_COMPILED_NODES`
    nodes."""
    kw = "noncomputable def" if net.count("⟨.") > _COMPILED_NODES else "def"
    return f"{kw} {name} : Net := {net}"


POWER_COPIES = 8
"""The copies, at least one period, from which an instance's chain scalar is proved by squarings
of one period's."""


def _power_lines(
    sc: Any,
    model: Callable[[Diagram], sp.Expr],
    base: sp.Expr,
    copies: Sequence[sp.Expr],
    values: Sequence[sp.Expr],
    k: int,
    goal: sp.Expr,
) -> list[str]:
    """Tactic lines closing ``base * (t ^ q * s) = goal``, ``t`` the product of the copy scalars
    ``copies`` (exact values ``values``), ``q = k div P`` and ``s`` the product of the first
    ``k mod P``: ``t ^ j`` as one constant for each prefix ``j`` of ``q``'s binary digits."""
    period = len(copies)
    q, r = divmod(k, period)

    def product(xs: Sequence[sp.Expr]) -> str:
        return " * ".join(f"({sc.text(x)})" for x in xs) or "1"

    def closed(j: int) -> sp.Expr:
        held = Diagram()
        held.set_scalar(Scalar(exact(sp.expand_complex(sp.Mul(*values)) ** j)))
        return model(held)

    t, t_model = f"({product(copies)})", sp.Mul(*copies)
    one = closed(1)
    lines = [f"  have p1 : ({t} : ℂ) ^ 1 = {sc.text(one)} := by"]
    lines += [
        f"    have key : ({sc.text(t_model)} : ℂ) = {sc.text(one)} :=",
        *("      " + ln for ln in sc.prove(t_model, one).splitlines()),
        "    linear_combination key",
    ]
    j, held = 1, one
    for bit in bin(q)[3:]:
        for step in (0, 1) if bit == "1" else (0,):
            to = 2 * j if step == 0 else j + 1
            new = closed(to)
            left, by = (held * held, j) if step == 0 else (held * one, 1)
            pair = f"({sc.text(held)}) * ({sc.text(held if step == 0 else one)})"
            lines += [
                f"  have p{to} : ({t} : ℂ) ^ {to} = {sc.text(new)} := by",
                f"    have key : ({pair} : ℂ) = {sc.text(new)} := by",
                f"      have key : ({sc.text(left)} : ℂ) = {sc.text(new)} :=",
                *("        " + ln for ln in sc.prove(left, new).splitlines()),
                "      linear_combination key",
                f"    exact (pow_add _ {j} {by}).trans ((congrArg₂ (· * ·) p{j} p{by}).trans key)",
            ]
            j, held = to, new
    lhs = base * held * sp.Mul(*copies[:r])
    return [
        *lines,
        f"  rw [p{q}]",
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(goal)} :=",
        *("    " + ln for ln in sc.prove(lhs, goal).splitlines()),
        "  linear_combination key",
    ]


def _tree_text(pairs: Sequence[tuple[int, int]]) -> str:
    """The balanced ``MapT`` of pairs in increasing order of their first entries."""
    if not pairs:
        return ".nil"
    mid = len(pairs) // 2
    a, b = pairs[mid]
    left, right = _tree_text(pairs[:mid]), _tree_text(pairs[mid + 1 :])
    left, right = (x if x == ".nil" else f"({x})" for x in (left, right))
    return f".node {left} {a} {b} {right}"


def _shared_relabel(
    sides: Sequence[tuple[NetT, Mapping[int, int]]],
) -> tuple[list[tuple[int, int]], list[str]]:
    """One relabelling taking both chain networks' boundary labels to their instance positions,
    and the networks read through it."""
    target: dict[int, int] = {}
    labels: set[int] = set()
    for chain, fwd in sides:
        labels |= {x for n in chain[0] for x in (*n[1], *n[2])} | set(chain[1]) | set(chain[2])
        for x in chain[2]:
            if target.setdefault(x, fwd[x]) != fwd[x]:
                raise PathSumUnsupported("the sides name a boundary label differently")
    taken = set(target.values())
    fresh = max(labels | taken) + 1
    for x in sorted((labels - set(target)) & taken):
        target[x], fresh = fresh, fresh + 1
    pi = _relabel(labels, target)
    lab = dict(pi)
    out = []
    for chain, _fwd in sides:
        out.append(_chain_text(_map_net(chain, lambda x: lab.get(x, x))))
    return pi, out


DIAGRAM_NODES = 16_000
"""The most nodes of an instance side stated as a diagram; at 15,807 nodes the Lean check takes
5.6 GB and 1010 s."""


def _diagram_lines(
    tag: str, chain: NetT, fwd: Mapping[int, int], match: Sequence[int], d: Diagram, bound: int
) -> list[str]:
    """The instance ``d`` as the diagram D{tag}, its nodes and wires in the order of the network
    C{tag} (``chain``, its labels at those of ``d`` by ``fwd`` and its nodes at the nodes of ``d``
    by ``match``), the tree t{tag} from the chain's labels to their slots and wires, and br{tag},
    the bridge between them (``DBridge.TreeBr``), the labels below ``bound``."""
    from archytaszx.semantics.lean_net import _diagram_def, _pkey, _wire_chunks

    ports = [*d.boundary_outputs, *d.boundary_inputs]
    nb, m = len(ports), len(d.wires)
    ids = sorted(d.nodes)
    sorted_wires = sorted(d.wires, key=lambda w: w.sort_key())
    wires = [sorted_wires[fwd[x] - nb] for x in chain[1]]
    at = {x: fwd[x] for x in chain[2]} | {x: nb + q for q, x in enumerate(chain[1])}
    order = [ids[i] for i in sorted(range(len(ids)), key=match.__getitem__)]
    width = max([1, *(len(side) for n in d.nodes.values() for side in (n.outputs, n.inputs))])

    def key(r: PortRef) -> int:
        return _pkey(width, (int(r.node_id), r.direction is Direction.OUTPUT, r.index))

    def port(r: PortRef) -> str:
        out = "true" if r.direction is Direction.OUTPUT else "false"
        return f"⟨{int(r.node_id)}, {out}, {r.index}⟩"

    bits = max(
        [1, *(key(r).bit_length() for r in (*ports, *(p for w in wires for p in (w.a, w.b))))]
    )
    slots = 0
    for r in reversed(ports):
        slots = (slots << bits) + key(r)
    packed = int(
        "0" + "".join(f"{key(w.b):0{bits}b}{key(w.a):0{bits}b}" for w in reversed(wires)), 2
    )
    nodes = [
        f"⟨{int(i)}, {kind}, {dim}, {ph}, {[0] * len(o)}, {[0] * len(ins)}⟩"
        for i, (kind, o, ins, dim, ph) in zip(order, chain[0], strict=True)
    ]
    out = _diagram_def(
        f"The {'left' if tag == 'L' else 'right'} side's instance.",
        f"D{tag}",
        nodes,
        [f"({port(w.a)}, {port(w.b)})" for w in wires],
        [port(r) for r in d.boundary_outputs],
        [port(r) for r in d.boundary_inputs],
    )
    if len(nodes) > _COMPILED_NODES:
        out = [x.replace("\ndef ", "\nnoncomputable def ", 1) for x in out]
    size, by_chunk = _wire_chunks(tag, width, bits, packed, m)
    dec = "by decide +kernel"
    kw = "noncomputable def" if len(at) > _COMPILED_NODES else "def"
    return [
        *out,
        f"/-- D{tag}'s boundary, packed. -/\ndef BK{tag} : ℕ := 0x{slots:x}",
        *by_chunk,
        f"{kw} t{tag} : MapT := {_tree_text(sorted(at.items()))}",
        f"theorem br{tag} : DBridge.TreeBr {width} {bits} {size} WS{tag} BK{tag} {nb} {nb} {m}",
        f"    {bound} C{tag} t{tag} D{tag} :=",
        f"  ⟨{dec}, {dec}, by decide, by decide, D{tag}_w, {dec}, {dec}, {dec}, {dec}, {dec},",
        f"    {dec}, {dec}⟩",
        "",
    ]


def _boundary_spider(net: NetT, base: int) -> tuple[int, int]:
    """The position of a phaseless Z on two legs, one a boundary label and one a summed label,
    among the last ``base`` nodes of ``net``, and that summed label's position."""
    at = {x: t for t, x in enumerate(net[1])}
    bnd = set(net[2])
    for j in range(len(net[0]) - 1, len(net[0]) - base - 1, -1):
        kind, o, i, _d, ph = net[0][j]
        if kind == ".Z" and ph == 0 and len(o) == len(i) == 1:
            for a, b in ((o[0], i[0]), (i[0], o[0])):
                if a in at and b in bnd:
                    return j, at[a]
    raise PathSumUnsupported("no spider on the boundary to drop")


def _drop_spider(net: NetT, j: int, t: int) -> NetT:
    """``net`` without node ``j`` and summed label ``t``, that label read as the node's other."""
    _kind, o, i, _d, _ph = net[0][j]
    a = net[1][t]
    b = i[0] if o[0] == a else o[0]
    rest = ([*net[0][:j], *net[0][j + 1 :]], [*net[1][:t], *net[1][t + 1 :]], net[2])
    return _map_net(rest, lambda x: b if x == a else x)


def _link_lines(
    cut: Sequence[int],
    bodies: Sequence[NetBody],
    pis: Sequence[Sequence[tuple[int, int]]],
    phases: Sequence[tuple[str, int]],
    qudit: bool,
    m: int,
    families: tuple[Diagram, Diagram],
    step: str,
    values: Mapping[str, int],
    checks: Sequence[int],
    models: tuple[tuple[sp.Expr, list[sp.Expr]], ...],
    model: Callable[[Diagram], sp.Expr],
    offset: bool = False,
    mixed: bool = False,
    ratio: sp.Expr = _ONE,
    shift: int = 0,
    ends: tuple[list[int], int] | None = None,
    spiders: tuple[int, int] = (0, 0),
    values_of: tuple[Sequence[sp.Expr], ...] = (),
) -> list[str]:
    """For each ``k`` of ``checks``: both sides' instances at ``k`` (the chain networks at
    ``k - shift``) as networks DL, DR, the
    relabellings of the chain networks onto them, their node, summed and boundary permutations
    by ``decide``, instK (the two instances equal under the chain scalars), each side's chain
    scalar at ``k`` equal to its instance's (scalL, scalR) and inst (the two instances equal
    under their own scalars); with ``offset``, the chain networks at offset 0; with ``mixed``,
    the base shifted by ``_BASE``, DR's wires labelled from ``1 << 17`` and both instances
    over ``EK`` (their labels' digit counts, then ``lvEnv E W C B k``'s); with ``ends`` (the
    tail labels and the identity's dimension index), the ``endsNet`` networks C0L, C0R, their
    top identity dropped (hKL, hKR), then ``spiders`` of each side's boundary spiders
    (hZL{i}, hZR{i}); ``values_of`` the exact copy scalars of each side; without ``mixed``,
    sides of at most :data:`DIAGRAM_NODES` nodes have DL, DR as
    diagrams (_diagram_lines) and inst over them by ``DBridge.chain_diagrams``."""
    from archytaszx.semantics.check import instantiate

    sc = _scalars()

    base, copies = bodies[0], bodies[1:]

    def body_of(ph: int) -> str | None:
        return phases[ph - 1][0] if ph else None

    out: list[str] = []
    for k in checks:
        lv = k - shift
        texts: list[tuple[str, list[tuple[int, int]], str]] = []
        chains: list[str] = []
        opened: list[NetT] = []
        dropped: dict[str, list[tuple[NetT, int, int]]] = {}
        scal: list[tuple[str, str, str, sp.Expr]] = []
        powers: dict[str, list[str]] = {}
        treed = not mixed
        dec = "decide +kernel" if treed else "decide"
        sides: list[tuple[NetT, Mapping[int, int]]] = []
        drawn: list[tuple[NetT, Mapping[int, int], Sequence[int], Diagram]] = []
        folded = (
            lv >= max(POWER_COPIES, len(copies)) and ratio == 1 and not offset and bool(values_of)
        )
        digits: dict[int, int] = {}
        for (tag, fam), (m_base, m_copies) in zip(
            zip(("L", "R"), families, strict=True), models, strict=True
        ):
            base_net = _parse_net(base.lines, tag)
            if mixed:
                base_net = _map_net(base_net, functools.partial(int.__add__, _BASE))
            chain = _chain_net(
                cut,
                base_net,
                [
                    _map_net(_parse_net(body.lines, tag), functools.partial(_ren, pi))
                    for body, pi in zip(copies, pis, strict=True)
                ],
                lv,
                offset,
            )
            if ends is not None:
                a, b = cut[0] + lv * W, ends[0][0]
                kept = [x for x in chain[2] if x not in (a, b)]
                opened.append(
                    ([(".I", (a,), (b,), ends[1], 0), *chain[0]], [a, b, *chain[1]], kept)
                )
                chain = (
                    [
                        (
                            kd,
                            tuple(b if x == a else x for x in o),
                            tuple(b if x == a else x for x in i),
                            d,
                            ph,
                        )
                        for kd, o, i, d, ph in chain[0]
                    ],
                    [b, *chain[1]],
                    kept,
                )
                steps = dropped.setdefault(tag, [])
                for _ in range(spiders[0 if tag == "L" else 1]):
                    at_ = _boundary_spider(chain, len(base_net[0]))
                    steps.append((chain, *at_))
                    chain = _drop_spider(chain, *at_)
            inst_d = instantiate(fam, {step: k, **values})
            wire_base = 1 << 17 if mixed and tag == "R" else None
            inst, summed, nb = _instance_net(inst_d, phases, qudit, m, wire_base)
            for _kd, o, i, d, _b in inst:
                for x in (*o, *i):
                    if digits.setdefault(x, d) != d:
                        raise PathSumUnsupported("an instance label has two dimensions")
            lhs = m_base * sp.Mul(
                *(m_copies[i % len(m_copies)] * ratio ** (i // len(m_copies)) for i in range(lv))
            )
            rhs = model(inst_d)
            if folded:
                side_values = values_of[0 if tag == "L" else 1]
                scal.append((tag, sc.text(rhs), "", rhs))
                powers[tag] = _power_lines(sc, model, m_base, m_copies, side_values, lv, rhs)
            else:
                scal.append((tag, sc.text(rhs), sc.prove(lhs, rhs), lhs))
            fwd, match = _iso(chain, inst, body_of)
            labels = {x for n in chain[0] for x in (*n[1], *n[2])} | set(chain[1]) | set(chain[2])
            if sorted(fwd[x] for x in chain[2]) != list(range(nb)):
                raise PathSumUnsupported("the chain boundary is not the instance boundary")
            if treed:
                sides.append((chain, fwd))
                drawn.append((chain, fwd, match, inst_d))
                chains.append(_chain_text(chain))
                continue
            if not mixed:
                target = {x: fwd[x] for x in chain[2]}
                taken = set(target.values())
                fresh = max(labels | taken) + 1
                for x in sorted(labels - set(target)):
                    if x in taken:
                        target[x], fresh = fresh, fresh + 1
                pi = _relabel(labels, target)
                lab = dict(pi)
                nodes = [
                    f"⟨{kd}, {[lab.get(x, x) for x in o]}, {[lab.get(x, x) for x in i]}, {d}, {ph}⟩"
                    for kd, o, i, d, ph in chain[0]
                ]
                ints = [lab.get(x, x) for x in chain[1]]
                texts.append((tag, pi, f"⟨[{', '.join(nodes)}], {ints}, {list(range(nb))}⟩"))
                chains.append(_chain_text(chain))
                continue
            pi = _relabel(labels, fwd)
            nodes = [
                f"⟨{kd}, {list(o)}, {list(i)}, {d}, {chain[0][j][4]}⟩"
                for j, (kd, o, i, d, _b) in sorted(
                    zip(match, inst, strict=True), key=lambda p: p[0]
                )
            ]
            ints = [fwd[x] for x in chain[1]]
            if sorted(ints) == sorted(summed):
                summed = ints
            texts.append((tag, pi, f"⟨[{', '.join(nodes)}], {summed}, {list(range(nb))}⟩"))
            chains.append(_chain_text(chain))
        out += [f"namespace At{k}", ""]
        as_diagrams = treed and all(
            len(c[0]) <= DIAGRAM_NODES and len(c[1]) == len(d.wires) for c, _f, _m, d in drawn
        )
        if treed and not as_diagrams:
            pi, nets = _shared_relabel(sides)
            back = sorted((b, a) for a, b in pi)
            out += [
                f"def πT : MapT := {_tree_text(sorted(pi))}",
                "",
                f"def πU : MapT := {_tree_text(back)}",
                "",
            ]
            for tag, net in zip(("L", "R"), nets, strict=True):
                out += [_net_def(f"D{tag}", net), ""]
        for tag, pi, net in texts:
            out += [f"def π{tag} : List (ℕ × ℕ) := {pi}", _net_def(f"D{tag}", net), ""]
        if not mixed:
            for tag, net in zip(("L", "R"), chains, strict=True):
                out += [_net_def(f"C{tag}", net), ""]
                for r, (whole, _j, _t) in enumerate(dropped.get(tag, ())):
                    out += [_net_def(f"C{tag}z{r}", _chain_text(whole)), ""]
            for tag, whole0 in zip(("L", "R") if opened else (), opened, strict=True):
                top, low = whole0[1][0], whole0[1][1]
                c0 = f"C0{tag}"
                chainz = [f"C{tag}z{i}" for i in range(len(dropped[tag]))] + [f"C{tag}"]
                out += [
                    _net_def(c0, _chain_text(whole0)),
                    "",
                    f"theorem hK{tag} : Equal E 1 {c0} 1 {chainz[0]} := by",
                    f"  have h := Equal.dropLink E {c0}.nodes.tail {c0}.int.tail.tail {c0}.bnd",
                    f"    {top} {low} dz rfl (le_of_eq rfl) (by decide)",
                    f"  rwa [show (⟨⟨.I, [{top}], [{low}], dz, 0⟩ :: {c0}.nodes.tail,",
                    f"      {top} :: {low} :: {c0}.int.tail.tail, {c0}.bnd⟩ : Net) = {c0}",
                    f"      by {dec},",
                    f"    show (⟨{c0}.nodes.tail.map (Node.rename (swapTo {top} {low})), {low} ::",
                    f"      {c0}.int.tail.tail, {c0}.bnd⟩ : Net) = {chainz[0]} by {dec}] at h",
                    "",
                ]
                for r, (whole, at, cut_at) in enumerate(dropped[tag]):
                    cz, to = chainz[r], chainz[r + 1]
                    _kd, outs, ins, dim, _ph = whole[0][at]
                    x = whole[1][cut_at]
                    y = ins[0] if outs[0] == x else outs[0]
                    side = ".inl rfl" if outs[0] == x else ".inr rfl"
                    spider = f"⟨.Z, {list(outs)}, {list(ins)}, {dim}, 0⟩"
                    out += [
                        f"theorem hZ{tag}{r} : Equal E 1 {cz} 1 {to} := by",
                        f"  have h := Equal.dropSpider E ({cz}.nodes.take {at})",
                        f"    ({cz}.nodes.drop {at + 1}) ({cz}.int.take {cut_at})",
                        f"    ({cz}.int.drop {cut_at + 1}) {cz}.bnd {x} {y} {dim} {spider}",
                        f"    ({side}) (fun _ => by first | rfl | simp [E, Φ]) (le_of_eq rfl) rfl",
                        f"    (by decide) (by {dec}) (by {dec})",
                        f"  rwa [show (⟨{cz}.nodes.take {at} ++ {spider} ::",
                        f"      {cz}.nodes.drop {at + 1}, {cz}.int.take {cut_at} ++ {x} ::",
                        f"      {cz}.int.drop {cut_at + 1}, {cz}.bnd⟩ : Net) = {cz} by {dec},",
                        f"    show (⟨({cz}.nodes.take {at} ++ {cz}.nodes.drop {at + 1}).map",
                        f"      (Node.rename (swapTo {x} {y})), {cz}.int.take {cut_at} ++",
                        f"      {cz}.int.drop {cut_at + 1}, {cz}.bnd⟩ : Net) = {to} by {dec}] at h",
                        "",
                    ]

        def family_of(c: str, k: int = k) -> str:
            return f"(fun j => {c} (0 + {k} - 1 - j))" if offset else c

        def arg(a: str, k: int = k) -> str:
            return f"{a} (0 + {k} - 1 - i)" if offset else f"{a} i"

        main_k = f"main 0 {k}" if offset else f"main {lv}"
        bases = ("bO", "bX") if mixed else ("Base.NL", "Base.NR")
        ren = {t: "πT.app" if treed else f"(ren π{t})" for t in "LR"}
        for tag, fam_net in (
            ("L", f"{bases[0]} {family_of('cO')}"),
            ("R", f"{bases[1]} {family_of('cX')}"),
        ):
            chain_k = f"(chainNet W cut {fam_net} {lv}).mapL (ren π{tag})"
            fast = "chainNet_eq_fast W cut" if ends is None else "endsNet_eq_fast W cut tl dz"
            by_net = (
                f"\n  ({fast} _ _ (by {dec}) (fun _ => hc{'O' if tag == 'L' else 'X'} _) _).trans "
                f"(by {dec})"
                if treed
                else "by decide"
            )
            if ends is not None:
                out += [
                    f"theorem hC{tag} : endsNet W cut tl dz {fam_net} {lv} = C0{tag} := {by_net}",
                    "",
                ]
                chain_k = f"C{tag}.mapL {ren[tag]}"
            elif not mixed:
                out += [
                    f"theorem hC{tag} : chainNet W cut {fam_net} {lv} = C{tag} := {by_net}",
                    "",
                ]
                chain_k = f"C{tag}.mapL {ren[tag]}"
            if as_diagrams:
                continue
            out += [
                f"theorem link{tag} : ({chain_k}).nodes.Perm D{tag}.nodes ∧",
                f"    ({chain_k}).int.Perm D{tag}.int ∧ ({chain_k}).bnd.Perm D{tag}.bnd := by",
                f"  refine ⟨?_, ?_, by {dec}⟩ <;>",
                f"    first | exact List.Perm.of_eq (by {dec}) | {dec}",
                "",
            ]
        env = "EK" if mixed else "E"
        if mixed:
            out += [
                f"def instLabs : List (ℕ × ℕ) := {sorted(digits.items())}",
                f"noncomputable def EK : Env := {{ E with labs := instLabs ++ lvls W C {k} ++ B }}",
                "",
            ]
            mapped = [
                f"  have m := ({main_k}).relabs (instLabs ++ lvls W C {k} ++ B) (by decide)",
                "    (by decide)",
                "  have h := Equal.mapL2_on EK (ren πL) (ren πR)",
                "    (ren_injective πL (by decide) (by decide))",
                "    (ren_injective πR (by decide) (by decide)) (by decide) (by decide)",
                "    m (by decide) (by decide)",
            ]
        else:
            mapped = [
                f"  have m := {main_k}",
                "  rw [hCL, hCR] at m",
                *(["  have m := m.close hKL hKR"] if ends is not None else []),
                *(
                    f"  have m := m.close {step_l} {step_r}"
                    for step_l, step_r in itertools.zip_longest(
                        *([f"hZ{t}{i}" for i in range(len(dropped.get(t, ())))] for t in "LR"),
                        fillvalue="(Equal.refl _ _ _)",
                    )
                ),
                *(
                    ["  exact m"]
                    if as_diagrams
                    else [
                        "  have h := Equal.mapL E πT.app",
                        f"    (MapT.app_injective πT πU (by {dec}) (by {dec})) (fun _ => hD _ _) m",
                    ]
                    if treed
                    else [
                        "  have h := Equal.mapL2 E (ren πL) (ren πR)",
                        "    (ren_injective πL (by decide) (by decide))",
                        "    (ren_injective πR (by decide) (by decide)) (fun _ => hD _ _)",
                        "    (fun _ => hD _ _) m (by decide) (by decide)",
                    ]
                ),
            ]
        net_l, net_r = ("CL", "CR") if as_diagrams else ("DL", "DR")
        out += [
            f"/-- Both sides instantiated at `k = {k}` are equal. -/",
            f"theorem instK : Equal {env}",
            f"    (({base.s_l}) * ∏ i ∈ Finset.range {lv}, {arg('aO')}) {net_l}",
            f"    (({base.s_r}) * ∏ i ∈ Finset.range {lv}, {arg('aX')}) {net_r} := by",
            *mapped,
            *(
                []
                if as_diagrams
                else [
                    f"  exact (h.reorderL {env} linkL.1 linkL.2.1 linkL.2.2).reorder {env} linkR.1",
                    "    linkR.2.1 linkR.2.2",
                ]
            ),
            "",
        ]
        for (tag, rhs_text, proof, lhs), (a_tab, b_text) in zip(
            scal, (("aO", base.s_l), ("aX", base.s_r)), strict=True
        ):
            if tag in powers:
                quot, rest = divmod(lv, len(copies))
                out += [
                    f"theorem scal{tag} : ({b_text}) * ∏ i ∈ Finset.range {lv}, {a_tab} i =",
                    f"    {rhs_text} := by",
                    f"  rw [show ({a_tab} : ℕ → ℂ) = perIdx {a_tab}t 1 from rfl,",
                    f"    show Finset.range {lv} =",
                    f"      Finset.range ({a_tab}t.length * {quot} + {rest}) from rfl,",
                    "    prod_perIdx _ _ _ (by decide)]",
                    f"  simp only [{a_tab}t, List.prod_cons, List.prod_nil, List.take_succ_cons,",
                    "    List.take_zero, mul_one]",
                    *powers[tag],
                    "",
                ]
                continue
            key = [
                f"  have key : ({sc.text(lhs)} : ℂ) = {rhs_text} :=",
                *("    " + ln for ln in proof.splitlines()),
                "  all_goals linear_combination key",
            ]
            if rhs_text == "1" or lv == 1:
                key = [
                    "  all_goals",
                    *("  " + ln for ln in key[:-1]),
                    "    linear_combination key",
                ]
            out += [
                f"theorem scal{tag} : ({b_text}) * ∏ i ∈ Finset.range {lv}, {arg(a_tab)} =",
                f"    {rhs_text} := by",
                (
                    f"  simp only [Finset.prod_range_succ, Finset.prod_range_zero, {a_tab}, "
                    f"perIdx, {a_tab}t, List.length_cons, List.length_nil, Nat.reduceAdd, "
                    "Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, one_mul"
                    + (", Nat.reduceSub, zero_add" if offset else "")
                    + (", Nat.reduceDiv]" if ratio != 1 else "]")
                ),
                *key,
                "",
            ]
        doc = f"/-- Both sides instantiated at `k = {k}` are equal, under their own scalars. -/"
        if as_diagrams:
            bound = max(len(c[1]) + len(c[2]) for c, _f, _m, _d in drawn)
            for tag, one in zip("LR", drawn, strict=True):
                out += _diagram_lines(tag, *one, bound)
            out += [
                doc,
                f"theorem inst : DEqual {{ E with labs := DBridge.labs0 {bound} }}",
                f"    ({scal[0][1]}) DL ({scal[1][1]}) DR :=",
                "  DBridge.chain_diagrams (instK.congr_scalar scalL scalR)",
                "    (fun l => (hD l 0).trans (by first | rfl | simp [E, labDim])) brL brR",
                "    (by decide +kernel)",
                "",
                f"end At{k}",
                "",
            ]
            continue
        out += [
            doc,
            f"theorem inst : Equal {env} ({scal[0][1]}) DL ({scal[1][1]}) DR :=",
            "  instK.congr_scalar scalL scalR",
            "",
            f"end At{k}",
            "",
        ]
    return out


def _tree_net(r: int, p: Callable[[int], int], base: NetT, copies: Sequence[NetT], n: int) -> NetT:
    """Lean's ``treeNet W r p base (perIdx copies) n``."""
    net = base
    for t in range(n):

        def plug_map(x: int, t: int = t) -> int:
            y = x + t * W
            return p(t) if y == r + t * W else r + t * W if y == p(t) else y

        c_nodes, c_int, c_bnd = _map_net(copies[t % len(copies)], plug_map)
        net = (
            c_nodes + net[0],
            c_int + [p(t)] + net[1],
            [x for x in net[2] if x != p(t)] + [x for x in c_bnd if x != p(t)],
        )
    return net


def _heap_plug(leaf: int, kids: Sequence[int]) -> Callable[[int], int]:
    """Lean's ``heapPlug W leaf kids``."""

    def p(t: int) -> int:
        return leaf if t == 0 else kids[(t - 1) % len(kids)] + (t - 1) // len(kids) * W

    return p


def _grow_tree(
    base: Diagram, copies: Sequence[Diagram], leaf: int, root: int, kids: Sequence[int], n: int
) -> Diagram:
    """``base`` with ``n`` copies plugged in heap order: copy 0's boundary port ``root`` wired to
    the base's boundary port ``leaf``, copy ``t + 1``'s to child ``kids[t mod b]`` of copy
    ``t / b``; the boundary the unplugged ports in order (outputs, then inputs), the scalar the
    product."""
    out = base.copy()
    bnd = [*base.boundary_outputs, *base.boundary_inputs]
    plugged: set[PortRef] = set()
    placed: list[list[PortRef]] = []
    open_child: list[PortRef] = []
    scalar = base.scalar.to_sympy()
    for t in range(n):
        piece = copies[t % len(copies)]
        id_map: dict[NodeId, NodeId] = {}
        for nid in sorted(piece.nodes):
            node = piece.nodes[nid]
            id_map[nid] = out.add_node(
                node.generator_type,
                [q.dim for q in node.inputs],
                [q.dim for q in node.outputs],
                phase=node.phase,
            )
        for wire in sorted(piece.wires, key=lambda w: w.sort_key()):
            out.add_wire(_moved(wire.a, id_map), _moved(wire.b, id_map))
        p_bnd = [_moved(q, id_map) for q in (*piece.boundary_outputs, *piece.boundary_inputs)]
        target = bnd[leaf] if t == 0 else placed[(t - 1) // len(kids)][(t - 1) % len(kids)]
        out.add_wire(target, p_bnd[root])
        plugged |= {target, p_bnd[root]}
        placed.append([p_bnd[j] for j in kids])
        open_child += [q for j, q in enumerate(p_bnd) if j != root]
        scalar *= piece.scalar.to_sympy()
    ports = [q for q in (*bnd, *open_child) if q not in plugged]
    out.set_boundary_outputs([q for q in ports if q.direction is Direction.OUTPUT])
    out.set_boundary_inputs([q for q in ports if q.direction is Direction.INPUT])
    out.set_scalar(Scalar(scalar))
    return out


def _reorder(diagram: Diagram, order: Sequence[int]) -> Diagram:
    """``diagram`` with boundary position ``i`` moved to ``order[i]``; raises
    :class:`PathSumUnsupported` when an output would land among the inputs or back."""
    outs = list(diagram.boundary_outputs)
    bnd = [*outs, *diagram.boundary_inputs]
    new: list[PortRef | None] = [None] * len(bnd)
    for i, j in enumerate(order):
        new[j] = bnd[i]
    if any(
        (ref is None) or ((j < len(outs)) != (ref.direction is Direction.OUTPUT))
        for j, ref in enumerate(new)
    ):
        raise PathSumUnsupported("the fused tree's boundary does not match the instance's")
    out = diagram.copy()
    refs = cast("list[PortRef]", new)
    out.set_boundary_outputs(refs[: len(outs)])
    out.set_boundary_inputs(refs[len(outs) :])
    return out


def _tree_pis(
    cbodies: Sequence[NetBody], copies: Sequence[tuple[Diagram, Diagram]], root: int
) -> list[list[tuple[int, int]]]:
    """Each copy body's relabelling onto the tree labels: its root port to 0, boundary port
    ``j`` to ``W + _FREE + j``, internal label ``x`` to ``W + x``."""
    first = copies[0][0]
    n_copy = len(first.boundary_outputs) + len(first.boundary_inputs)
    target = {j: W + _FREE + j for j in range(n_copy)}
    target[root] = 0
    pis = []
    for body in cbodies:
        tgt = dict(target)
        internal = [x for x in body.labs if x >= n_copy]
        for x in internal:
            tgt[x] = W + x
        pis.append(_relabel(set(range(n_copy)) | set(internal), tgt))
    return pis


def _tree_nets(
    bodies: Sequence[NetBody],
    copies: Sequence[tuple[Diagram, Diagram]],
    leaf: int,
    root: int,
    kids: Sequence[int],
    n: int,
) -> dict[str, NetT]:
    """Both families' ``treeNet`` after ``n`` copies, by tag L, R."""
    base, cbodies = bodies[0], bodies[1 : 1 + len(copies)]
    pis = _tree_pis(cbodies, copies, root)
    p = _heap_plug(leaf, [W + _FREE + j for j in kids])
    return {
        tag: _tree_net(
            0,
            p,
            _parse_net(base.lines, tag),
            [
                _map_net(_parse_net(b.lines, tag), functools.partial(_ren, pi))
                for b, pi in zip(cbodies, pis, strict=True)
            ],
            n,
        )
        for tag in ("L", "R")
    }


def _tree_count(b: int, depth: int) -> int:
    """The copies of a tree of branching ``b`` and depth ``depth``."""
    return sum(b**j for j in range(depth))


def _fused_tree(
    bodies: Sequence[NetBody],
    phases: Sequence[tuple[str, int]],
    qudit: bool,
    bases: tuple[Diagram, Diagram],
    copies: Sequence[tuple[Diagram, Diagram]],
    leaf: int,
    root: int,
    kids: Sequence[int],
    chk: TreeCheck,
) -> tuple[Diagram, dict[NodeId, int]]:
    """The fan side's base with its copies grown to ``chk.depth``, its boundary ordered as the
    tree side's instance orders the family's boundary labels, and the phase index of the family
    node each of its phased nodes matches."""

    def body_of(ph: int) -> str | None:
        return phases[ph - 1][0] if ph else None

    n = _tree_count(len(kids), chk.depth)
    nets = _tree_nets(bodies, copies, leaf, root, kids, n)
    tree_tag = "L" if chk.fan == "R" else "R"
    tree_inst = chk.left if tree_tag == "L" else chk.right
    inst, _summed, nb = _instance_net(tree_inst, phases, qudit, bodies[0].m)
    fwd_t, _ = _iso(nets[tree_tag], inst, body_of)
    side = 0 if chk.fan == "L" else 1
    grown = _grow_tree(bases[side], [c[side] for c in copies], leaf, root, kids, n)
    g_inst, _gs, g_nb = _instance_net(grown, phases, qudit, bodies[0].m)
    fwd_g, match_g = _iso(nets[chk.fan], g_inst, body_of)
    if g_nb != nb or sorted(fwd_t[x] for x in nets[tree_tag][2]) != list(range(nb)):
        raise PathSumUnsupported("the tree family's boundary is not the instance's")
    back_g = {fwd_g[x]: x for x in nets[chk.fan][2]}
    prefer = {
        nid: nets[chk.fan][0][j][4]
        for nid, j in zip(sorted(grown.nodes), match_g, strict=True)
        if nets[chk.fan][0][j][4]
    }
    return _reorder(grown, [fwd_t[back_g[q]] for q in range(nb)]), prefer


@dataclass
class TreeCheck:
    """A tree family pair linked at ``depth``: both sides instantiated there, ``fan`` (L or R)
    the side whose instance is the fused tree, the other's being the tree itself."""

    depth: int
    left: Diagram
    right: Diagram
    fan: str


def export_tree(
    bases: tuple[Diagram, Diagram],
    copies: Sequence[tuple[Diagram, Diagram]],
    leaf: int,
    root: int,
    kids: Sequence[int],
    name: str = "main",
    checks: Sequence[TreeCheck] = (),
) -> str:
    """Lean 4 source proving two tree families equal after every number of copies
    (ArchytasZX/TreeInduct.lean): ``bases`` the two networks before any copy, boundary position
    ``leaf`` the first plug; ``copies`` one period of copy pairs, boundary position ``root`` the
    copy's parent port and ``kids`` its child ports; copy ``n`` plugged in heap order (onto
    child ``(n - 1) mod b`` of copy ``(n - 1) / b``), so depth ``k`` is ``(b^k - 1) / (b - 1)``
    copies; each pair proved equal by its path sums and ``tree_equal`` for every count. At each
    of ``checks``, ``At{k}.inst`` proves the two instances equal: the tree side's instance a
    relabelling and permutation of its family at depth ``k``, the fan side's family relabelled
    onto the grown tree, which equals the fan instance by its path sums (fusion); raises
    :class:`PathSumUnsupported` outside that class."""
    names = ["baseEq", *("copyEq" for _ in copies)]
    pairs = [(bases[0], bases[1]), *copies]
    bodies, phases, qudit, coefs = _bodies(pairs, names, True)
    base, cbodies = bodies[0], bodies[1:]
    grown = [
        (chk, _fused_tree(bodies, phases, qudit, bases, copies, leaf, root, kids, chk))
        for chk in checks
    ]
    if grown:
        pairs += [(g, chk.right if chk.fan == "R" else chk.left) for chk, (g, _p) in grown]
        names += ["fuseEq" for _ in grown]
        prefers = [None] * (1 + len(copies)) + [p for _c, (_g, p) in grown]
        bodies, phases, qudit, coefs = _bodies(pairs, names, True, prefers)
        base, cbodies = bodies[0], bodies[1 : 1 + len(copies)]
    fusions = bodies[1 + len(copies) :]
    if qudit:
        dims, labs = str(base.m), {}
    else:
        labs = {k: v for body in bodies for k, v in body.labs.items()}
        ks = set(labs.values())
        if len(ks) > 1:
            raise PathSumUnsupported("the tree export needs one wire dimension")
        dims = f"2 ^ {ks.pop() if ks else 1}"
    r = 0
    pis = _tree_pis(cbodies, copies, root)
    period = len(copies)
    ns = f"ArchytasZX.TreeProof.{name}"
    sem = "QSem" if qudit else "PSem"
    support = any("finalS" in ln for body in bodies for ln in body.lines)
    chained = any(ln.startswith("run_chain ") for body in bodies for ln in body.lines)
    lines = [
        "import ArchytasZX.PathSumQuditNet" if qudit else "import ArchytasZX.PathSumNetW",
        *(["import ArchytasZX.PathSumNetAmp"] if base.head or base.tabs else []),
        *(["import ArchytasZX.PathSumSupport"] if support else []),
        *(["import ArchytasZX.PathSumChain"] if chained else []),
        "import ArchytasZX.TreeInduct",
        "",
        "/-!",
        f"# Tree families `{name}`",
        "",
        "Both sides' networks before any copy and one period of copies proved equal by path sums,",
        "the copies relabelled onto the tree labels, and `tree_equal` for every number of copies",
        "in heap order.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        f"open ArchytasZX ArchytasZX.{sem}",
        "",
        *(QNET_OPTIONS if qudit else NET_OPTIONS),
        "",
        *([f"instance : Fact (Nat.Prime {base.m}) := ⟨by norm_num⟩", ""] if qudit else []),
        *base.head,
        *net_env(phases, labs, dims, base.m, coefs, base.tabs),
        "theorem hD : ∀ x y, labDim E x = labDim E y := fun _ _ => rfl",
        "",
        "namespace Base",
        "",
        *base.lines,
        "end Base",
        "",
    ]
    for j, body in enumerate(cbodies):
        lines += [f"namespace Copy{j}", "", *body.lines, f"end Copy{j}", ""]
    lines += [
        f"def W : ℕ := {W}",
        f"def r : ℕ := {r}",
        f"def leaf0 : ℕ := {leaf}",
        f"def kids : List ℕ := {[W + _FREE + j for j in kids]}",
        "def p : ℕ → ℕ := heapPlug W leaf0 kids",
        *(f"def πC{j} : List (ℕ × ℕ) := {pi}" for j, pi in enumerate(pis)),
        "",
        "def cOt : List Net := ["
        + ", ".join(f"Copy{j}.NL.mapL (ren πC{j})" for j in range(period))
        + "]",
        "def cXt : List Net := ["
        + ", ".join(f"Copy{j}.NR.mapL (ren πC{j})" for j in range(period))
        + "]",
        "noncomputable def aOt : List ℂ := [" + ", ".join(f"({b.s_l})" for b in cbodies) + "]",
        "noncomputable def aXt : List ℂ := [" + ", ".join(f"({b.s_r})" for b in cbodies) + "]",
        "",
        "def cO (i : ℕ) : Net := perIdx cOt ⟨[], [], []⟩ i",
        "def cX (i : ℕ) : Net := perIdx cXt ⟨[], [], []⟩ i",
        "noncomputable def aO (i : ℕ) : ℂ := perIdx aOt 1 i",
        "noncomputable def aX (i : ℕ) : ℂ := perIdx aXt 1 i",
        "",
    ]
    for j, body in enumerate(cbodies):
        lines += [
            (
                f"theorem copyEq{j} : Equal E ({body.s_l}) (Copy{j}.NL.mapL (ren πC{j})) "
                f"({body.s_r}) (Copy{j}.NR.mapL (ren πC{j})) :="
            ),
            (
                f"  Equal.mapL E _ (ren_injective πC{j} (by decide) (by decide)) "
                f"(fun _ => hD _ _) Copy{j}.copyEq"
            ),
            "",
        ]
    lines += [
        "theorem copyEq : ∀ i, Equal E (aO i) (cO i) (aX i) (cX i) := by",
        "  intro i",
        f"  have h := Nat.mod_lt i (show 0 < {period} by norm_num)",
        "  simp only [aO, aX, cO, cX, perIdx, aOt, aXt, cOt, cXt, List.length_cons,",
        "    List.length_nil]",
        f"  generalize i % {period} = j at h ⊢",
        "  interval_cases j",
        *(f"  · exact copyEq{j}" for j in range(period)),
        "",
        "theorem hcO : ∀ i, tcopyOK W r (cO i) = true :=",
        "  perIdx_all cOt _ (fun c => tcopyOK W r c = true) (by decide) (by decide)",
        "theorem hcX : ∀ i, tcopyOK W r (cX i) = true :=",
        "  perIdx_all cXt _ (fun c => tcopyOK W r c = true) (by decide) (by decide)",
        "theorem hpO : PlugOK W p Base.NL cO :=",
        "  heap_plugOK W r leaf0 kids Base.NL cOt _ (by decide) hcO (by decide)",
        "theorem hpX : PlugOK W p Base.NR cX :=",
        "  heap_plugOK W r leaf0 kids Base.NR cXt _ (by decide) hcX (by decide)",
        "",
        "/-- Both tree families agree after every number of copies. -/",
        "theorem main : ∀ n, Equal E",
        f"    (({base.s_l}) * ∏ i ∈ Finset.range n, aO i) (treeNet W r p Base.NL cO n)",
        f"    (({base.s_r}) * ∏ i ∈ Finset.range n, aX i) (treeNet W r p Base.NR cX n) :=",
        "  tree_equal E W r p _ _ _ _ hD (by decide) hcO (by decide) hcX hpO hpX _ _ _ _",
        "    Base.baseEq copyEq",
        "",
    ]
    for (chk, (grown_d, _p)), fusion in zip(grown, fusions, strict=True):
        lines += _tree_link(
            chk, grown_d, fusion, bodies, bases, copies, phases, qudit, leaf, root, kids
        )
    lines += [f"end {ns}", ""]
    return "\n".join(lines)


def _scalar_model(qudit: bool) -> Callable[[Diagram], sp.Expr]:
    """A diagram's scalar as a Lean scalar model."""
    sc = _scalars()

    def model(diagram: Diagram) -> sp.Expr:
        if qudit:
            out = sc.model(diagram.scalar.to_sympy())
            if sc.opaques:
                raise PathSumUnsupported(f"the scalar {diagram.scalar} has no exact Lean form")
            return out
        return _const_model(*constant(diagram.scalar.to_sympy()))

    return model


def _tree_link(
    chk: TreeCheck,
    grown: Diagram,
    fusion: NetBody,
    bodies: Sequence[NetBody],
    bases: tuple[Diagram, Diagram],
    copies: Sequence[tuple[Diagram, Diagram]],
    phases: Sequence[tuple[str, int]],
    qudit: bool,
    leaf: int,
    root: int,
    kids: Sequence[int],
) -> list[str]:
    """``At{depth}``: the tree side's instance D, the fusion body (the grown fan tree NL equal
    to the fan instance NR), each family at depth relabelled onto D or NL with its node, summed
    and boundary permutations by ``decide``, instK (D and NL under the family scalars), the
    family scalars equal to D's and the grown tree's, and inst (the two instances equal under
    their own scalars)."""
    sc = _scalars()
    model = _scalar_model(qudit)
    base = bodies[0]

    def body_of(ph: int) -> str | None:
        return phases[ph - 1][0] if ph else None

    n = _tree_count(len(kids), chk.depth)
    nets = _tree_nets(bodies, copies, leaf, root, kids, n)
    tree_tag = "L" if chk.fan == "R" else "R"
    tree_inst = chk.left if tree_tag == "L" else chk.right
    inst, summed, nb = _instance_net(tree_inst, phases, qudit, base.m)
    fwd_t, match_t = _iso(nets[tree_tag], inst, body_of)
    g_nodes, _g_int, g_bnd = _parse_net(fusion.lines, "L")
    if g_bnd != list(range(nb)):
        raise PathSumUnsupported("the grown tree's boundary is not in order")
    g_inst = [(kd, o, i, d, body_of(ph)) for kd, o, i, d, ph in g_nodes]
    seed = {x: fwd_t[x] for x in nets[chk.fan][2]}
    fwd_g, _ = _iso(nets[chk.fan], g_inst, body_of, seed)
    k = chk.depth
    out = [f"namespace At{k}", "", "namespace Fuse", "", *fusion.lines, "end Fuse", ""]
    chain = nets[tree_tag]
    labels = {x for nd in chain[0] for x in (*nd[1], *nd[2])} | set(chain[1]) | set(chain[2])
    nodes = [
        f"⟨{kd}, {list(o)}, {list(i)}, {d}, {chain[0][j][4]}⟩"
        for (kd, o, i, d, _b), j in zip(inst, match_t, strict=True)
    ]
    fan_net = nets[chk.fan]
    fan_labels = (
        {x for nd in fan_net[0] for x in (*nd[1], *nd[2])} | set(fan_net[1]) | set(fan_net[2])
    )
    pi = {tree_tag: _relabel(labels, fwd_t), chk.fan: _relabel(fan_labels, fwd_g)}
    target = {tree_tag: "D", chk.fan: "Fuse.NL"}
    out += [
        f"def π{tree_tag} : List (ℕ × ℕ) := {pi[tree_tag]}",
        f"def D : Net := ⟨[{', '.join(nodes)}], {summed}, {list(range(nb))}⟩",
        f"def π{chk.fan} : List (ℕ × ℕ) := {pi[chk.fan]}",
        "",
    ]
    for tag, fam_net in (("L", "Base.NL cO"), ("R", "Base.NR cX")):
        tree_k = f"(treeNet W r p {fam_net} {n}).mapL (ren π{tag})"
        out += [
            f"theorem link{tag} : ({tree_k}).nodes.Perm {target[tag]}.nodes ∧",
            f"    ({tree_k}).int.Perm {target[tag]}.int ∧",
            f"    ({tree_k}).bnd.Perm {target[tag]}.bnd := by",
            "  decide",
            "",
        ]
    out += [
        f"/-- The two families at depth {k} ({n} copies) on the instance and the grown tree. -/",
        f"theorem instK : Equal E (({base.s_l}) * ∏ i ∈ Finset.range {n}, aO i) {target['L']}",
        f"    (({base.s_r}) * ∏ i ∈ Finset.range {n}, aX i) {target['R']} := by",
        "  have h := Equal.mapL2 E (ren πL) (ren πR)",
        "    (ren_injective πL (by decide) (by decide))",
        "    (ren_injective πR (by decide) (by decide)) (fun _ => hD _ _) (fun _ => hD _ _)",
        f"    (main {n}) (by decide) (by decide)",
        "  exact (h.reorderL E linkL.1 linkL.2.1 linkL.2.2).reorder E linkR.1 linkR.2.1",
        "    linkR.2.2",
        "",
    ]
    side = {"L": 0, "R": 1}
    rhs_of = {tree_tag: sc.text(model(tree_inst)), chk.fan: fusion.s_l}
    rhs_model = {tree_tag: model(tree_inst), chk.fan: model(grown)}
    for tag, a_tab, b_text in (("L", "aO", base.s_l), ("R", "aX", base.s_r)):
        lhs_m = model(bases[side[tag]]) * sp.Mul(
            *(model(copies[t % len(copies)][side[tag]]) for t in range(n))
        )
        proof = sc.prove(lhs_m, rhs_model[tag])
        out += [
            f"theorem scal{tag} : ({b_text}) * ∏ i ∈ Finset.range {n}, {a_tab} i =",
            f"    {rhs_of[tag]} := by",
            (
                f"  simp only [Finset.prod_range_succ, Finset.prod_range_zero, {a_tab}, "
                f"perIdx, {a_tab}t, List.length_cons, List.length_nil, Nat.reduceAdd, "
                "Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, one_mul]"
            ),
            f"  have key : ({sc.text(lhs_m)} : ℂ) = {sc.text(rhs_model[tag])} :=",
            *("    " + ln for ln in proof.splitlines()),
            "  all_goals linear_combination key",
            "",
        ]
    s_t, s_f = sc.text(model(tree_inst)), fusion.s_r
    linked = "instK.congr_scalar scalL scalR"
    if chk.fan == "R":
        stmt, proof_text = f"({s_t}) D ({s_f}) Fuse.NR", f"({linked}).trans Fuse.fuseEq"
    else:
        stmt, proof_text = f"({s_f}) Fuse.NR ({s_t}) D", f"Fuse.fuseEq.symm.trans ({linked})"
    out += [
        f"/-- Both sides instantiated at depth {k} are equal, under their own scalars. -/",
        f"theorem inst : Equal E {stmt} :=",
        f"  {proof_text}",
        "",
        f"end At{k}",
        "",
    ]
    return out


def _tree_side(d: Diagram, index: str, values: Mapping[str, int]) -> tuple[Diagram, Diagram, int]:
    """A tree-box diagram's network before any copy, its copy (boundary: the child ports, then
    the parent port; scalar the box's copy scalar) and the plug's boundary position in the
    first."""
    from archytaszx.semantics.check import instantiate

    boxes = list(d.bang_boxes.values())
    if len(boxes) != 1 or not boxes[0].is_tree or boxes[0].parent is not None:
        raise PathSumUnsupported("the tree side is not one top-level tree box")
    box = boxes[0]
    if box.multiplicity.free_symbols != {index}:
        raise PathSumUnsupported("the tree box has another multiplicity")
    each = sp.Integer(1) if box.copy_scalar is None else box.copy_scalar.to_sympy()
    if each.free_symbols:
        raise PathSumUnsupported("the tree box's copy scalar is not a constant")
    if box.level is not None or box.position is not None or box.index is not None:
        raise PathSumUnsupported("the tree box reads an index")
    if box.tree_parent is None or box.tree_parent.direction is not Direction.INPUT:
        raise PathSumUnsupported("the tree's parent port is no input")
    if any(r.direction is not Direction.OUTPUT for r in box.tree):
        raise PathSumUnsupported("a tree child port is no output")
    scope = box.node_scope
    if any(
        r.node_id in scope and r not in box.tree for r in (*d.boundary_outputs, *d.boundary_inputs)
    ):
        raise PathSumUnsupported("the copy has boundary ports off its child ports")
    base = instantiate(d, {index: 0, **values})
    one = instantiate(d, {index: 1, **values})
    two = instantiate(d, {index: 2, **values})
    copy_ids = frozenset(one.nodes) - frozenset(base.nodes)
    count = (len(two.nodes) - len(base.nodes)) // max(len(copy_ids), 1)
    if simplify(two.scalar.to_sympy() - base.scalar.to_sympy() * each**count) != 0:
        raise PathSumUnsupported("the tree family's scalar is not the copy scalars' product")
    plug = [
        w.b if w.a.node_id in copy_ids else w.a
        for w in one.wires
        if (w.a.node_id in copy_ids) != (w.b.node_id in copy_ids)
    ]
    if len(plug) != 1:
        raise PathSumUnsupported("the copy meets the base off its parent port")
    bnd = [*base.boundary_outputs, *base.boundary_inputs]
    if plug[0] not in bnd:
        raise PathSumUnsupported("the plug is not on the base's boundary")
    root = next(
        r
        for w in one.wires
        for r in (w.a, w.b)
        if r.node_id in copy_ids and (w.a == plug[0] or w.b == plug[0])
    )
    kids = [r for r in (*one.boundary_outputs, *one.boundary_inputs) if r.node_id in copy_ids]
    if any(r.direction is not Direction.OUTPUT for r in kids) or root.direction is not (
        Direction.INPUT
    ):
        raise PathSumUnsupported("the copy's child ports are not its outputs")
    copy = _sub(one, copy_ids, kids, [root])
    copy.set_scalar(Scalar(each))
    return base, copy, bnd.index(plug[0])


def _fan_side(
    d: Diagram, index: str, values: Mapping[str, int], b: int, tree_copy: Diagram
) -> tuple[Diagram, Diagram, int]:
    """A spider with one leg port-boxed ``b^index`` times as a tree: the spider with one copy of
    the leg, its copy a phase-free spider of the same kind with ``b`` output legs and one input
    leg, and the leg's boundary position. For a W node with one output, port-boxed, after
    unboxed nodes: the copy is ``tree_copy`` read as ``c`` W(1 -> b) after a Z with weights
    (:func:`_w_fan_copy`)."""
    from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
    from archytaszx.semantics.check import instantiate

    boxes = list(d.bang_boxes.values())
    if len(boxes) != 1 or boxes[0].node_scope or len(boxes[0].port_scope) != 1:
        raise PathSumUnsupported("the other side is not one spider with one boxed leg")
    box = boxes[0]
    (port,) = tuple(box.port_scope)
    node = d.nodes[port.node_id]
    is_w = node.generator_type.name == W_NODE.name
    if not is_w and (len(d.nodes) != 1 or d.wires):
        raise PathSumUnsupported("the other side is not one spider with one boxed leg")
    k = next((s for s in box.multiplicity.to_sympy().free_symbols if str(s) == index), None)
    if k is None or sp.simplify(box.multiplicity.to_sympy() - b**k) != 0:
        raise PathSumUnsupported(f"the boxed leg's multiplicity is not {b}^{index}")
    if node.generator_type.name not in (Z_SPIDER.name, X_SPIDER.name, W_NODE.name):
        raise PathSumUnsupported("the fanned node is not a Z or X spider or a W node")
    if is_w and (node.num_outputs != 1 or node.num_inputs != 1):
        raise PathSumUnsupported("the W node has more than one output or input")
    base = instantiate(d, {index: 0, **values})
    found = [
        nid
        for nid, n in base.nodes.items()
        if n.generator_type.name == node.generator_type.name
        and any(r.node_id == nid for r in base.boundary_outputs)
    ]
    if len(found) != 1:
        raise PathSumUnsupported("the fanned node is not found at depth 0")
    bid = found[0]
    inst = base.nodes[bid]
    bnd = [*base.boundary_outputs, *base.boundary_inputs]
    legs = [i for i, r in enumerate(bnd) if r.direction is port.direction and r.node_id == bid]
    if port.direction is not Direction.OUTPUT or len(legs) != 1:
        raise PathSumUnsupported("the spider has outputs besides the boxed leg")
    dim = inst.outputs[0].dim
    if is_w:
        return base, _w_fan_copy(tree_copy, dim, b), legs[0]
    copy = Diagram()
    cid = copy.add_node(node.generator_type, [dim], [dim] * b)
    copy.set_boundary_outputs([PortRef(cid, Direction.OUTPUT, j) for j in range(b)])
    copy.set_boundary_inputs([PortRef(cid, Direction.INPUT, 0)])
    return base, copy, legs[0]


def _w_fan_copy(tree_copy: Diagram, dim: Dim, b: int) -> Diagram:
    """``c`` W(1 -> ``b``) after a Z with weights ``w`` (``w_0 = 1``), ``c`` and ``w`` read off
    the contraction of ``tree_copy`` (one input, ``b`` outputs) at the inputs ``j`` with output
    0 at ``j`` and the rest at 0, times its scalar."""
    from archytaszx.semantics.contract_symbolic import _engine_index, contract_symbolic
    from archytaszx.semantics.induction import _w_with_weights

    if len(tree_copy.boundary_inputs) != 1 or len(tree_copy.boundary_outputs) != b:
        raise PathSumUnsupported("the tree copy is not one input and b outputs")
    if not dim.is_concrete:
        raise PathSumUnsupported("the W leg's dimension is not a number")
    tensor = contract_symbolic(tree_copy)
    axes = [_engine_index(a.index) for a in tensor.axes]
    entry = tensor.entry.to_sympy()
    ratios = []
    for j in range(dim.to_int()):
        vals = [j if i == 0 else 0 for i in range(b)] + [j]
        value = entry.xreplace(dict(zip(axes, vals, strict=True)))
        ratios.append(simplify(sp.expand_complex(value)))
    if ratios[0] == 0:
        raise PathSumUnsupported("the tree copy is zero on the all-zero entry")
    weights = {
        j: Scalar(simplify(sp.expand_complex(r / ratios[0]))) for j, r in enumerate(ratios) if j
    }
    weights = {j: w for j, w in weights.items() if w != Scalar.one()}
    return _w_with_weights(dim, b, weights, Scalar(ratios[0]))


def export_tree_theorem(
    theorem: object,
    values: Mapping[str, int] | None = None,
    name: str = "main",
    checks: Sequence[int] = (2,),
) -> str:
    """:func:`export_tree` for a kernel induction through a tree window whose one side is a
    tree box and whose other side is one Z or X spider with a leg port-boxed ``b^n`` times
    (``b`` the tree's branching): the tree side split into its network before any copy and its
    copy, the other side into the spider with one leg and a phase-free fan spider with ``b``
    legs out, both sides instantiated at each depth of ``checks`` and linked; raises
    :class:`PathSumUnsupported` outside that class."""
    from archytaszx.semantics.check import instantiate
    from archytaszx.semantics.kernel import Theorem

    assert isinstance(theorem, Theorem)
    inf = theorem.inference
    if inf.kind != "induction" or inf.data.get("window") != "tree":
        raise PathSumUnsupported("not an induction settled through a tree window")
    index = str(inf.data["index"])
    vals = dict(values or {})
    sides = [theorem.lhs, theorem.rhs]
    trees = [i for i, s in enumerate(sides) if any(b.is_tree for b in s.bang_boxes.values())]
    if len(trees) != 1:
        raise PathSumUnsupported("not exactly one side is a tree box")
    t = trees[0]
    base_t, copy_t, leaf_t = _tree_side(sides[t], index, vals)
    b = len(copy_t.boundary_outputs) + len(copy_t.boundary_inputs) - 1
    base_f, copy_f, leaf_f = _fan_side(sides[1 - t], index, vals, b, copy_t)
    if leaf_t != leaf_f:
        raise PathSumUnsupported("the two sides plug at different boundary positions")
    pairs = [(base_t, base_f), (copy_t, copy_f)] if t == 0 else [(base_f, base_t), (copy_f, copy_t)]
    links = [
        TreeCheck(
            k,
            instantiate(theorem.lhs, {index: k, **vals}),
            instantiate(theorem.rhs, {index: k, **vals}),
            "R" if t == 0 else "L",
        )
        for k in checks
    ]
    return export_tree(pairs[0], [pairs[1]], leaf_t, b, list(range(b)), name, links)


__all__ = ["export_chain", "export_tree", "export_tree_theorem"]
