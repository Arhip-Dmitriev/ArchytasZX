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

"""Structural comparison of two diagrams: id for id, and up to renaming."""

from __future__ import annotations

import copy
import hashlib
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, fields

from archytaszx import trace as _trace
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.bangbox import BangBox
from archytaszx.diagram.generators import (
    X_SPIDER,
    Z_SPIDER,
    DimensionPolicy,
    GeneratorType,
    LegPolicy,
    PhaseSchema,
)
from archytaszx.diagram.graph import (
    BangBoxId,
    Diagram,
    Direction,
    GeneralBoxError,
    Node,
    NodeId,
    PortRef,
    Wire,
)

_SYMMETRIC_GENERATORS = frozenset((Z_SPIDER.name, X_SPIDER.name))
"""The generators whose legs, within one direction, are interchangeable."""

_FLEXSYMMETRIC_GENERATORS = frozenset((Z_SPIDER.name,))
"""The generators whose legs are interchangeable across both directions."""
_TWO = Dim(2)
_LEG = GeneratorType(
    name="leg a box names",
    leg_policy=LegPolicy(),
    phase_schema=PhaseSchema.NONE,
    dimension_policy=DimensionPolicy.ALL_LEGS_EQUAL,
)
"""The node :func:`_with_legs` puts on a leg."""


@dataclass(frozen=True, slots=True)
class StructuralComparison:
    """The outcome of comparing two diagrams id for id: whether they agree, and where they
    first differ."""

    identical: bool
    reason: str


def compare_structure(a: Diagram, b: Diagram) -> StructuralComparison:
    """Compare two diagrams node id for node id, reporting the first difference in a fixed
    check order."""
    if a.family is not None or b.family is not None:
        return _compare_general(a, b)
    if sorted(a.nodes) != sorted(b.nodes):
        only_a = sorted(set(a.nodes) - set(b.nodes))
        only_b = sorted(set(b.nodes) - set(a.nodes))
        return StructuralComparison(
            False, f"node ids differ: only in a {only_a!r}, only in b {only_b!r}"
        )

    for nid in sorted(a.nodes):
        node_a = a.nodes[nid]
        node_b = b.nodes[nid]
        if node_a.generator_type != node_b.generator_type:
            return StructuralComparison(
                False,
                f"node {nid}: generator_type differs: "
                f"{node_a.generator_type.name} vs {node_b.generator_type.name}",
            )
        if node_a.inputs != node_b.inputs:
            left = tuple(p.dim for p in node_a.inputs)
            right = tuple(p.dim for p in node_b.inputs)
            return StructuralComparison(False, f"node {nid}: inputs differs: {left!r} vs {right!r}")
        if node_a.outputs != node_b.outputs:
            left = tuple(p.dim for p in node_a.outputs)
            right = tuple(p.dim for p in node_b.outputs)
            return StructuralComparison(
                False, f"node {nid}: outputs differs: {left!r} vs {right!r}"
            )
        if node_a.phase != node_b.phase:
            left_phase = str(node_a.phase) if node_a.phase is not None else "None"
            right_phase = str(node_b.phase) if node_b.phase is not None else "None"
            return StructuralComparison(
                False, f"node {nid}: phase differs: {left_phase} vs {right_phase}"
            )
        if node_a != node_b:
            return StructuralComparison(False, f"node {nid} differs: {node_a!r} vs {node_b!r}")

    wires_a = a.sorted_wires()
    wires_b = b.sorted_wires()
    if wires_a != wires_b:
        wire_only_a = sorted(a.wires - b.wires, key=Wire.sort_key)
        wire_only_b = sorted(b.wires - a.wires, key=Wire.sort_key)
        return StructuralComparison(
            False, f"wires differ: only in a {wire_only_a!r}, only in b {wire_only_b!r}"
        )

    if sorted(a.bang_boxes) != sorted(b.bang_boxes):
        box_only_a = sorted(set(a.bang_boxes) - set(b.bang_boxes))
        box_only_b = sorted(set(b.bang_boxes) - set(a.bang_boxes))
        return StructuralComparison(
            False, f"bang box ids differ: only in a {box_only_a!r}, only in b {box_only_b!r}"
        )

    for box_id in sorted(a.bang_boxes):
        box_a = a.bang_boxes[box_id]
        box_b = b.bang_boxes[box_id]
        if box_a.multiplicity != box_b.multiplicity:
            return StructuralComparison(
                False,
                f"bang box {box_id}: multiplicity differs: "
                f"{box_a.multiplicity!r} vs {box_b.multiplicity!r}",
            )
        if sorted(box_a.node_scope) != sorted(box_b.node_scope):
            return StructuralComparison(
                False,
                f"bang box {box_id}: node scope differs: "
                f"{sorted(box_a.node_scope)!r} vs {sorted(box_b.node_scope)!r}",
            )
        scope_a = sorted(box_a.port_scope, key=PortRef.sort_key)
        scope_b = sorted(box_b.port_scope, key=PortRef.sort_key)
        if scope_a != scope_b:
            return StructuralComparison(
                False, f"bang box {box_id}: port scope differs: {scope_a!r} vs {scope_b!r}"
            )
        if box_a.parent != box_b.parent:
            return StructuralComparison(
                False,
                f"bang box {box_id}: parent differs: {box_a.parent!r} vs {box_b.parent!r}",
            )
        differing = [
            f.name for f in fields(BangBox) if getattr(box_a, f.name) != getattr(box_b, f.name)
        ]
        if differing:
            shown = ", ".join(
                f"{name} {getattr(box_a, name)!r} vs {getattr(box_b, name)!r}" for name in differing
            )
            return StructuralComparison(False, f"bang box {box_id}: {shown}")

    if a.boundary_inputs != b.boundary_inputs:
        return StructuralComparison(
            False,
            f"boundary inputs differ: {a.boundary_inputs!r} vs {b.boundary_inputs!r}",
        )

    if a.boundary_outputs != b.boundary_outputs:
        return StructuralComparison(
            False,
            f"boundary outputs differ: {a.boundary_outputs!r} vs {b.boundary_outputs!r}",
        )

    if a.scalar != b.scalar:
        return StructuralComparison(False, f"scalar differs: {a.scalar!r} vs {b.scalar!r}")

    items_a = sorted(a.parameters.items(), key=lambda kv: kv[0])
    items_b = sorted(b.parameters.items(), key=lambda kv: kv[0])
    if items_a != items_b:
        return StructuralComparison(
            False, f"parameter environments differ: {items_a!r} vs {items_b!r}"
        )

    return StructuralComparison(True, "identical")


def _general_key(diagram: Diagram) -> tuple[object, ...]:
    """The content of a diagram with general boxes, up to node and box names."""
    assert diagram.family is not None
    return (
        "general",
        diagram.family.key,
        repr(diagram.scalar),
        tuple(sorted(diagram.parameters.items())),
    )


def _compare_general(a: Diagram, b: Diagram) -> StructuralComparison:
    """:func:`compare_structure` when a side has general boxes: the two as written."""
    if a.family is None or b.family is None:
        return StructuralComparison(False, "only one side has general boxes")
    ranges = ("counts", "dimensions", "conditions on the counts", "nodes", "ranges")
    parts = (*ranges, "boxes of nodes", "boxes of legs", "links and boundary", "digits read")
    for what, x, y in zip(parts, a.family.key, b.family.key, strict=True):
        if x != y:
            return StructuralComparison(False, f"the {what} differ")
    if _general_key(a) != _general_key(b):
        return StructuralComparison(False, "scalar or parameters differ")
    return StructuralComparison(True, "identical general form")


def exact_key(value: object) -> object:
    """``value`` as nested tuples with every set sorted, ports by ``PortRef.sort_key``."""
    if isinstance(value, frozenset):
        return tuple(sorted((exact_key(v) for v in value), key=repr))
    if isinstance(value, tuple):
        return tuple(exact_key(v) for v in value)
    if isinstance(value, PortRef):
        return value.sort_key()
    if isinstance(value, (str, int, type(None))):
        return value
    return repr(value)


def box_key(box: BangBox) -> tuple[object, ...]:
    """Every field of ``box`` as nested tuples, ids as they are."""
    return tuple(exact_key(getattr(box, f.name)) for f in fields(box))


def _digest(payload: object) -> str:
    """A hash of ``payload``'s ``repr``, stable across processes."""
    return _digest_text(repr(payload))


def _digest_text(text: str) -> str:
    """The sha256 of ``text``, as 32 hex digits."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:32]


_BOX_TAGS: dict[tuple[object, ...], str] = {}
""":func:`_box_tag` per tuple of the box fields it reads."""


def _box_tag(box: BangBox) -> str:
    """A box's multiplicity with its sheets, cyclic, index, copy-scalar and group marks,
    memoised in :data:`_BOX_TAGS`."""
    key = (
        box.multiplicity,
        box.sheets,
        bool(box.links),
        box.cyclic,
        box.index,
        box.copy_scalar,
        box.pair_index,
        len(box.tree),
        box.level,
        box.position,
        box.feed is not None,
        box.align is not None,
        len(box.groups),
    )
    tag = _BOX_TAGS.get(key)
    if tag is None:
        tag = _box_tag_of(box)
        if len(_BOX_TAGS) >= _MEMO_LIMIT:
            _BOX_TAGS.clear()
        _BOX_TAGS[key] = tag
    return tag


def _box_tag_of(box: BangBox) -> str:
    """:func:`_box_tag` without the table."""
    tag = repr(box.multiplicity) + ("|sheets" if box.sheets else "")
    if box.links:
        tag += "|cyclic" if box.cyclic else "|chain"
    if box.index is not None:
        tag += f"|index:{box.index}"
    if box.copy_scalar is not None:
        tag += f"|scalar:{box.copy_scalar}"
    if box.pair_index is not None:
        tag += f"|pairs:{box.pair_index}"
    if box.tree:
        tag += f"|tree:{len(box.tree)}:{box.level}:{box.position}"
    if box.feed is not None:
        tag += "|fed"
    if box.align is not None:
        tag += "|aligned"
    if box.groups:
        tag += f"|groups:{len(box.groups)}"
    return tag


def _box_named(diagram: Diagram, box_id: BangBoxId, label: dict[NodeId, str]) -> tuple[object, ...]:
    """The box ``box_id`` as another box refers to it: its tag, its ancestors' tags and its scope
    in terms of ``label``."""
    target = diagram.bang_boxes.get(box_id)
    if target is None:
        return ("missing",)
    ports = (
        (label[r.node_id], r.direction.value, r.index)
        for r in target.port_scope
        if r.node_id in label
    )
    return (
        _box_tag(target),
        _box_chain(diagram, target),
        tuple(sorted(label[n] for n in target.node_scope if n in label)),
        tuple(sorted(ports)),
    )


def _references(
    diagram: Diagram, box: BangBox, label: dict[NodeId, str]
) -> tuple[tuple[object, ...], ...]:
    """The boxes ``box`` refers to by id, by :func:`_box_named`, and its feed port."""
    out: list[tuple[object, ...]] = []
    for role, other in (
        ("parent", box.parent),
        ("pairs", box.pair_of),
        ("feed", box.feed),
        ("align", box.align),
    ):
        if other is not None:
            out.append((role, *_box_named(diagram, other, label)))
    ref = box.feed_port
    if ref is not None and ref.node_id in label:
        out.append(("feed port", label[ref.node_id], ref.direction.value, ref.index))
    return tuple(out)


def _box_chain(diagram: Diagram, box: BangBox) -> tuple[str, ...]:
    """The multiplicity reprs of ``box``'s ancestors, outermost last, cut at the first repeat."""
    chain: list[str] = []
    seen: set[BangBoxId] = {box.id}
    parent = box.parent
    while parent is not None and parent in diagram.bang_boxes and parent not in seen:
        seen.add(parent)
        ancestor = diagram.bang_boxes[parent]
        chain.append(_box_tag(ancestor))
        parent = ancestor.parent
    return tuple(chain)


def _symmetric(diagram: Diagram, symmetric_legs: bool) -> bool:
    """Whether leg order is ignored: requested, and no bang box scopes an individual port."""
    return symmetric_legs and not any(box.port_scope for box in diagram.bang_boxes.values())


def named_ports(diagram: Diagram) -> frozenset[PortRef]:
    """The ports the boxes of ``diagram`` name: their port scopes, links, pair, tree and feed
    ports."""
    out: set[PortRef] = set()
    for box in diagram.bang_boxes.values():
        out |= box.port_scope | box.left_ports | box.right_ports
        out.update(box.tree)
        out.update(r for link in box.links for r in link)
        out.update(r for r in (box.tree_parent, box.feed_port) if r is not None)
    return frozenset(out)


def _plain_sheets(diagram: Diagram, box: BangBox) -> bool:
    """Whether ``box`` shares no node with another box and has at most one slot on each side of
    the boundary, so that doubled sheets lay out its copies as one block does."""
    own = box.node_scope | {r.node_id for r in box.port_scope}
    for other in diagram.bang_boxes.values():
        if other.id != box.id and own & (other.node_scope | {r.node_id for r in other.port_scope}):
            return False
    return all(
        sum(r in box.port_scope or r.node_id in box.node_scope for r in side) < 2
        for side in (diagram.boundary_inputs, diagram.boundary_outputs)
    )


def _set_box(diagram: Diagram, box: BangBox, **changes: object) -> None:
    """Replace ``box`` in ``diagram`` by itself with ``changes``, unvalidated."""
    new = copy.copy(box)
    for name, value in changes.items():
        object.__setattr__(new, name, value)
    diagram._bang_boxes[box.id] = new


def _one_sheet(diagram: Diagram) -> Diagram:
    """``diagram`` with the sheets of its :func:`_plain_sheets` boxes dropped."""
    plain = [x for x in diagram.bang_boxes.values() if x.sheets and _plain_sheets(diagram, x)]
    if not plain:
        return diagram
    out = diagram.copy()
    for box in plain:
        _set_box(out, box, sheets=False)
    return out


def _with_legs(diagram: Diagram) -> Diagram:
    """``diagram`` with a node of its own on each Z or X spider leg that a box names, the boxes
    naming that node instead."""
    nodes = diagram.nodes
    named = [
        r
        for r in sorted(named_ports(diagram), key=PortRef.sort_key)
        if r.node_id in nodes and nodes[r.node_id].generator_type.name in _SYMMETRIC_GENERATORS
    ]
    if not named:
        return diagram
    out = diagram.copy()
    to: dict[PortRef, PortRef] = {}
    for ref in named:
        dim = nodes[ref.node_id].legs(ref.direction)[ref.index].dim
        to[ref] = PortRef(out.add_node(_LEG, [dim], [dim]), Direction.OUTPUT, 0)
    for wire in diagram.sorted_wires():
        if wire.a in to or wire.b in to:
            out.remove_wire(wire.a, wire.b)
            out.add_wire(to.get(wire.a, wire.a), to.get(wire.b, wire.b))
    for ref, end in to.items():
        out.add_wire(ref, PortRef(end.node_id, Direction.INPUT, 0))
    out.set_boundary_inputs([to.get(r, r) for r in diagram.boundary_inputs])
    out.set_boundary_outputs([to.get(r, r) for r in diagram.boundary_outputs])
    for box in diagram.bang_boxes.values():
        sets = {
            name: frozenset(to.get(r, r) for r in getattr(box, name))
            for name in ("port_scope", "left_ports", "right_ports")
        }
        _set_box(
            out,
            box,
            **sets,
            links=tuple((to.get(p, p), to.get(q, q)) for p, q in box.links),
            tree=tuple(to.get(r, r) for r in box.tree),
            tree_parent=box.tree_parent and to.get(box.tree_parent, box.tree_parent),
            feed_port=box.feed_port and to.get(box.feed_port, box.feed_port),
        )
    return out


def _ends(diagram: Diagram, symmetric: bool) -> Callable[[PortRef], tuple[str, int]]:
    """A port's direction and index; when ``symmetric``, index -1 at a symmetric generator and
    direction ``*`` at a flexsymmetric one, and beside legs that boxes name also at an X spider
    of dimension 2."""
    if not symmetric:
        return lambda ref: (ref.direction.value, ref.index)
    nodes = diagram.nodes
    loose = {n for n, x in nodes.items() if x.generator_type.name in _SYMMETRIC_GENERATORS}
    flex = {n for n in loose if nodes[n].generator_type.name in _FLEXSYMMETRIC_GENERATORS}
    if named_ports(diagram):
        flex |= {
            n for n in loose if all(p.dim == _TWO for p in (*nodes[n].inputs, *nodes[n].outputs))
        }

    def end(ref: PortRef) -> tuple[str, int]:
        way = "*" if ref.node_id in flex else ref.direction.value
        return way, -1 if ref.node_id in loose else ref.index

    return end


_ZERO_PHASE_KEYS: dict[Dim, str] = {}
"""The digest of the zero phase vector, per leg dimension."""

_NODE_COLOURS: dict[tuple[object, ...], tuple[str, str]] = {}
"""Per (generator name, input ports, output ports, phase digest, symmetric): the ``repr`` of a
node's
colour payload without its boundary and membership entries and its trailing ``)``, and the
colour of a node with neither."""

_MEMO_LIMIT = 1 << 16
"""The most entries :data:`_BOX_TAGS`, :data:`_ZERO_PHASE_KEYS` and :data:`_NODE_COLOURS` hold;
a full table is emptied before the next entry."""


def _phase_key(node: Node) -> str:
    """A node's phase as a string, a Z or X spider's absent phase read as the zero phase vector
    at its leg dimension."""
    if node.phase is not None:
        return node.phase.digest()
    ports = node.inputs or node.outputs
    if ports and node.generator_type.name in _SYMMETRIC_GENERATORS:
        dim = ports[0].dim
        key = _ZERO_PHASE_KEYS.get(dim)
        if key is None:
            key = PhaseVector(dim).digest()
            if len(_ZERO_PHASE_KEYS) >= _MEMO_LIMIT:
                _ZERO_PHASE_KEYS.clear()
            _ZERO_PHASE_KEYS[dim] = key
        return key
    return "None"


def _node_colour(node: Node, symmetric: bool) -> tuple[str, str]:
    """The :data:`_NODE_COLOURS` entry of ``node``, computed on a miss."""
    name = node.generator_type.name
    phase = None if node.phase is None else node.phase.digest()
    key = (name, node.inputs, node.outputs, phase, symmetric)
    hit = _NODE_COLOURS.get(key)
    if hit is not None:
        return hit
    inputs = [repr(port.dim) for port in node.inputs]
    outputs = [repr(port.dim) for port in node.outputs]
    if symmetric and name in _FLEXSYMMETRIC_GENERATORS:
        inputs, outputs = sorted(inputs + outputs), []
    elif symmetric and name in _SYMMETRIC_GENERATORS:
        inputs, outputs = sorted(inputs), sorted(outputs)
    head = repr((name, tuple(inputs), tuple(outputs), _phase_key(node)))[:-1]
    hit = (head, _digest_text(f"{head}, (), ())"))
    if len(_NODE_COLOURS) >= _MEMO_LIMIT:
        _NODE_COLOURS.clear()
    _NODE_COLOURS[key] = hit
    return hit


def _initial_colours(diagram: Diagram, symmetric: bool = False) -> dict[NodeId, str]:
    """A colour per node from its own id-independent data: generator, port dims, phase,
    boundary positions and bang-box membership."""
    end = _ends(diagram, symmetric)
    boundary: dict[NodeId, list[tuple[str, int, int]]] = {nid: [] for nid in diagram.nodes}
    for side, refs in (("in", diagram.boundary_inputs), ("out", diagram.boundary_outputs)):
        for position, ref in enumerate(refs):
            if ref.node_id in boundary:
                direction, index = end(ref)
                boundary[ref.node_id].append((f"{side}:{direction}:{index}", position, 0))

    membership: dict[NodeId, list[tuple[str, ...]]] = {nid: [] for nid in diagram.nodes}
    for box_id in sorted(diagram.bang_boxes):
        box = diagram.bang_boxes[box_id]
        static = (
            _box_tag(box),
            *_box_chain(diagram, box),
        )
        for nid in sorted(box.node_scope):
            if nid in membership:
                membership[nid].append(("node", *static))
        for ref in sorted(box.port_scope, key=PortRef.sort_key):
            if ref.node_id in membership:
                membership[ref.node_id].append(
                    ("port", ref.direction.value, str(ref.index), *static)
                )

    colours: dict[NodeId, str] = {}
    nodes = diagram.nodes
    for nid in sorted(nodes):
        head, plain = _node_colour(nodes[nid], symmetric)
        slots, boxes = boundary[nid], membership[nid]
        if not slots and not boxes:
            colours[nid] = plain
            continue
        key = (head, tuple(sorted(slots)), tuple(sorted(boxes)))
        colour = _PLACED_COLOURS.get(key)
        if colour is None:
            colour = _digest_text(f"{head}, {key[1]!r}, {key[2]!r})")
            if len(_PLACED_COLOURS) >= _MEMO_LIMIT:
                _PLACED_COLOURS.clear()
            _PLACED_COLOURS[key] = colour
        colours[nid] = colour
    return colours


_PLACED_COLOURS: dict[tuple[str, tuple[object, ...], tuple[object, ...]], str] = {}
"""The colour of a node with boundary or membership entries, per (payload head, sorted boundary
entries, sorted membership entries)."""


def _incidence(
    diagram: Diagram, symmetric: bool = False
) -> dict[NodeId, list[tuple[str, int, NodeId, str, int]]]:
    """Each node's wire ends, as ``(own direction, own index, other node, other direction,
    other index)``."""
    nodes = diagram.nodes
    incidence: dict[NodeId, list[tuple[str, int, NodeId, str, int]]] = {nid: [] for nid in nodes}
    end = _ends(diagram, symmetric)
    for wire in diagram.sorted_wires():
        a, b = wire.a, wire.b
        a_dir, a_leg = end(a)
        b_dir, b_leg = end(b)
        if a.node_id in incidence:
            incidence[a.node_id].append((a_dir, a_leg, b.node_id, b_dir, b_leg))
        if b.node_id in incidence:
            incidence[b.node_id].append((b_dir, b_leg, a.node_id, a_dir, a_leg))
    return incidence


def _refine(diagram: Diagram, symmetric: bool = False) -> dict[NodeId, str]:
    """Colours refined by repeated rounds of folding each node's neighbours' colours into
    its own, until the partition stops splitting."""
    return _refine_jointly(((diagram, symmetric),))[0]


def _refine_jointly(parts: tuple[tuple[Diagram, bool], ...]) -> list[dict[NodeId, str]]:
    """:func:`_refine` over the disjoint union of ``parts``: each round ranks the nodes'
    ``(rank, sorted neighbour ranks)`` signatures in sorted order, until the class count stops
    growing; a node's colour is its initial colour and its final rank. Each wire end enters a
    signature as one int ordered as ``(own direction, own index, far rank, far direction, far
    index)``."""
    initial = [_initial_colours(d, sym) for d, sym in parts]
    nodes = [(p, nid) for p, colours in enumerate(initial) for nid in sorted(colours)]
    index = {key: i for i, key in enumerate(nodes)}
    ends: list[list[tuple[str, int, int, str, int]]] = [[] for _ in nodes]
    for p, (d, sym) in enumerate(parts):
        for nid, items in _incidence(d, sym).items():
            ends[index[(p, nid)]] = [
                (od, oi, index[(p, other)], fd, fi) for od, oi, other, fd, fi in items
            ]
    order = {c: r for r, c in enumerate(sorted({initial[p][nid] for p, nid in nodes}))}
    rank = [order[initial[p][nid]] for p, nid in nodes]
    classes = len(order)
    near = {k: r for r, k in enumerate(sorted({(e[0], e[1]) for own in ends for e in own}))}
    far = {k: r for r, k in enumerate(sorted({(e[3], e[4]) for own in ends for e in own}))}
    span = max(len(far), 1)
    stride = (len(nodes) + 1) * span
    packed = [
        [(near[(od, oi)] * stride + far[(fd, fi)], o) for od, oi, o, fd, fi in own] for own in ends
    ]
    for _round in range(len(nodes) + 1):
        if classes == len(nodes):
            break
        sigs = [
            (rank[i], tuple(sorted([base + rank[o] * span for base, o in own])))
            for i, own in enumerate(packed)
        ]
        ranked = {sig: r for r, sig in enumerate(sorted(set(sigs)))}
        if len(ranked) == classes:
            break
        classes = len(ranked)
        rank = [ranked[sig] for sig in sigs]
    out: list[dict[NodeId, str]] = [{} for _ in parts]
    for i, (p, nid) in enumerate(nodes):
        out[p][nid] = f"{initial[p][nid]}.{rank[i]}"
    return out


def _box_descriptors(diagram: Diagram, label: dict[NodeId, str]) -> tuple[tuple[object, ...], ...]:
    """Every bang box rewritten in terms of ``label`` instead of node ids, sorted."""
    descriptors: list[tuple[object, ...]] = []
    for box_id in sorted(diagram.bang_boxes):
        box = diagram.bang_boxes[box_id]
        links = (
            tuple(
                tuple((label[r.node_id], r.direction.value, r.index) for r in link)
                for link in box.links
                if all(r.node_id in label for r in link)
            )
            + tuple(
                sorted(
                    (side, label[r.node_id], r.direction.value, r.index)
                    for side, ports in (("left", box.left_ports), ("right", box.right_ports))
                    for r in ports
                    if r.node_id in label
                )
            )
            + tuple(
                (f"tree{i}", label[r.node_id], r.direction.value, r.index)
                for i, r in enumerate(
                    (*((box.tree_parent,) if box.tree_parent is not None else ()), *box.tree)
                )
                if r.node_id in label
            )
            + _references(diagram, box, label)
            + tuple(("group", tuple(sorted(label[n] for n in g if n in label))) for g in box.groups)
        )
        descriptors.append(
            (
                _box_tag(box),
                _box_chain(diagram, box),
                tuple(sorted(label[nid] for nid in box.node_scope if nid in label)),
                tuple(
                    sorted(
                        (label[ref.node_id], ref.direction.value, ref.index)
                        for ref in box.port_scope
                        if ref.node_id in label
                    )
                ),
                *((links,) if links else ()),
            )
        )
    return tuple(sorted(descriptors, key=repr))


def _profile(
    diagram: Diagram, label: dict[NodeId, str], symmetric: bool = False
) -> tuple[object, ...]:
    """The whole diagram rewritten in terms of ``label`` instead of node ids."""
    place = _ends(diagram, symmetric)

    def end(ref: PortRef) -> tuple[str, str, int]:
        return (label[ref.node_id], *place(ref))

    wires = sorted(
        tuple(sorted((end(wire.a), end(wire.b))))
        for wire in diagram.wires
        if wire.a.node_id in label and wire.b.node_id in label
    )
    return (
        tuple(sorted(label[nid] for nid in label)),
        tuple(wires),
        tuple(end(ref) for ref in diagram.boundary_inputs),
        tuple(end(ref) for ref in diagram.boundary_outputs),
        _box_descriptors(diagram, label),
        repr(diagram.scalar),
        tuple(sorted(diagram.parameters.items())),
    )


@_trace.traced("rewrite.canonical_key")
def canonical_key(diagram: Diagram, *, symmetric_legs: bool = False) -> str:
    """A hashable key for ``diagram`` up to node-id and bang-box-id renaming, from colour
    refinement over the graph's invariants; up to each Z spider's leg order and leg directions
    and each X spider's leg order per direction too when ``symmetric_legs``, the ports that
    boxes name carried along.

    Isomorphic diagrams always share a key; distinct diagrams may collide, so a key match is
    a candidate that :func:`isomorphic` decides.
    """
    if not isinstance(diagram, Diagram):
        raise TypeError(f"canonical_key requires a Diagram, got {type(diagram).__name__}")
    if diagram.family is not None:
        return _digest(_general_key(diagram))
    symmetric = _symmetric(diagram, symmetric_legs)
    if symmetric_legs:
        diagram = _one_sheet(diagram)
    if symmetric:
        diagram = _with_legs(diagram)
    return _digest(_profile(diagram, _refine(diagram, symmetric), symmetric))


def canonical_form(
    diagram: Diagram, *, symmetric_legs: bool = False
) -> tuple[str, tuple[object, ...] | None]:
    """:func:`canonical_key` of ``diagram`` and, when colour refinement gives every node its own
    colour, the profile under those colours, else None. Two diagrams with profiles are
    :func:`isomorphic` (same ``symmetric_legs``) exactly when their profiles are equal."""
    if not isinstance(diagram, Diagram):
        raise TypeError(f"canonical_form requires a Diagram, got {type(diagram).__name__}")
    if diagram.family is not None:
        return _digest(_general_key(diagram)), None
    symmetric = _symmetric(diagram, symmetric_legs)
    if symmetric_legs:
        diagram = _one_sheet(diagram)
    if symmetric:
        diagram = _with_legs(diagram)
    colours = _refine(diagram, symmetric)
    profile = _profile(diagram, colours, symmetric)
    discrete = len(set(colours.values())) == len(colours)
    return _digest(profile), (profile if discrete else None)


_Incidence = dict[NodeId, list[tuple[str, int, NodeId, str, int]]]


def _edges_to(
    near_id: NodeId, ends: list[tuple[str, int, NodeId, str, int]], image: dict[NodeId, NodeId]
) -> Counter[tuple[tuple[int, str, int], tuple[int, str, int]]]:
    """The multiset of wires in ``ends`` whose far node ``image`` maps, as ordered port pairs
    with the near end at ``near_id`` and the far end at its image."""
    edges: Counter[tuple[tuple[int, str, int], tuple[int, str, int]]] = Counter()
    for own_dir, own_index, other, other_dir, other_index in ends:
        if other in image:
            near = (int(near_id), own_dir, own_index)
            far = (int(image[other]), other_dir, other_index)
            edges[(min(near, far), max(near, far))] += 1
    return edges


def _extend(
    order: tuple[NodeId, ...],
    depth: int,
    mapping: dict[NodeId, NodeId],
    used: set[NodeId],
    candidates: dict[NodeId, tuple[NodeId, ...]],
    incidence_a: _Incidence,
    incidence_b: _Incidence,
) -> Iterator[None]:
    """Yield, depth-first from ``depth`` over ``order`` with an explicit stack, once per node
    bijection extending ``mapping`` (held in ``mapping`` at each yield) under which each
    assigned node's wires to assigned nodes are, as a multiset, its image's wires to their
    images."""
    start = depth
    cursor = [0] * (len(order) + 1)
    while True:
        if depth == len(order):
            yield
            if depth == start:
                return
            depth -= 1
            used.discard(mapping.pop(order[depth]))
            continue
        source = order[depth]
        choices = candidates[source]
        while cursor[depth] < len(choices):
            target = choices[cursor[depth]]
            cursor[depth] += 1
            if target in used or len(incidence_b[target]) != len(incidence_a[source]):
                continue
            mapping[source] = target
            used.add(target)
            forward = _edges_to(target, incidence_a[source], mapping)
            backward = _edges_to(target, incidence_b[target], {node: node for node in used})
            if forward == backward:
                break
            used.discard(target)
            del mapping[source]
        else:
            if depth == start:
                return
            depth -= 1
            used.discard(mapping.pop(order[depth]))
            continue
        depth += 1
        cursor[depth] = 0


@_trace.traced("rewrite.isomorphism")
def isomorphic(a: Diagram, b: Diagram, *, symmetric_legs: bool = False) -> bool:
    """Whether a node-id and bang-box-id renaming carries ``a`` onto ``b`` exactly, scalar
    and parameter environment included; up to each Z spider's leg order and leg directions and
    each X spider's leg order per direction too when ``symmetric_legs``, the ports that boxes
    name carried along."""
    return isomorphism(a, b, symmetric_legs=symmetric_legs) is not None


@_trace.traced("rewrite.isomorphism")
def isomorphism(
    a: Diagram, b: Diagram, *, symmetric_legs: bool = False
) -> dict[NodeId, NodeId] | None:
    """The node-id renaming under which :func:`isomorphic` holds, or None. Two general forms
    are compared as written; :class:`~archytaszx.diagram.graph.GeneralBoxError` when they
    differ."""
    if not isinstance(a, Diagram) or not isinstance(b, Diagram):
        raise TypeError(
            f"isomorphic requires two Diagram instances, got {type(a).__name__} "
            f"and {type(b).__name__}"
        )
    if a.family is not None and b.family is not None:
        found = _compare_general(a, b)
        if not found.identical:
            raise GeneralBoxError(f"isomorphism of general boxes is not decided: {found.reason}")
        return {NodeId(i): NodeId(i) for i in range(len(a.family.nodes))}
    if (
        len(a.nodes) != len(b.nodes)
        or len(a.wires) != len(b.wires)
        or len(a.bang_boxes) != len(b.bang_boxes)
        or len(a.boundary_inputs) != len(b.boundary_inputs)
        or len(a.boundary_outputs) != len(b.boundary_outputs)
        or a.scalar != b.scalar
        or sorted(a.parameters.items()) != sorted(b.parameters.items())
    ):
        return None
    symmetric = _symmetric(a, symmetric_legs) and _symmetric(b, symmetric_legs)
    own = a.nodes.keys()
    if symmetric_legs:
        a, b = _one_sheet(a), _one_sheet(b)
    if symmetric:
        a, b = _with_legs(a), _with_legs(b)
        if len(a.nodes) != len(b.nodes):
            return None

    colours_a, colours_b = _refine_jointly(((a, symmetric), (b, symmetric)))
    by_colour: dict[str, list[NodeId]] = {}
    for nid in sorted(colours_b):
        by_colour.setdefault(colours_b[nid], []).append(nid)
    candidates = {nid: tuple(by_colour.get(colours_a[nid], ())) for nid in sorted(colours_a)}
    if any(not choices for choices in candidates.values()):
        return None

    incidence_a = _incidence(a, symmetric)
    incidence_b = _incidence(b, symmetric)
    order = tuple(sorted(colours_a, key=lambda nid: (len(candidates[nid]), colours_a[nid], nid)))

    mapping: dict[NodeId, NodeId] = {}
    identity = {nid: str(int(nid)) for nid in b.nodes}
    target = _profile(b, identity, symmetric)
    for _ in _extend(order, 0, mapping, set(), candidates, incidence_a, incidence_b):
        label = {nid: str(int(mapping[nid])) for nid in mapping}
        if _profile(a, label, symmetric) == target:
            return {nid: to for nid, to in mapping.items() if nid in own}
    return None
