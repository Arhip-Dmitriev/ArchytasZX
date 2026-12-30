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

"""Diagram well-formedness checks: per-port dimension agreement, boundary consistency,
port usage, generator policy conformance, symbol-role collisions, and the parameter
environment.

:func:`validate` is a pure read function from a :class:`~archytaszx.diagram.graph.Diagram` to a
:class:`ValidationReport`, reporting typed issues rather than a bool.

Port usage. Every port of every node must be exactly one of: an endpoint of exactly one
wire, or an entry in the matching boundary list. Over-use is
:class:`IssueKind.PORT_WIRED_TWICE`, :class:`IssueKind.PORT_WIRED_AND_BOUNDARY`, or
:class:`IssueKind.DUPLICATE_BOUNDARY_ENTRY`; a port claimed by neither is
:class:`IssueKind.PORT_UNUSED`, a hard error. The under-use check is skipped for a node
already implicated in an ``UNKNOWN_NODE`` or ``PORT_INDEX_OUT_OF_RANGE`` issue.

Dimension checking is layered the way :meth:`~archytaszx.algebra.dimension.Dim.unify` is,
uniformly for dimensions joined by a wire, shared by one node's legs, or tied to its phase.
Unequal and non-unifiable is a hard error -- :class:`IssueKind.DIMENSION_MISMATCH`,
:class:`IssueKind.DIMENSION_POLICY_VIOLATION`, or
:class:`IssueKind.PHASE_DIMENSION_MISMATCH`. A pair ``unify`` cannot resolve is
:class:`IssueKind.DIMENSION_DEFERRED`; a pair holding only under a binding is
:class:`IssueKind.DIMENSION_BOUND`. Both carry ``deferred=True`` and never fail validation,
and a resolution can report both at once.

``ALL_LEGS_EQUAL`` resolves a node's whole leg set through
:func:`~archytaszx.algebra.dimension.unify_all`, a monotone bindings fixpoint;
``TIED_TO_LEG_DIM``'s phase/leg check resolves through those same bindings. Each residual
``DEFERRED`` pair gets its own issue. ``PRODUCT_OF_LEGS_EQUAL`` instead unifies the product of
the input dims against the product of the output dims, and skips the leg-agreement check.

Diagram-global pass. :func:`_check_dimension_consistency` runs last, so its issues append
after every per-node one. It gathers every dimension equality the diagram asserts -- wire
endpoints by ``Wire.sort_key``, then each node's policy and phase equalities by node id --
and hands them to :func:`~archytaszx.algebra.dimension.solve` as one system. FAILURE is the
hard :class:`IssueKind.DIMENSION_GLOBALLY_INCONSISTENT`; an exhausted budget is the hard
:class:`IssueKind.DIMENSION_GLOBAL_RESOLUTION_EXHAUSTED`. A converged ``DEFERRED`` emits
nothing, each such finding already being reported per node or per wire. The pass is skipped
when the report already carries an ``UNKNOWN_NODE`` or ``PORT_INDEX_OUT_OF_RANGE`` issue.

:class:`IssueKind.NODE_DIMENSION_UNDETERMINED` rejects a node with no legs and no phase
vector, which carries its dimension nowhere.

:class:`IssueKind.SYMBOL_ROLE_COLLISION` rejects a name used in two symbol roles in one
diagram, the roles read off the sympy assumptions each symbol constructor stamps.

Parameter environment. Every name :attr:`~archytaszx.diagram.graph.Diagram.parameters` binds
must be a symbol the diagram carries, in exactly one role, at a value inside that role's
domain. An uncarried name is the deferred :class:`IssueKind.PARAMETER_UNKNOWN_SYMBOL`; an
out-of-domain value is the hard :class:`IssueKind.PARAMETER_VALUE_OUT_OF_DOMAIN`. A name
already reported as a role collision is skipped.

Determinism. Every pass whose issue-append order is observable iterates a snapshot sorted
by :meth:`~archytaszx.diagram.graph.Wire.sort_key` /
:meth:`~archytaszx.diagram.graph.PortRef.sort_key`, never a frozenset directly.

Out of scope: contraction and numeric meaning, and repair.
"""

from __future__ import annotations

import enum
import itertools
from collections import Counter
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra.dimension import (
    Dim,
    DimSubstituteValue,
    DimSymbolKey,
    solve,
    unify_all,
)
from archytaszx.algebra.phase import INDEX, PairPhase
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, Mult, aligned_members, outside_crossings, zip_wires
from archytaszx.diagram.generators import DimensionPolicy, PhaseSchema
from archytaszx.diagram.graph import (
    WIRE_KEYS,
    BangBoxId,
    Diagram,
    Direction,
    Node,
    NodeId,
    Port,
    PortRef,
    Wire,
    incident_state,
    incident_wires,
)


class ValidateError(Exception):
    """Base class for all errors raised by this module."""


class RoleClashError(ValidateError):
    """A name with different roles on the two sides of a comparison."""


class ValidationFailedError(ValidateError):
    """Raised by :func:`validate_or_raise` when a diagram's report contains an error-level issue.

    Carries the offending :class:`ValidationReport` as :attr:`report`.
    """

    def __init__(self, report: ValidationReport) -> None:
        """Build the error from the failing report, formatting its issues into the message."""
        self.report = report
        summary = "; ".join(issue.message for issue in report.errors)
        super().__init__(f"diagram failed validation with {len(report.errors)} issue(s): {summary}")


class IssueKind(enum.Enum):
    """The machine-readable kind of a single validation finding."""

    UNKNOWN_NODE = "unknown_node"
    PORT_INDEX_OUT_OF_RANGE = "port_index_out_of_range"
    DIMENSION_MISMATCH = "dimension_mismatch"
    DIMENSION_DEFERRED = "dimension_deferred"
    DIMENSION_BOUND = "dimension_bound"
    COPY_DIMENSION_ZERO = "copy_dimension_zero"
    PORT_WIRED_TWICE = "port_wired_twice"
    PORT_WIRED_AND_BOUNDARY = "port_wired_and_boundary"
    PORT_UNUSED = "port_unused"
    DUPLICATE_BOUNDARY_ENTRY = "duplicate_boundary_entry"
    BOUNDARY_DIRECTION_MISMATCH = "boundary_direction_mismatch"
    LEG_POLICY_VIOLATION = "leg_policy_violation"
    DIMENSION_POLICY_VIOLATION = "dimension_policy_violation"
    PHASE_DIMENSION_MISMATCH = "phase_dimension_mismatch"
    PHASE_NOT_PERMITTED = "phase_not_permitted"
    NODE_DIMENSION_UNDETERMINED = "node_dimension_undetermined"
    SYMBOL_ROLE_COLLISION = "symbol_role_collision"
    DIMENSION_RESOLUTION_EXHAUSTED = "dimension_resolution_exhausted"
    DIMENSION_GLOBALLY_INCONSISTENT = "dimension_globally_inconsistent"
    DIMENSION_GLOBAL_RESOLUTION_EXHAUSTED = "dimension_global_resolution_exhausted"
    PARAMETER_UNKNOWN_SYMBOL = "parameter_unknown_symbol"
    PARAMETER_VALUE_OUT_OF_DOMAIN = "parameter_value_out_of_domain"
    BANGBOX_SCOPE_UNKNOWN_NODE = "bangbox_scope_unknown_node"
    BANGBOX_PORT_UNKNOWN = "bangbox_port_unknown"
    BANGBOX_PORT_NOT_BOUNDARY = "bangbox_port_not_boundary"
    BANGBOX_PORT_FIXED_ARITY = "bangbox_port_fixed_arity"
    BANGBOX_CROSSING_FIXED_ARITY = "bangbox_crossing_fixed_arity"
    BANGBOX_SCOPE_OVERLAP = "bangbox_scope_overlap"
    BANGBOX_UNKNOWN_PARENT = "bangbox_unknown_parent"
    BANGBOX_PARENT_CYCLE = "bangbox_parent_cycle"
    BANGBOX_NESTING_MISMATCH = "bangbox_nesting_mismatch"
    BANGBOX_LINK_INADMISSIBLE = "bangbox_link_inadmissible"
    BANGBOX_INDEX_OUT_OF_SCOPE = "bangbox_index_out_of_scope"
    GENERAL_BOX = "general_box"


@dataclass(frozen=True, slots=True)
class ValidationIssue:
    """One finding: a machine-readable kind, the offending reference(s), and a message.

    Exactly one of ``node_id``, ``port_ref``, or ``wire`` is typically the primary
    offender for a given ``kind``; the others are left ``None``. ``deferred`` is True
    for :attr:`IssueKind.DIMENSION_DEFERRED` and :attr:`IssueKind.DIMENSION_BOUND`,
    marking these as assumed constraints rather than hard failures -- see the module
    docstring.
    """

    kind: IssueKind
    message: str
    node_id: NodeId | None = None
    port_ref: PortRef | None = None
    wire: Wire | None = None
    bang_box_id: BangBoxId | None = None
    deferred: bool = False


@dataclass(frozen=True, slots=True)
class ValidationReport:
    """The full set of findings from one :func:`validate` call."""

    issues: tuple[ValidationIssue, ...] = field(default_factory=tuple)

    @property
    def errors(self) -> tuple[ValidationIssue, ...]:
        """The non-deferred (hard-failure) issues."""
        return tuple(issue for issue in self.issues if not issue.deferred)

    @property
    def deferred(self) -> tuple[ValidationIssue, ...]:
        """The deferred (assumed-constraint) issues."""
        return tuple(issue for issue in self.issues if issue.deferred)

    @property
    def is_valid(self) -> bool:
        """True iff there are no hard-failure issues (deferred constraints do not fail
        validation)."""
        return not self.errors


def _resolve(diagram: Diagram, ref: PortRef, issues: list[ValidationIssue]) -> Port | None:
    """Resolve a PortRef against the diagram, appending an issue and returning None on failure."""
    node = diagram.nodes.get(ref.node_id)
    if node is None:
        issues.append(
            ValidationIssue(
                kind=IssueKind.UNKNOWN_NODE,
                message=f"{ref} refers to unknown node {ref.node_id!r}",
                port_ref=ref,
            )
        )
        return None
    legs = node.legs(ref.direction)
    if ref.index >= len(legs):
        issues.append(
            ValidationIssue(
                kind=IssueKind.PORT_INDEX_OUT_OF_RANGE,
                message=(
                    f"{ref} index {ref.index} out of range for node {ref.node_id!r} "
                    f"{ref.direction.value} legs (has {len(legs)})"
                ),
                port_ref=ref,
            )
        )
        return None
    return legs[ref.index]


def _port_of(nodes: Mapping[NodeId, Node], ref: PortRef) -> Port | None:
    """The port ``ref`` names, or None when its node or index is absent."""
    node = nodes.get(ref.node_id)
    if node is None:
        return None
    legs = node.inputs if ref.direction is Direction.INPUT else node.outputs
    return legs[ref.index] if ref.index < len(legs) else None


WirePorts = tuple[Wire, Port | None, Port | None]


@dataclass(slots=True)
class _Wired:
    """One :func:`_wire_ports` result with what it was updated from."""

    order: tuple[Wire, ...]
    snap: dict[NodeId, Node]
    by_id: dict[int, Wire]
    res: dict[int, WirePorts]
    odd: dict[int, WirePorts]
    """The entries with an absent port or two ports of differing dims, by wire object id."""
    wired: list[WirePorts]
    before: dict[NodeId, Node] | None
    """The node snapshot this one was updated from, None for a full build."""
    changed: frozenset[NodeId]
    """The node ids whose node differs from :attr:`before`."""

    def odd_sorted(self) -> list[WirePorts]:
        """:attr:`odd` in ``Wire.sort_key`` order."""
        return sorted(self.odd.values(), key=lambda e: WIRE_KEYS[e[0]])


_WIRED: list[_Wired] = []
"""The last :func:`_wire_ports` call."""


def _is_odd(entry: WirePorts) -> bool:
    """Whether a port is absent or the two ports' dims differ."""
    _w, a, b = entry
    return a is None or b is None or (a.dim is not b.dim and a.dim != b.dim)


def _wire_ports(diagram: Diagram) -> list[WirePorts]:
    """Each wire in ``Wire.sort_key`` order with the ports its two ends name, None for an
    absent one; updated from the previous call over the changed nodes and wires."""
    return _wired_state(diagram).wired


def _wired_state(diagram: Diagram) -> _Wired:
    """The :func:`_wire_ports` record of ``diagram``."""
    nodes = diagram.nodes
    order = diagram.sorted_wires()
    last = _WIRED[0] if _WIRED else None
    snap = dict(nodes)
    if last is not None and last.order is order and last.snap == snap:
        return last
    by_id = dict(zip(map(id, order), order, strict=True))
    if last is None:
        res = {id(w): (w, _port_of(nodes, w.a), _port_of(nodes, w.b)) for w in order}
        odd = {i: e for i, e in res.items() if _is_odd(e)}
        state = _Wired(order, snap, by_id, res, odd, [], None, frozenset())
    else:
        res, odd = dict(last.res), dict(last.odd)
        for i in last.by_id.keys() - by_id.keys():
            del res[i]
            odd.pop(i, None)
        todo = {by_id[i] for i in by_id.keys() - last.by_id.keys()}
        changed = {nid for nid, node in snap.items() if last.snap.get(nid) is not node}
        changed |= last.snap.keys() - snap.keys()
        if changed:
            index = incident_wires(diagram)
            for nid in changed:
                todo.update(index.get(nid, ()))
        for w in todo:
            e = res[id(w)] = (w, _port_of(nodes, w.a), _port_of(nodes, w.b))
            if _is_odd(e):
                odd[id(w)] = e
            else:
                odd.pop(id(w), None)
        state = _Wired(order, snap, by_id, res, odd, [], last.snap, frozenset(changed))
    state.wired = list(map(state.res.__getitem__, map(id, order)))
    _WIRED[:] = [state]
    return state


def _check_wire_dimensions(
    diagram: Diagram,
    issues: list[ValidationIssue],
    wired: list[tuple[Wire, Port | None, Port | None]],
) -> None:
    # Sorted by the hash-independent Wire.sort_key(): diagram.wires is a frozenset whose
    # hash folds in Direction's member-name hash, so iterating it directly would append
    # issues in a PYTHONHASHSEED-dependent order, breaking the "first in validate order"
    # selection archytaszx.rewrite.engine relies on.
    held = _WIRED[0] if _WIRED else None
    if held is not None and held.wired is wired:
        wired = held.odd_sorted()
    for wire, port_a, port_b in wired:
        if port_a is None or port_b is None:
            _resolve(diagram, wire.a, issues)
            _resolve(diagram, wire.b, issues)
            continue
        if port_a.dim is port_b.dim or port_a.dim == port_b.dim:
            continue
        resolved_a = diagram.resolve_dim(port_a.dim)
        resolved_b = diagram.resolve_dim(port_b.dim)
        if (resolved_a, resolved_b) != (port_a.dim, port_b.dim) and resolved_a.unify(
            resolved_b
        ).is_failure:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_MISMATCH,
                    message=(
                        f"wire {wire!r} joins {port_a.dim} and {port_b.dim}, which the "
                        f"parameter environment resolves to {resolved_a} and {resolved_b}"
                    ),
                    wire=wire,
                )
            )
            continue
        result = port_a.dim.unify(port_b.dim)
        if result.is_failure:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_MISMATCH,
                    message=(
                        f"wire {wire!r} joins mismatched dimensions {port_a.dim} and {port_b.dim}"
                    ),
                    wire=wire,
                )
            )
        elif result.is_deferred:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_DEFERRED,
                    message=(
                        f"wire {wire!r} assumes {port_a.dim} == {port_b.dim} "
                        "(deferred, not yet decided)"
                    ),
                    wire=wire,
                    deferred=True,
                )
            )
        elif result.bindings:
            bound = ", ".join(
                f"{name} := {value}" for name, value in sorted(result.bindings.items())
            )
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_BOUND,
                    message=(
                        f"wire {wire!r} assumes {port_a.dim} == {port_b.dim}, which holds "
                        f"only under the binding(s) {bound}"
                    ),
                    wire=wire,
                    deferred=True,
                )
            )
        # SUCCESS: dimensions unify without contradiction; nothing to report.


def _check_port_usage(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    # Sorted for the same reason as _check_wire_dimensions: an unsorted pass would make the
    # insertion order into wired_counts below process-dependent, and with it the order
    # PORT_WIRED_TWICE issues are appended in.
    inc = incident_state(diagram)
    slot_state = _slot_state(inc)
    slots_of = slot_state.slots
    twice = [item for dup in slot_state.dup.values() for item in dup]
    for ref, count in sorted(twice, key=lambda item: item[0].sort_key()):
        if count > 1:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.PORT_WIRED_TWICE,
                    message=f"{ref} is wired {count} times",
                    port_ref=ref,
                )
            )

    # No sort needed: boundary_inputs/boundary_outputs are ordered tuples, and Counter
    # iteration order is insertion order.
    boundary_counts = Counter(diagram.boundary_inputs) + Counter(diagram.boundary_outputs)
    for ref, count in boundary_counts.items():
        if count > 1:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DUPLICATE_BOUNDARY_ENTRY,
                    message=f"{ref} appears {count} times across the boundary lists",
                    port_ref=ref,
                )
            )
        if _slot(ref) in slots_of.get(ref.node_id, _NO_SLOTS):
            issues.append(
                ValidationIssue(
                    kind=IssueKind.PORT_WIRED_AND_BOUNDARY,
                    message=f"{ref} is both wired and on the boundary",
                    port_ref=ref,
                )
            )

    for ref in diagram.boundary_inputs:
        if ref.direction is not Direction.INPUT:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.BOUNDARY_DIRECTION_MISMATCH,
                    message=f"{ref} is in boundary_inputs but is not an INPUT-direction port",
                    port_ref=ref,
                )
            )
    for ref in diagram.boundary_outputs:
        if ref.direction is not Direction.OUTPUT:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.BOUNDARY_DIRECTION_MISMATCH,
                    message=f"{ref} is in boundary_outputs but is not an OUTPUT-direction port",
                    port_ref=ref,
                )
            )
    # A ref on both boundary lists (already reported above as DUPLICATE_BOUNDARY_ENTRY) is
    # resolved only once, or one malformed reference would append two identical issues,
    # inflating counts the engine's deferred-issue bookkeeping treats as load-bearing.
    # dict.fromkeys dedupes while preserving first-appearance order, inputs before outputs.
    for ref in dict.fromkeys((*diagram.boundary_inputs, *diagram.boundary_outputs)):
        _resolve(diagram, ref, issues)

    broken_node_ids = {
        issue.port_ref.node_id
        for issue in issues
        if issue.kind in (IssueKind.UNKNOWN_NODE, IssueKind.PORT_INDEX_OUT_OF_RANGE)
        and issue.port_ref is not None
    }
    boundary_set = set(boundary_counts)
    fed_ports: set[PortRef] = set()
    for box in diagram.bang_boxes.values():
        tree = diagram.bang_boxes.get(box.feed) if box.feed is not None else None
        if tree is not None and box.feed_port is not None:
            fed_ports |= {box.feed_port, *tree.tree}
    extra: dict[NodeId, set[int]] = {}
    for refs in (boundary_set, fed_ports):
        for ref in refs:
            extra.setdefault(ref.node_id, set()).add(_slot(ref))
    held = _wired_state(diagram)
    last = _UNUSED_STATE[0] if _UNUSED_STATE else None
    nodes = diagram.nodes
    redo: set[NodeId] | None = None
    if (
        last is not None
        and (last.index is inc.index or last.index is inc.before)
        and (last.snap is held.snap or last.snap is held.before)
    ):
        redo = set(extra) | last.extra | broken_node_ids | last.broken
        if last.index is not inc.index:
            redo |= inc.touched
        if last.snap is not held.snap:
            redo |= held.changed
    if redo is None or last is None:
        unused: dict[NodeId, tuple[ValidationIssue, ...]] = {}
        redo_ids: Iterable[NodeId] = nodes
    else:
        unused = dict(last.unused)
        redo_ids = redo
    for node_id in redo_ids:
        node = nodes.get(node_id)
        if node is None or node_id in broken_node_ids:
            unused.pop(node_id, None)
            continue
        own = slots_of.get(node_id, _NO_SLOTS)
        more = extra.get(node_id)
        if more is not None:
            own = own | more
        found = _unused_ports(node_id, node, own)
        if found:
            unused[node_id] = found
        else:
            unused.pop(node_id, None)
    _UNUSED_STATE[:] = [
        _UnusedState(inc.index, held.snap, frozenset(extra), frozenset(broken_node_ids), unused)
    ]
    if unused:
        for node_id in nodes:
            issues.extend(unused.get(node_id, ()))


@dataclass(slots=True)
class _SlotState:
    """Per node id of one incident index: its wired slots, and its ports wired twice."""

    index: Mapping[NodeId, tuple[Wire, ...]]
    slots: dict[NodeId, frozenset[int]]
    dup: dict[NodeId, tuple[tuple[PortRef, int], ...]]
    """The node ids with a port wired more than once."""


_SLOT_STATE: list[_SlotState] = []
"""The last :func:`_slot_state` result."""


def _slot_state(inc: Any) -> _SlotState:
    """The :class:`_SlotState` of the incident record ``inc``; updated from the previous one
    over the touched node ids."""
    last = _SLOT_STATE[0] if _SLOT_STATE else None
    if last is not None and last.index is inc.index:
        return last
    if last is not None and last.index is inc.before:
        slots, dup = dict(last.slots), dict(last.dup)
        todo: Iterable[NodeId] = inc.touched
    else:
        slots, dup = {}, {}
        todo = inc.index
    for nid in todo:
        wires = inc.index.get(nid)
        if wires is None:
            slots.pop(nid, None)
            dup.pop(nid, None)
            continue
        slots[nid], own = _wired_slots(nid, wires)
        if own:
            dup[nid] = own
        else:
            dup.pop(nid, None)
    state = _SlotState(inc.index, slots, dup)
    _SLOT_STATE[:] = [state]
    return state


@dataclass(slots=True)
class _UnusedState:
    """The ``PORT_UNUSED`` issues of one call, with what they were computed from."""

    index: Mapping[NodeId, tuple[Wire, ...]]
    snap: dict[NodeId, Node]
    extra: frozenset[NodeId]
    broken: frozenset[NodeId]
    unused: dict[NodeId, tuple[ValidationIssue, ...]]
    """The node ids with an unused port."""


_UNUSED_STATE: list[_UnusedState] = []
"""The last ``PORT_UNUSED`` pass of :func:`_check_port_usage`."""


_NO_SLOTS: frozenset[int] = frozenset()


def _slot(ref: PortRef) -> int:
    """``2 * index``, plus one for an output port."""
    return 2 * ref.index + (ref.direction is Direction.OUTPUT)


_SLOTS: dict[
    tuple[NodeId, int], tuple[tuple[Wire, ...], frozenset[int], tuple[tuple[PortRef, int], ...]]
] = {}
"""Per (node id, object id of its incident-wire tuple): the tuple, the node's wired slots and
its ports wired more than once with their counts."""

_UNUSED: dict[tuple[int, NodeId, frozenset[int]], tuple[Node, tuple[ValidationIssue, ...]]] = {}
"""Per (node object id, node id, used slots): the node and its ``PORT_UNUSED`` issues."""


def _wired_slots(
    nid: NodeId, wires: tuple[Wire, ...]
) -> tuple[frozenset[int], tuple[tuple[PortRef, int], ...]]:
    """The slots of node ``nid`` its ``wires`` use, and its refs wired more than once."""
    key = (nid, id(wires))
    held = _SLOTS.get(key)
    if held is not None and held[0] is wires:
        return held[1], held[2]
    refs = [end for wire in wires for end in (wire.a, wire.b) if end.node_id == nid]
    dup: tuple[tuple[PortRef, int], ...] = ()
    if len(set(refs)) != len(refs):
        dup = tuple((ref, count) for ref, count in Counter(refs).items() if count > 1)
    slots = frozenset(map(_slot, refs))
    if len(_SLOTS) >= _CACHE_LIMIT:
        _SLOTS.clear()
    _SLOTS[key] = (wires, slots, dup)
    return slots, dup


def _unused_ports(
    node_id: NodeId, node: Node, own: frozenset[int] | set[int]
) -> tuple[ValidationIssue, ...]:
    """``PORT_UNUSED`` issues of the legs of ``node`` outside the slots ``own``."""
    key = (id(node), node_id, frozenset(own))
    held = _UNUSED.get(key)
    if held is not None and held[0] is node:
        return held[1]
    found: list[ValidationIssue] = []
    for direction, output, legs in (
        (Direction.INPUT, 0, node.inputs),
        (Direction.OUTPUT, 1, node.outputs),
    ):
        for index in range(len(legs)):
            if 2 * index + output in own:
                continue
            ref = PortRef(node_id, direction, index)
            found.append(
                ValidationIssue(
                    kind=IssueKind.PORT_UNUSED,
                    message=(f"{ref} is neither wired nor present on the boundary"),
                    port_ref=ref,
                )
            )
    if len(_UNUSED) >= _CACHE_LIMIT:
        _UNUSED.clear()
    _UNUSED[key] = (node, tuple(found))
    return tuple(found)


def _classify_symbol_role(symbol: sp.Symbol) -> str | None:
    """Which namespace ``symbol`` belongs to, from its assumptions.

    ``archytaszx.algebra``'s four symbol constructors each stamp a distinct assumption signature,
    matched here against sympy's computed closure. Round-tripped per constructor by
    ``tests/test_validate.py``'s ``TestSymbolConstructorRolesRoundTrip``:

    * :meth:`~archytaszx.algebra.dimension.Dim.symbol` (``positive=True, integer=True``) --
      "dimension". Signature ``integer and positive``.
    * a dimension's exponent, from :meth:`~archytaszx.algebra.dimension.Dim.__pow__` via
      ``_exponent_symbol`` (``integer=True, nonnegative=True``, never ``positive``: an
      exponent of 0 is legal, a dimension of 0 is not) -- "exponent". Signature ``integer
      and not positive``; ``nonnegative`` holds for both and does not discriminate.
    * :meth:`~archytaszx.algebra.phase.Phase.symbol` (``real=True``) -- "phase". Signature ``real
      and not integer``; a dimension or exponent symbol is ``real`` by closure.
    * :meth:`~archytaszx.algebra.scalar.Scalar.symbol` (``complex=True``) -- "scalar". Signature
      ``complex and not real``; the other three are ``complex`` by closure.
    * :meth:`~archytaszx.diagram.bangbox.Mult.symbol` (Phase 7) -- "multiplicity". Same real
      assumptions as an exponent, discriminated only by an inert ``multiplicity`` marker
      sympy's own closure never sets, so it survives into ``assumptions0`` untouched.

    Each branch tests only the keys its constructor sets, never a derived one, so a fifth
    constructor setting a different pair falls through to ``None``, unclassified rather than
    aliased into an existing role. ``None`` also covers a bare, assumption-free ``Symbol``.
    """
    assumptions = symbol.assumptions0
    is_integer = bool(assumptions.get("integer"))
    is_positive = bool(assumptions.get("positive"))
    is_real = bool(assumptions.get("real"))
    is_complex = bool(assumptions.get("complex"))
    is_multiplicity = bool(assumptions.get("multiplicity"))
    if is_integer and is_positive:
        return "dimension"
    if is_integer and is_multiplicity:
        return "multiplicity"
    if is_integer and not is_positive:
        return "exponent"
    if is_real and not is_integer:
        return "phase"
    if is_complex and not is_real:
        return "scalar"
    return None


def _symbol_roles(diagram: Diagram) -> dict[str, dict[str, sp.Symbol]]:
    """Every symbol name the diagram carries, mapped to the roles it appears in.

    The same role twice under one name records one entry, so a name in legitimate reuse
    (two ports sharing a dimension symbol, a root-of-unity entry over its own node's
    dimension symbol) never reaches ``len(by_role) > 1``. Shared by
    :func:`_check_symbol_role_collisions` and :func:`_check_parameter_environment`. Memoised
    per set of symbols in :data:`_ROLE_TABLES`.
    """
    roles: dict[str, dict[str, sp.Symbol]] = {}
    symbols: set[sp.Symbol] = set()
    for node in diagram.nodes.values():
        symbols |= _node_symbols(node)
    symbols |= _free_symbols_of(diagram.scalar)
    for box in diagram.bang_boxes.values():
        symbols |= _free_symbols_of(box.multiplicity)
    key = frozenset(symbols)
    held = _ROLE_TABLES.get(key)
    if held is not None:
        return held
    for symbol in sorted(symbols, key=sp.default_sort_key):
        role = _symbol_role(symbol)
        if role is None:
            continue
        roles.setdefault(str(symbol.name), {}).setdefault(role, symbol)
    if len(_ROLE_TABLES) >= _CACHE_LIMIT:
        _ROLE_TABLES.clear()
    _ROLE_TABLES[key] = roles
    return roles


_ROLE_TABLES: dict[frozenset[sp.Symbol], dict[str, dict[str, sp.Symbol]]] = {}
""":func:`_symbol_roles` per set of symbols."""

_FREE_SYMBOLS: dict[int, tuple[object, frozenset[sp.Symbol]]] = {}
""":func:`_free_symbols_of` per value object."""


def _free_symbols_of(value: Scalar | Mult) -> frozenset[sp.Symbol]:
    """The free symbols of ``value.to_sympy()``, memoised per object in :data:`_FREE_SYMBOLS`."""
    hit = _FREE_SYMBOLS.get(id(value))
    if hit is not None and hit[0] is value:
        return hit[1]
    found = frozenset(value.to_sympy().free_symbols)
    if len(_FREE_SYMBOLS) >= _CACHE_LIMIT:
        _FREE_SYMBOLS.clear()
    _FREE_SYMBOLS[id(value)] = (value, found)
    return found


_NODE_SYMBOLS: dict[int, tuple[Node, frozenset[sp.Symbol]]] = {}
_ROLES: dict[sp.Symbol, str | None] = {}
_CACHE_LIMIT = 1 << 17


def _node_symbols(node: Node) -> frozenset[sp.Symbol]:
    """The free symbols of ``node``'s port dimensions, phase dimension, irrational phase
    entries and phase rule (index at 1), memoised per Node object."""
    hit = _NODE_SYMBOLS.get(id(node))
    if hit is not None and hit[0] is node:
        return hit[1]
    found: set[sp.Symbol] = set()
    for port in (*node.inputs, *node.outputs):
        found |= port.dim.to_sympy().free_symbols
    if node.phase is not None:
        found |= node.phase.dim.to_sympy().free_symbols
        for entry in node.phase.entries().values():
            turns = entry.to_sympy_turns()
            if not turns.is_Rational:
                found |= turns.free_symbols
        if node.phase.rule is not None:
            rule = node.phase.rule.to_sympy_turns().xreplace({INDEX: sp.Integer(1)})
            found |= rule.free_symbols
    if len(_NODE_SYMBOLS) >= _CACHE_LIMIT:
        _NODE_SYMBOLS.clear()
    out = frozenset(found)
    _NODE_SYMBOLS[id(node)] = (node, out)
    return out


def _symbol_role(symbol: sp.Symbol) -> str | None:
    """:func:`_classify_symbol_role`, memoised per symbol."""
    try:
        return _ROLES[symbol]
    except KeyError:
        pass
    if len(_ROLES) >= _CACHE_LIMIT:
        _ROLES.clear()
    role = _ROLES[symbol] = _classify_symbol_role(symbol)
    return role


_COUNTS = frozenset({"multiplicity", "exponent"})


def _written_roles(diagram: Diagram) -> dict[str, set[str]]:
    """The roles of every name ``diagram`` was written with or holds, without the names of copy
    indices and the unwritten names of parameters."""
    held = diagram.carrier
    bound = {
        x
        for box in held.bang_boxes.values()
        for x in (box.index, box.pair_index, box.level, box.position)
        if x is not None
    }
    out: dict[str, set[str]] = {}
    for name, role in diagram.written_roles:
        out.setdefault(name, set()).add(role)
    for name, by_role in _symbol_roles(held).items():
        if name not in diagram.parameters:
            out.setdefault(name, set()).update(by_role)
    return {name: roles for name, roles in out.items() if name not in bound}


def require_one_role(left: Diagram, right: Diagram) -> None:
    """Raise :exc:`RoleClashError` on a name that is a dimension on one side and a count or an
    exponent on the other."""
    a, b = _written_roles(left), _written_roles(right)
    for name in sorted(a.keys() & b.keys()):
        for one, other, side in ((a, b, "left"), (b, a, "right")):
            if "dimension" in one[name] and other[name] & _COUNTS:
                away = "right" if side == "left" else "left"
                raise RoleClashError(
                    f"symbol {name!r} is used as more than one role in this pair: a dimension on "
                    f"the {side}, a count or exponent on the {away}; rename one of them"
                )


_ROLE_MINIMUM: Mapping[str, int | None] = MappingProxyType(
    {"dimension": 1, "exponent": 0, "phase": None, "scalar": None, "multiplicity": 0}
)
"""The lower bound each symbol role imposes on an integer parameter value, ``None`` for a
role that bounds it nowhere."""


def _check_parameter_environment(
    diagram: Diagram,
    issues: list[ValidationIssue],
    roles: dict[str, dict[str, sp.Symbol]] | None = None,
) -> None:
    # A same-named symbol of two roles is already SYMBOL_ROLE_COLLISION, and there is no one
    # domain to check the value against, so such a name is skipped here rather than reported
    # twice under two different kinds.
    roles = _symbol_roles(diagram) if roles is None else roles
    for name, value in sorted(diagram.parameters.items()):
        by_role = roles.get(name)
        if not by_role:
            if any(
                n.phase is not None and n.phase.is_weighted and name in n.phase.free_symbols
                for n in diagram.nodes.values()
            ):
                continue
            issues.append(
                ValidationIssue(
                    kind=IssueKind.PARAMETER_UNKNOWN_SYMBOL,
                    message=(
                        f"parameter environment binds {name!r} := {value}, which no symbol "
                        "in this diagram carries; the substitution it records is pending "
                        "against nothing"
                    ),
                    deferred=True,
                )
            )
            continue
        if len(by_role) > 1:
            continue
        (role,) = by_role
        minimum = _ROLE_MINIMUM[role]
        if minimum is not None and value < minimum:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.PARAMETER_VALUE_OUT_OF_DOMAIN,
                    message=(
                        f"parameter environment binds {name!r} := {value}, outside the "
                        f"domain of its {role} role (>= {minimum})"
                    ),
                )
            )


def _check_symbol_role_collisions(
    diagram: Diagram,
    issues: list[ValidationIssue],
    roles: dict[str, dict[str, sp.Symbol]] | None = None,
) -> None:
    # A same-named symbol of two different roles is two distinct sympy Symbol objects, so a
    # by-name substitution (every substitute() here is) silently rewrites both. All six
    # unordered cross-role pairs over {dimension, exponent, phase, scalar} are genuine
    # collisions, since the four roles accept different substitution domains: positive
    # integers, nonnegative integers, reals mod one turn, and arbitrary complex.
    # A copy index may be read in exponents and in phases.
    if roles is None:
        roles = _symbol_roles(diagram)
    indices = {box.index for box in diagram.bang_boxes.values()}
    for name, by_role in sorted(roles.items()):
        if name in indices and by_role.keys() == {"exponent", "multiplicity"}:
            continue
        if len(by_role) > 1:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.SYMBOL_ROLE_COLLISION,
                    message=(
                        f"symbol {name!r} is used as more than one role in this diagram: "
                        f"{sorted(by_role)}"
                    ),
                )
            )


def _check_index_dimensions(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """An issue per node with a leg dimension that has a copy index counted from 0 as a base."""
    boxes = diagram.bang_boxes.values()
    first = {x for box in boxes for x in (box.index, box.position) if x is not None}
    if not first:
        return
    for node in diagram.nodes.values():
        for port in (*node.inputs, *node.outputs):
            symbols = port.dim.to_sympy().free_symbols
            names = sorted(str(s.name) for s in symbols if s.is_positive and s.name in first)
            if names:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.COPY_DIMENSION_ZERO,
                        message=(
                            f"node {node.id!r} ({node.generator_type.name}): its dimension "
                            f"{port.dim} is 0 in the copy {names[0]} = 0; a dimension is at least 1"
                        ),
                        node_id=node.id,
                    )
                )
                break


def zero_copy_dimension(*diagrams: Diagram) -> str:
    """The first dimension of ``diagrams`` that is 0 in a copy of a box, in words, else empty."""
    issues: list[ValidationIssue] = []
    for diagram in diagrams:
        if diagram.family is None and diagram.bang_boxes:
            _check_index_dimensions(diagram, issues)
    return issues[0].message if issues else ""


def _check_generator_policy(node: Node, issues: list[ValidationIssue]) -> None:
    gen = node.generator_type

    # Dimension is stored per port, so a node with zero legs and no phase vector carries it
    # nowhere at all. archytaszx.semantics.denote already refuses such a node; stating the same
    # fact here, as a hard error, is what makes validate(d).is_valid imply every node in d
    # is denotable -- the invariant archytaszx.rewrite.engine's apply step 8 depends on.
    if node.num_inputs == 0 and node.num_outputs == 0 and node.phase is None:
        issues.append(
            ValidationIssue(
                kind=IssueKind.NODE_DIMENSION_UNDETERMINED,
                message=(
                    f"node {node.id!r} ({gen.name}) has no legs and no phase vector; its "
                    "dimension cannot be determined"
                ),
                node_id=node.id,
            )
        )

    if not gen.leg_policy.allows(node.num_inputs, node.num_outputs):
        issues.append(
            ValidationIssue(
                kind=IssueKind.LEG_POLICY_VIOLATION,
                message=(
                    f"node {node.id!r} ({gen.name}) has {node.num_inputs} inputs / "
                    f"{node.num_outputs} outputs, violating its leg policy"
                ),
                node_id=node.id,
            )
        )

    # leg_unify is the only place this function resolves what dimension a node's legs
    # jointly agree on; both the DIMENSION_POLICY_VIOLATION/DEFERRED branch below and the
    # phase-vs-legs branch after it read from it, so there is one leg-resolution
    # computation, not two that can drift apart.
    all_ports = (*node.inputs, *node.outputs)
    product_policy = gen.dimension_policy is DimensionPolicy.PRODUCT_OF_LEGS_EQUAL
    leg_unify = (
        unify_all([port.dim for port in all_ports]) if all_ports and not product_policy else None
    )

    if product_policy:
        _check_product_policy(node, issues)

    if gen.dimension_policy is DimensionPolicy.ALL_LEGS_EQUAL and leg_unify is not None:
        if leg_unify.is_failure:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_POLICY_VIOLATION,
                    message=(
                        f"node {node.id!r} ({gen.name}) requires all legs to share one "
                        "dimension, but its leg dimensions do not jointly unify: "
                        f"{sorted(str(port.dim) for port in all_ports)}"
                    ),
                    node_id=node.id,
                )
            )
        elif leg_unify.exhausted:
            # unify_all's pass budget ran out before its bindings fixpoint stabilised: an
            # undecided node, not a decided-and-fine one. A hard error, not deferred -- a
            # deferred issue means the question itself is genuinely open, whereas an
            # exhausted budget has not reached that question at all.
            issues.append(
                ValidationIssue(
                    kind=IssueKind.DIMENSION_RESOLUTION_EXHAUSTED,
                    message=(
                        f"node {node.id!r} ({gen.name}) leg-dimension resolution did not "
                        "stabilise within unify_all's pass budget; "
                        f"{len(leg_unify.residual_pairs)} pair(s) were still unresolved on "
                        "the final pass -- nothing about this node's legs was decided"
                    ),
                    node_id=node.id,
                )
            )
        else:
            # A binding and a residual pair are independent findings, not alternatives: a
            # DEFERRED resolution can also have bound a symbol, and its residual pairs are
            # stated at operands that binding already resolved.
            if leg_unify.bindings or leg_unify.declined_bindings:
                bound = ", ".join(
                    f"{name} := {value}"
                    for name, value in sorted(
                        {**dict(leg_unify.bindings), **dict(leg_unify.declined_bindings)}.items()
                    )
                )
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.DIMENSION_BOUND,
                        message=(
                            f"node {node.id!r} ({gen.name}) legs "
                            f"{sorted(str(port.dim) for port in all_ports)} agree only under "
                            f"the binding(s) {bound}"
                        ),
                        node_id=node.id,
                        deferred=True,
                    )
                )
            for assumed, equal_to in leg_unify.residual_pairs:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.DIMENSION_DEFERRED,
                        message=(
                            f"node {node.id!r} ({gen.name}) assumes {assumed} == {equal_to} "
                            "across its legs (deferred, not yet decided)"
                        ),
                        node_id=node.id,
                        deferred=True,
                    )
                )

    if node.phase is not None:
        if gen.phase_schema is PhaseSchema.NONE:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.PHASE_NOT_PERMITTED,
                    message=(
                        f"node {node.id!r} ({gen.name}) carries a phase but its type is phase-free"
                    ),
                    node_id=node.id,
                )
            )
        elif gen.phase_schema is PhaseSchema.PAIR:
            legs = tuple(port.dim for port in (*node.outputs, *node.inputs))
            phase = node.phase
            if not isinstance(phase, PairPhase) or (phase.dim, phase.dim2) != legs:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.PHASE_DIMENSION_MISMATCH,
                        message=(
                            f"node {node.id!r} ({gen.name}) needs a pair phase over its leg "
                            f"dimensions {[str(dim) for dim in legs]}, got {phase}"
                        ),
                        node_id=node.id,
                    )
                )
        elif (
            gen.phase_schema is PhaseSchema.TIED_TO_LEG_DIM
            and leg_unify is not None
            and not leg_unify.is_failure
            and not leg_unify.exhausted
        ):
            # A FAILURE or exhausted leg set already has its own finding above, and neither
            # leaves a coherent shared leg dimension to check the phase against, so this
            # branch is skipped rather than manufacturing a second, arbitrary finding.
            #
            # resolved_leg_dim is the node's first leg (input-then-output, original order --
            # an arbitrary but fixed seed, the role shared_dim plays in match.py) with
            # leg_unify's accumulated bindings substituted in. Under SUCCESS this equals what
            # substituting into any leg would give; under DEFERRED it is one representative
            # among a residual-equal set.
            resolved_leg_dim = all_ports[0].dim
            resolved_phase_dim = node.phase.dim
            if leg_unify.bindings:
                bindings = cast(Mapping[DimSymbolKey, DimSubstituteValue], leg_unify.bindings)
                resolved_leg_dim = resolved_leg_dim.substitute(bindings)
                resolved_phase_dim = resolved_phase_dim.substitute(bindings)
            if resolved_phase_dim != resolved_leg_dim:
                result = resolved_phase_dim.unify(resolved_leg_dim)
                if result.is_failure:
                    issues.append(
                        ValidationIssue(
                            kind=IssueKind.PHASE_DIMENSION_MISMATCH,
                            message=(
                                f"node {node.id!r} ({gen.name}) phase vector is over "
                                f"{resolved_phase_dim}, but its legs share dimension "
                                f"{resolved_leg_dim}"
                            ),
                            node_id=node.id,
                        )
                    )
                elif result.is_deferred:
                    issues.append(
                        ValidationIssue(
                            kind=IssueKind.DIMENSION_DEFERRED,
                            message=(
                                f"node {node.id!r} ({gen.name}) assumes phase dimension "
                                f"{resolved_phase_dim} == leg dimension {resolved_leg_dim} "
                                "(deferred, not yet decided)"
                            ),
                            node_id=node.id,
                            deferred=True,
                        )
                    )
                elif result.bindings:
                    bound = ", ".join(
                        f"{name} := {value}" for name, value in sorted(result.bindings.items())
                    )
                    issues.append(
                        ValidationIssue(
                            kind=IssueKind.DIMENSION_BOUND,
                            message=(
                                f"node {node.id!r} ({gen.name}) assumes phase dimension "
                                f"{resolved_phase_dim} == leg dimension {resolved_leg_dim}, "
                                f"which holds only under the binding(s) {bound}"
                            ),
                            node_id=node.id,
                            deferred=True,
                        )
                    )
                # A binding this phase check produces is deliberately not fed back into
                # leg_unify/resolved_leg_dim. Unlike match.py's condition 8, this function
                # decides no applicability: the legs' question is already fully settled
                # before the phase is examined, and nothing later re-reads resolved_leg_dim.
                # Feeding the binding back could only sharpen the wording of an
                # already-emitted DIMENSION_DEFERRED residual, never change a verdict.


def _dim_product(dims: Iterable[Dim]) -> Dim:
    """The product of ``dims``, ``Dim.concrete(1)`` for an empty sequence."""
    product = Dim.concrete(1)
    for dim in dims:
        product = product * dim
    return product


def _check_product_policy(node: Node, issues: list[ValidationIssue]) -> None:
    """Unify a ``PRODUCT_OF_LEGS_EQUAL`` node's input product against its output product."""
    gen = node.generator_type
    inputs_product = _dim_product(port.dim for port in node.inputs)
    outputs_product = _dim_product(port.dim for port in node.outputs)
    result = inputs_product.unify(outputs_product)
    if result.is_failure:
        issues.append(
            ValidationIssue(
                kind=IssueKind.DIMENSION_POLICY_VIOLATION,
                message=(
                    f"node {node.id!r} ({gen.name}) requires its input product to equal its "
                    f"output product, but {inputs_product} != {outputs_product}"
                ),
                node_id=node.id,
            )
        )
    elif result.is_deferred:
        issues.append(
            ValidationIssue(
                kind=IssueKind.DIMENSION_DEFERRED,
                message=(
                    f"node {node.id!r} ({gen.name}) assumes input product {inputs_product} == "
                    f"output product {outputs_product} (deferred, not yet decided)"
                ),
                node_id=node.id,
                deferred=True,
            )
        )
    elif result.bindings:
        bound = ", ".join(f"{name} := {value}" for name, value in sorted(result.bindings.items()))
        issues.append(
            ValidationIssue(
                kind=IssueKind.DIMENSION_BOUND,
                message=(
                    f"node {node.id!r} ({gen.name}) input product {inputs_product} equals "
                    f"output product {outputs_product} only under the binding(s) {bound}"
                ),
                node_id=node.id,
                deferred=True,
            )
        )


def _node_constraints(node: Node) -> list[tuple[Dim, Dim]]:
    """``node``'s policy and phase dimension equalities."""
    constraints: list[tuple[Dim, Dim]] = []
    gen = node.generator_type
    all_ports = (*node.inputs, *node.outputs)
    if gen.dimension_policy is DimensionPolicy.PRODUCT_OF_LEGS_EQUAL:
        constraints.append(
            (
                _dim_product(port.dim for port in node.inputs),
                _dim_product(port.dim for port in node.outputs),
            )
        )
        return constraints
    if gen.dimension_policy is not DimensionPolicy.ALL_LEGS_EQUAL:
        return constraints
    for left, right in itertools.pairwise(all_ports):
        constraints.append((left.dim, right.dim))
    tied = gen.phase_schema is PhaseSchema.TIED_TO_LEG_DIM
    if node.phase is not None and tied and all_ports:
        constraints.append((node.phase.dim, all_ports[0].dim))
    return constraints


_NODE_CONSTRAINTS: dict[int, tuple[Node, int, tuple[tuple[Dim, Dim], ...]]] = {}
"""Per Node object: the number of its :func:`_node_constraints` and those whose sides differ."""


def _node_constraint_split(node: Node) -> tuple[int, tuple[tuple[Dim, Dim], ...]]:
    """The :data:`_NODE_CONSTRAINTS` entry of ``node`` without the node, computed on a miss."""
    hit = _NODE_CONSTRAINTS.get(id(node))
    if hit is not None and hit[0] is node:
        return hit[1], hit[2]
    constraints = _node_constraints(node)
    differing = tuple((a, b) for a, b in constraints if a != b)
    if len(_NODE_CONSTRAINTS) >= _CACHE_LIMIT:
        _NODE_CONSTRAINTS.clear()
    _NODE_CONSTRAINTS[id(node)] = (node, len(constraints), differing)
    return len(constraints), differing


def _gather_dimension_constraints(
    diagram: Diagram, wired: list[tuple[Wire, Port | None, Port | None]]
) -> tuple[int, list[tuple[Dim, Dim]]]:
    """The number of dimension equalities the diagram asserts (wire endpoints, then each node's
    policy and phase equalities) and, in that order, those whose two sides differ."""
    count = 0
    differing: list[tuple[Dim, Dim]] = []
    held = _WIRED[0] if _WIRED else None
    if held is not None and held.wired is wired:
        count = len(wired)
        for _wire, port_a, port_b in held.odd_sorted():
            if port_a is None or port_b is None:
                count -= 1
            else:
                differing.append((port_a.dim, port_b.dim))
        nodes_count, nodes_differing = _node_part(held)
        return count + nodes_count, differing + nodes_differing
    for _wire, port_a, port_b in wired:
        if port_a is None or port_b is None:
            continue
        count += 1
        if port_a.dim is not port_b.dim and port_a.dim != port_b.dim:
            differing.append((port_a.dim, port_b.dim))
    nodes = diagram.nodes
    for node_id in sorted(nodes):
        own, own_differing = _node_constraint_split(nodes[node_id])
        count += own
        differing.extend(own_differing)
    return count, differing


def dimension_conflicts(diagram: Diagram) -> list[tuple[frozenset[NodeId], Dim, Dim]]:
    """The dimension equalities the diagram asserts whose two sides are written differently, each
    with the nodes it is about."""
    out = [
        (frozenset({wire.a.node_id, wire.b.node_id}), one.dim, two.dim)
        for wire, one, two in _wired_state(diagram).wired
        if one is not None and two is not None and one.dim != two.dim
    ]
    for nid, node in sorted(diagram.nodes.items()):
        out += [(frozenset({nid}), *pair) for pair in _node_constraint_split(node)[1]]
    return out


@dataclass(slots=True)
class _NodePart:
    """The node constraints of one node snapshot: their count and the differing ones by id."""

    snap: dict[NodeId, Node]
    count: int
    differing: dict[NodeId, tuple[tuple[Dim, Dim], ...]]
    """The nodes with a differing constraint."""
    counts: dict[NodeId, int]


_NODE_PART: list[_NodePart] = []
"""The last :func:`_node_part` result."""


def _node_part(held: _Wired) -> tuple[int, list[tuple[Dim, Dim]]]:
    """The node constraints of ``held``'s snapshot in node id order: their count and the
    differing ones; updated from the previous snapshot over the changed nodes."""
    last = _NODE_PART[0] if _NODE_PART else None
    snap = held.snap
    if last is not None and last.snap is snap:
        part = last
    elif last is not None and held.before is not None and last.snap is held.before:
        counts, diff, count = dict(last.counts), dict(last.differing), last.count
        for nid in held.changed:
            count -= counts.pop(nid, 0)
            diff.pop(nid, None)
            node = snap.get(nid)
            if node is not None:
                own, own_differing = _node_constraint_split(node)
                counts[nid] = own
                count += own
                if own_differing:
                    diff[nid] = own_differing
        part = _NodePart(snap, count, diff, counts)
    else:
        counts, diff, count = {}, {}, 0
        for nid, node in snap.items():
            own, own_differing = _node_constraint_split(node)
            counts[nid] = own
            count += own
            if own_differing:
                diff[nid] = own_differing
        part = _NodePart(snap, count, diff, counts)
    _NODE_PART[:] = [part]
    return part.count, [pair for nid in sorted(part.differing) for pair in part.differing[nid]]


def _check_dimension_consistency(
    diagram: Diagram,
    issues: list[ValidationIssue],
    wired: list[tuple[Wire, Port | None, Port | None]],
) -> None:
    """Solve every dimension equality the diagram asserts as one system.

    Emits :attr:`IssueKind.DIMENSION_GLOBALLY_INCONSISTENT` on FAILURE and
    :attr:`IssueKind.DIMENSION_GLOBAL_RESOLUTION_EXHAUSTED` on an exhausted budget, both
    hard. A converged DEFERRED emits nothing. Skipped when the report already carries an
    ``UNKNOWN_NODE`` or ``PORT_INDEX_OUT_OF_RANGE`` issue.
    """
    if any(
        issue.kind in (IssueKind.UNKNOWN_NODE, IssueKind.PORT_INDEX_OUT_OF_RANGE)
        for issue in issues
    ):
        return
    count, differing = _gather_dimension_constraints(diagram, wired)
    if not count:
        return
    result = solve(differing)
    if result.is_failure:
        issues.append(
            ValidationIssue(
                kind=IssueKind.DIMENSION_GLOBALLY_INCONSISTENT,
                message=(
                    f"the diagram's {count} dimension equality assertion(s) have no "
                    "simultaneous solution"
                ),
            )
        )
    elif result.exhausted:
        issues.append(
            ValidationIssue(
                kind=IssueKind.DIMENSION_GLOBAL_RESOLUTION_EXHAUSTED,
                message=(
                    f"diagram-global dimension resolution over {count} assertion(s) "
                    "ran out of solve's pass budget before its bindings stabilised, leaving "
                    f"{len(result.residual_pairs)} pair(s) unresolved and "
                    f"{len(result.bindings)} binding(s) reached on the final pass -- nothing "
                    "global was decided"
                ),
            )
        )


def _check_bangbox_scopes(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """Every node-scope node and every port-scope port must resolve against ``diagram``
    (Phase 7).

    A port-scope box's port must additionally currently be a diagram boundary slot --
    :mod:`archytaszx.diagram.bangbox`'s instantiate/kill mechanism has no other way to grow
    or remove it (see that module's docstring) -- on a side whose leg policy admits any
    count from one below its current one upward. Boxes failing any check are excluded
    from :func:`_check_bangbox_nesting`, mirroring :func:`_check_port_usage`'s
    ``broken_node_ids`` skip pattern.
    """
    for box_id, box in sorted(diagram.bang_boxes.items()):
        for node_id in sorted(box.node_scope):
            if node_id not in diagram.nodes:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_SCOPE_UNKNOWN_NODE,
                        message=(
                            f"bang box {box_id!r} node_scope references unknown node {node_id!r}"
                        ),
                        bang_box_id=box_id,
                    )
                )
        for ref in sorted(box.port_scope, key=lambda r: r.sort_key()):
            node = diagram.nodes.get(ref.node_id)
            if node is None or ref.index >= len(node.legs(ref.direction)):
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_PORT_UNKNOWN,
                        message=(
                            f"bang box {box_id!r} port_scope references unresolvable port {ref!r}"
                        ),
                        bang_box_id=box_id,
                        port_ref=ref,
                    )
                )
                continue
            if ref not in diagram.boundary_inputs and ref not in diagram.boundary_outputs:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_PORT_NOT_BOUNDARY,
                        message=(
                            f"bang box {box_id!r} port_scope port {ref!r} is not a diagram "
                            "boundary slot; instantiate/kill can only grow or remove a "
                            "scoped port that is currently on the boundary"
                        ),
                        bang_box_id=box_id,
                        port_ref=ref,
                    )
                )
            policy = node.generator_type.leg_policy
            if ref.direction is Direction.INPUT:
                bound, floor = policy.max_inputs, policy.min_inputs
            else:
                bound, floor = policy.max_outputs, policy.min_outputs
            if bound is not None or floor > len(node.legs(ref.direction)) - 1:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_PORT_FIXED_ARITY,
                        message=(
                            f"bang box {box_id!r} port_scope port {ref!r} is on a "
                            f"{node.generator_type.name} node whose {ref.direction.value} "
                            "leg count cannot take every multiplicity"
                        ),
                        bang_box_id=box_id,
                        port_ref=ref,
                    )
                )


def _check_bangbox_crossings(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """Every node outside a node-scope box wired into it must admit any leg count on that side,
    wires between a chain's link child box and its end boxes excepted."""
    zipped, _ = zip_wires(diagram)
    for box_id, box in sorted(diagram.bang_boxes.items()):
        if not box.node_scope <= diagram.nodes.keys():
            continue
        fanned: dict[tuple[NodeId, Direction], int] = {}
        link_ports = {ref for link in box.links for ref in link} | set(box.tree)
        if box.tree_parent is not None:
            link_ports.add(box.tree_parent)
        if box.feed_port is not None:
            link_ports.add(box.feed_port)
        paired = frozenset(
            nid
            for other in diagram.bang_boxes.values()
            if other.pair_of == box_id
            for nid in other.node_scope
        )
        aligned = frozenset(
            nid
            for other in aligned_members(diagram, box_id)
            if other != box_id and other in diagram.bang_boxes
            for nid in diagram.bang_boxes[other].node_scope
        )
        for inside, outside in outside_crossings(diagram, box.node_scope):
            if (
                inside in link_ports
                or outside.node_id in paired
                or outside.node_id in aligned
                or box.pair_of is not None
                or Wire(inside, outside) in zipped
            ):
                continue
            side = (outside.node_id, outside.direction)
            fanned[side] = fanned.get(side, 0) + 1
        for (node_id, direction), count in sorted(
            fanned.items(), key=lambda item: (item[0][0], item[0][1].value)
        ):
            node = diagram.nodes[node_id]
            policy = node.generator_type.leg_policy
            if direction is Direction.INPUT:
                bound, floor = policy.max_inputs, policy.min_inputs
            else:
                bound, floor = policy.max_outputs, policy.min_outputs
            if bound is not None or floor > len(node.legs(direction)) - count:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_CROSSING_FIXED_ARITY,
                        message=(
                            f"bang box {box_id!r} is wired to {direction.value} legs of "
                            f"{node.generator_type.name} node {node_id!r}, whose leg count "
                            "cannot take one leg per copy"
                        ),
                        bang_box_id=box_id,
                        node_id=node_id,
                    )
                )


def _next_copy_dim(dim: Dim, index: str | None) -> Dim | None:
    """``dim`` read in the next copy: the copy index ``index`` replaced by ``index + 1``; None
    when ``dim`` does not read it."""
    if index is None or index not in dim.free_symbols:
        return None
    expr = dim.to_sympy()
    symbol = next(s for s in expr.free_symbols if str(s) == index)
    return Dim.from_sympy(expr.xreplace({symbol: symbol + 1}))


def _check_bangbox_links(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """Every chain link joins two resolvable ports of equal dimension and opposite direction;
    an open chain's link ports are each wired outside the scope or a boundary slot, a cyclic
    chain's ``p`` is wired to its ``q``; a pair box is wired to its left and
    right ports only, which lie in the box it pairs; an index symbol is read only inside the
    scope of some box binding it."""
    if not diagram.bang_boxes:
        return
    partner: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        partner[wire.a] = wire.b
        partner[wire.b] = wire.a
    boundary = set(diagram.boundary_inputs) | set(diagram.boundary_outputs)
    binders: dict[str, set[NodeId]] = {}
    for bid, b in diagram.bang_boxes.items():
        paired_scope = {
            nid
            for other in diagram.bang_boxes.values()
            if other.pair_of == bid
            for nid in other.node_scope
        }
        for name in (b.index, b.level, b.position):
            if name is not None:
                binders.setdefault(name, set()).update(b.node_scope, paired_scope)
    for problem in zip_wires(diagram)[1]:
        issues.append(ValidationIssue(kind=IssueKind.BANGBOX_LINK_INADMISSIBLE, message=problem))
    for box_id, box in sorted(diagram.bang_boxes.items()):

        def refuse(message: str, kind: IssueKind = IssueKind.BANGBOX_LINK_INADMISSIBLE) -> None:
            issues.append(ValidationIssue(kind=kind, message=message, bang_box_id=box_id))  # noqa: B023

        for p_ref, q_ref in box.links:
            nodes = [diagram.nodes.get(r.node_id) for r in (p_ref, q_ref)]
            if any(
                node is None or r.index >= len(node.legs(r.direction))
                for node, r in zip(nodes, (p_ref, q_ref), strict=True)
            ):
                refuse(f"chain box {box_id!r}: link {p_ref!r} -> {q_ref!r} names an unknown port")
                continue
            if not {p_ref.node_id, q_ref.node_id} <= box.node_scope:
                refuse(f"chain box {box_id!r}: link {p_ref!r} -> {q_ref!r} leaves the scope")
                continue
            p_node, q_node = nodes
            assert p_node is not None and q_node is not None
            p_dim = p_node.legs(p_ref.direction)[p_ref.index].dim
            q_dim = q_node.legs(q_ref.direction)[q_ref.index].dim
            if (
                p_dim != q_dim and _next_copy_dim(q_dim, box.index) != p_dim
            ) or p_ref.direction is q_ref.direction:
                refuse(
                    f"chain box {box_id!r}: link {p_ref!r} -> {q_ref!r} is not an admissible "
                    "wire (dimensions or directions)"
                )
            if box.cyclic:
                if partner.get(p_ref) != q_ref:
                    refuse(f"cyclic chain box {box_id!r}: {p_ref!r} is not wired to {q_ref!r}")
                continue
            for ref in (p_ref, q_ref):
                end = partner.get(ref)
                inside = end is not None and end.node_id in box.node_scope
                if (end is None and ref not in boundary) or inside:
                    refuse(
                        f"chain box {box_id!r}: link port {ref!r} is neither wired outside "
                        "the scope nor a boundary slot"
                    )
        if box.pair_of is not None:
            paired = diagram.bang_boxes.get(box.pair_of)
            scope = frozenset() if paired is None else paired.node_scope
            if paired is not None and (paired.tree or paired.feed is not None):
                what = "a tree box" if paired.tree else "a box fed by a tree"
                refuse(f"pair box {box_id!r} is over box {box.pair_of!r}, {what}")
            for side, refs in (("left", box.left_ports), ("right", box.right_ports)):
                for ref in sorted(refs, key=PortRef.sort_key):
                    if ref.node_id not in scope:
                        refuse(
                            f"pair box {box_id!r}: {side} port {ref!r} is not in the box "
                            f"{box.pair_of!r} whose copies it pairs"
                        )
            for _, outside in outside_crossings(diagram, box.node_scope):
                if outside not in box.left_ports | box.right_ports:
                    refuse(
                        f"pair box {box_id!r} is wired to {outside!r}, which is not one of its "
                        "left or right ports"
                    )
        if box.tree_parent is not None:
            _check_tree(diagram, box, partner, boundary, refuse)
        if box.feed is not None:
            _check_feed(diagram, box, partner, boundary, refuse)
        for name in (box.index, box.level, box.position):
            if name is None:
                continue
            for node_id, node in sorted(diagram.nodes.items()):
                if node_id in binders[name] or node.phase is None:
                    continue
                if name in node.phase.free_symbols:
                    refuse(
                        f"bang box {box_id!r}: index {name!r} is read by node {node_id!r} "
                        "outside its scope",
                        IssueKind.BANGBOX_INDEX_OUT_OF_SCOPE,
                    )


def _check_tree(
    diagram: Diagram,
    box: BangBox,
    partner: dict[PortRef, PortRef],
    boundary: set[PortRef],
    refuse: Callable[[str], None],
) -> None:
    """A tree box's ports lie in its scope and join one dimension; its parent port is wired
    outside the scope or a boundary slot; its child ports are one run of boundary slots in
    order."""
    assert box.tree_parent is not None
    ports = (box.tree_parent, *box.tree)
    dims = set()
    for ref in ports:
        node = diagram.nodes.get(ref.node_id)
        if (
            node is None
            or ref.node_id not in box.node_scope
            or ref.index >= len(node.legs(ref.direction))
        ):
            refuse(f"tree box {box.id!r}: port {ref!r} is not a port of its scope")
            return
        dims.add(node.legs(ref.direction)[ref.index].dim)
    if len(dims) != 1 or any(r.direction is box.tree_parent.direction for r in box.tree):
        refuse(f"tree box {box.id!r}: its ports differ in dimension or face one way")
    end = partner.get(box.tree_parent)
    if (end is None and box.tree_parent not in boundary) or (
        end is not None and end.node_id in box.node_scope
    ):
        refuse(f"tree box {box.id!r}: its parent port is neither wired outside nor a slot")
    if any(other.feed == box.id for other in diagram.bang_boxes.values()):
        if any(r in boundary or r in partner for r in box.tree):
            refuse(f"tree box {box.id!r}: it feeds a box, yet a child port is wired or a slot")
        return
    for refs in (diagram.boundary_inputs, diagram.boundary_outputs):
        if box.tree[0] in refs:
            first = refs.index(box.tree[0])
            if list(refs[first : first + len(box.tree)]) == list(box.tree):
                return
    refuse(f"tree box {box.id!r}: its child ports are not one run of boundary slots in order")


def _check_feed(
    diagram: Diagram,
    box: BangBox,
    partner: dict[PortRef, PortRef],
    boundary: set[PortRef],
    refuse: Callable[[str], None],
) -> None:
    """A fed box is top-level, fed by a top-level tree box no other box shares, with
    multiplicity b^k at the tree's depth k; its feed port is an unwired port of its scope
    facing the tree's parent port's way, at the tree ports' dimension."""
    import sympy as sp

    assert box.feed_port is not None
    tree = diagram.bang_boxes.get(box.feed) if box.feed is not None else None
    if tree is None or not tree.tree or tree.tree_parent is None:
        refuse(f"fed box {box.id!r}: box {box.feed!r} is not a tree box")
        return
    if box.parent is not None or tree.parent is not None:
        refuse(f"fed box {box.id!r}: it or its tree box is nested")
    if sum(1 for other in diagram.bang_boxes.values() if other.feed == tree.id) != 1:
        refuse(f"fed box {box.id!r}: tree box {tree.id!r} feeds more than one box")
    want = sp.Integer(len(tree.tree)) ** tree.multiplicity.to_sympy()
    if sp.simplify(box.multiplicity.to_sympy() - want) != 0:
        refuse(f"fed box {box.id!r}: multiplicity {box.multiplicity} is not {want}")
    ref = box.feed_port
    node = diagram.nodes.get(ref.node_id)
    if (
        node is None
        or ref.node_id not in box.node_scope
        or ref.index >= len(node.legs(ref.direction))
    ):
        refuse(f"fed box {box.id!r}: feed port {ref!r} is not a port of its scope")
        return
    if ref in partner or ref in boundary:
        refuse(f"fed box {box.id!r}: feed port {ref!r} is wired or a slot")
    parent_node = diagram.nodes.get(tree.tree_parent.node_id)
    if parent_node is None or tree.tree_parent.index >= len(
        parent_node.legs(tree.tree_parent.direction)
    ):
        return
    parent_dim = parent_node.legs(tree.tree_parent.direction)[tree.tree_parent.index].dim
    if (
        ref.direction is not tree.tree_parent.direction
        or node.legs(ref.direction)[ref.index].dim != parent_dim
    ):
        refuse(f"fed box {box.id!r}: feed port {ref!r} differs from the tree's parent port")


def _ancestors(diagram: Diagram, box_id: BangBoxId) -> list[BangBoxId]:
    """The boxes enclosing ``box_id``, innermost first, cut at an unknown or repeated parent."""
    found: list[BangBoxId] = []
    parent = diagram.bang_boxes[box_id].parent
    while parent is not None and parent in diagram.bang_boxes and parent not in found:
        found.append(parent)
        parent = diagram.bang_boxes[parent].parent
    return found


def _check_bangbox_alignment(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """An aligned box names a live node-scope box that is aligned to no box, has the same
    multiplicity, is neither its ancestor nor its descendant, and whose every ancestor is one
    of the aligned box's."""
    for box_id, box in sorted(diagram.bang_boxes.items()):
        if box.align is None:
            continue
        target = diagram.bang_boxes.get(box.align)
        problem = None
        if target is None or not target.is_node_scope:
            problem = f"is aligned to {box.align!r}, which is no node-scope box"
        elif target.align is not None:
            problem = f"is aligned to {box.align!r}, which is itself aligned"
        elif target.multiplicity != box.multiplicity:
            problem = f"is aligned to {box.align!r} of another multiplicity"
        elif box.align in _ancestors(diagram, box_id) or box_id in _ancestors(diagram, box.align):
            problem = f"is aligned to its own ancestor or descendant {box.align!r}"
        elif not set(_ancestors(diagram, box.align)) <= set(_ancestors(diagram, box_id)):
            problem = f"is aligned to {box.align!r}, which lies in a box this one is outside"
        if problem is not None:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.BANGBOX_LINK_INADMISSIBLE,
                    message=f"bang box {box_id!r} {problem}",
                    bang_box_id=box_id,
                )
            )


def undoubled(diagram: Diagram) -> str | None:
    """Why the copies of a box with doubled sheets have no fixed order on a side of the boundary,
    or None: there every node-scope box needs doubled sheets and, link ports aside, half of its
    slots in each half, port-scope boxes of one count as many slots in each half."""
    if diagram.family is not None:
        return None
    boxes = [box for _, box in sorted(diagram.bang_boxes.items())]
    if not any(box.sheets for box in boxes):
        return None
    for refs in (diagram.boundary_outputs, diagram.boundary_inputs):
        half = len(refs) // 2
        ports: dict[str, int] = {}
        marked, bad = False, len(refs) % 2 == 1
        for box in boxes:
            ends = {r for link in box.links for r in link}
            own = [
                i
                for i, r in enumerate(refs)
                if r in box.port_scope or r.node_id in box.node_scope and r not in ends
            ]
            if not own:
                continue
            marked |= box.sheets
            excess = 2 * sum(i < half for i in own) - len(own)
            if box.is_node_scope:
                bad |= not box.sheets or excess != 0
            else:
                count = str(box.multiplicity)
                ports[count] = ports.get(count, 0) + excess
        if marked and (bad or any(ports.values())):
            return "doubled sheets on a boundary that is not a doubled one"
    return None


def _broken_bangbox_ids(issues: list[ValidationIssue]) -> frozenset[BangBoxId]:
    return frozenset(
        issue.bang_box_id
        for issue in issues
        if issue.kind
        in (
            IssueKind.BANGBOX_SCOPE_UNKNOWN_NODE,
            IssueKind.BANGBOX_PORT_UNKNOWN,
            IssueKind.BANGBOX_PORT_NOT_BOUNDARY,
            IssueKind.BANGBOX_PORT_FIXED_ARITY,
            IssueKind.BANGBOX_CROSSING_FIXED_ARITY,
            IssueKind.BANGBOX_UNKNOWN_PARENT,
            IssueKind.BANGBOX_PARENT_CYCLE,
        )
        and issue.bang_box_id is not None
    )


def _bangbox_footprint(box: BangBox) -> frozenset[NodeId]:
    """The set of node ids a box "occupies", for overlap/nesting purposes: its own
    node_scope, plus the node each of its port_scope entries sits on."""
    return box.node_scope | frozenset(ref.node_id for ref in box.port_scope)


def _render_ports(port_scope: frozenset[PortRef]) -> list[tuple[int, str, int]]:
    """A port scope as a list of sort keys, ordered by ``PortRef.sort_key``."""
    return [ref.sort_key() for ref in sorted(port_scope, key=lambda r: r.sort_key())]


def _nesting_refusal(box: BangBox, parent: BangBox) -> str | None:
    """Why ``box`` is not strictly finer than ``parent``, or None when it is.

    Containment is judged on footprints; strictness is judged on the child's own scope,
    a port-scope child under a node-scope parent refining that parent's ports.
    """
    footprint = _bangbox_footprint(box)
    parent_footprint = _bangbox_footprint(parent)
    if not footprint <= parent_footprint:
        return (
            f"its footprint {sorted(footprint)} is not contained in the parent's "
            f"{sorted(parent_footprint)}"
        )
    if box.is_node_scope:
        if not parent.is_node_scope:
            return "a node-scope box cannot nest under a port-scope box"
        if footprint == parent_footprint:
            return (
                f"its node scope {sorted(footprint)} is not a proper subset of the "
                f"parent's footprint {sorted(parent_footprint)}"
            )
        return None
    if parent.is_node_scope:
        return None
    if box.port_scope < parent.port_scope:
        return None
    return (
        f"its port scope {_render_ports(box.port_scope)} is not a proper subset of the "
        f"parent's {_render_ports(parent.port_scope)}"
    )


def _check_bangbox_nesting(diagram: Diagram, issues: list[ValidationIssue]) -> None:
    """Parent references form a cycle-free forest, and a declared parent strictly
    contains its child (Phase 7).

    Two boxes with no declared parent/child relationship along the ``parent`` chain
    must have disjoint footprints, or, when both are port-scope, disjoint port scopes --
    an undeclared overlap can only mean two
    independent boxes were built over the same node in error, since a legitimate nested
    relationship is always recorded via ``parent`` (see
    :mod:`archytaszx.diagram.bangbox`'s module docstring).
    """
    broken = _broken_bangbox_ids(issues)
    boxes = {box_id: box for box_id, box in diagram.bang_boxes.items() if box_id not in broken}

    ancestors: dict[BangBoxId, tuple[BangBoxId, ...]] = {}
    for box_id, box in sorted(boxes.items()):
        chain: list[BangBoxId] = []
        current = box.parent
        seen = {box_id}
        cyclic = False
        for _ in range(len(boxes) + 1):
            if current is None:
                break
            if current not in boxes and current not in diagram.bang_boxes:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_UNKNOWN_PARENT,
                        message=(
                            f"bang box {box_id!r} declares parent {current!r}, which does not exist"
                        ),
                        bang_box_id=box_id,
                    )
                )
                cyclic = True  # not a cycle, but stops the walk from trusting `chain`
                chain = []
                break
            if current in seen:
                issues.append(
                    ValidationIssue(
                        kind=IssueKind.BANGBOX_PARENT_CYCLE,
                        message=(
                            f"bang box {box_id!r} has a cyclic parent chain reaching "
                            f"{current!r} again"
                        ),
                        bang_box_id=box_id,
                    )
                )
                cyclic = True
                chain = []
                break
            seen.add(current)
            chain.append(current)
            current = diagram.bang_boxes[current].parent
        if not cyclic:
            ancestors[box_id] = tuple(chain)

    ok_ids = frozenset(ancestors) & frozenset(boxes)
    for box_id in sorted(ok_ids):
        box = boxes[box_id]
        if box.parent is None:
            continue
        parent_id = box.parent
        if parent_id not in boxes:
            continue  # the parent itself is broken/cyclic; already reported against it
        parent = boxes[parent_id]
        refusal = _nesting_refusal(box, parent)
        if refusal is not None:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.BANGBOX_NESTING_MISMATCH,
                    message=(f"bang box {box_id!r} declares parent {parent_id!r}, but {refusal}"),
                    bang_box_id=box_id,
                )
            )

    for box_id_1, box_id_2 in itertools.combinations(sorted(ok_ids), 2):
        box_1, box_2 = boxes[box_id_1], boxes[box_id_2]
        related = box_id_2 in ancestors.get(box_id_1, ()) or box_id_1 in ancestors.get(box_id_2, ())
        if related:
            continue
        if box_1.port_scope and box_2.port_scope and box_1.port_scope.isdisjoint(box_2.port_scope):
            continue
        overlap = _bangbox_footprint(box_1) & _bangbox_footprint(box_2)
        if overlap:
            issues.append(
                ValidationIssue(
                    kind=IssueKind.BANGBOX_SCOPE_OVERLAP,
                    message=(
                        f"bang boxes {box_id_1!r} and {box_id_2!r} overlap on node(s) "
                        f"{sorted(overlap)} with no declared parent/child relationship "
                        "between them"
                    ),
                    bang_box_id=box_id_1,
                )
            )


_NODE_ISSUES: dict[int, tuple[Node, tuple[ValidationIssue, ...]]] = {}
_NODE_ISSUES_LIMIT = 1 << 17


def _node_issues(node: Node) -> tuple[ValidationIssue, ...]:
    """:func:`_check_generator_policy`'s issues for ``node``, memoised per Node object."""
    hit = _NODE_ISSUES.get(id(node))
    if hit is not None and hit[0] is node:
        return hit[1]
    found: list[ValidationIssue] = []
    _check_generator_policy(node, found)
    if len(_NODE_ISSUES) >= _NODE_ISSUES_LIMIT:
        _NODE_ISSUES.clear()
    _NODE_ISSUES[id(node)] = (node, tuple(found))
    return tuple(found)


@_trace.traced("input.validate")
def validate(diagram: Diagram) -> ValidationReport:
    """Run every well-formedness check against ``diagram`` and return the full report.

    Pure: never mutates ``diagram``. See the module docstring for what is checked and
    the layering of hard-failure versus deferred dimension issues. Memoised in
    :data:`_REPORTS` by the node, bang-box and scalar objects, the wires in iteration order,
    the boundaries and the parameters.
    """
    if diagram.family is not None:
        return _validate_general(diagram)
    held = (tuple(diagram.nodes.values()), tuple(diagram.bang_boxes.values()), diagram.scalar)
    key = (
        tuple(map(id, held[0])),
        tuple(map(id, held[1])),
        id(held[2]),
        tuple(diagram.nodes),
        tuple(diagram.bang_boxes),
        tuple(diagram.wires),
        diagram.boundary_inputs,
        diagram.boundary_outputs,
        tuple(diagram.parameters.items()),
    )
    hit = _REPORTS.get(key)
    if hit is not None:
        return hit[1]
    report = _validate(diagram)
    size = 1 + len(key[0]) + len(key[5])
    if _REPORTS_SIZE[0] + size > _REPORTS_LIMIT or not _REPORTS:
        _REPORTS.clear()
        _REPORTS_SIZE[0] = 0
    _REPORTS[key] = (held, report)
    _REPORTS_SIZE[0] += size
    return report


_REPORTS: dict[tuple[object, ...], tuple[object, ValidationReport]] = {}
""":func:`validate` reports with the objects their keys name by id."""

_REPORTS_SIZE = [0]
"""The entries of :data:`_REPORTS` plus their nodes and wires."""

_REPORTS_LIMIT = 1 << 20
"""The most :data:`_REPORTS_SIZE` counts; a full table is emptied before the next entry."""


def _validate_general(diagram: Diagram) -> ValidationReport:
    """The report of a diagram with general boxes: its nodes, symbols and parameters, and what
    :func:`~archytaszx.diagram.general.general_issues` finds."""
    from archytaszx.diagram.general import GeneralDiagram, general_issues

    assert isinstance(diagram, GeneralDiagram)
    issues: list[ValidationIssue] = []
    for _, node in diagram.family.nodes:
        issues.extend(_node_issues(node))
    roles = _symbol_roles(diagram.carrier)
    _check_symbol_role_collisions(diagram.carrier, issues, roles)
    _check_parameter_environment(diagram.carrier, issues, roles)
    issues += [ValidationIssue(IssueKind.GENERAL_BOX, text) for text in general_issues(diagram)]
    return ValidationReport(tuple(issues))


def _validate(diagram: Diagram) -> ValidationReport:
    """:func:`validate` without the table."""
    issues: list[ValidationIssue] = []
    wired = _wire_ports(diagram)
    _check_wire_dimensions(diagram, issues, wired)
    _check_port_usage(diagram, issues)
    for node in diagram.nodes.values():
        issues.extend(_node_issues(node))
    _check_bangbox_scopes(diagram, issues)
    _check_bangbox_crossings(diagram, issues)
    _check_bangbox_links(diagram, issues)
    _check_bangbox_alignment(diagram, issues)
    _check_bangbox_nesting(diagram, issues)
    _check_index_dimensions(diagram, issues)
    roles = _symbol_roles(diagram)
    _check_symbol_role_collisions(diagram, issues, roles)
    _check_parameter_environment(diagram, issues, roles)
    _check_dimension_consistency(diagram, issues, wired)
    return ValidationReport(tuple(issues))


def validate_or_raise(diagram: Diagram) -> ValidationReport:
    """Run :func:`validate` and raise ValidationFailedError if any hard-failure issue is found.

    Returns the report (which may still carry deferred issues) on success.
    """
    report = validate(diagram)
    if not report.is_valid:
        raise ValidationFailedError(report)
    return report
