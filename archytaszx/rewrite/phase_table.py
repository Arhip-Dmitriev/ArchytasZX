"""Exact rewriting of bilinear phase tables into pair-phase gadgets.

A binder ``B(s, t)``, a ``Z(1 -> 1, s t)`` whose stored phases are exactly ``c a b`` turns mod 1
at every joint index ``a t + b``, and a splitter ``S(s, t)``, wired in that order outside every
bang box, are replaced by a copy ``Z(1 -> 2, s)`` of the first digit, a pair phase
``Zp phase{y, x: c y x}`` from it into a merge ``Z(2 -> 1, t)`` on the second digit.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase, Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import DIM_BINDER, DIM_SPLITTER, PAIR_PHASE, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.rewrite.engine import RewriteStep
from archytaszx.rewrite.rule import DimensionConstraint, SideConditionOutcome

__all__ = [
    "PhaseTableMatch",
    "bilinear_coefficient",
    "find_phase_tables",
    "phase_table_steps",
    "rewrite_one",
    "rewrite_phase_tables",
]


def _out(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.OUTPUT, index)


def _in(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.INPUT, index)


def _turns(phase: Phase) -> Fraction | None:
    """The phase in turns mod 1 as a fraction; None when it is not rational."""
    value = sp.sympify(phase.to_sympy_turns())
    if not value.is_Rational:
        return None
    turns = Fraction(int(value.p), int(value.q))
    return turns - math.floor(turns)


def bilinear_coefficient(phase: PhaseVector, s: int, t: int) -> Fraction | None:
    """The ``c`` in [0, 1) with ``phase`` exactly ``c a b`` turns mod 1 at every index
    ``a t + b`` (``a < s``, ``b < t``), an index without a stored entry reading 0 turns; None
    when there is none or ``c`` is 0."""
    return _scan(phase, s, t)[0]


_SCANS: dict[tuple[PhaseVector, int, int], tuple[Fraction | None, int]] = {}


def _scan(phase: PhaseVector, s: int, t: int) -> tuple[Fraction | None, int]:
    """:func:`bilinear_coefficient` of ``phase`` and its number of nonzero entries (0 when
    the coefficient is None), memoised per ``(phase, s, t)``."""
    key = (phase, s, t)
    hit = _SCANS.get(key)
    if hit is None:
        if len(_SCANS) >= 4096:
            _SCANS.clear()
        hit = _SCANS[key] = _scan_uncached(phase, s, t)
    return hit


def _scan_uncached(phase: PhaseVector, s: int, t: int) -> tuple[Fraction | None, int]:
    """:func:`_scan` without the memo: entries compared as integers over the denominator of
    the entry at index ``t + 1``."""
    if phase.rule is not None or s < 2 or t < 2:
        return None, 0
    entries = phase.entries()
    first = entries.get(t + 1)
    c = _turns(first) if first is not None else Fraction(0)
    if not c:
        return None, 0
    p, q = c.numerator, c.denominator
    nonzero = 0
    for index, value in entries.items():
        if not 0 <= index < s * t:
            return None, 0
        turns = sp.sympify(value.to_sympy_turns())
        if not turns.is_Rational:
            return None, 0
        vp, vq = int(turns.p), int(turns.q)
        a, b = divmod(index, t)
        if (vp % vq) * q != ((p * a * b) % q) * vq:
            return None, 0
        nonzero += vp % vq != 0
    expected = 0
    for a in range(1, s):
        expected += t - math.ceil(t / (q // math.gcd(q, a)))
        if expected > nonzero:
            return None, 0
    return (c, nonzero) if expected == nonzero else (None, 0)


def _neighbour(wires: dict[PortRef, PortRef], port: PortRef) -> PortRef | None:
    return wires.get(port)


@dataclass(frozen=True, slots=True)
class PhaseTableMatch:
    """One bilinear phase table: its binder, table and splitter nodes, digit dimensions ``s``
    and ``t`` and coefficient ``c``."""

    binder: NodeId
    table: NodeId
    splitter: NodeId
    s: int
    t: int
    c: Fraction

    @property
    def side_condition_outcomes(self) -> tuple[SideConditionOutcome, ...]:
        return ()

    @property
    def dimension_constraints(self) -> tuple[DimensionConstraint, ...]:
        return ()

    @property
    def all_side_conditions_passed(self) -> bool:
        return True

    @property
    def support_node_ids(self) -> tuple[NodeId, ...]:
        return tuple(sorted((self.binder, self.table, self.splitter)))


def _wire_map(diagram: Diagram) -> dict[PortRef, PortRef]:
    wires: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        wires[wire.a] = wire.b
        wires[wire.b] = wire.a
    return wires


def find_phase_tables(diagram: Diagram) -> list[PhaseTableMatch]:
    """Every bilinear phase table of ``diagram`` outside the bang boxes with more than one
    nonzero entry, by table node id."""
    boxed: set[NodeId] = set()
    for box in diagram.bang_boxes.values():
        boxed.update(box.node_scope)
    boundary = {*diagram.boundary_inputs, *diagram.boundary_outputs}
    wires = _wire_map(diagram)
    found: list[PhaseTableMatch] = []
    for node_id, node in sorted(diagram.nodes.items()):
        if node.generator_type.name != Z_SPIDER.name or node_id in boxed:
            continue
        if node.num_inputs != 1 or node.num_outputs != 1 or node.phase is None:
            continue
        source = _neighbour(wires, _in(node_id))
        target = _neighbour(wires, _out(node_id))
        if source is None or target is None:
            continue
        if source.direction is not Direction.OUTPUT or target.direction is not Direction.INPUT:
            continue
        binder, splitter = diagram.nodes[source.node_id], diagram.nodes[target.node_id]
        if binder.generator_type.name != DIM_BINDER.name or source.index != 0:
            continue
        if splitter.generator_type.name != DIM_SPLITTER.name or target.index != 0:
            continue
        if {source.node_id, target.node_id} & boxed or source.node_id == target.node_id:
            continue
        if {_out(source.node_id), _in(target.node_id), _in(node_id), _out(node_id)} & boundary:
            continue
        dims = [diagram.resolve_dim(p.dim) for p in binder.inputs]
        split = [diagram.resolve_dim(p.dim) for p in splitter.outputs]
        if dims != split or not all(d.is_concrete for d in dims):
            continue
        s, t = (d.to_int() for d in dims)
        if diagram.resolve_dim(node.inputs[0].dim).to_int() != s * t:
            continue
        c, nonzero = _scan(node.phase, s, t)
        if c is not None and nonzero > 1:
            found.append(PhaseTableMatch(source.node_id, node_id, target.node_id, s, t, c))
    return found


def _apply(
    out: Diagram, wires: dict[PortRef, PortRef], match: PhaseTableMatch
) -> tuple[dict[PortRef, PortRef], tuple[NodeId, NodeId, NodeId]]:
    """Replaces the phase table ``match`` of ``out`` by its gadget in place, ``wires`` (the
    port-to-port map of ``out``) kept in step; the port mapping and the new node ids."""
    binder_id, table_id, splitter_id = match.binder, match.table, match.splitter
    binder = out.nodes[binder_id]
    dim_s, dim_t = binder.inputs[0].dim, binder.inputs[1].dim
    ends = {
        _in(binder_id, 0): _neighbour(wires, _in(binder_id, 0)),
        _in(binder_id, 1): _neighbour(wires, _in(binder_id, 1)),
        _out(splitter_id, 0): _neighbour(wires, _out(splitter_id, 0)),
        _out(splitter_id, 1): _neighbour(wires, _out(splitter_id, 1)),
    }
    inputs = list(out.boundary_inputs)
    outputs = list(out.boundary_outputs)
    gone = (binder_id, table_id, splitter_id)
    for port in [p for p in wires if p.node_id in gone]:
        other = wires.pop(port, None)
        if other is not None and wires.get(other) == port:
            del wires[other]
    for nid in gone:
        out.remove_node(nid)
    copy = out.add_node(Z_SPIDER, [dim_s], [dim_s, dim_s], phase=PhaseVector(dim_s))
    merge = out.add_node(Z_SPIDER, [dim_t, dim_t], [dim_t], phase=PhaseVector(dim_t))
    c = match.c
    pair = out.add_node(
        PAIR_PHASE,
        [dim_s],
        [dim_t],
        phase=PairPhase(
            dim_t, dim_s, Phase(sp.Rational(c.numerator, c.denominator) * INDEX * INDEX2)
        ),
    )

    def wire(x: PortRef, y: PortRef) -> None:
        out.add_wire(x, y)
        wires[x], wires[y] = y, x

    wire(_out(copy, 1), _in(pair))
    wire(_out(pair), _in(merge, 1))
    replace = {
        _in(binder_id, 0): _in(copy, 0),
        _in(binder_id, 1): _in(merge, 0),
        _out(splitter_id, 0): _out(copy, 0),
        _out(splitter_id, 1): _out(merge, 0),
    }
    joined: set[PortRef] = set()
    for old, other in ends.items():
        if other is not None and replace[old] not in joined:
            other = replace.get(other, other)
            if other.node_id in out.nodes:
                wire(other, replace[old])
                joined.update((other, replace[old]))
    out.set_boundary_inputs([replace.get(p, p) for p in inputs])
    out.set_boundary_outputs([replace.get(p, p) for p in outputs])
    return replace, (copy, merge, pair)


def rewrite_one(diagram: Diagram, match: PhaseTableMatch) -> tuple[Diagram, RewriteStep]:
    """``diagram`` with the phase table ``match`` replaced by its gadget, and the step."""
    binder_id, table_id, splitter_id = match.binder, match.table, match.splitter
    consumed = tuple(
        w
        for w in diagram.wires
        if {w.a.node_id, w.b.node_id} in ({binder_id, table_id}, {table_id, splitter_id})
    )
    out = diagram.copy()
    replace, new = _apply(out, _wire_map(diagram), match)
    step = RewriteStep(
        rule_name="phase_table_pair",
        match=match,
        consumed_node_ids=(binder_id, table_id, splitter_id),
        consumed_wires=consumed,
        side_condition_outcomes=(),
        dimension_constraints=(),
        scalar_introduced=Scalar.one(),
        port_mapping=MappingProxyType(replace),
        new_node_ids=new,
    )
    return out, step


def phase_table_steps(diagram: Diagram) -> list[tuple[Diagram, RewriteStep]]:
    """The rewrites of :func:`rewrite_phase_tables` one table at a time: each step with the
    diagram it leaves."""
    steps: list[tuple[Diagram, RewriteStep]] = []
    current = diagram
    for match in find_phase_tables(diagram):
        current, step = rewrite_one(current, match)
        steps.append((current, step))
    return steps


def rewrite_phase_tables(diagram: Diagram) -> tuple[Diagram, tuple[str, ...]]:
    """``diagram`` with every bilinear phase table outside the bang boxes rewritten (see the
    module docstring), and one note per rewrite; ``diagram`` itself when there is none."""
    matches = find_phase_tables(diagram)
    if not matches:
        return diagram, ()
    out = diagram.copy()
    wires = _wire_map(diagram)
    for match in matches:
        _apply(out, wires, match)
    notes = tuple(
        f"B({m.s}, {m.t}) -> Z({m.s * m.t}) phase table -> S({m.s}, {m.t}) as Zp phase{{y, x: "
        f"{m.c} y x}} (nodes {int(m.binder)}, {int(m.table)}, {int(m.splitter)})"
        for m in matches
    )
    return out, notes
