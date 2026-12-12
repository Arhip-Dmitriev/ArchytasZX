"""Exact rewriting of bilinear phase tables into pair-phase gadgets.

A binder ``B(s, t)``, a ``Z(1 -> 1, s t)`` whose stored phases are exactly ``c a b`` turns mod 1
at every joint index ``a t + b``, and a splitter ``S(s, t)``, wired in that order outside every
bang box, are replaced by a copy ``Z(1 -> 2, s)`` of the first digit, a pair phase
``Zp phase{y, x: c y x}`` from it into a merge ``Z(2 -> 1, t)`` on the second digit.
"""

from __future__ import annotations

import math
from fractions import Fraction

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase, Phase, PhaseVector
from archytaszx.diagram.generators import DIM_BINDER, DIM_SPLITTER, PAIR_PHASE, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef

__all__ = ["bilinear_coefficient", "rewrite_phase_tables"]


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
    if phase.rule is not None or s < 2 or t < 2:
        return None
    entries: dict[int, Fraction] = {}
    for index, value in phase.entries().items():
        if not 0 <= index < s * t:
            return None
        turns = _turns(value)
        if turns is None:
            return None
        if turns:
            entries[index] = turns
    c = entries.get(t + 1, Fraction(0))
    if not c:
        return None
    for index, turns in entries.items():
        a, b = divmod(index, t)
        expected = c * a * b
        if turns != expected - math.floor(expected):
            return None
    q = c.denominator
    nonzero = sum(t - math.ceil(t / (q // math.gcd(q, a))) for a in range(s))
    if nonzero != len(entries):
        return None
    return c


def _neighbour(wires: dict[PortRef, PortRef], port: PortRef) -> PortRef | None:
    return wires.get(port)


def rewrite_phase_tables(diagram: Diagram) -> tuple[Diagram, tuple[str, ...]]:
    """``diagram`` with every bilinear phase table outside the bang boxes rewritten (see the
    module docstring), and one note per rewrite; ``diagram`` itself when there is none."""
    boxed: set[NodeId] = set()
    for box in diagram.bang_boxes.values():
        boxed.update(box.node_scope)
    boundary = {*diagram.boundary_inputs, *diagram.boundary_outputs}
    wires: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        wires[wire.a] = wire.b
        wires[wire.b] = wire.a
    found: list[tuple[NodeId, NodeId, NodeId, int, int, Fraction]] = []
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
        c = bilinear_coefficient(node.phase, s, t)
        if c is not None:
            found.append((source.node_id, node_id, target.node_id, s, t, c))
    if not found:
        return diagram, ()
    out = diagram.copy()
    notes: list[str] = []
    moved: dict[PortRef, PortRef] = {}
    for binder_id, table_id, splitter_id, s, t, c in found:
        binder, splitter = out.nodes[binder_id], out.nodes[splitter_id]
        dim_s, dim_t = binder.inputs[0].dim, binder.inputs[1].dim
        ends = {
            "a_in": _neighbour(wires, _in(binder_id, 0)),
            "b_in": _neighbour(wires, _in(binder_id, 1)),
            "a_out": _neighbour(wires, _out(splitter_id, 0)),
            "b_out": _neighbour(wires, _out(splitter_id, 1)),
        }
        inputs = list(out.boundary_inputs)
        outputs = list(out.boundary_outputs)
        for nid in (binder_id, table_id, splitter_id):
            out.remove_node(nid)
        copy = out.add_node(Z_SPIDER, [dim_s], [dim_s, dim_s], phase=PhaseVector(dim_s))
        merge = out.add_node(Z_SPIDER, [dim_t, dim_t], [dim_t], phase=PhaseVector(dim_t))
        pair = out.add_node(
            PAIR_PHASE,
            [dim_s],
            [dim_t],
            phase=PairPhase(
                dim_t, dim_s, Phase(sp.Rational(c.numerator, c.denominator) * INDEX * INDEX2)
            ),
        )
        out.add_wire(_out(copy, 1), _in(pair))
        out.add_wire(_out(pair), _in(merge, 1))
        replace = {
            _in(binder_id, 0): _in(copy, 0),
            _in(binder_id, 1): _in(merge, 0),
            _out(splitter_id, 0): _out(copy, 0),
            _out(splitter_id, 1): _out(merge, 0),
        }
        moved.update(replace)
        for old, key in (
            (_in(binder_id, 0), "a_in"),
            (_in(binder_id, 1), "b_in"),
            (_out(splitter_id, 0), "a_out"),
            (_out(splitter_id, 1), "b_out"),
        ):
            other = ends[key]
            if other is not None:
                other = moved.get(other, other)
                if other.node_id in out.nodes:
                    out.add_wire(other, replace[old])
        out.set_boundary_inputs([replace.get(p, p) for p in inputs])
        out.set_boundary_outputs([replace.get(p, p) for p in outputs])
        notes.append(
            f"B({s}, {t}) -> Z({s * t}) phase table -> S({s}, {t}) as Zp phase{{y, x: "
            f"{c} y x}} (nodes {int(binder_id)}, {int(table_id)}, {int(splitter_id)})"
        )
    return out, tuple(notes)
