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

"""Lean 4 refutations of two concrete diagrams equal up to gates on boundary legs.

:func:`export_gated_refutation` refutes ``a • L = b • R`` through ``G``, the right side with
Z phases, antipodes or Fourier boxes between two copies on boundary legs whose symbolic
contraction is the left side's (:func:`gated`): the file holds the equality
``a • L = c • G``, the refutation ``c • G ≠ b • R`` and the lemma ``through_ne`` joining them
(:func:`~archytaszx.semantics.lean_scaled.joined`).
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Iterator, Sequence

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp
from archytaszx.algebra.phase import INDEX, Phase, PhaseDomainError, PhaseVector
from archytaszx.algebra.scalar import ModDelta, Scalar
from archytaszx.diagram.generators import FOURIER_BOX, Z_SPIDER, GeneratorType
from archytaszx.diagram.graph import Diagram, Direction, GraphError, Node, PortRef
from archytaszx.semantics.contract_symbolic import SymbolicTensor
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_scaled import guarded, joined

GATED_LINE = "  refutation through gates on the right side: L = G, G ≠ R, G = R with "
"""The header line of a :func:`export_gated_refutation`, before the gates."""
MAX_SLOTS = 128
"""Most boundary legs of a pair whose gates are searched."""
MAX_FLIP_SLOTS = 16
"""Most boundary legs of a pair whose antipodes are searched."""
MAX_WIDE_SLOTS = 8
"""Most boundary legs of a pair whose antipodes are tried without a search."""
MAX_GATED = 300
"""Most gated diagrams contracted in one search."""
GATED_NODES = 5_000
"""Most nodes of both sides, counted once per gated diagram, in one search."""

Gate = tuple[PhaseVector | int | None, int, int]
"""A Z phase, None for the antipode, or a number of Fourier boxes between the copies of two
legs; the boundary slot it acts on and the second slot, -1 for a gate on one leg."""


def _attach(diagram: Diagram, slot: int, kind: GeneratorType, phase: PhaseVector | None) -> Node:
    """Put a node of ``kind`` on the boundary slot of ``diagram``, a Z spider without a phase
    with a second output left open; the node."""
    outs, ins = list(diagram.boundary_outputs), list(diagram.boundary_inputs)
    is_out = slot < len(outs)
    refs, at = (outs, slot) if is_out else (ins, slot - len(outs))
    ref = refs[at]
    node = diagram.nodes[ref.node_id]
    dim = (node.outputs if ref.direction is Direction.OUTPUT else node.inputs)[ref.index].dim
    legs = 2 if kind is Z_SPIDER and phase is None else 1
    new = diagram.add_node(kind, [dim], [dim] * legs, phase)
    enter, leave = PortRef(new, Direction.INPUT, 0), PortRef(new, Direction.OUTPUT, 0)
    if is_out:
        diagram.set_boundary_outputs([r for r in outs if r != ref])
        diagram.add_wire(ref, enter)
        refs[at] = leave
    else:
        diagram.set_boundary_inputs([r for r in ins if r != ref])
        diagram.add_wire(leave, ref)
        refs[at] = enter
    diagram.set_boundary_outputs(outs)
    diagram.set_boundary_inputs(ins)
    return diagram.nodes[new]


def with_gate(diagram: Diagram, gate: Gate) -> Diagram:
    """``diagram`` with ``gate`` composed on its boundary slots, outputs counted before inputs."""
    kind, slot, other = gate
    out = diagram.copy()
    if isinstance(kind, PhaseVector):
        _attach(out, slot, Z_SPIDER, kind)
    elif kind is None:
        _attach(out, slot, FOURIER_BOX, None)
        _attach(out, slot, FOURIER_BOX, None)
    else:
        first, last = _attach(out, slot, Z_SPIDER, None), _attach(out, other, Z_SPIDER, None)
        dim = first.outputs[1].dim
        at = PortRef(first.id, Direction.OUTPUT, 1)
        for _ in range(kind):
            box = out.add_node(FOURIER_BOX, [dim], [dim])
            out.add_wire(at, PortRef(box, Direction.INPUT, 0))
            at = PortRef(box, Direction.OUTPUT, 0)
        out.add_wire(at, PortRef(last.id, Direction.OUTPUT, 1))
        out.multiply_scalar(Scalar(sp.sqrt(dim.to_int())))
    return out


def _phases(diagram: Diagram) -> list[PhaseVector]:
    """The distinct phases of the Z spiders of ``diagram`` in node order."""
    out: list[PhaseVector] = []
    for node in diagram.nodes.values():
        if node.generator_type is Z_SPIDER and node.phase is not None and node.phase not in out:
            out.append(node.phase)
    return out


def _flip_sets(slots: int) -> Iterator[tuple[Gate, ...]]:
    """One then two antipodes up to :data:`MAX_FLIP_SLOTS` slots."""
    flips: list[Gate] = [(None, s, -1) for s in range(slots if slots <= MAX_FLIP_SLOTS else 0)]
    yield from ((g,) for g in flips)
    yield from itertools.combinations(flips, 2)


def _gate_sets(left: Diagram, slots: int) -> Iterator[tuple[Gate, ...]]:
    """One then two Z phases of ``left``'s spiders on distinct slots, then :func:`_flip_sets`."""
    singles: list[Gate] = [(p, s, -1) for p in _phases(left) for s in range(slots)]
    yield from ((g,) for g in singles)
    yield from ((g, h) for g, h in itertools.combinations(singles, 2) if g[1] != h[1])
    yield from _flip_sets(slots)


def _ratio_gates(left: Diagram, target: SymbolicTensor, right: SymbolicTensor) -> tuple[Gate, ...]:
    """The gates of ``target`` over ``right`` when it is a product of phases of one index each
    and of `ω^(±i j)` over two indices, one per leg or pair of legs, those with a phase of
    ``left``'s spiders first in their order; empty otherwise."""
    quotient = powsimp(target.entry.to_sympy() / right.entry.to_sympy())
    exponents = [f.exp if isinstance(f, sp.exp) else None for f in sp.Mul.make_args(quotient)]
    slots = {axis.index: i for i, axis in enumerate(target.axes)}
    if None in exponents or quotient == 1:
        return ()
    turns = sp.expand(sp.Add(*exponents) / (2 * sp.pi * sp.I))
    rules: dict[int, sp.Expr] = {}
    gates: list[Gate] = []
    for term in sp.Add.make_args(turns):
        names = sorted(term.free_symbols, key=lambda x: slots.get(x.name, -1))
        at = [slots.get(x.name, -1) for x in names]
        if not at or -1 in at or len(at) > 2:
            return ()
        dim = target.axes[at[0]].dim
        if len(at) == 1:
            rules[at[0]] = rules.get(at[0], sp.Integer(0)) + term.subs(names[0], INDEX)
            continue
        times = term / (names[0] * names[1]) * dim.to_int()
        if dim != target.axes[at[1]].dim or not times.is_Integer:
            return ()
        boxes = {dim.to_int() - 1: 3, 1: 1}.get(int(times) % dim.to_int())
        if boxes is None:
            return ()
        gates.append((boxes, at[0], at[1]))
    phases: list[Gate] = [
        (PhaseVector(target.axes[slot].dim, rule=Phase(rule)), slot, -1)
        for slot, rule in sorted(rules.items())
    ]
    order: list[object] = list(_phases(left))
    phases.sort(key=lambda g: order.index(g[0]) if g[0] in order else len(order))
    return (*phases, *gates)


def _by_rule(diagram: Diagram) -> Diagram | None:
    """``diagram`` with every Z phase rule at a concrete dimension read as its formula, or None
    when it has none that is 0 at 0 and without entries of its own."""
    out = diagram.copy()
    changed = False
    for node_id, node in diagram.nodes.items():
        vec = node.phase
        if node.generator_type is not Z_SPIDER or not isinstance(vec, PhaseVector):
            continue
        rule = vec.stored_rule
        if vec.rule is not None or rule is None or vec.is_weighted or vec._entries:
            continue
        if rule.at(0).to_sympy_turns().is_Integer:
            out.set_phase(node_id, PhaseVector(vec.dim, rule=rule, expand=False))
            changed = True
    return out if changed else None


def _support(tensor: SymbolicTensor) -> list[tuple[sp.Expr, int]] | None:
    """The congruences ``x = 0 mod m``, ``x`` linear over the integers, outside which the entry
    is 0, for an entry that is a nonzero constant times one exponential and deltas; else None."""
    out: list[tuple[sp.Expr, int]] = []
    for f in sp.Mul.make_args(tensor.entry.to_sympy()):
        if isinstance(f, ModDelta):
            x, m = f.args
            names = sorted(x.free_symbols, key=str)
            whole = m.is_Integer and x.is_polynomial(*names) and sp.Poly(x, *names).is_linear
            if not names or not whole or not all(c.is_Integer for c in sp.Poly(x, *names).coeffs()):
                return None
            out.append((x, int(m)))
        elif not (isinstance(f, sp.exp) or (f.is_number and f.is_zero is False)):
            return None
    return out


def _supports_differ(target: SymbolicTensor, right: SymbolicTensor) -> bool:
    """Whether the entry of ``target`` is 0 at some index where that of ``right`` is not, with at
    most two indices of ``right`` negated: phases and antipodes on the legs of ``right`` then
    never give ``target``. False when the congruences are not solved."""
    ours, theirs = _support(target), _support(right)
    axes = [
        (sp.Symbol(a.index, integer=True, nonnegative=True), sp.Symbol(b.index, integer=True))
        for a, b in zip(target.axes, right.axes, strict=True)
    ]
    if ours is None or theirs is None or len({m for _x, m in (*ours, *theirs)}) != 1:
        return False
    m = ours[0][1] if ours else theirs[0][1]
    if any(not a.dim.is_concrete or a.dim.to_int() != m for a in (*target.axes, *right.axes)):
        return False
    named = {str(a): sp.Symbol(f"x{i}") for i, (a, _b) in enumerate(axes)}
    known = {str(b): sp.Symbol(f"x{i}") for i, (_a, b) in enumerate(axes)}

    def read(x: sp.Expr, names: dict[str, sp.Symbol], flip: frozenset[int]) -> dict[int, int]:
        out: dict[int, int] = {}
        poly = sp.Poly(x, *sorted(x.free_symbols, key=str))
        for mono, c in poly.terms():
            at = next((g for g, e in zip(poly.gens, mono, strict=True) if e), None)
            i = -1 if at is None else int(names[str(at)].name[1:])
            out[i] = int(c) * (-1 if i in flip else 1) % m
        return {i: c for i, c in out.items() if c}

    def less(row: dict[int, int], c: int, by: dict[int, int]) -> dict[int, int]:
        out = {i: (row.get(i, 0) - c * by.get(i, 0)) % m for i in row.keys() | by.keys()}
        return {i: v for i, v in out.items() if v}

    slots = range(len(axes))
    most = 3 if len(axes) <= MAX_FLIP_SLOTS else 1
    for flip in (f for n in range(most) for f in itertools.combinations(slots, n)):
        rows = [read(x, known, frozenset(flip)) for x, _m in theirs]
        goals = [read(x, named, frozenset()) for x, _m in ours]
        while rows:
            row = rows.pop()
            if not row:
                continue
            at = next((i for i, c in row.items() if i >= 0 and math.gcd(c, m) == 1), None)
            if at is None:
                return False
            inv = pow(row[at], -1, m)
            row = {i: c * inv % m for i, c in row.items()}
            rows = [less(q, q.get(at, 0), row) for q in rows]
            goals = [less(q, q.get(at, 0), row) for q in goals]
        if not any(goals):
            return False
    return True


def gated(
    left: Diagram, right: Diagram, search: bool = True, flips: bool = False
) -> tuple[Diagram, tuple[Gate, ...]] | None:
    """``right`` with the first gates of :func:`_ratio_gates` and :func:`_gate_sets` whose
    symbolic contraction is ``left``'s, and those gates; None when none of the first
    :data:`MAX_GATED` is, fewer within :data:`GATED_NODES`, and when the two sides have different
    numbers of legs; without ``search`` only the former are tried, with ``flips`` also those of
    :func:`_flip_sets` on up to :data:`MAX_WIDE_SLOTS` legs. None at once when
    :func:`_supports_differ` with the phases of ``right`` read as formulas."""
    from archytaszx.semantics.check import compare_symbolic
    from archytaszx.semantics.contract_symbolic import contract_symbolic
    from archytaszx.semantics.decide import _SYMBOLIC_ERRORS

    errors: tuple[type[Exception], ...] = (*_SYMBOLIC_ERRORS, GraphError, PhaseDomainError)
    slots = len(right.boundary_outputs) + len(right.boundary_inputs)
    sides = [(len(d.boundary_outputs), len(d.boundary_inputs)) for d in (left, right)]
    if sides[0] != sides[1]:
        return None
    if slots > MAX_SLOTS or len({*right.boundary_outputs, *right.boundary_inputs}) != slots:
        return None
    try:
        target = contract_symbolic(left)
        ruled = _by_rule(right)
        if ruled is not None and _supports_differ(target, contract_symbolic(ruled)):
            return None
        first = _ratio_gates(left, target, contract_symbolic(right))
    except errors:
        return None
    tries = min(MAX_GATED, GATED_NODES // max(1, len(left.nodes) + len(right.nodes)))
    for gates in itertools.chain(
        [first] if first else [],
        itertools.islice(_gate_sets(left, slots), tries if search else 0),
        _flip_sets(slots) if flips and not first and slots <= MAX_WIDE_SLOTS else (),
    ):
        middle = right
        try:
            for gate in gates:
                middle = with_gate(middle, gate)
            if compare_symbolic(target, contract_symbolic(middle)).matched:
                return middle, gates
        except errors:
            continue
    return None


def _name(gate: Gate) -> str:
    """The gate as the header line names it."""
    kind, slot, other = gate
    if isinstance(kind, int):
        return f"{kind} F between copies of legs {slot} and {other}"
    return f"{'antipode' if kind is None else kind} on leg {slot}"


def export_gated_refutation(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    index: Sequence[int] | None = None,
    search: bool = True,
    flips: bool = False,
) -> str:
    """Lean 4 source proving ``left ≠ right`` for two concrete diagrams with ``left`` equal to
    ``right`` with gates on its boundary legs (:func:`gated`), refuted first at the
    boundary values ``index``; raises NetUnsupported when no gates are found."""

    def build() -> str:
        found = gated(left, right, search, flips)
        if found is None:
            raise NetUnsupported("no gates on the right side's legs give the left side")
        middle, gates = found
        text = ", ".join(_name(gate) for gate in gates)
        return joined(left, middle, right, f"{GATED_LINE}{text}", name, describe, index)

    return guarded(left, right, build)
