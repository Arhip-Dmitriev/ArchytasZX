"""The comparison of two diagrams' boundary inputs, outputs and their dimensions."""

from __future__ import annotations

import functools
import itertools
from collections.abc import Callable, Mapping, Sequence
from typing import Any, TypeVar, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim, DimensionError, UnifyStatus
from archytaszx.algebra.phase import PhaseError
from archytaszx.algebra.scalar import ScalarError
from archytaszx.diagram.bangbox import (
    BangBoxError,
    boundary_arity,
    free_mult_symbols,
    index_symbols,
    instantiate_symbol,
    port_multiplicity,
)
from archytaszx.diagram.generators import GeneratorError
from archytaszx.diagram.graph import BangBoxId, Diagram, GraphError, PortRef
from archytaszx.diagram.mixed import MixedError
from archytaszx.diagram.ranges import TRUE
from archytaszx.diagram.validate import ValidateError, dimension_conflicts

DOMAIN_ERRORS: tuple[type[Exception], ...] = (
    BangBoxError,
    DimensionError,
    GeneratorError,
    GraphError,
    MixedError,
    PhaseError,
    ScalarError,
    ValidateError,
)


def _in_box_scope(diagram: Diagram) -> bool:
    """Whether any boundary port lies on a bang-boxed node or in a box's port scope."""
    for box in diagram.bang_boxes.values():
        for ref in (*diagram.boundary_inputs, *diagram.boundary_outputs):
            if ref.node_id in box.node_scope or ref in box.port_scope:
                return True
    return False


def _boundary_dims(diagram: Diagram, refs: Sequence[PortRef]) -> tuple[Dim, ...] | None:
    """The dimension of each boundary port in ``refs``, or None when one does not resolve."""
    dims: list[Dim] = []
    for ref in refs:
        node = diagram.nodes.get(ref.node_id)
        if node is None:
            return None
        legs = node.legs(ref.direction)
        if not 0 <= ref.index < len(legs):
            return None
        dims.append(legs[ref.index].dim)
    return tuple(dims)


def _instantiate_at(diagram: Diagram, point: Mapping[str, int]) -> Diagram:
    """``diagram`` with every multiplicity symbol of ``point`` it carries instantiated."""
    for name, value in point.items():
        if name in free_mult_symbols(diagram):
            diagram = instantiate_symbol(diagram, name, value)
    return diagram


def _degree_bound(expr: sp.Expr, symbol: sp.Symbol) -> int:
    """``expr``'s degree in ``symbol``, or 3 when it is not a polynomial in it."""
    try:
        return int(sp.degree(expr, symbol))
    except sp.PolynomialError:
        return 3


def _vanishes(dim: Dim, name: str) -> bool:
    """Whether ``dim`` is below 1 at ``name`` = 0 and every other symbol 1."""
    expr = dim.to_sympy()
    value = expr.subs({s: int(s.name != name) for s in expr.free_symbols})
    return not (value.is_Integer and int(value) >= 1)


def leg_dimensions(*diagrams: Diagram) -> frozenset[str]:
    """The names that no leg or phase dimension of ``diagrams`` they are in allows to be 0."""
    dims: set[Dim] = set()
    for diagram in diagrams:
        for node in diagram.carrier.nodes.values():
            dims |= {port.dim for port in (*node.outputs, *node.inputs)}
            if node.phase is not None:
                dims.add(node.phase.dim)
    return frozenset(n for dim in dims for n in dim.free_symbols if _vanishes(dim, n))


def _arity_witness(
    left: Diagram,
    right: Diagram,
    arity_l: tuple[sp.Expr, sp.Expr],
    arity_r: tuple[sp.Expr, sp.Expr],
    counts: tuple[sp.Expr, sp.Expr],
) -> dict[str, int] | None:
    """The first point of the degree grid from 0, or from 1 for a dimension of a leg, over the
    symbols of ``counts``, where their difference is nonzero and both sides instantiate to the
    substituted arities, or None."""
    difference = sp.expand(counts[0] - counts[1])
    names = sorted(counts[0].free_symbols | counts[1].free_symbols, key=lambda symbol: symbol.name)
    dims = leg_dimensions(left, right)
    least = [int(symbol.name in dims) for symbol in names]
    ranges = [
        range(low, low + _degree_bound(difference, symbol) + 1)
        for low, symbol in zip(least, names, strict=True)
    ]
    for values in itertools.product(*ranges):
        point = {symbol.name: value for symbol, value in zip(names, values, strict=True)}
        mapping = dict(zip(names, values, strict=True))
        if difference.subs(mapping) == 0:
            continue
        try:
            instances = (_instantiate_at(left, point), _instantiate_at(right, point))
        except DOMAIN_ERRORS:
            continue
        for instance, arity in zip(instances, (arity_l, arity_r), strict=True):
            expected = tuple(sp.expand(count.subs(mapping)) for count in arity)
            if boundary_arity(instance) != expected:
                return None
        return point
    return None


def _arity_reason(left: Diagram, right: Diagram) -> str | None:
    """Why the boundary counts, as multiplicity polynomials, differ at an admissible point."""
    arity_l = boundary_arity(left)
    arity_r = boundary_arity(right)
    if arity_l is None or arity_r is None:
        return None
    for label, count_l, count_r in (
        ("input", arity_l[0], arity_r[0]),
        ("output", arity_l[1], arity_r[1]),
    ):
        difference = sp.expand(count_l - count_r)
        if difference == 0:
            continue
        if not (count_l.free_symbols or count_r.free_symbols):
            return f"boundary {label} count {count_l} != {count_r}"
        point = _arity_witness(left, right, arity_l, arity_r, (count_l, count_r))
        if point is None:
            return None
        where = ", ".join(f"{name} = {value}" for name, value in point.items())
        return f"boundary {label} count {count_l} != {count_r}, differing at {where}"
    return None


def never_agree(left: Diagram, right: Diagram) -> str | None:
    """Why the two interfaces can never agree, or None when they might."""
    if _in_box_scope(left) or _in_box_scope(right):
        return _arity_reason(left, right)
    for label, refs_l, refs_r in (
        ("input", left.boundary_inputs, right.boundary_inputs),
        ("output", left.boundary_outputs, right.boundary_outputs),
    ):
        if len(refs_l) != len(refs_r):
            return f"boundary {label} count {len(refs_l)} != {len(refs_r)}"
        dims_l = _boundary_dims(left, refs_l)
        dims_r = _boundary_dims(right, refs_r)
        if dims_l is None or dims_r is None:
            return None
        for position, (dim_l, dim_r) in enumerate(zip(dims_l, dims_r, strict=True)):
            if dim_l.unify(dim_r).status is UnifyStatus.FAILURE:
                return f"boundary {label} {position} has dimension {dim_l} vs {dim_r}, never equal"
    return None


def symbolic_mismatch(left: Diagram, right: Diagram) -> str | None:
    """Why the symbolic rung cannot trust a match: a boundary input/output count or
    per-position dimension that differs; None when none applies or a side holds a tree box,
    whose stored leaf slots stand for b^k slots."""
    if any(box.is_tree for d in (left, right) for box in d.bang_boxes.values()):
        return None
    for label, refs_l, refs_r in (
        ("input", left.boundary_inputs, right.boundary_inputs),
        ("output", left.boundary_outputs, right.boundary_outputs),
    ):
        dims_l = _boundary_dims(left, refs_l)
        dims_r = _boundary_dims(right, refs_r)
        if dims_l is None or dims_r is None:
            return f"a boundary {label} does not resolve"
        if dims_l != dims_r:
            return f"boundary {label} dimensions {dims_l} vs {dims_r}"
    return None


def _dim_counts(diagram: Diagram, refs: Sequence[PortRef]) -> dict[Dim, sp.Expr] | None:
    """The number of boundary ports in ``refs`` of each dimension, as multiplicity polynomials,
    or None when one does not resolve or its dimension reads a box index."""
    dims = _boundary_dims(diagram, refs)
    indices = index_symbols(diagram)
    if dims is None or any(dim.free_symbols & indices for dim in dims):
        return None
    out: dict[Dim, sp.Expr] = {}
    for ref, dim in zip(refs, dims, strict=True):
        count = port_multiplicity(diagram, ref)
        if count is None:
            return None
        out[dim] = sp.expand(out.get(dim, 0) + count)
    return {dim: count for dim, count in out.items() if count != 0}


def _constant_difference(left: Diagram, right: Diagram) -> str | None:
    """The boundary counts that differ by a nonzero constant, or None."""
    arity_l, arity_r = boundary_arity(left), boundary_arity(right)
    if arity_l is None or arity_r is None:
        return None
    for label, count_l, count_r in zip(("input", "output"), arity_l, arity_r, strict=True):
        difference = sp.expand(count_l - count_r)
        if difference != 0 and difference.is_number:
            return f"boundary {label} count {count_l} != {count_r}"
    return None


def counts_at(left: Diagram, right: Diagram, values: Mapping[str, object]) -> str | None:
    """The boundary counts that are different polynomials once ``values`` are substituted, or
    None."""
    arity_l, arity_r = boundary_arity(left), boundary_arity(right)
    if arity_l is None or arity_r is None:
        return None
    for label, count_l, count_r in zip(("input", "output"), arity_l, arity_r, strict=True):
        held = {s: values[s.name] for s in (count_l - count_r).free_symbols if s.name in values}
        if sp.expand((count_l - count_r).subs(held)) != 0:
            return f"boundary {label} count {count_l} != {count_r}"
    return None


def differ_at(left: Diagram, right: Diagram, point: Mapping[str, object]) -> bool:
    """Whether the boundary counts, or the dimensions of two boundaries outside every box, are
    different numbers at ``point``; False for general boxes."""
    if left.family is not None or right.family is not None:
        return False
    arity = boundary_arity(left), boundary_arity(right)
    if arity[0] is None or arity[1] is None:
        return False
    pairs = list(zip(arity[0], arity[1], strict=True))
    if not (_in_box_scope(left) or _in_box_scope(right)):
        dims = [_boundary_dims(d, (*d.boundary_outputs, *d.boundary_inputs)) for d in (left, right)]
        if dims[0] is not None and dims[1] is not None and len(dims[0]) == len(dims[1]):
            pairs += [(a.to_sympy(), b.to_sympy()) for a, b in zip(dims[0], dims[1], strict=True)]
    for a, b in pairs:
        gap = sp.sympify(a - b)
        gap = sp.expand(gap.subs({s: point[s.name] for s in gap.free_symbols if s.name in point}))
        if gap.is_number and gap != 0:
            return True
    return False


def conflict_at(diagram: Diagram, point: Mapping[str, object]) -> str | None:
    """Two dimensions that a wire or a node with a copy at ``point`` takes as equal and that are
    different numbers there, in words, or None."""
    held = dimension_conflicts(diagram)
    if not held:
        return None

    def at(value: Any) -> Any:
        value = sp.sympify(value)
        names = {s: point[s.name] for s in value.free_symbols if s.name in point}
        return simplify(value.subs(names)) if names else value

    boxes = diagram.bang_boxes
    counts = {bid: at(box.multiplicity.to_sympy()) for bid, box in boxes.items()}

    def absent(bid: BangBoxId | None) -> bool:
        """Whether the box has no copy."""
        if bid is None:
            return False
        few = (0,) if boxes[bid].pair_of is None else (0, 1)
        return counts[bid] in few or absent(boxes[bid].parent) or absent(boxes[bid].pair_of)

    gone = {n for bid in boxes if absent(bid) for n in boxes[bid].node_scope}
    for nodes, one, two in held:
        a, b = at(one.to_sympy()), at(two.to_sympy())
        if a.is_number and b.is_number and a != b and not nodes & gone:
            return f"dimensions {a} and {b} on one wire or node"
    return None


SIZES_TRIED = 8
"""How many values of the index :func:`first_difference` tries."""


def first_difference(
    left: Diagram, right: Diagram, index: str, start: int, values: Mapping[str, object]
) -> tuple[int, str] | None:
    """The least value of ``index`` from ``start``, of :data:`SIZES_TRIED`, at which both sides
    instantiated at ``values`` have different boundary dimensions, with those shapes (outputs,
    then inputs); None when there is none or ``values`` leaves a symbol free."""
    from archytaszx.semantics.check import CheckError, instantiate

    errors: tuple[type[Exception], ...] = (CheckError, *DOMAIN_ERRORS)
    for k in range(start, start + SIZES_TRIED):
        shapes = []
        for side in (left, right):
            try:
                at = instantiate(side, {**values, index: k})
            except errors:
                return None
            dims = _boundary_dims(at, (*at.boundary_outputs, *at.boundary_inputs))
            if dims is None or not all(dim.is_concrete for dim in dims):
                return None
            shapes.append((len(at.boundary_outputs), tuple(dim.to_int() for dim in dims)))
        if shapes[0] != shapes[1]:
            (outs_l, shape_l), (outs_r, shape_r) = shapes
            if shape_l != shape_r:
                return k, f"shape mismatch: {shape_l} vs {shape_r}"
            return k, f"output count mismatch: {outs_l} vs {outs_r}"
    return None


def general_boundary(diagram: Diagram) -> tuple[object, ...]:
    """Per side the blocks of the boundary in order: range up to index names and leg dimensions;
    a plain boundary has one block without indices per port."""
    from archytaszx.diagram.general import node_read

    family = diagram.family
    if family is None:
        return tuple(
            tuple(
                ((), (repr(diagram.nodes[r.node_id].legs(r.direction)[r.index].dim),)) for r in refs
            )
            for refs in (diagram.boundary_inputs, diagram.boundary_outputs)
        )
    family = family.normal
    out: dict[str, list[object]] = {"inputs": [], "outputs": []}
    for wires in family.wires:
        if wires.kind == "link" or not family.may(wires.range.guard):
            continue
        dims = []
        for port, terms in wires.ends:
            node = node_read(family.nodes[int(port.node_id)][1], family.ports[port].bind(terms))
            dims.append(repr(node.legs(port.direction)[port.index].dim))
        if wires.range.vars:
            out[wires.kind].append((wires.range, tuple(dims)))
        else:
            out[wires.kind] += [(wires.range.guard, (d,)) for d in dims]
    return tuple(
        tuple(((), b[1]) if b[0] == TRUE else b for b in out[side])  # type: ignore[index]
        for side in ("inputs", "outputs")
    )


def mismatch(left: Diagram, right: Diagram, conditional: bool = False) -> str | None:
    """Why ``left = right`` compares different boundaries, or None: input and output counts,
    then the dimension at each position, or the ports of each dimension when a boundary port is
    boxed and no dimension reads a box index. A ``conditional`` claim, and one over bound
    parameters, is refused only by :func:`never_agree`, or for counts differing by a constant
    when a boundary port is boxed. With general boxes the blocks of the two sides are compared
    in order, up to index names."""
    if left.family is not None or right.family is not None:
        same = general_boundary(left) == general_boundary(right)
        return None if same else "the boundary blocks of the general boxes are not the same"
    boxed = _in_box_scope(left) or _in_box_scope(right)
    conditional = conditional or bool(left.parameters or right.parameters)
    if boxed and conditional:
        return _constant_difference(left, right)
    reason = never_agree(left, right)
    if reason is not None or conditional:
        return reason
    if not boxed:
        return symbolic_mismatch(left, right)
    if any(box.is_tree for d in (left, right) for box in d.bang_boxes.values()):
        return None
    for label, refs_l, refs_r in (
        ("input", left.boundary_inputs, right.boundary_inputs),
        ("output", left.boundary_outputs, right.boundary_outputs),
    ):
        counts_l, counts_r = _dim_counts(left, refs_l), _dim_counts(right, refs_r)
        if counts_l is not None and counts_r is not None and counts_l != counts_r:
            return f"boundary {label} dimensions {_text(counts_l)} vs {_text(counts_r)}"
    return None


def _text(counts: Mapping[Dim, sp.Expr]) -> str:
    return ", ".join(f"{count} of {dim}" for dim, count in counts.items()) or "none"


Exporter = TypeVar("Exporter", bound=Callable[..., Any])


def same_boundary(error: type[Exception] | None) -> Callable[[Exporter], Exporter]:
    """Decorates an exporter of ``left = right``, its first two arguments: a pair with a
    :func:`mismatch` raises ``error``, or gives None when ``error`` is None."""

    def wrap(export: Exporter) -> Exporter:
        @functools.wraps(export)
        def checked(left: Diagram, right: Diagram, *args: object, **options: object) -> object:
            reason = mismatch(left, right)
            if reason is None:
                return export(left, right, *args, **options)
            if error is None:
                return None
            raise error(f"the two sides have different boundaries: {reason}")

        return cast(Exporter, checked)

    return wrap
