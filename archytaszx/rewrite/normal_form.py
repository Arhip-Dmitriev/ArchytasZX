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

"""Normal-form driver: reduce a diagram to the fixpoint of the normal-form rule set.

:func:`normal_form` runs :func:`~archytaszx.rewrite.engine.apply_until_fixpoint` over
:func:`~archytaszx.rewrite.engine.normal_form_rules` (or the rules given), records every
:class:`~archytaszx.rewrite.engine.RewriteResult`, and keys the result by the
:func:`~archytaszx.diagram.compare.canonical_key` of its :func:`comparison_view`.

:func:`normal_form` on a diagram with a discard runs :func:`mixed_normal_form_rules`, the
discard rules first, so every discard is pushed through the isometries those rules absorb
before the pure part is normalised; a mixed diagram's :func:`comparison_view` carries the
scalar ``c * conj(c)``, the CPM scalar.

:attr:`NormalForm.diagram` is the exact strategy output, so the recorded results replay onto
it id for id. :func:`comparison_view` sorts each Z and X spider's legs per direction, clears
the parameter environment and replaces the scalar by its
:meth:`~archytaszx.algebra.scalar.Scalar.simplify` form; two normal forms are the same when
their views share a :func:`view_key` and are :func:`views_isomorphic`, both blind to the
order of a spider's legs within a direction.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar, ScalarError
from archytaszx.diagram.compare import canonical_form, canonical_key, isomorphic
from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.rewrite.cache import IncrementalMatcher, RewriteCache, keyable
from archytaszx.rewrite.engine import (
    DEFAULT_GUARD,
    ReplayedResults,
    RewriteResult,
    StopReason,
    StrategyOutcome,
    TerminationGuard,
    apply_until_fixpoint,
    normal_form_rules,
)
from archytaszx.rewrite.rule import (
    DimensionConstraint,
    Pattern,
    RewriteGrammarError,
    Rule,
    assumed,
)


@dataclass(frozen=True, slots=True, eq=False)
class NormalForm:
    """A diagram's reduction: the source, the reduced diagram, its provenance and its key."""

    source: Diagram
    diagram: Diagram
    outcome: StrategyOutcome
    results: tuple[RewriteResult, ...] | ReplayedResults
    key: str

    def __post_init__(self) -> None:
        """Validate every field's type, in declaration order."""
        if not isinstance(self.source, Diagram):
            raise RewriteGrammarError(
                f"NormalForm.source must be a Diagram, got {type(self.source).__name__}"
            )
        if not isinstance(self.diagram, Diagram):
            raise RewriteGrammarError(
                f"NormalForm.diagram must be a Diagram, got {type(self.diagram).__name__}"
            )
        if not isinstance(self.outcome, StrategyOutcome):
            raise RewriteGrammarError(
                f"NormalForm.outcome must be a StrategyOutcome, got {type(self.outcome).__name__}"
            )
        if not isinstance(self.results, ReplayedResults) and (
            not isinstance(self.results, tuple)
            or not all(isinstance(result, RewriteResult) for result in self.results)
        ):
            raise RewriteGrammarError(
                "NormalForm.results must be a tuple of RewriteResult or a ReplayedResults"
            )
        if not isinstance(self.key, str):
            raise RewriteGrammarError(
                f"NormalForm.key must be a str, got {type(self.key).__name__}"
            )

    @property
    def reached_fixpoint(self) -> bool:
        """True when the strategy stopped at a fixpoint rather than a guard."""
        return self.outcome.stop_reason is StopReason.FIXPOINT

    @property
    def assumed_constraints(self) -> tuple[DimensionConstraint, ...]:
        """Every assumed dimension equation across the steps, by :func:`assumed`."""
        return assumed(c for step in self.outcome.steps for c in step.dimension_constraints)


def _require_diagram(what: str, value: object) -> Diagram:
    """``value`` itself when it is a Diagram, else a RewriteGrammarError naming ``what``."""
    if not isinstance(value, Diagram):
        raise RewriteGrammarError(f"{what} must be a Diagram, got {type(value).__name__}")
    return value


_SIMPLIFIED: dict[object, Scalar] = {}
"""Memo of :func:`_simplified` by the scalar's sympy expression."""

_SIMPLIFIED_CAP = 4096
"""The most entries :data:`_SIMPLIFIED` keeps before it is cleared."""


def _simplified(scalar: Scalar) -> Scalar:
    """``scalar.simplify()``, or ``scalar`` unchanged when simplification raises; memoised by
    the scalar's expression."""
    key = scalar.to_sympy()
    found = _SIMPLIFIED.get(key)
    if found is not None:
        return found
    try:
        out = scalar.simplify()
    except ScalarError:
        out = scalar
    if len(_SIMPLIFIED) >= _SIMPLIFIED_CAP:
        _SIMPLIFIED.clear()
    _SIMPLIFIED[key] = out
    return out


_DIM_TEXT: dict[Dim, str] = {}
"""``str`` of each dimension :func:`_leg_key` has read."""


def _dim_text(dim: Dim) -> str:
    """``str(dim)``, memoised in :data:`_DIM_TEXT`."""
    text = _DIM_TEXT.get(dim)
    if text is None:
        text = str(dim)
        if len(_DIM_TEXT) >= _SIMPLIFIED_CAP:
            _DIM_TEXT.clear()
        _DIM_TEXT[dim] = text
    return text


def _first_positions(refs: Sequence[PortRef]) -> dict[PortRef, int]:
    """Each ref's first position in ``refs``."""
    positions: dict[PortRef, int] = {}
    for position, ref in enumerate(refs):
        positions.setdefault(ref, position)
    return positions


def _leg_key(
    diagram: Diagram,
    ref: PortRef,
    partner: PortRef | None,
    boundary: tuple[dict[PortRef, int], dict[PortRef, int]],
) -> tuple[object, ...]:
    """A node-id-free sort key for one spider leg: boundary position, else its partner's shape;
    ``boundary`` holds :func:`_first_positions` of the input and output lists."""
    dim = _dim_text(diagram.nodes[ref.node_id].legs(ref.direction)[ref.index].dim)
    for side, positions in enumerate(boundary):
        position = positions.get(ref)
        if position is not None:
            return (0, side, position, dim)
    if partner is None:
        return (2, dim, ref.index)
    node = diagram.nodes[partner.node_id]
    spider = node.generator_type in (Z_SPIDER, X_SPIDER)
    return (
        1,
        dim,
        node.generator_type.name,
        partner.direction.value,
        -1 if spider else partner.index,
        node.num_inputs,
        node.num_outputs,
        ("None" if node.phase is None else node.phase.digest()),
        ref.index,
    )


def _canonical_legs(diagram: Diagram) -> Diagram:
    """A renumbered copy of ``diagram`` with each Z and X spider's legs sorted per direction by
    :func:`_leg_key`; ``diagram`` itself when it carries a bang box."""
    if diagram.bang_boxes:
        return diagram
    nodes = diagram.nodes
    partner: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        partner[wire.a] = wire.b
        partner[wire.b] = wire.a
    boundary = (
        _first_positions(diagram.boundary_inputs),
        _first_positions(diagram.boundary_outputs),
    )
    order: dict[tuple[NodeId, Direction], list[PortRef]] = {}
    new_index: dict[PortRef, int] = {}
    ids = sorted(nodes)
    for node_id in ids:
        node = nodes[node_id]
        if node.generator_type not in (Z_SPIDER, X_SPIDER):
            continue
        for direction, legs in ((Direction.INPUT, node.inputs), (Direction.OUTPUT, node.outputs)):
            if len(legs) < 2:
                continue
            refs = [PortRef(node_id, direction, i) for i in range(len(legs))]
            refs.sort(key=lambda ref: _leg_key(diagram, ref, partner.get(ref), boundary))
            order[(node_id, direction)] = refs
            for position, ref in enumerate(refs):
                new_index[ref] = position
    view = Diagram()
    new_id: dict[NodeId, NodeId] = {}
    for node_id in ids:
        node = nodes[node_id]
        ins = order.get((node_id, Direction.INPUT))
        outs = order.get((node_id, Direction.OUTPUT))
        new_id[node_id] = view.add_node(
            node.generator_type,
            [port.dim for port in node.inputs]
            if ins is None
            else [node.inputs[ref.index].dim for ref in ins],
            [port.dim for port in node.outputs]
            if outs is None
            else [node.outputs[ref.index].dim for ref in outs],
            phase=node.phase,
        )

    def moved(ref: PortRef) -> PortRef:
        node_id = new_id[ref.node_id]
        position = new_index.get(ref)
        if position is None:
            if ref.index >= len(nodes[ref.node_id].legs(ref.direction)):
                raise KeyError(ref)
            position = ref.index
        return PortRef(node_id, ref.direction, position)

    for wire in diagram.sorted_wires():
        view.add_wire(moved(wire.a), moved(wire.b))
    view.set_boundary_inputs([moved(ref) for ref in diagram.boundary_inputs])
    view.set_boundary_outputs([moved(ref) for ref in diagram.boundary_outputs])
    view.set_scalar(diagram.scalar)
    view.set_parameters(diagram.parameters)
    return view


def comparison_view(diagram: Diagram) -> Diagram:
    """A copy of ``diagram`` with Z and X spider legs in canonical order, an empty parameter
    environment and a simplified scalar; for a mixed diagram, the scalar ``c * conj(c)``."""
    from archytaszx.diagram.mixed import is_pure  # local: mixed imports bangbox

    _require_diagram("comparison_view: diagram", diagram)
    view = _canonical_legs(diagram)
    if view is diagram:
        view = diagram.copy()
    view.set_parameters({})
    scalar = view.scalar if is_pure(view) else view.scalar * view.scalar.conjugate()
    view.set_scalar(_simplified(scalar))
    return view


def mixed_normal_form_rules() -> tuple[Rule, ...]:
    """The forward discard rules, then :func:`normal_form_rules`."""
    from archytaszx.rewrite.rules_discard import DISCARD_AXIOMS, MIXED_RULES

    return (*(MIXED_RULES[a.name] for a in DISCARD_AXIOMS), *normal_form_rules())


def algebraic_view(diagram: Diagram) -> Diagram:
    """:func:`comparison_view` with every spider parameter a weight vector and the scalar, each
    value in the canonical form of :mod:`archytaszx.algebra.algebraic`."""
    from archytaszx.algebra.algebraic import canonical_scalar, canonical_vector

    view = comparison_view(diagram)
    for nid, node in view.nodes.items():
        if node.phase is not None:
            view.set_phase(nid, canonical_vector(node.phase, node.phase.dim))
    view.set_scalar(canonical_scalar(view.scalar))
    return view


def view_key(view: Diagram) -> str:
    """The :func:`~archytaszx.diagram.compare.canonical_key` of a comparison view, up to spider
    leg order."""
    return canonical_key(view, symmetric_legs=True)


def view_form(view: Diagram) -> tuple[str, tuple[object, ...] | None]:
    """:func:`view_key` of a comparison view and its
    :func:`~archytaszx.diagram.compare.canonical_form` profile up to spider leg order."""
    return canonical_form(view, symmetric_legs=True)


def views_isomorphic(a: Diagram, b: Diagram) -> bool:
    """Whether two comparison views are :func:`~archytaszx.diagram.compare.isomorphic` up to
    spider leg order."""
    return isomorphic(a, b, symmetric_legs=True)


def fused_isomorphic(a: Diagram, b: Diagram) -> bool:
    """Whether ``a`` and ``b`` have isomorphic comparison views once each is reduced by spider
    fusion and identity removal."""
    from archytaszx.rewrite.rules_library import IDENTITY_REMOVAL, SPIDER_FUSION

    rules = (SPIDER_FUSION, IDENTITY_REMOVAL)
    fused = [normal_form(d, rules=rules).diagram for d in (a, b)]
    return views_isomorphic(comparison_view(fused[0]), comparison_view(fused[1]))


def _graph_view(diagram: Diagram) -> Diagram:
    """A copy of ``diagram`` with an empty parameter environment and scalar one."""
    view = diagram.copy()
    view.set_parameters({})
    view.set_scalar(Scalar.one())
    return view


def _incremental_cache(rules: Sequence[Rule]) -> RewriteCache:
    """A rewrite cache whose incremental matcher tracks every keyable pattern of ``rules``."""
    patterns = [r.pattern for r in rules if isinstance(r.pattern, Pattern) and keyable(r.pattern)]
    return RewriteCache(incremental=IncrementalMatcher(patterns))


def normal_form(
    diagram: Diagram,
    *,
    rules: Sequence[Rule] | None = None,
    guard: TerminationGuard = DEFAULT_GUARD,
    cache: RewriteCache | None = None,
    replayed: bool = False,
) -> NormalForm:
    """Reduce ``diagram`` under ``rules`` to a fixpoint; by default :func:`normal_form_rules`,
    or :func:`mixed_normal_form_rules` for a diagram with a discard; with ``replayed`` the
    results are a :class:`~archytaszx.rewrite.engine.ReplayedResults` when the rule names are
    distinct."""
    from archytaszx.diagram.mixed import is_pure  # local: mixed imports bangbox

    _require_diagram("normal_form: diagram", diagram)
    if rules is None:
        rule_set: tuple[Rule, ...] = (
            normal_form_rules() if is_pure(diagram) else mixed_normal_form_rules()
        )
    else:
        if isinstance(rules, (str, bytes)) or not isinstance(rules, Sequence):
            raise RewriteGrammarError(
                f"normal_form: rules must be a Sequence of Rule, got {type(rules).__name__}"
            )
        if not all(isinstance(rule, Rule) for rule in rules):
            raise RewriteGrammarError("normal_form: every element of rules must be a Rule")
        rule_set = tuple(rules)
    source = diagram.copy()
    results: list[RewriteResult] = []
    if cache is None:
        cache = _incremental_cache(rule_set)
    replayed = replayed and len({rule.name for rule in rule_set}) == len(rule_set)

    def keep(result: RewriteResult) -> None:
        if replayed:
            results.clear()
        results.append(result)

    outcome = apply_until_fixpoint(
        source.copy(), rule_set, guard=guard, cache=cache, on_result=keep
    )
    return NormalForm(
        source=source,
        diagram=outcome.diagram,
        outcome=outcome,
        results=(
            ReplayedResults(source, rule_set, outcome.steps, results[-1])
            if replayed and results
            else tuple(results)
        ),
        key=view_key(comparison_view(outcome.diagram)),
    )


def same_normal_form(a: NormalForm, b: NormalForm) -> bool:
    """Whether ``a`` and ``b`` share a key and their comparison views are isomorphic."""
    if not isinstance(a, NormalForm) or not isinstance(b, NormalForm):
        raise RewriteGrammarError(
            f"same_normal_form requires two NormalForm instances, got {type(a).__name__} "
            f"and {type(b).__name__}"
        )
    if a.key != b.key:
        return False
    return views_isomorphic(comparison_view(a.diagram), comparison_view(b.diagram))


def isomorphic_up_to_scalar(a: Diagram, b: Diagram) -> bool:
    """Whether ``a`` and ``b`` are isomorphic once scalar and parameters are ignored."""
    _require_diagram("isomorphic_up_to_scalar: a", a)
    _require_diagram("isomorphic_up_to_scalar: b", b)
    return isomorphic(_graph_view(a), _graph_view(b))
