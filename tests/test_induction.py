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

"""Phase 8 induction module unit suite: error taxonomy, obligation construction, base-value
selection, the discharge ladder, the result shape, and the multiplicity setter.

Covers PHASE8_SPEC.md sections 10, 12, 13 and 14.2.
"""

from __future__ import annotations

import dataclasses
from collections.abc import Callable, Mapping

import numpy as np
import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import (
    BangBox,
    BangBoxDomainError,
    BangBoxGrammarError,
    Mult,
    abstract_port_count,
    abstract_subgraph_count,
    free_mult_symbols,
    instantiate_symbol,
    peel_one,
)
from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import (
    BangBoxId,
    Diagram,
    Direction,
    GraphGrammarError,
    NodeId,
    PortRef,
)
from archytaszx.diagram.validate import IssueKind, validate
from archytaszx.rewrite.engine import apply
from archytaszx.rewrite.match import find_matches
from archytaszx.rewrite.rule import BuildResult, Match, Rule
from archytaszx.rewrite.rules_library import SPIDER_FUSION, spider_fusion_builder
from archytaszx.semantics import induction
from archytaszx.semantics.certificate import compare_structure
from archytaszx.semantics.check import CheckDomainError, compare, score
from archytaszx.semantics.contract_numeric import ContractSizeError
from archytaszx.semantics.induction import (
    InductionDomainError,
    InductionError,
    InductionGrammarError,
    InductionResult,
    StepDischarge,
    TierOutcome,
    Verdict,
    build_obligation,
    choose_base_value,
    choose_index,
    rename_multiplicity,
    successor_diagram,
)

from . import test_phase7_oracle as T7
from . import test_phase8_oracle as T8
from .helpers import build_ghz_with_copy


def _build_boxed_fusion_family() -> tuple[Diagram, Diagram]:
    """The boxed A-into-B example before and after one spider fusion, over the symbolic
    dimension ``d`` and the multiplicity symbol ``m``."""
    pre, a_id, b_id = build_ghz_with_copy(Dim("d"))
    pre, _box_id, _m = abstract_subgraph_count(pre, frozenset({a_id, b_id}), 1, stem="m")
    matches = find_matches(pre)
    assert len(matches) == 1, "expected exactly one fusion match on the boxed A-into-B example"
    post = apply(pre, SPIDER_FUSION, matches[0]).diagram
    return pre, post


def _build_plain_two_spider_diagram() -> Diagram:
    """The A-into-B example with no bang box, over the symbolic dimension ``d``."""
    diagram, _a_id, _b_id = build_ghz_with_copy(Dim("d"))
    return diagram


def _build_boxed_ghz_family(dim_stem: str = "d") -> Diagram:
    """One phased Z spider whose single output leg is port-scope boxed under ``n``."""
    d = Dim(dim_stem)
    diagram = Diagram()
    node = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    ref = PortRef(node, Direction.OUTPUT, 0)
    diagram.set_boundary_outputs([ref])
    diagram, _box_id, _n = abstract_port_count(diagram, ref, 1, stem="n")
    return diagram


def _build_boxed_product_family(dim_stem: str = "d") -> Diagram:
    """One phased Z spider node-scope boxed under ``n``, giving ``n`` independent single-leg
    spiders."""
    d = Dim(dim_stem)
    diagram = Diagram()
    node = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    diagram.set_boundary_outputs([PortRef(node, Direction.OUTPUT, 0)])
    diagram, _box_id, _n = abstract_subgraph_count(diagram, frozenset({node}), 1, stem="n")
    return diagram


def _build_phaseless_boxed_family() -> Diagram:
    """One phaseless Z spider whose single output leg is port-scope boxed under ``n``."""
    d = Dim("d")
    diagram = Diagram()
    node = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=None)
    ref = PortRef(node, Direction.OUTPUT, 0)
    diagram.set_boundary_outputs([ref])
    diagram, _box_id, _n = abstract_port_count(diagram, ref, 1, stem="n")
    return diagram


def _refuse_at_zero(monkeypatch: pytest.MonkeyPatch) -> None:
    """Make :mod:`archytaszx.semantics.induction`'s ``compare`` refuse every ``n = 0`` sample."""

    def refusing(
        left: Diagram, right: Diagram, assignment: Mapping[str, object], **kw: object
    ) -> object:
        if assignment.get("n") == 0:
            raise CheckDomainError("no instance at n = 0")
        return compare(left, right, assignment, **kw)  # type: ignore[arg-type]

    monkeypatch.setattr(induction, "compare", refusing)


def _build_non_bare_multiplicity_diagram(count: Mult) -> Diagram:
    """One phased Z spider node-scope boxed under the multiplicity ``count``."""
    d = Dim("d")
    diagram = Diagram()
    node = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    diagram.set_boundary_outputs([PortRef(node, Direction.OUTPUT, 0)])
    diagram.add_bang_box(count, node_scope=frozenset({node}))
    return diagram


def _build_nested_shared_symbol_family() -> Diagram:
    """One phased Z spider port-scope boxed inside a node-scope box, both boxes carrying the bare
    multiplicity ``m``."""
    d = Dim("d")
    diagram = Diagram()
    node = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    ref = PortRef(node, Direction.OUTPUT, 0)
    diagram.set_boundary_outputs([ref])
    diagram, inner_id, _m = abstract_port_count(diagram, ref, 1, stem="m")
    diagram, outer_id, _m2 = abstract_subgraph_count(diagram, frozenset({node}), 1, stem="m2")
    inner = diagram.bang_boxes[inner_id]
    diagram.remove_bang_box(inner_id)
    diagram.add_bang_box(inner.multiplicity, port_scope=inner.port_scope, parent=outer_id)
    diagram.set_bang_box_multiplicity(outer_id, Mult("m"))
    return diagram


class TestErrorTaxonomy:
    """The module's own exceptions, and the foreign ones it must let through unwrapped."""

    def test_the_module_errors_share_one_root_inheriting_exception(self) -> None:
        assert InductionError.__bases__ == (Exception,)
        assert issubclass(InductionDomainError, InductionError)
        assert issubclass(InductionGrammarError, InductionError)

    @pytest.mark.parametrize("base", [2, -1])
    def test_a_base_index_other_than_zero_or_one_is_rejected(self, base: int) -> None:
        pre, post = _build_boxed_fusion_family()
        with pytest.raises(InductionDomainError, match="base index"):
            build_obligation(pre, post, base=base, witness={"d": 2})

    @pytest.mark.parametrize("width", [0, -1])
    def test_a_non_positive_window_width_is_rejected(self, width: int) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        with pytest.raises(InductionDomainError, match="window width"):
            induction.discharge_oracle_window(obligation, width=width)

    def test_a_diagram_with_no_bang_box_is_rejected(self) -> None:
        diagram = _build_plain_two_spider_diagram()
        with pytest.raises(InductionGrammarError, match="no bang box"):
            choose_index(diagram, diagram)

    def test_an_unknown_multiplicity_symbol_is_rejected(self) -> None:
        pre, post = _build_boxed_fusion_family()
        with pytest.raises(InductionGrammarError, match="no live bang box"):
            choose_index(pre, post, index="nonexistent")

    def test_a_multiple_of_the_index_is_renamed(self) -> None:
        renamed = rename_multiplicity(
            _build_non_bare_multiplicity_diagram(Mult("m") * 2), "m", Mult("k") + 1
        )
        (box,) = renamed.bang_boxes.values()
        assert box.multiplicity == Mult("k") * 2 + 2

    def test_a_product_with_another_symbol_is_rejected(self) -> None:
        diagram = _build_non_bare_multiplicity_diagram(Mult("m") * Mult("p"))
        with pytest.raises(InductionDomainError, match="n \\+ c"):
            rename_multiplicity(diagram, "m", Mult("k"))

    def test_an_offset_multiplicity_is_renamed(self) -> None:
        renamed = rename_multiplicity(
            _build_non_bare_multiplicity_diagram(Mult("m") + 1), "m", Mult("k")
        )
        assert [b.multiplicity for b in renamed.bang_boxes.values()] == [Mult("k") + 1]

    def test_an_unbound_free_symbol_is_rejected_before_the_oracle_sees_it(self) -> None:
        pre, post = _build_boxed_fusion_family()
        with pytest.raises(InductionGrammarError, match="uninstantiated"):
            build_obligation(pre, post)

    def test_symbolic_contraction_settles_a_variable_rank_step(self) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        outcome = induction.discharge_symbolic_contraction(obligation)
        assert outcome.settled, outcome.reason

    def test_symbolic_contraction_is_in_the_default_ladder_before_the_oracle_window(
        self,
    ) -> None:
        ladder = list(induction.DEFAULT_LADDER)
        assert (
            ladder.index(induction.StepDischarge.SYMBOLIC_CONTRACTION)
            == ladder.index(induction.StepDischarge.INDUCTION_REWRITE) + 1
        )
        assert ladder.index(induction.StepDischarge.SYMBOLIC_CONTRACTION) < ladder.index(
            induction.StepDischarge.ORACLE_WINDOW
        )

    def test_an_oversized_instantiation_propagates_the_contract_size_error(self) -> None:
        family = _build_boxed_ghz_family()
        obligation = build_obligation(family, family, witness={"d": 3})
        with pytest.raises(ContractSizeError):
            induction.discharge_oracle_window(obligation, max_elements=2)

    def test_an_unbound_dimension_is_refused_before_any_contraction(self) -> None:
        pre, post = _build_boxed_fusion_family()
        with pytest.raises(induction.InductionGrammarError, match="uninstantiated"):
            induction.prove_by_induction(pre, post)

    def test_a_base_forced_onto_an_unavailable_instance_raises_an_induction_error(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """A named base with no evaluable instance fails as this module's own error."""
        _refuse_at_zero(monkeypatch)
        family = _build_phaseless_boxed_family()
        with pytest.raises(InductionDomainError, match="no evaluable instance"):
            induction.prove_by_induction(family, family, base=0, witness={"d": 2})


class TestObligationConstruction:
    """Renaming a multiplicity index, and the six diagrams an obligation is built from."""

    def test_rename_multiplicity_renames_every_box_carrying_the_index(self) -> None:
        diagram = _build_nested_shared_symbol_family()
        renamed = rename_multiplicity(diagram, "m", Mult("k"))
        carried = [box.multiplicity for box in renamed.bang_boxes.values()]
        assert all(mult.is_bare_symbol for mult in carried)
        assert {mult.bare_symbol_name() for mult in carried} == {"k"}

    def test_rename_multiplicity_drops_the_consumed_parameter_binding(self) -> None:
        diagram = _build_nested_shared_symbol_family()
        renamed = rename_multiplicity(diagram, "m", Mult("k"))
        assert "m" in diagram.parameters
        assert "m" not in renamed.parameters

    def test_rename_multiplicity_leaves_the_input_diagram_untouched(self) -> None:
        pre, _post = _build_boxed_fusion_family()
        before = pre.copy()
        rename_multiplicity(pre, "m", Mult("k"))
        assert compare_structure(pre, before).identical

    @pytest.mark.parametrize(
        "source",
        [
            "dim d\ncount n\na = Z(0 -> 1, d) phase{k: n*k/d}\nrepeat n as C: a",
            "dim d\ncount n\na = Z(0 -> 1, d)\nrepeat n as C: a\ncopy scalar C: d^(n/2)",
        ],
    )
    def test_a_renamed_diagram_round_trips_through_the_listing(self, source: str) -> None:
        """A phase rule and a copy scalar over the index survive renaming it to k and k + 1."""
        from archytaszx.repl.parser import parse_dsl, parse_listing
        from archytaszx.repl.printer import render_graph

        diagram = parse_dsl(source)
        for replacement in (Mult("k"), Mult("k") + 1):
            renamed = rename_multiplicity(diagram, "n", replacement)
            assert "n" not in induction._all_free_symbols(renamed)
            back = parse_listing(render_graph(renamed))
            assert compare_structure(renamed, back).identical

    def test_the_successor_diagram_carries_a_non_bare_multiplicity(self) -> None:
        pre, _post = _build_boxed_fusion_family()
        successor = successor_diagram(pre, "m")
        for box in successor.bang_boxes.values():
            assert not box.multiplicity.is_bare_symbol

    def test_the_successor_diagram_validates(self) -> None:
        pre, _post = _build_boxed_fusion_family()
        successor = successor_diagram(pre, "m")
        assert validate(successor).errors == ()

    def test_a_step_symbol_colliding_with_a_free_symbol_is_renamed_fresh(self) -> None:
        family = _build_boxed_ghz_family("k")
        obligation = build_obligation(family, family, witness={"k": 2})
        assert obligation.step_symbol != "k"

    def test_the_obligation_records_every_other_symbol_as_held_symbolic(self) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        assert "d" in obligation.held_symbolic


class TestBaseCase:
    """Which multiplicity the base is taken at, and what a failure there reports."""

    def test_the_base_is_chosen_at_zero_when_zero_evaluates(self) -> None:
        pre, post = _build_boxed_fusion_family()
        assert choose_base_value(pre, post, "m", {"d": 2}) == 0

    def test_the_base_falls_back_to_one_when_zero_is_structurally_unavailable(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        _refuse_at_zero(monkeypatch)
        left = _build_phaseless_boxed_family()
        right = _build_phaseless_boxed_family()
        assert choose_base_value(left, right, "n", {"d": 2}) == 1

    def test_killing_the_last_leg_leaves_zero_evaluable(self) -> None:
        left = _build_phaseless_boxed_family()
        right = _build_phaseless_boxed_family()
        assert choose_base_value(left, right, "n", {"d": 2}) == 0

    @pytest.mark.parametrize("d_value", [2, 3])
    def test_a_mismatch_at_zero_does_not_advance_the_base_to_one(self, d_value: int) -> None:
        left = _build_boxed_ghz_family()
        right = _build_boxed_product_family()
        at_zero = compare(left, right, {"n": 0, "d": d_value})
        assert not at_zero.matched
        assert at_zero.max_abs_deviation > 0
        at_one = compare(left, right, {"n": 1, "d": d_value})
        assert at_one.matched, at_one.reason
        assert choose_base_value(left, right, "n", {"d": d_value}) == 0
        result = induction.prove_by_induction(left, right, witness={"d": d_value})
        assert result.verdict is Verdict.REFUTED, result.reason

    def test_a_family_false_at_the_base_reports_the_base_as_the_counterexample(self) -> None:
        left = _build_boxed_ghz_family()
        right = _build_boxed_product_family()
        result = induction.prove_by_induction(left, right, witness={"d": 2})
        assert result.counterexample == result.base_value

    def test_a_base_failure_short_circuits_before_any_tier_runs(self) -> None:
        left = _build_boxed_ghz_family()
        right = _build_boxed_product_family()
        result = induction.prove_by_induction(left, right, witness={"d": 2})
        assert result.tiers == ()


def _ladder_build_false_near_identity() -> tuple[Diagram, Diagram]:
    """The bang-boxed GHZ family against the boxed product family, over a symbolic ``d``.

    The two agree at ``n = 1`` and diverge at ``n = 2``.
    """
    d = Dim("d")

    left = Diagram()
    left_spider = left.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    left_ref = PortRef(left_spider, Direction.OUTPUT, 0)
    left.set_boundary_outputs([left_ref])
    left, _left_box, _left_n = abstract_port_count(left, left_ref, 1, stem="n")

    right = Diagram()
    right_spider = right.add_node(
        Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {})
    )
    right.set_boundary_outputs([PortRef(right_spider, Direction.OUTPUT, 0)])
    right, _right_box, _right_n = abstract_subgraph_count(
        right, frozenset({right_spider}), 1, stem="n"
    )
    return left, right


def _ladder_box_killing_builder(diagram: Diagram, match: Match) -> BuildResult:
    """``spider_fusion_builder`` followed by the removal of every live bang box."""
    built = spider_fusion_builder(diagram, match)
    for box_id in sorted(built.diagram.bang_boxes):
        built.diagram.remove_bang_box(box_id)
    return built


def _ladder_symbol_consuming_rule() -> Rule:
    """Spider fusion rebuilt with a builder that drops the multiplicity symbol."""
    return dataclasses.replace(
        SPIDER_FUSION, name="ladder_symbol_consuming_fusion", builder=_ladder_box_killing_builder
    )


def _ladder_uniform_outcome(result: InductionResult) -> TierOutcome:
    """The uniform-rewrite tier's outcome in ``result.tiers``."""
    for outcome in result.tiers:
        if outcome.discharge is StepDischarge.UNIFORM_REWRITE:
            return outcome
    raise AssertionError(f"no uniform-rewrite tier in {[t.discharge for t in result.tiers]!r}")


class TestLadder:
    """Tier order, tier misses, and the verdicts each tier is allowed to produce."""

    def test_the_uniform_tier_is_tried_before_the_induction_tier(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(pre, post, witness={"d": 2})
        assert result.verdict is Verdict.PROVED_UNIFORM, result.reason

    def test_a_tier_that_consumes_the_multiplicity_symbol_does_not_settle(self) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        outcome = induction.discharge_uniform_rewrite(
            obligation, rules=[_ladder_symbol_consuming_rule()]
        )
        assert outcome.settled is False, outcome.reason
        assert outcome.reason == "a step consumed the multiplicity symbol"

    def test_an_oracle_window_only_verdict_is_not_a_proof(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.ORACLE_WINDOW,)
        )
        assert result.verdict is Verdict.SCHEMA_CHECKED, result.reason
        assert result.proved is False

    def test_the_schema_checked_reason_says_it_is_not_a_proof(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.ORACLE_WINDOW,)
        )
        assert "not a proof" in result.reason

    def test_a_schema_checked_result_emits_no_certificate(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.ORACLE_WINDOW,)
        )
        assert result.verdict is Verdict.SCHEMA_CHECKED, result.reason
        assert result.derivation is None

    def test_an_exhausted_ladder_is_inconclusive_not_refuted(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.UNIFORM_REWRITE,), rules=()
        )
        assert result.verdict is Verdict.INCONCLUSIVE, result.reason

    def test_the_step_budget_terminates_a_non_closing_rewrite(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.UNIFORM_REWRITE,), max_steps=0
        )
        outcome = _ladder_uniform_outcome(result)
        assert outcome.settled is False, outcome.reason
        assert outcome.reason == "step budget 0 exhausted"


class TestResultShape:
    """The invariants every :class:`~archytaszx.semantics.induction.InductionResult` carries."""

    def test_the_result_is_frozen(self) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        result = InductionResult(
            verdict=Verdict.PROVED_UNIFORM,
            index=obligation.index,
            base_value=obligation.base_value,
            reason="",
            obligation=obligation,
        )
        with pytest.raises((AttributeError, dataclasses.FrozenInstanceError)):
            result.verdict = Verdict.REFUTED  # type: ignore[misc]

    def test_a_refuted_result_always_carries_a_reason_and_a_counterexample(self) -> None:
        left, right = _ladder_build_false_near_identity()
        result = induction.prove_by_induction(left, right, witness={"d": 2}, base=1)
        assert result.verdict is Verdict.REFUTED, result.reason
        assert result.reason
        assert result.counterexample is not None

    def test_proved_is_true_for_exactly_the_two_proved_verdicts(self) -> None:
        pre, post = _build_boxed_fusion_family()
        obligation = build_obligation(pre, post, witness={"d": 2})
        proved = {Verdict.PROVED_UNIFORM, Verdict.PROVED_INDUCTION}
        for verdict in Verdict:
            result = InductionResult(
                verdict=verdict,
                index=obligation.index,
                base_value=obligation.base_value,
                reason="",
                obligation=obligation,
            )
            assert result.proved is (verdict in proved), verdict

    def test_held_symbolic_is_empty_for_a_window_only_verdict(self) -> None:
        pre, post = _build_boxed_fusion_family()
        result = induction.prove_by_induction(
            pre, post, witness={"d": 2}, ladder=(StepDischarge.ORACLE_WINDOW,)
        )
        assert result.verdict is Verdict.SCHEMA_CHECKED, result.reason
        assert result.held_symbolic == frozenset()


def _mult_node_scope_box() -> BangBox:
    """A node-scope bang box over one node, under the bare symbol ``m``."""
    return BangBox(
        id=BangBoxId(0),
        multiplicity=Mult.symbol("m"),
        node_scope=frozenset({NodeId(0)}),
        parent=None,
    )


def _mult_port_scope_box() -> BangBox:
    """A port-scope bang box over one output port, under the bare symbol ``m``."""
    ref = PortRef(NodeId(0), Direction.OUTPUT, 0)
    return BangBox(
        id=BangBoxId(0),
        multiplicity=Mult.symbol("m"),
        port_scope=frozenset({ref}),
        parent=None,
    )


def _mult_single_spider_diagram() -> tuple[Diagram, NodeId, PortRef]:
    """One Z spider with a single boundary output leg, at the symbolic dimension ``d``."""
    d = Dim("d")
    diagram = Diagram()
    node_id = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    ref = PortRef(node_id, Direction.OUTPUT, 0)
    diagram.set_boundary_outputs([ref])
    return diagram, node_id, ref


def _mult_port_scope_diagram() -> tuple[Diagram, BangBoxId]:
    """One spider whose single output leg carries a port-scope box. Returns the box id."""
    diagram, _node_id, ref = _mult_single_spider_diagram()
    box_id = diagram.add_bang_box(Mult.symbol("k2"), port_scope=frozenset({ref}), parent=None)
    return diagram, box_id


def _mult_nested_family() -> tuple[Diagram, BangBoxId, BangBoxId]:
    """Two boundary spiders under a node-scope outer box, one of them under a node-scope inner
    box parented to it. Returns the diagram with the outer and inner box ids."""
    d = Dim("d")
    diagram = Diagram()
    a_id = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    b_id = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
    diagram.set_boundary_outputs(
        [PortRef(a_id, Direction.OUTPUT, 0), PortRef(b_id, Direction.OUTPUT, 0)]
    )
    outer_id = diagram.add_bang_box(
        Mult.symbol("k1"), node_scope=frozenset({a_id, b_id}), parent=None
    )
    inner_id = diagram.add_bang_box(
        Mult.symbol("k2"), node_scope=frozenset({a_id}), parent=outer_id
    )
    return diagram, outer_id, inner_id


class TestMultiplicitySetter:
    """``BangBox.with_multiplicity`` and ``Diagram.set_bang_box_multiplicity`` replace a
    multiplicity in place of the box, leaving id, scope, parent and children untouched."""

    def test_a_bare_symbol_is_replaced_by_a_concrete_count(self) -> None:
        replaced = _mult_node_scope_box().with_multiplicity(Mult(3))
        assert replaced.multiplicity == Mult(3)

    def test_a_bare_symbol_is_replaced_by_a_compound_multiplicity(self) -> None:
        replaced = _mult_node_scope_box().with_multiplicity(Mult("k") + 1)
        assert replaced.multiplicity == Mult("k") + 1
        assert not replaced.multiplicity.is_bare_symbol

    def test_a_symbol_is_replaced_by_another_symbol(self) -> None:
        replaced = _mult_node_scope_box().with_multiplicity(Mult.symbol("n"))
        assert replaced.multiplicity == Mult.symbol("n")
        assert replaced.multiplicity.is_bare_symbol

    def test_with_multiplicity_returns_a_new_box_and_does_not_mutate_the_receiver(self) -> None:
        box = _mult_node_scope_box()
        replaced = box.with_multiplicity(Mult(3))
        assert replaced is not box
        assert box.multiplicity == Mult.symbol("m")

    def test_with_multiplicity_preserves_every_other_field(self) -> None:
        box = BangBox(
            id=BangBoxId(7),
            multiplicity=Mult.symbol("m"),
            node_scope=frozenset({NodeId(1), NodeId(2)}),
            parent=BangBoxId(4),
        )
        replaced = box.with_multiplicity(Mult(3))
        assert replaced.id == box.id
        assert replaced.node_scope == box.node_scope
        assert replaced.port_scope == box.port_scope
        assert replaced.parent == box.parent

    def test_with_multiplicity_round_trips_a_port_scope_box(self) -> None:
        box = _mult_port_scope_box()
        replaced = box.with_multiplicity(Mult(2))
        assert replaced.port_scope == box.port_scope
        assert replaced.node_scope == frozenset()
        assert replaced.multiplicity == Mult(2)

    @pytest.mark.parametrize("build", [_mult_node_scope_box, _mult_port_scope_box])
    def test_with_multiplicity_preserves_the_scope_invariant(
        self, build: Callable[[], BangBox]
    ) -> None:
        replaced = build().with_multiplicity(Mult(2))
        assert bool(replaced.node_scope) != bool(replaced.port_scope)

    def test_with_multiplicity_cannot_smuggle_a_non_mult_past_post_init(self) -> None:
        box = _mult_node_scope_box()
        with pytest.raises(BangBoxGrammarError):
            box.with_multiplicity("not a mult")  # type: ignore[arg-type]

    def test_the_setter_keeps_the_box_id(self) -> None:
        diagram, outer_id, _inner_id = _mult_nested_family()
        before = set(diagram.bang_boxes)
        diagram.set_bang_box_multiplicity(outer_id, Mult(3))
        assert set(diagram.bang_boxes) == before
        assert diagram.bang_boxes[outer_id].multiplicity == Mult(3)

    def test_the_setter_leaves_every_other_field_unchanged(self) -> None:
        diagram, outer_id, _inner_id = _mult_nested_family()
        before = diagram.bang_boxes[outer_id]
        diagram.set_bang_box_multiplicity(outer_id, Mult(3))
        after = diagram.bang_boxes[outer_id]
        assert after.id == before.id
        assert after.node_scope == before.node_scope
        assert after.port_scope == before.port_scope
        assert after.parent == before.parent

    def test_the_setter_round_trips_a_port_scope_box(self) -> None:
        diagram, box_id = _mult_port_scope_diagram()
        before = diagram.bang_boxes[box_id]
        diagram.set_bang_box_multiplicity(box_id, Mult(2))
        after = diagram.bang_boxes[box_id]
        assert after.multiplicity == Mult(2)
        assert after.port_scope == before.port_scope
        assert after.node_scope == frozenset()
        assert after.parent == before.parent

    def test_resetting_a_parent_multiplicity_does_not_orphan_its_child(self) -> None:
        diagram, outer_id, inner_id = _mult_nested_family()
        diagram.set_bang_box_multiplicity(outer_id, Mult(3))

        child_parent = diagram.bang_boxes[inner_id].parent
        assert child_parent == outer_id
        assert child_parent in diagram.bang_boxes

        report = validate(diagram)
        orphaned = [
            issue for issue in report.issues if issue.kind is IssueKind.BANGBOX_UNKNOWN_PARENT
        ]
        assert orphaned == []
        assert report.errors == ()

    def test_the_setter_rejects_an_unknown_box_id(self) -> None:
        diagram, _outer_id, _inner_id = _mult_nested_family()
        with pytest.raises(GraphGrammarError):
            diagram.set_bang_box_multiplicity(BangBoxId(999), Mult(3))

    def test_the_setter_rejects_a_non_mult_multiplicity(self) -> None:
        diagram, outer_id, _inner_id = _mult_nested_family()
        with pytest.raises(GraphGrammarError):
            diagram.set_bang_box_multiplicity(outer_id, "not a mult")


class TestPeelCommutesWithInstantiate:
    """peel_one is the step case's primitive: it must not change what the family denotes."""

    @pytest.mark.parametrize("k", [0, 1, 2, 3, 4])
    @pytest.mark.parametrize(
        "build,symbol",
        [
            (T7._build_ghz_family, "n"),
            (T7._build_nested_two_index_family, "k1"),
        ],
    )
    def test_peel_then_instantiate_at_k_equals_instantiate_at_k_plus_one(
        self, build: Callable[[int], Diagram], symbol: str, k: int
    ) -> None:
        direct = score(instantiate_symbol(build(2), symbol, k + 1), {}).tensor
        successor = induction.successor_diagram(build(2), symbol)
        step_symbol = min(free_mult_symbols(successor))
        peeled = peel_one(successor, min(successor.bang_boxes))
        assert peeled.separable == bool(peeled.copy_node_ids)
        via_peel = score(instantiate_symbol(peeled.diagram, step_symbol, k), {}).tensor
        assert direct.shape == via_peel.shape
        assert np.allclose(direct, via_peel)

    def test_a_bare_symbol_multiplicity_cannot_be_peeled(self) -> None:
        family = T7._build_ghz_family(2)
        with pytest.raises(BangBoxDomainError):
            peel_one(family, min(family.bang_boxes))


class TestStepCaseIsReachableAndSound:
    """The k to k+1 tier settles a true family and never settles a false one."""

    def test_a_nested_family_is_proved_by_induction(self) -> None:
        left = T7._build_nested_two_index_family(2)
        right = T7._build_nested_two_index_family(2)
        result = induction.prove_by_induction(
            left, right, witness={"d": 2}, ladder=(induction.StepDischarge.INDUCTION_REWRITE,)
        )
        assert result.verdict is induction.Verdict.PROVED_INDUCTION
        assert result.proved

    def test_the_step_tier_refuses_a_false_near_identity(self) -> None:
        left, right = T8._build_false_near_identity()
        result = induction.prove_by_induction(
            left, right, witness={"d": 2}, ladder=(induction.StepDischarge.INDUCTION_REWRITE,)
        )
        assert not result.proved
        assert result.verdict is not induction.Verdict.PROVED_INDUCTION

    def test_the_step_tier_refuses_a_family_off_by_one_leg(self) -> None:
        left = T7._build_nested_two_index_family(2)
        right = T7._build_nested_two_index_family(3)
        result = induction.prove_by_induction(
            left, right, witness={"d": 2}, ladder=(induction.StepDischarge.INDUCTION_REWRITE,)
        )
        assert not result.proved


class TestStepCaseRefusesUnsoundReductions:
    """The peeled reduction holds only when the copy attaches the same way on both sides."""

    @staticmethod
    def _boxed_pair(
        *, boxed_first: bool, scalar: Scalar | None = None, effect: bool = False
    ) -> Diagram:
        """A Z spider under a node-scope box beside a second spider, in a chosen order."""
        d = Dim.symbol("d")
        diagram = Diagram()
        boxed = diagram.add_node(
            Z_SPIDER,
            input_dims=[d] if effect else [],
            output_dims=[] if effect else [d],
            phase=PhaseVector(d, {}),
        )
        other = diagram.add_node(X_SPIDER, input_dims=[], output_dims=[d], phase=PhaseVector(d, {}))
        boxed_ref = PortRef(boxed, Direction.INPUT if effect else Direction.OUTPUT, 0)
        other_ref = PortRef(other, Direction.OUTPUT, 0)
        order = [boxed_ref, other_ref] if boxed_first else [other_ref, boxed_ref]
        if effect:
            diagram.set_boundary_inputs([boxed_ref])
            diagram.set_boundary_outputs([other_ref])
        else:
            diagram.set_boundary_outputs(order)
        if scalar is not None:
            diagram.multiply_scalar(scalar)
        diagram, _box, _n = abstract_subgraph_count(diagram, frozenset({boxed}), 1, stem="n")
        return diagram

    def _verdict(self, left: Diagram, right: Diagram) -> induction.InductionResult:
        return induction.prove_by_induction(
            left, right, witness={"d": 2}, ladder=(induction.StepDischarge.INDUCTION_REWRITE,)
        )

    def test_a_boundary_permutation_is_not_proved(self) -> None:
        """The two sides are transposes at every n >= 1 and agree only at the base."""
        left = self._boxed_pair(boxed_first=True)
        right = self._boxed_pair(boxed_first=False)
        assert compare(left, right, {"d": 2, "n": 1}).matched is False
        assert not self._verdict(left, right).proved

    def test_a_scalar_difference_is_not_proved(self) -> None:
        """The sides differ by a factor that only agrees at the witness's own d."""
        left = self._boxed_pair(boxed_first=True, scalar=Scalar.from_dim(Dim.symbol("d")))
        right = self._boxed_pair(boxed_first=True, scalar=Scalar.rational(2))
        assert compare(left, right, {"d": 3, "n": 1}).matched is False
        assert not self._verdict(left, right).proved

    def test_an_input_output_swap_is_not_proved(self) -> None:
        """A copy with a boundary output is not a copy with a boundary input."""
        left = self._boxed_pair(boxed_first=True)
        right = self._boxed_pair(boxed_first=True, effect=True)
        assert not self._verdict(left, right).proved

    def test_the_true_family_is_still_proved(self) -> None:
        left = self._boxed_pair(boxed_first=True)
        right = self._boxed_pair(boxed_first=True)
        result = self._verdict(left, right)
        assert result.verdict is induction.Verdict.PROVED_INDUCTION


_CLUSTER_SPEC = """dim d
count n
h = Z(0 -> 1, d)
repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)
wire h.out0 -- v.in0, v.out1 -- f.in0, f.out0 -- w.in0
chain V: w.out0 -> v.in0
outputs v.out0, w.out0
scalar d^(-1/2)"""

_CLUSTER_CIRCUIT = """dim d
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = F(d)
g4 = Z(1 -> 2, d)
g5 = Z(2 -> 1, d)
g6 = F(d)
wire g0.out0 -- g1.in0, g2.out0 -- g3.in0, g1.out0 -- g4.in0, g3.out0 -- g5.in0
wire g4.out1 -- g6.in0, g6.out0 -- g5.in1
repeat n as C0: g2, g3, g4, g5, g6
chain C0: g5.out0 -> g4.in0
outputs g4.out0, g5.out0
scalar 1/sqrt(d)"""


class TestSymbolicDimensionBase:
    """Induction with the oracle off keeps ``d`` formal at the base (74.3)."""

    @staticmethod
    def _decide(circuit: str, spec: str) -> object:
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics.decide import decide_equal

        return decide_equal(parse_dsl(circuit), parse_dsl(spec), samples=[])

    def test_the_chain_cluster_state_is_proved_with_d_formal(self) -> None:
        from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict

        decision = self._decide(_CLUSTER_CIRCUIT, _CLUSTER_SPEC)
        assert decision.verdict is EqualityVerdict.EQUAL  # type: ignore[attr-defined]
        assert decision.method is DecisionMethod.INDUCTION  # type: ignore[attr-defined]

    @pytest.mark.parametrize(
        ("old", "new"),
        [
            ("f = F(d), w", "f = Z(1 -> 1, d), w"),
            ("w = Z(1 -> 1, d)", "w = Z(1 -> 1, d) phase{k: k/d}"),
            ("outputs v.out0, w.out0", "outputs w.out0, v.out0"),
        ],
    )
    def test_a_broken_spec_is_not_proved(self, old: str, new: str) -> None:
        from archytaszx.semantics.decide import EqualityVerdict

        decision = self._decide(_CLUSTER_CIRCUIT, _CLUSTER_SPEC.replace(old, new))
        assert decision.verdict is not EqualityVerdict.EQUAL  # type: ignore[attr-defined]

    def test_a_proved_base_needs_its_value(self) -> None:
        from archytaszx.repl.parser import parse_dsl

        with pytest.raises(induction.InductionGrammarError):
            induction.build_obligation(
                parse_dsl(_CLUSTER_CIRCUIT), parse_dsl(_CLUSTER_SPEC), base_proved=True
            )


def _twice(text: str, names: tuple[str, ...], boundary: str) -> str:
    """``text`` beside a copy of its body with every name in ``names`` primed, one boundary."""
    import re

    lines = text.splitlines()
    head = [ln for ln in lines if ln.startswith(("dim ", "count "))]
    body = [ln for ln in lines if not ln.startswith(("dim ", "count ", "outputs", "scalar"))]
    pattern = re.compile(r"\b(" + "|".join(names) + r")\b")
    primed = [pattern.sub(lambda m: m.group(1) + "p", ln) for ln in body]
    return "\n".join([*head, *body, *primed, boundary, "scalar d^(-1)"])


_TWO_SPEC = _twice(
    _CLUSTER_SPEC, ("h", "v", "f", "w", "V"), "outputs v.out0, w.out0, vp.out0, wp.out0"
)
_TWO_CIRCUIT = _twice(
    _CLUSTER_CIRCUIT,
    ("g0", "g1", "g2", "g3", "g4", "g5", "g6", "C0"),
    "outputs g4.out0, g5.out0, g4p.out0, g5p.out0",
)


class TestJointPeel:
    """An index carried by several boxes peels them together (75.1)."""

    @staticmethod
    def _decide(spec: str) -> object:
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics.decide import decide_equal

        return decide_equal(parse_dsl(_TWO_CIRCUIT), parse_dsl(spec), samples=[])

    def test_two_chain_cluster_states_are_proved_with_a_kernel_theorem(self) -> None:
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics import kernel
        from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict

        decision = self._decide(_TWO_SPEC)
        assert decision.verdict is EqualityVerdict.EQUAL  # type: ignore[attr-defined]
        assert decision.method is DecisionMethod.INDUCTION  # type: ignore[attr-defined]
        theorem = kernel.from_decision(decision, parse_dsl(_TWO_CIRCUIT), parse_dsl(_TWO_SPEC))
        assert isinstance(theorem, kernel.Theorem)

    @pytest.mark.parametrize(
        ("old", "new"),
        [
            ("fp = F(d), wp", "fp = Z(1 -> 1, d), wp"),
            ("wp = Z(1 -> 1, d)", "wp = Z(1 -> 1, d) phase{k: k/d}"),
            ("vp.out0, wp.out0", "wp.out0, vp.out0"),
        ],
    )
    def test_a_broken_second_chain_is_not_proved(self, old: str, new: str) -> None:
        from archytaszx.semantics.decide import EqualityVerdict

        assert old in _TWO_SPEC
        decision = self._decide(_TWO_SPEC.replace(old, new))
        assert decision.verdict is not EqualityVerdict.EQUAL  # type: ignore[attr-defined]

    def test_the_joint_peel_matches_instantiation(self) -> None:
        from archytaszx.diagram.bangbox import peel_owners
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics.check import compare

        diagram = induction.rename_multiplicity(parse_dsl(_TWO_SPEC), "n", Mult("s") + 1)
        peeled = peel_owners(diagram, "s")
        assert len(peeled.copy_node_ids) == 6
        for s in (0, 1, 2):
            at = {"s": s, "d": 3}
            assert compare(
                instantiate_symbol(peeled.diagram, "s", s), instantiate_symbol(diagram, "s", s), at
            ).matched

    def test_nested_owners_have_no_joint_peel(self) -> None:
        from archytaszx.diagram.bangbox import peel_owners
        from archytaszx.repl.parser import parse_dsl

        nested = "dim d\ncount n\na = Z(1 -> 1, d)\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\n"
        nested += "repeat n as A: a, b\nrepeat n as B in A: b\ninputs a.in0\noutputs b.out0"
        with pytest.raises(BangBoxGrammarError, match="no joint peel"):
            peel_owners(parse_dsl(nested), "n")


def _rows(text: str, nodes: str, chain_box: str, scalar: str) -> str:
    """The chain cluster state ``text`` repeated over ``a`` rows, its chain box ``chain_box``
    counting ``b`` inside each row."""
    out: list[str] = ["dim d", "count a", "count b"]
    for line in text.splitlines()[2:]:
        if line.startswith("scalar"):
            continue
        if line.startswith(f"repeat n as {chain_box}"):
            out.append(f"repeat a as A: {nodes}")
            line = line.replace(f"repeat n as {chain_box}", f"repeat b as {chain_box} in A")
        out.append(line)
    return "\n".join([*out, scalar])


_ROWS_SPEC = _rows(
    _CLUSTER_SPEC.replace(
        "repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)",
        "v = Z(1 -> 2, d)\nf = F(d)\nw = Z(1 -> 1, d)\nrepeat n as V: v, f, w",
    ),
    "h, v, f, w",
    "V",
    "scalar d^(-a/2)",
)
_ROWS_CIRCUIT = _rows(_CLUSTER_CIRCUIT, "g0, g1, g2, g3, g4, g5, g6", "C0", "scalar d^(-a/2)")


class TestLemmaTier:
    """A step whose peeled copies need their own induction closes by a nested decision (75.2)."""

    @staticmethod
    def _decide(spec: str) -> object:
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics.decide import decide_equal

        return decide_equal(parse_dsl(_ROWS_CIRCUIT), parse_dsl(spec), samples=[])

    def test_rows_of_chain_cluster_states_are_proved_with_a_kernel_theorem(self) -> None:
        from archytaszx.repl.parser import parse_dsl
        from archytaszx.semantics import kernel
        from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict

        decision = self._decide(_ROWS_SPEC)
        assert decision.verdict is EqualityVerdict.EQUAL  # type: ignore[attr-defined]
        assert decision.method is DecisionMethod.INDUCTION  # type: ignore[attr-defined]
        assert "lemma" in decision.induction.reason  # type: ignore[attr-defined]
        theorem = kernel.from_decision(decision, parse_dsl(_ROWS_CIRCUIT), parse_dsl(_ROWS_SPEC))
        assert isinstance(theorem, kernel.Theorem)

    @pytest.mark.parametrize(
        ("old", "new"),
        [
            ("f = F(d)", "f = Z(1 -> 1, d)"),
            ("w = Z(1 -> 1, d)", "w = Z(1 -> 1, d) phase{k: k/d}"),
            ("outputs v.out0, w.out0", "outputs w.out0, v.out0"),
        ],
    )
    def test_a_broken_row_is_not_proved(self, old: str, new: str) -> None:
        from archytaszx.semantics.decide import EqualityVerdict

        assert old in _ROWS_SPEC
        decision = self._decide(_ROWS_SPEC.replace(old, new))
        assert decision.verdict is not EqualityVerdict.EQUAL  # type: ignore[attr-defined]


def test_tree_window_keeps_held_symbolic() -> None:
    from archytaszx.semantics.induction import InductionObligation

    empty = Diagram()
    obligation = InductionObligation(
        "m", 1, "k", empty, empty, empty, empty, empty, empty, held_symbolic=frozenset({"d"})
    )
    result = InductionResult(
        verdict=Verdict.PROVED_INDUCTION,
        index="m",
        base_value=1,
        reason="",
        obligation=obligation,
        tiers=(TierOutcome(StepDischarge.TREE_WINDOW, True, ""),),
    )
    assert result.held_symbolic == frozenset({"d"})


def test_rewrite_to_checks_the_target_after_the_last_firing() -> None:
    from archytaszx.semantics.induction import DEFAULT_RULES, _rewrite_to

    pre, _a, _b = build_ghz_with_copy(Dim("d"))
    post = apply(pre, SPIDER_FUSION, SPIDER_FUSION.pattern.find_matches(pre)[0]).diagram
    assert _rewrite_to(pre, post, DEFAULT_RULES, 1, None)[0]
    assert _rewrite_to(post, post, DEFAULT_RULES, 0, None)[0]


def test_concrete_child_tries_rules_in_name_order() -> None:
    seen: list[list[str]] = []

    def spy(source, target, rules, max_steps, guard):  # type: ignore[no-untyped-def]
        seen.append([rule.name for rule in rules])
        return False, (), "spy"

    pre, post = _build_boxed_fusion_family()
    obligation = build_obligation(pre, post, witness={"d": 2})
    zeta = dataclasses.replace(SPIDER_FUSION, name="zeta")
    original = induction._rewrite_to
    induction._rewrite_to = spy
    try:
        induction._concrete_child(obligation, 1, [zeta, SPIDER_FUSION], 4)
    finally:
        induction._rewrite_to = original
    assert seen == [sorted(seen[0])]
