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

"""Tests for archytaszx.diagram.validate: the Phase 3 well-formedness checker."""

import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.validate import (
    IssueKind,
    ValidationFailedError,
    validate,
    validate_or_raise,
)

from .helpers import build_ghz_with_copy


class TestGhzWithCopyValidates:
    @pytest.mark.parametrize("d_value", [2, 3])
    def test_concrete_dims_pass(self, d_value: int) -> None:
        diagram, _a, _b = build_ghz_with_copy(Dim.concrete(d_value))
        report = validate(diagram)
        assert report.is_valid, report.errors

    def test_symbolic_dim_with_symbolic_phase_passes(self) -> None:
        d = Dim.symbol("d")
        phase = PhaseVector(d, {1: Phase.symbol("alpha")})
        diagram, _a, _b = build_ghz_with_copy(d, phase_on_a=phase)
        report = validate(diagram)
        assert report.is_valid, report.errors

    def test_validate_or_raise_does_not_raise_on_valid_diagram(self) -> None:
        diagram, _a, _b = build_ghz_with_copy(Dim.concrete(2))
        validate_or_raise(diagram)


class TestDimensionMismatch:
    def test_mismatched_concrete_dims_fail_with_specific_kind(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(3)], output_dims=[])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.DIMENSION_MISMATCH for issue in report.errors)

    def test_validate_or_raise_raises_on_mismatch(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(3)], output_dims=[])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        with pytest.raises(ValidationFailedError):
            validate_or_raise(diagram)


class TestDeferredDimensionConstraint:
    def test_a_product_of_symbols_against_a_concrete_is_deferred_not_error(self) -> None:
        # 6 factors as 1*6, 2*3, 3*2 or 6*1, so d1*d2 == 6 has solutions but no unique
        # one: a residual constraint, neither bound nor rejected.
        d1 = Dim.symbol("d1")
        d2 = Dim.symbol("d2")
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d1 * d2])
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(6)], output_dims=[])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        report = validate(diagram)
        assert report.is_valid
        assert any(issue.kind is IssueKind.DIMENSION_DEFERRED for issue in report.deferred)
        assert not any(issue.kind is IssueKind.DIMENSION_MISMATCH for issue in report.errors)

    def test_symbol_against_a_product_containing_it_binds_the_cofactor(self) -> None:
        # d == d * e cancels to 1 == e, so this pair is decided, not deferred: a
        # DIMENSION_BOUND assumption, never a DIMENSION_MISMATCH.
        d = Dim.symbol("d")
        e = Dim.symbol("e")
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d])
        b = diagram.add_node(Z_SPIDER, input_dims=[d * e], output_dims=[])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        report = validate(diagram)
        assert report.is_valid
        bound = [issue for issue in report.deferred if issue.kind is IssueKind.DIMENSION_BOUND]
        assert bound
        assert "e := 1" in bound[0].message
        assert not any(issue.kind is IssueKind.DIMENSION_MISMATCH for issue in report.errors)


class TestBoundaryViolations:
    def test_duplicate_boundary_entry(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        ref = PortRef(a, Direction.OUTPUT, 0)
        diagram.set_boundary_outputs([ref, ref])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.DUPLICATE_BOUNDARY_ENTRY for issue in report.errors)

    def test_boundary_port_also_wired(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[])
        ref = PortRef(a, Direction.OUTPUT, 0)
        diagram.add_wire(ref, PortRef(b, Direction.INPUT, 0))
        diagram.set_boundary_outputs([ref])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PORT_WIRED_AND_BOUNDARY for issue in report.errors)

    def test_out_of_range_index(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        diagram.set_boundary_outputs([PortRef(a, Direction.OUTPUT, 5)])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PORT_INDEX_OUT_OF_RANGE for issue in report.errors)

    def test_unknown_node_id(self) -> None:
        diagram = Diagram()
        diagram.set_boundary_outputs([PortRef(NodeId(999), Direction.OUTPUT, 0)])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.UNKNOWN_NODE for issue in report.errors)

    def test_malformed_ref_on_both_boundary_lists_reported_once(self) -> None:
        """A ref listed on both boundary lists resolves once, not twice.

        Resolving each list separately would append two identical
        PORT_INDEX_OUT_OF_RANGE issues for one malformed reference."""
        diagram = Diagram()
        n = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        bad = PortRef(n, Direction.INPUT, 7)
        diagram.set_boundary_inputs([bad])
        diagram.set_boundary_outputs([bad])
        report = validate(diagram)
        out_of_range = [
            issue for issue in report.errors if issue.kind is IssueKind.PORT_INDEX_OUT_OF_RANGE
        ]
        assert len(out_of_range) == 1
        # The separate, legitimate DUPLICATE_BOUNDARY_ENTRY finding must still fire.
        assert any(issue.kind is IssueKind.DUPLICATE_BOUNDARY_ENTRY for issue in report.errors)

    def test_wrong_direction_in_boundary_inputs(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        diagram.set_boundary_inputs([PortRef(a, Direction.OUTPUT, 0)])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.BOUNDARY_DIRECTION_MISMATCH for issue in report.errors)

    def test_port_wired_twice(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[])
        c = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[])
        ref = PortRef(a, Direction.OUTPUT, 0)
        diagram.add_wire(ref, PortRef(b, Direction.INPUT, 0))
        diagram.add_wire(ref, PortRef(c, Direction.INPUT, 0))
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PORT_WIRED_TWICE for issue in report.errors)


class TestGeneratorPolicyConformance:
    def test_all_legs_equal_violation(self) -> None:
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[Dim.concrete(3)])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.DIMENSION_POLICY_VIOLATION for issue in report.errors)

    def test_phase_dimension_mismatch(self) -> None:
        diagram = Diagram()
        mismatched_phase = PhaseVector(Dim.concrete(3), {1: Phase.turns(1)})
        diagram.add_node(
            Z_SPIDER,
            input_dims=[Dim.concrete(2)],
            output_dims=[Dim.concrete(2)],
            phase=mismatched_phase,
        )
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors)

    def test_symbolic_leg_dims_deferred_not_hard_error(self) -> None:
        # d1*d2 == 6 has solutions but no unique one, so Dim.unify defers this pair -- it
        # must land as DIMENSION_DEFERRED, not DIMENSION_POLICY_VIOLATION, mirroring the
        # wire-level case in TestDeferredDimensionConstraint.
        d1 = Dim.symbol("d1")
        d2 = Dim.symbol("d2")
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d1 * d2], output_dims=[Dim.concrete(6)])
        report = validate(diagram)
        assert not any(
            issue.kind is IssueKind.DIMENSION_POLICY_VIOLATION for issue in report.errors
        )
        assert any(
            issue.kind is IssueKind.DIMENSION_DEFERRED and issue.node_id is not None
            for issue in report.deferred
        )

    def test_concrete_leg_dims_still_hard_error(self) -> None:
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[Dim.concrete(3)])
        report = validate(diagram)
        assert any(
            issue.kind is IssueKind.DIMENSION_POLICY_VIOLATION and not issue.deferred
            for issue in report.errors
        )

    def test_symbolic_phase_dim_deferred_not_hard_error(self) -> None:
        d1 = Dim.symbol("d1")
        d2 = Dim.symbol("d2")
        phase = PhaseVector(Dim.concrete(6), {1: Phase.symbol("alpha")})
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d1 * d2], output_dims=[d1 * d2], phase=phase)
        report = validate(diagram)
        assert not any(issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors)
        assert any(
            issue.kind is IssueKind.DIMENSION_DEFERRED and issue.node_id is not None
            for issue in report.deferred
        )

    def test_concrete_phase_dim_still_hard_error(self) -> None:
        diagram = Diagram()
        mismatched_phase = PhaseVector(Dim.concrete(3), {1: Phase.turns(1)})
        diagram.add_node(
            Z_SPIDER,
            input_dims=[Dim.concrete(2)],
            output_dims=[Dim.concrete(2)],
            phase=mismatched_phase,
        )
        report = validate(diagram)
        assert any(
            issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH and not issue.deferred
            for issue in report.errors
        )


class TestPhaseDimensionResolvedThroughLegBindings:
    """The TIED_TO_LEG_DIM phase check must compare
    against the leg set's *jointly resolved* dimension (via unify_all), not the raw,
    unresolved first leg -- see archytaszx.diagram.validate._check_generator_policy. Comparing
    against the raw first leg would make the verdict depend on which leg the diagram happens
    to list first, and would let a leg/phase disagreement masked by a leg/leg binding
    computed independently (and discarded) pass as valid even though no single substitution
    satisfies both.
    """

    def test_first_leg_binding_masking_a_phase_disagreement_is_rejected(self) -> None:
        # legs [d, 2] bind d := 2 (independently satisfiable); phase dim 3 unifies against
        # the raw first leg d, binding d := 3. Discarding that binding would leave nothing
        # to catch that d cannot be both 2 and 3 at once. This diagram is unsatisfiable at every
        # substitution (apply d := 2 and phase dim 3 disagrees with leg dim 2).
        d = Dim.symbol("d")
        phase = PhaseVector(Dim.concrete(3), {})
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d, Dim.concrete(2)], output_dims=[], phase=phase)
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors)

    def test_verdict_is_order_independent_across_leg_permutation(self) -> None:
        d = Dim.symbol("d")
        phase = PhaseVector(Dim.concrete(3), {})
        for legs in ([d, Dim.concrete(2)], [Dim.concrete(2), d]):
            diagram = Diagram()
            diagram.add_node(Z_SPIDER, input_dims=list(legs), output_dims=[], phase=phase)
            report = validate(diagram)
            assert not report.is_valid
            assert any(
                issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors
            ), f"legs={legs}: verdict must not depend on leg order"

    def test_phase_agreeing_with_a_bound_leg_symbol_is_accepted(self) -> None:
        # legs [d, 2] bind d := 2; a phase over d (not yet resolved) or over the concrete
        # value 2 must both be accepted -- the resolved leg dimension is 2 either way.
        d = Dim.symbol("d")
        for phase_dim in (d, Dim.concrete(2)):
            diagram = Diagram()
            diagram.add_node(
                Z_SPIDER,
                input_dims=[d, Dim.concrete(2)],
                output_dims=[],
                phase=PhaseVector(phase_dim, {}),
            )
            report = validate(diagram)
            assert not any(
                issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors
            ), f"phase_dim={phase_dim}: {report.errors}"

    def test_failed_leg_set_does_not_also_report_a_phase_mismatch(self) -> None:
        # Legs [2, 3] are already a DIMENSION_POLICY_VIOLATION on their own; the phase
        # check must not additionally fire an arbitrary PHASE_DIMENSION_MISMATCH against
        # whichever leg happens to be first -- the two are distinct findings, and a leg
        # set with no coherent shared dimension has nothing well-defined for the phase to
        # be checked against.
        diagram = Diagram()
        diagram.add_node(
            Z_SPIDER,
            input_dims=[Dim.concrete(2), Dim.concrete(3)],
            output_dims=[],
            phase=PhaseVector(Dim.concrete(5), {}),
        )
        report = validate(diagram)
        assert not report.is_valid
        kinds = {issue.kind for issue in report.errors}
        assert IssueKind.DIMENSION_POLICY_VIOLATION in kinds
        assert IssueKind.PHASE_DIMENSION_MISMATCH not in kinds

    @pytest.mark.parametrize("seed", range(60))
    def test_sweep_over_leg_palettes_permutations_and_phase_dims_is_order_independent(
        self, seed: int
    ) -> None:
        # Domain sweep (not one hand-picked shape, per round 19's own meta-lesson): random
        # leg-dimension palettes, every permutation of them, and a random phase dimension --
        # asserting the verdict (is_valid, and specifically whether a
        # PHASE_DIMENSION_MISMATCH fires) never depends on leg order.
        import itertools
        import random

        rng = random.Random(seed)
        d, e = Dim.symbol("d"), Dim.symbol("e")
        palette = (Dim.concrete(2), Dim.concrete(3), Dim.concrete(5), d, e)
        legs = [rng.choice(palette) for _ in range(rng.randint(1, 3))]
        phase_dim = rng.choice(palette)
        phase = PhaseVector(phase_dim, {})

        verdicts: set[tuple[bool, bool]] = set()
        for perm in itertools.permutations(legs):
            diagram = Diagram()
            diagram.add_node(Z_SPIDER, input_dims=list(perm), output_dims=[], phase=phase)
            report = validate(diagram)
            has_phase_mismatch = any(
                issue.kind is IssueKind.PHASE_DIMENSION_MISMATCH for issue in report.errors
            )
            verdicts.add((report.is_valid, has_phase_mismatch))

        assert len(verdicts) == 1, (
            f"seed {seed}: legs={legs}, phase_dim={phase_dim}: verdict depends on leg "
            f"order across permutations: {verdicts}"
        )


class TestNonConcreteLegBindingIsReportedAsBound:
    """A node whose legs unify only by binding one symbol to another (legs ``d`` and ``e``,
    binding ``d := e``) is recorded as a ``DIMENSION_BOUND`` deferred issue, matching the
    ``BOUND`` :class:`~archytaszx.rewrite.rule.DimensionConstraint`
    :mod:`archytaszx.rewrite.match` records for the structurally identical situation. It never
    fails validation: ``is_valid`` stays True."""

    def test_two_bare_symbol_legs_are_reported_as_bound(self) -> None:
        d = Dim.symbol("d")
        e = Dim.symbol("e")
        diagram = Diagram()
        node_id = diagram.add_node(Z_SPIDER, input_dims=[d, e], output_dims=[])
        diagram.set_boundary_inputs(
            [PortRef(node_id, Direction.INPUT, 0), PortRef(node_id, Direction.INPUT, 1)]
        )
        report = validate(diagram)
        assert report.is_valid
        assert not report.errors
        assert [issue.kind for issue in report.deferred] == [IssueKind.DIMENSION_BOUND]

    def test_a_wire_joining_a_symbol_to_a_concrete_dim_is_reported_as_bound(self) -> None:
        diagram = Diagram()
        a_id = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.symbol("d")])
        b_id = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[])
        diagram.add_wire(PortRef(a_id, Direction.OUTPUT, 0), PortRef(b_id, Direction.INPUT, 0))
        report = validate(diagram)
        assert report.is_valid
        assert IssueKind.DIMENSION_BOUND in {issue.kind for issue in report.deferred}


class TestAllLegsEqualJointSatisfiability:
    """Leg dims must be *jointly* unifiable, not
    merely pairwise-unifiable against the first leg -- see archytaszx.algebra.dimension.unify_all.
    """

    def test_jointly_unsatisfiable_bindings_are_rejected(self) -> None:
        # d unifies with 2 (binds d := 2) and with 3 (binds d := 3) independently, but the
        # two bindings contradict -- validate() must reject this, not silently discard both.
        d = Dim.symbol("d")
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d, Dim.concrete(2), Dim.concrete(3)], output_dims=[])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.DIMENSION_POLICY_VIOLATION for issue in report.errors)

    def test_verdict_is_order_independent(self) -> None:
        d = Dim.symbol("d")
        for dims in ([d, Dim.concrete(2), Dim.concrete(3)], [Dim.concrete(2), d, Dim.concrete(3)]):
            diagram = Diagram()
            diagram.add_node(Z_SPIDER, input_dims=list(dims), output_dims=[])
            report = validate(diagram)
            assert not report.is_valid
            assert any(
                issue.kind is IssueKind.DIMENSION_POLICY_VIOLATION for issue in report.errors
            )

    def test_multiple_residual_deferred_pairs_are_all_reported(self) -> None:
        # Three legs, each pair deferred against the others -- one DIMENSION_DEFERRED
        # issue per residual pair, not one collapsed "strongest" issue for the whole node.
        d1, d2, d3, d4 = (Dim.symbol(name) for name in ("d1", "d2", "d3", "d4"))
        diagram = Diagram()
        node = diagram.add_node(
            Z_SPIDER, input_dims=[d1 * d2, Dim.concrete(6), d3 * d4], output_dims=[]
        )
        diagram.set_boundary_inputs([PortRef(node, Direction.INPUT, i) for i in range(3)])
        report = validate(diagram)
        assert report.is_valid
        deferred_on_node = [
            issue for issue in report.deferred if issue.kind is IssueKind.DIMENSION_DEFERRED
        ]
        assert len(deferred_on_node) >= 2


class TestSymbolRoleCollision:
    """A name cannot legally serve as both a dimension symbol and a phase parameter within
    one diagram (see archytaszx.diagram.validate._classify_symbol_role)."""

    def test_same_name_dimension_and_phase_symbol_is_rejected(self) -> None:
        d = Dim.symbol("d")
        phase = PhaseVector(d, {1: Phase.symbol("d")})
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d, d], output_dims=[], phase=phase)
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.SYMBOL_ROLE_COLLISION for issue in report.errors)

    def test_dimension_symbol_embedded_in_root_of_unity_phase_is_not_a_collision(self) -> None:
        # A root-of-unity phase entry over the node's own symbolic dim legitimately embeds
        # that same dimension symbol (not a distinct phase-role symbol of the same name) --
        # this must not be flagged.
        d = Dim.symbol("d")
        phase = PhaseVector(d, {1: Phase.root_of_unity(1, d)})
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[d, d], output_dims=[], phase=phase)
        report = validate(diagram)
        assert not any(issue.kind is IssueKind.SYMBOL_ROLE_COLLISION for issue in report.errors)

    def test_distinct_symbols_of_the_same_name_are_never_equal(self) -> None:
        # The discriminator itself: Dim.symbol/Phase.symbol/Scalar.symbol build distinct
        # sympy Symbol objects for the same name string, via different assumptions.
        from archytaszx.algebra.scalar import Scalar

        dim_symbol = Dim.symbol("d").to_sympy()
        phase_symbol = Phase.symbol("d").to_sympy_turns()
        scalar_symbol = Scalar.symbol("d").to_sympy()
        assert dim_symbol != phase_symbol
        assert dim_symbol != scalar_symbol
        assert phase_symbol != scalar_symbol

    def test_exponent_symbol_dimension_collision_is_flagged_and_named_correctly(self) -> None:
        # a dimension symbol 'n' and an exponent symbol also named 'n' (d ** n) is a
        # genuine collision -- differing domains under one name (positive vs. merely
        # nonnegative integers) -- and must be reported as {'dimension', 'exponent'}, not
        # mislabelled {'dimension', 'phase'}, which is where an exponent symbol lands if the
        # classifier has no exponent role and it falls through into the "phase" branch.
        from archytaszx.diagram.validate import _classify_symbol_role

        n_dim = Dim.symbol("n")
        d = Dim.symbol("d")
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[n_dim], output_dims=[d**n_dim])
        report = validate(diagram)
        assert not report.is_valid
        collision_issues = [
            issue for issue in report.errors if issue.kind is IssueKind.SYMBOL_ROLE_COLLISION
        ]
        assert collision_issues
        assert "dimension" in collision_issues[0].message
        assert "exponent" in collision_issues[0].message
        assert "phase" not in collision_issues[0].message

        # The classifier itself, directly: an exponent symbol built via Dim.__pow__ must
        # read as "exponent", not "phase".
        exponent_symbol = (d**n_dim).to_sympy().free_symbols - d.to_sympy().free_symbols
        (exponent_sym,) = exponent_symbol
        assert _classify_symbol_role(exponent_sym) == "exponent"

    def test_exponent_and_phase_parameter_sharing_a_name_is_flagged(self) -> None:
        # The false-negative case: were an exponent and a phase parameter (Phase.symbol) to
        # land in one "phase" bucket, a name shared between them would go unflagged.
        d = Dim.symbol("d")
        n = Dim.symbol("n")
        phase = PhaseVector(Dim.concrete(2), {1: Phase.symbol("n")})
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d**n], phase=phase)
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.SYMBOL_ROLE_COLLISION for issue in report.errors)


class TestSymbolConstructorRolesRoundTrip:
    """Every symbol constructor in archytaszx.algebra must round-trip to its own,
    distinct role under _classify_symbol_role -- a test that fails loudly the day a fifth
    constructor is added without updating the classifier to give it a role of its own
    (silently aliasing into an existing one would otherwise only surface as a missed or
    mislabelled SYMBOL_ROLE_COLLISION much later, the way the exponent gap did).
    """

    def test_every_constructor_round_trips_to_a_distinct_role(self) -> None:
        from archytaszx.algebra.scalar import Scalar
        from archytaszx.diagram.validate import _classify_symbol_role

        d = Dim.symbol("d")
        n = (d ** Dim.symbol("n")).to_sympy().free_symbols - d.to_sympy().free_symbols
        (exponent_symbol,) = n

        constructors: dict[str, object] = {
            "dimension": Dim.symbol("s").to_sympy(),
            "exponent": exponent_symbol,
            "phase": Phase.symbol("s").to_sympy_turns(),
            "scalar": Scalar.symbol("s").to_sympy(),
        }

        roles = {name: _classify_symbol_role(symbol) for name, symbol in constructors.items()}
        for name, role in roles.items():
            assert role == name, f"{name} constructor classified as {role!r}, expected {name!r}"
        assert len(set(roles.values())) == len(roles), (
            f"two constructors mapped to the same role: {roles}"
        )


class TestNodeDimensionUndetermined:
    """A node with zero legs and no phase carries its dimension nowhere at all (per the spec,
    "dimension is stored per port, not as one global parameter"), so it is not well-formed
    and :mod:`archytaszx.semantics.denote` refuses it. The invariant: ``validate(d).is_valid``
    implies every node in ``d`` is denotable (see ``tests/test_phase5_exhaustive_oracle.py``'s
    exhaustive sweep, which checks this over its whole space, and ``denote.py``'s own "has no
    legs and no phase vector" message, which this issue's message deliberately echoes)."""

    def test_legless_phaseless_node_is_a_hard_error(self) -> None:
        diagram = Diagram()
        node_id = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[])
        report = validate(diagram)
        assert not report.is_valid
        assert any(
            issue.kind is IssueKind.NODE_DIMENSION_UNDETERMINED
            and issue.node_id == node_id
            and not issue.deferred
            for issue in report.errors
        )

    def test_legless_node_with_a_phase_is_not_flagged(self) -> None:
        diagram = Diagram()
        diagram.add_node(
            Z_SPIDER, input_dims=[], output_dims=[], phase=PhaseVector(Dim.concrete(2), {})
        )
        report = validate(diagram)
        assert not any(
            issue.kind is IssueKind.NODE_DIMENSION_UNDETERMINED for issue in report.issues
        )

    def test_node_with_a_leg_and_no_phase_is_not_flagged(self) -> None:
        diagram = Diagram()
        diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        report = validate(diagram)
        assert not any(
            issue.kind is IssueKind.NODE_DIMENSION_UNDETERMINED for issue in report.issues
        )


class TestDanglingPorts:
    def test_dangling_output_port(self) -> None:
        diagram, a_id, _b = build_ghz_with_copy(Dim.concrete(2))
        # A's output 1 is on the boundary by default; strip it so it dangles.
        diagram.set_boundary_outputs(
            [ref for ref in diagram.boundary_outputs if ref != PortRef(a_id, Direction.OUTPUT, 1)]
        )
        report = validate(diagram)
        assert not report.is_valid
        assert any(
            issue.kind is IssueKind.PORT_UNUSED
            and issue.port_ref == PortRef(a_id, Direction.OUTPUT, 1)
            for issue in report.errors
        )

    def test_dangling_input_port(self) -> None:
        diagram = Diagram()
        b = diagram.add_node(Z_SPIDER, input_dims=[Dim.concrete(2)], output_dims=[])
        report = validate(diagram)
        assert not report.is_valid
        assert any(
            issue.kind is IssueKind.PORT_UNUSED and issue.port_ref == PortRef(b, Direction.INPUT, 0)
            for issue in report.errors
        )

    def test_dangling_port_suppressed_when_node_reference_already_broken(self) -> None:
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim.concrete(2)])
        diagram.set_boundary_outputs([PortRef(a, Direction.OUTPUT, 5)])
        report = validate(diagram)
        assert not report.is_valid
        assert any(issue.kind is IssueKind.PORT_INDEX_OUT_OF_RANGE for issue in report.errors)
        assert not any(issue.kind is IssueKind.PORT_UNUSED for issue in report.errors)


class TestValidationIsPure:
    def test_validate_does_not_mutate_diagram(self) -> None:
        diagram, _a, _b = build_ghz_with_copy(Dim.concrete(2))
        nodes_before = dict(diagram.nodes)
        wires_before = diagram.wires
        boundary_before = diagram.boundary_outputs
        scalar_before = diagram.scalar
        validate(diagram)
        assert dict(diagram.nodes) == nodes_before
        assert diagram.wires == wires_before
        assert diagram.boundary_outputs == boundary_before
        assert diagram.scalar == scalar_before


class TestParameterEnvironmentChecks:
    """FULL_PLAN.md Phase 3 iii: every name the environment binds is a symbol the diagram
    carries, in exactly one role, with a value inside that role's domain."""

    def _node_over(self, dim: Dim, phase: PhaseVector | None = None) -> Diagram:
        diagram = Diagram()
        node_id = diagram.add_node(Z_SPIDER, input_dims=[dim], output_dims=[], phase=phase)
        diagram.set_boundary_inputs([PortRef(node_id, Direction.INPUT, 0)])
        return diagram

    def test_a_binding_the_diagram_carries_is_clean(self) -> None:
        diagram = self._node_over(Dim.symbol("d"))
        diagram.set_parameters({"d": 3})
        report = validate(diagram)
        assert report.is_valid
        assert not report.deferred

    def test_a_name_no_symbol_carries_is_deferred_not_a_hard_error(self) -> None:
        diagram = self._node_over(Dim.symbol("d"))
        diagram.set_parameters({"e": 3})
        report = validate(diagram)
        assert report.is_valid
        kinds = [issue.kind for issue in report.deferred]
        assert IssueKind.PARAMETER_UNKNOWN_SYMBOL in kinds

    def test_a_value_outside_the_dimension_role_domain_is_a_hard_error(self) -> None:
        for value in (0, -4):
            diagram = self._node_over(Dim.symbol("d"))
            diagram.set_parameters({"d": value})
            report = validate(diagram)
            assert not report.is_valid
            assert [issue.kind for issue in report.errors] == [
                IssueKind.PARAMETER_VALUE_OUT_OF_DOMAIN
            ]

    def test_an_exponent_role_admits_zero_but_not_a_negative(self) -> None:
        dim = Dim.symbol("d") ** Dim.symbol("n")
        for value, valid in ((0, True), (-1, False)):
            diagram = self._node_over(dim)
            diagram.set_parameters({"n": value})
            assert validate(diagram).is_valid is valid

    def test_a_phase_role_bounds_the_value_nowhere(self) -> None:
        phase = PhaseVector(Dim.concrete(4), {1: Phase.symbol("theta")})
        diagram = self._node_over(Dim.concrete(4), phase=phase)
        diagram.set_parameters({"theta": -7})
        assert validate(diagram).is_valid

    @pytest.mark.parametrize("dim", ["d^j", "d^(j + 1)"])
    def test_a_copy_index_may_be_in_exponents_and_phases(self, dim: str) -> None:
        from archytaszx.repl.parser import parse_dsl

        text = f"""dim d
count n
s = Z(1 -> 1, {dim})
w = Z(1 -> 1, d) phase{{k: j*k/d}}
repeat n as B index j: s, w
inputs s.in0, w.in0
outputs s.out0, w.out0
"""
        assert validate(parse_dsl(text)).is_valid

    @pytest.mark.parametrize("dim", ["j", "j^2", "j*d"])
    def test_a_copy_index_is_no_factor_of_a_dimension(self, dim: str) -> None:
        from archytaszx.repl.parser import ParseError, parse_dsl

        plain = f"s = Z(1 -> 1, {dim})\nrepeat n as B index j: s\ninputs s.in0\noutputs s.out0\n"
        ranged = f"s = Z(1 -> 1, {dim})\nrepeat j<n as B: s\ninputs s.in0[j]\noutputs s.out0[j]\n"
        for text in (plain, ranged):
            with pytest.raises(
                ParseError, match=r"is 0 in the copy j = 0; a dimension is at least"
            ):
                parse_dsl("dim d\ncount n\n" + text)

    def test_a_built_diagram_with_a_copy_of_dimension_zero_is_refused(self) -> None:
        from archytaszx.diagram.bangbox import Mult
        from archytaszx.semantics import kernel
        from archytaszx.semantics.decide import DecideGrammarError, decide_equal

        diagram = self._node_over(Dim.symbol("j"))
        diagram.add_bang_box(Mult.symbol("n"), index="j", node_scope=frozenset(diagram.nodes))
        zero = "is 0 in the copy j = 0"
        assert zero in validate(diagram).errors[0].message
        with pytest.raises(DecideGrammarError, match=zero):
            decide_equal(diagram, diagram)
        with pytest.raises(kernel.KernelError, match=zero):
            kernel.lean(kernel.refl(diagram))

    @pytest.mark.parametrize("held", ["1<=j<n", "i<j<n"])
    def test_an_index_from_one_on_may_be_a_dimension(self, held: str) -> None:
        from archytaszx.repl.parser import parse_dsl

        at = "[i,j]" if held.startswith("i") else "[j]"
        ends = f"repeat {held} as B: s\ninputs s.in0{at}\noutputs s.out0{at}\n"
        assert validate(parse_dsl(f"dim d\ncount n\ns = Z(1 -> 1, j*d)\n{ends}")).is_valid

    def test_a_pair_index_may_be_a_dimension_and_its_box_index_not(self) -> None:
        from archytaszx.repl.parser import ParseError, parse_dsl

        text = """dim d
count n
s = Z(1 -> 1, d)
g = Z(1 -> 1, m)
repeat n as B index j: s
pairs P of B index m: g
inputs s.in0, g.in0
outputs s.out0, g.out0
"""
        assert validate(parse_dsl(text)).is_valid
        with pytest.raises(ParseError, match="its dimension j is 0 in the copy j = 0"):
            parse_dsl(text.replace("1, m)", "1, j)"))

    def test_a_name_in_two_roles_is_reported_once_as_a_role_collision(self) -> None:
        diagram = self._node_over(Dim.symbol("d") ** Dim.symbol("d"))
        diagram.set_parameters({"d": 0})
        kinds = [issue.kind for issue in validate(diagram).errors]
        assert IssueKind.SYMBOL_ROLE_COLLISION in kinds
        assert IssueKind.PARAMETER_VALUE_OUT_OF_DOMAIN not in kinds


class TestABoundLegDimensionIsReportedEvenWhenTheLegSetDefers:
    """A binding and a residual pair are independent findings, not alternatives: a DEFERRED
    ``unify_all`` can also have bound a symbol, and dropping that binding leaves a report
    whose residual pair is stated at operands nothing in the report explains."""

    def _node_with_legs(self, dims: list[Dim]) -> Diagram:
        diagram = Diagram()
        node_id = diagram.add_node(Z_SPIDER, input_dims=dims, output_dims=[])
        diagram.set_boundary_inputs(
            [PortRef(node_id, Direction.INPUT, i) for i in range(len(dims))]
        )
        return diagram

    def test_a_success_reports_the_binding(self) -> None:
        report = validate(self._node_with_legs([Dim.symbol("d"), Dim.concrete(2)]))
        assert [issue.kind for issue in report.deferred] == [IssueKind.DIMENSION_BOUND]
        assert "d := 2" in report.deferred[0].message

    def test_a_deferred_resolution_reports_the_binding_too(self) -> None:
        d, d1, d2 = Dim.symbol("d"), Dim.symbol("d1"), Dim.symbol("d2")
        report = validate(self._node_with_legs([d, Dim.concrete(2), d1 * d2]))
        kinds = [issue.kind for issue in report.deferred]
        assert kinds == [IssueKind.DIMENSION_BOUND, IssueKind.DIMENSION_DEFERRED]
        assert "d := d1*d2" in report.deferred[0].message

    def test_adding_a_deferring_leg_never_removes_an_assumption(self) -> None:
        d, e = Dim.symbol("d"), Dim.symbol("e")
        two_legs = validate(self._node_with_legs([d, Dim.concrete(2)]))
        three_legs = validate(self._node_with_legs([d, Dim.concrete(2), d * e]))
        assert "d := 2" in " ".join(issue.message for issue in two_legs.deferred)
        assert "d := 2" in " ".join(issue.message for issue in three_legs.deferred)


class TestParameterEnvironmentRefutesADimensionEquality:
    """A wire equality the environment decides is decided, not deferred."""

    @staticmethod
    def _two_spiders(bind: dict[str, int]) -> Diagram:
        x, y = Dim.symbol("x"), Dim.symbol("y")
        diagram = Diagram()
        a = diagram.add_node(Z_SPIDER, input_dims=[x], output_dims=[x])
        b = diagram.add_node(Z_SPIDER, input_dims=[y], output_dims=[y])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        diagram.set_boundary_inputs([PortRef(a, Direction.INPUT, 0)])
        diagram.set_boundary_outputs([PortRef(b, Direction.OUTPUT, 0)])
        for name, value in bind.items():
            diagram.bind_parameter(name, value)
        return diagram

    def test_refuted_wire_equality_is_a_hard_mismatch(self) -> None:
        report = validate(self._two_spiders({"x": 2, "y": 3}))
        assert not report.is_valid
        assert IssueKind.DIMENSION_MISMATCH in {issue.kind for issue in report.errors}

    def test_agreeing_environment_leaves_the_diagram_valid(self) -> None:
        assert validate(self._two_spiders({"x": 2, "y": 2})).is_valid

    def test_unbound_symbols_still_defer(self) -> None:
        report = validate(self._two_spiders({}))
        assert report.is_valid
        assert all(issue.deferred for issue in report.issues if issue.kind.value.startswith("dim"))

    def test_partially_bound_symbols_still_defer(self) -> None:
        assert validate(self._two_spiders({"x": 2})).is_valid

    def test_fusion_does_not_fire_on_a_refuted_equality(self) -> None:
        from archytaszx.rewrite.match import find_matches

        assert find_matches(self._two_spiders({"x": 2, "y": 3})) == ()
        assert len(find_matches(self._two_spiders({"x": 2, "y": 2}))) == 1
        assert len(find_matches(self._two_spiders({}))) == 1
