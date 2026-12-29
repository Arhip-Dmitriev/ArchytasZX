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

"""The tensor-network Lean export: one rewrite step per rule, checked by Lean."""

from __future__ import annotations

import os
import re
from collections.abc import Callable

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.generators import (
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
    GeneratorType,
)
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.repl.parser import parse_diagram, parse_dsl
from archytaszx.rewrite.engine import apply
from archytaszx.rewrite.rules_library import RULES, lookup_rule
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import decide_equal

from .test_incremental_match import fourier_chain
from .test_rules_library_phase11 import (
    bialgebra_diagram,
    fourier_state_diagram,
    hopf_diagram,
    identity_chain,
    state_copy_diagram,
    triangle_chain,
)
from .test_rules_library_swapped import cap_diagram, swap_colours
from .test_rules_zxw import (
    bind_then_split,
    connective_ends,
    split_then_bind,
    state_into,
    triangle_into_effect,
    w_after_z,
    w_into_effect,
    w_into_w,
    z_into_w,
)

CASES: dict[str, Callable[[], Diagram]] = {
    "identity_removal": lambda: identity_chain(3),
    "identity_removal/X": lambda: identity_chain(3, X_SPIDER),
    "triangle_inverse_cancellation": lambda: triangle_chain(3),
    "triangle_inverse_cancellation/Ti": lambda: triangle_chain(3, inverse_first=True),
    "state_copy": lambda: state_copy_diagram(3, 2),
    "state_copy/0": lambda: state_copy_diagram(2, 0),
    "state_copy_swapped": lambda: swap_colours(state_copy_diagram(3, 3)),
    "hopf": lambda: hopf_diagram(3, 1, 1, 1, 1, phases=True),
    "hopf_swapped": lambda: swap_colours(hopf_diagram(3, 1, 1, 1, 1, phases=True)),
    "bialgebra": lambda: bialgebra_diagram(2),
    "bialgebra_swapped": lambda: swap_colours(bialgebra_diagram(2)),
    "fourier_state_color_change": lambda: fourier_state_diagram(3, is_state=True),
    "fourier_state_color_change/effect": lambda: fourier_state_diagram(3, is_state=False),
    "fourier_state_color_change_swapped": lambda: swap_colours(
        fourier_state_diagram(3, is_state=True)
    ),
    "fourier_state_color_change_swapped/effect": lambda: swap_colours(
        fourier_state_diagram(3, is_state=False)
    ),
    "zx_cap": lambda: cap_diagram(3),
    "zx_cap_swapped": lambda: swap_colours(cap_diagram(3)),
    "fourier_cancellation": lambda: fourier_chain(3, 4),
    "w_fusion": w_into_w,
    "w_identity": w_after_z,
    "w_zero_copy": lambda: state_into(W_NODE, 2),
    "triangle_zero_state": lambda: state_into(TRIANGLE, 1),
    "triangle_zero_state/Ti": lambda: state_into(TRIANGLE_INVERSE, 1),
    "triangle_zero_effect": triangle_into_effect,
    "w_z_effect": lambda: w_into_effect(3, 1, Z_SPIDER),
    "w_zero_effect": lambda: w_into_effect(3, 1, X_SPIDER),
    "connective_states": lambda: connective_ends(Z_SPIDER, False),
    "connective_states/effects": lambda: connective_ends(Z_SPIDER, True),
    "connective_states_swapped": lambda: connective_ends(X_SPIDER, False),
    "connective_states_swapped/effects": lambda: connective_ends(X_SPIDER, True),
    "connective_inverse": split_then_bind,
    "connective_inverse_bind_first": bind_then_split,
    "wz_bialgebra": lambda: z_into_w(2, 2),
    "wz_bialgebra/3x2": lambda: z_into_w(3, 2),
}

UNPROVED: set[str] = {
    "bialgebra_swapped_converse",
    "binder_definition_converse",
    "connective_inverse_converse",
    "connective_states_effects_converse",
    "connective_states_states_converse",
    "connective_states_swapped_effects_converse",
    "connective_states_swapped_states_converse",
    "fourier_cancellation_converse",
    "fourier_effect_color_change_converse",
    "fourier_effect_color_change_swapped_converse",
    "fourier_state_color_change_converse",
    "fourier_state_color_change_swapped_converse",
    "hopf_converse",
    "hopf_swapped_converse",
    "qf_bzw_converse",
    "qf_dd_converse",
    "qf_dzx_converse",
    "qf_e_converse",
    "qf_k0_converse",
    "qf_mw_converse",
    "qf_ta_converse",
    "qf_wf_converse",
    "scalar_box_converse",
    "state_copy_converse",
    "state_copy_swapped_converse",
    "triangle_definition",
    "triangle_inverse_cancellation_converse",
    "triangle_inverse_cancellation_ti_t_converse",
    "triangle_inverse_definition",
    "triangle_zero_effect_converse",
    "triangle_zero_state_t_converse",
    "triangle_zero_state_ti_converse",
    "w_identity_converse",
    "w_zero_copy_converse",
    "w_zero_effect_converse",
    "x_fusion_converse",
    "x_spider_definition_converse",
    "zx_cap_converse",
    "zx_cap_swapped_converse",
    "zxw_ad_converse",
    "zxw_b2",
    "zxw_bs0_converse",
    "zxw_bsj_converse",
    "zxw_bzw",
    "zxw_d1_converse",
    "zxw_ept_converse",
    "zxw_h1_converse",
    "zxw_k0_converse",
    "zxw_k1_converse",
    "zxw_k2_converse",
    "zxw_p1_converse",
    "zxw_p1_multiplier_converse",
    "zxw_pcy_converse",
    "zxw_s1_converse",
    "zxw_s2_converse",
    "zxw_s2_pink_converse",
    "zxw_ta_converse",
    "zxw_vw_converse",
    "zxw_zer_converse",
    "zxw_zv_converse",
}


def _one_step(name: str, diagram: Diagram) -> K.Theorem:
    rule = lookup_rule(name.split("/")[0])
    matches = rule.pattern.find_matches(diagram)
    assert matches, name
    return K.rule(diagram, apply(diagram, rule, matches[0]).step)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


def _fusion_with_phases(dim: Dim, generator: GeneratorType) -> Diagram:
    diagram = Diagram()
    concrete = dim.is_concrete
    first = PhaseVector(dim, {1: Phase.symbol("alpha")}) if concrete else None
    second = PhaseVector(dim, {1: Phase.symbol("beta"), 2: Phase.turns(sp.Rational(3, 4))})
    a = diagram.add_node(generator, [dim], [dim, dim], phase=first)
    b = diagram.add_node(
        generator,
        [dim],
        [dim],
        phase=second if concrete else None,
    )
    diagram.add_wire(PortRef(a, Direction.OUTPUT, 1), PortRef(b, Direction.INPUT, 0))
    diagram.set_boundary_inputs([PortRef(a, Direction.INPUT, 0)])
    diagram.set_boundary_outputs([PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.OUTPUT, 0)])
    return diagram


def test_every_rule_has_a_lemma_or_is_listed() -> None:
    assert set(RULES) - set(L._RULES) == UNPROVED


@pytest.mark.parametrize("name", sorted(CASES))
def test_rule_step_exports_without_axioms(name: str) -> None:
    source = L.export(_one_step(name, CASES[name]()))
    assert "\naxiom " not in source and "import ArchytasZX" in source


THROUGH_FORWARD: dict[str, tuple[str, bool]] = {
    "x_spider_definition_converse": ("fourier_state_color_change", False),
    "hopf_converse": ("identity_removal", False),
    "hopf_swapped_converse": ("identity_removal", False),
    "x_fusion_converse": ("bialgebra", False),
    "fourier_effect_color_change_converse": ("identity_removal", False),
    "triangle_zero_effect_converse": ("triangle_inverse_cancellation", True),
    "fourier_cancellation_converse": ("connective_inverse_bind_first", True),
    "zxw_s1_converse": ("bialgebra", False),
    "zxw_ad_converse": ("fourier_cancellation", False),
    "zxw_zv_converse": ("zx_cap_swapped", False),
    "zxw_k0_converse": ("w_zero_copy", True),
}
"""A rule without a direct translator and a case (after one step of its own rule when True)
on which every match exports through :func:`L._through_forward`."""


@pytest.mark.parametrize("name", sorted(THROUGH_FORWARD))
def test_rule_without_a_translator_exports_without_axioms(name: str) -> None:
    case, stepped = THROUGH_FORWARD[name]
    diagram = CASES[case]()
    if stepped:
        diagram = _one_step(case, diagram).rhs
    rule = lookup_rule(name)
    matches = rule.pattern.find_matches(diagram)
    assert matches, name
    for match in matches[:3]:
        source = L.export(K.rule(diagram, apply(diagram, rule, match).step))
        assert "\naxiom " not in source, name


def test_diagrams_are_bridged_in_linear_time() -> None:
    source = L.export(_one_step("zx_cap", cap_diagram(3)))
    for d in ("D0", "D1"):
        assert f"theorem {d}_bd : DBridge.bridgeD " in source
        assert f"theorem {d}_net : {d}.toNet 0 = N{d[1]} := (DBridge.bridgeD_ok " in source
    assert "rfl D0_chk D1_chk, D0_net, D1_net]" in source
    assert "toNet 0 = N0 := by decide" not in source


def test_the_bridge_mirror_refuses_a_misplaced_leg() -> None:
    d = cap_diagram(3)
    lab = L._Export(lambda _: "").labelled(d)
    legs = [([0] * len(d.nodes[n].outputs), [0] * len(d.nodes[n].inputs)) for n in sorted(d.nodes)]
    off = lab.net.summed[0] if lab.net.summed else len(lab.net.bnd)
    labs = dict.fromkeys([*lab.net.bnd, *lab.net.summed], 0)
    assert L._bridge_plan(d, lab.net, off, legs, labs) is not None
    first = lab.net.nodes[0]
    moved = L.LNode(first.kind, tuple(x + 1 for x in first.outs), first.ins, first.dim, first.ph)
    bad = L.LNet((moved, *lab.net.nodes[1:]), lab.net.summed, lab.net.bnd)
    assert L._bridge_plan(d, bad, off, legs, labs) is None


def test_rule_without_a_lemma_is_an_unproved_axiom(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delitem(L._RULES, "wz_bialgebra")
    monkeypatch.delitem(L._RULES, "wz_bialgebra_converse")
    source = L.export(_one_step("wz_bialgebra", z_into_w(2, 2)))
    assert "\naxiom unproved_wz_bialgebra_" in source
    assert "unproved steps: unproved_wz_bialgebra_" in source


def _induction() -> K.Theorem:
    from archytaszx.semantics.prove import prove

    from .test_phase15_oracle import boxed_state_copy

    induction = prove(*boxed_state_copy()).induction
    assert induction is not None
    return K.check(induction)


def _family(name: str) -> K.Theorem:
    from archytaszx.semantics.prove import prove

    from .test_phase15_oracle import PROVED

    outcome = prove(*PROVED[name]())
    assert outcome.certificate is not None
    return K.check(outcome.certificate)


def test_an_induction_exports_without_axioms() -> None:
    source = L.export(_induction())
    assert "\naxiom " not in source
    assert "induction n with" in source and "Equal.of_split" in source
    assert "∀ n : ℕ, Equal ((F d).env (ksOf [n])) (sS d n) N0 (sG d n) N1" in source


def test_a_boxed_rewrite_is_lifted_to_every_multiplicity() -> None:
    source = L.export(_family("boxed_fusion"))
    assert "\naxiom " not in source
    assert "theorem bun1 (d : ℕ) (j : ℕ)" in source and "induction j with" in source
    assert "theorem main (d : ℕ) (m : ℕ) (h_d : 0 < d) :" in source


def test_deferred_dimensions_are_identified() -> None:
    theorem = _family("deferred_fusion")
    assert theorem.assumptions
    source = L.export(theorem)
    assert "\naxiom " not in source
    assert "dimensions assumed equal are one dimension here: d**q = d**p" in source


def _algebraic_family() -> K.Theorem:
    from archytaszx.algebra.scalar import Scalar
    from archytaszx.semantics.prove import prove

    from .test_phase15_oracle import PROVED

    a, b = PROVED["boxed_fusion"]()
    for d in (a, b):
        d.set_scalar(Scalar(d.scalar.to_sympy() * (sp.Integer(2) ** sp.Rational(1, 3) + 1)))
    outcome = prove(a, b)
    assert outcome.certificate is not None
    return K.check(outcome.certificate)


def test_an_algebraic_family_passes_fpos_only_positivity() -> None:
    source = L.export(_algebraic_family())
    assert "theorem Fpos (θ : ℝ) (d : ℕ) (h_d : 0 < d)" in source
    assert "(Fpos θ d h_d)" in source and "(Fpos θ d h_d _)" in source
    assert "Fpos θ d h_d hθ" not in source
    assert source.index("\ndef Δ (θ : ℝ)") < source.index("theorem Δpos")


def test_the_bridge_plan_takes_node_ids_in_any_order() -> None:
    d = cap_diagram(3)
    a = L._Export(lambda _: "")
    lab = a.labelled(d)
    net, ids, off = lab.net, list(lab.order), len(lab.net.bnd)
    legs = [([a.labs[x] for x in n.outs], [a.labs[x] for x in n.ins]) for n in net.nodes]
    assert L._bridge_plan(d, net, off, legs, a.labs, ids) is not None
    rev = L.LNet(tuple(reversed(net.nodes)), net.summed, net.bnd)
    assert L._bridge_plan(d, rev, off, legs[::-1], a.labs, ids[::-1]) is not None


def test_nested_multiplicities_export_without_axioms() -> None:
    source = L.export(_family("two_index_fusion"))
    assert "\naxiom " not in source
    assert "fusionZG" in source and "ksOf [k2, m]" in source


def _port_family(generator: GeneratorType, leg: int) -> K.Theorem:
    from archytaszx.diagram.bangbox import abstract_port_count
    from archytaszx.semantics.prove import prove

    from .helpers import build_ghz_with_copy
    from .test_phase8_oracle import _fuse_once

    diagram, _a, _b = build_ghz_with_copy(Dim("d"), generator_type=generator)
    diagram, _box, _n = abstract_port_count(diagram, diagram.boundary_outputs[leg], 1, stem="n")
    outcome = prove(diagram, _fuse_once(diagram))
    assert outcome.certificate is not None
    return K.check(outcome.certificate)


def _two_boxes() -> K.Theorem:
    from archytaszx.diagram.bangbox import abstract_subgraph_count
    from archytaszx.rewrite.rules_library import SPIDER_FUSION
    from archytaszx.semantics.prove import prove

    d = Dim("d")
    diagram = Diagram()
    outs, pairs = [], []
    for _ in range(2):
        a = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[d, d])
        b = diagram.add_node(Z_SPIDER, input_dims=[d], output_dims=[d])
        diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        outs += [PortRef(a, Direction.OUTPUT, 1), PortRef(b, Direction.OUTPUT, 0)]
        pairs.append(frozenset({a, b}))
    diagram.set_boundary_outputs(outs)
    diagram, _box, _m = abstract_subgraph_count(diagram, pairs[0], 1, stem="m")
    diagram, _box, _p = abstract_subgraph_count(diagram, pairs[1], 1, stem="p")
    goal = diagram
    for _ in range(2):
        goal = apply(goal, SPIDER_FUSION, SPIDER_FUSION.pattern.find_matches(goal)[0]).diagram
    outcome = prove(diagram, goal)
    assert outcome.certificate is not None
    return K.check(outcome.certificate)


def _boxed_rule(name: str) -> K.Theorem:
    from archytaszx.diagram.bangbox import abstract_subgraph_count

    diagram = CASES[name]()
    dim = next(iter(next(iter(diagram.nodes.values())).outputs)).dim
    extra = diagram.add_node(Z_SPIDER, input_dims=[], output_dims=[dim])
    diagram.set_boundary_outputs([*diagram.boundary_outputs, PortRef(extra, Direction.OUTPUT, 0)])
    diagram, _box, _m = abstract_subgraph_count(diagram, frozenset(diagram.nodes), 1, stem="m")
    rule = lookup_rule(name.split("/")[0])
    match = next(m for m in rule.pattern.find_matches(diagram) if m.all_side_conditions_passed)
    return K.rule(diagram, apply(diagram, rule, match).step)


BOXED = [
    "fourier_cancellation",
    "fourier_state_color_change",
    "fourier_state_color_change/effect",
    "identity_removal",
    "identity_removal/X",
    "triangle_inverse_cancellation",
    "triangle_inverse_cancellation/Ti",
    "w_fusion",
    "w_identity",
]


@pytest.mark.parametrize(("generator", "leg"), [(Z_SPIDER, -1), (X_SPIDER, -1), (X_SPIDER, 0)])
def test_fusion_with_a_port_bundle_exports_without_axioms(
    generator: GeneratorType, leg: int
) -> None:
    assert "\naxiom " not in L.export(_port_family(generator, leg))


def test_two_boxes_export_without_axioms() -> None:
    source = L.export(_two_boxes())
    assert "\naxiom " not in source and "ksOf [m, p]" in source and "bunI" in source


@pytest.mark.parametrize("name", BOXED)
def test_a_rule_inside_a_box_exports_without_axioms(name: str) -> None:
    source = L.export(_boxed_rule(name))
    assert "\naxiom " not in source and "theorem bun" in source


def test_symbolic_parameters_become_binders() -> None:
    source = L.export(_one_step("spider_fusion", _fusion_with_phases(Dim.concrete(3), X_SPIDER)))
    assert "theorem main (alpha : ℝ) (beta : ℝ)" in source
    source = L.export(_one_step("spider_fusion", _fusion_with_phases(Dim.symbol("d"), Z_SPIDER)))
    assert "theorem main (d : ℕ) (h_d : 0 < d)" in source


def _identity_chain(n: int) -> str:
    """The Lean export of ``n`` identity spiders of dimension d in a row beside an F of dimension e,
    against one spider and F."""
    from archytaszx.semantics.prove import prove

    lines = ["dim d, e", *(f"x{i} = {'ZX'[i % 2]}(1 -> 1, d)" for i in range(n)), "w = F(e)"]
    wires = "wire " + ", ".join(f"x{i}.out0 -- x{i + 1}.in0" for i in range(n - 1))
    left = parse_dsl("\n".join([*lines, wires]))
    right = parse_dsl("dim d, e\nx0 = Z(1 -> 1, d)\nw = F(e)")
    outcome = prove(left, right)
    assert outcome.certificate is not None
    return L.export(K.check(outcome.certificate))


def _table(source: str) -> dict[int, int]:
    row = re.search(r"^(?:lit_)?def labs : List \(ℕ × ℕ\) := \[([^\]]*)\]", source, re.MULTILINE)
    assert row is not None
    return {int(a): int(b) for a, b in re.findall(r"\((\d+), (\d+)\)", row[1])}


def test_a_long_file_of_steps_lists_only_the_labels_it_needs(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    short = _identity_chain(36)
    monkeypatch.setattr(L, "SHORT_LABS", 10**9)
    full = _identity_chain(36)
    listed, every = _table(short), _table(full)
    assert L.UNLISTED in short and L.UNLISTED not in full
    assert len(every) > 512 and len(listed) < len(every) // 3
    assert any(every.values())
    assert {a: listed.get(a, 0) for a in every} == every


def _identified_chain(n: int) -> str:
    """The Lean export of ``n`` identity spiders after a fusion that takes d**p = d**q."""
    from archytaszx.semantics.prove import prove

    from .test_normal_form import _deferred_fusion_diagram
    from .test_phase15_oracle import rewritten

    d, p, q = Dim.symbol("d"), Dim.symbol("p"), Dim.symbol("q")
    left = Diagram()
    a, b = left.add_node(Z_SPIDER, [], [d**p, d**q]), left.add_node(Z_SPIDER, [d**p], [])
    left.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
    last = PortRef(a, Direction.OUTPUT, 1)
    for i in range(n):
        x = left.add_node((Z_SPIDER, X_SPIDER)[i % 2], [d**q], [d**q])
        left.add_wire(last, PortRef(x, Direction.INPUT, 0))
        last = PortRef(x, Direction.OUTPUT, 0)
    left.set_boundary_outputs([last])
    outcome = prove(left, rewritten(_deferred_fusion_diagram(), "spider_fusion"))
    assert outcome.certificate is not None
    return L.export(K.check(outcome.certificate))


def test_a_file_that_identifies_dimensions_lists_every_label(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(L, "SHORT_LABS", 1)
    source = _identified_chain(2)
    assert "Equal.of_mapDim'" in source and L.UNLISTED not in source
    own = re.search(r"^def labsF : List \(ℕ × ℕ\) := \[([^\]]*)\]", source, re.MULTILINE)
    assert own is not None
    assert len(re.findall(r"\(\d+, \d+\)", own[1])) == len(_table(source))


def test_a_label_table_without_a_nonzero_label_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    L.check_labs({0: 0, 1: 2, 2: 0}, {1: 2})
    with pytest.raises(L.NetUnsupported, match="label 1 of dimension index 2"):
        L.check_labs({0: 0, 1: 2, 2: 0}, {0: 0})
    monkeypatch.setattr(L, "short_labs", lambda labs, keep: {a: 0 for a in keep})
    with pytest.raises(L.NetUnsupported, match="not in the label table"):
        _identity_chain(36)


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(CASES))
def test_lean_proves_each_rule(name: str, tmp_path: object) -> None:
    source = L.export(_one_step(name, CASES[name]()))
    ok, output = L.check(source, f"{tmp_path}/step.lean")
    assert ok, output


@needs_lean
@pytest.mark.parametrize(
    ("dim", "generator"),
    [(Dim.concrete(3), Z_SPIDER), (Dim.concrete(3), X_SPIDER), (Dim.symbol("d"), X_SPIDER)],
)
def test_lean_proves_symbolic_fusion(dim: Dim, generator: GeneratorType, tmp_path: object) -> None:
    source = L.export(_one_step("spider_fusion", _fusion_with_phases(dim, generator)))
    ok, output = L.check(source, f"{tmp_path}/fusion.lean")
    assert ok, output


@needs_lean
def test_lean_proves_a_file_with_a_short_label_table(tmp_path: object) -> None:
    ok, output = L.check(_identity_chain(36), f"{tmp_path}/chain.lean")
    assert ok, output


@needs_lean
def test_lean_proves_a_file_that_identifies_dimensions(
    monkeypatch: pytest.MonkeyPatch, tmp_path: object
) -> None:
    monkeypatch.setattr(L, "SHORT_LABS", 1)
    ok, output = L.check(_identified_chain(2), f"{tmp_path}/identified.lean")
    assert ok, output


@needs_lean
def test_lean_rejects_a_tampered_export(tmp_path: object) -> None:
    source = L.export(_one_step("zx_cap", cap_diagram(3)))
    marker = "theorem main :\n    Equal E 1 N0 "
    assert marker in source
    tampered = source.replace(marker, "theorem main :\n    Equal E 2 N0 ")
    ok, _ = L.check(tampered, f"{tmp_path}/tampered.lean")
    assert not ok


@needs_lean
def test_lean_states_the_diagram_scalars(tmp_path: object) -> None:
    source = L.export(_one_step("state_copy", state_copy_diagram(3, 2)))
    assert "Equal E 1 N0 (((1 : ℂ) / 3) * (rt 3)) N1 :=" in source
    ok, output = L.check(source, f"{tmp_path}/copy.lean")
    assert ok, output


@needs_lean
def test_lean_proves_the_induction(tmp_path: object) -> None:
    source = L.export(_induction()).replace(
        "end ArchytasZX.Export", "#print axioms main\nend ArchytasZX.Export"
    )
    ok, output = L.check(source, f"{tmp_path}/induction.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", ["boxed_fusion", "deferred_fusion"])
def test_lean_proves_a_family(name: str, tmp_path: object) -> None:
    source = L.export(_family(name))
    ok, output = L.check(source, f"{tmp_path}/{name}.lean")
    assert ok, output


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", ["two_index_fusion", "port_z", "port_x", "two_boxes"])
def test_lean_proves_several_multiplicities(name: str, tmp_path: object) -> None:
    theorem = {
        "two_index_fusion": lambda: _family("two_index_fusion"),
        "port_z": lambda: _port_family(Z_SPIDER, -1),
        "port_x": lambda: _port_family(X_SPIDER, -1),
        "two_boxes": _two_boxes,
    }[name]()
    ok, output = L.check(L.export(theorem), f"{tmp_path}/{name}.lean")
    assert ok, output


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", BOXED)
def test_lean_proves_a_rule_inside_a_box(name: str, tmp_path: object) -> None:
    ok, output = L.check(L.export(_boxed_rule(name)), f"{tmp_path}/box.lean")
    assert ok, output


def _nested_rule(name: str) -> K.Theorem:
    from .test_nested_box_rewrite import _FIXTURES

    rule_name, build = _FIXTURES[name]
    diagram = build(3)
    rule = RULES[rule_name]
    match = next(m for m in rule.pattern.find_matches(diagram) if m.all_side_conditions_passed)
    return K.rule(diagram, apply(diagram, rule, match).step)


NESTED = [
    "fusion",
    "fusion_three_level",
    "fusion_port_scope",
    "identity",
    "triangle",
    "fourier",
    "fourier_state",
]


@pytest.mark.parametrize("name", NESTED)
def test_a_rule_inside_nested_boxes_exports_without_axioms(name: str) -> None:
    source = L.export(_nested_rule(name))
    assert "\naxiom " not in source and "theorem bun" in source


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", NESTED)
def test_lean_proves_a_rule_inside_nested_boxes(name: str, tmp_path: object) -> None:
    ok, output = L.check(L.export(_nested_rule(name)), f"{tmp_path}/nested.lean")
    assert ok, output


def _shape(name: str) -> K.Theorem:
    from archytaszx.diagram.bangbox import Mult

    d = Dim.concrete(3)

    def o(n: object, i: int = 0) -> PortRef:
        return PortRef(n, Direction.OUTPUT, i)  # type: ignore[arg-type]

    def i_(n: object, i: int = 0) -> PortRef:
        return PortRef(n, Direction.INPUT, i)  # type: ignore[arg-type]

    g = Diagram()
    if name == "crossing":
        a = g.add_node(Z_SPIDER, [], [d])
        b = g.add_node(Z_SPIDER, [d], [d])
        c = g.add_node(Z_SPIDER, [d], [d])
        g.add_wire(o(a), i_(b))
        g.add_wire(o(b), i_(c))
        g.set_boundary_outputs([o(c)])
        outer = g.add_bang_box(Mult("k"), node_scope=frozenset({a, b, c}))
        g.add_bang_box(Mult("j"), node_scope=frozenset({a}), parent=outer)
        rule = "spider_fusion"
    else:
        a = g.add_node(Z_SPIDER, [], [d] if name == "two_legs" else [d, d])
        b = g.add_node(Z_SPIDER, [d], [d, d] if name == "two_legs" else [d])
        g.add_wire(o(a, 0), i_(b))
        legs = [o(b, 0), o(b, 1)] if name == "two_legs" else [o(a, 1), o(b)]
        g.set_boundary_outputs(legs)
        g.add_bang_box(Mult("n"), port_scope=frozenset(legs))
        rule = "spider_fusion"
    r = RULES[rule]
    match = next(m for m in r.pattern.find_matches(g) if m.all_side_conditions_passed)
    return K.rule(g, apply(g, r, match).step)


def _nested_induction() -> K.Theorem:
    from archytaszx.algebra.scalar import Scalar
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.prove import prove

    d = Dim.symbol("d")
    left = Diagram()
    s = left.add_node(X_SPIDER, [], [d])
    z = left.add_node(Z_SPIDER, [d], [d, d])
    left.add_wire(PortRef(s, Direction.OUTPUT, 0), PortRef(z, Direction.INPUT, 0))
    outs = [PortRef(z, Direction.OUTPUT, 0), PortRef(z, Direction.OUTPUT, 1)]
    left.set_boundary_outputs(outs)
    left.add_bang_box(Mult("n"), port_scope=frozenset({outs[0]}))
    left.add_bang_box(Mult("m"), port_scope=frozenset({outs[1]}))
    right = Diagram()
    c1 = right.add_node(X_SPIDER, [], [d])
    c2 = right.add_node(X_SPIDER, [], [d])
    right.set_boundary_outputs([PortRef(c1, Direction.OUTPUT, 0), PortRef(c2, Direction.OUTPUT, 0)])
    n, m = (sp.Symbol(x, integer=True, nonnegative=True, multiplicity=True) for x in "nm")
    right.multiply_scalar(Scalar(sp.Pow(d.to_sympy(), (1 - n - m) / 2)))
    right.add_bang_box(Mult("n"), node_scope=frozenset({c1}))
    right.add_bang_box(Mult("m"), node_scope=frozenset({c2}))
    outcome = prove(left, right)
    assert outcome.induction is not None
    return K.check(outcome.induction)


@pytest.mark.parametrize("name", ["crossing", "two_legs", "two_nodes"])
def test_box_shapes_export_without_axioms(name: str) -> None:
    assert "\naxiom " not in L.export(_shape(name))


def test_a_nested_induction_exports_without_axioms() -> None:
    source = L.export(_nested_induction())
    assert "\naxiom " not in source and "theorem ind1 " in source


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", ["crossing", "two_legs", "two_nodes"])
def test_lean_proves_box_shapes(name: str, tmp_path: object) -> None:
    ok, output = L.check(L.export(_shape(name)), f"{tmp_path}/shape.lean")
    assert ok, output


@needs_lean
@pytest.mark.slow
def test_lean_proves_a_nested_induction(tmp_path: object) -> None:
    ok, output = L.check(L.export(_nested_induction()), f"{tmp_path}/nested_induction.lean")
    assert ok, output


COUNTS = {
    "2^(-n)*d^(1/2)": "((1 : ℂ) / 2) ^ n",
    "n*2^n": "(n : ℂ)",
    "2^(m-n)": "((1 : ℂ) / 2) ^ n",
    "exp(2*pi*I*n/3)*2^n": "(2 : ℂ) ^ n",
    "n": "(n : ℂ)",
}


def _counted(scalar: str, turns: str = "") -> K.Theorem:
    head = f"dim d\ncount n, m\na = Z(1 -> 1, d){turns}\n"
    left, right = (
        parse_diagram(f"{head}{more}scalar {scalar}")
        for more in ("b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\n", "")
    )
    proof = decide_equal(left, right).proof
    assert isinstance(proof, K.Theorem)
    return proof


@pytest.mark.parametrize("scalar", COUNTS)
def test_a_count_is_natural_in_the_theorem(scalar: str) -> None:
    source = L.export(_counted(scalar))
    assert "(n : ℕ)" in source and COUNTS[scalar] in source and "-1 * n" not in source


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize(
    ("scalar", "turns"), [*((s, "") for s in COUNTS), ("2^n", " phase{1: n/3}")]
)
def test_lean_checks_a_count_in_a_scalar(scalar: str, turns: str, tmp_path: object) -> None:
    ok, output = L.check(L.export(_counted(scalar, turns)), f"{tmp_path}/count.lean")
    assert ok, output


_OWN_COUNT = {
    "size": ("a = Z(1 -> 1, 2^n)\n", "b = Z(1 -> 1, 2^n)\n", "a = Z(1 -> 1, 2^n)\n", "n"),
    "size_d": ("a = Z(1 -> 1, d^n)\n", "b = Z(1 -> 1, d^n)\n", "a = Z(1 -> 1, d^n)\n", "2*n"),
    "phase": (
        "a = Z(1 -> 1, d) phase{k: k*n/d}\n",
        "b = Z(1 -> 1, d)\n",
        "a = Z(1 -> 1, d) phase{k: k*n/d}\n",
        "n",
    ),
    "weight": (
        "a = Z(1 -> 1, d) weight{k: 2^n}\n",
        "b = Z(1 -> 1, d)\n",
        "a = Z(1 -> 1, d) weight{k: 2^n}\n",
        "n",
    ),
}


def _own_count(name: str, scalar: str = "") -> str:
    from archytaszx.repl.commands import Session, Text, run
    from archytaszx.repl.parser import parse_dsl

    a, b, fused, count = _OWN_COUNT[name]
    head = "dim d\ncount n\n"
    session = Session()
    session.names["a"] = parse_dsl(f"{head}{a}{b}wire a.out0 -- b.in0\nrepeat {count}: a, b\n")
    session.names["b"] = parse_dsl(f"{head}{fused}repeat {count}: a\n{scalar}")
    run(session, "load @a")
    run(session, "decide against @b")
    out = run(session, "certificate lean notexts")
    assert out.ok
    return [x.text for x in out.blocks if isinstance(x, Text)][-1]


def _tables_bind_n(source: str) -> bool:
    """Whether each table that names n, or its table_n, binds it."""
    tables = re.findall(r"def [ΔΦΨ] ([^\n]*?): ℕ → ([^\n]*\n(?:  \|[^\n]*\n)+)", source)
    named = [(sig, name) for sig, body in tables for name in re.findall(r"\b(?:table_)?n\b", body)]
    return bool(named) and all(f"({name} : ℕ)" in sig for sig, name in named)


@pytest.mark.parametrize("name", sorted(_OWN_COUNT))
def test_a_table_binds_the_count_of_its_own_repeat(name: str) -> None:
    source = _own_count(name)
    assert "\naxiom " not in source and _tables_bind_n(source)
    assert "0 < n" not in source.split("theorem main ", 1)[1]


_NESTED = """dim d
count n, m
{nodes}c = Z(1 -> 1, d)
{wires}repeat n as R: {all}, c
repeat {inner} as C in R: {all}
"""


def _nested(inner: str, size: str) -> str:
    from archytaszx.repl.commands import Session, Text, run
    from archytaszx.repl.parser import parse_dsl

    a, b = f"a = Z(1 -> 1, {size})\n", f"b = Z(1 -> 1, {size})\n"
    wire = "wire a.out0 -- b.in0\n"
    session = Session()
    session.names["a"] = parse_dsl(_NESTED.format(nodes=a + b, wires=wire, all="a, b", inner=inner))
    session.names["b"] = parse_dsl(_NESTED.format(nodes=a, wires="", all="a", inner=inner))
    run(session, "load @a")
    run(session, "decide against @b")
    out = run(session, "certificate lean notexts")
    assert out.ok
    return [x.text for x in out.blocks if isinstance(x, Text)][-1]


@pytest.mark.parametrize("size", ["d", "2^n"])
def test_a_box_inside_a_box_of_the_same_count_has_its_own_index(size: str) -> None:
    source = _nested("n", size)
    assert "\naxiom " not in source and "(ksOf [n, n])" in source
    steps = re.findall(r"theorem step\d+ .*?:= by", source, re.DOTALL)
    assert steps and not any("c1" in x for x in steps)


def test_a_lifted_step_keeps_the_count_of_the_size_apart() -> None:
    """The lemma over the inner box names the outer count apart from the size's n."""
    source = _nested("m", "2^n")
    assert "\naxiom " not in source and "(n : ℕ) (n : ℕ)" not in source


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize(("inner", "size"), [("n", "d"), ("n", "2^n"), ("m", "2^n")])
def test_lean_proves_nested_boxes_that_share_a_count(
    inner: str, size: str, tmp_path: object
) -> None:
    ok, output = L.check(_nested(inner, size), f"{tmp_path}/nested.lean")
    assert ok, output


def test_a_refutation_binds_the_count_of_its_own_repeat() -> None:
    source = _own_count("size", "scalar 3\n")
    assert "¬ ∀ (n : ℕ)" in source and _tables_bind_n(source)


@needs_lean
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(_OWN_COUNT))
def test_lean_proves_a_size_with_the_count_of_its_repeat(name: str, tmp_path: object) -> None:
    ok, output = L.check(_own_count(name), f"{tmp_path}/own.lean")
    assert ok, output


def _branched(at: int, turn: int) -> L.LNet:
    """A ring of eight Z nodes with X caps at 0 and ``at``, listed from the node ``turn``."""
    ring = [
        L.LNode("Z", (k, *((8 + k,) if k in (0, at) else ())), ((k + 1) % 8,), 0, 0)
        for k in range(8)
    ]
    caps = [L.LNode("X", (), (8 + k,), 0, 0) for k in (0, at)]
    nodes = (*ring[turn:], *caps, *ring[:turn])
    return L.LNet(nodes, tuple(sorted({x for n in nodes for x in n.labels()})), ())


@pytest.mark.parametrize("steps", [0, 2000])
def test_nets_are_matched_by_colour_past_a_number_of_steps(
    steps: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(L, "MATCH_STEPS", steps)

    def match(a: L.LNet, b: L.LNet) -> dict[int, int] | None:
        return L._match(a, b, lambda _: 0, lambda _: 0, False)

    for at in range(1, 8):
        found = match(_branched(at, 0), _branched(at, 3))
        assert found is not None and sorted(found) == sorted(found.values())
        for other in range(1, 8):
            assert (match(_branched(at, 0), _branched(other, 2)) is None) == (
                other not in (at, 8 - at)
            )
