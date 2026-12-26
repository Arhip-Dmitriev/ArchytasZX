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

"""The chain-induction Lean export: chainNet families from a chain_window induction; tree
families in heap order."""

from __future__ import annotations

import os
from collections.abc import Mapping, Sequence
from types import SimpleNamespace
from typing import cast

import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.diagram.graph import Diagram, NodeId
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_cells
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.kernel import Theorem
from archytaszx.semantics.lean_chain import (
    NetT,
    _boundary_spider,
    _copy_map,
    _drop_spider,
    export_chain,
    export_ends,
    export_tree,
    export_tree_theorem,
)

CIRCUIT = "\n".join(
    [
        "dim d = 2",
        "count n",
        "g0 = X(0 -> 1, d)",
        "g1 = F(d)",
        "g2 = X(0 -> 1, d)",
        "g3 = F(d)",
        "g4 = Z(1 -> 2, d)",
        "g5 = Z(2 -> 1, d)",
        "g6 = F(d)",
        "wire g0.out0 -- g1.in0, g2.out0 -- g3.in0, g1.out0 -- g4.in0, g3.out0 -- g5.in0, "
        + "g4.out1 -- g6.in0, g6.out0 -- g5.in1",
        "repeat n as C0: g2, g3, g4, g5, g6",
        "chain C0: g5.out0 -> g4.in0",
        "outputs g4.out0, g5.out0",
        "scalar 1/sqrt(d)",
    ]
)
"""The cluster_state circuit: |+> on q, then per copy |+> on r and CZ(q, r), q carried to r."""

_SPEC_LINES = (
    "dim d = 2",
    "count n",
    "h = Z(0 -> 1, d)",
    "repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)",
    "wire h.out0 -- v.in0, v.out1 -- f.in0, f.out0 -- w.in0",
    "chain V: w.out0 -> v.in0",
    "outputs v.out0, w.out0",
    "scalar d^(-1/2)",
)
SPEC = "\n".join(_SPEC_LINES)
"""The path graph state as a chain of Z spiders joined by F edges."""


INDEXED = (
    CIRCUIT.replace("g6 = F(d)", "g6 = F(d)\ng7 = Z(1 -> 1, d) phase {1: i/4}")
    .replace("g6.out0 -- g5.in1", "g6.out0 -- g7.in0, g7.out0 -- g5.in1")
    .replace(
        "repeat n as C0: g2, g3, g4, g5, g6", "box C0 x n nodes g2, g3, g4, g5, g6, g7 index i"
    ),
    SPEC.replace(
        "repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)",
        "v = Z(1 -> 2, d)\nf = F(d)\nw = Z(1 -> 1, d) phase {1: i/4}\n"
        "box V x n nodes v, f, w index i",
    ),
)
"""The cluster chains with a phase i/4 on copy i of both sides."""

SCALED = (CIRCUIT + "\ncopy scalar C0: 2", SPEC + "\ncopy scalar V: 2")
"""The cluster chains with the copy scalar 2 on both sides."""


SYNDROME = (
    (
        "dim d = 3\n"
        "count n\n"
        "g0 = X(0 -> 1, d); g1 = Z(1 -> 2, d); g2 = X(2 -> 1, d)\n"
        "g3 = X(0 -> 1, d); g4 = Z(1 -> 2, d); g5 = X(2 -> 1, d)\n"
        "g6 = Z(1 -> 2, d); g7 = X(2 -> 1, d); g8 = F(d); g9 = F(d)\n"
        "wire g0.out0 -- g2.in0, g1.out1 -- g2.in1, g1.out0 -- g4.in0, g3.out0 -- g5.in0\n"
        "wire g4.out1 -- g5.in1, g2.out0 -- g6.in0, g5.out0 -- g7.in0, g6.out1 -- g8.in0\n"
        "wire g8.out0 -- g9.in0, g9.out0 -- g7.in1\n"
        "repeat n as C0: g0, g2, g3, g4, g5, g6, g7, g8, g9\n"
        "chain C0: g6.out0 -> g4.in0\n"
        "inputs g1.in0\n"
        "outputs g4.out0, g7.out0, g6.out0\n"
        "scalar d^(n/2)"
    ),
    (
        "dim d = 3\n"
        "count n\n"
        "z = Z(1 -> 2, d)\n"
        "repeat n as V: e = Z(1 -> 1, d), a = X(0 -> 1, d)\n"
        "wire z.out0 -- e.in0\n"
        "outputs e.out0, a.out0, z.out1\n"
        "scalar d^(-n/2)"
    ),
)
"""The repetition code syndrome chain, whose copies also meet the input spider, and its copy
spider."""


GAUGE = (
    (
        "h = X(0 -> 1, literal 2)\n"
        "f = F(literal 2)\n"
        "z = Z(1 -> 2, literal 2)\n"
        "t = Z(1 -> 1, literal 2) phase{1: 1/8}\n"
        "wire h.out0 -- f.in0, f.out0 -- z.in0, z.out0 -- t.in0\n"
        "repeat n as V: z\n"
        "chain V: z.out0 -> z.in0\n"
        "outputs z.out1, t.out0"
    ),
    (
        "h = X(0 -> 1, literal 2)\n"
        "f = F(literal 2)\n"
        "t = Z(1 -> 1, literal 2) phase{1: 1/8}\n"
        "u = Z(1 -> 1, literal 2) phase{1: 7/8}\n"
        "z = Z(1 -> 2, literal 2)\n"
        "v = Z(1 -> 1, literal 2) phase{1: 1/8}\n"
        "wire h.out0 -- f.in0, f.out0 -- t.in0, t.out0 -- u.in0\n"
        "wire u.out0 -- z.in0, z.out0 -- v.in0\n"
        "repeat n as V: u, z, v\n"
        "chain V: v.out0 -> u.in0\n"
        "outputs z.out1, v.out0"
    ),
)
"""A copy chain with a phase after its last copy, and one whose every copy undoes the phase
before it and applies it after it."""


def _theorem(pair: tuple[str, str] = (CIRCUIT, SPEC)) -> Theorem:
    decision = decide_equal(parse_dsl(pair[0]), parse_dsl(pair[1]))
    assert decision.induction_proof is not None
    return decision.induction_proof


def test_the_cluster_chain_exports_as_two_families() -> None:
    source = export_chain(_theorem(), {"d": 2}, "cluster")
    assert "theorem main : ∀ k, Equal E" in source
    assert "def cut : List ℕ := [0]" in source
    assert "chain_equal E W cut" in source


def test_the_instance_at_a_checked_k_is_linked() -> None:
    source = export_chain(_theorem(SCALED), {"d": 2}, "scaled", checks=(1, 2))
    assert "namespace At1" in source and "namespace At2" in source
    finals = source.split("theorem inst : DEqual { E with labs := DBridge.labs0")[1:]
    assert len(finals) == 2
    assert "((2 : ℂ) * (rt 2))) DL (((2 : ℂ) * (rt 2))) DR :=" in finals[1]


def test_the_qudit_cluster_chain_takes_the_qudit_networks() -> None:
    source = export_chain(_theorem(), {"d": 3}, "cluster3")
    assert "import ArchytasZX.PathSumQuditNet" in source
    assert "def Δ (k : ℕ) : ℕ := 3" in source


def test_an_indexed_chain_keeps_one_period_of_copies() -> None:
    source = export_chain(_theorem(INDEXED), {"d": 2}, "indexed")
    assert "namespace Copy3" in source and "namespace Copy4" not in source
    assert "generalize i % 4 = j at h ⊢" in source


def test_a_copy_scalar_scales_each_copy() -> None:
    source = export_chain(_theorem(SCALED), {"d": 2}, "scaled")
    assert "noncomputable def aOt : List ℂ := [((2 : ℂ))]" in source


def test_chains_equal_up_to_a_change_of_basis_on_the_link_export() -> None:
    left, right = (parse_dsl(t) for t in GAUGE)
    source = export_ends(left, right, checks=(1, 3))
    assert "ends_equal E W cut" in source and "namespace At3" in source
    assert "\naxiom " not in source
    with pytest.raises(PathSumUnsupported, match="below the chain's first copy"):
        export_ends(left, right, checks=(0,))


def test_a_theorem_without_a_chain_window_is_refused() -> None:
    wire = parse_dsl("a = Z(1 -> 1, literal 2)")
    with pytest.raises(PathSumUnsupported):
        export_chain(K.refl(wire))


def test_a_copy_map_needs_the_image_of_the_box() -> None:
    copy = "a{0} = Z(1 -> 2, literal 2); b{0} = X(1 -> 1, literal 2); wire a{0}.out0 -- b{0}.in0"
    outside = "s = Z(1 -> 2, literal 2); t = Z(1 -> 2, literal 2); wire s.out0 -- t.in0"
    diagram = parse_dsl("; ".join((copy.format(0), copy.format(1), outside)))

    def ids(*nodes: int) -> frozenset[NodeId]:
        return frozenset(map(NodeId, nodes))

    assert _copy_map(diagram, ids(0, 1), ids(2, 3)) == {0: 2, 1: 3}
    for nodes in (ids(2, 3, 4), ids(4, 5), ids(2, 5)):
        with pytest.raises(PathSumUnsupported):
            _copy_map(diagram, ids(0, 1), nodes)


def test_a_chain_whose_expose_splits_an_outside_spider_is_refused() -> None:
    proof = _theorem(SYNDROME)
    exposed, region = proof.inference.data["exposed"], proof.inference.data["region"]
    assert isinstance(exposed, Diagram) and isinstance(region, frozenset)
    (box,) = exposed.bang_boxes.values()
    assert len(frozenset(exposed.nodes) - region) == len(box.node_scope) + 1
    with pytest.raises(PathSumUnsupported, match="outside the chain box"):
        export_chain(proof, {"d": 3}, checks=(50,))


def _tree(d: int) -> str:
    base = parse_dsl(f"r = Z(0 -> 1, literal {d})")
    cop_o = parse_dsl(f"g = Z(1 -> 2, literal {d})")
    cop_x = parse_dsl(
        f"a = Z(1 -> 1, literal {d}); g = Z(1 -> 2, literal {d}); wire a.out0 -- g.in0"
    )
    return export_tree((base, base), [(cop_o, cop_x)], 0, 2, [0, 1], f"tree{d}")


def test_a_binary_tree_plugs_its_copies_in_heap_order() -> None:
    source = _tree(3)
    assert "def p : ℕ → ℕ := heapPlug W leaf0 kids" in source
    assert "tree_equal E W r p" in source


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_cluster_chain(tmp_path: object) -> None:
    ok, output = L.check(export_chain(_theorem(), {"d": 2}, "cluster"), f"{tmp_path}/chain.lean")
    assert ok, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_tree_families(tmp_path: object) -> None:
    for d in (2, 3):
        ok, output = L.check(_tree(d), f"{tmp_path}/tree{d}.lean")
        assert ok, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("pair", "d"), [((CIRCUIT, SPEC), 3), ((CIRCUIT, SPEC), 4), (INDEXED, 2), (SCALED, 2)]
)
def test_lean_proves_the_lifted_chains(pair: tuple[str, str], d: int, tmp_path: object) -> None:
    ok, output = L.check(export_chain(_theorem(pair), {"d": d}, "lifted"), f"{tmp_path}/c.lean")
    assert ok, output


def _reversed_pair(scalar: str | None = None) -> tuple[str, str]:
    from tests.test_chain_order import _reversed_indexed

    circuit, spec = _reversed_indexed()
    if scalar is None:
        return circuit, spec
    return circuit + f"\ncopy scalar C0: {scalar}", spec + f"\ncopy scalar V: {scalar}"


def test_an_offset_induction_exports_over_every_offset() -> None:
    from archytaszx.semantics.kernel import Theorem

    theorem = _theorem(_reversed_pair())
    assert isinstance(theorem, Theorem) and theorem.inference.kind == "induction_offset"
    source = export_chain(theorem, {"d": 2}, "reversed", checks=(1, 2))
    assert "theorem main : ∀ s k, Equal E" in source
    assert "(chainNet W cut Base.NL (fun j => cO (s + k - 1 - j)) k)" in source
    assert "  have m := main 0 2" in source
    growing = export_chain(_theorem(_reversed_pair("2^i")), {"d": 2}, "growing", checks=(1, 2))
    assert "noncomputable def aO (i : ℕ) : ℂ := ((16 : ℂ)) ^ (i / 4) * perIdx aOt 1 i" in growing
    assert "  · exact copyS _ copyEq3" in growing


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("scalar", [None, "2", "2^i"])
def test_lean_proves_the_offset_chains(scalar: str | None, tmp_path: object) -> None:
    source = export_chain(_theorem(_reversed_pair(scalar)), {"d": 2}, "offset", checks=(1, 2))
    ok, output = L.check(source, f"{tmp_path}/offset.lean")
    assert ok, output


MIXED = (
    CIRCUIT.replace("g6 = F(d)", "g6 = F(d)\ng8 = Z(1 -> 1, literal 4)")
    .replace("repeat n as C0: g2, g3, g4, g5, g6", "repeat n as C0: g2, g3, g4, g5, g6, g8")
    .replace("outputs g4.out0, g5.out0", "outputs g4.out0, g8.out0, g5.out0\ninputs g8.in0"),
    SPEC.replace("w = Z(1 -> 1, d)", "w = Z(1 -> 1, d), u = Z(1 -> 1, literal 4)").replace(
        "outputs v.out0, w.out0", "outputs v.out0, u.out0, w.out0\ninputs u.in0"
    ),
)
"""The cluster chains with a dimension-4 wire through each copy."""


def test_a_mixed_dimension_chain_exports_over_level_labels() -> None:
    source = export_chain(_theorem(MIXED), {"d": 2}, "mixed")
    assert "import ArchytasZX.ChainMixed" in source
    assert "theorem main : ∀ k, Equal (lvEnv E W C B k)" in source
    assert "chain_equal_lv E W cut bO cO bX cX C B hC hB hcut" in source
    assert "noncomputable def EK : Env := { E with labs := instLabs ++ lvls W C 2 ++ B }" in source


MIXED_GROWING = (
    MIXED[0].replace(
        "repeat n as C0: g2, g3, g4, g5, g6, g8",
        "box C0 x n nodes g2, g3, g4, g5, g6, g8 index i",
    )
    + "\ncopy scalar C0: 2^i",
    MIXED[1].replace(
        "repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d), u = Z(1 -> 1, literal 4)",
        "v = Z(1 -> 2, d)\nf = F(d)\nw = Z(1 -> 1, d)\nu = Z(1 -> 1, literal 4)\n"
        "box V x n nodes v, f, w, u index i",
    )
    + "\ncopy scalar V: 2^i",
)
"""The mixed-dimension cluster chains with copy scalar 2^i on both sides."""


def test_a_growing_copy_scalar_exports_over_mixed_dimensions() -> None:
    source = export_chain(_theorem(MIXED_GROWING), {"d": 2}, "mixedgrow", checks=(1, 2))
    assert "noncomputable def aO (i : ℕ) : ℂ := ((2 : ℂ)) ^ (i / 1) * perIdx aOt 1 i" in source
    assert "  · exact copyS _ copyEq0" in source
    assert "theorem main : ∀ k, Equal (lvEnv E W C B k)" in source


MIXED_GROWING_REVERSED = (
    MIXED_GROWING[0].replace("chain C0: g5.out0 -> g4.in0", "chain C0: g4.in0 -> g5.out0"),
    MIXED_GROWING[1].replace("chain V: w.out0 -> v.in0", "chain V: v.in0 -> w.out0"),
)
"""The mixed-dimension cluster chains with copy scalar 2^i, reversed (an offset induction)."""


def test_a_reversed_growing_chain_exports_over_mixed_dimensions() -> None:
    source = export_chain(_theorem(MIXED_GROWING_REVERSED), {"d": 2}, "rmg", checks=(1, 2))
    assert "noncomputable def aO (i : ℕ) : ℂ := ((2 : ℂ)) ^ (i / 1) * perIdx aOt 1 i" in source
    assert "theorem main : ∀ s k, Equal (lvEnv E W C B k)" in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("pair", [MIXED, MIXED_GROWING, MIXED_GROWING_REVERSED])
def test_lean_proves_the_mixed_dimension_chain(pair: tuple[str, str], tmp_path: object) -> None:
    source = export_chain(_theorem(pair), {"d": 2}, "mixed")
    ok, output = L.check(source, f"{tmp_path}/mixed.lean")
    assert ok, output


def _tree_window() -> object:
    from archytaszx.semantics.decide import decide_equal
    from tests.test_tree_window import SPEC as TSPEC
    from tests.test_tree_window import TREE

    proof = decide_equal(parse_dsl(TREE), parse_dsl(TSPEC), use_symbolic=False).proof
    assert isinstance(proof, K.Theorem)
    stack = [proof]
    while stack:
        t = stack.pop()
        if t.inference.kind == "induction":
            return t
        stack += t.inference.premises
    raise AssertionError("no induction")


def test_the_tree_window_theorem_exports_as_tree_families() -> None:
    source = export_tree_theorem(_tree_window(), {"d": 2}, "ghz")
    assert "tree_equal E W r p" in source
    assert "def kids : List ℕ := [1572864, 1572865]" in source


def test_the_tree_families_are_linked_to_the_instances_by_fusion() -> None:
    source = export_tree_theorem(_tree_window(), {"d": 2}, "ghz", checks=(1, 2))
    assert "namespace At1" in source and "namespace At2" in source
    assert "theorem linkR : ((treeNet W r p Base.NR cX 3).mapL (ren πR)).nodes.Perm" in source
    assert "  (instK.congr_scalar scalL scalR).trans Fuse.fuseEq" in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_tree_window_theorem(tmp_path: object) -> None:
    for d in (2, 3):
        source = export_tree_theorem(_tree_window(), {"d": d}, f"ghz{d}")
        ok, output = L.check(source, f"{tmp_path}/ghz{d}.lean")
        assert ok, output


def test_the_w_state_tree_splits_into_a_scaled_copy_and_a_weighted_w_fan() -> None:
    """w_state's tree side keeps its copy scalar 2 on the copy; its W side's copy is W(1 -> 2)
    after a Z with weight sqrt(2)/2 on 1, scalar 1."""
    import sympy as sp  # type: ignore[import-untyped]

    from archytaszx.semantics.lean_chain import _fan_side, _tree_side
    from tests.test_tree_w_fusion import CIRCUIT as W_CIRCUIT
    from tests.test_tree_w_fusion import SPEC as W_SPEC

    _base, copy, leaf = _tree_side(parse_dsl(W_CIRCUIT), "n", {})
    assert copy.scalar.to_sympy() == 2 and len(copy.nodes) == 17 and leaf == 0
    _fbase, fan, fleaf = _fan_side(parse_dsl(W_SPEC), "n", {}, 2, copy)
    kinds = sorted(n.generator_type.name for n in fan.nodes.values())
    assert kinds == ["W", "Z"] and fleaf == 0 and fan.scalar.to_sympy() == 1
    (z,) = (n for n in fan.nodes.values() if n.generator_type.name == "Z")
    assert z.phase is not None
    assert sp.simplify(z.phase.weight(1).to_sympy() - sp.sqrt(2) / 2) == 0


OPEN_CIRCUIT = "\n".join(
    [
        "count n",
        "g0 = Z(1 -> 2, literal 2)",
        "g1 = X(2 -> 1, literal 2)",
        "g2 = Z(1 -> 1, literal 2) phase{1: 1/8}",
        "g3 = Z(1 -> 2, literal 2)",
        "g4 = X(2 -> 1, literal 2)",
        "wire g0.out1 -- g1.in1, g1.out0 -- g2.in0, g0.out0 -- g3.in0, g2.out0 -- g4.in0, "
        + "g3.out1 -- g4.in1",
        "repeat n as C0: g0, g1, g2, g3, g4",
        "chain C0: g4.out0 -> g0.in0",
        "inputs g0.in0, g1.in0",
        "outputs g3.out0, g4.out0",
        "scalar 2^n",
    ]
)
"""exp(-i a Z Z) on neighbours as CX, phase, CX, the chain starting on the open boundary."""

OPEN_SPEC = "\n".join(
    [
        "count n",
        "h = Z(1 -> 1, literal 2)",
        "s = Z(1 -> 1, literal 2)",
        "l0 = Z(1 -> 2, literal 2)",
        "l1 = Z(1 -> 2, literal 2)",
        "g = X(2 -> 1, literal 2)",
        "p = Z(1 -> 0, literal 2) phase{1: 1/8}",
        "wire h.out0 -- l0.in0, s.out0 -- l1.in0, l0.out1 -- g.in0, l1.out1 -- g.in1, "
        + "g.out0 -- p.in0",
        "repeat n as V: s, l0, l1, g, p",
        "chain V: l1.out0 -> l0.in0",
        "inputs h.in0, s.in0",
        "outputs l0.out0, l1.out0",
        "scalar 2^(n/2)",
    ]
)
"""The phase gadgets of OPEN_CIRCUIT behind an identity spider."""


def _open_ends(k: int) -> str:
    return export_ends(parse_dsl(OPEN_CIRCUIT), parse_dsl(OPEN_SPEC), {}, checks=(k,))


def test_a_chain_on_the_open_boundary_exports_through_dropped_spiders() -> None:
    source = _open_ends(3)
    assert "ends_equal E W cut" in source and "Equal.dropSpider" in source
    assert "theorem inst : DEqual" in source and "DBridge.chain_diagrams" in source


def test_a_long_chain_instance_is_stated_over_its_diagrams() -> None:
    source = _open_ends(40)
    final = source[source.rindex("theorem inst :") :]
    assert "DEqual { E with labs := DBridge.labs0" in final
    assert "DBridge.chain_diagrams" in final
    assert "def DL : Diagram" in source and "def DR : Diagram" in source
    assert source.count(": DBridge.TreeBr ") == 2
    assert "import ArchytasZX.ChainDiag" in source


def test_an_instance_past_the_diagram_size_is_linked_by_a_tree_relabelling(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from archytaszx.semantics import lean_chain as C

    monkeypatch.setattr(C, "DIAGRAM_NODES", 10)
    source = _open_ends(40)
    assert "DEqual" not in source and "ChainDiag" not in source
    assert "def πT : MapT := .node" in source
    assert "MapT.app_injective πT πU" in source
    assert "prod_perIdx" in source


def test_an_instance_below_one_period_takes_no_power_of_its_scalar(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from archytaszx.semantics import lean_chain as C

    monkeypatch.setattr(C, "POWER_COPIES", 1)
    for k in (3, 4, 5):
        source = export_chain(_theorem(INDEXED), {"d": 2}, "indexed", checks=(k,))
        assert ("prod_perIdx" in source) == (k >= 4)


def test_a_boundary_spider_is_dropped() -> None:
    net: NetT = ([(".X", (5,), (4,), 0, 1), (".Z", (4,), (0,), 0, 0)], [4], [0, 5])
    assert _boundary_spider(net, 2) == (1, 0)
    assert _drop_spider(net, 1, 0) == ([(".X", (5,), (0,), 0, 1)], [], [0, 5])


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("k", [3, 40])
def test_lean_proves_the_open_chain(k: int, tmp_path: object) -> None:
    ok, output = L.check(_open_ends(k), f"{tmp_path}/open{k}.lean")
    assert ok, output


def _swapped_wires(monkeypatch: pytest.MonkeyPatch) -> str:
    """The export at 40 copies with the second ends of two wires of the left diagram swapped, its
    packed wires those of the wrong diagram."""
    from archytaszx.semantics import lean_chain as C

    lines = C._diagram_lines

    def wrong(
        tag: str, chain: NetT, fwd: Mapping[int, int], match: Sequence[int], d: Diagram, bound: int
    ) -> list[str]:
        ws = [
            SimpleNamespace(a=w.a, b=w.b, sort_key=w.sort_key)
            for w in sorted(d.wires, key=lambda w: w.sort_key())
        ]
        ws[0].b, ws[1].b = ws[1].b, ws[0].b
        other = SimpleNamespace(
            nodes=d.nodes,
            wires=ws if tag == "L" else d.wires,
            boundary_outputs=d.boundary_outputs,
            boundary_inputs=d.boundary_inputs,
        )
        return lines(tag, chain, fwd, match, cast(Diagram, other), bound)

    monkeypatch.setattr(C, "_diagram_lines", wrong)
    return _open_ends(40)


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_refuses_wrong_diagrams_of_a_chain(
    monkeypatch: pytest.MonkeyPatch, tmp_path: object
) -> None:
    source = _open_ends(40)
    head, tail = source.split("def DL : Diagram", 1)
    node = tail.replace(", .Z, ", ", .X, ", 1)
    assert node != tail
    wires = _swapped_wires(monkeypatch)
    assert wires != source
    for i, wrong in enumerate((head + "def DL : Diagram" + node, wires)):
        ok, output = L.check(wrong, f"{tmp_path}/wrong{i}.lean")
        assert not ok and "decide" in output, output


def _point_theorem() -> Theorem:
    pair = parse_dsl(OPEN_CIRCUIT), parse_dsl(OPEN_SPEC)
    return K.check(decide_equal(*pair, restrict="n = 30").proof)


def test_a_point_of_equal_copies_is_the_corollary_of_every_count() -> None:
    source = K.lean(_point_theorem())
    assert "FamDiagram.cells_diagrams" in source and "(FA.famExpand (30 : ℕ))" in source
    assert "theorem main (n : ℕ) :" in source and "theorem main_at :" in source
    assert K._OPAQUE_AXIOM.search(source) is None and "\naxiom " not in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_a_point_of_equal_copies(tmp_path: object) -> None:
    source = K.lean(_point_theorem()) + "\n#print axioms ArchytasZX.Export.main_at\n"
    ok, output = L.check(source, f"{tmp_path}/point.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output


def test_a_point_past_the_size_limits_takes_the_opaque_export(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The exports of one point, the one at every count refused."""

    def refused(*args: object) -> str:
        raise PathSumUnsupported("no copy by copy export")

    monkeypatch.setattr(lean_cells, "export_cells", refused)
    theorem = _point_theorem()
    source = K.lean(theorem)
    assert "two-ended chain families" in source and K._OPAQUE_AXIOM.search(source) is None
    monkeypatch.setattr(K, "CHAIN_MOST", 300)
    monkeypatch.setattr(K._concrete_export, "__defaults__", (None, 1000))
    assert K._OPAQUE_AXIOM.search(K.lean(theorem)) is not None
