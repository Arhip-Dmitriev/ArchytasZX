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

"""The cuccaro instance export: its final theorem over the engine's diagrams, written off the
networks at every size, Lean accepting it and refusing a changed node and two swapped wires."""

from __future__ import annotations

import os
from collections.abc import Callable
from dataclasses import replace
from pathlib import Path

import pytest

from archytaszx.algebra.pathsum import PathSum
from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, NodeId
from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict, decide_equal
from archytaszx.semantics.kernel import Symbolic
from archytaszx.semantics.lean_net import check, lean_project
from archytaszx.semantics.lean_pathsum import cuccaro_cells, export_cuccaro
from archytaszx.semantics.pathsum_diagram import from_diagram
from benchmarks import stages, subject
from benchmarks.lean import statement_level


def _sides(n: int) -> tuple[Diagram, Diagram]:
    sub = [s for s in subject.catalogue() if s.id == "cuccaro_adder"]
    inst = next(i for i in subject.instances(sub) if i.id == "cuccaro_adder/main")
    left, right = stages.diagrams(subject.script(inst, n, 2).text)
    return left, right


def _export(n: int, tmp_path: Path) -> str:
    sub = [s for s in subject.catalogue() if s.id == "cuccaro_adder"]
    inst = next(i for i in subject.instances(sub) if i.id == "cuccaro_adder/main")
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, 2).text)
    path = tmp_path / f"cu_{n}.lean"
    stages.lean_export_stage(run, path)
    return path.read_text(encoding="utf-8")


@pytest.mark.parametrize("n", [2, 3])
def test_the_instance_is_stated_over_the_diagrams(n: int, tmp_path: Path) -> None:
    source = _export(n, tmp_path)
    assert "CuccInst.inst_fast" in source and "\naxiom " not in source
    assert "theorem main_diagrams : DEqual E" in source
    assert statement_level(source) == "diagram"


@pytest.mark.parametrize("n", [12, 21, 32, 33, 48])
def test_the_export_is_read_off_the_networks(n: int) -> None:
    source = export_cuccaro(*_sides(n), diagrams=True)
    assert source is not None
    assert "theorem main_diagrams : DEqual E" in source and "stepsL" not in source
    assert statement_level(source) == "diagram"
    assert len(source) < 60_000 + 20_000 * n


def test_other_pairs_are_no_instance() -> None:
    left, right = _sides(4)
    assert export_cuccaro(right, left) is None
    assert export_cuccaro(left, left) is None
    doubled = left.copy()
    doubled.multiply_scalar(left.scalar)
    assert export_cuccaro(doubled, right) is None


@pytest.mark.parametrize("n", [2, 17, 40])
def test_an_instance_is_decided_from_its_cells(n: int) -> None:
    decision = decide_equal(*_sides(n))
    assert decision.verdict is EqualityVerdict.EQUAL
    assert decision.method is DecisionMethod.PATH_SUM
    assert isinstance(decision.proof, Symbolic) and "inst_fast" in decision.reason
    assert "CuccInst.inst_fast" in decision.proof.source


def _rephased(d: Diagram, ids: list[NodeId]) -> Diagram:
    """``d`` with the first phase among ``ids`` replaced by another one of ``d``."""
    at = next(i for i in ids if d.nodes[i].phase is not None)
    out = d.copy()
    out.set_phase(
        at, next(m.phase for m in d.nodes.values() if m.phase not in (None, d.nodes[at].phase))
    )
    return out


def _recoloured(d: Diagram, ids: list[NodeId]) -> Diagram:
    """``d`` with the first Z spider among ``ids`` made an X spider."""
    at = next(i for i in ids if d.nodes[i].generator_type == Z_SPIDER)
    out = d.copy()
    out._nodes[at] = replace(d.nodes[at], generator_type=X_SPIDER)
    return out


def _crossed(d: Diagram, ids: list[NodeId]) -> Diagram:
    """``d`` with two wires at the nodes ``ids`` crossed."""
    wires = [w for w in d.sorted_wires() if w.a.node_id in ids and w.b.node_id in ids]
    v, w = wires[0], wires[5]
    out = d.copy()
    out.remove_wire(v.a, v.b)
    out.remove_wire(w.a, w.b)
    out.add_wire(v.a, w.b)
    out.add_wire(w.a, v.b)
    return out


@pytest.mark.parametrize("cell", [0, 8, 16])
@pytest.mark.parametrize("change", [_rephased, _recoloured, _crossed])
def test_one_change_in_a_cell_is_no_instance(
    cell: int, change: Callable[[Diagram, list[NodeId]], Diagram]
) -> None:
    left, right = _sides(17)
    ids = sorted(left.nodes)[1 + 50 * cell : 51 + 50 * cell]
    assert cuccaro_cells(left, right) == 17
    assert cuccaro_cells(change(left, ids), right) is None


@pytest.mark.parametrize("at", [0, 8, 33])
def test_two_crossed_ports_are_no_instance(at: int) -> None:
    left, right = _sides(17)
    for side in (left, right):
        for get, put in (
            ("boundary_inputs", "set_boundary_inputs"),
            ("boundary_outputs", "set_boundary_outputs"),
        ):
            refs = list(getattr(side, get))
            i = min(at, len(refs) - 2)
            refs[i], refs[i + 1] = refs[i + 1], refs[i]
            out = side.copy()
            getattr(out, put)(refs)
            pair = (out, right) if side is left else (left, out)
            assert cuccaro_cells(*pair) is None


@pytest.mark.parametrize("n", [2, 3])
def test_a_changed_cell_is_decided_unequal(n: int) -> None:
    left, right = _sides(n)
    decision = decide_equal(_rephased(left, sorted(left.nodes)), right)
    assert decision.verdict is EqualityVerdict.UNEQUAL


def test_wide_nodes_without_phase_add_no_path_sum_terms() -> None:
    _, right = _sides(40)
    path_sum = from_diagram(right)
    assert isinstance(path_sum, PathSum) and not path_sum.amps


def _swapped(text: str, a: str, b: str) -> str:
    """``text`` with the first ``a`` and the first ``b`` exchanged."""
    return text.replace(a, "@", 1).replace(b, a, 1).replace("@", b, 1)


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_an_instance_above_thirty_bits(tmp_path: Path) -> None:
    source = export_cuccaro(*_sides(32), diagrams=True)
    assert source is not None
    ok, output = check(source, f"{tmp_path}/cu32.lean")
    assert ok, output


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_the_instance_and_refuses_changed_copies(tmp_path: Path) -> None:
    source = _export(3, tmp_path)
    ok, output = check(source, f"{tmp_path}/cu.lean")
    assert ok, output
    at = source.index("def DR : Diagram")
    head, tail = source[:at], source[at:]
    node = tail.replace("⟨0, .X, ", "⟨0, .Z, ", 1)
    wires = _swapped(tail, "⟨5, false, 0⟩)", "⟨6, false, 0⟩)")
    for bad in (node, wires):
        assert bad != tail
        ok, _ = check(head + bad, f"{tmp_path}/cu_bad.lean")
        assert not ok
