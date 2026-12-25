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
from pathlib import Path

import pytest

from archytaszx.algebra.pathsum import PathSum
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.lean_net import check, lean_project
from archytaszx.semantics.lean_pathsum import export_cuccaro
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
