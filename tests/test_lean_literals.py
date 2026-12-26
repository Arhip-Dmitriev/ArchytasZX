# Copyright 2026 Arkhip A. Dmitriev
#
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
"""Long literals of Lean exports as ``lit_def`` (`archytaszx.semantics.lean_literals`)."""

from __future__ import annotations

import os

import pytest

from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_literals import LIT_MIN, literal_defs, table_defs

HEAD = "import ArchytasZX\n\nnamespace ArchytasZX.Export\n\n"
LONG = "[" + ", ".join(str(i) for i in range(LIT_MIN)) + "]"


def _export(*blocks: str) -> str:
    return HEAD + "\n\n".join([*blocks, "end ArchytasZX.Export"]) + "\n"


def test_long_literal_and_its_users() -> None:
    src = _export(
        f"/-- A list. -/\ndef H0 : List ℕ := {LONG}",
        "def R0 : List ℕ := H0.reverse",
        "abbrev Q0 : List ℕ := R0",
        "def K0 : List ℕ := [1, 2]",
        "theorem t : H0 = H0 := rfl",
    )
    out = literal_defs(src)
    assert f"/-- A list. -/\nlit_def H0 : List ℕ := {LONG}\n\n" in out
    assert "\nnoncomputable def R0 : List ℕ := H0.reverse\n" in out
    assert "\nnoncomputable abbrev Q0 : List ℕ := R0\n" in out
    assert "\ndef K0 : List ℕ := [1, 2]\n" in out
    assert "\ntheorem t : H0 = H0 := rfl\n" in out


@pytest.mark.parametrize(
    "block",
    [
        "def f : ℕ → ℕ\n  | 0 => H0.length\n  | _ => 0",
        "def f (k : ℕ)\n    (j : ℕ) : ℕ :=\n  H0.length + k + j",
        "def f : ℕ :=\n  H0.length",
        "abbrev f : ℕ → ℕ\n  | _ => H0.length",
        "instance f : Inhabited ℕ :=\n  ⟨H0.length⟩",
        "instance : Inhabited ℕ := ⟨H0.length⟩",
        "@[simp] def f : ℕ := H0.length",
        "private def f : ℕ := H0.length",
    ],
)
def test_every_form_of_user(block: str) -> None:
    out = literal_defs(_export(f"def H0 : List ℕ := {LONG}", block))
    at = max(block.find(word) for word in ("def ", "abbrev ", "instance "))
    assert f"\n\n{block[:at]}noncomputable {block[at:]}\n\n" in out


def test_attribute_line_and_by_cases_chain() -> None:
    src = _export(
        f"def H0 : List ℕ := {LONG}",
        "def Pt : ℕ → ℕ\n  | k => H0.getD k 0",
        "@[simp]\ndef g : ℕ := Pt 0",
    )
    out = literal_defs(src)
    assert "\nnoncomputable def Pt : ℕ → ℕ\n" in out
    assert "\n@[simp]\nnoncomputable def g : ℕ := Pt 0\n" in out


def test_diagram_names_its_boxes() -> None:
    fields = f"nodes := [],\n    wires := [],\n    outs := {LONG},\n    ins := []"
    out = literal_defs(_export(f"def D0 : Diagram :=\n  {{ {fields} }}"))
    assert f"lit_def D0 : Diagram :=\n  {{ {fields},\n    boxes := [] }}\n\n" in out


def test_unchanged() -> None:
    long = f"def H0 : List ℕ := {LONG}"
    for src in (
        _export("def H0 : List ℕ := [1, 2]"),
        _export(f"def H0 (k : ℕ) : List ℕ := {LONG}"),
        _export(f"def H0 : List ℕ := (List.range 7) ++ {LONG}"),
        _export(long, "run_chain c M H0 s 40"),
    ):
        assert literal_defs(src) == src


needs_lean = pytest.mark.skipif(
    not os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)


@needs_lean
@pytest.mark.slow
def test_proofs_unfold_a_literal(tmp_path: object) -> None:
    source = _export(
        "lit_def H0 : List ℕ := [3, 4, 5]",
        "lit_def N0 : Net := ⟨[⟨.Z, [1], [2], 0, 0⟩], [3], [1, 2]⟩",
        "lit_def G0 : PSem.DigT := (.node (.node .leaf 1 [5] .leaf) 2 [6] .leaf)",
        "theorem g : G0.find 1 = [5] := by decide +kernel",
        "theorem a : H0.length = 3 := by simp [H0]",
        "theorem b : H0.length = 3 := by unfold H0; rfl",
        "theorem c : 3 ∈ H0 := by rw [H0]; simp",
        "theorem d : N0.int = [3] := by simp only [N0]",
        "theorem e : H0.sum = 12 := by norm_num [H0]",
    )
    ok, output = L.check(source, f"{tmp_path}/literal.lean")
    assert ok, output


@needs_lean
@pytest.mark.slow
def test_definitions_by_cases_over_a_literal(tmp_path: object) -> None:
    source = _export(
        f"lit_def H0 : List ℕ := {LONG}",
        "noncomputable def P0 : List (List ℕ) := [H0]",
        "noncomputable def Pt : ℕ → ℕ\n  | k => (P0.getD 0 []).getD k 0",
        "theorem t : Pt 3 = 3 := by decide +kernel",
    )
    ok, output = L.check(source, f"{tmp_path}/cases.lean")
    assert ok, output


def test_tables_of_a_file_that_runs_steps() -> None:
    src = (
        "def T0 : DigT := (.node .leaf 3 [1] .leaf)\n"
        "def S0 : List Step := [.norm]\n"
        "def D0 : Diagram :=\n  { nodes := [],\n    ins := [] }\n"
        "def f (l : ℕ) : List ℕ := T0.find l"
    )
    assert table_defs(src).split("\n") == [
        "lit_def T0 : DigT := (.node .leaf 3 [1] .leaf)",
        "def S0 : List Step := [.norm]",
        "lit_def D0 : Diagram :=",
        "  { nodes := [],",
        "    ins := [],",
        "    boxes := [] }",
        "noncomputable def f (l : ℕ) : List ℕ := T0.find l",
    ]
