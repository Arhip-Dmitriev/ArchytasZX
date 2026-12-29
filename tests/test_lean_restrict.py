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

"""Corollaries of restricted Lean exports."""

from __future__ import annotations

from archytaszx.semantics.lean_restrict import corollary, shift_corollary
from archytaszx.semantics.restrict import parse_restriction

_OPAQUE = """namespace ArchytasZX.Export.C1

theorem main (d : ℕ) (h_d : 1 ≤ d) : Equal (E d) 1 N0 1 N1 := sorry

theorem main_diagrams :
    ∀ (d : ℕ) (h_d : 1 ≤ d), DEqual (E d) 1 D0 1 D1 := sorry

end ArchytasZX.Export.C1

namespace ArchytasZX.Opaque

theorem main : ∀ (n : Nat), (d0 n) = (d2 n) :=
  fun n => (fam11 n)

end ArchytasZX.Opaque
"""


def test_the_corollary_states_the_last_final_theorem() -> None:
    clauses = parse_restriction("n = 3").clauses
    out = corollary(_OPAQUE, clauses)
    tail = out.split("namespace ArchytasZX.Opaque")[1]
    assert "theorem main_at :\n    (d0 (3 : Nat)) = (d2 (3 : Nat)) :=\n  main (3 : Nat)" in tail
    assert "main_diagrams" not in tail


_SHIFTED = """namespace ArchytasZX.Opaque

theorem main : ∀ (k : Nat), (d0 (k + 2)) = d1 :=
  fun k => (fam1 k)

end ArchytasZX.Opaque
"""


def test_a_shift_corollary_keeps_the_nat_binder_type() -> None:
    clauses = parse_restriction("n >= 2").clauses
    out = shift_corollary(_SHIFTED, clauses)
    assert "theorem main_restricted (n : Nat) (h_n_ge : 2 ≤ n) :\n    (d0 n) = d1 := by" in out


_GUARDED = """namespace ArchytasZX.Opaque

theorem main : ∀ (n : Nat), 1 ≤ n → (d0 n) = (d2 n) :=
  fun n h_n => (fam1 n h_n)

end ArchytasZX.Opaque
"""


def test_a_guard_hypothesis_is_discharged_at_a_value() -> None:
    out = corollary(_GUARDED, parse_restriction("n = 5").clauses)
    assert "theorem main_at :\n    (d0 (5 : Nat)) = (d2 (5 : Nat)) :=" in out
    assert "main (5 : Nat) (by norm_num)" in out


_FAMILY = """namespace ArchytasZX.Export.Fca

theorem main : ∀ (d : ℕ), 0 < d → ∀ (n : ℕ) (s : ℂ), Equal (E d n) s (L n) s (R n) :=
  fun d hd => engFam d hd

end ArchytasZX.Export.Fca
"""


def test_a_guard_before_a_second_forall_is_read_with_its_binders() -> None:
    out = corollary(_FAMILY, parse_restriction("d = 2, n = 3").clauses)
    assert "∀ (" not in out.split("theorem main_at")[1]
    stated = "Equal (E (2 : ℕ) (3 : ℕ)) s (L (3 : ℕ)) s (R (3 : ℕ))"
    assert f"theorem main_at (s : ℂ) :\n    {stated} :=" in out
    assert "main (2 : ℕ) (by norm_num) (3 : ℕ) s" in out


def test_the_header_lists_the_clauses_that_the_theorem_does_not_state() -> None:
    out = corollary(_OPAQUE, parse_restriction("n = 3, d = 2").clauses)
    assert "not stated in Lean: d = 2; the last theorem has no such hypothesis" in out
    assert "/-- The final theorem at n = 3. -/" in out
    out = corollary(_OPAQUE, parse_restriction("d = 2").clauses)
    assert "/-- The final theorem, unchanged. -/" in out
    assert "not stated" not in corollary(_OPAQUE, parse_restriction("n = 3").clauses)
    assert "not stated" not in corollary(_FAMILY, parse_restriction("d = 2, n >= 2").clauses)
