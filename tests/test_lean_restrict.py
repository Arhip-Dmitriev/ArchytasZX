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

from dataclasses import replace
from fractions import Fraction
from typing import cast

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_restrict import (
    RestrictUnsupported,
    corollary,
    narrower,
    shift_corollary,
)
from archytaszx.semantics.restrict import (
    AFFINE,
    DIMENSION,
    EXPONENT,
    MULTIPLICITY,
    PHASE,
    SHIFT,
    SIDE,
    Clause,
    Domain,
    parse_restriction,
)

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


_NATURAL = """namespace ArchytasZX.Export.S

theorem main (d : ℕ) (s : ℕ) (x : ℝ) (h_d : 0 < d) : DEqual (E d s x) 1 D0 1 D1 := sorry

end ArchytasZX.Export.S
"""


def _planned(text: str) -> list[Clause]:
    kinds = {"d": DIMENSION, "s": EXPONENT, "x": PHASE}
    return [replace(c, kind=kinds[c.symbol]) for c in parse_restriction(text).clauses]


def test_a_floor_of_a_dimension_is_a_hypothesis() -> None:
    out = corollary(_NATURAL, _planned("d >= 3"))
    assert "(d : ℕ) (h_d_ge : 3 ≤ d) (s : ℕ)" in out and "not stated" not in out


def test_a_rational_value_is_bracketed() -> None:
    assert "DEqual (E d s (1/3)) 1 D0" in corollary(_NATURAL, _planned("x = 1/3"))
    assert "DEqual (E d s (-2)) 1 D0" in corollary(_NATURAL, _planned("x = -2"))


@pytest.mark.parametrize("value", ["1/2", "-1"])
def test_a_natural_binder_takes_no_other_value(value: str) -> None:
    with pytest.raises(RestrictUnsupported, match="no natural number"):
        corollary(_NATURAL, _planned(f"s = {value}"))


@pytest.mark.parametrize(("a", "c"), [(-1, 0), (1, Fraction(1, 2)), (1, -1)])
def test_a_natural_binder_takes_no_shift_out_of_its_type(a: int, c: Fraction) -> None:
    clause = Clause("s", EXPONENT, SHIFT, a=a, c=cast(int, c), fresh="s1", source="s > c")
    with pytest.raises(RestrictUnsupported, match="no natural numbers"):
        corollary(_NATURAL, [clause])


def test_a_real_symbol_over_the_naturals_is_named_in_the_header() -> None:
    clause = Clause("s", EXPONENT, SHIFT, a=1, c=1, fresh="s1", source="s >= 1")
    assert "stated in Lean at whole numbers only: s >= 1" in corollary(_NATURAL, [clause])


def test_a_side_condition_is_stated_about_the_value() -> None:
    base = Clause("d", MULTIPLICITY, AFFINE, 2, 1, "r", source="d = 2*r + 1, d != 3")
    side = Clause("d", MULTIPLICITY, SIDE, domain=Domain(excluded=(Fraction(3),)))
    out = corollary(_NATURAL, [base, side])
    assert "(r : ℕ) (h_d_side_ne0 : (2 * r + 1) ≠ 3)" in out and "not stated" not in out


def test_a_condition_over_the_naturals_is_written_with_natural_numbers() -> None:
    domain = Domain(lo=Fraction(-1, 2), hi=Fraction(7, 2), excluded=(Fraction(1, 2), Fraction(2)))
    out = corollary(_NATURAL, [Clause("s", EXPONENT, SIDE, domain=domain, source="s != 1/2")])
    stated = "(s : ℕ) (h_s_side_lo : 0 ≤ s) (h_s_side_hi : s ≤ 3) (h_s_side_ne0 : s ≠ 2) (x : ℝ)"
    assert stated in out
    empty = Domain(hi=Fraction(0), hi_strict=True)
    with pytest.raises(RestrictUnsupported, match="no natural number meets"):
        corollary(_NATURAL, [Clause("s", EXPONENT, SIDE, domain=empty, source="s < 0")])


def test_the_header_names_the_values_that_the_theorem_leaves_out() -> None:
    line = "s can be any number, the last theorem is for whole numbers s >= 0 only"
    assert line in narrower(_NATURAL, ["d"], ["s", "x"])
    assert narrower(_NATURAL, ["d"], ["x"]) == _NATURAL
    shorter = _NATURAL.replace("0 < d", "2 ≤ d")
    assert "d >= 1 is allowed, the last theorem is for d >= 2" in narrower(shorter, ["d"], [])
    named = "axiom step : True\n\n" + _GUARDED
    assert narrower(named, ["d"], []) == named
    named = "\naxiom step : True\n" + _GUARDED
    assert "d is not written in the last theorem" in narrower(named, ["d"], [])


def test_an_exponent_over_the_naturals_is_named_once() -> None:
    left = "count n\nscalar 2^s*3^s\nrepeat n as A: a = Z(1 -> 1, literal 2)"
    pair = parse_dsl(left), parse_dsl(left.replace("2^s*3^s", "6^s"))
    proof = decide_equal(*pair).proof
    assert isinstance(proof, kernel.Theorem | kernel.Symbolic)
    source = kernel.lean(proof)
    assert source.count("s can be any number, the last theorem is for whole numbers s >= 1") == 1


_REAL = """namespace ArchytasZX.Export

theorem main_diagrams (d : ℕ) (s : ℝ) (h_d : 0 < d) :
    DEqual (E d s) (Complex.exp (Complex.I * (s : ℂ))) D0 (Complex.exp (Complex.I * (s : ℂ))) D1 :=
  sorry

end ArchytasZX.Export
"""


@pytest.mark.parametrize(
    ("clause", "value"),
    [
        (parse_restriction("s = 1/2").clauses[0], "(1/2)"),
        (Clause("s", PHASE, SHIFT, a=1, c=2, fresh="s1", source="s >= 2"), "(2 + 1 * s1)"),
    ],
)
def test_a_value_of_a_real_symbol_is_cast_from_the_reals(clause: Clause, value: str) -> None:
    last = corollary(_REAL, [clause])
    last = last[last.rindex("\ntheorem ") :]
    assert last.count(f"(Complex.I * (({value} : ℝ) : ℂ))") == 2 and "(s : ℂ)" not in last
