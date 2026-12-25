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

"""Lean refutations: the source states and proves that two diagrams are not equal."""

from __future__ import annotations

import itertools
import os
from pathlib import Path
from typing import Any

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_diagram, parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_refute, lean_subst
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_net import LNet, LNode
from archytaszx.semantics.lean_numeric import export_numeric_refutation
from archytaszx.semantics.lean_refute import (
    _expanded,
    _primes,
    _Refuter,
    differ_at,
    export_refutation,
)
from archytaszx.semantics.lean_scalar import Inv, Rt
from archytaszx.semantics.lean_subst import (
    State,
    _acoef,
    _aleg,
    _gsolve,
    _silent,
    coefficients,
    ev,
    lin,
    lnorm,
    ninv,
    residues,
    vars_,
)
from archytaszx.semantics.refute_check import checked_residue

CASES: dict[str, tuple[str, str]] = {
    "colour": ("a = Z(0 -> 1, d)", "a = X(0 -> 1, d)"),
    "phase": ("a = Z(0 -> 1, d) phase {1: theta}", "a = Z(0 -> 1, d)"),
    "scalar": ("a = Z(1 -> 1, d); scalar 2", "a = Z(1 -> 1, d)"),
    "sqrt": ("a = Z(1 -> 1, d); scalar sqrt(d)", "a = Z(1 -> 1, d)"),
    "w": ("w = W(1 -> 2, d)", "a = Z(1 -> 2, d)"),
    "fourier": ("a = F(d)", "a = Z(1 -> 1, d)"),
    "three": ("a = X(0 -> 1, 3)", "a = Z(0 -> 1, 3)"),
    "ports": (
        "count n; a = Z(0 -> 2, d); b = Z(1 -> 1, d); wire a.out0 -- b.in0; box p x n ports a.out1",
        "count n; a = X(0 -> 2, d); b = Z(1 -> 1, d); wire a.out0 -- b.in0; box p x n ports a.out1",
    ),
    "nodes": (
        "count n; a = Z(0 -> 1, d); box p x n nodes a",
        "count n; a = X(0 -> 1, d); box p x n nodes a",
    ),
    "arity": ("a = Z(0 -> 1, d)", "a = Z(0 -> 2, d)"),
}


def _source(name: str) -> str:
    left, right = (parse_diagram(t) for t in CASES[name])
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.UNEQUAL
    return export_refutation(left, right, decision.counterexample or {})


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.parametrize("name", [n for n in CASES if n != "arity"])
def test_states_and_evaluates_the_refutation(name: str) -> None:
    source = _source(name)
    assert "theorem main :\n    ¬ " in source
    assert "eval_W" in source and "eval_res" in source and "refute_res" in source
    assert "\naxiom " not in source and "sorry" not in source


def test_parameters_are_universally_quantified() -> None:
    assert "¬ ∀ (d : ℕ) (h_d : 0 < d), Equal (E d) 1 N0 1 N1" in _source("colour")
    assert "have he := h 2 (by norm_num)" in _source("colour")


def test_arity_refutation_compares_boundaries() -> None:
    source = _source("arity")
    assert "refute_bnd (by decide)" in source
    assert "eval_W" not in source


def test_an_arity_refutation_is_diagram_level() -> None:
    source = _source("arity")
    assert "theorem main_diagrams :\n    ∀ (d : ℕ) (h_d : 0 < d), ¬ DEqual " in source
    assert K.diagram_level(source)


def _interface(left: str, right: str) -> str:
    x, y = parse_diagram(left), parse_diagram(right)
    return export_refutation(x, y, decide_equal(x, y).counterexample or {})


def test_an_interface_refutation_is_diagram_level_at_its_witness() -> None:
    source = _interface("a = Z(1 -> 1, d)", "a = Z(1 -> 1, d*d)")
    assert "interface refutation" in source.split("-/")[0]
    assert "¬ ∀ (d : ℕ) (h_d : 0 < d), DEqual (E d) 1 DI0 1 DI1" in source
    assert "not_DEqual_of_dims (by decide +kernel) (h 2 (by norm_num))" in source
    assert K.diagram_level(source) and "h.1" not in source


BOXED = (
    "count n; a = Z(0 -> 2, d); box p x n ports a.out1",
    "count n; a = Z(0 -> 1, d); box p x n ports a.out0",
)
NESTED = (
    "a = Z(1 -> 1, literal 3); scalar sqrt(1/2 + sqrt(2)/4)",
    "a = Z(1 -> 1, literal 2)",
)


def test_an_interface_refutation_of_a_family_is_over_its_member() -> None:
    source = _interface(*BOXED)
    assert "theorem main :\n    ¬ ∀ (d : ℕ) (n : ℕ) (h_d : 0 < d), (List.replicate" in source
    assert "¬ ∀ (d : ℕ) (h_d : 0 < d), DEqual (E d) 1 DI0 1 DI1" in source
    assert K.diagram_level(source)


def test_an_interface_refutation_holds_for_every_value_of_an_inexact_scalar() -> None:
    source = _interface(*NESTED)
    assert "    ∀ opaque_1 : ℂ, ¬ DEqual E opaque_1 DI0 1 DI1 := by" in source
    assert "opaque_1 stands for the scalar sqrt(sqrt(2)/4 + 1/2)" in source
    assert K.diagram_level(source)


def _many(count: int) -> str:
    """The refutation of ``count`` qutrit spiders against as many qubit ones, beside n legs."""
    sides = []
    for d in (3, 2):
        nodes = "; ".join(f"a{i} = Z(0 -> 1, literal {d})" for i in range(count))
        sides.append(f"count n; b = Z(0 -> 1, literal 2); {nodes}; box p x n ports b.out0")
    return _interface(sides[0], sides[1])


def test_many_boundary_legs_are_a_list_literal() -> None:
    source = _many(40)
    stated = source.split("theorem main :")[1].split(":= by")[0]
    assert stated.count("++") == 2 and stated.count("3, 3, 3") == 13
    assert K.diagram_level(source)


@pytest.mark.slow
@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_checks_many_boundary_legs(tmp_path: Path) -> None:
    source = _many(400)
    ok, message = L.check(source, str(tmp_path / "many.lean"))
    assert ok, message
    assert not L.check(source.replace("3, 3", "2, 2"), str(tmp_path / "many_wrong.lean"))[0]


@pytest.mark.slow
@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("pair", "old", "new"),
    [
        (BOXED, "outs := [⟨1, true, 0⟩, ⟨1, true, 1⟩]", "outs := [⟨1, true, 0⟩]"),
        (NESTED, "  | 0 => (3 : ℕ)", "  | 0 => (2 : ℕ)"),
        (NESTED, "⟨0, .Z, 0, 0, [0], [0]⟩", "⟨0, .Z, 1, 0, [1], [1]⟩"),
    ],
)
def test_lean_checks_interface_refutations_and_refuses_wrong_copies(
    pair: tuple[str, str], old: str, new: str, tmp_path: Path
) -> None:
    source = _interface(*pair)
    ok, message = L.check(source, str(tmp_path / "interface.lean"))
    assert ok, message
    wrong = source.replace(old, new, 1)
    assert wrong != source
    assert not L.check(wrong, str(tmp_path / "interface_wrong.lean"))[0]


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_refuses_an_interface_refutation_at_a_non_witness(tmp_path: Path) -> None:
    source = _interface("a = Z(1 -> 1, d)", "a = Z(1 -> 1, d*d)")
    tampered = source.replace("(h 2 (by norm_num))", "(h 1 (by norm_num))")
    assert tampered != source
    ok, _ = L.check(tampered, str(tmp_path / "interface_tampered.lean"))
    assert not ok


def test_a_point_without_values_falls_back_to_a_sample_point() -> None:
    left, right = (parse_diagram(t) for t in CASES["colour"])
    assert "refutation at d = 2" in export_refutation(left, right, {})
    assert "refutation at d = 5" in export_refutation(left, right, {"d": 5})


def test_a_memory_error_at_the_point_falls_back_to_a_sample_point(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    left, right = (parse_diagram(t) for t in CASES["colour"])
    run = _Refuter.run

    def failing(self: _Refuter, name: str) -> str:
        if self.point.get("d") == 5:
            raise MemoryError
        return run(self, name)

    monkeypatch.setattr(_Refuter, "run", failing)
    assert "refutation at d = 2" in export_refutation(left, right, {"d": 5})


@pytest.mark.parametrize(
    "scalar", ["n + 2", "(exp(2*pi*I*(n/4 + 1/8)) + exp(-2*pi*I*(n/4 + 1/8)))/2"]
)
def test_a_count_only_in_a_scalar_takes_the_instantiated_value(scalar: str) -> None:
    left = parse_diagram(
        "count n\nrepeat n as V: a = Z(1 -> 1, literal 2)\nchain V: a.out0 -> a.in0"
    )
    right = parse_diagram(f"count n\nf = Z(1 -> 1, literal 2)\nscalar {scalar}")
    source = export_refutation(left, right, {"n": 1})
    assert "the families instantiated at n = 1" in source
    assert "refutation at n = " not in source


def test_agreeing_diagrams_have_no_refutation() -> None:
    left = parse_diagram("a = Z(1 -> 1, d)")
    with pytest.raises(L.NetUnsupported, match="agree"):
        export_refutation(left, left.copy(), {"d": 2})


def test_kernel_reads_a_counterexample() -> None:
    left, right = (parse_diagram(t) for t in CASES["colour"])
    ref = K.refutation(decide_equal(left, right), left, right)
    assert ref.point == {"d": 2}
    assert "refute_res" in K.lean(ref)
    with pytest.raises(K.KernelError, match="no counterexample"):
        K.refutation(decide_equal(left, left.copy()), left, left)


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", list(CASES))
def test_lean_checks_the_refutation(name: str, tmp_path: Path) -> None:
    source = _source(name)
    passed, message = L.check(source, str(tmp_path / f"{name}.lean"))
    assert passed, message


def _chain(n: int, d: int, phase: str) -> str:
    parts = [f"a{i} = X(1 -> 1, literal {d}) phase {{1: {phase}}}" for i in range(n)]
    parts += [f"wire a{i}.out0 -- a{i + 1}.in0" for i in range(n - 1)]
    return "; ".join(parts)


NUMERIC: dict[str, tuple[str, str]] = {
    "irrational_phase": ("a = Z(0 -> 1, literal 2) phase {1: sqrt(2)}", "a = Z(0 -> 1, literal 2)"),
    "pi_scalar": ("a = Z(1 -> 1, literal 2); scalar pi", "a = Z(1 -> 1, literal 2)"),
}

REFUTATIONS: dict[str, tuple[str, str]] = {
    "contracted": (_chain(9, 3, "1/3"), "a = X(1 -> 1, literal 3) phase {2: 1/3}"),
    "dimensions": ("a = Z(0 -> 1, d)", "a = Z(0 -> 1, e)"),
    "sqrt_five": ("a = Z(1 -> 1, literal 5); scalar sqrt(5)", "a = Z(1 -> 1, literal 5)"),
    "boxed_ports": (
        "count n; a = Z(0 -> 2, d); box p x n ports a.out0",
        "count n; a = X(0 -> 2, d); box p x n ports a.out1",
    ),
    "weighted": ("a = Z(0 -> 1, literal 2) weight{1: 1/sqrt(3)}", "a = Z(0 -> 1, literal 2)"),
    "x_weighted": (
        "a = X(1 -> 1, literal 3) weight{1: 1/2, 2: sqrt(2)}",
        "a = X(1 -> 1, literal 3)",
    ),
    "phase_table": (
        "a = Z(0 -> 1, literal 80) phase {" + ", ".join(f"{k}: {k}/80" for k in range(1, 71)) + "}",
        "a = Z(0 -> 1, literal 80)",
    ),
    "fourier_power": (
        (
            "a = F(literal 600); b = F(literal 600); c = F(literal 600); e = F(literal 600); "
            "wire a.out0 -- b.in0; wire b.out0 -- c.in0; wire c.out0 -- e.in0"
        ),
        "a = Z(1 -> 1, literal 600); scalar 2",
    ),
    "tiny_phase": (
        (
            "g0 = X(0 -> 1, literal 120); g1 = F(literal 120); "
            "g2 = Z(1 -> 1, literal 120) phase {1: 1/1728000}; "
            "wire g0.out0 -- g1.in0, g1.out0 -- g2.in0; outputs g2.out0; scalar sqrt(30)/60"
        ),
        "p0 = Z(0 -> 1, literal 120); scalar sqrt(30)/60",
    ),
}


def _numeric(name: str) -> str:
    left, right = (parse_diagram(t) for t in NUMERIC[name])
    return export_numeric_refutation(left, right, decide_equal(left, right).counterexample or {})


def _refutation(name: str) -> str:
    left, right = (parse_diagram(t) for t in REFUTATIONS[name])
    return export_refutation(left, right, decide_equal(left, right).counterexample or {})


def _big_power() -> str:
    left = parse_diagram("a = Z(1 -> 1, d) phase {k: (k^d - k)/d}")
    right = parse_diagram("a = Z(1 -> 1, d)")
    return export_refutation(left, right, {"d": 260})


def test_phase_entries_past_the_exponent_threshold_raise_it() -> None:
    source = _big_power()
    assert source.count("(by set_option exponentiation.threshold 260 in norm_num [") == 258


@pytest.mark.slow
@needs_lean
def test_lean_checks_a_refutation_with_big_powers(tmp_path: Path) -> None:
    passed, message = L.check(_big_power(), str(tmp_path / "big_power.lean"))
    assert passed, message


def test_a_large_network_is_contracted() -> None:
    assert "elimR " in _refutation("contracted")


def _star(d: int, phase: str) -> str:
    """A Z spider with three legs, each through two X boxes with ``phase``."""
    parts = [f"z = Z(0 -> 3, literal {d})"]
    for i, j in itertools.product(range(3), range(2)):
        parts.append(f"a{i}{j} = X(1 -> 1, literal {d}) phase {{1: {phase}}}")
        parts.append(f"wire {f'a{i}{j - 1}.out0' if j else f'z.out{i}'} -- a{i}{j}.in0")
    return "; ".join(parts)


def _packed(monkeypatch: pytest.MonkeyPatch, fields: int) -> str:
    """The refutation of a star with every elimination on numbers of at most ``fields``."""
    from archytaszx.semantics import lean_refute

    monkeypatch.setattr(lean_refute, "ELIM_DESCENT", False)
    monkeypatch.setattr(lean_refute, "ELIM_CHUNK", 1)
    monkeypatch.setattr(lean_refute, "ELIM_PACK", fields)
    monkeypatch.setattr(lean_refute, "ELIM_PACK_MIN", 1)
    left, right = (parse_diagram(_star(3, phase)) for phase in ("1/3", "0"))
    return export_refutation(left, right, decide_equal(left, right).counterexample or {})


def test_large_eliminations_multiply_packed_tables(monkeypatch: pytest.MonkeyPatch) -> None:
    assert "(5, 3, 126), (4, 3, 42)" in _packed(monkeypatch, 9)
    source = _packed(monkeypatch, 3)
    assert (
        "elimR_packs " in source and "(5, 0, 2), (4, 3, 42)" in source and "elimCD_ok" not in source
    )


def test_packed_eliminations_are_split_by_their_table_moves(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    whole = _packed(monkeypatch, 8)
    monkeypatch.setattr(lean_refute, "ELIM_MOVES", 1)
    split = _packed(monkeypatch, 8)
    assert split.count("(elimP ") > whole.count("(elimP ")


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("fields", [3, 9])
def test_lean_checks_packed_eliminations(
    fields: int, monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    passed, message = L.check(_packed(monkeypatch, fields), str(tmp_path / "packed.lean"))
    assert passed, message


@pytest.mark.parametrize("name", ["weighted", "x_weighted"])
def test_weighted_spiders_have_coefficient_tables(name: str) -> None:
    source = _refutation(name)
    assert "have hC : CoefOK E " in source and (".ZW" in source or ".XW" in source)
    assert "def Qt (i : ℕ) : ℕ := ((([] :" not in source


def test_large_fourier_chains_sum_by_substitution() -> None:
    source = _refutation("fourier_power")
    assert "sym_gstep" in source and "sym_dstep" in source and "sym_final" in source


def test_large_orders_use_sparse_phases_and_x_steps(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import lean_gated

    monkeypatch.setattr(lean_gated, "MAX_SLOTS", 0)
    source = _refutation("tiny_phase")
    assert "| 1, k => if k = 1 then (1, []) else (0, [])" in source
    assert "sym_run" in source and "SStep.x" in source and "SStep.d" in source
    assert "prime_lucas" in source


def test_normalised_expressions_drop_multiples() -> None:
    inner = ("add", ("mul", 30, ("v", 61)), ("v", 13))
    assert lnorm(("div", inner, 30), {13}, {13: 5}) == ("v", 61)
    assert lnorm(("mod", inner, 30), {13}, {13: 5}) == ("c", 5)
    assert lnorm(("div", ("mod", ("v", 72), 30), 30), set(), {}) == ("c", 0)


def test_long_phase_vectors_are_tables() -> None:
    source = _refutation("phase_table")
    assert ": List ℤ).getD k 0" in source and "ex_tab " in source
    assert "ex_atoms" not in source


def test_square_roots_are_gauss_sums() -> None:
    assert "sqrt_of_sq" in _refutation("sqrt_five")


def _refuter_of_order(m: int) -> _Refuter:
    left, right = (parse_diagram(t) for t in REFUTATIONS["sqrt_five"])
    r = _Refuter(left, right, {}, None)
    r.M = m
    r.init_cert()
    return r


def test_relations_above_the_degree_bound_build_no_dense_polynomial() -> None:
    r = _refuter_of_order(1400**3)
    with pytest.raises(L.NetUnsupported):
        r.relations()
    r = _refuter_of_order(1400**3)
    r.sparse_all = True
    r.relations()
    assert r.bezout == [] and r.rel_names == ["hzM", "hg2", "hg5", "hg7"]


def test_a_root_times_its_inverse_takes_no_gauss_sum() -> None:
    r = _refuter_of_order(1400**3)
    r.sparse_all = True
    root = Rt(1400)
    proof = r.combination(r.symbolize(3 * root * Inv(root) * root**2) - 4200, [])
    assert "hiv0" in proof
    assert not any("sqrt_of_sq" in f for f in r.facts) and not r.rel_lines


def test_a_dense_run_above_the_degree_bound_keeps_the_inverse() -> None:
    r = _refuter_of_order(1400**3)
    root = Rt(14)
    with pytest.raises(L.NetUnsupported):
        r.combination(r.symbolize(3 * root * Inv(root) * root**2) - 42, [])
    assert not r.inv_of


def test_a_root_with_a_square_factor_takes_no_gauss_sum() -> None:
    r = _refuter_of_order(1400**3)
    root = Rt(1400)
    r.combination(r.symbolize(3 * root * Inv(root) * root**2) - 4200, [])
    r.combination(r.symbolize(Inv(root) * Rt(14)) - sp.Rational(1, 10), [])
    assert any("rt_split 1400 10 14" in f for f in r.facts)
    assert not any("sqrt_of_sq" in f for f in r.facts) and not r.rel_lines


WIDE = (
    "a = Z(0 -> 1, d) phase {k: k/d}; scalar 1/sqrt(d)",
    "a = Z(0 -> 1, d) phase {k: -k/d}; scalar 1/sqrt(d)",
)
"""A pair whose first refuter fails at d = 1031 (Φ_4124 of degree 2060) and refutes at d = 3."""


def test_a_sample_point_refutes_before_the_sparse_run_at_a_wide_point() -> None:
    left, right = (parse_diagram(t) for t in WIDE)
    source = export_refutation(left, right, {"d": 1031})
    assert "refutation at d = 3," in source
    assert "prime_lucas" not in source and len(source) < 20_000


@pytest.mark.parametrize("name", list(NUMERIC))
def test_irrational_values_use_balls(name: str) -> None:
    source = _numeric(name)
    assert "ne_zero_of_near" in source and "ball arithmetic" in source


@pytest.mark.parametrize("name", list(NUMERIC))
def test_a_ball_refutation_is_diagram_level(name: str) -> None:
    source = _numeric(name)
    assert "theorem main_diagrams :\n    ¬ " in source
    assert K.diagram_level(source)


PINNED = "sqrt((1 - R)/(1 + R))".replace("R", "(2^(-n/2) * (exp(I*pi*n/4) + exp(-I*pi*n/4))/2)")


def _pinned(n: int) -> str:
    left = parse_diagram(f"count n; a = Z(0 -> 1, literal 2) weight{{1: {PINNED}}}")
    right = parse_diagram("a = Z(0 -> 1, literal 2)")
    return export_refutation(left, right, {"n": n}, pinned=True)


@pytest.mark.parametrize(("n", "root"), [(1, 3), (3, 15), (5, 7)])
def test_a_weight_at_the_claimed_point_is_in_radicals(n: int, root: int) -> None:
    source = _pinned(n)
    assert f"  the claim pinned at n = {n}\n" in source and f"(rt {root})" in source
    assert K.diagram_level(source)


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(("n", "root"), [(1, 3), (3, 15)])
def test_lean_checks_a_pinned_weight(n: int, root: int, tmp_path: Path) -> None:
    source = _pinned(n)
    passed, message = L.check(source, str(tmp_path / f"pinned{n}.lean"))
    assert passed, message
    for i, (old, new) in enumerate(((".ZW, 0,", ".Z, 0,"), (f"(rt {root})", "(rt 7)"))):
        wrong = source.replace(old, new, 1)
        assert wrong != source
        assert not L.check(wrong, str(tmp_path / f"pinned{n}_{i}.lean"))[0]


def _high_power() -> str:
    """A turn of 1/7 on a node of dimension 211: the entry is the 211th power of om 1477."""
    node = "a = Z(0 -> 1, literal 211) phase{1: 1/211}"
    pair = [parse_diagram(t) for t in (f"{node}; scalar exp(2*pi*I/7)", node)]
    return export_refutation(pair[0], pair[1], {})


def test_a_high_power_is_one_term() -> None:
    source = _high_power()
    assert "refute_resT" in source and "([(1, 211, [])] : Terms)" in source
    assert "tv, List.sum_cons" in source and "0, 0, 0, 0" not in source
    assert K.diagram_level(source)


@pytest.mark.slow
@needs_lean
def test_lean_checks_a_high_power(tmp_path: Path) -> None:
    source = _high_power()
    passed, message = L.check(source, str(tmp_path / "power.lean"))
    assert passed, message
    for i, (old, new) in enumerate(((", 211, [])]", ", 210, [])]"), ("⟨0, .Z,", "⟨0, .X,"))):
        wrong = source.replace(old, new, 1)
        assert wrong != source
        assert not L.check(wrong, str(tmp_path / f"power{i}.lean"))[0]


def test_pi_is_stated_not_quantified() -> None:
    assert "¬ Equal E (Real.pi : ℂ) N0 1 N0" in _numeric("pi_scalar")


def test_interfaces_compare_leg_dimensions() -> None:
    source = _refutation("dimensions")
    assert "List.replicate 1 d" in source and "List.replicate 1 e" in source


def test_families_with_different_boundaries_are_instantiated() -> None:
    assert "the families instantiated at n = " in _refutation("boxed_ports")


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", list(NUMERIC))
def test_lean_checks_the_ball_refutation(name: str, tmp_path: Path) -> None:
    passed, message = L.check(_numeric(name), str(tmp_path / f"{name}.lean"))
    assert passed, message


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", list(REFUTATIONS))
def test_lean_checks_the_other_refutations(name: str, tmp_path: Path) -> None:
    passed, message = L.check(_refutation(name), str(tmp_path / f"{name}.lean"))
    assert passed, message


def _benchmark_first(source: str) -> str:
    from benchmarks import lean as bench_lean

    return bench_lean.light_source(source) or source


@pytest.mark.parametrize("name", ["three", "sqrt_five", "pi_scalar"])
def test_refutations_import_the_refutation_modules(name: str) -> None:
    source = (
        _source(name) if name in CASES else _numeric(name) if name in NUMERIC else _refutation(name)
    )
    assert _benchmark_first(source) == source
    assert "\nimport ArchytasZX.RefuteSym\nimport ArchytasZX.Ball\n" in source


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", ["three", "sqrt_five"])
def test_lean_checks_the_benchmark_first_attempt(name: str, tmp_path: Path) -> None:
    source = _source(name) if name in CASES else _refutation(name)
    passed, message = L.check(_benchmark_first(source), str(tmp_path / f"{name}.lean"))
    assert passed, message


ROOTED = ("a = Z(0 -> 1, literal 2) weight{1: sqrt(1023)/33}", "a = Z(0 -> 1, literal 2)")
"""A coefficient whose square root lies in a cyclotomic field above the degree limit."""


def _rooted() -> str:
    left, right = (parse_diagram(t) for t in ROOTED)
    return export_refutation(left, right, decide_equal(left, right).counterexample or {})


def test_a_coefficient_root_outside_the_field_is_adjoined() -> None:
    source = _rooted()
    assert "\nimport ArchytasZX.GaussSign\nimport ArchytasZX.RefuteRoot\n" in source
    assert "refute_resA" in source and "eval_resA" in source and "strip_pair" in source


def test_a_root_of_a_field_above_the_root_degree_is_adjoined_first() -> None:
    root = parse_diagram("a = Z(0 -> 1, literal 2) weight{1: sqrt(255)/17}")
    plain = parse_diagram("a = Z(0 -> 1, literal 2)")
    source = export_refutation(root, plain, decide_equal(root, plain).counterexample or {})
    assert "import ArchytasZX.RefuteRoot" in source


@pytest.mark.slow
@needs_lean
def test_lean_checks_an_adjoined_root(tmp_path: Path) -> None:
    passed, message = L.check(_rooted(), str(tmp_path / "rooted.lean"))
    assert passed, message


def test_a_pair_phase_node_is_its_root_of_unity_in_the_refuter() -> None:
    import types

    fake: object = types.SimpleNamespace(M=50)
    got = _Refuter.tensor(fake, ("ZP", 0, 0, 3), 25, 0, [4], [7])  # type: ignore[arg-type]
    assert got == {((), 2 * (3 * 4 * 7 % 25)): 1}
    assert _Refuter.tensor(fake, ("ZP", 0, 0, -1), 25, 0, [2], [3]) == {((), 2 * 19): 1}  # type: ignore[arg-type]


CLOSED = (
    (
        "a = X(1 -> 1, literal 40); b = Z(1 -> 1, literal 40) phase {1: 1/2}; "
        "c = F(literal 40); e = X(1 -> 1, literal 40); "
        "wire a.out0 -- b.in0; wire b.out0 -- c.in0; wire c.out0 -- e.in0"
    ),
    "a = Z(1 -> 1, literal 40)",
)
"""A refutation whose Z and Fourier leaves have 1600-entry tables."""


def _closed() -> str:
    left, right = (parse_diagram(t) for t in CLOSED)
    return export_refutation(left, right, decide_equal(left, right).counterexample or {})


def test_large_leaf_tables_are_closed_forms() -> None:
    source = _closed()
    assert "(.v (.z " in source and "(.v (.f " in source
    assert source.count("vdesc ") == 2
    assert len(source) < 60_000


@pytest.mark.slow
@needs_lean
def test_lean_checks_closed_form_leaves(tmp_path: Path) -> None:
    passed, message = L.check(_closed(), str(tmp_path / "closed.lean"))
    assert passed, message


XFOLD = (
    (
        "a = X(0 -> 1, literal 101) phase {1: 1/3}; f = F(literal 101); "
        "b = Z(1 -> 1, literal 101) phase {1: 1/2}; wire a.out0 -- f.in0; wire f.out0 -- b.in0"
    ),
    (
        "a = X(0 -> 1, literal 101) phase {1: 1/5}; f = F(literal 101); "
        "b = Z(1 -> 1, literal 101) phase {1: 1/2}; wire a.out0 -- f.in0; wire f.out0 -- b.in0"
    ),
)
"""A refutation whose phased X boxes fold into the Fourier boxes they feed."""


def _xfold() -> str:
    left, right = (parse_diagram(t) for t in XFOLD)
    return export_refutation(left, right, decide_equal(left, right).counterexample or {})


def test_an_x_box_folds_into_a_fourier_box() -> None:
    source = _xfold()
    assert source.count("sym_xfstep") == 2
    assert "vdesc " not in source


@pytest.mark.slow
@needs_lean
def test_lean_checks_an_x_fourier_fold(tmp_path: Path) -> None:
    passed, message = L.check(_xfold(), str(tmp_path / "xfold.lean"))
    assert passed, message


def test_affine_coefficients_of_a_label() -> None:
    v3, v5 = ("v", 3), ("v", 5)
    e = ("mod", ("add", ("mul", 4, v3), ("add", v5, ("neg", v3, 12))), 12)
    assert _acoef(e, 6, 3) is not None
    assert (_acoef(e, 6, 3) or 0) % 6 == 3
    assert _acoef(e, 6, 7) == 0
    assert _acoef(e, 5, 3) is None
    net = LNet(nodes=(LNode(kind="F", outs=(3,), ins=(5,), dim=0, ph=0),), bnd=(), summed=(3, 5))
    st = State(ns=[0], bs=[(5, ("add", ("mul", 2, v3), ("v", 7)))])
    assert _aleg(st, net, 0, 6, 7) == ("mul", 1, v3)
    assert _aleg(st, net, 0, 6, 3) is None


def test_constraints_solve_for_a_unit_coefficient() -> None:
    e = ("add", ("c", 1), ("add", ("mul", 188, ("v", 5)), ("mul", 188, ("v", 3))))
    rest = ("add", ("c", 1), ("mul", 188, ("v", 5)))
    assert lin(e, 3) == (188, rest)
    assert _gsolve(189, e, 3, lambda _: 189) == ("mod", rest, 189)
    assert ninv(10, 3) == 3
    e2 = ("add", ("mul", 3, ("v", 0)), ("v", 1))
    assert _gsolve(10, e2, 0, lambda _: 10) == ("mod", ("mul", 3, ("v", 1)), 10)
    assert _gsolve(10, ("mul", 2, ("v", 0)), 0, lambda _: 10) is None


def test_residues_are_the_values_of_the_expression() -> None:
    e = ("add", ("neg", ("v", 0), 6), ("mul", 5, ("add", ("v", 1), ("c", 4))))
    for expr in (e, ("mod", e, 3), ("mod", e, 4), ("div", e, 2)):
        want = [ev(expr, (a, b).__getitem__) % 3 for b in range(3) for a in range(3)]
        assert residues(expr, (0, 1), 3) == want
    with pytest.raises(L.NetUnsupported):
        residues(e, (0, 1), 1 << 13)


def test_the_inverse_of_a_bare_number_is_complex() -> None:
    r = _refuter_of_order(1)
    r.fact(Inv(sp.Integer(1)))
    assert r.facts == [
        "have hf0 : ((1)⁻¹ : ℂ) = 1 := inv_eq_of_mul_eq_one_right (by linear_combination 0)"
    ]


def test_coefficients_are_those_of_each_label() -> None:
    x, y = ("v", 0), ("v", 1)
    e = ("add", ("mul", 3, ("add", x, y)), ("add", ("neg", y, 5), ("add", x, ("c", 2))))
    coeffs, held = coefficients(e)
    for l in (0, 1, 2):
        c, rest = lin(e, l)
        assert coeffs.get(l, 0) == c and (l in held) == (l in vars_(rest))


ZERO = [
    ("scalar 0^n", "scalar 0"),
    ("scalar 0^n*3^(1/2)", "scalar 0"),
    ("scalar 1+0^n", "scalar 1"),
    ("repeat m: a\nscalar 0^n", "repeat m: a\nscalar 0"),
]


def _at_zero(left: str, right: str) -> str:
    """The refutation at ``n = 0`` of a spider under the two endings."""
    counts = "count m, n" if "repeat" in left else "count n"
    pair = [parse_diagram(f"dim d\n{counts}\na = Z(1 -> 1, d)\n{t}") for t in (left, right)]
    point = decide_equal(pair[0], pair[1]).counterexample
    assert point is not None and point["n"] == 0
    return export_refutation(pair[0], pair[1], point)


@pytest.mark.parametrize(("left", "right"), ZERO)
def test_a_refutation_at_zero_does_not_assume_the_count_positive(left: str, right: str) -> None:
    source = _at_zero(left, right)
    assert "(n : ℕ)" in source and "(h_d : 0 < d)" in source
    assert "0 < n" not in source


def test_a_refutation_at_a_positive_count_covers_the_count_zero() -> None:
    left, right = (
        parse_diagram(f"dim d\ncount n\na = Z(1 -> 1, d)\nscalar {t}") for t in ("2^n", "1")
    )
    assert "(h_n : 0 < n)" not in export_refutation(left, right, {"d": 2, "n": 1})


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(("left", "right"), ZERO)
def test_lean_checks_a_refutation_at_zero(left: str, right: str, tmp_path: Path) -> None:
    ok, message = L.check(_at_zero(left, right), str(tmp_path / "zero.lean"))
    assert ok, message


HOSTILE = ["List", "N0", "h", "Nat", "rt", "D0", "h_d", "k", "main", "fun", "Equal", "table_n"]


def test_a_size_name_never_meets_a_name_of_the_export() -> None:
    names = [*HOSTILE, "d", "n2", "p_List", "x", "theta", "phi2", "table.n"]
    variables = [L.parameter_name(x) for x in names]
    assert variables == [
        *(f"p_{x}" for x in HOSTILE),
        "d",
        "n2",
        "p_p_List",
        *names[-4:-1],
        "table_n",
    ]
    left, right = (f"dim List\na = Z(1 -> 1, List)\n{t}" for t in ("", "scalar List"))
    source = export_refutation(parse_diagram(left), parse_diagram(right), {"List": 2})
    assert "(p_List : ℕ)" in source and "(List : ℕ)" not in source


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", [*HOSTILE, "i", "x1"])
def test_lean_checks_exports_over_a_hostile_size_name(name: str, tmp_path: Path) -> None:
    spider = f"dim {name}\na = Z(1 -> 1, {name})"
    pair = [parse_diagram(t) for t in (spider, f"{spider}\nscalar {name}")]
    refuted = export_refutation(pair[0], pair[1], {name: 2})
    ok, message = L.check(refuted, str(tmp_path / "refute.lean"))
    assert ok, message
    fused = f"{spider}\nb = Z(1 -> 1, {name})\nwire a.out0 -- b.in0"
    decided = [parse_diagram(fused), parse_diagram(spider)]
    proof = K.from_decision(decide_equal(decided[0], decided[1]), decided[0], decided[1])
    ok, message = L.check(K.lean(proof), str(tmp_path / "prove.lean"))
    assert ok, message


def _hidden_string(n: int) -> str:
    """The refutation of ``n`` controlled X gates on a phased X box with a wrong scalar."""
    nodes = ["h = X(0 -> 1, literal 2) phase {k: -k/2}", "h1 = F(literal 2)"]
    wires, ends = ["h.out0 -- h1.in0"], []
    last = "h1.out0"
    for i in range(n):
        nodes += [f"a{i} = X(0 -> 1, literal 2)", f"b{i} = F(literal 2)", f"c{i} = F(literal 2)"]
        nodes += [f"z{i} = Z(1 -> 2, literal 2)", f"x{i} = X(2 -> 1, literal 2)"]
        wires += [f"a{i}.out0 -- b{i}.in0", f"b{i}.out0 -- z{i}.in0", f"z{i}.out0 -- c{i}.in0"]
        wires += [f"{last} -- x{i}.in0", f"z{i}.out1 -- x{i}.in1"]
        ends.append(f"c{i}.out0")
        last = f"x{i}.out0"
    outs = f"outputs {', '.join([*ends, last])}"
    text = "; ".join([*nodes, f"wire {', '.join(wires)}", outs, "scalar -1/sqrt(2)"])
    right = [f"p{i} = X(0 -> 1, literal 2) phase {{k: -k/2}}" for i in range(n)]
    right += ["y = Z(0 -> 1, literal 2) phase {k: k/2}", f"scalar 1/sqrt(2)^{n + 1}"]
    left, other = parse_diagram(text), parse_diagram("; ".join(right))
    return export_refutation(left, other, {})


def _x_steps(monkeypatch: pytest.MonkeyPatch, work: int) -> str:
    """:func:`_hidden_string` by X steps on every X box, at most ``work`` in one run."""
    from archytaszx.semantics import lean_refute, lean_subst

    plain = lean_subst._sym_plan

    def wide(refuter: Any, net: Any, sigma: Any, *_: Any, **__: Any) -> Any:
        return plain(refuter, net, sigma, False, True, xwide=True)

    monkeypatch.setattr(lean_refute, "SYM_FIRST", 0)
    monkeypatch.setattr(lean_subst, "_sym_plan", wide)
    monkeypatch.setattr(lean_subst, "TREE_WORK", work)
    monkeypatch.setattr(lean_subst, "TREE_STEP", 100)
    return _hidden_string(3)


def test_an_empty_binding_list_is_the_empty_trie() -> None:
    from archytaszx.semantics.lean_subst import bt_text

    assert bt_text([]) == "BT.nil"
    assert bt_text([(0, ("c", 1))]).startswith("(BT.node (some ")


def test_a_long_run_is_cut_into_parts(monkeypatch: pytest.MonkeyPatch) -> None:
    whole = _x_steps(monkeypatch, 10**6)
    assert whole.count("sym_prunA") == 1 and "sym_prunS" not in whole
    assert "def N0run : List RSt := [.xa " in whole
    source = _x_steps(monkeypatch, 1500)
    assert source.count("sym_prunA") == 1 and source.count("sym_prunS") >= 1
    assert "def N0run : List RSt := [.zz " in source


def test_a_run_in_many_parts_is_elaborated_in_turn(monkeypatch: pytest.MonkeyPatch) -> None:
    option = "set_option Elab.async false"
    assert option not in _x_steps(monkeypatch, 10**6)
    source = _x_steps(monkeypatch, 300)
    assert source.count("sym_prunS ") >= L.IN_TURN_PARTS and option in source


@pytest.mark.slow
@needs_lean
def test_lean_checks_a_run_in_parts(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    passed, message = L.check(_x_steps(monkeypatch, 1500), str(tmp_path / "parts.lean"))
    assert passed, message


def _hidden_shift(d: int) -> tuple[Diagram, Diagram]:
    """The pairs ``(u, 2u)`` by F on a and b around a discarded ``a + 2b``, and ``(u, -2u)``."""
    x, f, g = f"X(0 -> 1, literal {d})", f"F(literal {d})", f"G(1 -> 0, literal {d})"
    z2, z3 = (f"Z(1 -> {k}, literal {d})" for k in (2, 3))
    ends = f"ma = {z2}; mb = {z2}; ga = {g}; gb = {g}"
    left = (
        f"a = {x}; fa = {f}; za = {z2}; b = {x}; fb = {f}; zb = {z3}; s = X(3 -> 1, literal {d}); "
        f"y = {g}; ha = {f}; hb = {f}; {ends}; wire a.out0 -- fa.in0, fa.out0 -- za.in0, "
        "b.out0 -- fb.in0, fb.out0 -- zb.in0, za.out0 -- s.in0, zb.out0 -- s.in1, "
        "zb.out1 -- s.in2, s.out0 -- y.in0, za.out1 -- ha.in0, ha.out0 -- ma.in0, "
        "zb.out2 -- hb.in0, hb.out0 -- mb.in0, ma.out1 -- ga.in0, mb.out1 -- gb.in0; "
        "outputs ma.out0, mb.out0"
    )
    right = (
        f"z = Z(0 -> 3, literal {d}); x = X(2 -> 1, literal {d}); f1 = {f}; f2 = {f}; {ends}; "
        "wire z.out0 -- ma.in0, z.out1 -- x.in0, z.out2 -- x.in1, x.out0 -- f1.in0, "
        "f1.out0 -- f2.in0, f2.out0 -- mb.in0, ma.out1 -- ga.in0, mb.out1 -- gb.in0; "
        "outputs ma.out0, mb.out0"
    )
    return parse_diagram(left), parse_diagram(right)


@pytest.mark.parametrize("d", [16, 62])
def test_even_dimensions_are_refuted_by_sums_alone(d: int) -> None:
    decision = decide_equal(*_hidden_shift(d))
    assert decision.verdict.value == "unequal"
    source = decision.refutation
    assert source is not None and len(source) < 100_000
    assert "elimC" not in source and ".ga " in source


def test_legs_of_a_spider_are_solved_as_a_congruence() -> None:
    from archytaszx.semantics.lean_net import LNet, LNode
    from archytaszx.semantics.lean_subst import State, _solve

    v = [("v", x) for x in range(3)]
    net = LNet((LNode("Z", (3, 4), (), 0, 0),), (), (0, 1, 2))
    twice = ("neg", ("mod", ("add", ("mul", 2, v[0]), v[1]), 6), 6)
    st = State([(3, twice), (4, ("neg", v[2], 6))], [0], [], 1)
    solved = [
        _solve(st, net, lambda _: 6, lambda _: 6, x, ("zz", 0, 3, 4), wide=wide)
        for x, wide in ((0, True), (1, True), (1, False))
    ]
    assert solved[0] is None and solved[2] is None
    assert solved[1] is not None

    def value(e: Any, at: tuple[int, ...]) -> int:
        if e[0] in "vc":
            return int(at[e[1]] if e[0] == "v" else e[1])
        if e[0] == "add":
            return value(e[1], at) + value(e[2], at)
        if e[0] == "mul":
            return int(e[1]) * value(e[2], at)
        a: int = value(e[1], at) % int(e[2])
        return a if e[0] == "mod" else (int(e[2]) - a) % int(e[2])

    for a in range(6):
        for c in range(6):
            assert value(solved[1], (a, 0, c)) == (c - 2 * a) % 6


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("d", [16, 62])
def test_lean_checks_even_dimensions(d: int, tmp_path: Path) -> None:
    source = decide_equal(*_hidden_shift(d)).refutation
    assert source is not None
    ok, message = L.check(source, str(tmp_path / "even.lean"))
    assert ok, message


BELL_REGISTER_ALTERED = """
dim d
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = Z(1 -> 2, d)
g4 = X(2 -> 1, d)
g5 = X(0 -> 1, literal 34) phase{k: -k/34}
g6 = X(0 -> 1, literal 34)
g7 = Z(1 -> 2, literal 34)
g8 = X(2 -> 1, literal 34)
g9 = Z(1 -> 1, literal 34) phase{33: 1/2}
g10 = Z(1 -> 2, literal 34)
g11 = X(2 -> 1, literal 34)
g12 = F(literal 34)
g13 = F(literal 34)
g14 = X(1 -> 0, literal 34)
g15 = X(1 -> 0, literal 34) phase{k: k/34}
wire g0.out0 -- g1.in0, g1.out0 -- g3.in0, g2.out0 -- g4.in0, g3.out1 -- g4.in1
wire g5.out0 -- g7.in0, g6.out0 -- g8.in0, g7.out1 -- g8.in1, g8.out0 -- g9.in0
wire g7.out0 -- g10.in0, g9.out0 -- g11.in0, g10.out1 -- g12.in0, g12.out0 -- g13.in0
wire g13.out0 -- g11.in1, g11.out0 -- g14.in0, g10.out0 -- g15.in0
repeat n: g0, g1, g2, g3, g4, g5, g7, g10, g12, g13, g15
outputs g3.out0, g4.out0
scalar 1/(34*d^(n/2))
"""

BELL_REGISTER = """
dim d
count n
repeat n: Z(0 -> 2, d)
scalar d^(-n/2)
"""


def _at_no_pairs() -> list[Diagram]:
    point = {"d": 1, "n": 0}
    texts = (BELL_REGISTER_ALTERED, BELL_REGISTER)
    return [instantiate(_expanded(parse_dsl(t), point, {"n"}), {"d": 1}) for t in texts]


def test_sides_equal_modulo_the_first_prime_stay_equal_modulo_the_next() -> None:
    left, right = _at_no_pairs()
    with pytest.raises(L.NetUnsupported, match="agree mod p"):
        _Refuter(left, right, {}, None).run("main")
    with pytest.raises(L.NetUnsupported):
        export_refutation(left, right, {})
    assert differ_at(left, right, ()) is None


def test_the_recheck_keeps_its_own_sums() -> None:
    left, right = _at_no_pairs()
    found, fresh = (_Refuter(left, right, {}, None) for _ in range(2))
    with pytest.raises(L.NetUnsupported):
        found.run("main")
    fresh.setup_env()
    fresh.choose_m()
    fresh.p, fresh.w = found.p, found.w
    assert found.__dict__["_rsum"]
    fresh.share_node_res(found)
    assert fresh.__dict__["_node_res"] is found.__dict__["_node_res"]
    assert not fresh.__dict__.get("_rsum")


def test_a_difference_is_named_at_the_index_where_it_is() -> None:
    left = parse_diagram("a = Z(1 -> 1, literal 3)")
    right = parse_diagram("a = Z(1 -> 1, literal 3) phase {2: 1/2}")
    assert differ_at(left, right, (2, 2)) == (2, 2)
    assert differ_at(left, right, (1, 1)) == (2, 2)


@pytest.mark.slow
def test_a_sign_in_the_count_modulo_34_is_refuted_at_33_pairs() -> None:
    decision = decide_equal(parse_dsl(BELL_REGISTER_ALTERED), parse_dsl(BELL_REGISTER))
    assert decision.verdict is EqualityVerdict.UNEQUAL
    assert dict(decision.counterexample or {}) == {"d": 1, "n": 33}
    assert decision.refutation is not None
    assert "the families instantiated at n = 33" in decision.refutation


def test_a_root_of_a_rational_square_is_inverted_by_its_conjugate() -> None:
    d = parse_diagram("a = Z(1 -> 1, literal 5) phase{1: 1/5}")
    r = _Refuter(d, parse_diagram("a = Z(1 -> 1, literal 5)"), {}, None)
    r.M = 5
    z = r.phi().gen
    gauss = sp.Poly(1 + 2 * z + 2 * z**4, z, domain="QQ").rem(r.phi())
    for f in (gauss, sp.Poly(2 + z, z, domain="QQ")):
        assert (f * r.inverse(f)).rem(r.phi()) == sp.Poly(1, z, domain="QQ")


def test_a_pinned_node_in_a_wide_order_has_no_vector() -> None:
    d = parse_diagram("a = Z(0 -> 1, literal 300) phase{k: k/300}")
    r = _Refuter(d, parse_diagram("a = Z(0 -> 1, literal 300)"), {}, None)
    r.setup_env()
    r.choose_m()
    r.M = 300**3
    r.p, r.w = next(iter(_primes(r.M)))
    assert r.v_tables(r.a.net, [((), [1])], [None]) == [".raw"]
    assert str(r.v_tables(r.a.net, [((0,), [1] * 300)], [None])[0]).startswith("(.z ")


def test_phase_free_x_nodes_are_summed_by_steps() -> None:
    text = "a = X(0 -> 1, literal 101)\nb = X(2 -> 1, literal 101)\nc = Z(0 -> 1, literal 101)"
    wires = "\nwire a.out0 -- b.in0, c.out0 -- b.in1\noutputs b.out0"
    left = parse_diagram(text + wires)
    right = parse_diagram(text + " phase{k: k/101}" + wires)
    source = decide_equal(left, right).refutation
    assert source is not None
    assert "RT.unpk" not in source


def test_the_plan_with_less_table_work_is_taken(monkeypatch: pytest.MonkeyPatch) -> None:
    text = "a = X(0 -> 1, literal 101)\nb = X(2 -> 1, literal 101)\nc = Z(0 -> 1, literal 101)"
    wires = "\nwire a.out0 -- b.in0, c.out0 -- b.in1\noutputs b.out0"
    left = parse_diagram(text + wires)
    right = parse_diagram(text + " phase{k: k/101}" + wires)
    work: list[int] = []
    real = lean_subst._table_work

    def recorded(refuter: object, plan: lean_subst.Plan) -> int:
        work.append(real(refuter, plan))
        return work[-1]

    monkeypatch.setattr(lean_subst, "_table_work", recorded)
    assert decide_equal(left, right).refutation is not None
    assert work[1] < lean_subst.TABLE_WORK_MIN < work[0]


def _steps_pair() -> tuple[Diagram, Diagram]:
    """Two networks whose first substitution plan has work above `TABLE_WORK_MIN`."""
    text = "a = X(0 -> 1, literal 101)\nb = X(2 -> 1, literal 101)\nc = Z(0 -> 1, literal 101)"
    wires = "\nwire a.out0 -- b.in0, c.out0 -- b.in1\noutputs b.out0"
    return parse_diagram(text + wires), parse_diagram(text + " phase{k: k/101}" + wires)


def test_a_longer_plan_with_less_table_work_is_not_taken(monkeypatch: pytest.MonkeyPatch) -> None:
    pair = _steps_pair()
    short = decide_equal(*pair).refutation
    monkeypatch.setattr(lean_subst, "TABLE_WORK_MIN", 1 << 60)
    first = decide_equal(*pair).refutation
    monkeypatch.undo()
    assert short is not None and first is not None and len(short) < len(first)
    sizes = itertools.count()
    monkeypatch.setattr(lean_subst, "_text_length", lambda *_: next(sizes))
    assert decide_equal(*pair).refutation == first


def test_a_second_plan_is_taken_when_the_first_does_not_build(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    real = lean_subst._capped_plan

    def capped(refuter: Any, net: LNet, sigma: dict[int, int]) -> lean_subst.Plan:
        if "_sq_cap" not in refuter.__dict__:
            raise L.NetUnsupported("too large")
        return real(refuter, net, sigma)

    monkeypatch.setattr(lean_subst, "_capped_plan", capped)
    monkeypatch.setattr(lean_subst, "TEXT_ENTRIES", -1)
    monkeypatch.setattr(lean_subst, "TABLE_WORK_MIN", 0)
    assert "theorem" in _Refuter(*_steps_pair(), {}, None).run("main")


def test_the_length_of_a_plan_leaves_the_plan_as_it_is(monkeypatch: pytest.MonkeyPatch) -> None:
    real = lean_subst.sym_decls
    kept: list[lean_subst.Plan] = []

    def written(
        refuter: Any, tag: str, net: LNet, plan: lean_subst.Plan, env: str, unbnd: str
    ) -> tuple[list[str], str]:
        out = real(refuter, tag, net, plan, env, unbnd)
        if (env, unbnd) == ("E", "N0U"):
            kept.append(plan)
            for part in (plan.states, plan.steps, plan.frees):
                part.clear()
        return out

    monkeypatch.setattr(lean_subst, "sym_decls", written)
    assert "theorem" in _Refuter(*_steps_pair(), {}, None).run("main")
    assert len(kept) >= 2


def test_a_recheck_writes_no_plan(monkeypatch: pytest.MonkeyPatch) -> None:
    pair = _steps_pair()
    refuter = _Refuter(*pair, {}, None)
    source = refuter.run("main")
    monkeypatch.setattr(lean_subst, "_text_length", lambda *_: pytest.fail("a plan is written"))
    assert checked_residue(source, *pair, {}, None, refuter) == source


def test_a_second_plan_is_compared_with_the_routes_of_the_first(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    runs: list[tuple[bool, int]] = []
    real = _Refuter.run

    def recorded(self: _Refuter, name: str) -> str:
        src = real(self, name)
        runs.append((self.summed_at is not None, len(src)))
        return src

    monkeypatch.setattr(_Refuter, "run", recorded)
    monkeypatch.setattr(lean_refute, "SUMMED_ENTRIES", 100)
    refuter = _Refuter(*_steps_pair(), {}, None)
    real(refuter, "main")
    first = refuter.__dict__["_other_entries"]
    assert refuter.__dict__.get("_res_entries", 0) <= 100 < first
    assert decide_equal(*_steps_pair()).refutation is not None
    assert {summed for summed, _ in runs} == {False, True}


def _split_leaves(monkeypatch: pytest.MonkeyPatch) -> str:
    """A refutation with every leaf table over a label checked in parts of two entries."""
    monkeypatch.setattr(lean_refute, "SYM_FIRST", 0)
    monkeypatch.setattr(lean_subst, "_tree_runs", lambda *_: None)
    monkeypatch.setattr(lean_subst, "LEAF_SPLIT_MIN", 1)
    monkeypatch.setattr(lean_subst, "LEAF_CHUNK", 2)
    return _refutation("contracted")


def test_a_large_leaf_table_is_checked_in_parts(monkeypatch: pytest.MonkeyPatch) -> None:
    source = _split_leaves(monkeypatch)
    assert "leafS_chunks " in source
    assert "(leafC " in source


@pytest.mark.slow
@needs_lean
def test_lean_checks_a_leaf_table_in_parts(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    passed, message = L.check(_split_leaves(monkeypatch), str(tmp_path / "parts.lean"))
    assert passed, message


def test_a_zero_phase_is_scanned_once() -> None:
    class Phases:
        M = 5
        reads = 0

        def P(self, ph: int, k: int) -> tuple[int, tuple[int, ...]]:
            self.reads += 1
            return (int(ph == 2 and k == 3), ())

    r = Phases()
    assert [_silent(r, ph, 4) for ph in (0, 1, 1, 2, 2)] == [True, True, True, False, False]
    assert r.reads == 8


def test_a_packed_elimination_counts_at_the_length_of_its_chunks() -> None:
    from archytaszx.semantics import lean_refute

    with lean_refute._own_packs():
        lean_refute.PACK_SHORTER.get()["theorem a"] = 7
        assert lean_refute._plain_length("theorem a : p") == len("theorem a : p") + 7
        assert lean_refute._plain_length("theorem b : p") == len("theorem b : p")
    assert not lean_refute.PACK_SHORTER.get()


def test_the_choice_between_refutations_reads_the_plain_length(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from archytaszx.semantics import lean_refute

    sizes: list[tuple[int, int]] = []
    real = lean_refute._plain_length

    def recorded(src: str) -> int:
        sizes.append((len(src), real(src)))
        return sizes[-1][1]

    monkeypatch.setattr(lean_refute, "_plain_length", recorded)
    source = _packed(monkeypatch, 1 << 16)
    assert "elimR_packs " in source
    assert sizes and all(plain >= size for size, plain in sizes)
