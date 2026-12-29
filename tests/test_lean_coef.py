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

"""Coefficient identities of spiders at a symbolic dimension (lean_coef): the exports of fused
weight and phase rules checked by Lean, an altered weight refused, unprovable divisors refused."""

from __future__ import annotations

import os
import re

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import INDEX, Phase, PhaseVector
from archytaszx.repl.parser import parse_diagram, parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_coef import K
from archytaszx.semantics.lean_net import check as lean_check
from archytaszx.semantics.lean_net import lean_project
from archytaszx.semantics.lean_scalar import Range, Scalars, ScalarUnsupported

D = sp.Symbol("d", integer=True, positive=True)

FUSED = {
    "rule": (
        "phase {k: k/d} weight{k: 1/(k+1)}",
        "phase {k: k/d} weight{k: 1/(k+1)}",
        "phase {k: 2*k/d} weight{k: 1/(k+1)^2}",
    ),
    "difference": ("weight{k: d-k}", "weight{k: 1/(d-k)}", ""),
    "powers": ("weight{k: 12^k}", "weight{k: 1/18^k}", "weight{k: (2/3)^k}"),
    "root": ("weight{k: 1/sqrt(k+1)}", "weight{k: 1/sqrt(k+1)}", "weight{k: 1/(k+1)}"),
    "entries": (
        "phase {k: k/d, 1: 1/3} weight{k: 1/(k+2)}",
        "phase {k: k/d} weight{k: k+2, 3: 7}",
        "phase {k: 2*k/d, 1: 1/3} weight{3: 7/5}",
    ),
    "phases": ("phase {k: k/(k+1)}", "phase {k: k/(k+1)}", "phase {k: 2*k/(k+1)}"),
    "triangle": (
        "phase {k: k*(k+1)/4} weight{k: k+1}",
        "phase {k: k*(k+1)/4} weight{k: 1/(k+1)}",
        "",
    ),
    "halves": ("phase {k: k/2} weight{k: 2}", "phase {k: k^2/2}", "weight{k: 2}"),
    "sum": ("weight{k: 1/(k+1)+1/(k+2)}", "weight{k: (k+1)*(k+2)}", "weight{k: 2*k+3}"),
    "excluded": ("weight{1: 1/(d-3)}", "weight{1: d-3}", ""),
    "free": ("weight{k: 1/(k+a)}", "weight{k: 1/(k+a)}", "weight{k: 1/(k+a)^2}"),
    "cubic": ("phase {k: k^3/6} weight{k: k}", "phase {k: -k/6}", "weight{k: k}"),
}


def _source(first: str, second: str, fused: str, kind: str = "Z") -> str:
    a = f"v = {kind}(1 -> 1, d) {fused}"
    b = f"v = {kind}(1 -> 1, d) {first}; w = {kind}(1 -> 1, d) {second}; wire v.out0 -- w.in0"
    found = decide_equal(parse_diagram(a), parse_diagram(b))
    assert isinstance(found.proof, kernel.Theorem)
    return kernel.lean(found.proof)


def _scalars() -> Scalars:
    sc = Scalars(nat=str, other=lambda s: (str(s), "ℂ"), positive=lambda _: "(by omega)")
    sc.nats |= {"d", K.name}
    return sc


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_the_fused_rules_and_refuses_an_altered_weight(tmp_path: object) -> None:
    sources = {name: _source(*texts) for name, texts in FUSED.items()}
    sources["pink"] = _source(*FUSED["rule"], kind="X")
    for name, source in sources.items():
        ok, output = lean_check(source, f"{tmp_path}/{name}.lean")
        assert ok and "error" not in output and "sorry" not in output, (name, output)
    bad = re.sub(r"\(\(1 \+ \(k : ℂ\)\)\)⁻¹", "((2 + (k : ℂ)))⁻¹", sources["rule"])
    assert bad != sources["rule"]
    ok, _ = lean_check(bad, f"{tmp_path}/bad.lean")
    assert not ok


def test_fusion_drops_only_the_whole_part_of_a_phase_rule() -> None:
    k, dim = INDEX, Dim.symbol("d")
    for first, second, left in (
        (k * (k + 1) / 4, k * (k + 1) / 4, 0),
        (k * (k - 1) / 2, k / D, k / D),
        (k**3 / 6, -k / 6, 0),
        (k**2 / 4, k**2 / 4, k**2 / 2),
        (k / 2, k / (k + 1), k / 2 + k / (k + 1)),
    ):
        fused = PhaseVector(dim, rule=Phase(first)) + PhaseVector(dim, rule=Phase(second))
        turns = fused.stored_rule.to_sympy_turns() if fused.stored_rule is not None else 0
        assert sp.simplify(turns - left) == 0, (first, second, turns)


@pytest.mark.parametrize("turns", ["k*n/2", "k*n^2/2", "k*n*m/2"])
def test_no_step_is_stated_over_every_real_value_of_a_count(turns: str) -> None:
    head = "dim d\ncount n\ncount m\n" if "m" in turns else "dim d\ncount n\n"
    z = "Z(1 -> 1, d) phase{k: "
    twice = parse_dsl(f"{head}a = {z}{turns}}}\nb = {z}{turns}}}\nwire a.out0 -- b.in0")
    found = decide_equal(twice, parse_dsl(f"{head}a = {z}0}}"))
    assert isinstance(found.proof, kernel.Theorem)
    source = kernel.lean(found.proof)
    assert "(n : ℝ)" not in source and "axiom unproved_" not in source


def test_a_divisor_that_may_be_0_is_a_hypothesis() -> None:
    source = _source(*FUSED["excluded"])
    assert "\naxiom " not in source and "(h_def0 : d ≠ 3)" in source


def test_a_divisor_is_nonzero_on_the_range_of_the_index() -> None:
    sc = _scalars()
    with Range(sc, K, D, None):
        for good in (K + 1, D - K, D + K - 1, 2 * K - 1, K**2 + K + 1, -K - D, K / 2 + 1):
            assert "positivity" in sc.nonzero(good)
        for bad in (K - 2, D - 2, D - K - 1, 2 * K - D, K + sp.Symbol("a")):
            with pytest.raises(ScalarUnsupported):
                sc.nonzero(bad)
    with Range(sc, K, D, 3):
        assert "positivity" in sc.nonzero(D - 2)
        with pytest.raises(ScalarUnsupported):
            sc.nonzero(D - 4)
