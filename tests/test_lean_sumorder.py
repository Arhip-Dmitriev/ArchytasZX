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
"""Refutations through path sums whose entries need a root of unity of large order."""

from __future__ import annotations

import os
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.pathsum import Cyclo
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_sumrefute
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_scalar import Om
from archytaszx.semantics.lean_sumorder import own_orders, row_value, sparse_prime, sparse_rows

Z2 = "Z(1 -> 1, literal 2)"
F2 = "F(literal 2)"
QUARTER = (
    f"a = {F2}; b = {Z2} phase{{1: 1/4}}; c = {F2}; wire a.out0 -- b.in0; wire b.out0 -- c.in0"
)
CASES: dict[str, tuple[str, str, tuple[int, ...]]] = {
    "one_power": (f"a = {Z2} phase{{1: 1/4096}}", f"a = {Z2}", (1, 1)),
    "smaller_order": (QUARTER, f"a = {Z2}; scalar (-1)^(1/2048)", (0, 0)),
    "large_n": (f"a = {Z2} phase{{1: 1/{2**40}}}", f"a = {Z2}", (1, 1)),
}


def _source(name: str) -> str:
    left, right, index = CASES[name]
    return lean_sumrefute.export_sum_refutation(
        parse_diagram(left), parse_diagram(right), index=index
    )


def _zero_side() -> str:
    """A refutation whose left side is 0 and written without its terms."""
    left = parse_diagram(QUARTER + f"; z = {Z2}")
    right = parse_diagram(f"a = {Z2}; z = X(1 -> 1, literal 2) phase{{1: 1/2}}")
    return lean_sumrefute.export_sum_refutation(left, right, index=(0, 0, 0, 1))


@pytest.mark.parametrize("name", list(CASES))
def test_only_the_powers_that_occur_are_written(name: str) -> None:
    source = _source(name)
    assert "refine refute_resT σ0" in source
    assert len(source) < 12000
    assert K.diagram_level(source)


def test_a_large_prime_is_proved_by_its_primitive_root() -> None:
    assert "by norm_num⟩" in _source("one_power")
    source = _source("large_n")
    assert "⟨prime_lucas 6597069766657 5 " in source
    assert "import ArchytasZX.RefuteSym" in source


def test_an_order_above_64_bits_takes_the_wide_lemmas() -> None:
    source = lean_sumrefute.export_sum_refutation(
        parse_diagram(f"a = {Z2} phase{{1: 1/{2**70}}}"), parse_diagram(f"a = {Z2}"), index=(1, 1)
    )
    assert "prime_lucasB " in source
    assert "prim_ofB 71 " in source


def test_a_root_of_a_smaller_order_becomes_a_power() -> None:
    assert "om_sub 4096 4 1024" in _source("smaller_order")


def test_a_zero_side_with_many_variables_has_no_terms(monkeypatch: pytest.MonkeyPatch) -> None:
    assert "side_zero" not in _zero_side()
    monkeypatch.setattr(lean_sumrefute, "LEFT_BITS", 0)
    source = _zero_side()
    assert "import ArchytasZX.PathSumZero" in source
    assert "side_zero" in source


def test_a_nonzero_side_with_many_variables_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = (parse_diagram(t) for t in (QUARTER.replace("1/4", "5/6"), f"a = {Z2}"))
    monkeypatch.setattr(lean_sumrefute, "LEFT_BITS", 0)
    with pytest.raises(NetUnsupported, match="variables"):
        lean_sumrefute.export_sum_refutation(left, right, index=(0, 0))


def test_the_rows_are_the_scaled_values() -> None:
    m = 4096
    values = [Cyclo(8, {1: Fraction(1, 2), 5: Fraction(1, 6)}), Cyclo(m, {3: Fraction(2, 3)})]
    scale, rows = sparse_rows(values, m)
    assert (scale, rows) == (Fraction(3), [[(1, 512)], [(2, 3)]])
    assert row_value(rows[0], m) == Om(sp.Integer(8))
    with pytest.raises(NetUnsupported, match="zero"):
        sparse_rows([Cyclo(1, {}), Cyclo(1, {})], m)


def test_the_residues_differ_or_there_is_no_prime() -> None:
    p, w, res = sparse_prime([[(1, 1)], [(1, 0)]], ([(1, 0)], [(1, 0)]), 2048)
    assert pow(w, 2048, p) == 1 != pow(w, 1024, p)
    assert res == [1, 1]
    with pytest.raises(NetUnsupported, match="agree"):
        sparse_prime([[(1, 1)], [(1, 1)]], ([(1, 0)], [(1, 0)]), 2048)


def test_a_power_is_written_over_the_root_of_its_order() -> None:
    w = Om(sp.Integer(2**17))
    assert own_orders(3 * w ** (2**14)) == 3 * Om(sp.Integer(8))
    assert own_orders(w**3) == w**3


@pytest.mark.slow
@pytest.mark.skipif(
    not os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib")),
    reason="the Lean project has no Mathlib",
)
@pytest.mark.parametrize("name", [*CASES, "zero_side"])
def test_lean_checks_the_refutation(
    name: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    if name == "zero_side":
        monkeypatch.setattr(lean_sumrefute, "LEFT_BITS", 0)
    source = _source(name) if name in CASES else _zero_side()
    ok, message = L.check(source, str(tmp_path / f"{name}.lean"))
    assert ok, message
