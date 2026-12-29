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

"""Refutations through both reduced path sums."""

from __future__ import annotations

import os
from pathlib import Path
from types import SimpleNamespace
from typing import Any, cast

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_pathsum as lp
from archytaszx.semantics import lean_refute, lean_sumrefute
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_sumrefute import SUM_LINE, export_sum_refutation


def _line(*nodes: str) -> str:
    """The nodes in a row on qubits, the first one's input and the last one's output open."""
    parts = [f"a{i} = {node}" for i, node in enumerate(nodes)]
    return "; ".join(parts + [f"wire a{i}.out0 -- a{i + 1}.in0" for i in range(len(nodes) - 1)])


Z2 = "Z(1 -> 1, literal 2)"
X2 = "X(1 -> 1, literal 2)"
F2 = "F(literal 2)"
CASES: dict[str, tuple[str, str]] = {
    "global_phase": (_line(F2, F2) + "; scalar (-1)^(2/7)", _line(Z2)),
    "gate_phase": (
        _line(F2, Z2 + " phase{1: 5/6}", F2),
        _line(F2, Z2 + " phase{1: 1/2}", F2),
    ),
    "odd_root": (_line(F2), _line(Z2) + "; scalar 1/2"),
    "two_bits": (
        "a = Z(1 -> 1, literal 4) phase{1: 1/8}",
        "a = F(literal 4); b = F(literal 4); wire a.out0 -- b.in0",
    ),
    "pins": (
        "a = Z(0 -> 2, literal 4); b = Z(1 -> 1, literal 4) phase{1: 1/2}; wire a.out0 -- b.in0",
        "a = Z(0 -> 2, literal 4)",
    ),
    "flip": (_line(X2 + " phase{1: 1/2}", F2), _line(F2)),
}


INDEX = {"gate_phase": (0, 0)}
"""The boundary value of a case whose sums keep a path variable."""


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


def _source(name: str) -> str:
    left, right = (parse_diagram(text) for text in CASES[name])
    return export_sum_refutation(left, right, index=INDEX.get(name))


@pytest.mark.parametrize("name", list(CASES))
def test_a_pair_is_refuted_at_one_boundary_value(name: str) -> None:
    source = _source(name)
    assert SUM_LINE in source
    assert "refine refute_res σ0" in source
    assert "theorem main_diagrams : ¬ DEqual E" in source
    assert K.diagram_level(source)


def test_a_leftover_variable_gives_two_terms() -> None:
    assert "def TL : Terms := [(1, " in _source("gate_phase")
    assert _source("gate_phase").split("def TL : Terms := ")[1].split("\n")[0].count("[]") == 2


def test_the_pins_come_before_the_boundary_value() -> None:
    source = _source("pins")
    assert ".pin [[0]]" in source.split("def stepsPL")[1].split("\n")[0]
    assert ".pin" not in source.split("def stepsL")[1].split("\n")[0]
    assert "(fixS [0, 1, 2, 3] [0, 2] preL)" in source


@pytest.mark.parametrize(
    ("poly", "legs", "plain"),
    [("[]", "[0, 1]", True), ("[([5], 4)]", "[0, 1]", False), ("[]", "[0, 1, 2]", False)],
)
def test_a_plain_round_needs_two_half_products(poly: str, legs: str, plain: bool) -> None:
    side = SimpleNamespace(
        rows=[f"⟨.X, {legs}, [], 1, 0, [5], {poly}⟩"],
        table="(.node .leaf 7 1 1 .leaf)",
        dig={0: [0], 1: [7], 2: [2]},
    )
    assert lp._plain_round(cast(Any, side), [5], 8) == plain
    assert not lp._plain_round(cast(Any, side), [1], 8)


def test_a_long_power_of_the_root_is_halved() -> None:
    from archytaszx.semantics.lean_pathsum import _scalars
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt
    from archytaszx.semantics.lean_sumrefute import HALVES, _key_lines

    root, w = Inv(Rt(sp.Integer(2))), Om(sp.Integer(8))
    long = _key_lines(_scalars(), sp.Integer(2) ** 3000 * root**6001 * w, root * w)
    assert "half_pow 3000 1" in "".join(long)
    assert sum(map(len, long)) < 9000
    short = _key_lines(_scalars(), 2 * root ** (HALVES - 1), 2 * root ** (HALVES - 1))
    assert "half_pow" not in "".join(short)


def test_a_large_pair_takes_the_path_sums_first(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = (parse_diagram(text) for text in CASES["global_phase"])
    monkeypatch.setattr(lean_refute, "SUM_NODES", 1)
    assert SUM_LINE in lean_refute.export_refutation(left, right, {})


def test_a_residual_sum_is_not_evaluated_for_a_boundary_value() -> None:
    left, right = (parse_diagram(text) for text in CASES["gate_phase"])
    with pytest.raises(NetUnsupported, match="no boundary value"):
        export_sum_refutation(left, right)


def test_equal_diagrams_and_agreeing_entries_are_refused() -> None:
    left, right = (parse_diagram(t) for t in (_line(F2, F2), _line(Z2)))
    with pytest.raises(NetUnsupported, match="no boundary value"):
        export_sum_refutation(left, right)
    with pytest.raises(NetUnsupported, match="agree"):
        export_sum_refutation(left, right, index=(0, 0))


@pytest.mark.parametrize("name", list(CASES))
def test_a_large_pair_lists_its_nodes(name: str, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lean_sumrefute, "LIST_NODES", 1)
    source = _source(name)
    assert "NS.node" in source and "theorem ndL0" not in source
    assert K.diagram_level(source)


def test_a_round_is_read_off_one_sort_in_a_large_pair() -> None:
    for large, word in ((False, "hhsS"), (True, "hhsF")):
        net = SimpleNamespace(
            batch=[([2, 3], [(4, 0)])], truth=None, table="", steps=[".norm"], summed_at_once=2
        )
        lines, data, rewrites = lp._batched("L", cast(Any, net), 8, large)
        assert any(word in line for line in lines) and data.startswith("tied") == large
        assert any(".of_masks" in line for line in lines) == large
        assert any(("hhsF_sound" if large else "hhs_sound") in line for line in rewrites + lines)


def test_an_odd_dimension_is_refused() -> None:
    left, right = (parse_diagram(f"a = {k}(0 -> 1, literal 3)") for k in "ZX")
    with pytest.raises(NetUnsupported):
        export_sum_refutation(left, right)


def test_large_tables_take_the_path_sums(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = (parse_diagram(text) for text in CASES["global_phase"])
    assert SUM_LINE not in lean_refute.export_refutation(left, right, {})
    monkeypatch.setattr(lean_refute, "SUM_MIN", -1)
    assert SUM_LINE not in lean_refute.export_refutation(left, right, {})
    monkeypatch.setattr(lean_refute, "OTHER_TEXT", 0)
    assert SUM_LINE in lean_refute.export_refutation(left, right, {})


def test_a_short_refutation_without_sums_is_kept(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = (parse_diagram(text) for text in CASES["flip"])
    monkeypatch.setattr(lean_refute, "RESIDUE_BUDGET", -1)
    assert SUM_LINE not in lean_refute.export_refutation(left, right, {})
    monkeypatch.setattr(lean_refute, "OTHER_TEXT", 0)
    assert SUM_LINE in lean_refute.export_refutation(left, right, {})
    monkeypatch.setattr(lean_refute, "OTHER_TEXT", 300_000)
    monkeypatch.setattr(lean_refute, "SUM_TEXT", 0)
    assert SUM_LINE in lean_refute.export_refutation(left, right, {})


@pytest.mark.slow
@pytest.mark.skipif(not _mathlib(), reason="the Lean project has no Mathlib")
@pytest.mark.parametrize("nodes", [1, 400])
@pytest.mark.parametrize("name", list(CASES))
def test_lean_checks_the_refutation(
    name: str, nodes: int, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_sumrefute, "LIST_NODES", nodes)
    source = _source(name)
    ok, message = L.check(source, str(tmp_path / f"{name}.lean"))
    assert ok, message
    wrong = source.replace("¬ Equal E", "Equal E").replace("¬ DEqual E", "DEqual E")
    assert not L.check(wrong, str(tmp_path / f"{name}_wrong.lean"))[0]
