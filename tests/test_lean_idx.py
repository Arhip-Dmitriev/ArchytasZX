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
"""Boxed diagrams written as ``IDiagram`` templates, and the Lean export of the equations proved
over them; altered circuits and scalars refused."""

from __future__ import annotations

import dataclasses
import os
import re

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_idx, lean_idx_family
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_net import check, lean_project

TEXTS = {eq.ns: eq.texts for eq in lean_idx_family.EQUATIONS}
WALK, WALK_SHIFT = TEXTS["FamWalk"]
GHZ, GHZ_SPIDER = ("dim d" + text for text in TEXTS["FamGhz"])
SIDES: dict[str, tuple[str, str, int]] = {
    "walk": (WALK + "scalar 2^n\n", WALK_SHIFT + "scalar 2\n", 1),
    "ghz": (GHZ + "scalar 1/sqrt(d)\n", GHZ_SPIDER + "scalar d^(-1/2)\n", 0),
}
"""Both sides of each equation and its least count."""

Change = tuple[str, str] | None

ALTERED: dict[str, tuple[str, Change, Change]] = {
    "no scalar on the left": ("walk", ("scalar 2^n\n", ""), None),
    "scalar 2^(n+1) on the left": ("walk", ("scalar 2^n\n", "scalar 2^(n + 1)\n"), None),
    "no scalar on the right": ("walk", None, ("scalar 2\n", "")),
    "scalar -2 on the right": ("walk", None, ("scalar 2\n", "scalar -2\n")),
    "a scalar in every copy": ("walk", ("g13, g14\n", "g13, g14\ncopy scalar C0: 2\n"), None),
    "triangle for its inverse": ("walk", ("g4 = Ti", "g4 = T"), None),
    "inverse for the triangle": ("walk", ("g15 = T(", "g15 = Ti("), None),
    "minus 1 for both coins": ("walk", (" phase{1: 1/2}", ""), None),
    "carry from the later digits": (
        "walk",
        ("left P0: g1.out1\nright P0: g3.in0", "left P0: g3.in0\nright P0: g1.out1"),
        None,
    ),
    "no gate on the coin": ("walk", ("g0 = F(literal 2)", "g0 = Z(1 -> 1, literal 2)"), None),
    "register shifted back": ("walk", None, ("{k: k/2^n}", "{k: -k/2^n}")),
    "no scalar on the tree": ("ghz", ("scalar 1/sqrt(d)\n", ""), None),
    "scalar 1/d on the tree": ("ghz", ("1/sqrt(d)", "1/d"), None),
    "no scalar on the spider": ("ghz", None, ("scalar d^(-1/2)\n", "")),
    "scalar sqrt(d) on the spider": ("ghz", None, ("d^(-1/2)", "d^(1/2)")),
    "a scalar in every tree copy": ("ghz", ("g3, g4\n", "g3, g4\ncopy scalar C0: 2\n"), None),
    "no gate at the root": ("ghz", ("g1 = F(d)", "g1 = Z(1 -> 1, d)"), None),
    "a phase on the new wires": (
        "ghz",
        ("g2 = X(0 -> 1, d)", "g2 = X(0 -> 1, d) phase{1: 1/2}"),
        None,
    ),
    "Z for X": ("ghz", ("g4 = X", "g4 = Z"), None),
    "children in the other order": (
        "ghz",
        (
            "g3.out0, g4.out0\noutputs g3.out0, g4.out0",
            "g4.out0, g3.out0\noutputs g4.out0, g3.out0",
        ),
        None,
    ),
    "one level more": ("ghz", ("repeat n as", "repeat n + 1 as"), None),
    "2^(n+1) legs": ("ghz", None, ("repeat 2^n", "repeat 2^(n + 1)")),
    "2 n legs": ("ghz", None, ("repeat 2^n", "repeat 2*n")),
    "a phase on the spider": ("ghz", None, ("Z(0 -> 1, d)", "Z(0 -> 1, d) phase{1: 1/2}")),
    "register shifted by 2": ("walk", None, ("{k: k/2^n}", "{k: 2*k/2^n}")),
}
"""An equation and the text replaced on each side."""

CHAIN = """
count n
a = Z(1 -> 2, literal 3)
b = X(2 -> 1, literal 3)
e = Z(0 -> 1, literal 3)
f = Z(1 -> 0, literal 3)
wire a.out1 -- b.in0, e.out0 -- b.in1, b.out0 -- f.in0
repeat n as C index m: a, b
chain C: b.out0 -> b.in1
inputs a.in0
outputs a.out0
"""

REFUSED = {
    "a phase that reads the copy index": CHAIN.replace(
        "b = X(2 -> 1, literal 3)", "b = X(2 -> 1, literal 3) phase{1: m/5}"
    ),
    "a second count": CHAIN.replace("count n", "count n, k").replace(
        "repeat n as C index m: a, b", "repeat n as C index m: a, b\nrepeat k as K: e"
    ),
}


def _templates(text: str) -> tuple[lean_idx.Templates, int]:
    [out], low = lean_idx.templates([parse_dsl(text)], "n", sp.Integer(3))
    return out, low


def _export(left: str, right: str, floor: int, count: str = "n") -> str | None:
    return lean_idx_family.export_index(parse_dsl(left), parse_dsl(right), (count,), "main", floor)


def test_a_chain_has_one_wire_template_between_neighbours() -> None:
    out, _ = _templates(CHAIN)
    assert len(out.nodes) == 4
    text = out.text()
    assert text.count("next") == 1 and "upto (n - 1)" in text


@pytest.mark.parametrize("part", ["nodes", "wires", "outs", "ins"])
def test_the_comparison_finds_a_lost_template(part: str) -> None:
    out, low = _templates(CHAIN)
    counts = range(low, low + lean_idx.CHECKED)
    d, base = parse_dsl(CHAIN), sp.Integer(3)
    lean_idx.checked(d, out, "n", base, counts)
    wrong = dataclasses.replace(out, **{part: getattr(out, part)[:-1]})
    with pytest.raises(Exception):  # noqa: B017
        lean_idx.checked(d, wrong, "n", base, counts)


def test_the_comparison_finds_another_diagram() -> None:
    out, low = _templates(CHAIN)
    other = parse_dsl(CHAIN.replace("b = X(", "b = Z("))
    with pytest.raises(lean_idx.IdxUnsupported):
        lean_idx.checked(other, out, "n", sp.Integer(3), range(low, low + lean_idx.CHECKED))


@pytest.mark.parametrize("name", sorted(REFUSED))
def test_a_form_without_a_template_is_refused(name: str) -> None:
    with pytest.raises(lean_idx.IdxUnsupported):
        _templates(REFUSED[name])


@pytest.mark.parametrize("name", sorted(SIDES))
def test_an_equation_is_exported_in_both_orders_with_both_scalars(name: str) -> None:
    left, right, low = SIDES[name]
    source, back = _export(left, right, low), _export(right, left, low)
    [eq] = [e for e in lean_idx_family.EQUATIONS if e.texts[0] in left]
    assert source is not None and back is not None
    one, two = (s for _, s in eq.scalars)
    assert f"{one} (idxL.expand n) {two} (idxR.expand n)" in source
    assert f"{two} (idxR.expand n) {one} (idxL.expand n)" in back
    assert "not proved in Lean" in source and "not\n  their scalars" in source
    assert "\naxiom " not in source + back and "sorry" not in source + back


@pytest.mark.parametrize("name", sorted(n for n in SIDES if SIDES[n][2]))
def test_an_equation_is_not_exported_below_its_least_count(name: str) -> None:
    left, right, low = SIDES[name]
    assert _export(left, right, low - 1) is None


@pytest.mark.parametrize("name", sorted(SIDES))
def test_an_equation_with_other_names(name: str) -> None:
    def named(text: str) -> str:
        text = re.sub(r"\bn\b", "c", re.sub(r"\bm\b", "i", re.sub(r"\bj\b", "a", text)))
        return re.sub(r"\bg(\d)", r"node\1", text)

    left, right, low = SIDES[name]
    assert _export(named(left), named(right), low, "c") is not None


def test_an_equation_at_a_fixed_dimension() -> None:
    left, right = (t.replace("dim d", "").replace(", d)", ", literal 3)") for t in SIDES["ghz"][:2])
    left = left.replace("F(d)", "F(literal 3)").replace("sqrt(d)", "sqrt(3)")
    source = _export(left, right.replace("d^(-1/2)", "3^(-1/2)"), 0)
    assert source is not None and "(rt 3)⁻¹ (idxL.expand n)" in source
    assert "FamGhz.famGhz 3 (by decide) n" in source and "dimension 3" in source


@pytest.mark.parametrize("name", sorted(ALTERED))
def test_an_altered_side_has_no_theorem(name: str) -> None:
    pair, *changes = ALTERED[name]
    left, right, low = SIDES[pair]
    sides = []
    for text, change in zip((left, right), changes, strict=True):
        new = text.replace(*change) if change else text
        assert (new == text) == (change is None)
        sides.append(new)
    assert _export(sides[0], sides[1], low) is None
    assert _export(sides[1], sides[0], low) is None


@pytest.mark.parametrize("name", sorted(SIDES))
def test_the_theorem_of_a_decided_equation_is_exported(name: str) -> None:
    left, right = map(parse_dsl, SIDES[name][:2])
    decision = decide_equal(left, right, max_samples=0)
    source = kernel.lean(kernel.from_decision(decision, left, right))
    assert "idxL.expand n" in source and "\naxiom " not in source


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(SIDES))
def test_lean_proves_the_equations(name: str, tmp_path: object) -> None:
    left, right, low = SIDES[name]
    for i, source in enumerate((_export(left, right, low), _export(right, left, low))):
        assert source is not None
        space = re.findall(r"^namespace (\S+)$", source, re.MULTILINE)[0]
        ok, output = check(source + f"\n#print axioms {space}.main\n", f"{tmp_path}/i{i}.lean")
        assert ok, output
        assert "[propext, Classical.choice, Quot.sound]" in output
