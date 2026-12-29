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
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_idx, lean_idx_family
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_net import check, lean_project

TEXTS = {eq.ns: eq.texts for eq in lean_idx_family.EQUATIONS}
WALK, WALK_SHIFT = TEXTS["FamWalk"]
GHZ, GHZ_SPIDER = ("dim d" + text for text in TEXTS["FamGhz"])
QRAM, QRAM_PHASE = TEXTS["FamQram"]
SIDES: dict[str, tuple[str, str, int]] = {
    "walk": (WALK + "scalar 2^n\n", WALK_SHIFT + "scalar 2\n", 1),
    "ghz": (GHZ + "scalar 1/sqrt(d)\n", GHZ_SPIDER + "scalar d^(-1/2)\n", 0),
    "qram": (QRAM + "scalar 2^(2^n/2)\n", QRAM_PHASE + "scalar 1\n", 0),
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
    "no scalar on the memory": ("qram", ("scalar 2^(2^n/2)\n", ""), None),
    "a scalar right at n = 0 only": ("qram", ("2^(2^n/2)", "2^(1/2)"), None),
    "a scalar right at n = 0 and n = 1 only": ("qram", ("2^(2^n/2)", "2^((n + 1)/2)"), None),
    "a scalar wrong at n = 0": ("qram", ("2^(2^n/2)", "2^(n*2^(n - 1))"), None),
    "scalar 2 on the phase form": ("qram", None, ("scalar 1\n", "scalar 2\n")),
    "scalar -1 on the phase form": ("qram", None, ("scalar 1\n", "scalar -1\n")),
    "a scalar in every memory cell": (
        "qram",
        ("g8, g9, g10\n", "g8, g9, g10\ncopy scalar C1: 2\n"),
        None,
    ),
    "the digits of -v": ("qram", ("{k: -v*k/2^n}", "{k: v*k/2^n}"), None),
    "the digits of v + 1": ("qram", ("{k: -v*k/2^n}", "{k: -(v + 1)*k/2^n}"), None),
    "unequal digits": (
        "qram",
        ("g6 = X(1 -> 1, literal 2) phase{1: 1/2}", "g6 = X(1 -> 1, literal 2)"),
        None,
    ),
    "an inverse triangle at a digit": ("qram", ("g7 = T(", "g7 = Ti("), None),
    "a triangle after the product": ("qram", ("g10 = Ti(", "g10 = T("), None),
    "2^(n + 1) phases": ("qram", None, ("repeat 2^n as W", "repeat 2^(n + 1) as W")),
    "2 n memory cells": ("qram", ("repeat 2^n as C1", "repeat 2*n as C1"), None),
    "address shifted by -v": ("qram", None, ("{k: v*k/2^n}", "{k: -v*k/2^n}")),
    "a half turn at 2": ("qram", None, ("{3: 1/2}", "{2: 1/2}")),
    "a quarter turn at 3": ("qram", None, ("{3: 1/2}", "{3: 1/4}")),
    "no gate before the target": (
        "qram",
        None,
        ("r10 = F(literal 2)", "r10 = Z(1 -> 1, literal 2)"),
    ),
    "target before data": (
        "qram",
        None,
        (
            "r4.out1 -- r5.in1, r5.out0 -- r6.in0\nwire r9.out1 -- r6.in1",
            "r9.out1 -- r5.in1, r5.out0 -- r6.in0\nwire r4.out1 -- r6.in1",
        ),
    ),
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
    "a phase that reads a pair index": WALK.replace(
        "g15 = T(literal 2)", "g15 = Z(1 -> 1, literal 2) phase{1: m/5}"
    ),
    "a phase that reads the index of an inner box": QRAM.replace("{1: 1/2}", "{1: j/5}"),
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


def test_a_phase_that_reads_the_copy_index_has_one_place() -> None:
    old = "b = X(2 -> 1, literal 3)"
    out, _ = _templates(CHAIN.replace(old, old + " phase{1: m/5}"))
    assert len(out.phases) == 1 and "16 * (c.getD 0 0) + 1" in out.text()


def test_a_box_in_a_box_has_words_of_two_indices() -> None:
    text = lean_idx.templates([parse_dsl(QRAM)], "n", sp.Integer(2))[0][0].text()
    assert "over (2 ^ n) (upto n)" in text and "over (2 ^ n) (upto (n - 1))" in text
    assert "over (2 ^ n) (ifNone n)" in text


@pytest.mark.parametrize("side", [QRAM, QRAM_PHASE])
def test_a_lost_wire_is_found_at_the_counts_where_it_is(side: str) -> None:
    d, base = parse_dsl(side), sp.Integer(2)
    [out], low = lean_idx.templates([d], "n", base)
    assert low == 0
    found = []
    for i, wire in enumerate(out.wires):
        wrong = dataclasses.replace(out, wires=out.wires[:i] + out.wires[i + 1 :])
        for count in range(3):
            try:
                lean_idx.checked(d, wrong, "n", base, range(count, count + 1))
            except Exception:  # noqa: BLE001
                found.append((count, "next" in str(wire)))
                break
    assert len(found) == len(out.wires)
    assert {n for n, _ in found} == {0, 1, 2}
    assert all((n == 2) == inner for n, inner in found)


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
        text = re.sub(r"\bv\b", "w", text)
        return re.sub(r"\bg(\d)", r"node\1", text)

    left, right, low = SIDES[name]
    assert _export(named(left), named(right), low, "c") is not None


def test_an_equation_at_a_fixed_dimension() -> None:
    left, right = (t.replace("dim d", "").replace(", d)", ", literal 3)") for t in SIDES["ghz"][:2])
    left = left.replace("F(d)", "F(literal 3)").replace("sqrt(d)", "sqrt(3)")
    source = _export(left, right.replace("d^(-1/2)", "3^(-1/2)"), 0)
    assert source is not None and "(rt 3)⁻¹ (idxL.expand n)" in source
    assert "FamGhz.famGhz 3 (by decide) n" in source and "dimension 3" in source


def _at(name: str, d: int, path: Path) -> str:
    """The file that ``certificate lean`` writes for ``name`` with ``dim d = <d>``."""
    session = Session()
    left, right = (t.replace("dim d", f"dim d = {d}") for t in SIDES[name][:2])
    for line in (f"@rhs =\n{right}", f"load\n{left}", "decide against @rhs"):
        assert run(session, line).ok
    assert run(session, f"certificate lean notexts {path}").ok
    return path.read_text()


def _refl(left: Diagram, right: Diagram) -> kernel.Theorem:
    """A theorem over ``left`` and ``right`` with the inference of ``left`` = ``left``."""
    return kernel.Theorem(kernel._TOKEN, left, right, kernel.refl(left).inference)


@pytest.mark.parametrize("d", [2, 3])
def test_a_named_dimension_with_a_value_has_the_theorem_over_every_dimension(
    d: int, tmp_path: Path
) -> None:
    source = _at("ghz", d, tmp_path / "at.lean")
    assert "\naxiom " not in source
    assert "theorem main (d : ℕ) (hd : 0 < d) (n : ℕ)" in source
    assert f"theorem main_at (n : ℕ) :\n    DEqual (powE ({d} : ℕ)" in source


def test_sides_that_bind_a_symbol_differently_have_no_common_theorem() -> None:
    free, two, three = (
        parse_dsl(SIDES["ghz"][0].replace("dim d", f"dim d{v}")) for v in ("", " = 2", " = 3")
    )
    same = kernel._unbound_export(_refl(two, two), "main", None)
    assert same is None or "\naxiom " not in same
    for left, right in ((two, three), (two, free), (free, two)):
        assert kernel._unbound_export(_refl(left, right), "main", None) is None


@pytest.mark.parametrize(
    ("point", "taken"),
    [(None, False), ("theorem main", True), ("\naxiom a", False), ("theorem main" * 9, False)],
)
def test_the_shorter_export_without_an_axiom_is_taken(
    point: str | None, taken: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(kernel, "_point_export", lambda *_: point)
    side = parse_dsl(SIDES["ghz"][0])
    family = "theorem main (n : Nat)"
    assert kernel._shorter(_refl(side, side), family, "n = 3") == (point if taken else family)


def test_an_altered_side_at_a_dimension_has_no_theorem() -> None:
    left, right = (parse_dsl(t.replace("dim d", "dim d = 2")) for t in SIDES["ghz"][:2])
    right.multiply_scalar(right.scalar)
    decision = decide_equal(left, right, restrict="d = 2", max_samples=0)
    assert decision.verdict is EqualityVerdict.UNEQUAL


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
def test_lean_proves_an_equation_at_a_named_dimension(tmp_path: Path) -> None:
    source = _at("ghz", 2, tmp_path / "at.lean")
    space = re.findall(r"^namespace (\S+)$", source, re.MULTILINE)[0]
    ok, output = check(f"{source}\n#print axioms {space}.main_at\n", f"{tmp_path}/axioms.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output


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
        source += f"\n#print axioms {space}.main\n"
        if low == 0 and "(d : ℕ)" not in source:
            source += f"\nexample := {space}.main 0\nexample := {space}.main 1\n"
        ok, output = check(source, f"{tmp_path}/i{i}.lean")
        assert ok, output
        assert "[propext, Classical.choice, Quot.sound]" in output
