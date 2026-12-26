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
"""The Lean export of qubit circuits proved over every count n by one theorem; altered circuits
refused."""

from __future__ import annotations

import os
import re

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_family
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_net import check, lean_project

INCREMENT = """
count n
g0 = Z(1 -> 2, literal 2)
g1 = X(2 -> 1, literal 2)
g2 = Z(1 -> 1, literal 2)
g3 = Ti(literal 2)
g4 = T(literal 2)
wire g0.out0 -- g1.in0, g2.out0 -- g3.in0, g3.out0 -- g1.in1, g0.out1 -- g4.in0, g4.out0 -- g2.in0
repeat n as C0 index j: g0, g1, g2, g3
pairs P0 of C0 index m: g4
left P0: g0.out1
right P0: g2.in0
inputs g0.in0
outputs g1.out0
scalar 2^(n/2)
"""

SUCCESSOR = """
count n
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
s = X(1 -> 1, literal 2^n) phase{k: -k/2^n}
t = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- s.in0, s.out0 -- t.in0, t.out1 -- e.in0
repeat n as V index m: b
chain V: b.out0 -> b.in1
repeat n as U index m: t
chain U: t.in0 -> t.out1
inputs b.in0
outputs t.out0
"""

SUCCESSOR_TOP = """
count n
h = Z(0 -> 1, literal 1)
b = B(literal 2^m, literal 2)
s = X(1 -> 1, literal 2^n) phase{k: -k/2^n}
t = S(literal 2^m, literal 2)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- s.in0, s.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index m: b
chain V: b.out0 -> b.in0
repeat n as U index m: t
chain U: t.in0 -> t.out0
inputs b.in1
outputs t.out1
"""

FOUND = {"increment": ("FamInc.famInc n", INCREMENT, SUCCESSOR)}
"""Each pair with the proof term of its theorem."""

ALTERED = {
    "triangle for its inverse": ("increment", ("g3 = Ti", "g3 = T"), None),
    "inverse for the triangle": ("increment", ("g4 = T(", "g4 = Ti("), None),
    "no scalar": ("increment", ("scalar 2^(n/2)\n", ""), None),
    "scalar 2^n": ("increment", ("2^(n/2)", "2^n"), None),
    "carry from the later digits": (
        "increment",
        ("left P0: g0.out1\nright P0: g2.in0", "left P0: g2.in0\nright P0: g0.out1"),
        None,
    ),
    "a phase on the digits": (
        "increment",
        ("g0 = Z(1 -> 2, literal 2)", "g0 = Z(1 -> 2, literal 2) phase{1: 1/2}"),
        None,
    ),
    "one copy less": ("increment", ("repeat n as C0", "repeat n - 1 as C0"), None),
    "shift back": ("increment", None, ("-k/2^n", "k/2^n")),
    "shift by 2": ("increment", None, ("-k/2^n", "-2*k/2^n")),
    "no phase": ("increment", None, (" phase{k: -k/2^n}", "")),
    "scalar on the right": ("increment", None, ("outputs t.out0\n", "outputs t.out0\nscalar 2\n")),
    "first digit on top": ("increment", None, (SUCCESSOR, SUCCESSOR_TOP)),
}
"""A pair and the text replaced on each side."""


def _export(left: str, right: str, count: str = "n") -> str | None:
    return lean_family.export_family(parse_dsl(left), parse_dsl(right), (count,))


@pytest.mark.parametrize("name", sorted(FOUND))
def test_a_qubit_pair_has_its_theorem_in_both_orders(name: str) -> None:
    proof, left, right = FOUND[name]
    source, back = _export(left, right), _export(right, left)
    assert source is not None and back is not None
    assert f"exact {proof}\n" in source and f"exact ({proof}).symm\n" in back
    assert "\naxiom " not in source + back and "sorry" not in source + back


@pytest.mark.parametrize("name", sorted(FOUND))
def test_a_qubit_pair_with_other_names(name: str) -> None:
    def named(text: str) -> str:
        text = re.sub(r"\bn\b", "c", re.sub(r"\bm\b", "i", re.sub(r"\bj\b", "a", text)))
        return re.sub(r"\bg(\d)", r"node\1", text)

    _, left, right = FOUND[name]
    assert _export(named(left), named(right), "c") == _export(left, right)


@pytest.mark.parametrize("name", sorted(ALTERED))
def test_an_altered_qubit_circuit_has_no_theorem(name: str) -> None:
    pair, *changes = ALTERED[name]
    sides = []
    for text, change in zip(FOUND[pair][1:], changes, strict=True):
        new = text.replace(*change) if change else text
        assert (new == text) == (change is None)
        sides.append(new)
    assert _export(*sides) is None and _export(*reversed(sides)) is None


@pytest.mark.parametrize("name", sorted(FOUND))
def test_the_theorem_of_a_decided_qubit_pair_is_exported(name: str) -> None:
    proof, *texts = FOUND[name]
    left, right = map(parse_dsl, texts)
    decision = decide_equal(left, right, max_samples=0)
    source = kernel.lean(kernel.from_decision(decision, left, right))
    assert proof in source and "\naxiom " not in source


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(FOUND))
def test_lean_proves_the_qubit_families(name: str, tmp_path: object) -> None:
    _, left, right = FOUND[name]
    for i, source in enumerate((_export(left, right), _export(right, left))):
        assert source is not None
        space = re.findall(r"^namespace (\S+)$", source, re.MULTILINE)[0]
        ok, output = check(source + f"\n#print axioms {space}.main\n", f"{tmp_path}/f{i}.lean")
        assert ok, output
        assert "[propext, Classical.choice, Quot.sound]" in output
