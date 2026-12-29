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

"""``main_text`` of exports over texts with pairs, chains and sizes and phases by copy index."""

from __future__ import annotations

import os
from functools import cache

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.kernel import diagram_level
from archytaszx.semantics.lean_text_nested import (
    fits,
    nested,
    phases_covered,
    plain_lines,
    sizes_covered,
    tower_tactic,
)
from archytaszx.semantics.lean_text_words import Unworded

STEPS = """count n
g0 = F(literal 2)
g1 = Z(1 -> 2, literal 2)
g2 = X(2 -> 1, literal 2)
g3 = Z(2 -> 1, literal 2)
g4 = Ti(literal 2)
g5 = Z(1 -> 2, literal 2)
g6 = T(literal 2)
g7 = T(literal 2)
g8 = X(2 -> 1, literal 2)
g9 = Z(1 -> 2, literal 2)
g10 = Z(2 -> 1, literal 2)
g11 = Ti(literal 2)
g12 = Z(1 -> 2, literal 2)
g13 = X(1 -> 1, literal 2) phase{1: 1/2}
g14 = T(literal 2)
g15 = T(literal 2)
wire g1.out0 -- g2.in0, g3.out0 -- g4.in0, g4.out0 -- g2.in1, g0.out0 -- g5.in0
wire g5.out1 -- g6.in0, g6.out0 -- g3.in1, g1.out1 -- g7.in0, g7.out0 -- g3.in0
wire g2.out0 -- g8.in0, g8.out0 -- g9.in0, g10.out0 -- g11.in0, g11.out0 -- g8.in1
wire g5.out0 -- g12.in0, g12.out1 -- g13.in0, g13.out0 -- g14.in0, g14.out0 -- g10.in1
wire g9.out1 -- g15.in0, g15.out0 -- g10.in0
repeat n as C0 index j: g1, g2, g3, g4, g6, g8, g9, g10, g11, g13, g14
pairs P0 of C0 index m: g7
left P0: g1.out1
right P0: g3.in0
pairs P3 of C0 index m: g15
left P3: g9.out1
right P3: g10.in0
inputs g0.in0, g1.in0
outputs g12.out0, g9.out0
scalar 2^n"""
SHIFT = """count n
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
f = F(literal 2)
dec = X(1 -> 1, literal 2^n) phase{k: k/2^n}
z = Z(1 -> 3, literal 2)
r = B(literal 2, literal 2^(m + 1))
zr = X(0 -> 1, literal 2)
s = B(literal 2, literal 2^(m + 1))
zs = X(0 -> 1, literal 2)
a1 = X(2 -> 1, literal 2^n)
a2 = X(2 -> 1, literal 2^n)
t = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- dec.in0, dec.out0 -- a1.in0, a1.out0 -- a2.in0
wire a2.out0 -- t.in0, t.out1 -- e.in0, f.out0 -- z.in0, z.out1 -- r.in1
wire zr.out0 -- r.in0, r.out0 -- a1.in1, z.out2 -- s.in1, zs.out0 -- s.in0
wire s.out0 -- a2.in1
repeat n as V index m: b
chain V: b.out0 -> b.in1
repeat n - 1 as R index m: r, zr
chain R: r.out0 -> r.in1
repeat n - 1 as Q index m: s, zs
chain Q: s.out0 -> s.in1
repeat n as U index m: t
chain U: t.in0 -> t.out1
inputs f.in0, b.in0
outputs z.out0, t.out0
scalar 2"""

LOOKUP = """count n
g0 = Z(1 -> 2, literal 2)
g1 = Z(1 -> 2, literal 2)
g2 = X(0 -> 1, literal 2^n) phase{k: -v*k/2^n}
g3 = S(literal 2, literal 2^j)
g4 = Z(1 -> 0, literal 1)
g5 = X(2 -> 1, literal 2)
g6 = X(1 -> 1, literal 2) phase{1: 1/2}
g7 = T(literal 2)
g8 = Z(2 -> 1, literal 2)
g9 = T(literal 2)
g10 = Ti(literal 2)
g11 = X(2 -> 1, literal 2)
wire g2.out0 -- g3.in0, g3.out1 -- g4.in0, g0.out1 -- g5.in0, g3.out0 -- g5.in1
wire g5.out0 -- g6.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in1, g1.out1 -- g9.in0
wire g9.out0 -- g8.in0, g8.out0 -- g10.in0, g10.out0 -- g11.in1
repeat n as C0: g0
repeat 2^n as C1 index v: g1, g2, g3, g4, g5, g6, g7, g8, g9, g10
repeat n as C2 index j in C1: g3, g5, g6, g7
chain C2: g3.in0 -> g3.out1
align C2 with C0
inputs g0.in0, g1.in0, g11.in0
outputs g0.out0, g1.out0, g11.out0
scalar 2^(2^n*(n + 1)/2)*(2^(-n/2))^(2^n)"""
PHASES = """count n
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
z = Z(1 -> 2, literal 2^n)
x = X(1 -> 1, literal 2^n) phase{k: v*k/2^n}
c = Z(1 -> 2, literal 2)
p = B(literal 2^n, literal 2)
q = B(literal 2^(n + 1), literal 2)
g = Z(1 -> 0, literal 2^(n + 2)) phase{3: 1/2}
f0 = F(literal 2)
y = Z(1 -> 2, literal 2)
f1 = F(literal 2)
f2 = F(literal 2)
f3 = F(literal 2)
s = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- z.in0, z.out0 -- s.in0, s.out1 -- e.in0
wire z.out1 -- x.in0, x.out0 -- p.in0, c.out1 -- p.in1, p.out0 -- q.in0
wire y.out1 -- q.in1, q.out0 -- g.in0
wire f0.out0 -- y.in0, y.out0 -- f1.in0, f1.out0 -- f2.in0, f2.out0 -- f3.in0
repeat n as V index m: b
chain V: b.out0 -> b.in1
repeat 2^n as W index v: x, c, p, q, g
repeat n as U index m: s
chain U: s.in0 -> s.out1
inputs b.in0, c.in0, f0.in0
outputs s.out0, c.out0, f3.out0"""
PAIRS = {"FamWalk": (STEPS, SHIFT), "FamQram": (LOOKUP, PHASES)}


@cache
def _said(name: str = "FamWalk") -> tuple[str, ...]:
    """What ``certificate lean`` prints for the pair ``name``."""
    session = Session()
    session.names["l"], session.names["r"] = map(parse_dsl, PAIRS[name])
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    return tuple(b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text))


def _export(name: str = "FamWalk") -> str:
    """The export of the pair ``name``."""
    return next(t for t in _said(name) if "theorem main" in t)


def test_the_texts_with_pairs_and_chains_are_stated() -> None:
    source = _export()
    assert 'theorem main_text (u_n : ℕ) (hn : 1 ≤ u_n) : SameWords [("n", u_n)] T0 T1' in source
    assert "pairs P0 of C0 index m: g7" in source
    assert "not proved in Lean" not in source
    assert diagram_level(source)
    assert not any("encoding-level" in line for line in _said())


def test_the_texts_with_a_box_in_a_box_are_stated() -> None:
    source = _export("FamQram")
    assert 'theorem main_text (u_n : ℕ) : SameWords [("n", u_n)] T0 T1' in source
    assert "align C2 with C0" in source
    assert "not proved in Lean" not in source


def test_a_scalar_with_powers_in_its_exponents_has_its_tactic() -> None:
    said = LOOKUP.rpartition("scalar ")[2]
    assert tower_tactic(said, "(rt 2 ^ 2 ^ u_n)") == "scal_tower"
    assert tower_tactic(said.replace("n + 1", "n + 2"), "(rt 2 ^ 2 ^ u_n)") is None
    assert tower_tactic("2^n", "(rt 2 ^ 2 ^ u_n)") is None


def test_the_plain_lines_are_those_of_lean() -> None:
    said = plain_lines(STEPS)
    assert "repeat n as C0: g1" in said.text
    assert (
        "repeat 0 as P0: g7\nchain P0: g1.out1 -> g1.out1\nchain C0: g3.in0 -> g3.in0" in said.text
    )
    assert (said.index, said.inner) == (("j",), ())
    assert (said.up, said.pair) == ((None, 0, 0), (False, True, True))
    inner = plain_lines(
        "repeat 2^n as A index v: g, h\nrepeat n as B index j in A: h\nalign B with A"
    )
    assert inner.text == "repeat 2^n as A: g, h\nrepeat n as B: h\n"
    assert (inner.index, inner.inner, inner.up, inner.align) == (
        ("v",),
        ("j",),
        (None, 0),
        ((1, 0),),
    )


def test_a_plain_text_is_left_to_the_other_readers() -> None:
    assert nested(STEPS) and nested(SHIFT)
    assert not nested("count n\nz = Z(0 -> 1, literal 2)\nrepeat n as A: z\noutputs z.out0")


def test_the_conditions_hold_and_say_what_fails() -> None:
    for text in (STEPS, SHIFT, LOOKUP, PHASES):
        fits(parse_dsl(text))
        sizes_covered(text)
        phases_covered(text)
    for said in ("k: v*k/2^n", "k: -v*k/2^n", "k: -(v*k)/2^n", "k: -(v*k/2^n)", "3: 1/2"):
        phases_covered(f"g = X(1 -> 1, 2) phase{{{said}}}")
    with pytest.raises(Unworded, match="phase{1: 1/4}"):
        phases_covered("g = X(1 -> 1, 2) phase{1: 1/4}")
    with pytest.raises(Unworded, match="copy scalar"):
        fits(parse_dsl(f"{STEPS}\ncopy scalar C0: 2"))
    with pytest.raises(Unworded, match="the size literal 3"):
        sizes_covered("g = F(literal 3)")


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


def _quoted(text: str) -> str:
    return '"' + text.replace("\n", "\\n") + '\\n"'


def _with(pair: str, side: int, old: str, new: str) -> str:
    """The export with ``old`` in the text of ``side`` as ``new``, and its plain lines with it."""
    source, text = _export(pair), PAIRS[pair][side]
    assert old in text
    for name, was, now in (
        (f"T{side}", text, text.replace(old, new, 1)),
        (f"T{side}b", plain_lines(text).text, plain_lines(text.replace(old, new, 1)).text),
    ):
        said = f"def {name} : String := {_quoted(was)}"
        assert said in source
        source = source.replace(said, f"def {name} : String := {_quoted(now)}")
    return source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("pair", list(PAIRS))
def test_lean_proves_the_theorem_over_copies(pair: str, tmp_path: object) -> None:
    text = f"{_export(pair)}\n#print axioms ArchytasZX.Export.{pair}.main_text\n"
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert ok, output
    assert "main_text' depends on axioms: [propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("pair", "side", "old", "new"),
    [
        ("FamWalk", 0, "outputs g12.out0, g9.out0", "outputs g9.out0, g12.out0"),
        ("FamWalk", 0, "g1.in0\noutputs g12.out0, g9.out0", "g9.out0\noutputs g12.out0, g1.in0"),
        ("FamWalk", 0, "left P0: g1.out1\nright P0: g3.in0", "left P0: g3.in0\nright P0: g1.out1"),
        ("FamWalk", 0, "phase{1: 1/2}", "phase{1: 1/4}"),
        ("FamWalk", 0, "phase{1: 1/2}", "phase{1: j/2}"),
        ("FamWalk", 0, "phase{1: 1/2}", "phase{1: m/2}"),
        ("FamWalk", 0, "scalar 2^n", "scalar 2^(n + 1)"),
        ("FamWalk", 0, "repeat n as C0", "repeat 3 as C0"),
        ("FamWalk", 1, "b = B(literal 2, literal 2^m)", "b = B(literal 2, literal 2^(m + 1))"),
        ("FamWalk", 1, "t = S(literal 2, literal 2^m)", "t = S(literal 2, literal 2^(n - 1 - m))"),
        ("FamWalk", 1, "phase{k: k/2^n}", "phase{k: -k/2^n}"),
        ("FamWalk", 1, "chain V: b.out0 -> b.in1", "chain V: b.in1 -> b.out0"),
        ("FamWalk", 1, "repeat n - 1 as Q", "repeat 3 as Q"),
        ("FamQram", 0, "outputs g0.out0, g1.out0", "outputs g1.out0, g0.out0"),
        ("FamQram", 0, "phase{k: -v*k/2^n}", "phase{k: v*k/2^n}"),
        ("FamQram", 0, "g3 = S(literal 2, literal 2^j)", "g3 = S(literal 2, literal 2^v)"),
        ("FamQram", 0, "\nalign C2 with C0", ""),
        ("FamQram", 0, "g3.in0 -> g3.out1", "g3.out1 -> g3.in0"),
        ("FamQram", 1, "phase{3: 1/2}", "phase{1: 1/2}"),
        ("FamQram", 1, "phase{k: v*k/2^n}", "phase{k: k/2^n}"),
    ],
)
def test_lean_refuses_an_altered_text(
    pair: str, side: int, old: str, new: str, tmp_path: object
) -> None:
    ok, output = L.check(_with(pair, side, old, new), f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output


READER = """import ArchytasZX.ReadWords
open ArchytasZX.Read
def rows (s : String) := lines (lex s.toList 0 0 0)
example : inBoxes (rows "repeat n as A index j: g\\ng = Z(1 -> 1, 2^j)") = true := by decide
example : inBoxes (rows "repeat n as A index j: h\\ng = Z(1 -> 1, 2^j)") = false := by decide
example : inBoxes (rows "pairs P of A index j: g\\ng = Z(1 -> 1, 2^j)") = false := by decide
example : inBoxes (rows "repeat n as A index j: g\\nscalar 2^j") = false := by decide
"""


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_reads_an_index_only_at_its_own_copies(tmp_path: object) -> None:
    ok, output = L.check(READER, f"{tmp_path}/t.lean")
    assert ok, output
