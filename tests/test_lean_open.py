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

"""The Lean export of a family of bounded width at every dimension."""

from __future__ import annotations

import re
from itertools import pairwise

import pytest

from archytaszx.repl import commands
from archytaszx.semantics import kernel
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import open_width as ow
from archytaszx.semantics.bounded_width import OverLimit
from archytaszx.semantics.decide import EqualityVerdict, _decide_open_width
from archytaszx.semantics.lean_open import _ring, export_open
from archytaszx.semantics.lean_open_read import ReadBackError, read_back
from tests.test_bounded_width import chain, identity, undone
from tests.test_lean_bounded import _mathlib
from tests.test_open_width import AROUND, COPY, EQUAL, MET, TURNED, UNEQUAL, WIRE, read

TWO = TURNED.replace("1: 1/8", "1: 1/8, 2: s")
FIVE = """count n
repeat n as A: a = Z(1 -> 1, literal 2) phase{1: 1/2}, b = F(literal 2)%s
wire a.in0 -- %s.out0%s
chain A: a.out0 -> %s.in0
inputs %s.in0
outputs a.out0"""
MORE = ["b", "c", "e", "f", "g"]
ONCE = FIVE % ("", "b", "", "b", "b")
AGAIN = FIVE % (
    "".join(f", {x} = F(literal 2)" for x in MORE[1:]),
    "b",
    "".join(f", {x}.in0 -- {y}.out0" for x, y in pairwise(MORE)),
    "g",
    "g",
)
LONG = (
    """count n
o0 = Z(1 -> 1, literal 2)
repeat n as A0: b1 = F(literal 2), b2 = X(1 -> 1, literal 2) phase{1: 1/4}
o3 = X(1 -> 1, literal 2) phase{1: 1/2}
repeat n as A1: b4 = X(1 -> 1, literal 2) phase{1: 1/2}
o5 = Z(1 -> 1, literal 2)
wire b2.out0 -- b1.in0, b1.out0 -- o0.in0, o3.out0 -- b2.in0, b4.out0 -- o3.in0, o5.out0 -- b4.in0
chain A0: b1.out0 -> b2.in0
chain A1: b4.out0 -> b4.in0
inputs o5.in0
outputs o0.out0""",
    """count n
o0 = F(literal 2)
repeat n as A0: b1 = X(1 -> 1, literal 2) phase{1: 1/4}, b2 = F(literal 2)
o3 = F(literal 2)
o4 = F(literal 2)
o5 = F(literal 2)
o6 = X(1 -> 1, literal 2) phase{1: 1/2}
repeat n as A1: b7 = X(1 -> 1, literal 2) phase{1: 1/2}
o8 = Z(1 -> 1, literal 2)
wire b2.out0 -- b1.in0, o4.out0 -- o3.in0, o5.out0 -- o4.in0, o6.out0 -- o5.in0, b1.out0 -- o0.in0
wire o3.out0 -- b2.in0, b7.out0 -- o6.in0, o8.out0 -- b7.in0
chain A0: b1.out0 -> b2.in0
chain A1: b7.out0 -> b7.in0
inputs o8.in0
outputs o0.out0""",
)
HALF = undone(("1: s/2", "1: 1/3"), ("1: -1/3", "1: -s/2"))

ROUND = (
    """count n
repeat n as A: a = F(literal 2), b = Z(1 -> 1, literal 2) phase{1: 1/2}
c = F(literal 2)
e = F(literal 2)
wire a.out0 -- b.in0, b.out0 -- c.in0, c.out0 -- e.in0
chain A: b.out0 -> a.in0
inputs a.in0
outputs e.out0""",
    """count n
p = Z(1 -> 1, literal 2) phase{1: -1/2}
repeat n as A: a = Z(1 -> 1, literal 2) phase{1: 1/2}, b = F(literal 2)
q = Z(1 -> 1, literal 2) phase{1: 1/2}
c = F(literal 2)
e = F(literal 2)
wire p.out0 -- a.in0, a.out0 -- b.in0, b.out0 -- q.in0, q.out0 -- c.in0, c.out0 -- e.in0
chain A: b.out0 -> a.in0
inputs p.in0
outputs e.out0""",
)


def scaled(scalar: str) -> tuple[str, str]:
    """:data:`ROUND` times ``scalar``."""
    return f"{ROUND[0]}\nscalar {scalar}", f"{ROUND[1]}\nscalar {scalar}"


CASES = {
    **EQUAL,
    "a phase moved round": ROUND,
    "a root of d per copy": scaled("sqrt(literal 2)^n"),
    "d per copy": scaled("(literal 2)^n"),
    "a sum of powers of d per copy": scaled("(1 + sqrt(literal 2))^n"),
    "Fourier boxes and two labels": (TWO, TWO),
    "one Fourier box and five": (ONCE, AGAIN),
    "two chains that cancel": (MET, AROUND),
    "a Fourier box moved through a chain": LONG,
    "scalars": (
        f"{HALF}\nscalar sqrt(literal 2)^n/3",
        f"{EQUAL['undone'][1]}\nscalar literal 2^(n/2)/3",
    ),
    "scalar zero": (
        f"{EQUAL['undone'][0]}\nscalar 0",
        f"{UNEQUAL['sign altered'][0]}\nscalar 0",
    ),
    "2n + 1 against n and one": (
        chain(COPY % "1/8", WIRE, count="2*n + 1"),
        chain(COPY % "1/4", WIRE, ends="inputs x.in0\noutputs v.out0")
        + "\nx = Z(1 -> 1, literal 2) phase{1: 1/8}\nwire x.out0 -- u.in0",
    ),
}


def source(name: str) -> str:
    """The export of the case ``name``."""
    left, right = (read(x) for x in CASES[name])
    return export_open(left, right)


def test_the_statement_names_the_dimension_the_count_and_the_symbols() -> None:
    text = source("symbols undone")
    assert "theorem main (s t : ℝ) (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :" in text
    assert "DEqual (env cal d [s, t]) 1 (FL.famExpand n)" in text
    assert "(hd : 4 ≤ d)" in source("several labels undone")


def test_the_small_dimensions_are_in_the_proof() -> None:
    text = source("Fourier boxes and two labels")
    assert "agree (large cal) ⟨5, 0⟩ " in text
    assert "theorem fin : ∀ d < 5, 3 ≤ d →" in text
    assert "theorem fin_3 " in text and "theorem fin_4 " in text


def test_a_square_root_outside_the_lean_model_has_no_export() -> None:
    text = read(TURNED.replace("1: 1/8", "4: 1/8"))
    line = ow.line(text, text)
    assert 7 in line.small
    with pytest.raises(L.NetUnsupported, match="d = 7 needs the square root"):
        _ring(line, 7)


def test_small_dimensions_use_labels_mod_d_and_else_matrices() -> None:
    assert "op := true" in source("two chains that cancel")
    text = source("a Fourier box moved through a chain")
    assert "op := true" not in text and "  r := 2" in text


def test_the_sides_are_compared_at_the_order_of_the_recurrence_only() -> None:
    left, right = read(ONCE), read(AGAIN)
    above = ow.line(left, right).above
    found = above.recurrence()
    assert above.steps == 40 and found is not None and len(found) == 8


def test_sides_with_the_same_parts_need_no_recurrence() -> None:
    assert "def cs : List El := []" in source("one Fourier box and five")
    assert "def cs : List El := [[" in source("a Fourier box moved through a chain")


def test_a_long_check_has_no_export(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("archytaszx.semantics.lean_open.MAX_SIZE", 100)
    with pytest.raises(L.NetUnsupported, match=r"would hold \d+ numbers \(limit 100\)"):
        source("a Fourier box moved through a chain")


def test_large_matrices_have_no_export(monkeypatch: pytest.MonkeyPatch) -> None:
    def off(self: ow.Line, d: int) -> ow.Pair:
        raise OverLimit("off")

    monkeypatch.setattr(ow.Line, "near", off)
    assert "  r := " in source("two chains that cancel")
    left, right = (read(x.replace(", 2: ", ", 3: ")) for x in (MET, AROUND))
    with pytest.raises(L.NetUnsupported, match=r"at d = 5 would need 256000 products in Lean"):
        export_open(left, right)


def test_chains_of_different_counts_have_a_proof_and_no_lean_export() -> None:
    source = """count n
repeat n as A: u = Z(1 -> 1, literal 2) phase{1: 1/4}
repeat 2*n as B: v = Z(1 -> 1, literal 2) phase{1: -1/8}
wire u.out0 -- v.in0
chain A: u.out0 -> u.in0
chain B: v.out0 -> v.in0
inputs u.in0
outputs v.out0"""
    settled = _decide_open_width(read(source), read(identity()))
    assert isinstance(settled, tuple) and settled[0] is EqualityVerdict.EQUAL
    assert "kernel proof built" in settled[2] and "Lean" not in settled[2]
    theorem = settled[3]["induction_proof"]
    assert isinstance(theorem, kernel.Theorem)
    with pytest.raises(kernel.KernelError, match="no Lean export .* different counts"):
        kernel.lean(theorem)
    assert "no Lean export" in commands._unexported(theorem)
    other = kernel.open_width(*(read(x) for x in CASES["scalars"]))
    assert commands._unexported(other) == ""


def read_again(text: str, name: str) -> None:
    """:func:`read_back` of ``text`` against the case ``name``."""
    left, right = (read(x) for x in CASES[name])
    line = ow.line(left, right)
    bound = re.search(r"theorem main \(([\w ]+) : ℝ\)", text)
    symbols = bound[1].split() if bound else []
    named = {x: x for x in symbols}
    read_back(text, "main", (left, right), line.dim, line.index, named, line.floor)


@pytest.mark.parametrize("name", CASES)
def test_the_export_reads_back_as_the_pair(name: str) -> None:
    read_again(source(name), name)


@pytest.mark.parametrize(
    ("name", "old", "new", "why"),
    [
        ("undone", "(7, [])", "(6, [])", "other copies"),
        ("undone", ".X, 0, ", ".F, 0, ", "other copies"),
        ("undone", "FL.famExpand n", "FL.famExpand (n + 1)", "other copies"),
        ("undone", "(FL.famExpand n)", "(FR.famExpand n)", "another form"),
        ("symbols undone", "cal d [s, t]", "cal d [t, s]", "other copies"),
        ("one Fourier box and five", "links := [⟨⟨1", "links := [⟨⟨2", "not on the wire"),
        ("scalars", "], 3)", "], 2)", "another scalar"),
        ("2n + 1 against n and one", "(2 * n + 1)", "(2 * n)", "other copies"),
        ("undone", "(hd : 2 ≤ d)", "(hd : 3 ≤ d)", "starts at d = 3, not at 2"),
    ],
)
def test_an_altered_text_does_not_read_back(name: str, old: str, new: str, why: str) -> None:
    text = source(name)
    assert old in text
    with pytest.raises(ReadBackError, match=why):
        read_again(text.replace(old, new, 1), name)


ALTERED = [
    ("undone", "(7, [])", "(6, [])"),
    ("undone", "2 ≤ d", "1 ≤ d"),
    ("undone", ".X, 0, ", ".F, 0, "),
    ("Fourier boxes", "agree (large cal) ⟨3", "agree (large cal) ⟨2"),
    ("two chains that cancel", "  cs := [[([], [1])]]", "  cs := [[([], [2])]]"),
    (
        "a Fourier box moved through a chain",
        "def cs : List El := [[([], [-1",
        "def cs : List El := [[([], [-2",
    ),
    ("symbols undone", "[-1, 0]", "[1, 0]"),
    ("scalars", "3)", "2)"),
    ("a root of d per copy", "g1 := ([([0, -1], [1])], 1)", "g1 := ([([0, -2], [1])], 1)"),
    ("two copies in one", "a := 2", "a := 3"),
]


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_lean_refuses_an_altered_copy(name: str, old: str, new: str, tmp_path: object) -> None:
    text = source(name)
    assert old in text
    ok, _output = L.check(text.replace(old, new, 1), f"{tmp_path}/b.lean")
    assert not ok


@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_the_altered_text_is_in_the_export(name: str, old: str, new: str) -> None:
    assert source(name).replace(old, new, 1) != source(name)
