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

import pytest

from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_open import export_open
from tests.test_bounded_width import chain, undone
from tests.test_lean_bounded import _mathlib
from tests.test_open_width import COPY, EQUAL, TURNED, UNEQUAL, WIRE, read

TWO = TURNED.replace("1: 1/8", "1: 1/8, 2: s")
HALF = undone(("1: s/2", "1: 1/3"), ("1: -1/3", "1: -s/2"))

CASES = {
    **EQUAL,
    "Fourier boxes and two labels": (TWO, TWO),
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
    assert "agree (large cal) 5 " in text
    assert "theorem fin : ∀ d < 5, 3 ≤ d →" in text
    assert "theorem fin_3 " in text and "theorem fin_4 " in text


def test_a_square_root_outside_the_lean_model_has_no_export() -> None:
    text = TURNED.replace("1: 1/8", "4: 1/8")
    with pytest.raises(L.NetUnsupported, match="d = 7 needs the square root"):
        export_open(read(text), read(text))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", CASES)
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    text = source(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(text, f"{tmp_path}/b.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output


ALTERED = [
    ("undone", "(7, [])", "(6, [])"),
    ("undone", "2 ≤ d", "1 ≤ d"),
    ("undone", ".X, 0, ", ".F, 0, "),
    ("Fourier boxes", "agree (large cal) 3", "agree (large cal) 2"),
    ("Fourier boxes and two labels", ", .r 2 0 2 0", ""),
    ("symbols undone", "[-1, 0]", "[1, 0]"),
    ("scalars", "3)", "2)"),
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
