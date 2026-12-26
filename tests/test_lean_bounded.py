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

"""The Lean export of a family of bounded width."""

from __future__ import annotations

import os
import re

import pytest

from archytaszx.semantics import kernel, lean_bounded
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import decide_equal
from tests.test_bounded_width import EQUAL, UNEQUAL, chain, read, ring, strip, turned

SCALED = (
    ring("1/8", "1/3") + "\nscalar 2**n/2",
    ring("0", "1/3", "1/8", "0") + "\nscalar 2**(n - 1)",
)

GROWN = (
    turned("1: 1/8", "1: 1/8", count="2*n + 1"),
    chain(
        "a = X(1 -> 1, literal 2) phase{1: 1/8}, b = Z(1 -> 1, literal 2) phase{1: 1/8}, "
        "c = X(1 -> 1, literal 2) phase{1: 1/8}, e = Z(1 -> 1, literal 2) phase{1: 1/8}",
        "a.out0 -- b.in0, b.out0 -- c.in0, c.out0 -- e.in0",
        ends="u = Z(1 -> 1, literal 2) phase{1: 1/8}\nv = X(1 -> 1, literal 2) phase{1: 1/8}\n"
        "wire u.out0 -- a.in0, e.out0 -- v.in0\ninputs u.in0\noutputs v.out0",
    ).replace("chain A: v.out0 -> u.in0", "chain A: e.out0 -> a.in0"),
)

CASES = {
    **EQUAL,
    "ring with scalars": SCALED,
    "2n + 1 against n and one": GROWN,
    "ring with legs": (ring("1/8", "s", legs=True), ring("1/8", "s", legs=True)),
    "ring of 2n": (ring("1/8", "1/3", count="2*n"), ring("1/8", "1/3", "1/8", "1/3")),
}


def source(name: str) -> str:
    """The export of the case ``name``."""
    left, right = (read(x) for x in CASES[name])
    return lean_bounded.export_bounded(left, right)


@pytest.mark.parametrize("name", CASES)
def test_the_export_is_a_theorem_about_the_diagrams(name: str) -> None:
    text = source(name)
    assert kernel.diagram_level(text)
    assert "sorry" not in text and "axiom" not in text and "native_decide" not in text
    statement = text[text.index("theorem main") :]
    assert "DEqual" in statement and "FL.famExpand" in statement and "FR.famExpand" in statement
    closed = "ring" in name
    assert ("theorem main : ∀ n : ℕ," in text or "ℝ) : ∀ n : ℕ," in text) == closed
    assert ("(FL0.famExpand 0)" in text) == closed


def test_the_statement_names_the_counts_the_symbols_and_the_scalars() -> None:
    text = source("2n against n doubled")
    assert "(FL.famExpand (2 * n))" in text and "(FR.famExpand n)" in text
    assert "(FL.famExpand (n + 1))" in source("n + 1 against n and one")
    assert "theorem main (s t : ℝ) (n : ℕ)" in source("chain with symbols undone")
    assert "(scal cal [] cert.sL cert.gL n)" in source("ring with scalars")


def test_the_kernel_theorem_exports_this_text() -> None:
    left, right = (read(x) for x in EQUAL["ring turned"])
    proof = decide_equal(left, right).proof
    assert isinstance(proof, kernel.Theorem)
    assert "bounded_width" in proof.leaves()
    text = kernel.lean(proof)
    assert text == source("ring turned")
    assert "theorem other " in kernel.lean(proof, name="other")


HUB = """count n
h = Z(1 -> 1, literal 2)
repeat n as A: u = Z(1 -> 1, literal 2) phase{1: 1/8}, v = Z(1 -> 1, literal 2) phase{1: -1/8}
wire h.out0 -- u.in0, u.out0 -- v.in0
inputs h.in0
outputs v.out0"""


@pytest.mark.parametrize(
    ("text", "why"),
    [
        (HUB, "a leg per copy"),
        (strip("1/8", "1/3").replace("repeat n", "repeat 2*n"), "open leg"),
    ],
)
def test_a_pair_outside_the_lean_model_has_no_export(text: str, why: str) -> None:
    d = read(text)
    with pytest.raises(L.NetUnsupported, match=why):
        lean_bounded.export_bounded(d, d)


def test_an_unequal_pair_has_no_certificate() -> None:
    left, right = (read(x) for x in UNEQUAL["chain altered"][:2])
    with pytest.raises(L.NetUnsupported, match="does not close"):
        lean_bounded.export_bounded(left, right)


def test_a_large_certificate_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lean_bounded, "MAX_WORK", 5)
    with pytest.raises(L.NetUnsupported, match="limit 5"):
        source("strip mirrored")


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", CASES)
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    text = source(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(text, f"{tmp_path}/b.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("name", "old", "new"),
    [
        ("chain undone", "(1, [])]", "(3, [])]"),
        ("ring turned", "(8, [])", "(16, [])"),
        ("strip mirrored", ".Z, 0, 1,", ".Z, 0, 2,"),
        ("n + 1 against n and one", "bL := 1", "bL := 2"),
        ("2n against n doubled", "aL := 2", "aL := 3"),
        ("ring with scalars", "d := 2", "d := 4"),
        ("2n + 1 against n and one", ".thinAll [2, 3]", ".thinAll [2, 0]"),
        (
            "ring with scalars",
            "=> ((FL.famExpand (n + 1)).thinAll [2])",
            "=> (FL.famExpand (n + 1))",
        ),
    ],
)
def test_lean_refuses_an_altered_copy(name: str, old: str, new: str, tmp_path: object) -> None:
    text = source(name)
    assert old in text
    ok, _output = L.check(text.replace(old, new, 1), f"{tmp_path}/b.lean")
    assert not ok


def test_the_altered_phase_is_read_from_the_table() -> None:
    assert re.search(r"tab := \[\[\], \[\(0, \[\]\), \(1, \[\]\)\]", source("chain undone"))
