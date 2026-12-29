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

"""The Lean export of a pair whose copies are integer maps of the labels."""

from __future__ import annotations

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import affine_width as aw
from archytaszx.semantics import kernel
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_affine import export_affine
from archytaszx.semantics.lean_pattern_read import compare
from tests.test_affine_width import EQUAL, UNEQUAL
from tests.test_lean_bounded import _mathlib
from tests.test_lean_pattern import altered


def source(name: str) -> str:
    """The export of the case ``name``."""
    left, right = (parse_dsl(x) for x in EQUAL[name])
    return export_affine(left, right)


def test_the_kernel_gives_the_export_with_its_statement() -> None:
    left, right = (parse_dsl(x) for x in EQUAL["undone"])
    text = kernel.lean(kernel.affine_width(left, right))
    assert text == export_affine(left, right)
    assert "theorem main (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :" in text
    assert "DEqual (env cal d []) 1 (FL.famExpand n)" in text
    assert "(FL.famExpand (2 * n + 1))" in source("2n + 1 against n")


@pytest.mark.parametrize("name", sorted(UNEQUAL))
def test_an_altered_pair_has_no_export(name: str) -> None:
    left, right = (parse_dsl(x) for x in UNEQUAL[name])
    with pytest.raises(L.NetUnsupported, match="differ"):
        export_affine(left, right)


@pytest.mark.parametrize("name", ["undone", "2n + 1 against n"])
def test_the_text_is_compared_with_the_pair(name: str) -> None:
    left, right = (parse_dsl(x) for x in EQUAL[name])
    pair, text = aw.affine(left, right), source(name)
    numbers = ((pair.left.start, pair.left.ratio), (pair.right.start, pair.right.ratio))
    compare(text, (left, right), numbers, 1)
    texts = list(altered(text))
    assert len(texts) > 100
    for other in texts:
        with pytest.raises(L.NetUnsupported, match="the written text differs from the pair"):
            compare(other, (left, right), numbers, 1)


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", sorted(EQUAL))
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    text = source(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(text, f"{tmp_path}/b.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output


ALTERED = [
    ("undone", "M := [[2, 1, 0, 0]", "M := [[2, 2, 0, 0]"),
    ("undone", "g1 := ([([0, 4], [1])], 1)", "g1 := ([([0, 2], [1])], 1)"),
    ("undone", "links := [⟨⟨3, true, 0⟩, ⟨0, false, 0⟩", "links := [⟨⟨3, true, 0⟩, ⟨1, false, 0⟩"),
    ("undone", "(⟨0, true, 1⟩, ⟨1, false, 1⟩)", "(⟨0, true, 1⟩, ⟨1, true, 1⟩)"),
    ("2n + 1 against n", "a := 2, b := 1", "a := 2, b := 2"),
]


@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_the_altered_text_is_in_the_export(name: str, old: str, new: str) -> None:
    assert source(name).replace(old, new, 1) != source(name)


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_lean_refuses_an_altered_copy(name: str, old: str, new: str, tmp_path: object) -> None:
    ok, _output = L.check(source(name).replace(old, new, 1), f"{tmp_path}/b.lean")
    assert not ok
