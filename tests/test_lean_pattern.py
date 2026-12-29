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

"""The Lean export of a pair whose nodes treat all labels alike but named ones."""

from __future__ import annotations

import re
from collections.abc import Iterator

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import pattern_width as pw
from archytaszx.semantics.decide import EqualityVerdict, _decide_patterns, _Unbounded
from archytaszx.semantics.lean_pattern import export_pattern
from archytaszx.semantics.lean_pattern_read import compare
from tests.test_lean_bounded import _mathlib
from tests.test_pattern_width import EQUAL, GROWING, UNEQUAL, turned


def source(name: str) -> str:
    """The export of the case ``name``."""
    left, right = (parse_dsl(x) for x in EQUAL[name])
    return export_pattern(left, right)


def test_the_statement_names_the_dimension_the_count_and_the_symbols() -> None:
    text = source("two wires with symbols")
    assert "theorem main (s t : ℝ) (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :" in text
    assert "DEqual (env cal d [s / 2, t / 2]) 1 (FL.famExpand n)" in text
    words = source("symbols named as Lean words")
    assert "theorem main (FL_ cal_ hd_ open_ theorem_ : ℝ) (d : ℕ) (hd : " in words
    assert "(FR.famExpand (3 * n + 2))" in source("2n + 1 against 3n + 2")


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", sorted(EQUAL))
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    text = source(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(text, f"{tmp_path}/b.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", sorted(UNEQUAL))
def test_lean_refuses_an_altered_pair(name: str, tmp_path: object) -> None:
    left, right = (parse_dsl(x) for x in UNEQUAL[name])
    ok, _output = L.check(export_pattern(left, right), f"{tmp_path}/b.lean")
    assert not ok


ALTERED = [
    ("two wires", "3 ≤ d", "2 ≤ d"),
    ("two wires", "(8, [])", "(9, [])"),
    ("two wires", ", [.c 2, .c 2, .c 2, .c 0]", ""),
    ("loops give d", "g1 := ([([0, -2], [1])], 1)", "g1 := ([([0, -1], [1])], 1)"),
    ("2n + 1 against 3n + 2", "a := 3, b := 2", "a := 3, b := 1"),
]


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_lean_refuses_an_altered_copy(name: str, old: str, new: str, tmp_path: object) -> None:
    ok, _output = L.check(source(name).replace(old, new, 1), f"{tmp_path}/b.lean")
    assert not ok


@pytest.mark.parametrize(("name", "old", "new"), ALTERED)
def test_the_altered_text_is_in_the_export(name: str, old: str, new: str) -> None:
    assert source(name).replace(old, new, 1) != source(name)


def test_a_check_over_the_limit_is_refused_and_the_verdict_stays() -> None:
    left, right = (parse_dsl(x) for x in turned(GROWING, "a1.out1", "a1.in0"))
    settled = _decide_patterns(left, right)
    assert settled is not None and not isinstance(settled, _Unbounded)
    assert settled[0] is EqualityVerdict.EQUAL
    theorem = kernel.pattern_width(left, right)
    with pytest.raises(kernel.KernelError, match="more than 33500 products of terms.* 13 GB"):
        kernel.lean(theorem)


def _altered(text: str) -> Iterator[str]:
    """``text`` with one number, kind of node or side of a port changed, at every place of the
    phases, the diagrams, the counts and the statement."""
    other = {"true": "false", "false": "true", ".T": ".Ti", ".Ti": ".T", ".W": ".Z", ".Z": ".W"}
    for first, last in (
        ("def cal", "phi :="),
        ("def FL", "theorem fitL"),
        ("def FR", "theorem fitR"),
        ("theorem main", ":= by"),
    ):
        i = text.index(first)
        part = text[i : text.index(last, i)]
        for m in re.finditer(r"(?<![\w.])\d+(?!\w)|true|false|\.(?:Ti|T|W|Z)\b", part):
            new = other.get(m[0]) or str(int(m[0]) + 1)
            yield text[: i + m.start()] + new + text[i + m.end() :]


@pytest.mark.parametrize("name", ["loops give d", "2n + 1 against 3n + 2", "W and Z meet"])
def test_the_text_is_compared_with_the_pair(name: str) -> None:
    left, right = (parse_dsl(x) for x in EQUAL[name])
    text, pair = export_pattern(left, right), pw.patterns(left, right)
    compare(text, left, right, pair)
    texts = list(_altered(text))
    assert len(texts) > 100
    for other in texts:
        with pytest.raises(L.NetUnsupported, match="the written text differs from the pair"):
            compare(other, left, right, pair)


def test_the_text_of_another_pair_is_refused() -> None:
    left, right = (parse_dsl(x) for x in EQUAL["two wires"])
    text, pair = export_pattern(left, right), pw.patterns(left, right)
    with pytest.raises(L.NetUnsupported, match="the written text differs"):
        compare(text, right, left, pair)
