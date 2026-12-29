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

"""``main_text`` of exports whose copies are named by index words: Lean reads a tree as links."""

from __future__ import annotations

import os
from functools import cache

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.kernel import diagram_level
from archytaszx.semantics.lean_text_words import as_links, without_trees

TREE = """dim d
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = Z(1 -> 2, d)
g4 = X(2 -> 1, d)
wire g0.out0 -- g1.in0, g1.out0 -- g3.in0, g2.out0 -- g4.in0, g3.out1 -- g4.in1
repeat n as C0: g2, g3, g4
tree C0: g3.in0 <- g3.out0, g4.out0
outputs g3.out0, g4.out0
scalar 1/sqrt(d)"""
SPIDER = "dim d\ncount n\nz = Z(0 -> 1, d)\nrepeat 2^n: z.out0\nscalar d^(-1/2)"


def _said(left: str, right: str) -> list[str]:
    """What ``certificate lean`` prints for the pair."""
    session = Session()
    session.names["l"], session.names["r"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    return [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]


@cache
def _export() -> str:
    """The export of the tree and the spider."""
    return next(t for t in _said(TREE, SPIDER) if "theorem main" in t)


def test_the_text_with_a_tree_is_stated() -> None:
    source = _export()
    stated = (
        'theorem main_text (u_d u_n : ℕ) (hd : 0 < u_d) : SameTree [("d", u_d), ("n", u_n)] T0 T1'
    )
    assert stated in source
    assert "tree C0: g3.in0 <- g3.out0, g4.out0" in source
    assert "not proved in Lean" not in source


def test_the_names_of_the_texts_are_kept() -> None:
    left, right = (
        t.replace("dim d", "dim n1")
        .replace("count n", "count d1")
        .replace(", d)", ", n1)")
        .replace("F(d)", "F(n1)")
        for t in (TREE.replace("repeat n", "repeat d1"), SPIDER.replace("2^n", "2^d1"))
    )
    left, right = left.replace("sqrt(d)", "sqrt(n1)"), right.replace("d^(", "n1^(")
    source = next(t for t in _said(left, right) if "theorem main" in t)
    assert 'SameTree [("n1", u_n1), ("d1", u_d1)] T0 T1' in source


def test_a_statement_over_a_tree_is_over_the_diagrams() -> None:
    assert diagram_level(_export())
    assert not any("encoding-level" in line for line in _said(TREE, SPIDER))


def test_a_tree_at_a_fixed_dimension_is_stated() -> None:
    left, right = (
        t.replace("dim d\n", "").replace(", d)", ", literal 3)").replace("F(d)", "F(literal 3)")
        for t in (TREE.replace("sqrt(d)", "sqrt(3)"), SPIDER.replace("d^(", "3^("))
    )
    source = next(t for t in _said(left, right) if "theorem main" in t)
    assert 'theorem main_text (u_n : ℕ) : SameTree [("n", u_n)] T0 T1' in source


def test_a_tree_line_is_read_as_links() -> None:
    assert as_links("a; tree B: r.in0 <- p.out0, q.out1\nb") == (
        "a; chain B: p.out0 -> r.in0, q.out1 -> r.in0\nb"
    )
    assert as_links(SPIDER) == SPIDER
    assert "C0" not in without_trees(TREE)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


def _with(source: str, name: str, old: str, new: str) -> str:
    """``source`` with ``old`` in the text ``name`` as ``new``."""
    at = source.index(f"def {name} : String")
    end = source.index("\n", at)
    assert old in source[at:end]
    return source[:at] + source[at:end].replace(old, new, 1) + source[end:]


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_theorem_over_a_tree(tmp_path: object) -> None:
    text = _export() + "\n#print axioms ArchytasZX.Export.FamGhz.main_text\n"
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert ok, output
    assert "main_text' depends on axioms: [propext, Classical.choice, Quot.sound]" in output


LINKS = "chain C0: g3.out0 -> g3.in0, g4.out0 -> g3.in0"


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("side", "old", "new"),
    [
        (0, "outputs g3.out0, g4.out0", "outputs g4.out0, g3.out0"),
        (0, "g3.in0 <- g3.out0, g4.out0", "g3.in0 <- g4.out0, g3.out0"),
        (0, "g3.in0 <- g3.out0, g4.out0", "g4.in0 <- g3.out0, g4.out0"),
        (0, "g3.in0 <- g3.out0, g4.out0", "g3.in0 <- g3.out0"),
        (0, "tree C0: g3.in0 <- g3.out0, g4.out0", LINKS.replace("g4.out0 ->", "g3.out1 ->")),
        (0, "repeat n as C0", "repeat n + 1 as C0"),
        (0, "g2 = X(", "g2 = Z("),
        (0, "g1.out0 -- g3.in0", "g3.in0 -- g1.in0"),
        (0, "scalar 1/sqrt(d)", "scalar 1/d"),
        (0, "scalar 1/sqrt(d)", "scalar 1/sqrt(d)\\ncopy scalar C0: 2"),
        (1, "repeat 2^n: z.out0", "repeat 2*n: z.out0"),
        (1, "z = Z(0 -> 1, d)\\nrepeat 2^n: z.out0", "z = Z(1 -> 0, d)\\nrepeat 2^n: z.in0"),
    ],
)
def test_lean_refuses_an_altered_tree(side: int, old: str, new: str, tmp_path: object) -> None:
    source = _with(_export(), f"T{side}", old, new)
    if side == 0:
        source = _with(source, "T0b", as_links(old), as_links(new))
    ok, output = L.check(source, f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_refuses_links_that_are_not_the_typed_tree(tmp_path: object) -> None:
    source = _with(_export(), "T0", "<- g3.out0, g4.out0", "<- g4.out0, g3.out0")
    ok, output = L.check(source, f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output
