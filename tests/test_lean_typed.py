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

"""``main_typed``: Lean drops the comments of a typed text and fills in its omitted dimensions."""

from __future__ import annotations

import os

import pytest

from archytaszx.repl.blocktext import reads_as
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_text import _quote
from archytaszx.semantics.lean_typed import full_text

LONG = "q" * 90
TYPED = {
    f"dim {LONG}\na = F": f"dim {LONG}\na = F({LONG})\n",
    "a = Z(1 -> 1)  # one\n\n": "dim d\na = Z(1 -> 1, d)\n",
    "# sizes\ndim q, d\na = F\nb = Ti() # угол\n": "\ndim q, d\na = F(q)\nb = Ti(q)\n",
    "dim d; F = F(); c = Z(2->1)": "dim d; F = F(d); c = Z(2->1, d)\n",
    "a = Z(1 -> 1, 2) phase{1: 1/3} # F": "a = Z(1 -> 1, 2) phase{1: 1/3}\n",
    "dim e\na = F(e)\nb = X(1 -> 1)\na -> b -> T -> Ti": (
        "dim e\na = F(e)\nb = X(1 -> 1, e)\na -> b -> T(e) -> Ti(e)\n"
    ),
}

PAIRS = {
    "note": ("a = Z(1 -> 1, 2) phase{1: 1/3}  # третья\tpart", "a = Z(1 -> 1, 2) phase{1: 1/3}"),
    "every d": ("# top\na = Z(1 -> 1)\nb = Z(1 -> 1)\nwire a.out0 -- b.in0", "a = Z(1 -> 1) # one"),
}


def _source(name: str) -> str:
    return next(x for x in _said(*PAIRS[name]) if "theorem main" in x)


def _said(left: str, right: str) -> list[str]:
    session = Session()
    session.names["l"], session.names["r"] = parse_dsl(left), parse_dsl(right)
    for line in ("load @l", "decide against @r"):
        assert run(session, line).ok
    result = run(session, "certificate lean")
    return [b.text for b in result.blocks if isinstance(b, Text)]


@pytest.mark.parametrize("text", TYPED)
def test_the_full_text(text: str) -> None:
    assert full_text(text) == TYPED[text]


@pytest.mark.parametrize("text", [t for t in TYPED if "->" in t and "a -> b" not in t])
def test_the_full_text_says_the_same(text: str) -> None:
    assert reads_as(full_text(text), parse_dsl(text))


def test_the_statement_names_the_sides_read_as_typed() -> None:
    source = _source("note")
    assert "theorem main_typed : Same (full U0) T1 := by" in source
    assert f"def U0 : String := {_quote(PAIRS['note'][0])}\n" in source and "def U1 " not in source
    both = _source("every d")
    assert '(h_d : 0 < u_d) : SameAt [("d", u_d)] (full U0) (full U1) := by' in both


def test_a_blank_before_the_bracket_of_a_generator_without_its_dimension() -> None:
    said = "\n".join(_said("a = Z (1 -> 1)", "b = Z(1 -> 1)"))
    assert "a generator without its dimension has a blank before its bracket" in said
    assert "theorem main_text" not in said
    said = "\n".join(_said("dim d\na = Z (1 -> 1, d)", "b = Z(1 -> 1)"))
    assert "theorem main_text" in said
    two = "dim d\na = Z (1 -> 1, d); c = Z(1 -> 1); wire a.out0 -- c.in0"
    said = "\n".join(_said(f"{two}; inputs a.in0; outputs c.out0", "b = Z(1 -> 1)"))
    assert "theorem main_typed" in said


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_reads_the_full_text_alike(tmp_path: object) -> None:
    rows = "".join(f"#guard full {_quote(t)} == {_quote(full_text(t))}\n" for t in TYPED)
    source = f"import ArchytasZX.ReadTyped\nopen ArchytasZX.Read\n{rows}"
    ok, output = L.check(source, f"{tmp_path}/t.lean")
    assert ok, output
    ok, _output = L.check(source.replace("Ti(q)", "Ti(d)"), f"{tmp_path}/t.lean")
    assert not ok


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", PAIRS)
def test_lean_proves_the_typed_text_and_refuses_another(name: str, tmp_path: object) -> None:
    source = _source(name) + "\n#print axioms ArchytasZX.Export.main_typed\n"
    ok, output = L.check(source, f"{tmp_path}/t.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output
    old = f"def U0 : String := {_quote(PAIRS[name][0])}"
    assert old in source
    for bad in (old.replace("Z(1 -> 1", "X(1 -> 1", 1), old.replace("#", "")):
        ok, _output = L.check(source.replace(old, bad), f"{tmp_path}/t.lean")
        assert not ok
