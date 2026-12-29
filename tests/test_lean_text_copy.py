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

"""``main_text`` of exports whose phases read the copy index: Lean reads the index as one more open
name at each copy."""

from __future__ import annotations

import os
from functools import cache

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.kernel import diagram_level

STEPS = (
    "count n\nrepeat n as B index j: a, b\na = Z(1 -> 1, 2) phase{1: j/8}\nb = X(1 -> 1, 2)\n"
    "chain B: b.out0 -> a.in0\nwire a.out0 -- b.in0\ninputs a.in0\noutputs b.out0"
)
STEP = (
    "count n\nrepeat n as B index j: a\na = Z(1 -> 1, 2) phase{1: j/8}\n"
    "chain B: a.out0 -> a.in0\ninputs a.in0\noutputs a.out0"
)
TWICE = (
    "count n\na = Z(0 -> 1, literal 2)\nrepeat n as V index j: g = Z(1 -> 1, literal 2) "
    "phase{1: j/8}, m = Z(1 -> 1, literal 2) phase{1: j/8}, h = F(literal 2), "
    "x = Z(1 -> 2, literal 2)\nwire a.out0 -- h.in0, h.out0 -- g.in0, g.out0 -- m.in0, "
    "m.out0 -- x.in0\nchain V: x.out0 -> h.in0\noutputs x.out1, x.out0"
)
ONCE = (
    "count n\na = Z(0 -> 1, literal 2)\nrepeat n as V index j: g = Z(1 -> 1, literal 2) "
    "phase{1: j/4}, h = F(literal 2), x = Z(1 -> 2, literal 2)\n"
    "wire a.out0 -- h.in0, h.out0 -- g.in0, g.out0 -- x.in0\n"
    "chain V: x.out0 -> h.in0\noutputs x.out1, x.out0"
)
WEIGHTED = (
    "count n\nrepeat n as A index j: u = Z(1 -> 1, literal 2) weight{1: j + 2}\n"
    "chain A: u.out0 -> u.in0\ninputs u.in0\noutputs u.out0"
)
UNDONE = (
    "count n\nrepeat n as A index j: u = Z(1 -> 1, literal 2) phase{1: j/8}, "
    "v = Z(1 -> 1, literal 2) phase{1: -j/8}\nwire u.out0 -- v.in0\n"
    "chain A: v.out0 -> u.in0\ninputs u.in0\noutputs v.out0"
)
PLAIN = (
    "count n\nrepeat n as A: u = Z(1 -> 1, literal 2)\nchain A: u.out0 -> u.in0\n"
    "inputs u.in0\noutputs u.out0"
)
PAIRS = {
    "step": (STEPS, STEP),
    "legs": (TWICE, ONCE),
    "index on the left": (UNDONE, PLAIN),
    "index on the right": (PLAIN, UNDONE),
}


@cache
def _export(name: str) -> str:
    """The export of the pair ``name``."""
    session = Session()
    session.names["l"], session.names["r"] = (parse_dsl(x) for x in PAIRS[name])
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    return next(t for t in texts if "theorem main" in t)


@pytest.mark.parametrize("name", PAIRS)
def test_the_texts_with_a_copy_index_are_stated(name: str) -> None:
    source = _export(name)
    assert 'theorem main_text (u_n : ℕ) : SameBy [("n", u_n)] T0 T1' in source
    assert diagram_level(source)
    texts = [source[source.index(f"def T{i} : String") :].split("\n", 1)[0] for i in (0, 1)]
    assert ["index j" in text for text in texts] == ["index j" in text for text in PAIRS[name]]


def test_a_weight_that_reads_the_index_is_not_stated() -> None:
    session = Session()
    session.names["l"] = session.names["r"] = parse_dsl(WEIGHTED)
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    assert not any("theorem main_text" in t for t in texts)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", PAIRS)
def test_lean_proves_the_theorem_over_the_texts(name: str, tmp_path: object) -> None:
    text = _export(name) + "\n#print axioms ArchytasZX.Export.main_text\n"
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert ok, output
    assert "main_text' depends on axioms: [propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("name", "old", "new"),
    [
        ("step", " index j", ""),
        ("step", "index j", "index i"),
        ("step", "phase{1: j/8}", "phase{1: j/4}"),
        ("step", "phase{1: j/8}", "phase{1: (j + 1)/8}"),
        ("step", "phase{1: j/8}", "phase{1: 1/8}"),
        ("step", "b = X(1 -> 1, 2)", "b = X(1 -> 1, 2) phase{1: j/8}"),
        ("step", "repeat n as B", "repeat 2*n as B"),
        ("legs", "outputs x.out1, x.out0", "outputs x.out0, x.out1"),
    ],
)
def test_lean_refuses_an_altered_text(name: str, old: str, new: str, tmp_path: object) -> None:
    source = _export(name)
    for side in ("T0", "T0b"):
        at = source.index(f"def {side} : String")
        end = source.index("\n", at)
        source = source[:at] + source[at:end].replace(old, new, 1) + source[end:]
    ok, output = L.check(source, f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output
