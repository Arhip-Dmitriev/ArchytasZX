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

"""``main_text`` of texts with discards in a chain: Lean reads each discard as a trace over its wire
in every linked copy."""

from __future__ import annotations

import os
from functools import cache

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.kernel import ENCODING_ONLY_LINE

WALK = (
    "count n\nrepeat n as C: a, b, g\na = Z(1 -> 2, literal 2) phase{1: 1/8}\n"
    "b = X(1 -> 1, literal 2)\ng = G(1 -> 0, literal 2)\nwire a.out0 -- b.in0, a.out1 -- g.in0\n"
    "chain C: b.out0 -> a.in0\ninputs a.in0\noutputs b.out0"
)
LEGS = (
    "count n\nrepeat n as C: a, b, g\na = Z(1 -> 3, literal 2)\n"
    "b = X(1 -> 1, literal 2) phase{1: 1/2}\ng = G(1 -> 0, literal 2)\n"
    "wire a.out0 -- b.in0, a.out1 -- g.in0\nchain C: b.out0 -> a.in0\n"
    "inputs a.in0\noutputs b.out0, a.out2"
)
TURN = ("a.out0 -- b.in0, a.out1 -- g.in0", "a.out1 -- b.in0, a.out0 -- g.in0")
OPEN = "dim d\n" + WALK.replace(" phase{1: 1/8}", "").replace("literal 2", "d")
BARE = (
    "count n\nrepeat n as C: b = Z(1 -> 1, literal 2)\nchain C: b.out0 -> b.in0\n"
    "inputs b.in0\noutputs b.out0"
)
STATE = (
    "count n\nrepeat n as C: b = Z(1 -> 1, literal 2), s = X(0 -> 1, literal 2), "
    "g = G(1 -> 0, literal 2)\nwire s.out0 -- g.in0\nchain C: b.out0 -> b.in0\n"
    "inputs b.in0\noutputs b.out0\nscalar 2^(-n/2)"
)
PAIRS = {
    "open dimension": (OPEN, OPEN.replace(*TURN)),
    "no leg per copy": (STATE, BARE),
    "phase": (WALK, WALK.replace(" phase{1: 1/8}", "")),
    "leg": (LEGS, LEGS.replace(*TURN)),
}


@cache
def _export(name: str) -> tuple[str, str]:
    """The export of the pair ``name`` and the shell's lines before it."""
    session = Session()
    session.names["l"], session.names["r"] = (parse_dsl(x) for x in PAIRS[name])
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    source = next(t for t in texts if "theorem main" in t)
    return source, "\n".join(t for t in texts if t is not source)


@pytest.mark.parametrize("name", PAIRS)
def test_the_texts_are_stated_as_one_channel(name: str) -> None:
    source, lines = _export(name)
    said = 'theorem main_text (u_n : ℕ) : SameChain [("n", u_n)] T0 T1'
    if name == "open dimension":
        said = '(u_d u_n : ℕ) (h_d : 1 ≤ u_d) : SameChain [("d", u_d), ("n", u_n)] T0 T1'
    assert said in " ".join(source.split())
    head = " ".join(source[: source.index("-/")].split())
    for said in (lines, head):
        assert "SameChain of ArchytasZX/ReadDiscardFam.lean" in said
    assert "are the same channel" in lines and "T0 is as typed;" in lines
    assert ENCODING_ONLY_LINE not in lines


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", PAIRS)
def test_lean_proves_the_theorem_over_the_texts(name: str, tmp_path: object) -> None:
    text = _export(name)[0] + "\n#print axioms ArchytasZX.Export.main_text\n"
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert ok, output
    assert "main_text' depends on axioms: [propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("name", "old", "new"),
    [
        ("phase", *TURN),
        ("phase", "phase{1: 1/8}", "phase{1: 1/4}"),
        ("phase", "g = G(1 -> 0", "g = Z(1 -> 0"),
        ("phase", "b.out0 -> a.in0", "a.in0 -> b.out0"),
        ("phase", "repeat n as", "repeat 2*n as"),
        ("no leg per copy", "s.out0 -- g.in0", "g.in0 -- b.in0"),
        ("no leg per copy", "b = Z(1", "b = X(1"),
        ("leg", "outputs b.out0, a.out2", "outputs a.out2, b.out0"),
        ("leg", "phase{1: 1/2}", "phase{1: 1/4}"),
        ("leg", "chain C: b.out0", "chain C: a.out2"),
    ],
)
def test_lean_refuses_an_altered_text(name: str, old: str, new: str, tmp_path: object) -> None:
    source = _export(name)[0]
    at = source.index("def T0 : String")
    end = source.index("\n", at)
    assert old in source[at:end]
    text = source[:at] + source[at:end].replace(old, new, 1) + source[end:]
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output
