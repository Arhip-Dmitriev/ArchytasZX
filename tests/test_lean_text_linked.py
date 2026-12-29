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

"""``main_text`` over texts with ``chain`` lines."""

from __future__ import annotations

import os
import re
from functools import cache

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from tests.test_lean_bounded import CASES
from tests.test_lean_periodic import PERIODIC
from tests.test_meeting import MEET

TURNED = (
    "count n\nrepeat n as A: u = Z(1 -> 1, literal 2) phase{1: 1/8}, "
    "v = X(1 -> 1, literal 2) phase{1: 1/8}\nwire u.out0 -- v.in0\n"
    "chain A: u.in0 -> v.out0\ninputs u.in0\noutputs v.out0"
)
LINE = (
    "dim d\ncount n\nh = Z(0 -> 1, d)\n"
    "repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)\n"
    "wire h.out0 -- v.in0, v.out1 -- f.in0, f.out0 -- w.in0\nchain V: w.out0 -> v.in0\n"
    "outputs v.out0, w.out0"
)
TWISTED = LINE.replace("v.out1 -- f", "v.out0 -- f").replace("puts v.out0", "puts v.out1")
PAIRS = {
    "open dimension": (LINE, TWISTED),
    "link both ways": (TURNED, TURNED.replace("u.in0 -> v.out0", "v.out0 -> u.in0")),
    **{f"meet {k}": v for k, v in MEET.items()},
    **{f"period {k}": v for k, v in PERIODIC.items()},
    **CASES,
}
_LEFT, _RIGHT = (
    re.sub(r"(\w+\.out\d+) -- (\w+\.in\d+)", r"\2 -- \1", text) for text in PAIRS["strip mirrored"]
)
PAIRS["strip mirrored, wires reversed"] = (_LEFT, _RIGHT)

STATED = [
    "open dimension",
    "meet fixed",
    "meet scalar",
    "meet one_chain",
    "chain undone",
    "dimension 3 undone",
    "2n against n doubled",
    "strip mirrored",
    "ring turned",
    "ring of 2n",
    "period s_chain",
]


@cache
def _export(name: str) -> tuple[str, str]:
    """The export of the pair ``name`` and the shell's lines before it."""
    session = Session()
    session.names["l"], session.names["r"] = (parse_dsl(x) for x in PAIRS[name])
    assert run(session, "load @l").ok
    assert run(session, "decide against @r").ok
    blocks = run(session, "certificate lean").blocks
    texts = [b.text for b in blocks if isinstance(b, Text)]
    source = next(t for t in texts if "theorem main" in t)
    return source, "\n".join(t for t in texts if t is not source)


@pytest.mark.parametrize("name", STATED)
def test_the_texts_of_linked_boxes_are_stated(name: str) -> None:
    source, _lines = _export(name)
    said = 'theorem main_text (u_n : ℕ) : SameAt [("n", u_n)] T0 T1'
    if name == "open dimension":
        said = '(u_d u_n : ℕ) (h_d : 1 ≤ u_d) : SameAt [("d", u_d), ("n", u_n)] T0 T1'
    assert said in " ".join(source.split())
    assert ("sideSL_ok" in source) == ("ring" in name)
    assert "were not read by Lean" not in source


@pytest.mark.parametrize(
    ("name", "reason"),
    [
        ("meet symbolic", "the proof is over the number s, t"),
        ("meet every_d", "the proof is over d, which the texts do not declare"),
        ("ring with scalars", "the scalars are read from a table by the residue of the count"),
        ("n + 1 against n and one", "the export rests on axioms"),
        ("link both ways", "the proof takes the links in another order or direction"),
        ("strip mirrored, wires reversed", "the proof lists the wires in another order"),
        ("period shifts", "the proof writes it with phases that depend on the count"),
    ],
)
def test_the_shell_and_the_file_say_why_a_linked_text_is_not_read(name: str, reason: str) -> None:
    source, lines = _export(name)
    head = " ".join(source[: source.index("-/")].split())
    assert "theorem main_text" not in source
    for said in (lines, head):
        assert "he diagram texts were not read by Lean: " in said and reason in said


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", STATED)
def test_lean_proves_the_theorem_over_the_texts(name: str, tmp_path: object) -> None:
    text = _export(name)[0] + "\n#print axioms ArchytasZX.Export.main_text\n"
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert ok, output
    assert "main_text' depends on axioms: [propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("name", "old", "new"),
    [
        ("chain undone", "chain A: v.out0 -> u.in0", "chain A: u.out0 -> u.in0"),
        ("chain undone", "phase{1: -1/8}", "phase{1: -1/4}"),
        ("chain undone", "repeat n as B", "repeat 2*n as B"),
        ("2n against n doubled", "repeat 2*n as A", "repeat 2*n + 1 as A"),
        ("strip mirrored", "u.out1 -- t.in1", "u.out2 -- t.in1"),
        ("strip mirrored", "outputs u.out0, t.out0", "outputs t.out0, u.out0"),
        ("ring turned", " cyclic", ""),
        ("ring turned", "u0.in0 cyclic", "u1.in0 cyclic"),
        ("ring of 2n", "repeat 2*n as A", "repeat 3*n as A"),
        ("ring of 2n", "phase{1: 1/3}", "phase{1: 2/3}"),
    ],
)
def test_lean_refuses_an_altered_linked_text(
    name: str, old: str, new: str, tmp_path: object
) -> None:
    source = _export(name)[0]
    at = source.index("def T0 : String")
    end = source.index("\n", at)
    assert old in source[at:end]
    text = source[:at] + source[at:end].replace(old, new, 1) + source[end:]
    ok, output = L.check(text, f"{tmp_path}/t.lean")
    assert not ok
    assert "t.lean:" in output and "build failed" not in output
