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

"""``certificate lean``: the export ends in ``main_text : Same T0 T1`` over the two diagram
texts, or stays as it is with the reason."""

from __future__ import annotations

import ast
import re

import pytest

from archytaszx.repl.commands import Session, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_text

GHZ = """dim d = 2
count n = 3
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = Z(1 -> 2, d)
g4 = X(2 -> 1, d)
wire g0.out0 -- g1.in0, g1.out0 -- g3.in0, g2.out0 -- g4.in0, g3.out1 -- g4.in1
repeat n: g2, g4
outputs g3.out0, g4.out0
scalar 1/sqrt(d)"""
GHZ_STATE = """dim d = 2
count n = 3
g = Z(0 -> 2, d)
repeat n: g.out1
scalar d^(-1/2)"""
FUSED = "dim d = 3\na = Z(1 -> 1, d) phase{1: 1/3, 2: 1/3}"
SPIDERS = """dim d = 3
a = Z(1 -> 1, d) phase{1: 1/3}
b = Z(1 -> 1, d) phase{2: 1/3}
c = Z(1 -> 1, d)
wire a.out0 -- b.in0, b.out0 -- c.in0
inputs a.in0
outputs c.out0"""


def _decided(left: str, right: str) -> Session:
    session = Session()
    a, b = parse_dsl(left), parse_dsl(right)
    session.names["lhs"], session.names["rhs"] = a, b
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs").ok
    return session


def _export(session: Session, command: str) -> tuple[str, list[str]]:
    out = run(session, command)
    assert out.ok
    text = "\n".join(str(b.text) for b in out.blocks if hasattr(b, "text"))
    lines = [x for x in text.splitlines() if x.startswith("lean: ")]
    return text, lines


def _literal(source: str, name: str) -> str:
    found = re.search(rf'^def {name} : String := (".*")$', source, re.MULTILINE)
    assert found is not None
    return str(ast.literal_eval(found[1]))


def test_the_typed_texts_are_the_ones_stated() -> None:
    source, lines = _export(_decided(GHZ, GHZ_STATE), "certificate lean")
    assert lines[0] == f"lean: {lean_text.stated(source)}"
    assert "theorem main_text : Same T0 T1 :=" in source
    assert _literal(source, "T0") == GHZ + "\n"
    assert _literal(source, "T1") == GHZ_STATE + "\n"
    assert "import ArchytasZX.ReadPage\n" in source


@pytest.mark.parametrize(
    ("left", "right"),
    [
        ("dim d = 2; a = Z(1 -> 1, d); scalar d", "dim d = 2; a = Z(1 -> 1, d); scalar 2"),
        (
            "a = Z(1 -> 1, 3); b = Z(1 -> 1, 2); inputs a.in0, b.in0; outputs a.out0, b.out0",
            "b = Z(1 -> 1, 2); a = Z(1 -> 1, 3); inputs a.in0, b.in0; outputs a.out0, b.out0",
        ),
    ],
)
def test_texts_equal_only_at_their_sizes_are_stated_as_typed(left: str, right: str) -> None:
    source, lines = _export(_decided(left, right), "certificate lean")
    assert lines[0] == f"lean: {lean_text.stated(source)}"
    assert _literal(source, "T0") == left + "\n"
    assert _literal(source, "T1") == right + "\n"


def test_a_theorem_for_every_value_is_taken_at_the_values_of_the_texts() -> None:
    source, _ = _export(_decided(GHZ, GHZ_STATE), "certificate lean")
    assert "main_diagrams (2 : ℕ) (3 : ℕ) (by decide)" in source


def test_notexts_leaves_the_texts_out() -> None:
    source, lines = _export(_decided(GHZ, GHZ_STATE), "certificate lean notexts")
    assert "main_text" not in source and "ArchytasZX.Read" not in source
    assert not any("text" in line for line in lines)


def test_an_export_over_texts_is_diagram_level() -> None:
    source, lines = _export(_decided(SPIDERS, FUSED), "certificate lean")
    assert kernel.ENCODING_ONLY_LINE not in lines
    assert kernel.diagram_level(source[source.index("import ") :])


def test_a_statement_lean_does_not_read_leaves_the_export_as_it_is(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(lean_text, "_UNREAD_WORDS", ("wire",))
    session = _decided(SPIDERS, FUSED)
    with_word, lines = _export(session, "certificate lean")
    without, _ = _export(session, "certificate lean notexts")
    assert lines[0] == f"lean: {lean_text.UNREAD}: the text has a wire statement"
    assert "main_text" not in with_word
    assert without.split("import ", 1)[1] in with_word


def test_a_long_text_goes_in_pieces_that_join_to_it(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lean_text, "READ_MOST", 0)
    monkeypatch.setattr(lean_text, "PIECE", 40)
    session = _decided(SPIDERS, FUSED)
    source, _ = _export(session, "certificate lean")
    pieces = re.findall(r"^def (T0_\w+) : String := ", source, re.MULTILINE)
    named = {n: _literal(source, n) for n in pieces}
    text = "".join(("    wire " if n == "T0_w0" else "") + named[n] for n in pieces)
    assert [r.strip() for r in text.splitlines()] == SPIDERS.splitlines()
    assert "theorem T0_side : Side false false" in source


def test_a_pair_of_other_wires_is_not_taken_for_the_proof() -> None:
    session = _decided(SPIDERS, FUSED)
    source, _ = _export(session, "certificate lean")
    body = source[source.index("import ") :]
    turned = SPIDERS.replace("a.out0 -- b.in0, b.out0 -- c.in0", "a.out0 -- c.in0, c.out0 -- b.in0")
    turned = turned.replace("outputs c.out0", "outputs b.out0")
    with pytest.raises(lean_text.TextUnread):
        lean_text.with_text(body, parse_dsl(turned), parse_dsl(FUSED))


def test_a_refutation_says_that_the_texts_are_not_read() -> None:
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(FUSED), parse_dsl(FUSED[:-3] + "2/3}")
    assert run(session, "load @lhs").ok
    run(session, "decide against @rhs")
    _, lines = _export(session, "certificate lean")
    assert lines[0].startswith(f"lean: {lean_text.UNREAD}: ")


HALVES = """dim d = 3
a = Z(1 -> 1, d) phase{1: 1/6}
b = Z(1 -> 1, d) phase{1: 1/6}
wire a.out0 -- b.in0
inputs a.in0
outputs b.out0"""


def _turned(phase: str) -> str:
    return f"dim d = 3\na = Z(1 -> 1, d) phase{{1: {phase}}}"


def _held() -> Session:
    session = _decided(HALVES, _turned("1/3"))
    session.names["same"] = parse_dsl(_turned("4/3"))
    session.names["other"] = parse_dsl(_turned("2/3"))
    return session


@pytest.mark.parametrize("command", ["decide", "prove"])
@pytest.mark.parametrize("name", ["same", "other"])
def test_a_comparison_that_fails_keeps_the_texts_of_the_held_proof(command: str, name: str) -> None:
    session = _held()
    assert not run(session, f"{command} against @{name} for q = 3").ok
    source, _ = _export(session, "certificate lean")
    assert _literal(source, "T0") == HALVES + "\n"
    assert _literal(source, "T1") == _turned("1/3") + "\n"


@pytest.mark.parametrize(
    "before", ["decide against @rhs", "decide against @other", "check against @other"]
)
def test_a_session_derivation_has_no_texts(before: str) -> None:
    session = _held()
    run(session, before)
    assert run(session, "certificate emit derivation").ok
    source, lines = _export(session, "certificate lean")
    assert "main_text" not in source
    assert f"lean: {lean_text.UNREAD}: the certificate is not of a compared pair" in lines


def test_renaming_rewriting_and_undo_leave_the_texts_with_the_proof() -> None:
    session = _held()
    for command in ("name rhs", "apply spider_fusion", "undo"):
        assert run(session, command).ok
    source, _ = _export(session, "certificate lean")
    assert _literal(source, "T0") == HALVES + "\n"
    assert _literal(source, "T1") == _turned("1/3") + "\n"


def test_loading_drops_the_proof_and_its_texts() -> None:
    session = _held()
    assert run(session, "load @other").ok
    source, _ = _export(session, "certificate lean")
    assert "main_text" not in source


def test_an_export_says_where_its_texts_come_from() -> None:
    noted = _turned("1/3") + "  # a third"
    source, lines = _export(_decided(HALVES, noted), "certificate lean")
    assert "T0 is as typed; T1 is as typed without its comments" in lines[0]
    assert "/-- The text of side 1, as typed without its comments. -/" in source
    session = Session()
    session.names["rhs"] = parse_dsl("a = Z(1 -> 1, 2)")
    assert run(session, "load sum_{k=0}^{2-1} |k><k|").ok
    assert run(session, "decide against @rhs").ok
    _, lines = _export(session, "certificate lean")
    assert "T0 is written by ArchytasZX; T1 is as typed;" in lines[0]


def test_texts_with_a_discard_are_said_to_be_the_same_channel() -> None:
    text = "dim d = 2\na = Z(1 -> 2, d)%s\nt = G(1 -> 0, d)\nwire a.out1 -- t.in0\n"
    text += "inputs a.in0\noutputs a.out0"
    source, lines = _export(_decided(text % " phase{1: 1/2}", text % ""), "certificate lean")
    assert "main_text : Same T0 T1" in source
    assert any("are the same channel;" in line for line in lines)


def test_the_line_claims_nothing_without_a_known_theorem() -> None:
    assert lean_text.stated("theorem main : A = B :=\n") is None
    assert lean_text.stated("theorem main_text : Other T0 T1 :=\n") is None


@pytest.mark.parametrize("name", ["T0", "Nat", "SameAt", "Same", "Read", "mult"])
def test_a_name_of_lean_in_a_text_stays_out_of_the_text_theorems(name: str) -> None:
    left, right = (
        t.replace("count n", f"count {name}").replace("repeat n", f"repeat {name}")
        for t in (GHZ, GHZ_STATE)
    )
    source, lines = _export(_decided(left, right), "certificate lean")
    assert lines[0] == f"lean: {lean_text.stated(source)}"
    theorems = [t.split(":=")[0] for t in source.split("## The texts")[1].split("theorem ")[1:]]
    assert not any(f"({name} : ℕ)" in t for t in theorems)
