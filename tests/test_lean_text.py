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
from sympy import Rational  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.repl.commands import Session, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_text
from archytaszx.semantics.lean_net import parameter_name
from archytaszx.semantics.lean_read import unread

from . import test_lean_idx
from .test_tree_w_fusion import CIRCUIT, SPEC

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


@pytest.mark.parametrize(
    ("text", "proof"),
    [(SPIDERS, ".of_rise"), (re.sub(r"\ba\b", "z", SPIDERS), ".of_rank")],
)
def test_a_long_text_goes_in_pieces_that_join_to_it(
    monkeypatch: pytest.MonkeyPatch, text: str, proof: str
) -> None:
    monkeypatch.setattr(lean_text, "READ_MOST", 0)
    monkeypatch.setattr(lean_text, "PIECE", 40)
    source, _ = _export(_decided(text, FUSED), "certificate lean")
    pieces = re.findall(r"^def (T0_\w+) : String := ", source, re.MULTILINE)
    named = {n: _literal(source, n) for n in pieces}
    joined = "".join(("    wire " if n == "T0_w0" else "") + named[n] for n in pieces)
    assert [r.strip() for r in joined.splitlines()] == text.splitlines()
    assert re.search(rf"theorem T0_L : Legs B0 \w+ := {re.escape(proof)} ", source)
    assert "theorem T0_side : Side false false" in source


@pytest.mark.parametrize(
    "text",
    [
        "\n".join(r for r in SPIDERS.splitlines() if not r.startswith("inputs")),
        "\n".join(r for r in SPIDERS.splitlines() if not r.startswith("outputs")),
    ],
)
def test_a_long_text_that_does_not_list_its_legs_is_read_as_one(
    monkeypatch: pytest.MonkeyPatch, text: str
) -> None:
    monkeypatch.setattr(lean_text, "READ_MOST", 0)
    source, _ = _export(_decided(text, FUSED), "certificate lean")
    assert "theorem main_text" in source and "def T0_a : String" not in source


def test_a_pair_of_other_wires_is_not_taken_for_the_proof() -> None:
    session = _decided(SPIDERS, FUSED)
    source, _ = _export(session, "certificate lean")
    body = source[source.index("import ") :]
    turned = SPIDERS.replace("a.out0 -- b.in0, b.out0 -- c.in0", "a.out0 -- c.in0, c.out0 -- b.in0")
    turned = turned.replace("outputs c.out0", "outputs b.out0")
    with pytest.raises(lean_text.TextUnread):
        lean_text.with_text(body, parse_dsl(turned), parse_dsl(FUSED))


OPEN = "dim d\ng = F(d)\nh = F(d)\nwire g.out0 -- h.in0\ninputs g.in0\noutputs h.out0"
TURNED = "dim d\ng = X(1 -> 1, d) phase{k: k/d}"
OPEN_GHZ = GHZ.replace("d = 2", "d").replace("n = 3", "n")
OPEN_STATE = GHZ_STATE.replace("d = 2", "d").replace("n = 3", "n")


def _refuted(left: str, right: str) -> Session:
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @lhs").ok
    run(session, "decide against @rhs")
    return session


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
    assert "main_typed states the same of the whole typed text, U1;" in lines[0]
    assert _literal(source, "U1") == noted
    assert "\ntheorem main_typed : Same T0 (full U1) := by\n" in source
    session = Session()
    session.names["rhs"] = parse_dsl("a = Z(1 -> 1, 2)")
    assert run(session, "load sum_{k=0}^{2-1} |k><k|").ok
    assert run(session, "decide against @rhs").ok
    _, lines = _export(session, "certificate lean")
    assert "T0 is written by ArchytasZX; T1 is as typed;" in lines[0]


@pytest.mark.parametrize(
    ("left", "right", "full", "sizes"),
    [
        ("dim d = 3; a = Z(1 -> 1)", "a = Z(1 -> 1, 3)", "dim d = 3; a = Z(1 -> 1, d)", "at the"),
        ("a = Z(1 -> 1)", "dim d; a = Z(1 -> 1, d)", "dim d\na = Z(1 -> 1, d)", "for every d >= 1"),
        ("dim q = 3; a = F", "dim q = 3; a = F(q)", "dim q = 3; a = F(q)", "at the"),
        ("dim q = 3; F = F()", "dim q = 3; a = F(q)", "dim q = 3; F = F(q)", "at the"),
    ],
)
def test_an_omitted_dimension_is_filled_in(left: str, right: str, full: str, sizes: str) -> None:
    source, lines = _export(_decided(left, right), "certificate lean")
    assert _literal(source, "T0") == full + "\n"
    said = "T0 is as typed, its omitted dimension filled in"
    assert f"{said}; T1 is as typed; main_typed" in lines[0]
    assert _literal(source, "U0") == left
    assert f"T1, {sizes}" in lines[0]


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


def _stated(source: str) -> str:
    found = re.search(r"^theorem main_text ([\s\S]*?) :=", source, re.MULTILINE)
    assert found is not None
    return " ".join(found[1].split())


def test_texts_with_open_names_are_the_same_for_every_value() -> None:
    source, lines = _export(_decided(OPEN_GHZ, OPEN_STATE), "certificate lean")
    assert "T0 and T1, for every d >= 1 and every n >= 0, are the same tensor;" in lines[0]
    said = '(u_d u_n : ℕ) (h_d : 0 < u_d) : SameAt [("d", u_d), ("n", u_n)] T0 T1'
    assert _stated(source) == said
    assert _literal(source, "T0") == OPEN_GHZ + "\n"
    assert "import ArchytasZX.ReadSym\n" in source


def test_a_refutation_without_open_names_is_over_the_texts() -> None:
    source, lines = _export(_refuted(FUSED, FUSED[:-3] + "2/3}"), "certificate lean")
    assert any("at the sizes they give, are different tensors;" in line for line in lines)
    assert _stated(source) == ": Differ T0 T1"
    assert "theorem main_not_same : ¬ Same T0 T1 := not_sameAt main_text" in source


def test_a_refutation_of_open_names_names_the_values() -> None:
    source, lines = _export(_refuted(OPEN, TURNED), "certificate lean")
    found = re.fullmatch(r': DifferAt \[\("d", (\d+)\)\] T0 T1', _stated(source))
    assert found is not None
    assert any(f"T0 and T1, at d = {found[1]}, are different tensors;" in line for line in lines)


@pytest.mark.parametrize("pair", [(GHZ, GHZ_STATE), (SPIDERS, FUSED), (OPEN_GHZ, OPEN_STATE)])
def test_an_equal_pair_has_no_theorem_that_it_differs(pair: tuple[str, str]) -> None:
    source, _ = _export(_decided(*pair), "certificate lean")
    assert "Differ" not in source and "main_not_same" not in source


def test_an_export_over_axioms_has_no_theorem_over_the_texts() -> None:
    source, _ = _export(_decided(SPIDERS, FUSED), "certificate lean notexts")
    held = source[source.index("import ") :].replace(
        "\ntheorem ", "\naxiom held : True\n\ntheorem ", 1
    )
    with pytest.raises(lean_text.TextUnread, match="rests on axioms"):
        lean_text.with_text(held, parse_dsl(SPIDERS), parse_dsl(FUSED))


def test_open_names_are_read_at_given_values_only() -> None:
    assert unread(OPEN + "\n", {"d": 3}) is None
    assert unread(OPEN + "\n") == "the Lean reader does not read the name d without a value"
    assert unread(OPEN.replace("dim d", "dim d = 3") + "\n", {"d": 3}) is not None
    assert unread(OPEN + "\n", {"d": 0}) is not None
    assert unread(OPEN + "\n", {"d": 3, "pi": 1}) is not None


PLUS = """dim d = 2
count n = 3
g0 = X(0 -> 1, d)
g1 = F(d)
wire g0.out0 -- g1.in0
repeat n: g0, g1
outputs g1.out0
scalar ((d - 4)*(d - 3)*(d - 2)*(d - 1) + 1)/d^(n/2)"""
PLUS_STATE = """dim d = 2
count n = 3
repeat n: Z(0 -> 1, d)
scalar d^(-n/2)"""


def test_named_scalars_are_opened_before_they_are_compared() -> None:
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(PLUS), parse_dsl(PLUS_STATE)
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs for d = 2, n = 3").ok
    source, _ = _export(session, "certificate lean")
    last = source[source.index("theorem main_text ") :]
    names = re.findall(r"def (main_s\w) ", source)
    assert names
    assert f"simp only [{', '.join(names)}]; scal_form 2" in last


CERT = "certificate lean"
STAR = "dim d\ncount n\ng = Z(0 -> 2, d)\nrepeat n: g.out1\nscalar "


def _starred(name: str, scalar: str) -> str:
    text = STAR.replace("count n", f"count {name}").replace("repeat n", f"repeat {name}")
    return text + scalar.replace("n", name)


@pytest.mark.parametrize("name", ["T0", "Nat", "SameAt", "Read", "mult", "k", "u_d", "rt"])
def test_an_open_name_of_lean_is_only_in_the_strings(name: str) -> None:
    source, _ = _export(_decided(_starred(name, "d^(-1/2)"), _starred(name, "1/sqrt(d)")), CERT)
    assert _stated(source) == (
        f'(u_d u_{name} : ℕ) (h_d : 0 < u_d) : SameAt [("d", u_d), ("{name}", u_{name})] T0 T1'
    )


@pytest.mark.parametrize(
    ("clause", "scalars"),
    [("k >= 1", ("0^n", "0")), ("k = 2*m + 1", ("(-1)^n", "-1")), ("k = 2*m", ("(-1)^n", "1"))],
)
def test_a_proof_for_some_sizes_gives_no_theorem_for_all(
    clause: str, scalars: tuple[str, str]
) -> None:
    session = Session()
    left, right = (_starred("k", s) for s in scalars)
    session.names["lhs"], session.names["rhs"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @lhs").ok
    assert run(session, f"decide against @rhs for {clause}").ok
    source, lines = _export(session, CERT)
    assert "main_text" not in source and not any("main_text states" in line for line in lines)
    assert any("which the texts do not declare" in line for line in lines)


WIRES = "dim a, b\ng = Z(1 -> 1, a)\nh = Z(1 -> 1, b)\ninputs g.in0, h.in0\noutputs g.out0, h.out0"
JOINED = """dim a, b
g = Z(1 -> 1, a)
f = Z(1 -> 1, a)
h = Z(1 -> 1, b)
wire g.out0 -- f.in0
inputs g.in0, h.in0
outputs f.out0, h.out0"""


def test_two_open_dimensions_have_two_hypotheses() -> None:
    source, lines = _export(_decided(JOINED, WIRES), CERT)
    said = '(u_a u_b : ℕ) (h_a : 0 < u_a) (h_b : 0 < u_b) : SameAt [("a", u_a), ("b", u_b)] T0 T1'
    assert _stated(source) == said
    assert "for every a >= 1 and every b >= 1, are the same tensor;" in lines[0]


@pytest.mark.parametrize(
    "main",
    [
        '(u_n : ℕ) (h : 2 ≤ u_n) : SameAt [("n", u_n)]',
        '(u_n u_m : ℕ) : SameAt [("n", u_n)]',
        '(u_n : ℕ) : SameAt [("n", u_n + 1)]',
        "(u_n : ℕ) : Same",
        "(h : False) : Same",
    ],
)
def test_the_line_claims_nothing_of_another_statement(main: str) -> None:
    assert lean_text.stated(f"theorem main_text {main} T0 T1 := by\n") is None


def test_statements_on_one_line_leave_the_same_names_open() -> None:
    left, right = (t.replace("\n", "; ") for t in (OPEN_GHZ, OPEN_STATE))
    source, _ = _export(_decided(left, right), CERT)
    assert _stated(source).endswith('SameAt [("d", u_d), ("n", u_n)] T0 T1')


def _path(count: int) -> str:
    wires = ", ".join(f"a{i}.out0 -- a{i + 1}.in0" for i in range(count - 1))
    nodes = [f"a{i} = Z(1 -> 1, 2)" for i in range(count)]
    return "\n".join([*nodes, f"wire {wires}", "inputs a0.in0", f"outputs a{count - 1}.out0"])


W_NODE = "w = W(1 -> 2, 2)"
W_WIRED = """w = W(1 -> 2, 2)
a = Z(1 -> 1, 2)
wire w.out0 -- a.in0
inputs w.in0
outputs a.out0, w.out1"""
WEIGHTS = """a = Z(1 -> 1, 2) weight {1: 2}
b = Z(1 -> 1, 2) weight {1: 3}
wire a.out0 -- b.in0
inputs a.in0
outputs b.out0"""
CHAIN = """dim d = 2
count n = 3
g = Z(1 -> 1, d)
repeat n as c: g
chain c: g.out0 -> g.in0
inputs g.in0
outputs g.out0"""
PHASED = " phase{1: 1/2}"


def test_phases_at_many_levels_are_refused_at_a_plain_dimension() -> None:
    node = "Z(1 -> 1, 50000)"
    left = f"a = {node} phase{{k: k/7}}\nb = {node}\nwire a.out0 -- b.in0"
    source, lines = _export(_decided(left, f"a = {node} phase{{k: k/7}}"), CERT)
    assert "main_text" not in source
    assert "more than 40000 levels" in " ".join(lines)


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (_path(150), "b = Z(1 -> 1, 2)"),
        (W_WIRED, W_NODE),
        (WEIGHTS, "c = Z(1 -> 1, 2) weight {1: 6}"),
    ],
)
def test_long_texts_w_nodes_and_weights_are_stated(left: str, right: str) -> None:
    source, lines = _export(_decided(left, right), CERT)
    assert _stated(source) == ": Same T0 T1"
    assert "at the sizes they give, are the same tensor;" in lines[0]


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (_path(150), f"b = Z(1 -> 1, 2){PHASED}"),
        (W_WIRED.replace("a = Z(1 -> 1, 2)", f"a = Z(1 -> 1, 2){PHASED}"), W_NODE),
        (CHAIN, f"dim d = 2\nb = Z(1 -> 1, d){PHASED}"),
    ],
)
def test_long_texts_w_nodes_and_chains_that_differ_are_stated(left: str, right: str) -> None:
    source, lines = _export(_refuted(left, right), CERT)
    assert _stated(source) == ": Differ T0 T1"
    assert any("at the sizes they give, are different tensors;" in line for line in lines)


def test_a_chain_proof_over_axioms_says_that_no_text_is_read() -> None:
    source, lines = _export(_decided(CHAIN, "dim d = 2\nb = Z(1 -> 1, d)"), CERT)
    assert "main_text" not in source
    assert any(line.startswith(f"lean: {lean_text.UNREAD}: ") for line in lines)


def test_saved_and_loaded_sides_keep_their_texts() -> None:
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(HALVES), parse_dsl(_turned("1/3"))
    for command in ("load @lhs", "save kept", "load @rhs", "load @kept", "decide against @rhs"):
        assert run(session, command).ok
    source, _ = _export(session, CERT)
    assert _literal(source, "T0") == HALVES + "\n"
    assert _literal(source, "T1") == _turned("1/3") + "\n"


def test_diagrams_built_in_python_are_said_to_be_written_out() -> None:
    session = Session()
    dim = Dim.concrete(2)
    for name in ("lhs", "rhs"):
        built = Diagram()
        node = built.add_node(Z_SPIDER, input_dims=[dim], output_dims=[dim])
        built.set_phase(node, PhaseVector(dim, {1: Phase.turns(Rational(1, 3))}))
        built.set_boundary_inputs([PortRef(node, Direction.INPUT, 0)])
        built.set_boundary_outputs([PortRef(node, Direction.OUTPUT, 0)])
        session.names[name] = built
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs").ok
    source, lines = _export(session, CERT)
    assert _stated(source) == ": Same T0 T1"
    assert "T0 is written by ArchytasZX; T1 is written by ArchytasZX;" in lines[0]


def test_names_of_two_letters_or_more_get_a_prefix_in_the_proof() -> None:
    names = ["d", "n2", "theta", "phi1", "rt", "D0", "N", "Nat", "p_rt", "d_1", "k", "h"]
    variables = [parameter_name(x) for x in names]
    assert variables[:4] == names[:4]
    assert variables[4:] == [f"p_{x}" for x in names[4:]]
    assert len(set(variables)) == len(names)
    assert parameter_name("table_n") == "p_table_n"
    assert parameter_name("table.n") == "table_n"


@pytest.mark.parametrize("name", ["alg_theta", "opaque_1", "x_lean_1"])
def test_a_parameter_of_the_exporter_is_no_open_name_of_a_text(name: str) -> None:
    left, right = (
        t.replace("count n", f"count {name}").replace("repeat n", f"repeat {name}")
        for t in (OPEN_GHZ, OPEN_STATE)
    )
    source, lines = _export(_decided(left, right), "certificate lean")
    assert "main_text" not in source
    assert any("not read" in line for line in lines)


@pytest.mark.parametrize("name", ["Nat", "theta", "rt", "D0", "table_n", "k_1"])
def test_an_open_name_is_read_with_its_code_apart_from_its_value(name: str) -> None:
    left, right = (
        t.replace("count n", f"count {name}").replace("repeat n", f"repeat {name}")
        for t in (OPEN_GHZ, OPEN_STATE)
    )
    source, _ = _export(_decided(left, right), "certificate lean")
    code = int.from_bytes(name.encode(), "big")
    assert f'SameAt [("d", u_d), ("{name}", u_{name})] T0 T1' in source
    assert f"[100, {code}] [(u_d + 1), u_{name}]" in source
    assert f"({parameter_name(name)} : ℕ)" in source


@pytest.mark.parametrize("name", ["x_1", "k_0", "k_1", "x_n", "xi_1", "table_a", "lift_d"])
def test_a_size_with_a_value_may_have_any_legal_name(name: str) -> None:
    left, right = (
        t.replace("dim d", f"dim {name}").replace(", d)", f", {name})") for t in (SPIDERS, FUSED)
    )
    source, lines = _export(_decided(left, right), "certificate lean")
    assert "theorem main_text : Same T0 T1" in source, lines


def test_a_number_of_the_text_stands_for_no_open_name() -> None:
    left = "dim d = 10007, e\na = Z(1 -> 1, d*e)\nb = Z(1 -> 1, d*e)\nwire a.out0 -- b.in0"
    source, _ = _export(_decided(left, "dim d = 10007, e\na = Z(1 -> 1, d*e)"), "certificate lean")
    assert "theorem main_text" in source
    assert "u_e := 10007" not in source


def test_the_reason_names_the_limit_and_the_unused_name() -> None:
    names = "abcpqr"
    spiders = "\n".join(f"z{x} = Z(1 -> 1, {x})" for x in names)
    legs = ", ".join(f"z{x}.in0" for x in names)
    outs = ", ".join(f"z{x}.out0" for x in names[1:])
    six = f"dim {chr(44).join(names)}\n{spiders}\ninputs {legs}\noutputs za.out0, {outs}"
    more = six.replace("outputs za.out0", "outputs w.out0").replace(
        "\ninputs", "\nw = Z(1 -> 1, a)\nwire za.out0 -- w.in0\ninputs"
    )
    source, lines = _export(_decided(more, six), "certificate lean")
    assert "main_text" not in source
    assert any("more than 5 names open" in x for x in lines)
    left = "dim d, e\na = Z(1 -> 1, d)\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0"
    source, lines = _export(_decided(left, "dim d\na = Z(1 -> 1, d)"), "certificate lean")
    assert "main_text" not in source
    assert any("does not speak of e" in x for x in lines)


def test_a_refutation_at_no_copies_names_the_count() -> None:
    left = OPEN_GHZ.replace("dim d", "dim d = 2").replace("scalar 1/", "scalar 2/")
    right = OPEN_STATE.replace("dim d", "dim d = 2")
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @lhs").ok
    run(session, "decide against @rhs")
    source, lines = _export(session, "certificate lean")
    assert "refuted exactly at d = 2, n = 0" in " ".join(lines)
    assert 'theorem main_text : DifferAt [("n", 0)] T0 T1' in source


LINKED = """dim d = 2
count n = 3
repeat j<n as V: v = Z(1 -> 1, d)
link v.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[j] when j=0
outputs v.out0[j] when j+1=n"""
RANGED = "dim d = 2\nrepeat j<3 as V: v = Z(1 -> 1, d)\ninputs v.in0[j]\noutputs v.out0[j]"


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (LINKED, "a = Z(1 -> 1, 2)"),
        ("a = Z(1 -> 1, 2)", LINKED),
        (RANGED, RANGED),
    ],
)
def test_texts_with_general_boxes_are_refused(left: str, right: str) -> None:
    source, lines = _export(_decided(left, right), CERT)
    assert "main_text" not in source
    assert "a link, a when or a repeat over a range" in " ".join(lines)


def test_a_refuted_text_with_a_link_is_refused() -> None:
    session = Session()
    session.names["lhs"] = parse_dsl(LINKED)
    session.names["rhs"] = parse_dsl("a = X(1 -> 1, 2) phase{1: 1/2}")
    assert run(session, "load @lhs").ok
    assert not run(session, "decide against @rhs").ok
    source, lines = _export(session, CERT)
    assert "main_text" not in source
    assert "a link, a when or a repeat over a range" in " ".join(lines)


def _spider_pair(head: str, dim: str, left: str, right: str) -> tuple[str, str]:
    return (
        f"{head}\na = Z(1 -> 1, {dim}) phase{{{left}}}\nb = Z(1 -> 1, {dim})\nwire a.out0 -- b.in0",
        f"{head}\na = Z(1 -> 1, {dim}) phase{{{right}}}",
    )


@pytest.mark.parametrize("head", ["dim d = 3", "dim d"])
@pytest.mark.parametrize(
    "phase", ["k: k*pi", "1: sqrt(4)", "k: k*4^(1/2)/3", "k: k*4^((1/2))/3", "k: k*4^(((1/2)))/3"]
)
def test_a_phase_with_a_root_or_pi_is_refused(head: str, phase: str) -> None:
    source, lines = _export(_decided(*_spider_pair(head, "d", phase, phase)), CERT)
    assert "main_text" not in source
    assert "a phase has pi, a root or a fractional power" in " ".join(lines)


@pytest.mark.parametrize("phase", ["k: k*d^-1", "k: k/d^(n-1)"])
def test_a_phase_over_another_power_of_an_open_size_is_refused(phase: str) -> None:
    pair = _spider_pair("dim d\ncount n", "d^n", phase, phase)
    source, lines = _export(_decided(*pair), CERT)
    assert "main_text" not in source
    assert "whose exponent is not a sum of sizes" in " ".join(lines)


@pytest.mark.parametrize(
    ("left", "right"),
    [("k: k/d^(n+1)", "k: k/(d*d^n)"), ("k: k/d^(2*n)", "k: k/(d^n)^2")],
)
def test_a_phase_over_one_size_written_in_two_ways_is_stated(left: str, right: str) -> None:
    pair = _spider_pair("dim d\ncount n", "d^(n+1)", left, right)
    source, _ = _export(_decided(*pair), CERT)
    assert "theorem main_text" in source


def test_a_proof_at_a_given_size_names_the_open_size() -> None:
    session = Session()
    spider = "dim d\na = Z(1 -> 1, d)"
    session.names["lhs"] = parse_dsl(f"{spider}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0")
    session.names["rhs"] = parse_dsl(spider)
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs for d = 2").ok
    source, lines = _export(session, "certificate lean")
    assert "main_text" not in source
    assert "the proof is only at given sizes, and a text leaves d open" in " ".join(lines)


@pytest.mark.parametrize("name", ["ghz", "tree"])
def test_a_theorem_over_index_words_or_trees_says_that_it_is_over_templates(name: str) -> None:
    pair = test_lean_idx.SIDES[name][:2] if name == "ghz" else (CIRCUIT, SPEC)
    source, lines = _export(_decided(*pair), CERT)
    assert "main_text" not in source
    said = "the theorem is over templates and their copies, at every count"
    assert f"lean: {lean_text.UNREAD}: {said}" in lines


def test_a_theorem_over_ranges_of_indices_says_so() -> None:
    source = "import ArchytasZX\n\nnamespace General\n\ntheorem main : True := trivial\n"
    with pytest.raises(lean_text.TextUnread, match="over ranges of indices that the program made"):
        lean_text._ending(source, {}, {})
