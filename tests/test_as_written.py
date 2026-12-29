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

"""Comparisons of sides whose texts give their sizes: the answer and the certificate are about
those sizes, and the general form has its own line."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Outcome, Session, format_outcome, run
from archytaszx.repl.embed import Program
from archytaszx.repl.parser import ParseError, parse_diagram, parse_dsl
from archytaszx.repl.printer import NotationMode
from archytaszx.semantics import decide as decide_module
from archytaszx.semantics import kernel
from archytaszx.semantics.as_written import LEG_LIMIT, NODE_LIMIT, joined
from archytaszx.semantics.decide import (
    Decision,
    DecisionMethod,
    EqualityVerdict,
    _symbol_table,
    decide_equal,
    decide_general,
)
from archytaszx.semantics.prove import ProofStatus, prove, prove_exhaustive, prove_general
from archytaszx.semantics.residue_check import residue_check

FOURIER2 = "a = F({0}); b = F({0}); wire a.out0 -- b.in0; inputs a.in0; outputs b.out0"
SCALED = "dim d = 2; a = Z(1 -> 1, d); scalar {0}"
A3B2 = "a = Z(1 -> 1, 3); b = Z(1 -> 1, 2); inputs a.in0, b.in0; outputs a.out0, b.out0"
B2A3 = "b = Z(1 -> 1, 2); a = Z(1 -> 1, 3); inputs a.in0, b.in0; outputs a.out0, b.out0"
A2B3 = "a = Z(1 -> 1, 2); b = Z(1 -> 1, 3); inputs a.in0, b.in0; outputs a.out0, b.out0"
LEGS = "count n = {0}; a = Z(0 -> 1, d); box p x n ports a.out0"
UNUSED = (
    "count n = {0}; a = Z(0 -> 1, d); b = Z(1 -> 0, literal 1); c = Z(0 -> 1, literal 1); "
    "wire c.out0 -- b.in0; box p x n nodes b, c; outputs a.out0"
)


def compared(left: str, right: str, command: str = "decide", tail: str = "") -> tuple[Session, str]:
    """The session and the printed answer of ``command`` on ``left`` against ``right``."""
    session = Session()
    assert run(session, f"load {left}").ok
    out: Outcome = run(session, f"{command} against {right}{tail}")
    return session, format_outcome(out, NotationMode.DIRAC)


@pytest.mark.parametrize(
    ("left", "right", "head", "general"),
    [
        (
            "sum_{k=0}^{3-1} |k,k>",
            "sum_{k=0}^{2-1} |k,k>",
            "unequal as written (left: d = 3; right: d = 2) by interface",
            "general form: equal for every d by normal_form",
        ),
        (
            SCALED.format("d"),
            SCALED.format(2),
            "equal as written (d = 2) by",
            "general form: not equal in general: they differ at d = 1",
        ),
        (
            SCALED.format("d"),
            SCALED.format(3),
            "unequal as written (d = 2) by",
            "general form: not equal in general: they differ at d = 1",
        ),
        (
            FOURIER2.format(2),
            "a = Z(1 -> 1, 2)",
            "equal as written (d = 2) by",
            "general form: not equal in general: they differ at d = 3",
        ),
        (
            A3B2,
            B2A3,
            "equal as written (left: d = 3, d1 = 2; right: d = 2, d1 = 3) by",
            "general form: not equal in general: they differ at",
        ),
        (
            A3B2,
            A2B3,
            "unequal as written (left: d = 3, d1 = 2; right: d = 2, d1 = 3) by interface",
            "general form: equal for every d, d1 by",
        ),
        (
            LEGS.format(3),
            LEGS.format(2),
            "unequal as written (left: n = 3; right: n = 2) by interface",
            "general form: equal for every d, n by",
        ),
        (
            UNUSED.format(3),
            UNUSED.format(2),
            "equal as written (left: n = 3; right: n = 2) by",
            "general form: equal for every d, n by",
        ),
        (LEGS.format(3), "a = Z(0 -> 3, d)", "equal as written (n = 3) by", "general form: not"),
    ],
)
def test_the_answer_is_about_the_written_sizes(
    left: str, right: str, head: str, general: str
) -> None:
    session, text = compared(left, right)
    assert text.startswith(f"decide: {head}")
    assert text.splitlines()[-1].startswith(general)
    proof = session.last_proof
    assert isinstance(proof, kernel.Refutation) == head.startswith("unequal")
    out = format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)
    assert "theorem main" in out
    assert "uncertified" not in out


def test_equal_values_keep_the_general_answer() -> None:
    state = "sum_{k=0}^{3-1} |k,k>"
    _session, text = compared(state, state)
    assert text.startswith("decide: equal by normal_form")
    assert "as written" not in text
    _session, text = compared(state, "sum_{k=0}^{d-1} |k,k>")
    assert text.startswith("decide: unequal") and "counterexample: d = 2" in text
    _session, text = compared(FOURIER2.format(3), "a = Z(1 -> 1, 3)")
    assert text.startswith("decide: unequal by")
    assert "counterexample: d = 3" in text


def test_a_refutation_is_pinned_at_the_written_sizes() -> None:
    session, _text = compared("a = Z(1 -> 1, 2); scalar 2", "a = Z(1 -> 1, 2)")
    proof = session.last_proof
    assert isinstance(proof, kernel.Refutation)
    assert proof.pinned
    assert dict(proof.point) == {"d": 2}


@pytest.mark.parametrize(
    ("command", "tail", "head"),
    [
        ("prove", "", "prove: refuted as written (left: d = 3; right: d = 2)"),
        ("prove", " for d >= 2", "prove: refuted as written (left: d = 3; right: d = 2)"),
        ("decide", " for d >= 2", "decide: unequal as written (left: d = 3; right: d = 2)"),
        ("check", "", "check: mismatch as written (left: d = 3; right: d = 2)"),
        ("check d=4", "", "check: no mismatch in 1 sample"),
    ],
)
def test_every_command_answers_as_written(command: str, tail: str, head: str) -> None:
    _session, text = compared("sum_{k=0}^{3-1} |k,k>", "sum_{k=0}^{2-1} |k,k>", command, tail)
    assert text.startswith(head)


def test_one_free_side_keeps_the_general_answer() -> None:
    _session, text = compared(LEGS.format(3), "count n; a = Z(0 -> 1, d); box p x n nodes a")
    assert "as written" not in text


def test_check_finds_no_difference_at_the_written_count() -> None:
    _session, text = compared(LEGS.format(3), "a = Z(0 -> 3, d)", "check")
    assert text.startswith("check: no mismatch as written (n = 3)")


def test_induct_answers_as_written() -> None:
    boxed = "count n = {0}; a = Z(0 -> 1, d); box p x n nodes a"
    fused = (
        "count n = {0}; a = Z(0 -> 1, d); b = Z(1 -> 1, d); wire a.out0 -- b.in0; "
        "box p x n nodes a, b"
    )
    _session, text = compared(fused.format(3), boxed.format(2), "induct d=2")
    assert text.startswith("induct: unequal as written (left: n = 3; right: n = 2)")
    assert "general form: proved for every d, n by induction" in text
    _session, text = compared(fused.format(3), boxed.format(3), "induct d=2")
    assert text.startswith("induct: proved_induction")


def test_the_python_program_and_named_diagrams() -> None:
    azx = Program(unicode=False)
    azx("@l = sum_{k=0}^{3-1} |k,k>")
    azx("@r = sum_{k=0}^{2-1} |k,k>")
    assert azx.decide("@l", "@r").verdict == "unequal"
    assert azx.decide("@l", "@l").verdict == "equal"


BOXED = (
    "count n = {0}; a = F(2); b = F(2); wire a.out0 -- b.in0; box p x n nodes a, b; "
    "inputs a.in0; outputs b.out0; scalar {1}"
)
WIRES = "count n = {0}; a = Z(1 -> 1, 2); box p x n nodes a; scalar {1}"
GROUND = "a = Z(1 -> 1, 2); g = G(1 -> 0, 3); inputs a.in0, g.in0; outputs a.out0; scalar {0}"
SWAPPED = "g = G(1 -> 0, 3); a = Z(1 -> 1, 2); inputs a.in0, g.in0; outputs a.out0"
MEASURED = (
    "count n = {0}; a = Z(1 -> 1, 2); g = G(1 -> 0, 2); wire a.out0 -- g.in0; box p x n nodes a, g"
)
GROUNDS = "count n = {0}; g = G(1 -> 0, 2); box p x n nodes g"


def test_the_python_calls_answer_for_the_written_sizes() -> None:
    left, right = parse_diagram(FOURIER2.format(2)), parse_diagram("a = Z(1 -> 1, 2)")
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL
    assert decision.reason.startswith("as written (d = 2): ")
    assert decision.proof is not None
    assert decision.written is not None
    assert dict(decision.written.shared) == {"d": 2}
    assert decision.general is not None
    assert decision.general.verdict is EqualityVerdict.UNEQUAL
    general = decide_general(left, right)
    assert general.verdict is EqualityVerdict.UNEQUAL
    assert general.general is None
    three, two = (parse_diagram(f"sum_{{k=0}}^{{{d}-1}} |k,k>") for d in (3, 2))
    assert decide_equal(three, two).verdict is EqualityVerdict.UNEQUAL
    assert decide_general(three, two).verdict is EqualityVerdict.EQUAL
    assert decide_equal(three, three).general is None


def test_the_python_searches_answer_for_the_written_sizes() -> None:
    left, right = parse_diagram(FOURIER2.format(2)), parse_diagram("a = Z(1 -> 1, 2)")
    for search in (prove, prove_exhaustive):
        outcome = search(left, right)
        assert outcome.proved
        assert outcome.decision is not None
        assert outcome.decision.proof is not None
        assert outcome.general is not None
        assert outcome.general.status is ProofStatus.REFUTED
    three, two = (parse_diagram(f"sum_{{k=0}}^{{{d}-1}} |k,k>") for d in (3, 2))
    assert prove(three, two).status is ProofStatus.REFUTED
    assert prove_general(three, two).proved


def test_prove_uses_the_decision_at_the_written_sizes() -> None:
    session, text = compared(FOURIER2.format(2), "a = Z(1 -> 1, 2)", "prove")
    assert text.startswith("prove: equal as written (d = 2) by")
    assert "general form: not equal in general" in text
    assert "theorem main" in format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)


def test_an_unknown_general_form_is_tried_at_the_written_sizes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    whole = decide_module._decide_equal

    def open_general(left: Diagram, right: Diagram, **options: Any) -> Decision:
        found = whole(left, right, **options)
        if options["restrict"] is None and not decide_module._NESTED.get():
            return Decision(EqualityVerdict.UNKNOWN, DecisionMethod.NONE, "left open")
        return found

    monkeypatch.setattr(decide_module, "_decide_equal", open_general)
    _session, text = compared(FOURIER2.format(2), "a = Z(1 -> 1, 2)")
    assert text.startswith("decide: equal as written (d = 2) by")
    assert text.splitlines()[-1] == "general form: not decided for every d (left open)"
    _session, text = compared(FOURIER2.format(3), "a = Z(1 -> 1, 3)")
    assert text.startswith("decide: unequal as written (d = 3) by")


def test_the_value_check_gives_a_symbol_one_value_on_both_sides() -> None:
    left = "dim q = 2; a = Z(1 -> 1, q); scalar d"
    right = "dim q = 2; let d = 2; a = Z(1 -> 1, q); scalar {0}*d/2"
    _session, text = compared(left, right.format(2))
    assert text.startswith("decide: equal for d = 2 by") and "every" not in text
    assert "the sides agree at random values" in text
    sides = [parse_diagram(t) for t in (left, right.format(2), right.format(3))]
    assert residue_check(sides[0], sides[1], {"q": 2}).status == "pass"
    assert residue_check(sides[0], sides[2], {"q": 2}).status == "mismatch"


def test_large_counts_are_proved_with_the_count_open() -> None:
    _session, text = compared(BOXED.format(10**6, 1), WIRES.format(10**6, 1))
    assert text.startswith("decide: equal as written (d = 2, n = 1000000) by")
    assert "the proof holds for every n at d = 2" in text


def test_above_the_limits_nothing_is_claimed() -> None:
    count = NODE_LIMIT
    _session, text = compared(BOXED.format(count, "n"), WIRES.format(count, count))
    assert text.startswith("decide: not equal in general")
    assert text.splitlines()[-1].startswith(f"as written (d = 2, n = {count}): not decided (")
    legs = LEG_LIMIT + 1
    _session, text = compared(LEGS.format(legs), f"a = Z(0 -> {legs}, d)")
    assert text.splitlines()[-1].startswith(f"as written (n = {legs}): not decided (")
    session, text = compared(LEGS.format(legs), LEGS.format(legs - 1))
    assert text.startswith(f"decide: unequal as written (left: n = {legs}; right: n = {legs - 1})")
    assert isinstance(session.last_proof, kernel.Refutation)


@pytest.mark.parametrize(
    ("left", "right", "command", "head"),
    [
        (GROUND.format(1), SWAPPED, "decide", "decide: equal as written (left: d = 2, d1 = 3; "),
        (GROUND.format(2), SWAPPED, "decide", "decide: unequal as written (left: d = 2, d1 = 3"),
        (GROUND.format(2), GROUND.format(1), "decide", "decide: unequal as written (d = 2, d1"),
        (MEASURED.format(3), GROUNDS.format(2), "decide", "decide: unequal as written (left: n"),
        (MEASURED.format(3), GROUNDS.format(3), "decide", "decide: equal by doubled"),
        (MEASURED.format(3), GROUNDS.format(3), "prove", "prove: proved"),
        (GROUND.format(1), SWAPPED, "prove", "prove: "),
    ],
)
def test_mixed_diagrams_at_written_sizes(left: str, right: str, command: str, head: str) -> None:
    session, text = compared(left, right, command)
    assert text.startswith(head)
    out = format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)
    assert "theorem main" in out


NODE = "{0}a = Z(1 -> 1, 3){1}; scalar {2}"


def scalar_pair(names: str, left: str, right: str) -> tuple[str, str]:
    """A Z node with the scalar ``left`` after ``names``, and one with the scalar ``right``."""
    return NODE.format(names, "", left), NODE.format("", "", right)


@pytest.mark.parametrize(
    ("names", "left", "right", "other"),
    [
        ("count n = 5; ", "n", "5", "4"),
        ("count n = 5; ", "2^n", "32", "31"),
        ("count n = 4; ", "1/sqrt(n)", "1/2", "1/3"),
        ("count n = 4; ", "exp(2*pi*I/n)", "I", "-I"),
        ("count n = 0; ", "n", "0", "1"),
        ("count n = 0; ", "2^n", "1", "2"),
        ("count n = 5; count m = 2; ", "n*m", "10", "11"),
        ("dim q = 5; ", "q", "5", "4"),
    ],
)
def test_a_size_only_in_a_scalar(names: str, left: str, right: str, other: str) -> None:
    for command in ("decide", "prove", "prove exhaustive"):
        _session, text = compared(*scalar_pair(names, left, right), command)
        assert re.match(r"\w+: (equal|proved) as written", text), text
        _session, text = compared(*scalar_pair(names, left, other), command)
        assert re.match(r"\w+: (unequal|refuted) as written", text), text
    for function, equal in ((decide_equal, right), (decide_equal, other)):
        pair = [parse_diagram(t) for t in scalar_pair(names, left, equal)]
        found = function(pair[0], pair[1])
        assert found.claims_equal is (equal == right) and found.claims_unequal is (equal != right)
    pair = [parse_diagram(t) for t in scalar_pair(names, left, right)]
    assert prove(pair[0], pair[1]).proved and prove_exhaustive(pair[0], pair[1]).proved


@pytest.mark.parametrize(
    ("left", "right", "verdict"),
    [
        ("count n = 3; a = Z(1 -> 1, 3) phase{k: k*n/3}", "a = Z(1 -> 1, 3)", "equal"),
        ("count n = 4; a = Z(1 -> 1, 3) phase{k: k*n/3}", "a = Z(1 -> 1, 3)", "unequal"),
        ("count n = 3; a = Z(1 -> 1, 3) phase{k: k*n/3}", "a = Z(1 -> 1, 3) phase{k: k}", "equal"),
        ("count n = 0; a = Z(1 -> 1, 3) phase{k: k*n/3}", "a = Z(1 -> 1, 3)", "equal"),
        (
            "count n = 3; a = Z(1 -> 1, 3) weight{1: n/6, 2: 1/3}",
            "a = Z(1 -> 1, 3) weight{1: 1/2, 2: 1/3}",
            "equal",
        ),
        (
            "count m = 3; count n = 5; a = Z(0 -> 1, 2); box p x m ports a.out0; scalar n*m",
            "count m = 3; a = Z(0 -> 1, 2); box p x m ports a.out0; scalar 15",
            "equal",
        ),
    ],
)
def test_a_count_in_a_phase_or_beside_a_repeat(left: str, right: str, verdict: str) -> None:
    _session, text = compared(left, right)
    assert text.startswith(f"decide: {verdict} as written")


@pytest.mark.parametrize("names", ["count n = 5; ", "dim n = 5; "])
@pytest.mark.parametrize("tail", [" for n >= 2", " for n != 2"])
def test_a_whole_number_symbol_takes_no_fractions(names: str, tail: str) -> None:
    left, right = (NODE.format(names, "", s) for s in ("exp(pi*I*n^2)", "exp(pi*I*n)"))
    _session, text = compared(left, right, tail=tail)
    assert "unequal" not in text and "not equal" not in text
    _session, text = compared(NODE.format(names, "", "n"), NODE.format(names, "", "n+1"), tail=tail)
    assert text.startswith("decide: unequal")
    assert not re.search(r"n = \d+/\d+", text)


def test_a_dimension_clause_reaches_a_scalar() -> None:
    loop = "a = Z(1 -> 1, q); wire a.out0 -- a.in0"
    _session, text = compared(loop, "scalar q", tail=" for q = 5")
    assert text.startswith("decide: equal for q = 5")


@pytest.mark.parametrize(("left", "right"), [("x", "1/3"), ("3^x", "3^(1/3)")])
def test_a_clause_value_of_a_real_symbol(left: str, right: str) -> None:
    _session, text = compared(*scalar_pair("", left, right), tail=" for x = 1/3")
    assert text.startswith("decide: equal for x = 1/3")
    _session, text = compared(*scalar_pair("", left, "7"), tail=" for x = 1/3")
    assert text.startswith("decide: unequal")


def test_every_open_answer_has_its_reason() -> None:
    _session, text = compared(*scalar_pair("count n = 0; ", "1/n", "1"))
    assert text.splitlines()[-1] == (
        "as written (d = 3, n = 0): not decided "
        "(the scalar 1/n is undefined at n = 0 (n != 0 fails))"
    )
    left, right = (NODE.format("count n = 5; ", "", s) for s in ("exp(pi*I*n^2)", "exp(pi*I*n)"))
    for command, tail in (("decide", ""), ("decide", " for n >= 2"), ("prove", "")):
        _session, text = compared(left, right, command, tail)
        for line in text.splitlines():
            assert "not decided" not in line or re.search(r"not decided[^(]*\(.+\)$", line), line


@pytest.mark.parametrize(("rule", "other"), [("1*k", ""), ("2*k", " phase{k: k}")])
def test_a_phase_rule_of_whole_turns(rule: str, other: str) -> None:
    left = f"dim d; a = Z(1 -> 1, d) phase{{k: {rule}}}"
    _session, text = compared(left, f"dim d; a = Z(1 -> 1, d){other}")
    assert text.startswith("decide: equal by")


@pytest.mark.parametrize("tail", ["", " for n >= 2", " for n != 2"])
def test_a_count_only_in_a_scalar_exports_no_order_on_complex_numbers(tail: str) -> None:
    left, right = (NODE.format("count n = 5; ", "", s) for s in ("n", "n*exp(pi*I*n*(n+1))"))
    session, text = compared(left, right, tail=tail)
    assert text.startswith("decide: equal")
    out = format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)
    for m in re.finditer(r"\((\w+) : ℂ\)", out):
        if f"({m[1]} : ℕ)" not in out:
            assert not re.search(rf"\(h_\w+ : \d+ [≤<] {m[1]}\)", out)
            assert "theorem main_text" not in out


@pytest.mark.parametrize(
    ("left", "right"),
    [
        ("scalar exp(5*pi*I)", "scalar -1"),
        ("count n = 5; scalar exp(pi*I*n)", "scalar -1"),
        ("scalar exp(-pi*I/2)", "scalar -I"),
        ("scalar 2*exp(5*pi*I/3)", "scalar exp(-pi*I/3)*2"),
    ],
)
def test_an_exponential_scalar_has_a_text_theorem(left: str, right: str) -> None:
    session, text = compared(f"a = Z(1 -> 1, 3); {left}", f"a = Z(1 -> 1, 3); {right}")
    assert text.startswith("decide: equal")
    out = format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)
    assert "theorem main_text" in out


def test_an_exponential_weight_has_a_text_theorem() -> None:
    left, right = (f"a = Z(1 -> 1, 3) weight{{1: {w}, 2: 1/3}}" for w in ("exp(5*pi*I)", "-1"))
    session, _ = compared(left, right)
    out = format_outcome(run(session, "certificate lean"), NotationMode.DIRAC)
    assert "theorem main_text" in out and "text_weights_form 2" in out


LAYERS = "count {}; v0 = S(d^n, d); v1 = T(d^n); repeat {} as V: v0, v1; scalar sqrt(d-2)"
WIRES = "count k; v = Z(1 -> 1, 2); repeat {} as V: v; inputs v.in0; outputs v.out0"


@pytest.mark.parametrize(
    ("left", "right", "clause", "head"),
    [
        (LAYERS.format("n", "n"), LAYERS.format("n", "2"), " for d = 2, n = 2", "equal"),
        (LAYERS.format("n", "n"), LAYERS.format("n", "2"), " for d = 2, n = 3", "unequal"),
        (LAYERS.format("n", "n"), LAYERS.format("n", "3"), " for d = 2, n = 2", "unequal"),
        (WIRES.format("k"), WIRES.format("2"), " for k = 2", "equal"),
        (WIRES.format("k"), WIRES.format("2"), " for k = 3", "unequal"),
        (WIRES.format("k"), WIRES.format("2"), " for k >= 3", "unequal"),
    ],
)
def test_a_clause_holds_where_the_boundaries_are_compared_at_the_written_size(
    left: str, right: str, clause: str, head: str
) -> None:
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    said = format_outcome(run(session, f"decide against @r{clause}"), NotationMode.DIRAC)
    assert re.match(rf"decide: {head}\b", said), said


COPIES = "a = Z(1 -> 1, literal 2); repeat {}: a; inputs a.in0; outputs a.out0"
STATES = "a = Z(0 -> 1, {}); outputs a.out0"
BOXES = "a = Z(1 -> 1, {}); repeat {}: a; inputs a.in0; outputs a.out0"


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize("command", ["decide", "prove", "induct"])
@pytest.mark.parametrize(
    ("clause", "head"),
    [
        ("n = 3", "unequal"),
        ("n = 2*k + 1", "unequal"),
        ("n != 2", "unequal"),
        ("n < 2", "unequal"),
        ("n > 2", "unequal"),
        ("n <= 1", "unequal"),
        ("n >= 3", "unequal"),
        ("3 <= n <= 5", "unequal"),
        ("n >= 1, n <= 3, n != 2", "unequal"),
        ("n >= 1, n != 2", "unequal"),
        ("n < 3", "unequal"),
        ("1 <= n <= 4", "unequal"),
        ("n = 2", "equal"),
        ("n != 3", "unequal"),
        ("n > 1", "unequal"),
        ("n >= 2", "unequal"),
        ("n = 2*k", "unequal"),
        ("n >= 1, n < 3, n != 1", "equal"),
    ],
)
def test_a_written_count_is_a_number_beside_a_free_count(
    clause: str, head: str, command: str, swap: bool
) -> None:
    sides = ["count n; " + COPIES.format("n"), COPIES.format("2")]
    _check_clause(sides, clause, head, command, swap)


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize(
    ("clause", "head"),
    [
        ("d = 2", "unequal"),
        ("d = 3", "equal"),
        ("d != 3", "unequal"),
        ("d > 3", "unequal"),
        ("d < 3", "unequal"),
        ("d >= 3", "unequal"),
    ],
)
def test_a_written_dimension_is_a_number_beside_a_free_dimension(
    clause: str, head: str, swap: bool
) -> None:
    sides = ["dim d; " + STATES.format("d"), STATES.format("3")]
    _check_clause(sides, clause, head, "decide", swap)


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize("clause", ["", "n = 2", "n >= 2", "n != 3", "n > 2", "n = 3"])
def test_the_value_of_a_declared_count_holds_for_a_free_one(
    clause: str, swap: bool, tmp_path: Path
) -> None:
    """The claim and the export name the value; a clause without the value is refused."""
    sides = ["count n = 2; " + COPIES.format("n"), "count n; " + COPIES.format("n")]
    left, right = reversed(sides) if swap else sides
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    for command, claim in (("prove", "proved"), ("decide", "equal")):
        text = f"{command} against @r" + (f" for {clause}" if clause else "")
        said = format_outcome(run(session, text), NotationMode.DIRAC)
        if clause in ("n > 2", "n = 3"):
            assert said.startswith("error: ") and "side binds n = 2" in said, said
        else:
            assert said.startswith(f"{command}: {claim} for n = 2"), said
            assert "every" not in said
    if clause not in ("n > 2", "n = 3"):
        assert run(session, f"certificate lean {tmp_path / 'x.lean'}").ok
        assert "The final theorem at n = 2." in (tmp_path / "x.lean").read_text()


def test_the_value_of_a_declared_dimension_holds_for_a_free_one() -> None:
    _session, text = compared("dim d; " + STATES.format("d"), "dim d = 3; " + STATES.format("d"))
    assert text.startswith("decide: equal for d = 3") and "every" not in text


@pytest.mark.parametrize(
    ("left", "right", "point"),
    [
        ("count n; " + COPIES.format("n"), COPIES.format("2"), "n = "),
        ("dim d; " + STATES.format("d"), STATES.format("3"), "d = "),
        ("count n; " + COPIES.format("n"), COPIES.format("5000"), "n = "),
    ],
)
def test_check_does_not_give_a_written_number_the_value_of_the_other_side(
    left: str, right: str, point: str
) -> None:
    for a, b in ((left, right), (right, left)):
        session = Session()
        assert run(session, f"define @r = {b}").ok and run(session, f"load {a}").ok
        said = format_outcome(run(session, "check against @r"), NotationMode.DIRAC)
        assert said.startswith("check: mismatch") and point in said, said


def _answers(left: str, right: str, line: str) -> str:
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    return format_outcome(run(session, line), NotationMode.DIRAC)


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize(
    ("left", "right", "clause", "head"),
    [
        ("dim d; count n; " + BOXES.format("d", "n"), BOXES.format("3", "2"), "d > 3", False),
        ("dim e; " + STATES.format("e"), STATES.format("3"), "d > 3", False),
        ("dim d; " + STATES.format("d"), STATES.format("3"), "d >= 3", False),
        ("dim d; " + STATES.format("d"), STATES.format("literal 3"), "d > 3", False),
        ("count k; " + COPIES.format("k"), COPIES.format("2"), "n > 2", False),
        ("count k; " + COPIES.format("k"), COPIES.format("2"), "n > 2, k = 2", True),
        (STATES.format("literal 3"), STATES.format("3"), "d > 3", True),
    ],
)
def test_a_clause_on_the_symbol_of_a_written_number(
    left: str, right: str, clause: str, head: bool, swap: bool
) -> None:
    """decide and prove agree, and a clause on a symbol that only a number has does not count."""
    left, right = (right, left) if swap else (left, right)
    said = _answers(left, right, f"decide against @r for {clause}")
    assert said.startswith("decide: equal" if head else "decide: unequal"), said
    said = _answers(left, right, f"prove against @r for {clause}")
    assert said.startswith("prove: proved" if head else "prove: refuted"), said


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize(
    "text",
    [
        "count n{}; " + COPIES.format("n"),
        "dim d; count n{}; v = Z(0 -> 0, d) phase{{1: a}}; repeat j<n as V: v",
    ],
)
def test_check_samples_a_declared_value_only(text: str, swap: bool) -> None:
    left, right = text.format(""), text.format(" = 1")
    said = _answers(*((right, left) if swap else (left, right)), "check against @r")
    assert said.startswith("check: no mismatch"), said
    assert said.endswith("check: at n = 1, the value that one side declares"), said


_CLAIMS = {"decide": ("equal", "unequal"), "prove": ("proved", "refuted"), "induct": None}


def _check_clause(sides: list[str], clause: str, head: str, command: str, swap: bool) -> None:
    """The answer of ``command`` under ``clause`` and, for a refutation, the export's numbers."""
    left, right = reversed(sides) if swap else sides
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    outcome = run(session, f"{command} against @r for {clause}")
    said = format_outcome(outcome, NotationMode.DIRAC)
    claims = _CLAIMS[command]
    if claims is None:
        assert outcome.ok is (head == "equal") or head == "equal", said
        return
    assert said.startswith(f"{command}: {claims[0 if head == 'equal' else 1]}"), said


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize(
    ("count", "clause", "point", "size"),
    [
        ("n", "n > 2", "n = 3", 3),
        ("n", "n >= 5", "n = 5", 5),
        ("n", "n = 2*k + 1", "n = 1", 1),
        ("n", "n != 2", "n = 0", 0),
        ("k", "k > 2", "k = 3, n = 2", 3),
    ],
)
def test_the_export_of_a_written_count_is_about_the_written_pair(
    count: str, clause: str, point: str, size: int, swap: bool, tmp_path: Path
) -> None:
    sides = [f"count {count}; " + COPIES.format(count), COPIES.format("2")]
    left, right = reversed(sides) if swap else sides
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    run(session, f"decide against @r for {clause}")
    said = format_outcome(run(session, "certificate verify"), NotationMode.DIRAC)
    assert f"verified: the diagrams differ at {point};" in said, said
    assert run(session, f"certificate lean {tmp_path / 'x.lean'}").ok
    text = (tmp_path / "x.lean").read_text()
    written = [len(re.findall(r"⟨\d+, .Z", d)) for d in re.findall(r"nodes := (.*)", text)]
    assert written == ([2, size] if swap else [size, 2]) and "theorem main_diagrams" in text


def test_sides_with_one_written_count_outside_the_clause_are_refused() -> None:
    session = Session()
    text = COPIES.format("2")
    assert run(session, f"define @r = {text}").ok and run(session, f"load {text}").ok
    said = format_outcome(run(session, "decide against @r for n > 2"), NotationMode.DIRAC)
    assert "the left side binds n = 2" in said


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize(
    ("count", "size", "clause", "head"),
    [
        ("n*m", "0", "m = 0", "equal"),
        ("n*m", "0", "m < 1", "equal"),
        ("n*m", "0", "n = 0", "equal"),
        ("n*m", "0", "m >= 1", "unequal"),
        ("n*m + 2", "2", "m = 0", "equal"),
        ("n*m + 2", "3", "m = 0", "unequal"),
        ("n*m*k", "0", "m = 0, k >= 1", "equal"),
    ],
)
def test_a_count_a_clause_removes_does_not_stand_against_a_written_one(
    count: str, size: str, clause: str, head: str, swap: bool
) -> None:
    sides = ["count n, m, k; " + COPIES.format(count), COPIES.format(size)]
    if "k" not in count:
        sides[0] = sides[0].replace(", k;", ";")
    left, right = reversed(sides) if swap else sides
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    said = format_outcome(run(session, f"decide against @r for {clause}"), NotationMode.DIRAC)
    assert re.match(rf"decide: {head}\b", said), said


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize("size", [NODE_LIMIT, NODE_LIMIT + 1, LEG_LIMIT, LEG_LIMIT + 1])
def test_a_large_written_number_is_that_number(size: int, swap: bool) -> None:
    """A free count against a number at and above the limits, inside and outside the clause."""
    free, fixed = "count n; " + COPIES.format("n"), COPIES.format(size)
    other = COPIES.replace("2)", "2) phase{{1: 1/3}}").format(size)
    for right, clause, false in (
        (fixed, f"n = {size}", "unequal"),
        (fixed, f"n >= {size}", "equal"),
        (fixed, f"n = {size + 1}", "equal"),
        *([(other, f"n = {size}", "equal")] if size > LEG_LIMIT else []),
    ):
        sides = (right, free) if swap else (free, right)
        for command in ("decide", "prove"):
            session = Session()
            assert run(session, f"define @r = {sides[1]}").ok
            assert run(session, f"load {sides[0]}").ok
            out = run(session, f"{command} against @r for {clause}")
            said = format_outcome(out, NotationMode.DIRAC)
            wrong = {"equal": ("equal", "proved"), "unequal": ("unequal", "refuted")}[false]
            assert not said.startswith(tuple(f"{command}: {w}" for w in wrong)), said
            assert "differ at n1 = 0" not in said, said
            if clause == f"n = {size}" and right == fixed:
                assert "not equal" not in said, said


_PHASED = (
    "a = Z(1 -> 1, literal 2) phase[literal 2] {{1: {0}}}; "
    "b = Z(1 -> 1, literal 2) phase[literal 2] {{1: -{0}}}; wire a.out0 -- b.in0; "
    "inputs a.in0; outputs b.out0; scalar {1}"
)
_PLAIN = "a = Z(1 -> 1, literal 2); inputs a.in0; outputs a.out0; scalar {0}"
_LOOP = "a = Z(0 -> 1, literal 2) phase[literal 2] {1: n}; b = Z(1 -> 0, literal 2); a -> b"
_LEG = "a = Z(1 -> 1, 2^m); inputs a.in0; outputs a.out0; scalar 2^m"


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (_PHASED.format("s", "6^s"), _PLAIN.format("6^s")),
        (_PHASED.format("s", "6^s"), _PLAIN.format("2^s*3^s")),
        (_PHASED.format("s", "s"), _PLAIN.format("s")),
        ("count n; scalar 2^n*3^n", "scalar 6^n"),
        ("dim e; scalar e", "scalar sqrt(e)*sqrt(e)"),
        ("count n; scalar 1", _LOOP + "; scalar 1/2"),
        ("dim n; scalar 1", _LOOP + "; scalar 1/2"),
        (_LEG, _LEG + "; count m"),
    ],
)
def test_one_name_is_one_symbol_on_both_sides(left: str, right: str) -> None:
    sides = parse_dsl(left), parse_dsl(right)
    for pair in (sides, sides[::-1]):
        table = _symbol_table(*joined(*pair))
        assert all(len(symbols) == 1 for symbols in table.values())
        assert decide_equal(*pair).verdict is EqualityVerdict.EQUAL
        assert prove(*pair).status is ProofStatus.PROVED


def test_a_name_made_for_a_number_is_no_use_of_that_name() -> None:
    ones = [f"a{k} = Z(0 -> 1, literal 2) {{}}; " for k in range(3)]
    phased = ones[0].format("phase[literal 2] {1: n}") + "".join(o.format("") for o in ones[1:])
    left = parse_dsl("a = Z(0 -> 1, literal 2); repeat 3: a; outputs a.out0")
    right = parse_dsl(phased + "outputs a0.out0, a1.out0, a2.out0")
    for pair in ((left, right), (right, left)):
        assert decide_equal(*pair).claims_unequal


def test_joined_leaves_a_pair_of_one_reading_and_the_names_of_indices() -> None:
    box = (
        "count n; a = Z(1 -> 1, literal 2); repeat n as b index s: a; inputs a.in0; outputs a.out0"
    )
    left, right = parse_dsl(box + "; copy scalar b: 1/(s+1)"), parse_dsl("scalar s")
    a, b = joined(left, right)
    assert a is left and b is right
    a, b = joined(left, left.copy())
    assert a is left


def test_a_value_without_a_form_leaves_the_pair_as_it_is() -> None:
    left, right = parse_dsl(_PLAIN.format("sqrt(s^2)")), parse_dsl(_PHASED.format("s", "s"))
    a, b = joined(left, right)
    assert a is left and b is right


@pytest.mark.parametrize("swap", [False, True])
@pytest.mark.parametrize("head", ["e = Z(0 -> 1, 2^x); f = Z(1 -> 0, 2^x); e -> f", None])
def test_no_refutation_where_a_scalar_is_undefined(head: str | None, swap: bool) -> None:
    box = "g = Z(0 -> 1, literal 2); h = Z(1 -> 0, literal 2); g -> h; repeat x: g, h"
    sides = [
        parse_dsl(f"count x; {head or box}; scalar x/x"),
        parse_dsl(f"count x; {box}; scalar 0^x+1"),
    ]
    decision = decide_equal(*(reversed(sides) if swap else sides))
    assert not decision.claims_unequal, decision.reason


_PHASED_LEG = "a = Z(1 -> 1, 2^m) phase[2^m] {1: 1/3}; inputs a.in0; outputs a.out0; scalar 2^m"
_RING = """count n%s
v = Z(1 -> 2, 2^m)
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
link v.out0[n-1] -> v.in0[0] when n>=1
outputs v.out1[j]"""


@pytest.mark.parametrize(
    ("left", "right"), [(_PHASED_LEG, f"count m; {_PHASED_LEG}"), (_RING % "", _RING % ", m")]
)
def test_an_exponent_in_a_dimension_is_the_other_side_s_count(left: str, right: str) -> None:
    pair = parse_dsl(left), parse_dsl(right)
    assert all(len(symbols) == 1 for symbols in _symbol_table(*joined(*pair)).values())
    assert decide_equal(*pair).verdict is EqualityVerdict.EQUAL


def test_a_dimension_that_is_an_exponent_of_a_general_box_is_refused() -> None:
    with pytest.raises(ParseError, match="more than one role"):
        parse_dsl(_RING.replace("2^m", "m*2^m") % "")


def _lines(left: str, right: str, command: str, tail: str = "") -> list[str]:
    session = Session()
    for line in (left, "name lhs", right, "name rhs", "load @lhs"):
        assert run(session, line).ok
    text = format_outcome(run(session, f"{command} @rhs {tail}"))
    return [line for line in text.splitlines() if line.startswith("reading: ")]


@pytest.mark.parametrize("command", ["decide", "prove", "check against"])
def test_the_answer_says_which_side_made_a_name_a_count(command: str) -> None:
    left = f"count n; {_PLAIN.format('1')}"
    right = _PHASED.format("n", "1")
    said = "reading: n is a count on the {}, so a whole number, 0 or more, on both sides"
    assert _lines(left, right, command) == [said.format("left")]
    assert _lines(right, left, command) == [said.format("right")]
    assert _lines(f"count n; {right}", left, command) == []


def test_the_answer_says_that_a_name_is_real() -> None:
    left, right = _PHASED.format("s", "1"), _PLAIN.format("s")
    assert _lines(left, right, "decide") == [
        "reading: s is a real number on the left, so on both sides"
    ]


@pytest.mark.parametrize("clause", ["n in (1/2)Z", "n in Z", "n >= 0"])
def test_a_clause_that_excludes_no_value_is_named(clause: str) -> None:
    side = f"count n; {_PHASED.format('n/2', '1')}"
    said = f"reading: 'for {clause}' changes nothing: every value here satisfies it"
    for command in ("decide", "prove"):
        assert _lines(side, side, command, f"for {clause}") == [said]
        assert _lines(side, side, command, "for n >= 1") == []
