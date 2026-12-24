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

import pytest

from archytaszx.repl.commands import Outcome, Session, format_outcome, run
from archytaszx.repl.embed import Program
from archytaszx.repl.printer import NotationMode
from archytaszx.semantics import kernel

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
            "unequal as written (d = 3 vs d = 2) by interface",
            "general form: equal for every d by normal_form",
        ),
        (
            SCALED.format("d"),
            SCALED.format(2),
            "equal as written (d = 2) by",
            "general form: not equal for every d: they differ at d = 1",
        ),
        (
            SCALED.format("d"),
            SCALED.format(3),
            "unequal as written (d = 2) by",
            "general form: not equal for every d: they differ at d = 1",
        ),
        (
            FOURIER2.format(2),
            "a = Z(1 -> 1, 2)",
            "equal as written (d = 2) by",
            "general form: not equal for every d: they differ at d = 3",
        ),
        (
            A3B2,
            B2A3,
            "equal as written (d = 3 vs d = 2, d1 = 2 vs d1 = 3) by",
            "general form: not equal for every d, d1: they differ at",
        ),
        (
            A3B2,
            A2B3,
            "unequal as written (d = 3 vs d = 2, d1 = 2 vs d1 = 3) by interface",
            "general form: equal for every d, d1 by",
        ),
        (
            LEGS.format(3),
            LEGS.format(2),
            "unequal as written (n = 3 vs n = 2) by interface",
            "general form: equal for every d, n by",
        ),
        (
            UNUSED.format(3),
            UNUSED.format(2),
            "equal as written (n = 3 vs n = 2) by",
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


def test_equal_values_or_one_value_keep_the_general_answer() -> None:
    state = "sum_{k=0}^{3-1} |k,k>"
    for right in (state, "sum_{k=0}^{d-1} |k,k>"):
        _session, text = compared(state, right)
        assert text.startswith("decide: equal by normal_form")
        assert "as written" not in text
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
        ("prove", "", "prove: refuted as written (d = 3 vs d = 2)"),
        ("prove", " for d >= 2", "prove: refuted as written (d = 3 vs d = 2)"),
        ("decide", " for d >= 2", "decide: unequal as written (d = 3 vs d = 2)"),
        ("check", "", "check: mismatch as written (d = 3 vs d = 2)"),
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
    assert text.startswith("induct: unequal as written (n = 3 vs n = 2)")
    assert "general form: proved for every d, n by induction" in text
    _session, text = compared(fused.format(3), boxed.format(3), "induct d=2")
    assert text.startswith("induct: proved_induction")


def test_the_python_program_and_named_diagrams() -> None:
    azx = Program(unicode=False)
    azx("@l = sum_{k=0}^{3-1} |k,k>")
    azx("@r = sum_{k=0}^{2-1} |k,k>")
    assert azx.decide("@l", "@r").verdict == "unequal"
    assert azx.decide("@l", "@l").verdict == "equal"
