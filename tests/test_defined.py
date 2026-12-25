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

"""Tests of the values at which a claim's scalars are defined, in the answer, the kernel line and
the Lean export."""

from __future__ import annotations

from pathlib import Path

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import ParseError, parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import DecideGrammarError, EqualityVerdict, decide_equal
from archytaszx.semantics.defined import defined_text, holds_where, undefined_at
from archytaszx.semantics.lean_refute import export_refutation
from archytaszx.semantics.prove import ProveGrammarError, prove
from archytaszx.semantics.restrict import parse_restriction, validate

from .test_lean_net import needs_lean

HEAD = "dim d\ncount n\na = Z(1 -> 1, d)\n"
FUSED = f"{HEAD}b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\n"
REPEAT = "dim d\ncount n, m\na = Z(1 -> 1, d)\n%srepeat m: %s\nscalar %s"


def _pair(scalar: str) -> tuple[Diagram, Diagram]:
    return parse_diagram(f"{FUSED}scalar {scalar}"), parse_diagram(f"{HEAD}scalar {scalar}")


def _repeated(scalar: str) -> tuple[Diagram, Diagram]:
    second = "b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\n"
    return (
        parse_diagram(REPEAT % (second, "a, b", scalar)),
        parse_diagram(REPEAT % ("", "a", scalar)),
    )


def _theorem(left: Diagram, right: Diagram) -> K.Theorem:
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL
    assert isinstance(decision.proof, K.Theorem)
    return decision.proof


CONDITIONS = {
    "1/n": "n != 0",
    "1/(n-1)": "n != 1",
    "1/(n+1)": "",
    "1/(d-2)": "d != 2",
    "1/(d^2-1)": "d != 1",
    "1/(n^2-2)": "",
    "1/(d*n-n^2)": "d - n != 0, n != 0",
    "2^n/n": "n != 0",
    "1/(2^n-1)": "n != 0",
    "1/(2^n-3)": "",
    "1/(2*2^(n/2)*exp(I*pi*n/4)+exp(I*pi*n/2)+1)": "",
    "0^n": "",
    "0^(n-1)": "n - 1 >= 0",
    "n^(n-2)": "n != 0 or n - 2 >= 0",
    "n^(-1/2)": "n != 0",
    "d^(-n/2)": "",
    "exp(2*pi*I/n)": "n != 0",
}


@pytest.mark.parametrize("scalar", CONDITIONS)
def test_the_conditions_of_a_scalar(scalar: str) -> None:
    assert defined_text(parse_diagram(f"{HEAD}scalar {scalar}")) == CONDITIONS[scalar]


@pytest.mark.parametrize(
    ("node", "text"),
    [
        ("weight{k: 1/(k-1)}", "k - 1 != 0 for every 1 <= k < d"),
        ("weight{k: 1/k}", ""),
        ("weight{1: 1/(d-2)}", "d != 2"),
        ("phase{1: 1/n}", "n != 0"),
        ("phase{k: k/n}", "n != 0"),
    ],
)
def test_the_conditions_of_a_node(node: str, text: str) -> None:
    assert defined_text(parse_diagram(f"dim d\ncount n\na = Z(1 -> 1, d) {node}")) == text


def test_a_condition_fails_only_at_its_values() -> None:
    one = parse_diagram(f"{HEAD}scalar 1/(n-d)")
    assert undefined_at({"d": 2, "n": 2}, one) and not undefined_at({"d": 2, "n": 3}, one)
    rule = parse_diagram("dim d\na = Z(1 -> 1, d) weight{k: 1/(k-2)}")
    assert undefined_at({"d": 3}, rule) and not undefined_at({"d": 2}, rule)


def test_an_undefined_value_never_refutes() -> None:
    left = parse_diagram(f"{FUSED}scalar (d^2-1)/(d-1)")
    decision = decide_equal(left, parse_diagram(f"{HEAD}scalar d+1"))
    assert decision.verdict is EqualityVerdict.EQUAL
    assert decision.reason.endswith("holds where the scalars are defined: d != 1")
    other = decide_equal(left, parse_diagram(f"{HEAD}scalar d+2"))
    assert other.verdict is EqualityVerdict.UNEQUAL
    assert other.counterexample is not None and other.counterexample["d"] != 1


def test_a_restricted_claim_names_only_the_values_it_leaves() -> None:
    left, right = _pair("1/n")
    assert "holds where" in decide_equal(left, right).reason
    assert "holds where" not in decide_equal(left, right, restrict="n >= 1").reason


@pytest.mark.parametrize(
    ("scalar", "kernel", "lean"),
    [
        ("2^n", "for every integer n >= 0", "(h_d : 0 < d),"),
        ("1/n", "for every integer n >= 0, where n != 0", "(h_d : 0 < d) (h_n : 0 < n),"),
        ("1/(n-1)", "for every integer n >= 0, where n != 1", "(h_d : 0 < d) (h_def0 : n ≠ 1),"),
        ("1/(d-2)", "where d != 2", "(h_d : 0 < d) (h_def0 : d ≠ 2),"),
    ],
)
def test_the_kernel_line_and_the_export_state_one_range(
    scalar: str, kernel: str, lean: str
) -> None:
    theorem = _theorem(*_pair(scalar))
    assert theorem.statement() == kernel
    assert lean in L.export(theorem).split("theorem main_diagrams", 1)[1]


def test_a_dimension_power_prints_its_count() -> None:
    left, right = (
        f"dim d\ncount n\na = Z(1 -> 1, d^n)\n{t}"
        for t in ("b = Z(1 -> 1, d^n)\nwire a.out0 -- b.in0", "")
    )
    assert _theorem(parse_diagram(left), parse_diagram(right)).statement() == (
        "for every integer n >= 0"
    )


LEAN = ["2^n", "0^n", "1/n", "2^n/n", "1/(n-1)", "1/(d-2)", "1/(n-d)", "1/(2^n-1)", "0^(n-1)"]


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("scalar", LEAN)
def test_lean_checks_the_range_of_a_count(scalar: str, tmp_path: Path) -> None:
    for i, pair in enumerate((_pair(scalar), _repeated(scalar))):
        ok, message = L.check(L.export(_theorem(*pair)), str(tmp_path / f"range{i}.lean"))
        assert ok, message


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(
    ("scalar", "other", "point"),
    [
        ("1/n", "1/(n-1)", {"d": 1, "n": 3}),
        ("1/(d-1)", "0", {"d": 2}),
        ("2^n/n", "2^n", {"d": 2, "n": 2}),
        ("1/(2^n-1)", "1", {"d": 2, "n": 2}),
    ],
)
def test_lean_checks_a_refutation_where_defined(
    scalar: str, other: str, point: dict[str, int], tmp_path: Path
) -> None:
    left, right = (parse_diagram(f"{HEAD}scalar {t}") for t in (scalar, other))
    ok, message = L.check(export_refutation(left, right, point), str(tmp_path / "refuted.lean"))
    assert ok, message


@pytest.mark.parametrize(
    ("scalar", "other", "text"),
    [("n/n", "1", "n != 0"), ("n^2/n", "n", "n != 0"), ("(d-2)/(d-2)", "1", "d != 2")],
)
def test_a_cancelled_divisor_stays_in_the_claim(scalar: str, other: str, text: str) -> None:
    left = parse_diagram(f"{FUSED}scalar {scalar}")
    right = parse_diagram(f"{HEAD}scalar {other}")
    assert decide_equal(left, right).reason.endswith(f"holds where the scalars are defined: {text}")
    assert _theorem(left, right).statement().endswith(f"where {text}")
    assert len(left.divisors) == 1 and not parse_diagram(f"{HEAD}scalar 1/n+3*n/3").divisors


UNDEFINED = [
    ("phase{k: k/n}", 0, "the phase k/n is undefined at n = 0 (n != 0 fails)"),
    ("phase{k: k/(n-1)}", 1, "the phase k/(n - 1) is undefined at n = 1 (n != 1 fails)"),
    ("weight{k: k/n}", 0, "the weight k/n is undefined at n = 0 (n != 0 fails)"),
    ("\nscalar 1/n", 0, "the scalar 1/n is undefined at n = 0 (n != 0 fails)"),
]


@pytest.mark.parametrize(("part", "value", "text"), UNDEFINED[:2])
def test_a_written_size_where_a_phase_is_undefined_is_named(
    part: str, value: int, text: str
) -> None:
    with pytest.raises(ParseError) as refused:
        parse_diagram(f"dim d\ncount n = {value}\na = Z(1 -> 1, d) {part}")
    assert str(refused.value) == text


@pytest.mark.parametrize(("part", "value", "text"), UNDEFINED)
def test_a_clause_at_which_a_part_is_undefined_is_named(part: str, value: int, text: str) -> None:
    diagram = parse_diagram(f"dim d\ncount n\na = Z(1 -> 1, d) {part}")
    for run in (decide_equal, prove):
        with pytest.raises((DecideGrammarError, ProveGrammarError)) as refused:
            run(diagram, diagram, restrict={"n": f"= {value}"})
        assert str(refused.value) == text


def test_a_phase_undefined_at_an_index_names_it() -> None:
    with pytest.raises(ParseError, match=r"the phase 1/\(k - 1\) is undefined at k = 1$"):
        parse_diagram("dim d\na = Z(1 -> 1, d) phase{k: 1/(k-1)}")


@pytest.mark.parametrize(
    ("clause", "text"), [(">= 2", "n != 5"), ("= 2*m + 1", "n != 5"), ("= 2*m", "")]
)
def test_the_condition_under_a_clause_is_on_its_own_symbol(clause: str, text: str) -> None:
    diagram = parse_diagram("dim d\ncount n\na = Z(1 -> 1, d)\nscalar 1/(n-5)")
    clauses = validate(parse_restriction({"n": clause}), diagram, diagram)
    assert holds_where(diagram, diagram, clauses).rpartition(": ")[2] == text


def test_the_condition_under_a_large_count_unrolls_no_copy() -> None:
    diagram = parse_diagram("dim d\ncount n\na = Z(1 -> 1, d)\nrepeat n: a\nscalar 1/(d-2)")
    clauses = validate(parse_restriction({"n": "= 1000000000"}), diagram, diagram)
    assert holds_where(diagram, diagram, clauses).endswith(": d != 2")
