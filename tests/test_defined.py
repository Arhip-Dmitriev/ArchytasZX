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

import re
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.scalar import Scalar, ScalarGrammarError
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.mixed import compose, purify, tensor
from archytaszx.repl.parser import ParseError, parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import DecideGrammarError, EqualityVerdict, decide_equal
from archytaszx.semantics.defined import (
    defined_conditions,
    defined_text,
    holds_where,
    undefined_at,
)
from archytaszx.semantics.lean_fraction import unproved_scalars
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


ID = "sum_{k=0}^{d-1} |k><k|"
INDEXED = [
    ("weight{k: (k-1)/(k-1)}", "k - 1 != 0 for every 1 <= k < d"),
    ("weight{k: (k-n)/(k-n)}", "k - n != 0 for every 1 <= k < d"),
    ("weight{k: (2^k-n)/(2^k-n)}", "2^k - n != 0 for every 1 <= k < d"),
    ("phase{k: k*n/n}", "n != 0"),
    ("weight{k: k/k}", ""),
]


@pytest.mark.parametrize(("text", "condition"), [("n/n", "n != 0"), ("(d-2)/(d-2)", "d != 2")])
def test_a_divisor_cancelled_in_a_dirac_text_stays_in_the_claim(text: str, condition: str) -> None:
    left, right = parse_diagram(f"({text}) {ID}"), parse_diagram(ID)
    assert decide_equal(left, right).reason.endswith(f"are defined: {condition}")


@pytest.mark.parametrize(("node", "condition"), INDEXED)
def test_a_divisor_cancelled_at_an_index_stays_in_the_claim(node: str, condition: str) -> None:
    text = f"dim d\ncount n\na = Z(1 -> 1, d) {node}"
    for _ in range(2):
        assert defined_text(parse_diagram(text)) == condition


def test_a_divisor_cancelled_at_two_indices_stays_in_the_claim() -> None:
    text = "dim d\na = Zp(1 -> 1, d) phase{x, y: x*y*(x-y)/(x-y)/d}"
    assert defined_text(parse_diagram(text)) == ("k - k2 != 0 for every 1 <= k < d, 1 <= k2 < d")


def test_a_divisor_that_vanishes_at_the_written_size_is_named() -> None:
    node = "a = Z(1 -> 1, %s) weight{k: (k-%d)/(k-%d)}"
    with pytest.raises(ParseError, match=r"is undefined \(k - 2 != 0 for every 1 <= k < 4 fails"):
        parse_diagram(node % ("literal 4", 2, 2))
    assert not parse_diagram(node % ("literal 4", 7, 7)).divisors
    for size, note in ((2, " (not at the written d = 4)"), (7, "")):
        left = parse_diagram(node % ("4", size, size))
        assert decide_equal(left, parse_diagram("a = Z(1 -> 1, 4)")).reason.endswith(
            f"k - {size} != 0 for every 1 <= k < d{note}"
        )


def test_a_condition_whose_zeros_are_not_found_is_stated() -> None:
    left, right = (
        parse_diagram(f"a = Z(1 -> 1, literal 5000) {t}")
        for t in ("weight{k: (2^k-k-3)/(2^k-k-3)}", "")
    )
    (condition,) = defined_conditions(left, right)
    assert condition.holds({}) is None
    assert condition.refusal({}).startswith("not decided whether a scalar is defined (")
    decision = decide_equal(left, right)
    assert "no oracle sample evaluated" in decision.reason
    assert decision.reason.endswith("are defined: -2^k + k + 3 != 0 for every 1 <= k < 5000")


FRACTIONS = [
    ("(d^2-1)/(d-1)", "d+1", "(h_def0 : d ≠ 1)"),
    ("(2*n+1)/(4*n^2-1)", "1/(2*n-1)", ""),
    ("1/(n*(n+1))", "1/n-1/(n+1)", "(h_n : 0 < n)"),
    ("(n^2-n)/((n-1)*n)*d/(d+n)", "d/(n+d)", "(h_def0 : n ≠ 1)"),
    ("(n^3+n^2-2*n-2)/(n^2-2)", "n+1", ""),
    ("(4^n-1)/(2^n-1)", "2^n+1", "(h_n : 0 < n)"),
    ("(4^n-10*2^n+16)/((2^n-2)*(2^n-8))", "1", "n ≠ 3"),
    ("(8^n-27)/(2^n-3)", "4^n+3*2^n+9", ""),
    ("(1-4^(-n))/(1-2^(-n))", "1+2^(-n)", "(h_n : 0 < n)"),
    ("(d^(2*n)-1)/(d^n-1)", "d^n+1", "(h_def0 : "),
    ("(d^n-1)/(d^(n/2)-1)", "d^(n/2)+1", "(h_def0 : "),
    ("(2^n-1)/(2^(n/2)-1)", "2^(n/2)+1", "(h_n : 0 < n)"),
    ("(d-1)/(sqrt(d)-1)", "sqrt(d)+1", "(h_def0 : "),
    ("(d-2)/(sqrt(d)-sqrt(2))", "sqrt(d)+sqrt(2)", "(h_def0 : "),
    ("(n^2+3*n+2)/(sqrt(n+1)*(n+2))", "sqrt(n+1)", ""),
    ("(6^n-2^n)/(3^n-1)", "2^n", "(h_n : 0 < n)"),
    ("sqrt(n^2+n)", "sqrt(n)*sqrt(n+1)", ""),
    ("(4^(n*d)-1)/(2^(n*d)-1)", "2^(n*d)+1", "(h_def0 : "),
    ("(6^n-1)/(sqrt(6)^n-1)", "sqrt(6)^n+1", "(h_n : 0 < n)"),
    ("(36^n-1296)/(6^n-36)", "6^n+36", "(h_def0 : n ≠ 2)"),
    ("(4^n-9^n)/(2^n-3^n)", "2^n+3^n", "(h_n : 0 < n)"),
    ("exp(I*pi*n)", "(-1)^n", ""),
    ("(-6)^n", "exp(I*pi*n)*6^n", ""),
    ("(n^2-1)/(sqrt(n-1)*(n+1))", "sqrt(n-1)", "(h_def0 : n ≠ 1)"),
    ("(d-2)/(sqrt(d-1)-1)", "sqrt(d-1)+1", "(h_def0 : "),
    ("((d-1)^(2*n)-1)/((d-1)^n-1)", "(d-1)^n+1", "(h_def0 : "),
]


ROOTS = ["sqrt(d-1)", "sqrt(d^2-1)", "1/sqrt(d-1)", "(d-1)^(n/2)"]


@pytest.mark.parametrize("scalar", ROOTS)
def test_the_root_of_a_difference_is_the_principal_complex_root(scalar: str) -> None:
    source = _fraction(scalar, scalar)
    assert "\naxiom " not in source
    assert " ^ ((2 : ℕ) : ℂ)⁻¹)" in source.rsplit("theorem main_diagrams", 1)[1]


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("scalar", ROOTS)
def test_lean_checks_the_root_of_a_difference(scalar: str, tmp_path: Path) -> None:
    ok, message = L.check(_fraction(scalar, scalar), str(tmp_path / "root.lean"))
    assert ok, message


def _fraction(scalar: str, other: str) -> str:
    left, right = parse_diagram(f"{FUSED}scalar {scalar}"), parse_diagram(f"{HEAD}scalar {other}")
    assert not unproved_scalars(left, right)
    return K.lean(_theorem(left, right))


@pytest.mark.parametrize(("scalar", "other", "hypothesis"), FRACTIONS)
def test_two_forms_of_one_fraction_export_a_proof(scalar: str, other: str, hypothesis: str) -> None:
    source = _fraction(scalar, other)
    assert "\naxiom " not in source
    assert hypothesis in source.rsplit("theorem main_diagrams", 1)[1]


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(("scalar", "other", "hypothesis"), FRACTIONS)
def test_lean_checks_two_forms_of_one_fraction(
    scalar: str, other: str, hypothesis: str, tmp_path: Path
) -> None:
    ok, message = L.check(_fraction(scalar, other), str(tmp_path / "fraction.lean"))
    assert ok, message


def test_a_divisor_with_a_sign_has_no_lean_proof() -> None:
    left = parse_diagram(f"{HEAD}scalar (4^n-1)/(2^n+(-1)^n)")
    assert unproved_scalars(left, parse_diagram(f"{HEAD}scalar 2^n-(-1)^n"))
    assert not unproved_scalars(left, left)


@pytest.mark.parametrize(
    ("scalar", "other", "equal"),
    [
        ("(6^n-2^n)/(3^n-1)", "2^n", True),
        ("(30^n-10^n)/(3^n-1)", "10^n", True),
        ("sqrt(n^2+n)", "sqrt(n)*sqrt(n+1)", True),
        ("sqrt(n^2-n)", "sqrt(n)*sqrt(n-1)", True),
        ("(6^n-2^n)/(3^n-1)", "2^n+1", False),
        ("sqrt(n^2+n)", "sqrt(n)*sqrt(n+2)", False),
    ],
)
def test_decide_splits_powers_and_roots(scalar: str, other: str, equal: bool) -> None:
    decision = decide_equal(
        parse_diagram(f"{FUSED}scalar {scalar}"), parse_diagram(f"{HEAD}scalar {other}")
    )
    assert decision.verdict is (EqualityVerdict.EQUAL if equal else EqualityVerdict.UNEQUAL)


ARITY = [
    ("1/(n-1)", "(h_def0 : n ≠ 1)"),
    ("1/(d-2)", "(h_def0 : d ≠ 2)"),
    ("1/((n-1)*(n-2)*(d-n))", "(h_def0 :"),
]


def _arity(scalar: str) -> str:
    left = parse_diagram(f"{HEAD}scalar {scalar}")
    right = parse_diagram(f"dim d\ncount n\na = Z(1 -> 2, d)\nscalar {scalar}")
    return export_refutation(left, right, {"d": 3, "n": 4})


@pytest.mark.parametrize(("scalar", "hypothesis"), ARITY)
def test_an_arity_refutation_states_where_the_scalars_are_defined(
    scalar: str, hypothesis: str
) -> None:
    assert hypothesis in _arity(scalar).split("theorem main_diagrams", 1)[1]


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(("scalar", "hypothesis"), ARITY)
def test_lean_checks_an_arity_refutation_where_defined(
    scalar: str, hypothesis: str, tmp_path: Path
) -> None:
    ok, message = L.check(_arity(scalar), str(tmp_path / "arity.lean"))
    assert ok, message


@pytest.mark.parametrize(("scalar", "value"), [("1/n", "((1 : ℂ) / 3)"), ("2^n", "(8 : ℂ)")])
def test_an_interface_refutation_of_a_family_has_one_count(scalar: str, value: str) -> None:
    left = parse_diagram(f"{HEAD}repeat n: a\nscalar {scalar}")
    source = export_refutation(left, parse_diagram(f"{HEAD}scalar {scalar}"), {"d": 1, "n": 3})
    claim = source.split("theorem main_diagrams", 1)[1].split(":=", 1)[0]
    assert claim.count(value) == 2 and "(n : ℕ)" not in claim


SPIDER = "{}; a = Z(1 -> 1, literal 3){}; scalar {}"


@pytest.mark.parametrize(
    ("counts", "other", "scalar", "why"),
    [
        ("count n, m", "", "n/(n+m)", "m = 0, n = 0 (a scalar is undefined (m + n != 0 fails))"),
        (
            "count n = 0; count m",
            " phase{1: 1/3}",
            "n/(n+m)",
            "m = 0, n = 0 (a scalar is undefined (m + n != 0 fails))",
        ),
        ("dim t", "", "exp(2*pi*I/(t-2))", "t = 2 (a scalar is undefined (t != 2 fails))"),
    ],
)
def test_check_refuses_a_sample_with_an_undefined_scalar(
    counts: str, other: str, scalar: str, why: str
) -> None:
    from archytaszx.repl.commands import Session, format_outcome, run

    session = Session()
    assert run(session, f"define @r = {SPIDER.format(counts, other, scalar)}").ok
    assert run(session, f"load {SPIDER.format(counts, '', scalar)}").ok
    said = format_outcome(run(session, "check against @r"))
    assert said.startswith("check: no mismatch") and f"refused, first at {why}" in said, said


def test_check_still_finds_a_mismatch_where_the_scalar_is_defined() -> None:
    from archytaszx.repl.commands import Session, format_outcome, run

    session = Session()
    left, right = (SPIDER.format("count n, m", p, "n/(n+m)") for p in ("", " phase{1: 1/3}"))
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    assert format_outcome(run(session, "check against @r")).startswith("check: mismatch")


@pytest.mark.parametrize("value", [sp.nan, sp.oo, -sp.oo])
def test_a_scalar_is_a_number(value: sp.Expr) -> None:
    with pytest.raises(ScalarGrammarError, match="no number"):
        Scalar(value)


@pytest.mark.parametrize(
    "ends", ["wire a.out1 -- g.in0", "outputs a.out0, a.out1\ninputs g.in0, a.in0"]
)
def test_the_purified_diagram_keeps_the_cancelled_divisors(ends: str) -> None:
    text = "dim d\ncount n\na = Z(1 -> 2, d)\ng = G(1 -> 0, d)\n" + ends + "\nscalar "
    whole, plain = parse_diagram(text + "n/n"), parse_diagram(text + "1")
    assert defined_text(whole) == defined_text(purify(whole).diagram) == "n != 0"
    assert defined_text(purify(plain).diagram) == ""


def test_composed_and_parallel_diagrams_keep_the_cancelled_divisors() -> None:
    one, two = (parse_diagram(f"{HEAD}scalar {x}") for x in ("n/n", "(n-2)/(n-2)"))
    plain = parse_diagram(f"{HEAD}scalar 1")
    for join in (compose, tensor):
        assert defined_text(join(plain, plain)) == ""
        assert defined_text(join(one, plain)) == defined_text(join(plain, one)) == "n != 0"
        assert "n != 2" in defined_text(join(one, two)) and "n != 0" in defined_text(join(one, two))
        said = decide_equal(join(one, plain), join(plain, plain))
        assert said.verdict is EqualityVerdict.EQUAL
        proof = said.proof
        assert isinstance(proof, K.Theorem)
        source = K.lean(proof)
        assert re.search(r"h_n : 0 < n|n ≠ 0|Defined", source.rsplit("theorem main", 1)[1])
