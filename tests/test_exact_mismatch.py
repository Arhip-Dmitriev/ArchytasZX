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

"""A numeric difference is a mismatch only when the exact values differ (F306)."""

from __future__ import annotations

from typing import Any

import numpy as np
import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.phase import Phase, PhaseDomainError
from archytaszx.algebra.scalar import Scalar, ScalarDomainError
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import certificate, check
from archytaszx.semantics.check import EqualityMode, compare
from archytaszx.semantics.contract_numeric import ContractPrecisionError, contract, rounding
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.induction import build_obligation, discharge_base
from archytaszx.semantics.residue_check import WORK_LIMIT, ResidueCheck, residue_check

Z3 = "z = Z(0 -> 0, literal 3) phase{1: 1/3, 2: 2/3}"
Z5 = "z = Z(0 -> 0, literal 5) phase{1: 1/5, 2: 2/5, 3: 3/5, 4: 4/5}"
ONE = "a = Z(0 -> 1, literal 3)"
COPIES = "count n\na = Z(0 -> 1, literal 2)\n{}\nrepeat n: a\nscalar {}"


@pytest.mark.parametrize("scalar", ["10^12", "10^20", "10^12*sqrt(3)"])
def test_a_cancelled_sum_times_a_large_scalar_is_no_difference(scalar: str) -> None:
    left, right = (parse_diagram(f"{z}\nscalar {scalar}") for z in (Z3, Z5))
    assert decide_equal(left, right).verdict is EqualityVerdict.EQUAL


def test_a_cancelled_sum_with_no_exact_comparison_is_undecided() -> None:
    left, right = (parse_diagram(f"{z}\nscalar 10^12*pi") for z in (Z3, Z5))
    assert decide_equal(left, right).verdict is EqualityVerdict.UNKNOWN


@pytest.mark.parametrize("scalar", ["(n+1)^8", "n^8", "n^16", "2^(16*n)"])
def test_a_cancelled_sum_times_a_growing_scalar_is_no_difference(scalar: str) -> None:
    left, right = (parse_diagram(COPIES.format(z, scalar)) for z in (Z3, Z5))
    assert decide_equal(left, right).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize(
    ("one", "two"),
    [
        (ONE + "\nscalar 10^(-12)", ONE + "\nscalar 2*10^(-12)"),
        (ONE, ONE + "\nscalar 1 + 10^(-12)"),
        (Z3 + "\nscalar 10^12", "scalar 10^(-12)"),
        (ONE + "\nscalar 10^12", ONE + "\nscalar 10^12 + 1"),
        (ONE + "\nscalar pi", ONE + "\nscalar pi + 1/1000"),
    ],
)
def test_a_small_true_difference_stays(one: str, two: str) -> None:
    decision = decide_equal(parse_diagram(one), parse_diagram(two))
    assert decision.verdict is EqualityVerdict.UNEQUAL


def test_the_comparison_is_settled_exactly() -> None:
    left, right = (parse_diagram(f"{z}\nscalar 10^20") for z in (Z3, Z5))
    raw = compare(left, right, {}, confirm=False)
    assert not raw.matched and raw.max_abs_deviation > 1.0
    assert compare(left, right, {}).matched
    apart = compare(left, parse_diagram("scalar 1/1000"), {})
    assert not apart.matched


def test_a_difference_at_another_entry_than_the_rounding_is_found() -> None:
    big = f"{ONE}\nb = Z(0 -> 1, literal 3) phase{{1: 1/2}}\noutputs a.out0, b.out0"
    left = parse_diagram(big + "\nscalar 1/3")
    right = parse_diagram(big + "\nscalar 1/3 + 1/1000")
    found = compare(left, right, {})
    assert not found.matched and found.index is not None
    assert residue_check(left, right, {}, entry=found.index).status == "mismatch"


def test_without_an_exact_comparison_the_rounding_error_decides(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(check, "residue_check", lambda *_, **__: ResidueCheck("not run", "off"))
    left, right = (parse_diagram(f"{z}\nscalar 10^20") for z in (Z3, Z5))
    with pytest.raises(ContractPrecisionError, match="off"):
        compare(left, right, {})
    assert not compare(left, parse_diagram("scalar 10^10"), {}).matched
    decision = decide_equal(left, right, use_symbolic=False)
    assert decision.verdict is not EqualityVerdict.UNEQUAL


def test_the_rounding_bound_covers_the_error() -> None:
    texts = [
        "a = X(1 -> 2, literal 7) phase{1: 1/7, 3: 2/7}\nF1 = F(literal 7)\nF1 -> a",
        "a = X(0 -> 1, literal 5) phase{k: k/5}\nb = Z(1 -> 1, literal 5) phase{k: k*k/5}\na -> b",
    ]
    for text in texts:
        diagram = parse_diagram(text)
        got = contract(diagram).tensor
        twice = contract(parse_diagram(text + "\nscalar 3")).tensor / 3
        assert np.all(np.abs(got - twice) <= rounding(diagram))
        assert np.all(rounding(diagram) < 1e-9)


@pytest.mark.parametrize("d", [7, 97, 499])
def test_the_rounding_bound_covers_the_fourier_matrix(d: int) -> None:
    diagram = parse_diagram(f"F1 = F(literal {d})")
    exact = np.exp(2j * np.pi * (np.outer(np.arange(d), np.arange(d)) % d) / d) / np.sqrt(d)
    assert np.all(np.abs(contract(diagram).tensor - exact) <= rounding(diagram))


@pytest.mark.parametrize("size", ["10^11", "10^15", "10^20", "10^40"])
def test_a_large_irrational_phase_is_evaluated_to_full_precision(size: str) -> None:
    node = "Z(1 -> 1, literal 2) phase{1: "
    pair = f"a = {node}{size}*sqrt(2)}}\nb = {node}{size}*sqrt(3)}}\na -> b"
    left = parse_diagram(pair)
    right = parse_diagram(f"a = {node}{size}*sqrt(2)+{size}*sqrt(3)}}")
    assert compare(left, right, {}).max_abs_deviation < 1e-14
    assert decide_equal(left, right).verdict is EqualityVerdict.EQUAL
    other = parse_diagram(f"a = {node}{size}*sqrt(2)+{size}*sqrt(3)+1/1000}}")
    assert not compare(left, other, {}).matched


@pytest.mark.parametrize("k", [3, 15, 40, 300])
def test_a_phase_and_a_scalar_have_the_value_of_a_longer_evaluation(k: int) -> None:
    turns = 10**k * sp.sqrt(2)
    value = sp.exp(2 * sp.pi * sp.I * turns)
    exact = complex(sp.N(value, k + 60, maxn=k + 200))
    assert abs(Phase(turns).to_complex() - exact) < 1e-15
    assert abs(Scalar(value).to_complex() - exact) < 1e-15


def test_a_phase_that_grows_with_a_count_is_evaluated_to_full_precision() -> None:
    node = "Z(1 -> 1, literal 2) phase{1: "
    copies = "count n\nc = Z(0 -> 1, literal 2)\nrepeat n: c\n"
    one, two = "10^(5*n)*sqrt(2)", "10^(5*n)*sqrt(3)"
    left = parse_diagram(
        f"{copies}a = {node}{one}}}\nb = {node}{two}}}\na -> b\n"
        "inputs a.in0\noutputs b.out0, c.out0"
    )
    right = parse_diagram(f"{copies}a = {node}{one}+{two}}}\ninputs a.in0\noutputs a.out0, c.out0")
    assert decide_equal(left, right).verdict is EqualityVerdict.EQUAL
    for n in range(5):
        assert compare(left, right, {"n": n}).matched


def test_an_angle_past_the_digit_limit_has_no_value() -> None:
    turns = 10**10_001 * sp.sqrt(2)
    with pytest.raises(PhaseDomainError, match="digits"):
        Phase(turns).to_complex()
    with pytest.raises(ScalarDomainError, match="digits"):
        Scalar(sp.exp(2 * sp.pi * sp.I * turns)).to_complex()


def test_a_certificate_with_no_settled_comparison_is_not_verified(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    diagram = parse_diagram(ONE)
    made = certificate.certify(diagram, [])
    assert certificate.verify(made, {}).verified

    def refuse(*_: object, **__: object) -> None:
        raise ContractPrecisionError("off")

    monkeypatch.setattr(certificate, "compare", refuse)
    report = certificate.verify(made, {})
    assert not report.verified and "not checked" in report.reason


def test_the_entry_of_a_mismatch_has_a_larger_work_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[tuple[bool, int]] = []

    def spy(*args: Any, **options: Any) -> ResidueCheck:
        seen.append(("entry" in options, options.get("work", WORK_LIMIT)))
        return residue_check(*args, **options)

    monkeypatch.setattr(check, "residue_check", spy)
    left, right = (parse_diagram(f"{z}\nscalar 10^20") for z in (Z3, Z5))
    assert compare(left, right, {}).matched
    assert seen == [(True, 8 * WORK_LIMIT), (False, WORK_LIMIT)]


def test_a_base_that_differs_below_the_tolerance_is_no_base() -> None:
    text = "count n\na = Z(0 -> 1, literal 3)\nrepeat n: a"
    left = parse_diagram(text)
    right = parse_diagram(text + "\nscalar 1 + 10^(-12)")
    obligation = build_obligation(left, right, index="n")
    assert not discharge_base(obligation, mode=EqualityMode.EXACT).matched


PHASE, POSITIVE = EqualityMode.UP_TO_GLOBAL_PHASE, EqualityMode.UP_TO_POSITIVE_SCALAR
MAP = "a = Z(1 -> 2, literal 3) phase{1: 1/3, 2: 1/7}\nscalar "


@pytest.mark.parametrize(
    ("one", "two", "phase", "positive"),
    [
        (MAP + "10^20", MAP + "10^20*exp(2*pi*I/5)", True, False),
        (MAP + "10^20", MAP + "2*10^20", False, True),
        (MAP + "10^20", MAP + "-10^20", True, False),
        (MAP + "1", MAP + "1 + 10^(-6)", False, True),
        (MAP + "10^20", MAP.replace("1/7", "1/7 + 1/1000") + "10^20", False, False),
        (Z3 + "\nscalar 10^20", Z5 + "\nscalar 10^20", True, True),
        (Z3 + "\nscalar 10^20", "scalar 1", False, False),
        (Z3 + "\nscalar 10^20", "scalar 10^20", False, False),
    ],
)
def test_the_modes_up_to_a_factor_are_settled_exactly(
    one: str, two: str, phase: bool, positive: bool
) -> None:
    left, right = parse_diagram(one), parse_diagram(two)
    for a, b in ((left, right), (right, left)):
        assert compare(a, b, {}, mode=PHASE).matched is phase
        assert compare(a, b, {}, mode=POSITIVE).matched is positive


def test_a_factor_with_no_exact_comparison_rests_on_the_rounding_error(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(check, "residue_check", lambda *_, **__: ResidueCheck("not run", "off"))
    left = parse_diagram(MAP + "10^20")
    apart = parse_diagram(MAP.replace("1/7", "1/7 + 1/1000") + "10^20")
    for mode in (PHASE, POSITIVE):
        assert not compare(left, apart, {}, mode=mode).matched
        one, two = (parse_diagram(f"{z}\nscalar 10^20") for z in (Z3, Z5))
        with pytest.raises(ContractPrecisionError, match="off"):
            compare(one, two, {}, mode=mode)
