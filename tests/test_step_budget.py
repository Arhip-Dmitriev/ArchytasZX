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

"""A simplification above its step budget leaves a comparison undecided."""

from __future__ import annotations

import pytest

from archytaszx.algebra.scalar import ScalarBudgetError
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import (
    check,
    contract_symbolic,
    kernel,
    meeting,
    periodic,
)
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.prove import induction_base


def two(first: str, other: str) -> str:
    """Copies of two W nodes that meet in a Z spider, with a phase after each output."""
    return (
        "dim d\ncount n\nrepeat n as A: u = W(1 -> 2, d), "
        f"a = Z(1 -> 1, d) phase{{1: {first}}}, b = Z(1 -> 1, d) phase{{1: {other}}}, "
        "w = W(1 -> 2, d), v = Z(3 -> 1, d)\n"
        "wire u.out0 -- a.in0, a.out0 -- w.in0, u.out1 -- b.in0, b.out0 -- v.in0, "
        "w.out0 -- v.in1, w.out1 -- v.in2\n"
        "chain A: v.out0 -> u.in0\ninputs u.in0\noutputs v.out0"
    )


FED_BACK = """dim d
count n
repeat 2*n + 1 as A: a0 = W(1 -> 2, d), a1 = Z(3 -> 1, d) phase{{1: {0}}}, \
a2 = Z(0 -> 1, d) phase{{1: -s+t, 2: 1/2}}
wire a0.out1 -- a0.in0, a1.out0 -- a1.in2, a0.out0 -- a1.in1
chain A: a2.out0 -> a1.in0
inputs a1.in0
outputs a2.out0"""
"""Copies whose base case holds by a contraction at ``d >= 3`` only."""


def over(*_args: object, **_options: object) -> None:
    """Raise as a simplification above its budget does."""
    raise ScalarBudgetError("simplification exceeded its step budget")


def test_decide_answers_on_copies_of_two_w_nodes() -> None:
    decision = decide_equal(*map(parse_dsl, (two("1/8", "1/3"), two("1/3", "1/8"))))
    assert decision.verdict is not EqualityVerdict.UNEQUAL
    if decision.verdict is EqualityVerdict.UNKNOWN:
        assert decision.why


def test_a_period_above_the_budget_names_the_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    side = parse_dsl(two("1/8", "1/3")).substitute({"d": 2})
    monkeypatch.setattr(contract_symbolic, "contract_symbolic", over)
    with pytest.raises(periodic.PeriodicError, match="limit 64 steps"):
        periodic.chain_period(side, "n")


def test_a_symbolic_link_is_refused_before_the_contraction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(contract_symbolic, "contract_symbolic", over)
    with pytest.raises(periodic.PeriodicError, match="link dimensions not concrete"):
        periodic.chain_period(parse_dsl(two("1/8", "1/3")), "n")


def test_the_kernel_refuses_a_comparison_above_the_budget(monkeypatch: pytest.MonkeyPatch) -> None:
    side = parse_dsl("a = Z(1 -> 1, 2)\ninputs a.in0\noutputs a.out0")
    monkeypatch.setattr(check, "compare_symbolic", over)
    with pytest.raises(kernel.KernelError, match="step budget"):
        kernel.contraction(side, side)


def test_a_base_case_the_kernel_refuses_leaves_the_route_undecided() -> None:
    pair = [parse_dsl(FED_BACK.format(phase)) for phase in ("1/2", "3/5")]
    base = [induction_base(side, "n") for side in pair]
    with pytest.raises(meeting.MeetingError):
        meeting.decided(base[0], base[1])
    decision = decide_equal(*pair)
    assert decision.verdict is not EqualityVerdict.UNEQUAL
