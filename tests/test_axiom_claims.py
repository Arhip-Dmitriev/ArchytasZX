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

"""The axioms of Lean exports (axiom_claims): each true at small values and under every
hypothesis of the theorem, a count named wherever a side holds it, a left-out one found."""

from __future__ import annotations

import re

import pytest

from archytaszx.diagram.graph import BangBoxId
from archytaszx.repl.parser import parse_diagram, parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.induction import CutRegion
from tests.axiom_claims import examine, hypotheses, unstated

EFFECTS = (
    "a = Z(1 -> 0, d) weight{1}; b = Z(1 -> 0, d) weight{2}; w = W(1 -> 2, d); "
    "wire w.out0 -- a.in0; wire w.out1 -- b.in0"
)


def _effects(first: str, second: str, total: str) -> tuple[str, str]:
    """Two effects under a W node and one effect."""
    text = EFFECTS.replace("{1}", f"{{{first}}}").replace("{2}", f"{{{second}}}")
    return text, f"a = Z(1 -> 0, d) {total}"


PAIRS = {
    "rule": _effects("k: 1/(k+1)", "k: k/(k+1)", ""),
    "excluded": _effects("k: 1/(k+a)", "k: 1/(k+a)", "weight{k: 2/(k+a)}"),
    "missed": _effects("1: 1/(d-3)", "1: 1/(d-3)", "weight{k: 0, 1: 2/(d-3)}"),
}

COPIES = """
count n
z = Z(0 -> 0, literal 2) phase{1: 0}
w = Z(1 -> 1, literal 2)
repeat n as V index m: z
"""


def _counted() -> kernel.Theorem:
    """n copies of the scalar 2 against the scalar 2^n."""
    power = parse_dsl("count n\nw = Z(1 -> 1, literal 2)\nscalar 2^n\n")
    return kernel.contraction(parse_dsl(COPIES), power)


@pytest.mark.parametrize("name", list(PAIRS))
def test_an_unproved_step_is_true_under_the_hypotheses(name: str) -> None:
    found = decide_equal(*map(parse_diagram, PAIRS[name]))
    if not isinstance(found.proof, kernel.Theorem):
        assert name == "missed"
        return
    for semantic in (True, False):
        source, report = examine(found.proof, semantic)
        assert not report.false and not unstated(source), (source, report)
        if "\naxiom " in source:
            assert report.held, report


def test_a_count_is_named_wherever_a_side_holds_it() -> None:
    source, report = examine(_counted(), semantic=False)
    assert "axiom contraction1 : ∀ (n : Nat), (d0 n) = (d1 n)" in source
    assert list(report.held) == ["contraction1"] and not report.false


def test_a_count_left_out_is_found(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(kernel, "_count_names", lambda _: frozenset())
    source, report = examine(_counted(), semantic=False)
    assert "(d0 n) = d1" in source and not report.held


def test_a_divisor_that_may_be_0_is_a_hypothesis_of_every_step() -> None:
    found = decide_equal(*map(parse_diagram, PAIRS["excluded"]))
    assert isinstance(found.proof, kernel.Theorem)
    source = kernel.lean(found.proof, semantic=False)
    assert "holds where the scalars are defined: a + k != 0" in " ".join(source.split())
    assert "axiom Defined : Prop" in source and "theorem main : Defined → " in source
    assert not unstated(source) and unstated(source.replace(": Defined → ", ": "))


@pytest.mark.parametrize(
    ("kind", "given", "scalar"),
    [
        (" : Prop", "Defined", "(d-1)^(n^2)/(d-1)^n"),
        ("_n : Nat → Prop", "Defined_n n", "(d-1)^(n*(n-1))"),
    ],
)
def test_a_power_of_a_scalar_that_may_be_0(kind: str, given: str, scalar: str) -> None:
    head = "dim d\ncount n\na = Z(1 -> 1, d)\n"
    power = f"{head}b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nscalar (d-1)^(n^2-n)"
    found = decide_equal(parse_dsl(power), parse_dsl(f"{head}scalar {scalar}"))
    assert isinstance(found.proof, kernel.Theorem)
    source, report = examine(found.proof, semantic=False)
    assert f"axiom Defined{kind}\n" in source
    assert f"theorem main : ∀ (n : Nat), {given} → " in source
    assert not report.false and report.held and not unstated(source)


def test_the_condition_of_a_phase_stays_on_the_step_and_the_claim() -> None:
    head = "dim d\ncount n\na = Z(1 -> 1, d) "
    pair = [f"{head}phase{{k: {p}}}\n" for p in ("k/(d-3) + k*n", "k/(d-3)")]
    found = decide_equal(*map(parse_dsl, pair))
    assert isinstance(found.proof, kernel.Theorem)
    for source in (kernel.lean(found.proof), examine(found.proof, semantic=False)[0]):
        if "axiom Diagram" in source:
            assert "d != 3 -/\naxiom Defined : Prop" in source
            assert "theorem main : ∀ (n : Nat), Defined → (d0 n) = " in source
        assert not unstated(source), source


def _in_context() -> kernel.Theorem:
    """Two effects under W replaced by one, beside n spiders with a scalar that reads n."""
    copies = "v = Z(1 -> 1, d)\nrepeat n as V: v\n"
    left, right = (t.replace("; ", "\n") for t in PAIRS["excluded"])
    inner = decide_equal(parse_diagram(left), parse_diagram(right)).proof
    assert isinstance(inner, kernel.Theorem)
    whole = parse_dsl(
        f"dim d\ncount n\n{left}\n{copies}inputs w.in0, v.in0\noutputs v.out0\nscalar 1/(n-3)\n"
    )
    region = frozenset(whole.nodes) - whole.bang_boxes[BangBoxId(0)].node_scope
    ends = tuple(p for p in whole.boundary_inputs if p.node_id in region)
    cut = CutRegion(region=region, inputs=ends, outputs=(), cuts={})
    return kernel.congr(inner, whole, cut)


def test_a_step_keeps_the_conditions_whose_counts_it_holds() -> None:
    source, report = examine(_in_context(), semantic=False)
    assert "axiom Defined : Prop" in source and "axiom Defined_n : Nat → Prop" in source
    assert "theorem main : ∀ (n : Nat), Defined → Defined_n n → " in source
    assert re.search(r"axiom \w+ : Defined → d\d+ = d\d+", source), source
    assert not report.false and not unstated(source)
    assert unstated(source.replace(": Defined → ", ": "))


def test_a_context_gives_one_value_to_equal_regions() -> None:
    t = _in_context()
    _, report = examine(t, semantic=False)
    assert any(name.startswith("plug") for name in report.held), report
    assert not report.false and not report.open, report
    twice = t.rhs.copy()
    twice.multiply_scalar(t.rhs.scalar)
    wrong = kernel.Theorem(kernel._TOKEN, t.lhs, twice, t.inference, t.assumptions, t.domain)
    _, report = examine(wrong, semantic=False)
    assert any(name.startswith("plug") for name in report.false), report


def test_a_hypothesis_left_out_is_found() -> None:
    source = (
        "axiom unproved_X_1 (d : ℕ) (h : 1 ≤ d) : A\n\n"
        "theorem main (d : ℕ) (h : 1 ≤ d) (h_def0 : d ≠ 3) : A := x\n"
    )
    assert hypotheses("(d : ℕ) (h : 1 ≤ d) (h_def0 : d ≠ 3) : A") == [
        "(h : 1 ≤ d)",
        "(h_def0 : d ≠ 3)",
    ]
    assert unstated(source) == ["unproved_X_1"]
