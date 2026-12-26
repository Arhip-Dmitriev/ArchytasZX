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
"""Path sums compared as congruences: Draper pairs, altered pairs and hand-made sums."""

from __future__ import annotations

import re
from dataclasses import replace
from fractions import Fraction
from typing import Any

import pytest

from archytaszx.algebra import pathsum as ps
from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly, canonical, reduce
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_pathsum
from archytaszx.semantics import pathsum_congruence as pc
from archytaszx.semantics.decide import EqualityVerdict, decide_general
from archytaszx.semantics.lean_pathsum import export_net
from archytaszx.semantics.pathsum_congruence import congruent
from archytaszx.semantics.pathsum_diagram import from_diagram
from benchmarks import breaks, ir, stages, subject

DRAPER = {i.id: i for i in subject.instances(list(subject.catalogue()))}["draper_adder/main"]
HALF = Fraction(1, 2)


@pytest.fixture(autouse=True)
def _short_groups(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pc, "CONGRUENCE_DIGITS", 2)


def _sums(n: int, edit: breaks.Edit | None = None) -> tuple[PathSum, PathSum]:
    i = DRAPER
    if edit is not None:
        i = subject.Instance(i.subject, i.equation, i.restriction, edit)
    a, b = (from_diagram(x, triangles=True) for x in stages.diagrams(subject.script(i, n, 2).text))
    assert isinstance(a, PathSum) and isinstance(b, PathSum)
    return a, b


def _reduced_same(a: PathSum, b: PathSum) -> bool:
    """Whether the forms after the whole reduction are the same."""
    left, right = canonical(reduce(a), parity=True), canonical(reduce(b), parity=True)
    return left is not None and right is not None and left.same(right)


@pytest.mark.parametrize("n", [2, 3, 5, 9, 17])
def test_the_draper_pair_is_equal(n: int) -> None:
    assert congruent(*_sums(n)) == (
        f"path sums reduce to one phase and the same congruences mod 2^{n}"
    )


def _gates(n: int) -> list[ir.Gate]:
    return list(DRAPER.equation.circuit(n, 2).gates)


@pytest.mark.parametrize("n", [2, 3, 4])
def test_a_dropped_gate_is_never_equal(n: int) -> None:
    fired = 0
    for k, gate in enumerate(_gates(n)):
        try:
            a, b = _sums(n, breaks.Edit("missing_gate", str(k), {"index": k}))
        except breaks.NotApplicable:
            continue
        fired += 1
        assert congruent(a, b) is None, (k, gate)
    assert fired > n * n


@pytest.mark.parametrize("n", [2, 3, 4])
@pytest.mark.parametrize("change", ["drop", "negate", "halve", "double"])
def test_a_changed_rotation_is_equal_only_when_the_reduced_forms_are(n: int, change: str) -> None:
    left, right = _sums(n)
    settled = 0
    for mono, c in list(left.phase.terms.items()):
        new = {"drop": Fraction(0), "negate": -c, "halve": c / 2, "double": 2 * c}[change]
        changed = left.copy()
        changed.phase.add(mono, new - c)
        if congruent(changed, right) is not None:
            assert _reduced_same(changed, right), (mono, c)
            continue
        settled += 1
    assert settled


@pytest.mark.parametrize("n", [3, 4])
def test_an_added_x_gate_or_a_global_phase_is_never_equal(n: int) -> None:
    for wire in [f"{r}{k}" for r in "ab" for k in range(n)]:
        edit = breaks.Edit("extra_gate", wire, {"wire": wire, "role": "phase", "slot": 0})
        assert congruent(*_sums(n, edit)) is None
    edit = breaks.Edit("global_phase", "1/7", {"factor": "exp(2*pi*I/7)"})
    assert congruent(*_sums(n, edit)) is None


def _congruence(k: int, s: dict[tuple[int, ...], int], first: int = 100, **changes: Any) -> PathSum:
    """The sum over ``k`` digits of ``S`` in 8 boundary variables, divided by 2^k."""
    phase = PhasePoly()
    for j in range(k):
        for m, c in s.items():
            phase.add(frozenset({first + j, *m}), Fraction(c * 2**j, 2**k))
    base = PathSum(
        tuple(range(8)),
        set(range(first, first + k)),
        phase,
        Cyclo.rational(Fraction(1, 2**k)),
        0,
        [],
    )
    return replace(base, **changes)


S: dict[tuple[int, ...], int] = {
    (0,): 1,
    (1,): 2,
    (2,): 4,
    (3,): 1,
    (4,): 2,
    (5,): 4,
    (6,): -1,
    (7,): -2,
}


def test_an_odd_multiple_is_the_same_congruence() -> None:
    for unit in (3, 5, -1):
        times = {m: unit * c for m, c in S.items()}
        assert congruent(_congruence(3, S), _congruence(3, times, 200)) is not None


@pytest.mark.parametrize(
    "other",
    [
        {**S, (): 1},
        {**S, (7,): 2},
        {**S, (5,): 0},
        {**S, (0, 1): 4},
        {m: 2 * c for m, c in S.items()},
    ],
)
def test_another_congruence_is_not_equal(other: dict[tuple[int, ...], int]) -> None:
    assert congruent(_congruence(3, S), _congruence(3, other)) is None


def test_another_modulus_is_not_equal() -> None:
    a, b = _congruence(3, S), _congruence(4, S)
    assert congruent(a, b) is None
    assert congruent(b, a) is None
    assert congruent(a, replace(b, const=a.const)) is None


def test_another_constant_phase_or_constraint_is_not_equal() -> None:
    a = _congruence(3, S)
    assert congruent(a, _congruence(3, S)) is not None
    assert congruent(a, replace(a, const=Cyclo.rational(Fraction(1, 4)))) is None
    assert congruent(a, replace(a, sqrt2=1)) is None
    assert congruent(a, replace(a, const=a.const * Cyclo.root(HALF))) is None
    phase = a.phase.copy()
    phase.add(frozenset({0, 1}), HALF)
    assert congruent(a, replace(a, phase=phase)) is None
    tie = frozenset({frozenset({0}), frozenset({3})})
    assert congruent(a, replace(a, constraints=[tie])) is None
    assert congruent(replace(a, constraints=[tie]), replace(a, constraints=[tie])) is not None
    other = frozenset({frozenset({0}), frozenset({3}), frozenset()})
    assert congruent(replace(a, constraints=[other]), replace(a, constraints=[other])) is None


def test_a_missing_digit_is_not_equal() -> None:
    a = _congruence(3, S)
    phase = PhasePoly()
    for m, c in a.phase.terms.items():
        if 101 not in m:
            phase.add(m, c)
    b = replace(a, path=a.path - {101}, phase=phase)
    assert congruent(a, b) is None
    assert congruent(b, b) is None


def test_a_wide_pair_without_a_digit_group_is_left_alone(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pc, "congruence_form", lambda _raw: pytest.fail("reduced"))
    phase = PhasePoly()
    phase.add(frozenset({9, 0}), Fraction(1, 2**9))
    a = PathSum((0, 1), {9}, phase, ps.Cyclo.rational(1), 0, [])
    assert congruent(a, a) is None


def test_decide_proves_the_draper_pair_by_congruences() -> None:
    left, right = stages.diagrams(subject.script(DRAPER, 9, 2).text)
    found = decide_general(left, right, prove_equal=True)
    assert found.verdict is EqualityVerdict.EQUAL
    assert "the same congruences mod 2^9" in found.reason
    text = export_net(left, right)
    assert "apply finalCB_sound 512" in text
    assert "dyadicB" not in text


@pytest.mark.parametrize(("longest", "ruled"), [(1 << 20, 0), (1 << 8, 1)])
def test_a_large_congruence_proof_lists_its_nodes(
    longest: int, ruled: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_pathsum, "DENSE_MAX", longest)
    left, right = stages.diagrams(subject.script(DRAPER, 9, 2).text)
    text = export_net(left, right, diagrams=True)
    assert text.count("NS.node") == 2 and "⟨.B, " in text and "⟨.S, " in text
    assert text.count("theorem ndL") == 0 and text.count("theorem ndR") == 2 * ruled
    assert text.count("nodes_sound_off") == 2 * ruled
    assert text.count("disjF_pairwise") == 2
    assert text.count("\npins_chain ") == text.count("pinsB_sound ") == 2
    assert "import ArchytasZX.PathSumPinBlocks" in text and "theorem pinsL_ok" not in text
    rows = re.findall(
        r"\[[^\[\]]*\]", text.split("def PTs : List (List ℕ) := [", 1)[1].split("\n", 1)[0]
    )
    assert len(rows) - 1 == len(set(rows[1:])) > 1
    assert K.diagram_level(text)


def test_a_small_congruence_proof_has_one_theorem_per_node() -> None:
    left, right = stages.diagrams(subject.script(DRAPER, 4, 2).text)
    text = export_net(left, right)
    assert "finalC_sound" in text and "NS.node" not in text and "theorem ndL0" in text
    assert "pins_chain" not in text


@pytest.mark.parametrize("n", [3, 4])
def test_decide_does_not_call_an_altered_draper_pair_equal(n: int) -> None:
    edit = breaks.Edit("missing_gate", "last", {"index": 1})
    i = subject.Instance(DRAPER.subject, DRAPER.equation, DRAPER.restriction, edit)
    left, right = stages.diagrams(subject.script(i, n, 2).text)
    assert decide_general(left, right).verdict is EqualityVerdict.UNEQUAL
