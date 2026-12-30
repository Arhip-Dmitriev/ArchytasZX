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

"""A Lean export states where the scalars of its pair are defined, or there is none."""

from __future__ import annotations

import copy
import pickle
import re
from collections.abc import Callable, Iterator
from pathlib import Path

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_diagram, parse_dsl
from archytaszx.semantics import (
    kernel,
    lean_affine,
    lean_bounded,
    lean_family,
    lean_idx_family,
    lean_open,
    lean_pattern,
)
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.defined import needed_conditions
from archytaszx.semantics.family_proof import general_proof
from archytaszx.semantics.lean_net import check
from archytaszx.semantics.lean_range_read import ReadBackError, read_back
from archytaszx.semantics.lean_stated import (
    Bound,
    Hypothesis,
    LeanText,
    bound,
    carry,
    held,
    unstated,
)

from . import test_adder_boxed as boxed
from . import test_affine_width as affine
from . import test_family_proof as family
from . import test_lean_bounded as bounded
from . import test_lean_family_qubit as qubit
from . import test_lean_hub as hub
from . import test_lean_idx as idx
from . import test_lean_open as line
from . import test_lean_periodic as periodic
from . import test_lean_text_sizes as sizes
from . import test_meeting as meeting
from . import test_open_width as open_width
from . import test_pattern_width as pattern
from . import test_qft_fourier as shifts
from . import test_tree_w_fusion as tree
from .test_general_box import DOUBLE
from .test_lean_net import needs_lean

UNITS: dict[str, tuple[str, str]] = {
    "ripple_increment": (qubit.INCREMENT, qubit.SUCCESSOR),
    "fca": ("dim d = 2" + boxed.FCA, "dim d = 2" + boxed.FCA_SPEC),
    "draper": ("dim d = 2" + boxed.DRAPER, "dim d = 2" + boxed.DRAPER_SPEC),
    "w_state": (tree.CIRCUIT, tree.SPEC),
    "coined_quantum_walk": idx.SIDES["walk"][:2],
    "ghz_log_depth": idx.SIDES["ghz"][:2],
    "qram": idx.SIDES["qram"][:2],
}
"""The two sides of each unit but dqc1."""

STATED = {
    "ripple_increment": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "fca": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "draper": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "coined_quantum_walk": {"n/n": "(hn : 1 ≤ n)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "ghz_log_depth": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "qram": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
    "dqc1": {"n/n": "(h_def0 : n ≠ 0)", "(n - 2)/(n - 2)": "(h_def0 : n ≠ 2)"},
}
"""The hypothesis of the units whose export states the condition; the others have none."""


def _with_factor(text: str, factor: str) -> str:
    """``text`` with its scalar times ``factor``."""
    found = re.search(r"^scalar (.*)$", text, re.MULTILINE)
    if found is None:
        return f"{text.rstrip()}\nscalar {factor}\n"
    return text.replace(found[0], f"scalar ({found[1]})*({factor})")


def _sides(name: str, factor: str) -> tuple[Diagram, Diagram]:
    if name == "dqc1":
        whole = f"2^(n - 1/2)*(sqrt(2)/2)^n*({factor})"
        return hub._circuit(scalar=whole), hub._state()
    left, right = UNITS[name]
    return parse_dsl(_with_factor(left, factor)), parse_dsl(right)


@pytest.mark.slow
@pytest.mark.parametrize("factor", ["n/n", "(n - 2)/(n - 2)"])
@pytest.mark.parametrize("name", sorted([*UNITS, "dqc1"]))
def test_the_certificate_of_a_decided_pair_states_the_condition(name: str, factor: str) -> None:
    session = Session()
    session.names["l"], session.names["r"] = _sides(name, factor)
    value = "0" if factor == "n/n" else "2"
    assert run(session, "load @l").ok
    said = " ".join(b.text for b in run(session, "decide against @r").blocks if isinstance(b, Text))
    assert "equal" in said and f"n != {value}" in said
    outcome = run(session, "certificate lean")
    text = "\n".join(b.text for b in outcome.blocks if isinstance(b, Text))
    if name not in STATED:
        assert not outcome.ok and "no Lean export: the scalars are defined only at" in text
        assert "theorem main" not in text
        return
    assert outcome.ok and "\naxiom " not in text
    [goal] = re.findall(r"^theorem main\b(.*?):=", text, re.MULTILINE | re.DOTALL)
    assert STATED[name][factor] in goal


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", ["coined_quantum_walk", "ghz_log_depth", "qram"])
def test_lean_proves_an_index_export_with_the_hypothesis(name: str, tmp_path: Path) -> None:
    low = 1 if name == "coined_quantum_walk" else 0
    for left, right in (_sides(name, "(n - 2)/(n - 2)"), _sides(name, "(n - 2)/(n - 2)")[::-1]):
        source = lean_idx_family.export_index(left, right, ("n",), "main", low)
        assert source is not None and "(h_def0 : n ≠ 2)" in source
        ok, output = check(source, str(tmp_path / "stated.lean"))
        assert ok and "sorry" not in output, output


WIDE = {
    "affine": (lean_affine.export_affine, affine.EQUAL),
    "bounded": (lean_bounded.export_bounded, bounded.CASES),
    "open": (lean_open.export_open, line.CASES),
    "pattern": (lean_pattern.export_pattern, pattern.EQUAL),
}
"""The exports of families of bounded width, each with its pairs."""


FACTORS = {
    "(n - 2)/(n - 2)": "n ≠ 2",
    "(2^n - n - 2)/(2^n - n - 2)": "((2 : ℂ) ^ n)",
    "(n*s - 1)/(n*s - 1)": "* (n : ℂ))",
}
"""A cancelled factor and a part of the hypothesis it gives."""


def _wide(kind: str, factor: str) -> Iterator[tuple[str, tuple[Diagram, Diagram]]]:
    """The least and the last pair of ``kind`` by length and their files, the left side times
    ``factor``."""
    export, cases = WIDE[kind]
    texts = sorted((x[:2] for x in cases.values()), key=lambda x: len("".join(x)))
    for left, right in (texts[0], texts[-1]):
        read = open_width.read if kind == "open" else parse_dsl
        pair = read(_with_factor(left, factor)), read(right)
        yield export(*pair), pair


@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("kind", sorted(WIDE))
def test_a_family_of_bounded_width_states_the_condition(kind: str, factor: str) -> None:
    for source, pair in _wide(kind, factor):
        goal = source.split("theorem main ", 1)[1].split("(h_def0 : ", 1)[1]
        assert FACTORS[factor] in goal.split(":=", 1)[0]
        assert unstated(source, "main", pair) == ""
        assert unstated(str(source), "main", pair) != ""


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("kind", sorted(WIDE))
def test_lean_proves_a_family_of_bounded_width_with_the_hypothesis(
    kind: str, factor: str, tmp_path: Path
) -> None:
    for source, _pair in _wide(kind, factor):
        ok, output = check(source, str(tmp_path / "wide.lean"))
        assert ok and "sorry" not in output, output


def _ring(name: str, factor: str) -> str:
    left, right = bounded.CASES[name][:2]
    theorem = decide_equal(parse_dsl(_with_factor(left, factor)), parse_dsl(right)).proof
    assert isinstance(theorem, kernel.Theorem) and "bounded_width" in theorem.leaves()
    return kernel.lean(theorem)


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("factor", ["n/n", *FACTORS])
@pytest.mark.parametrize("name", ["ring with symbols", "ring turned"])
def test_lean_proves_a_ring_by_cases_on_its_count(name: str, factor: str, tmp_path: Path) -> None:
    source = _ring(name, factor)
    main = source.split("theorem main ", 1)[1]
    assert FACTORS.get(factor, "n ≠ 0") in main.split("(h_def0 : ")[1] and "\n  | zero =>" in main
    ok, output = check(source, str(tmp_path / "ring.lean"))
    assert ok and "sorry" not in output, output


RING = family.EQUATIONS["ring"][:2]


@pytest.mark.parametrize(
    ("scalar", "stated"),
    [
        ("1/sqrt(n)", "1 ≤ p_n"),
        ("1/(n-2)", "p_n"),
        ("1/(d-1)", "p_d"),
        ("1/(2^n-n-2)", "p_n : ℂ"),
        ("1/(n+d-3)", "p_d : ℂ"),
    ],
)
def test_a_general_box_states_the_condition(scalar: str, stated: str) -> None:
    left, right = (parse_dsl(f"{text}\nscalar {scalar}") for text in RING)
    proof = general_proof(left, right)
    assert proof is not None
    source = kernel.lean(proof)
    assert stated in "".join(h.text for h in held(source))
    assert unstated(source, "main", (left, right)) == ""
    assert unstated(str(source), "main", (left, right)) != ""


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("scalar", ["1/sqrt(n)", "1/(n-2)", "1/(d-1)", "1/(2^n-n-2)", "1/(n+d-3)"])
def test_lean_proves_a_general_box_with_the_condition(scalar: str, tmp_path: Path) -> None:
    left, right = (parse_dsl(f"{text}\nscalar {scalar}") for text in RING)
    proof = general_proof(left, right)
    assert proof is not None
    ok, output = check(kernel.lean(proof), str(tmp_path / "ring.lean"))
    assert ok and "sorry" not in output, output


COPIES = """dim d
count n
a = Z(1 -> 1, d) phase{1: 1/(PLACE)}
repeat j<n: a
inputs a.in0[j]
outputs a.out0[j]"""


def _copies(place: str) -> tuple[str, tuple[Diagram, Diagram]]:
    side = parse_dsl(COPIES.replace("PLACE", place))
    theorem = decide_equal(side, side).proof
    assert isinstance(theorem, kernel.Theorem)
    return kernel.lean(theorem), (side, side)


@pytest.mark.parametrize("place", ["j-1", "n-j", "j-s", "n+d-3"])
def test_a_phase_per_copy_states_the_condition_at_every_copy(place: str) -> None:
    source, pair = _copies(place)
    assert ("∀ i_j : ℕ" in source.split("theorem main ", 1)[1]) is ("j" in place)
    assert unstated(source, "main", pair) == ""
    again = {"p_n": "n", "p_d": "d", "r_s": "s"}
    read_back(source, "main", pair, again)
    with pytest.raises(ReadBackError, match="condition"):
        read_back(re.sub(r" \(h_def0 : .*\) \(σ", " (σ", source), "main", pair, again)


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("place", ["j-1", "n-j", "j-s", "n+d-3"])
def test_lean_proves_a_phase_per_copy_with_the_condition(place: str, tmp_path: Path) -> None:
    ok, output = check(_copies(place)[0], str(tmp_path / "copies.lean"))
    assert ok and "sorry" not in output, output


OTHERS = {
    "ripple increment": UNITS["ripple_increment"],
    "fca": UNITS["fca"],
    "draper": UNITS["draper"],
    "draper at d": (f"dim d{boxed.DRAPER}", f"dim d{boxed.DRAPER_SPEC}"),
    "family of shifts": shifts.EQUAL["shifts s and t"],
    "two boxes": shifts.EQUAL["inverse then qft, two boxes"],
    "legs of a spider": sizes.CASES["dim d, scalar d^(-n/2)"],
    "periodic": periodic.PERIODIC["shifts"],
    "copies regrouped": line.CASES["two copies in one"],
    "equal copies": line.CASES["one Fourier box and five"],
    "a box moved": line.CASES["a Fourier box moved through a chain"],
    "chains that meet": meeting.OTHER["two_wires"],
}
"""A pair of each other export of a family with a box."""


def _other(name: str, factor: str) -> tuple[str, tuple[Diagram, Diagram]]:
    left, right = OTHERS[name][:2]
    pair = parse_dsl(_with_factor(left, factor)), parse_dsl(right)
    theorem = decide_equal(*pair).proof
    assert isinstance(theorem, kernel.Theorem)
    return kernel.lean(theorem), pair


@pytest.mark.parametrize(
    ("factor", "stated"),
    [
        ("(t - 1)/(t - 1)", "(h_def0 : s ≠ 1)"),
        ("(u - 1)/(u - 1)", "(h_def0 : t ≠ 1)"),
        ("(r - 2)/(r - 2)", "(h_def0 : n ≠ 2)"),
    ],
)
def test_the_hypothesis_is_about_the_binder_of_the_symbol(factor: str, stated: str) -> None:
    left, right = shifts.EQUAL["shifts s and t"][:2]
    for old, new in (("t", "u"), ("s", "t"), ("n", "r")):
        left, right = (re.sub(rf"\b{old}\b", new, x) for x in (left, right))
    pair = parse_dsl(_with_factor(left, factor)), parse_dsl(right)
    source = lean_family.export_family(*pair, ("r",))
    assert source is not None and "∀ (s t n : ℕ)" in source
    [goal] = re.findall(r"^theorem main\b(.*?):=", source, re.MULTILINE | re.DOTALL)
    assert stated in goal
    assert unstated(source, "main", pair) == ""


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("factor", ["s/s", *FACTORS])
@pytest.mark.parametrize("name", OTHERS)
def test_lean_proves_the_other_families_with_the_condition(
    name: str, factor: str, tmp_path: Path
) -> None:
    source, pair = _other(name, factor)
    assert "\naxiom " not in source and unstated(source, "main", pair) == ""
    ok, output = check(source, str(tmp_path / "other.lean"))
    assert ok and "sorry" not in output, output


PAIR = _sides("ghz_log_depth", "n/n")
ODD = _sides("ghz_log_depth", "(2^n - n - 2)/(2^n - n - 2)")
"""Sides undefined at n = 0, and where ``2^n - n - 2`` is 0."""


LOW = Hypothesis("h_n", "0 < n", (Bound("n", "<", 0),))
NOT = bound("h_def0", "n", "n", "≠", 0)


def _file(goal: str, *held: Hypothesis) -> LeanText:
    return LeanText(f"theorem main {goal} := by\n  simp\n", held)


@pytest.mark.parametrize(
    ("goal", "held", "stated"),
    [
        ("(n : ℕ) (h_def0 : n ≠ 0) : P n", [NOT], True),
        ("(n : ℕ) (h_n : 0 < n) : P n", [LOW], True),
        ("(n : ℕ) (hn : 1 ≤ n) : P n", [bound("hn", "n", "n", "≤", 1)], True),
        ("(n : ℕ) (hn : 0 ≤ n) : P n", [bound("hn", "n", "n", "≤", 0)], False),
        ("(n : ℕ) (h_def0 : n ≠ 1) : P n", [bound("h_def0", "n", "n", "≠", 1)], False),
        ("(m n : ℕ) (h_def0 : m ≠ 0) : P n", [bound("h_def0", "m", "m", "≠", 0)], False),
        ("(n : ℕ) (h_def0 : n ≠ 0) : P n", [], False),
        ("(n : ℕ) : P n", [NOT], False),
        ("(n : ℕ) (h_def0 : n ≠ 1) : P n", [NOT], False),
        ("(n : ℕ) (h_def0 : n ≠ 0 → Q) : P n", [NOT], False),
        ("(m n : ℕ) (h_def0 : n ≠ 0) (h_def1 : m ≠ 0) : P n", [NOT], False),
        ("(n : ℕ) (h_def0 : n ≠ 0) : ∀ n, (h_def0 : n ≠ 0) → P n", [NOT], False),
    ],
)
def test_the_data_and_the_theorem_state_the_condition(
    goal: str, held: list[Hypothesis], stated: bool
) -> None:
    assert (unstated(_file(goal, *held), "main", PAIR) == "") is stated


@pytest.mark.parametrize(
    "goal",
    [
        "(n : ℕ) (h_def0 : n ≠ 0) : P n",
        "(m n : ℕ) : f n = if 0 < n then 1 else 2",
        "(m n : ℕ) : P (fun n => 0 < n)",
        "(m n : ℕ) : ∀ j, (∃ n, 0 < n) → P j",
        "(m n : ℕ) (h_def0 : m + n ≠ 0) : P n",
        "(m n : ℕ) (h : m - 1 ≤ n) : P n",
        "(m n : ℕ) (h : 0 < n.pred) : P n",
        "(m n : ℕ) (h : 0 < n → 3 < m) : P n",
        "(m n : ℕ) (h : n = 0 → n ≠ 0 → Q) : P n",
        "(m n : ℕ) (h : Not $ m = 0 ∧ 0 < n) : P n",
        "(m n : ℕ) (e : m = n) : ∀ (n), n ≠ 0 → P m",
        "(m n : ℕ) (e : m = n) : ∀ ⦃n : ℕ⦄, n ≠ 0 → P m",
        "(k : ℕ) (h : n ≠ 0) : P k",
        "(m n : ℕ) : Defined_n m → P n",
    ],
)
def test_a_text_without_data_states_nothing(goal: str) -> None:
    text = f"theorem main {goal} := by\n  simp\n"
    assert unstated(text, "main", PAIR) == "n != 0"
    assert unstated(_file(goal), "main", PAIR) == "n != 0"


def test_every_final_theorem_holds_the_hypotheses() -> None:
    held = "theorem main (n : ℕ) (h_def0 : n ≠ 0) : P n := by simp\n"
    bare = "theorem main (n : ℕ) : P n := by simp\n"
    more = held + "theorem main_diagrams (n : ℕ) : Q n := by simp\n"
    assert unstated(LeanText(held, [NOT]), "main", PAIR) == ""
    assert unstated(LeanText(more, [NOT]), "main", PAIR) == "n != 0"
    assert unstated(LeanText(held, [NOT]), "other", PAIR) == "n != 0"
    inner = f"namespace X.Unscaled\n{bare}end X.Unscaled\nnamespace X\n{held}end X\n"
    assert unstated(LeanText(inner, [NOT]), "main", PAIR) == ""
    outer = f"namespace X.Unscaled\n{held}end X.Unscaled\nnamespace X\n{bare}end X\n"
    assert unstated(LeanText(outer, [NOT]), "main", PAIR) == "n != 0"
    noted = f"/-\n{held}-/\nnamespace X\n{bare}end X\n"
    assert unstated(LeanText(noted, [NOT]), "main", PAIR) == "n != 0"


def test_a_text_made_from_a_file_keeps_its_data() -> None:
    source = _file("(n : ℕ) (h_def0 : n ≠ 0) : P n", NOT)
    again = carry("import X\n" + source, source)
    assert unstated(again, "main", PAIR) == "" and unstated("" + source, "main", PAIR)
    assert pickle.loads(pickle.dumps(source)).held == copy.deepcopy(source).held == (NOT,)
    assert carry("x", "y") == "x" and not isinstance(carry("x", "y"), LeanText)


def test_a_condition_that_is_no_single_count() -> None:
    [condition] = needed_conditions(*ODD)
    goal = "(n : ℕ) (h_def0 : c ≠ 0) : P n"
    assert unstated(_file(goal, Hypothesis("h_def0", "c ≠ 0", (condition,))), "main", ODD) == ""
    assert unstated(_file(goal, Hypothesis("h_def0", "c ≠ 0", ())), "main", ODD)
    assert unstated(_file("(n : ℕ) (h_n : 0 < n) : P n", LOW), "main", ODD)


def _two(factor: str) -> tuple[Diagram, Diagram]:
    text = "dim d\ncount n\na = Z(1 -> 1, d)\nscalar "
    return parse_diagram(f"{text}1/(m+n)*({factor})"), parse_diagram(f"{text}1/(m+n)")


def test_two_conditions_are_compared_and_not_counted() -> None:
    pair = _two("(2*m-3*n)/(2*m-3*n)")
    one, two = needed_conditions(*pair)
    first, second = Hypothesis("h_def0", "a ≠ 0", (one,)), Hypothesis("h_def1", "b ≠ 0", (two,))
    again = Hypothesis("h_def1", "b ≠ 0", (one,))
    goal = "(n : ℕ) (h_def0 : a ≠ 0) (h_def1 : b ≠ 0) : P n"
    assert unstated(_file(goal, first, second), "main", pair) == ""
    assert unstated(_file(goal, first, again), "main", pair) == two.text()


NATURAL = ["1/(m-n+1)", "1/(m*n-n-1)", "1/(2^n-n-2)", "1/(sqrt(d)-2)", "1/(n-m)"]


@pytest.mark.parametrize("scalar", NATURAL)
def test_a_printed_condition_is_over_the_complex_numbers(scalar: str) -> None:
    text = f"dim d\ncount n, m\na = Z(1 -> 1, d)\nscalar {scalar}"
    pair = parse_diagram(text), parse_diagram(text)
    theorem = decide_equal(*pair).proof
    assert isinstance(theorem, kernel.Theorem)
    source = kernel.lean(theorem)
    given = [h.text for h in held(source) if h.name.startswith("h_def")]
    assert given
    for shown in given:
        assert " - " not in shown and " / " not in shown and "⁻¹" not in shown
        assert re.search(r": ℂ\)|rt ", shown)


def test_a_pair_without_a_condition_needs_none() -> None:
    assert unstated("", "main", _sides("ghz_log_depth", "1")) == ""


@pytest.mark.parametrize(
    ("change", "left_out"),
    [
        (lambda t: t + "\nscalar 1/(n-4)", True),
        (lambda t: t.replace("1)", "1) phase{k: k/((n-4)*d)}", 1), True),
        (lambda t: t.replace("count n", "count n >= 5") + "\nscalar 1/(n-4)", False),
        (lambda t: t, False),
    ],
)
def test_a_text_with_links_states_the_condition(
    change: Callable[[str], str], left_out: bool
) -> None:
    pair = parse_dsl(change(family.DOUBLE_TWICE)), parse_dsl(change(DOUBLE))
    proof = general_proof(*pair)
    assert proof is not None
    source = kernel.lean(proof)
    assert unstated(source, "main", pair) == ""
    assert any(
        f.relation == "≠" for h in held(source) for f in h.facts if isinstance(f, Bound)
    ) is (left_out)


def test_a_symbolic_proof_without_the_condition_is_refused() -> None:
    source = "theorem main (n : ℕ) : P n := by simp\n"
    with pytest.raises(kernel.KernelError, match="n != 0"):
        kernel.Symbolic(*PAIR, source)
    stated = LeanText(source.replace("(n : ℕ)", "(n : ℕ) (h_def0 : n ≠ 0)"), [NOT])
    assert kernel.Symbolic(*PAIR, stated).source == stated


@pytest.mark.parametrize("d", [2, 3])
def test_a_named_dimension_with_a_value_keeps_the_condition_in_both_theorems(d: int) -> None:
    left, right = (t.replace("dim d", f"dim d = {d}") for t in idx.SIDES["ghz"][:2])
    pair = parse_dsl(_with_factor(left, "(n - 2)/(n - 2)")), parse_dsl(right)
    source = kernel.lean(kernel.from_decision(decide_equal(*pair, value_check=False), *pair))
    assert "\naxiom " not in source
    assert "theorem main (d : ℕ) (hd : 0 < d) (n : ℕ) (h_def0 : n ≠ 2) :" in source
    assert "theorem main_at (n : ℕ) (h_def0 : n ≠ 2) :" in source


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("clause", ["", " for n = 3", " for n >= 3"])
def test_lean_proves_a_pair_at_a_named_dimension_with_the_condition(
    clause: str, tmp_path: Path
) -> None:
    left, right = (t.replace("dim d", "dim d = 2") for t in idx.SIDES["ghz"][:2])
    session = Session()
    path = tmp_path / "at.lean"
    given = f"load\n{_with_factor(left, '(n - 2)/(n - 2)')}"
    for text in (f"@rhs =\n{right}", given, f"decide against @rhs{clause}"):
        assert run(session, text).ok
    assert run(session, f"certificate lean notexts {path}").ok
    source = path.read_text()
    assert "theorem main_" in source and "\naxiom " not in source
    ok, output = check(source, str(tmp_path / "again.lean"))
    assert ok and "sorry" not in output, output


@pytest.mark.slow
@needs_lean
def test_lean_reads_the_texts_of_a_pair_under_its_condition(tmp_path: Path) -> None:
    left, right = UNITS["coined_quantum_walk"]
    session, path = Session(), tmp_path / "walk.lean"
    for text in (f"@rhs =\n{right}", f"load\n{_with_factor(left, 'n/n')}", "decide against @rhs"):
        assert run(session, text).ok
    assert run(session, f"certificate lean {path}").ok
    source = path.read_text()
    [given] = re.findall(r"^theorem main_text(.*) : SameWords", source, re.MULTILINE)
    assert "1 ≤ " in given or "0 < " in given
    ok, output = check(source, str(tmp_path / "again.lean"))
    assert ok and "sorry" not in output, output


def test_a_kept_induction_is_of_the_same_cancelled_divisors() -> None:
    left, right = idx.SIDES["ghz"][:2]
    one, other = (parse_dsl(_with_factor(left, f"(n - {k})/(n - {k})")) for k in (2, 5))
    side = parse_dsl(right)
    kernel._remember_induction(None, one, side)
    assert kernel._recalled_induction(one, side) == (True, None)
    assert kernel._recalled_induction(other, side) == (False, None)
