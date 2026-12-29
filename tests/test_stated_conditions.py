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

import re
from collections.abc import Callable
from pathlib import Path

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_idx_family
from archytaszx.semantics.defined import needed_conditions, unstated
from archytaszx.semantics.family_proof import general_proof
from archytaszx.semantics.lean_net import check

from . import test_adder_boxed as boxed
from . import test_family_proof as family
from . import test_lean_family_qubit as qubit
from . import test_lean_hub as hub
from . import test_lean_idx as idx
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


PAIR = _sides("ghz_log_depth", "n/n")
ODD = _sides("ghz_log_depth", "(2^n - n - 2)/(2^n - n - 2)")
"""Sides undefined at n = 0, and where ``2^n - n - 2`` is 0."""


@pytest.mark.parametrize(
    ("goal", "stated"),
    [
        ("(n : ℕ) (h_def0 : n ≠ 0) : P n", True),
        ("(n : ℕ) (h_n : 0 < n) : P n", True),
        ("(n : ℕ) (hn : 1 ≤ n) : P n", True),
        (": ∀ (n : ℕ), 2 ≤ n → P n", True),
        ("(n : ℕ) : P n", False),
        ("(n : ℕ) (hn : 0 ≤ n) : P n", False),
        ("(n : ℕ) (h_def0 : n ≠ 1) : P n", False),
        ("(m n : ℕ) (h_def0 : m ≠ 0) : P n", False),
        ("(n : ℕ) (h : 1 ≤ n + 1) : P n", False),
        ("(n : ℕ) (h : 10 ≠ 0) : P n", False),
        ("(n m : ℕ) (h : 1 ≤ n ∨ 1 ≤ m) : P n", False),
    ],
)
def test_the_condition_is_read_from_the_theorem(goal: str, stated: bool) -> None:
    assert (unstated(f"theorem main {goal} := by\n  simp\n", "main", PAIR) == "") is stated


def test_the_condition_is_read_from_every_final_theorem() -> None:
    held = "theorem main (n : ℕ) (h_def0 : n ≠ 0) : P n := by simp\n"
    assert unstated(held + "theorem main_diagrams (n : ℕ) : Q n := by simp\n", "main", PAIR)
    assert unstated(held, "other", PAIR) and unstated("", "main", PAIR)
    assert unstated("theorem lemma0 (n : ℕ) (h : n ≠ 0) : P n := by simp\n", "main", PAIR)


def test_the_condition_is_read_from_the_outermost_namespace() -> None:
    bare = "theorem main (n : ℕ) : P n := by simp\n"
    held = "theorem main_diagrams (n : ℕ) (h_def0 : n ≠ 0) : Q n := by simp\n"
    inner = f"namespace X.Unscaled\n{bare}end X.Unscaled\nnamespace X\n{held}end X\n"
    assert unstated(inner, "main", PAIR) == ""
    outer = f"namespace X.Unscaled\n{held}end X.Unscaled\nnamespace X\n{bare}end X\n"
    assert unstated(outer, "main", PAIR) == "n != 0"
    assert unstated(outer.replace("X.Unscaled", "X"), "main", PAIR) == "n != 0"


def test_the_opaque_propositions_are_read_from_the_theorem() -> None:
    axiom = "axiom Defined_n : Nat → Prop\n"
    held = "theorem main : ∀ (n : Nat), Defined_n n → A n = B n :=\n  x\n"
    assert unstated(axiom + held, "main", PAIR) == ""
    assert unstated(axiom + held.replace("Defined_n n → ", ""), "main", PAIR) == "n != 0"
    assert unstated(held, "main", PAIR) == "n != 0"


def test_a_condition_that_is_no_single_count() -> None:
    assert len(needed_conditions(*ODD)) == 1
    held = "theorem main (n : ℕ) (h_def0 : (2 : ℂ) ^ n - (n + 2) ≠ 0) : P n := by simp\n"
    assert unstated(held, "main", ODD) == ""
    deep = held.replace("(n + 2)", "((n + (2 : ℂ)) * (1))")
    assert unstated(deep, "main", ODD) == ""
    assert unstated("theorem main (n : ℕ) (h_def0 : n ≠ 0) : P n := by simp\n", "main", ODD)


def test_a_pair_without_a_condition_needs_none() -> None:
    assert unstated("", "main", _sides("ghz_log_depth", "1")) == ""


@pytest.mark.parametrize(
    ("change", "text"),
    [
        (lambda t: t + "\nscalar 1/(n-4)", "n != 4"),
        (lambda t: t.replace("1)", "1) phase{k: k/((n-4)*d)}", 1), "n != 4"),
        (lambda t: t.replace("count n", "count n >= 5") + "\nscalar 1/(n-4)", ""),
        (lambda t: t, ""),
    ],
)
def test_a_text_with_links_needs_the_condition(change: Callable[[str], str], text: str) -> None:
    left = parse_dsl(change(family.DOUBLE_TWICE))
    proof = general_proof(left, parse_dsl(change(DOUBLE)))
    assert proof is not None
    if text:
        with pytest.raises(kernel.KernelError, match=text):
            kernel.lean(proof)
    else:
        assert "theorem main" in kernel.lean(proof)


def test_a_symbolic_proof_without_the_condition_is_refused() -> None:
    source = "theorem main (n : ℕ) : P n := by simp\n"
    with pytest.raises(kernel.KernelError, match="n != 0"):
        kernel.Symbolic(*PAIR, source)
    held = source.replace("(n : ℕ)", "(n : ℕ) (h_def0 : n ≠ 0)")
    assert kernel.Symbolic(*PAIR, held).source == held
