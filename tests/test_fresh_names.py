"""A fresh name of a clause or an induction is none of a box index: no index reads it."""

from __future__ import annotations

import pytest

from archytaszx.diagram.bangbox import Mult, existing_names, index_symbols, indices_off
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.columns import _fresh as column_name
from archytaszx.semantics.induction import _fresh_step_symbol, rename_multiplicity
from archytaszx.semantics.prove import InductionSide, _step_symbol, offset_symbol
from archytaszx.semantics.restrict import AFFINE, MULTIPLICITY, Clause, apply_clause
from archytaszx.semantics.valuecount import _fresh as count_name

_ONE = """count n
a = Z(1 -> 1, literal {dim}) phase{{1: {turns}}}
repeat n as V index {name}: a
inputs a.in0
outputs a.out0
"""
_TWO = """count n
count k
a = Z(1 -> 1, literal {dim}) phase{{1: {turns}}}
b = Z(1 -> 1, literal 3)
repeat n as V index {name}: a
repeat k as W: b
inputs a.in0, b.in0
outputs a.out0, b.out0
"""
_PAIR = """count n
count k
v = Z(1 -> 2, literal {dim})
p = Zp(2 -> 0, literal {dim}) phase{{x, y: x*y*{turns}}}
b = Z(1 -> 1, literal 3)
repeat n as V index u: v
pairs P of V index {name}: p
left P: v.out0
right P: v.out1
wire v.out0 -- p.in0, v.out1 -- p.in1
repeat k as W: b
inputs v.in0, b.in0
outputs b.out0
"""


_NESTED = """count n
count k
a = Z(1 -> 1, literal {dim}) phase{{1: {turns}}}
b = Z(1 -> 1, literal 3)
c = Z(1 -> 1, literal 3)
repeat n as V index {name}: a, b
repeat {name} as W index i in V: a
repeat k as X: c
inputs a.in0, b.in0, c.in0
outputs a.out0, b.out0, c.out0
"""


def _answers(left: str, right: str, clause: str, *commands: str) -> list[str]:
    session = Session()
    session.names["l"], session.names["r"] = parse_dsl(left), parse_dsl(right)
    run(session, "load @l")
    out = []
    for command in commands:
        blocks = run(session, f"{command} against @r {clause}").blocks
        out.append(" ".join(b.text for b in blocks if isinstance(b, Text)))
    return out


_FALSE = [
    (_ONE, "{0}/(n+5)", "{0}/(2*{0}+5)", "for n = 2*{1}"),
    (_ONE, "{0}/(n+5)", "{0}/(3*{0}+5)", "for n = 3*{1}"),
    (_ONE, "{0}/(n+5)", "{0}/({0}+7)", "for n >= 2"),
    (_TWO, "{0}/(k+5)", "{0}/({0}+7)", "for k >= 2"),
    (_TWO, "{0}/(k+5)", "{0}/({0}+6)", "for k >= 1"),
    (_TWO, "{0}/(k+5)", "{0}/(2*{0}+5)", "for k = 2*{1}"),
    (_NESTED, "{0}/(k+5)", "{0}/({0}+7)", "for k >= 2"),
    (_NESTED, "{0}/(k+5)", "{0}/(2*{0}+5)", "for k = 2*{1}"),
    (_PAIR, "{0}/(k+5)", "{0}/({0}+7)", "for k >= 2"),
    (_PAIR, "{0}/(k+5)", "{0}/(2*{0}+5)", "for k = 2*{1}"),
]


@pytest.mark.parametrize("dim", ["3", "2^{0}*2"])
@pytest.mark.parametrize("name", ["m", "s"])
@pytest.mark.parametrize(("text", "one", "two", "clause"), _FALSE)
def test_a_clause_symbol_is_no_box_index(
    text: str, one: str, two: str, clause: str, name: str, dim: str
) -> None:
    if text is _PAIR and dim != "3":
        return
    left = text.format(dim=dim.format(name), name=name, turns=one.format(name))
    right = text.format(dim=dim.format("w"), name="w", turns=two.format("w"))
    for answer in _answers(left, right, clause.format("", name), "decide", "prove", "induct"):
        assert not any(x in answer for x in (": equal", ": proved")), answer


@pytest.mark.parametrize("dim", ["3", "2^{0}*2"])
@pytest.mark.parametrize("name", ["m", "v"])
@pytest.mark.parametrize(
    ("text", "clause"), [(_ONE, "for n >= 2"), (_ONE, "for n >= 1"), (_TWO, "for k >= 2")]
)
def test_a_true_pair_stays_equal(text: str, clause: str, name: str, dim: str) -> None:
    turns = "{0}/(n+5)" if text is _ONE else "{0}/(k+5)"
    same = text.format(dim=dim.format(name), name=name, turns=turns.format(name))
    (answer,) = _answers(same, same, clause, "decide")
    assert "decide: equal" in answer


@pytest.mark.parametrize("name", ["m", "k", "s", "N", "a"])
def test_fresh_names_avoid_every_name(name: str) -> None:
    diagram = parse_dsl(_ONE.format(dim="3", name=name, turns=f"{name}/7"))
    picked = {
        _fresh_step_symbol(diagram, diagram, "n", name),
        _step_symbol(diagram, diagram, "n"),
        offset_symbol(diagram).name,
        column_name(diagram, diagram, name),
        count_name(diagram, diagram),
    }
    assert not picked & existing_names(diagram)


def test_the_induction_step_symbol_is_no_phase_symbol() -> None:
    diagram = parse_dsl(_ONE.format(dim="3", name="j", turns="k*j/7"))
    assert _step_symbol(diagram, diagram, "n") != "k"


def _phases(diagram: Diagram) -> set[str]:
    return {s for x in diagram.nodes.values() if x.phase for s in x.phase.free_symbols}


def test_a_replacement_moves_the_index_of_its_name() -> None:
    diagram = parse_dsl(_ONE.format(dim="2^m*2", name="m", turns="m/(n+5)"))
    out = rename_multiplicity(diagram, "n", Mult("m") + 2)
    assert index_symbols(out) == {"m1"} and _phases(out) == {"m", "m1"}
    assert indices_off(diagram, {"q"}) is diagram


def test_two_clauses_of_a_lift_have_two_fresh_symbols() -> None:
    diagram = parse_dsl(_TWO.format(dim="3", name="j", turns="j/7"))
    same = [Clause(s, MULTIPLICITY, AFFINE, 1, 2, "m") for s in ("n", "k")]
    sides = apply_clause(apply_clause(diagram, same[0]), same[1])
    with pytest.raises(kernel.KernelError, match="no fresh symbol"):
        kernel.lift(kernel.refl(sides), diagram, diagram, same)


def test_the_kernel_refuses_a_step_symbol_that_a_side_reads() -> None:
    diagram = parse_dsl(_ONE.format(dim="3", name="j", turns="k*j/7"))
    same = kernel.refl(diagram)
    side = InductionSide.START
    with pytest.raises(kernel.KernelError, match="not fresh"):
        kernel.induction(diagram, diagram, "n", "k", same, side, same, frozenset(), same)
