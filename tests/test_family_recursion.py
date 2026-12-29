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

"""Equations of general boxes from smaller values of their counts, put into a context."""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import replace
from typing import Any

import pytest

from archytaszx.diagram.family_fuse import one_spider
from archytaszx.diagram.family_glue import Context, at_terms, glue
from archytaszx.diagram.family_moves import MoveError
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.ranges import Lin, num, var
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.family_proof import general_proof
from archytaszx.semantics.lean_range_steps import export_general

WAYS = ("match", "recursion")
ALL = ("match", "copies", "induction", "recursion")

TREE = """count n >= 2
v = Z(1 -> 2) phase{k: k/d}
repeat 1<=j<n as V: v
link v.out0[j] -> v.in0[2*j] when 2*j<n
link v.out1[j] -> v.in0[2*j+1] when 2*j+1<n
inputs v.in0[1]
outputs v.out0[j] when 2*j>=n
outputs v.out1[j] when 2*j+1>=n"""
SPIDER = """count n >= 2
h = Z(1 -> 2) phase{k: (n-1)*k/d}
repeat 1<=j<n when 2*j>=n: h.out0
repeat 1<=j<n when 2*j+1>=n: h.out1
inputs h.in0
outputs h.out0[j]
outputs h.out1[j]"""
LEVELS = """count n >= 1, b >= 1
v = Z(1 -> 1)
repeat l<n, w in b^l as V: v
repeat x<b in V: v.out0
link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n
inputs v.in0[l,w] when l=0
outputs v.out0[l,w,x] when l+1=n"""
LEAVES = """count n >= 1, b >= 1
h = Z(1 -> 1)
repeat l<n, w in b^l when l=0: h.in0
repeat l<n, w in b^l, x<b when l+1=n: h.out0
inputs h.in0[l,w] when l=0
outputs h.out0[l,w,x] when l+1=n"""
UNDONE = """count n
s = Z(1 -> 1); t = Z(1 -> 1); q = Z(1 -> 1)
v = Z(1 -> 1) phase{k: a*k/d}; w = X(1 -> 1) phase{k: b*k/d}
x = X(1 -> 1) phase{k: -b*k/d}; y = Z(1 -> 1) phase{k: -a*k/d}
repeat j<n as V: v,w
repeat j<n as W: x,y
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<n
link x.out0[j] -> y.in0[j]
link y.out0[j] -> x.in0[j+1] when j+1<n
link s.out0 -> v.in0[0] when n>=1
link w.out0[n-1] -> q.in0 when n>=1
link s.out0 -> q.in0 when n=0
link q.out0 -> x.in0[0] when n>=1
link y.out0[n-1] -> t.in0 when n>=1
link q.out0 -> t.in0 when n=0
inputs s.in0
outputs t.out0"""
WIRE = "s = Z(1 -> 1)\ninputs s.in0\noutputs s.out0"

MORE = UNDONE.replace("count n", "count m, n >= m", 1).replace("repeat j<n as W", "repeat j<m as W")
MORE = MORE.replace("-> x.in0[j+1] when j+1<n", "-> x.in0[j+1] when j+1<m")
MORE = MORE.replace("q.out0 -> x.in0[0] when n>=1", "q.out0 -> x.in0[0] when m>=1")
MORE = MORE.replace("y.out0[n-1] -> t.in0 when n>=1", "y.out0[m-1] -> t.in0 when m>=1")
MORE = MORE.replace("q.out0 -> t.in0 when n=0", "q.out0 -> t.in0 when m=0")
LESS = """count m, n >= m
s = Z(1 -> 1); t = Z(1 -> 1)
v = Z(1 -> 1) phase{k: a*k/d}; w = X(1 -> 1) phase{k: b*k/d}
repeat j<n-m as V: v,w
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<n-m
link s.out0 -> v.in0[0] when n-m>=1
link w.out0[n-m-1] -> t.in0 when n-m>=1
link s.out0 -> t.in0 when n-m=0
inputs s.in0
outputs t.out0"""

DOUBLED = """count n
a = Z(1 -> 1); z = Z(1 -> 2); x = Z(1 -> 1); t = Z(1 -> 1)
repeat l<n, w in 2^l as V: z, x
repeat u in 2^n as T: t
repeat r<1 as R: a
link z.out1[l,w] -> x.in0[l,w]
link a.out0[0] -> z.in0[0,""] when n>=1
link z.out0[l,w] -> z.in0[l+1, w++0] when l+1<n
link x.out0[l,w] -> z.in0[l+1, w++1] when l+1<n
link z.out0[l,w] -> t.in0[w++0] when l+1=n
link x.out0[l,w] -> t.in0[w++1] when l+1=n
link a.out0[0] -> t.in0[""] when n=0
outputs t.out0[u]
inputs a.in0[r]"""
ONE = """count n
s = Z(1 -> 1); t = Z(1 -> 1)
repeat r<1 as S: s
repeat u in 2^n in S: s.out0
repeat u in 2^n as T: t
link s.out0[0,u] -> t.in0[u]
outputs t.out0[u]
inputs s.in0[r]"""
STEP = """count n
s = Z(1 -> 1); v = Z(1 -> 2); t = Z(1 -> 1)
repeat w in 2^n as V: v
repeat r<1 as S: s
repeat w in 2^n in S: s.out0
repeat u in 2^(n+1) as T: t
link s.out0[0,w] -> v.in0[w]
link v.out0[w] -> t.in0[w++0]
link v.out1[w] -> t.in0[w++1]
inputs s.in0[r]
outputs t.out0[u]"""
STEPPED = """count n
s = Z(1 -> 1); t = Z(1 -> 1)
repeat r<1 as S: s
repeat u in 2^(n+1) in S: s.out0
repeat u in 2^(n+1) as T: t
link s.out0[0,u] -> t.in0[u]
inputs s.in0[r]
outputs t.out0[u]"""


def _with_w(text: str) -> str:
    """``text`` with W nodes in place of the spiders ``a``, ``s``, ``v`` and ``z``."""
    return re.sub(r"\b([asvz]) = Z", r"\1 = W", text)


def _with_x(text: str) -> str:
    """``text`` with X spiders in place of Z spiders."""
    return text.replace("= Z(", "= X(")


FRONT = DOUBLED.replace("w++0", "0++w").replace("w++1", "1++w")

EQUATIONS = {
    "a tree of spiders": (TREE, SPIDER, "(n-1)", "n"),
    "a tree over words": (LEVELS, LEAVES, "v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: k/d}"),
    "gates and their inverses": (UNDONE, WIRE, "-a*k", "-2*a*k"),
    "fewer gates": (MORE, LESS, "-a*k", "-2*a*k"),
    "a tree of doublings": (DOUBLED, ONE, "x = Z(1 -> 1)", "x = Z(1 -> 1) phase{k: k/d}"),
    "a tree of doublings with W": (
        _with_w(DOUBLED),
        _with_w(ONE),
        "x = Z(1 -> 1)",
        "x = Z(1 -> 1) phase{k: k/d}",
    ),
    "a tree of doublings with X": (
        _with_x(DOUBLED),
        _with_x(ONE),
        "x = X(1 -> 1)",
        "x = X(1 -> 1) phase{k: k/d}",
    ),
    "the new digit in front": (FRONT, ONE, "x = Z(1 -> 1)", "x = Z(1 -> 1) phase{k: k/d}"),
}


@pytest.mark.parametrize("name", EQUATIONS)
def test_proved_by_recursion_and_not_when_altered(name: str) -> None:
    left, right, old, new = EQUATIONS[name]
    ways = ALL if "W(" in left or "X(1 -> 2)" in left else WAYS
    a, b = parse_dsl(left), parse_dsl(right)
    proof = general_proof(a, b, ways)
    assert proof is not None
    assert general_proof(b, a, ways) is not None
    text = export_general(proof)
    assert "using Nat.strong_induction_on" in text
    assert ("side has no general boxes" in text) == (right == WIRE)
    a, b = (parse_dsl(t.replace(old, new)) for t in (left, right))
    assert general_proof(a, b, ways) is None


def test_two_trees_by_the_spider_that_both_are() -> None:
    a, b = parse_dsl(FRONT), parse_dsl(DOUBLED)
    found = decide_equal(a, b)
    assert found.verdict is EqualityVerdict.EQUAL
    assert isinstance(found.proof, kernel.Theorem)
    assert found.proof.inference.kind == "trans"
    export_general(found.proof)
    other = parse_dsl(FRONT.replace("x = Z(1 -> 1)", "x = Z(1 -> 1) phase{k: k/d}"))
    assert decide_equal(other, b).verdict is EqualityVerdict.UNEQUAL
    assert one_spider(other) is None


def test_no_spider_of_two_colours() -> None:
    assert one_spider(parse_dsl(DOUBLED.replace("x = Z", "x = X"))) is None


@pytest.mark.parametrize("given", [str, _with_w, _with_x])
def test_a_spider_with_twice_the_legs(given: Callable[[str], str]) -> None:
    text, b = given(STEP), parse_dsl(given(STEPPED))
    proof = general_proof(parse_dsl(text), b, ALL)
    assert proof is not None
    export_general(proof)
    t, other = ("t = X", "t = Z") if given is _with_x else ("t = Z", "t = X")
    phased = text.replace(f"{t}(1 -> 1)", f"{t}(1 -> 1) phase{{k: k/d}}")
    assert general_proof(parse_dsl(phased), b, ALL) is None
    assert general_proof(parse_dsl(text.replace(t, other)), b, ALL) is not None


def test_a_spider_of_z_with_legs_of_w() -> None:
    for left, right in ((STEP.replace("v = Z", "v = W"), STEPPED), (STEP, _with_w(STEPPED))):
        assert general_proof(parse_dsl(left), parse_dsl(right), ALL) is None


def _step() -> tuple[Diagram, Diagram, dict[str, Any]]:
    """The recursion that proves the tree, and the parts of its proof."""
    a, b = parse_dsl(TREE), parse_dsl(SPIDER)
    proof = general_proof(a, b, WAYS)
    while proof is not None and proof.inference.kind != "recursion":
        (proof,) = proof.inference.premises
    assert proof is not None
    data, premises = proof.inference.data, proof.inference.premises
    assert data is not None
    parts: dict[str, Any] = {
        "steps": data["steps"],
        "context": data["context"],
        "bases": [({"n": 2}, premises[0])],
        "first": premises[1],
        "second": premises[2],
    }
    kernel.recursion(proof.lhs, proof.rhs, **parts)
    return proof.lhs, proof.rhs, parts


def test_the_kernel_refuses_an_altered_recursion() -> None:
    a, b, parts = _step()
    ((_, base),) = parts["bases"]
    context: Context = parts["context"]

    def refused(match: str, a: Diagram = a, b: Diagram = b, **new: object) -> None:
        with pytest.raises(kernel.KernelError, match=match):
            kernel.recursion(a, b, **{**parts, **new})

    refused("no base", bases=[])
    refused("another equation", bases=[({"n": 3}, base)])
    refused("another equation", bases=[({"n": 3}, base), ({"n": 2}, base)])
    refused("no count", bases=[({"d": 2}, base)])
    refused("no base", steps={"n": 2})
    for steps in ({}, {"n": 0}, {"n": -1}, {"d": 1}, {"n": 1, "m": 1}):
        refused("steps above 0", steps=steps)
    refused("other diagrams", first=parts["second"], second=parts["first"])
    refused("other diagrams", second=parts["first"])
    refused("other diagrams", b=parse_dsl(SPIDER.replace("(n-1)", "(n-1)*(n-1)")))
    for inner in (context.inner[1:], (*context.inner[1:], context.inner[0]), context.inner * 2):
        refused("", context=Context(context.around, inner))


def test_every_slot_is_joined_once_inside_its_item() -> None:
    a, _, parts = _step()
    context: Context = parts["context"]
    small = at_terms(a, {}, parts["first"].lhs.family.stated)
    glue(context, small)
    slot = context.inner[-1]
    for new in (
        replace(slot, item=0),
        replace(slot, item=9),
        replace(slot, terms=tuple(t + 1 for t in slot.terms if isinstance(t, Lin))),
        replace(slot, terms=(var("z"),)),
        replace(slot, terms=()),
    ):
        with pytest.raises(MoveError):
            glue(Context(context.around, (*context.inner[:-1], new)), small)


def test_a_premise_put_into_a_context() -> None:
    a, b, parts = _step()
    context: Context = parts["context"]
    stated = parts["first"].lhs.family.stated
    small, other = (at_terms(d, {}, stated) for d in (a, b))
    whole = glue(context, small)
    assert kernel.within(kernel.refl(small), context, whole, whole).lhs is whole
    with pytest.raises(kernel.KernelError):
        kernel.within(kernel.refl(small), context, whole, glue(context, other))
    values: Mapping[str, Lin] = {"d": num(2)}
    with pytest.raises(MoveError):
        at_terms(a, values, stated)


ROWS = """count n, m
h = Z(1 -> 1); t = Z(1 -> 1); v = Z(1 -> 2); e = Z(1 -> 0); g = Z(1 -> 1)
repeat r<n as R: v, e
repeat c<m as C in R: g
link h.out0 -> v.in0[0] when n>=1
link v.out0[r] -> v.in0[r+1] when r+1<n
link v.out1[r] -> g.in0[r,0] when m>=1
link g.out0[r,c] -> g.in0[r,c+1] when c+1<m
link g.out0[r,m-1] -> e.in0[r] when m>=1
link v.out1[r] -> e.in0[r] when m=0
link v.out0[n-1] -> t.in0 when n>=1
link h.out0 -> t.in0 when n=0
inputs h.in0
outputs t.out0"""


def test_boxes_in_boxes_are_decided_without_an_error() -> None:
    rows, wire = parse_dsl(ROWS), parse_dsl(WIRE)
    flat = parse_dsl(ROWS.replace("repeat c<m as C in R", "repeat r<n, c<m as C"))
    wrong = parse_dsl(ROWS.replace("g = Z(1 -> 1)", "g = Z(1 -> 1) phase{k: a*k/d}"))
    assert decide_equal(rows, wire).verdict is not EqualityVerdict.UNEQUAL
    assert decide_equal(rows, flat).verdict is EqualityVerdict.EQUAL
    assert decide_equal(wrong, wire).verdict is EqualityVerdict.UNEQUAL


def test_a_base_case_with_a_spider_without_legs_is_no_error() -> None:
    a, b = (parse_dsl(t.replace("n >= 1, b >= 1", "n, b")) for t in (LEVELS, LEAVES))
    assert decide_equal(a, b).verdict is not EqualityVerdict.EQUAL
