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

from collections.abc import Mapping, Sequence
from dataclasses import replace
from typing import Any

import pytest

from archytaszx.diagram.family_glue import Branch, Context, at_terms, glue
from archytaszx.diagram.family_moves import MoveError
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.ranges import TRUE, Lin, RangeError, at_most, num, var
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.family_proof import general_proof

WAYS = ("match", "recursion")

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

EQUATIONS = {
    "a tree of spiders": (TREE, SPIDER, "(n-1)", "n"),
    "a tree over words": (LEVELS, LEAVES, "v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: k/d}"),
    "gates and their inverses": (UNDONE, WIRE, "-a*k", "-2*a*k"),
}


@pytest.mark.parametrize("name", EQUATIONS)
def test_proved_by_recursion_and_not_when_altered(name: str) -> None:
    left, right, old, new = EQUATIONS[name]
    a, b = parse_dsl(left), parse_dsl(right)
    assert general_proof(a, b, WAYS) is not None
    assert general_proof(b, a, WAYS) is not None
    a, b = (parse_dsl(t.replace(old, new)) for t in (left, right))
    assert general_proof(a, b, WAYS) is None


def _step() -> tuple[Diagram, Diagram, dict[str, Any]]:
    """The recursion that proves the tree, and the parts of its proof."""
    a, b = parse_dsl(TREE), parse_dsl(SPIDER)
    proof = general_proof(a, b, WAYS)
    while proof is not None and proof.inference.kind != "recursion":
        (proof,) = proof.inference.premises
    assert proof is not None
    data, premises = proof.inference.data, proof.inference.premises
    assert data is not None
    branches: Any = data["branches"]
    (branch,) = branches
    parts: dict[str, Any] = {
        "measure": data["measure"],
        "bases": [({"n": 2}, premises[0])],
        "branches": [(branch, premises[1], premises[2])],
    }
    kernel.recursion(proof.lhs, proof.rhs, **parts)
    return proof.lhs, proof.rhs, parts


def test_the_kernel_refuses_an_altered_recursion() -> None:
    a, b, parts = _step()
    ((_, base),) = parts["bases"]
    ((branch, first, second),) = parts["branches"]
    assert isinstance(branch, Branch)
    n = var("n")

    def refused(match: str, a: Diagram = a, b: Diagram = b, **new: object) -> None:
        with pytest.raises(kernel.KernelError, match=match):
            kernel.recursion(a, b, **{**parts, **new})

    def changed(**new: object) -> Sequence[object]:
        return [(replace(branch, **new), first, second)]  # type: ignore[arg-type]

    refused("no base", bases=[])
    refused("no base", bases=[({"n": 3}, base)])
    refused("another equation", bases=[({"n": 3}, base), ({"n": 2}, base)])
    refused("no base", branches=changed(put={"n": n * 2}))
    refused("no base", branches=changed(when=at_most(num(3), n)))
    refused("get smaller", branches=changed(points=({"n": n + 1},)))
    refused("get smaller", measure=num(1))
    refused("negative", measure=n * -1)
    refused("outside", branches=changed(points=({"n": num(0)},)))
    refused("outside", branches=changed(when=TRUE))
    refused("", branches=changed(points=({"n": num(2)},)))
    refused("not a", branches=changed(put={"n": num(3)}))
    refused("other diagrams", branches=[(branch, second, first)])
    refused("other diagrams", branches=[(branch, first, first)])
    wrong = parse_dsl(SPIDER.replace("(n-1)", "(2*n-3)"))
    refused("other diagrams", b=wrong)
    context = branch.context
    for inner in (context.inner[1:], (*context.inner[1:], context.inner[0]), context.inner * 2):
        refused("", branches=changed(context=Context(context.around, inner)))


def test_every_slot_is_joined_once_inside_its_item() -> None:
    a, _, parts = _step()
    ((branch, first, _),) = parts["branches"]
    context: Context = branch.context
    small = at_terms(a, {}, first.lhs.family.stated)
    glue(context, [small])
    slot = context.inner[-1]
    for new in (
        replace(slot, part=1),
        replace(slot, item=0),
        replace(slot, item=9),
        replace(slot, terms=tuple(t + 1 for t in slot.terms if isinstance(t, Lin))),
        replace(slot, terms=(var("z"),)),
    ):
        with pytest.raises((MoveError, RangeError)):
            glue(Context(context.around, (*context.inner[:-1], new)), [small])


def test_a_premise_put_into_a_context() -> None:
    a, b, parts = _step()
    ((branch, first, _),) = parts["branches"]
    context: Context = branch.context
    stated = first.lhs.family.stated
    small, other = (at_terms(d, {}, stated) for d in (a, b))
    same = kernel.refl(small)
    whole = glue(context, [small])
    assert kernel.within(same, context, whole, whole).lhs is whole
    with pytest.raises(kernel.KernelError):
        kernel.within(same, context, whole, glue(context, [other]))
    values: Mapping[str, Lin] = {"d": num(2)}
    with pytest.raises(MoveError):
        at_terms(a, values, stated)
