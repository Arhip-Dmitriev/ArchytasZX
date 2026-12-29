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

"""Fusion of two spiders of one colour or two W nodes of general boxes, copy by copy."""

from __future__ import annotations

import pytest

from archytaszx.diagram.family_fuse import fuse
from archytaszx.diagram.family_moves import MoveError
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_range_steps import export_general

LEGS = """count n
h = Z(1 -> 1) phase{k: a*k/d}; v = Z(1 -> 1)
repeat i<n as V: v
repeat i<n: h.out0
link h.out0[i] -> v.in0[i]
inputs h.in0
outputs v.out0[i]"""
ONE_LEG = """count n >= 1
h = Z(1 -> 1) phase{k: a*k/d}; v = Z(1 -> 2) phase{k: (n+1)*k/d}
repeat i<n: h.out0
link h.out0[n//2] -> v.in0
inputs h.in0
outputs h.out0[i] when i<n//2 or i>n//2
outputs v.out0, v.out1"""
IN_A_BOX = """count n
v = Z(1 -> 1) phase{k: a*k/d}; w = Z(1 -> 2)
repeat j<n as V: v
repeat i<3 in V: v.out0
repeat j<n, i<3 as W: w
link v.out0[j,i] -> w.in0[j,2-i]
inputs v.in0[j]
outputs w.out0[j,i]
outputs w.out1[j,i]"""
SOME = """count n
v = Z(1 -> 1) phase{k: a*k/d}; w = Z(1 -> 1)
repeat j<n as V: v
repeat j<n when j%2=0 as W: w
link v.out0[j] -> w.in0[j] when j%2=0
inputs v.in0[j]
outputs v.out0[j] when j%2=1
outputs w.out0[j]"""
TWICE = """count n
v = Z(1 -> 2) phase{k: a*k/d}; w = Z(2 -> 1) phase{k: j*k/d}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
link v.out1[j] -> w.in1[j]
inputs v.in0[j]
outputs w.out0[j]"""


W_LEGS = """count n
h = W(1 -> 1); v = W(1 -> 2)
repeat i<n as V: v
repeat i<n: h.out0
link h.out0[i] -> v.in0[i]
inputs h.in0
outputs v.out0[i]
outputs v.out1[i]"""
X_LEGS = LEGS.replace("Z(", "X(")
X_IN_A_BOX = IN_A_BOX.replace("Z(", "X(")
X_SOME = SOME.replace("Z(", "X(")
X_TWICE = TWICE.replace("Z(", "X(").replace(" phase{k: j*k/d}", "")
X_INTO = """count n
h = X(1 -> 1) phase{k: a*k/d}; v = X(2 -> 1)
repeat i<n as V: v
repeat i<n: h.in0
link v.out0[i] -> h.in0[i]
inputs v.in0[i]
inputs v.in1[i]
outputs h.out0"""
W_IN_A_BOX = IN_A_BOX.replace("Z(", "W(").replace(" phase{k: a*k/d}", "")


def _same_at(a: Diagram, b: Diagram, *counts: int) -> bool:
    pairs = ([d.substitute({"n": n}) for d in (a, b)] for n in counts)
    return all(decide_equal(x, y).verdict is EqualityVerdict.EQUAL for x, y in pairs)


@pytest.mark.parametrize(
    "text",
    [
        *(LEGS, ONE_LEG, IN_A_BOX, SOME, TWICE, W_LEGS, W_IN_A_BOX),
        *(X_LEGS, X_IN_A_BOX, X_SOME, X_TWICE, X_INTO),
    ],
)
def test_a_fused_diagram_is_the_same(text: str) -> None:
    a = parse_dsl(text)
    assert a.family is not None
    joint = [(0, 0 if text == X_INTO else 1)]
    b = fuse(a, joint)
    assert b.family is not None
    assert len(b.family.nodes) == 1
    counts = (0, 1) if text == W_IN_A_BOX else (1, 2, 3)
    assert _same_at(a, b, *counts)
    proof = kernel.fused(kernel.refl(b), a, b, [joint], [])
    assert proof.lhs is a
    exported = export_general(proof)
    assert "GFam.Merge" in exported
    assert ("GFam.Halves.ofX" in exported) == (
        text in (X_LEGS, X_IN_A_BOX, X_SOME, X_TWICE, X_INTO)
    )
    guest = a.family.nodes[1][1].phase
    assert ("GFam.Slide" in exported) == (guest is not None)


@pytest.mark.parametrize(
    ("text", "far"),
    [
        (LEGS, 0),
        (W_LEGS, 0),
        (W_LEGS.replace("v = W(1 -> 2)", "v = Z(1 -> 2)"), 1),
        (W_LEGS.replace("h = W(1 -> 1)", "h = Z(1 -> 1)"), 1),
        (SOME.replace("Z(", "W(").replace(" phase{k: a*k/d}", ""), 0),
        (LEGS.replace("v = Z(1 -> 1)", "v = X(1 -> 1)"), 1),
        (LEGS.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: k/d}"), 1),
        (SOME, 0),
        (SOME.replace("w = Z(1 -> 1)", "w = Z(1 -> 1) phase{k: k/d}"), 1),
        (X_LEGS, 0),
        (X_LEGS.replace("v = X(1 -> 1)", "v = X(1 -> 1) phase{k: k/d}"), 1),
        (X_LEGS.replace("v = X(1 -> 1)", "v = Z(1 -> 1)"), 1),
        (X_LEGS.replace("-> v.in0", "-> v.out0").replace("outputs v.out0", "inputs v.in0"), 1),
        (X_INTO.replace("link v.out0", "link v.in1").replace("inputs v.in1", "outputs v.out0"), 0),
    ],
)
def test_no_fusion(text: str, far: int) -> None:
    with pytest.raises(MoveError):
        fuse(parse_dsl(text), [(0, far)])


def test_no_fusion_into_a_spider_without_legs() -> None:
    pair = parse_dsl(
        "count n; h = Z(0 -> 1); t = Z(1 -> 0); repeat j<n as V: h,t; link h.out0[j] -> t.in0[j]"
    )
    with pytest.raises(MoveError, match="without legs"):
        fuse(pair, [(0, 1)])


@pytest.mark.parametrize("text", [LEGS, X_LEGS])
def test_a_fusion_keeps_the_scalar(text: str) -> None:
    a = parse_dsl(text)
    b = fuse(a, [(0, 1)])
    other = parse_dsl(text + "\nscalar 2")
    with pytest.raises(kernel.KernelError):
        kernel.fused(kernel.refl(b), other, b, [[(0, 1)]], [])
    with pytest.raises(kernel.KernelError):
        kernel.fused(kernel.refl(b), a, fuse(other, [(0, 1)]), [[(0, 1)]], [])


def test_the_kernel_makes_the_fused_sides_itself() -> None:
    a, wrong = parse_dsl(ONE_LEG), parse_dsl(ONE_LEG.replace("(n+1)", "n"))
    b = fuse(wrong, [(0, 1)])
    with pytest.raises(kernel.KernelError):
        kernel.fused(kernel.refl(b), a, b, [[(0, 1)]], [])
    altered: list[list[list[tuple[int, int]]]] = [
        [[(0, 0)]],
        [[(1, 1)]],
        [[(0, 2)]],
        [[(9, 1)]],
        [[(0, 1), (0, 1)]],
        [[]],
    ]
    for joints in altered:
        with pytest.raises(kernel.KernelError):
            kernel.fused(kernel.refl(b), wrong, b, joints, [])
