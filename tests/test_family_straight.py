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

"""X spiders of one input and one output written as Z spiders in general boxes."""

from __future__ import annotations

from dataclasses import replace

import pytest

from archytaszx.diagram.family_moves import MoveError, _draft
from archytaszx.diagram.family_parts import straightened
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_range_steps import export_general

WIRES = """count n
h = Z(1 -> 1) phase{k: a*k/d}; x = X(1 -> 1)
repeat j<n as V: h,x
link h.out0[j] -> x.in0[j]
inputs h.in0[j]
outputs x.out0[j]"""


def _wire(text: str) -> Diagram:
    return parse_dsl(f"count n; x = {text}")


ONE = "X(1 -> 1); repeat j<n as V: x; inputs x.in0[j]; outputs x.out0[j]"


def test_a_wire_is_the_same_spider() -> None:
    a, b = parse_dsl(WIRES), parse_dsl(WIRES.replace("x = X", "x = Z"))
    made = straightened(a, [1])
    kernel.relabel(made, b)
    for n in (0, 1, 2):
        at = {"n": n}
        assert decide_equal(a.substitute(at), b.substitute(at)).verdict is EqualityVerdict.EQUAL
    proof = kernel.straight(kernel.refl(made), a, made, [1], [])
    assert proof.lhs is a
    text = export_general(proof)
    assert "GFam.Straight" in text and "GFam.ev_straight" in text
    export_general(kernel.straight(kernel.refl(made), made, a, [], [1]))


@pytest.mark.parametrize(
    "text",
    [
        ONE.replace("(1 -> 1)", "(1 -> 1) phase{k: k/d}"),
        "X(2 -> 0); repeat j<n as V: x; inputs x.in0[j]; inputs x.in1[j]",
        "X(0 -> 2); repeat j<n as V: x; outputs x.out0[j]; outputs x.out1[j]",
        "X(2 -> 1); repeat j<n as V: x; inputs x.in0[j]; inputs x.in1[j]; outputs x.out0[j]",
        "X(1 -> 2); repeat j<n as V: x; inputs x.in0[j]; outputs x.out0[j]; outputs x.out1[j]",
        "X(1 -> 1); repeat j<n: x.out0; inputs x.in0; outputs x.out0[j]",
        "X(1 -> 1); repeat j<n: x.in0; inputs x.in0[j]; outputs x.out0",
        ONE.replace("X(", "Z("),
        ONE.replace("X(", "W("),
    ],
)
def test_no_wire(text: str) -> None:
    d = _wire(text)
    with pytest.raises(MoveError, match="no X spider that is a wire"):
        straightened(d, [0])
    with pytest.raises(kernel.KernelError):
        kernel.straight(kernel.refl(d), d, d, [0], [0])


def test_a_zero_phase_is_not_simplified() -> None:
    whole, back = (
        _draft(_wire(ONE.replace("(1 -> 1)", f"(1 -> 1) phase{{k: {turns}}}")))
        for turns in ("k/d", "-k/d")
    )
    one, two = (d.pieces[0].node.phase for d in (whole, back))
    assert one is not None and two is not None
    zero = one + two
    assert zero.is_zero
    whole.pieces[0].node = replace(whole.pieces[0].node, phase=zero)
    made = whole.finish()
    assert made.family is not None and made.family.nodes[0][1].phase is not None
    with pytest.raises(MoveError, match="no X spider that is a wire"):
        straightened(made, [0])
    with pytest.raises(kernel.KernelError):
        kernel.straight(kernel.refl(made), made, made, [0], [0])


def test_two_dimensions_are_no_wire(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.diagram import family_parts

    def other(diagram: Diagram) -> object:
        d = _draft(diagram)
        ports = d.pieces[0].ports
        ports[1] = replace(ports[1], dim=ports[1].dim * 2)
        return d

    d = _wire(ONE)
    straightened(d, [0])
    monkeypatch.setattr(family_parts, "_draft", other)
    with pytest.raises(MoveError, match="no X spider that is a wire"):
        straightened(d, [0])


def test_the_kernel_writes_the_sides_itself() -> None:
    a = parse_dsl(WIRES)
    made = straightened(a, [1])
    for given in ([], [0], [2], [-1], [1, 1]):
        with pytest.raises(kernel.KernelError):
            kernel.straight(kernel.refl(made), a, made, given, [])
    other = parse_dsl(WIRES + "\nscalar 2")
    with pytest.raises(kernel.KernelError):
        kernel.straight(kernel.refl(made), other, made, [1], [])
