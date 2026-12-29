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

"""Joint peels of a chain box and a box aligned with it that reads the copy index: each peel
equal to its source at small counts, and no EQUAL for the phases in the opposite order."""

from __future__ import annotations

import itertools

import numpy as np
import pytest

from archytaszx.diagram.bangbox import instantiate_symbol, peel_owners
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.prove import induction_renamed

UP, DOWN = "1: (j+1)/8", "1: (n-j)/8"
BOXES = {
    "chain": "repeat n as A index j: x, h\nrepeat n as B index j: y\nalign B with A",
    "phase": "repeat n as B index j: y\nrepeat n as A index j: x, h\nalign A with B",
    "one": "repeat n as A index j: x, h, y",
}
LINKS = {"first": "x.in0 -> h.out0", "last": "h.out0 -> x.in0"}
"""The chain links and the copy that the default peel of the chain takes."""

ROOTS = ("chain", "phase")
OUTER = (False, True)


def _chain(boxes: str, phase: str, dim: int, outer: bool, link: str = "first") -> Diagram:
    """n copies of a phase read by copy and an F in a row, with one more wire through each copy
    when ``outer``."""
    return parse_dsl(
        f"count n\nx = Z({2 + outer} -> {1 + outer}, literal {dim})\nh = F(literal {dim})\n"
        f"y = Z(0 -> 1, literal {dim}) phase{{{phase}}}\n"
        f"wire x.out0 -- h.in0, y.out0 -- x.in1\n{BOXES[boxes]}\nchain A: {LINKS[link]}\n"
        f"inputs x.in0{', x.in2' if outer else ''}\noutputs h.out0{', x.out1' if outer else ''}\n"
    )


def _values(diagram: Diagram, k: int) -> np.ndarray:
    return np.asarray(contract(instantiate_symbol(diagram, "k", k)).tensor)


@pytest.mark.parametrize("link", list(LINKS))
@pytest.mark.parametrize("outer", OUTER)
@pytest.mark.parametrize("root", ROOTS)
def test_a_joint_peel_is_its_source(root: str, outer: bool, link: str) -> None:
    source = induction_renamed(_chain(root, UP, 2, outer, link), "n", "k")
    owners = frozenset(source.bang_boxes)
    peels = [
        peel_owners(source, "k", last=last, first=first).diagram
        for last, first in (
            (frozenset(), frozenset()),
            (owners, frozenset()),
            (frozenset(), owners),
        )
    ]
    moved = kernel.repeel(source, "k", frozenset(), owners)
    for k, peeled in itertools.product(range(4), [*peels, moved.lhs, moved.rhs]):
        want, got = _values(source, k), _values(peeled, k)
        assert want.shape == got.shape and np.allclose(want, got), (k, peeled)


@pytest.mark.parametrize("dim", [2, 3])
@pytest.mark.parametrize("outer", OUTER)
@pytest.mark.parametrize("root", ROOTS)
def test_the_phases_in_the_opposite_order_are_not_equal(root: str, outer: bool, dim: int) -> None:
    left, right = _chain(root, UP, dim, outer), _chain("one", DOWN, dim, outer)
    found = decide_equal(left, right)
    assert found.proof is None and found.verdict is EqualityVerdict.UNEQUAL, found.reason
    unsampled = decide_equal(left, right, samples=[])
    assert unsampled.proof is None and "kernel proof built" not in unsampled.reason


@pytest.mark.parametrize("dim", [2, 4099])
@pytest.mark.parametrize("outer", OUTER)
@pytest.mark.parametrize("root", ROOTS)
def test_the_phases_in_one_order_are_equal(root: str, outer: bool, dim: int) -> None:
    found = decide_equal(_chain(root, UP, dim, outer), _chain("one", UP, dim, outer))
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
