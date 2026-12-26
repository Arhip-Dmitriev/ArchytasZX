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

"""Families over one count on one wire of a symbolic dimension, against their fixed dimensions."""

from __future__ import annotations

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import open_width as ow
from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate
from tests.test_bounded_width import chain, identity, ring, undone

COPY = "u = Z(1 -> 1, literal 2) phase{1: %s}, v = X(1 -> 1, literal 2)"
WIRE = "u.out0 -- v.in0"
TURNED = """count n
repeat n as A: a = F(literal 2), b = X(1 -> 1, literal 2) phase{1: 1/8}, c = F(literal 2)
wire a.out0 -- b.in0, b.out0 -- c.in0
chain A: c.out0 -> a.in0
inputs a.in0
outputs c.out0"""


def read(source: str) -> Diagram:
    """The diagram of ``source`` with every dimension 2 as ``d``."""
    return parse_dsl("dim d\n" + source.replace("literal 2", "d"))


EQUAL = {
    "undone": (undone(("1: 1/8", "1: 1/8"), ("1: -1/8", "1: -1/8")), identity()),
    "symbols undone": (undone(("1: s", "1: t"), ("1: -t", "1: -s")), identity()),
    "several labels undone": (
        undone(("1: 1/8, 3: 1/5", "2: 1/8"), ("2: -1/8", "1: -1/8, 3: -1/5")),
        identity(),
    ),
    "two copies in one": (chain(COPY % "1/8", WIRE, count="2*n"), chain(COPY % "1/4", WIRE)),
    "Fourier boxes": (TURNED, TURNED),
}
UNEQUAL = {
    "sign altered": (undone(("1: 1/8", "1: 1/8"), ("1: -1/8", "1: 1/8")), identity()),
    "label altered": (undone(("1: 1/8", "1: 1/8"), ("2: -1/8", "1: -1/8")), identity()),
    "symbols altered": (undone(("1: s", "1: t"), ("1: -s", "1: -t")), identity()),
    "count altered": (chain(COPY % "1/8", WIRE, count="2*n"), chain(COPY % "1/8", WIRE)),
}


@pytest.mark.parametrize("name", sorted(EQUAL))
def test_equal_sides_agree_at_every_step(name: str) -> None:
    left, right = map(read, EQUAL[name])
    assert ow.first_difference(ow.line(left, right)) is None


@pytest.mark.parametrize("name", sorted(UNEQUAL))
def test_altered_sides_differ_where_they_do_at_dimension_three(name: str) -> None:
    left, right = map(read, UNEQUAL[name])
    at = validate(parse_restriction("d = 3"), left, right)
    fam = bw.family(*subst_pair(left, right, at))
    assert isinstance(fam, bw.Family)
    found = bw.settle(fam).difference
    assert found is not None
    assert ow.first_difference(ow.line(left, right)) == found.count


def test_labels_that_agree_at_a_small_dimension_give_the_bound() -> None:
    left, right = map(read, EQUAL["several labels undone"])
    assert ow.line(left, right).exact_above == 2
    turned = read(TURNED)
    assert ow.line(turned, turned).labels == (-1, 1)


def test_other_shapes_are_outside() -> None:
    circle, wire = read(ring("1/8", "1/8")), read(identity())
    with pytest.raises(bw.Outside):
        ow.line(circle, circle)
    with pytest.raises(bw.Outside):
        ow.line(wire, wire)
    fixed = parse_dsl(EQUAL["undone"][0])
    with pytest.raises(bw.Outside):
        ow.line(fixed, fixed)
