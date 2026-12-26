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

from collections.abc import Mapping

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import kernel, undecided
from archytaszx.semantics import open_width as ow
from archytaszx.semantics.decide import (
    EqualityVerdict,
    _decide_open_width,
    _Unbounded,
    decide_equal,
)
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

MET = """count n
repeat n as A: u = X(1 -> 1, literal 2) phase{1: 1/4, 2: 1/3}
m = Z(1 -> 1, literal 2)
repeat n as B: v = X(1 -> 1, literal 2) phase{1: 3/4, 2: 2/3}
wire u.out0 -- m.in0, m.out0 -- v.in0
chain A: u.out0 -> u.in0
chain B: v.out0 -> v.in0
inputs u.in0
outputs v.out0"""
AROUND = (
    "count n\n"
    + "\n".join(f"f{k} = F(literal 2)" for k in range(4))
    + """
wire f0.out0 -- f1.in0, f1.out0 -- f2.in0, f2.out0 -- f3.in0
inputs f0.in0
outputs f3.out0"""
)
"""Two chains that cancel, against the fourth power of ``F``."""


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
    assert ow.first_difference(ow.line(left, right).above) is None


@pytest.mark.parametrize("name", sorted(UNEQUAL))
def test_altered_sides_differ_where_they_do_at_dimension_three(name: str) -> None:
    left, right = map(read, UNEQUAL[name])
    fam = bw.family(*fixed(left, right, 3))
    assert isinstance(fam, bw.Family)
    found = bw.settle(fam).difference
    assert found is not None
    assert ow.first_difference(ow.line(left, right).above) == found.count


def fixed(left: Diagram, right: Diagram, d: int) -> tuple[Diagram, Diagram]:
    """The pair at dimension ``d``."""
    return subst_pair(left, right, validate(parse_restriction(f"d = {d}"), left, right))


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize("name", sorted({**EQUAL, **UNEQUAL}))
def test_matrices_at_a_small_dimension_agree_with_the_span_there(name: str, d: int) -> None:
    left, right = map(read, {**EQUAL, **UNEQUAL}[name])
    pair = ow.line(left, right)
    if d < pair.floor:
        with pytest.raises(bw.Outside):
            pair.at(d)
        return
    fam = bw.family(*fixed(left, right, d))
    assert isinstance(fam, bw.Family)
    found = bw.settle(fam).difference
    assert ow.first_difference(pair.at(d)) == (None if found is None else found.count)


def test_labels_far_apart_need_no_matrices() -> None:
    source = TURNED.replace("1: 1/8", "1: 1/8, 11: 1/5")
    left = read(source)
    line = ow.line(left, left)
    assert line.small == range(12, 23) and ow.holds(line)
    with pytest.raises(bw.OverLimit):
        line.at(12)
    other = ow.line(left, read(source.replace("1/5", "2/5")))
    assert ow.first_difference(other.near(12)) == 1


def test_labels_that_agree_at_a_small_dimension_give_the_bound() -> None:
    left, right = map(read, EQUAL["several labels undone"])
    assert ow.line(left, right).exact_above == 2
    turned = read(TURNED)
    assert ow.line(turned, turned).labels == (-1, 1)


def settled(left: Diagram, right: Diagram) -> tuple[EqualityVerdict, object]:
    """The verdict of the open-dimension rung and its counterexample."""
    found = _decide_open_width(left, right)
    assert found is not None and not isinstance(found, _Unbounded)
    return found[0], found[3].get("counterexample")


@pytest.mark.parametrize("name", sorted({**EQUAL, **UNEQUAL}))
def test_the_rung_and_the_kernel_agree(name: str) -> None:
    left, right = map(read, {**EQUAL, **UNEQUAL}[name])
    verdict, point = settled(left, right)
    if name in EQUAL:
        assert verdict is EqualityVerdict.EQUAL and point is None
        theorem = kernel.open_width(left, right)
        assert theorem.inference.data["small"] == ow.line(left, right).small
        least = ow.line(left, right).floor
        assert theorem.statement() == f"for all n, for all d >= {least}"
        source = kernel.lean(theorem)
        assert "import ArchytasZX.OpenWidth" in source and "(d : ℕ) (hd : " in source
        return
    assert verdict is EqualityVerdict.UNEQUAL
    assert isinstance(point, Mapping) and point["n"] == 1 and point["d"] in (2, 3)
    with pytest.raises(kernel.KernelError, match="differ as operators"):
        kernel.open_width(left, right)


def test_decide_settles_a_pair_at_every_dimension() -> None:
    decision = decide_equal(*map(read, (MET, AROUND)))
    assert decision.verdict is EqualityVerdict.EQUAL
    assert decision.reason.startswith("open width")


def test_labels_up_to_two_beside_fourier_boxes_need_dimensions_three_and_four() -> None:
    source = TURNED.replace("1: 1/8", "1: 1/8, 2: s")
    left, right = read(source), read(source)
    assert list(ow.line(left, right).small) == [3, 4]
    assert settled(left, right) == (EqualityVerdict.EQUAL, None)
    other = read(source.replace("2: s", "2: -s"))
    assert settled(left, other)[0] is EqualityVerdict.UNEQUAL


def test_two_fourier_boxes_are_the_wire_at_dimension_two_only() -> None:
    twice = """count n
repeat n as A: a = F(literal 2), b = F(literal 2)
wire a.out0 -- b.in0
chain A: b.out0 -> a.in0
inputs a.in0
outputs b.out0"""
    assert settled(read(twice), read(identity())) == (EqualityVerdict.UNEQUAL, {"d": 3, "n": 1})


def test_copies_beside_the_count_are_on_their_chain() -> None:
    copy = "u = Z(1 -> 1, literal 2) phase{1: s}, v = X(1 -> 1, literal 2) phase{1: t}"

    def beside(kinds: str, phases: str) -> Diagram:
        x, y = (
            f"{name} = {kind}(1 -> 1, literal 2) phase{{1: {phase}}}"
            for name, kind, phase in zip("xy", kinds, phases, strict=True)
        )
        one = chain(copy, WIRE, ends="inputs x.in0\noutputs v.out0")
        return read(f"{one}\n{x}\n{y}\nwire x.out0 -- y.in0, y.out0 -- u.in0")

    longer = read(chain(copy, WIRE, count="n + 1"))
    assert settled(longer, beside("ZX", "st")) == (EqualityVerdict.EQUAL, None)
    assert settled(longer, beside("XZ", "ts"))[0] is EqualityVerdict.UNEQUAL


@pytest.mark.parametrize(
    ("one", "two", "equal"),
    [
        ("literal 2^n", "literal 2^n", True),
        ("literal 2^n", "literal 2^(n + 1)", False),
        ("sqrt(literal 2)^n", "literal 2^(n/2)", True),
        ("sqrt(literal 2)^n", "3^n", False),
        ("0", "0", True),
        ("0", "1", False),
    ],
)
def test_scalars(one: str, two: str, equal: bool) -> None:
    left, right = (read(f"{EQUAL['undone'][0]}\nscalar {x}") for x in (one, two))
    if one == "0" and equal:
        right = read(f"{UNEQUAL['sign altered'][0]}\nscalar 0")
    assert (settled(left, right)[0] is EqualityVerdict.EQUAL) == equal


def test_a_limit_leaves_the_pair_unknown_with_its_reason(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(ow, "MAX_TERMS", 1)
    decision = decide_equal(*map(read, (MET, AROUND)))
    assert decision.verdict is EqualityVerdict.UNKNOWN
    said = undecided.of_decision(decision)
    assert "on one wire" in said and "limit 1" in said and "for example d = 3" in said


def test_other_shapes_are_outside() -> None:
    circle, wire = read(ring("1/8", "1/8")), read(identity())
    with pytest.raises(bw.Outside):
        ow.line(circle, circle)
    with pytest.raises(bw.Outside):
        ow.line(wire, wire)
    fixed = parse_dsl(EQUAL["undone"][0])
    with pytest.raises(bw.Outside):
        ow.line(fixed, fixed)
