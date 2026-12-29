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

"""Pairs over one count at every dimension whose nodes treat all labels alike but named ones."""

from __future__ import annotations

from collections.abc import Mapping

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import kernel
from archytaszx.semantics import pattern_width as pw
from archytaszx.semantics.decide import EqualityVerdict, _decide_patterns, _Unbounded, decide_equal
from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate


def chain(
    copy: str, wires: str, link: str, ends: tuple[str, str], count: str = "n", more: str = ""
) -> str:
    """Copies of ``copy`` in one box, linked by ``link``, over the open legs ``ends``."""
    return (
        f"dim d\ncount n\nrepeat {count} as A: {copy}\nwire {wires}\nchain A: {link}\n"
        f"inputs {ends[0]}\noutputs {ends[1]}{more}"
    )


def meet(phase: str, count: str = "n", more: str = "") -> str:
    """Copies of a W whose outputs meet in a Z spider: ``|0><0|`` each."""
    copy = f"u = W(1 -> 2, d), v = Z(2 -> 1, d) phase{{{phase}}}"
    wires = "u.out0 -- v.in0, u.out1 -- v.in1"
    return chain(copy, wires, "v.out0 -> u.in0", ("u.in0", "v.out0"), count, more)


def before(phase: str) -> str:
    """:func:`meet` with the phase on a spider before the W."""
    copy = f"a = Z(1 -> 1, d) phase{{{phase}}}, u = W(1 -> 2, d), v = Z(2 -> 1, d)"
    wires = "a.out0 -- u.in0, u.out0 -- v.in0, u.out1 -- v.in1"
    return chain(copy, wires, "v.out0 -> a.in0", ("a.in0", "v.out0"))


def two(one: str, other: str, split: str = "") -> str:
    """Copies over two wires: a Z spider with four legs, a W, a Z spider with three; ``split``
    a phase more on a spider of its own."""
    copy = (
        f"u = Z(2 -> 2, d) phase{{1: {one}}}, a = W(1 -> 2, d), b = Z(2 -> 1, d) "
        f"phase{{2: {other}}}"
    )
    wires, end = "u.out0 -- a.in0, a.out0 -- b.in0, u.out1 -- b.in1", "b.out0"
    if split:
        copy += f", c = Z(1 -> 1, d) phase{{2: {split}}}"
        wires, end = f"{wires}, b.out0 -- c.in0", "c.out0"
    link = f"{end} -> u.in0, a.out1 -> u.in1"
    return chain(copy, wires, link, ("u.in0, u.in1", f"{end}, a.out1"))


def loop(phase: str, other: str = "") -> str:
    """Copies of a spider beside a closed one that is ``d - 1 + e^(2 pi i other)``."""
    named = f" phase{{2: {other}}}" if other else ""
    copy = f"u = Z(1 -> 1, d) phase{{1: {phase}}}, a = Z(0 -> 1, d), b = Z(1 -> 0, d){named}"
    return chain(copy, "a.out0 -- b.in0", "u.out0 -> u.in0", ("u.in0", "u.out0"))


def plain(phase: str, more: str = "") -> str:
    """Copies of one spider."""
    return (
        f"dim d\ncount n\nrepeat n as A: u = Z(1 -> 1, d) phase{{1: {phase}}}\n"
        f"chain A: u.out0 -> u.in0\ninputs u.in0\noutputs u.out0{more}"
    )


UNDONE = chain("u = T(d), v = Ti(d)", "u.out0 -- v.in0", "v.out0 -> u.in0", ("u.in0", "v.out0"))
"""Copies of T and its inverse."""

TWO_CHAINS = """dim d
count n
repeat n as A: a0 = Z(0 -> 2, d) phase{{3: s}}, a1 = Z(2 -> 0, d) phase{{1: s}}, a2 = Ti(d){more}
repeat n as B: b0 = Z(1 -> 1, d) phase{{1: s}}
o0 = Ti(d)
o1 = T(d)
wire {inner}, a2.out0 -- a1.in0, o0.out0 -- a2.in0, o1.out0 -- b0.in0
chain A: a0.out0 -> a2.in0
chain B: b0.out0 -> b0.in0
inputs o1.in0, o0.in0
outputs a0.out0, b0.out0"""
GROWING = """dim d
count n
repeat n + 1 as A: a0 = Z(1 -> 0, d) phase{{2: 3/5}}, a1 = Z(1 -> 2, d) phase{{1: s, 2: t/2}}{more}
wire {inner}
chain A: a1.out0 -> a0.in0
inputs a0.in0
outputs a1.out0
scalar 2^n*d"""


def turned(text: str, one: str, two: str) -> tuple[str, str]:
    """``text`` with the wire ``one -- two``, and with T and then Ti on it."""
    more = ", y = T(d), z = Ti(d)"
    long = f"{one} -- y.in0, y.out0 -- z.in0, z.out0 -- {two}"
    return text.format(more="", inner=f"{one} -- {two}"), text.format(more=more, inner=long)


EQUAL = {
    "28 counts": turned(TWO_CHAINS, "a0.out1", "a1.in1"),
    "patterns that cancel": (UNDONE, plain("0")),
    "symbols named as Lean words": (meet("1: theorem + 2*hd"), before("1: FL + cal - open")),
    "W and Z meet": (meet("1: 1/8"), meet("1: 1/4")),
    "phase before the W": (meet("1: 1/8, 2: s"), before("1: t")),
    "two wires": (two("1/8", "1/5"), two("1/8", "1/10", "1/10")),
    "two wires with symbols": (two("s", "t"), two("s", "t/2", "t/2")),
    "2n + 1 against 3n + 2": (
        meet("1: 1/8", count="2*n + 1"),
        meet("1: s", count="3*n + 2"),
    ),
    "loops give d": (loop("1/8"), plain("1/8", "\nscalar d^n")),
    "scalars": (meet("1: s", more="\nscalar sqrt(d)^n/3"), before("1: s") + "\nscalar d^(n/2)/3"),
}
UNEQUAL = {
    "count altered": (meet("1: 1/8"), meet("1: 1/8", count="n + 1")),
    "two wires altered": (two("1/8", "1/5"), two("1/4", "1/5")),
    "two wires altered at the end": (two("s", "t"), two("s", "t/2", "t/3")),
    "loops altered": (loop("1/8", "1/5"), loop("1/8", "1/6")),
    "loops of another scalar": (loop("1/8"), plain("1/8", "\nscalar 2^n")),
}
CASES = {**EQUAL, **UNEQUAL}


def fixed(left: Diagram, right: Diagram, d: int) -> tuple[Diagram, Diagram]:
    """The pair at dimension ``d``."""
    return subst_pair(left, right, validate(parse_restriction(f"d = {d}"), left, right))


@pytest.mark.parametrize("name", sorted(CASES))
def test_the_patterns_agree_with_the_span_at_small_dimensions(name: str) -> None:
    left, right = map(parse_dsl, CASES[name])
    pair = pw.patterns(left, right)
    differ = pw.first_difference(pair)
    assert (differ is None) == (name in EQUAL)
    counts = []
    for d in range(max(pair.floor, 2), 5):
        fam = bw.family(*fixed(left, right, d))
        assert isinstance(fam, bw.Family)
        found = bw.settle(fam).difference
        counts.append(None if found is None else found.count)
    if differ is None:
        assert set(counts) == {None}
    else:
        assert differ in counts and all(c is None or c >= differ for c in counts)


@pytest.mark.parametrize("name", sorted(CASES))
def test_the_rung_and_the_kernel_agree(name: str) -> None:
    left, right = map(parse_dsl, CASES[name])
    settled = _decide_patterns(left, right)
    assert settled is not None and not isinstance(settled, _Unbounded)
    if name in EQUAL:
        assert settled[0] is EqualityVerdict.EQUAL
        source = kernel.lean(kernel.pattern_width(left, right))
        assert "import ArchytasZX.OpenPattern" in source and "(d : ℕ) (hd : " in source
        return
    assert settled[0] is EqualityVerdict.UNEQUAL
    point = settled[3]["counterexample"]
    assert isinstance(point, Mapping) and {"n", "d"} <= set(point)
    with pytest.raises(kernel.KernelError, match="differ at"):
        kernel.pattern_width(left, right)


def test_decide_settles_a_pair_at_every_dimension() -> None:
    decision = decide_equal(*map(parse_dsl, EQUAL["W and Z meet"]))
    assert decision.verdict is EqualityVerdict.EQUAL
    assert "patterns of equal legs" in decision.reason


def test_the_least_dimension_is_above_the_named_labels() -> None:
    assert pw.patterns(*map(parse_dsl, EQUAL["two wires"])).floor == 3


@pytest.mark.parametrize(
    ("source", "said"),
    [
        (meet("1: 1/8").replace("v = Z", "v = X"), "a X node with 3 legs"),
        (plain("n/8"), "reads the count"),
        (
            meet("1: 1/8").replace("Z(2 -> 1", "Z(2 -> 2") + ", v.out1",
            "an open leg",
        ),
    ],
)
def test_other_pairs_are_outside(source: str, said: str) -> None:
    side = parse_dsl(source)
    with pytest.raises(bw.Outside, match=said):
        pw.patterns(side, side)


def test_patterns_multiply_and_sum_as_their_values() -> None:
    assert pw.unify((0, 1, 2), 2, 0) == (0, 1, 0)
    assert pw.unify((0, -2), 0, 1) == (-2, -2)
    assert pw.unify((-1, -2), 0, 1) is None
    assert pw.join((0, 1, 2), (0, 0), [2, 1]) == (0, 1, 1)
