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

"""Families of bounded width: chains, rings, strips and boxes over one count."""

from __future__ import annotations

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal


def chain(copy: str, wires: str = "", ends: str = "", count: str = "n", index: str = "") -> str:
    """A chain on ``u.in0`` .. ``v.out0`` with open ends, or with the lines ``ends``."""
    lines = ["count n", f"repeat {count} as A{index}: {copy}"]
    lines += [f"wire {wires}"] if wires else []
    lines += ["chain A: v.out0 -> u.in0"]
    return "\n".join([*lines, ends or "inputs u.in0\noutputs v.out0"])


def turned(u: str, v: str, d: int = 2, **options: str) -> str:
    """A chain of a Z phase ``u`` and an X phase ``v`` per copy."""
    copy = f"u = Z(1 -> 1, literal {d}) phase{{{u}}}, v = X(1 -> 1, literal {d}) phase{{{v}}}"
    return chain(copy, "u.out0 -- v.in0", **options)


def undone(first: tuple[str, str], second: tuple[str, str], d: int = 2, index: bool = False) -> str:
    """A chain of copies ``Z(a) X(b)`` followed by a chain of copies ``X(c) Z(e)``."""
    (a, b), (c, e) = first, second
    i, j = (" index i", " index j") if index else ("", "")
    n = f"literal {d}"
    return f"""count n
repeat n as A{i}: u = Z(1 -> 1, {n}) phase{{{a}}}, v = X(1 -> 1, {n}) phase{{{b}}}
repeat n as B{j}: w = X(1 -> 1, {n}) phase{{{c}}}, y = Z(1 -> 1, {n}) phase{{{e}}}
wire u.out0 -- v.in0, w.out0 -- y.in0, v.out0 -- w.in0
chain A: v.out0 -> u.in0
chain B: y.out0 -> w.in0
inputs u.in0
outputs y.out0"""


def identity(d: int = 2) -> str:
    """One wire."""
    return f"count n\na = Z(1 -> 1, literal {d})\ninputs a.in0\noutputs a.out0"


def ring(*phases: str, count: str = "n", index: str = "", legs: bool = False) -> str:
    """A ring whose copies hold Z and X spiders of the phases in turn, a leg each with ``legs``."""
    out = 2 if legs else 1
    kinds = "ZX" * len(phases)
    nodes = [
        f"u{k} = {kinds[k]}(1 -> {out}, literal 2) phase{{1: {p}}}" for k, p in enumerate(phases)
    ]
    wires = [f"u{k}.out0 -- u{k + 1}.in0" for k in range(len(phases) - 1)]
    last = len(phases) - 1
    lines = [
        "count n",
        f"repeat {count} as A{index}: {', '.join(nodes)}",
        f"wire {', '.join([*wires, f'u{last}.out0 -- u0.in0'])}",
        f"chain A: u{last}.out0 -> u0.in0 cyclic",
    ]
    if legs:
        lines.append(f"outputs {', '.join(f'u{k}.out1' for k in range(len(phases)))}")
    return "\n".join(lines)


def strip(a: str, b: str, swapped: bool = False) -> str:
    """Two rows with a phase each and a rung per copy, an open leg per copy and row."""
    p, q = (b, a) if swapped else (a, b)
    r, s = ("t", "u") if swapped else ("u", "t")
    top = f"Z(1 -> 3, literal 2) phase{{1: {p}}}"
    low = f"Z(2 -> 2, literal 2) phase{{1: {q}}}"
    return f"""count n
repeat n as A: {r} = {top}, {s} = {low}
wire {r}.out1 -- {s}.in1
chain A: u.out0 -> u.in0, t.out0 -> t.in0
inputs u.in0, t.in0
outputs u.out0, t.out0, u.out2, t.out1""".replace(
        "u.out2, t.out1", "u.out2, t.out1" if not swapped else "u.out1, t.out2"
    )


def shifted(factor: str) -> str:
    """``<4| S^n |0>`` for the shift ``S`` at dimension 5, times ``factor``."""
    turns = ", ".join(f"{k}: {k}/5" for k in range(1, 5))
    back = ", ".join(f"{k}: {k}/5" for k in range(1, 5))
    ends = f"""s = X(0 -> 1, literal 5)
e = X(1 -> 0, literal 5) phase{{{back}}}
wire s.out0 -- u.in0, u.out0 -- e.in0
scalar {factor}"""
    copy = f"u = X(1 -> 1, literal 5) phase{{{turns}}}"
    return f"count n\nrepeat n as A: {copy}\nchain A: u.out0 -> u.in0\n{ends}"


EQUAL = {
    "chain undone": (undone(("1: 1/8", "1: 1/8"), ("1: -1/8", "1: -1/8")), identity()),
    "chain with symbols undone": (undone(("1: s", "1: t"), ("1: -t", "1: -s")), identity()),
    "period 2 undone": (
        undone(("1: i/2", "1: 1/8"), ("1: -1/8", "1: (n - 1 - j)/2"), index=True),
        identity(),
    ),
    "period 3 undone": (
        undone(("1: i/3", "1: 1/8"), ("1: -1/8", "1: -(n - 1 - j)/3"), index=True),
        identity(),
    ),
    "dimension 3 undone": (
        undone(("1: 1/3", "2: 1/9"), ("2: -1/9", "1: -1/3"), d=3),
        identity(3),
    ),
    "2n against n doubled": (
        turned("1: 1/8", "1: 1/8", count="2*n"),
        chain(
            "u = Z(1 -> 1, literal 2) phase{1: 1/8}, a = X(1 -> 1, literal 2) phase{1: 1/8}, "
            "b = Z(1 -> 1, literal 2) phase{1: 1/8}, v = X(1 -> 1, literal 2) phase{1: 1/8}",
            "u.out0 -- a.in0, a.out0 -- b.in0, b.out0 -- v.in0",
        ),
    ),
    "n + 1 against n and one": (
        turned("1: 1/8", "1: 1/8", count="n + 1"),
        turned(
            "1: 1/8",
            "1: 1/8",
            ends="a = Z(1 -> 1, literal 2) phase{1: 1/8}\nb = X(1 -> 1, literal 2) phase{1: 1/8}\n"
            "wire v.out0 -- a.in0, a.out0 -- b.in0\ninputs u.in0\noutputs b.out0",
        ),
    ),
    "ring turned": (ring("1/8", "1/3"), ring("0", "1/3", "1/8", "0")),
    "ring with symbols": (ring("s", "t"), ring("0", "t", "s", "0")),
    "strip mirrored": (strip("1/8", "1/3"), strip("1/8", "1/3", swapped=True)),
}

UNEQUAL = {
    "chain altered": (
        undone(("1: 1/8", "1: 1/8"), ("1: -1/8", "1: 1/8")),
        identity(),
        1,
    ),
    "chain with symbols altered": (
        undone(("1: s", "1: t"), ("1: -t", "1: s")),
        identity(),
        1,
    ),
    "period 2 altered": (
        undone(("1: i/2", "1: 1/8"), ("1: -1/8", "1: (n - 1 - j)/2 + n/2"), index=True),
        identity(),
        1,
    ),
    "period 3 altered": (
        undone(("1: i/3", "1: 1/8"), ("1: -1/8", "1: -j/3"), index=True),
        identity(),
        2,
    ),
    "dimension 3 altered": (
        undone(("1: 1/3", "2: 1/9"), ("2: -1/9", "2: -1/3"), d=3),
        identity(3),
        1,
    ),
    "ring altered": (ring("1/8", "1/3"), ring("1/8", "-1/3", "0", "0"), 1),
    "strip altered": (strip("1/8", "1/3"), strip("1/8", "1/4", swapped=True), 1),
    "first at 4": (shifted("1"), shifted("2"), 4),
    "2n against 2n + 1": (
        turned("1: 1/8", "1: 1/8", count="2*n"),
        turned("1: 1/8", "1: 1/8", count="2*n + 1"),
        0,
    ),
}


def read(source: str) -> Diagram:
    """The diagram of ``source``."""
    return parse_dsl(source)


@pytest.mark.parametrize("name", sorted(EQUAL))
def test_equal_families_have_a_span(name: str) -> None:
    left, right = map(read, EQUAL[name])
    fam = bw.family(left, right)
    assert isinstance(fam, bw.Family)
    settled = bw.settle(fam)
    assert settled.difference is None
    assert bw.holds(fam, settled.spans)
    theorem = kernel.bounded_width(left, right, settled.spans)
    assert theorem.inference.kind == "bounded_width"
    assert theorem.lhs is left
    assert theorem.rhs is right


@pytest.mark.parametrize("name", sorted(UNEQUAL))
def test_unequal_families_differ_first_at(name: str) -> None:
    one, two, count = UNEQUAL[name]
    left, right = read(one), read(two)
    fam = bw.family(left, right)
    assert isinstance(fam, bw.Family)
    found = bw.settle(fam).difference
    assert found is not None
    assert found.count == count
    assert found.count <= fam.bound
    assert bw.differ_at(left, right, "n", found)


def test_a_span_of_another_pair_is_refused() -> None:
    left, right = map(read, EQUAL["chain undone"])
    fam = bw.family(left, right)
    assert isinstance(fam, bw.Family)
    spans = bw.settle(fam).spans
    altered = read(UNEQUAL["chain altered"][0])
    with pytest.raises(kernel.KernelError):
        kernel.bounded_width(altered, right, spans)
    with pytest.raises(kernel.KernelError):
        kernel.bounded_width(left, right, ())
    with pytest.raises(kernel.KernelError):
        kernel.bounded_width(left, right, ((bw.Span(spans[0][0].ring),),))


def test_decide_reports_the_least_size() -> None:
    one, two, count = UNEQUAL["first at 4"]
    decision = decide_equal(read(one), read(two))
    assert decision.verdict in (EqualityVerdict.UNEQUAL, EqualityVerdict.UNEQUAL_UNCERTIFIED)
    assert decision.counterexample is not None
    assert dict(decision.counterexample) == {"n": count}
    assert "equal at every smaller n" in decision.reason


GRID = """count n
a = Z(1 -> 1, literal 2)
u = Z(2 -> 2, literal 2)
repeat n as R: a, u
repeat n as A in R: u"""


@pytest.mark.parametrize(
    ("one", "two", "why"),
    [
        (turned("1: i/2", "1: s*i", index=" index i"), identity(), "repeat"),
        (chain("u = Z(1 -> 1, D), v = Z(1 -> 1, D)", "u.out0 -- v.in0"), "", "dimension"),
        (GRID, "", "inside another box"),
        (turned("1: i**3/5 + i/7", "1: 0", index=" index i"), identity(3), "open legs"),
    ],
)
def test_outside_the_class(one: str, two: str, why: str) -> None:
    left = read(one.replace("count n", "count n\ndim D") if "D)" in one else one)
    fam = bw.family(left, read(two) if two else left)
    assert isinstance(fam, bw.Outside)
    assert why in str(fam)


def test_a_wide_family_is_over_the_limit() -> None:
    wires = [f"u{k}.out0 -> u{k}.in0" for k in range(8)]
    nodes = [f"u{k} = Z(1 -> 1, literal 2) phase{{1: 1/{k + 3}}}" for k in range(8)]
    ports = [
        "inputs " + ", ".join(f"u{k}.in0" for k in range(8)),
        "outputs " + ", ".join(f"u{k}.out0" for k in range(8)),
    ]
    lines = ["count n", f"repeat n as A: {', '.join(nodes)}", f"chain A: {', '.join(wires)}"]
    d = read("\n".join([*lines, *ports]))
    fam = bw.family(d, d)
    assert isinstance(fam, bw.Family)
    assert fam.width == 512
    assert "joint width D is 512" in (fam.over() or "")
    with pytest.raises(bw.OverLimit):
        bw.settle(fam)
