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

"""The n-digit QFT circuit equal to F over d^n between digit chains, its inverse, the two in
series and shifts by a fixed integer, at open n with a kernel proof without assumptions; altered
circuits, digit orders and sizes not proved EQUAL."""

from __future__ import annotations

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lemmas
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

QFT_NODES = """
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
"""

INVERSE_NODES = """
g5 = Z(1 -> 2, d)
g6 = F(d)
g7 = F(d)
g8 = F(d)
g9 = Z(2 -> 1, d)
g10 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire g5.out0 -- g6.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in0, g8.out0 -- g9.in0
wire g5.out1 -- g10.in0, g10.out0 -- g9.in1
"""

QFT_PAIRS = """
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
"""

INVERSE_PAIRS = """
pairs P3 of {box} index m: g10
left P3: g5.out1
right P3: g9.in1
"""

QFT = f"""
count n
{QFT_NODES}
repeat n as C0 index j: g0, g1, g2
{QFT_PAIRS}
inputs g0.in0
outputs g2.out0
"""

ONLY_F = """
count n
g = F(d)
repeat n as C0: g
inputs g.in0
outputs g.out0
"""

INVERSE = f"""
count n
{INVERSE_NODES}
repeat n as C0 index j: g5, g6, g7, g8, g9
{INVERSE_PAIRS.format(box="C0")}
inputs g5.in0
outputs g9.out0
"""

WIRES = """
count n
a = Z(1 -> 1, d)
repeat n as A: a
inputs a.in0
outputs a.out0
"""

TWO_BOXES = f"""
count n
{QFT_NODES}
{INVERSE_NODES}
wire g2.out0 -- g5.in0
repeat n as C0 index j: g0, g1, g2
{QFT_PAIRS}
repeat n as C1 index j: g5, g6, g7, g8, g9
align C1 with C0
{INVERSE_PAIRS.format(box="C1")}
inputs g0.in0
outputs g9.out0
"""

FOURIER = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
f = F(d^n)
t = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- f.in0, f.out0 -- t.in0, t.out1 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out1
inputs b.in1
outputs t.out0
"""

TOP_FIRST = (
    FOURIER.replace("t = S(d, d^j)", "t = S(d^j, d)")
    .replace("t.out1 -- e.in0", "t.out0 -- e.in0")
    .replace("t.in0 -> t.out1", "t.in0 -> t.out0")
    .replace("outputs t.out0", "outputs t.out1")
)

LOW_FIRST_INPUT = (
    FOURIER.replace("b = B(d^j, d)", "b = B(d, d^j)")
    .replace("h.out0 -- b.in0", "h.out0 -- b.in1")
    .replace("b.out0 -> b.in0", "b.out0 -> b.in1")
    .replace("inputs b.in1", "inputs b.in0")
)

SWAPPED = (
    QFT.replace("outputs g2.out0", "")
    + """
c = B(d, d^j)
r = S(d^j, d)
hh = Z(0 -> 1, literal 1)
ee = Z(1 -> 0, literal 1)
wire g2.out0 -- c.in0, hh.out0 -- c.in1, c.out0 -- r.in0, r.out0 -- ee.in0
repeat n as V index j: c
align V with C0
chain V: c.out0 -> c.in1
repeat n as U index j: r
chain U: r.in0 -> r.out0
outputs r.out1
"""
)

INVERSE_FOURIER = """
count n
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
f = F(d^n)
f1 = F(d^n)
f2 = F(d^n)
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- f.in0, f.out0 -- f1.in0, f1.out0 -- f2.in0
wire f2.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in1
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in0
outputs t.out1
"""

LARGER = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
z = X(0 -> 1, d)
b1 = B(d, d^n)
f = F(d^(n + 1))
s1 = S(d, d^n)
x = X(1 -> 0, d)
t = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, z.out0 -- b1.in0, b.out0 -- b1.in1, b1.out0 -- f.in0, f.out0 -- s1.in0
wire s1.out0 -- x.in0, s1.out1 -- t.in0, t.out1 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out1
inputs b.in1
outputs t.out0
"""

TWIDDLE = "d^(j - m - 1)*x*y"


def adder(*shifts: str) -> str:
    """The QFT, the digit phases ``s d^(j - n) k`` of each shift ``s``, the inverse QFT."""
    lines = [f"w{i} = Z(1 -> 1, d) phase{{k: {s}*d^(j - n)*k}}" for i, s in enumerate(shifts)]
    path = ["g2.out0", *(f"w{i}.{p}" for i in range(len(shifts)) for p in ("in0", "out0"))]
    path.append("g5.in0")
    lines += [f"wire {a} -- {b}" for a, b in zip(path[::2], path[1::2], strict=True)]
    scope = ", ".join(["g0", "g1", "g2", *(f"w{i}" for i in range(len(shifts)))])
    return "\n".join(
        [
            "count n",
            QFT_NODES,
            INVERSE_NODES,
            *lines,
            f"repeat n as C0 index j: {scope}, g5, g6, g7, g8, g9",
            QFT_PAIRS,
            INVERSE_PAIRS.format(box="C0"),
            "inputs g0.in0",
            "outputs g9.out0",
        ]
    )


def shift(amount: str) -> str:
    """The register bound copy by copy (copy 0 the top digit), shifted by ``amount``, split."""
    return f"""
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
s = X(1 -> 1, d^n) phase{{k: -({amount})*k/d^n}}
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- s.in0, s.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in1
outputs t.out1
"""


EQUAL = {
    "qft": (QFT, FOURIER),
    "inverse": (INVERSE, INVERSE_FOURIER),
    "final swaps": (SWAPPED, TOP_FIRST),
    "qft then inverse": (adder(), WIRES),
    "qft then inverse, two boxes": (TWO_BOXES, WIRES),
    "shift 0": (adder("0"), shift("0")),
    "shift -1": (adder("-1"), shift("-1")),
    "shift 5": (adder("5"), shift("5")),
    "shifts 1 and 2": (adder("1", "2"), shift("3")),
    "shifts 2 and -2": (adder("2", "-2"), WIRES),
}

ALTERED = {
    "twiddle exponent": (QFT.replace(TWIDDLE, "d^(j - m - 2)*x*y"), FOURIER),
    "twiddle sign": (QFT.replace(TWIDDLE, "-" + TWIDDLE), FOURIER),
    "no F": (QFT.replace("g1 = F(d)", "g1 = Z(1 -> 1, d)"), FOURIER),
    "no pair phases": (QFT.replace(TWIDDLE, "0*x*y"), FOURIER),
    "no pair gates": (ONLY_F, FOURIER),
    "output order": (QFT, TOP_FIRST),
    "merge order": (QFT, LOW_FIRST_INPUT),
    "size d^(n + 1)": (QFT, LARGER),
    "no final swaps": (SWAPPED, FOURIER),
    "inverse twiddle": (adder().replace("-" + TWIDDLE, "-d^(j - m - 2)*x*y"), WIRES),
    "inverse sign": (adder().replace("-" + TWIDDLE, TWIDDLE), WIRES),
    "shift 0 and 1": (adder("0"), shift("1")),
    "shift 3 and 4": (adder("3"), shift("4")),
    "shift 1 and wires": (adder("1"), WIRES),
    "shift s": (adder("s"), shift("s")),
    "shift 1/2": (adder("(1/2)"), shift("(1/2)")),
}


@pytest.mark.parametrize("name", sorted(EQUAL))
def test_digit_circuits_are_proved_at_every_n(name: str) -> None:
    left, right = (parse_dsl("dim d\n" + text) for text in EQUAL[name])
    decision = decide_equal(left, right, max_samples=0)
    assert decision.verdict is EqualityVerdict.EQUAL, decision.reason
    assert decision.assumptions == ()
    theorem = kernel.from_decision(decision, left, right)
    assert theorem.assumptions == ()
    assert "n >= 0" in decision.reason
    kernel.check(theorem)


@pytest.mark.parametrize("dim", ["1", "2"])
def test_qft_at_a_fixed_dimension(dim: str) -> None:
    left, right = (parse_dsl(f"dim d = {dim}\n" + text) for text in (QFT, FOURIER))
    decision = decide_equal(left, right, max_samples=0)
    assert decision.verdict is EqualityVerdict.EQUAL, decision.reason


@pytest.mark.parametrize("name", sorted(ALTERED))
def test_altered_circuits_are_not_equal(name: str) -> None:
    left, right = (parse_dsl("dim d\n" + text) for text in ALTERED[name])
    decision = decide_equal(left, right, max_samples=0)
    assert decision.verdict is not EqualityVerdict.EQUAL, decision.reason


def test_the_radix_lemmas_are_kernel_theorems() -> None:
    for entry in (
        lemmas.FOURIER_RADIX,
        lemmas.INVERSE_RADIX,
        lemmas.RADIX_PASS,
        lemmas.PAIR_WIRES,
        lemmas.COOLEY_TUKEY_N,
        lemmas.LOW_SPLIT,
        lemmas.LOW_BIND,
        *lemmas.REGISTERS,
    ):
        theorem = lemmas.proved(entry)
        assert isinstance(theorem, kernel.Theorem)
        assert theorem.assumptions == ()
        kernel.check(theorem)
