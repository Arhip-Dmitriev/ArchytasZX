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

"""``lean_read.unread`` refuses the texts that ``ArchytasZX/ReadTest.lean`` shows to be refused."""

from __future__ import annotations

import pytest

from archytaszx.semantics.lean_read import unread

A = "a = Z(0 -> 1, 3)"

LATER = "dim d = 2\nx = Z(1 -> 1, d)\n"
REFUSED = [
    "D = G(0 -> 1, 2)\nrepeat 2: D",
    "D = G(1 -> 0, 2)\nrepeat 0: D\na = Z(0 -> 1, 2) phase {1: 1/2}",
    "dim d = 2\nG = S(d, d)\nin = Z(0 -> 1, d)\nrepeat 2 as c in b: G\nrepeat 2 as b: G, in",
    f"{A} # x",
    "dim d = 3\rscalar 2\na = Z(0 -> 1, d)",
    "dim E = 3\na = Z(0 -> 1, E)\nscalar E",
    f"{A} phase {{E: E/3}}",
    f"{A} phase {{0: 1/3}}",
    f"{A} phase {{3: 1/3}}",
    f"{A} phase {{k: (k+1)/3}}",
    f"{A} phase {{1: (-1)^(1/3)}}",
    f"{A} phase {{1: I}}",
    f"{A} phase {{3k: 3k/3}}",
    f"{A} weight {{0: 5}}",
    f"let k = 2\n{A} phase {{k: k/3}}\nscalar k",
    f"{A}\nscalar 1/0",
    f"{A}\nscalar 1/(2 - 2)",
    "a = Z(0 -> 0, 3)",
    "a = Z(0 -> 1, 2 + 1)",
    "a = Z(0 -> 1, 3 literal)",
    "a = Z(0 -> 1, literal literal 3)",
    "3a = Z(0 -> 1, 3)",
    "5 = Z(0 -> 1, 3)",
    "wire = Z(0 -> 1, 3)",
    f"dim literal = 2\n{A}",
    f"dim d\n{A}",
    f"{A}\nrepeat 2 as 3: a",
    f"{A}\nrepeat 2 as b as c: a",
    f"{A}\nrepeat 2 index j as b: a",
    f"{A}; b = Z(1 -> 0, 3)\nwire a.out -- b.in0",
    f"{A}; b = Z(1 -> 0, 2)\nwire a.out0 -- b.in0",
    f"{A}; b = Z(1 -> 0, 3)\nwire a.out0 -- b.in0\nrepeat 2: a.out0",
    f"{A}; b = Z(0 -> 1, 3)\nrepeat 2: a, b\nrepeat 2: b",
    f"{A}; f = F(3)\nwire a.out0 -- f.in0\nrepeat 2: a",
    f"{A}\nrepeat 2 as c: a\ncopy scalar c: 2\ncopy scalar c: 3",
    "a = Z(1 -> 1, 3)\noutputs a.in0, a.out0",
    "",
    "dim d = 3",
    ";",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a.out0 - - b.in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a . out0 -- b.in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a.out0 -- b. in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\na - > b",
    "a = Z(1 - > 1, 3)",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a\nchain c: a.out0 -  > a.in0",
    "dim d = 3\na = Z(1 -> 1, literal d)",
    "a = Z(1 -> 1, literal (3))",
    "a = Z(1 -> 1, literal)",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a\ncopy scalar7 c: 2",
    "a = Z(1 -> 1, 3)\nrepeat 2-(1-1): a",
    "count n = 2, m = 1\na = Z(1 -> 1, 3)\nrepeat n-m: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n*n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n^2: a",
    "a = Z(1 -> 1, 0^0)",
    "dim d = 0\na = Z(1 -> 1, d^0)",
    "a = Z(1 -> 1, 3)\nrepeat 0^0: a",
    "count n = 2\na = Z(1 -> 1, 3)",
    "let n = 2\na = Z(1 -> 1, 3)",
    "dim a = 2\na = Z(1 -> 1, 3)",
    "dim d = 3\na = Z(1 -> 1, d)\nrepeat d: a",
    "count n = 3\na = Z(1 -> 1, n)\nrepeat n: a",
    "dim d = 2\na = Z(1 -> 1, d^d)",
    "dim d = 2\na = Z(1 -> 1, 3)\nrepeat d: a",
    "let n = 2\na = Z(1 -> 1, 3)\nrepeat n: a",
    "a = Z(1 -> 1, 3)\nchain c: a.out0 -> a.in0\nrepeat 2 as c: a",
    "a = Z(1 -> 1, 3)\ncopy scalar c: 2\nrepeat 2 as c: a",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c index j: a.out0",
    "chain = Z(1 -> 1, 3)",
    "copy = Z(1 -> 1, 3)",
    "as = Z(1 -> 1, 3)",
    "index = Z(1 -> 1, 3)",
    "s = S(2, 3); b = B(3, 2)\nrepeat 2 as c: s, b\nchain c: s.out0 -> b.in0",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out0 -> a.in0, a.out0 -> a.in1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out0 -> a.out1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.in0 -> a.in1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out5 -> a.in7",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a.out0\ncopy scalar c: 2",
    f"{LATER}x -> F\nrepeat 1 as q: c = Z(1 -> 1, d), F = Z(1 -> 1, d)",
    f"{LATER}x -> e\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)",
    f"{LATER}repeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\nx -> e",
    f"{LATER}repeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\ne -> x",
    f"{LATER}repeat 1 as p: e\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)",
]

READ = [
    A,
    "_a = Z(0 -> 1, literal 3)",
    "dim d = 3\na = Z(0 -> 1, d*d)",
    f"{A} phase {{k: k/3}}",
    f"{A} weight {{k: k}}",
    f"{A}\nrepeat 1 + 1 as b index j: a",
    f"{A}\nrepeat 2: a, Z(1 -> 1, 3), Z(1 -> 1, 2)",
    "a = Z(1 -> 1, 3)\nrepeat 2 as b: a\nchain b: a.out0 -> a.in0\ncopy scalar b: 1/sqrt(3)",
    "a = Z(1 -> 2, 3); g = G(1 -> 0, 3)\nwire a.out1 -- g.in0",
    "dim d = 2\ncount n = 2\na = Z(1 -> 1, d^n)\nrepeat n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat 2^n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat 2*(n + 1) - 1: a",
    "dim d = 3\na = Z(1 -> 1, 3) phase {k: k/d}",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n as c: a\nchain c: a.in0 -> a.out0\ncopy scalar c: 1/n",
    "a = Z(1->1, literal 3^2); b = Z(1->1, 9)\na->b",
    f"{LATER}x -> e\nc = Z(1 -> 1, d)\ne = Z(1 -> 1, d)\nrepeat 1 as q: c, e",
    f"{LATER}x -> e\nrepeat 1 as q: e = Z(1 -> 1, d), c = Z(1 -> 1, d)",
    f"{LATER}repeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\nwire x.out0 -- e.in0",
]


@pytest.mark.parametrize("text", REFUSED)
def test_what_the_lean_reader_refuses_has_a_reason(text: str) -> None:
    assert unread(text) is not None


@pytest.mark.parametrize("text", READ)
def test_what_the_lean_reader_reads_has_none(text: str) -> None:
    assert unread(text) is None
