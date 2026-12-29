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

"""Printed forms of each kind of box: a formula has the diagram's values or is refused with the
reason, and a drawing says what it leaves out."""

from __future__ import annotations

import dataclasses
import itertools

import numpy as np
import pytest

from archytaszx.diagram.bangbox import BangBox
from archytaszx.repl import printer as P
from archytaszx.repl import zxdraw
from archytaszx.repl.parser import parse_dsl, parse_listing

from .dirac_eval import evaluate, full_env, oracle_tensor

HEAD = "dim d\ncount n, m\n"
A = "a = Z(1 -> 1, d) phase{1: 1/5}\n"
B = "b = X(1 -> 1, d) phase{1: 1/7}\n"
ENDS = "inputs a.in0\noutputs b.out0"
JOINED = A + B + "wire a.out0 -- b.in0\n"
SHOWN = {
    "one box": JOINED + "repeat n as A: a, b\n" + ENDS,
    "two joined boxes": JOINED + "repeat n as A: a\nrepeat n as B: b\n" + ENDS,
    "a box beside a node": JOINED + "repeat n as B: b\n" + ENDS,
    "a repeated leg": A + "repeat n as B: a.out0\ninputs a.in0\noutputs a.out0",
    "nested": JOINED + "repeat n as A: a, b\nrepeat m as B in A: b\n" + ENDS,
    "a repeated leg inside": A
    + "repeat n as A: a\nrepeat m as B in A: a.out0\ninputs a.in0\noutputs a.out0",
    "repeated scalars": "a = Z(0 -> 0, d) phase{1: 1/5}\nb = X(0 -> 1, d)\n"
    "repeat n as A: a\noutputs b.out0\nscalar 1/sqrt(2)^(n*m)",
    "two outputs apart": "a = Z(0 -> 2, d) phase{1: 1/5}\nb = X(0 -> 1, d)\n"
    "repeat n as A: a\nrepeat m as B: b\noutputs a.out0, b.out0, a.out1",
}
REFUSED = {
    "align": (
        JOINED + "repeat n as A: a\nrepeat n as B: b\nalign B with A\n" + ENDS,
        "bang box 1 has copies wired to the copies of another box",
        "box !1: copy k wired to copy k of !0",
    ),
    "chain": (
        (
            "i = Z(1 -> 1, d)\no = Z(1 -> 1, d)\na = Z(1 -> 2, d) phase{1: 1/3}\n"
            "wire i.out0 -- a.in0, a.out0 -- o.in0\nrepeat n as A: a\nchain A: a.out0 -> a.in0\n"
            "inputs i.in0\noutputs o.out0, a.out1"
        ),
        "bang box 0 has chain links",
        "box !0: a chain, each copy wired to the next",
    ),
    "cyclic": (
        (
            "a = Z(1 -> 2, d) phase{1: 1/3}\nwire a.out0 -- a.in0\nrepeat n as A: a\n"
            "chain A: a.out0 -> a.in0 cyclic\noutputs a.out1"
        ),
        "bang box 0 has chain links",
        "box !0: a chain, each copy wired to the next, the last to the first",
    ),
    "tree": (
        (
            "r = Z(1 -> 1, d)\nt = Z(1 -> 2, d) phase{1: 1/3}\nwire r.out0 -- t.in0\n"
            "repeat n as T: t\ntree T: t.in0 <- t.out0, t.out1 level u position v\n"
            "inputs r.in0\noutputs t.out0, t.out1"
        ),
        "bang box 0 has tree ports",
        "box !0: a tree, each copy wired to its children, level u, position v",
    ),
    "pairs": (
        (
            "a = Z(1 -> 2, d)\nc = X(2 -> 1, d)\ng = X(1 -> 1, d) phase{1: 1/3}\n"
            "wire a.out0 -- c.in0, a.out1 -- g.in0, g.out0 -- c.in1\nrepeat n as A: a, c\n"
            "pairs P of A index q: g\nleft P: a.out1\nright P: c.in1\ninputs a.in0\noutputs c.out0"
        ),
        "bang box 1 has a copy per pair of copies",
        "box !1: one copy per pair of copies of !0, the later one q",
    ),
    "index": (
        ("a = Z(1 -> 1, d) phase{1: j/5}\nrepeat n as A index j: a\ninputs a.in0\noutputs a.out0"),
        "bang box 0 has a copy index",
        "box !0: copy index j",
    ),
    "copy scalar": (
        A + "repeat n as A: a\ncopy scalar A: 1/2\ninputs a.in0\noutputs a.out0",
        "bang box 0 has a copy scalar",
        "box !0: scalar 1/2 per copy",
    ),
}


@pytest.mark.parametrize("name", SHOWN)
def test_a_formula_has_the_values_of_the_diagram(name: str) -> None:
    diagram = parse_dsl(HEAD + SHOWN[name])
    term = P.dirac(diagram).term
    for d, n, m in itertools.product((2, 3), (0, 1, 2), (1, 2)):
        env = {"d": d, "n": n, "m": m}
        assert np.allclose(evaluate(term, full_env(diagram, env)), oracle_tensor(diagram, env))


@pytest.mark.parametrize("name", REFUSED)
def test_a_box_beyond_the_plain_one_has_no_formula(name: str) -> None:
    text, why, note = REFUSED[name]
    diagram = parse_dsl(HEAD + text)
    with pytest.raises(P.PrinterDomainError, match=why):
        P.dirac(diagram)
    for unicode in (True, False):
        assert note in zxdraw.grid(zxdraw.layout(zxdraw.View(diagram)), unicode)
    listing = P.render_graph(diagram)
    assert P.render_graph(parse_listing(listing)) == listing


def test_a_traced_output_is_counted_as_the_formula_writes_it() -> None:
    nodes = (
        "a = Z(1 -> 2, d) phase{1: 1/5}\nb = G(1 -> 0, d)\nc = X(1 -> 1, d)\nwire a.out1 -- b.in0\n"
    )
    ends = "inputs a.in0, c.in0\noutputs a.out0, c.out0"
    boxed = P.dirac(parse_dsl(HEAD + nodes + "repeat n as A: a, b\nrepeat n as C: c\n" + ends))
    assert "|k0[i0], k2[i0]> ) (x)_{i1=1}^{n}( |j1o0[i1]> )" in boxed.text
    assert boxed.text.endswith("env = output 2")
    assert P.dirac(parse_dsl(HEAD + nodes + ends)).text.endswith("env = output 3")


def test_a_plain_box_is_drawn_without_a_remark() -> None:
    grid = zxdraw.grid(zxdraw.layout(zxdraw.View(parse_dsl(HEAD + SHOWN["nested"]))))
    assert "box !" not in grid and "!0:" not in grid


def test_every_field_of_a_box_is_plain_or_has_words() -> None:
    fields = {f.name for f in dataclasses.fields(BangBox)}
    with_words = P._PLAIN_FIELDS | P._FIELD_WORDS.keys()
    follow = {"cyclic", "tree_parent", "level", "position", "feed_port"}
    follow |= {"pair_index", "left_ports", "right_ports"}
    assert fields == with_words | follow
