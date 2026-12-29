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

"""Box forms over a box without a copy index: the answers are those of the same text with an
index that nothing reads."""

from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from archytaszx.repl.commands import ErrorDetail, Session, format_outcome, run
from archytaszx.repl.parser import ParseDomainError, parse_dsl
from archytaszx.semantics.check import score
from archytaszx.semantics.contract_symbolic import contract_symbolic
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

PAIRS = """count n
a = Z(1 -> 2, literal 2) phase{1: 1/5}
c = X(2 -> 1, literal 2) phase{1: 1/7}
g = X(1 -> 1, literal 2) phase{1: PHASE}
wire a.out0 -- c.in0, a.out1 -- g.in0, g.out0 -- c.in1
repeat n as AINDEX: a, c
pairs P of A index m: g
left P: a.out1
right P: c.in1
inputs a.in0
outputs c.out0"""
ONE_NODE = """count n
a = Z(1 -> 3, literal 2)
g = X(1 -> 1, literal 2) phase{1: PHASE}
b = Z(1 -> 1, literal 2) phase{1: 1/3}
wire a.out1 -- g.in0, g.out0 -- a.out2, a.out0 -- b.in0
repeat n as AINDEX: a, b
pairs P of A index m: g
left P: a.out1
right P: a.out2
inputs a.in0
outputs b.out0"""
CHAINED = """count n
i = Z(1 -> 1, literal 2)
o = Z(1 -> 1, literal 2)
a = Z(1 -> 3, literal 2) phase{1: 1/5}
c = X(2 -> 1, literal 2)
g = X(1 -> 1, literal 2) phase{1: PHASE}
wire i.out0 -- a.in0, a.out0 -- o.in0, a.out1 -- c.in0, a.out2 -- g.in0, g.out0 -- c.in1
repeat n as AINDEX: a, c
chain A: a.out0 -> a.in0
pairs P of A index m: g
left P: a.out2
right P: c.in1
inputs i.in0
outputs o.out0, c.out0"""
ALIGNED = """count n
a = Z(1 -> 1, literal 2) phase{1: 1/5}
b = X(1 -> 1, literal 2) phase{1: PHASE}
wire a.out0 -- b.in0
repeat n as AINDEX: a
repeat n as B: b
align B with A
inputs a.in0
outputs b.out0"""


def text(form: str, index: bool, phase: str = "1/3") -> str:
    return form.replace("INDEX", " index j" if index else "").replace("PHASE", phase)


@pytest.mark.parametrize("form", [PAIRS, ONE_NODE, CHAINED, ALIGNED])
@pytest.mark.parametrize("n", [0, 1, 2, 3])
def test_the_values_do_not_depend_on_an_unread_index(form: str, n: int) -> None:
    plain, indexed = (score(parse_dsl(text(form, i)), {"n": n}).tensor for i in (False, True))
    assert np.allclose(plain, indexed)


def test_the_value_of_a_pair_box_over_a_box_without_an_index() -> None:
    a = np.diag([1, np.exp(2j * np.pi / 5)])
    turned = np.exp(2j * np.pi / 3)
    g = np.array([[1 + turned, 1 - turned], [1 - turned, 1 + turned]]) / 2
    p = np.exp(2j * np.pi / 7)
    x = [(1 + p) / 2, (1 - p) / 2]
    y = [0.5**0.5 * (1 + p) / 2, 0.5**0.5 * (1 - p) / 2]
    want = np.zeros((2,) * 4, dtype=complex)
    for i, j, o, q in np.ndindex(2, 2, 2, 2):
        want[o, q, i, j] = (
            a[i, i] * a[j, j] * x[i ^ o] * sum(g[i, k] * y[j ^ k ^ q] for k in (0, 1))
        )
    got = score(parse_dsl(text(PAIRS, False)), {"n": 2}).tensor
    at = np.unravel_index(np.argmax(np.abs(want)), want.shape)
    assert np.allclose(got / got[at], want / want[at])


@pytest.mark.parametrize("form", [PAIRS, ONE_NODE, CHAINED, ALIGNED])
@pytest.mark.parametrize("clause", ["", " for n = 2"])
def test_decide_answers_as_with_an_unread_index(form: str, clause: str, tmp_path: Path) -> None:
    said = []
    sides = [(False, False), (True, True), (False, True)]
    for left, right in sides[: 2 if form == CHAINED else 3]:
        for phase in ("1/3", "1/4"):
            session = Session()
            run(session, f"define @r = {text(form, right, phase)}")
            run(session, f"load {text(form, left)}")
            outcome = run(session, f"decide against @r{clause}")
            assert not isinstance(outcome.detail, ErrorDetail), format_outcome(outcome)
            verdict = format_outcome(outcome).split(" by ")[0]
            lean = run(session, f"certificate lean {tmp_path / 'x.lean'}")
            said.append((phase, verdict, isinstance(lean.detail, ErrorDetail)))
    assert all(said[i : i + 2] == said[:2] for i in range(0, len(said), 2))
    assert said[0] == ("1/3", f"decide: equal{clause}", False)
    assert said[1] == ("1/4", f"decide: unequal{clause}", False)


def test_the_closed_form_keeps_the_factor_of_each_pair_of_copies() -> None:
    plain, indexed = (contract_symbolic(parse_dsl(text(ONE_NODE, i))) for i in (False, True))
    assert plain.groups == indexed.groups and plain.groups[0].pairs is not None
    other = parse_dsl(text(ONE_NODE, False, "1/4"))
    assert contract_symbolic(other).groups != plain.groups
    assert decide_equal(parse_dsl(text(ONE_NODE, False)), other).verdict is EqualityVerdict.UNEQUAL


def test_copies_wired_one_to_one_differ_from_copies_all_joined() -> None:
    joined = text(ALIGNED, False).replace("align B with A\n", "")
    verdict = decide_equal(parse_dsl(text(ALIGNED, False)), parse_dsl(joined)).verdict
    assert verdict is EqualityVerdict.UNEQUAL


TREE = """count n
r = Z(1 -> 1, literal 2)
t = Z(1 -> 5, literal 2) phase{1: 1/5}
g = X(1 -> 1, literal 2) phase{1: 1/3}
wire r.out0 -- t.in0, t.out2 -- g.in0, g.out0 -- t.out3
repeat n as T: t
tree T: t.in0 <- t.out0, t.out1
pairs P of T index m: g
left P: t.out2
right P: t.out3
inputs r.in0
outputs t.out0, t.out1, t.out4"""


def test_a_pair_box_over_a_tree_box_is_no_valid_diagram() -> None:
    with pytest.raises(ParseDomainError, match="pair box 1 is over box 0, a tree box"):
        parse_dsl(TREE)
