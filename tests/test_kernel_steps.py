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

"""Every step the kernel builds while it decides a pair, or a pair with its phases, links or
alignment changed, is evaluated at small values (kernel_steps)."""

from __future__ import annotations

import itertools
import re
import textwrap

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import ParseError, parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.restrict import DIMENSION, EQ, GE, Clause
from tests import test_align_merge as merge
from tests import test_chain_split as split
from tests import test_discard_sizes as discard
from tests import test_meeting as meeting
from tests import test_tree_w_fusion as tree
from tests.kernel_steps import Steps
from tests.test_aligned_peel import BOXES, DOWN, LINKS, UP, _chain
from tests.test_decide import NO_FUSION, deferred_fusion_pair


def _linked(boxes: str, link: str) -> str:
    return (
        "count n\nx = Z(2 -> 1, literal 2)\nh = F(literal 2)\n"
        f"y = Z(0 -> 1, literal 2) phase{{{UP}}}\nwire x.out0 -- h.in0, y.out0 -- x.in1\n"
        f"{BOXES[boxes]}\nchain A: {LINKS[link]}\ninputs x.in0\noutputs h.out0\n"
    )


PAIRS: dict[str, tuple[str, str]] = {
    **{
        f"aligned_{root}_{link}": (_linked(root, link), _linked("one", link))
        for root, link in itertools.product(("chain", "phase"), LINKS)
    },
    **{f"meet_{name}": pair for name, pair in {**meeting.MEET, **meeting.REGROUP}.items()},
    "two_chains": (split.TWO_CHAINS, split.TWO_CHAINS),
    "copywise": (split.COPYWISE, split.COPYWISE),
    "interleaved": (split.INTERLEAVED, split.INTERLEAVED),
    "aligned_row": (merge.ALIGNED, merge.ALIGNED),
    "two_slots": (merge.TWO_SLOTS, merge.TWO_SLOTS),
    "tree": (tree.CIRCUIT, tree.SPEC),
}


def _changed(text: str) -> list[str]:
    """``text`` with its copies counted from the other end, with each chain linked the other way
    round, and with no alignment."""
    turned = re.sub(r"(?<=[(*{ ])j(?=[)+*/ ])", "(n - 1 - j)", text)
    linked = re.sub(r"^(chain \w+:) (\S+) -> (\S+)$", r"\1 \3 -> \2", text, flags=re.MULTILINE)
    apart = re.sub(r"^align .*\n", "", text, flags=re.MULTILINE)
    return [t for t in dict.fromkeys((turned, linked, apart)) if t != text]


def _read(text: str) -> Diagram | None:
    try:
        return parse_dsl(text)
    except ParseError:
        return None


@pytest.mark.parametrize("name", list(PAIRS))
def test_every_step_of_a_decision_holds(name: str) -> None:
    left, right = PAIRS[name]
    tried = [(left, right), *((left, r) for r in _changed(right)), (left, *_changed(left)[:1])]
    with Steps() as steps:
        for pair in tried:
            sides = [_read(t) for t in pair]
            if len(sides) == 2 and sides[0] is not None and sides[1] is not None:
                decide_equal(sides[0], sides[1], samples=[])
    assert not steps.false, [(k, at) for k, at, _, _ in steps.false]
    assert steps.held and not steps.open, steps.open


def test_a_step_with_no_value_is_named() -> None:
    huge = parse_dsl("h = F(literal 200)\ninputs h.in0\noutputs h.out0\n")
    with Steps() as steps:
        kernel.refl(huge)
    assert dict(steps.open) == {"refl": 1} and not steps.held


def test_a_step_under_a_condition_is_evaluated_where_it_holds() -> None:
    turned = parse_dsl("dim d\nz = Z(1 -> 1, d) phase{k: 3*k/d}\ninputs z.in0\noutputs z.out0\n")
    plain = parse_dsl("dim d\nz = Z(1 -> 1, d)\ninputs z.in0\noutputs z.out0\n")
    at_3 = Clause("d", DIMENSION, EQ, c=3)
    with Steps() as steps:
        for domain in ((at_3,), (Clause("d", DIMENSION, GE, c=3),)):
            kernel.Theorem(kernel._TOKEN, turned, plain, kernel.Inference("subst"), (), domain)
    assert steps.held["subst, under a condition"] == 1 and not steps.open
    assert [(kind, at) for kind, at, *_ in steps.false] == [("subst", {"d": 4})]


def test_two_steps_over_one_pair_under_two_conditions_are_both_evaluated() -> None:
    d = parse_dsl("dim d\nz = Z(1 -> 1, d)\ninputs z.in0\noutputs z.out0\n")
    sides = d, d.copy()
    with Steps() as steps:
        for text in ("d**p = d**q", "d = p"):
            kernel.Theorem(kernel._TOKEN, *sides, kernel.Inference("subst"), (text,))
    assert len(steps.seen) == 2


def test_a_step_about_channels_is_evaluated_as_a_channel() -> None:
    left, right, twice = (
        parse_dsl(textwrap.dedent(discard._chain(scalar=x))) for x in ("1", discard.PHASE, "2")
    )
    with Steps() as steps:
        kernel.contraction(left, right)
        kernel.Theorem(kernel._TOKEN, left, twice, kernel.Inference("peel"))
    assert steps.held["contraction"] == 1 and [k for k, *_ in steps.false] == ["peel"]


def test_a_step_under_an_equation_is_evaluated_where_it_holds() -> None:
    left, right = deferred_fusion_pair()
    with Steps() as steps:
        decide_equal(left, right, guard=NO_FUSION, use_symbolic=False, use_induction=False)
    assert steps.held["rule spider_fusion, under a condition"] and not steps.open
    assert not steps.false


def test_a_wrong_step_is_found() -> None:
    up, down = (_chain("one", phase, 2, False) for phase in (UP, DOWN))
    with Steps() as steps:
        kernel.Theorem(kernel._TOKEN, up, up.copy(), kernel.Inference("peel"))
        kernel.Theorem(kernel._TOKEN, up, down, kernel.Inference("regroup"))
    assert steps.held["peel"] and [kind for kind, *_ in steps.false] == ["regroup"]
