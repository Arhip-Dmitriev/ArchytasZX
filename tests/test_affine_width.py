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

"""Pairs over one count at every dimension whose copies are integer maps of the labels."""

from __future__ import annotations

from collections.abc import Mapping, Sequence

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import affine_width as aw
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, _decide_affine, _Unbounded, decide_equal
from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate

Add = tuple[int, int, int]
"""Wire ``t`` becomes itself plus ``c`` = 1 or -1 times the wire ``s``: ``(s, t, c)``."""


def _segment(tag: str, adds: Sequence[Add], wires: int) -> tuple[list[str], ...]:
    """The nodes and wires of ``adds`` in turn, and their first and last ports."""
    nodes: list[str] = []
    joins: list[str] = []
    first, last = [""] * wires, [""] * wires
    for i, (s, t, c) in enumerate(adds):
        z, x, f, g = (f"{tag}{kind}{i}" for kind in "zxfg")
        nodes += [f"{z} = Z(1 -> 2, d)", f"{x} = X(2 -> 1, d)"]
        if c == 1:
            joins.append(f"{z}.out1 -- {x}.in1")
        else:
            nodes += [f"{f} = F(1 -> 1, d)", f"{g} = F(1 -> 1, d)"]
            joins += [f"{z}.out1 -- {f}.in0", f"{f}.out0 -- {g}.in0", f"{g}.out0 -- {x}.in1"]
        for w, node in ((s, z), (t, x)):
            if last[w]:
                joins.append(f"{last[w]} -- {node}.in0")
            else:
                first[w] = f"{node}.in0"
            last[w] = f"{node}.out0"
    for w in range(wires):
        if not last[w]:
            nodes.append(f"{tag}i{w} = Z(1 -> 1, d)")
            first[w], last[w] = f"{tag}i{w}.in0", f"{tag}i{w}.out0"
    return nodes, joins, first, last


def maps(parts: Sequence[tuple[Sequence[Add], str]], wires: int, more: str = "") -> str:
    """The ``parts`` in turn, each repeated by its count, drawn once for an empty count."""
    lines, free, joins, chains = ["dim d", "count n"], [], [], []
    begin: list[str] = []
    end: list[str] = []
    for tag, (adds, count) in zip("abcdefgh", parts, strict=False):
        nodes, inner, first, last = _segment(tag, adds, wires)
        if count:
            box = tag.upper()
            lines.append(f"repeat {count} as {box}: " + ", ".join(nodes))
            links = (f"{p} -> {q}" for p, q in zip(last, first, strict=True))
            chains.append(f"chain {box}: " + ", ".join(links))
        else:
            free += nodes
        joins += [*inner, *(f"{p} -- {q}" for p, q in zip(end, first, strict=False))]
        begin, end = begin or first, last
    wired = ["wire " + ", ".join(joins)] if joins else []
    ends = ["inputs " + ", ".join(begin), "outputs " + ", ".join(end)]
    return "\n".join([*lines, *free, *wired, *chains, *ends]) + more


A, B = (0, 1, 1), (1, 0, 1)
A_, B_ = (0, 1, -1), (1, 0, -1)
P, Q, R = (0, 1, 1), (1, 2, 1), (0, 2, 1)
P_, Q_ = (0, 1, -1), (1, 2, -1)
EQUAL = {
    "undone": (maps([([A, B], "n"), ([B_, A_], "n")], 2), maps([([], "")], 2, "\nscalar d^(-2*n)")),
    "two chains commute": (maps([([P], "n"), ([R], "n")], 3), maps([([R, P], "n")], 3)),
    "commutator": (
        maps([([P, Q, P_, Q_], "n")], 3),
        maps([([R], "n")], 3, "\nscalar d^(-3*n/2)"),
    ),
    "braid": (maps([([A, B_, A], "n")], 2), maps([([B_, A, B_], "n")], 2)),
    "conjugate": (
        maps([([A], ""), ([B, A], "n"), ([A_], "")], 2),
        maps([([A, B], "n")], 2, "\nscalar 1/d"),
    ),
    "2n + 1 against n": (maps([([A], "2*n + 1")], 2), maps([([A, A], "n"), ([A], "")], 2)),
    "a phase in the scalar": (
        maps([([A, B], "n")], 2, "\nscalar exp(2*pi*I*s)^n"),
        maps([([A, B], "n")], 2, "\nscalar exp(2*pi*I*s)^n"),
    ),
}
UNEQUAL = {
    "undone, one add too many": (
        maps([([A, B], "n"), ([B_, A_], "n"), ([A], "")], 2),
        maps([([], "")], 2, "\nscalar d^(-2*n)"),
    ),
    "undone, another scalar": (
        maps([([A, B], "n"), ([B_, A_], "n")], 2),
        maps([([], "")], 2, "\nscalar d^(-n)"),
    ),
    "undone in another order": (
        maps([([A, B], "n"), ([A_, B_], "n")], 2),
        maps([([], "")], 2, "\nscalar d^(-2*n)"),
    ),
    "commutator of the other sign": (
        maps([([P, Q, P_, Q_], "n")], 3),
        maps([([(0, 2, -1)], "n")], 3, "\nscalar d^(-3*n/2)"),
    ),
    "conjugate altered": (
        maps([([A], ""), ([B, A], "n"), ([A_], "")], 2),
        maps([([B, A], "n")], 2, "\nscalar 1/d"),
    ),
}
CASES = {**EQUAL, **UNEQUAL}


@pytest.mark.parametrize("name", sorted(CASES))
def test_the_maps_agree_with_decide_at_small_sizes(name: str) -> None:
    left, right = map(parse_dsl, CASES[name])
    assert (not aw.affine(left, right).differ) == (name in EQUAL)
    seen = set()
    for n in (1, 2):
        clause = validate(parse_restriction(f"d = 3, n = {n}"), left, right)
        seen.add(decide_equal(*subst_pair(left, right, clause)).verdict)
    if name in EQUAL:
        assert seen == {EqualityVerdict.EQUAL}
    else:
        assert EqualityVerdict.UNEQUAL in seen


@pytest.mark.parametrize("name", sorted(CASES))
def test_the_rung_and_the_kernel_agree(name: str) -> None:
    left, right = map(parse_dsl, CASES[name])
    settled = _decide_affine(left, right)
    assert settled is not None and not isinstance(settled, _Unbounded)
    if name in EQUAL:
        assert settled[0] is EqualityVerdict.EQUAL
        theorem = kernel.affine_width(left, right)
        assert theorem.lhs == left and theorem.rhs == right
        return
    assert settled[0] is EqualityVerdict.UNEQUAL
    point = settled[3]["counterexample"]
    assert isinstance(point, Mapping) and {"n", "d"} <= set(point)
    with pytest.raises(kernel.KernelError, match="integer maps: the "):
        kernel.affine_width(left, right)


@pytest.mark.parametrize("name", ["undone", "two chains commute"])
def test_decide_proves_the_pairs_that_were_open(name: str) -> None:
    result = decide_equal(*map(parse_dsl, EQUAL[name]))
    assert result.verdict is EqualityVerdict.EQUAL
    assert "the same integer matrix at every n" in result.reason


DOUBLED = """dim d
count n
repeat n as A: z = Z(1 -> 2, d), x = X(2 -> 1, d)
wire z.out0 -- x.in0, z.out1 -- x.in1
chain A: x.out0 -> z.in0
inputs z.in0
outputs x.out0"""
DOUBLED_BACK = """dim d
count n
repeat n as A: z = Z(2 -> 1, d), x = X(1 -> 2, d)
wire x.out0 -- z.in0, x.out1 -- z.in1
chain A: z.out0 -> x.in0
inputs x.in0
outputs z.out0"""
HALVED = """dim d
count n
repeat n as A: z = Z(1 -> 3, d), x = X(2 -> 0, d)
wire z.out1 -- x.in0, z.out2 -- x.in1
chain A: z.out0 -> z.in0
inputs z.in0
outputs z.out0"""
FOUR = maps([([P], "n"), ([Q], "n"), ([P_], "n"), ([Q_], "n")], 3)


def test_a_copy_that_is_not_invertible_is_read() -> None:
    side = parse_dsl(DOUBLED)
    assert aw.affine(side, side).left.linear.m == [[2]]
    assert _decide_affine(side, side) is not None


@pytest.mark.parametrize(
    ("text", "why"),
    [
        (HALVED, "no integer map of those before"),
        (DOUBLED_BACK, "no integer map of those before"),
        (FOUR, "more than two chains follow each other"),
        (maps([([A], "n")], 2).replace("Z(1 -> 2, d)", "Z(1 -> 2, d) phase{1: s}"), "has phases"),
    ],
)
def test_what_is_outside_is_named(text: str, why: str) -> None:
    side = parse_dsl(text)
    with pytest.raises(bw.Outside, match=why):
        aw.affine(side, side)


def _halved(turned: bool) -> str:
    """Copies with ``2 a = 0``, two doublings and an addition, ``turned`` with a sign on each side
    of the addition's first wire."""
    kinds = ["Z(1 -> 3, d)", "Z(1 -> 2, d)", "X(2 -> 1, d)", "Z(1 -> 2, d)", "X(2 -> 1, d)"]
    signs = [f"s{i} = F(1 -> 1, d)" for i in range(4)] if turned else []
    nodes = [f"a{i} = {kind}" for i, kind in enumerate(kinds)]
    nodes += ["h = X(2 -> 0, d)", "p = Z(1 -> 2, d)", "q = X(2 -> 1, d)", *signs]
    nodes += [f"{x} = Z(1 -> 1, d)" for x in ("i", "j", "k", "l")]
    wires = ["i.out0 -- a0.in0", "a0.out1 -- h.in0", "a0.out2 -- h.in1", "a0.out0 -- a1.in0"]
    wires += ["a1.out0 -- a2.in0", "a1.out1 -- a2.in1", "a2.out0 -- a3.in0"]
    wires += ["a3.out0 -- a4.in0", "a3.out1 -- a4.in1", "p.out1 -- q.in0", "j.out0 -- q.in1"]
    if turned:
        wires += ["a4.out0 -- s0.in0", "s0.out0 -- s1.in0", "s1.out0 -- p.in0"]
        wires += ["p.out0 -- s2.in0", "s2.out0 -- s3.in0", "s3.out0 -- k.in0"]
    else:
        wires += ["a4.out0 -- p.in0", "p.out0 -- k.in0"]
    wires += ["q.out0 -- l.in0", "g.out0 -- i.in0", "m.out0 -- j.in0", "k.out0 -- u.in0"]
    return "\n".join(
        [
            "dim d",
            "count n",
            "repeat n as A: " + ", ".join(nodes),
            *(f"{x} = Z(1 -> 1, d)" for x in ("g", "m", "u", "v")),
            "wire " + ", ".join([*wires, "l.out0 -- v.in0"]),
            "chain A: k.out0 -> i.in0, l.out0 -> j.in0",
            "inputs g.in0, m.in0",
            "outputs u.out0, v.out0",
        ]
    )


def test_decide_leaves_a_copy_that_also_restricts_its_labels() -> None:
    left, right = parse_dsl(_halved(False)), parse_dsl(_halved(True))
    assert decide_equal(left, right).verdict is not EqualityVerdict.UNEQUAL
    with pytest.raises(bw.Outside, match="no integer map of those before"):
        aw.affine(left, right)
    assert _decide_affine(left, right) is None
