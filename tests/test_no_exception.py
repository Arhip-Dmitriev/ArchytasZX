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

"""decide, certificate verify and certificate lean on texts that once ended in an exception or in
a reason that was not true."""

from __future__ import annotations

import re
from pathlib import Path

import numpy as np
import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.diagram.bangbox import instantiate_symbol
from archytaszx.diagram.validate import validate
from archytaszx.repl.commands import ErrorDetail, Session, format_outcome, run
from archytaszx.repl.parser import ParseDomainError, parse_dsl, parse_listing
from archytaszx.repl.printer import render_graph
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, _integer_roots, decide_equal

RING = (
    "count n; v = X(1 -> 2, {0}); repeat j<n as V: v; link v.out0[j] -> v.in0[j+1] when j+1<n; "
    "link v.out0[n-1] -> v.in0[0] when n>=1; outputs v.out1[j]"
)


def said(left: str, right: str, clause: str, path: Path) -> list[str]:
    """The outcomes of decide, certificate verify and certificate lean, none an error."""
    session = Session()
    out = []
    for line in (
        f"define @r = {right}",
        f"load {left}",
        f"decide against @r{clause}",
        "certificate verify",
        f"certificate lean {path / 'x.lean'}",
    ):
        outcome = run(session, line)
        assert not isinstance(outcome.detail, ErrorDetail), format_outcome(outcome)
        out.append(format_outcome(outcome))
    return out[2:]


@pytest.mark.parametrize("dim", ["2", "d", "literal 2", "2^n"])
def test_a_general_box_over_an_undeclared_dimension_has_an_export(dim: str, tmp_path: Path) -> None:
    ring = RING.format(dim)
    decided, verified, _ = said(ring, ring, "", tmp_path)
    assert decided.startswith("decide: equal by") and "no Lean export" not in decided
    assert "certificate lean exports it" in verified


def test_a_refutation_by_the_boundaries_is_verified(tmp_path: Path) -> None:
    decided, verified, lean = said("a = Z(1 -> 1, d) phase{1: t}", "a = Z(0 -> 1, d)", "", tmp_path)
    assert decided.startswith("decide: unequal by interface")
    assert "verify: verified: the boundaries of the diagrams differ" in verified
    assert "the boundaries differ in size" in lean


def test_a_refutation_at_a_fraction_of_a_restricted_parameter_is_verified(tmp_path: Path) -> None:
    decided, verified, _ = said(
        "a = Z(1 -> 1, d) phase{1: n}", "a = Z(1 -> 1, d)", " for n >= 2", tmp_path
    )
    assert decided.startswith("decide: unequal")
    assert "verify: verified: the diagrams differ at" in verified


def test_a_refutation_at_no_copies_is_verified(tmp_path: Path) -> None:
    boxes = "repeat j<n as V: v; inputs v.in0[j]; outputs v.out0[j]"
    left = f"count n; v = Z(1 -> 1, 2) phase{{1: j/4}}; {boxes}; scalar 1/(t-2)"
    right = f"count n; v = X(1 -> 1, 2) phase{{1: a}}; {boxes}"
    decided, verified, _ = said(left, right, "", tmp_path)
    assert decided.startswith("decide: unequal")
    assert "verify: verified: the diagrams differ at" in verified


PAIRS = (
    "count n, m; v = Z(1 -> 3, d); p = Zp(2 -> 0, d) phase{{x, y: x*y/d^({0}-j+1)}}; "
    "wire v.out1 -- p.in0, v.out2 -- p.in1; repeat n+m as V index j: v; "
    "pairs P of V index {0}: p; left P: v.out1; right P: v.out2"
)


def test_a_pair_index_with_the_name_of_a_count(tmp_path: Path) -> None:
    clash = PAIRS.format("m")
    assert said(clash, clash, "", tmp_path)[0].startswith("decide: equal")


_STATED = {
    "CertificateDomainError",
    "DecideGrammarError",
    "KernelError",
    "PrinterDomainError",
}
"""The causes of a refusal that names its reason."""


def answered(left: str, right: str, clause: str, path: Path) -> list[str]:
    """The outcomes of decide, certificate verify, certificate lean and check, each an answer or a
    refusal with a stated reason."""
    session = Session()
    assert run(session, f"define @r = {right}").ok and run(session, f"load {left}").ok
    out = []
    for line in (
        f"decide against @r{clause}",
        "certificate verify",
        f"certificate lean {path / 'x.lean'}",
        "check against @r",
    ):
        outcome = run(session, line)
        if isinstance(outcome.detail, ErrorDetail):
            types = outcome.detail.error_types
            assert len(types) == 1 or types[1] in _STATED, (types, format_outcome(outcome))
        out.append(format_outcome(outcome))
    return out


PEELED_PAIRS = [
    (
        (
            "dim d; count n; v = Z(1 -> 5, d); p = Zp(2 -> 0, d) phase{x, y: x*y/d^(m-j+1)}; "
            "q = Zp(2 -> 0, d) phase{x, y: -2*x*y/d^(m-j+1)}; repeat n as V index j: v; "
            "pairs P of V index m: p; pairs Q of V index m: q; left P: v.out1; right P: "
            "v.out2; left Q: v.out3; right Q: v.out4; wire v.out1 -- p.in0, v.out2 -- p.in1, "
            "v.out3 -- q.in0, v.out4 -- q.in1; inputs v.in0; outputs v.out0; scalar I; copy "
            "scalar V: (j+1)/(j+2)"
        ),
        (
            "dim d; count n; v = Z(1 -> 5, d); q = Zp(2 -> 0, d) phase{x, y: "
            "-2*x*y/d^(m-j+1)}; p = Zp(2 -> 0, d) phase{x, y: x*y/d^(m-j+1)}; repeat n as V "
            "index j: v; pairs P of V index m: p; pairs Q of V index m: q; left P: v.out1; "
            "right P: v.out2; left Q: v.out3; right Q: v.out4; wire v.out1 -- p.in0, v.out2 "
            "-- p.in1, v.out3 -- q.in0, v.out4 -- q.in1; inputs v.in0; outputs v.out0; "
            "scalar I; copy scalar V: (j+1)/(j+2)"
        ),
        " for n >= 2",
        "equal for n >= 2 by normal_form",
    ),
]
"""Two pair boxes on one box: left, right, clause and the start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), PEELED_PAIRS)
def test_a_peel_with_two_pair_boxes(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


MATCHED = [
    (
        (
            "dim d = 1; count n; count m; v0 = Z(1 -> 2, d^2); v1 = Z(1 -> 2, d^2); wire "
            "v0.out1 -- v1.in0; repeat n+m as A: v0; repeat n+m as V: v1; align V with A; "
            "chain A: v0.out0 -> v0.in0"
        ),
        (
            "dim d = 1; count n; count m; v0 = Z(1 -> 2, d^2); v1 = Z(1 -> 2, d^2); wire "
            "v0.out1 -- v1.in0; repeat n+m as A: v0; repeat n+m as V: v1; chain A: v0.out0 "
            "-> v0.in0"
        ),
        "",
        "unknown",
    ),
]
"""Aligned boxes against unaligned ones: left, right, clause and the start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), MATCHED)
def test_aligned_boxes_against_others(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


@pytest.mark.parametrize("copies", [0, 1, 2, 3])
@pytest.mark.parametrize("depth", [0, 1, 2])
def test_a_tree_box_follows_its_node_when_a_box_in_it_is_copied(copies: int, depth: int) -> None:
    diagram = parse_dsl(
        "count m, k; b = Z(1 -> 3, literal 2); c = X(1 -> 1, literal 2) phase{1: 1/3}; "
        "wire b.out2 -- c.in0; repeat m as B: b, c; repeat k as C in B: c; "
        "tree B: b.in0 <- b.out0, b.out1; inputs b.in0; outputs b.out0, b.out1, c.out0"
    )
    inner = instantiate_symbol(diagram, "k", copies)
    assert not [issue for issue in validate(inner).issues if not issue.deferred]
    one = instantiate_symbol(inner, "m", depth)
    two = instantiate_symbol(diagram, "m", depth)
    two = instantiate_symbol(two, "k", copies) if depth else two
    assert len(one.nodes) == len(two.nodes) == max((2**depth - 1) * (1 + copies), 1)
    assert decide_equal(one, two).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize("left", ["v.out0", "u.out0"])
@pytest.mark.parametrize("right", ["v.out1", "u.out1"])
def test_a_pair_port_outside_the_paired_box_is_refused(left: str, right: str) -> None:
    ports = [f"{node}.out{i}" for node in "vu" for i in range(3)]
    outputs = ", ".join(port for port in ports if port not in (left, right))
    text = (
        "dim d; count n; v = Z(0 -> 3, d); u = Z(0 -> 3, d); f = F(d); "
        f"wire {left} -- f.in0, f.out0 -- {right}; repeat n as V index j: v; "
        f"pairs P of V index m: f; left P: {left}; right P: {right}; outputs {outputs}"
    )
    if left[0] == right[0] == "v":
        diagram = parse_dsl(text)
        assert all(instantiate_symbol(diagram, "n", k) for k in range(4))
    else:
        with pytest.raises(ParseDomainError, match="is not in the box"):
            parse_dsl(text)


def test_a_pair_box_wired_past_its_ports_is_refused() -> None:
    text = (
        "dim d; count n; v = Z(0 -> 2, d); f = F(d); wire v.out0 -- f.in0, f.out0 -- v.out1; "
        "repeat n as V index j: v; pairs P of V index m: f; left P: {}; right P: v.out1"
    )
    assert parse_dsl(text.format("v.out0")).bang_boxes
    with pytest.raises(ParseDomainError, match="is not one of its left or right ports"):
        parse_dsl(text.format("v.out1"))


CLAUSES = [
    (
        "w = Z(1 -> 1, d) phase{4: 1/3}",
        "w = Z(1 -> 1, d) phase{4: 1/1}",
        " for d = 2",
        "",
    ),
    (
        (
            "dim d; count n; s = X(1 -> 1, d); g = Z(1 -> 1, m); repeat n as B index j: s; "
            "pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        (
            "dim d; count n; s = X(1 -> 1, d); g = Z(1 -> 1, m); repeat n as B index j: s; "
            "pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0; copy "
            "scalar B: 1/(j+2)"
        ),
        " for n = 2",
        "",
    ),
    (
        (
            "dim d; count n; v0 = X(0 -> 3, d^2) phase{k: k*2^j/d}; v1 = Zp(2 -> 0, d^2) "
            "phase{x, y: x*y/2^(m-j+1)}; wire v0.out1 -- v1.in0, v0.out2 -- v1.in1; repeat n as V "
            "index j: v0; pairs P of V index m: v1; left P: v0.out1; right P: v0.out2; copy "
            "scalar V: 1/(j-1); scalar -1*((1+I)^n)"
        ),
        (
            "dim d; count n; v0 = X(0 -> 3, d^2) phase{k: k*2^j/d}; v1 = Zp(2 -> 0, d^2) "
            "phase{x, y: x*y/2^(m-j+1)}; wire v0.out1 -- v1.in0, v0.out2 -- v1.in1; repeat n as V "
            "index j: v0; pairs P of V index m: v1; left P: v0.out1; right P: v0.out2; copy "
            "scalar V: 1/(j-1); scalar d^(-n/2)"
        ),
        " for n = 3",
        "",
    ),
    (
        (
            "dim d; count n; a = Z(1 -> 1, d) phase{k: k/j}; repeat n as V index j: a; "
            "tree V: a.in0 <- a.out0; inputs a.in0; outputs a.out0"
        ),
        "dim d; count n; a = Z(1 -> 1, d); repeat n: a; inputs a.in0; outputs a.out0",
        " for n = 2",
        "",
    ),
    (
        (
            "count n; repeat n as A: u = Z(1 -> 1, literal 2); repeat 2*n as B: v = Z(1 -> 1, "
            "literal 2) phase{1: -1/8}; wire u.out0 -- v.in0; chain B: v.out0 -> v.in0; inputs "
            "u.in0; outputs v.out0"
        ),
        (
            "count n = 2; repeat n as A: u = Z(1 -> 1, literal 2); repeat 2*n as B: v = Z(1 -> "
            "1, literal 2) phase{1: -1/8}; wire u.out0 -- v.in0; chain B: v.out0 -> v.in0; "
            "inputs u.in0; outputs v.out0"
        ),
        "",
        "",
    ),
    (
        "count n >= 40; v = Z(1 -> 1); repeat x in 2^n as V: v; inputs v.in0[x]; outputs v.out0[x]",
        "count n >= 40; v = Z(1 -> 1); repeat x in 2^n as V: v; inputs v.in0[x]; outputs v.out0[x]",
        " for n = 2",
        "",
    ),
]
"""A number at which a side has no expansion: left, right, clause, answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), CLAUSES)
def test_a_clause_that_cannot_be_put_in_is_unknown(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith("decide: unknown"), said_
    assert "cannot be put in: " in said_ and "so there is no diagram" in said_, said_
    assert not re.search(r"\b(zoo|nan|counterexample)\b", said_), said_


CHANNELS = [
    (
        (
            "dim d; count n = 0; v0 = X(1 -> 2, d); v1 = X(0 -> 1, d) phase{}; wire v1.out0 "
            "-- v0.in0; repeat n as V index j: v0; tree V: v0.in0 <- v0.out0, v0.out1 "
            "position p; outputs v0.out0, v0.out1; copy scalar V: 1/sqrt(d)"
        ),
        "a = G(1 -> 0, 2); scalar sqrt(2+I)",
        "",
        "unequal (uncertified) by",
    ),
    (
        (
            "count n; v0 = X(1 -> 2, literal 4); repeat 2*n as V index j: v0; tree V: v0.in0 "
            "<- v0.out0, v0.out1; inputs v0.in0; outputs v0.out0, v0.out1"
        ),
        (
            "dim d = 2; count n = 0; v0 = Z(1 -> 0, literal 4) phase{1: (j+1)/8}; v1 = G(1 "
            "-> 0, literal 4); v2 = Z(1 -> 2, literal 4); v3 = X(1 -> 1, literal 4) phase{k: "
            "k^2*n/(2*d)}; wire v2.out0 -- v2.in0; wire v2.out1 -- v3.in0; repeat n as V "
            "index j: v0, v1, v2; inputs v0.in0, v1.in0; outputs v3.out0"
        ),
        "",
        "unequal for n = 0 by interface",
    ),
]
"""A discard in or beside a tree box: left, right, clause and the start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), CHANNELS)
def test_a_pair_that_has_no_doubling(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


DECLARED = [
    (
        (
            "dim d = 2; count m; v0 = Z(1 -> 1, d^2) phase{k: k/j}; repeat m as V index j: v0; "
            "tree V: v0.in0 <- v0.out0 position p; inputs v0.in0; outputs v0.out0"
        ),
        (
            "count n; count m = 3; v0 = Z(1 -> 2, 2^n); v1 = X(1 -> 1, 2^n); wire v0.out1 -- "
            "v1.in0; repeat n as V index j: v0; repeat literal 1 as U index j: v1; inputs v0.in0; "
            "outputs v0.out0, v1.out0; copy scalar V: j/n; scalar 1/(n-m)"
        ),
        (
            "unknown for m = 3 by none: clause 'm = 3' cannot be put in: the phase k/j is "
            "undefined at j = 0, so there is no diagram"
        ),
    ),
    (
        (
            "dim d; count n = 1; v0 = F(2); v1 = G(0 -> 1, 2); v2 = B(2, d); wire v1.out0 -- "
            "v0.in0; repeat n as V: v0, v1; scalar exp(I*pi/4)"
        ),
        (
            "dim d; count n; v0 = X(0 -> 3, d); v1 = Zp(1 -> 1, d) phase{x, y: x*y/2^(m-j+1)}; "
            "v2 = Z(2 -> 1, d); wire v0.out1 -- v1.in0, v1.out0 -- v2.in0; repeat n-1 as V index "
            "j: v0, v2; pairs P of V index m: v1; left P: v0.out1; right P: v2.in0; inputs "
            "v2.in1; outputs v0.out0, v0.out2, v2.out0"
        ),
        "unequal for n = 1 by doubled: doubled, interface: boundary input count 4 != 0",
    ),
]
"""A value that one side declares, where a phase has no value or the family no doubling."""


@pytest.mark.parametrize(("left", "right", "text"), DECLARED)
def test_a_declared_value_put_into_the_other_side(
    left: str, right: str, text: str, tmp_path: Path
) -> None:
    assert answered(left, right, "", tmp_path)[0].startswith(f"decide: {text}")


COPIES = [
    (
        (
            "dim d; count n; s = Z(1 -> 1, d); g = Z(1 -> 1, m); repeat n as B index j: s; "
            "pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        (
            "dim d; count n; s = Z(1 -> 1, d); g = Z(1 -> 1, m); repeat literal 1 as B index "
            "j: s; pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        "",
        "unknown",
    ),
    (
        (
            "count n = 3; v0 = Z(1 -> 2, 2^n) phase{k: k/j}; v1 = X(1 -> 1, 2^n); wire "
            "v0.out1 -- v1.in0; repeat literal 1 as V index j: v0; repeat literal 0 as U "
            "index j: v1; inputs v0.in0; outputs v0.out0, v1.out0"
        ),
        (
            "count n = 3; qv1 = X(1 -> 1, 2^n); qv0 = Z(1 -> 2, 2^n) phase{k: k/j}; wire "
            "qv0.out1 -- qv1.in0; repeat literal 1 as V index j: qv0; repeat literal 0 as U "
            "index j: qv1; inputs qv0.in0; outputs qv0.out0, qv1.out0"
        ),
        "",
        "unknown",
    ),
]
"""A written number of copies that cannot be made: left, right, clause, start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), COPIES)
def test_a_box_without_an_expansion_is_unknown(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


VALUES = [
    (
        (
            "g0 = Z(2 -> 1, d); g1 = F(d); g2 = Z(1 -> 2, d); g3 = Zp(1 -> 1, d) phase{x, y: "
            "d^(j - m - 1)*x*y}; wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- "
            "g3.in0, g3.out0 -- g0.in1"
        ),
        (
            "g0 = Z(2 -> 1, d); g1 = F(d); g2 = Z(1 -> 2, d); g3 = Zp(1 -> 1, d) phase{x, y: "
            "d^(j - m - 1)*x*y}; wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- "
            "g3.in0, g3.out0 -- g0.in1"
        ),
        "",
        "equal by normal_form",
    ),
    (
        "dim e = 3; a = X(in: [d, e], out: [d*e]) phase[d] {4: theta}; b = B(d, e); count n",
        "dim e = 3; a = X(in: [d, e], out: [d*e]) phase[d] {4: theta}; b = B(d, e); count n",
        "",
        "equal by normal_form",
    ),
    (
        (
            "count n; count m; v0 = X(1 -> 2, literal 1); v1 = X(0 -> 1, literal 1); wire "
            "v1.out0 -- v0.in0; repeat n+m as V index j: v0; tree V: v0.in0 <- v0.out0, "
            "v0.out1; outputs v0.out0, v0.out1"
        ),
        (
            "count n; count m; qv1 = X(0 -> 1, literal 1); qv0 = X(1 -> 2, literal 1); wire "
            "qv1.out0 -- qv0.in0; repeat n+m as V index j: qv0; tree V: qv0.in0 <- qv0.out0, "
            "qv0.out1; outputs qv0.out0, qv0.out1"
        ),
        "",
        "equal by normal_form",
    ),
    (
        (
            "dim d; count n; count m; v0 = Zp(1 -> 1, literal 2^n) phase{x, y: "
            "x*y/d^(m-j+1)}; v1 = Zp(2 -> 0, literal 2^n) phase{x, y: d^(j-m-1)*x*y}; v2 = "
            "G(0 -> 1, literal 2^n); v3 = Zp(1 -> 1, literal 2^n) phase{x, y: x*y/2^n}; wire "
            "v0.out0 -- v1.in0; wire v2.out0 -- v3.in0; wire v3.out0 -- v0.in0; repeat n+m "
            "as V index j: v0, v1, v2; inputs v1.in1"
        ),
        (
            "dim d; count n; count m; v0 = Zp(1 -> 1, literal 2^n) phase{x, y: "
            "x*y/d^(m-j+1)}; v1 = Zp(2 -> 0, literal 2^n) phase{x, y: d^(j-m-1)*x*y}; v2 = "
            "G(0 -> 1, literal 2^n); v3 = Zp(1 -> 1, literal 2^n) phase{x, y: x*y/2^n}; wire "
            "v0.out0 -- v1.in0; wire v2.out0 -- v3.in0; wire v3.out0 -- v0.in0; repeat n+m "
            "as V index j: v0, v1, v2; inputs v1.in1"
        ),
        "",
        "equal by doubled",
    ),
    (
        (
            "count m; v0 = Z(2 -> 1, literal 2); v1 = X(1 -> 2, literal 2); v2 = X(0 -> 1, "
            "literal 2) phase{k: k*sqrt(2)}; v3 = X(1 -> 0, literal 2); wire v0.out0 -- "
            "v1.in0; wire v2.out0 -- v0.in0; wire v1.out0 -- v3.in0; repeat m as V: v0, v1; "
            "chain V: v1.out0 -> v0.in0; inputs v0.in1; outputs v1.out1; copy scalar V: a; "
            "scalar 0"
        ),
        (
            "count m; v0 = Z(2 -> 1, literal 2); v1 = X(1 -> 2, literal 2); v2 = X(0 -> 1, "
            "literal 2); v3 = X(1 -> 0, literal 2); wire v0.out0 -- v1.in0; wire v2.out0 -- "
            "v0.in0; wire v1.out0 -- v3.in0; repeat m as V: v0, v1; chain V: v1.out0 -> "
            "v0.in0; inputs v0.in1; outputs v1.out1; copy scalar V: a; scalar 0"
        ),
        "",
        "unknown",
    ),
    (
        (
            "dim d; count n; v0 = Z(1 -> 2, literal 4) phase{k: k*sqrt(2)}; v1 = Z(1 -> 2, "
            "literal 4) phase{k: k^2/d}; wire v0.out1 -- v1.in0; repeat n as A: v0; repeat n "
            "as V: v1; align V with A; chain A: v0.out0 -> v0.in0; inputs v0.in0; outputs "
            "v0.out0, v1.out0, v1.out1; scalar 0"
        ),
        (
            "dim d; count n; v0 = X(1 -> 2, literal 4) phase{k: k*sqrt(2)}; v1 = Z(1 -> 2, "
            "literal 4) phase{k: k^2/d}; wire v0.out1 -- v1.in0; repeat n as A: v0; repeat n "
            "as V: v1; align V with A; chain A: v0.out0 -> v0.in0; inputs v0.in0; outputs "
            "v0.out0, v1.out0, v1.out1; scalar 0"
        ),
        "",
        "unknown",
    ),
    (
        "a = X(1 -> 1, literal 2) phase[d] {3: 1/4}",
        "a = X(1 -> 1, literal 2) phase[d] {1: 1/4}",
        "",
        "unknown",
    ),
    (
        "count n; a = X(1 -> 1, d); repeat n as A: a; inputs a.in0; outputs a.out0",
        "g1 = X(2 -> 1, literal 2) phase{k: k/(n-1)}",
        "",
        "unequal by interface",
    ),
    (
        "a = Z(1 -> 1, d) phase {1: 1/3, 2: theta}",
        (
            "count n, c; v0 = X(1 -> 2, e); v1 = Z(1 -> 1, e); wire v0.out1 -- v1.in0; "
            "repeat 2*n as V index j: v0, v1; repeat c as U in V: v1; inputs v0.in0; outputs "
            "v0.out0, v1.out0; scalar n^n"
        ),
        "",
        "unequal by interface",
    ),
    (
        "a = Z(1 -> 1, literal 4) weight{1: I, 2: -4, 3: -I}",
        (
            "count n = 3; v0 = Ti(2^n); v1 = Z(2 -> 3, 2^n); v2 = Z(1 -> 1, 2^n) phase{k: "
            "a*k} weight{1: I}; wire v1.out0 -- v1.in0; wire v1.out1 -- v1.in1; wire v0.out0 "
            "-- v2.in0; wire v1.out2 -- v0.in0; repeat 2*n as V index j: v0, v1; outputs "
            "v2.out0"
        ),
        "",
        "unequal by interface",
    ),
]
"""Pairs a value route cannot take: left, right, clause and the start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), VALUES)
def test_a_value_route_outside_its_domain_is_no_error(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


EXPORTS = [
    (
        (
            "dim d; count n; v = Z(0 -> 1, d) phase{1: val(w)/4}; repeat w in 2^n as V: v; "
            "outputs v.out0[w]"
        ),
        (
            "dim d; count n; v = Z(0 -> 1, d) phase{1: val(w)/4}; repeat w in 2^n as V: v; "
            "outputs v.out0[w]"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n; v0 = X(0 -> 3, 2*d); v1 = Zp(2 -> 0, 2*d) phase{x, y: "
            "x*y/(j+1)}; wire v0.out1 -- v1.in0, v0.out2 -- v1.in1; repeat n+m as V index j: "
            "v0; pairs P of V index m: v1; left P: v0.out1; right P: v0.out2"
        ),
        (
            "dim d; count n; v0 = X(0 -> 3, 2*d); v1 = Zp(2 -> 0, 2*d) phase{x, y: "
            "x*y/(j+1)}; wire v0.out1 -- v1.in0, v0.out2 -- v1.in1; repeat n+m as V index j: "
            "v0; pairs P of V index m: v1; left P: v0.out1; right P: v0.out2"
        ),
        "",
        "equal",
    ),
    (
        "count d; v0 = Ti(literal 4); repeat d as V index j: v0; inputs v0.in0; outputs v0.out0",
        (
            "count d; qv0 = Ti(literal 4); repeat d as V index j: qv0; inputs qv0.in0; "
            "outputs qv0.out0"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n; s = Z(1 -> 1, d) phase{1: a*j}; g = Z(1 -> 1, m); repeat n as B "
            "index j: s; pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        (
            "dim d; count n; s = Z(1 -> 1, d) phase{1: a*j}; g = Z(1 -> 1, m); repeat n as B "
            "index j: s; pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n; v0 = X(2 -> 1, 2*d); v1 = X(1 -> 2, 2*d) phase{k: k/d}; v2 = "
            "Z(1 -> 1, 2*d); wire v0.out0 -- v1.in0; wire v1.out0 -- v2.in0; repeat n+1 as "
            "V: v0, v1, v2; chain V: v0.in0 -> v2.out0; inputs v0.in0, v0.in1; outputs "
            "v1.out1, v2.out0; scalar 0^n"
        ),
        (
            "dim d; count n; qv0 = X(2 -> 1, 2*d); qv2 = Z(1 -> 1, 2*d); qv1 = X(1 -> 2, "
            "2*d) phase{k: k/d}; wire qv0.out0 -- qv1.in0; wire qv1.out0 -- qv2.in0; repeat "
            "n+1 as V: qv0, qv1, qv2; chain V: qv0.in0 -> qv2.out0; inputs qv0.in0, qv0.in1; "
            "outputs qv1.out1, qv2.out0; scalar 0^n"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n; v = X(0 -> 1, d); repeat w in d^n as V: v; outputs v.out0[w]; "
            "copy scalar V: 1/sqrt(d*n)"
        ),
        (
            "dim d; count n; v = X(0 -> 1, d); repeat w in d^n as V: v; outputs v.out0[w]; "
            "copy scalar V: 1/sqrt(d*n)"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n = 3; v0 = G(1 -> 0, 2); v1 = G(0 -> 1, 2); v2 = X(2 -> 1, 2); "
            "wire v1.out0 -- v0.in0; wire v2.out0 -- v2.in1; repeat n+1 as V index j: v0, "
            "v1; inputs v2.in0; copy scalar V: d; scalar 0"
        ),
        (
            "dim d; count n = 3; v0 = G(1 -> 0, 2); v1 = G(0 -> 1, 2); v2 = X(2 -> 1, 2); "
            "wire v1.out0 -- v0.in0; wire v2.out0 -- v2.in1; repeat n+1 as V index j: v0, "
            "v1; inputs v2.in0; copy scalar V: d; scalar 0"
        ),
        "",
        "equal",
    ),
    (
        (
            "dim d; count n; count m; v0 = Z(0 -> 1, d) phase{k: k/(n-1)} weight{k: k^j}; v1 "
            "= Z(0 -> 0, d) phase{k: k^2*n/(2*d)}; v2 = S(d, d); v3 = Zp(2 -> 0, d) phase{x, "
            "y: x*y/2^n}; wire v2.out1 -- v3.in1; repeat m as V index j: v0, v1, v2; inputs "
            "v2.in0, v3.in0; outputs v0.out0, v2.out0; scalar 1/(d-2)"
        ),
        (
            "dim d; count n; count m; qv0 = Z(0 -> 1, d) phase{k: k/(n-1)} weight{k: k^j}; "
            "qv3 = Zp(2 -> 0, d) phase{x, y: x*y/2^n}; qv1 = Z(0 -> 0, d) phase{k: "
            "k^2*n/(2*d)}; qv2 = S(d, d); wire qv2.out1 -- qv3.in1; repeat m as V index j: "
            "qv0, qv1, qv2; inputs qv2.in0, qv3.in0; outputs qv0.out0, qv2.out0; scalar "
            "1/(d-2)"
        ),
        " for d = 1",
        "equal for d = 1",
    ),
    (
        (
            "dim d; count n; s = Z(1 -> 1, d); g = Z(1 -> 1, m); repeat n as B index j: s; "
            "pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        (
            "dim d; count n; s = Z(1 -> 1, d); g = Z(1 -> 1, m); repeat n as B index j: s; "
            "pairs P of B index m: g; inputs s.in0, g.in0; outputs s.out0, g.out0"
        ),
        " for n >= 1",
        "equal",
    ),
    (
        (
            "count n, b >= 1; v = Z(1 -> 1, 2); repeat l<n, w in b^l as V: v; repeat x<b in "
            "V: v.out0; link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n; inputs v.in0[l,w] "
            "when l=0; outputs v.out0[l,w,x] when l+1=n; scalar sqrt(d)"
        ),
        (
            "count n, b >= 1; v = Z(1 -> 1, 2) phase{}; repeat l<n, w in b^l as V: v; repeat "
            "x<b in V: v.out0; link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n; inputs "
            "v.in0[l,w] when l=0; outputs v.out0[l,w,x] when l+1=n; scalar sqrt(d)"
        ),
        "",
        "equal",
    ),
    (
        (
            "count n, b >= 1; v = Z(1 -> 1, d); repeat l<n, w in b^l as V: v; repeat x<b in "
            "V: v.out0; link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n; inputs v.in0[l,w] "
            "when l=0; outputs v.out0[l,w,x] when l+1=n"
        ),
        (
            "count n, b >= 1; v = Z(1 -> 1, d); repeat l<n, w in b^l as V: v; repeat x<b in "
            "V: v.out0; link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n; inputs v.in0[l,w] "
            "when l=0; outputs v.out0[l,w,x] when l+1=n; copy scalar V: d^(j/2)"
        ),
        "",
        "unequal",
    ),
    (
        (
            "count m; h = Z(0 -> 1, literal 2); t = Z(1 -> 0, literal 2); v = Z(1 -> 1, "
            "literal 2) phase{k: k*j/d}; repeat j<m as V: v; link v.out0[j] -> v.in0[j+1] "
            "when j+1<m; link h.out0 -> v.in0[0] when m>=1; link v.out0[m-1] -> t.in0 when "
            "m>=1; link h.out0 -> t.in0 when m=0; scalar sqrt(2)^n"
        ),
        (
            "count m; h = Z(0 -> 1, literal 2); t = Z(1 -> 0, literal 2); v = Z(1 -> 1, "
            "literal 2) phase{k: k*j/d}; repeat j<m as V: v; link v.out0[j] -> v.in0[j+1] "
            "when j+1<m; link h.out0 -> v.in0[0] when m>=1; link v.out0[m-1] -> t.in0 when "
            "m>=1; link h.out0 -> t.in0 when m=0; scalar 1/sqrt(n)"
        ),
        "",
        "unequal",
    ),
    (
        (
            "count n, b >= 1; v = Z(1 -> 1, literal 3); repeat l<n, w in b^l as V: v; repeat "
            "x<b in V: v.out0; link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n; inputs "
            "v.in0[l,w] when l=0; outputs v.out0[l,w,x] when l+1=n; scalar sqrt(d-2)"
        ),
        (
            "dim d = 3; count n, l; a = Z(0 -> 3, d); f = F(d); wire a.out1 -- f.in0, a.out2 "
            "-- f.out0; outputs a.out0; repeat l as L: a, f; repeat n + 1 as B index j in L: "
            "a; pairs Q of B index m in L: f; copy scalar B: 3^j; copy scalar Q: 2^(j + m); "
            "left Q: a.out1; right Q: a.out2; scalar a"
        ),
        "",
        "unequal",
    ),
]
"""Pairs an export route cannot take: left, right, clause and the start of the answer."""


@pytest.mark.parametrize(("left", "right", "clause", "head"), EXPORTS)
def test_an_export_route_outside_its_domain_is_a_refusal(
    left: str, right: str, clause: str, head: str, tmp_path: Path
) -> None:
    said_ = answered(left, right, clause, tmp_path)[0]
    assert said_.startswith(f"decide: {head}"), said_


TREE = """dim d
count n, m
v = Z(1 -> 2, d) phase{{1: ({i} + 2*{j} + 1)/7}}
w = X(0 -> 1, d)
repeat n as V: v
tree V: v.in0 <- v.out0, v.out1 level {i} position {j}
repeat m as W: w
inputs v.in0
outputs v.out0, v.out1, w.out0
"""
ROW = """dim d
count n, m
v = Z(0 -> 1, d) phase{{1: ({i} + 1)/5}}
w = X(0 -> 1, d) phase{{1: ({j} + 1)/7}}
repeat n as V index {i}: v
repeat m as W index {j}: w
outputs v.out0, w.out0
"""


@pytest.mark.parametrize("text", [TREE, ROW])
@pytest.mark.parametrize(("i", "j"), [("m", "b"), ("a", "m"), ("n", "m"), ("n", "b"), ("a", "n")])
def test_a_level_position_or_listed_index_with_the_name_of_a_count_is_another_name(
    text: str, i: str, j: str
) -> None:
    """The program and the listing with the clash have the values of names of their own."""
    plain = parse_dsl(text.format(i="a", j="b"))
    listed = re.sub(r"\b[ab]\b", lambda m: {"a": i, "b": j}[m[0]], render_graph(plain))
    for clash in (parse_dsl(text.format(i=i, j=j)), parse_listing(listed)):
        for n, m in ((0, 1), (1, 2), (2, 1)):
            at = {"n": n, "m": m, "d": 2}
            left, right = (np.asarray(contract(instantiate(x, at)).tensor) for x in (clash, plain))
            assert left.shape == right.shape and np.allclose(left, right)


SCALED = (
    "dim d; count n; v = Z(0 -> 3, d); p = Zp(2 -> 0, d) phase{{x, y: x*y*{0}/d}}; "
    "wire v.out1 -- p.in0, v.out2 -- p.in1; repeat 1 as V index j: v; pairs P of V index {0}: p; "
    "left P: v.out1; right P: v.out2; outputs v.out0; scalar n/(n+{1})"
)


def test_an_index_with_the_name_of_a_symbol_of_the_scalar_is_another_name(tmp_path: Path) -> None:
    decided, verified, _ = said(SCALED.format("m", "m"), SCALED.format("mm", "mm"), "", tmp_path)
    assert decided.startswith("decide: unequal")
    assert "verify: verified: the diagrams differ at" in verified, verified
    clash, plain = (parse_dsl(SCALED.format(i, "m").replace("; ", "\n")) for i in ("m", "i"))
    for listed in (clash, parse_listing(re.sub(r"\bi\b", "m", render_graph(plain)))):
        values = [
            np.asarray(contract(instantiate(x, {"n": 1, "m": 2, "d": 2})).tensor)
            for x in (listed, plain)
        ]
        assert np.allclose(values[0], values[1])


def closed(count: str, phase: str) -> str:
    """Two chains that close each other."""
    return (
        f"count n, m; u = Z(1 -> 1, literal 2) phase{{1: 1/8}}; w = Z(1 -> 1, literal 2) "
        f"phase{{1: {phase}}}; repeat n as A: u; repeat {count} as B: w; wire u.out0 -- w.in0, "
        "w.out0 -- u.in0; chain A: u.out0 -> u.in0; chain B: w.out0 -> w.in0"
    )


IN_A_BOX = (
    "count n, m; u = Z(1 -> 1, literal 2) phase{1: 1/8}; w = Z(1 -> 1, literal 2) phase{1: 1/5}; "
    "wire u.out0 -- w.in0, w.out0 -- u.in0; repeat m as O: u, w; repeat n as A in O: u; "
    "repeat n as B in O: w; chain A: u.out0 -> u.in0; chain B: w.out0 -> w.in0"
)


def closed_value(text: str, order: str, at: dict[str, int]) -> complex:
    """The number of a closed diagram with its counts put in by ``order``."""
    diagram = parse_dsl(text)
    for name in order:
        if any(name in b.multiplicity.free_symbols for b in diagram.bang_boxes.values()):
            diagram = instantiate_symbol(diagram, name, at[name])
    assert not [issue for issue in validate(diagram).issues if not issue.deferred]
    return complex(np.asarray(contract(diagram).tensor).reshape(-1)[0])


@pytest.mark.parametrize("order", ["nm", "mn"])
@pytest.mark.parametrize("n", [0, 1, 2])
@pytest.mark.parametrize("m", [0, 1, 2])
def test_chains_that_close_each_other(order: str, n: int, m: int) -> None:
    """A closed wire of dimension d counts d."""
    at = {"n": n, "m": m}
    turns = np.exp(2j * np.pi * (n / 8 + m / 5))
    assert np.isclose(closed_value(closed("m", "1/5"), order, at), 1 + turns)
    ring = 1 + np.exp(2j * np.pi * n * (1 / 8 + 1 / 5))
    assert np.isclose(closed_value(IN_A_BOX, order, at), ring**m)


def test_a_closed_wire_in_the_answers(tmp_path: Path) -> None:
    two = closed("n", "1/5")
    for right, clause, head in (
        (two, "", "equal"),
        (two, " for n = 0", "equal for n = 0"),
        ("scalar 2", " for n = 0", "equal for n = 0"),
        ("scalar 3", " for n = 0", "unequal for n = 0"),
        (closed("n", "1/6"), "", "unequal by"),
    ):
        assert said(two, right, clause, tmp_path)[0].startswith(f"decide: {head}")


CYCLIC = (
    "count n; u = Z(1 -> 1, literal 2) phase{{1: {}}}; repeat n as A: u; "
    "wire u.out0 -- u.in0; chain A: u.out0 -> u.in0 cyclic"
)
CYCLIC_TWO = (
    "count n; u = Z(1 -> 1, literal 2) phase{1: 1/8}; w = Z(1 -> 1, literal 2) phase{1: 1/8}; "
    "wire u.out0 -- w.in0, w.out0 -- u.in0; repeat n as A: u, w; chain A: w.out0 -> u.in0 cyclic"
)
"""A chain closed by its own statement, with one node a copy and with two."""


def test_a_cyclic_chain_of_no_copies_is_one(tmp_path: Path) -> None:
    """The number 1 in the expansion and the answers; two chains that close each other give 2."""
    ring = closed("n", "0")
    for n in range(4):
        turned = 1 + np.exp(2j * np.pi * n / 8)
        assert np.isclose(closed_value(CYCLIC.format("1/8"), "n", {"n": n}), turned if n else 1)
        assert np.isclose(closed_value(ring, "n", {"n": n}), turned)
    one = CYCLIC.format("1/8")
    for left, right, clause, head in (
        (one, "scalar 1", " for n = 0", "equal for n = 0"),
        (one, "scalar 2", " for n = 0", "unequal for n = 0"),
        (one, ring, " for n = 0", "unequal for n = 0"),
        (one, ring, "", "unequal by"),
        (ring, one, "", "unequal by"),
        (CYCLIC_TWO, CYCLIC.format("1/4"), "", "equal by"),
        (CYCLIC_TWO, closed("n", "1/8"), "", "unequal by"),
    ):
        text = answered(left, right, clause, tmp_path)[0]
        assert text.startswith(f"decide: {head}"), (left, right, clause, text)
    for left, right in ((one, ring), (CYCLIC_TWO, closed("n", "1/8"))):
        found = decide_equal(parse_dsl(left), parse_dsl(right), restrict="n >= 1")
        assert not found.claims_unequal, found.reason


LEFT_OVER = [
    (
        (
            "dim d; count n, l; a = Z(0 -> 3, d); f = F(d); wire a.out1 -- f.in0, a.out2 -- "
            "f.out0; outputs a.out0; repeat l as L: a, f; repeat n + 1 as B index j in L: a; "
            "pairs Q of B index m in L: f; copy scalar B: 3^j; copy scalar Q: 2^(j + m); left Q: "
            "a.out1; right Q: a.out2"
        ),
        (
            "dim d; count n, l; a = Z(0 -> 3, d); f = F(d); wire a.out1 -- f.in0, a.out2 -- "
            "f.out0; outputs a.out0; repeat l as L: a, f; repeat n + 1 as B index j in L: a; "
            "pairs Q of B index mm in L: f; copy scalar B: 3^j; copy scalar Q: 2^(j + mm); left "
            "Q: a.out1; right Q: a.out2"
        ),
        "",
    ),
    (
        (
            "dim e; count n, c; v0 = Z(0 -> 3, e) phase{1: 1/3}; v1 = Zp(1 -> 1, e) phase{x, "
            "y: x*y/(j+1)}; v2 = Z(2 -> 1, e) phase{1: j/n}; wire v0.out1 -- v1.in0, v1.out0 -- "
            "v2.in0; repeat c as V index j: v0, v2; pairs P of V index m: v1; left P: v0.out1; "
            "right P: v2.in0; inputs v2.in1; outputs v0.out0, v0.out2, v2.out0"
        ),
        (
            "dim d; v0 = Z(1 -> 2, literal 3); v1 = Z(1 -> 1, literal 3) weight{k: 1/(j+1)}; "
            "repeat 0 as V index j: v0, v1; repeat 1 as U index i in V: v1; chain V: v0.out0 -> "
            "v0.in0; inputs v0.in0, v1.in0; outputs v0.out0, v0.out1, v1.out0; scalar sqrt(d-2)"
        ),
        " for n = 2",
    ),
    (
        (
            "count n; h = Z(1 -> 1); v = Z(1 -> 1); repeat w in 2^n as H: h; repeat w in 2^n, x "
            "in 2^n as V: v; repeat x in 2^n in H: h.out0; link h.out0[w,x] -> v.in0[w,x]; inputs"
            " h.in0[w]; outputs v.out0[w,x]"
        ),
        (
            "count n; h = Z(1 -> 1); v = Z(1 -> 1) phase{}; repeat w in 2^n as H: h; repeat w in "
            "2^n, x in 2^n as V: v; repeat x in 2^n in H: h.out0; link h.out0[w,x] -> v.in0[w,x];"
            " inputs h.in0[w]; outputs v.out0[w,x]"
        ),
        "",
    ),
    (
        (
            "dim d; count m; v0 = B(literal 4, literal 4); v1 = X(1 -> 3, literal 4); wire "
            "v1.out1 -- v0.in1; wire v1.out2 -- v0.in0; repeat m as V index j: v0, v1; inputs "
            "v1.in0; outputs v0.out0, v1.out0; copy scalar V: exp(2*pi*I*j/d)"
        ),
        (
            "dim d; count m; qv1 = X(1 -> 3, literal 4); qv0 = B(literal 4, literal 4); wire "
            "qv1.out1 -- qv0.in1; wire qv1.out2 -- qv0.in0; repeat m as V index jj: qv0, qv1; "
            "inputs qv1.in0; outputs qv0.out0, qv1.out0; copy scalar V: exp(2*pi*I*jj/d)"
        ),
        "",
    ),
    (
        "count n = 1; a = Z(0 -> 2, d); box p x n ports a.out0",
        "count n = 1; a = Z(0 -> 2, d); box p x n ports a.out0; scalar sqrt(n)",
        "",
    ),
]
"""A pair box over two indices, a number of copies that removes a box with a written number, a part
over fewer indices than its box, a delta of a residue, the root of 0."""


@pytest.mark.parametrize(("left", "right", "clause"), LEFT_OVER)
def test_the_left_over_pairs_are_answered(
    left: str, right: str, clause: str, tmp_path: Path
) -> None:
    text = answered(left, right, clause, tmp_path)[0]
    assert re.match(r"decide: (equal|unequal|unknown|not equal)", text), text


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (
            "count n; a = Z(1 -> 1, literal 2); repeat n: a; inputs a.in0; outputs a.out0",
            "count n; a = Z(1 -> 1, literal 2); repeat n+1: a; inputs a.in0; outputs a.out0",
        ),
        (
            "count n; a = Z(1 -> 1, d) phase{k: b*k}; repeat n: a; inputs a.in0; outputs a.out0",
            "count n; a = Z(2 -> 1, d); repeat n: a; inputs a.in0, a.in1; outputs a.out0",
        ),
    ],
)
def test_boundaries_that_differ_are_verified_where_no_value_is(
    left: str, right: str, tmp_path: Path
) -> None:
    text = answered(left, right, " for n = 30", tmp_path)
    assert text[0].startswith("decide: unequal for n = 30 by interface"), text[0]
    assert "verified: the boundaries of the diagrams differ" in text[1], text[1]


REVERSED = [
    (
        "count n; v = Z(1 -> 1, d) phase{k: k*j/d}; u = Z(1 -> 1, d) phase{1: j/4}; "
        "repeat j<n as V: v; repeat j<n as U: u; link v.out0[j] -> u.in0[n-1-j]; "
        "inputs v.in0[j]; outputs u.out0[j]"
    ),
    (
        "count n; v = Z(1 -> 1, literal 2) phase{k: k/d}; u = X(1 -> 1, literal 2) "
        "phase{k: k*j/d}; repeat j<n as V: v; repeat j<n as U: u; "
        "link v.out0[j] -> u.in0[n-1-j]; inputs v.in0[j]; outputs u.out0[j]; scalar a"
    ),
]
"""Copies linked in the reverse order, a phase over the index of one of them."""


@pytest.mark.parametrize("text", REVERSED)
def test_a_phase_over_a_reversed_index_is_read(text: str) -> None:
    left, same = parse_dsl(text), parse_dsl(text.replace("link v", "link  v"))
    assert decide_equal(left, same).verdict is EqualityVerdict.EQUAL
    altered = parse_dsl(text.replace("1: j/4", "1: (n-1-j)/4").replace("k: k/d", "k: -k/d"))
    for pair in ((left, altered), (altered, left)):
        assert decide_equal(*pair).verdict is not EqualityVerdict.EQUAL


def test_a_dimension_too_small_for_a_phase_is_passed_over() -> None:
    text = (
        "dim d; count n; h = X(0 -> 1, d); t = Z(1 -> 0, d); v = Z(1 -> 2, d) phase{1: 1/2^j}; "
        "repeat j<n+1 as V: v; link v.out0[j] -> v.in0[j+1] when j+1<n+1; "
        "link h.out0 -> v.in0[0]; link v.out0[n] -> t.in0; outputs v.out1[j]"
    )
    pair = parse_dsl(text), parse_dsl(text.replace("phase{1", "phase{4"))
    assert decide_equal(*pair).verdict is EqualityVerdict.UNKNOWN


@pytest.mark.parametrize("swap", [False, True])
def test_a_written_count_without_a_diagram_is_unknown(swap: bool, tmp_path: Path) -> None:
    free = "count n; v = X(1 -> 1, 2); repeat 2*n as V index j: v; inputs v.in0; outputs v.out0"
    one = "v = X(1 -> 1, 2) phase{k: k/j}; repeat 1 as V index j: v; inputs v.in0; outputs v.out0"
    said_ = answered(*((one, free) if swap else (free, one)), "", tmp_path)[0]
    assert said_.startswith("decide: unknown"), said_
    assert "the phase k/j is undefined at j = 0" in said_, said_


def test_a_closed_form_of_too_many_terms_is_left_with_the_reason() -> None:
    text = (
        "count n; v = Z(0 -> 1, literal 2) phase{k: SIGNk*val(w)/d}; repeat w in 3^n as V: v; "
        "outputs v.out0[w]"
    )
    session = Session()
    run(session, f"define @r = {text.replace('SIGN', '-')}")
    run(session, f"load {text.replace('SIGN', '')}")
    decided = format_outcome(run(session, "decide against @r for n = 3"))
    assert decided.startswith("decide: unknown for n = 3")
    assert "the closed form is a sum of up to 2541865828329 terms, above the bound" in decided


def test_the_integer_roots_of_a_long_expression_in_many_atoms_are_not_sought() -> None:
    d = sp.Symbol("d", integer=True, positive=True)
    xs = sp.symbols("x0:60")
    short = sp.expand((d - 3) * sum(xs[:5]))
    assert _integer_roots(short, d) == [3]
    assert _integer_roots(sp.expand((d - 3) * sum(xs)), d) == []
    assert _integer_roots(sp.expand((d - 3) * (d + xs[0]) ** 30), d) == [3]
