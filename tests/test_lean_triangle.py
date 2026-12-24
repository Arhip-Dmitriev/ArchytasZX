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

"""Path-sum network exports of the qubit triangle and its inverse: their fragments, the
[Indicator] step on their constraints, and linear phase rules written as expressions."""

from __future__ import annotations

import os
import re
from fractions import Fraction

import pytest

from archytaszx.algebra.pathsum import (
    Cyclo,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    reduce,
    zero_indicators,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_pathsum import _shared_order, export_net
from archytaszx.semantics.pathsum_diagram import from_diagram

PAIR = """t = T(literal 2)
u = {kind}(literal 2)
wire t.out0 -- u.in0
inputs t.in0
outputs u.out0"""
WIRE = "z = Z(1 -> 1, literal 2)"
SIGN = """z = Z(2 -> 1, literal 2)
t = T(literal 2)
p = Z(1 -> 1, literal 2) phase {k: k/2}
u = T(literal 2)
w = Z(1 -> 0, literal 2) phase {k: k/4}
wire z.out0 -- t.in0
wire t.out0 -- p.in0
wire p.out0 -- u.in0
wire u.out0 -- z.in1
inputs z.in0, w.in0"""
SIGNED = """z = Z(1 -> 0, literal 2) phase {k: k/%d}
w = Z(1 -> 0, literal 2) phase {k: k/%d}
inputs z.in0, w.in0"""
SHIFT = "s = X(1 -> 1, literal 4096) phase {k: -k/4096}"


def _pair(kind: str = "Ti") -> tuple[Diagram, Diagram]:
    return parse_dsl(PAIR.format(kind=kind)), parse_dsl(WIRE)


def _right_phases(source: str, turns: tuple[int, int]) -> str:
    """The export of :data:`SIGN` with ``turns``, in quarters, for the two phases (2, 1) of its
    right side, in the phase table and in the fragments."""
    head, mark, tail = source.partition("def ownR ")
    for x, (old, new) in enumerate(zip((2, 1), turns)):
        row = f"  | {x + 3} => fun v => (([0, %d]"
        assert row % old in head and f"[([{x}], {old})] ([0, {old}]" in tail
        head = head.replace(row % old, row % new)
        tail = tail.replace(f"[([{x}], {old})] ([0, {old}]", f"[([{x}], {new})] ([0, {new}]")
        tail = tail.replace(f"[([{x}], {old})]", f"[([{x}], {new})]")
    return head + mark + tail


def _main_lines(source: str) -> range:
    """The line numbers of the theorem ``main``."""
    lines = source.splitlines()
    start = lines.index("theorem main : Equal E (1) NL (1) NR := by") + 1
    return range(start, lines.index("", start) + 1)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


def test_a_triangle_and_its_inverse_cancel_by_one_indicator_step() -> None:
    source = export_net(*_pair(), diagrams=True)
    assert "exact t_frag E σ ownL " in source and "exact ti_frag E σ ownL " in source
    assert source.count(".indic") == 1
    assert kernel.diagram_level(source)


def test_two_triangles_are_refused_as_a_wire() -> None:
    with pytest.raises(PathSumUnsupported):
        export_net(*_pair("T"))


def test_the_indicator_sign_is_a_phase_only_in_a_scope_with_signs() -> None:
    """T, Z(1/2), T in a loop on a wire x is (-1)^x: an atom of base -1, or the phase x / 2."""
    raw = from_diagram(parse_dsl(SIGN), w_nodes=True, triangles=True)
    assert isinstance(raw, PathSum)
    with zero_indicators():
        atom = reduce(raw)
    with zero_indicators(signs=True):
        sign = reduce(raw)
    x = frozenset({0})
    assert len(atom.amps) == 1 and x not in atom.phase.terms
    assert not sign.amps and not sign.path and sign.phase.terms[x] == Fraction(1, 2)


def test_a_sign_exports_and_a_wrong_sign_is_refused() -> None:
    left = parse_dsl(SIGN)
    source = export_net(left, parse_dsl(SIGNED % (2, 4)), diagrams=True)
    assert ".indic" in source and kernel.diagram_level(source)
    for wrong in ((1, 4), (4, 2), (2, 2)):
        with pytest.raises(PathSumUnsupported):
            export_net(left, parse_dsl(SIGNED % wrong), diagrams=True)


def test_two_sides_share_their_pivots() -> None:
    """Pivots 0 then 1 leave x0 x1 + x2 unsolved on one side only; 1 then 0 solves both."""

    def side(*rows: tuple[tuple[int, ...], ...]) -> PathSum:
        constraints = [frozenset(map(frozenset, row)) for row in rows]
        return PathSum((0, 1, 2), set(), PhasePoly(), Cyclo.rational(1), constraints=constraints)

    left = side(((1,), ()), ((0, 1), (2,)))
    assert _shared_order(left, side(((1,), ()), ((0,), (2,)))) == [1, 0]
    assert _shared_order(left, side(((1,), ()), ((0,), (2,), ()))) is None


def test_a_linear_phase_rule_is_read_without_its_table() -> None:
    """-k / 4096 over the digits of k is -2^j / 4096 at digit j, and the export's phase vector is
    an expression."""
    d = parse_dsl(SHIFT)
    raw = from_diagram(d)
    assert isinstance(raw, PathSum)
    singles = sorted(c for m, c in raw.phase.terms.items() if len(m) == 1)
    assert singles == sorted(Fraction(-(1 << j), 4096) % 1 for j in range(12))
    source = export_net(d, d)
    assert "phOK_of_expr" in source and "].getD v 0" not in source


def test_a_wide_phase_rule_exports_only_when_linear() -> None:
    wide = SHIFT.replace("4096", str(1 << 20))
    linear, square = parse_dsl(wide), parse_dsl(wide.replace("-k/", "k**2/"))
    assert kernel._wide_rule(parse_dsl(SHIFT)) is None
    assert kernel._wide_rule(linear) is True and kernel._wide_rule(square) is False
    source = kernel._concrete_sides(linear, linear, "n = 20")
    assert source is not None and "phOK_of_expr" in source
    assert kernel._concrete_sides(square, square, "n = 20") is None


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_checks_the_triangle_pair_and_rejects_another_step(tmp_path: object) -> None:
    source = export_net(*_pair(), diagrams=True)
    ok, output = L.check(source, f"{tmp_path}/tri.lean")
    assert ok, output
    ok, _output = L.check(source.replace(".indic", ".hhCons"), f"{tmp_path}/tribad.lean")
    assert not ok


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_checks_the_sign_and_rejects_wrong_ones(tmp_path: object) -> None:
    source = export_net(parse_dsl(SIGN), parse_dsl(SIGNED % (2, 4)), diagrams=True)
    ok, output = L.check(source, f"{tmp_path}/sign.lean")
    assert ok, output
    for wrong in ((0, 1), (1, 2)):
        bad = _right_phases(source, wrong)
        ok, output = L.check(bad, f"{tmp_path}/signbad.lean")
        assert not ok
        assert {int(x) for x in re.findall(r"signbad\.lean:(\d+):\d+: error", output)} <= set(
            _main_lines(bad)
        ), output
