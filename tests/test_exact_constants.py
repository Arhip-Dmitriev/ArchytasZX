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

"""Phases a small rational apart stay apart: constants, the kernel's contraction, path sums,
decide and induction, with the residue check off."""

from __future__ import annotations

from fractions import Fraction

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import Cyclo, constant, equal_constants, exact, point_value
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.bangbox import Mult
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.decision_check import suspended
from archytaszx.semantics.induction import Verdict, prove_by_induction
from archytaszx.semantics.pathsum_diagram import _root_square, compare_path_sums

PAIRS = [
    (sp.Rational(1, 7), sp.Rational(1, 10**10)),
    (sp.Rational(1, 3), sp.Rational(1, 10**8)),
    (sp.Rational(1, 2), sp.Rational(1, 2**40)),
    (sp.Rational(1, 7), sp.Rational(1, 10**25)),
]

PROVED = (Verdict.PROVED_INDUCTION, Verdict.PROVED_UNIFORM)


def _phases(d: int, *turns: sp.Rational, boxed: bool = False) -> Diagram:
    """Z spiders in a row, each with its phase at 1; with ``boxed``, n closed loops beside."""
    out, dim, last = Diagram(), Dim.concrete(d), None
    for t in turns:
        node = out.add_node(Z_SPIDER, [dim], [dim], PhaseVector(dim, {1: Phase(t)}))
        if last is None:
            out.set_boundary_inputs([PortRef(node, Direction.INPUT, 0)])
        else:
            out.add_wire(PortRef(last, Direction.OUTPUT, 0), PortRef(node, Direction.INPUT, 0))
        last = node
    assert last is not None
    out.set_boundary_outputs([PortRef(last, Direction.OUTPUT, 0)])
    if boxed:
        a, b = out.add_node(Z_SPIDER, [], [dim]), out.add_node(Z_SPIDER, [dim], [])
        out.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        out.add_bang_box(Mult.symbol("n"), node_scope=frozenset({a, b}))
    return out


@pytest.mark.parametrize(("base", "gap"), PAIRS)
def test_rationals_are_not_rounded(base: sp.Rational, gap: sp.Rational) -> None:
    t = base + gap
    assert exact(t) == t
    assert point_value(t) == t
    value, half_powers = constant(sp.exp(2 * sp.pi * sp.I * t))
    assert half_powers == 0
    assert value == Cyclo.root(Fraction(int(t.p), int(t.q)))
    turn = 2 * sp.pi * sp.I
    assert not equal_constants(sp.exp(turn * t), sp.exp(turn * base))


def test_recognised_forms_are_equal() -> None:
    root = sp.sqrt(3 + 2 * sp.sqrt(2))
    assert equal_constants(root, 1 + sp.sqrt(2))
    near = sp.sqrt(2) + sp.Rational(1, 10**20)
    assert sp.expand(exact(near) - near) == 0


def test_square_and_argument_are_exact() -> None:
    assert _root_square(sp.I / 2 + sp.Rational(1, 2)) == (Fraction(1, 2), Fraction(1, 8))
    off = sp.Rational(1, 2) + sp.I * (sp.Rational(1, 2) + sp.Rational(1, 10**20))
    square, turn = _root_square(off)
    assert turn is None
    assert square == Fraction(1, 4) + (Fraction(1, 2) + Fraction(1, 10**20)) ** 2


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(("base", "gap"), PAIRS)
def test_close_phases_are_not_equal(base: sp.Rational, gap: sp.Rational, d: int) -> None:
    one, other, split = (_phases(d, *t) for t in ((base,), (base + gap,), (base, gap)))
    with suspended():
        for left, right in ((one, other), (other, one), (split, one), (one, split)):
            with pytest.raises(kernel.KernelError):
                kernel.contraction(left, right)
            assert compare_path_sums(left, right).status == "unequal"
            assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
        assert decide_equal(split, other).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(("base", "gap"), PAIRS)
def test_induction_on_close_phases(base: sp.Rational, gap: sp.Rational, d: int) -> None:
    left = _phases(d, base, boxed=True)
    with suspended():
        for turns in ((base + gap,), (base, gap)):
            result = prove_by_induction(left, _phases(d, *turns, boxed=True))
            assert result.verdict not in PROVED


def _parallel(d: int, turns: sp.Rational) -> Diagram:
    """n parallel wires, each with a Z spider of phase ``turns`` at 1."""
    out, dim = Diagram(), Dim.concrete(d)
    node = out.add_node(Z_SPIDER, [dim], [dim], PhaseVector(dim, {1: Phase(turns)}))
    out.set_boundary_inputs([PortRef(node, Direction.INPUT, 0)])
    out.set_boundary_outputs([PortRef(node, Direction.OUTPUT, 0)])
    out.add_bang_box(Mult.symbol("n"), node_scope=frozenset({node}))
    return out


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(("base", "gap"), PAIRS)
def test_induction_step_on_close_phases(base: sp.Rational, gap: sp.Rational, d: int) -> None:
    left, right = _parallel(d, base), _parallel(d, base + gap)
    with suspended():
        assert prove_by_induction(left, left.copy()).verdict in PROVED
        assert prove_by_induction(left, right).verdict not in PROVED
