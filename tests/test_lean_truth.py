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

"""The elimination of a path sum over boundary variables read as truth tables
(PathSumTruth.lean), and the choice of a table instead of per-term substitution."""

from __future__ import annotations

import os
from fractions import Fraction

import pytest

from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_pathsum as P

HALF = Fraction(1, 2)

# x0 xor x1 = 0, as the sum over y of (-1)**(y * (x0 + x1)), written over the two free
# boundary variables 0, 1 and one eliminated variable 2.
RAW = PathSum((0, 1), set(), PhasePoly(), Cyclo.rational(1))
RAW.path = {2}
RAW.phase.add(frozenset({2, 0}), HALF)
RAW.phase.add(frozenset({2, 1}), HALF)
GOAL = [frozenset({frozenset({0}), frozenset({1})})]

LEAN_SOURCE = """import ArchytasZX.PathSumTruth
open ArchytasZX ArchytasZX.PSem

def U : RenT := .node (.node .leaf 0 {root0} 1 .leaf) 1 10 1 (.node .leaf 2 0 2 .leaf)
def s : Data := {{ path := [2], phase := [([2, 0], 1), ([2, 1], 1)], cons := [], rows := [] }}
def s1 : MS := ⟨[], [], [[(0, 6)]], []⟩
def L : List (List MStep × MS) := [([.dual 0], s1)]
def C : List F2 := [[[0], [1]]]

theorem t : truthOK 2 15 [0, 1] [2] U L [] C s = true := by decide +kernel
"""


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


def test_a_boundary_xor_is_found_as_one_dual_step() -> None:
    t = P._truth(RAW, GOAL, [frozenset({0, 1})])
    assert t is not None
    assert t.path == [2] and t.free == [0, 1] and t.unk == [2]
    assert t.pairs == 1 and t.blocks == [([".dual 0"], P._MaskSum([], {}, [{0: 6}], []))]
    assert t.target == [] and t.cons == [[[0], [1]]]


def test_a_coefficient_other_than_half_has_no_table() -> None:
    raw = PathSum((0, 1), set(), PhasePoly(), Cyclo.rational(1))
    raw.path = {2}
    raw.phase.add(frozenset({2, 0}), Fraction(1, 4))
    raw.phase.add(frozenset({2, 1}), Fraction(1, 4))
    assert P._truth(raw, GOAL, [frozenset({0, 1})]) is None


def test_no_free_variables_joins_a_table() -> None:
    assert P._truth(RAW, GOAL, []) is None


@needs_lean
def test_lean_checks_the_table_and_refuses_a_wrong_mask(tmp_path: object) -> None:
    ok, output = L.check(LEAN_SOURCE.format(root0=12), f"{tmp_path}/truth.lean")
    assert ok, output
    ok, _ = L.check(LEAN_SOURCE.format(root0=13), f"{tmp_path}/truth_wrong.lean")
    assert not ok
