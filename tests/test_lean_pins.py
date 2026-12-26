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

"""Path-sum network exports with the pins of a side in one table, and the limits of the
normaliser's searches."""

from __future__ import annotations

import itertools
import os
from fractions import Fraction

import pytest

from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly, reduce
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_sym
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_pathsum as P

_PHASE = "Z(1 -> 1, literal 2) phase {1: 1/8}"
LEFT = f"a = {_PHASE}; b = {_PHASE}; wire a.out0 -- b.in0"
RIGHT = "a = Z(1 -> 1, literal 2) phase {1: 1/4}"


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


def _source() -> str:
    """The export of LEFT = RIGHT with every pin in a table and every diagram bridged."""
    saved = P.PIN_TABLE, P.BRIDGE_WIRES
    P.PIN_TABLE, P.BRIDGE_WIRES = 0, 1
    try:
        return P.export_net(parse_dsl(LEFT), parse_dsl(RIGHT), "pins", diagrams=True)
    finally:
        P.PIN_TABLE, P.BRIDGE_WIRES = saved


def test_pins_are_substituted_from_one_table() -> None:
    source = _source()
    assert "def pinsL : RenT := (.node " in source and "pins_sound 8 _ pinsL " in source
    assert "theorem DL_bd : DBridge.bridgeD " in source
    assert ".pin [[" not in source and kernel.diagram_level(source)


def test_a_pin_table_holds_the_root_and_depth_of_each_chain() -> None:
    assert P._pin_table([(7, 5), (5, 1), (9, 2)]) == (
        "(.node (.node .leaf 5 1 1 .leaf) 7 1 2 (.node .leaf 9 2 1 .leaf))"
    )


def _batch_source() -> str:
    """The export of a chain of Hadamards against itself, summed in rounds."""
    names = ["h0", "h1", "a", "b", "h2", "h3", "h4", "h5"]
    chain = "; ".join(
        f"{n} = F(literal 2)" if n[0] == "h" else f"{n} = Z(1 -> 1, literal 2)" for n in names
    )
    wires = "; ".join(f"wire {n}.out0 -- {k}.in0" for n, k in itertools.pairwise(names))
    saved = P.BATCH_MIN, P.BATCH_NEXT, P.PIN_TABLE
    P.BATCH_MIN = P.BATCH_NEXT = 1
    P.PIN_TABLE = 0
    try:
        diagram = parse_dsl(f"{chain}; {wires}")
        return P.export_net(diagram, parse_dsl("a = Z(1 -> 1, literal 2)"), "batch", diagrams=True)
    finally:
        P.BATCH_MIN, P.BATCH_NEXT, P.PIN_TABLE = saved


def test_a_round_sums_the_half_coefficient_variables_together() -> None:
    half = Fraction(1, 2)
    raw = PathSum((0,), set(), PhasePoly(), Cyclo.rational(1))
    raw.path = {1, 2, 3, 4}
    for y, z, w in ((1, 0, 2), (3, 2, 4)):
        raw.phase.add(frozenset({y, z}), half)
        raw.phase.add(frozenset({y, w}), half)
    saved = P.BATCH_MIN
    P.BATCH_MIN = 2
    try:
        rounds, out = P._batch(raw)
    finally:
        P.BATCH_MIN = saved
    assert rounds == [([1, 3], [(2, 0), (4, 2)])]
    assert not out.path and not out.phase.terms and out.sqrt2 == raw.sqrt2 + 4
    assert P._batch(raw)[0] == []


def test_a_wide_phase_node_is_checked_by_the_table_transform() -> None:
    wide = "a = Z(1 -> 1, literal 64) phase {3: 1/2, 5: 1/4}"
    source = P.export_net(parse_dsl(wide), parse_dsl(wide), "wide", diagrams=True)
    assert "tableOK_of_tab" in source and kernel.diagram_level(source)


def test_the_second_step_search_ends_at_the_step_limit() -> None:
    bit = lean_sym.BIT
    t = lean_sym._ONE_EX[0]
    deltas = tuple((bit, (((2 * i, 2 * i + 1), 1), ((2 * i + 20,), 1))) for i in range(12))
    ranges = [(k, bit) for k in range(40)]
    steps: list[object] = []
    lean_sym._dg_free((), ranges, [(t[0], t[1], deltas, t[3])], steps)  # type: ignore[arg-type]
    assert lean_sym.DG_MAX_STEPS < len(steps) < 2 * lean_sym.DG_MAX_STEPS


@needs_lean
def test_lean_checks_the_pin_table_and_refuses_a_wrong_root(tmp_path: object) -> None:
    source = _source()
    ok, output = L.check(source, f"{tmp_path}/pins.lean")
    assert ok, output
    head, rest = source.split("def pinsL : RenT := ", 1)
    table, rest = rest.split("\n", 1)
    x = table.split(" .leaf ", 1)[1].split()
    wrong = table.replace(f"{x[0]} {x[1]} {x[2]} ", f"{x[0]} {int(x[1]) + 7} {x[2]} ", 1)
    assert wrong != table
    ok, _ = L.check(f"{head}def pinsL : RenT := {wrong}\n{rest}", f"{tmp_path}/wrong.lean")
    assert not ok


@needs_lean
def test_lean_checks_a_round_and_refuses_a_missing_variable(tmp_path: object) -> None:
    source = _batch_source()
    assert "theorem startL" in source and "theorem pinsL_ok" in source
    ok, output = L.check(source, f"{tmp_path}/batch.lean")
    assert ok, output
    head, rest = source.split("def half0L : RenT := ", 1)
    table, rest = rest.split("\n", 1)
    x = table.split(" .leaf ", 1)[1].split()
    wrong = table.replace(f"{x[0]} {x[1]} {x[2]} ", f"{int(x[0]) + 1} {x[1]} {x[2]} ", 1)
    assert wrong != table
    ok, _ = L.check(f"{head}def half0L : RenT := {wrong}\n{rest}", f"{tmp_path}/wrong.lean")
    assert not ok


_PINNED = """import ArchytasZX.PathSumPinBlocks

namespace ArchytasZX.PSem

def T : RenT := .node (.node .leaf 3 1 1 .leaf) 4 {root} {rank} .leaf

def s : Data := ⟨[{path}], [], [[[3], [1]], [[4], [3]], [[0], [1]]], []⟩

pins_chain T s 2

theorem pinned : PinsB T s := T_ok

end ArchytasZX.PSem
"""


@needs_lean
@pytest.mark.parametrize(
    ("root", "rank", "path", "accepted"),
    [
        (1, 2, "1, 3, 4", True),
        (2, 2, "1, 3, 4", False),
        (1, 1, "1, 3, 4", False),
        (1, 2, "1, 3, 5", False),
        (1, 2, "3, 4, 4", False),
    ],
)
def test_lean_refuses_a_wrong_table_in_blocks(
    root: int, rank: int, path: str, accepted: bool, tmp_path: object
) -> None:
    source = _PINNED.format(root=root, rank=rank, path=path)
    ok, output = L.check(source, f"{tmp_path}/blocks.lean")
    assert ok == accepted, output


def _lifted_source(monkeypatch: pytest.MonkeyPatch) -> str:
    """The export of a chain of Hadamards against two weighted spiders that cancel."""
    for name in ("BATCH_MIN", "BATCH_NEXT", "CONG_NODES"):
        monkeypatch.setattr(P, name, 1 if name != "CONG_NODES" else 5)
    monkeypatch.setattr(P, "PIN_TABLE", 0)
    names = ["h0", "h1", "a", "b", "h2", "h3", "h4", "h5"]
    chain = "; ".join(
        f"{n} = F(literal 2)" if n[0] == "h" else f"{n} = Z(1 -> 1, literal 2)" for n in names
    )
    wires = "; ".join(f"wire {n}.out0 -- {k}.in0" for n, k in itertools.pairwise(names))
    weights = "; ".join(f"{n} = Z(1 -> 1, literal 2) weight {{1: {w}}}" for n, w in WEIGHTS)
    right = f"{weights}; wire a.out0 -- b.in0"
    return P.export_net(parse_dsl(f"{chain}; {wires}"), parse_dsl(right), "lifted", diagrams=True)


WEIGHTS = (("a", "3"), ("b", "1/3"))
"""Two spiders' weights on |1>, whose product is 1."""


def test_a_side_without_atoms_is_listed_against_one_with_atoms(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = _lifted_source(monkeypatch)
    assert "theorem liftL" in source and "netL.noAtoms A" in source and "theorem cR" in source
    assert "pins_chain pinsL rawL" in source and "theorem half0L_ok" in source
    assert "def stepsL : List AStep" in source and "noncomputable def stepsL" not in source
    assert kernel.diagram_level(source)


@needs_lean
def test_lean_checks_a_listed_side_against_one_with_atoms(
    monkeypatch: pytest.MonkeyPatch, tmp_path: object
) -> None:
    source = _lifted_source(monkeypatch)
    ok, output = L.check(source, f"{tmp_path}/lifted.lean")
    assert ok, output


def test_the_rounds_along_a_trace_end_in_the_same_sum(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(P, "BATCH_MIN", 1)
    monkeypatch.setattr(P, "BATCH_NEXT", 1)
    raw = PathSum((0, 9), set(), PhasePoly(), Cyclo.rational(1))
    raw.path = set(range(1, 9))
    for y in range(1, 9, 2):
        for v in (y - 1, y + 1):
            raw.phase.add(frozenset({y, v}), Fraction(1, 2))
    raw.phase.add(frozenset({8, 9}), Fraction(1, 8))
    red = reduce(raw)
    rounds, out = P._batch(raw, red.trace)
    end = reduce(out)
    summed = {y for ys, _edges in rounds for y in ys}
    assert summed and summed <= {s.var for s in red.trace if s.rule == "hh_pivot"}
    assert end.path == red.path and end.phase.terms == red.phase.terms
