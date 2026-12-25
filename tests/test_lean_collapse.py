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

"""Networks whose sums are all forced, proved by ``ArchytasZX.Collapse``."""

from __future__ import annotations

import os
from pathlib import Path

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_collapse as C
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_sym as S
from archytaszx.semantics.decide import decide_equal

PHASE = " phase {1: 1/3, 2: 1/9}"
NAMES = ("grid", "qubit_grid", "phase", "more_left", "more_right")


def _grid(n: int) -> list[tuple[int, int]]:
    """The edges of the n x n grid, row by row."""
    out = []
    for v in range(n * n):
        if v % n + 1 < n:
            out.append((v, v + 1))
        if v + n < n * n:
            out.append((v, v + n))
    return out


def _state(
    n: int, edges: list[tuple[int, int]], split: bool, d: int = 4, extra: str = "", phase: str = ""
) -> Diagram:
    """The graph state of ``edges``: one spider per vertex, or with ``split`` a chain of spiders
    per vertex behind ``X(0 -> 1)`` and an F box."""
    parts, wires = [], []
    legs: dict[int, list[str]] = {v: [] for v in range(n * n)}
    for i, (a, b) in enumerate(edges):
        parts.append(f"e{i} = F(literal {d})")
        legs[a].append(f"e{i}.in0")
        legs[b].append(f"e{i}.out0")
    for v, ends in legs.items():
        if not split:
            parts.append(f"v{v} = Z(0 -> {len(ends) + 1}, literal {d}){phase if v == 0 else ''}")
            wires += [f"v{v}.out{j + 1} -- {e}" for j, e in enumerate(ends)]
            continue
        parts += [f"x{v} = X(0 -> 1, literal {d})", f"f{v} = F(literal {d})"]
        wires.append(f"x{v}.out0 -- f{v}.in0")
        last = f"f{v}.out0"
        for j, e in enumerate(ends):
            parts.append(f"v{v}_{j} = Z(1 -> 2, literal {d}){phase if v == j == 0 else ''}")
            wires += [f"{last} -- v{v}_{j}.in0", f"v{v}_{j}.out1 -- {e}"]
            last = f"v{v}_{j}.out0"
        parts.append(f"w{v} = Z(1 -> 1, literal {d})")
        wires.append(f"{last} -- w{v}.in0")
    outs = ", ".join(f"w{v}.out0" if split else f"v{v}.out0" for v in range(n * n))
    body = "\n".join([*parts, *(f"wire {w}" for w in wires), f"outputs {outs}", extra])
    return parse_diagram(body)


@pytest.fixture(autouse=True)
def _small(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(S, "COLLAPSE_NODES", 1)


def _pairs() -> dict[str, tuple[Diagram, Diagram]]:
    loops = "\n".join(
        f"p{i} = X(0 -> 1, literal 4)\nq{i} = F(literal 4)\nr{i} = X(1 -> 0, literal 4)\n"
        f"wire p{i}.out0 -- q{i}.in0, q{i}.out0 -- r{i}.in0"
        for i in range(2)
    )
    grid = _grid(3)
    turned = [(b, a) for a, b in reversed(grid)]
    return {
        "grid": (_state(3, grid, True), _state(3, turned, False)),
        "qubit_grid": (_state(3, grid, True, 2), _state(3, grid, False, 2)),
        "phase": (
            _state(2, _grid(2), True, 3, phase=PHASE),
            _state(2, _grid(2), False, 3, phase=PHASE),
        ),
        "more_left": (
            _state(2, _grid(2), True, extra=loops),
            _state(2, _grid(2), False, extra="scalar 4"),
        ),
        "more_right": (
            _state(2, _grid(2), True, extra="scalar 4"),
            _state(2, _grid(2), False, extra=loops),
        ),
    }


@pytest.mark.parametrize("name", NAMES)
def test_a_pair_with_forced_sums_takes_the_collapse(name: str) -> None:
    source = S.export_symbolic(*_pairs()[name])
    assert "equal_collapse" in source and "bridge_ok" in source
    assert "sorry" not in source and "\naxiom " not in source and "symCheck" not in source
    assert S.export_forced(*_pairs()[name]) == source


def test_a_missing_doubled_or_moved_edge_has_no_proof() -> None:
    grid = _grid(3)
    left = _state(3, grid, True)
    for wrong in (grid[1:], [grid[0], *grid], [(0, 4), *grid[1:]]):
        with pytest.raises(L.NetUnsupported):
            S.export_forced(left, _state(3, wrong, False))
        with pytest.raises(L.NetUnsupported):
            S.export_symbolic(left, _state(3, wrong, False))


def test_a_wrong_scalar_or_phase_has_no_proof() -> None:
    grid = _grid(2)
    with pytest.raises(L.NetUnsupported):
        S.export_forced(_state(2, grid, True), _state(2, grid, False, extra="scalar 2"))
    with pytest.raises(L.NetUnsupported):
        S.export_forced(_state(2, grid, True), _state(2, grid, False, phase=PHASE))


def test_a_free_sum_is_refused() -> None:
    net: C.CNet = ([("F", (0,), (2,), 0, 0), ("F", (2,), (1,), 0, 0)], (2,), (0, 1))
    assert C.read(net, 0) is None


def test_two_tied_outputs_are_refused() -> None:
    assert C.read(([("Z", (0, 1), (), 0, 0)], (), (0, 1)), 0) is None


def test_packed_entries_read_back() -> None:
    entries = {0: 5, 3: 7, 9: 1}
    table = C.packed(3, entries)
    assert [table >> 3 * i & 7 for i in range(10)] == [entries.get(i, 0) for i in range(10)]


def _chain(name: str) -> K.Theorem:
    """The rewrite chain of a pair."""
    left, right = _pairs()[name]
    out = K.from_decision(decide_equal(left, right, samples=[], use_symbolic=False), left, right)
    assert isinstance(out, K.Theorem) and out.inference.kind == "trans"
    return out


def test_a_long_chain_takes_the_collapse(monkeypatch: pytest.MonkeyPatch) -> None:
    """At CHAIN_STEPS the export is the forced-sum proof, below it the chain."""
    monkeypatch.undo()
    chain = _chain("qubit_grid")
    monkeypatch.setattr(K, "CHAIN_STEPS", chain.size())
    assert "equal_collapse" in K.lean(chain)
    monkeypatch.setattr(K, "CHAIN_STEPS", chain.size() + 1)
    assert "equal_collapse" not in K.lean(chain)


def test_a_long_chain_without_a_collapse_keeps_its_proof(monkeypatch: pytest.MonkeyPatch) -> None:
    chain = _chain("phase")
    monkeypatch.setattr(K, "CHAIN_STEPS", 10**9)
    kept = K.lean(chain)
    monkeypatch.setattr(K, "CHAIN_STEPS", 1)

    def refuse(*_: object) -> str:
        raise L.NetUnsupported("none")

    monkeypatch.setattr(S, "export_forced", refuse)
    assert K.lean(chain) == kept


def test_small_pairs_keep_their_route(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.undo()
    assert "equal_collapse" not in S.export_symbolic(*_pairs()["qubit_grid"])


# Lean


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", NAMES)
def test_lean_checks_a_collapse(name: str, tmp_path: Path) -> None:
    source = S.export_forced(*_pairs()[name]) + "\n#print axioms ArchytasZX.Export.main_diagrams\n"
    passed, message = L.check(source, str(tmp_path / f"{name}.lean"))
    assert passed, message
    assert "[propext, Classical.choice, Quot.sound]" in message


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("part", ["def PA : ℕ := 0x", "def R0 : ℕ := 0x", "def T1 : ℕ := 0x"])
def test_lean_rejects_a_changed_table(part: str, tmp_path: Path) -> None:
    source = S.export_forced(*_pairs()["grid"])
    at = source.index(part) + len(part)
    changed = source[:at] + ("1" if source[at] != "1" else "2") + source[at + 1 :]
    passed, _ = L.check(changed, str(tmp_path / "bad.lean"))
    assert not passed
