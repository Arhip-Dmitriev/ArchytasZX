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

"""The path-sum network export with a sum left on both sides (PathSumTable.lean): weights of
square roots proved, a changed weight refused."""

from __future__ import annotations

import os
from itertools import pairwise
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra import pathsum
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import FOURIER_BOX, W_NODE, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.semantics import lean_net
from archytaszx.semantics import lean_pathsum as L

_TWO = Dim(2)
_R2, _R3 = sp.sqrt(2), sp.sqrt(3)


def _out(node: NodeId) -> PortRef:
    return PortRef(node, Direction.OUTPUT, 0)


def _in(node: NodeId) -> PortRef:
    return PortRef(node, Direction.INPUT, 0)


def _weight(w: sp.Expr) -> PhaseVector:
    return PhaseVector(_TWO, {}, weights={1: Scalar(w)})


def _state(w: sp.Expr, scalar: sp.Expr) -> Diagram:
    d = Diagram()
    d.set_boundary_outputs([_out(d.add_node(Z_SPIDER, [], [_TWO], _weight(w)))])
    d.multiply_scalar(Scalar(scalar))
    return d


def _chain(a: sp.Expr, b: sp.Expr) -> Diagram:
    """F diag(1, b) F (|0> + a |1>)."""
    d = Diagram()
    nodes = [
        d.add_node(Z_SPIDER, [], [_TWO], _weight(a)),
        d.add_node(FOURIER_BOX, [_TWO], [_TWO]),
        d.add_node(Z_SPIDER, [_TWO], [_TWO], _weight(b)),
        d.add_node(FOURIER_BOX, [_TWO], [_TWO]),
    ]
    for x, y in pairwise(nodes):
        d.add_wire(_out(x), _in(y))
    d.set_boundary_outputs([_out(nodes[-1])])
    return d


def _value(a: sp.Expr, b: sp.Expr) -> Diagram:
    """The state :func:`_chain` equals."""
    v = [sp.expand((1 + a + s * b * (1 - a)) / 2) for s in (1, -1)]
    return _state(sp.radsimp(v[1] / v[0]), v[0])


def _w_state(swapped: bool, w: sp.Expr = _R3) -> Diagram:
    """W on (|0> + w |1>), F on both outputs, the outputs exchanged when ``swapped``."""
    d = Diagram()
    z = d.add_node(Z_SPIDER, [], [_TWO], _weight(w))
    split = d.add_node(W_NODE, [_TWO], [_TWO, _TWO])
    boxes = [d.add_node(FOURIER_BOX, [_TWO], [_TWO]) for _ in range(2)]
    d.add_wire(_out(z), _in(split))
    for port, box in enumerate(boxes[::-1] if swapped else boxes):
        d.add_wire(PortRef(split, Direction.OUTPUT, port), _in(box))
    d.set_boundary_outputs([_out(b) for b in boxes])
    return d


def _export(left: Diagram, right: Diagram) -> str:
    return L.export_net(left, right, diagrams=True)


def _ungated(monkeypatch: pytest.MonkeyPatch) -> None:
    """Path variables left to the tables: no gated reduction of a sum with atoms."""
    monkeypatch.setattr(pathsum, "GATE_MONOS", -1)


@pytest.mark.parametrize("tables", [False, True])
@pytest.mark.parametrize(("a", "b"), [(_R2, 1 / _R2), (1 / _R3, _R3)])
def test_square_root_weights_export_over_the_diagrams(
    a: sp.Expr, b: sp.Expr, tables: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    if tables:
        _ungated(monkeypatch)
    for right in (_value(a, b), _chain(a, b)):
        source = _export(_chain(a, b), right)
        assert ("exact tfinal" in source) == tables and "main_diagrams" in source
        assert "axiom" not in source and "sorry" not in source


def test_a_w_node_with_both_outputs_summed_exports() -> None:
    source = _export(_w_state(False), _w_state(True))
    assert "main_diagrams" in source and ".W" in source
    assert "axiom" not in source and "sorry" not in source
    with pytest.raises(PathSumUnsupported):
        _export(_w_state(False), _w_state(True, _R2))


@pytest.mark.parametrize(
    ("left", "right"),
    [
        (_chain(1 / _R3, 1 / _R2), _value(1 / _R2, 1 / _R2)),
        (_chain(1 / _R3, _R2 - 1), _chain(1 / _R2, _R2 - 1)),
        (_chain(1 / _R2, 1 - _R2), _chain(1 / _R2, _R2 - 1)),
    ],
)
def test_other_weights_do_not_export(left: Diagram, right: Diagram) -> None:
    with pytest.raises(PathSumUnsupported):
        _export(left, right)


def test_too_many_values_do_not_export(monkeypatch: pytest.MonkeyPatch) -> None:
    _ungated(monkeypatch)
    monkeypatch.setattr(L, "TABLE_BITS", 0)
    with pytest.raises(PathSumUnsupported):
        _export(_chain(_R2, 1 / _R2), _value(_R2, 1 / _R2))


needs_lean = pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_net.lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)


@needs_lean
@pytest.mark.parametrize("tables", [False, True])
@pytest.mark.parametrize("weight", ["", "rt 3", "-(om 8 ^ 7 + om 8)"])
def test_lean_refuses_a_changed_weight(
    weight: str, tables: bool, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    if tables:
        _ungated(monkeypatch)
    source = _export(_chain(_R2, 1 / _R2), _value(_R2, 1 / _R2))
    line = "  | 0 => (((om 8) ^ 7) + (om 8))\n"
    assert line in source
    if weight:
        source = source.replace(line, f"  | 0 => {weight}\n")
    ok, output = lean_net.check(source, str(tmp_path / "tally.lean"))
    assert ok != bool(weight), output
