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

"""The path-sum network export with weights of irrational square: equal weights proved, other
weights refused."""

from __future__ import annotations

import os
from itertools import pairwise
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import FOURIER_BOX, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import lean_net
from archytaszx.semantics import lean_pathsum as L
from archytaszx.semantics.lean_scalar import ScalarUnsupported

_TWO = Dim(2)
_R2 = sp.sqrt(2)


def _state(w: sp.Expr, boxes: int) -> Diagram:
    """|0> + w |1>, then ``boxes`` Fourier boxes."""
    d = Diagram()
    nodes = [d.add_node(Z_SPIDER, [], [_TWO], PhaseVector(_TWO, {}, weights={1: Scalar(w)}))]
    nodes += [d.add_node(FOURIER_BOX, [_TWO], [_TWO]) for _ in range(boxes)]
    for x, y in pairwise(nodes):
        d.add_wire(PortRef(x, Direction.OUTPUT, 0), PortRef(y, Direction.INPUT, 0))
    d.set_boundary_outputs([PortRef(nodes[-1], Direction.OUTPUT, 0)])
    return d


def _export(left: Diagram, right: Diagram) -> str:
    return L.export_net(left, right, diagrams=True)


@pytest.mark.parametrize("w", [_R2 - 1, 1 + _R2, 1 - _R2])
def test_a_weight_of_irrational_square_exports_over_the_diagrams(w: sp.Expr) -> None:
    source = _export(_state(w, 2), _state(w, 0))
    assert "main_diagrams" in source
    assert "axiom" not in source and "sorry" not in source


@pytest.mark.parametrize(
    ("w", "v"), [(_R2 - 1, 1 - _R2), (_R2 - 1, 1 / _R2), (1 / sp.sqrt(3), 1 / _R2)]
)
def test_other_weights_do_not_export(w: sp.Expr, v: sp.Expr) -> None:
    with pytest.raises((PathSumUnsupported, ScalarUnsupported)):
        _export(_state(w, 2), _state(v, 0))


needs_lean = pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_net.lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)


@needs_lean
@pytest.mark.parametrize(
    "factor", ["1", "(if v = 1 then -1 else 1)", "(if v = 1 then rt 2 else 1)"]
)
def test_lean_refuses_another_weight_on_one_side(factor: str, tmp_path: Path) -> None:
    source = _export(_state(_R2 - 1, 2), _state(_R2 - 1, 0))
    line = "  | 2 => fun v => 1 * ex (Φ 2 v)"
    assert source.count(line) == 1
    source = source.replace(line, f"  | 2 => fun v => {factor} * ex (Φ 2 v)")
    ok, output = lean_net.check(source, str(tmp_path / "weights.lean"))
    assert ok == (factor == "1"), output
