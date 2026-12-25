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

"""The export by exact contraction at every boundary value (Values.lean): equal states proved,
a changed phase, weight or scalar refused."""

from __future__ import annotations

import os
from collections.abc import Mapping
from itertools import pairwise
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import FOURIER_BOX, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import kernel, lean_net, lean_values
from archytaszx.semantics.lean_scalar import Rt, _closed_root
from benchmarks import stages, subject

_FIVE = Dim(5)
_THIRD = sp.Rational(1, 3)
_HALF = sp.Rational(1, 2)


def _state(phases: Mapping[int, sp.Expr], boxes: int = 0, scalar: sp.Expr = 1) -> Diagram:
    """The Fourier box applied ``boxes`` times to the state of the phases on dimension 5."""
    d = Diagram()
    nodes = [
        d.add_node(
            Z_SPIDER, [], [_FIVE], PhaseVector(_FIVE, {k: Phase(v) for k, v in phases.items()})
        )
    ]
    nodes += [d.add_node(FOURIER_BOX, [_FIVE], [_FIVE]) for _ in range(boxes)]
    for x, y in pairwise(nodes):
        d.add_wire(PortRef(x, Direction.OUTPUT, 0), PortRef(y, Direction.INPUT, 0))
    d.set_boundary_outputs([PortRef(nodes[-1], Direction.OUTPUT, 0)])
    d.multiply_scalar(Scalar(scalar))
    return d


_LEFT = _state({1: _HALF, 2: _THIRD}, 2)
_RIGHT = {4: _HALF, 3: _THIRD}


def test_two_fourier_boxes_reverse_the_phases() -> None:
    source = lean_values.export_values(_LEFT, _state(_RIGHT))
    assert "equal_of_values" in source and kernel.diagram_level(source)
    assert "\naxiom " not in source and "sorry" not in source


def test_a_root_of_a_rational_value_is_read_as_that_value() -> None:
    r2 = sp.sqrt(2)
    root = sp.sqrt(1 / (2 + r2) + 1 / (2 - r2))
    assert _closed_root(root) == Rt(sp.Integer(2))
    assert _closed_root(1 / root) == Rt(sp.Integer(2)) / 2
    assert _closed_root(sp.sqrt(2 + r2)) is None
    assert _closed_root(sp.sqrt(1 / (r2 - 2) - 1 / (2 + r2))) is None
    source = lean_values.export_values(_LEFT, _state(_RIGHT, scalar=root / r2))
    assert "equal_of_values" in source and kernel.diagram_level(source)


@pytest.mark.parametrize(
    "right",
    [
        _state({4: _HALF, 3: -_THIRD}),
        _state({1: _HALF, 2: _THIRD}),
        _state(_RIGHT, scalar=sp.sqrt(5) / 2),
    ],
)
def test_a_different_state_is_refused(right: Diagram) -> None:
    with pytest.raises(lean_net.NetUnsupported, match="differ at a boundary value"):
        lean_values.export_values(_LEFT, right)


def test_too_many_values_are_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(lean_values, "MAX_VALUES", 4)
    with pytest.raises(lean_net.NetUnsupported, match="boundary values"):
        lean_values.export_values(_LEFT, _state(_RIGHT))


def test_legendre_hidden_shift_exports_over_the_diagrams(tmp_path: Path) -> None:
    sid = "legendre_hidden_shift/main"
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == sid)
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, None, None).text)
    path = tmp_path / "main.lean"
    stages.lean_export_stage(run, path)
    source = path.read_text(encoding="utf-8")
    assert "equal_of_values" in source and kernel.diagram_level(source)
    assert "\naxiom " not in source


needs_lean = pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_net.lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)


@needs_lean
@pytest.mark.parametrize(
    "change",
    [
        None,
        ("Equal E 1 N0 1 N1", "Equal E 1 N0 (-1) N1"),
        ("if k = 3 then ((1 : ℝ) / 3)", "if k = 3 then ((1 : ℝ) / 2)"),
    ],
)
def test_lean_refuses_a_changed_claim(change: tuple[str, str] | None, tmp_path: Path) -> None:
    source = lean_values.export_values(_LEFT, _state(_RIGHT))
    if change:
        assert change[0] in source
        source = source.replace(*change)
    ok, output = lean_net.check(source, str(tmp_path / "values.lean"))
    assert ok == (change is None), output


def test_a_long_normal_form_proof_gives_way_to_the_values(monkeypatch: pytest.MonkeyPatch) -> None:
    right = _state(_RIGHT)
    long = f"/-\n{lean_values.NORMAL_HEAD}\n-/\n".ljust(lean_values.NORMAL_LEAST, "-")
    values = lean_values.lighter(long, _LEFT, right)
    assert values == lean_values.export_values(_LEFT, right)
    assert lean_values.lighter(long[:-1], _LEFT, right) == long[:-1]
    other = long.replace("normaliser", "contraction")
    assert lean_values.lighter(other, _LEFT, right) == other
    monkeypatch.setattr(lean_values, "WORK_SHARE", 0.0)
    assert lean_values.lighter(long, _LEFT, right) == long


def test_a_two_qubit_gate_is_proved_at_its_sixteen_values(tmp_path: Path) -> None:
    inst = next(
        i for i in subject.instances(list(subject.catalogue())) if i.id == "givens_rotation/main"
    )
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, None, 2).text)
    stages.certificate_stage(run)
    path = tmp_path / "givens.lean"
    out = stages.lean_export_stage(run, path)
    assert out["lean_semantics"] == "tensor-network semantics, every step proved"
    assert out["lean_bytes"] < 130_000
    source = path.read_text()
    assert "every boundary value" in source[:1000]
    assert "\naxiom " not in source
