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
from fractions import Fraction

import pytest

from archytaszx.algebra.pathsum import PathSum, PathSumUnsupported
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_pathsum import export_net
from archytaszx.semantics.pathsum_diagram import from_diagram

PAIR = """t = T(literal 2)
u = {kind}(literal 2)
wire t.out0 -- u.in0
inputs t.in0
outputs u.out0"""
WIRE = "z = Z(1 -> 1, literal 2)"
SHIFT = "s = X(1 -> 1, literal 4096) phase {k: -k/4096}"


def _pair(kind: str = "Ti") -> tuple[Diagram, Diagram]:
    return parse_dsl(PAIR.format(kind=kind)), parse_dsl(WIRE)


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
