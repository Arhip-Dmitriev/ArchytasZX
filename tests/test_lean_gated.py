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
"""lean_gated: pairs equal up to gates on boundary legs, refuted through the gated right side."""

from __future__ import annotations

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import INDEX, Phase, PhaseVector
from archytaszx.algebra.scalar import ModDelta
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import lean_gated
from archytaszx.semantics.check import _same_congruences
from archytaszx.semantics.lean_gated import (
    GATED_LINE,
    export_gated_refutation,
    gated,
    with_gate,
)
from archytaszx.semantics.lean_net import UNLISTED, NetUnsupported
from archytaszx.semantics.lean_scaled import _block, _shared_labs

D = 5


def _copy(phase: PhaseVector | None = None) -> Diagram:
    out = Diagram()
    dim = Dim(D)
    z = out.add_node(Z_SPIDER, [dim], [dim, dim], phase)
    out.set_boundary_inputs([PortRef(z, Direction.INPUT, 0)])
    out.set_boundary_outputs([PortRef(z, Direction.OUTPUT, i) for i in range(2)])
    return out


def _phase(turns: sp.Rational) -> PhaseVector:
    return PhaseVector(Dim(D), {1: Phase(turns)})


def test_a_phase_gate_is_found_and_refuted() -> None:
    left, right = _copy(_phase(sp.Rational(1, D))), _copy()
    found = gated(left, right)
    assert found is not None
    assert found[1] == ((_phase(sp.Rational(1, D)), 0, -1),)
    source = export_gated_refutation(left, right)
    assert GATED_LINE in source
    assert "exact through_ne" in source


def test_antipodes_are_found() -> None:
    right = _copy()
    found = gated(with_gate(right, (None, 2, -1)), right)
    assert found is not None
    assert all(p is None for p, _, _ in found[1])


def test_antipodes_alone_are_tried_without_the_search(monkeypatch: pytest.MonkeyPatch) -> None:
    right = _copy()
    left = with_gate(right, (None, 2, -1))
    assert gated(left, right, search=False) is None
    found = gated(left, right, search=False, flips=True)
    assert found is not None
    assert all(p is None for p, _, _ in found[1])
    monkeypatch.setattr("archytaszx.semantics.lean_gated.MAX_WIDE_SLOTS", 1)
    assert gated(left, right, search=False, flips=True) is None


def test_the_search_is_bounded_by_its_nodes(monkeypatch: pytest.MonkeyPatch) -> None:
    right = _copy()
    left = with_gate(right, (None, 2, -1))
    assert gated(left, right) is not None
    monkeypatch.setattr(lean_gated, "GATED_NODES", len(left.nodes) + len(right.nodes) - 1)
    assert gated(left, right) is None


def test_other_leg_counts_are_not_contracted(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import contract_symbolic as module

    def fail(*_: object) -> None:
        raise AssertionError

    right = _copy()
    left = Diagram()
    dim = Dim(D)
    z = left.add_node(Z_SPIDER, [dim], [dim] * 3)
    left.set_boundary_inputs([PortRef(z, Direction.INPUT, 0)])
    left.set_boundary_outputs([PortRef(z, Direction.OUTPUT, i) for i in range(3)])
    monkeypatch.setattr(module, "contract_symbolic", fail)
    assert gated(left, right) is None
    assert gated(right, left) is None


def test_no_gate_gives_another_scalar() -> None:
    from archytaszx.algebra.scalar import Scalar

    left = _copy()
    left.multiply_scalar(Scalar.rational(2))
    assert gated(left, _copy()) is None
    with pytest.raises(NetUnsupported):
        export_gated_refutation(left, _copy())


def test_two_equal_sides_without_nodes_have_no_refutation() -> None:
    from archytaszx.semantics.lean_refute import export_refutation

    assert gated(Diagram(), Diagram()) is None
    with pytest.raises(NetUnsupported):
        export_refutation(Diagram(), Diagram(), {})


def test_gates_that_change_nothing_give_no_refutation() -> None:
    wire = Diagram()
    z = wire.add_node(Z_SPIDER, [Dim(D)], [Dim(D)])
    wire.set_boundary_inputs([PortRef(z, Direction.INPUT, 0)])
    wire.set_boundary_outputs([PortRef(z, Direction.OUTPUT, 0)])
    found = gated(wire, wire)
    assert found is not None
    assert found[1] == ((None, 0, -1), (None, 1, -1))
    with pytest.raises(NetUnsupported):
        export_gated_refutation(wire, wire)


def test_a_phase_on_every_leg_is_read_off_the_ratio() -> None:
    ramp = PhaseVector(Dim(D), {i: Phase(sp.Rational(i, D)) for i in range(1, D)})
    left = right = _copy()
    for slot in range(3):
        left = with_gate(left, (ramp, slot, -1))
    found = gated(left, right)
    assert found is not None
    assert all(isinstance(p, PhaseVector) for p, _, _ in found[1])


@pytest.mark.parametrize("boxes", [1, 3])
def test_a_controlled_phase_between_two_legs_is_read_off_the_ratio(boxes: int) -> None:
    right = Diagram()
    dim = Dim(D)
    ids = [right.add_node(Z_SPIDER, [dim], [dim]) for _ in range(2)]
    right.set_boundary_inputs([PortRef(z, Direction.INPUT, 0) for z in ids])
    right.set_boundary_outputs([PortRef(z, Direction.OUTPUT, 0) for z in ids])
    found = gated(with_gate(right, (boxes, 0, 1)), right)
    assert found is not None
    assert [kind for kind, _, _ in found[1]] == [boxes]


def test_a_noncomputable_middle_diagram_is_read_as_a_plain_one() -> None:
    plain = "x\ndef D1 : Diagram :=\n  { nodes := [] }\n\ny"
    noncomputable = plain.replace("def", "noncomputable def")
    head = "def D1 : Diagram :="
    assert _block(noncomputable, head) == _block(plain, head) == "\n  { nodes := [] }"


def _discrete(m: int, *rows: tuple[int, ...]) -> sp.Expr:
    """``1/m`` times one congruence modulo ``m`` per row of coefficients and constant."""
    names = sp.symbols("_i0:3", integer=True)
    forms = [sum(c * x for c, x in zip(r, (*names, 1), strict=True)) for r in rows]
    return sp.Mul(sp.Rational(1, m), *(ModDelta(f, m) for f in forms))


def test_congruences_over_one_modulus_are_compared_by_their_lattice() -> None:
    rows = ((1, 32, 0, 0), (0, 32, 1, 0))
    one = _discrete(65, *rows)
    assert _same_congruences(one, _discrete(65, (1, 0, -1, 0), (2, -1, 0, 0)))
    assert not _same_congruences(one, _discrete(65, (1, 0, -1, 0), (2, 1, 0, 0)))
    assert not _same_congruences(one, _discrete(65, (1, 0, -1, 1), (2, -1, 0, 0)))
    assert not _same_congruences(one, 2 * _discrete(65, (1, 0, -1, 0), (2, -1, 0, 0)))
    even = _discrete(64, (2, 1, 0, 0), (0, 2, 0, 0))
    assert _same_congruences(even, _discrete(64, (2, 1, 0, 0), (4, 0, 0, 0), (0, 2, 0, 0)))
    assert not _same_congruences(even, _discrete(64, (2, 1, 0, 0)))


@pytest.mark.parametrize("short_first", [True, False])
def test_a_short_label_table_hiding_a_nonzero_label_is_not_joined(short_first: bool) -> None:
    def table(entries: str, note: str = "") -> str:
        return f"/-- Labels. {note} -/\ndef labs : List (ℕ × ℕ) := [{entries}]\n"

    def joined(short: str, other: str) -> tuple[str, str]:
        return _shared_labs(*((short, other) if short_first else (other, short)))

    short = table("(0, 0), (1, 1)", UNLISTED)
    with pytest.raises(NetUnsupported, match="labs disagree"):
        joined(short, table("(0, 0), (5, 2)"))
    for text in joined(short, table("(0, 0), (5, 0)")):
        assert "(1, 1)" in text and "(5, 0)" in text
    for text in joined(table("(0, 0), (1, 1)"), table("(0, 0), (5, 2)")):
        assert "(1, 1)" in text and "(5, 2)" in text


def test_no_gates_are_searched_between_different_supports() -> None:
    from archytaszx.semantics.contract_symbolic import contract_symbolic
    from archytaszx.semantics.lean_gated import _by_rule, _supports_differ

    dim = Dim(D)

    def wires(crossed: bool, phased: bool) -> Diagram:
        out = Diagram()
        rule = Phase(INDEX**2 / D) if phased else None
        vec = None if rule is None else PhaseVector(dim, rule=rule)
        a, b = (out.add_node(Z_SPIDER, [dim], [dim], p) for p in (vec, None))
        ins = [PortRef(n, Direction.INPUT, 0) for n in (a, b)]
        out.set_boundary_inputs(ins[::-1] if crossed else ins)
        out.set_boundary_outputs([PortRef(n, Direction.OUTPUT, 0) for n in (a, b)])
        return out

    ruled = _by_rule(wires(False, True))
    assert ruled is not None
    right = contract_symbolic(ruled)
    assert _supports_differ(contract_symbolic(wires(True, False)), right)
    assert not _supports_differ(contract_symbolic(wires(False, False)), right)
    assert gated(wires(True, False), wires(False, True)) is None
