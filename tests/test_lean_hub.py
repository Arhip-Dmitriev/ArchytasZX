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

"""The Lean export of one box beside single nodes: one clean qubit controlling n gates."""

from __future__ import annotations

import os
from collections import Counter

import pytest

from archytaszx.diagram.bangbox import instantiate_symbol
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.mixed import double
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.defined import defined_text
from archytaszx.semantics.lean_hub import Hub, export_hub
from archytaszx.semantics.lean_net import NetUnsupported

REAL = "(2^(-n/2) * (exp(I*pi*n/4) + exp(-I*pi*n/4))/2)"
"""The real part of ((1 + i) / 2)^n."""


def _circuit(
    gate: str = "1/8",
    back: str = "7/8",
    turn: str = "n/8",
    scalar: str = "2^(n - 1/2)*(sqrt(2)/2)^n",
    count: str = "n",
) -> Diagram:
    """A control in |+>, n mixed targets each under a controlled phase, the control read in X."""
    return parse_diagram(
        f"""count n
g0 = X(0 -> 1, literal 2)
g1 = F(literal 2)
g2 = X(0 -> 1, literal 2)
g3 = F(literal 2)
g4 = Z(1 -> 2, literal 2)
g5 = G(1 -> 0, literal 2)
g6 = Z(1 -> 1, literal 2) phase{{1: {gate}}}
g7 = Z(1 -> 2, literal 2)
g8 = X(2 -> 1, literal 2)
g9 = Z(1 -> 1, literal 2) phase{{1: {back}}}
g10 = Z(1 -> 2, literal 2)
g11 = X(2 -> 1, literal 2)
g12 = Z(1 -> 1, literal 2) phase{{1: {turn}}}
g13 = F(literal 2)
g14 = Z(1 -> 2, literal 2)
g15 = G(1 -> 0, literal 2)
g16 = G(1 -> 0, literal 2)
wire g0.out0 -- g1.in0, g2.out0 -- g3.in0, g3.out0 -- g4.in0, g4.out1 -- g5.in0
wire g4.out0 -- g6.in0, g1.out0 -- g7.in0, g6.out0 -- g8.in0, g7.out1 -- g8.in1
wire g8.out0 -- g9.in0, g7.out0 -- g10.in0, g9.out0 -- g11.in0, g10.out1 -- g11.in1
wire g10.out0 -- g12.in0, g12.out0 -- g13.in0, g13.out0 -- g14.in0, g14.out1 -- g15.in0
wire g11.out0 -- g16.in0
repeat {count}: g2, g3, g4, g5, g6, g8, g9, g11, g16
outputs g14.out0
scalar {scalar}"""
    )


def _state(real: str = REAL, scalar: str = "sqrt((1 + {r})/2)") -> Diagram:
    """The measured control: weights 1 and (1 - r)/(1 + r)."""
    return parse_diagram(
        f"""count n
z = Z(0 -> 1, literal 2) weight{{1: sqrt((1 - {real})/(1 + {real}))}}
m = Z(1 -> 2, literal 2)
g = G(1 -> 0, literal 2)
wire z.out0 -- m.in0, m.out1 -- g.in0
outputs m.out0
scalar {scalar.format(r=real)}"""
    )


def _parity(copies: str, end: str) -> Diagram:
    """n scalars of value 0 beside a state."""
    return parse_diagram(
        f"""count n
a = Z(0 -> 1, literal 2) phase{{1: 1/2}}
b = Z(1 -> 0, literal 2)
s = {end}
wire a.out0 -- b.in0
repeat {copies}: a, b
outputs s.out0"""
    )


ALTERED = {
    "sign": (_circuit(back="3/8"), _state()),
    "zero": (_circuit(back="1/4"), _state()),
    "angle": (_circuit(back="1/16"), _state()),
    "turn": (_circuit(turn="n/4"), _state()),
    "start": (_circuit(turn="n/8 + 1/2"), _state()),
    "scalar": (_circuit(scalar="2^(n + 1/2)*(sqrt(2)/2)^n"), _state()),
    "scalar_per_copy": (_circuit(scalar="2^(n - 1/2)"), _state()),
    "count": (_circuit(count="n + 1"), _state()),
    "real": (_circuit(), _state(f"(-{REAL})")),
    "state_scalar": (_circuit(), _state(scalar="sqrt((1 - {r})/2)")),
    "every_n_but_0": (
        _parity("n", "Z(0 -> 1, literal 2)"),
        _parity("n", "X(0 -> 1, literal 2)"),
    ),
}
"""The closing gate (equal at even n, at n = 0, at n = 0), the control's turn, its start, the
scalar, the scalar of a copy, the count, the sign of the real part, the state's scalar, a pair
equal but at n = 0."""

EQUAL = {
    "circuit": {},
    "gate": {"gate": "1/4"},
    "back": {"back": "1/8"},
}
"""The circuit, a phase both branches of the control share, the opposite closing phase."""


def _pair(name: str = "circuit") -> tuple[Diagram, Diagram]:
    return double(_circuit(**EQUAL[name])), double(_state())


@pytest.mark.parametrize("name", EQUAL)
def test_the_export_is_over_the_diagrams_without_axioms(name: str) -> None:
    source = export_hub(*_pair(name))
    assert "\naxiom " not in source and "sorry" not in source
    assert "(HL.toI.expand n)" in source and "(HR.toI.expand n)" in source


UNDEFINED = "2^(n - 1/2)*(sqrt(2)/2)^n*(n/n)"
"""The circuit's scalar with a cancelled divisor that is 0 at n = 0."""


def test_the_doubled_diagram_keeps_the_cancelled_divisors() -> None:
    whole = _circuit(scalar=UNDEFINED)
    assert defined_text(whole) == defined_text(double(whole)) == "n != 0"
    assert defined_text(double(_circuit())) == ""


def test_the_theorem_leaves_out_a_count_without_a_scalar() -> None:
    left, right = double(_circuit(scalar=UNDEFINED)), double(_state())
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL
    for source in (export_hub(left, right), export_hub(right, left)):
        assert "theorem main (n : ℕ) (h_def0 : n ≠ 0) :" in source
        assert "`n ≠ 0`" in source and "included" not in source
    plain = export_hub(*_pair())
    assert "theorem main (n : ℕ) :" in plain and "included" in plain


def test_the_theorem_leaves_out_every_count_without_a_scalar() -> None:
    whole = "2^(n - 1/2)*(sqrt(2)/2)^n*(n/n)*((n - 2)/(n - 2))"
    source = export_hub(double(_circuit(scalar=whole)), double(_state()))
    assert "theorem main (n : ℕ) (h_def0 : n ≠ 0) (h_def1 : n ≠ 2) :" in source


def test_a_condition_on_another_expression_is_refused() -> None:
    left = double(_circuit(scalar="2^(n - 1/2)*(sqrt(2)/2)^n*((2^n - n - 2)/(2^n - n - 2))"))
    with pytest.raises(NetUnsupported, match="defined only where"):
        export_hub(left, double(_state()))


def test_the_certificate_of_a_decided_pair_is_this_export() -> None:
    session = Session()
    session.names["l"], session.names["r"] = _circuit(), _state()
    for line in ("load @l", "decide against @r"):
        assert run(session, line).ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    source = next(x for x in texts if "hub_equal" in x)
    assert "\naxiom " not in source and "sorry" not in source


@pytest.mark.parametrize("name", ALTERED)
def test_an_altered_pair_is_not_equal_and_not_exported(name: str) -> None:
    left, right = map(double, ALTERED[name])
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(NetUnsupported):
        export_hub(left, right)


@pytest.mark.parametrize("copies", [0, 1, 3])
def test_the_template_has_the_nodes_and_wires_of_the_copies(copies: int) -> None:
    left, _ = _pair()
    count = next(iter(left.bang_boxes.values())).multiplicity.to_sympy()
    hub = Hub(left, count)
    many = [copies if b else 1 for b in hub.boxed]
    held = Counter(p[0] for p in hub.fans)
    legs: Counter[tuple[str, int]] = Counter()
    for t, node in enumerate(hub.nodes):
        size = len(node.inputs) + len(node.outputs) + held[t] * (copies - 1)
        legs[node.generator_type.name, size] += many[t]
    wires = sum(copies if hub.boxed[a[0]] or hub.boxed[b[0]] else 1 for a, b in hub.wires)
    plain = instantiate_symbol(left, "n", copies)
    assert +legs == Counter(
        (x.generator_type.name, len(x.inputs) + len(x.outputs)) for x in plain.nodes.values()
    )
    assert wires == len(plain.sorted_wires())


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_export_without_a_count(tmp_path: object) -> None:
    source = export_hub(double(_circuit(scalar=UNDEFINED)), double(_state()))
    ok, output = L.check(source, f"{tmp_path}/undefined.lean")
    assert ok and "sorry" not in output, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", EQUAL)
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    source = export_hub(*_pair(name)) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(source, f"{tmp_path}/{name}.lean")
    assert ok and "sorry" not in output, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("[10, 0, 0, 0, 6, 0, 0, 0]", "[6, 0, 0, 0, 10, 0, 0, 0]"),
        ("(HL.toI.expand n)", "(HL.toI.expand (n + 1))"),
        ("⟨true, .F,", "⟨true, .Z,"),
    ],
)
def test_lean_rejects_an_altered_export(old: str, new: str, tmp_path: object) -> None:
    """The counts of a row, the number of copies, a node of the box changed."""
    source = export_hub(*_pair())
    assert old in source
    ok, _ = L.check(source.replace(old, new, 1), f"{tmp_path}/altered.lean")
    assert not ok
