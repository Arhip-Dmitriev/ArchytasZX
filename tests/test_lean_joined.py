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

"""Contraction certificates without the opaque export: the chain of phase-table steps around a
contraction and the path-sum export over the diagrams."""

from __future__ import annotations

import re

import pytest

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_sym
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_net import NetUnsupported

_FOURIER_6 = """b = B(literal 2, literal 3)
f = F(literal 6)
s = S(literal 3, literal 2)
wire b.out0 -- f.in0, f.out0 -- s.in0
inputs b.in0, b.in1
outputs s.out1, s.out0"""

_TWO_BY_THREE = """g0 = F(literal 2)
g1 = B(literal 2, literal 3)
g2 = Z(1 -> 1, literal 6) phase{4: 1/6, 5: 1/3}
g3 = S(literal 2, literal 3)
g4 = F(literal 3)
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out0 -- g3.in0, g3.out1 -- g4.in0
inputs g0.in0, g1.in1
outputs g3.out0, g4.out0"""

_PARITY_PHASES = """g0 = Z(1 -> 1, literal 2) phase{1: 3/16}
g1 = Z(1 -> 1, literal 2) phase{1: 1/16}
g2 = Z(1 -> 2, literal 2)
g3 = X(2 -> 1, literal 2)
g4 = Z(1 -> 1, literal 2) phase{1: 15/16}
g5 = Z(1 -> 2, literal 2)
g6 = X(2 -> 1, literal 2)
g7 = Z(1 -> 1, literal 2) phase{1: 1/8}
g8 = Z(1 -> 2, literal 2)
g9 = X(2 -> 1, literal 2)
g10 = Z(1 -> 1, literal 2) phase{1: 7/8}
g11 = Z(1 -> 2, literal 2)
g12 = X(2 -> 1, literal 2)
wire g1.out0 -- g2.in0, g0.out0 -- g3.in0, g2.out1 -- g3.in1, g3.out0 -- g4.in0
wire g2.out0 -- g5.in0, g4.out0 -- g6.in0, g5.out1 -- g6.in1, g7.out0 -- g8.in0
wire g6.out0 -- g9.in0, g8.out1 -- g9.in1, g9.out0 -- g10.in0, g8.out0 -- g11.in0
wire g10.out0 -- g12.in0, g11.out1 -- g12.in1
inputs g7.in0, g1.in0, g0.in0
outputs g11.out0, g5.out0, g12.out0
scalar 4"""

_DIAGONAL = """g0 = B(literal 2, literal 2)
g1 = B(literal 4, literal 2)
g2 = Z(1 -> 1, literal 8) phase{3: 1/8, 5: 1/4, 7: 3/8}
g3 = S(literal 4, literal 2)
g4 = S(literal 2, literal 2)
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out0 -- g3.in0, g3.out0 -- g4.in0
inputs g0.in0, g0.in1, g1.in1
outputs g4.out0, g4.out1, g3.out1"""


def _theorem(left: str, right: str) -> kernel.Theorem:
    a, b = parse_dsl(left), parse_dsl(right)
    decision = decide_equal(a, b)
    assert decision.verdict is EqualityVerdict.EQUAL, decision.reason
    theorem = decision.proof
    assert isinstance(theorem, kernel.Theorem)
    return theorem


def _over_the_diagrams(source: str) -> bool:
    return (
        "\ntheorem main_diagrams :" in source
        and "\naxiom " not in source
        and kernel.OPAQUE_NS not in source
        and kernel.diagram_level(source)
    )


def test_a_table_chain_around_a_contraction_exports_over_the_diagrams() -> None:
    theorem = _theorem(_TWO_BY_THREE, _FOURIER_6)
    assert theorem.inference.kind == "trans"
    source = kernel.lean(theorem)
    assert _over_the_diagrams(source)
    assert "phaseTablePair" in source and "DgOp.rad 1 6" in source
    stored = next(ln for ln in source.splitlines() if ln.startswith("def PT "))
    assert "phC" not in stored
    assert "Equal.of_phases" in source


def _split_fourier(p: int, q: int) -> tuple[str, str]:
    """The Fourier box on ``p q`` by boxes on ``p`` and ``q``, and the box itself."""
    turns = {a * q + b: f"{a * b}/{p * q}" for a in range(1, p) for b in range(1, q)}
    phase = ", ".join(f"{j}: {t}" for j, t in turns.items())
    left = _TWO_BY_THREE.replace("4: 1/6, 5: 1/3", phase).replace("literal 6", f"literal {p * q}")
    right = _FOURIER_6.replace("literal 6", f"literal {p * q}")
    return _digits(left, p, q), _digits(right, p, q)


def _digits(text: str, p: int, q: int) -> str:
    return re.sub(r"literal ([23])\b", lambda m: f"literal {p if m[1] == '2' else q}", text)


def test_a_long_table_is_written_as_a_digit_formula() -> None:
    source = kernel.lean(_theorem(*_split_fourier(17, 19)))
    assert _over_the_diagrams(source)
    assert "phaseTablePair_digits" in source and "def PT0 " not in source
    assert "((k / 19 : ℕ) : ℤ) * ((k % 19 : ℕ) : ℤ)) % 323)" in source


def test_parity_phases_export_over_the_diagrams() -> None:
    source = kernel.lean(_theorem(_PARITY_PHASES, _DIAGONAL), "parity")
    assert "\ntheorem parity_diagrams :" in source and "\naxiom " not in source
    assert kernel.diagram_level(source) and kernel.OPAQUE_NS not in source


def test_a_lone_contraction_is_no_chain() -> None:
    d: Diagram = parse_dsl(_FOURIER_6)
    with pytest.raises(NetUnsupported):
        lean_sym.export_joined(kernel.contraction(d, d))
    with pytest.raises(NetUnsupported):
        lean_sym.export_joined(kernel.refl(d))


def test_a_chain_past_the_entry_limit_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    theorem = _theorem(_TWO_BY_THREE, _FOURIER_6)
    monkeypatch.setattr(lean_sym, "JOINED_ENTRIES", 1)
    with pytest.raises(NetUnsupported, match="over 1 phase entries"):
        lean_sym.export_joined(theorem)


def test_constant_roots_combine_to_one_squarefree_root() -> None:
    from fractions import Fraction

    c = (Fraction(1), Fraction(0), (), (2, 6), (), ())
    got = lean_sym._dg_rad_step((c, (), (), ()))
    assert got is not None and got[0] == ("rad", 2, 3)
    assert got[1][0] == (Fraction(2), Fraction(0), (), (3,), (), ())
    assert lean_sym._dg_rad_step(got[1]) is None
    assert lean_sym.op_rad(1, 6, (c, (), (), ())) is None
