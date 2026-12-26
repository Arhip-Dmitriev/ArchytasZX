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

"""Lean output for a pair of boxed diagrams that a theorem of the library states for every count
n and every dimension d > 0. export_family compares both sides, as expressions in n and d, with
the texts of each family (:func:`~archytaszx.semantics.lean_adder.reference`), in either order,
and writes the family's diagrams as ``FamDiagram`` literals, their equality with the library's
``D0`` and ``D1`` by ``rfl``, and the theorem over their expansions at every n; None when no
family is the pair.
"""

from __future__ import annotations

from dataclasses import dataclass

from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_adder import base_dimension, fam_literal, reference, turn_ratio

_QFT = """
count n
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
repeat n as C0 index j: g0, g1, g2
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
inputs g0.in0
outputs g2.out0
"""

_FOURIER = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
f = F(d^n)
t = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- f.in0, f.out0 -- t.in0, t.out1 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out1
inputs b.in1
outputs t.out0
"""


_ROUND = """
count n
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
g4 = Z(1 -> 2, d)
g5 = F(d)
g6 = F(d)
g7 = F(d)
g8 = Z(2 -> 1, d)
g9 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
wire g4.out0 -- g5.in0, g5.out0 -- g6.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in0
wire g4.out1 -- g9.in0, g9.out0 -- g8.in1
MIDDLE
repeat n as C0 index j: g0, g1, g2, g4, g5, g6, g7, g8SCOPE
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
pairs P1 of C0 index m: g9
left P1: g4.out1
right P1: g8.in1
inputs g0.in0
outputs g8.out0
"""

_QFT_INVERSE = _ROUND.replace("MIDDLE", "wire g2.out0 -- g4.in0").replace("SCOPE", "")

_INVERSE = """
count n
g0 = Z(1 -> 2, d)
g1 = F(d)
g2 = F(d)
g3 = F(d)
g4 = Z(2 -> 1, d)
g5 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out0 -- g3.in0, g3.out0 -- g4.in0
wire g0.out1 -- g5.in0, g5.out0 -- g4.in1
repeat n as C0 index j: g0, g1, g2, g3, g4
pairs P0 of C0 index m: g5
left P0: g0.out1
right P0: g4.in1
inputs g0.in0
outputs g4.out0
"""

_INVERSE_FOURIER = """
count n
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
f = F(d^n)
f1 = F(d^n)
f2 = F(d^n)
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- f.in0, f.out0 -- f1.in0, f1.out0 -- f2.in0
wire f2.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in1
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in0
outputs t.out1
"""

_WIRES = """
count n
a = Z(1 -> 1, d)
repeat n as A: a
inputs a.in0
outputs a.out0
"""

_ADDER = _ROUND.replace(
    "MIDDLE",
    "w = Z(1 -> 1, d) phase{k: SHIFT*d^(j - n)*k}\nwire g2.out0 -- w.in0, w.out0 -- g4.in0",
).replace("SCOPE", ", w")

_SHIFT = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
s = X(1 -> 1, d^n) phase{k: -SHIFT*k/d^n}
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- s.in0, s.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in1
outputs t.out1
"""


@dataclass(frozen=True)
class Family:
    """A family theorem ``DEqual (env) 1 (D0.famExpand n) 1 (D1.famExpand n)`` for every ``n``
    and ``d > 0``: its Lean namespace, proof term and environment, the names and texts of its
    sides, and what it says; ``SHIFT`` stands for a fixed integer."""

    ns: str
    proof: str
    env: str
    sides: tuple[str, str]
    says: tuple[str, ...]
    texts: tuple[str, str]

    def at(self, shift: int) -> Family:
        """The family at the integer ``shift``."""

        def put(text: str) -> str:
            return text.replace("SHIFT", f"({shift})")

        return Family(
            self.ns,
            put(self.proof),
            put(self.env),
            self.sides,
            tuple(map(put, self.says)),
            (put(self.texts[0]), put(self.texts[1])),
        )


FAMILIES = (
    Family(
        "FamQft",
        "FamQft.famQft hd n",
        "FamDiagram.radE d n FamQft.φ0",
        ("FamQft.D0", "FamQft.D1"),
        (
            "The QFT circuit on n wires without final swaps is the Fourier matrix of size d ^ n,",
            "input wire 0 most significant, output wire 0 least significant.",
        ),
        (_QFT, _FOURIER),
    ),
    Family(
        "FamInverse",
        "FamInverse.famQftInverse hd n",
        "FamDiagram.radE d n FamQft.φ0",
        ("FamInverse.DV", "FamInverse.DR3"),
        (
            "The inverse QFT circuit on n wires is the inverse Fourier matrix of size d ^ n, F",
            "three times, input wire 0 least significant, output wire 0 most significant.",
        ),
        (_INVERSE, _INVERSE_FOURIER),
    ),
    Family(
        "FamQftInv",
        "FamQftInv.famInverse hd n",
        "FamDiagram.radE d n FamQft.φ0",
        ("FamQftInv.DC false", "FamQftInv.DW"),
        ("The QFT circuit on n wires followed by the inverse circuit is n wires.",),
        (_QFT_INVERSE, _WIRES),
    ),
    Family(
        "FamQftInv",
        "FamQftInv.famShift hd SHIFT n",
        "FamDiagram.radE d n (FamQftInv.φs SHIFT d n)",
        ("FamQftInv.DC true", "FamReg.DR false false true"),
        (
            "The QFT circuit on n wires, the digit phases SHIFT k d ^ j / d ^ n turns and the",
            "inverse circuit are the shift of the register of size d ^ n by SHIFT, wire 0 its",
            "most significant digit.",
        ),
        (_ADDER, _SHIFT),
    ),
)
"""The families export_family tries, in order."""


def _shift(side: Diagram, symbol: str, d: str) -> int | None:
    """The nonzero integer ``s`` when the one unary phase rule of ``side`` is ``s d^(j - n) k``
    turns, None otherwise."""
    phases = (node.phase for node in side.nodes.values())
    found = (getattr(p, "rule", None) for p in phases if p is not None)
    rules = [rule.to_sympy_turns() for rule in found if rule is not None]
    if len(rules) != 1:
        return None
    ratio = turn_ratio(rules[0], f"{d}**(j - {symbol})*x")
    return int(ratio) if ratio.is_Integer and ratio != 0 else None


def _found(lhs: Diagram, rhs: Diagram, symbol: str) -> tuple[Family, int, bool] | None:
    """The family whose diagrams are ``lhs`` and ``rhs``, scalars ``1``, at its shift (``2`` for
    a family without), and whether in the other order."""
    d = base_dimension(lhs)
    if d is None or any(s.scalar.to_sympy() != 1 for s in (lhs, rhs)):
        return None
    for flipped in (False, True):
        sides = (rhs, lhs) if flipped else (lhs, rhs)
        shift = _shift(sides[0], symbol, d)
        for family in FAMILIES:
            if ("SHIFT" in family.proof) != (shift is not None):
                continue
            fam = family.at(shift or 2)
            if all(
                reference(side, text, symbol, d) is not None
                for side, text in zip(sides, fam.texts, strict=True)
            ):
                return fam, shift or 2, flipped
    return None


@same_boundary(None)
def export_family(
    lhs: Diagram, rhs: Diagram, symbols: tuple[str, ...], name: str = "main"
) -> str | None:
    """Lean source proving ``lhs = rhs`` at every value of the one multiplicity in ``symbols``
    and every dimension by a family of :data:`FAMILIES`; None when none is the pair."""
    from archytaszx.repl.parser import parse_dsl

    if len(symbols) != 1:
        return None
    found = _found(lhs, rhs, symbols[0])
    if found is None:
        return None
    fam, shift, flipped = found
    lits = [fam_literal(parse_dsl("dim d" + text), "d", shift) for text in fam.texts]
    a, b = fam.sides[::-1] if flipped else fam.sides
    lines = [
        "/-",
        "  ArchytasZX proof export. The two sides, node ids renumbered, are the boxed diagrams",
        "  famL and famR, their dimensions powers of d and n the number of copies.",
        *(f"  {line}" for line in fam.says),
        f"  {fam.proof.split()[0]} proves their expansions the same tensor for every n and every",
        f"  d > 0; famL and famR are {a} and {b} by rfl.",
        "-/",
        "",
        "import ArchytasZX",
        "",
        f"namespace ArchytasZX.Export.{fam.ns}",
        "",
        "open ArchytasZX",
        "",
        "/-- The left side. -/",
        f"def famL : FamDiagram := {lits[flipped]}",
        "",
        "/-- The right side. -/",
        f"def famR : FamDiagram := {lits[not flipped]}",
        "",
        f"theorem famL_eq : famL = {a} := rfl",
        "",
        f"theorem famR_eq : famR = {b} := rfl",
        "",
        f"theorem {name} : ∀ (d : ℕ), 0 < d → ∀ (n : ℕ),",
        f"    DEqual ({fam.env}) 1 (famL.famExpand n) 1 (famR.famExpand n) :=",
        "  fun d hd n => by",
        f"    rw [famL_eq, famR_eq]; exact {f'({fam.proof}).symm' if flipped else fam.proof}",
        "",
        f"end ArchytasZX.Export.{fam.ns}",
        "",
    ]
    return "\n".join(lines)
