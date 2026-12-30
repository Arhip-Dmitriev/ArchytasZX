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
n and every dimension d > 0, or for every count at one dimension. export_family compares both
sides, as expressions in n and d, with the texts of each family
(:func:`~archytaszx.semantics.lean_adder.reference`), in either order, and writes the family's
diagrams as ``FamDiagram`` literals, their equality with the library's two diagrams by ``rfl``, and
the theorem over their expansions at every n; None when no family is the pair. Aligned boxes are
first merged into one.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import permutations

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_adder import (
    base_dimension,
    box_indices,
    fam_literal,
    reference,
    turn_ratio,
)
from archytaszx.semantics.lean_stated import restated

SHIFTS = ("SHIFT", "TURN")
"""The words of a family text that stand for integers; ``SUM`` is their sum."""

NAMES = ("s", "t", "u", "v")
"""The Lean names of the integer symbols that the shifts read."""

MARKS = (1, 2)
"""The integers a family text is written with to tell its phases apart."""

PHASES = (
    ("d**(j-n)*x", "fun _ j => j + 1"),
    ("2*d**(j-n)*x", "fun n j => n + 2 + j"),
)
"""The digit phases at MARKS and their indices."""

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


_ADDER2 = _ROUND.replace(
    "MIDDLE",
    "w = Z(1 -> 1, d) phase{k: SHIFT*d^(j - n)*k}\n"
    "v = Z(1 -> 1, d) phase{k: TURN*d^(j - n)*k}\n"
    "wire g2.out0 -- w.in0, w.out0 -- v.in0, v.out0 -- g4.in0",
).replace("SCOPE", ", w, v")

_SUM = _SHIFT.replace("SHIFT", "SUM")

_INVERSE_QFT = """
count n
g0 = Z(1 -> 2, d)
g1 = F(d)
g2 = F(d)
g3 = F(d)
g4 = Z(2 -> 1, d)
g5 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
g6 = Z(2 -> 1, d)
g7 = F(d)
g8 = Z(1 -> 2, d)
g9 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out0 -- g3.in0, g3.out0 -- g4.in0
wire g0.out1 -- g5.in0, g5.out0 -- g4.in1, g4.out0 -- g6.in0
wire g6.out0 -- g7.in0, g7.out0 -- g8.in0, g8.out1 -- g9.in0, g9.out0 -- g6.in1
repeat n as C0 index j: g0, g1, g2, g3, g4, g6, g7, g8
pairs P0 of C0 index m: g5
left P0: g0.out1
right P0: g4.in1
pairs P1 of C0 index m: g9
left P1: g8.out1
right P1: g6.in1
inputs g0.in0
outputs g8.out0
"""

_SWAPPED = """
count n
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
b = B(d, d^j)
t = S(d^j, d)
h = Z(0 -> 1, literal 1)
e = Z(1 -> 0, literal 1)
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
wire g2.out0 -- b.in0, h.out0 -- b.in1, t.out0 -- e.in0
MIDDLE
repeat n as C0 index j: g0, g1, g2, b
chain C0: b.out0 -> b.in1
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs g0.in0
outputs t.out1
"""

_SWAPPED_WIRE = _SWAPPED.replace("MIDDLE", "wire b.out0 -- t.in0")
_SWAPPED_NODE = _SWAPPED.replace(
    "MIDDLE", "i = Z(1 -> 1, d^n)\nwire b.out0 -- i.in0, i.out0 -- t.in0"
)

_FOURIER_TOP = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
f = F(d^n)
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- f.in0, f.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in1
outputs t.out1
"""


_INCREMENT = """
count n
x = Z(1 -> 2, d)
y = X(2 -> 1, d)
w = Z(1 -> 1, d)
v = Ti(d)
t = T(d)
wire x.out0 -- y.in0, w.out0 -- v.in0, v.out0 -- y.in1, x.out1 -- t.in0, t.out0 -- w.in0
repeat n as C index j: x, y, w, v
pairs P of C index m: t
left P: x.out1
right P: w.in0
inputs x.in0
outputs y.out0
"""

_SUCCESSOR = """
count n
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
s = X(1 -> 1, d^n) phase{k: -k/d^n}
t = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- s.in0, s.out0 -- t.in0, t.out1 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in1
repeat n as U index j: t
chain U: t.in0 -> t.out1
inputs b.in0
outputs t.out0
"""


def _symbols(exprs: Iterable[sp.Expr]) -> list[sp.Symbol]:
    """The free symbols of ``exprs``, in order of name."""
    found = {s for e in exprs for s in e.free_symbols}
    return sorted(found, key=lambda s: str(s.name))


@dataclass(frozen=True)
class Family:
    """A family theorem ``DEqual (env) 1 (D0.famExpand n) 1 (D1.famExpand n)`` for every ``n``
    and ``d > 0``: its Lean namespace, proof term and environment, the names and texts of its
    sides, what it says, the left text the Lean diagram is written from when not the left side's
    own, and whether the integers must add up to zero; the words of SHIFTS stand for the integers,
    numbers or polynomials in integer symbols. With ``base`` the theorem holds at that ``d`` only;
    ``scalars`` are the factors of the sides, as expressions in ``n`` and as Lean terms."""

    ns: str
    proof: str
    env: str
    sides: tuple[str, str]
    says: tuple[str, ...]
    texts: tuple[str, str]
    drawn: str | None = None
    cancels: bool = False
    base: int | None = None
    scalars: tuple[tuple[str, str], tuple[str, str]] = (("1", "1"), ("1", "1"))

    @property
    def arity(self) -> int:
        """The number of integers in the theorem."""
        return sum(word in self.proof for word in SHIFTS)

    def at(self, shifts: Sequence[sp.Expr | int]) -> Family:
        """The family at the integers ``shifts``."""
        exprs = [sp.sympify(value) for value in shifts]
        total = sp.expand(sum(exprs))
        symbols = _symbols(exprs)
        lean = dict(zip(symbols, NAMES, strict=False))

        def put(text: str, write: Callable[[sp.Expr], str]) -> str:
            for word, value in zip(SHIFTS, exprs, strict=False):
                text = text.replace(word, f"({write(value)})")
            return text.replace("SUM", f"({write(total)})")

        def term(value: sp.Expr) -> str:
            names = {s: sp.Symbol(f"({name} : ℤ)") for s, name in lean.items()}
            return str(value.xreplace(names)).replace("**", " ^ ")

        def said(value: sp.Expr) -> str:
            names = {s: sp.Symbol(name) for s, name in lean.items()}
            return str(value.xreplace(names)).replace("**", " ^ ")

        head = "".join(f"\n{'dim' if s.is_positive else 'count'} {s.name}" for s in symbols)
        return replace(
            self,
            proof=put(self.proof, term),
            env=put(self.env, term),
            says=tuple(put(line, said) for line in self.says),
            texts=(head + put(self.texts[0], str), head + put(self.texts[1], str)),
        )

    def literals(self) -> tuple[str, str]:
        """The two sides as ``FamDiagram`` terms, every phase an index of the environment."""
        from archytaszx.repl.parser import parse_dsl

        marks = MARKS[: self.arity]
        phases = (*PHASES, (f"-{sum(marks) or 1}*d**(-n)*x", "fun n _ => n + 1"))
        left, right = self.at(marks).texts
        texts = (self.drawn or left, right)
        first, second = (fam_literal(parse_dsl("dim d" + t), "d", phases) for t in texts)
        return first, second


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
    Family(
        "FamQftMore",
        "FamQftMore.famShift2 hd SHIFT TURN n",
        "FamDiagram.radE d n (FamQftMore.φt SHIFT TURN d n)",
        ("FamQftMore.DC2", "FamReg.DR false false true"),
        (
            "The QFT circuit on n wires, the digit phases SHIFT k d ^ j / d ^ n and then",
            "TURN k d ^ j / d ^ n turns, and the inverse circuit are the shift of the register",
            "of size d ^ n by SHIFT + TURN, wire 0 its most significant digit.",
        ),
        (_ADDER2, _SUM),
    ),
    Family(
        "FamQftMore",
        "FamQftMore.famShiftWires hd SHIFT n (by ring)",
        "FamDiagram.radE d n (FamQftInv.φs SHIFT d n)",
        ("FamQftInv.DC true", "FamQftInv.DW"),
        (
            "The QFT circuit on n wires, the digit phases SHIFT k d ^ j / d ^ n turns and the",
            "inverse circuit are n wires.",
        ),
        (_ADDER, _WIRES),
        cancels=True,
    ),
    Family(
        "FamQftMore",
        "FamQftMore.famShift2Wires hd SHIFT TURN n (by ring)",
        "FamDiagram.radE d n (FamQftMore.φt SHIFT TURN d n)",
        ("FamQftMore.DC2", "FamQftInv.DW"),
        (
            "The QFT circuit on n wires, the digit phases SHIFT k d ^ j / d ^ n and then",
            "TURN k d ^ j / d ^ n turns, and the inverse circuit are n wires.",
        ),
        (_ADDER2, _WIRES),
        cancels=True,
    ),
    Family(
        "FamQftMore",
        "FamQftMore.famInverseQft hd n",
        "FamDiagram.radE d n FamQft.φ0",
        ("FamQftMore.DI", "FamQftInv.DW"),
        ("The inverse QFT circuit on n wires followed by the QFT circuit is n wires.",),
        (_INVERSE_QFT, _WIRES),
    ),
    Family(
        "FamSwap",
        "FamSwap.famSwap hd n",
        "FamDiagram.radE d n FamQft.φ0",
        ("FamSwap.DS", "FamReg.DR false false false"),
        (
            "The QFT circuit on n wires, its output digits bound to a register of size d ^ n,",
            "digit 0 least significant, and split with digit 0 most significant (the final swaps)",
            "are the Fourier matrix of size d ^ n, wire 0 most significant on both sides. The wire",
            "between the two digit chains is written as a Z spider with one input, one output and",
            "no phase, which is the identity.",
        ),
        (_SWAPPED_WIRE, _FOURIER_TOP),
        _SWAPPED_NODE,
    ),
    Family(
        "FamInc",
        "FamInc.famInc n",
        "FamDiagram.radE 2 n (FamQftInv.φs 1 2 n)",
        ("FamInc.DI", "FamReg.DR true true true"),
        (
            "The ripple increment on n qubits, scaled by (√2) ^ n, is the shift by 1 of the",
            "register of size 2 ^ n, qubit 0 least significant.",
        ),
        (_INCREMENT, _SUCCESSOR),
        base=2,
        scalars=(("2**(n/2)", "(rt 2 ^ n)"), ("1", "1")),
    ),
)
"""The families export_family tries, in order."""


def _shifts(side: Diagram, symbol: str, d: str) -> tuple[sp.Expr, ...] | None:
    """The nonzero integers ``s`` of the unary phase rules ``s d^(j - n) k`` turns of ``side``,
    each a polynomial with integer coefficients in integer symbols other than ``d`` and
    ``symbol``; None when a rule has another form."""
    index, _ = box_indices(side) or ("j", "m")
    phases = (node.phase for node in side.nodes.values())
    found = (getattr(p, "rule", None) for p in phases if p is not None)
    turns = [rule.to_sympy_turns() for rule in found if rule is not None]
    ratios = [sp.expand(turn_ratio(t, f"{d}**({index} - {symbol})*x")) for t in turns]
    symbols = _symbols(ratios)
    own = {d, symbol, *(b.index for b in side.bang_boxes.values())}
    if len(symbols) > len(NAMES) or any(
        s.name in own or not s.is_nonnegative or not s.is_integer for s in symbols
    ):
        return None
    if not all(
        r.is_Integer or (symbols and r.is_polynomial(*symbols) and _integral(r, symbols))
        for r in ratios
    ):
        return None
    return tuple(r for r in ratios if r != 0)


def _integral(value: sp.Expr, symbols: list[sp.Symbol]) -> bool:
    """Whether the polynomial ``value`` has integer coefficients."""
    return all(c.is_Integer for c in sp.Poly(value, *symbols).coeffs())


def _merged(d: Diagram) -> Diagram:
    """``d`` with each group of aligned boxes as one box over the same copies."""
    from archytaszx.diagram.bangbox import BangBoxError, chain_merged

    for root in sorted({b.align for b in d.bang_boxes.values() if b.align is not None}):
        try:
            d = chain_merged(d, root)
        except (BangBoxError, KeyError):
            continue
    return d


def _families(shifts: tuple[sp.Expr, ...]) -> Iterator[tuple[Family, tuple[sp.Expr, ...]]]:
    """The families of :data:`FAMILIES` with ``shifts`` in every order, zeros added, their sum
    zero where the family asks for it."""
    for family in FAMILIES:
        if len(shifts) <= family.arity and not (family.cancels and sp.expand(sum(shifts))):
            padded = (*shifts, *(sp.Integer(0),) * (family.arity - len(shifts)))
            for order in sorted(set(permutations(padded)), key=str):
                yield family, order


def _scaled(family: Family, sides: tuple[Diagram, Diagram], symbol: str) -> bool:
    """Whether the sides' scalars are the family's."""
    for side, (text, _) in zip(sides, family.scalars, strict=True):
        own = side.scalar.to_sympy()
        count = next((s for s in own.free_symbols if s.name == symbol), sp.Symbol(symbol))
        if simplify(own - sp.sympify(text, {"n": count})) != 0:
            return False
    return True


def _found(
    lhs: Diagram, rhs: Diagram, symbol: str
) -> tuple[Family, tuple[sp.Expr, ...], bool] | None:
    """The family whose diagrams are ``lhs`` and ``rhs``, aligned boxes merged and the scalars its
    own, its shifts, and whether in the other order."""
    d = base_dimension(lhs)
    if d is None:
        return None
    lhs, rhs = _merged(lhs), _merged(rhs)
    for flipped in (False, True):
        sides = (rhs, lhs) if flipped else (lhs, rhs)
        shifts = _shifts(sides[0], symbol, d)
        if shifts is None:
            continue
        for family, order in _families(shifts):
            if family.base is not None and d != str(family.base):
                continue
            if _scaled(family, sides, symbol) and all(
                reference(side, text, symbol, d) is not None
                for side, text in zip(sides, family.at(order).texts, strict=True)
            ):
                return family, order, flipped
    return None


@same_boundary(None)
def export_family(
    lhs: Diagram, rhs: Diagram, symbols: tuple[str, ...], name: str = "main"
) -> str | None:
    """Lean source proving ``lhs = rhs`` at every value of the one multiplicity in ``symbols``
    and every dimension by a family of :data:`FAMILIES`; None when none is the pair."""
    if len(symbols) != 1:
        return None
    found = _found(lhs, rhs, symbols[0])
    if found is None:
        return None
    family, shifts, flipped = found
    fam, lits = family.at(shifts), family.literals()
    a, b = fam.sides[::-1] if flipped else fam.sides
    names = "".join(f"{name} " for name in NAMES[: len(_symbols(shifts))])
    factors = [lean for _, lean in fam.scalars[:: -1 if flipped else 1]]
    every, given, args = "every", "∀ (d : ℕ), 0 < d → ", "d hd "
    where = "d > 0"
    if fam.base is not None:
        every, given, args, where = "the", "", "", f"dimension {fam.base}"
    first, second = factors
    equal = f"({fam.env}) {first} (famL.famExpand n) {second} (famR.famExpand n)"
    lines = [
        "/-",
        "  ArchytasZX proof export. The two sides, node ids renumbered, are the boxed diagrams",
        "  famL and famR, their dimensions powers of d and n the number of copies; boxes aligned",
        "  copy by copy are written as one box.",
        *(f"  {line}" for line in fam.says),
        f"  {fam.proof.split()[0]} proves their expansions the same tensor for every n and {every}",
        f"  {where}; famL and famR are {a} and {b} by rfl.",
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
        f"theorem {name} : {given}∀ ({names}n : ℕ),",
        f"    DEqual {equal} :=",
        f"  fun {args}{names}n => by",
        f"    rw [famL_eq, famR_eq]; exact {f'({fam.proof}).symm' if flipped else fam.proof}",
        "",
        f"end ArchytasZX.Export.{fam.ns}",
        "",
    ]
    named = {str(x.name): t for x, t in zip(_symbols(shifts), NAMES, strict=False)}
    named |= {symbols[0]: "n"} | ({} if (d := base_dimension(lhs)) is None else {str(d): "d"})
    return restated("\n".join(lines), name, (lhs, rhs), named)
