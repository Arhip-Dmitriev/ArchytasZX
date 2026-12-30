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

"""Lean export of boxed equations proved over every count by one theorem about ``IDiagram`` terms.

:data:`EQUATIONS` holds the equations. :func:`export_index` writes both sides by
:func:`~archytaszx.semantics.lean_idx.templates` and compares them, their phases and scalars with
an equation's.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.diagram.bangbox import BangBoxError, free_mult_symbols
from archytaszx.diagram.graph import Diagram, GraphError
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.defined import excluded_counts
from archytaszx.semantics.lean_idx import CHECKED, IdxUnsupported, Templates, templates
from archytaszx.semantics.lean_stated import LeanText, bound


@dataclass(frozen=True)
class Equation:
    """A theorem ``DEqual env s (L.expand n) t (R.expand n)`` for every ``n >= low``: its namespace,
    proof term and environment, the texts of its sides over the count ``n`` and the dimension ``d``,
    the scalars as expressions and as Lean terms, what it says, and the dimension when it holds at
    one only."""

    ns: str
    proof: str
    env: str
    texts: tuple[str, str]
    scalars: tuple[tuple[str, str], tuple[str, str]]
    says: tuple[str, ...]
    low: int = 0
    base: int | None = None


_WALK = """
count n
g0 = F(literal 2)
g1 = Z(1 -> 2, literal 2)
g2 = X(2 -> 1, literal 2)
g3 = Z(2 -> 1, literal 2)
g4 = Ti(literal 2)
g5 = Z(1 -> 2, literal 2)
g6 = T(literal 2)
g7 = T(literal 2)
g8 = X(2 -> 1, literal 2)
g9 = Z(1 -> 2, literal 2)
g10 = Z(2 -> 1, literal 2)
g11 = Ti(literal 2)
g12 = Z(1 -> 2, literal 2)
g13 = X(1 -> 1, literal 2) phase{1: 1/2}
g14 = T(literal 2)
g15 = T(literal 2)
wire g1.out0 -- g2.in0, g3.out0 -- g4.in0, g4.out0 -- g2.in1, g0.out0 -- g5.in0
wire g5.out1 -- g6.in0, g6.out0 -- g3.in1, g1.out1 -- g7.in0, g7.out0 -- g3.in0
wire g2.out0 -- g8.in0, g8.out0 -- g9.in0, g10.out0 -- g11.in0, g11.out0 -- g8.in1
wire g5.out0 -- g12.in0, g12.out1 -- g13.in0, g13.out0 -- g14.in0, g14.out0 -- g10.in1
wire g9.out1 -- g15.in0, g15.out0 -- g10.in0
repeat n as C0 index j: g1, g2, g3, g4, g6, g8, g9, g10, g11, g13, g14
pairs P0 of C0 index m: g7
left P0: g1.out1
right P0: g3.in0
pairs P3 of C0 index m: g15
left P3: g9.out1
right P3: g10.in0
inputs g0.in0, g1.in0
outputs g12.out0, g9.out0
"""

_WALK_SHIFT = """
count n
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
f = F(literal 2)
dec = X(1 -> 1, literal 2^n) phase{k: k/2^n}
z = Z(1 -> 3, literal 2)
r = B(literal 2, literal 2^(m + 1))
zr = X(0 -> 1, literal 2)
s = B(literal 2, literal 2^(m + 1))
zs = X(0 -> 1, literal 2)
a1 = X(2 -> 1, literal 2^n)
a2 = X(2 -> 1, literal 2^n)
t = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- dec.in0, dec.out0 -- a1.in0, a1.out0 -- a2.in0
wire a2.out0 -- t.in0, t.out1 -- e.in0, f.out0 -- z.in0, z.out1 -- r.in1
wire zr.out0 -- r.in0, r.out0 -- a1.in1, z.out2 -- s.in1, zs.out0 -- s.in0
wire s.out0 -- a2.in1
repeat n as V index m: b
chain V: b.out0 -> b.in1
repeat n - 1 as R index m: r, zr
chain R: r.out0 -> r.in1
repeat n - 1 as Q index m: s, zs
chain Q: s.out0 -> s.in1
repeat n as U index m: t
chain U: t.in0 -> t.out1
inputs f.in0, b.in0
outputs z.out0, t.out0
"""

_GHZ = """
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = Z(1 -> 2, d)
g4 = X(2 -> 1, d)
wire g0.out0 -- g1.in0, g1.out0 -- g3.in0, g2.out0 -- g4.in0, g3.out1 -- g4.in1
repeat n as C0: g2, g3, g4
tree C0: g3.in0 <- g3.out0, g4.out0
outputs g3.out0, g4.out0
"""

_GHZ_SPIDER = """
count n
z = Z(0 -> 1, d)
repeat 2^n: z.out0
"""

_QRAM = """
count n
g0 = Z(1 -> 2, literal 2)
g1 = Z(1 -> 2, literal 2)
g2 = X(0 -> 1, literal 2^n) phase{k: -v*k/2^n}
g3 = S(literal 2, literal 2^j)
g4 = Z(1 -> 0, literal 1)
g5 = X(2 -> 1, literal 2)
g6 = X(1 -> 1, literal 2) phase{1: 1/2}
g7 = T(literal 2)
g8 = Z(2 -> 1, literal 2)
g9 = T(literal 2)
g10 = Ti(literal 2)
g11 = X(2 -> 1, literal 2)
wire g2.out0 -- g3.in0, g3.out1 -- g4.in0, g0.out1 -- g5.in0, g3.out0 -- g5.in1
wire g5.out0 -- g6.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in1, g1.out1 -- g9.in0
wire g9.out0 -- g8.in0, g8.out0 -- g10.in0, g10.out0 -- g11.in1
repeat n as C0: g0
repeat 2^n as C1 index v: g1, g2, g3, g4, g5, g6, g7, g8, g9, g10
repeat n as C2 index j in C1: g3, g5, g6, g7
chain C2: g3.in0 -> g3.out1
align C2 with C0
inputs g0.in0, g1.in0, g11.in0
outputs g0.out0, g1.out0, g11.out0
"""

_QRAM_PHASE = """
count n
r0 = Z(0 -> 1, literal 1)
r1 = B(literal 2, literal 2^m)
r2 = Z(1 -> 2, literal 2^n)
r3 = X(1 -> 1, literal 2^n) phase{k: v*k/2^n}
r4 = Z(1 -> 2, literal 2)
r5 = B(literal 2^n, literal 2)
r6 = B(literal 2^(n + 1), literal 2)
r7 = Z(1 -> 0, literal 2^(n + 2)) phase{3: 1/2}
r8 = F(literal 2)
r9 = Z(1 -> 2, literal 2)
r10 = F(literal 2)
r11 = F(literal 2)
r12 = F(literal 2)
r13 = S(literal 2, literal 2^m)
r14 = Z(1 -> 0, literal 1)
wire r0.out0 -- r1.in1, r1.out0 -- r2.in0, r2.out0 -- r13.in0, r13.out1 -- r14.in0
wire r2.out1 -- r3.in0, r3.out0 -- r5.in0, r4.out1 -- r5.in1, r5.out0 -- r6.in0
wire r9.out1 -- r6.in1, r6.out0 -- r7.in0
wire r8.out0 -- r9.in0, r9.out0 -- r10.in0, r10.out0 -- r11.in0, r11.out0 -- r12.in0
repeat n as V index m: r1
chain V: r1.out0 -> r1.in1
repeat 2^n as W index v: r3, r4, r5, r6, r7
repeat n as U index m: r13
chain U: r13.in0 -> r13.out1
inputs r1.in0, r4.in0, r8.in0
outputs r13.out0, r4.out0, r12.out0
"""

EQUATIONS = (
    Equation(
        "FamWalk",
        "FamWalk.famWalk n hn",
        "powE 2 (FamWalk.φw n)",
        (_WALK, _WALK_SHIFT),
        (("2**n", "(2 ^ n)"), ("2", "2")),
        (
            "The Fourier gate on the coin c, then plus 1 on the register when c is 1 and minus 1",
            "when c is 0, is the gate and the shift of the register by 2 c - 1 mod 2 ^ n.",
            "Phase vector 1 is 1/2 turn at entry 1; phase vector 2 is k / 2 ^ n turns at entry k.",
        ),
        low=1,
        base=2,
    ),
    Equation(
        "FamGhz",
        "FamGhz.famGhz d hd n",
        "powE d fun _ _ => 0",
        (_GHZ, _GHZ_SPIDER),
        (("1/sqrt(d)", "(rt d)⁻¹"), ("1/sqrt(d)", "(rt d)⁻¹")),
        (
            "The Fourier gate on one wire and a binary tree of depth n that adds each wire to a",
            "new one is the Z spider with 2 ^ n legs. No node has a phase.",
        ),
    ),
    Equation(
        "FamQram",
        "FamQram.famQram n",
        "powE 2 (FamQram.φq n)",
        (_QRAM, _QRAM_PHASE),
        (("2**(2**n/2)", "(rt 2 ^ 2 ^ n)"), ("1", "1")),
        (
            "Copy v compares n address qubits with the digits of v and adds data qubit v to the",
            "target when they agree; this is a half turn for (address - v mod 2 ^ n, data, target)",
            "= (0, 1, 1) between Fourier gates. Phase vectors, in turns at entry k:",
            "16 v + 1 is -v k / 2 ^ n, 2 is 1/2 at entry 1, 16 v + 3 is v k / 2 ^ n, 4 is 1/2 at",
            "entry 3.",
        ),
        base=2,
    ),
)
"""The equations with a theorem about ``IDiagram`` terms."""


def _plain(t: Templates) -> str:
    """The Lean text without the names."""
    return re.sub(r'⟨"[^"]*"', "⟨", t.text())


def _dimension(sides: tuple[Diagram, Diagram]) -> sp.Expr | None:
    """The one dimension symbol, or the least number above 1 when there is none."""
    legs = [p.dim.to_sympy() for d in sides for n in d.nodes.values() for p in n.outputs + n.inputs]
    names = {x for e in legs for x in e.free_symbols if not x.assumptions0.get("multiplicity")}
    used = {str(b.index) for d in sides for b in d.bang_boxes.values()}
    counts = {str(x) for d in sides for x in free_mult_symbols(d)}
    names = {x for x in names if str(x) not in used | counts}
    if len(names) > 1:
        return None
    numbers = [e for e in legs if e.is_Integer and e > 1]
    return names.pop() if names else min(numbers, default=None)


def _index(t: Templates, symbol: str) -> str:
    """The one copy index that the phases of ``t`` read, or ``v``."""
    names = {x for p in t.phases for x in p.free_symbols} - {symbol}
    return names.pop() if len(names) == 1 else "v"


def _reference(eq: Equation, base: sp.Expr, symbol: str, index: str) -> tuple[Diagram, Diagram]:
    """The sides of ``eq`` over the count ``symbol`` at the dimension ``base``, with ``index`` for
    the index ``v``."""
    from archytaszx.repl.parser import parse_dsl

    own = {"n": symbol, "d": str(base) if base.is_Symbol else "d", "v": index}
    head = "" if eq.base is not None else f"dim {own['d']}"
    out = []
    for text in eq.texts:
        ref = parse_dsl(head + re.sub(r"\b[ndv]\b", lambda m: own[m[0]], text))
        out.append(ref if head == "" or base.is_Symbol else ref.substitute({"d": int(base)}))
    return out[0], out[1]


def _scalar_is(side: Diagram, text: str, base: sp.Expr, symbol: str) -> bool:
    """Whether the scalar of ``side`` is ``text`` and no box has a copy scalar."""
    if any(b.copy_scalar is not None for b in side.bang_boxes.values()):
        return False
    own = side.scalar.to_sympy()
    names = {x.name: x for x in own.free_symbols}
    want = sp.sympify(text, {"n": names.get(symbol, sp.Symbol(symbol)), "d": base})
    return bool(simplify(own - want) == 0)


@same_boundary(None)
def export_index(
    lhs: Diagram, rhs: Diagram, symbols: tuple[str, ...], name: str = "main", floor: int = 0
) -> str | None:
    """Lean source proving ``lhs = rhs`` at every count from ``floor`` on by an equation
    of :data:`EQUATIONS`; None when none is the pair."""
    if len(symbols) != 1 or lhs.parameters or rhs.parameters:
        return None
    from archytaszx.repl.parser import ParseError

    symbol = symbols[0]
    base, out = _dimension((lhs, rhs)), excluded_counts(lhs, rhs, symbol)
    if base is None or out is None:
        return None
    lhs, rhs = lhs.copy(), rhs.copy()
    for side in (lhs, rhs):
        side.set_divisors(())
    for flipped in (False, True):
        sides = (rhs, lhs) if flipped else (lhs, rhs)
        for eq in EQUATIONS:
            if eq.low > floor or (eq.base is not None and base != eq.base):
                continue
            if any(
                len(d.nodes) != text.count(" = ") for d, text in zip(sides, eq.texts, strict=True)
            ):
                continue
            if not all(
                _scalar_is(d, s, base, symbol) for d, (s, _) in zip(sides, eq.scalars, strict=True)
            ):
                continue
            try:
                own, low = templates(sides, symbol, base)
                ref, _ = templates(
                    _reference(eq, base, symbol, _index(own[0], symbol)), symbol, base
                )
            except (IdxUnsupported, BangBoxError, GraphError, ParseError):
                continue
            if (
                low == eq.low
                and own[0].phases == ref[0].phases
                and [_plain(t) for t in own] == [_plain(t) for t in ref]
            ):
                return _text(eq, own, base, flipped, name, [x for x in out if x >= eq.low], symbol)
    return None


def _text(
    eq: Equation,
    sides: list[Templates],
    base: sp.Expr,
    flipped: bool,
    name: str,
    out: Sequence[int] = (),
    count: str = "n",
) -> str:
    """The Lean file of ``eq`` for the terms ``sides`` at the dimension ``base``, without the
    values ``out`` of the symbol ``count``."""
    where = [bound(f"h_def{i}", "n", count, "≠", x) for i, x in enumerate(out)]
    held = [h.text for h in where]
    order = (1, 0) if flipped else (0, 1)
    terms = [f"{eq.scalars[i][1]} ({'idxR' if i else 'idxL'}.expand n)" for i in order]
    free = eq.base is None and base.is_Symbol
    dims = "(d : ℕ) (hd : 0 < d) " if free else ""
    given = [*([bound("hn", "n", count, "≤", eq.low)] if eq.low else []), *where]
    low = "".join(f" {h.printed()}" for h in given)
    goal = f"DEqual ({eq.env}) {terms[0]} {terms[1]}"
    proof = f"({eq.proof}).symm" if flipped else eq.proof
    if eq.base is None and not free:
        goal = re.sub(r"\bd\b", str(base), goal)
        proof = re.sub(r"\bhd\b", "(by decide)", re.sub(r"\bd\b", str(base), proof))
    dimension = "every dimension d > 0" if free else f"dimension {base}"
    lines = [
        "/-",
        "  ArchytasZX proof export. idxL and idxR list the nodes, wires and boundary slots of",
        "  the two boxed diagrams by index words. The step from the boxed diagrams to idxL and",
        "  idxR is made by the program and not proved in Lean: it compared their copies, not",
        f"  their scalars, with its own expansion at n = {eq.low}, ..., {eq.low + CHECKED - 1}.",
        *(f"  {line}" for line in eq.says),
        f"  {eq.proof.split()[0]} proves the expansions of idxL and idxR, with the scalars of both",
        f"  sides, the same tensor for every n >= {eq.low} and {dimension}.",
        *([f"  The scalars are defined where {', '.join(held)}."] if held else []),
        "-/",
        "",
        "import ArchytasZX",
        "",
        f"namespace ArchytasZX.Export.{eq.ns}",
        "",
        "open ArchytasZX ArchytasZX.IDiagram",
        "",
        "def idxL : IDiagram :=",
        f"  {sides[0].text()}",
        "",
        "def idxR : IDiagram :=",
        f"  {sides[1].text()}",
        "",
        f"theorem idxL_expand (n : ℕ) : idxL.expand n = {eq.ns}.L.expand n := rfl",
        "",
        f"theorem idxR_expand (n : ℕ) : idxR.expand n = {eq.ns}.R.expand n := rfl",
        "",
        f"theorem {name} {dims}(n : ℕ){low} :",
        f"    {goal} := by",
        f"  rw [idxL_expand, idxR_expand]; exact {proof}",
        "",
        f"end ArchytasZX.Export.{eq.ns}",
        "",
    ]
    return LeanText("\n".join(lines), given)
