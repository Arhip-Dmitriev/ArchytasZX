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

"""Lean export of a pair whose nodes treat all labels alike but finitely many named ones, at every
dimension (``ArchytasZX/OpenPattern.lean``).

Both sides are written as templates by :mod:`~archytaszx.semantics.lean_bounded`, every leg over
the dimension ``0``, and the bases are those of
:class:`~archytaszx.semantics.pattern_width.Patterns`.
Lean builds the tables of the templates itself and its kernel compares them (``agreeT``)."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction

from archytaszx.algebra.laurent import Laurent, LaurentError, LaurentRing
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import pattern_width as pw
from archytaszx.semantics.lean_bounded import (
    _diagram,
    _list,
    _names,
    _polynomials,
    _read,
    _Side,
    _Tables,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_open import _coefficient
from archytaszx.semantics.lean_pattern_read import compare
from archytaszx.semantics.lean_stated import bound, typed, with_left_out
from archytaszx.semantics.open_width import ONE, S, W

MAX_WORK = 33_500
"""The most of :func:`_work` in an export: Lean needs about 13 GB there."""

_HEADER = """import ArchytasZX.OpenPattern

/-!
# A family of bounded width at any dimension

`{name}`: the two sides, `FL` and `FR`, are the same tensor up to the scalars `sca`, at every
dimension `d ≥ {floor}`, every count `n` and all real parameters. Each side is one template with its
copies linked in chains: `FamDiagram.famExpand n` is the diagram with `n` copies in every chain. An
open link end stands behind a phaseless `Z(1 -> 1)`.

Every node is a sum of patterns of equal legs and named labels (`PW.nN_val`), so one copy and the
outside of a side are tables of patterns that do not depend on `d` (`PW.eval_tab`). `big` compares
the tables at as many counts as the bases `bL` and `bR` have patterns, and `PW.open_pattern` turns
this into the equality at every count (Cayley-Hamilton, `OW.all_powers`).

Lean proves the statement about `FL` and `FR` as they are written here. That these are the two
diagrams of the comparison was checked by the program that wrote this file, not by Lean.
-/

namespace ArchytasZX.Export

open ArchytasZX ArchytasZX.Diagram ArchytasZX.BW ArchytasZX.OW ArchytasZX.PW

set_option maxRecDepth 100000
"""


class _Phases(_Tables):
    """The tables of both sides with the exponents of the parameters only."""

    def __init__(self, ring: LaurentRing, params: Sequence[str]) -> None:
        super().__init__(ring)
        self.params = params

    def phase(self, entries: Sequence[tuple[Fraction, Mapping[str, Fraction]]]) -> int:
        """The index of a phase vector."""
        cells = []
        for c, parts in entries:
            ks = [int(parts.get(a, Fraction(0)) * self.ring.scale) for a in self.params]
            cells.append(f"({int(c % 1 * self.ring.m)}, {_list(ks if any(ks) else [])})")
        while cells and cells[-1] == "(0, [])":
            cells.pop()
        text = _list(cells)
        if text not in self.phases:
            self.phases.append(text)
        return self.phases.index(text)


def _template(diagram: Diagram, pair: pw.Patterns) -> _Side:
    """``diagram`` as a template, its legs over the least dimension."""
    side = bw.Side(diagram.substitute({pair.dim: pair.floor}), pair.index)
    return _read(side, 1, 1, ONE)


def _pattern(p: pw.Pattern) -> str:
    """``p`` as a ``Pat``."""
    return _list(f".v {t}" if t >= 0 else f".c {-1 - t}" for t in p)


def _size(run: Mapping[pw.Pattern, Laurent]) -> tuple[int, int]:
    """The terms of the numbers of ``run`` and their integers up to the last that is not zero."""
    vectors = [v for c in run.values() for v in c.terms.values()]
    return len(vectors), sum(max(i for i, x in enumerate(v, 1) if x) for v in vectors)


def _work(pair: pw.Patterns, most: int) -> int:
    """The products of terms in ``agreeT``, 40 of integers of a copy or 10 of the outside as one,
    counted until they are more than ``most``."""
    total = Fraction(0)
    for side, basis in zip((pair.left, pair.right), pair.bases, strict=True):
        one = side.start.ring.one
        total += len(basis) * (side.shape.a * _size(side.step)[0] + _size(side.outer)[0])
        grown = {p: _size(side.grow({p: one}, side.shape.a)) for p in basis}
        ends = {p: _size(side.closed({p: one}, one)) for p in basis}
        run, scalar = side.grow(side.none(), side.shape.b), side.start
        for _count in range(pair.steps):
            for p, c in run.items():
                terms, integers = _size({p: c})
                total += terms * (grown[p][0] + ends[p][0])
                total += Fraction(integers * (grown[p][1] + 4 * ends[p][1]), 40)
            total += len(scalar.terms) * _size(side.closed(run, one))[0]
            if total > most:
                return int(total)
            run, scalar = side.grow(run, side.shape.a), scalar * side.ratio
    return int(total)


def export_pattern(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean source proving ``left = right`` at every dimension and count; :class:`NetUnsupported`
    when the pair is outside the Lean model."""
    try:
        pair = pw.patterns(left, right)
        sides = [_template(d, pair) for d in (left, right)]
    except (bw.Outside, bw.OverLimit, LaurentError) as exc:
        raise NetUnsupported(str(exc)) from exc
    if _work(pair, MAX_WORK) > MAX_WORK:
        raise NetUnsupported(
            f"its check at {pair.steps} counts takes more than {MAX_WORK} products of terms, and "
            "Lean needs more than about 13 GB of memory there"
        )
    ring = pair.left.start.ring
    symbols = [x for x in ring.names if x not in (W, S)]
    names = _names(symbols)
    params = _list([a if ring.scale == 1 else f"{a} / {ring.scale}" for a in names])
    bind = f"({' '.join(names)} : ℝ) " if names else ""
    phi, quotient, rest, primes = _polynomials(ring.m)
    tables = _Phases(ring, symbols)
    texts = [_diagram(side, tables)[0] for side in sides]
    lines = [
        _HEADER.format(name=name, floor=pair.floor),
        "/-- The phase vectors as `(e, ks)`: `e / M` turns and `ks` times the parameters. -/",
        "def cal : Cal where",
        "  dims := []",
        f"  tab := {_list(tables.phases)}",
        f"  M := {ring.m}",
        f"  phi := {_list(phi)}",
        "",
    ]
    opened = len(left.boundary_outputs) + len(left.boundary_inputs)
    slots = _list(f"({i}, [])" for i in range(opened))
    units = []
    read = (pair.left, pair.right)
    for tag, said, text, side in zip("LR", ("left", "right"), texts, read, strict=True):
        shape = side.shape
        numbers = [_coefficient(ring, t) for t in (shape.start, shape.ratio)]
        units.append(all(x == "([([], [1])], 1)" for x in numbers))
        scalar = "" if units[-1] else f", g0 := {numbers[0]}, g1 := {numbers[1]}"
        lines += [
            f"/-- The {said} side. -/",
            f"def F{tag} : FamDiagram where\n{text}",
            "",
            f"/-- The copies and the scalar of the {said} side. -/",
            f"def c{tag} : Cn := {{ a := {shape.a}, b := {shape.b}{scalar} }}",
            "",
            f"theorem fit{tag} : FitP {pair.floor} cal F{tag} :=",
            "  ⟨by decide +kernel, rfl, by decide +kernel,",
            f"    fun _ => Eq.trans (b := {slots}) rfl rfl⟩",
            "",
        ]
    for tag, basis in zip("LR", pair.bases, strict=True):
        lines += [f"def b{tag} : List Pat := {_list(map(_pattern, basis))}", ""]
    goal = [
        "1" if unit else f"(sca cal d {params} c{tag} n)"
        for tag, unit in zip("LR", units, strict=True)
    ]
    copies = [
        (f"{x.shape.a} * n" if x.shape.a != 1 else "n") + (f" + {x.shape.b}" if x.shape.b else "")
        for x in read
    ]
    counts = [c if c == "n" else f"({c})" for c in copies]
    lines += [
        f"theorem big : agreeT cal.phi {pair.floor} FL.base.bnd.length (tabs cal FL cL)",
        "    (tabs cal FR cR) bL bR = true := by",
        "  decide +kernel",
        "",
        "/-- The two sides equal at every dimension and every count. -/",
        f"theorem {name} {bind}(d : ℕ) (hd : {pair.floor} ≤ d) (n : ℕ) :",
        f"    DEqual (env cal d {params}) {goal[0]} (FL.famExpand {counts[0]})",
        f"      {goal[1]} (FR.famExpand {counts[1]}) := by",
        f"  have h := open_pattern (C := cal) {params}",
        f"    (f := {_list(quotient)}) (g := {_list(rest)}) (ps := {_list(primes)})",
        "    (by decide +kernel) (by decide) fitL fitR rfl (cl := cL) (cr := cR) big d hd n",
        *(
            f"  have h{tag} : c{tag}.a * n + c{tag}.b = {c} := by\n"
            f"    change {x.shape.a} * n + {x.shape.b} = _\n    omega"
            for tag, x, c in zip("LR", read, copies, strict=True)
        ),
        "  rw [hL, hR] at h",
        *(
            f"  rw [sca_one (c := c{tag}) rfl rfl] at h"
            for tag, unit in zip("LR", units, strict=True)
            if unit
        ),
        "  exact h",
        "",
        "end ArchytasZX.Export",
        "",
    ]
    text = "\n".join(lines)
    given = ((read[0].start, read[0].ratio), (read[1].start, read[1].ratio))
    compare(text, (left, right), given, pair.floor)
    names_of = typed(
        {pair.index: "n", pair.dim: "d"}, dict(zip(map(str, symbols), names, strict=True))
    )
    floor = bound("hd", "d", pair.dim, "≤", pair.floor)
    return with_left_out(text, name, (left, right), names_of, [floor])


__all__ = ["export_pattern"]
