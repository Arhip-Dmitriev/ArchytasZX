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

"""Lean export of a pair whose copies are integer maps of the labels, at every
dimension (``ArchytasZX/Affine.lean``).

Both sides are written as templates by :mod:`~archytaszx.semantics.lean_bounded`, every leg over
the dimension ``0``. Lean sums the inner wires of the templates itself; the matrices of
:mod:`~archytaszx.semantics.affine_width`, read from the templates in the same order, come with
the coefficients that turn the rows found by Lean into them and back."""

from __future__ import annotations

from collections.abc import Sequence

from archytaszx.algebra.laurent import LaurentError
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import affine_width as aw
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics.lean_bounded import (
    Port,
    _diagram,
    _list,
    _names,
    _polynomials,
    _read,
    _Side,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_open import _coefficient, _terms
from archytaszx.semantics.lean_pattern import _Phases
from archytaszx.semantics.lean_pattern_read import compare
from archytaszx.semantics.lean_stated import bound, typed, with_left_out
from archytaszx.semantics.open_width import ONE, S, W

_HEADER = """import ArchytasZX.Affine

/-!
# A family of integer linear copies at any dimension

`{name}`: the two sides, `FL` and `FR`, are the same tensor up to the scalars `sca`, at every
dimension `d ≥ 1`, every count `n` and all real parameters. Each side is one template with its
copies linked in chains: `FamDiagram.famExpand n` is the diagram with `n` copies in every chain. An
open link end stands behind a phaseless `Z(1 -> 1)`.

A copy is a power of `s = 1/√d` where integer rows vanish modulo `d` (`AF.part_fr`). `sL` and `sR`
hold these rows as matrices: the copy is `c = M a`, the outside is `a = E c + B x` and
`G c + H x = 0` for the open legs `x`; `U`, `V`, `X` and `Y` turn the rows into each other.
`big` compares the matrices on the open legs at the first counts and checks the recurrence `cs` of
the powers of both copies, and `AF.open_affine` turns this into the equality at every count and
every dimension.

Lean proves the statement about `FL` and `FR` as they are written here. That these are the two
diagrams of the comparison was checked by the program that wrote this file, not by Lean.
-/

namespace ArchytasZX.Export

open ArchytasZX ArchytasZX.Diagram ArchytasZX.BW ArchytasZX.OW ArchytasZX.AF

set_option maxRecDepth 100000
"""


def _linear(side: _Side) -> aw.Linear:
    """The matrices of a template, its rows in the order in which Lean finds them."""
    boxed = {x for scope in side.boxes for x in scope}
    slots = [*side.outs, *side.ins]
    w = len(side.links)

    def part(inner: bool, first: Sequence[Port], last: Sequence[Port], opened: int) -> aw.Form:
        wires = [x for x in side.wires if (x[0][0] in boxed) == inner]
        m = len(wires)
        place: dict[Port, int] = {}
        for i, q in enumerate((*first, *last, *slots[:opened]), m):
            place.setdefault(q, i)
        place.update({q: i for i, wire in enumerate(wires) for q in wire})
        nodes = [
            (
                node.kind,
                len(node.outs),
                [place[x, True, i] for i in range(len(node.outs))]
                + [place[x, False, i] for i in range(len(node.ins))],
            )
            for x, node in sorted(side.nodes.items())
            if (x in boxed) == inner
        ]
        return aw.form(nodes, m, m + 2 * w + opened)

    copy = part(True, [x[1] for x in side.links], [x[0] for x in side.links], 0)
    outside = part(False, [x[3] for x in side.links], [x[2] for x in side.links], len(slots))
    return aw.linear(copy, outside, w, len(slots))


def _matrix(rows: aw.Rows) -> str:
    return _list(map(_list, rows))


def _data(m: aw.Linear, count: int) -> str:
    """``m`` as an ``Sd``, its rows on the open legs padded to ``count``."""
    pad: aw.Rows = [[] for _ in range(count - len(m.h))]
    cells = [
        ("w", str(m.w)),
        ("e", str(m.power)),
        ("o", str(m.outer)),
        *zip("MEBGH", map(_matrix, (m.m, m.e, m.b, m.g, m.h)), strict=True),
        ("U", _matrix(m.there[0])),
        ("V", _matrix(m.back[0])),
        ("X", _matrix([*m.there[1], *pad])),
        ("Y", _matrix(m.back[1])),
    ]
    return "\n".join(f"  {x} := {text}" for x, text in cells)


def export_affine(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean source proving ``left = right`` at every dimension and count; :class:`NetUnsupported`
    when the pair is outside the Lean model."""
    try:
        pair = aw.affine(left, right)
        sides = [
            _read(bw.Side(d.substitute({pair.dim: 1}), pair.index), 1, 1, ONE)
            for d in (left, right)
        ]
        read = [_linear(side) for side in sides]
    except (bw.Outside, bw.OverLimit, LaurentError) as exc:
        raise NetUnsupported(str(exc)) from exc
    if pair.differ:
        raise NetUnsupported(pair.differ)
    ring = pair.left.start.ring
    symbols = [x for x in ring.names if x not in (W, S)]
    names = _names(symbols)
    params = _list([a if ring.scale == 1 else f"{a} / {ring.scale}" for a in names])
    bind = f"({' '.join(names)} : ℝ) " if names else ""
    phi, quotient, rest, primes = _polynomials(ring.m)
    tables = _Phases(ring, symbols)
    texts = [_diagram(side, tables)[0] for side in sides]
    lines = [
        _HEADER.format(name=name),
        "/-- The phase vectors as `(e, ks)`: `e / M` turns and `ks` times the parameters. -/",
        "def cal : Cal where",
        "  dims := []",
        f"  tab := {_list(tables.phases)}",
        f"  M := {ring.m}",
        f"  phi := {_list(phi)}",
        "",
    ]
    slots = _list(f"({i}, [])" for i in range(len(left.boundary_outputs + left.boundary_inputs)))
    units, copies = [], []
    count = max(len(m.h) for m in read)
    both = zip("LR", ("left", "right"), texts, (pair.left, pair.right), read, strict=True)
    for tag, said, text, side, m in both:
        numbers = [_coefficient(ring, _terms(x)) for x in (side.start, side.ratio)]
        units.append(all(x == "([([], [1])], 1)" for x in numbers))
        scalar = "" if units[-1] else f", g0 := {numbers[0]}, g1 := {numbers[1]}"
        many = {0: "0", 1: "n"}.get(side.a, f"{side.a} * n")
        copies.append((side.a, side.b, f"{many} + {side.b}" if side.b else many))
        lines += [
            f"/-- The {said} side. -/",
            f"def F{tag} : FamDiagram where\n{text}",
            "",
            f"/-- The copies and the scalar of the {said} side. -/",
            f"def c{tag} : Cn := {{ a := {side.a}, b := {side.b}{scalar} }}",
            "",
            f"/-- The matrices of the {said} side. -/",
            f"def s{tag} : AF.Sd where\n{_data(m, count)}",
            "",
            f"theorem fit{tag} : FitA cal F{tag} s{tag} {count} :=",
            "  ⟨by decide +kernel, rfl, by decide +kernel,",
            f"    fun _ => Eq.trans (b := {slots}) rfl rfl⟩",
            "",
        ]
    goal = [
        "1" if unit else f"(sca cal d {params} c{tag} n)"
        for tag, unit in zip("LR", units, strict=True)
    ]
    counts = [c if c in ("n", "0") else f"({c})" for _a, _b, c in copies]
    lines += [
        f"theorem big : agreeS {count} sL sR cL cR {pair.factor} {_list(pair.terms)} = true := by",
        "  decide +kernel",
        "",
        "theorem scalars : agreeC cal.phi sL sR cL cR = true := by decide +kernel",
        "",
        "/-- The two sides equal at every dimension and every count. -/",
        f"theorem {name} {bind}(d : ℕ) (hd : 1 ≤ d) (n : ℕ) :",
        f"    DEqual (env cal d {params}) {goal[0]} (FL.famExpand {counts[0]})",
        f"      {goal[1]} (FR.famExpand {counts[1]}) := by",
        f"  have h := open_affine (C := cal) {params}",
        f"    (f := {_list(quotient)}) (g := {_list(rest)}) (ps := {_list(primes)})",
        "    (by decide +kernel) fitL fitR rfl (cl := cL) (cr := cR) big scalars d hd n",
        *(
            f"  have h{tag} : c{tag}.a * n + c{tag}.b = {c} := by\n"
            f"    change {a} * n + {b} = _\n    omega"
            for tag, (a, b, c) in zip("LR", copies, strict=True)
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
    given = ((pair.left.start, pair.left.ratio), (pair.right.start, pair.right.ratio))
    compare(text, (left, right), given, 1)
    names_of = typed(
        {pair.index: "n", pair.dim: "d"}, dict(zip(map(str, symbols), names, strict=True))
    )
    floor = bound("hd", "d", pair.dim, "≤", 1)
    return with_left_out(text, name, (left, right), names_of, [floor])


__all__ = ["export_affine"]
