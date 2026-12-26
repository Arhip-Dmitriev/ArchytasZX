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

"""Lean output for two sides whose boxes have the same count, the copies holding boundary legs
(ArchytasZX/FamCells.lean). Each side is a ``FamDiagram``; one copy of the boxes with the link
ports open and the part outside with the link ends open are proved equal to the other side's by
the verified normaliser (lean_sym.export_symbolic), and ``cells_diagrams`` closes every count."""

from __future__ import annotations

import itertools
from collections.abc import Sequence
from dataclasses import dataclass

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.graph import Diagram, PortRef
from archytaszx.semantics.lean_chainfam import LPort, _lnat, _lp, _lport
from archytaszx.semantics.lean_meet import _BINDER, _count, _flat, _head, _Pieces, _PNet, _wires

MAX_LINKS = 3
"""The most links whose orders are tried."""

Row = tuple[int, str, int, int]
"""A Lean node: id, kind, outputs, inputs."""


@dataclass
class _Fam:
    """One side: its nodes, phases, wires off the links, boundary, boxes, links with their ends
    ``(l1, l2, e1, e2)``, and its scalar as ``a r^count``."""

    nodes: list[Row]
    phases: dict[int, PhaseVector]
    wires: list[tuple[LPort, LPort]]
    outs: list[LPort]
    ins: list[LPort]
    boxes: list[list[int]]
    links: list[tuple[LPort, LPort, LPort, LPort]]
    held: bool
    a: sp.Expr
    r: sp.Expr

    def part(self, inside: bool) -> _PNet:
        """Lean's ``cell`` or ``rest`` as a network, its slots first."""
        boxed = {x for xs in self.boxes for x in xs}
        nodes = [n for n in self.nodes if (n[0] in boxed) == inside]
        wires = [w for w in self.wires if (w[0][0] in boxed) == inside]
        first, second = (0, 1) if inside else (3, 2)
        slots = [
            *(q for q in (*self.outs, *self.ins) if (q[0] in boxed) == inside),
            *(ln[first] for ln in self.links),
            *(ln[second] for ln in self.links),
        ]
        label = {q: i for i, q in enumerate(slots)}
        for j, w in enumerate(wires):
            label[w[0]] = label[w[1]] = len(slots) + j
        try:
            rows = [
                (
                    k,
                    tuple(label[(x, True, i)] for i in range(no)),
                    tuple(label[(x, False, i)] for i in range(ni)),
                )
                for x, k, no, ni in nodes
            ]
        except KeyError as exc:
            raise PathSumUnsupported("a wire enters a box off its links") from exc
        net = (rows, [len(slots) + j for j in range(len(wires))], list(range(len(slots))))
        return _PNet(net, tuple(self.phases.get(x) for x, *_ in nodes))


def _fam(d: Diagram, index: sp.Symbol, count: sp.Expr) -> _Fam:
    """``d`` as a family; :class:`PathSumUnsupported` outside plain linked node boxes."""
    _, nodes, phases = _flat(d)
    boxes = [d.bang_boxes[b] for b in sorted(d.bang_boxes)]
    per = sp.Integer(1)
    for box in boxes:
        if (
            box.cyclic
            or box.port_scope
            or box.index is not None
            or box.parent is not None
            or box.pair_of is not None
            or box.tree
            or box.feed is not None
            or box.align is not None
        ):
            raise PathSumUnsupported("a box is not a plain linked node box")
        if box.copy_scalar is not None:
            per *= sp.sympify(box.copy_scalar.to_sympy())
    links = [(_lport(a), _lport(b)) for box in boxes for a, b in box.links]
    ports = {q for ab in links for q in ab}
    nid = 1 + max(x for x, *_ in nodes)
    size = len(nodes)
    wires: list[tuple[LPort, LPort]] = []
    ends: dict[LPort, LPort] = {}

    def hold(*at: LPort) -> int:
        nonlocal nid
        nodes.append((nid, "Z", 1, 1))
        for q in at:
            ends[q] = (nid, not q[1], 0)
        nid += 1
        return nid - 1

    for w in sorted(d.wires, key=lambda w: w.sort_key()):
        a, b = _lport(w.a), _lport(w.b)
        if a in ports and b in ports:
            hold(a, b)
        elif a in ports or b in ports:
            ends[a if a in ports else b] = b if a in ports else a
        else:
            wires.append((a, b))

    def slots(refs: Sequence[PortRef]) -> list[LPort]:
        out = []
        for q in map(_lport, refs):
            out.append((hold(q), q[1], 0) if q in ports else q)
        return out

    outs, ins = slots(d.boundary_outputs), slots(d.boundary_inputs)
    if set(ends) != ports:
        raise PathSumUnsupported("a link port on no wire")
    scalar = sp.sympify(d.scalar.to_sympy())
    ratio = simplify(scalar.subs(index, index + 1) / scalar)
    if index in ratio.free_symbols:
        raise PathSumUnsupported("the scalar does not grow by a fixed ratio per copy")
    p, r = count.coeff(index, 1), count.coeff(index, 0)
    if p != 1 and simplify(ratio - 1) != 0:
        raise PathSumUnsupported("a growing scalar with several copies per step")
    return _Fam(
        nodes,
        phases,
        wires,
        outs,
        ins,
        [sorted(int(x) for x in box.node_scope) for box in boxes],
        [(a, b, ends[a], ends[b]) for a, b in links],
        len(nodes) > size,
        simplify(scalar.subs(index, 0) / ratio**r),
        simplify(ratio * per),
    )


def _family(tag: str, s: _Fam, pieces: _Pieces) -> list[str]:
    """The Lean definition of a side."""
    nodes = ", ".join(
        f"⟨{x}, .{k}, 0, {pieces.phase(s.phases.get(x))}, {_lnat([0] * no)}, {_lnat([0] * ni)}⟩"
        for x, k, no, ni in s.nodes
    )
    boxes = ", ".join(f"⟨{i}, 0, none, {_lnat(xs)}, []⟩" for i, xs in enumerate(s.boxes))
    links = ",\n      ".join("⟨" + ", ".join(map(_lp, ln)) + "⟩" for ln in s.links)
    return [
        f"/-- The {'left' if tag == 'A' else 'right'} side with its boxes. -/",
        f"def F{tag} : FamDiagram where",
        f"  base :=\n    {{ nodes := [{nodes}],\n      wires := [{_wires(s.wires)}],",
        f"      outs := [{', '.join(map(_lp, s.outs))}],",
        f"      ins := [{', '.join(map(_lp, s.ins))}],\n      boxes := [{boxes}] }}",
        f"  links := [{links}]",
        "",
    ]


def export_cells(left: Diagram, right: Diagram, index: sp.Symbol, name: str) -> str:
    """Lean 4 source proving ``left = right`` over the diagrams at every value of ``index`` from
    one copy of each side's boxes and the parts outside them; :class:`PathSumUnsupported` when
    the counts differ or a piece is not proved."""
    from archytaszx.semantics.kernel import _var

    if _count(left, index) != _count(right, index):
        raise PathSumUnsupported("the two sides differ in count")
    p, r = _count(left, index)
    dim = _flat(left)[0]
    if str(dim) != str(_flat(right)[0]):
        raise PathSumUnsupported("the two sides differ in dimension")
    count = sp.Integer(p) * index + r
    a, b = _fam(left, index, count), _fam(right, index, count)
    if len(a.links) != len(b.links) or len(a.links) > MAX_LINKS:
        raise PathSumUnsupported("the boxes differ in links, or have too many")
    cell_a, rest_a = a.part(True), a.part(False)
    reasons: list[str] = []
    for order in itertools.permutations(b.links):
        b.links = list(order)
        cell_b, rest_b = b.part(True), b.part(False)
        if any(len(x.net[2]) != len(y.net[2]) for x, y in ((cell_a, cell_b), (rest_a, rest_b))):
            raise PathSumUnsupported("the copies differ in boundary legs")
        pieces = _Pieces(dim)
        try:
            cell = pieces.add("PC", cell_a, a.r, cell_b, b.r)
            rest = pieces.add("PR", rest_a, a.a, rest_b, b.a)
            break
        except PathSumUnsupported as exc:
            reasons.append(str(exc))
    else:
        raise PathSumUnsupported("; ".join(dict.fromkeys(reasons)))
    notes = [
        "`FA` and `FB` are the two sides with their boxes, as written"
        + (" but for" if a.held or b.held else "."),
        *(
            ["a phaseless Z(1 -> 1) node on each chain end that is open or meets a chain end."]
            if a.held or b.held
            else []
        ),
        "`main` gives their expansions equal at every index. `PC` proves one copy of the boxes",
        "with the link ports open, `PR` the part outside the boxes with the link ends open, both",
        "by the normaliser; `cells_diagrams` replaces the copies one by one.",
    ]
    lines, bind, env, _ = _head("Boxes equal copy by copy", notes, pieces)
    nv = _var(str(index))
    hyp = "".join(f" {m[1]}" for m in _BINDER.finditer(bind))
    dk = "(by decide +kernel)"
    ks = [len(cell_a.net[2]), len(rest_a.net[2])]
    goals = [
        (f"(FA.{part} 0).toNet {k}", f"(FB.{part} 0).toNet {k}")
        for part, k in zip(("cell 0", "rest"), ks, strict=True)
    ]
    times = nv if (p, r) == (1, 0) else f"({nv} + {r})" if p == 1 else f"({nv} * {p} + {r})"
    lines += [*_family("A", a, pieces), *_family("B", b, pieces)]
    for tag, piece, goal in (("cell", cell, goals[0]), ("rest", rest, goals[1])):
        lines += [
            (
                f"theorem {tag}{bind} :\n    Equal {env} {piece.left} ({goal[0]})\n"
                f"      {piece.right} ({goal[1]}) := by"
            ),
            piece.moved(goal, env),
        ]
    lines += [
        "/-- The two sides equal at every index. -/",
        f"theorem {name}{bind} ({nv} : ℕ) :",
        f"    DEqual {env} ({rest.left} * ({cell.left}) ^ {times}) (FA.famExpand {times})",
        f"      ({rest.right} * ({cell.right}) ^ {times}) (FB.famExpand {times}) :=",
        f"  FamDiagram.cells_diagrams (ds := {_lnat([0] * len(a.links))})",
        f"    {' '.join([dk] * 7)}",
        "    (fun _ _ => rfl)",
        *["    (by unfold Diagram.portsOK; decide +kernel)"] * 4,
        f"    (cell{hyp}) (rest{hyp}) {times}",
        "",
        "end ArchytasZX.Export",
        "",
    ]
    return "\n".join(lines)


__all__ = ["export_cells"]
