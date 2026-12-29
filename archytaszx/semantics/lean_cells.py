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
the verified normaliser (lean_sym.export_symbolic), and ``cells_diagrams`` closes every count;
``cells_indexed`` (ArchytasZX/FamCellsIndex.lean) when a phase reads the copy index. Wires from
outside into every copy are first put on chains of spiders (ArchytasZX/FamHub.lean)."""

from __future__ import annotations

import itertools
import re
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.graph import Diagram, PortRef
from archytaszx.semantics.lean_chainfam import LPort, _lnat, _lp, _lport
from archytaszx.semantics.lean_meet import _BINDER, _count, _flat, _head, _Pieces, _PNet, _wires
from archytaszx.semantics.lean_net import parameter_name

MAX_LINKS = 3
"""The most links whose orders are tried."""

COPY = "copy"
"""The copy index of every box in the export."""

_COPY = parameter_name(COPY)
"""Its Lean name."""

Row = tuple[int, str, int, int]
"""A Lean node: id, kind, outputs, inputs."""


@dataclass
class Open:
    """A box-free Lean diagram."""

    nodes: list[Row]
    phases: Mapping[int, PhaseVector]
    wires: list[tuple[LPort, LPort]]
    outs: list[LPort]
    ins: list[LPort]

    def net(self) -> _PNet:
        """Lean's ``toNet`` at the offset of the boundary."""
        slots = [*self.outs, *self.ins]
        label = {q: i for i, q in enumerate(slots)}
        for j, w in enumerate(self.wires):
            label[w[0]] = label[w[1]] = len(slots) + j
        try:
            rows = [
                (
                    k,
                    tuple(label[(x, True, i)] for i in range(no)),
                    tuple(label[(x, False, i)] for i in range(ni)),
                )
                for x, k, no, ni in self.nodes
            ]
        except KeyError as exc:
            raise PathSumUnsupported("a wire enters a box off its links") from exc
        net = (rows, [len(slots) + j for j in range(len(self.wires))], list(range(len(slots))))
        return _PNet(net, tuple(self.phases.get(x) for x, *_ in self.nodes))

    def lean(self, pieces: _Pieces) -> str:
        """The Lean literal."""
        nodes = ", ".join(
            f"⟨{x}, .{k}, 0, {pieces.phase(self.phases.get(x))}, {_lnat([0] * no)}, "
            f"{_lnat([0] * ni)}⟩"
            for x, k, no, ni in self.nodes
        )
        return (
            f"{{ nodes := [{nodes}],\n    wires := [{_wires(self.wires)}],\n"
            f"    outs := [{', '.join(map(_lp, self.outs))}],\n"
            f"    ins := [{', '.join(map(_lp, self.ins))}] }}"
        )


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
    held: list[int]
    """The nodes added at chain ends."""
    a: sp.Expr
    r: sp.Expr
    cut: int = 0
    """The first id the cut of wires into the box adds, ``0`` for no cut."""
    whole: _Fam | None = None
    """The side before the cut."""
    back: bool = False
    """Whether the cut's chains run from the last copy to the first."""

    def entered(self) -> bool:
        """Whether a wire off the links joins a boxed node to one outside its boxes."""
        sets = [set(xs) for xs in self.boxes]
        return any((p[0] in xs) != (q[0] in xs) for p, q in self.wires for xs in sets)

    def part(self, inside: bool) -> _PNet:
        """Lean's ``cell`` or ``rest`` as a network, its slots first."""
        first, second = self.ends(inside)
        return self.opened(inside, [*self.own(inside), *first, *second], []).net()

    def own(self, inside: bool) -> list[LPort]:
        """The slots inside the boxes, or those outside."""
        boxed = {x for xs in self.boxes for x in xs}
        return [q for q in (*self.outs, *self.ins) if (q[0] in boxed) == inside]

    def ends(self, inside: bool) -> tuple[list[LPort], list[LPort]]:
        """The ports ``l1`` and ``l2`` of the links, or the ends ``e2`` and ``e1``."""
        first, second = (0, 1) if inside else (3, 2)
        return [ln[first] for ln in self.links], [ln[second] for ln in self.links]

    def opened(self, inside: bool, outs: Sequence[LPort], ins: Sequence[LPort]) -> Open:
        """One copy of the boxes, or the part outside, with the boundary given."""
        boxed = {x for xs in self.boxes for x in xs}
        return Open(
            [n for n in self.nodes if (n[0] in boxed) == inside],
            self.phases,
            [w for w in self.wires if (w[0][0] in boxed) == inside],
            list(outs),
            list(ins),
        )


def _fam(d: Diagram, index: sp.Symbol, count: sp.Expr) -> _Fam:
    """``d`` as a family; :class:`PathSumUnsupported` outside plain linked node boxes."""
    _, nodes, phases = _flat(d)
    if any(COPY in map(str, q.free_symbols) for q in phases.values()):
        raise PathSumUnsupported(f"a parameter is called {COPY}")
    boxes = [d.bang_boxes[b] for b in sorted(d.bang_boxes)]
    per = sp.Integer(1)
    for box in boxes:
        if (
            box.cyclic
            or box.port_scope
            or box.parent is not None
            or box.pair_of is not None
            or box.tree
            or box.feed is not None
            or box.align is not None
        ):
            raise PathSumUnsupported("a box is not a plain linked node box")
        if box.copy_scalar is not None:
            per *= sp.sympify(box.copy_scalar.to_sympy())
        if box.index is not None:
            if box.index in map(str, per.free_symbols):
                raise PathSumUnsupported("a copy scalar reads the copy index")
            for x in map(int, box.node_scope):
                if x in phases:
                    phases[x] = phases[x].substitute({box.index: sp.Symbol(COPY)})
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
            wires.append((b, a) if b[1] and not a[1] else (a, b))

    def slots(refs: Sequence[PortRef]) -> list[LPort]:
        out = []
        for q in map(_lport, refs):
            out.append((hold(q), q[1], 0) if q in ports else q)
        return out

    ins = slots(d.boundary_inputs)
    outs = slots(d.boundary_outputs)
    if set(ends) != ports:
        raise PathSumUnsupported("a link port on no wire")
    scalar = sp.sympify(d.scalar.to_sympy())
    ratio = simplify(scalar.subs(index, index + 1) / scalar)
    if index in ratio.free_symbols:
        raise PathSumUnsupported("the scalar does not grow by a fixed ratio per copy")
    p, r = count.coeff(index, 1), count.coeff(index, 0)
    if p != 1 and simplify(ratio - 1) != 0:
        raise PathSumUnsupported("a growing scalar with several copies per step")
    boxed = {int(x) for box in boxes for x in box.node_scope}
    if any((a[0] in boxed) != (b[0] in boxed) for a, b in wires):
        if len(boxes) != 1 or boxes[0].index is not None:
            raise PathSumUnsupported("wires into several boxes, or into one with an index")
        wires = [(b, a) if a[0] in boxed and b[0] not in boxed else (a, b) for a, b in wires]
        cut = nid
    else:
        cut = 0
    side = _Fam(
        nodes,
        phases,
        wires,
        outs,
        ins,
        [sorted(int(x) for x in box.node_scope) for box in boxes],
        [(a, b, ends[a], ends[b]) for a, b in links],
        [x for x, *_ in nodes[size:]],
        simplify(scalar.subs(index, 0) / ratio**r),
        simplify(ratio * per),
        cut,
    )
    return _cut(side, False) if cut else side


def _cut(d: _Fam, back: bool) -> _Fam:
    """Lean's ``Diagram.cut``: each wire into the box on a chain of spiders, those links before
    the links ``d`` has (``Diagram.cutL``)."""
    boxed = set(d.boxes[0])
    rows = {n[0]: n for n in d.nodes}
    knots: list[Row] = []
    caps: list[Row] = []
    wires, links, hubs = [], [], []
    for j, (a, b) in enumerate(d.wires):
        x = d.cut + 2 * j
        if a[0] in boxed or b[0] not in boxed:
            wires.append((a, b))
            continue
        kind = rows[a[0]][1]
        if not a[1] or kind not in ("Z", "X"):
            raise PathSumUnsupported("a wire into the box from no output of a spider")
        knots.append((x, kind, 2, 1))
        caps.append((x + 1, kind, 0, 1))
        wires.append(((x, True, 1), b))
        ends = [((x, True, 0), (x + 1, False, 0)), ((x, False, 0), a)]
        (l1, e1), (l2, e2) = reversed(ends) if back else ends
        links.append((l1, l2, e1, e2))
        hubs.append(a[0])
    if len(set(hubs)) != len(hubs):
        raise PathSumUnsupported("a spider with two wires into the box")
    return replace(
        d,
        nodes=[*d.nodes, *knots, *caps],
        wires=wires,
        boxes=[[*d.boxes[0], *(x for x, *_ in knots)]],
        links=[*links, *d.links],
        whole=d,
        back=back,
    )


def orders(a: _Fam, b: _Fam) -> Iterator[None]:
    """Puts the links of a side without a cut in every order and turns the chains of one with."""
    side = b if b.whole is None else a
    other = a if side is b else b
    for back in (False, True) if other.whole is not None else (False,):
        if other.whole is not None:
            other.links, other.back = _cut(other.whole, back).links, back
        if side.whole is not None:
            yield
            continue
        for links in itertools.permutations(side.links):
            side.links = list(links)
            yield


def expansion(tag: str, s: _Fam, times: str) -> str:
    """A side at every count in the claim."""
    if s.whole is None:
        return f"(F{tag}.famExpand {times})"
    if s.whole.links:
        return f"((D{tag}.linked L{tag}).famExpand {times})"
    return f"(D{tag}.expandK fun _ => {times})"


def claim(
    head: tuple[str, str, str],
    ends: tuple[str, str],
    a: _Fam,
    b: _Fam,
    times: str,
    proof: Sequence[str],
) -> list[str]:
    """The theorem over the two sides, the nodes added at chain ends taken away: ``head`` its name,
    binders and environment, ``ends`` the scalars, ``proof`` the proof with these nodes."""
    name, bind, env = head
    written = [expansion("A", a, times), expansion("B", b, times)]
    sides = [s if s.whole is None else s.whole for s in (a, b)]
    added = [[] if s.entered() else s.held for s in sides]
    held = f"{name}_held" if any(added) else name
    lines = [
        "/-- The two sides equal at every index. -/",
        f"theorem {held}{bind} :",
        f"    DEqual {env} {ends[0]} {written[0]}",
        f"      {ends[1]} {written[1]} :=",
        *uncut(a, b, times, proof),
        "",
    ]
    if not any(added):
        return lines
    thin = [f"({x}.thinAll {_lnat(xs)})" if xs else x for x, xs in zip(written, added, strict=True)]
    given = " ".join([held, *(m[1] for m in _BINDER.finditer(bind))])
    steps = [side for side, xs in zip(("left", "right"), added, strict=True) if xs]
    for side in steps:
        checks = " ".join(["(by decide +kernel)"] * 3)
        given = f"FamDiagram.thin_{side} {checks} (fun _ => rfl)\n    ({given})"
    return [
        *lines,
        "/-- The two sides equal at every index, the added nodes taken away. -/",
        f"theorem {name}{bind} :",
        f"    DEqual {env} {ends[0]} {thin[0]}",
        f"      {ends[1]} {thin[1]} :=",
        f"  {given}",
        "",
    ]


def _bool(s: _Fam) -> str:
    """The direction of a cut in Lean."""
    return str(s.back).lower()


def uncut(a: _Fam, b: _Fam, times: str, proof: Sequence[str]) -> list[str]:
    """The proof over the cuts as one over the sides."""
    out = list(proof)
    for tag, s, side in (("A", a, "left"), ("B", b, "right")):
        if s.whole is not None:
            given = s.whole.links
            head = f"  Diagram.cut_{side} (D := D{tag})"
            if given:
                head = f"  Diagram.cut_linked_{side} (C := D{tag}) (L := L{tag})"
            ds = _lnat([0] * (len(s.links) - len(given)))
            head += f" (c := {s.cut}) (r := {_bool(s)}) (ds := {ds})"
            out = [f"{head}", f"    (by decide +kernel) (fun _ => rfl) {times} (", *out]
            out[-1] += ")"
    return out


def family(tag: str, s: _Fam, pieces: _Pieces, fixed: int) -> list[str]:
    """The Lean definition of a side; the phase rows from ``fixed`` on read the copy."""
    if s.whole is not None:
        text = family(tag, replace(s.whole, whole=None), pieces, fixed)
        given = f"L{tag}" if s.whole.links else ""
        cut = f"cutL {given}" if given else "cut"
        linked = [f"def {given} : List FLink :=\n  {text[5][11:]}", ""] if given else []
        return [
            text[0],
            f"def D{tag} : Diagram :=",
            text[2].replace("  base :=\n    ", "  "),
            *text[3:5],
            "",
            *linked,
            "/-- The same with the wires into the box on chains of spiders. -/",
            f"def F{tag} : FamDiagram := D{tag}.{cut} {s.cut} {_bool(s)}",
            "",
        ]
    step = len(pieces.table.bodies) - fixed
    rows = ((x, pieces.phase(s.phases.get(x))) for x, *_ in s.nodes)
    ph = ", ".join(f"({x}, fun _ j => {i} + {step} * j)" for x, i in rows if i >= fixed)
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
        *([f"  ph := [{ph}]"] if ph else []),
        "",
    ]


def _reads(text: str) -> bool:
    """Whether the Lean text reads the copy index."""
    return _COPY in re.findall(r"\w+", text)


def _at(text: str, value: str) -> str:
    """The Lean text with the copy index read as ``value``."""
    return re.sub(r"\w+", lambda m: value if m[0] == _COPY else m[0], text)


def sides_note(a: _Fam, b: _Fam) -> list[str]:
    """What the header says of the two sides."""
    if a.whole is not None or b.whole is not None:
        return [
            "`DA` or `DB` is a side as written, with the links `LA` or `LB` of its box if it has",
            "any; `FA` and `FB` have the wires into a box on",
            "chains of spiders (`Diagram.cut`)"
            + (
                " and a phaseless Z(1 -> 1) node on each chain end that is open, "
                "taken away again in `main` (`thinAll`)."
                if a.held or b.held
                else "."
            ),
        ]
    if not (a.held or b.held):
        return ["`FA` and `FB` are the two sides with their boxes, as written."]
    return [
        "`FA` and `FB` are the two sides with their boxes, as written but for",
        "a phaseless Z(1 -> 1) node on each chain end that is open or meets a chain end; `main`",
        "takes these nodes away again (`thinAll`).",
    ]


def _plain(a: _Fam, b: _Fam, dim: Dim, nv: str, times: str, name: str) -> str:
    """The export when the cells are equal and the parts outside are."""
    reasons: list[str] = []
    for _ in orders(a, b):
        cell_a, rest_a = a.part(True), a.part(False)
        cell_b, rest_b = b.part(True), b.part(False)
        if any(len(x.net[2]) != len(y.net[2]) for x, y in ((cell_a, cell_b), (rest_a, rest_b))):
            raise PathSumUnsupported("the copies differ in boundary legs")
        pieces = _Pieces(dim)
        try:
            for _ in range(2):
                cell = pieces.add("PC", cell_a, a.r, cell_b, b.r)
                rest = pieces.add("PR", rest_a, a.a, rest_b, b.a)
                bodies = pieces.table.bodies
                order = sorted(bodies, key=_reads)
                if bodies == order:
                    break
                pieces = _Pieces(dim)
                pieces.table.bodies = order
            break
        except PathSumUnsupported as exc:
            reasons.append(str(exc))
    else:
        raise PathSumUnsupported("; ".join(dict.fromkeys(reasons)))
    notes = [
        *sides_note(a, b),
        "`main` gives their expansions equal at every index. `PC` proves one copy of the boxes",
        "with the link ports open, `PR` the part outside the boxes with the link ends open, both",
        "by the normaliser; `cells_diagrams` replaces the copies one by one.",
    ]
    fixed = sum(not _reads(x) for x in pieces.table.bodies)
    step = len(pieces.table.bodies) - fixed
    if step:
        notes += [
            f"A phase row `i` from {fixed} on is row `{fixed} + (i - {fixed}) % {step}` of `Ec` at",
            f"the copy `j = (i - {fixed}) / {step}` (`joinEnv`).",
        ]
    lines, bind, env, _ = _head("Boxes equal copy by copy", notes, pieces)
    hyp = "".join(f" {m[1]}" for m in _BINDER.finditer(bind))
    dk = "(by decide +kernel)"
    ks = [len(cell_a.net[2]), len(rest_a.net[2])]
    plain = ".plain" if step else ""
    goals = [
        (f"(FA{plain}.{part} 0).toNet {k}", f"(FB{plain}.{part} 0).toNet {k}")
        for part, k in zip(("cell 0", "rest"), ks, strict=True)
    ]
    lines += [*family("A", a, pieces, fixed), *family("B", b, pieces, fixed)]
    for tag, piece, goal in (("cell", cell, goals[0]), ("rest", rest, goals[1])):
        lines += [
            (
                f"theorem {tag}{bind} :\n    Equal {env} {piece.left} ({goal[0]})\n"
                f"      {piece.right} ({goal[1]}) := by"
            ),
            piece.moved(goal, env),
        ]
    ports = ["    (by unfold Diagram.portsOK; decide +kernel)"] * 4
    ds = f"(ds := {_lnat([0] * len(a.links))})"
    if step:
        row = next((m for m in _BINDER.finditer(bind) if m[1] == _COPY), None)
        if row is None or _reads(f"{cell.left} {cell.right} {rest.left} {rest.right}"):
            raise PathSumUnsupported("the copy index is not read as a variable of the phases only")
        sort = row[0][:-1].split(" : ")[1]
        bind = bind.replace(f" {row[0]}", "")
        whole = f"(joinEnv {fixed} {step} fun j => {_at(env, f'(j : {sort})')})"
        proof = [
            f"  FamDiagram.cells_indexed {ds} (K := {fixed}) (R := {step})",
            f"    {' '.join([dk] * 3)} (fun _ _ => rfl) (fun _ _ => rfl) {dk} {dk}",
            "    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)",
            "    (fun _ i hi => by interval_cases i <;> rfl)",
            *ports,
            f"    (o := {ks[0]}) (o' := {ks[1]}) {' '.join([dk] * 4)}",
            f"    (fun j => cell{_at(hyp, f'(j : {sort})')})",
            f"    (rest{_at(hyp, f'((0 : ℕ) : {sort})')}) {times}",
        ]
    else:
        whole = env
        proof = [
            f"  FamDiagram.cells_diagrams {ds}",
            f"    {' '.join([dk] * 7)}",
            "    (fun _ _ => rfl)",
            *ports,
            f"    (cell{hyp}) (rest{hyp}) {times}",
        ]
    ends = (
        f"({rest.left} * ({cell.left}) ^ {times})",
        f"({rest.right} * ({cell.right}) ^ {times})",
    )
    lines += [
        *claim((name, f"{bind} ({nv} : ℕ)", whole), ends, a, b, times, proof),
        "end ArchytasZX.Export",
        "",
    ]
    return "\n".join(lines)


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
    if bool(a.links) != bool(b.links) or max(len(a.links), len(b.links)) > MAX_LINKS:
        raise PathSumUnsupported("the boxes differ in links, or have too many")
    nv = _var(str(index))
    times = nv if (p, r) == (1, 0) else f"({nv} + {r})" if p == 1 else f"({nv} * {p} + {r})"
    try:
        return _plain(a, b, dim, nv, times, name)
    except PathSumUnsupported as exc:
        from archytaszx.semantics.lean_cells_move import export_moved

        try:
            return export_moved(a, b, dim, nv, times, name)
        except PathSumUnsupported as other:
            raise PathSumUnsupported(f"{exc}; {other}") from other


__all__ = ["Open", "claim", "expansion", "export_cells", "family", "orders", "sides_note", "uncut"]
