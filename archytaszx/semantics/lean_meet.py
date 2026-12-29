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

"""Lean output for chains that cancel where they meet, and for chains regrouped
(ArchytasZX/ChainMeet.lean). export_meeting writes each side holding chain boxes as one Lean
``Diagram`` with a ``DChain``; several chain boxes of one side as a ``FamDiagram``, a phaseless
Z(1 -> 1) on each join and open end, proved equal to one box whose copy ``j`` holds a copy of each,
counted from where they meet (ArchytasZX/ChainSplit.lean). Against a side without boxes the block
of copies of one step and the head, and the sides at the fewest copies, are proved by the verified
normaliser (lean_sym.export_symbolic) and closed by ``meet_diagrams``; two single chain boxes of
``p n`` and ``q n`` copies are closed by ``regroup_diagrams`` from the equation of ``p`` copies
with ``q``; one box whose copies return to a scalar after a period by ``period_diagrams``
(ArchytasZX/ChainPeriod.lean) from the sides at each count below the period. The phases of the
pieces are read in one table (``Equal.reph``)."""

from __future__ import annotations

import itertools
import re
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.graph import Diagram, PortRef
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_chain import _relabel
from archytaszx.semantics.lean_chainfam import (
    _FAM_KINDS,
    LNet,
    LPort,
    PieceNet,
    _ChainLabels,
    _ChainSide,
    _lnat,
    _lp,
    _lport,
    _net_diagram,
    _piece_net,
    _piece_source,
    _sh,
    _sh_net,
)
from archytaszx.semantics.lean_scalar import Om, Scalars, ScalarUnsupported

WIRE_NODES = "a phaseless Z(1 -> 1) node on each join of two chains and on each open chain end"
"""What the diagram of several chain boxes has beside the engine's, as the header states it."""

MAX_CHAINS = 3
"""The most chain boxes of one side joined into one box."""

Phases = Mapping[int, PhaseVector]
"""The nonzero phases of a side by node id."""


@dataclass(frozen=True)
class _PNet:
    """A network with the phase of each node (None when zero)."""

    net: LNet
    phases: tuple[PhaseVector | None, ...]

    def raised(self, w: int, k: int) -> _PNet:
        """The labels from ``w`` on raised ``k`` levels."""
        return _PNet(_sh_net(self.net, w, k), self.phases)


@dataclass
class _Side:
    """One side as one chain box, its node phases, its count ``p n + r``, the nodes of each of its
    boxes, those of the boxes whose copies count from the other end and the nodes that the text
    does not have."""

    side: _ChainSide
    phases: dict[int, PhaseVector]
    p: int
    r: int
    boxes: list[list[int]]
    flipped: list[int]
    added: list[int]


@dataclass
class _Table:
    """The phase vectors of the export as Lean bodies, the zero one first."""

    bodies: list[str] = field(default_factory=lambda: ["fun _ => 0"])

    def index(self, body: str) -> int:
        """The index of ``body``, added when new."""
        if body not in self.bodies:
            self.bodies.append(body)
        return self.bodies.index(body)


def _flat(d: Diagram) -> tuple[Dim, list[tuple[int, str, int, int]], dict[int, PhaseVector]]:
    """The leg dimension, the Lean nodes and the nonzero phases of ``d``;
    :class:`PathSumUnsupported` outside Z, X and F nodes of one leg dimension."""
    ports = [p for n in d.nodes.values() for p in (*n.inputs, *n.outputs)]
    if len({str(p.dim) for p in ports}) != 1:
        raise PathSumUnsupported("the legs differ in dimension")
    nodes: list[tuple[int, str, int, int]] = []
    phases: dict[int, PhaseVector] = {}
    for x in sorted(d.nodes):
        n = d.nodes[x]
        kind = _FAM_KINDS.get(n.generator_type.name)
        if kind is None:
            raise PathSumUnsupported(f"generator {n.generator_type.name}")
        if n.phase is not None:
            if not isinstance(n.phase, PhaseVector) or n.phase.is_weighted:
                raise PathSumUnsupported("a phase that is no plain vector")
            if not n.phase.is_zero:
                phases[int(x)] = n.phase
        nodes.append((int(x), kind, len(n.outputs), len(n.inputs)))
    return ports[0].dim, nodes, phases


def _count(d: Diagram, index: sp.Symbol) -> tuple[int, int]:
    """``(p, r)`` when every box of ``d`` has ``p n + r`` copies, ``n`` the symbol ``index``."""
    counts = {sp.expand(b.multiplicity.to_sympy()) for b in d.bang_boxes.values()}
    if len(counts) != 1:
        raise PathSumUnsupported("the chain boxes differ in count")
    count = counts.pop()
    p, r = count.coeff(index, 1), count.coeff(index, 0)
    if sp.expand(p * index + r - count) != 0 or not p.is_Integer or not r.is_Integer:
        raise PathSumUnsupported("the count is not linear in the index")
    if p < 1 or r < 0:
        raise PathSumUnsupported("the count is not p n + r with p >= 1 and r >= 0")
    return int(p), int(r)


def _sides(d: Diagram, index: sp.Symbol) -> Iterator[_Side]:
    """``d``'s chain boxes as one chain box, for each choice of the end every box starts from."""
    dim, nodes, phases = _flat(d)
    boxes = [d.bang_boxes[b] for b in sorted(d.bang_boxes)]
    if not 1 <= len(boxes) <= MAX_CHAINS:
        raise PathSumUnsupported("not one to three chain boxes")
    for box in boxes:
        if (
            not box.links
            or box.cyclic
            or box.port_scope
            or box.index is not None
            or box.parent is not None
            or box.copy_scalar is not None
            or box.pair_of is not None
            or box.tree
            or box.feed is not None
            or box.align is not None
        ):
            raise PathSumUnsupported("a chain box is not a plain linked node box")
    p, r = _count(d, index)
    owner = {_lport(x): i for i, box in enumerate(boxes) for pq in box.links for x in pq}
    nid = 1 + max(x for x, *_ in nodes)
    wires: list[tuple[LPort, LPort]] = []
    for w in sorted(d.wires, key=lambda w: w.sort_key()):
        a, b = _lport(w.a), _lport(w.b)
        if a in owner and b in owner and owner[a] != owner[b]:
            source, target = (a, b) if a[1] else (b, a)
            nodes.append((nid, "Z", 1, 1))
            wires += [(source, (nid, False, 0)), ((nid, True, 0), target)]
            nid += 1
        else:
            wires.append((a, b))
    size = len(nodes)

    def held(refs: Sequence[PortRef]) -> list[LPort]:
        nonlocal nid
        out = []
        for port in map(_lport, refs):
            if port not in owner:
                out.append(port)
                continue
            nodes.append((nid, "Z", 1, 1))
            far, near = (nid, port[1], 0), (nid, not port[1], 0)
            wires.append((port, near) if port[1] else (near, port))
            out.append(far)
            nid += 1
        return out

    ins = held(d.boundary_inputs)
    outs = held(d.boundary_outputs)
    base = _ChainSide(
        nodes,
        wires,
        outs,
        ins,
        sorted(int(x) for box in boxes for x in box.node_scope),
        [],
        dim,
        sp.Integer(p) * index + r,
        sp.sympify(d.scalar.to_sympy()),
        size,
        [_lport(x) for x in d.boundary_outputs],
        [_lport(x) for x in d.boundary_inputs],
    )
    ends = {x for x, *_ in nodes[size:]}
    for turned in itertools.product((False, True), repeat=len(boxes)):
        links = [
            (_lport(b), _lport(a)) if turn else (_lport(a), _lport(b))
            for box, turn in zip(boxes, turned, strict=True)
            for a, b in box.links
        ]
        side = replace(base, links=links)
        if len(boxes) == 1 or not ends & _ChainLabels(side, 1).hd:
            own = [sorted(int(x) for x in box.node_scope) for box in boxes]
            flipped = [x for xs, turn in zip(own, turned, strict=True) if turn for x in xs]
            added = sorted({x for x, *_ in nodes} - {int(x) for x in d.nodes})
            yield _Side(side, phases, p, r, own, sorted(flipped), added)


class _Parts:
    """The tail, copy and head networks of a side at the width ``w`` with their phases."""

    def __init__(self, s: _Side, w: int) -> None:
        labels = _ChainLabels(s.side, w)
        labels.check()
        tl, cp, hd = labels.nets()
        ids = [x for x, *_ in s.side.nodes]
        box, heads = labels.box, labels.hd

        def of(keep: list[int]) -> tuple[PhaseVector | None, ...]:
            return tuple(s.phases.get(x) for x in keep)

        self.w, self.m = w, len(labels.bnd)
        self.u = [w + t for t in range(len(s.side.links))]
        self.tl = _PNet(tl, of([x for x in ids if x not in box and x not in heads]))
        self.cp = _PNet(cp, of([x for x in ids if x in box]))
        self.hd = _PNet(hd, of([x for x in ids if x not in box and x in heads]))

    def copies(self, k: int) -> tuple[list[_PNet], list[int]]:
        """``k`` copies and the labels summed with them."""
        w, cp, u = self.w, self.cp, self.u
        parts = [cp.raised(w, j) for j in range(k)]
        ints = [x for j in range(k) for x in (*parts[j].net[1], *(_sh(w, j + 1, v) for v in u))]
        return parts, ints

    def block(self, k: int) -> _PNet:
        """Lean's ``blkNet`` at ``k`` copies."""
        parts, ints = self.copies(k)
        return _glued([*parts, self.hd.raised(self.w, k)], [*ints, *self.hd.net[1]], self.bnd())

    def head(self) -> _PNet:
        """Lean's ``headNet``."""
        return _glued([self.hd], list(self.hd.net[1]), self.bnd())

    def bnd(self) -> list[int]:
        """The boundary of :meth:`block` and :meth:`head`."""
        return [*self.u, *self.hd.net[2]]

    def family(self, k: int) -> _PNet:
        """Lean's ``famNet`` at ``k`` copies."""
        parts, ints = self.copies(k)
        summed = [*self.tl.net[1], *(x for x in self.u if x >= self.m), *ints, *self.hd.net[1]]
        return _glued([self.tl, *parts, self.hd.raised(self.w, k)], summed, list(range(self.m)))

    def grouped(self, p: int, v: int) -> _PNet:
        """Lean's ``cellNet`` of ``grpNet`` at ``p`` copies, open at the stride ``v``."""
        w, u = self.w, self.u
        parts = [self.cp.raised(w, p - 1 + r) for r in range(p)]
        ints = [x for part in parts for x in part.net[1]]
        ints += [_sh(w, p + r, x) for r in range(p - 1) for x in u]
        up = [_sh(w, p - 1, x) for x in u]
        return _glued(parts, ints, [*up, *(x + v for x in up)])


def _glued(parts: Sequence[_PNet], summed: list[int], bnd: list[int]) -> _PNet:
    """The nodes of ``parts`` over one summed list and boundary."""
    nodes = [n for part in parts for n in part.net[0]]
    return _PNet((nodes, summed, bnd), tuple(q for part in parts for q in part.phases))


def _fam_ok(
    w: int, u: Sequence[int], tl: LNet, cp: LNet, hd: LNet, bd: Sequence[int], closed: bool = True
) -> bool:
    """Lean's ``famOK``, and ``famCl`` with ``closed``."""

    def labels(net: LNet) -> set[int]:
        return {x for _, o, i in net[0] for x in (*o, *i)}

    links, sums = set(u), set(hd[1])
    up = {x + w for x in u}
    return (
        all(w <= x < 2 * w for x in u)
        and all(w <= x < 2 * w and x not in links for x in cp[1])
        and labels(cp) <= links | up | set(cp[1])
        and all(x in links or x < w for x in labels(hd))
        and all(x < w for x in (*hd[1], *hd[2]))
        and all((x in links or x < w) and x not in sums for x in (*labels(tl), *tl[1]))
        and set(hd[2]) <= set(bd)
        and (
            not closed
            or (labels(tl) <= set(tl[1]) | links | set(bd) and labels(hd) <= sums | links | set(bd))
        )
    )


def _diagram(p: _PNet, dim: Dim, scalar: sp.Expr) -> Diagram:
    """``p`` times ``scalar`` as an engine diagram."""
    d = _net_diagram(p.net, dim, scalar)
    for nid, phase in zip(sorted(d.nodes), p.phases, strict=True):
        if phase is not None:
            d.set_phase(nid, phase)
    return d


def _faces(p: _PNet) -> list[bool]:
    """Whether each boundary slot is an output of its node."""
    heads = {x for _, outs, _ in p.net[0] for x in outs}
    return [x in heads for x in p.net[2]]


def _as_diagrams(a: _PNet, sa: sp.Expr, b: _PNet, sb: sp.Expr, dim: Dim) -> tuple[Diagram, Diagram]:
    """``_diagram`` of both, every slot a boundary output when the sides differ in direction."""
    pair = _diagram(a, dim, sa), _diagram(b, dim, sb)
    if _faces(a) != _faces(b):
        for d, p in zip(pair, (a, b), strict=True):
            outs, ins = iter(d.boundary_outputs), iter(d.boundary_inputs)
            d.set_boundary_outputs([next(outs if face else ins) for face in _faces(p)])
            d.set_boundary_inputs([])
    return pair


def _bent(p: _PNet) -> _PNet:
    """``p`` with a phaseless Z(0 -> 2) on each slot that is an input of its node."""
    rows, wires, slots = p.net
    top = 1 + max([-1, *wires, *slots])
    new = {x: top + i for i, x in enumerate(slots) if not _faces(p)[i]}
    turned = [(k, outs, tuple(new.get(x, x) for x in ins)) for k, outs, ins in rows]
    cups = [("Z", (x, y), ()) for x, y in new.items()]
    return _PNet(
        ([*turned, *cups], [*wires, *new.values()], slots), (*p.phases, *[None] * len(cups))
    )


_MAIN = re.compile(
    r"^theorem main ((?:\([^()]*\) ?)*) ?:\n\s*Equal (\(E[^()]*\)|E) (.*) N0 (.*) (N[01]) :=",
    re.MULTILINE,
)
_PHASE = re.compile(r"^  \| (\d+) => (.*)$", re.MULTILINE)
_ZERO_DIM = re.compile(r"^  \| 0 => (.*)$", re.MULTILINE)
_FLOOR = re.compile(r"\((h_\w+) : (\d+) ≤ \w+\)")
_BINDER = re.compile(r"\((\w+) : [^()]*\)")


@dataclass
class _Piece:
    """A normaliser theorem moved onto two networks: its Lean text, binders, dimension, scalars
    and the proof lines of the move."""

    tag: str
    text: str
    binders: list[str]
    dim: str
    left: str
    right: str
    count: int
    env: str
    args: str
    rows: str = "rfl"

    def moved(self, goal: tuple[str, str], shared: str) -> str:
        """The proof that ``goal``'s two networks are equal in the environment ``shared``."""
        t = self.tag
        return (
            f"  have h := ({t}.main {self.args}).reph (E' := {shared}) g{t}\n"
            f"    (fun x => by simp only [labDim, Ec, {t}.E, lookup_getD_all {t}.labs 0 x "
            f"(by decide), {t}.Δ])\n"
            f"    (by decide +kernel) rfl {self.count} (by decide +kernel)\n"
            f"    (fun i hi => by interval_cases i <;> {self.rows})\n"
            f"  have h2 := Equal.mapL2 {shared} (ren π{t}0) (ren π{t}1)\n"
            f"    (ren_injective π{t}0 (by decide +kernel) (by decide +kernel))\n"
            f"    (ren_injective π{t}1 (by decide +kernel) (by decide +kernel))\n"
            "    (fun _ => rfl) (fun _ => rfl) h (by decide +kernel) (by decide +kernel)\n"
            f"  exact (h2.reorderL {shared} (A' := {goal[0]})\n"
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel)).reorder "
            f"{shared}\n    (B' := {goal[1]})\n"
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
        )


def _label_map(piece: PieceNet, target: _PNet, phases: Mapping[int, int]) -> dict[int, int]:
    """The label map from a normaliser network onto ``target``, node by node in order."""
    nodes = piece[0]
    if len(nodes) != len(target.net[0]):
        raise PathSumUnsupported("the normaliser network has other nodes")
    out: dict[int, int] = {}
    for (kind, o, i, dm, ph), (k2, o2, i2), q in zip(
        nodes, target.net[0], target.phases, strict=True
    ):
        if kind != k2 or len(o) != len(o2) or len(i) != len(i2) or dm:
            raise PathSumUnsupported("the normaliser network's nodes differ")
        if (phases[ph] == 0) != (q is None):
            raise PathSumUnsupported("the normaliser network's phases differ")
        for a, b in zip((*o, *i), (*o2, *i2), strict=True):
            if out.setdefault(a, b) != b:
                raise PathSumUnsupported("the normaliser network's labels differ")
    if len(set(out.values())) != len(out):
        raise PathSumUnsupported("the label map is not one to one")
    return out


def _freed(nets: Sequence[_PNet]) -> tuple[list[_PNet], dict[str, str]]:
    """``nets`` with every fixed phase but a half turn a free symbol or minus one, and the
    symbols' values in Lean."""
    from archytaszx.semantics.lean_net import parameter_name

    names: dict[sp.Rational, str] = {}

    def free(phase: PhaseVector | None) -> PhaseVector | None:
        if phase is None or not phase.is_concrete or phase.rule is not None:
            return phase
        out: dict[int, Phase] = {}
        for k, x in phase.entries().items():
            turns = sp.nsimplify(x.to_sympy_turns()) % 1
            least = min(turns, 1 - turns)
            if not turns.is_Rational or turns in (0, sp.Rational(1, 2)):
                return phase
            symbol = Phase.symbol(names.setdefault(least, f"fixed{len(names)}"))
            out[k] = symbol if turns == least else -symbol
        return PhaseVector(phase.dim, out)

    freed = [_PNet(net.net, tuple(map(free, net.phases))) for net in nets]
    return freed, {parameter_name(name): f"(({x.p} : ℝ) / {x.q})" for x, name in names.items()}


def _row_values(body: str, d: int) -> list[sp.Expr]:
    """The values of a phase table row of numbers at the indices below ``d``."""
    text = re.sub(r"fun \w+ => | : [ℝℂℕℤ]", "", body)
    return [_row_value(re.sub(r"\bk\b", str(k), text)) for k in range(d)]


def _row_value(text: str) -> sp.Expr:
    """The value of a row at one index, the innermost brackets read first."""
    known: dict[str, sp.Expr] = {}

    def number(part: str) -> sp.Expr:
        try:
            return sp.sympify(part, locals=known, rational=True)
        except (sp.SympifyError, TypeError) as exc:
            raise PathSumUnsupported("a phase table row is not read as a number") from exc

    def value(part: str) -> sp.Expr:
        while m := re.match(r"\s*if (\S+) ([=<]) (\S+) then (.*?) else (.*)", part):
            x, y = number(m[1]), number(m[3])
            part = m[4] if (x == y if m[2] == "=" else bool(x < y)) else m[5]
        return number(part)

    while m := re.search(r"\(([^()]*)\)", text):
        name = f"v{len(known)}"
        known[name] = value(m[1])
        text = f"{text[: m.start()]}{name}{text[m.end() :]}"
    return value(text)


def _rows_equal(tag: str, d: int) -> str:
    """The proof that the table rows of piece ``tag`` agree with the shared ones at dimension
    ``d``."""
    cases = " | ".join(["_"] * d + ["k"])
    return (
        f"first | rfl | (funext k; rcases k with {cases} <;>\n"
        f"      norm_num [Ec, {tag}.E, {tag}.Φ, g{tag}])"
    )


_STANDS = re.compile(r"^  (opaque_\d+) stands for the scalar (.*)$", re.MULTILINE)
"""A header line of an export that names a scalar."""


class _Pieces:
    """The normaliser theorems of an export over one phase table."""

    def __init__(self, dim: Dim, free: bool = True) -> None:
        self.dim = dim
        self.free = free
        self.table = _Table()
        self.all: list[_Piece] = []
        self.of: dict[PhaseVector, int] = {}
        self.scalars: dict[str, str] = {}

    def add(self, tag: str, a: _PNet, sa: sp.Expr, b: _PNet, sb: sp.Expr) -> _Piece:
        """The theorem ``sa a = sb b`` as the namespace ``tag``, its fixed phases read as free
        ones first."""
        free, values = _freed((a, b)) if self.free else ([a, b], {})
        try:
            return self._add(tag, free[0], sa, free[1], sb, (a, b), values)
        except PathSumUnsupported:
            if not values:
                raise
        return self._add(tag, a, sa, b, sb, (a, b), {})

    def _add(
        self,
        tag: str,
        a: _PNet,
        sa: sp.Expr,
        b: _PNet,
        sb: sp.Expr,
        real: tuple[_PNet, _PNet],
        values: Mapping[str, str],
    ) -> _Piece:
        """The theorem ``sa a = sb b`` read at ``values``, where the networks are ``real``."""
        from archytaszx.semantics.lean_net import NetUnsupported
        from archytaszx.semantics.lean_sym import export_symbolic

        try:
            src = export_symbolic(*_as_diagrams(a, sa, b, sb, self.dim))
        except NetUnsupported as exc:
            raise PathSumUnsupported(f"the normaliser does not prove {tag}: {exc}") from exc
        src = self.named(src)

        def at(text: str) -> str:
            return re.sub(r"\w+", lambda m: values.get(m[0], m[0]), text)

        found = _MAIN.search(src)
        if found is None or "\naxiom " in src:
            raise PathSumUnsupported(f"{tag}: a normaliser theorem this reader does not parse")
        dims = _ZERO_DIM.search(src.split("def Δ", 1)[1].split("\n\n", 1)[0])
        rows = _PHASE.findall(src.split("def Φ", 1)[1].split("\n\n", 1)[0])
        if dims is None or [int(i) for i, _ in rows] != list(range(len(rows))) or not rows:
            raise PathSumUnsupported(f"{tag}: tables this reader does not parse")
        if rows[0][1] != self.table.bodies[0]:
            raise PathSumUnsupported(f"{tag}: the phase table does not start at zero")
        read = {int(i): self.table.index(at(body)) for i, body in rows}
        maps: list[str] = []
        same = "rfl"
        for j, (net, name) in enumerate(((real[0], "N0"), (real[1], found[5]))):
            piece = _piece_net(src, name)
            onto = _label_map(piece, net, read)
            maps.append(f"def π{tag}{j} : List (ℕ × ℕ) := {_relabel(set(onto), onto)}\n")
            for row, phase in zip(piece[0], net.phases, strict=True):
                if phase is None or self.of.setdefault(phase, read[row[4]]) == read[row[4]]:
                    continue
                if not phase.is_concrete or phase.free_symbols or not phase.dim.is_concrete:
                    raise PathSumUnsupported("one phase vector has two table rows")
                d = int(phase.dim.to_sympy())
                rows_of = [
                    _row_values(self.table.bodies[i], d) for i in (read[row[4]], self.of[phase])
                ]
                if rows_of[0] != rows_of[1]:
                    raise PathSumUnsupported("one phase vector has two table rows")
                read[row[4]] = self.of[phase]
                same = _rows_equal(tag, d)
        text = [_piece_source(src, tag, not self.all)]
        text.append(
            f"def g{tag} (i : ℕ) : ℕ := ({_lnat([read[i] for i in range(len(rows))])} : List ℕ)"
            ".getD i 0\n"
        )
        text += maps
        rest = [m[0] for m in _BINDER.finditer(found[1]) if m[1] not in values]
        args = " ".join(
            "(by omega)" if _FLOOR.fullmatch(m[0]) else at(m[1]) for m in _BINDER.finditer(found[1])
        )
        out = _Piece(
            tag, "\n".join(text), rest, dims[1], found[3], found[4], len(rows), found[2], args, same
        )
        if self.all and self.all[0].dim != out.dim:
            raise PathSumUnsupported("the pieces differ in dimension")
        self.all.append(out)
        return out

    def named(self, source: str) -> str:
        """``source`` with one name per named scalar in all pieces."""
        names = {
            old: self.scalars.setdefault(expr, f"opaque_{len(self.scalars) + 1}")
            for old, expr in _STANDS.findall(source)
        }
        return re.sub(r"\bopaque_\d+\b", lambda m: names.get(m[0], m[0]), source)

    def binders(self) -> tuple[list[str], list[str]]:
        """The values the pieces take and the largest floor of each dimension."""
        rows = list(dict.fromkeys(b for piece in self.all for b in piece.binders))
        hyps: dict[str, str] = {}
        least: dict[str, int] = {}
        for row in rows:
            floor = _FLOOR.fullmatch(row)
            if floor is not None and int(floor[2]) >= least.get(floor[1], 0):
                hyps[floor[1]], least[floor[1]] = row, int(floor[2])
        values = [b for b in rows if _FLOOR.fullmatch(b) is None]
        if len({b.split(" : ")[0] for b in values}) != len(values):
            raise PathSumUnsupported("the pieces read one name in two ways")
        return values, list(hyps.values())

    def phase(self, phase: PhaseVector | None) -> int:
        """The table row of a node's phase."""
        if phase is None:
            return 0
        if phase not in self.of:
            raise PathSumUnsupported("a phase no piece reads")
        return self.of[phase]


def _lean_diagram(s: _Side, pieces: _Pieces, held: bool) -> tuple[str, str]:
    """The Lean ``Diagram`` and ``DChain`` literals of a side, with its held spiders or not."""
    c = s.side
    n = len(c.nodes) - c.size
    rows = c.nodes if held else c.nodes[: c.size]
    wires = c.wires if held or not n else c.wires[:-n]
    outs, ins = (c.outs, c.ins) if held else (c.outs0, c.ins0)
    nodes = ", ".join(
        f"⟨{x}, .{k}, 0, {pieces.phase(s.phases.get(x))}, {_lnat([0] * no)}, {_lnat([0] * ni)}⟩"
        for x, k, no, ni in rows
    )
    box = f"⟨0, 0, none, {_lnat(c.box)}, []⟩"
    links = ", ".join(f"({_lp(a)}, {_lp(b)})" for a, b in c.links)
    return (
        f"{{ nodes := [{nodes}],\n    wires := [{_wires(wires)}],\n"
        f"    outs := [{', '.join(map(_lp, outs))}],\n    ins := [{', '.join(map(_lp, ins))}],\n"
        f"    boxes := [{box}] }}"
    ), f"⟨{box}, [{links}]⟩"


def _wires(wires: Sequence[tuple[LPort, LPort]]) -> str:
    return ", ".join(f"({_lp(a)}, {_lp(b)})" for a, b in wires)


def _ratio(scalar: sp.Expr, index: sp.Symbol) -> tuple[sp.Expr, sp.Expr]:
    """The scalar at ``index = 0`` and its ratio per step."""
    ratio = simplify(scalar.subs(index, index + 1) / scalar)
    if index in ratio.free_symbols:
        raise PathSumUnsupported("the scalar does not grow by a fixed ratio per step")
    return simplify(scalar.subs(index, 0)), ratio


def _flat_net(
    d: Diagram,
) -> tuple[_PNet, list[tuple[int, str, int, int]], list[LPort], list[LPort]]:
    """Lean's ``toNet`` of the box-free ``d`` at the offset of its boundary, its nodes and its
    boundary."""
    _, nodes, phases = _flat(d)
    outs = [_lport(x) for x in d.boundary_outputs]
    ins = [_lport(x) for x in d.boundary_inputs]
    bnd = [*outs, *ins]
    label = {q: i for i, q in enumerate(bnd)}
    for j, w in enumerate(sorted(d.wires, key=lambda w: w.sort_key())):
        label[_lport(w.a)] = label[_lport(w.b)] = len(bnd) + j
    rows = [
        (
            k,
            tuple(label[(x, True, j)] for j in range(no)),
            tuple(label[(x, False, j)] for j in range(ni)),
        )
        for x, k, no, ni in nodes
    ]
    net = (rows, [len(bnd) + j for j in range(len(d.wires))], list(range(len(bnd))))
    return _PNet(net, tuple(phases.get(x) for x, *_ in nodes)), nodes, outs, ins


_CHAIN_OK = (
    "⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, "
    "by decide +kernel⟩, " + ", ".join(["by decide +kernel"] * 10) + "⟩"
)


def _head(title: str, notes: Sequence[str], pieces: _Pieces) -> tuple[list[str], str, str, str]:
    """The lines up to the shared environment, the binders, the environment and the
    hypotheses' names."""
    values, hyps = pieces.binders()
    names = " ".join(m[1] for m in map(_BINDER.match, values) if m)
    shown = names.split()
    floors = [(h, _FLOOR.fullmatch(h)) for h in hyps]
    env = f"(Ec {names})" if names else "Ec"
    bind = "".join(f" {b}" for b in values)
    rows = "\n".join(f"    | {i} => {body}" for i, body in enumerate(pieces.table.bodies))
    lines = [
        "import ArchytasZX",
        "",
        "/-!",
        f"# {title}",
        "",
        *notes,
        *(f"`{m[1]}`: the theorem is for {h[1:-1].split(' : ')[1]}." for h, m in floors if m),
        *(f"`{k}` stands for the scalar {e}." for e, k in pieces.scalars.items() if k in shown),
        "-/",
        "",
        "namespace ArchytasZX.Export",
        "",
        "open ArchytasZX ArchytasZX.Diagram",
        "",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 2000000",
        "",
        *(p.text for p in pieces.all),
        "/-- Every leg of the one dimension, the phase vectors in turns by index. -/",
        f"noncomputable def Ec{bind} : Env :=",
        f"  {{ dimv := fun _ => {pieces.all[0].dim},",
        "    phase := fun",
        *rows.replace("    | ", "      | ").split("\n"),
        "      | _ => fun _ => 0,",
        "    labs := [] }",
        "",
    ]
    return lines, bind + "".join(f" {h}" for h in hyps), env, names


def _side_lines(tag: str, s: _Side, w: int, pieces: _Pieces, what: str) -> list[str]:
    """The Lean definitions and checks of a side."""
    bare, chain = _lean_diagram(s, pieces, False)
    full, _ = _lean_diagram(s, pieces, True)
    nets = f"(D{tag}.chTl c{tag} W{tag}) (D{tag}.chCp c{tag} W{tag}) (D{tag}.chHdN c{tag} W{tag})"
    return [
        f"/-- {what} -/",
        f"def L{tag} : Diagram :=\n  {bare}",
        "",
        f"/-- `L{tag}`'s links. -/",
        f"def c{tag} : DChain := {chain}",
        "",
        f"/-- `L{tag}` with its boundary link ports behind phaseless spiders. -/",
        f"def D{tag} : Diagram :=\n  {full}",
        "",
        f"def W{tag} : ℕ := {w}",
        "",
        f"theorem hold{tag} : L{tag}.hold c{tag} = D{tag} := by decide +kernel",
        "",
        f"theorem ok{tag} : ChainFamOK D{tag} c{tag} W{tag} :=\n  {_CHAIN_OK}",
        "",
        f"theorem f{tag} : famOK W{tag} (chU c{tag} W{tag}) {nets}",
        f"    (List.range D{tag}.bnd.length) = true := by decide +kernel",
        "",
    ]


def _split_lines(s: _Side, w: int, pieces: _Pieces) -> list[str]:
    """The Lean definitions and checks of a side with several chain boxes."""
    c = s.side
    full, chain = _lean_diagram(s, pieces, True)
    ports = {q for ab in c.links for q in ab}
    ends = {q: b if a == q else a for a, b in c.wires for q in (a, b) if q in ports}
    bare = replace(c, wires=[x for x in c.wires if not ports & set(x)])
    base, _ = _lean_diagram(replace(s, side=bare), pieces, True)
    boxes = ", ".join(f"⟨{i}, 0, none, {_lnat(xs)}, []⟩" for i, xs in enumerate(s.boxes))
    one = f"boxes := [⟨0, 0, none, {_lnat(c.box)}, []⟩]"
    links = ",\n      ".join(
        "⟨"
        + ", ".join(
            map(_lp, (b, a, ends[b], ends[a]) if a[0] in s.flipped else (a, b, ends[a], ends[b]))
        )
        + "⟩"
        for a, b in c.links
    )
    nets = "(DA.chTl cA WA) (DA.chCp cA WA) (DA.chHdN cA WA)"
    return [
        "/-- The side with its chain boxes: a link `⟨l1, l2, e1, e2⟩` wires `l1` of each copy to",
        "`l2` of the next, `l1` of the last to `e1` and `e2` to `l2` of the first. -/",
        "def FA : FamDiagram where",
        "  base :=\n  " + base.replace(one, f"boxes := [{boxes}]").replace("\n", "\n  "),
        f"  links := [{links}]",
        "",
        "/-- The chain boxes of `FA` as one box. -/",
        f"def DA : Diagram :=\n  {full}",
        "",
        "/-- The links of `DA`. -/",
        f"def cA : DChain := {chain}",
        "",
        f"def WA : ℕ := {w}",
        "",
        f"theorem splitA : DA.split cA {_lnat(s.flipped)} FA.base.boxes = FA :=",
        "  split_eq (by decide +kernel) (by decide +kernel)",
        "",
        f"theorem okA : ChainFamOK DA cA WA :=\n  {_CHAIN_OK}",
        "",
        f"theorem okS : ChainSplitOK DA cA WA {_lnat(s.flipped)} FA.base.boxes :=",
        f"  ⟨okA, {', '.join(['by decide +kernel'] * 6)}⟩",
        "",
        f"theorem fA : famOK WA (chU cA WA) {nets}",
        "    (List.range DA.bnd.length) = true := by decide +kernel",
        "",
    ]


def _power(k: str, p: int, r: int) -> str:
    """Lean's copy count at ``k`` steps."""
    return f"({k} * {p} + {r})"


def _flat_lines(
    flat: Diagram,
    net: _PNet,
    nodes: Sequence[tuple[int, str, int, int]],
    outs: Sequence[LPort],
    ins: Sequence[LPort],
    pieces: _Pieces,
) -> list[str]:
    """The Lean definition of the side without boxes."""
    rows = ", ".join(
        f"⟨{x}, .{k}, 0, {pieces.phase(q)}, {_lnat([0] * no)}, {_lnat([0] * ni)}⟩"
        for (x, k, no, ni), q in zip(nodes, net.phases, strict=True)
    )
    wires = [(_lport(w.a), _lport(w.b)) for w in sorted(flat.wires, key=lambda w: w.sort_key())]
    return [
        "/-- The side without boxes. -/",
        (
            f"def G : Diagram :=\n  {{ nodes := [{rows}],\n    wires := [{_wires(wires)}],\n"
            f"    outs := [{', '.join(map(_lp, outs))}],\n"
            f"    ins := [{', '.join(map(_lp, ins))}] }}"
        ),
        "",
    ]


def _meet(s: _Side, flat: Diagram, index: sp.Symbol, name: str, turned: bool) -> str:
    """The export of a side with chains against the box-free ``flat``, stated the other way
    round when ``turned``."""
    from archytaszx.semantics.kernel import _var

    net, nodes, outs, ins = _flat_net(flat)
    probe = _Parts(s, 1 + _ChainLabels(s.side, 1).sizes())
    if not _fam_ok(probe.w, probe.u, probe.tl.net, probe.cp.net, probe.hd.net, range(probe.m)):
        raise PathSumUnsupported("the chain's labels are not a chain family's")
    if probe.m != len(net.net[2]) or str(_flat(flat)[0]) != str(s.side.dim):
        raise PathSumUnsupported("the two sides differ in boundary")
    a0, ra = _ratio(s.side.scalar, index)
    b0, rb = _ratio(sp.sympify(flat.scalar.to_sympy()), index)
    pieces = _Pieces(s.side.dim)
    step = pieces.add("PS", probe.block(s.p), ra, probe.head(), rb)
    base = pieces.add("PB", probe.family(s.r), a0, net, b0)
    notes = [
        "`LA` is the side with its chain box `cA`; `main` gives its expansion at the copy count",
        "equal to `G` at every index. `PS` proves the block of copies of one step against the head",
        "equal to the head, `PB` the two sides at the fewest copies, both by the normaliser;",
        "`meet_diagrams` closes the induction.",
    ]
    several = len(s.boxes) > 1
    if several:
        notes = [
            "`FA` is the side with its chain boxes and",
            f"{WIRE_NODES};",
            f"`{name}` gives its expansion at the copy count, these nodes taken away again",
            "(`thinAll`: the two wires at each made one; a node between two ends of the diagram",
            "or wired to itself stays, which happens only at the count 0), equal to `G` at every",
            "index. `DA` is `FA` with the boxes as one box `cA`, whose copies hold one copy of",
            "each, counted from the end where they meet; `meet_split` proves both equal at every",
            "count (`split_chFam`). `PS` proves the block of copies of one step against the head",
            "equal to the head, `PB` the two sides at the fewest copies, both by the normaliser.",
        ]
    lines, bind, env, _ = _head("Chains that cancel where they meet", notes, pieces)
    nv = _var(str(index))
    u = "(chU cA WA)"
    goal = (
        f"blkNet WA {u} (DA.chCp cA WA) (DA.chHdN cA WA) {s.p}",
        f"headNet {u} (DA.chHdN cA WA)",
    )
    fam = (f"DA.chFam cA WA {s.r}", f"G.toNet {probe.m}")
    hyp = " ".join(m[1] for m in _BINDER.finditer(bind))
    count = _power(nv, s.p, s.r)
    whole = f"(FA.famExpand {count})" if several else f"(LA.expandOpen cA {count})"
    written = f"({whole}.thinAll {_lnat(s.added)})"
    left = f"({base.left} * ({step.left}) ^ {nv}) {whole}"
    right = f"({base.right} * ({step.right}) ^ {nv}) G"
    ends = (right, left) if turned else (left, right)
    proof = (
        "meet_diagrams"
        f" {s.p} {s.r} okA (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
        "    (by unfold portsOK; decide +kernel) (by decide +kernel) (fun _ _ => rfl) "
        f"(fun _ => rfl)\n    (o := {probe.m}) (by decide +kernel) fA (step {hyp})"
        f" (base {hyp}) {nv}"
    )
    if several:
        proof = (
            f"meet_split {s.p} {s.r} okS (by decide +kernel) (by decide +kernel)\n"
            "    (by unfold portsOK; decide +kernel) (by decide +kernel) (fun _ _ => rfl)\n"
            f"    (o := {probe.m}) (by decide +kernel) fA (step {hyp}) (base {hyp}) {nv}"
        )
    lines += [
        *(
            _split_lines(s, probe.w, pieces)
            if several
            else _side_lines("A", s, probe.w, pieces, "The side with its chain box.")
        ),
        *_flat_lines(flat, net, nodes, outs, ins, pieces),
        (
            f"theorem step{bind} :\n    Equal {env} {step.left} ({goal[0]})\n"
            f"      {step.right} ({goal[1]}) := by"
        ),
        step.moved(goal, env),
        (
            f"theorem base{bind} :\n    Equal {env} {base.left} ({fam[0]})\n"
            f"      {base.right} ({fam[1]}) := by"
        ),
        base.moved(fam, env),
        "/-- The two sides equal at every index. -/",
        f"theorem {name}{'_held' if several else ''}{bind} ({nv} : ℕ) :",
        f"    DEqual {env} {ends[0]}\n      {ends[1]} := by",
        *(["  refine DEqual_symm ?_"] if turned else []),
        *(["  rw [← splitA]"] if several else ["  unfold expandOpen", "  rw [holdA]"]),
        f"  exact {proof}",
        "",
    ]
    if several:
        checks = " ".join(["(by decide +kernel)"] * 3)
        lines += [
            "/-- The two sides equal at every index, the added nodes taken away. -/",
            f"theorem {name}{bind} ({nv} : ℕ) :",
            f"    DEqual {env} {ends[0].replace(whole, written)}",
            f"      {ends[1].replace(whole, written)} :=",
            f"  FamDiagram.thin_{'right' if turned else 'left'} {checks}",
            f"    (fun _ => rfl) ({name}_held {hyp} {nv})",
            "",
        ]
    return "\n".join([*lines, "end ArchytasZX.Export", ""])


@dataclass
class _Growing:
    """A scalar of the copy count ``n``, its turns ``e^(2πi (a n + b))`` read as symbols."""

    tag: str
    scalar: sp.Expr
    index: sp.Symbol
    n: str
    sc: Scalars
    turns: dict[sp.Symbol, tuple[sp.Rational, sp.Rational]] = field(default_factory=dict)
    model: sp.Expr = field(init=False)

    def __post_init__(self) -> None:
        subs: dict[sp.Expr, sp.Symbol] = {}
        for atom in sorted(self.scalar.atoms(sp.exp), key=sp.default_sort_key):
            if self.index not in atom.free_symbols:
                continue
            arg = sp.expand(atom.args[0] / (2 * sp.pi * sp.I))
            a, b = arg.coeff(self.index, 1), arg.coeff(self.index, 0)
            if sp.expand(a * self.index + b - arg) != 0 or not (a.is_Rational and b.is_Rational):
                raise PathSumUnsupported("a turn that is not linear in the copy count")
            subs[atom] = sp.Symbol(self.turn(self.n, a, b))
            self.turns[subs[atom]] = (a, b)
        rest = self.scalar.xreplace(subs)
        if rest.free_symbols - {self.index, *self.turns}:
            raise PathSumUnsupported("a scalar with other symbols than the copy count")
        self.model = self.sc.model(rest)
        if self.sc.opaques:
            raise PathSumUnsupported(f"the scalar {self.scalar}")

    @staticmethod
    def turn(count: str, a: sp.Rational, b: sp.Rational) -> str:
        """Lean's ``e^(2πi (a count + b))``."""
        return f"(ex ((({count} : ℕ) : ℝ) * (({a.p} : ℝ) / {a.q}) + (({b.p} : ℝ) / {b.q})))"

    def root(self, a: sp.Rational) -> tuple[sp.Expr, str, str]:
        """``e^(2πi a)`` as a root of unity, its Lean text and the proof that ``ex`` of ``a`` is
        it."""
        whole = int(sp.floor(a))
        rest = a - whole
        proof = f"ex_of {rest.q} {rest.p} ({whole}) (by norm_num) (by norm_num)"
        return Om(sp.Integer(rest.q)) ** rest.p, f"om {rest.q} ^ {rest.p}", proof

    def lines(self, side: str) -> list[str]:
        """The Lean definition of the scalar."""
        return [
            f"/-- The scalar of the side {side} boxes at `{self.n}` copies; `ex t`: e^(2πi t). -/",
            f"noncomputable def s{self.tag} ({self.n} : ℕ) : ℂ := {self.sc.text(self.model)}",
            "",
        ]

    def grows(self, p: int, ratio: sp.Expr, text: str) -> list[str]:
        """The Lean theorem that ``p`` more copies scale by ``ratio``, written ``text``."""
        facts: list[str] = []
        subs: dict[sp.Expr, sp.Expr] = {}
        for i, (symbol, (a, b)) in enumerate(self.turns.items()):
            root, written, proof = self.root(p * a)
            later = self.turn(f"{self.n} + {p}", a, b)
            facts += [
                f"  have e{i} : {later} =\n      {symbol} * {written} :=",
                f"    ex_shift {p} {self.n} ({proof})",
            ]
            subs[symbol] = symbol * root
        after = self.model.xreplace(subs).xreplace({self.index: self.index + p})
        proof = self.sc.prove(after, self.model * self.sc.model(ratio))
        name = f"s{self.tag}"
        return [
            f"theorem {name}_grow ({self.n} : ℕ) :",
            f"    {name} ({self.n} + {p}) = {name} {self.n} * {text} := by",
            *facts,
            f"  unfold {name}",
            *([f"  rw [{', '.join(f'e{i}' for i in range(len(self.turns)))}]"] if facts else []),
            f"  exact {proof}",
            "",
        ]

    def value(self, r: int, value: sp.Expr, text: str) -> list[str]:
        """The Lean theorem that the scalar at ``r`` copies is ``value``, written ``text``."""
        facts: list[str] = []
        subs: dict[sp.Expr, sp.Expr] = {}
        for i, (symbol, (a, b)) in enumerate(self.turns.items()):
            root, written, proof = self.root(r * a + b)
            facts.append(f"  have e{i} : {self.turn(str(r), a, b)} = {written} := {proof}")
            subs[symbol] = root
        at = self.model.xreplace({**subs, self.index: sp.Integer(r)})
        proof = self.sc.prove(at, self.sc.model(value))
        name = f"s{self.tag}"
        return [
            f"theorem {name}_at{r} : {name} {r} = {text} := by",
            *facts,
            f"  unfold {name}",
            *([f"  rw [{', '.join(f'e{i}' for i in range(len(self.turns)))}]"] if facts else []),
            f"  exact {proof}",
            "",
        ]


def _closed(scalar: sp.Expr) -> list[sp.Expr]:
    """Forms of a closed scalar, the one over real and imaginary parts first."""
    split = sp.radsimp(sp.simplify(sp.expand_complex(scalar)))
    return list(dict.fromkeys([split, simplify(scalar)]))


def _period(
    s: _Side, flat: Diagram, chained: Diagram, index: sp.Symbol, name: str, turned: bool
) -> str:
    """The export of a side with one chain box, whose block of a period's copies is a scalar on
    the head, against the box-free ``flat``."""
    from archytaszx.semantics.kernel import _var
    from archytaszx.semantics.lean_pathsum import _scalars
    from archytaszx.semantics.periodic import PeriodicError, chain_period, shift_ratio

    if len(s.boxes) != 1 or (s.p, s.r) != (1, 0):
        raise PathSumUnsupported("not one chain box with the index as its count")
    try:
        found = chain_period(chained, str(index))
        if found is None:
            raise PathSumUnsupported("no chain box over the index")
        p = found[0]
        ra, rb = (shift_ratio(d, str(index), p) for d in (chained, flat))
    except PeriodicError as exc:
        raise PathSumUnsupported(str(exc)) from exc
    net, nodes, outs, ins = _flat_net(flat)
    parts = _Parts(s, 1 + _ChainLabels(s.side, 1).sizes())
    if not _fam_ok(parts.w, parts.u, parts.tl.net, parts.cp.net, parts.hd.net, range(parts.m)):
        raise PathSumUnsupported("the chain's labels are not a chain family's")
    if parts.m != len(net.net[2]) or str(_flat(flat)[0]) != str(s.side.dim):
        raise PathSumUnsupported("the two sides differ in boundary")
    nv = _var(str(index))
    sc = _scalars()
    sc.nats.add(str(index))
    sc.nat = lambda _: nv
    scalars = [
        _Growing(tag, sp.sympify(d.scalar.to_sympy()), index, nv, sc)
        for tag, d in (("A", chained), ("G", flat))
    ]
    pieces = _Pieces(s.side.dim)
    step = pieces.add("PS", parts.block(p), ra, parts.head(), rb)
    bases: list[tuple[_Piece, sp.Expr, sp.Expr]] = []
    for r in range(p):
        a, b = (g.scalar.subs(index, r) for g in scalars)
        for i, (sa, sb) in enumerate(itertools.product(_closed(a), _closed(b))):
            try:
                piece = pieces.add(f"PB{r}", parts.family(r), sa, net, sb)
            except PathSumUnsupported:
                if i + 1 == len(_closed(a)) * len(_closed(b)):
                    raise
                continue
            bases.append((piece, sa, sb))
            break
    notes = [
        "`LA` is the side with its chain box `cA`; `main` gives its expansion at every copy count",
        "equal to `G`, each under its own scalar (`sA`, `sG`). `PS` proves the block of",
        f"{p} copies against the head equal to the head up to a scalar, `PB0` to `PB{p - 1}` the",
        f"two sides at 0 to {p - 1} copies, all by the normaliser; `period_diagrams` closes the",
        "induction.",
    ]
    lines, bind, env, _ = _head("A chain periodic in its copies", notes, pieces)
    u = "(chU cA WA)"
    goal = (
        f"blkNet WA {u} (DA.chCp cA WA) (DA.chHdN cA WA) {p}",
        f"headNet {u} (DA.chHdN cA WA)",
    )
    hyp = "".join(f" {m[1]}" for m in _BINDER.finditer(bind))
    left, right = f"(sA {nv}) (LA.expandOpen cA {nv})", f"(sG {nv}) G"
    ends = (right, left) if turned else (left, right)
    lines += [
        *_side_lines("A", s, parts.w, pieces, "The side with its chain box."),
        *_flat_lines(flat, net, nodes, outs, ins, pieces),
        *scalars[0].lines("with"),
        *scalars[1].lines("without"),
        *scalars[0].grows(p, ra, step.left),
        *scalars[1].grows(p, rb, step.right),
        (
            f"theorem step{bind} :\n    Equal {env} {step.left} ({goal[0]})\n"
            f"      {step.right} ({goal[1]}) := by"
        ),
        step.moved(goal, env),
    ]
    for r, (piece, sa, sb) in enumerate(bases):
        fam = (f"DA.chFam cA WA {r}", f"G.toNet {parts.m}")
        lines += [
            *scalars[0].value(r, sa, piece.left),
            *scalars[1].value(r, sb, piece.right),
            (
                f"theorem base{r}{bind} :\n    Equal {env} (sA {r}) ({fam[0]})\n"
                f"      (sG {r}) ({fam[1]}) := by"
            ),
            f"  rw [sA_at{r}, sG_at{r}]",
            piece.moved(fam, env),
        ]
    lines += [
        "/-- The two sides equal at every index. -/",
        f"theorem {name}{bind} ({nv} : ℕ) :",
        f"    DEqual {env} {ends[0]}\n      {ends[1]} := by",
        *(["  refine DEqual_symm ?_"] if turned else []),
        "  unfold expandOpen",
        "  rw [holdA]",
        "  exact period_diagrams (by norm_num) okA (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by unfold portsOK; decide +kernel) (by decide +kernel)",
        f"    (fun _ _ => rfl) (fun _ => rfl) (o := {parts.m}) (by decide +kernel) fA sA_grow",
        f"    sG_grow (step{hyp}) (fun r hr => by",
        f"      interval_cases r\n{chr(10).join(f'      · exact base{r}{hyp}' for r in range(p))})",
        f"    {nv}",
        "",
        "end ArchytasZX.Export",
        "",
    ]
    return "\n".join(lines)


def _regroup(a: _Side, b: _Side, index: sp.Symbol, name: str) -> str:
    """The export of two single chain boxes of ``p n`` and ``q n`` copies."""
    from archytaszx.semantics.kernel import _var

    if a.r or b.r:
        raise PathSumUnsupported("a chain box with copies beyond the blocks")
    if str(a.side.dim) != str(b.side.dim) or len(a.side.links) != len(b.side.links):
        raise PathSumUnsupported("the two chain boxes differ in dimension or links")
    size = 1 + max(_ChainLabels(s.side, 1).sizes() for s in (a, b))
    pa, pb = _Parts(a, b.p * size), _Parts(b, a.p * size)
    v = a.p * b.p * size
    if pa.m != pb.m:
        raise PathSumUnsupported("the two sides differ in boundary")
    for q in (pa, pb):
        if not _fam_ok(q.w, q.u, q.tl.net, q.cp.net, q.hd.net, range(q.m)):
            raise PathSumUnsupported("the chain's labels are not a chain family's")
    up = [_sh(pa.w, a.p - 1, x) for x in pa.u]

    def key(part: _PNet) -> tuple[list[str], list[int]]:
        rows = zip(part.net[0], part.phases, strict=True)
        return sorted(repr((n, q)) for n, q in rows), sorted(part.net[1])

    for x, y in ((pa.tl, pb.tl), (pa.hd, pb.hd)):
        if key(x.raised(pa.w, a.p - 1)) != key(y.raised(pb.w, b.p - 1)):
            raise PathSumUnsupported("the nodes outside the chain boxes differ")
    ga, gb = pa.grouped(a.p, v), pb.grouped(b.p, v)
    tl, hd = pa.tl.raised(pa.w, a.p - 1), pa.hd.raised(pa.w, a.p - 1)
    for g in (ga, gb):
        if not _fam_ok(v, up, tl.net, g.net, hd.net, range(pa.m), False):
            raise PathSumUnsupported("a block's labels are not a chain family's")
    a0, ra = _ratio(a.side.scalar, index)
    b0, rb = _ratio(b.side.scalar, index)
    if simplify(a0 - b0) != 0 or a0 != 1:
        raise PathSumUnsupported("the scalars at no copies are not 1")
    pieces = _Pieces(a.side.dim)
    cell = pieces.add("PC", ga, ra, gb, rb)
    notes = [
        "Each side is one chain box; `main` gives the two expansions equal at every index. `PC`",
        f"proves blocks of {a.p} and {b.p} of their copies equal by the normaliser;",
        "`regroup_diagrams` reads both boxes as blocks of these.",
    ]
    lines, bind, env, _ = _head("A chain box regrouped", notes, pieces)
    nv = _var(str(index))
    ua, ub = f"((chU cA WA).map (sh WA ({a.p} - 1)))", "(chU cB WB)"
    goal = (
        f"cellNet {v} {ua} (grpNet WA (chU cA WA) (fun _ => DA.chCp cA WA) {a.p} 0)",
        f"cellNet {v} {ua} (grpNet WB {ub} (fun _ => DB.chCp cB WB) {b.p} 0)",
    )
    hyp = " ".join(m[1] for m in _BINDER.finditer(bind))
    dk = "(by decide +kernel)"
    lines += [
        *_side_lines("A", a, pa.w, pieces, "The left side."),
        *_side_lines("B", b, pb.w, pieces, "The right side."),
        (
            f"theorem cell{bind} :\n    Equal {env} {cell.left} ({goal[0]})\n"
            f"      {cell.right} ({goal[1]}) := by"
        ),
        cell.moved(goal, env),
        "/-- The two sides equal at every index. -/",
        f"theorem {name}{bind} ({nv} : ℕ) :",
        f"    DEqual {env} (1 * ({cell.left}) ^ {nv}) (LA.expandOpen cA ({nv} * {a.p}))",
        f"      (1 * ({cell.right}) ^ {nv}) (LB.expandOpen cB ({nv} * {b.p})) := by",
        "  unfold expandOpen",
        "  rw [holdA, holdB]",
        f"  exact regroup_diagrams (V := {v}) okA okB {' '.join([dk] * 9)}",
        f"    (fun _ _ => rfl) (fun _ => rfl) (o := {pa.m}) {dk} fA fB",
        f"    {' '.join([dk] * 9)} (cell {hyp}) {nv}",
        "",
        "end ArchytasZX.Export",
        "",
    ]
    return "\n".join(lines)


@same_boundary(PathSumUnsupported)
def export_meeting(left: Diagram, right: Diagram, name: str = "main") -> str:
    """:func:`export_counted`, then two sides of boxes read as index ranges
    (``export_ranges``)."""
    try:
        return export_counted(left, right, name)
    except PathSumUnsupported as exc:
        if not (left.bang_boxes and right.bang_boxes):
            raise
        from archytaszx.semantics.box_ranges import export_ranges

        try:
            return export_ranges(left, right, name)
        except PathSumUnsupported as other:
            raise PathSumUnsupported(f"{exc}; index ranges: {other}") from exc


def export_counted(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean 4 source proving ``left = right`` over the diagrams at every value of their one copy
    count symbol: chain boxes that cancel against a side without boxes (``meet_diagrams``), or
    two single chain boxes of ``p n`` and ``q n`` copies (``regroup_diagrams``), or one chain box
    whose block of some copies is a scalar on its head (``period_diagrams``), or boxes of the
    same count on both sides, copy by copy (``export_cells``), or one box a side with one phase
    reading the copy index (``export_copy_family``);
    :class:`PathSumUnsupported` outside that form."""
    boxed = [bool(d.bang_boxes) for d in (left, right)]
    symbols = {
        s
        for d in (left, right)
        for b in d.bang_boxes.values()
        for s in b.multiplicity.to_sympy().free_symbols
    }
    if len(symbols) != 1:
        raise PathSumUnsupported("the box multiplicities have no single symbol")
    index = symbols.pop()
    if any(
        str(index) in n.phase.free_symbols
        for d in (left, right)
        for n in d.nodes.values()
        if n.phase is not None
    ):
        raise PathSumUnsupported("a phase reads the copy count")
    reasons: list[str] = []
    if all(boxed):
        from archytaszx.semantics.lean_cells import export_cells
        from archytaszx.semantics.lean_copyphase import export_copy_family
        from archytaszx.semantics.lean_net import NetUnsupported

        try:
            return export_cells(left, right, index, name)
        except PathSumUnsupported as exc:
            reasons.append(str(exc))
        try:
            return export_copy_family(left, right, name)
        except (NetUnsupported, ScalarUnsupported) as exc:
            reasons.append(f"copy-index phases: {exc}")
        tries = [(a, b) for a in _sides(left, index) for b in _sides(right, index)]
        for a, b in tries:
            if len(left.bang_boxes) != 1 or len(right.bang_boxes) != 1:
                raise PathSumUnsupported("several chain boxes on a side against chain boxes")
            try:
                return _regroup(a, b, index, name)
            except PathSumUnsupported as exc:
                reasons.append(str(exc))
    else:
        chained, flat = (left, right) if boxed[0] else (right, left)
        for s in _sides(chained, index):
            try:
                return _meet(s, flat, index, name, not boxed[0])
            except PathSumUnsupported as exc:
                reasons.append(str(exc))
            try:
                return _period(s, flat, chained, index, name, not boxed[0])
            except (PathSumUnsupported, ScalarUnsupported) as exc:
                reasons.append(str(exc))
    raise PathSumUnsupported("; ".join(dict.fromkeys(reasons)))


__all__ = ["export_meeting"]
