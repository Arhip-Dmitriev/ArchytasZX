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
"""cuccaro_cell: a cuccaro adder circuit altered inside one cell against the two-register adder,
told apart by the path sums of the altered cell and of an unaltered one."""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from typing import NamedTuple

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import (
    Cyclo,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    canonical,
    difference_point,
    entry_at,
    reduce,
    restrict_boundary,
    term_limit,
)
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.semantics import lean_cucc
from archytaszx.semantics.lean_cucc import _CELL, _W
from archytaszx.semantics.pathsum_diagram import (
    PathSumComparison,
    _turns_table,
    from_diagram,
    index_tuple,
    port_bits,
)

CELL_TERMS = 1 << 13
"""The most phase terms of a sum in reduction."""
UP, UP_BACK, LOW, LOW_BACK, A_IN, A_OUT, B_IN, B_OUT = 0, 1, 68, 69, 70, 71, 72, 73
"""A cell's ports: the carry to the next cell and back, the carry from the previous cell and
back, the two register bits before and after."""

_SHIFT = 1000
"""Added to a path variable of a cell."""

_Labels = list[tuple[tuple[int, ...], tuple[int, ...]]]
Sign = tuple[str, int, int, tuple[Fraction | int, ...]]


class _Chain(NamedTuple):
    """The chain's place of each unaltered node, the cells of the altered part and its nodes."""

    place: dict[NodeId, int]
    cells: list[int]
    extra: list[NodeId]
    missing: bool


def _signs(diagram: Diagram) -> list[Sign]:
    """Each node's kind, leg counts and phase in eighths of a turn, by node id."""
    out: list[Sign] = []
    for nid in sorted(diagram.nodes):
        node = diagram.nodes[nid]
        table = () if node.phase is None else tuple(8 * t for t in _turns_table(nid, node, 2))
        out.append(
            (_kind(diagram, nid), node.num_outputs, node.num_inputs, table if any(table) else ())
        )
    return out


def _kind(diagram: Diagram, nid: NodeId) -> str:
    """The network's letter for a node."""
    from archytaszx.diagram.generators import (
        DIM_BINDER,
        DIM_SPLITTER,
        FOURIER_BOX,
        X_SPIDER,
        Z_SPIDER,
    )

    letters = {
        Z_SPIDER.name: "Z",
        X_SPIDER.name: "X",
        FOURIER_BOX.name: "F",
        DIM_BINDER.name: "B",
        DIM_SPLITTER.name: "S",
    }
    return letters.get(diagram.nodes[nid].generator_type.name, "")


def _cell_of(place: int) -> int:
    """The cell of a place in the chain, the cap in the lowest."""
    return max(place - 1, 0) // _CELL


def _order(n: int, cut: int) -> list[int]:
    """The chain's places in the circuit's order."""
    up = [1 + i * _CELL + q for i in range(n) for q in range(cut)]
    return [0, *up, *(1 + i * _CELL + q for i in reversed(range(n)) for q in range(cut, _CELL))]


def _aligned(diagram: Diagram, n: int) -> _Chain | None:
    """``diagram`` laid along the chain of ``n`` cells but for one run of nodes, the cut with the
    shortest run, or but for some wires."""
    cell, phases = lean_cucc._cell()
    chain: list[Sign] = [
        (k, len(o), len(i), t if any(t := phases.get(p, ())) else ())
        for k, o, i, _d, p in [("X", (0,), (), 1, 0), *cell]
    ]
    mine, ids = _signs(diagram), sorted(diagram.nodes)
    best: tuple[int, list[int], int, int] | None = None
    rewired: tuple[dict[NodeId, int], list[int]] | None = None
    for cut in range(1, _CELL):
        order = _order(n, cut)
        signs = [chain[(c - 1) % _CELL + 1 if c else 0] for c in order]
        most = min(len(signs), len(mine))
        head = next((i for i in range(most) if signs[i] != mine[i]), most)
        tail = next((i for i in range(most - head) if signs[-1 - i] != mine[-1 - i]), most - head)
        gap = max(len(signs), len(mine)) - head - tail
        if best is None or gap < best[0]:
            best = gap, order, head, tail
        if not gap:
            moved = _moved(diagram, n, dict(zip(ids, order, strict=True)))
            if rewired is None or len(moved[1]) < len(rewired[1]):
                rewired = moved
    if rewired is not None:
        return _Chain(rewired[0], sorted({_cell_of(p) for p in rewired[1]}), [], False)
    if best is None or best[0] > _CELL:
        return None
    _gap, order, head, tail = best
    place = dict(zip(ids[:head], order[:head], strict=True))
    place |= dict(zip(ids[len(ids) - tail :], order[len(order) - tail :], strict=True))
    extra = ids[head : len(ids) - tail]
    cells = {_cell_of(c) for c in order[head : len(order) - tail]}
    missing = bool(cells)
    if not missing:
        new = set(extra)
        for w in diagram.wires:
            for x, y in ((w.a.node_id, w.b.node_id), (w.b.node_id, w.a.node_id)):
                if x in new and y in place:
                    cells.add(_cell_of(place[y]))
    return _Chain(place, sorted(cells), extra, missing)


def _label(labels: _Labels, place: Mapping[NodeId, int], ref: PortRef) -> int:
    """The chain's label at a port of an unaltered node."""
    outs, ins = labels[place[ref.node_id]]
    return (outs if ref.direction is Direction.OUTPUT else ins)[ref.index]


def _labels(n: int) -> _Labels:
    """The output and input labels of each place of the chain."""
    return [(o, i) for _k, o, i, _d, _p in lean_cucc._cb(n)]


def _registers(n: int) -> dict[int, int]:
    """The chain's label of each boundary place."""
    regs = ((2, A_IN), (0, A_OUT), (3, B_IN), (1, B_OUT))
    out = {lean_cucc._reg(n, r, j): j * _W + v for r, v in regs for j in range(n)}
    return out | {0: (n - 1) * _W + LOW_BACK}


def _moved(
    diagram: Diagram, n: int, place: dict[NodeId, int]
) -> tuple[dict[NodeId, int], list[int]]:
    """``place`` and the places of the ends of each wire that is not the chain's."""
    labels, reg, out = _labels(n), _registers(n), []
    for w in diagram.sorted_wires():
        if _label(labels, place, w.a) != _label(labels, place, w.b):
            out += [place[w.a.node_id], place[w.b.node_id]]
    for p, ref in enumerate((*diagram.boundary_outputs, *diagram.boundary_inputs)):
        if _label(labels, place, ref) != reg[p]:
            out.append(place[ref.node_id])
    return place, out


def _open(diagram: Diagram, keep: set[NodeId]) -> tuple[Diagram, list[tuple[PortRef, PortRef]]]:
    """``diagram`` on the nodes ``keep`` with every wire to another node cut open, and each cut
    wire's kept and other end; its boundary is its own ports, then the cut ones."""
    cuts = []
    for w in diagram.sorted_wires():
        for a, b in ((w.a, w.b), (w.b, w.a)):
            if a.node_id in keep and b.node_id not in keep:
                cuts.append((a, b))
    ends = [r for r in (*diagram.boundary_outputs, *diagram.boundary_inputs) if r.node_id in keep]
    out = diagram.copy()
    out.set_boundary_inputs([])
    out.set_boundary_outputs([])
    for nid in [x for x in out.nodes if x not in keep]:
        out.remove_node(nid)
    out.set_boundary_outputs([*ends, *(a for a, _b in cuts)])
    return out, cuts


def _sum(diagram: Diagram) -> PathSum:
    """The path sum of ``diagram`` over bits."""
    out = from_diagram(diagram, triangles=True)
    if not isinstance(out, PathSum):
        raise PathSumUnsupported("a cell over another base")
    return out


def _named(ps: PathSum, names: Sequence[int], cap: bool, top: bool) -> PathSum:
    """``ps`` with its boundary renamed to ``names`` and both ends of the carry to the next cell
    one variable, summed with ``top``; the carry from the previous cell 0 with ``cap``."""
    if len(names) != len(ps.boundary) or len(set(names)) != len(names):
        raise PathSumUnsupported("the ports of a cell are not those of the chain")
    to = dict(zip(ps.boundary, (UP if v == UP_BACK else v for v in names), strict=True))

    def name(m: frozenset[int]) -> frozenset[int]:
        return frozenset(to.get(v, v + _SHIFT) for v in m)

    phase = PhasePoly()
    for m, c in ps.phase.terms.items():
        phase.add(name(m), c)
    ports = sorted(set(to.values()))
    held = {UP} & set(ports) if top else set()
    out = PathSum(
        tuple(v for v in ports if v not in held),
        {*held, *(v + _SHIFT for v in ps.path)},
        phase,
        ps.const,
        ps.sqrt2,
        [_merged(name(m) for m in q) for q in ps.constraints],
    )
    return restrict_boundary(out, {LOW: 0}) if cap else out


def _merged(monos: Iterable[frozenset[int]]) -> frozenset[frozenset[int]]:
    """The F_2 sum of monomials."""
    return frozenset(m for m, c in Counter(monos).items() if c % 2)


class _Cut:
    """An altered circuit of ``n`` cells laid along the chain."""

    def __init__(self, diagram: Diagram, n: int, chain: _Chain) -> None:
        self.diagram, self.n, self.chain = diagram, n, chain
        self.labels, self.reg = _labels(n), _registers(n)
        self.ends = (*diagram.boundary_outputs, *diagram.boundary_inputs)

    def at(self, ref: PortRef) -> int:
        """The chain's label at a port of an unaltered node."""
        return _label(self.labels, self.chain.place, ref)

    def nodes(self, cell: int) -> set[NodeId]:
        """The unaltered nodes of a cell."""
        return {x for x, p in self.chain.place.items() if p and _cell_of(p) == cell}

    def own(self, keep: set[NodeId]) -> list[int]:
        """The boundary places on the nodes ``keep``."""
        return [p for p, r in enumerate(self.ends) if r.node_id in keep]

    def cell_sum(self, cell: int, altered: int) -> PathSum:
        """The path sum of ``cell`` over its ports, as the cell ``altered`` has them."""
        keep, base = self.nodes(cell), (self.n - 1 - cell) * _W
        if cell == altered:
            keep |= set(self.chain.extra)
        part, cuts = _open(self.diagram, keep)
        if cell != altered:
            part.set_scalar(Scalar(sp.sqrt(2) ** (16 * self.n - 1)))
        names = [self.reg[p] - base for p in self.own(keep)]
        names += [self.at(b if cell == altered else a) - base for a, b in cuts]
        return _named(_sum(part), names, altered == 0, altered == self.n - 1)

    def point(self, altered: int, ports: Mapping[int, int]) -> dict[int, int] | None:
        """The boundary point whose carries give the cell ``altered`` the values ``ports``: both
        bits of each lower cell its carry in, those of each higher cell 0, the outputs of the
        other cells the support of the circuit without the cell."""
        n, k = self.n, self.n - 1 - altered
        inside = self.nodes(altered) | set(self.chain.extra)
        keep = set(self.diagram.nodes) - inside
        part, cuts = _open(self.diagram, keep)
        out: dict[int, int] = {}
        carry = ports.get(LOW, 0)
        for j in range(n):
            for r in (2, 3):
                out[lean_cucc._reg(n, r, j)] = carry if j > k else 0
        for p in self.own(inside):
            out[p] = ports[self.reg[p] - k * _W]
        rest = _sum(part)
        own = self.own(keep)
        at = {v: out[p] for v, p in zip(rest.boundary, own, strict=False) if p in out}
        for v, (a, _b) in zip(rest.boundary[len(own) :], cuts, strict=True):
            label = self.at(a) - k * _W
            at[v] = ports.get(UP if label == UP_BACK else label, 0)
        form = canonical(reduce(restrict_boundary(rest, at)))
        if form is None or form.zero:
            return None
        got = form.support_point()
        return out | {p: got[v] for v, p in zip(rest.boundary, own, strict=False) if v in got}


def cell_difference(left: Diagram, right: Diagram) -> PathSumComparison | None:
    """UNEQUAL for a cuccaro adder circuit ``left`` altered in one cell and the two-register
    adder ``right``, at the entry where the altered cell and an unaltered one differ, both
    values those of the whole diagrams; None otherwise."""
    ports = len(left.boundary_outputs) + len(left.boundary_inputs)
    n, rest = divmod(ports - 1, 4)
    if rest or n < 3 or abs(len(left.nodes) - 1 - _CELL * n) > _CELL:
        return None
    if len(left.boundary_inputs) != 2 * n or len(right.boundary_inputs) != 2 * n:
        return None
    spec = Counter(k for k, _o, _i, _d, _p in lean_cucc._spec(n))
    try:
        if port_bits(left) != [1] * ports or port_bits(right) != [1] * ports:
            return None
        if Counter(_kind(right, x) for x in right.nodes) != spec:
            return None
        chain = _aligned(left, n)
        if chain is None:
            return None
        cut, sums = _Cut(left, n, chain), (_sum(left), _sum(right))
    except PathSumUnsupported:
        return None
    for cell in chain.cells if len(chain.cells) == 1 or not chain.missing else ():
        try:
            with term_limit(CELL_TERMS):
                found = _entry(cut, cell, sums)
        except PathSumUnsupported:
            continue
        if found is None:
            return None
        point, x, y = found
        return PathSumComparison(
            "unequal",
            f"cell {cell} of {n} differs from the adder's",
            index_tuple([1] * ports, point),
            x,
            y,
        )
    return None


def _entry(
    cut: _Cut, cell: int, sums: tuple[PathSum, PathSum]
) -> tuple[dict[int, int], Cyclo, Cyclo] | None:
    """The one boundary point built from the forms of the altered cell and of an unaltered one,
    :func:`~archytaszx.algebra.pathsum.difference_point` of them carried out by
    :meth:`_Cut.point`, with its values on both sides; None when these agree."""
    other = next(i for i in range(cut.n - 1) if i != cell)
    forms = [canonical(reduce(cut.cell_sum(i, cell))) for i in (cell, other)]
    if forms[0] is None or forms[1] is None or forms[0].boundary != forms[1].boundary:
        raise PathSumUnsupported("a cell without a canonical form over the chain's ports")
    ports = difference_point(forms[0], forms[1])
    point = None if ports is None else cut.point(cell, ports)
    if point is None:
        return None
    x, y = entry_at(sums[0], point), entry_at(sums[1], point)
    return (point, x, y) if x != y else None


__all__ = ["cell_difference"]
