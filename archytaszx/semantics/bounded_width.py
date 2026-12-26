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

"""Two families of bounded width at fixed dimensions, decided for every value of their one count.

:func:`family` reads a pair over the count ``n`` as start * T(0) ... T(n - 1) * end: the boxes
over ``a n + b`` copies step together, ``a`` copies per step, and the cut between two steps holds
the chain links' wires, one wire per hub (a spider outside with a leg per copy) and the wires
carried from the start to the end. :func:`settle` grows, per residue of ``n`` modulo the period
``p``, the span of the joint states of both sides that a boundary value reaches; the sides are
equal at every ``n`` exactly when the end functional vanishes on it. A span has at most
``D = D_left + D_right`` dimensions, so a pair that differs does so at some ``n < p D`` (for a
ring ``n <= p D``). The arithmetic is exact (:mod:`~archytaszx.algebra.laurent`)."""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Split,
    Terms,
    common_ring,
    root_of,
    scalar_terms,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.algebra.phase import PairPhase, Phase
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import (
    BangBox,
    expand_concrete_boxes,
    free_mult_symbols,
    index_symbols,
)
from archytaszx.diagram.graph import (
    BangBoxId,
    Diagram,
    Direction,
    GeneralBoxError,
    Node,
    NodeId,
    PortRef,
)

MAX_PERIOD = 64
"""The longest period of the copies settled."""

MAX_WIDTH = 256
"""The largest joint cut dimension ``D`` settled."""

MAX_LETTERS = 4096
"""The most values of one step's open legs, of the start's legs or of the end's."""

MAX_WORK = 1 << 24
"""The largest bound ``p D^2 (D + letters)`` on the span's arithmetic settled."""

MAX_TABLE = 1 << 17
"""The most entries of an intermediate table."""

Label = tuple[Any, ...]
Key = tuple[int, ...]
Table = tuple[tuple[Label, ...], dict[Key, Laurent]]
State = tuple[int, Key]
Vector = dict[State, Laurent]


class Outside(Exception):
    """The pair is no family of bounded width; the message names the part outside."""


class OverLimit(Exception):
    """The work of a family of bounded width is above a limit."""


# -- exact tables ---------------------------------------------------------------------------


def _join(a: Table, b: Table) -> Table:
    """The product of two tables over the union of their labels."""
    if len(a[1]) < len(b[1]):
        a, b = b, a
    shared = [x for x in b[0] if x in a[0]]
    rest = [i for i, x in enumerate(b[0]) if x not in a[0]]
    at_a = [a[0].index(x) for x in shared]
    at_b = [b[0].index(x) for x in shared]
    groups: dict[Key, list[tuple[Key, Laurent]]] = {}
    for key, value in b[1].items():
        short = tuple(key[i] for i in at_b)
        groups.setdefault(short, []).append((tuple(key[i] for i in rest), value))
    out: dict[Key, Laurent] = {}
    for key, value in a[1].items():
        for more, other in groups.get(tuple(key[i] for i in at_a), ()):
            product = value * other
            if product:
                out[key + more] = product
        if len(out) > MAX_TABLE:
            raise OverLimit(f"a table has more than {MAX_TABLE} entries")
    return (*a[0], *(b[0][i] for i in rest)), out


def _sum_out(table: Table, label: Label) -> Table:
    """``table`` summed over ``label``."""
    at = table[0].index(label)
    out: dict[Key, Laurent] = {}
    for key, value in table[1].items():
        short = key[:at] + key[at + 1 :]
        old = out.get(short)
        out[short] = value if old is None else old + value
    return table[0][:at] + table[0][at + 1 :], {k: v for k, v in out.items() if v}


def contract(tables: Sequence[Table], keep: Sequence[Label], ring: LaurentRing) -> Table:
    """The network ``tables`` summed over every label off ``keep``, over ``keep`` in order."""
    todo = list(tables)
    kept = set(keep)
    open_labels = {x for labels, _entries in todo for x in labels} - kept
    while open_labels:

        def score(x: Label) -> tuple[int, int, str]:
            held = [t for t in todo if x in t[0]]  # noqa: B023
            return len({y for t in held for y in t[0]}), sum(len(t[1]) for t in held), repr(x)

        label = min(open_labels, key=score)
        open_labels.discard(label)
        held = sorted((t for t in todo if label in t[0]), key=lambda t: len(t[1]))
        todo = [t for t in todo if label not in t[0]]
        table = held[0]
        for other in held[1:]:
            table = _join(table, other)
        todo.append(_sum_out(table, label))
    result: Table = ((), {(): ring.one})
    for table in sorted(todo, key=lambda t: len(t[1])):
        result = _join(result, table)
    order = [result[0].index(x) for x in keep]
    return tuple(keep), {tuple(k[i] for i in order): v for k, v in result[1].items()}


# -- networks before the ring is known ------------------------------------------------------


ONE: Terms = [(Cyclo.rational(1), {})]
MINUS: Terms = [(Cyclo.rational(-1), {})]


@dataclass
class Net:
    """A network: its tensors, the number of ``1 / sqrt(d)`` left out per ``d``, its scalars."""

    parts: list[tuple[str, tuple[int, ...], Any, tuple[Label, ...]]] = field(default_factory=list)
    roots: dict[int, int] = field(default_factory=dict)
    terms: list[Terms] = field(default_factory=list)
    count: int = 0

    def label(self) -> Label:
        """A label of its own."""
        self.count += 1
        return ("t", self.count)

    def same(self, d: int, a: Label, b: Label) -> None:
        """The wire from ``a`` to ``b``."""
        self.parts.append(("same", (d, d), None, (a, b)))

    def fourier(self, d: int, leg: Label, k: Label, out: bool) -> None:
        """``omega^(leg k)``, conjugated off the outputs, its ``1 / sqrt(d)`` counted."""
        self.parts.append(("fourier", (d, d), 1 if out else -1, (leg, k)))
        self.roots[d] = self.roots.get(d, 0) + 1

    def spider(self, d: int, coefficients: list[Terms], legs: Sequence[Label]) -> None:
        """A Z spider."""
        self.parts.append(("spider", (d,) * len(legs), coefficients, tuple(legs)))

    def table(self, dims: Sequence[int], entries: dict[Key, Terms], legs: Sequence[Label]) -> None:
        """A tensor by its nonzero entries."""
        self.parts.append(("table", tuple(dims), entries, tuple(legs)))

    def w_node(self, d: int, outs: Sequence[Label], root: Label) -> None:
        """A W node."""
        entries: dict[Key, Terms] = {(0,) * (len(outs) + 1): ONE}
        for i in range(1, d):
            for at in range(len(outs)):
                entries[(*(i if x == at else 0 for x in range(len(outs))), i)] = ONE
        self.table((d,) * (len(outs) + 1), entries, (*outs, root))

    def numbers(self) -> Iterator[Terms]:
        """Every number of the network."""
        yield from self.terms
        for kind, _dims, data, _legs in self.parts:
            if kind == "spider":
                yield from data
            elif kind == "table":
                yield from data.values()

    def tables(self, ring: LaurentRing) -> list[Table]:
        """The tensors and scalars over ``ring``, without the square roots."""
        out: list[Table] = [((), {(): element(ring, t)}) for t in self.terms]
        for kind, dims, data, legs in self.parts:
            if kind == "table":
                entries = {k: element(ring, v) for k, v in data.items()}
            elif kind == "same":
                entries = {(v, v): ring.one for v in range(dims[0])}
            elif kind == "fourier":
                d = dims[0]
                entries = {
                    (x, y): ring.root(Fraction(data * x * y, d)) for x in range(d) for y in range(d)
                }
            elif legs:
                entries = {(k,) * len(legs): element(ring, t) for k, t in enumerate(data)}
            else:
                entries = {(): element(ring, [t for terms in data for t in terms])}
            out.append(_distinct(legs, entries, ring))
        return out

    def over(self, keep: Sequence[tuple[Label, int]], ring: LaurentRing) -> dict[Key, Laurent]:
        """The entries over the labels ``keep`` with their dimensions, a label that no tensor
        reads being free."""
        tables = self.tables(ring)
        read = {x for labels, _entries in tables for x in labels}
        names = dict.fromkeys(x for x, _d in keep)
        for x, d in dict(keep).items():
            if x not in read:
                tables.append(((x,), {(v,): ring.one for v in range(d)}))
        order = list(names)
        found = contract(tables, order, ring)[1]
        at = [order.index(x) for x, _d in keep]
        return {tuple(k[i] for i in at): v for k, v in found.items()}


def _distinct(legs: tuple[Label, ...], entries: dict[Key, Laurent], ring: LaurentRing) -> Table:
    """The table over the distinct labels of ``legs``, a repeated label read once."""
    names = tuple(dict.fromkeys(legs))
    if len(names) == len(legs):
        return names, {k: v for k, v in entries.items() if v}
    out: dict[Key, Laurent] = {}
    for key, value in entries.items():
        seen: dict[Label, int] = {}
        if all(seen.setdefault(x, v) == v for x, v in zip(legs, key, strict=True)):
            short = tuple(seen[x] for x in names)
            out[short] = out.get(short, ring.zero) + value
    return names, {k: v for k, v in out.items() if v}


def element(ring: LaurentRing, terms: Terms) -> Laurent:
    """The ring element of ``terms``."""
    total = ring.zero
    for number, parts in terms:
        total = total + ring.cyclo(number) * ring.root(Fraction(0), parts)
    return total


def _values_of(values: Mapping[str, int]) -> dict[str | Phase, int | sp.Expr | Phase]:
    """``values`` as a substitution."""
    return {name: value for name, value in values.items()}


def _coefficients(node: Node, values: Mapping[str, int], d: int) -> list[Terms]:
    """A spider's coefficient at each leg value, its counts set to ``values``."""
    phase = node.phase
    if phase is None:
        return [ONE] * d
    if phase.free_symbols & set(values):
        phase = phase.substitute(_values_of(values))
    out: list[Terms] = []
    for k in range(d):
        const, parts = split_turns(phase.get(k).to_sympy_turns())
        turn = Cyclo.root(const)
        if not phase.is_weighted:
            out.append([(turn, parts)])
            continue
        term: Terms = []
        for c, p in scalar_terms(phase.weight(k).to_sympy()):
            both = {a: p.get(a, Fraction(0)) + parts.get(a, Fraction(0)) for a in {*p, *parts}}
            term.append((c * turn, {a: x for a, x in both.items() if x}))
        out.append(term)
    return out


def _add_node(
    net: Net, node: Node, outs: Sequence[Label], ins: Sequence[Label], values: Mapping[str, int]
) -> None:
    """The tensor of ``node`` with its legs labelled."""
    kind = node.generator_type.name
    dims = [int(p.dim.to_int()) for p in (*node.outputs, *node.inputs)]
    legs = (*outs, *ins)
    if kind in ("Z", "X"):
        if not dims and node.phase is None:
            raise Outside("a spider has neither legs nor a phase vector")
        d = dims[0] if dims else int(node.phase.dim.to_int())  # type: ignore[union-attr]
        coefficients = _coefficients(node, values, d)
        if kind == "Z":
            net.spider(d, coefficients, legs)
            return
        k = net.label()
        net.spider(d, coefficients, (k,))
        for x in outs:
            net.fourier(d, x, k, True)
        for x in ins:
            net.fourier(d, x, k, False)
        return
    if kind == "F":
        net.fourier(dims[0], outs[0], ins[0], True)
        return
    if kind == "W":
        net.w_node(dims[0], outs, ins[0])
        return
    entries: dict[Key, Terms] = {}
    if kind in ("T", "Ti"):
        for i in range(dims[0]):
            if i:
                entries[(0, i)] = ONE if kind == "T" else MINUS
            entries[(i, i)] = ONE
    elif kind in ("B", "S"):
        s, t = dims[1:] if kind == "B" else dims[:2]
        for a in range(s):
            for b in range(t):
                entries[(a * t + b, a, b) if kind == "B" else (a, b, a * t + b)] = ONE
    elif kind == "Zp" and isinstance(node.phase, PairPhase):
        phase = node.phase
        turns = phase.pair
        if turns.free_symbols & set(values):
            turns = turns.substitute(_values_of(values))
        pair = PairPhase(phase.dim, phase.dim2, turns)
        for i in range(dims[0]):
            for j in range(dims[1]):
                const, parts = split_turns(pair.at_pair(sp.Integer(i), sp.Integer(j)))
                entries[(i, j)] = [(Cyclo.root(const), parts)]
    else:
        raise Outside(f"a node is a {kind}")
    net.table(dims, entries, legs)


# -- reading one side -----------------------------------------------------------------------


Item = tuple[str, tuple[int, ...]]
"""A part of the boundary: ``("fixed", (d,))`` or ``("block", dims)`` with ``dims`` per step."""


@dataclass(frozen=True)
class _Box:
    """A top-level box over ``a n + b`` copies."""

    box: BangBox
    a: int
    b: int


@dataclass(frozen=True)
class _Link:
    """A chain link: copy j's ``p`` wired to copy j + 1's ``q``."""

    box: BangBoxId
    p: PortRef
    q: PortRef
    cyclic: bool


def _linear(expr: sp.Expr, name: str) -> tuple[int, int]:
    """``(a, b)`` with ``expr = a name + b``."""
    symbol = next(s for s in expr.free_symbols if str(s.name) == name)
    poly = sp.Poly(expr, symbol) if expr.is_polynomial(symbol) else None
    if poly is None or poly.degree() != 1 or not all(c.is_Integer for c in poly.all_coeffs()):
        raise Outside(f"a box holds {expr} copies, no fixed multiple of {name} plus a number")
    a, b = (int(c) for c in poly.all_coeffs())
    if a < 1 or b < 0:
        raise Outside(f"a box holds {expr} copies")
    return a, b


class Side:
    """One side read over the count ``index``; ``first`` puts the ``b`` extra copies of a box over
    ``a n + b`` before the steps instead of after them. ``items`` is the boundary, outputs then
    inputs, ``state`` the wires of the cut between two steps."""

    def __init__(self, diagram: Diagram, index: str, first: bool = False) -> None:
        self.d = diagram
        self.index = index
        self.first = first
        self.counts = {index, *index_symbols(diagram)}
        self.partner: dict[PortRef, PortRef] = {}
        for wire in diagram.wires:
            self.partner[wire.a] = wire.b
            self.partner[wire.b] = wire.a
        self.boxes: dict[BangBoxId, _Box] = {}
        self.owner: dict[NodeId, BangBoxId] = {}
        self.grown: dict[PortRef, BangBoxId] = {}
        self.links: list[_Link] = []
        self.link: dict[PortRef, tuple[str, int]] = {}
        self.hubs: dict[NodeId, list[PortRef]] = {}
        self._read_boxes()
        self._read_nodes()
        self._read_wires()
        self.items: list[Item] = []
        self.outputs = 0
        self.fixed_at: dict[tuple[PortRef, int | None], int] = {}
        self.block_at: dict[tuple[PortRef, int], tuple[int, int]] = {}
        self._read_boundary()
        self.early: set[Any] = set()
        self.held: list[tuple[str, int]] = []
        self.moved: list[int] = []
        self.state: list[tuple[Label, int]] = []
        self._split()

    @property
    def fixed(self) -> list[int]:
        """The dimensions of the fixed slots."""
        return [dims[0] for kind, dims in self.items if kind == "fixed"]

    @property
    def blocks(self) -> list[tuple[int, ...]]:
        """The dimensions of each block's legs in one step."""
        return [dims for kind, dims in self.items if kind == "block"]

    @property
    def width(self) -> int:
        """The dimension of the cut."""
        return math.prod(d for _x, d in self.state)

    @property
    def least(self) -> int:
        """The least count at which the steps read this side: 1 for a ring over ``a n`` copies."""
        return int(any(link.cyclic and not self.boxes[link.box].b for link in self.links))

    def _read_boxes(self) -> None:
        for bid, box in sorted(self.d.bang_boxes.items()):
            if box.parent is not None or any(
                other.parent == bid for other in self.d.bang_boxes.values()
            ):
                raise Outside("a box lies inside another box")
            if box.is_pair:
                raise Outside("a box runs over the pairs of copies")
            if box.is_tree or box.is_fed:
                raise Outside("a box is a tree or fed by one")
            if box.multiplicity.free_symbols != {self.index}:
                raise Outside(f"the boxes hold {box.multiplicity} and {self.index} copies")
            a, b = _linear(box.multiplicity.to_sympy(), self.index)
            self.boxes[bid] = _Box(box, a, b)
            for nid in box.node_scope:
                if nid in self.owner:
                    raise Outside("a node lies in two boxes")
                self.owner[nid] = bid
            for p, q in box.links:
                self.link[p] = ("p", len(self.links))
                self.link[q] = ("q", len(self.links))
                self.links.append(_Link(bid, p, q, box.cyclic))
        for bid, item in self.boxes.items():
            for ref in item.box.port_scope:
                if ref.node_id in self.owner or ref in self.grown:
                    raise Outside("a box of legs lies in another box")
                self.grown[ref] = bid
            if item.box.align is not None:
                other = self.boxes[item.box.align]
                if (item.a, item.b) != (other.a, other.b):
                    raise Outside("aligned boxes differ in their count")

    def _read_nodes(self) -> None:
        for nid, node in self.d.nodes.items():
            for port in (*node.inputs, *node.outputs):
                if not port.dim.is_concrete:
                    raise Outside(f"a leg has the dimension {port.dim}, no number")
            if node.phase is not None and not node.phase.dim.is_concrete:
                raise Outside(f"node {nid} has a phase over the dimension {node.phase.dim}")

    def _read_wires(self) -> None:
        def group(bid: BangBoxId) -> BangBoxId:
            align = self.boxes[bid].box.align
            return bid if align is None else align

        for ref in self.grown:
            self.hubs.setdefault(ref.node_id, []).append(ref)
        for wire in self.d.wires:
            ends = (wire.a, wire.b)
            boxed = [self.owner.get(r.node_id) for r in ends]
            if any(r in self.link for r in ends):
                if any(
                    r not in self.link and b is not None for r, b in zip(ends, boxed, strict=True)
                ):
                    raise Outside("a chain ends on a node of a box")
                continue
            if boxed[0] is not None and boxed[1] is not None:
                if group(boxed[0]) != group(boxed[1]):
                    raise Outside("every copy of one box is wired to every copy of another")
            elif boxed[0] is not None or boxed[1] is not None:
                ref = wire.a if boxed[0] is None else wire.b
                self.hubs.setdefault(ref.node_id, []).append(ref)
        for nid, refs in self.hubs.items():
            kind = self._kind(nid)
            if kind not in ("Z", "X") and not (
                kind == "W" and all(r.direction is Direction.OUTPUT for r in refs)
            ):
                raise Outside(f"a {kind} node has a leg per copy")

    def _read_boundary(self) -> None:
        fixed = blocks = 0
        for side, refs in enumerate((self.d.boundary_outputs, self.d.boundary_inputs)):
            if side:
                self.outputs = len(self.items)
            keys = [self._block(r, 2 * at >= len(refs)) for at, r in enumerate(refs)]
            done: set[Any] = set()
            for ref, key in zip(refs, keys, strict=True):
                if key is None:
                    self.fixed_at[ref, None] = fixed
                    self.items.append(("fixed", (self._dim(ref),)))
                    fixed += 1
                    continue
                if key in done:
                    continue
                done.add(key)
                mine = [r for r, k in zip(refs, keys, strict=True) if k == key]
                box = self.boxes[key[0]]
                block = ("block", tuple(self._dim(r) for _ in range(box.a) for r in mine))
                if not self.first:
                    self.items.append(block)
                for copy in range(box.b):
                    for r in mine:
                        self.fixed_at[r, copy] = fixed
                        self.items.append(("fixed", (self._dim(r),)))
                        fixed += 1
                if self.first:
                    self.items.append(block)
                for copy in range(box.a):
                    for s, r in enumerate(mine):
                        self.block_at[r, copy] = (blocks, copy * len(mine) + s)
                blocks += 1

    def _block(self, ref: PortRef, second: bool) -> Any:
        """The block of the boundary holding ``ref``, its box first; None for a fixed slot."""
        if ref in self.grown:
            return (self.grown[ref], ref)
        if ref in self.link or ref.node_id not in self.owner:
            return None
        bid = self.owner[ref.node_id]
        box = self.boxes[bid].box
        half = second and box.sheets
        for g, members in enumerate(box.groups):
            if ref.node_id in members:
                return (bid, g, half)
        return (bid, None, half)

    def _dim(self, ref: PortRef) -> int:
        return int(self.d.nodes[ref.node_id].legs(ref.direction)[ref.index].dim.to_int())

    def _kind(self, nid: NodeId) -> str:
        return str(self.d.nodes[nid].generator_type.name)

    def _legs(self, nid: NodeId) -> tuple[list[PortRef], list[PortRef]]:
        """The output and the input legs of a node."""
        node = self.d.nodes[nid]
        return (
            [PortRef(nid, Direction.OUTPUT, i) for i in range(len(node.outputs))],
            [PortRef(nid, Direction.INPUT, i) for i in range(len(node.inputs))],
        )

    # periods and scalars

    def period(self) -> int:
        """A period of every phase in the copy index and in the count."""
        p = 1
        for node in self.d.nodes.values():
            phase = node.phase
            if phase is None or not phase.free_symbols & self.counts:
                continue
            if isinstance(phase, PairPhase):
                exprs = [phase.pair.to_sympy_turns()]
            else:
                size = range(int(phase.dim.to_int()))
                exprs = [phase.get(k).to_sympy_turns() for k in size]
                if any(phase.weight(k).free_symbols & self.counts for k in size):
                    raise Outside("the weights of a spider change from copy to copy")
            for expr in exprs:
                read = sorted((s for s in expr.free_symbols if str(s) in self.counts), key=str)
                if not read:
                    continue
                expanded = sp.expand(expr)
                if not expanded.is_polynomial(*read):
                    raise Outside(f"the phase {expr} does not repeat from copy to copy")
                for powers, c in sp.Poly(expanded, *read).terms():
                    if any(powers):
                        if not c.is_Rational:
                            raise Outside(f"the phase {expr} does not repeat from copy to copy")
                        p = math.lcm(p, int(c.q))
        return p

    def reads_count(self) -> bool:
        """Whether a phase or a copy scalar reads the count itself."""
        names = [node.phase.free_symbols for node in self.d.nodes.values() if node.phase]
        for item in self.boxes.values():
            if item.box.copy_scalar is not None:
                names.append(item.box.copy_scalar.free_symbols)
        return any(self.index in x for x in names)

    def ratio(self, p: int) -> sp.Expr:
        """The scalar at ``n + p`` over the scalar at ``n``, a constant; checks that every copy
        scalar has period ``p``."""
        from archytaszx.semantics.periodic import PeriodicError, shift_ratio

        for item in self.boxes.values():
            if item.box.copy_scalar is None:
                continue
            expr = item.box.copy_scalar.to_sympy()
            for s in expr.free_symbols:
                if str(s) in self.counts and simplify(expr.xreplace({s: s + p}) - expr) != 0:
                    raise Outside(f"the scalar {expr} of a copy does not repeat")
        try:
            return shift_ratio(self.d, self.index, p)
        except PeriodicError as exc:
            raise Outside(str(exc)) from exc

    # the cut

    def _token(self, ref: PortRef) -> Any:
        """The part of the outside that ``ref`` belongs to: its open link end, its node, or the
        leg itself on a Z or X hub."""
        if ref in self.link:
            return self.link[ref]
        if ref.node_id in self.hubs and self._kind(ref.node_id) != "W":
            return ("leg", ref)
        return ref.node_id

    def _outer(self, ref: PortRef) -> bool:
        """Whether ``ref`` is an open link end or a leg outside the boxes with one partner."""
        if ref in self.link:
            return not self.links[self.link[ref][1]].cyclic
        return ref.node_id not in self.owner and ref not in self.hubs.get(ref.node_id, ())

    def _split(self) -> None:
        """Puts every part of the outside before or after the steps, and lists the cut."""
        parent: dict[Any, Any] = {}

        def find(x: Any) -> Any:
            while parent.setdefault(x, x) != x:
                x = parent[x]
            return x

        for nid in self.d.nodes:
            if nid not in self.owner and (nid not in self.hubs or self._kind(nid) == "W"):
                find(nid)
        for ref in self.link:
            if self._outer(ref):
                find(self.link[ref])
        for ref in (*self.d.boundary_outputs, *self.d.boundary_inputs):
            if self._outer(ref):
                find(self._token(ref))
        for wire in self.d.wires:
            if self._outer(wire.a) and self._outer(wire.b):
                parent[find(self._token(wire.a))] = find(self._token(wire.b))
        groups: dict[Any, list[Any]] = {}
        for x in list(parent):
            groups.setdefault(find(x), []).append(x)
        for members in groups.values():
            tails = [m for m in members if isinstance(m, tuple) and m[0] == "p"]
            heads = [m for m in members if isinstance(m, tuple) and m[0] == "q"]
            fans = any(not isinstance(m, tuple) and m in self.hubs for m in members)
            if not heads and not fans:
                continue
            if tails:
                before = math.prod(self._link_dim(t) for _k, t in tails)
                after = math.prod(self._link_dim(t) for _k, t in heads)
                if not fans and after < before:
                    self.held += heads
                    continue
                self.held += tails
            self.early |= set(members)
        for t, link in enumerate(self.links):
            self.state.append((("c", t), self._link_dim(t)))
            if link.cyclic:
                self.state.append((("first", t), self._link_dim(t)))
        for nid in sorted(self.hubs):
            self.state.append((("h", nid), self._dim(self.hubs[nid][0])))
        for kind, t in self.held:
            self.state.append((("k", kind, t), self._link_dim(t)))

    def _link_dim(self, t: int) -> int:
        return self._dim(self.links[t].p)

    def early_slots(self) -> set[int]:
        """The fixed slots read before the steps."""
        return {
            i
            for (ref, copy), i in self.fixed_at.items()
            if (self._token(ref) in self.early if copy is None else self.first)
        }

    def carry(self, early: set[int]) -> None:
        """Adds the slots of ``early`` that this side reads after the steps to the cut."""
        dims = self.fixed
        self.moved = sorted(early - self.early_slots())
        for i in self.moved:
            self.state.append((("v", i), dims[i]))

    # networks

    def _copies(
        self,
        net: Net,
        copies: Mapping[BangBoxId, Sequence[tuple[int, int]]],
        cur: dict[Label, Label],
        n: int,
        slot: Callable[[PortRef, int], Label],
    ) -> None:
        """The copies ``(number, slot key)`` of each box; ``cur`` moves past them."""
        for turn in range(max((len(c) for c in copies.values()), default=0)):
            live = {bid: c[turn] for bid, c in copies.items() if turn < len(c)}
            label: dict[PortRef, Label] = {}
            for t, link in enumerate(self.links):
                if link.box in live:
                    label[link.q] = cur["c", t]
                    cur["c", t] = label[link.p] = net.label()
            for bid, (_number, key) in live.items():
                for nid in sorted(self.boxes[bid].box.node_scope):
                    outs, ins = self._legs(nid)
                    for ref in (*outs, *ins):
                        if ref in label:
                            continue
                        other = self.partner.get(ref)
                        if other is None:
                            label[ref] = slot(ref, key)
                            continue
                        label[ref] = net.label()
                        if other.node_id in self.owner:
                            label[other] = label[ref]
                        else:
                            self._fan(net, other, label[ref], cur)
                for ref in sorted(self.boxes[bid].box.port_scope, key=lambda r: r.sort_key()):
                    self._fan(net, ref, slot(ref, key), cur)
            for bid, (number, _key) in live.items():
                box = self.boxes[bid].box
                values = {self.index: n}
                if box.index is not None:
                    values[box.index] = number
                for nid in sorted(box.node_scope):
                    outs, ins = self._legs(nid)
                    _add_node(
                        net,
                        self.d.nodes[nid],
                        [label[r] for r in outs],
                        [label[r] for r in ins],
                        values,
                    )
                if box.copy_scalar is not None:
                    net.terms.append(_scalar(box.copy_scalar, values))

    def _fan(self, net: Net, ref: PortRef, leg: Label, cur: dict[Label, Label]) -> None:
        """One copy's leg ``leg`` of the hub leg ``ref``; ``cur`` moves past it."""
        nid, d = ref.node_id, self._dim(ref)
        kind = self._kind(nid)
        if kind == "Z":
            net.same(d, leg, cur["h", nid])
        elif kind == "X":
            net.fourier(d, leg, cur["h", nid], ref.direction is Direction.OUTPUT)
        else:
            rest = net.label()
            net.w_node(d, (leg, rest), cur["h", nid])
            cur["h", nid] = rest

    def _outside(self, net: Net, early: bool, cur: dict[Label, Label], n: int) -> None:
        """The outside parts before or after the steps."""

        def here(ref: PortRef) -> bool:
            return self._outer(ref) and (self._token(ref) in self.early) == early

        def end(ref: PortRef) -> Label:
            """The cut label at an open link end."""
            kind, t = self.link[ref]
            return cur["c", t] if (kind == "q") == early else cur["k", kind, t]

        label: dict[PortRef, Label] = {}
        for (ref, copy), i in self.fixed_at.items():
            if copy is None and here(ref):
                name = self._slot(i, early, cur)
                if ref in self.link:
                    net.same(self._dim(ref), name, end(ref))
                else:
                    label[ref] = name
        for wire in self.d.wires:
            if not (self._outer(wire.a) and self._outer(wire.b) and here(wire.a)):
                continue
            linked = [r for r in (wire.a, wire.b) if r in self.link]
            if len(linked) == 2:
                net.same(self._dim(wire.a), end(wire.a), end(wire.b))
                continue
            name = end(linked[0]) if linked else net.label()
            for ref in (wire.a, wire.b):
                if ref not in self.link:
                    label[ref] = name
        for nid, node in sorted(self.d.nodes.items()):
            if nid in self.owner:
                continue
            outs, ins = self._legs(nid)
            fans = self.hubs.get(nid)
            if fans is None:
                if (nid in self.early) == early:
                    values = {self.index: n}
                    _add_node(net, node, [label[r] for r in outs], [label[r] for r in ins], values)
                continue
            d = self._dim(fans[0])
            if self._kind(nid) == "W":
                if early:
                    kept = [label[r] for r in outs if r not in fans]
                    net.w_node(d, (*kept, cur["h", nid]), label[ins[0]])
                else:
                    net.w_node(d, (), cur["h", nid])
                continue
            for ref in (*outs, *ins):
                if ref in label:
                    if self._kind(nid) == "Z":
                        net.same(d, label[ref], cur["h", nid])
                    else:
                        out = ref.direction is Direction.OUTPUT
                        net.fourier(d, label[ref], cur["h", nid], out)
            if not early:
                net.spider(d, _coefficients(node, {self.index: n}, d), (cur["h", nid],))

    def _slot(self, i: int, early: bool, cur: Mapping[Label, Label]) -> Label:
        """The label of the fixed slot ``i``."""
        return cur["v", i] if not early and i in self.moved else ("x", i)

    def _extra(self, n: int) -> dict[BangBoxId, list[tuple[int, int]]]:
        """The copies outside the steps."""
        return {
            bid: [(c if self.first else item.a * n + c, c) for c in range(item.b)]
            for bid, item in self.boxes.items()
        }

    def _cut(self) -> dict[Label, Label]:
        return {x: ("s", *x) for x, _d in self.state}

    def start(self, n: int) -> tuple[Net, list[Label]]:
        """The network before the steps and its cut labels."""
        net, cur = Net(), self._cut()
        for t, link in enumerate(self.links):
            if link.cyclic:
                cur["c", t] = cur["first", t]
        for kind, t in self.held:
            if kind == "q":
                net.same(self._link_dim(t), cur["k", kind, t], cur["c", t])
        for i in self.moved:
            net.same(self.fixed[i], ("x", i), cur["v", i])
        self._outside(net, True, cur, n)
        if self.first:
            self._copies(
                net, self._extra(n), cur, n, lambda r, c: self._slot(self.fixed_at[r, c], True, cur)
            )
        return net, [cur[x] for x, _d in self.state]

    def step(self, i: int, n: int) -> tuple[Net, list[Label], list[Label]]:
        """The network of step ``i`` and its cut labels before and after."""
        net, cur = Net(), self._cut()
        before = [cur[x] for x, _d in self.state]
        copies = {
            bid: [((item.b if self.first else 0) + item.a * i + c, c) for c in range(item.a)]
            for bid, item in self.boxes.items()
        }
        self._copies(net, copies, cur, n, lambda r, c: ("w", *self.block_at[r, c]))
        return net, before, [cur[x] for x, _d in self.state]

    def end(self, n: int) -> tuple[Net, list[Label]]:
        """The network after the steps, with the scalar, and its cut labels."""
        net, cur = Net(), self._cut()
        before = [cur[x] for x, _d in self.state]
        if not self.first:
            self._copies(
                net,
                self._extra(n),
                cur,
                n,
                lambda r, c: self._slot(self.fixed_at[r, c], False, cur),
            )
        for t, link in enumerate(self.links):
            if link.cyclic:
                net.same(self._link_dim(t), cur["c", t], cur["first", t])
        for kind, t in self.held:
            if kind == "p":
                net.same(self._link_dim(t), cur["k", kind, t], cur["c", t])
        self._outside(net, False, cur, n)
        net.terms.append(_scalar(self.d.scalar, {self.index: n}))
        return net, before


def _scalar(scalar: Scalar, values: Mapping[str, int]) -> Terms:
    """``scalar`` with its counts set to ``values``."""
    expr = scalar.to_sympy()
    at = {s: sp.Integer(values[str(s)]) for s in expr.free_symbols if str(s) in values}
    return scalar_terms(expr.xreplace(at) if at else expr)


# -- the pair -------------------------------------------------------------------------------


@dataclass(frozen=True)
class Family:
    """A pair of bounded width over the count ``index``: both sides, the period ``p``, the
    scalars' ratios over ``p`` counts, the fixed slots read before the steps, the least count the
    steps hold from and whether a copy reads the count itself."""

    index: str
    left: Side
    right: Side
    p: int
    ratios: tuple[Terms, Terms]
    early: tuple[int, ...]
    least: int
    reads: bool

    @property
    def sides(self) -> tuple[Side, Side]:
        """Left and right."""
        return self.left, self.right

    @property
    def width(self) -> int:
        """``D``, the dimension of both cuts together."""
        return self.left.width + self.right.width

    @property
    def bound(self) -> int:
        """The largest count that has to be looked at."""
        return self.p * self.width - 1 + self.least

    @property
    def letters(self) -> int:
        """The number of values of one step's open legs."""
        return math.prod(d for dims in self.left.blocks for d in dims)

    def over(self) -> str | None:
        """The limit that this pair is above, in words."""
        fixed = self.left.fixed
        ends = [math.prod(fixed[i] for i in self.early)]
        ends.append(math.prod(fixed) // ends[0])
        runs = self.p if self.reads else 1
        work = runs * self.p * self.width**2 * (self.width + self.letters)
        for name, value, limit in (
            ("the period of the copies", self.p, MAX_PERIOD),
            ("the joint width D", self.width, MAX_WIDTH),
            ("the number of values of one step's open legs", self.letters, MAX_LETTERS),
            ("the number of values of the fixed legs", max(ends), MAX_LETTERS),
            (f"the work p D^2 (D + letters) at p = {self.p}, D = {self.width}", work, MAX_WORK),
        ):
            if value > limit:
                return f"{name} is {value} (limit {limit})"
        return None


def family(left: Diagram, right: Diagram) -> Family | Outside:
    """The pair read as a :class:`Family`, or the part of it that is outside; GeneralBoxError for
    a general box on either side."""
    if left.family is not None or right.family is not None:
        raise GeneralBoxError("not supported for general boxes: families of bounded width")
    try:
        return _family(left, right)
    except Outside as exc:
        return exc
    except LaurentError as exc:
        return Outside(str(exc))


def _family(left: Diagram, right: Diagram) -> Family:
    names = free_mult_symbols(left) | free_mult_symbols(right)
    if len(names) != 1:
        found = ", ".join(sorted(names)) or "none"
        raise Outside(f"the pair needs exactly one free count (found {found})")
    (index,) = names
    left, right = expand_concrete_boxes(left), expand_concrete_boxes(right)
    options = []
    for d in (left, right):
        sides = [Side(d, index)]
        if any(item.b for item in sides[0].boxes.values()):
            sides.append(Side(d, index, first=True))
        options.append(sides)
    for one, two in itertools.product(*options):
        if one.items == two.items and one.outputs == two.outputs:
            break
    else:
        raise Outside("the open legs of the two sides are not laid out alike copy by copy")
    early = one.early_slots() | two.early_slots()
    one.carry(early)
    two.carry(early)
    base = math.lcm(one.period(), two.period())
    failed: Outside | None = None
    for factor in (1, 2, 3, 4, 6, 8):
        try:
            ratios = [scalar_terms(side.ratio(base * factor)) for side in (one, two)]
        except (Outside, LaurentError) as exc:
            failed = failed or Outside(str(exc))
            continue
        return Family(
            index,
            one,
            two,
            base * factor,
            (ratios[0], ratios[1]),
            tuple(sorted(early)),
            max(one.least, two.least),
            one.reads_count() or two.reads_count(),
        )
    assert failed is not None
    raise failed


def _relative(one: Mapping[int, int], two: Mapping[int, int]) -> tuple[Fraction, int]:
    """``(q, r)``, ``r`` squarefree, with ``q sqrt(r)`` the product of the ``d^(-e / 2)`` of
    ``one`` over that of ``two``."""
    square = Fraction(1)
    for roots, sign in ((one, -1), (two, 1)):
        for d, e in roots.items():
            square *= Fraction(d) ** (sign * e)
    whole = square.numerator * square.denominator
    q, r = 1, 1
    p = 2
    while whole > 1:
        e = 0
        while whole % p == 0:
            whole //= p
            e += 1
        q *= p ** (e // 2)
        r *= p ** (e % 2)
        p += 1
    return Fraction(q, square.denominator), r


@dataclass
class Tables:
    """A family over its ring, per residue ``run`` of the count (one when no copy reads it):
    ``start[run][x]`` the joint state at the early slots ``x``, ``step[run][i]`` per state its
    ``(letters, next state, entry)``, ``end[r]`` per state its ``(late slots, entry)``, the
    right side's end negated."""

    ring: LaurentRing
    start: list[dict[Key, Vector]]
    step: list[list[dict[State, list[tuple[Key, State, Laurent]]]]]
    end: list[dict[State, list[tuple[Key, Laurent]]]]


def tables(fam: Family) -> Tables:
    """The exact tensors of ``fam``; the common factor of both sides' steps and that of both
    ends divided out."""
    p = fam.p
    runs = range(p) if fam.reads else range(1)
    starts = [[side.start(r) for r in runs] for side in fam.sides]
    steps = [[[side.step(i, r) for i in range(p)] for r in runs] for side in fam.sides]
    ends = [[side.end(r) for r in range(p)] for side in fam.sides]
    per_step = _relative(steps[0][0][0][0].roots, steps[1][0][0][0].roots)
    outer = [dict(starts[s][0][0].roots) for s in (0, 1)]
    for s in (0, 1):
        for d, e in ends[s][0][0].roots.items():
            outer[s][d] = outer[s].get(d, 0) + e
    per_end = _relative(outer[0], outer[1])
    nets = [n for s in starts for n, _c in s] + [n for s in ends for n, _c in s]
    nets += [t[0] for s in steps for run in s for t in run]
    terms = [t for net in nets for group in net.numbers() for t in group]
    terms += [t for ratio in fam.ratios for t in ratio]
    splits: list[Split] = [(Fraction(0), parts) for _c, parts in terms]
    order = math.lcm(1, *(d for net in nets for d in net.roots))
    factors = [root_of(r).scale(q) for q, r in (per_step, per_end)]
    ring = common_ring([*(c for c, _parts in terms), *factors], splits, order)
    step_factor, end_factor = (ring.cyclo(f) for f in factors)
    fixed = fam.left.fixed
    late = [i for i in range(len(fixed)) if i not in fam.early]
    early_labels = [(("x", i), fixed[i]) for i in fam.early]
    late_labels = [(("x", i), fixed[i]) for i in late]
    letters = [
        (("w", g, s), d) for g, dims in enumerate(fam.left.blocks) for s, d in enumerate(dims)
    ]
    out = Tables(
        ring,
        [{} for _ in runs],
        [[{} for _ in range(p)] for _ in runs],
        [{} for _ in range(p)],
    )
    for s, side in enumerate(fam.sides):
        dims = [d for _x, d in side.state]

        def cut(labels: list[Label]) -> list[tuple[Label, int]]:
            return list(zip(labels, dims, strict=True))  # noqa: B023

        for r in runs:
            net, after = starts[s][r]
            found = net.over([*early_labels, *cut(after)], ring)
            for key, value in found.items():
                x, state = key[: len(early_labels)], key[len(early_labels) :]
                out.start[r].setdefault(x, {})[s, state] = value
            ratio = element(ring, fam.ratios[s])
            for i in range(p):
                net, before, after = steps[s][r][i]
                scale = step_factor if s == 0 else ring.one
                if i == p - 1:
                    scale = scale * ratio
                found = net.over([*cut(before), *letters, *cut(after)], ring)
                m = len(dims)
                for key, value in found.items():
                    row = out.step[r][i].setdefault((s, key[:m]), [])
                    row.append((key[m:-m] if m else key, (s, key[len(key) - m :]), value * scale))
        for r in range(p):
            net, before = ends[s][r]
            found = net.over([*cut(before), *late_labels], ring)
            for key, value in found.items():
                m = len(dims)
                scaled = value * end_factor if s == 0 else -value
                out.end[r].setdefault((s, key[:m]), []).append((key[m:], scaled))
    return out


# -- the span -------------------------------------------------------------------------------


class Span:
    """The span of vectors over the ring's fraction field, in echelon form."""

    def __init__(self, ring: LaurentRing) -> None:
        self.ring = ring
        self.rows: list[tuple[State, Vector]] = []

    def reduce(self, vector: Vector) -> Vector:
        """A nonzero multiple of ``vector`` less a member of the span; empty exactly for a
        member."""
        for pivot, row in self.rows:
            c = vector.get(pivot)
            if c is None:
                continue
            lead = row[pivot]
            if lead is not self.ring.one:
                vector = {k: v * lead for k, v in vector.items()}
            vector = _minus(vector, c, row)
        return vector

    def add(self, vector: Vector) -> Vector:
        """Adds a reduced nonzero vector, divided by its pivot where that is a unit, and gives
        the row."""
        units = [k for k, v in vector.items() if v.is_unit]
        pivot = min(units or vector)
        if units:
            inverse = vector[pivot].inverse()
            vector = {k: v * inverse for k, v in vector.items()}
            vector[pivot] = self.ring.one
        else:
            vector = _primitive(vector)
        self.rows.append((pivot, vector))
        return vector


def _primitive(vector: Vector) -> Vector:
    """``vector`` divided by the rational content of its coefficients."""
    den = math.lcm(*(v.den for v in vector.values()))
    parts = (x * (den // v.den) for v in vector.values() for w in v.terms.values() for x in w)
    factor = Fraction(den, math.gcd(*parts))
    if factor == 1:
        return vector
    unit = next(iter(vector.values())).ring.number(factor)
    return {k: v * unit for k, v in vector.items()}


def _minus(vector: Vector, c: Laurent, row: Vector) -> Vector:
    """``vector - c row``."""
    out = dict(vector)
    for k, v in row.items():
        old = out.get(k)
        new = -(c * v) if old is None else old - c * v
        if new:
            out[k] = new
        else:
            out.pop(k, None)
    return out


def images(
    vector: Vector, step: Mapping[State, list[tuple[Key, State, Laurent]]]
) -> dict[Key, Vector]:
    """``vector`` times the step, per value of its open legs."""
    out: dict[Key, Vector] = {}
    for state, value in vector.items():
        for letter, after, entry in step.get(state, ()):
            into = out.setdefault(letter, {})
            old = into.get(after)
            into[after] = value * entry if old is None else old + value * entry
    return {w: {k: v for k, v in image.items() if v} for w, image in out.items()}


def readings(
    vector: Vector, end: Mapping[State, list[tuple[Key, Laurent]]], ring: LaurentRing
) -> dict[Key, Laurent]:
    """The nonzero values of the end functional on ``vector``, per value of the late slots."""
    out: dict[Key, Laurent] = {}
    for state, value in vector.items():
        for y, entry in end.get(state, ()):
            out[y] = out.get(y, ring.zero) + value * entry
    return {y: v for y, v in out.items() if v}


@dataclass(frozen=True)
class Difference:
    """The least count at which the sides differ, the values of the symbolic phases (in turns)
    there and the boundary index of an entry that differs, outputs first."""

    count: int
    turns: Mapping[str, Fraction]
    index: tuple[int, ...]


@dataclass(frozen=True)
class Settled:
    """The outcome of :func:`settle`: ``difference`` None for equal at every count, then with the
    spans per run and residue."""

    fam: Family
    tables: Tables
    difference: Difference | None
    spans: tuple[tuple[Span, ...], ...]

    @property
    def dimension(self) -> int:
        """The dimensions of the spans together."""
        return sum(len(s.rows) for run in self.spans for s in run)


def settle(fam: Family) -> Settled:
    """Whether the sides of ``fam`` are equal at every count; :class:`OverLimit` above a limit."""
    over = fam.over()
    if over is not None:
        raise OverLimit(over)
    if fam.least:
        apart = _empty(fam)
        if apart is not None:
            return Settled(fam, tables(fam), apart, ())
    tabs = tables(fam)
    found: Difference | None = None
    spans = []
    for run in range(len(tabs.start)):
        run_spans, difference = _grow(fam, tabs, run)
        spans.append(tuple(run_spans))
        if difference is not None and (found is None or difference.count < found.count):
            found = difference
    return Settled(fam, tabs, found, tuple(spans))


def _grow(fam: Family, tabs: Tables, run: int) -> tuple[list[Span], Difference | None]:
    """The spans of one run, breadth first, up to the least count that differs."""
    ring, p = tabs.ring, fam.p
    spans = [Span(ring) for _ in range(p)]
    front: Front = [(v, x, ()) for x, v in sorted(tabs.start[run].items())]
    level = 0
    while level < fam.least:
        front = _advance(front, tabs.step[run][level % p])
        level += 1
    while front:
        span = spans[level % p]
        kept: Front = []
        for vector, x, word in front:
            reduced = span.reduce(vector)
            if not reduced:
                continue
            added = span.add(reduced)
            if not fam.reads or level % p == run:
                values = readings(added, tabs.end[level % p], ring)
                if values:
                    y = min(values)
                    turns = _nonzero_at(values[y])
                    index = boundary_index(fam, x, word, y)
                    return spans, Difference(level, turns, index)
            kept.append((vector, x, word))
        front = _advance(kept, tabs.step[run][level % p])
        level += 1
    return spans, None


Front = list[tuple[Vector, Key, tuple[Key, ...]]]
"""Vectors with the early slots and the open legs that they come from."""


def _advance(front: Front, step: Mapping[State, list[tuple[Key, State, Laurent]]]) -> Front:
    """Every vector of ``front`` one step on, per value of the open legs."""
    return [
        (image, x, (*word, letter))
        for vector, x, word in front
        for letter, image in sorted(images(vector, step).items())
        if image
    ]


def boundary_index(fam: Family, x: Key, word: Sequence[Key], y: Key) -> tuple[int, ...]:
    """The boundary index with early slots ``x``, one step's legs per entry of ``word`` and late
    slots ``y``."""
    early = dict(zip(fam.early, x, strict=True))
    late = iter(y)
    fixed = [early[i] if i in early else next(late) for i in range(len(fam.left.fixed))]
    out: list[int] = []
    at = seen = 0
    for kind, dims in fam.left.items:
        if kind == "fixed":
            out.append(fixed[seen])
            seen += 1
            continue
        for letter in word:
            out.extend(letter[at : at + len(dims)])
        at += len(dims)
    return tuple(out)


def _nonzero_at(value: Laurent) -> dict[str, Fraction]:
    """Turns of the ring's symbols at which the nonzero ``value`` is not zero."""
    names = value.ring.names
    for q in itertools.count(1):
        for tops in itertools.product(range(q), repeat=len(names)):
            if math.gcd(q, *tops) != 1:
                continue
            turns = {a: Fraction(t, q) for a, t in zip(names, tops, strict=True)}
            if not value.at(turns).is_zero:
                return turns
    raise AssertionError


def _empty(fam: Family) -> Difference | None:
    """The difference of the two sides at the count 0, or None."""
    nets = [plain_net(side.d, fam.index, 0) for side in fam.sides]
    ring, values = _values([net for net, _labels in nets], [labels for _net, labels in nets])
    for key in sorted({*values[0], *values[1]}):
        gap = values[0].get(key, ring.zero) - values[1].get(key, ring.zero)
        if gap:
            return Difference(0, _nonzero_at(gap), key)
    return None


def _values(
    nets: Sequence[Net], labels: Sequence[Sequence[tuple[Label, int]]]
) -> tuple[LaurentRing, list[dict[Key, Laurent]]]:
    """One ring and the entries of concrete networks over it, the square roots multiplied in."""
    terms = [t for net in nets for group in net.numbers() for t in group]
    order = math.lcm(1, *(d for net in nets for d in net.roots))
    factors = []
    for net in nets:
        q, r = _relative(net.roots, {})
        factors.append(root_of(r).scale(q))
    splits: list[Split] = [(Fraction(0), parts) for _c, parts in terms]
    ring = common_ring([*(c for c, _parts in terms), *factors], splits, order)
    out = []
    for net, keep, factor in zip(nets, labels, factors, strict=True):
        by = ring.cyclo(factor)
        out.append({k: v * by for k, v in net.over(keep, ring).items()})
    return ring, out


def plain_net(diagram: Diagram, index: str, count: int) -> tuple[Net, list[tuple[Label, int]]]:
    """``diagram`` at ``index = count`` as one network with its boundary labels, outputs first."""
    from archytaszx.semantics.decide import _instantiate_index

    d = expand_concrete_boxes(_instantiate_index(diagram, index, count))
    net = Net()
    label: dict[PortRef, Label] = {}
    slots = []
    for i, ref in enumerate((*d.boundary_outputs, *d.boundary_inputs)):
        label[ref] = ("x", i)
        size = int(d.nodes[ref.node_id].legs(ref.direction)[ref.index].dim.to_int())
        slots.append((label[ref], size))
    for wire in d.wires:
        label[wire.a] = label[wire.b] = net.label()
    for nid, node in sorted(d.nodes.items()):
        outs = [label[PortRef(nid, Direction.OUTPUT, i)] for i in range(len(node.outputs))]
        ins = [label[PortRef(nid, Direction.INPUT, i)] for i in range(len(node.inputs))]
        _add_node(net, node, outs, ins, {})
    net.terms.append(scalar_terms(d.scalar.to_sympy()))
    return net, slots


def entries_at(
    left: Diagram, right: Diagram, index: str, found: Difference
) -> tuple[Cyclo, Cyclo] | None:
    """The entries of the two sides, instantiated at the count of ``found``, at its boundary
    index and turns; None when a side has another number of legs."""
    nets = []
    for d in (left, right):
        net, slots = plain_net(d, index, found.count)
        if len(slots) != len(found.index):
            return None
        for (label, size), v in zip(slots, found.index, strict=True):
            net.table((size,), {(v,): ONE}, (label,))
        nets.append(net)
    ring, (one, two) = _values(nets, [[], []])
    turns = {a: found.turns.get(a, Fraction(0)) for a in ring.names}
    return one.get((), ring.zero).at(turns), two.get((), ring.zero).at(turns)


def differ_at(left: Diagram, right: Diagram, index: str, found: Difference) -> bool:
    """Whether the entries of :func:`entries_at` differ."""
    entries = entries_at(left, right, index, found)
    return entries is not None and entries[0] != entries[1]


def holds(fam: Family, proof: Sequence[Sequence[Span]]) -> bool:
    """Whether the spans ``proof``, per run and residue, show the sides of ``fam`` equal at every
    count: they hold the start, are mapped into each other by every step and are killed by the
    end, all read again from the two diagrams."""
    if fam.least and _empty(fam) is not None:
        return False
    tabs = tables(fam)
    p = fam.p
    if len(proof) != len(tabs.start) or any(len(spans) != p for spans in proof):
        return False
    for run, spans in enumerate(proof):
        if any(s.ring.key != tabs.ring.key for s in spans):
            return False
        front: Front = [(v, x, ()) for x, v in tabs.start[run].items()]
        for level in range(fam.least):
            front = _advance(front, tabs.step[run][level % p])
        if any(spans[fam.least % p].reduce(v) for v, _x, _w in front):
            return False
        for j, span in enumerate(spans):
            for _pivot, row in span.rows:
                if any(
                    spans[(j + 1) % p].reduce(image)
                    for image in images(row, tabs.step[run][j]).values()
                ):
                    return False
                if (not fam.reads or j == run) and readings(row, tabs.end[j], tabs.ring):
                    return False
    return True


__all__ = [
    "Difference",
    "Family",
    "Outside",
    "OverLimit",
    "Settled",
    "Side",
    "differ_at",
    "entries_at",
    "family",
    "holds",
    "settle",
]
