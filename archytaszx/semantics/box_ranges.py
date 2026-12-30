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

"""Bang boxes read as index ranges.

:func:`as_ranges`: a box of ``N`` copies is the range ``0 <= j < N``, a pair box the range
``0 <= j < k < N`` over its box, a repeated port a range of legs; scalars are kept
apart. :func:`export_ranges` is the Lean proof of two such diagrams.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Iterator, Mapping
from dataclasses import replace
from typing import Literal

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, Mult, free_mult_symbols
from archytaszx.diagram.family_moves import MoveError, aligned
from archytaszx.diagram.general import Box, Family, GeneralDiagram, general_issues, port_text
from archytaszx.diagram.graph import BangBoxId, Diagram, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.ranges import (
    Cond,
    Lin,
    at_most,
    below,
    both,
    equal,
    names_of,
    negated,
    num,
    satisfiable,
    show,
    subst,
    subst_cond,
    subst_term,
    var,
)


def _linear(mult: Mult) -> Lin:
    """A multiplicity as a sum of counts."""
    out = num(0)
    for term in sp.Add.make_args(sp.expand(mult.to_sympy())):
        c, x = term.as_coeff_Mul()
        if x.is_Symbol:
            out = out + var(str(x)) * int(c)
        elif x == 1:
            out = out + num(int(c))
        else:
            raise PathSumUnsupported("a multiplicity is no sum of counts")
    return out


def _dims(node: Node) -> set[str]:
    """The dimension symbols of a node's legs."""
    return {x for p in (*node.inputs, *node.outputs) for x in p.dim.free_symbols}


def _within(name: str, low: Lin, high: Lin) -> Cond:
    """``low <= name < high``."""
    return both(at_most(low, var(name)), below(var(name), high))


class _Reader:
    """The boxes of one diagram as ranges."""

    def __init__(self, d: Diagram) -> None:
        self.d = d
        self.ids = {n: NodeId(i) for i, n in enumerate(sorted(d.nodes))}
        used = {str(b.index) for b in d.bang_boxes.values()} | free_mult_symbols(d)
        used |= {str(b.pair_index) for b in d.bang_boxes.values()}
        for node in d.nodes.values():
            used |= {x for p in (*node.inputs, *node.outputs) for x in p.dim.free_symbols}
            used |= set() if node.phase is None else node.phase.free_symbols
        self.fresh = (n for i in itertools.count() if (n := f"i{i}") not in used)
        self.boxes: list[Box] = []
        self.of: dict[BangBoxId, int] = {}
        self.homes: dict[NodeId, int] = {}
        self.legs: dict[PortRef, int] = {}
        self.pairs: set[int] = set()
        self.right: dict[PortRef, int] = {}
        self.later: dict[int, int] = {}
        self.wires: list[Wires[PortRef]] = []
        self.path: dict[int, tuple[tuple[str, BangBoxId], ...]] = {}
        self.first: dict[PortRef, BangBoxId] = {}
        self.last: dict[PortRef, BangBoxId] = {}
        self.sizes: list[tuple[Lin, ...]] = []
        for bid, box in sorted(
            d.bang_boxes.items(), key=lambda x: (x[1].pair_of is not None, self.depth(x[1]))
        ):
            self.add(bid, box)
        self.names: dict[NodeId, str] = {}
        for i in self.ids:
            stem = f"{d.nodes[i].generator_type.name.lower()}{self.homes.get(i, '')}"
            taken = sum(x.split("_")[0] == stem for x in self.names.values())
            self.names[i] = f"{stem}_{taken}"

    def ref(self, p: PortRef) -> PortRef:
        """The port in the range form."""
        return PortRef(self.ids[p.node_id], p.direction, p.index)

    def ports_of(self, p: PortRef) -> Range:
        """The range of a port."""
        at = self.legs.get(p, self.homes.get(p.node_id))
        return Range() if at is None else self.boxes[at].range

    def box_of(self, p: PortRef) -> int | None:
        """The box of the copies of a port; a leg for the later partners is of the pair box."""
        at = self.legs.get(p, self.homes.get(p.node_id))
        return at if at is None else self.later.get(at, at)

    def put(self, rng: Range, parent: int | None = None) -> int:
        """A new range and its place."""
        self.boxes.append(Box(f"R{len(self.boxes)}", rng, parent))
        return len(self.boxes) - 1

    def depth(self, box: BangBox) -> int:
        """How many boxes are around ``box``."""
        return 0 if box.parent is None else 1 + self.depth(self.d.bang_boxes[box.parent])

    def add(self, bid: BangBoxId, box: BangBox) -> None:
        """The range of one box and of the legs it repeats."""
        if box.cyclic or box.sheets or box.tree:
            raise PathSumUnsupported("a cyclic, doubled or tree box is not read as a range")
        if box.align is not None or box.feed is not None or box.level or box.position:
            raise PathSumUnsupported("an aligned or fed box is not read as a range")
        up = None if box.parent is None else self.of[box.parent]
        if any(self.homes.get(n) != up for n in box.node_scope):
            raise PathSumUnsupported("a node lies in two boxes")
        counts = {x for b in self.d.bang_boxes.values() for x in b.multiplicity.free_symbols}
        if {str(box.index), str(box.pair_index)} & counts:
            raise PathSumUnsupported("a box index has the name of a count")
        if box.pair_of is not None:
            self.pair(bid, box, box.pair_of)
            return
        j, count = box.index or next(self.fresh), _linear(box.multiplicity)
        around, above = (Range(), ()) if up is None else (self.boxes[up].range, self.path[up])
        if names_of(count) & {j, *around.names}:
            raise PathSumUnsupported("a multiplicity reads an index")
        rng = Range((*around.vars, var(j)), both(around.guard, _within(j, num(0), count)))
        self.of[bid] = self.put(rng, up)
        self.path[self.of[bid]] = (*above, (j, bid))
        for p, q in box.links:
            if p in self.last or q in self.first:
                raise PathSumUnsupported("a port is linked twice")
            self.last[p], self.first[q] = bid, bid
        self.homes |= dict.fromkeys(box.node_scope, self.of[bid])
        for p in box.port_scope:
            self.grow(p, self.of[bid])

    def grow(self, p: PortRef, at: int) -> None:
        """One leg at ``p`` per copy of the range ``at``."""
        if p in self.legs or p.node_id in self.homes:
            raise PathSumUnsupported("a leg is repeated by two boxes")
        self.legs[p] = at

    def pair(self, bid: BangBoxId, box: BangBox, of: BangBoxId) -> None:
        """A pair box: its range, and a leg per partner at the ports it joins."""
        base = self.d.bang_boxes[of]
        if of not in self.of or box.port_scope or not box.pair_index:
            raise PathSumUnsupported("a pair box over no plain box is not read as a range")
        names, count = self.boxes[self.of[of]].range.names, _linear(base.multiplicity)
        if len(names) != 1:
            raise PathSumUnsupported("a pair box over a range with several indices")
        j = names[0]
        k, i = box.pair_index, next(self.fresh)
        first, upper = _within(j, num(0), count), _within(k, var(j) + 1, count)
        self.of[bid] = self.put(Range((var(j), var(k)), both(at_most(num(0), var(j)), upper)))
        self.pairs.add(self.of[bid])
        self.right |= dict.fromkeys(box.right_ports, self.of[bid])
        self.homes |= dict.fromkeys(box.node_scope, self.of[bid])
        for refs, name, cond in (
            (box.left_ports, k, upper),
            (box.right_ports, i, _within(i, num(0), var(j))),
        ):
            legs = Range((var(j), var(name)), both(first, cond))
            for p in sorted(refs, key=PortRef.sort_key):
                if p in self.legs or self.homes.get(p.node_id) != self.of[of]:
                    raise PathSumUnsupported("a port of a pair box lies outside its box")
                self.legs[p] = self.put(legs, self.of[of])
                if name == k:
                    self.later[self.legs[p]] = self.of[bid]

    def end(self, p: PortRef) -> tuple[dict[str, Lin], list[tuple[str, Lin]], list[Lin]]:
        """The index of each box around a port on an outside wire: the first or last copy where
        the box links the port, else free; the free ones with their counts; the counts of the
        boxes that fix one."""
        at, free, fixed = dict[str, Lin](), list[tuple[str, Lin]](), list[Lin]()
        if p in self.legs:
            raise PathSumUnsupported("a wire joins two boxes")
        for name, bid in self.path.get(self.homes.get(p.node_id, -1), ()):
            count = _linear(self.d.bang_boxes[bid].multiplicity)
            if self.first.get(p) == bid or self.last.get(p) == bid:
                at[name] = num(0) if self.first.get(p) == bid else count - 1
                fixed.append(count)
            else:
                at[name] = var(name)
                free.append((name, count))
        return at, free, fixed

    def beside(self, a: PortRef, b: PortRef) -> bool:
        """The free copies at both ends go together: they are of the same boxes, or the last ones
        are of a box in the one that links the port and of a box beside that."""
        found = []
        for p in (a, b):
            path = [bid for _, bid in self.path.get(self.homes.get(p.node_id, -1), ())]
            tied = [bid in (self.first.get(p), self.last.get(p)) for bid in path]
            ids = [bid for bid, t in zip(path, tied, strict=True) if not t]
            found.append((ids, tied[-2:] == [True, False], any(tied)))
        (x, deep, tied_a), (y, below_, tied_b) = found
        inner = (deep and not tied_b) or (below_ and not tied_a)
        return x == y or (inner and x[:-1] == y[:-1])

    def joined(
        self, a: PortRef, b: PortRef
    ) -> tuple[Range, list[Lin], tuple[Lin, ...], tuple[Lin, ...]]:
        """An outside wire between ports of boxes with links or in boxes: the free indices at
        ``a``, those at ``b`` in their order, the counts of the boxes that fix one, and the
        terms at both ends."""
        x, free, fixed = self.end(a)
        y, other, more = self.end(b)
        if [c for _, c in free] != [c for _, c in other]:
            raise PathSumUnsupported("a wire joins boxes of different counts")
        if not self.beside(a, b):
            raise PathSumUnsupported("a wire joins two boxes")
        same = {m: var(n) for (n, _), (m, _) in zip(free, other, strict=True)}
        if any(m in x and n != m for (n, _), (m, _) in zip(free, other, strict=True)):
            raise PathSumUnsupported("a wire joins two copies of one box")
        guard = both(*(_within(n, num(0), c) for n, c in free))
        ends = tuple(x.values()), tuple(subst(t, same) for t in y.values())
        return Range(tuple(var(n) for n, _ in free), guard), [*fixed, *more], *ends

    def chained(self, box: BangBox, p: PortRef, q: PortRef) -> Iterator[Wires[PortRef]]:
        """The links of a box from each copy to the next, and the wire past it when it has no
        copy."""
        bid = self.last[p]
        path = self.path[self.homes[p.node_id]]
        if path != self.path[self.homes[q.node_id]] or p in self.legs or q in self.legs:
            raise PathSumUnsupported("a link joins ports of different boxes")
        rng = self.boxes[self.homes[p.node_id]].range
        name, count = next(n for n, b in path if b == bid), _linear(box.multiplicity)
        after = tuple(subst(var(n), {name: var(name) + 1}) for n, _ in path)
        text = f"link {self.shown(p)} -> {self.shown(q)}"
        guard = both(rng.guard, below(var(name) + 1, count))
        yield Wires(
            "link", Range(rng.vars, guard), ((self.ref(p), rng.vars), (self.ref(q), after)), text
        )
        if not satisfiable(self.assumed, equal(count, num(0))):
            return
        far = [
            next((w.b if w.a == x else w.a for w in self.d.wires if x in (w.a, w.b)), None)
            for x in (p, q)
        ]
        if far[0] is None or far[1] is None:
            raise PathSumUnsupported("a linked port on the boundary")
        if any(x in self.first or x in self.last or x.node_id in box.node_scope for x in far if x):
            raise PathSumUnsupported("a link leads to another link")
        (one, fixed, _, s), (two, more, _, t) = self.joined(p, far[0]), self.joined(q, far[1])
        if fixed != [count] or more != [count] or one != two:
            raise PathSumUnsupported("the ways past an empty box differ")
        guard = both(one.guard, equal(count, num(0)))
        yield Wires(
            "link", Range(one.vars, guard), ((self.ref(far[0]), s), (self.ref(far[1]), t)), text
        )

    @property
    def assumed(self) -> Cond:
        """Counts at least 0, and :meth:`stated`."""
        return both(*(at_most(num(0), var(n)) for n in free_mult_symbols(self.d)), *self.stated())

    def stated(self) -> list[Cond]:
        """No negative multiplicity."""
        found = [_linear(b.multiplicity) for b in self.d.bang_boxes.values()]
        out = [at_most(num(0), c) for c in found if c.const < 0 or any(k < 0 for _, k in c.coeffs)]
        return list(dict.fromkeys(out))

    def wire(self, a: PortRef, b: PortRef) -> Wires[PortRef]:
        """The copies of one wire."""
        linked = any(p in self.first or p in self.last for p in (a, b))
        inner = any(len(self.path.get(self.homes.get(p.node_id, -1), ())) > 1 for p in (a, b))
        if linked or inner:
            rng, fixed, at_a, at_b = self.joined(a, b)
            guard = both(rng.guard, *(at_most(num(1), c) for c in fixed))
            text = f"link {self.shown(a)} -> {self.shown(b)}"
            return Wires(
                "link", Range(rng.vars, guard), ((self.ref(a), at_a), (self.ref(b), at_b)), text
            )
        for x, y in ((a, b), (b, a)):
            if x not in self.legs and x.node_id not in self.homes and y.node_id in self.homes:
                if y in self.legs:
                    raise PathSumUnsupported("a wire joins a repeated leg and a free one")
                self.grow(x, self.homes[y.node_id])
        own_a, own_b = self.ports_of(a), self.ports_of(b)
        text = f"link {self.shown(a)} -> {self.shown(b)}"
        if own_a.vars == own_b.vars and self.box_of(a) == self.box_of(b):
            return Wires(
                "link", own_a, ((self.ref(a), own_a.vars), (self.ref(b), own_b.vars)), text
            )
        for (p, own), (q, other) in (((a, own_a), (b, own_b)), ((b, own_b), (a, own_a))):
            place = self.homes.get(p.node_id)
            if place in self.pairs and p not in self.legs and q in self.right:
                ends = {p: own.vars, q: own.vars[::-1]}
                if self.right[q] == place and len(other.vars) == 2:
                    return Wires(
                        "link", own, ((self.ref(a), ends[a]), (self.ref(b), ends[b])), text
                    )
        raise PathSumUnsupported("a wire joins two boxes")

    def shown(self, p: PortRef) -> str:
        """The name of a port."""
        return port_text(self.names[p.node_id], self.ref(p))

    def slots(self, kind: Literal["inputs", "outputs"], refs: list[PortRef]) -> None:
        """The boundary slots of one side, in order: at most one in an outermost box and the boxes
        inside it, none in a pair box."""
        outer = [self.path.get(self.homes.get(p.node_id, -1), ())[:1] for p in refs]
        for p, top in zip(refs, outer, strict=True):
            rng = self.ports_of(p)
            home = self.homes.get(p.node_id)
            if home in self.pairs or (home is not None and p in self.legs):
                raise PathSumUnsupported("a pair box has a boundary slot")
            if top and outer.count(top) > 1:
                raise PathSumUnsupported("a box has several boundary slots")
            if home is None and p in self.legs and len(rng.vars) > 1:
                raise PathSumUnsupported("a nested box repeats a boundary slot")
            self.wires.append(
                Wires(kind, rng, ((self.ref(p), rng.vars),), f"{kind} {self.shown(p)}")
            )
            path = self.path.get(-1 if home is None or p in self.legs else home, ())
            sizes = tuple(_linear(self.d.bang_boxes[b].multiplicity) for _, b in path)
            self.sizes.append(sizes if len(sizes) == len(rng.vars) else ())

    def scalar(self) -> list[tuple[sp.Expr, tuple[Lin, bool]]]:
        """The copy scalars, each with the count of its box and whether it is one per pair."""
        out = []
        for box in self.d.bang_boxes.values():
            if box.copy_scalar is None:
                continue
            if box.parent is not None:
                raise PathSumUnsupported("a copy scalar in a nested box")
            c = box.copy_scalar.to_sympy()
            if {str(x) for x in c.free_symbols} & {str(box.index), str(box.pair_index)}:
                raise PathSumUnsupported("a copy scalar reads its index")
            of = box if box.pair_of is None else self.d.bang_boxes[box.pair_of]
            out.append((c, (_linear(of.multiplicity), box.pair_of is not None)))
        return out

    def read(self) -> GeneralDiagram:
        """The diagram in the range form."""
        d = self.d
        for w in d.wires:
            self.wires.append(self.wire(w.a, w.b))
        for box in d.bang_boxes.values():
            for p, q in box.links:
                self.wires += self.chained(box, p, q)
        self.slots("inputs", list(d.boundary_inputs))
        self.slots("outputs", list(d.boundary_outputs))
        dims = {
            x for n in d.nodes.values() for p in (*n.inputs, *n.outputs) for x in p.dim.free_symbols
        }
        family = Family(
            counts=tuple(sorted(free_mult_symbols(d))),
            dims=tuple(sorted(dims)),
            stated=tuple(self.stated()),
            nodes=tuple(
                (self.names[n], replace(d.nodes[n], id=self.ids[n])) for n in sorted(d.nodes)
            ),
            boxes=tuple(self.boxes),
            homes=tuple(self.homes.get(n) for n in sorted(d.nodes)),
            legs=tuple(
                sorted(
                    ((self.ref(p), i) for p, i in self.legs.items()), key=lambda x: x[0].sort_key()
                )
            ),
            wires=tuple(self.wires),
        )
        out = GeneralDiagram(family, Scalar.one(), {})
        if issues := general_issues(out):
            raise PathSumUnsupported(f"the boxes are not read as ranges: {issues[0]}")
        return out


def _reader(d: Diagram) -> tuple[GeneralDiagram, _Reader]:
    if d.parameters or d.divisors or d.family is not None:
        raise PathSumUnsupported("a diagram with given values or divisors is not read as ranges")
    reader = _Reader(d)
    return reader.read(), reader


def as_ranges(d: Diagram) -> GeneralDiagram:
    """``d`` without its scalars, its boxes as index ranges, its nodes named by kind and box;
    :class:`PathSumUnsupported` for a cyclic, tree, aligned or fed box, and for a copy scalar
    that reads its index."""
    return _reader(d)[0]


def _divided(
    x: Wires[PortRef], size: tuple[Lin, ...], at: Lin
) -> tuple[tuple[Wires[PortRef], tuple[Lin, ...]], tuple[Wires[PortRef], tuple[Lin, ...]]]:
    """A boundary item before the value ``at`` of its first index, and from it on."""
    (name, *_), rest = x.range.names, size[0] - at
    one = replace(x, range=Range(x.range.vars, both(x.range.guard, below(var(name), at))))
    one_only = rest == num(1)
    values = {name: at if one_only else var(name) + at}
    guard = both(subst_cond(x.range.guard, values), at_most(num(0), values[name] - at))
    ends = tuple((p, tuple(subst_term(t, values) for t in terms)) for p, terms in x.ends)
    two = replace(x, range=Range(x.range.vars[1 if one_only else 0 :], guard), ends=ends)
    return (one, (at, *size[1:])), (two, size[1:] if one_only else (rest, *size[1:]))


def ranges_of(left: Diagram, right: Diagram) -> tuple[GeneralDiagram, GeneralDiagram]:
    """Both sides by :func:`as_ranges`, under the conditions of both, a boundary item of one
    divided where the other has two."""
    (a, x), (b, y) = _reader(left), _reader(right)
    assert a.family is not None and b.family is not None
    stated = tuple(dict.fromkeys((*a.family.stated, *b.family.stated)))
    todo = []
    for d, reader in ((a, x), (b, y)):
        assert d.family is not None
        items = [w for w in d.family.wires if w.kind != "link"]
        todo.append(list(zip(items, reader.sizes, strict=True)))
    done: tuple[list[Wires[PortRef]], list[Wires[PortRef]]] = ([], [])
    while todo[0] and todo[1]:
        sizes = todo[0][0][1], todo[1][0][1]
        for k, one, two in ((0, sizes[0], sizes[1]), (1, sizes[1], sizes[0])):
            gap = one[0] - two[0] if one and len(one) == len(two) and one[1:] == two[1:] else num(0)
            if not gap.coeffs and gap.const > 0:
                todo[k][:1] = _divided(todo[k][0][0], one, two[0])
        for k in (0, 1):
            done[k].append(todo[k].pop(0)[0])
    out = []
    for d, items, rest in zip((a, b), done, todo, strict=True):
        assert d.family is not None
        links = [w for w in d.family.wires if w.kind == "link"]
        family = replace(d.family, stated=stated, wires=(*links, *items, *(w for w, _ in rest)))
        out.append(GeneralDiagram(family, Scalar.one(), {}))
        if issues := general_issues(out[-1]):
            raise PathSumUnsupported(f"the boxes are not read as ranges: {issues[0]}")
    try:
        return out[0], aligned(*out)
    except MoveError as exc:
        raise PathSumUnsupported(f"the boundaries read as ranges differ: {exc}") from exc


def _same_scalars(left: Diagram, right: Diagram) -> bool:
    """Both scalars, their copy scalars to the number of copies, are one expression."""
    sides = []
    for d in (left, right):
        out = d.scalar.to_sympy()
        for c, (count, paired) in _Reader(d).scalar():
            n = sp.Add(count.const, *(k * sp.Symbol(str(a)) for a, k in count.coeffs))
            out *= c ** (n * (n - 1) / 2 if paired else n)
        sides.append(out)
    names = sorted({str(x) for e in sides for x in e.free_symbols})
    known = {sp.Symbol(x): sp.Symbol(x, positive=True, integer=True) for x in names}
    one, two = (e.subs({x: known[sp.Symbol(str(x))] for x in e.free_symbols}) for e in sides)
    return bool(sp.simplify(sp.expand(sp.powsimp(one / two))) == 1)


def _scalar_text(d: Diagram) -> str:
    """The scalar of ``d`` and its copy scalars to the number of their copies, in Lean."""
    from archytaszx.semantics.lean_scalar import Scalars, ScalarUnsupported

    def name(x: sp.Symbol) -> str:
        return f"p_{x}"

    def other(x: sp.Symbol) -> tuple[str, str]:
        raise ScalarUnsupported(f"the scalar reads {x}")

    known = set(free_mult_symbols(d)) | {x for n in d.nodes.values() for x in _dims(n)}
    sc = Scalars(name, other, lambda _: "(by omega)", nats=known, products=True, powers=True)
    try:
        out = [
            sc.text(sc.model(d.scalar.to_sympy().replace(sp.Pow, lambda x, k: x ** sp.expand(k))))
        ]
        for c, (count, paired) in _Reader(d).scalar():
            n = "(" + show(subst(count, {n: var(f"p_{n}") for n in known})) + ")"
            power = f"({n} * ({n} - 1) / 2)" if paired else n
            out.append(f"({sc.text(sc.model(c))}) ^ {power}")
    except ScalarUnsupported as exc:
        raise PathSumUnsupported(f"a scalar has no Lean text: {exc}") from exc
    if sc.opaques:
        raise PathSumUnsupported("a scalar has no Lean text")
    return " * ".join(f"({x})" for x in out)


_NOTE = """  The boxes of the program are read as ranges of indices: `n` copies are the indices
  0 <= j < n, a link of a box joins the copies j and j + 1, the copies of a pair box are the
  indices 0 <= j < k < n. `main` has the scalar of each side times its copy scalars, each to the
  number of its copies, for the counts its hypothesis names. The step from the boxes to the
  ranges is made by the program and is not part of this proof.
"""
_STATED = re.compile(
    r"^theorem unscaled ((?:\([^\n]*\) )+)\(σ : Lab → ℕ\) :\n    (\(F\d+ [^\n]*\)\.ev σ) = "
    r"(\(F\d+ [^\n]*\)\.ev σ) :=",
    re.MULTILINE,
)


def export_ranges(
    left: Diagram, right: Diagram, name: str = "main", floors: Mapping[str, int] | None = None
) -> str:
    """Lean 4 source proving ``left = right`` over the diagrams at every count, or at those from
    ``floors`` on, their boxes read by :func:`as_ranges`; :class:`PathSumUnsupported` when no
    proof is found."""
    from archytaszx.semantics.defined import needed_conditions
    from archytaszx.semantics.family_proof import GATHER, general_proof
    from archytaszx.semantics.kernel import KernelError, lean
    from archytaszx.semantics.lean_net import NetUnsupported
    from archytaszx.semantics.lean_stated import LeanText, held, hypotheses, top_binders, typed

    a, b = ranges_of(left, right)
    assert a.family is not None
    least = [at_most(num(k), var(n)) for n, k in (floors or {}).items()]
    least += [at_most(num(0), var(n)) for n in a.family.counts]
    if satisfiable(*least, negated(both(*a.family.stated))):
        raise PathSumUnsupported("a multiplicity is negative at a count of the claim")
    scalars = _scalar_text(left), _scalar_text(right)
    if not _same_scalars(left, right):
        raise PathSumUnsupported("the scalars of the two sides are not proved equal")
    found = general_proof(a, b, GATHER)
    boxes = [*left.bang_boxes.values(), *right.bang_boxes.values()]
    if found is None and not any(x.links or x.parent is not None for x in boxes):
        found = general_proof(a, b)
    if found is None:
        raise PathSumUnsupported("no proof over the ranges of the boxes")
    try:
        source = lean(found, "unscaled")
    except (KernelError, NetUnsupported) as exc:
        raise PathSumUnsupported(f"the proof over the ranges has no export: {exc}") from exc
    stated = _STATED.search(source)
    end = source.rfind("\nend ")
    if stated is None or "\naxiom " in source or "\n-/\n" not in source or end < 0:
        raise PathSumUnsupported("the proof over the ranges has no export")
    bound = top_binders(stated[1])
    counts = [x for names, kind in bound if kind == "ℕ" for x in names.split()]
    nats = {x.removeprefix("p_"): x for x in counts if x.startswith("p_")}
    reals = {x.removeprefix("r_"): x for names, kind in bound if kind == "ℝ" for x in names.split()}
    given = held(source)
    more = hypotheses(
        [c for c in needed_conditions(left, right) if not any(h.implies(c) for h in given)],
        typed(nats, reals),
        sum(names.startswith("h_def") for names, _ in bound),
    )
    said = "".join(f"{h.printed()} " for h in more)
    args = " ".join(names for names, _ in bound)
    main = (
        "\n/-- Both sides with their scalars have the same entries at every count. -/\n"
        f"theorem {name} {stated[1]}{said}(σ : Lab → ℕ) :\n"
        f"    ({scalars[0]}) * {stated[2]} =\n      ({scalars[1]}) * {stated[3]} := by\n"
        f"  rw [unscaled {args} σ]\n"
        "  first | done | rfl | (congr 1; ring) | (congr 1; field_simp; done) "
        "| (congr 1; field_simp; ring)\n"
    )
    if scalars[0] == scalars[1]:
        main = main[: main.rindex("\n  first") + 1]
    text = source[:end].rstrip() + "\n" + main + source[end:]
    return LeanText(text.replace("\n-/\n", f"\n{_NOTE}-/\n", 1), [*given, *more])


__all__ = ["as_ranges", "export_ranges", "ranges_of"]
