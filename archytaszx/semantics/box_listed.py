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

"""Pairs with bang boxes proved over index ranges and stated copy by copy.

:func:`as_ranges`: a box of ``N`` copies is the range ``0 <= j < N``, a pair box the range
``0 <= j < k < N`` over its box, a repeated port a range of legs, a link of a chain the wires from
``j`` to ``j + 1``. :func:`range_pair` compares both sides with the engine's expansion at small
counts for the kernel rule ``ranged``; :func:`export_expanded` is its Lean proof.
"""

from __future__ import annotations

import itertools
from collections.abc import Mapping, Sequence
from dataclasses import replace
from typing import TYPE_CHECKING, Literal

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, Mult, free_mult_symbols
from archytaszx.diagram.general import Box, Family, GeneralDiagram, general_issues, port_text
from archytaszx.diagram.graph import BangBoxId, Diagram, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.ranges import (
    Cond,
    Lin,
    Term,
    at_most,
    below,
    both,
    names_of,
    num,
    satisfiable,
    subst_cond,
    var,
)
from archytaszx.semantics.lean_scalar import ScalarUnsupported

if TYPE_CHECKING:
    from archytaszx.semantics.kernel import Theorem
    from archytaszx.semantics.lean_range import FamWriter
    from archytaszx.semantics.lean_range_diagrams import Side


def _linear(mult: Mult) -> Lin:
    """A multiplicity as a sum of counts."""
    out = num(0)
    for term in sp.Add.make_args(sp.expand(mult.to_sympy())):
        c, x = term.as_coeff_Mul()
        if c < 0:
            raise PathSumUnsupported("a multiplicity can be negative")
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


_End = tuple[PortRef, tuple[Term, ...]]


class _Reader:
    """The boxes of one diagram as ranges. The path of a port is its boxes from the outside in;
    a wire has the indices of both paths, and an end a leg per index of the other path only."""

    def __init__(self, d: Diagram) -> None:
        self.d = d
        self.ids = {n: NodeId(i) for i, n in enumerate(sorted(d.nodes))}
        used = {str(b.index) for b in d.bang_boxes.values()} | free_mult_symbols(d)
        used |= {str(b.pair_index) for b in d.bang_boxes.values()}
        for node in d.nodes.values():
            used |= _dims(node) | (set() if node.phase is None else node.phase.free_symbols)
        self.fresh = (n for i in itertools.count() if (n := f"i{i}") not in used)
        self.boxes: list[Box] = []
        self.of: dict[BangBoxId, int] = {}
        self.own: dict[BangBoxId, tuple[tuple[str, ...], Cond]] = {}
        self.home: dict[NodeId, tuple[BangBoxId, ...]] = {}
        self.scoped: dict[PortRef, BangBoxId] = {}
        self.pinned: dict[PortRef, Lin] = {}
        self.joined: dict[PortRef, tuple[BangBoxId, bool]] = {}
        self.legs: dict[PortRef, int] = {}
        self.wires: list[Wires[PortRef]] = []
        self.stated: list[Cond] = []
        self.chained: list[tuple[Range, tuple[_End, _End]]] = []
        self.around: set[frozenset[PortRef]] = set()
        boxes = d.bang_boxes
        for bid in sorted(boxes, key=lambda b: (boxes[b].pair_of is not None, len(self.up(b)), b)):
            self.add(bid, boxes[bid])
        self.homes = {n: self.of[path[-1]] for n, path in self.home.items()}
        self.names: dict[NodeId, str] = {}
        for i in self.ids:
            stem = f"{d.nodes[i].generator_type.name.lower()}{self.homes.get(i, '')}"
            taken = sum(x.split("_")[0] == stem for x in self.names.values())
            self.names[i] = f"{stem}_{taken}"

    def up(self, bid: BangBoxId) -> tuple[BangBoxId, ...]:
        """The box and those around it, from the outside in."""
        parent = self.d.bang_boxes[bid].parent
        return (*(() if parent is None else self.up(parent)), bid)

    def root(self, bid: BangBoxId) -> BangBoxId:
        """The box whose copies those of ``bid`` are aligned with."""
        seen = {bid}
        while (at := self.d.bang_boxes[bid].align) is not None and at not in seen:
            seen.add(at)
            bid = at
        return min(seen) if at is not None else bid

    def ref(self, p: PortRef) -> PortRef:
        """The port in the range form."""
        return PortRef(self.ids[p.node_id], p.direction, p.index)

    def shown(self, p: PortRef) -> str:
        """The name of a port."""
        return port_text(self.names[p.node_id], self.ref(p))

    def range_of(self, path: Sequence[BangBoxId]) -> Range:
        """The indices of the boxes of a path."""
        names = [n for b in path for n in self.own[b][0]]
        return Range(tuple(var(n) for n in names), both(*(self.own[b][1] for b in path)))

    def put(self, rng: Range, parent: int | None = None, scalar: Scalar | None = None) -> int:
        """A new range and its place."""
        self.boxes.append(Box(f"R{len(self.boxes)}", rng, parent, scalar))
        return len(self.boxes) - 1

    # -- the boxes -------------------------------------------------------------------------------

    def add(self, bid: BangBoxId, box: BangBox) -> None:
        """The range of one box and its links."""
        if box.sheets or box.tree or box.feed is not None or box.level or box.position:
            raise PathSumUnsupported("a doubled, tree or fed box is not read as a range")
        if box.pair_of is not None:
            self.pair(bid, box, box.pair_of)
            return
        path = self.up(bid)
        if any(b not in self.of for b in path[:-1]):
            raise PathSumUnsupported("a box inside a pair box is not read as a range")
        count = _linear(box.multiplicity)
        j = box.index or next(self.fresh)
        if any(j in self.own[b][0] for b in path[:-1]):
            raise PathSumUnsupported("two nested boxes have one index name")
        self.own[bid] = (j,), _within(j, num(0), count)
        parent = self.of[path[-2]] if len(path) > 1 else None
        self.of[bid] = self.put(self.range_of(path), parent, box.copy_scalar)
        for n in box.node_scope:
            if self.home.get(n, ()) != path[:-1]:
                raise PathSumUnsupported("a node lies in two boxes")
            self.home[n] = path
        for p in box.port_scope:
            if p in self.scoped or self.home.get(p.node_id, ()) != path[:-1]:
                raise PathSumUnsupported("a leg is repeated by two boxes")
            self.scoped[p] = bid
        if box.links:
            self.link(bid, box, path, count)

    def link(self, bid: BangBoxId, box: BangBox, path: tuple[BangBoxId, ...], count: Lin) -> None:
        """The wires from each copy to the next; the box has a copy."""
        (j,), _ = self.own[bid]
        outer = self.range_of(path[:-1])
        if satisfiable(*(at_most(num(0), var(n)) for n in names_of(count)), below(count, num(1))):
            self.stated.append(at_most(num(1), count))
        rng = Range((*outer.vars, var(j)), both(outer.guard, _within(j, num(0), count - 1)))
        for p, q in box.links:
            if any(x.node_id not in box.node_scope or x in self.pinned for x in (p, q)):
                raise PathSumUnsupported("a link port of two links or of an outside node")
            self.pinned[p], self.pinned[q] = count - 1, num(0)
            here = (p, (*outer.vars, var(j))), (q, (*outer.vars, var(j) + 1))
            self.chained.append((rng, here))
            if box.cyclic:
                self.around.add(frozenset((p, q)))
                back = (p, (*outer.vars, count - 1)), (q, (*outer.vars, num(0)))
                self.chained.append((outer, back))

    def pair(self, bid: BangBoxId, box: BangBox, of: BangBoxId) -> None:
        """A pair box: its range, and a leg per partner at the ports it joins."""
        base = self.d.bang_boxes[of]
        if of not in self.of or box.port_scope or not box.pair_index or len(self.up(of)) > 1:
            raise PathSumUnsupported("a pair box over no plain box is not read as a range")
        if box.parent is not None:
            raise PathSumUnsupported("a nested pair box is not read as a range")
        (j,), count = self.own[of][0], _linear(base.multiplicity)
        k, i = box.pair_index, next(self.fresh)
        first, upper = _within(j, num(0), count), _within(k, var(j) + 1, count)
        self.own[bid] = (j, k), both(at_most(num(0), var(j)), upper)
        self.of[bid] = self.put(self.range_of((bid,)), None, box.copy_scalar)
        for n in box.node_scope:
            if n in self.home:
                raise PathSumUnsupported("a node lies in two boxes")
            self.home[n] = (bid,)
        for refs, name, cond, right in (
            (box.left_ports, k, upper, False),
            (box.right_ports, i, _within(i, num(0), var(j)), True),
        ):
            legs = Range((var(j), var(name)), both(first, cond))
            for p in sorted(refs, key=PortRef.sort_key):
                if p in self.joined or p in self.pinned or p in self.scoped:
                    raise PathSumUnsupported("a leg is repeated by two boxes")
                if self.home.get(p.node_id) != (of,):
                    raise PathSumUnsupported("a port of a pair box lies outside its box")
                self.joined[p] = bid, right
                self.legs[p] = self.put(legs, self.of[of])

    # -- the wires -------------------------------------------------------------------------------

    def path(self, p: PortRef) -> tuple[BangBoxId, ...]:
        """The boxes whose indices a wire at ``p`` runs over."""
        out = self.home.get(p.node_id, ())
        if p in self.pinned:
            return out[:-1]
        return (*out, self.scoped[p]) if p in self.scoped else out

    def grown(self, p: PortRef, more: Sequence[tuple[tuple[str, ...], Cond]]) -> None:
        """A leg at ``p`` per index of its own box and of ``more``."""
        home, path = self.home.get(p.node_id, ()), self.path(p)
        if p in self.pinned:
            if more:
                raise PathSumUnsupported("a link port wired into another box")
            return
        if path == home and not more:
            return
        own = self.range_of(path)
        rng = Range(
            (*own.vars, *(var(n) for names, _ in more for n in names)),
            both(own.guard, *(c for _, c in more)),
        )
        self.legs[p] = self.put(rng, self.of[home[-1]] if home else None)

    def terms(self, p: PortRef, names: Mapping[str, str]) -> tuple[Lin, ...]:
        """The index of ``p`` with its own names replaced."""
        own = tuple(var(names.get(n, n)) for b in self.path(p) for n in self.own[b][0])
        return (*own, self.pinned[p]) if p in self.pinned else own

    def wire(self, a: PortRef, b: PortRef) -> Wires[PortRef]:
        """The copies of one wire."""
        text = f"link {self.shown(a)} -> {self.shown(b)}"
        if a in self.joined or b in self.joined:
            return self.pair_wire(a, b, text)
        paths = self.path(a), self.path(b)
        if paths[0] != paths[1] and any(
            self.d.bang_boxes[x].pair_of is not None for path in paths for x in path
        ):
            raise PathSumUnsupported("a pair box wired to a node outside its box")
        roots = [{self.root(x): x for x in path} for path in paths]
        shared = {
            n: m
            for r, x in roots[1].items()
            if r in roots[0]
            for n, m in zip(self.own[x][0], self.own[roots[0][r]][0], strict=True)
        }
        more: list[list[tuple[tuple[str, ...], Cond]]] = [[], []]
        renamed = dict(shared)
        for side, path in enumerate(paths):
            for x in path:
                if self.root(x) in roots[1 - side]:
                    continue
                names, cond = self.own[x]
                new = {n: next(self.fresh) for n in names}
                if side:
                    renamed |= new
                at = {n: var(m) for n, m in new.items()}
                more[1 - side].append((tuple(new.values()), subst_cond(cond, at)))
        self.grown(a, more[0])
        self.grown(b, more[1])
        own = self.range_of(paths[0])
        added = [n for names, _ in more[0] for n in names]
        rng = Range((*own.vars, *map(var, added)), both(own.guard, *(c for _, c in more[0])))
        lone = [n for x in paths[0] if self.root(x) not in roots[1] for n in self.own[x][0]]
        end_a = (*self.terms(a, {}), *map(var, added))
        end_b = (*self.terms(b, renamed), *map(var, lone))
        return Wires("link", rng, ((self.ref(a), end_a), (self.ref(b), end_b)), text)

    def pair_wire(self, a: PortRef, b: PortRef, text: str) -> Wires[PortRef]:
        """The wires between the copies of a pair box and those of its box."""
        p, q = (a, b) if a in self.joined else (b, a)
        bid, right = self.joined[p]
        if q in self.joined or self.path(q) != (bid,) or q in self.scoped:
            raise PathSumUnsupported("a wire joins two boxes")
        own = self.range_of((bid,))
        ends = {q: own.vars, p: own.vars[::-1] if right else own.vars}
        rng = own if right or a == q else self.boxes[self.legs[p]].range
        return Wires("link", rng, ((self.ref(a), ends[a]), (self.ref(b), ends[b])), text)

    def slots(self, kind: Literal["inputs", "outputs"], refs: Sequence[PortRef]) -> None:
        """The boundary slots of one side: those of a box, or of one group of it, copy by copy at
        the place of the first."""
        blocks: dict[object, list[PortRef]] = {}
        for p in refs:
            if p in self.joined:
                raise PathSumUnsupported("a port of a pair box on the boundary")
            path = self.path(p)
            key: object = p
            if path and path[0] != self.scoped.get(p):
                groups = self.d.bang_boxes[path[0]].groups
                key = path[0], next((i for i, g in enumerate(groups) if p.node_id in g), -1)
            blocks.setdefault(key, []).append(p)
        for block in blocks.values():
            path = self.path(block[0])
            if any(self.path(p) != path for p in block):
                raise PathSumUnsupported("boundary slots of a box and of a box inside it")
            for p in block:
                self.grown(p, ())
            ends = tuple((self.ref(p), self.terms(p, {})) for p in block)
            text = f"{kind} {', '.join(map(self.shown, block))}"
            self.wires.append(Wires(kind, self.range_of(path), ends, text))

    def scalar(self) -> list[tuple[sp.Expr, tuple[Lin, bool]]]:
        """The copy scalars, each with the count of its box and whether it is one per pair."""
        out = []
        for box in self.d.bang_boxes.values():
            if box.copy_scalar is None:
                continue
            c = box.copy_scalar.to_sympy()
            if {str(x) for x in c.free_symbols} & {str(box.index), str(box.pair_index)}:
                raise PathSumUnsupported("a copy scalar reads its index")
            if box.parent is not None:
                raise PathSumUnsupported("a copy scalar of a nested box")
            of = box if box.pair_of is None else self.d.bang_boxes[box.pair_of]
            out.append((c, (_linear(of.multiplicity), box.pair_of is not None)))
        return out

    def read(self, scalars: bool) -> GeneralDiagram:
        """The diagram in the range form."""
        d = self.d
        dims = set().union(*(_dims(n) for n in d.nodes.values()))
        if dims & {n for names, _ in self.own.values() for n in names}:
            raise PathSumUnsupported("the dimension of a leg reads the index of its copy")
        for rng, (p, q) in self.chained:
            ends = (self.ref(p[0]), p[1]), (self.ref(q[0]), q[1])
            self.wires.append(
                Wires("link", rng, ends, f"link {self.shown(p[0])} -> {self.shown(q[0])}")
            )
        for w in d.wires:
            if frozenset((w.a, w.b)) not in self.around:
                self.wires.append(self.wire(w.a, w.b))
        self.slots("inputs", d.boundary_inputs)
        self.slots("outputs", d.boundary_outputs)
        boxes = self.boxes if scalars else [replace(b, copy_scalar=None) for b in self.boxes]
        family = Family(
            counts=tuple(sorted(free_mult_symbols(d))),
            dims=tuple(sorted(dims)),
            stated=tuple(dict.fromkeys(self.stated)),
            nodes=tuple(
                (self.names[n], replace(d.nodes[n], id=self.ids[n])) for n in sorted(d.nodes)
            ),
            boxes=tuple(boxes),
            homes=tuple(self.homes.get(n) for n in sorted(d.nodes)),
            legs=tuple(
                sorted(
                    ((self.ref(p), i) for p, i in self.legs.items()), key=lambda x: x[0].sort_key()
                )
            ),
            wires=tuple(self.wires),
        )
        out = GeneralDiagram(family, d.scalar if scalars else Scalar.one(), {})
        if issues := general_issues(out):
            raise PathSumUnsupported(f"the boxes are not read as ranges: {issues[0]}")
        return out


def as_ranges(d: Diagram, scalars: bool = False) -> GeneralDiagram:
    """``d`` with its boxes as index ranges, its nodes named by kind and box, for counts that give
    a box with links a copy; its scalars only with ``scalars``. :class:`PathSumUnsupported` for a
    tree, fed or doubled box and a slot order that no list of ranges has."""
    if d.parameters or d.divisors or d.family is not None:
        raise PathSumUnsupported("a diagram with given values or divisors is not read as ranges")
    return _Reader(d).read(scalars)


_EXPANDED = """The boxes of the program are read as ranges of indices. `Lhs` and `Rhs` list its
  nodes, wires and boundary slots with the copies of each; `main` says that their expansions,
  with the scalars, are the same tensor at every count.
  Not proved in Lean: that `Lhs` and `Rhs` are the diagrams of the program. The exporter only
  compared the listed copies and scalars with its own expansion of the diagrams at 0 to 3 for
  each count"""


def _written(out: FamWriter, pair: Sequence[Diagram]) -> tuple[Side, Side]:
    """Both sides as listed by templates."""
    from archytaszx.semantics.kernel import unscaled
    from archytaszx.semantics.lean_range_diagrams import sides

    left, right = (out.fam(unscaled(d)) for d in pair)
    return sides(out, (left, right))


def range_pair(left: Diagram, right: Diagram) -> tuple[GeneralDiagram, GeneralDiagram]:
    """Both sides by :func:`as_ranges` with their scalars, compared with the engine's expansion at
    small counts; :class:`PathSumUnsupported` for a form that no Lean lemma ties to it."""
    from archytaszx.semantics.kernel import KernelError
    from archytaszx.semantics.lean_net import NetUnsupported
    from archytaszx.semantics.lean_range_diagrams import checked
    from archytaszx.semantics.lean_range_steps import RangeExport

    pair = as_ranges(left, True), as_ranges(right, True)
    if any(d.family is not None and d.family.stated for d in pair):
        raise PathSumUnsupported("a box with links is not listed copy by copy")
    out = RangeExport()
    out.name_reals(pair)
    out.name_sizes(pair)
    try:
        for side, d, ranges in zip(_written(out, pair), (left, right), pair, strict=True):
            checked(side, d, ranges)
    except (KernelError, NetUnsupported, ScalarUnsupported) as exc:
        raise PathSumUnsupported(str(exc)) from exc
    return pair


def export_expanded(t: Theorem, name: str = "main") -> str:
    """The Lean source of a theorem of the rule ``ranged``: the expansions of both sides are the
    same tensor at every count. NetUnsupported when its premise has no export, or when a scalar or
    a phase has no value at some count."""
    from archytaszx.semantics.defined import defined_conditions
    from archytaszx.semantics.lean_net import NetUnsupported
    from archytaszx.semantics.lean_range_diagrams import diagrams
    from archytaszx.semantics.lean_range_read import ReadBackError, read_back
    from archytaszx.semantics.lean_range_steps import RangeExport, diagrams_of, lean_text

    if held := defined_conditions(t.lhs, t.rhs):
        raise NetUnsupported(f"a scalar or a phase has a value only where {held[0].text()}")
    (premise,) = t.inference.premises
    out, over = RangeExport(), f"{name}_over_ranges"
    out.name_reals(diagrams_of(premise))
    params = out.state(premise, over)
    claim = out.decls[-1].split(" :\n    ", 1)[1].split(" :=\n", 1)[0]
    pair = _written(out, (premise.lhs, premise.rhs))
    calls = [f"{side.fam.call}.ev σ" for side in pair]
    one, _, rest = claim.partition(calls[0])
    two = rest.removeprefix(" = ").removesuffix(calls[1])
    if claim != f"{one}{calls[0]} = {two}{calls[1]}":
        raise NetUnsupported("the statement over the ranges")
    factors = one.removesuffix(" * "), two.removesuffix(" * ")
    out.decls += ["open IDiagram", *diagrams(out, pair, factors, over, name)]
    out.heads.add("import ArchytasZX.RangeIdx")
    text = lean_text(out, _EXPANDED)
    named = {lean: n for n, lean in (*params.items(), *out.reals.items())}
    try:
        read_back(text, over, (premise.lhs, premise.rhs), named)
    except ReadBackError as exc:
        raise NetUnsupported(f"the file read back is not the pair: {exc}") from exc
    return text


__all__ = ["as_ranges", "export_expanded", "range_pair"]
