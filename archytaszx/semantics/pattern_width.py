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

"""Families over one count and one symbolic dimension ``d`` whose nodes treat all labels alike but
finitely many named ones: Z spiders with phases at named labels, W, T and Ti nodes, on any fixed
number of wires.

The tensor of such a node is a combination of patterns (:data:`Pattern`): a pattern is 1 where some
legs are equal and some have a named label, else 0. The product of two patterns is one pattern or
0, and the sum of a pattern over a leg is one pattern, times ``d`` when the leg is on its own, at
every ``d`` above the named labels. So the copies of a side act on the finitely many patterns of
the cut, and by Cayley-Hamilton two sides that agree as combinations of patterns at as many counts
as both bases have elements (:attr:`Patterns.steps`) agree at every count and every ``d``."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Split,
    Terms,
    common_ring,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.bangbox import free_mult_symbols, index_symbols
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, Node, NodeId, PortRef
from archytaszx.semantics.bounded_width import Outside, OverLimit, _linear, element
from archytaszx.semantics.open_width import MAX_STEPS, MAX_TERMS, ONE, S, W, powers_of
from archytaszx.semantics.periodic import PeriodicError, shift_ratio

Pattern = tuple[int, ...]
"""Per leg the least leg equal to it, or ``-1 - a`` for the named label ``a``."""

Table = dict[Pattern, Laurent]
"""A combination of patterns."""

Raw = dict[Pattern, Terms]

MINUS: Terms = [(Cyclo.rational(-1), {})]


def unify(p: Pattern, x: int, y: int) -> Pattern | None:
    """``p`` with the legs or labels ``x`` and ``y`` equal, None for two labels."""
    x, y = (p[t] if t >= 0 else t for t in (x, y))
    if x == y:
        return p
    if x < 0 and y < 0:
        return None
    old, new = max(x, y), min(x, y)
    return tuple(new if t == old else t for t in p)


def join(p: Pattern, q: Pattern, legs: Sequence[int]) -> Pattern | None:
    """``p`` and ``q``, whose legs are the legs ``legs`` of ``p``."""
    out: Pattern | None = p
    for i, t in enumerate(q):
        if out is None:
            return None
        out = unify(out, legs[i], legs[t] if t >= 0 else t)
    return out


def product(p: Table, q: Table, legs: Sequence[int]) -> Table:
    """``p`` times ``q``, whose legs are the legs ``legs`` of ``p``."""
    out: Table = {}
    for a, c in p.items():
        for b, e in q.items():
            both = join(a, b, legs)
            if both is not None:
                value = c * e
                out[both] = out[both] + value if both in out else value
    return {k: v for k, v in out.items() if v.terms}


def drop(p: Table, count: int, dim: Laurent) -> Table:
    """``p`` summed over its last ``count`` legs."""
    for _ in range(count):
        out: Table = {}
        for a, c in p.items():
            *rest, last = a
            key = tuple(rest)
            value = c * dim if last == len(rest) else c
            out[key] = out[key] + value if key in out else value
        p = {k: v for k, v in out.items() if v.terms}
    return p


# -- reading --------------------------------------------------------------------------------


def _node(node: Node, dim: sp.Expr) -> tuple[Raw, int]:
    """The patterns of ``node`` over its outputs, then its inputs, and its number of legs."""
    kind = node.generator_type.name
    legs = len(node.outputs) + len(node.inputs)
    if kind not in ("Z", "W", "T", "Ti") or (not legs and node.phase is None):
        raise Outside(f"a {kind} node with {legs} legs")
    dims = [p.dim.to_sympy() for p in (*node.outputs, *node.inputs)]
    if node.phase is not None:
        dims.append(node.phase.dim.to_sympy())
    if any(x != dim for x in dims):
        raise Outside("the wires have several dimensions")
    zero = (-1,) * legs
    if kind == "W":
        outs = legs - 1
        out: Raw = {
            tuple(i if i == at else -1 for i in range(outs)) + (at,): ONE for at in range(outs)
        }
        out[zero] = [(Cyclo.rational(1 - outs), {})]
        return out, legs
    if kind != "Z":
        return {
            (0, 0): ONE,
            (-1, 1): ONE if kind == "T" else MINUS,
            zero: MINUS if kind == "T" else ONE,
        }, 2
    out = {(0,) * legs: ONE}
    if node.phase is None:
        return out, legs
    if node.phase.is_weighted or getattr(node.phase, "rule", None) is not None:
        raise Outside("a phase is given by a rule or a weight")
    if not legs:
        raise Outside("a spider without legs has phases")
    for a in sorted(node.phase.entries()):
        const, parts = split_turns(node.phase.get(a).to_sympy_turns())
        out[(-1 - int(a),) * legs] = [(Cyclo.root(const), parts), *MINUS]
    return out, legs


@dataclass(frozen=True)
class Part:
    """The nodes of one copy or those outside: their patterns with their legs as places among
    the ``kept`` and then the ``summed`` legs."""

    nodes: list[tuple[Any, list[int]]]
    kept: int
    summed: int

    def table(self, ring: LaurentRing) -> Table:
        """The combination of patterns of the kept legs."""
        out: Table = {tuple(range(self.kept + self.summed)): ring.one}
        for raw, legs in self.nodes:
            out = product(out, _elements(ring, raw), legs)
        return drop(out, self.summed, _dim(ring))


def _elements(ring: LaurentRing, raw: Mapping[Pattern, Terms]) -> Table:
    found = {k: element(ring, v) for k, v in raw.items()}
    return {k: v for k, v in found.items() if v.terms}


def _dim(ring: LaurentRing) -> Laurent:
    """``d`` as ``s^-2``."""
    return ring.root(Fraction(0), {S: Fraction(-2)})


@dataclass(frozen=True)
class Shape:
    """A side: one copy over the cut before and the cut after it, the outside over the first cut,
    the last cut and the open legs, ``a n + b`` copies, the scalar at 0 and its ratio."""

    copy: Part
    outside: Part
    cut: int
    a: int
    b: int
    start: Terms
    ratio: Terms


def read_side(
    d: Diagram,
    index: str,
    dim: sp.Expr,
    read_node: Callable[[Node, sp.Expr], tuple[Any, int]] = _node,
    through: Any = MappingProxyType({(0, 0): ONE}),
    boxless: bool = False,
) -> Shape:
    """``d`` as a :class:`Shape` of the values of ``read_node``, ``through`` that of a wire;
    without a box, with ``boxless``, 0 copies."""
    owner: dict[NodeId, BangBoxId] = {}
    counts: set[tuple[int, int]] = set()
    links: list[tuple[PortRef, PortRef]] = []
    for bid, box in sorted(d.bang_boxes.items()):
        special = box.is_pair or box.is_tree or box.is_fed or box.align is not None
        if not box.is_node_scope or box.cyclic or special or box.parent is not None:
            raise Outside("a box is no chain or a ring")
        if box.copy_scalar is not None or box.multiplicity.free_symbols != {index}:
            raise Outside("a box has a scalar per copy or a count without the free one")
        counts.add(_linear(box.multiplicity.to_sympy(), index))
        owner.update(dict.fromkeys(box.node_scope, bid))
        links += box.links
    if boxless and not counts:
        counts.add((0, 0))
    if len(counts) != 1:
        raise Outside("the boxes of a side differ in their count")
    read = {index, *index_symbols(d)}
    if any(n.phase is not None and n.phase.free_symbols & read for n in d.nodes.values()):
        raise Outside("a phase reads the count or a copy index")

    cut = len(links)
    first = {q: i for i, (_p, q) in enumerate(links)}
    last = {p: cut + i for i, (p, _q) in enumerate(links)}
    copy: dict[PortRef, int] = {**first, **last}
    outside: dict[PortRef, int] = {}
    opened = [*d.boundary_outputs, *d.boundary_inputs]
    ends: list[tuple[int, int]] = []
    kept = 2 * cut + len(opened)
    for i, ref in enumerate(opened, 2 * cut):
        if ref in copy:
            ends.append((copy[ref], i))
        elif ref.node_id in owner:
            raise Outside("a copy has an open leg")
        else:
            outside[ref] = i
    summed = [0, 0]
    for wire in d.wires:
        two = (wire.a, wire.b)
        linked = [r for r in two if r in copy]
        inside = [r.node_id in owner for r in two]
        if len(linked) == 2:
            ends.append((copy[two[0]], copy[two[1]]))
        elif linked:
            other = two[0] if two[1] in copy else two[1]
            if other.node_id in owner:
                raise Outside("a chain ends on a node of a box")
            outside[other] = copy[linked[0]]
        elif all(inside):
            if owner[two[0].node_id] != owner[two[1].node_id]:
                raise Outside("a wire joins two boxes copy by copy")
            copy.update(dict.fromkeys(two, 2 * cut + summed[0]))
            summed[0] += 1
        elif any(inside):
            raise Outside("a node outside has a leg per copy")
        else:
            outside.update(dict.fromkeys(two, kept + summed[1]))
            summed[1] += 1

    nodes: tuple[list[tuple[Any, list[int]]], list[tuple[Any, list[int]]]] = ([], [])
    for nid, node in sorted(d.nodes.items()):
        raw, _legs = read_node(node, dim)
        refs = [PortRef(nid, Direction.OUTPUT, i) for i in range(len(node.outputs))]
        refs += [PortRef(nid, Direction.INPUT, i) for i in range(len(node.inputs))]
        inner = nid in owner
        places = copy if inner else outside
        nodes[0 if inner else 1].append((raw, [places[r] for r in refs]))
    nodes[1].extend((through, list(pair)) for pair in ends)
    scalar = d.scalar.to_sympy()
    zero = {x: sp.Integer(0) for x in scalar.free_symbols if str(x) == index}
    ((a, b),) = counts
    return Shape(
        Part(nodes[0], 2 * cut, summed[0]),
        Part(nodes[1], kept, summed[1]),
        cut,
        a,
        b,
        powers_of(scalar.xreplace(zero), dim),
        powers_of(shift_ratio(d, index, 1), dim),
    )


# -- the pair -------------------------------------------------------------------------------


@dataclass(frozen=True)
class Side:
    """A side over its ring: ``step`` one copy, ``outer`` the outside, and the two scalars."""

    shape: Shape
    step: Table
    outer: Table
    start: Laurent
    ratio: Laurent

    def grow(self, run: Table, times: int) -> Table:
        """``run``, over the first and the last cut, with ``times`` copies more."""
        w = self.shape.cut
        legs = [*range(2 * w, 3 * w), *range(w, 2 * w)]
        for _ in range(times):
            wide: Table = {}
            for p, c in run.items():
                wide[_widened(p, w)] = c
            run = drop(product(wide, self.step, legs), w, _dim(self.start.ring))
        return run

    def none(self) -> Table:
        """No copy: the first cut is the last."""
        w = self.shape.cut
        return {(*range(w), *range(w)): self.start.ring.one}

    def closed(self, run: Table, scalar: Laurent) -> Table:
        """The side's value over its open legs with ``run`` for its copies, times ``scalar``."""
        w, kept = self.shape.cut, self.shape.outside.kept
        opened = kept - 2 * w
        turned: Table = {}
        for p, c in self.outer.items():
            key = join(tuple(range(kept)), p, [*range(opened, kept), *range(opened)])
            assert key is not None
            turned[key] = c * scalar
        return drop(product(turned, run, range(opened, kept)), 2 * w, _dim(self.start.ring))


def _widened(p: Pattern, w: int) -> Pattern:
    """``p`` over the cuts ``(a, z)`` as a pattern over ``(a, y, z)``, ``y`` free."""
    base = tuple(range(3 * w))
    out = join(base, p, [*range(w), *range(2 * w, 3 * w)])
    assert out is not None
    return out


@dataclass(frozen=True)
class Patterns:
    """A pair read over the count ``index`` at every dimension ``dim >= floor``."""

    index: str
    dim: str
    floor: int
    left: Side
    right: Side
    bases: tuple[tuple[Pattern, ...], tuple[Pattern, ...]]

    @property
    def steps(self) -> int:
        """The elements of both bases."""
        return sum(map(len, self.bases))


def read_pair(left: Diagram, right: Diagram) -> tuple[str, sp.Symbol]:
    """The one count and the one dimension of a pair with the same number of open legs."""
    for d in (left, right):
        if d.family is not None:
            raise Outside("a side holds a general box")
    names = free_mult_symbols(left) | free_mult_symbols(right)
    dims = {
        p.dim.to_sympy()
        for x in (left, right)
        for n in x.nodes.values()
        for p in (*n.outputs, *n.inputs)
    }
    if len(names) != 1:
        raise Outside(f"the pair needs exactly one free count (found {len(names)})")
    if len(dims) != 1 or not next(iter(dims)).is_Symbol:
        raise Outside("the wires do not all have one symbolic dimension")
    (index,), (dim,) = names, dims
    if (len(left.boundary_outputs), len(left.boundary_inputs)) != (
        len(right.boundary_outputs),
        len(right.boundary_inputs),
    ):
        raise Outside("the sides differ in their open legs")
    return index, dim


def patterns(left: Diagram, right: Diagram) -> Patterns:
    """The pair as :class:`Patterns`; :class:`Outside` names what is not read."""
    index, dim = read_pair(left, right)
    try:
        shapes = [read_side(d, index, dim) for d in (left, right)]
        return _patterns(index, dim, shapes)
    except (LaurentError, PeriodicError) as exc:
        raise Outside(str(exc)) from exc


def _patterns(index: str, dim: sp.Expr, shapes: Sequence[Shape]) -> Patterns:
    raws = [raw for x in shapes for part in (x.copy, x.outside) for raw, _legs in part.nodes]
    terms = [t for raw in raws for group in raw.values() for t in group]
    terms += [t for x in shapes for group in (x.start, x.ratio) for t in group]
    splits: list[Split] = [(Fraction(0), parts) for _c, parts in terms]
    splits += [(Fraction(0), {x: Fraction(1)}) for x in (W, S)]
    ring = common_ring([c for c, _parts in terms], splits, 1)
    if {str(dim), index} & set(ring.names):
        raise Outside("a phase reads the dimension or the count")
    sides = [
        Side(
            x,
            x.copy.table(ring),
            x.outside.table(ring),
            element(ring, x.start),
            element(ring, x.ratio),
        )
        for x in shapes
    ]
    bases = [_closure(s) for s in sides]
    floor = max((-t for raw in raws for p in raw for t in p if t < 0), default=1)
    pair = Patterns(index, str(dim), floor, sides[0], sides[1], (bases[0], bases[1]))
    if pair.steps > MAX_STEPS:
        raise OverLimit(f"the bases have {pair.steps} patterns (limit {MAX_STEPS})")
    return pair


def _closure(side: Side) -> tuple[Pattern, ...]:
    """The patterns reached from no copy when copies are added one at a time."""
    one = side.start.ring.one
    found: set[Pattern] = set(side.none())
    fresh: Iterable[Pattern] = set(found)
    while fresh:
        step = {q for p in fresh for q in side.grow({p: one}, 1)}
        fresh = step - found
        found |= step
        if len(found) > MAX_STEPS:
            raise OverLimit(f"a basis has more than {MAX_STEPS} patterns")
    return tuple(sorted(found, reverse=True))


def first_difference(pair: Patterns) -> int | None:
    """The least count at which the sides differ as combinations of patterns, None when they
    agree at ``steps`` counts; :class:`OverLimit` when the coefficients grow too large."""
    sides = (pair.left, pair.right)
    runs = [s.grow(s.none(), s.shape.b) for s in sides]
    scalars = [s.start for s in sides]
    for n in range(pair.steps):
        one, two = (s.closed(r, c) for s, r, c in zip(sides, runs, scalars, strict=True))
        if one != two:
            return n
        size = sum(len(c.terms) for run in runs for c in run.values())
        if size > MAX_TERMS:
            raise OverLimit(f"the coefficients have {size} terms at {n} copies (limit {MAX_TERMS})")
        runs = [s.grow(r, s.shape.a) for s, r in zip(sides, runs, strict=True)]
        scalars = [c * s.ratio for s, c in zip(sides, scalars, strict=True)]
    return None


__all__ = [
    "Part",
    "Pattern",
    "Patterns",
    "Shape",
    "Side",
    "first_difference",
    "patterns",
    "read_pair",
    "read_side",
]
