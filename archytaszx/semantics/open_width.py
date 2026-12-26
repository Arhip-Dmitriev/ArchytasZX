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

"""Families over one count and one symbolic dimension ``d`` whose cut is one wire of ``d``.

Each node has one input and one output: a Z or X spider with phases at finitely many labels, or
a Fourier box ``F``. Such a node is an element of the algebra spanned by ``F^k`` (``k < 4``) and
the ``|u><v|`` with ``u, v`` among ``F^f |a>`` (:class:`Operator`), whose products need ``F^4 = 1``,
``F^2 |a> = |-a>``, ``<a|b> = [a = b]`` and ``<a|F|b> = w^(a b) s``, ``w = e^(2 pi i / d)`` and
``s = 1 / sqrt(d)`` two more variables of the coefficients' :class:`LaurentRing`. They hold at
every ``d`` above :attr:`Line.exact_above`. A side is ``c0 P^n c1 Q^n c2`` (:class:`Side`); its
``c1``, ``P c1 Q``, ... lie in the span of a basis that ``y -> P y Q`` maps into itself, so by
Cayley-Hamilton two sides that agree at as many counts as both bases have elements
(:attr:`Line.steps`) agree at every count.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Split,
    Terms,
    common_ring,
    scalar_terms,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.bangbox import free_mult_symbols, index_symbols
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, Node, NodeId, PortRef
from archytaszx.semantics.bounded_width import Outside, OverLimit, element
from archytaszx.semantics.periodic import PeriodicError, shift_ratio

MAX_STEPS = 128
"""The most counts compared."""

W = "~w"
S = "~s"
"""The names of ``w`` and ``s`` in the ring."""

Vec = tuple[int, int]
"""``(a, f)``: the vector ``F^f |a>``, ``f`` 0 or 1."""
Item = int | tuple[Vec, Vec]
"""``k`` for ``F^k``, or ``(u, v)`` for ``|u><v|``."""
Raw = dict[Item, Terms]

ONE: Terms = [(Cyclo.rational(1), {})]


def _turn(k: int, u: Vec) -> Vec:
    """``F^k u``."""
    a, f = u[0], u[1] + k % 4
    return (-a if f // 2 % 2 else a), f % 2


@dataclass(frozen=True)
class Operator:
    """A combination of ``F^k`` and ``|u><v|`` without zero coefficients."""

    ring: LaurentRing
    terms: Mapping[Item, Laurent]

    def _inner(self, u: Vec, v: Vec) -> Laurent:
        """``<u|v>``."""
        (a, f), (b, g) = u, v
        if f == g:
            return self.ring.one if a == b else self.ring.zero
        power = Fraction(a * b if g else -a * b)
        return self.ring.root(Fraction(0), {W: power, S: Fraction(1)})

    def __mul__(self, other: Operator) -> Operator:
        out: dict[Item, Laurent] = {}
        for x, c in self.terms.items():
            for y, e in other.terms.items():
                value = c * e
                item: Item
                if isinstance(x, int):
                    item = (x + y) % 4 if isinstance(y, int) else (_turn(x, y[0]), y[1])
                elif isinstance(y, int):
                    item = (x[0], _turn(-y, x[1]))
                else:
                    item = (x[0], y[1])
                    value = value * self._inner(x[1], y[0])
                out[item] = out.get(item, self.ring.zero) + value
        return Operator(self.ring, {k: v for k, v in out.items() if v.terms})

    def scaled(self, factor: Laurent) -> Operator:
        """``factor`` times this operator."""
        out = {k: v * factor for k, v in self.terms.items()}
        return Operator(self.ring, {k: v for k, v in out.items() if v.terms})


# -- reading --------------------------------------------------------------------------------


@dataclass
class _Word:
    """A side before its ring is known: ``parts`` its node operators in order from the output to
    the input, a chain's as one list with its box's ``b`` extra copies."""

    parts: list[Raw | tuple[list[Raw], int, int]]
    start: Terms
    ratio: Terms


def _node(node: Node, dim: sp.Expr) -> Raw:
    """``node`` as an operator."""
    kind = node.generator_type.name
    if len(node.outputs) != 1 or len(node.inputs) != 1 or kind not in ("Z", "X", "F"):
        raise Outside(
            f"a {kind} node with {len(node.outputs)} outputs and {len(node.inputs)} inputs"
        )
    if any(p.dim.to_sympy() != dim for p in (*node.outputs, *node.inputs)):
        raise Outside("the wires have several dimensions")
    if kind == "F":
        return {1: ONE}
    out: Raw = {0: ONE}
    if node.phase is None:
        return out
    if node.phase.is_weighted or getattr(node.phase, "rule", None) is not None:
        raise Outside("a phase is given by a rule or a weight")
    for a in sorted(node.phase.entries()):
        const, parts = split_turns(node.phase.get(a).to_sympy_turns())
        u = (int(a), int(kind == "X"))
        out[u, u] = [(Cyclo.root(const), parts), (Cyclo.rational(-1), {})]
    return out


def _powers_of(expr: sp.Expr, dim: sp.Expr) -> Terms:
    """The scalar ``expr`` with the powers of ``dim`` as powers of ``s``."""
    out: Terms = []
    for term in sp.Add.make_args(sp.expand(sp.powsimp(expr), power_base=True)):
        power, rest = Fraction(0), sp.Integer(1)
        for factor in sp.Mul.make_args(term):
            base, e = factor.as_base_exp()
            if base == dim and (2 * e).is_Integer:
                power -= Fraction(int(2 * e))
            else:
                rest *= factor
        if dim in rest.free_symbols:
            raise Outside(f"the scalar {expr} reads {dim} outside a power")
        for c, parts in scalar_terms(rest):
            out.append((c, {**parts, S: parts.get(S, Fraction(0)) + power}))
    return out


def _word(diagram: Diagram, index: str, dim: sp.Expr) -> _Word:
    """``diagram`` as a word of node operators and chains."""
    from archytaszx.semantics.bounded_width import _linear

    if len(diagram.boundary_inputs) != 1 or len(diagram.boundary_outputs) != 1:
        raise Outside("a side has not one input and one output")
    partner: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        partner[wire.a], partner[wire.b] = wire.b, wire.a
    owner: dict[NodeId, BangBoxId] = {}
    for bid, box in diagram.bang_boxes.items():
        plain = box.is_node_scope and len(box.links) == 1 and not box.cyclic
        special = box.is_pair or box.is_tree or box.is_fed or box.align is not None
        if not plain or special or box.parent is not None or box.copy_scalar is not None:
            raise Outside("a box is no open chain of one link")
        owner.update(dict.fromkeys(box.node_scope, bid))
    if any(
        n.phase is not None and n.phase.free_symbols & {index, *index_symbols(diagram)}
        for n in diagram.nodes.values()
    ):
        raise Outside("a phase reads the count or a copy index")

    seen: set[NodeId] = set()

    def through(ref: PortRef) -> tuple[Raw, PortRef]:
        """The operator entered at ``ref`` and its output port."""
        if ref.direction is not Direction.INPUT or ref.node_id in seen:
            raise Outside("the wire does not run from inputs to outputs")
        seen.add(ref.node_id)
        node = diagram.nodes[ref.node_id]
        return _node(node, dim), PortRef(ref.node_id, Direction.OUTPUT, 0)

    parts: list[Raw | tuple[list[Raw], int, int]] = []
    at, end = diagram.boundary_inputs[0], diagram.boundary_outputs[0]
    while True:
        found = owner.get(at.node_id)
        if found is None:
            operator, out = through(at)
            parts.append(operator)
        else:
            box = diagram.bang_boxes[found]
            ((p, q),) = box.links
            if at != q:
                raise Outside("a chain is entered beside its link")
            inside: list[Raw] = []
            out = at
            while out != p:
                operator, out = through(at if not inside else partner[out])
                inside.append(operator)
                if out != p and owner.get(partner.get(out, end).node_id) != found:
                    raise Outside("a chain is left beside its link")
            parts.append((inside[::-1], *_linear(box.multiplicity.to_sympy(), index)))
        if out == end:
            break
        if out not in partner:
            raise Outside("the wire does not end at the output")
        at = partner[out]
    if len(seen) != len(diagram.nodes):
        raise Outside("a part of a side is not on the wire from its input to its output")
    scalar = diagram.scalar.to_sympy()
    zero = {x: sp.Integer(0) for x in scalar.free_symbols if str(x) == index}
    ratio = shift_ratio(diagram, index, 1)
    return _Word(parts[::-1], _powers_of(scalar.xreplace(zero), dim), _powers_of(ratio, dim))


# -- the pair -------------------------------------------------------------------------------


@dataclass(frozen=True)
class Side:
    """``c0 P^n c1 Q^n c2``, ``c0`` holding the scalar at ``n = 0`` and ``P`` its ratio."""

    c0: Operator
    p: Operator
    c1: Operator
    q: Operator
    c2: Operator

    def at(self, middle: Operator) -> Operator:
        """The side with ``P^n c1 Q^n = middle``."""
        return self.c0 * middle * self.c2


@dataclass(frozen=True)
class Line:
    """A pair read over the count ``index`` and the dimension ``dim``."""

    index: str
    dim: str
    left: Side
    right: Side
    labels: tuple[int, ...]
    steps: int

    @property
    def exact_above(self) -> int:
        """The largest difference of two labels: above it no two of them agree mod ``d``."""
        return self.labels[-1] - self.labels[0] if self.labels else 0


def line(left: Diagram, right: Diagram) -> Line:
    """The pair as a :class:`Line`; :class:`Outside` names what is not read."""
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
    try:
        words = [_word(d, index, dim) for d in (left, right)]
        return _line(index, dim, words)
    except (LaurentError, PeriodicError) as exc:
        raise Outside(str(exc)) from exc


def _line(index: str, dim: sp.Expr, words: list[_Word]) -> Line:
    raws = [r for w in words for x in w.parts for r in (x[0] if isinstance(x, tuple) else [x])]
    terms = [t for r in raws for group in r.values() for t in group]
    terms += [t for w in words for group in (w.start, w.ratio) for t in group]
    splits: list[Split] = [(Fraction(0), parts) for _c, parts in terms]
    splits += [(Fraction(0), {W: Fraction(1)}), (Fraction(0), {S: Fraction(1)})]
    ring = common_ring([c for c, _parts in terms], splits, 1)
    if any(str(dim) in parts or index in parts for _c, parts in terms):
        raise Outside("a phase reads the dimension or the count")
    labels = {x[0][0] for r in raws for x in r if isinstance(x, tuple)}
    if any(1 in r for r in raws):
        labels |= {-a for a in labels}
    sides, sizes = zip(*(_side(ring, w) for w in words), strict=True)
    if sum(sizes) > MAX_STEPS:
        raise OverLimit(f"the bases have {sum(sizes)} elements (limit {MAX_STEPS})")
    return Line(index, str(dim), sides[0], sides[1], tuple(sorted(labels)), sum(sizes))


def _side(ring: LaurentRing, word: _Word) -> tuple[Side, int]:
    """The side of ``word`` and the size of a basis that holds its middle at every count."""

    def operator(raw: Raw) -> Operator:
        found = {k: element(ring, v) for k, v in raw.items()}
        return Operator(ring, {k: v for k, v in found.items() if v.terms})

    def product(raws: Iterable[Raw]) -> Operator:
        out = Operator(ring, {0: ring.one})
        for raw in raws:
            out = out * operator(raw)
        return out

    outer = [product(())]
    chains: list[Operator] = []
    for part in word.parts:
        if not isinstance(part, tuple):
            outer[-1] = outer[-1] * operator(part)
            continue
        inside, a, b = part
        copy = product(inside)
        chains.append(product(()))
        for _ in range(a):
            chains[-1] = chains[-1] * copy
        outer.append(product(()))
        for _ in range(b):
            outer[-1] = outer[-1] * copy
    if len(chains) > 2:
        raise Outside("a side holds more than two chains")
    while len(chains) < 2:
        chains.append(product(()))
        outer.append(product(()))
    c0 = outer[0].scaled(element(ring, word.start))
    p = chains[0].scaled(element(ring, word.ratio))
    side = Side(c0, p, outer[1], chains[1], outer[2])
    return side, len(_closure(side))


def _closure(side: Side) -> set[Item]:
    """The basis elements that ``c1`` reaches under ``y -> P y Q``."""
    found = set(side.c1.terms)
    fresh = set(found)
    while fresh:
        step: set[Item] = set()
        for item in fresh:
            unit = Operator(side.p.ring, {item: side.p.ring.one})
            step |= _support(side.p, unit, side.q)
        fresh = step - found
        found |= fresh
    return found


def _support(p: Operator, y: Operator, q: Operator) -> set[Item]:
    """The basis elements that occur in some product of terms of ``p``, ``y`` and ``q``."""
    out: set[Item] = set()
    for a in p.terms:
        for c in q.terms:
            one = p.ring.one
            out |= set((Operator(p.ring, {a: one}) * y * Operator(p.ring, {c: one})).terms)
    return out


def first_difference(pair: Line) -> int | None:
    """The least count at which the sides differ as formal combinations, None when they agree at
    ``steps`` counts."""
    left, right = pair.left.c1, pair.right.c1
    for n in range(pair.steps):
        if pair.left.at(left).terms != pair.right.at(right).terms:
            return n
        left = pair.left.p * left * pair.left.q
        right = pair.right.p * right * pair.right.q
    return None
