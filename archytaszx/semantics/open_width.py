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
(:attr:`Pair.steps`) agree at every count. At a smaller ``d``
(:meth:`Line.small`) the labels are read mod ``d`` (:meth:`Line.near`); where the sides then
differ as operators, the nodes are ``d x d`` matrices with numbers for ``w`` and ``s``
(:class:`Matrix`) and the ``|x><y|`` the basis.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Any, Self

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp
from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Split,
    Terms,
    _product,
    common_ring,
    scalar_terms,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.bangbox import free_mult_symbols, index_symbols
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, Node, NodeId, PortRef
from archytaszx.semantics.bounded_width import Outside, OverLimit, element
from archytaszx.semantics.periodic import PeriodicError, shift_ratio
from archytaszx.semantics.recurrence import Vector, recurrence

MAX_STEPS = 128
"""The most counts compared."""

MAX_TERMS = 1 << 13
"""The most terms in the symbols that the coefficients of the two sides may have at one count."""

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
    """A combination of ``F^k`` and ``|u><v|`` without zero coefficients, the labels below ``mod``
    unless it is 0."""

    ring: LaurentRing
    terms: Mapping[Any, Laurent]
    mod: int = 0

    def made(self, terms: Mapping[Any, Laurent]) -> Self:
        """The combination ``terms`` of the same basis."""
        return replace(self, terms={k: v for k, v in terms.items() if v.terms})

    def _turned(self, k: int, u: Vec) -> Vec:
        """``F^k u``."""
        a, f = _turn(k, u)
        return (a % self.mod if self.mod else a), f

    def _inner(self, u: Vec, v: Vec) -> Laurent:
        """``<u|v>``."""
        (a, f), (b, g) = u, v
        if f == g:
            return self.ring.one if a == b else self.ring.zero
        power = Fraction(a * b if g else -a * b)
        return self.ring.root(Fraction(0), {W: power, S: Fraction(1)})

    def __mul__(self, other: Self) -> Self:
        out: dict[Item, Laurent] = {}
        for x, c in self.terms.items():
            for y, e in other.terms.items():
                value = c * e
                item: Item
                if isinstance(x, int):
                    item = (x + y) % 4 if isinstance(y, int) else (self._turned(x, y[0]), y[1])
                elif isinstance(y, int):
                    item = (x[0], self._turned(-y, x[1]))
                else:
                    item = (x[0], y[1])
                    value = value * self._inner(x[1], y[0])
                out[item] = out.get(item, self.ring.zero) + value
        return self.made(out)

    def scaled(self, factor: Laurent) -> Self:
        """``factor`` times this operator."""
        return self.made({k: v * factor for k, v in self.terms.items()})


@dataclass(frozen=True)
class Matrix(Operator):
    """A matrix as a combination of the ``|x><y|``, keyed ``(x, y)``."""

    def __mul__(self, other: Self) -> Self:
        rows: dict[int, list[tuple[int, Laurent]]] = {}
        for (x, y), c in other.terms.items():
            rows.setdefault(x, []).append((y, c))
        out: dict[tuple[int, int], Laurent] = {}
        for (x, z), c in self.terms.items():
            for y, e in rows.get(z, ()):
                out[x, y] = out.get((x, y), self.ring.zero) + c * e
        return self.made(out)


def _fourier(d: int, k: int) -> dict[tuple[int, int], Terms]:
    """The entries of ``F^k`` at dimension ``d``."""
    k %= 4
    if k % 2 == 0:
        return {((-x if k else x) % d, x): ONE for x in range(d)}
    s = scalar_terms(1 / sp.sqrt(d))
    sign = 1 if k == 1 else -1
    return {
        (x, y): _product(s, [(Cyclo.root(Fraction(sign * x * y, d) % 1), {})])
        for x in range(d)
        for y in range(d)
    }


def _entries(d: int, raw: Raw) -> dict[tuple[int, int], Terms]:
    """``raw`` as a matrix at dimension ``d``."""
    out: dict[tuple[int, int], Terms] = {}

    def add(key: tuple[int, int], value: Terms) -> None:
        out[key] = out.get(key, []) + value

    for item, c in raw.items():
        if isinstance(item, int):
            for key, value in _fourier(d, item).items():
                add(key, _product(c, value))
            continue
        (a, f), (b, g) = item
        ket, bra = _fourier(d, f), _fourier(d, -g)
        for x in range(d):
            for y in range(d):
                if (x, a % d) in ket and (b % d, y) in bra:
                    add((x, y), _product(c, _product(ket[x, a % d], bra[b % d, y])))
    return out


# -- reading --------------------------------------------------------------------------------


@dataclass(frozen=True)
class _Word:
    """A side before its ring is known: ``parts`` its node operators in order from the output to
    the input, a chain's as one list with its box's copies ``a n + b``, and ``names`` its nodes."""

    parts: list[Raw | tuple[list[Raw], int, int]]
    start: Terms
    ratio: Terms
    names: list[list[NodeId]]

    def nodes(self) -> list[Raw]:
        """The node operators."""
        return [r for x in self.parts for r in (x[0] if isinstance(x, tuple) else [x])]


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


def powers_of(expr: sp.Expr, dim: sp.Expr) -> Terms:
    """The scalar ``expr`` with the powers of ``dim`` as powers of ``s``."""
    out: Terms = []
    for term in sp.Add.make_args(sp.expand(powsimp(expr), power_base=True)):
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
    trail: list[list[NodeId]] = []
    at, end = diagram.boundary_inputs[0], diagram.boundary_outputs[0]
    while True:
        found = owner.get(at.node_id)
        if found is None:
            operator, out = through(at)
            parts.append(operator)
            trail.append([at.node_id])
        else:
            box = diagram.bang_boxes[found]
            ((p, q),) = box.links
            if at != q:
                raise Outside("a chain is entered beside its link")
            inside: list[Raw] = []
            trail.append([])
            out = at
            while out != p:
                into = at if not inside else partner[out]
                trail[-1].insert(0, into.node_id)
                operator, out = through(into)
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
    start = powers_of(scalar.xreplace(zero), dim)
    return _Word(parts[::-1], start, powers_of(ratio, dim), trail[::-1])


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
class Pair:
    """Two sides over one basis, equal at every count when they are at the first ``steps``."""

    left: Side
    right: Side
    bases: tuple[tuple[Any, ...], tuple[Any, ...]]

    @property
    def steps(self) -> int:
        """The elements of both bases."""
        return sum(map(len, self.bases))

    def size(self, steps: int) -> int:
        """The terms of the coefficients of both sides' ``P^n c1 Q^n`` for ``n <= steps``."""
        out = 0
        for side in (self.left, self.right):
            y = side.c1
            for n in range(steps + 1):
                out += sum(len(c.terms) for c in y.terms.values())
                if n < steps:
                    y = side.p * y * side.q
        return out

    def recurrence(self) -> list[Laurent] | None:
        """``c`` with ``v_r = sum c_i v_i`` for the pairs ``v_n`` of both sides' ``P^n c1 Q^n``."""
        sides = (self.left, self.right)

        def step(v: Vector) -> Vector:
            out: Vector = {}
            for t, side in enumerate(sides):
                part = {k: c for (u, k), c in v.items() if u == t}
                y = side.p * side.p.made(part) * side.q
                out |= {(t, k): c for k, c in y.terms.items()}
            return out

        start: Vector = {(t, k): c for t, x in enumerate(sides) for k, c in x.c1.terms.items()}
        return recurrence(self.left.p.ring, step, start, self.steps)


@dataclass(frozen=True)
class Line:
    """A pair read over the count ``index`` and the dimension ``dim``: ``above`` holds at every
    dimension above :attr:`exact_above`."""

    index: str
    dim: str
    labels: tuple[int, ...]
    floor: int
    above: Pair
    words: tuple[_Word, _Word]

    @property
    def exact_above(self) -> int:
        """The largest difference of two labels: above it no two of them agree mod ``d``."""
        return self.labels[-1] - self.labels[0] if self.labels else 0

    @property
    def open_from(self) -> int:
        """The least dimension that ``above`` covers."""
        return max(self.floor, self.exact_above + 1)

    @property
    def small(self) -> range:
        """The dimensions from the least that the phases allow up to :attr:`exact_above`."""
        return range(self.floor, self.exact_above + 1)

    def near(self, d: int) -> Pair:
        """The pair as operators at dimension ``d``, labels that agree mod ``d`` as one."""
        if d < self.floor:
            raise Outside(f"the phases need {self.dim} >= {self.floor}")
        ring = self.above.left.p.ring

        def make(raw: Raw) -> Operator:
            return Operator(ring, _elements(ring, raw), d)

        return _pair(ring, self.words, make)

    def equal_at(self, d: int) -> Pair | None:
        """The operators, or else the matrices, by which the sides are equal at dimension ``d``
        and every count; None when they differ."""
        try:
            pair = self.near(d)
            if first_difference(pair) is None:
                return pair
        except OverLimit:
            pass
        pair = self.at(d)
        return pair if first_difference(pair) is None else None

    def at(self, d: int) -> Pair:
        """The pair as matrices at dimension ``d``."""
        if d < self.floor:
            raise Outside(f"the phases need {self.dim} >= {self.floor}")
        if 2 * d * d > MAX_STEPS:
            raise OverLimit(f"matrices at {self.dim} = {d} (limit {MAX_STEPS} steps)")
        return self.matrices(d, [_word_at(w, d) for w in self.words])

    def matrices(self, d: int, words: Sequence[_Word]) -> Pair:
        """``words`` as matrices at dimension ``d``, the powers of ``s`` in their scalars kept."""
        order = math.lcm(d, *(c.n for c, _parts in scalar_terms(1 / sp.sqrt(d))))
        ring = _ring_of(words, order=order)

        def make(raw: Raw) -> Matrix:
            return Matrix(ring, _elements(ring, _entries(d, raw)))

        return _pair(ring, words, make)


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
    raws = [r for w in words for r in w.nodes()]
    ring = _ring_of(words, [{W: Fraction(1)}, {S: Fraction(1)}])
    if {str(dim), index} & set(ring.names):
        raise Outside("a phase reads the dimension or the count")
    named = {x[0][0] for r in raws for x in r if isinstance(x, tuple)}
    labels = named | {-a for a in named} if any(1 in r for r in raws) else named

    def make(raw: Raw) -> Operator:
        return Operator(ring, _elements(ring, raw))

    above = _pair(ring, words, make)
    floor = max(named, default=0) + 1
    return Line(index, str(dim), tuple(sorted(labels)), floor, above, (words[0], words[1]))


def _ring_of(
    words: Sequence[_Word], more: Sequence[Mapping[str, Fraction]] = (), order: int = 1
) -> LaurentRing:
    """The ring that holds the coefficients of ``words``, the exponentials of ``more`` and the
    roots of unity of ``order``."""
    terms = [t for w in words for r in w.nodes() for group in r.values() for t in group]
    terms += [t for w in words for group in (w.start, w.ratio) for t in group]
    splits: list[Split] = [(Fraction(0), parts) for _c, parts in terms]
    splits += [(Fraction(0), dict(parts)) for parts in more]
    return common_ring([c for c, _parts in terms], splits, order)


def _elements(ring: LaurentRing, raw: Mapping[Any, Terms]) -> dict[Any, Laurent]:
    """The nonzero coefficients of ``raw`` in ``ring``."""
    found = {k: element(ring, v) for k, v in raw.items()}
    return {k: v for k, v in found.items() if v.terms}


def _pair(ring: LaurentRing, words: Sequence[_Word], make: Callable[[Raw], Operator]) -> Pair:
    left, right = (_side(ring, w, make) for w in words)
    pair = Pair(left, right, (_closure(left), _closure(right)))
    if pair.steps > MAX_STEPS:
        raise OverLimit(f"the bases have {pair.steps} elements (limit {MAX_STEPS})")
    return pair


def _word_at(word: _Word, d: int) -> _Word:
    """``word`` with the powers of ``s`` as numbers at dimension ``d``."""

    def fixed(terms: Terms) -> Terms:
        out: Terms = []
        for c, parts in terms:
            number = scalar_terms(sp.Integer(d) ** (-sp.Rational(parts.get(S, Fraction(0))) / 2))
            rest = {x: q for x, q in parts.items() if x != S}
            out += _product([(c, rest)], number)
        return out

    return replace(word, start=fixed(word.start), ratio=fixed(word.ratio))


def _side(ring: LaurentRing, word: _Word, make: Callable[[Raw], Operator]) -> Side:
    """The side of ``word``."""

    def product(raws: Iterable[Raw]) -> Operator:
        out = make({0: ONE})
        for raw in raws:
            out = out * make(raw)
        return out

    outer = [product(())]
    chains: list[Operator] = []
    for part in word.parts:
        if not isinstance(part, tuple):
            outer[-1] = outer[-1] * make(part)
            continue
        inside, a, b = part
        copy = product(inside)
        extra, many = product(()), product(())
        for _ in range(a):
            many = many * copy
        for _ in range(b):
            extra = extra * copy
        if chains:
            outer[-1] = outer[-1] * extra
            extra = product(())
        chains.append(many)
        outer.append(extra)
    if len(chains) > 2:
        raise Outside("a side holds more than two chains")
    while len(chains) < 2:
        chains.append(product(()))
        outer.append(product(()))
    c0 = outer[0].scaled(element(ring, word.start))
    p = chains[0].scaled(element(ring, word.ratio))
    return Side(c0, p, outer[1], chains[1], outer[2])


def _closure(side: Side) -> tuple[Any, ...]:
    """The basis elements that ``c1`` reaches under ``y -> P y Q``."""
    found: set[Any] = set(side.c1.terms)
    fresh = set(found)
    while fresh:
        step: set[Any] = set()
        for item in fresh:
            unit = side.p.made({item: side.p.ring.one})
            step |= _support(side.p, unit, side.q)
        fresh = step - found
        found |= fresh
    return tuple(sorted(found, key=repr))


def _support(p: Operator, y: Operator, q: Operator) -> set[Any]:
    """The basis elements that occur in some product of terms of ``p``, ``y`` and ``q``."""
    out: set[Any] = set()
    for a in p.terms:
        for c in q.terms:
            one = p.ring.one
            out |= set((p.made({a: one}) * y * p.made({c: one})).terms)
    return out


def holds(pair: Line) -> bool:
    """Whether the sides are equal at every count and every dimension from the least that the
    phases allow."""
    return first_difference(pair.above) is None and all(
        pair.equal_at(d) is not None for d in pair.small
    )


def least_dimension(pair: Line, further: int = 4) -> int | None:
    """The least dimension at which the sides differ at some count, among :attr:`Line.small` and
    the ``further`` next."""
    last = pair.open_from + further
    return next((d for d in range(pair.floor, last) if pair.equal_at(d) is None), None)


def first_difference(pair: Pair) -> int | None:
    """The least count at which the sides differ as combinations of the basis, None when they
    agree at ``steps`` counts; :class:`OverLimit` when the coefficients grow too large."""
    left, right = pair.left.c1, pair.right.c1
    for n in range(pair.steps):
        if pair.left.at(left).terms != pair.right.at(right).terms:
            return n
        size = sum(len(c.terms) for side in (left, right) for c in side.terms.values())
        if size > MAX_TERMS:
            raise OverLimit(f"the coefficients have {size} terms at {n} copies (limit {MAX_TERMS})")
        left = pair.left.p * left * pair.left.q
        right = pair.right.p * right * pair.right.q
    return None
