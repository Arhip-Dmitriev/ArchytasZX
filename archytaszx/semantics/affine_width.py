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

"""Families over one count and one symbolic dimension ``d`` whose copies are integer
linear maps of basis labels: Z and X spiders without phases and Fourier boxes.

The nodes of a copy, its inner wires summed, are a power of ``s = 1/sqrt(d)`` where integer rows
vanish mod ``d`` (:class:`Form`). A copy is read as ``c = M a`` for its cuts ``a`` and ``c``, and
the outside as ``a = E c + B x`` and ``G c + H x = 0`` for the open legs ``x``. With ``N`` a power
of ``M`` and ``E N E = 0`` the side is that power of ``s`` where ``(G (N + N E N) B + H) x = 0``.
The two matrices of the sides, equal over the integers at as many counts as a recurrence of the
powers has terms, are equal at every count, so the sides are equal at every ``d``."""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.laurent import Laurent, LaurentError, LaurentRing, common_ring
from archytaszx.diagram.graph import Diagram, Node
from archytaszx.semantics.bounded_width import Outside, OverLimit, element
from archytaszx.semantics.open_width import MAX_STEPS, S, W
from archytaszx.semantics.pattern_width import Part, Shape, read_pair, read_side
from archytaszx.semantics.periodic import PeriodicError

Row = list[int]
Rows = list[Row]
Legs = tuple[str, int, list[int]]
"""A node: its kind, its number of outputs, and the places of its outputs and then its inputs."""

MAX_ENTRY = 10**60
"""The largest number in a power of a copy."""


@dataclass(frozen=True)
class Form:
    """``s^power`` where ``rows`` vanish mod ``d``, times ``e^(2 pi i f g / d)`` per pair."""

    power: int
    rows: Rows
    pairs: list[tuple[Row, Row]]

    def tidy(self) -> Form:
        """The form without zero rows and pairs."""
        pairs = [(f, g) for f, g in self.pairs if any(f) and any(g)]
        return Form(self.power, [r for r in self.rows if any(r)], pairs)

    def without_first(self) -> Form:
        """The form summed over its first label."""
        pivot = next((r for r in self.rows if r[0] in (1, -1)), None)
        if pivot is not None:
            sign, rest = pivot[0], pivot[1:]

            def put(t: Row) -> Row:
                return [y - t[0] * sign * x for x, y in zip(rest, t[1:], strict=True)]

            pairs = [(put(f), put(g)) for f, g in self.pairs]
            return Form(self.power, [put(r) for r in self.rows], pairs)
        if any(r[0] for r in self.rows) or any(f[0] * g[0] for f, g in self.pairs):
            raise Outside("a wire is not summed by integer rows")
        total = [0] * (
            len(self.rows[0]) if self.rows else len(self.pairs[0][0]) if self.pairs else 1
        )
        for f, g in self.pairs:
            total = [t + f[0] * y + g[0] * x for t, x, y in zip(total, f, g, strict=True)]
        rows = [total[1:], *(r[1:] for r in self.rows)]
        return Form(self.power - 2, rows, [(f[1:], g[1:]) for f, g in self.pairs])


def form(nodes: Iterable[Legs], inner: int, width: int) -> Form:
    """The product of ``nodes`` over ``width`` places, the first ``inner`` summed."""
    power, rows, pairs = 0, [], []

    def unit(*signed: tuple[int, int]) -> Row:
        out = [0] * width
        for place, sign in signed:
            out[place] += sign
        return out

    for kind, outs, legs in nodes:
        if kind == "Z":
            power += 0 if legs else -2
            rows += [unit((y, 1), (legs[0], -1)) for y in legs[1:]]
        elif kind == "X":
            power += len(legs) - 2
            rows.append(unit(*((y, 1 if i < outs else -1) for i, y in enumerate(legs))))
        else:
            power += 1
            pairs.append((unit((legs[0], 1)), unit((legs[1], 1))))
    out = Form(power, rows, pairs)
    for _ in range(inner):
        out = out.tidy().without_first()
    return out.tidy()


# -- integer rows ----------------------------------------------------------------------------


def _minus(row: Row, k: int, other: Row) -> Row:
    return [x - k * y for x, y in zip(row, other, strict=True)]


def echelon(rows: Rows, columns: Sequence[int]) -> list[tuple[int, Row, Row]]:
    """A reduced echelon basis of the integer combinations of ``rows``, the leading columns in the
    order ``columns``: per row its leading column, itself, and its coefficients over ``rows``."""
    live = [(list(r), [int(i == j) for j in range(len(rows))]) for i, r in enumerate(rows)]
    out: list[tuple[int, Row, Row]] = []
    for c in columns:
        while len(some := [i for i, (r, _u) in enumerate(live) if r[c]]) > 1:
            least = min(some, key=lambda i: abs(live[i][0][c]))
            row, how = live[least]
            for i in some:
                if i != least:
                    k = live[i][0][c] // row[c]
                    live[i] = (_minus(live[i][0], k, row), _minus(live[i][1], k, how))
        if some:
            row, how = live.pop(some[0])
            if row[c] < 0:
                row, how = [-x for x in row], [-x for x in how]
            for i, (at, r, u) in enumerate(out):
                k = r[c] // row[c]
                out[i] = (at, _minus(r, k, row), _minus(u, k, how))
            out.append((c, row, how))
    return out


def _over(row: Row, basis: Sequence[tuple[int, Row, Row]]) -> Row:
    """The coefficients of ``row`` over an echelon basis."""
    out = []
    for c, r, _u in basis:
        out.append(row[c] // r[c])
        row = _minus(row, out[-1], r)
    assert not any(row)
    return out


def times(a: Rows, b: Rows) -> Rows:
    """The product of two matrices."""
    return [[sum(x * y[j] for x, y in zip(r, b, strict=True)) for j in range(_wide(b))] for r in a]


def _wide(b: Rows) -> int:
    return len(b[0]) if b else 0


def plus(a: Rows, b: Rows) -> Rows:
    """The sum of two matrices."""
    return [[x + y for x, y in zip(r, t, strict=True)] for r, t in zip(a, b, strict=True)]


@dataclass(frozen=True)
class Linear:
    """A side: the copies ``c = m a`` with ``s^power``, the outside ``a = e c + b x`` and
    ``g c + h x = 0`` with ``s^outer``; ``there`` and ``back`` turn the rows of the two forms into
    these and back, first for the copies, then for the outside."""

    power: int
    outer: int
    m: Rows
    e: Rows
    b: Rows
    g: Rows
    h: Rows
    there: tuple[Rows, Rows]
    back: tuple[Rows, Rows]

    @property
    def w(self) -> int:
        """The wires of the cut."""
        return len(self.m)

    def through(self, n: Rows) -> Rows:
        """``n + n e n``."""
        return plus(n, times(n, times(self.e, n)))

    def rows(self, n: Rows, count: int) -> Rows:
        """The rows on the open legs with ``n`` for the copies, padded to ``count``."""
        width = _wide(self.h)
        inner = times(self.g, times(self.through(n), self.b)) if self.w else []
        out = plus(inner, self.h) if self.w else [list(r) for r in self.h]
        return out + [[0] * width for _ in range(count - len(out))]


def linear(copy: Form, outside: Form, w: int, opened: int) -> Linear:
    """The matrices of a copy over its cuts of ``w`` wires and of the outside over the cuts and
    ``opened`` legs."""
    if copy.pairs or outside.pairs:
        raise Outside("the nodes leave a phase that reads the labels")
    first = echelon(copy.rows, [*range(w, 2 * w), *range(w)])
    if [(c, r[c]) for c, r, _u in first] != [(c, 1) for c in range(w, 2 * w)]:
        raise Outside("the labels after a copy are no integer map of those before it")
    last = echelon(outside.rows, [*range(w), *range(2 * w, 2 * w + opened), *range(w, 2 * w)])
    if [c for c, r, _u in last[:w] if r[c] == 1] != [*range(w)]:
        raise Outside("the labels before the copies are no integer map of the others")
    head, rest = last[:w], last[w:]
    return Linear(
        copy.power,
        outside.power,
        [[-x for x in r[:w]] for _c, r, _u in first],
        [[-x for x in r[w : 2 * w]] for _c, r, _u in head],
        [[-x for x in r[2 * w :]] for _c, r, _u in head],
        [r[w : 2 * w] for _c, r, _u in rest],
        [r[2 * w :] for _c, r, _u in rest],
        ([u for _c, _r, u in first], [u for _c, _r, u in last]),
        ([_over(r, first) for r in copy.rows], [_over(r, last) for r in outside.rows]),
    )


# -- the pair --------------------------------------------------------------------------------


@dataclass(frozen=True)
class Side:
    """A side with ``a n + b`` copies, its scalar at 0 and its ratio."""

    linear: Linear
    a: int
    b: int
    start: Laurent
    ratio: Laurent


@dataclass(frozen=True)
class Affine:
    """A pair over the count ``index`` at every dimension ``dim``. ``factor`` times the powers of
    the copies at ``len(terms)`` is their sum by ``terms`` at the counts before; ``differ`` says
    where the sides differ, empty when they are equal."""

    index: str
    dim: str
    left: Side
    right: Side
    factor: int
    terms: list[int]
    differ: str

    @property
    def rows(self) -> int:
        """The rows on the open legs that the check compares."""
        return max(len(x.linear.h) for x in (self.left, self.right))


def _legs(node: Node, dim: sp.Expr) -> tuple[tuple[str, int], int]:
    """The kind and number of outputs of ``node``, and its number of legs."""
    kind = node.generator_type.name
    outs, legs = len(node.outputs), len(node.outputs) + len(node.inputs)
    dims = [p.dim.to_sympy() for p in (*node.outputs, *node.inputs)]
    phase = node.phase
    if phase is not None:
        dims.append(phase.dim.to_sympy())
        if phase.is_weighted or getattr(phase, "rule", None) is not None or not phase.is_zero:
            raise Outside("a spider has phases")
    if kind not in ("Z", "X", "F") or (kind == "F" and (outs, legs) != (1, 2)) or not dims:
        raise Outside(f"a {kind} node with {legs} legs")
    if any(x != dim for x in dims):
        raise Outside("the wires have several dimensions")
    return (kind, outs), legs


def _placed(part: Part) -> Form:
    """The form of a part of a :class:`Shape`, its summed legs first."""
    nodes = [
        (kind, outs, [x + part.summed if x < part.kept else x - part.kept for x in legs])
        for (kind, outs), legs in part.nodes
    ]
    return form(nodes, part.summed, part.summed + part.kept)


def affine(left: Diagram, right: Diagram) -> Affine:
    """The pair as :class:`Affine`; :class:`Outside` names what is not read, :class:`OverLimit` a
    recurrence or a number above its limit."""
    index, dim = read_pair(left, right)
    try:
        shapes = [read_side(d, index, dim, _legs, ("Z", 1), boxless=True) for d in (left, right)]
        opened = len(left.boundary_outputs) + len(left.boundary_inputs)
        read = [linear(_placed(x.copy), _placed(x.outside), x.cut, opened) for x in shapes]
        ring = _ring(shapes)
        if {str(dim), index} & set(ring.names):
            raise Outside("a scalar reads the dimension or the count")
        sides = [
            Side(m, x.a, x.b, element(ring, x.start), element(ring, x.ratio))
            for m, x in zip(read, shapes, strict=True)
        ]
    except (LaurentError, PeriodicError) as exc:
        raise Outside(str(exc)) from exc
    return Affine(index, str(dim), sides[0], sides[1], *_compared(sides, index))


def _ring(shapes: Sequence[Shape]) -> LaurentRing:
    terms = [t for x in shapes for group in (x.start, x.ratio) for t in group]
    splits = [(Fraction(0), parts) for _c, parts in terms]
    splits += [(Fraction(0), {x: Fraction(1)}) for x in (W, S)]
    return common_ring([c for c, _parts in terms], splits, 1)


def _powers(m: Rows, k: int, n: Rows) -> Rows:
    for _ in range(k):
        n = times(n, m)
    return n


def _compared(sides: Sequence[Side], index: str) -> tuple[int, list[int], str]:
    """The recurrence of the powers of both copies, and where the sides differ."""
    runs = []
    for s in sides:
        w = s.linear.w
        runs.append(_powers(s.linear.m, s.b, [[int(i == j) for j in range(w)] for i in range(w)]))
    count = max(len(s.linear.h) for s in sides)
    seen: list[tuple[int, list[Fraction], list[Fraction]]] = []
    for n in range(MAX_STEPS + 1):
        state = [1]
        for s, run in zip(sides, runs, strict=True):
            again = times(run, times(s.linear.e, run))
            state += [x for r in (*run, *again) for x in r]
        if max(map(abs, state)) > MAX_ENTRY:
            raise OverLimit(f"the powers of a copy have entries above 10^60 at {n} copies")
        found = _dependent(seen, state)
        if found is not None:
            return *found, _scalars(sides, index)
        for s, run in zip(sides, runs, strict=True):
            if any(x for r in times(times(s.linear.e, run), s.linear.e) for x in r):
                raise Outside("more than two chains follow each other")
        one, two = (s.linear.rows(r, count) for s, r in zip(sides, runs, strict=True))
        if one != two:
            return 1, [], f"the maps of the labels differ at {index} = {n}"
        runs = [_powers(s.linear.m, s.a, r) for s, r in zip(sides, runs, strict=True)]
    raise OverLimit(f"the powers of the copies have no recurrence of {MAX_STEPS} terms")


def _dependent(
    seen: list[tuple[int, list[Fraction], list[Fraction]]], state: Sequence[int]
) -> tuple[int, list[int]] | None:
    """``(D, c)`` with ``D state = sum c_i state_i`` over the vectors before, else None with
    ``state`` taken into the echelon rows ``seen``."""
    row = [Fraction(x) for x in state]
    how = [Fraction(0)] * len(seen)
    for at, r, u in seen:
        k = row[at]
        if k:
            row = [x - k * y for x, y in zip(row, r, strict=True)]
            how = [x + k * y for x, y in zip(how, [*u, *[Fraction(0)] * len(how)], strict=False)]
    at = next((i for i, x in enumerate(row) if x), -1)
    if at < 0:
        factor = 1
        for x in how:
            factor = factor * x.denominator // sp.igcd(factor, x.denominator)
        return int(factor), [int(x * factor) for x in how]
    inv = 1 / row[at]
    seen.append((at, [x * inv for x in row], [*(-x * inv for x in how), inv]))
    return None


def _scalars(sides: Sequence[Side], index: str) -> str:
    """Where the scalars with their powers of ``s`` differ, empty when nowhere."""
    starts, ratios = [], []
    for s in sides:
        ring, m = s.start.ring, s.linear
        starts.append(s.start * ring.root(Fraction(0), {S: Fraction(m.outer + m.power * s.b)}))
        ratios.append(s.ratio * ring.root(Fraction(0), {S: Fraction(m.power * s.a)}))
    if starts[0] != starts[1]:
        return f"the scalars differ at {index} = 0"
    return "" if ratios[0] == ratios[1] else "the scalars differ by a factor per copy"


__all__ = ["Affine", "Form", "Linear", "Side", "affine", "form", "linear"]
