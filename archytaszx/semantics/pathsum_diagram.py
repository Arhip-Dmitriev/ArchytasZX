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

"""The path sum of a diagram whose every dimension is a concrete power of two, or of one odd
prime ``p`` (a :class:`~archytaszx.algebra.pathsum.QuditPathSum` over Z_p).

Each leg of dimension 2^k is k Boolean digits, value ``Sum_j 2^j x_j``. A Z spider identifies
the digits of all its legs and adds the multilinear interpolation of its phase table; an X
spider adds a fresh digit vector y with the phase ``y * (signed leg total) / 2^k`` and its
table over y; F adds ``x * z / 2^k``; B and S regroup digit vectors. Boundary digits are
variables 0, 1, ... in boundary order (outputs, then inputs), low digit first.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations, islice, product
from math import lcm
from typing import Any

import numpy as np

from archytaszx.algebra.pathsum import (
    SQRT2,
    Canon,
    Cyclo,
    F2Poly,
    ModPoly,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    QuditCanon,
    QuditPathSum,
    Surd,
    _sqrt_integer,
    canonical,
    canonical_qudit,
    constant,
    difference_point,
    difference_point_qudit,
    entry_enumerated,
    entry_enumerated_qudit,
    exact,
    f2_add,
    f2_substitute,
    f2_sum,
    pair_limit,
    parity_difference,
    reduce,
    reduce_qudit,
    residual_form,
    sqrt_prime,
    with_sqrt2,
    zero_indicators,
)
from archytaszx.diagram.bangbox import expand_concrete_boxes
from archytaszx.diagram.generators import (
    DIM_BINDER,
    DIM_SPLITTER,
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
)
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.semantics.pathsum_mixed import is_mixed, mixed_sum

_Item = tuple[object, ...]


class _Union:
    """Union-find over hashable items."""

    def __init__(self) -> None:
        self.parent: dict[_Item, _Item] = {}

    def find(self, x: _Item) -> _Item:
        self.parent.setdefault(x, x)
        root = x
        while self.parent[root] != root:
            root = self.parent[root]
        while self.parent[x] != root:
            self.parent[x], x = root, self.parent[x]
        return root

    def union(self, a: _Item, b: _Item) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            if repr(rb) < repr(ra):
                ra, rb = rb, ra
            self.parent[rb] = ra


def _power_of(d: int, base: int) -> int | None:
    """The k with ``d = base^k``, or None."""
    k = 0
    while d > 1 and d % base == 0:
        d //= base
        k += 1
    return k if d == 1 else None


def _bits(diagram: Diagram, ref: PortRef, base: int = 2) -> int:
    """The number of base-``base`` digits of one port; raises unless its dimension is a
    concrete power of ``base``."""
    node = diagram.nodes[ref.node_id]
    dim = node.legs(ref.direction)[ref.index].dim
    if not dim.is_concrete:
        raise PathSumUnsupported(f"node {ref.node_id!r} has a symbolic dimension {dim}")
    k = _power_of(dim.to_int(), base)
    if k is None:
        raise PathSumUnsupported(
            f"node {ref.node_id!r} has dimension {dim.to_int()}, not a power of {base}"
        )
    return k


def _is_prime(n: int) -> bool:
    return n > 1 and all(n % q for q in range(2, int(n**0.5) + 1))


def diagram_base(diagram: Diagram) -> int:
    """2 when every leg dimension is a power of two, else the odd prime p every leg dimension
    is a power of; raises :class:`PathSumUnsupported` otherwise."""
    dims = set()
    for node_id in sorted(diagram.nodes):
        node = diagram.nodes[node_id]
        for ref, _sign in _legs(node_id, node):
            dim = node.legs(ref.direction)[ref.index].dim
            if not dim.is_concrete:
                raise PathSumUnsupported(f"node {node_id!r} has a symbolic dimension {dim}")
            dims.add(dim.to_int())
        if not _legs(node_id, node) and node.phase is not None and node.phase.dim.is_concrete:
            dims.add(node.phase.dim.to_int())
    big = sorted(d for d in dims if d > 1)
    if not big or all(_power_of(d, 2) is not None for d in big):
        return 2
    p = next(q for q in range(2, big[0] + 1) if big[0] % q == 0)
    if p == 2 or not _is_prime(p) or any(_power_of(d, p) is None for d in big):
        raise PathSumUnsupported(
            f"leg dimensions {big} are neither powers of two nor powers of one odd prime"
        )
    return p


def _legs(node_id: NodeId, node: Node) -> list[tuple[PortRef, int]]:
    """Every leg of a node with its sign: outputs +1, inputs -1."""
    return [
        (PortRef(node_id, direction, position), sign)
        for direction, sign in ((Direction.OUTPUT, 1), (Direction.INPUT, -1))
        for position in range(len(node.legs(direction)))
    ]


def _turns_table(node_id: NodeId, node: Node, d: int) -> list[Fraction]:
    """The phase of each value 0 .. d-1 in turns; raises on a weighted or irrational phase."""
    phase = node.phase
    if phase is None:
        return [Fraction(0)] * d
    if phase.is_weighted:
        raise PathSumUnsupported(f"node {node_id!r} carries weights")
    zero = Fraction(0)
    out = [zero]
    stored = phase._entries if phase.stored_rule is None else None
    read: dict[int, Fraction] = {}
    for v in range(1, d):
        p = phase.get(v) if stored is None else stored.get(v)
        if p is None:
            out.append(zero)
            continue
        value = None if stored is None else read.get(id(p))
        if value is None:
            t = p.to_sympy_turns()
            if not t.is_Rational:
                raise PathSumUnsupported(f"node {node_id!r} has a phase {t} that is not rational")
            value = read[id(p)] = Fraction(int(t.p), int(t.q))
        out.append(value)
    return out


def _linear_rule(node: Node) -> Fraction | None:
    """The slope in turns of an unweighted phase rule linear in the index without entries of
    its own, else None."""
    import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

    from archytaszx.algebra.phase import INDEX

    vec = node.phase
    if vec is None or vec.is_weighted or vec.stored_rule is None or vec._entries:
        return None
    expr = sp.expand(vec.stored_rule.to_sympy_turns())
    slope = expr.coeff(INDEX, 1)
    if not slope.is_Rational or sp.expand(expr - slope * INDEX) != 0:
        return None
    return Fraction(int(slope.p), int(slope.q))


def _interpolate(
    phase: PhasePoly, digits: list[int], table: list[Fraction], times: int | None = None
) -> None:
    """Add the multilinear interpolation of ``table`` over ``digits`` (Moebius inversion),
    each term multiplied by the variable ``times`` when given."""
    k = len(digits)
    if not any(table):
        return
    extra = () if times is None else (times,)
    coeffs, den = _moebius(table[: 1 << k])
    masks = [int(m) for m in np.flatnonzero(coeffs % den)]
    for mask, subset in _subsets_in_order(masks, k):
        phase.add((*(digits[j] for j in subset), *extra), Fraction(int(coeffs[mask]), den))


def _subsets_in_order(masks: list[int], k: int) -> list[tuple[int, list[int]]]:
    """Each mask over k digits with its digit list, by size, then lexicographically (the order
    of ``combinations(range(k), size)`` for size 0 .. k)."""
    pairs = [(mask, [j for j in range(k) if mask >> j & 1]) for mask in masks]
    pairs.sort(key=lambda p: (len(p[1]), p[1]))
    return pairs


def _moebius(table: list[Fraction]) -> tuple[Any, int]:
    """The subset Moebius transform of ``table`` (length 2^k) as an integer array over one common
    denominator: entry ``S`` is ``den * Sum_{T <= S} (-1)^|S - T| table[T]``."""
    n, h = len(table), 1
    den = lcm(*{t.denominator for t in table})
    top = max(abs(t.numerator) // t.denominator for t in table) + 1
    small = top * den * n < 1 << 62
    c = np.fromiter(
        (t.numerator * (den // t.denominator) for t in table), np.int64 if small else object, n
    )
    while h < n:
        view = c.reshape(-1, 2, h)
        view[:, 1] -= view[:, 0]
        h <<= 1
    return c, den


def _phase_terms(phase: PhasePoly, digits: list[int], node_id: NodeId, node: Node) -> None:
    """:func:`_interpolate` of the node's phase table over ``digits``; a vector without a rule
    whose entries span fewer supersets than the table has values is read from its entries, each
    entry t at the digit set T adding (-1)^(|S|-|T|) t to every S above T, in the same order; a
    linear rule adds its slope times 2^j at digit j, a node without phase nothing."""
    k = len(digits)
    vec = node.phase
    slope = _linear_rule(node)
    if slope is not None:
        for j, x in enumerate(digits):
            if slope * (1 << j) % 1:
                phase.add((x,), slope * (1 << j))
        return
    if vec is None:
        return
    if vec.stored_rule is not None:
        _interpolate(phase, digits, _turns_table(node_id, node, 1 << k))
        return
    if any(v >= 1 << k for v in vec._entries):
        raise PathSumUnsupported(f"node {node_id!r} has a phase at a value its legs do not take")
    if sum(1 << (k - v.bit_count()) for v in vec._entries) >= 1 << k:
        _interpolate(phase, digits, _turns_table(node_id, node, 1 << k))
        return
    entries = vec.entries()
    coeff: dict[tuple[int, ...], Fraction] = {}
    for v, p in sorted(entries.items()):
        t = p.to_sympy_turns()
        if not t.is_Rational:
            raise PathSumUnsupported(f"node {node_id!r} has a phase {t} that is not rational")
        value = Fraction(int(t.p), int(t.q))
        low = [j for j in range(k) if v >> j & 1]
        free = [j for j in range(k) if not v >> j & 1]
        for size in range(len(free) + 1):
            for extra in combinations(free, size):
                key = tuple(sorted((*low, *extra)))
                coeff[key] = coeff.get(key, Fraction(0)) + (-1) ** size * value
    for key in sorted(coeff, key=lambda s: (len(s), s)):
        if coeff[key] % 1:
            phase.add(tuple(digits[j] for j in key), coeff[key])


def _f2_indicator(digits: list[int], table: list[int]) -> F2Poly:
    """The F_2 polynomial over ``digits`` with the 0/1 values ``table`` (Moebius mod 2), digits
    that are one variable included."""
    k = len(digits)
    c = [t & 1 for t in table[: 1 << k]]
    n, h = len(c), 1
    while h < n:
        for base in range(0, n, h << 1):
            lo, hi = base + h, base + (h << 1)
            c[lo:hi] = [a ^ b for a, b in zip(c[lo:hi], c[base:lo], strict=True)]
        h <<= 1
    return f2_sum(
        frozenset(digits[j] for j in range(k) if mask >> j & 1) for mask, v in enumerate(c) if v
    )


def _root_square(x: object) -> tuple[Fraction | None, Fraction | None]:
    """``|x|^2`` and ``arg(x)`` in turns modulo 1 when both are rational, else None for each
    that is not."""
    import sympy as sp

    value = with_sqrt2(*constant(x))
    if isinstance(value, Surd):
        return value.q**2 * value.r, value.t
    square = exact(sp.expand(sp.expand_complex(x * sp.conjugate(x))))
    turn = sp.arg(x) / (2 * sp.pi)
    turn = turn if turn.is_Rational else sp.nsimplify(turn)
    sq = Fraction(int(square.p), int(square.q)) if square.is_Rational else None
    tu = Fraction(int(turn.p), int(turn.q)) % 1 if turn.is_Rational else None
    return sq, tu if tu is not None and _has_argument(x, tu) else None


def _has_argument(x: object, turns: Fraction) -> bool:
    """Whether ``x exp(-2 pi i turns)`` is its own conjugate and positive."""
    turned = with_sqrt2(*constant(x)) * Cyclo.root(-turns)
    size = float(sum(abs(v) for v in turned.c.values()))
    return turned == turned.conj() and turned.to_complex().real > 1e-9 * size


def _weights(
    node_id: NodeId, node: Node, d: int, cyclotomic: bool = False
) -> tuple[list[Fraction], list[int], list[tuple[Cyclo, list[int]]], Fraction, int]:
    """A weighted table as turns, zero indicator, one (amplitude, indicator) per magnitude
    ratio other than 1 (sqrt(2) for ratio 2, else sqrt(r) by its Gauss sums, by increasing r)
    and base magnitude (a rational times sqrt(2)^power): each nonzero coefficient is a root of
    unity times the base times one amplitude; raises on an irrational squared ratio. With
    ``cyclotomic``, the base is the least magnitude of that form (1 without one) and a coefficient
    of irrational square is itself, over the base, an amplitude at no turn."""
    assert node.phase is not None
    others: dict[int, Cyclo] = {}
    turns: list[Fraction] = []
    zero: list[int] = []
    mags: list[tuple[Fraction, Fraction, int] | None] = []
    for v in range(d):
        c, k = constant(node.phase.coefficient(v).to_sympy())
        if c.is_zero:
            turns.append(Fraction(0))
            zero.append(1)
            mags.append(None)
            continue
        terms = [] if isinstance(c, Surd) else [(e, q) for e, q in c.c.items() if q]
        if len(terms) != 1:
            square, turn = _root_square(node.phase.coefficient(v).to_sympy())
            if square is None or turn is None:
                if cyclotomic:
                    turns.append(Fraction(0))
                    zero.append(0)
                    mags.append(None)
                    others[v] = with_sqrt2(c, k)
                    continue
                raise PathSumUnsupported(
                    f"node {node_id!r} has a weight {c} that is not a root times a real"
                )
            turns.append(turn)
            zero.append(0)
            mags.append((square, Fraction(-1), 0))
            continue
        ((e, q),) = terms
        turns.append((Fraction(e, c.n) + (Fraction(1, 2) if q < 0 else 0)) % 1)
        zero.append(0)
        mags.append((abs(q) ** 2 * Fraction(2) ** k, abs(q), k))
    present = [m for m in mags if m is not None]
    if not present and not others:
        raise PathSumUnsupported(f"node {node_id!r} has every weight zero")
    if cyclotomic:
        present = [m for m in present if m[1] > 0] or [(Fraction(1), Fraction(1), 0)]
    base = min(present, key=lambda m: m[0])
    if base[1] < 0:
        raise PathSumUnsupported(f"node {node_id!r} has a least weight of irrational magnitude")
    ratios = [Fraction(1) if m is None else m[0] / base[0] for m in mags]
    extra: list[tuple[Cyclo, list[int]]] = []
    for r in sorted(set(ratios) - {1}):
        if r == 2:
            amp = SQRT2
        else:
            root, k = _sqrt_integer(r.numerator * r.denominator)
            amp = with_sqrt2(root, k).scale(Fraction(1, r.denominator))
        extra.append((amp, [1 if x == r else 0 for x in ratios]))
    if others:
        unit = with_sqrt2(Cyclo.rational(base[1]), base[2]).inverse()
        seen: list[Cyclo] = []
        for c in others.values():
            if c not in seen:
                seen.append(c)
        extra += [(c * unit, [1 if others.get(v) == c else 0 for v in range(d)]) for c in seen]
    return turns, zero, extra, base[1], base[2]


def port_bits(diagram: Diagram, base: int = 2) -> list[int]:
    """The digit count of each boundary port, outputs then inputs."""
    return [
        _bits(diagram, ref, base) for ref in (*diagram.boundary_outputs, *diagram.boundary_inputs)
    ]


def from_diagram(
    diagram: Diagram,
    layout: dict[str, object] | None = None,
    w_nodes: bool = False,
    triangles: bool = False,
    cyclotomic: bool = False,
) -> PathSum | QuditPathSum:
    """The path sum of ``diagram`` (a :class:`QuditPathSum` at an odd prime base); raises
    :class:`PathSumUnsupported` naming the first node outside the class: a generator other than
    Z, X, F, B and S, a dimension that is symbolic or not a power of two or of one odd prime, an
    irrational phase, weights outside ``_weights``, or a symbolic bang box. ``layout``, when
    given, receives the diagram read (``diagram``, concrete boxes expanded), each port's digit
    variables (``digit``), each X spider's fresh digits (``fresh``) and each legless Z spider's
    digits (``zdigits``). With ``w_nodes``, a W node on dimension 2 adds the constraints: its
    input digit plus its output digits is 0, and each two output digits' product is 0 (on
    boundary variables once every pin is substituted); the first is pinned at its least path
    variable when it has one, each pin listed in ``wpins`` of ``layout``. With ``triangles``, a
    T or Ti on dimension 2 (output digit y, input digit x) is the amplitude 0 where y (1 + x),
    Ti also the phase x (1 + y) / 2. ``cyclotomic`` is passed to ``_weights``."""
    if diagram.bang_boxes:
        diagram = expand_concrete_boxes(diagram)
        if diagram.bang_boxes:
            raise PathSumUnsupported("a bang box with a symbolic multiplicity")
    allowed = {Z_SPIDER.name, X_SPIDER.name, FOURIER_BOX.name, DIM_BINDER.name, DIM_SPLITTER.name}
    if w_nodes:
        allowed.add(W_NODE.name)
    if triangles:
        allowed |= {TRIANGLE.name, TRIANGLE_INVERSE.name}
    for node_id in sorted(diagram.nodes):
        name = diagram.nodes[node_id].generator_type.name
        if name not in allowed:
            raise PathSumUnsupported(f"node {node_id!r} is a {name}")
    if is_mixed(diagram):
        if layout is not None:
            raise PathSumUnsupported("a layout of a diagram on dimensions 2, 3 and 6")
        return mixed_sum(diagram)
    base = diagram_base(diagram)
    uf = _Union()
    bits: dict[PortRef, int] = {}
    for node_id in sorted(diagram.nodes):
        node = diagram.nodes[node_id]
        for ref, _sign in _legs(node_id, node):
            bits[ref] = _bits(diagram, ref, base)
            for j in range(bits[ref]):
                uf.find(("p", ref.sort_key(), j))
    for wire in sorted(diagram.wires, key=lambda w: w.sort_key()):
        if bits[wire.a] != bits[wire.b]:
            raise PathSumUnsupported(
                f"a wire joins dimensions {base}^{bits[wire.a]}, {base}^{bits[wire.b]}"
            )
        for j in range(bits[wire.a]):
            uf.union(("p", wire.a.sort_key(), j), ("p", wire.b.sort_key(), j))
    for node_id in sorted(diagram.nodes):
        node = diagram.nodes[node_id]
        name = node.generator_type.name
        if name == Z_SPIDER.name:
            legs = _legs(node_id, node)
            k = bits[legs[0][0]] if legs else _phase_bits(node_id, node, base)
            for j in range(k):
                uf.find(("z", node_id, j))
            for ref, _sign in legs:
                for j in range(k):
                    uf.union(("p", ref.sort_key(), j), ("z", node_id, j))
        elif name in (DIM_BINDER.name, DIM_SPLITTER.name):
            whole_dir, part_dir = (
                (Direction.OUTPUT, Direction.INPUT)
                if name == DIM_BINDER.name
                else (Direction.INPUT, Direction.OUTPUT)
            )
            whole = PortRef(node_id, whole_dir, 0)
            high, low = PortRef(node_id, part_dir, 0), PortRef(node_id, part_dir, 1)
            q = bits[low]
            for j in range(q):
                uf.union(("p", whole.sort_key(), j), ("p", low.sort_key(), j))
            for j in range(bits[high]):
                uf.union(("p", whole.sort_key(), q + j), ("p", high.sort_key(), j))
    var_of: dict[_Item, int] = {}
    constraints = []
    same: list[tuple[int, int]] = []
    boundary: list[int] = []
    for ref in (*diagram.boundary_outputs, *diagram.boundary_inputs):
        for j in range(bits[ref]):
            v = len(boundary)
            boundary.append(v)
            root = uf.find(("p", ref.sort_key(), j))
            if root in var_of:
                constraints.append(frozenset({frozenset({var_of[root]}), frozenset({v})}))
                same.append((var_of[root], v))
            else:
                var_of[root] = v
    path: set[int] = set()
    roots = sorted({uf.find(x) for x in list(uf.parent)}, key=repr)
    for root in roots:
        if root not in var_of:
            var_of[root] = len(boundary) + len(path)
            path.add(var_of[root])
    counter = [len(boundary) + len(path)]

    def fresh() -> int:
        counter[0] += 1
        path.add(counter[0] - 1)
        return counter[0] - 1

    def digit(ref: PortRef, j: int) -> int:
        return var_of[uf.find(("p", ref.sort_key(), j))]

    fresh_of: dict[NodeId, list[int]] = {}
    if layout is not None:
        layout["diagram"] = diagram
        layout["digit"] = {ref: [digit(ref, j) for j in range(k)] for ref, k in bits.items()}
        layout["fresh"] = fresh_of
        layout["zdigits"] = {
            nid: [var_of[uf.find(("z", nid, j))] for j in range(_phase_bits(nid, n, base))]
            for nid, n in diagram.nodes.items()
            if n.generator_type.name == Z_SPIDER.name and not _legs(nid, n)
        }
    if base != 2:
        if any(n.generator_type.name == W_NODE.name for n in diagram.nodes.values()):
            raise PathSumUnsupported(f"a W node on dimensions {base}^k")
        tri = (TRIANGLE.name, TRIANGLE_INVERSE.name)
        if any(n.generator_type.name in tri for n in diagram.nodes.values()):
            raise PathSumUnsupported(f"a triangle on dimensions {base}^k")
        return _qudit_sum(diagram, base, bits, uf, var_of, boundary, path, same, fresh, digit)
    phase = PhasePoly()
    amps: list[tuple[Cyclo, F2Poly]] = []
    w_cons: list[tuple[F2Poly, list[F2Poly]]] = []
    c, s2 = constant(diagram.scalar.to_sympy())
    for node_id in sorted(diagram.nodes):
        node = diagram.nodes[node_id]
        name = node.generator_type.name
        legs = _legs(node_id, node)
        if name == Z_SPIDER.name:
            k = bits[legs[0][0]] if legs else _phase_bits(node_id, node)
            digits = [var_of[uf.find(("z", node_id, j))] for j in range(k)]
            if node.phase is None or not node.phase.is_weighted:
                _phase_terms(phase, digits, node_id, node)
                continue
            turns, zero, extra, mag, mag_k = _weights(node_id, node, 1 << k, cyclotomic)
            _interpolate(phase, digits, turns)
            c, s2 = c.scale(mag), s2 + mag_k
            if any(zero):
                amps.append((Cyclo.rational(0), _f2_indicator(digits, zero)))
            amps += [(a, _f2_indicator(digits, t)) for a, t in extra]
        elif name == X_SPIDER.name:
            k = bits[legs[0][0]] if legs else _phase_bits(node_id, node)
            ys = [fresh() for _ in range(k)]
            fresh_of[node_id] = ys
            for ref, sign in legs:
                for a in range(k):
                    for b in range(k - a):
                        phase.add((ys[a], digit(ref, b)), Fraction(sign * (1 << (a + b)), 1 << k))
            s2 -= k * len(legs)
            if node.phase is None or not node.phase.is_weighted:
                _phase_terms(phase, ys, node_id, node)
                continue
            turns, zero, extra, mag, mag_k = _weights(node_id, node, 1 << k, cyclotomic)
            _interpolate(phase, ys, turns)
            c, s2 = c.scale(mag), s2 + mag_k
            if any(zero):
                amps.append((Cyclo.rational(0), _f2_indicator(ys, zero)))
            amps += [(a, _f2_indicator(ys, t)) for a, t in extra]
        elif name == FOURIER_BOX.name:
            out, inp = PortRef(node_id, Direction.OUTPUT, 0), PortRef(node_id, Direction.INPUT, 0)
            k = bits[out]
            for a in range(k):
                for b in range(k - a):
                    phase.add((digit(out, a), digit(inp, b)), Fraction(1 << (a + b), 1 << k))
            s2 -= k
        elif name == W_NODE.name:
            refs = [ref for ref, _sign in legs]
            if any(bits[ref] != 1 for ref in refs):
                raise PathSumUnsupported(f"node {node_id!r} is a W on dimension 2^k, k != 1")
            outs = [digit(ref, 0) for ref in refs if ref.direction is Direction.OUTPUT]
            total: F2Poly = frozenset()
            for x in [digit(PortRef(node_id, Direction.INPUT, 0), 0), *outs]:
                total = f2_add(total, frozenset({frozenset({x})}))
            w_cons.append(
                (total, [frozenset({frozenset({a, b})}) for a, b in combinations(outs, 2)])
            )
        elif name in (TRIANGLE.name, TRIANGLE_INVERSE.name):
            out, inp = PortRef(node_id, Direction.OUTPUT, 0), PortRef(node_id, Direction.INPUT, 0)
            if bits[out] != 1:
                raise PathSumUnsupported(f"node {node_id!r} is a {name} on dimension 2^k, k != 1")
            y, x = digit(out, 0), digit(inp, 0)
            yx = f2_sum([frozenset({y}), frozenset({x, y})])
            amps.append((Cyclo.rational(0), yx))
            if name == TRIANGLE_INVERSE.name:
                phase.add((x,), Fraction(1, 2))
                phase.add((x, y), Fraction(1, 2))
    pins: list[tuple[int, F2Poly]] = []
    for total, pairs in w_cons:
        for v, value in pins:
            total = f2_substitute(total, v, value)
        free = sorted(x for m in total if len(m) == 1 for x in m if x in path)
        if free:
            v = free[0]
            value = f2_add(total, frozenset({frozenset({v})}))
            phase.substitute(v, value)
            constraints = [f2_substitute(con, v, value) for con in constraints]
            amps = [(amp, f2_substitute(f, v, value)) for amp, f in amps]
            path.discard(v)
            pins.append((v, value))
        elif total:
            constraints.append(total)
        for pair in pairs:
            for v, value in pins:
                pair = f2_substitute(pair, v, value)
            constraints.append(pair)
    if not cyclotomic and any(x in path for con in constraints for m in con for x in m):
        raise PathSumUnsupported("a W node's two outputs on path variables")
    if layout is not None:
        layout["wpins"] = pins
    return PathSum(tuple(boundary), path, phase, c, s2, constraints, [], amps)


def _phase_bits(node_id: NodeId, node: Node, base: int = 2) -> int:
    """The digit count of a legless spider, from its phase vector's dimension."""
    if node.phase is None:
        raise PathSumUnsupported(f"node {node_id!r} has no legs and no phase vector")
    dim = node.phase.dim
    k = _power_of(dim.to_int(), base) if dim.is_concrete else None
    if k is None:
        raise PathSumUnsupported(f"node {node_id!r} has dimension {dim}, not a power of {base}")
    return k


def _qudit_table(node_id: NodeId, node: Node, digits: list[int], p: int) -> ModPoly:
    """The F_p polynomial over base-p ``digits`` whose value is p times the phase table in
    turns (:func:`_newton`); raises when an entry is not a multiple of 1/p."""
    k = len(digits)
    values = []
    for t in _turns_table(node_id, node, p**k):
        a = t * p
        if a.denominator != 1:
            raise PathSumUnsupported(
                f"node {node_id!r} has a phase {t} that is not a multiple of 1/{p}"
            )
        values.append(int(a) % p)
    out = ModPoly(p)
    for exps, c in _newton(values, k, p):
        mono = tuple(sorted((x, e) for x, e in zip(digits, exps, strict=True) if e))
        out.add(mono, c)
    return out


def _newton(values: list[int], k: int, p: int) -> list[tuple[tuple[int, ...], int]]:
    """The monomials over k digits, exponents below p, of the F_p polynomial with ``values``
    at 0 .. p^k-1, lowest digit first: the forward differences along each digit until all are
    zero, the binomials expanded in powers."""
    table = np.array(values, dtype=np.int64).reshape((p,) * k)
    for axis in range(k):
        table = np.moveaxis(table, axis, 0)
        powers = np.zeros_like(table)
        basis = [1]
        rest = table
        for i in range(p):
            if not rest.any():
                break
            for e, b in enumerate(basis):
                if b:
                    powers[e] = (powers[e] + b * rest[0]) % p
            rest = (rest[1:] - rest[:-1]) % p
            if i + 1 < p:
                inv = pow(i + 1, -1, p)
                low = [-i * b for b in basis] + [0]
                basis = [(a + b) * inv % p for a, b in zip(low, [0, *basis], strict=True)]
        table = np.moveaxis(powers, 0, axis)
    found = [tuple(int(e) for e in reversed(at)) for at in np.argwhere(table)]
    return [(exps, int(table[tuple(reversed(exps))])) for exps in sorted(found, reverse=True)]


def _qudit_sum(
    diagram: Diagram,
    p: int,
    bits: dict[PortRef, int],
    uf: _Union,
    var_of: dict[_Item, int],
    boundary: list[int],
    path: set[int],
    same: list[tuple[int, int]],
    fresh: Callable[[], int],
    digit: Callable[[PortRef, int], int],
) -> QuditPathSum:
    """The phase, constant and constraints of an odd prime base: Z adds its interpolated
    table, X on dimension p adds ``y * (signed leg total) + table(y)`` and p^(-legs/2), F on
    dimension p adds ``x * z`` and p^(-1/2); X and F on p^k, k > 1, raise."""
    phase = ModPoly(p)
    atoms: list[tuple[ModPoly, tuple[Cyclo, ...]]] = []
    katoms: list[tuple[tuple[ModPoly, ...], tuple[Cyclo, ...]]] = []
    c, s2 = constant(diagram.scalar.to_sympy())
    if s2:
        c = with_sqrt2(c, s2)
    roots = 0
    for node_id in sorted(diagram.nodes):
        node = diagram.nodes[node_id]
        name = node.generator_type.name
        legs = _legs(node_id, node)
        if name == Z_SPIDER.name:
            k = bits[legs[0][0]] if legs else _phase_bits(node_id, node, p)
            digits = [var_of[uf.find(("z", node_id, j))] for j in range(k)]
            phase = phase + _qudit_part(node_id, node, digits, p, atoms, katoms)
        elif name in (X_SPIDER.name, FOURIER_BOX.name):
            k = bits[legs[0][0]] if legs else _phase_bits(node_id, node, p)
            if k != 1:
                raise PathSumUnsupported(f"node {node_id!r} is a {name} on dimension {p}^{k}")
            if name == FOURIER_BOX.name:
                out, inp = (
                    PortRef(node_id, Direction.OUTPUT, 0),
                    PortRef(node_id, Direction.INPUT, 0),
                )
                if digit(out, 0) == digit(inp, 0):
                    raise PathSumUnsupported(f"node {node_id!r} is an F on a self-loop")
                phase.add(tuple(sorted(((digit(out, 0), 1), (digit(inp, 0), 1)))), 1)
                roots += 1
                continue
            y = fresh()
            for ref, sign in legs:
                phase.add(
                    ((y, 1), (digit(ref, 0), 1))
                    if y < digit(ref, 0)
                    else (
                        (digit(ref, 0), 1),
                        (y, 1),
                    ),
                    sign,
                )
            phase = phase + _qudit_part(node_id, node, [y], p, atoms, katoms)
            roots += len(legs)
    c = c.scale(Fraction(1, p ** (roots // 2)))
    if roots % 2:
        c = c * sqrt_prime(p).scale(Fraction(1, p))
    constraints = [ModPoly(p, {((a, 1),): 1, ((b, 1),): p - 1}) for a, b in same]
    return QuditPathSum(p, tuple(boundary), path, phase, c, constraints, [], atoms, katoms)


def _qudit_part(
    node_id: NodeId,
    node: Node,
    digits: list[int],
    p: int,
    atoms: list[tuple[ModPoly, tuple[Cyclo, ...]]],
    katoms: list[tuple[tuple[ModPoly, ...], tuple[Cyclo, ...]]],
) -> ModPoly:
    """A spider table as an F_p phase polynomial, or, on dimension p when its entries are not
    multiples of 1/p or carry weights, as an atom on its variable (its p coefficients)."""
    try:
        return _qudit_table(node_id, node, digits, p)
    except PathSumUnsupported:
        if node.phase is None:
            raise
    table = []
    for v in range(p ** len(digits)):
        cv, kv = constant(node.phase.coefficient(v).to_sympy())
        table.append(with_sqrt2(cv, kv))
    if len(digits) == 1:
        atoms.append((ModPoly(p, {((digits[0], 1),): 1}), tuple(table)))
    else:
        katoms.append((tuple(ModPoly(p, {((x, 1),): 1}) for x in digits), tuple(table)))
    return ModPoly(p)


def index_tuple(bits: Iterable[int], values: dict[int, int], base: int = 2) -> tuple[int, ...]:
    """Port values from a boundary digit assignment, ports in boundary order."""
    out: list[int] = []
    v = 0
    for k in bits:
        out.append(sum(values.get(v + j, 0) * base**j for j in range(k)))
        v += k
    return tuple(out)


@dataclass(frozen=True)
class PathSumComparison:
    """The path-sum rung's outcome: ``equal``, ``unequal`` with the differing boundary index
    and both entries, or ``unknown``, with a reason, and the parameter point it holds at."""

    status: str
    reason: str
    index: tuple[int, ...] | None = None
    left: Cyclo | None = None
    right: Cyclo | None = None
    point: tuple[tuple[str, int], ...] = ()
    residual_enum: bool = False


def _cuccaro_cells(left: Diagram, right: Diagram) -> int | None:
    from archytaszx.semantics.lean_pathsum import cuccaro_cells

    return cuccaro_cells(left, right)


def cuccaro_reason(cells: int) -> str:
    """The text of an equality read off the cuccaro adder's cells."""
    return (
        f"the left network is the cuccaro adder circuit on {cells} cells and the right one the "
        "two-register adder, equal by CuccInst.inst_lin"
    )


def compare_path_sums(
    left: Diagram, right: Diagram, max_residual_paths: int | None = None
) -> PathSumComparison:
    """Reduce both path sums and compare their canonical forms; with ``max_residual_paths``, two
    sums left with path variables are evaluated exactly at boundary points by
    :func:`_enumerate_residual` (binary) or :func:`_enumerate_residual_qudit` (Z_p), which only
    find an UNEQUAL; raises
    :class:`PathSumUnsupported` when either diagram is outside the class."""
    from archytaszx.semantics.pathsum_congruence import congruent

    base = 2 if is_mixed(left) else diagram_base(left)
    if (2 if is_mixed(right) else diagram_base(right)) != base:
        raise PathSumUnsupported("the two diagrams have different dimension bases")
    bits_l, bits_r = port_bits(left, base), port_bits(right, base)
    if bits_l != bits_r:
        raise PathSumUnsupported("the boundaries carry different layouts")
    if base != 2:
        return _compare_qudit(left, right, base, bits_l, max_residual_paths)
    cells = _cuccaro_cells(left, right)
    if cells is not None:
        return PathSumComparison("equal", cuccaro_reason(cells))
    raw_l, raw_r = from_diagram(left, triangles=True), from_diagram(right, triangles=True)
    assert isinstance(raw_l, PathSum) and isinstance(raw_r, PathSum)
    same = congruent(raw_l, raw_r)
    if same is not None:
        return PathSumComparison("equal", same)
    with zero_indicators(), pair_limit(raw_l, raw_r):
        ps_l, ps_r = reduce(raw_l), reduce(raw_r)
    canon_l, canon_r = canonical(ps_l, parity=True), canonical(ps_r, parity=True)
    if canon_l is None or canon_r is None:
        left_n = len(ps_l.path)
        right_n = len(ps_r.path)
        if not ps_l.is_zero and not ps_r.is_zero:
            res_l, res_r = residual_form(ps_l), residual_form(ps_r)
            if res_l is not None and res_r is not None and res_l.same(res_r):
                return PathSumComparison(
                    "equal",
                    f"path sums reduce to one residual form up to renaming of {left_n} path "
                    f"variable(s) ({len(ps_l.trace)} and {len(ps_r.trace)} rule steps)",
                )
            if (
                res_l is not None
                and res_r is not None
                and replace(res_l, const=res_r.const).same(res_r)
                and _norm_nonzero(ps_r)
            ):
                return PathSumComparison(
                    "unequal",
                    f"path sums reduce to one residual form up to renaming of {left_n} path "
                    f"variable(s) with constants {res_l.const.to_complex():.6g} and "
                    f"{res_r.const.to_complex():.6g}, and the squared norm of the residual sum "
                    "reduces to a nonzero constant",
                )
        stuck = (
            f"path_sum: {left_n} and {right_n} path variable(s) left after reduction"
            if left_n or right_n
            else "path_sum: a support constraint is not affine"
        )
        if max_residual_paths is not None:
            return _enumerate_residual(ps_l, ps_r, bits_l, max_residual_paths, stuck)
        return PathSumComparison("unknown", stuck)
    if canon_l.same(canon_r):
        return PathSumComparison(
            "equal",
            f"path sums reduce to one canonical form ({len(ps_l.trace)} and "
            f"{len(ps_r.trace)} rule steps)",
        )
    if canon_l.parity or canon_r.parity:
        return _compare_parity(canon_l, canon_r, ps_l, ps_r, bits_l)
    return _at_difference(canon_l, canon_r, bits_l, "path sums reduce to different canonical forms")


def _at_difference(
    a: Canon | QuditCanon, b: Canon | QuditCanon, bits: list[int], reason: str, base: int = 2
) -> PathSumComparison:
    """``unequal`` with the two values at the point :func:`difference_point` or
    :func:`difference_point_qudit` builds, ``unknown`` when it builds none."""
    try:
        if isinstance(a, Canon):
            assert isinstance(b, Canon)
            point = difference_point(a, b)
        else:
            assert isinstance(b, QuditCanon)
            point = difference_point_qudit(a, b)
    except PathSumUnsupported as e:
        return PathSumComparison("unknown", f"path_sum: no point of the difference: {e}")
    if point is None:
        return PathSumComparison("unknown", "path_sum: the canonical forms are one function")
    x, y = a.value(point), b.value(point)
    if x == y:
        return PathSumComparison("unknown", "path_sum: the forms agree at the point built")
    return PathSumComparison("unequal", reason, index_tuple(bits, point, base), x, y)


def _norm_nonzero(ps: PathSum) -> bool:
    """Whether ``Sum_x |Sum_y [c(x, y) = 0] exp(2 pi i phase(x, y))|^2``, the squared norm of
    the reduced, amplitude-free ``ps`` without its constant, reduces to a nonzero constant
    with no path variable and no constraint left."""
    if ps.amps:
        return False
    shift = 1 + max((*ps.boundary, *ps.path, *ps.phase.variables()), default=0)
    twin = {v: v + shift for v in ps.path}

    def moved(m: frozenset[int]) -> frozenset[int]:
        return frozenset(twin.get(v, v) for v in m)

    phase = ps.phase.copy()
    for m, c in ps.phase.terms.items():
        phase.add(moved(m), -c)
    constraints = [*ps.constraints, *(frozenset(moved(m) for m in c) for c in ps.constraints)]
    norm = PathSum(
        (),
        set(ps.boundary) | set(ps.path) | set(twin.values()),
        phase,
        Cyclo.rational(1),
        0,
        constraints,
    )
    with zero_indicators():
        out = reduce(norm)
    if out.is_zero or out.path or out.amps or any(out.constraints):
        return False
    return not out.phase.terms or set(out.phase.terms) == {frozenset()}


def _compare_parity(
    canon_l: Canon, canon_r: Canon, ps_l: PathSum, ps_r: PathSum, bits: list[int]
) -> PathSumComparison:
    """Canonical forms with parity terms: ``equal`` when their phase difference
    (:func:`parity_difference`) is the constants' ratio, else the answer of
    :func:`_at_difference`."""
    diff = parity_difference(canon_l, canon_r)
    if diff is not None and not set(diff.terms) - {frozenset()}:
        c0 = diff.terms.get(frozenset(), Fraction(0))
        if canon_l.const * Cyclo.root(c0) == canon_r.const:
            return PathSumComparison(
                "equal",
                f"path sums reduce to canonical forms whose phases differ by zero, with "
                f"{len(canon_l.parity)} and {len(canon_r.parity)} unlifted parity terms "
                f"({len(ps_l.trace)} and {len(ps_r.trace)} rule steps)",
            )
    return _at_difference(
        canon_l,
        canon_r,
        bits,
        "path sums reduce to different canonical forms (with unlifted parity terms)",
    )


_RESIDUAL_POINTS = 64
"""The most boundary points :func:`_enumerate_residual` evaluates."""


def _enumerate_residual(
    ps_l: PathSum, ps_r: PathSum, bits: list[int], max_paths: int, stuck: str
) -> PathSumComparison:
    """Both entries evaluated exactly (each residual sum over its 2^k path assignments, k at
    most ``max_paths`` after the boundary is substituted) at boundary points in increasing
    Hamming weight, at most ``_RESIDUAL_POINTS``: ``unequal`` at the first that differ, else
    ``unknown``."""
    k = max(len(ps_l.path), len(ps_r.path))
    if k > max_paths:
        return PathSumComparison(
            "unknown",
            f"{stuck}; path_sum.residual_enum refused: {k} path variables over "
            f"max_residual_paths {max_paths}",
        )
    boundary = list(ps_l.boundary)
    by_weight = (
        ones for weight in range(len(boundary) + 1) for ones in combinations(boundary, weight)
    )
    order = list(islice(by_weight, _RESIDUAL_POINTS))
    for ones in order:
        point = {v: int(v in ones) for v in boundary}
        a = entry_enumerated(ps_l, point, max_paths)
        b = entry_enumerated(ps_r, point, max_paths)
        if a is None or b is None:
            continue
        if a != b:
            return PathSumComparison(
                "unequal",
                f"path sums differ at a boundary point, the residual sums evaluated exactly "
                f"(path_sum.residual_enum, {k} path variable(s) at most)",
                index_tuple(bits, point),
                a,
                b,
                residual_enum=True,
            )
    return PathSumComparison(
        "unknown",
        f"{stuck}; path_sum.residual_enum: equal at the {len(order)} boundary point(s) tried",
    )


def _enumerate_residual_qudit(
    ps_l: QuditPathSum, ps_r: QuditPathSum, bits: list[int], max_paths: int, stuck: str
) -> PathSumComparison:
    """:func:`_enumerate_residual` over Z_p: each residual sum over its p^k assignments, at
    boundary points in increasing Hamming weight (nonzero values 1..p-1), at most
    ``_RESIDUAL_POINTS``."""
    p = ps_l.p
    k = max(len(ps_l.path), len(ps_r.path))
    if k > max_paths:
        return PathSumComparison(
            "unknown",
            f"{stuck}; path_sum.residual_enum refused: {k} path variables over "
            f"max_residual_paths {max_paths}",
        )
    boundary = list(ps_l.boundary)
    points = (
        dict(zip(support, values, strict=True))
        for weight in range(len(boundary) + 1)
        for support in combinations(boundary, weight)
        for values in product(range(1, p), repeat=weight)
    )
    order = list(islice(points, _RESIDUAL_POINTS))
    for nonzero in order:
        point = {v: nonzero.get(v, 0) for v in boundary}
        a = entry_enumerated_qudit(ps_l, point, max_paths)
        b = entry_enumerated_qudit(ps_r, point, max_paths)
        if a is None or b is None:
            continue
        if a != b:
            return PathSumComparison(
                "unequal",
                f"path sums over Z_{p} differ at a boundary point, the residual sums evaluated "
                f"exactly (path_sum.residual_enum, {k} path variable(s) at most)",
                index_tuple(bits, point, p),
                a,
                b,
                residual_enum=True,
            )
    return PathSumComparison(
        "unknown",
        f"{stuck}; path_sum.residual_enum: equal at the {len(order)} boundary point(s) tried",
    )


def _compare_qudit(
    left: Diagram, right: Diagram, p: int, bits: list[int], max_residual_paths: int | None = None
) -> PathSumComparison:
    """compare_path_sums over Z_p: reduce, compare canonical forms, evaluate by
    :func:`_at_difference`; with ``max_residual_paths``, sums left with path variables go to
    :func:`_enumerate_residual_qudit`."""
    raw_l, raw_r = from_diagram(left), from_diagram(right)
    assert isinstance(raw_l, QuditPathSum) and isinstance(raw_r, QuditPathSum)
    ps_l, ps_r = reduce_qudit(raw_l), reduce_qudit(raw_r)
    canon_l, canon_r = canonical_qudit(ps_l), canonical_qudit(ps_r)
    if canon_l is None or canon_r is None:
        left_n, right_n = len(ps_l.path), len(ps_r.path)
        stuck = (
            f"path_sum: {left_n} and {right_n} path variable(s) left after reduction over Z_{p}"
            if left_n or right_n
            else f"path_sum: a support constraint over Z_{p} has no pivot"
        )
        if max_residual_paths is not None:
            return _enumerate_residual_qudit(ps_l, ps_r, bits, max_residual_paths, stuck)
        return PathSumComparison("unknown", stuck)
    if canon_l.same(canon_r):
        return PathSumComparison(
            "equal",
            f"path sums over Z_{p} reduce to one canonical form ({len(ps_l.trace)} and "
            f"{len(ps_r.trace)} rule steps)",
        )
    return _at_difference(
        canon_l,
        canon_r,
        bits,
        f"path sums over Z_{p} reduce to different canonical forms",
        p,
    )


__all__ = [
    "PathSumComparison",
    "compare_path_sums",
    "constant",
    "diagram_base",
    "from_diagram",
    "index_tuple",
    "port_bits",
]
