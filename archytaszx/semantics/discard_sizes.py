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

"""The sizes of a mixed pair of diagram families at which neither side has a discard."""

from __future__ import annotations

import itertools
from collections.abc import Mapping

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.generators import MIXED_ONLY
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.mixed import is_pure
from archytaszx.semantics.restrict import (
    EQ,
    MULTIPLICITY,
    Clause,
    Restriction,
    subst_pair,
)

Size = frozenset[tuple[str, int]]
"""Multiplicity symbols with their values."""

SIZES = 1 << 6
"""The most sizes :func:`discard_free` lists."""


def _zeros(expr: sp.Expr) -> frozenset[Size] | None:
    """The values of its symbols, natural numbers, at which ``expr`` is zero: a polynomial
    with coefficients of one sign, or linear in one symbol; None for any other."""
    expr = sp.expand(expr)
    if expr.is_zero:
        return frozenset({frozenset()})
    symbols = sorted(expr.free_symbols, key=str)
    if not symbols:
        return frozenset()
    try:
        poly = sp.Poly(expr, *symbols)
    except sp.PolynomialError:
        return None
    coefficients = poly.coeffs()
    if not all(c.is_Rational for c in coefficients):
        return None
    if all(c > 0 for c in coefficients) or all(c < 0 for c in coefficients):
        terms = [
            [(str(s.name), 0) for s, power in zip(symbols, monom, strict=True) if power]
            for monom in poly.monoms()
        ]
        return _minimal({frozenset(pick) for pick in itertools.product(*terms)})
    if len(symbols) == 1 and poly.degree() == 1:
        root = -poly.coeff_monomial(1) / poly.coeff_monomial(symbols[0])
        if root.is_Integer and root >= 0:
            return frozenset({frozenset({(str(symbols[0].name), int(root))})})
        return frozenset()
    return None


def _minimal(sizes: set[Size]) -> frozenset[Size]:
    """``sizes`` without those giving one symbol two values or holding another size."""
    held = {s for s in sizes if len({name for name, _v in s}) == len(s)}
    return frozenset(s for s in held if not any(other < s for other in held))


def discard_free(left: Diagram, right: Diagram) -> frozenset[Size] | None:
    """The multiplicity values at which neither side has a discard, each discard's box with
    zero copies; the empty size when no side ever has one; None when they are not found."""
    found: frozenset[Size] = frozenset({frozenset()})
    for diagram in (left, right):
        if is_pure(diagram):
            continue
        nodes = [i for i, n in diagram.nodes.items() if n.generator_type.name in MIXED_ONLY]
        boxes = tuple(diagram.bang_boxes.values())
        indices = {name for box in boxes for name in (box.index, box.pair_index) if name}
        for node in nodes:
            zero: set[Size] = set()
            for box in boxes:
                if node not in box.node_scope:
                    continue
                if box.is_tree or box.multiplicity.free_symbols & indices:
                    return None
                roots = _zeros(box.multiplicity.to_sympy())
                if roots is None:
                    return None
                zero |= roots
            found = _minimal({a | b for a in found for b in zero})
            if not found:
                return found
            if len(found) > SIZES:
                return None
    return found


def size_restrictions(
    left: Diagram, right: Diagram, restriction: Restriction | None = None
) -> tuple[Restriction, ...] | None:
    """``restriction`` at each size of :func:`discard_free` it covers, the size's symbols fixed;
    None when the sizes are not found."""
    base = Restriction() if restriction is None else restriction
    sizes = discard_free(left, right)
    if sizes is None:
        if base.empty or base.finite:
            return None
        pair = subst_pair(left, right, base)
        if is_pure(pair[0]) and is_pure(pair[1]):
            return (base,)
        return () if discard_free(*pair) == frozenset() else None
    out: list[Restriction] = []
    for size in sorted(sizes, key=sorted):
        values = dict(size)
        if any(c.symbol in values and not c.contains(values[c.symbol]) for c in base.clauses):
            continue
        kept = [c for c in base.clauses if c.symbol not in values or c.form == EQ]
        named = {c.symbol for c in kept}
        fixed = [
            Clause(name, MULTIPLICITY, EQ, c=v)
            for name, v in sorted(values.items())
            if name not in named
        ]
        out.append(Restriction((*kept, *fixed)))
    return tuple(out)


def point_pair(
    left: Diagram, right: Diagram, point: Mapping[str, object] | None
) -> tuple[Diagram, Diagram, dict[str, object]] | None:
    """A mixed pair at the size of :func:`discard_free` that ``point`` lies in, with the rest of
    ``point``; None at a point with a discard."""
    given = dict(point or {})
    for size in sorted(discard_free(left, right) or (), key=sorted):
        if size and all(name in given and given[name] == value for name, value in size):
            fixed = tuple(Clause(name, MULTIPLICITY, EQ, c=v) for name, v in sorted(size))
            pair = subst_pair(left, right, Restriction(fixed))
            names = {name for name, _v in size}
            return (*pair, {k: v for k, v in given.items() if k not in names})
    return None
