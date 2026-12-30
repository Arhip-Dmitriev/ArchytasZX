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

"""The scalars of the copies of general boxes, and when two diagrams have the same total scalar.

The total is the scalar of the diagram times, per box, the product over its range of the scalar of
one copy. :func:`match_scalars` pairs equal factors of two diagrams: boxes with one range and one
scalar, or on ``j < n`` with one scalar at ``j`` and at ``n - 1 - j``, a box with several of the
same range whose scalars multiply to its own, and a constant on ``j < n`` with the ``n``-th power
in the scalar of the other diagram.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult
from archytaszx.diagram.general import _scalar_read
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.links import Range
from archytaszx.diagram.ranges import (
    Lin,
    Term,
    Word,
    at_most,
    below,
    conjuncts,
    hidden,
    num,
    satisfiable,
    subst,
    var,
)


class ScalarMatchError(Exception):
    """The totals are not known to be equal."""


@dataclass
class Match:
    """Boxes of both sides with one product: ``rows`` of box numbers, one side of a row a single
    box; ``flips``, pairs of boxes ``j < n`` whose copies ``j`` and ``n - 1 - j`` agree;
    ``powers``, per side, boxes with the number of their copies, in the scalar of the other."""

    rows: list[tuple[tuple[int, ...], tuple[int, ...]]] = field(default_factory=list)
    flips: list[tuple[int, int]] = field(default_factory=list)
    powers: tuple[list[tuple[int, Lin]], list[tuple[int, Lin]]] = field(
        default_factory=lambda: ([], [])
    )


def factors(d: Diagram) -> dict[int, tuple[Range, Scalar]]:
    """The range and the scalar of each box that has one, indices named by position."""
    f = d.family
    assert f is not None
    out = {}
    readings = {n for n, _ in f.readings}
    for i, box in enumerate(f.boxes):
        if box.copy_scalar is None:
            continue
        if box.copy_scalar.free_symbols & readings:
            raise ScalarMatchError("a scalar on a box that reads a digit")
        values: dict[str, Term] = {}
        for k, v in enumerate(box.range.vars):
            new = hidden("at", k)
            if isinstance(v, Word):
                values[v.name] = Word(new, subst(v.size, values), subst(v.base, values))
            else:
                values[str(v.name)] = var(new)
        scalar = _scalar_read(box.copy_scalar, values)
        assert scalar is not None
        out[i] = box.range.given(values), scalar
    return out


def copies_below(rng: Range) -> Lin | None:
    """The number of copies of ``0 <= j < n``, None for another range."""
    if len(rng.vars) != 1 or isinstance(rng.vars[0], Word):
        return None
    j = rng.vars[0]
    for cond in conjuncts(rng.guard):
        if cond.kind == "le" and cond != at_most(num(0), j):
            most = j - cond.term + 1
            name = j.name
            if name in {a for a, _ in most.coeffs} or not all(
                isinstance(a, str) for a, _ in most.coeffs
            ):
                return None
            parts = {at_most(num(0), j), cond}
            return most if set(conjuncts(rng.guard)) == parts else None
    return None


def power(scalar: Scalar, count: Lin) -> Scalar:
    """``scalar`` to a number of copies."""
    n = sum((c * Mult.symbol(str(a)).to_sympy() for a, c in count.coeffs), sp.Integer(count.const))
    return Scalar(scalar.to_sympy() ** n)


def _reversible(scalar: Scalar) -> bool:
    """Sums and products of numbers, names, whole powers of names and powers of numbers above 0."""
    return all(
        isinstance(x, (sp.Add, sp.Mul, sp.Symbol, sp.Rational))
        or (
            isinstance(x, sp.Pow)
            and ((x.base.is_Rational and x.base > 0) or (x.exp.is_Integer and x.exp > 0))
        )
        for x in sp.preorder_traversal(scalar.to_sympy())
    )


def _flipped(a: tuple[Range, Scalar], b: tuple[Range, Scalar]) -> bool:
    """The copies ``j`` of ``a`` and ``n - 1 - j`` of ``b`` have one scalar, on ``0 <= j < n`` with
    the count ``n``."""
    count = copies_below(a[0])
    if a[0] != b[0] or count is None or count != var(str(next(iter(count.coeffs), ("", 0))[0])):
        return False
    if not (_reversible(a[1]) and _reversible(b[1])):
        return False
    j = Mult.symbol(a[0].names[0]).to_sympy()
    n = Mult.symbol(str(count.coeffs[0][0])).to_sympy()
    back = b[1].to_sympy().subs(j, n - 1 - j)
    return bool(simplify(a[1].to_sympy() - back) == 0)


def _product(scalars: Sequence[Scalar]) -> Scalar:
    out = Scalar.one()
    for s in scalars:
        out = out * s
    return out


def match_scalars(a: Diagram, b: Diagram) -> Match:
    """The pairing that shows one total on both sides; ScalarMatchError without one."""
    found = factors(a), factors(b)
    out = Match()
    left = [dict(f) for f in found]
    for i, one in found[0].items():
        same = [j for j, other in left[1].items() if other == one]
        if same:
            out.rows.append(((i,), (same[0],)))
            del left[0][i], left[1][same[0]]
    for rng in dict.fromkeys(r for r, _ in left[0].values()):
        here = [tuple(i for i, (r, _) in side.items() if r == rng) for side in left]
        if not here[1] or min(map(len, here)) != 1:
            continue
        if (
            len({_product([side[i][1] for i in ks]) for side, ks in zip(left, here, strict=True)})
            == 1
        ):
            out.rows.append((here[0], here[1]))
            for side, ks in zip(left, here, strict=True):
                for i in ks:
                    del side[i]
    for i, one in list(left[0].items()):
        for j in [j for j, other in left[1].items() if _flipped(one, other)][:1]:
            out.flips.append((i, j))
            del left[0][i], left[1][j]
    if left[0] and left[1]:
        raise ScalarMatchError("different scalars on the boxes")
    assert a.family is not None
    assumed = a.family.assumed
    total = [a.scalar, b.scalar]
    for k, side in enumerate(left):
        for i, (rng, scalar) in side.items():
            count = copies_below(rng)
            if count is None or satisfiable(assumed, below(count, num(0))):
                raise ScalarMatchError("a scalar on a box of one side only")
            if scalar.is_zero or scalar.free_symbols & set(rng.names):
                raise ScalarMatchError("a scalar on a box of one side only")
            out.powers[k].append((i, count))
            total[k] = total[k] * power(scalar, count)
    if total[0] != total[1]:
        raise ScalarMatchError("different scalars")
    return out


def unmatched(a: Diagram, b: Diagram) -> str | None:
    """Why the scalars or the discards of two diagrams keep every rule out, or None."""
    from archytaszx.diagram.mixed import is_pure
    from archytaszx.semantics import kernel

    if a.family is None or b.family is None:
        return None
    try:
        if not (is_pure(a) and is_pure(b)):
            kernel.channel_pairs(a, b)
        else:
            match_scalars(a, b)
    except (kernel.KernelError, ScalarMatchError) as exc:
        return str(exc)
    return None


__all__ = [
    "Match",
    "ScalarMatchError",
    "copies_below",
    "factors",
    "match_scalars",
    "power",
    "unmatched",
]
