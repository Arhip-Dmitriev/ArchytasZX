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

"""pathsum_open: two reduced path sums compared before their check equations are substituted
into the phases.

:func:`open_difference` cancels the phase terms both sides share and asks of each term left
whether the linear system of the checks has a solution with all its variables 1. A term without
one is 0 on the support. The first with one gives a boundary value, at which both sides are
evaluated exactly."""

from __future__ import annotations

from collections.abc import Iterable

from archytaszx.algebra.pathsum import (
    PathSum,
    PathSumUnsupported,
    entry_at,
    reduce,
    rref,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.pathsum_diagram import (
    PathSumComparison,
    diagram_base,
    from_diagram,
    index_tuple,
    port_bits,
)
from archytaszx.semantics.pathsum_mixed import is_mixed

Row = tuple[set[int], int]


def _checks(ps: PathSum) -> list[Row] | None:
    """The constraints of ``ps`` as linear equations, or None when one is not affine."""
    out: list[Row] = []
    for q in ps.constraints:
        if any(len(m) > 1 for m in q):
            return None
        out.append(({v for m in q for v in m}, int(frozenset() in q)))
    return out


def _point(
    checks: list[Row], ones: Iterable[int], boundary: Iterable[int]
) -> dict[int, int] | None:
    """The solution of ``checks`` with ``ones`` 1 and the free variables 0, or None."""
    system = rref([*checks, *(({v}, 1) for v in ones)])
    if system is None:
        return None
    values = dict.fromkeys(boundary, 0)
    values.update({pivot: b for pivot, _rest, b in system})
    return values


def sum_difference(left: PathSum, right: PathSum) -> tuple[str, dict[int, int] | None]:
    """The comparison of two reduced sums on one boundary: ``equal``; ``unequal`` with the
    boundary value of the first difference; or ``unknown``."""
    none = ("unknown", None)
    if any(ps.path or ps.amps or ps.is_zero for ps in (left, right)):
        return none
    checks, other = _checks(left), _checks(right)
    if checks is None or other is None:
        return none
    ours, theirs = rref(checks), rref(other)
    if ours is None or theirs is None or ours != theirs:
        return none
    phases = (left.phase.terms, right.phase.terms)
    terms = [
        m for m in {**phases[0], **phases[1]} if (phases[0].get(m, 0) - phases[1].get(m, 0)) % 1
    ]
    point = None
    for mono in sorted(terms, key=lambda m: (len(m), sorted(m))):
        point = _point(checks, mono, left.boundary)
        if point is not None:
            break
    if point is None:
        point = _point(checks, (), left.boundary)
        assert point is not None
        same = entry_at(left, point) == entry_at(right, point)
        return ("equal", None) if same else ("unequal", point)
    return ("unequal", point) if entry_at(left, point) != entry_at(right, point) else none


def open_difference(left: Diagram, right: Diagram) -> PathSumComparison | None:
    """:func:`sum_difference` of two concrete qubit diagrams, both entries with an unequal;
    None when it is unknown or a side is outside the class."""
    if is_mixed(left) or is_mixed(right):
        return None
    try:
        bits = port_bits(left)
        if diagram_base(left) != 2 or diagram_base(right) != 2 or bits != port_bits(right):
            return None
        sums = [from_diagram(d, triangles=True) for d in (left, right)]
        red_l, red_r = (reduce(ps) for ps in sums if isinstance(ps, PathSum))
        status, point = sum_difference(red_l, red_r)
        if point is None:
            text = "path sums reduce to the same check equations, constant and phase on them"
            return PathSumComparison(status, text) if status == "equal" else None
        entries = entry_at(red_l, point), entry_at(red_r, point)
    except PathSumUnsupported:
        return None
    text = "reduced path sums with the same check equations differ in a phase term or constant"
    return PathSumComparison("unequal", text, index_tuple(bits, point), *entries)


__all__ = ["open_difference", "sum_difference"]
