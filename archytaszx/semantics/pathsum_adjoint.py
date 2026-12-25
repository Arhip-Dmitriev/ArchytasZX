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
"""pathsum_adjoint: two diagrams compared through their products with the adjoint of the right
one, ``L R^+`` against ``R R^+`` or ``R^+ L`` against ``R^+ R``, as reduced path sums."""

from __future__ import annotations

from archytaszx.algebra.pathsum import (
    Canon,
    Cyclo,
    F2Poly,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    canonical,
    difference_point,
    dyadic_groups,
    entry_at,
    f2_substitute,
    reduce,
    restrict_boundary,
    term_limit,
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

ADJOINT_TERMS = 1 << 13
"""The most phase terms of a product in reduction."""


def oriented(ps: PathSum) -> PathSum:
    """``ps`` with each dyadic digit group negated whose S = 0 mod 2^k has a leading coefficient
    over half of 2^k."""
    out = ps.copy()
    for digits, s, k in dyadic_groups(ps):
        half = 1 << (k - 1)
        lead = next((c for _m, c in sorted(s.items(), key=_order) if c % (2 * half) % half), 0)
        if lead % (2 * half) > half:
            group = set(digits)
            for m in [m for m in out.phase.terms if m & group]:
                out.phase.terms[m] = -out.phase.terms[m] % 1
    return out


def _order(item: tuple[frozenset[int], int]) -> list[int]:
    """The sorted variables of a term."""
    return sorted(item[0])


def times_adjoint(a: PathSum, b: PathSum, split: int, inputs: bool, off: int) -> PathSum:
    """``a b^+`` with ``inputs``, the shared inputs summed, else ``b^+ a``, the shared outputs
    summed; ``split`` outputs on each boundary, the free legs of ``a`` before those of ``b``,
    whose variables are moved up by ``off``."""
    if a.amps or b.amps:
        raise PathSumUnsupported("an amplitude exponent in a product with an adjoint")
    ends = [(x.boundary[:split], x.boundary[split:]) for x in (a, b)]
    (free_a, sum_a), (free_b, sum_b) = [(o, i) if inputs else (i, o) for o, i in ends]
    share = dict(zip(sum_b, sum_a, strict=True))

    def name(m: frozenset[int]) -> frozenset[int]:
        return frozenset(share.get(v, v + off) for v in m)

    phase = PhasePoly()
    for m, c in a.phase.terms.items():
        phase.add(m, c)
    for m, c in b.phase.terms.items():
        phase.add(name(m), -c)
    out = PathSum(
        (*free_a, *(v + off for v in free_b)),
        {*a.path, *(v + off for v in b.path), *sum_a},
        phase,
        a.const * b.const.conj(),
        a.sqrt2 + b.sqrt2,
        [*a.constraints, *(frozenset(name(m) for m in q) for q in b.constraints)],
    )
    _pin(out)
    return out


def _pin(ps: PathSum) -> None:
    """Sums each path variable that a constraint sets to at most one monomial."""
    while (hit := _pinned(ps)) is not None:
        at, v, value = hit
        rest = [q for i, q in enumerate(ps.constraints) if i != at]
        ps.constraints = [q for q in (f2_substitute(q, v, value) for q in rest) if q]
        ps.phase.substitute(v, value)
        ps.path.discard(v)


def _pinned(ps: PathSum) -> tuple[int, int, F2Poly] | None:
    """A constraint's place, a path variable it holds alone in one monomial, and the other
    monomial."""
    for i, q in enumerate(ps.constraints):
        if len(q) > 2:
            continue
        for m in sorted(q, key=sorted):
            v = next(iter(m), None)
            if len(m) == 1 and v in ps.path and not any(v in o for o in q - {m}):
                return i, int(v or 0), q - {m}
    return None


def adjoint_difference(left: Diagram, right: Diagram) -> PathSumComparison | None:
    """UNEQUAL for two concrete diagrams over dimensions 2^k whose products with the adjoint of
    ``right`` have different canonical forms, at the entry these forms give; None otherwise."""
    if any(d.bang_boxes or d.parameters or is_mixed(d) for d in (left, right)):
        return None
    try:
        bits = port_bits(left)
        if diagram_base(left) != 2 or diagram_base(right) != 2 or bits != port_bits(right):
            return None
        raw = [from_diagram(d, triangles=True) for d in (left, right)]
    except PathSumUnsupported:
        return None
    sums = [x for x in raw if isinstance(x, PathSum)]
    if len(sums) != 2 or sums[0].boundary != sums[1].boundary:
        return None
    a, b = (oriented(x) for x in sums)
    split = sum(bits[: len(left.boundary_outputs)])
    off = max((*a.boundary, *a.path, *b.path), default=0) + 1
    for inputs in (True, False):
        try:
            with term_limit(ADJOINT_TERMS):
                forms = [canonical(reduce(times_adjoint(x, b, split, inputs, off))) for x in (b, a)]
                if forms[0] is None or forms[1] is None or forms[0].same(forms[1]):
                    continue
                found = _entry(sums[0], sums[1], forms[1], forms[0], split, inputs)
        except PathSumUnsupported:
            continue
        if found is None:
            return None
        point, x, y = found
        text = "L R^+ and R R^+" if inputs else "R^+ L and R^+ R"
        return PathSumComparison(
            "unequal",
            f"{text} reduce to different canonical forms",
            index_tuple(bits, point),
            x,
            y,
        )
    return None


def _entry(
    a: PathSum, b: PathSum, form_a: Canon, form_b: Canon, split: int, inputs: bool
) -> tuple[dict[int, int], Cyclo, Cyclo] | None:
    """The one boundary point built from the forms of the products, with its values in ``a`` and
    ``b``, None when these agree: its free legs from
    :func:`~archytaszx.algebra.pathsum.difference_point` of the forms, its summed legs the support
    point of ``b`` at the second half of that point."""
    ends = (b.boundary[:split], b.boundary[split:])
    free, summed = ends if inputs else (ends[1], ends[0])
    legs = form_b.boundary
    point = difference_point(form_a, form_b)
    if point is None:
        return None
    mine = dict(zip(free, (point[v] for v in legs[: len(free)]), strict=True))
    other = dict(zip(free, (point[v] for v in legs[len(free) :]), strict=True))
    inner = canonical(reduce(restrict_boundary(b, other)))
    if inner is None or inner.zero:
        return None
    at = {**mine, **{v: inner.support_point()[v] for v in summed}}
    x, y = entry_at(a, at), entry_at(b, at)
    return (at, x, y) if x != y else None


__all__ = ["ADJOINT_TERMS", "adjoint_difference", "oriented", "times_adjoint"]
