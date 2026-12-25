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
"""pathsum_congruence: two path sums compared while their digit groups are still congruences
``S = 0 mod 2^k`` with integer coefficients, before any becomes ``k`` equations of bits."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction

from archytaszx.algebra.pathsum import (
    Cyclo,
    Mono,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    finest_groups,
    has_digit_group,
    linear_rounds,
    term_limit,
    with_sqrt2,
)
from archytaszx.diagram.graph import Diagram, Direction

CONGRUENCE_DIGITS = 8
"""The least digits ``k`` of a congruence of the side with fewer path variables for
:func:`congruent` to reduce a pair."""

ROUND_TERMS = 1 << 10
ROUND_GROWTH = 4
"""The most phase terms in :func:`linear_rounds`, or this many times those at its start."""

Congruence = tuple[int, tuple[tuple[tuple[int, ...], int], ...]]
"""``k`` and the terms of ``S`` mod 2^k, the first odd coefficient 1."""


@dataclass
class Group:
    """The digits of one congruence, ``S`` in representatives of the boundary variables, the odd
    factor and the congruence ``factor * S`` gives."""

    digits: list[int]
    s: list[tuple[tuple[int, ...], int]]
    factor: int
    congruence: Congruence


@dataclass
class Form:
    """A path sum with every path variable a digit of one of ``groups``, in the order of their
    congruences: the reduced sum, equal boundary variables, phase without digits, constant."""

    reduced: PathSum
    names: dict[int, int]
    groups: list[Group]
    phase: dict[Mono, Fraction]
    const: Cyclo

    def same(self, other: Form) -> bool:
        """Whether the two sums are equal term by term."""
        return (
            self.reduced.boundary == other.reduced.boundary
            and self.names == other.names
            and [g.congruence for g in self.groups] == [g.congruence for g in other.groups]
            and self.phase == other.phase
            and self.const == other.const
        )


def _finest(ps: PathSum) -> int:
    """The largest ``k`` for which a path variable is in a phase term of denominator 2^k, 0
    when one is in a term of another denominator."""
    out = 0
    for m, c in ps.phase.terms.items():
        den = c.denominator
        if not m.isdisjoint(ps.path):
            if den & (den - 1):
                return 0
            out = max(out, den.bit_length() - 1)
    return out


def _names(ps: PathSum) -> dict[int, int] | None:
    """Each boundary variable's least equal under the constraints, None when a constraint is
    not ``u + v`` in two boundary variables."""
    root = {v: v for v in ps.boundary}

    def find(v: int) -> int:
        while root[v] != v:
            v = root[v]
        return v

    for q in ps.constraints:
        ends = [next(iter(m)) for m in q if len(m) == 1]
        if len(q) != 2 or len(ends) != 2 or not root.keys() >= set(ends):
            return None
        a, b = sorted(map(find, ends))
        root[b] = a
    return {v: find(v) for v in ps.boundary}


def _group(
    digits: list[int], s: Iterable[tuple[Mono, int]], k: int, names: dict[int, int]
) -> Group | None:
    """The congruence ``S = 0 mod 2^k`` under ``names``, divided by its first odd coefficient;
    None without one or when ``S`` reads another variable."""
    terms: dict[tuple[int, ...], int] = {}
    for m, c in s:
        if not names.keys() >= m:
            return None
        key = tuple(sorted({names[v] for v in m}))
        terms[key] = (terms.get(key, 0) + c) % (1 << k)
    items = sorted((m, c) for m, c in terms.items() if c)
    lead = next((c for _m, c in items if c % 2), None)
    if lead is None:
        return None
    unit = pow(lead, -1, 1 << k)
    return Group(digits, items, unit, (k, tuple((m, c * unit % (1 << k)) for m, c in items)))


def congruence_form(raw: PathSum) -> Form | None:
    """``raw`` after the kernel's rules that sum one variable at a time, None unless each path
    variable left is a digit of one congruence in boundary variables."""
    if raw.amps:
        return None
    try:
        with term_limit(ROUND_TERMS, ROUND_GROWTH):
            ps = linear_rounds(raw)
    except PathSumUnsupported:
        return None
    names = _names(ps)
    if names is None or ps.is_zero or ps.amps:
        return None
    found = finest_groups(ps)
    digits = [y for ys, _s, _k in found for y in ys]
    if len(digits) != len(set(digits)) or set(digits) != ps.path:
        return None
    made = [_group(ys, s.items(), k, names) for ys, s, k in found]
    groups = [g for g in made if g is not None]
    if len(groups) != len(made):
        return None
    rest = PhasePoly()
    for m, c in ps.phase.terms.items():
        if m.isdisjoint(ps.path):
            rest.add(frozenset(names[v] for v in m), c)
    groups.sort(key=lambda g: g.congruence)
    return Form(ps, names, groups, dict(rest.terms), with_sqrt2(ps.const, ps.sqrt2))


def common_forms(left: PathSum, right: PathSum) -> tuple[Form, Form] | None:
    """Both sums' :func:`congruence_form` when they are the same and hold a congruence of
    :data:`CONGRUENCE_DIGITS` digits, else None."""
    if left.boundary != right.boundary or left.amps or right.amps:
        return None
    if min(_finest(left), _finest(right)) < CONGRUENCE_DIGITS:
        return None
    if not has_digit_group(min(left, right, key=lambda x: len(x.path)), CONGRUENCE_DIGITS):
        return None
    b = congruence_form(right)
    if b is None or not b.groups:
        return None
    a = congruence_form(left)
    return (a, b) if a is not None and a.same(b) else None


def congruent(left: PathSum, right: PathSum) -> str | None:
    """Why the two sums are equal when they have :func:`common_forms`, else None."""
    forms = common_forms(left, right)
    if forms is None:
        return None
    sizes = ", ".join(f"2^{g.congruence[0]}" for g in forms[1].groups)
    return f"path sums reduce to one phase and the same congruences mod {sizes}"


def _wide(diagram: Diagram) -> bool:
    """Whether a leg has a dimension of 2^:data:`CONGRUENCE_DIGITS` or more."""
    return any(
        leg.dim.is_concrete and leg.dim.to_int() >> CONGRUENCE_DIGITS
        for node in diagram.nodes.values()
        for side in (Direction.OUTPUT, Direction.INPUT)
        for leg in node.legs(side)
    )


def congruent_diagrams(left: Diagram, right: Diagram) -> str | None:
    """:func:`congruent` of the two diagrams' path sums, None for a pair outside dimension 2
    or without a :func:`_wide` side."""
    from archytaszx.semantics.pathsum_diagram import diagram_base, from_diagram

    if not (_wide(left) or _wide(right)):
        return None
    try:
        if diagram_base(left) != 2 or diagram_base(right) != 2:
            return None
        sums = [from_diagram(d, triangles=True) for d in (left, right)]
    except PathSumUnsupported:
        return None
    a, b = sums
    return congruent(a, b) if isinstance(a, PathSum) and isinstance(b, PathSum) else None
