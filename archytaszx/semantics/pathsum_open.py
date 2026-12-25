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
evaluated exactly.

:func:`counted` first replaces a register that counts 2^k - 1 bits, read by a phase at its
largest value, by the product of the bits."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from fractions import Fraction

from archytaszx.algebra.pathsum import (
    Mono,
    PathSum,
    PathSumUnsupported,
    dyadic_groups,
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


def _ordered(
    names: Iterable[int], s: Mapping[Mono, int], size: int
) -> tuple[list[int], int] | None:
    """The variables ``names`` as digits, lowest first, of a register with the coefficient 1 or
    -1 in the integer form ``s`` mod ``size``, and that sign; else None."""
    names = list(names)
    for sign in (1, -1):
        at = {s.get(frozenset({v}), 0) % size: v for v in names}
        digits = [at.get(sign * 2**j % size) for j in range(len(names))]
        if None not in digits and len(at) == len(names):
            return [v for v in digits if v is not None], sign
    return None


def _uses(
    ps: PathSum, register: list[int], skip: set[int]
) -> tuple[dict[Mono, Fraction], Fraction] | None:
    """The phase of ``ps`` on the digits of ``register``, terms with a variable of ``skip`` left
    out, as ``c R m`` per monomial m plus a coefficient of the product of all digits; None when
    it is not of this form with every c a multiple of 1 / 2^k."""
    own, size = set(register), 1 << len(register)
    parts: dict[Mono, dict[int, Fraction]] = {}
    top = Fraction(0)
    for mono, c in ps.phase.terms.items():
        inside = mono & own
        if not inside or mono & skip:
            continue
        if mono == own and len(own) > 1:
            top = c
        elif len(inside) == 1:
            parts.setdefault(mono - own, {})[next(iter(inside))] = c
        else:
            return None
    out: dict[Mono, Fraction] = {}
    for mono, found in parts.items():
        c = found.get(register[0], Fraction(0))
        if (c * size).denominator != 1:
            return None
        if any((found.get(v, Fraction(0)) - c * 2**j) % 1 for j, v in enumerate(register)):
            return None
        out[mono] = c
    return out, top


def _count_step(ps: PathSum) -> bool:
    """One register R of ``ps`` with ``Sum_Y exp(2 pi i Y (R + T) / 2^k)`` replaced by -T, a phase
    on the product of its digits by one on the bits T counts, in place; False when there is
    none."""
    held = {v for q in ps.constraints for m in q for v in m} | ps.amp_vars()
    groups = dyadic_groups(ps)
    long = [m for m in ps.phase.terms if len(m) > 2]
    registers = [*(frozenset(g[0]) for g in groups), *long]
    for ys, s, k in groups:
        size = 1 << k
        for names in registers:
            if len(names) != k or names & set(ys) or not names <= ps.path or names & held:
                continue
            found_r = _ordered(names, s, size)
            uses = None if found_r is None else _uses(ps, found_r[0], set(ys))
            if found_r is None or uses is None or set(ys) & held:
                continue
            sign = found_r[1]
            value = {
                m: -sign * c % size
                for m, c in s.items()
                if c % size and not (len(m) == 1 and m <= names)
            }
            if any(m & names for m in value):
                continue
            linear, top = uses
            bits = frozenset(v for m in value for v in m)
            if top and (len(value) != size - 1 or any(c != 1 for c in value.values())):
                continue
            gone = names | set(ys)
            for mono in [m for m in ps.phase.terms if m & gone]:
                del ps.phase.terms[mono]
            for mono, c in linear.items():
                for m, a in value.items():
                    ps.phase.add(mono | m, c * a)
            if top:
                ps.phase.add(bits, top)
            ps.path -= gone
            ps.sqrt2 += 2 * k
            return True
    return False


def counted(ps: PathSum) -> PathSum:
    """``ps`` with its registers replaced by the sums they equal (:func:`_count_step`), when
    that replaces a phase on every digit of one; else ``ps``."""
    own = {m for m in ps.phase.terms if len(m) > 2 and m <= ps.path}
    if not own:
        return ps
    out = ps.copy()
    while _count_step(out):
        pass
    return ps if any(m in out.phase.terms for m in own) else out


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
        raw_l, raw_r = (ps for ps in sums if isinstance(ps, PathSum))
        red_l, red_r = (reduce(counted(ps)) for ps in (raw_l, raw_r))
        status, point = sum_difference(red_l, red_r)
        if point is None:
            text = "path sums reduce to the same check equations, constant and phase on them"
            return PathSumComparison(status, text) if status == "equal" else None
        entries = entry_at(raw_l, point), entry_at(raw_r, point)
        if entries[0] == entries[1]:
            return None
    except PathSumUnsupported:
        return None
    text = "reduced path sums with the same check equations differ in a phase term or constant"
    return PathSumComparison("unequal", text, index_tuple(bits, point), *entries)


__all__ = ["counted", "open_difference", "sum_difference"]
