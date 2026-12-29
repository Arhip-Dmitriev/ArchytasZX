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

"""Refutation of an undecided pair at a size read from its terms.

:func:`sizes` gives at most :data:`MAX_SIZES` points: a count solves a congruence ``[a n + b = 0
mod m]`` of the terms, or is the first at which a polynomial factor of a scalar changes; a
dimension is the least value at which no phase constant of the terms is a whole turn. The terms
are the difference of the two symbolic contractions, else both contractions, else the phases of
the diagrams. :func:`shift_sizes` gives the point at which two register shifts differ, tried
first. :func:`refuted` returns the UNEQUAL decision of the first point with an exact Lean
refutation, else None.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import replace
from types import MappingProxyType
from typing import TYPE_CHECKING, Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import ModDelta
from archytaszx.diagram.graph import Diagram

if TYPE_CHECKING:
    from archytaszx.semantics.decide import Decision
    from archytaszx.semantics.restrict import Restriction

MAX_SIZES = 4
"""Most points tried."""
MAX_TERMS = 8
"""Most terms of a difference whose phases are compared in pairs."""
MAX_DIMENSION = 4096
"""Largest dimension tried for the phase constants."""
MAX_COUNT = 64
"""Largest count solved from a congruence."""
SHOWN = 12
"""Most boundary values written in a message."""


def _turns(term: sp.Expr) -> sp.Expr:
    """The sum of the exponents of ``term``'s exponential factors over 2πi."""
    return sp.Add(
        *(f.args[0] / (2 * sp.pi * sp.I) for f in sp.Mul.make_args(term) if isinstance(f, sp.exp))
    )


def _coefficients(turns: sp.Expr, symbol: sp.Symbol) -> list[sp.Expr]:
    """The coefficients of ``turns`` over its other symbols that have a negative power of
    ``symbol``."""
    groups: dict[sp.Expr, list[sp.Expr]] = {}
    for term in sp.Add.make_args(sp.expand(turns)):
        own, rest = term.as_independent(symbol, as_Add=False)
        number, others = own.as_coeff_Mul()
        groups.setdefault(others, []).append(number * rest)
    out = []
    for parts in groups.values():
        total = sp.Add(*parts)
        if total.free_symbols != {symbol}:
            continue
        if any(p.is_Pow and p.exp.is_Integer and p.exp < 0 for p in sp.preorder_traversal(total)):
            out.append(total)
    return out


def _least_dimension(coefficients: Iterable[sp.Expr], symbol: sp.Symbol, low: int) -> int | None:
    """The least value from ``low`` of ``symbol`` at which none of ``coefficients`` is an integer;
    None when there are none or up to :data:`MAX_DIMENSION` there is no such value."""
    every = list(dict.fromkeys(coefficients))
    if not every:
        return None
    for value in range(low, MAX_DIMENSION + 1):
        at = {symbol: sp.Integer(value)}
        if all(c.xreplace(at).is_integer is False for c in every):
            return value
    return None


def summed_congruences(tensor: Any) -> list[sp.Expr]:
    """The congruences under which a term of ``tensor`` is no vanishing sum over a shared index of
    concrete dimension: its whole phase in that index, the replicated factors' included, 0."""
    out: list[sp.Expr] = []
    shared = [s for s in tensor.shared if s.dim.is_concrete]
    if not shared or any(g.pairs is not None for g in tensor.groups):
        return out
    copied = sp.Add(
        *(g.multiplicity.to_sympy() * _turns(g.factor.to_sympy()) for g in tensor.groups)
    )
    terms = sp.Add.make_args(sp.expand(tensor.entry.to_sympy()))
    for term in terms[:MAX_TERMS]:
        turns = sp.expand(_turns(term) + copied)
        for index in shared:
            symbol = next((x for x in turns.free_symbols if str(x.name) == index.name), None)
            slope = sp.Integer(0) if symbol is None else turns.coeff(symbol)
            modulus = math.lcm(*(int(c.q) for c in slope.atoms(sp.Rational)))
            if modulus > 1:
                out.append(ModDelta(sp.expand(slope * modulus), sp.Integer(modulus)))
    return out


def _solved_counts(
    expressions: Iterable[sp.Expr], counts: frozenset[str], least: Mapping[str, int]
) -> list[dict[str, int]]:
    """Per congruence of ``expressions`` in one count alone, the least value of the count that
    solves it."""
    out: list[dict[str, int]] = []
    for delta in sorted({a for e in expressions for a in e.atoms(ModDelta)}, key=str):
        argument, modulus = delta.args
        free = argument.free_symbols
        if not modulus.is_Integer or len(free) != 1:
            continue
        (symbol,) = free
        name = str(symbol.name)
        if name not in counts:
            continue
        low = least.get(name, 0)
        for value in range(low, min(low + int(modulus), MAX_COUNT + 1)):
            if delta.xreplace({symbol: sp.Integer(value)}) == 1:
                if {name: value} not in out:
                    out.append({name: value})
                break
    return out


def _changed_counts(
    diagrams: Sequence[Diagram], counts: frozenset[str], least: Mapping[str, int]
) -> list[dict[str, int]]:
    """Per factor of the scalars of ``diagrams`` that is a polynomial in one count, the least
    value of the count at which it is not its first value."""
    out: list[dict[str, int]] = []
    for diagram in diagrams:
        for factor in sp.Mul.make_args(sp.factor_terms(diagram.scalar.to_sympy())):
            base = factor.as_base_exp()[0]
            if len(base.free_symbols) != 1:
                continue
            (symbol,) = base.free_symbols
            name = str(symbol.name)
            if name not in counts or not base.is_polynomial(symbol):
                continue
            low = least.get(name, 0)
            first = base.xreplace({symbol: sp.Integer(low)})
            for value in range(low + 1, low + int(sp.degree(base, symbol)) + 1):
                if sp.expand(base.xreplace({symbol: sp.Integer(value)}) - first) != 0:
                    if {name: value} not in out:
                        out.append({name: value})
                    break
    return out


def _diagram_turns(diagram: Diagram) -> list[sp.Expr]:
    """The phases of ``diagram``'s nodes in turns: the entries and the rule of each."""
    out: list[sp.Expr] = []
    for _key, node in sorted(diagram.nodes.items()):
        vector = node.phase
        if vector is None:
            continue
        out += [phase.to_sympy_turns() for phase in vector.entries().values()]
        if vector.rule is not None:
            out.append(vector.rule.to_sympy_turns())
    return out


def _phases(difference: sp.Expr | None, diagrams: Sequence[Diagram]) -> list[sp.Expr]:
    """The phase of each pair of terms of ``difference`` over one another, else the phases of
    ``diagrams``."""
    if difference is not None:
        terms = sp.Add.make_args(sp.expand(difference))
        if len(terms) <= MAX_TERMS:
            turns = [_turns(t) for t in terms]
            found = [sp.expand(a - b) for a, b in itertools.combinations(turns, 2)]
            return [t for t in found if t != 0]
    return [t for d in diagrams for t in _diagram_turns(d)]


def sizes(
    left: Diagram,
    right: Diagram,
    difference: sp.Expr | None,
    entries: Sequence[sp.Expr],
    floors: Mapping[str, int] | None = None,
) -> tuple[dict[str, Any], ...]:
    """The points read from ``difference``, or from ``entries`` and the two diagrams when it is
    None; every other symbol takes its first sample value."""
    from archytaszx.semantics.decide import _free_symbols, _sample_values, dimension_floors

    values = _sample_values(left, right, floors)
    if not values:
        return ()
    (dims_l, mults_l, _), (dims_r, mults_r, _) = _free_symbols(left), _free_symbols(right)
    counts = frozenset(mults_l | mults_r)
    names = {str(n) for n in dims_l | dims_r} - counts
    phases = _phases(difference, (left, right))
    low = dimension_floors(left, right)
    for name, floor in (floors or {}).items():
        low[name] = max(low.get(name, 1), floor)
    boxes = [box for d in (left, right) for box in d.bang_boxes.values()]
    bound = {str(x) for box in boxes for x in (box.index, box.pair_index) if x is not None}
    base: dict[str, Any] = {k: v[0] for k, v in values.items() if k not in bound}
    raised: dict[str, int] = {}
    for symbol in sorted({s for t in phases for s in t.free_symbols}, key=str):
        name = str(symbol.name)
        if name not in names or name not in base:
            continue
        found = _least_dimension(
            [c for t in phases for c in _coefficients(t, symbol)], symbol, low.get(name, 1)
        )
        if found is not None:
            raised[name] = found
    solved = _solved_counts(
        [difference] if difference is not None else entries, counts, {k: 0 for k in counts}
    )
    if difference is None:
        for extra in _changed_counts((left, right), counts, {k: 0 for k in counts}):
            if extra not in solved:
                solved.append(extra)
    least: dict[str, Any] = {k: low.get(k, 1) for k in names if k in base}
    points: list[dict[str, Any]] = []
    for extra in solved:
        start = {**base, **{c: 0 for c in counts}, **extra}
        points += [{**start, **least}, {**start, **raised}]
    if any(v > int(base[k]) for k, v in raised.items()):
        for count in (0, 1, 2) if counts else (0,):
            points.append({**base, **raised, **{c: count for c in counts}})
    unique: list[dict[str, Any]] = []
    for point in points:
        if point not in unique:
            unique.append(point)
    return tuple(unique[:MAX_SIZES])


def shift_sizes(
    left: Diagram,
    right: Diagram,
    floors: Mapping[str, int] | None = None,
    fixed: Mapping[str, int] | None = None,
) -> tuple[tuple[dict[str, Any], str], ...]:
    """The point at which the register shifts ``a`` and ``b`` of the two sides
    (:func:`~archytaszx.semantics.radix_window.shift_of`) differ, and its text: the integers of
    ``a - b`` at values where it is not 0, one digit and the least dimension that does not divide
    it, or at a fixed dimension the least number of digits; the symbols of ``fixed`` at their
    values."""
    from archytaszx.diagram.bangbox import index_symbols
    from archytaszx.semantics.decide import _free_symbols, _sample_values, dimension_floors
    from archytaszx.semantics.radix_window import shift_of

    one, two = shift_of(left), shift_of(right)
    if one is None or two is None or (one[1] != two[1] and 1 not in (one[1], two[1])):
        return ()
    size = one[1] if two[1] == 1 else two[1]
    gap = sp.expand(one[0] - two[0])
    whole = sorted(gap.free_symbols - size.free_symbols, key=str)
    if gap == 0 or not gap.is_polynomial(*gap.free_symbols):
        return ()
    if not all(x.is_integer for x in whole):
        return ()
    dims = {str(x) for d in (left, right) for x in _free_symbols(d)[0]}
    low = {x: 1 if x in dims else 0 for x in map(str, gap.free_symbols | size.free_symbols)}
    for name, floor in {**dimension_floors(left, right), **(floors or {})}.items():
        low[name] = max(low.get(name, 0), floor)
    held = {
        x: sp.Integer(fixed[str(x)])
        for x in gap.free_symbols | size.free_symbols
        if fixed and str(x) in fixed
    }
    whole = [x for x in whole if x not in held]
    ranges = [range(low[str(x)], low[str(x)] + int(sp.degree(gap, x)) + 1) for x in whole]
    free = [x for x in size.free_symbols if x not in held]
    free.sort(key=lambda x: (str(x) not in dims, str(x)))
    if not free:
        return ()
    digits = {x: sp.Integer(max(1, low[str(x)])) for x in free[1:]}
    for picked in itertools.product(*ranges):
        at = {**held, **digits, **dict(zip(whole, map(sp.Integer, picked), strict=True))}
        if gap.xreplace(at) == 0:
            continue
        for value in range(max(1, low[str(free[0])]), MAX_DIMENSION + 1):
            now = {**at, free[0]: sp.Integer(value)}
            apart, over = gap.xreplace(now), size.xreplace(now)
            if apart.is_Integer and int(apart) % int(over) != 0:
                bound = index_symbols(left) | index_symbols(right)
                values = _sample_values(left, right, floors)
                point = {k: v[0] for k, v in values.items() if k not in bound}
                point.update({str(x): int(v) for x, v in now.items()})
                return ((point, f"the shifts {one[0]} and {two[0]} of the register"),)
    return ()


def _shift_points(
    left: Diagram, right: Diagram, restriction: Restriction | None
) -> list[tuple[dict[str, Any], str]]:
    """:func:`shift_sizes` of the families of ``left`` and ``right``, without the symbols that
    ``restriction`` fixes; empty when the point is another one in the symbols of ``restriction``."""
    from archytaszx.semantics.decide import _family
    from archytaszx.semantics.restrict import EQ, to_original

    clauses = () if restriction is None else restriction.clauses
    fixed = {c.symbol: int(c.c) for c in clauses if c.form == EQ}
    out = []
    for point, text in shift_sizes(_family(left), _family(right), None, fixed):
        at = {k: v for k, v in point.items() if k not in fixed}
        if restriction is None or dict(to_original(restriction, at)) == {**point, **fixed}:
            out.append((at, text))
    return out


def shown_values(values: Sequence[int]) -> str:
    """The boundary values ``values`` in words, outputs then inputs."""
    if not values:
        return "with no boundary"
    if len(set(values)) == 1 and len(values) > 1:
        return f"with every boundary value {values[0]}"
    text = ", ".join(map(str, values[:SHOWN])) + (", ..." if len(values) > SHOWN else "")
    return f"at the boundary values ({text}), outputs then inputs"


def _point_text(point: Mapping[str, object]) -> str:
    """``point`` in words."""
    return ", ".join(f"{k} = {v}" for k, v in sorted(point.items()))


def refuted(
    left: Diagram,
    right: Diagram,
    decision: Decision,
    describe: Callable[[Diagram], str] | None = None,
) -> Decision | None:
    """The UNEQUAL decision, with its Lean refutation, of the undecided ``decision`` of
    ``left = right`` at the first of its :func:`sizes` that has one; else ``decision`` with the
    first size at which a side has no diagram, or None."""
    from archytaszx.diagram.mixed import is_pure
    from archytaszx.semantics import decide as dec
    from archytaszx.semantics.boundary import conflict_at
    from archytaszx.semantics.check import DEFAULT_TOLERANCE
    from archytaszx.semantics.lean_net import NetUnsupported
    from archytaszx.semantics.lean_refute import ONLY_POINT, _instantiated_refutation
    from archytaszx.semantics.refute_check import WITNESS
    from archytaszx.semantics.restrict import in_domain, to_original

    restriction: Restriction | None = decision.restriction
    if restriction is not None and restriction.empty:
        restriction = None
    pair = decision.restricted_pair if restriction is not None else (left, right)
    if pair is None:
        return None
    one, two = (dec._family(d) for d in pair)
    if not (is_pure(one) and is_pure(two)):
        return None
    floors = restriction.floors if restriction is not None else None
    if not dec._sample_values(one, two, floors):
        return None
    run = dec._symbolic_match(one, two, floors)
    tensors = run.tensors
    difference = None if run.difference is None else run.difference.to_sympy()
    entries: list[sp.Expr] = []
    if tensors is not None and difference is None:
        entries = [e for t in tensors for e in (t.entry.to_sympy(), *summed_congruences(t))]
    source_text = (
        "difference of the contractions" if difference is not None else "phases and counts"
    )
    points = [
        *_shift_points(left, right, restriction),
        *((p, f"the {source_text}") for p in sizes(one, two, difference, entries, floors)),
    ]
    conflict = ""
    for at, read_from in points:
        for side, name in ((one, "left"), (two, "right")):
            if not conflict and (why := conflict_at(side, at)):
                conflict = f"the {name} side has no diagram at {_point_text(at)}: {why}"
        inside = dec._witness_assignments(one, two, (at,), floors)
        point = dict(at) if restriction is None else to_original(restriction, at)
        if not inside or (restriction is not None and not in_domain(restriction, point)):
            continue
        witness = (
            None
            if tensors is None
            else dec._symbolic_witness(one, two, tensors, inside, DEFAULT_TOLERANCE, floors)
        )
        found: list[tuple[int, ...]] = []
        tokens = ONLY_POINT.set(True), WITNESS.set(found)
        try:
            index = None if witness is None else witness.index
            try:
                source = dec.lean_refutation(
                    left, right, point, describe, index, restriction is not None
                )
            except NetUnsupported:
                if restriction is not None or not (left.bang_boxes or right.bang_boxes):
                    continue
                source = _instantiated_refutation(left, right, point, "main", describe, index)
        except NetUnsupported:
            continue
        finally:
            ONLY_POINT.reset(tokens[0])
            WITNESS.reset(tokens[1])
        values = found[-1] if found else None if witness is None else witness.index
        where = _point_text(point)
        return replace(
            decision,
            verdict=dec.EqualityVerdict.UNEQUAL,
            method=dec.DecisionMethod.SYMBOLIC_WITNESS,
            reason=f"the sides differ at {where}"
            + ("" if values is None else f", {shown_values(values)}")
            + f"; the size read from {read_from}",
            counterexample=MappingProxyType(dict(at)),
            counterexample_original=(
                None if restriction is None else MappingProxyType(dict(point))
            ),
            witness=witness,
            refutation=source,
            stops=(*decision.stops, ("constructed_size", "differ")),
        )
    if not conflict:
        return None
    return replace(
        decision,
        reason=f"{decision.reason}; no size was found at which both sides are diagrams and "
        f"differ ({conflict})",
    )
