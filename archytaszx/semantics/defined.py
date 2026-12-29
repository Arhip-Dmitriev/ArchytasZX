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

"""The values at which every scalar, weight and phase of a diagram is defined."""

from __future__ import annotations

import itertools
import math
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase
from archytaszx.algebra.zeros import _exponential_zeros, _factors, _rational, can_vanish
from archytaszx.diagram.graph import Diagram

if TYPE_CHECKING:
    from archytaszx.semantics.restrict import Clause, Restriction

__all__ = [
    "Defined",
    "can_vanish",
    "cancelled",
    "counts_where",
    "defined_conditions",
    "defined_text",
    "excluded_counts",
    "holds_where",
    "needed_conditions",
    "open_conditions",
    "undefined_at",
    "undefined_expression",
    "unstated",
]


@dataclass(frozen=True, slots=True)
class Defined:
    """``base != 0``, or ``exponent >= 0`` when one is given; ``ranges`` maps each index symbol
    in them, from 1, to its dimension."""

    base: sp.Expr
    exponent: sp.Expr | None = None
    ranges: tuple[tuple[sp.Symbol, sp.Expr], ...] = ()

    @property
    def excluded(self) -> tuple[sp.Symbol, sp.Integer] | None:
        """``(x, v)`` when the condition is ``x != v`` for an integer symbol ``x``."""
        found = self.base.free_symbols
        if self.exponent is not None or self.ranges or len(found) != 1:
            return None
        (x,) = found
        if not x.is_integer or not self.base.is_polynomial(x) or sp.degree(self.base, x) != 1:
            return None
        root = -self.base.subs(x, 0) / self.base.coeff(x, 1)
        return (x, root) if root.is_Integer else None

    @property
    def free_symbols(self) -> frozenset[str]:
        """The names of the symbols, the indices excluded."""
        exprs = [self.base, *(d for _, d in self.ranges)]
        if self.exponent is not None:
            exprs.append(self.exponent)
        bound = {x for x, _ in self.ranges}
        return frozenset(str(s.name) for e in exprs for s in e.free_symbols - bound)

    def text(self) -> str:
        """The condition as the claims print it."""
        point = self.excluded
        if point is not None:
            return f"{point[0]} != {point[1]}"
        parts = [] if self.base == 0 else [f"{_shown(self.base)} != 0"]
        if self.exponent is not None:
            parts.append(f"{_shown(self.exponent)} >= 0")
        said = " or ".join(parts)
        if self.ranges:
            said += " for every " + ", ".join(
                f"1 <= {_index(x)} < {_shown(d)}" for x, d in self.ranges
            )
        return said

    def holds(self, values: Mapping[str, object]) -> bool | None:
        """Whether the condition holds at ``values``; True when a symbol stays free, None when
        its zeros among the index values are not found."""
        at = {
            s: sp.sympify(values[str(s.name)])
            for e in (self.base, self.exponent or sp.Integer(0), *(d for _, d in self.ranges))
            for s in e.free_symbols
            if str(s.name) in values
        }
        sizes = [(x, sp.sympify(d).xreplace(at)) for x, d in self.ranges]
        base = self.base.xreplace(at)
        if any(not d.is_Integer for _, d in sizes) or base.free_symbols - {x for x, _ in sizes}:
            return True
        if not sizes:
            return self._at(at)
        found: Iterable[tuple[int, ...]] | None = None
        if len(sizes) == 1:
            ((x, size),) = sizes
            zeros = _integer_zeros(base, x)
            found = None if zeros is None else [(r,) for r in zeros if 1 <= r < size]
        if found is None:
            if math.prod(int(d) for _, d in sizes) > INDEX_POINTS:
                return None
            found = itertools.product(*(range(1, int(d)) for _, d in sizes))
        return all(
            self._at({**at, **{x: sp.Integer(v) for (x, _), v in zip(sizes, point, strict=True)}})
            for point in found
        )

    def refusal(self, values: Mapping[str, object]) -> str:
        """Why no value is compared at ``values``, where the condition is not known to hold."""
        if self.holds(values) is None:
            return f"not decided whether a scalar is defined ({self.text()})"
        return f"a scalar is undefined ({self.text()} fails)"

    def _at(self, point: Mapping[sp.Symbol, sp.Expr]) -> bool:
        base = sp.sympify(self.base).xreplace(dict(point))
        if base.is_zero is None and not base.free_symbols:
            base = sp.simplify(base)
        if not base.is_zero:
            return True
        if self.exponent is None:
            return False
        return bool(sp.sympify(self.exponent).xreplace(dict(point)).is_negative) is False


INDEX_POINTS = 1024
"""Most index values at which a condition whose zeros have no closed form is evaluated."""


def _integer_zeros(base: sp.Expr, x: sp.Symbol) -> list[int] | None:
    """The integer zeros of ``base`` from 0 on, None when its form is another."""
    if base.is_polynomial(x):
        poly = sp.Poly(base, x)
        if poly.is_zero or not _rational(poly):
            return None
        return [int(r) for r in poly.ground_roots() if r.is_Integer and r >= 0]
    return _exponential_zeros(base, x)


def _index(x: sp.Symbol) -> str:
    return {INDEX: "k", INDEX2: "k2"}.get(x, str(x))


def _shown(e: sp.Expr) -> str:
    named = e.xreplace({INDEX: sp.Symbol("k"), INDEX2: sp.Symbol("k2")})
    return str(named).replace("**", "^")


_Ranges = tuple[tuple[sp.Symbol, sp.Expr], ...]


def _named_expressions(diagram: Diagram) -> Iterator[tuple[str, sp.Expr, _Ranges]]:
    """Every scalar, weight and phase of ``diagram`` as its kind, its expression and the ranges
    of its index symbols."""
    yield "scalar", diagram.scalar.to_sympy(), ()
    yield from diagram.divisors
    diagram = diagram.carrier
    for box in diagram.bang_boxes.values():
        if box.copy_scalar is not None:
            yield "scalar", box.copy_scalar.to_sympy(), ()
    for node in diagram.nodes.values():
        vector = node.phase
        if vector is None:
            continue
        size = vector.dim.to_sympy()
        if isinstance(vector, PairPhase):
            pair_ranges = ((INDEX, size), (INDEX2, vector.dim2.to_sympy()))
            yield "phase", vector.pair.to_sympy_turns(), pair_ranges
            continue
        if vector.stored_rule is not None:
            yield "phase", vector.stored_rule.to_sympy_turns(), ((INDEX, size),)
        else:
            for phase in vector.entries().values():
                yield "phase", phase.to_sympy_turns(), ()
        if vector.weight_rule is not None:
            yield "weight", vector.weight_rule.to_sympy(), ((INDEX, size),)
        for weight in vector.weights().values():
            yield "weight", weight.to_sympy(), ()


def defined_conditions(*diagrams: Diagram) -> tuple[Defined, ...]:
    """The conditions under which every scalar, weight and phase of ``diagrams`` is defined,
    without those that always hold."""
    out: dict[Defined, None] = {}
    seen: set[tuple[sp.Expr, _Ranges]] = set()
    for diagram in diagrams:
        for _, expr, ranges in _named_expressions(diagram):
            if expr.is_number or (expr, ranges) in seen:
                continue
            seen.add((expr, ranges))
            out.update(dict.fromkeys(_conditions(expr, ranges)))
    return tuple(out)


def _conditions(expr: sp.Expr, ranges: _Ranges) -> Iterator[Defined]:
    """The conditions under which every power in ``expr`` is defined."""
    for power in sorted(expr.atoms(sp.Pow), key=str):
        base, exponent = power.args
        if exponent.is_nonnegative:
            continue
        kept = None if exponent.is_negative else exponent
        for factor in _factors(base):
            used = factor.free_symbols | (kept.free_symbols if kept is not None else set())
            found = Defined(factor, kept, tuple(r for r in ranges if r[0] in used))
            if found.free_symbols or found.holds({}) is not True:
                yield found


def cancelled(
    diagram: Diagram, divisors: Iterable[tuple[str, sp.Expr, _Ranges]]
) -> list[tuple[str, sp.Expr, _Ranges]]:
    """The ``divisors`` whose conditions the diagram does not state."""
    stated = {c.text() for c in defined_conditions(diagram)}
    return [
        (kind, power, ranges)
        for kind, power, ranges in divisors
        if any(c.text() not in stated for c in _conditions(power, ranges))
    ]


def defined_text(*diagrams: Diagram, clauses: Sequence[Clause] = ()) -> str:
    """``n != 0, d != 2``: the conditions of :func:`defined_conditions` that ``clauses`` leave
    open, empty when none."""
    return ", ".join(
        sorted({c.text() for c in defined_conditions(*diagrams) if not _covered(c, clauses)})
    )


def _covered(condition: Defined, clauses: Sequence[Clause]) -> bool:
    """Whether a clause leaves out the one value that ``condition`` excludes."""
    point = condition.excluded
    return point is not None and any(
        c.symbol == str(point[0]) and not c.contains(int(point[1])) for c in clauses
    )


def _under(condition: Defined, clauses: Sequence[Clause]) -> Iterator[Defined]:
    """What ``condition`` leaves to state under ``clauses``, in their own symbols."""
    from archytaszx.semantics.restrict import EQ, MULTIPLICITY

    symbols = {str(s): s for e in (condition.base, condition.exponent) if e for s in e.free_symbols}
    fixed: dict[sp.Symbol, sp.Expr] = {}
    shifted: dict[sp.Symbol, sp.Expr] = {}
    for clause in clauses:
        x = symbols.get(clause.symbol)
        if x is None:
            continue
        if clause.form == EQ:
            fixed[x] = sp.sympify(clause.c)
        elif clause.substitutes and clause.kind == MULTIPLICITY and clause.fresh:
            fresh = sp.Symbol(clause.fresh, integer=True, nonnegative=True)
            shifted[x] = clause.a * fresh + clause.c
    exponent = None if condition.exponent is None else condition.exponent.xreplace(fixed)
    if exponent is not None and exponent.xreplace(shifted).is_nonnegative:
        return
    ranges = tuple((x, sp.sympify(d).xreplace(fixed)) for x, d in condition.ranges)
    for factor in _factors(condition.base.xreplace(fixed)):
        if _factors(factor.xreplace(shifted)):
            yield Defined(factor, exponent, ranges)


def open_conditions(left: Diagram, right: Diagram, clauses: Sequence[Clause] = ()) -> list[Defined]:
    """What the conditions of :func:`defined_conditions` leave to state under ``clauses``."""
    found = (u for c in defined_conditions(left, right) for u in _under(c, clauses))
    return [c for c in found if not _covered(c, clauses)]


def needed_conditions(
    left: Diagram, right: Diagram, clauses: Sequence[Clause] = ()
) -> list[Defined]:
    """:func:`open_conditions` without those that another of them implies."""

    def form(c: Defined) -> object:
        return frozenset({sp.expand(c.base), sp.expand(-c.base)}), c.ranges

    conditions = open_conditions(left, right, clauses)
    always = {form(c) for c in conditions if c.exponent is None}
    return [c for c in conditions if c.exponent is None or form(c) not in always]


def excluded_counts(left: Diagram, right: Diagram, count: str) -> list[int] | None:
    """The values from 0 on of ``count`` at which a scalar, weight or phase of the sides is
    undefined, sorted; None when a condition is no single value of it."""
    points = [c.excluded for c in needed_conditions(left, right)]
    if any(p is None or p[0].name != count for p in points):
        return None
    return sorted({int(p[1]) for p in points if p is not None and p[1] >= 0})


def unstated(
    source: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    clauses: Sequence[Clause] = (),
    var: Callable[[str], str] = str,
) -> str:
    """The conditions of ``pair`` under ``clauses`` that a theorem ``name`` or ``name_diagrams`` of
    the Lean file ``source`` does not state, empty when none: ``x != v`` as itself or by a bound
    of ``x``, another one as a hypothesis ``h_def``, all by the propositions ``Defined``. Of
    several such theorems those in the outermost namespace count."""
    conditions = needed_conditions(*pair, clauses)
    if not conditions:
        return ""
    said = _statements(source, name)
    declared = re.findall(r"^axiom (Defined\w*) :", source, re.MULTILINE)
    if said and declared and all(set(declared) <= set(re.findall(r"\w+", t)) for t in said):
        return ""
    left = {c.text() for c in conditions} if not said else set()
    for text in said:
        rest = [c for c in conditions if not _bounded(c, text, var)]
        held = [_enclosed(text[m.end() :]) for m in re.finditer(r"\(h_(?:def|base)\d+ : ", text)]
        others = sum(1 for h in held if not re.fullmatch(r"[\w']+ ≠ -?\d+", h.strip()))
        if others < len(rest):
            left |= {c.text() for c in rest}
    return ", ".join(sorted(left))


def _statements(source: str, name: str) -> list[str]:
    """The statements of the theorems ``name`` and ``name_diagrams`` of ``source`` that stand in
    the fewest namespaces."""
    theorem = rf"theorem {re.escape(name)}(?:_diagrams)?(?![\w'.])(.*?):="
    found: dict[int, list[str]] = {}
    spaces: list[str] = []
    for m in re.finditer(
        rf"^(?:namespace (\S+)|end (\S+)|{theorem})", source, re.MULTILINE | re.DOTALL
    ):
        if m[1]:
            spaces.append(m[1])
        elif m[2]:
            if spaces and spaces[-1] == m[2]:
                spaces.pop()
        else:
            found.setdefault(sum(s.count(".") + 1 for s in spaces), []).append(m[3])
    return found[min(found)] if found else []


def _enclosed(text: str) -> str:
    """``text`` up to the bracket that closes one opened before it."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if depth < 0:
            return text[:i]
    return text


def _bounded(condition: Defined, text: str, var: Callable[[str], str]) -> bool:
    """Whether ``text`` states ``x ≠ v``, or a lower bound of ``x`` above ``v``, in a text without
    ``∨`` and ``¬``."""
    point = condition.excluded
    if point is None or "∨" in text or "¬" in text:
        return False
    x, value = rf"{re.escape(var(point[0].name))}(?![\w'])", int(point[1])
    if re.search(rf"(?<![\w'.]){x} ≠ {value}(?!\d)", text):
        return True
    bounds = re.findall(rf"(?<![\w.])(\d+) ([<≤]) {x}(?! *[-+*/^])", text)
    return any(int(lo) + (sign == "<") > value for lo, sign in bounds)


def holds_where(left: Diagram, right: Diagram, restriction: Restriction | None = None) -> str:
    """``; holds where the scalars are defined: n != 0`` for a claim of the pair under
    ``restriction``, empty when they always are."""
    clauses = () if restriction is None else restriction.clauses
    found = [u for c in defined_conditions(left, right) for u in _under(c, clauses)]
    text = ", ".join(sorted({c.text() for c in open_conditions(left, right, clauses)}))
    if not text:
        return ""
    fixed = {c.symbol for c in clauses}
    sizes = {k: v for d in (left, right) for k, v in d.parameters.items() if k not in fixed}
    missed = {
        name for c in found if c.holds(sizes) is False for name in c.free_symbols if name in sizes
    }
    at = ", ".join(f"{name} = {sizes[name]}" for name in sorted(missed))
    note = f" (not at the written {at})" if at else ""
    return f"; holds where the scalars are defined: {text}{note}"


def counts_where(left: Diagram, right: Diagram, restriction: Restriction | None = None) -> str:
    """``; for n >= 3, where no box has a negative count`` for a claim of the pair with the
    clauses of ``restriction`` put in, empty when none ever has; KernelError when a count is
    not allowed there or no such least count is found."""
    from archytaszx.semantics.kernel import KernelError, box_floors
    from archytaszx.semantics.restrict import EQ, FINITE, GE, Restriction

    clauses = () if restriction is None else tuple(restriction.clauses)
    if any(c.form == FINITE for c in clauses):
        return ""
    fixed = Restriction(tuple(c for c in clauses if c.form == EQ))
    try:
        floors = box_floors(left, right, clauses)
    except KernelError as exc:
        if fixed.empty:
            raise
        raise KernelError(f"a box count is not allowed at {fixed.text()}: {exc}") from exc
    shifts = {c.fresh: c for c in clauses if c.form == GE and c.fresh}
    names = []
    for floor in floors:
        shift = shifts.get(floor.symbol)
        low = floor.domain.lo if floor.domain is not None else None
        names.append(
            floor.text() if shift is None or low is None else f"{shift.symbol} >= {shift.c + low}"
        )
    return f"; for {', '.join(names)}, where no box has a negative count" if names else ""


def undefined_at(values: Mapping[str, object], *diagrams: Diagram) -> str:
    """The first condition of ``diagrams`` that fails at ``values``, empty when none does."""
    return next((c.text() for c in defined_conditions(*diagrams) if c.holds(values) is False), "")


KINDS = ("scalar", "phase", "weight")


def undefined_expression(
    diagram: Diagram, values: Mapping[str, object], kinds: Sequence[str] = KINDS
) -> str:
    """``the phase k/n is undefined at n = 0 (n != 0 fails)`` for the first scalar, phase or
    weight of ``diagram`` with a condition that fails at ``values``, empty when none does."""
    seen: set[tuple[sp.Expr, _Ranges]] = set()
    for kind, expr, ranges in _named_expressions(diagram):
        if kind not in kinds or (expr, ranges) in seen or not expr.free_symbols:
            continue
        seen.add((expr, ranges))
        for condition in _conditions(expr, ranges):
            if condition.holds(values) is False:
                names = sorted(name for name in condition.free_symbols if name in values)
                at = (
                    " at " + ", ".join(f"{name} = {values[name]}" for name in names)
                    if names
                    else ""
                )
                return f"the {kind} {_shown(expr)} is undefined{at} ({condition.text()} fails)"
    return ""
