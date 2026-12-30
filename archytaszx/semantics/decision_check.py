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

"""The residue check on the pair behind an EQUAL and on the unproved leaves of its proof.

:func:`checked` runs :func:`~archytaszx.semantics.residue_check.residue_check` after a decision and
turns a mismatch into UNKNOWN; :func:`theorem_checks` does the same for a kernel theorem. Counts,
dimensions and integer symbols take small non-negative values inside their declared assumptions
and the claim's clauses; other symbols stay generic. A pass is recorded and proves nothing.
"""

from __future__ import annotations

import bisect
import contextlib
import contextvars
import hashlib
import os
import random
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, replace
from fractions import Fraction
from types import MappingProxyType
from typing import TYPE_CHECKING

import sympy as sp  # type: ignore[import-untyped]

from archytaszx import trace as _trace
from archytaszx.diagram.bangbox import free_mult_symbols, index_symbols
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.ranges import (
    Cond,
    Word,
    at_most,
    both,
    equal,
    hidden,
    num,
    satisfiable,
    subst_cond,
    var,
)
from archytaszx.semantics.residue_check import WORK_LIMIT, ResidueCheck, residue_check

if TYPE_CHECKING:
    from archytaszx.rewrite.rule import DimensionConstraint
    from archytaszx.semantics.decide import Decision
    from archytaszx.semantics.kernel import Symbolic, Theorem
    from archytaszx.semantics.restrict import Clause

__all__ = [
    "ValueCheck",
    "checked",
    "claim_check",
    "mismatch_of",
    "point_check",
    "suspended",
    "theorem_checks",
]

LEAF_KINDS = ("contraction", "path_sum")
"""The inference kinds the kernel accepts on a recomputation of its own."""
_POINTS = 3
_ATTEMPTS = 8
_CHOICES = 9
_SEARCHED = 64
_MARKS = frozenset({"multiplicity"})
"""The engine's own marks among a symbol's assumptions."""
_FLOOR_RE = re.compile(r"(\d+) <= ([A-Za-z_]\w*)")


_SET_SEED = os.environ.get("ARCHYTASZX_CHECK_SEED")

ENABLED: contextvars.ContextVar[bool] = contextvars.ContextVar(
    "decision_check_enabled", default=os.environ.get("ARCHYTASZX_VALUE_CHECK") != "0"
)
"""Whether the check runs; on unless the environment sets ``ARCHYTASZX_VALUE_CHECK=0``."""
SEED: contextvars.ContextVar[int | None] = contextvars.ContextVar(
    "decision_check_seed", default=int(_SET_SEED) if _SET_SEED else None
)
"""A seed in place of the hash of each pair; ``ARCHYTASZX_CHECK_SEED`` sets it."""


@contextmanager
def suspended() -> Iterator[None]:
    """No check inside the block."""
    token = ENABLED.set(False)
    try:
        yield
    finally:
        ENABLED.reset(token)


@dataclass(frozen=True, slots=True)
class ValueCheck:
    """The residue checks of one pair."""

    what: str
    """``pair``, or the leaf's inference kind, ``local`` in front for a part of its sides."""
    status: str
    """``"pass"`` at every point run, ``"mismatch"`` or ``"not run"``."""
    points: tuple[tuple[Mapping[str, int], ResidueCheck], ...] = ()
    """The values and the outcome of each check run to its end."""
    reason: str = ""
    """Why no check ran, or for a pass at counts below 2 only, none at larger ones."""

    def where(self) -> str:
        """The values of every point, ``no free count`` when there are none."""
        shown = [", ".join(f"{k} = {v}" for k, v in at.items()) for at, _ in self.points]
        return "; ".join(dict.fromkeys(s for s in shown if s))

    def text(self) -> str:
        """The record in one line."""
        where = self.where()
        at = f" at {where}" if where else ""
        if self.status == "not run":
            return f"{self.what}: not run ({self.reason})"
        found = self.points[-1][1]
        primes = ", ".join(map(str, found.primes))
        if self.status == "mismatch":
            values = ", ".join(f"{k} = {v}" for k, v in self.points[-1][0].items())
            here = f" at {values}" if values else ""
            if not found.residues:
                return f"{self.what}: {found.reason}{here}"
            a, b = found.residues[-1]
            return (
                f"{self.what}: the sides differ{here}: residues {a} and {b} modulo "
                f"{found.primes[-1]} (seed {found.seed})"
            )
        bound = max(c.bound or 0.0 for _, c in self.points)
        return f"{self.what}: passed{at} (primes {primes}, seed {found.seed}, bound {bound:.1e})"


# -- values ---------------------------------------------------------------------------------


class _NoValues(Exception):
    """A symbol the check gives no value, as the message says."""


def _allowed(symbols: Iterable[sp.Symbol], value: int) -> bool:
    """Whether ``value`` satisfies every declared assumption of ``symbols``."""
    number = sp.Integer(value)
    return all(
        getattr(number, f"is_{name}", None) is fact
        for symbol in symbols
        for name, fact in symbol.assumptions0.items()
        if name not in _MARKS
    )


def _covers(clause: Clause, value: int) -> bool:
    """Whether ``value`` lies in ``clause``'s set."""
    from archytaszx.semantics.restrict import AFFINE, EQ, FINITE, GE

    if clause.form == FINITE and clause.values:
        return Fraction(value) in clause.values
    if clause.domain is None and clause.form not in (EQ, GE, AFFINE):
        raise _NoValues(f"the clause {clause.text()} is not read")
    return clause.contains(value)


def _generic(name: str, symbols: Iterable[sp.Symbol], clauses: Iterable[Clause]) -> None:
    """Raise unless a non-integer symbol ranges over an interval or everything."""
    for symbol in symbols:
        for kind in ("rational", "algebraic", "imaginary", "zero", "infinite"):
            if getattr(symbol, f"is_{kind}"):
                raise _NoValues(f"{name} is declared {kind}")
    for c in clauses:
        d = c.domain
        if (
            d is None
            or d.q
            or d.step is not None
            or c.values
            or (d.lo is not None and d.lo == d.hi)
        ):
            raise _NoValues(f"{name} is restricted to {c.text() or 'a side condition'}")


def _choices(
    left: Diagram, right: Diagram, clauses: Sequence[Clause], floors: Mapping[str, int]
) -> tuple[dict[str, list[int]], frozenset[str]]:
    """The first allowed values of each count, dimension and integer symbol, and which of them
    are dimensions."""
    from archytaszx.semantics.decide import _free_symbols, _symbol_table

    hidden = index_symbols(left) | index_symbols(right)
    sorts = [_free_symbols(side) for side in (left, right)]
    dims = (sorts[0][0] | sorts[1][0]) - hidden
    counts = (sorts[0][1] | sorts[1][1]) - hidden
    out: dict[str, list[int]] = {}
    for name, symbols in sorted(_symbol_table(left, right).items()):
        if name in hidden:
            continue
        own = [c for c in clauses if c.symbol == name]
        if name not in dims | counts and not any(s.is_integer for s in symbols):
            _generic(name, symbols, own)
            continue
        least = max(floors.get(name, 0), 1 if name in dims else 0)
        found = [
            v
            for v in range(least, least + _SEARCHED)
            if _allowed(symbols, v) and all(_covers(c, v) for c in own)
        ][:_CHOICES]
        if not found:
            raise _NoValues(f"no value of {name} below {least + _SEARCHED} is allowed")
        if name in dims and found[0] == 1 and len(found) > 1:
            found = [*found[1:], 1]
        out[name] = found
    return out, frozenset(dims - counts)


def _attempts(
    choices: Mapping[str, list[int]], dims: frozenset[str], seed: int
) -> Iterator[dict[str, int]]:
    """Assignments to try: all counts 2, counts and dimensions apart, the least values, then
    random ones."""
    rng = random.Random(seed)
    seen: list[dict[str, int]] = []
    for trial in range(_ATTEMPTS):
        at = {}
        for i, (name, values) in enumerate(choices.items()):
            if trial == 0:
                pick = 0 if name in dims else 2
            elif trial == 1:
                pick = 1 if name in dims else 3 + i
            elif trial == 2:
                pick = 0
            else:
                pick = rng.randrange(3 if name in dims else len(values))
            at[name] = values[min(pick, len(values) - 1)]
        if at not in seen:
            seen.append(at)
            yield at


# -- one pair -------------------------------------------------------------------------------


def _at_values(
    left: Diagram, right: Diagram, clauses: Sequence[Clause]
) -> tuple[Diagram, Diagram, Sequence[Clause]]:
    """The sides with each non-integer symbol of a ``= v`` clause substituted, and the other
    clauses."""
    from archytaszx.semantics.decide import _symbol_table
    from archytaszx.semantics.restrict import EQ, Restriction, subst_one

    table = _symbol_table(left, right)
    fixed = tuple(
        c
        for c in clauses
        if c.form == EQ and c.kind and not any(s.is_integer for s in table.get(c.symbol, ()))
    )
    if not fixed:
        return left, right, clauses
    at = Restriction(fixed)
    return subst_one(left, at), subst_one(right, at), [c for c in clauses if c not in fixed]


_MOST = 1 << 20


def _with_copies(left: Diagram, right: Diagram) -> Cond:
    """A copy of every general box of a pair, or of the first boxes that can have one together."""
    out = both()
    for i, d in enumerate((left, right)):
        if d.family is None:
            continue
        for j, box in enumerate(d.family.boxes):
            if any(isinstance(v, Word) for v in box.range.vars):
                continue
            names = {n: var(hidden(n, 2 * j + i)) for n in box.range.names}
            here = subst_cond(box.range.at(box.range.vars), names)
            if satisfiable(d.family.assumed, out, here):
                out = both(out, here)
    return out


def least_counts(left: Diagram, right: Diagram, filled: bool = False) -> dict[str, int] | None:
    """The smallest counts of the general boxes of a pair that the conditions allow, below
    :data:`_MOST`: the least largest one, then each in name order; ``filled`` asks for a copy of
    every box."""
    families = [d.family for d in (left, right) if d.family is not None]
    names = sorted({n for f in families for n in f.counts})
    assumed = both(*(f.assumed for f in families))
    if filled:
        assumed = both(assumed, _with_copies(left, right))

    def least(within: Callable[[int], Cond]) -> int | None:
        high = 1
        while not satisfiable(assumed, within(high)):
            high *= 2
            if high > _MOST:
                return None
        return bisect.bisect_left(range(high), True, key=lambda k: satisfiable(assumed, within(k)))

    top = least(lambda k: both(*(at_most(var(n), num(k)) for n in names)))
    if top is None:
        return None
    assumed = both(assumed, *(at_most(var(n), num(top)) for n in names))
    at = {}
    for n in names:
        found = least(lambda k, n=n: at_most(var(n), num(k)))  # type: ignore[misc]
        assert found is not None
        at[n] = found
        assumed = both(assumed, equal(var(n), num(found)))
    return at


def _at_small_counts(
    left: Diagram, right: Diagram
) -> tuple[dict[str, int], Diagram, Diagram] | None:
    """The counts of the general boxes of a pair, all 2, 1 or 3, else :func:`least_counts`, and
    the pair expanded there; counts at which a scalar has no value are passed over."""
    from archytaszx.algebra.scalar import ScalarGrammarError
    from archytaszx.diagram.bangbox import BangBoxDomainError

    names = {n for d in (left, right) if d.family is not None for n in d.family.open}
    for value in (2, 1, 3):
        at = dict.fromkeys(sorted(names), value)
        with contextlib.suppress(BangBoxDomainError, ScalarGrammarError):
            return at, left.substitute(at), right.substitute(at)
    least = least_counts(left, right)
    if least is not None:
        at = {n: least.get(n, 2) for n in sorted(names)}
        with contextlib.suppress(BangBoxDomainError, ScalarGrammarError):
            return at, left.substitute(at), right.substitute(at)
    return None


def _check_pair(
    what: str,
    left: Diagram,
    right: Diagram,
    clauses: Sequence[Clause],
    work: int,
    floors: Mapping[str, int] | None = None,
    equations: Sequence[sp.Expr] = (),
    channels: bool = False,
) -> tuple[ValueCheck, int]:
    """The check of ``left = right`` at up to :data:`_POINTS` points where ``equations`` vanish,
    with at most ``work`` units, and the units used; a pair with general boxes expanded at small
    counts."""
    if left.family is not None or right.family is not None:
        expanded = _at_small_counts(left, right)
        if expanded is None:
            return ValueCheck(
                what,
                "not run",
                (),
                "no allowed counts with few copies and a value for every scalar",
            ), 0
        at, a, b = expanded
        clauses = [c for c in clauses if c.symbol not in at]
        whole, used = _check_pair(what, a, b, clauses, work, floors, equations, channels)
        shown = tuple((MappingProxyType({**at, **dict(p)}), c) for p, c in whole.points)
        return replace(whole, points=shown), used
    left, right, clauses = _at_values(left, right, clauses)
    try:
        choices, dims = _choices(left, right, clauses, floors or {})
    except _NoValues as exc:
        return ValueCheck(what, "not run", (), str(exc)), 0
    seed = SEED.get()
    names = hashlib.sha256(repr(sorted(choices.items())).encode()).digest()
    points: list[tuple[Mapping[str, int], ResidueCheck]] = []
    used, reason = 0, ""
    start = int.from_bytes(names[:8], "big") if seed is None else seed
    attempts = list(_attempts(choices, dims, start))
    wanted = min(_POINTS, len(attempts))
    for at in attempts:
        if any(e.subs({s: at.get(s.name, s) for s in e.free_symbols}) != 0 for e in equations):
            reason = reason or "no drawn point meets the assumed dimension equations"
            continue
        share = (work - used) // (wanted - len(points))
        found = residue_check(left, right, at, seed=seed, work=share, channels=channels)
        used += min(found.work, share)
        if found.status == "not run":
            reason = reason or found.reason
            if used >= work:
                break
            continue
        points.append((at, found))
        if found.status == "mismatch":
            return ValueCheck(what, "mismatch", tuple(points)), used
        if len(points) == wanted:
            break
    if not points:
        return ValueCheck(what, "not run", (), reason), used
    counts = free_mult_symbols(left) | free_mult_symbols(right)
    copied = any(all(at.get(n, 2) >= 2 for n in counts) for at, _ in points)
    return ValueCheck(what, "pass", tuple(points), "" if copied else reason), used


# -- proofs and decisions -------------------------------------------------------------------


def _theorems(proof: object) -> list[Theorem]:
    """The kernel theorems a decision's proof is made of."""
    from archytaszx.semantics import kernel

    if isinstance(proof, kernel.Theorem):
        return [proof]
    if isinstance(proof, kernel.RestrictedProof):
        return _theorems(proof.proof)
    if isinstance(proof, kernel.FiniteProof):
        return [t for _, one in proof.instances for t in _theorems(one)]
    if isinstance(proof, kernel.SizesProof):
        return [t for one in (proof.channels, *proof.sizes) for t in _theorems(one)]
    return []


def _leaves(proof: object) -> list[Theorem]:
    """The leaves of :data:`LEAF_KINDS` below ``proof``, each once, in proof order."""
    out: list[Theorem] = []
    seen: set[int] = set()
    todo = _theorems(proof)[::-1]
    while todo:
        t = todo.pop()
        if id(t) in seen:
            continue
        seen.add(id(t))
        if t.inference.kind in LEAF_KINDS:
            out.append(t)
        todo.extend(reversed(t.inference.premises))
    return out


def _conditions(theorem: Theorem | Symbolic) -> tuple[dict[str, int], str]:
    """The dimension floors among a theorem's assumptions, and the first other assumption."""
    floors: dict[str, int] = {}
    for text in theorem.assumptions:
        found = _FLOOR_RE.fullmatch(text)
        if found is None:
            return floors, text
        floors[found[2]] = max(int(found[1]), floors.get(found[2], 0))
    return floors, ""


def _has_discard(*sides: Diagram) -> bool:
    """Whether a side holds a discard at some size."""
    return not all(side.is_pure() for side in sides)


def _check_theorem(what: str, theorem: Theorem | Symbolic, work: int) -> tuple[ValueCheck, int]:
    """The check of the two sides of ``theorem``, of its cut-out parts for a local leaf."""
    left, right = theorem.lhs, theorem.rhs
    inference = getattr(theorem, "inference", None)
    parts = inference.data.get("parts") if inference is not None and what != "pair" else None
    if isinstance(parts, tuple):
        what, (left, right) = f"local {what}", parts
    floors, other = _conditions(theorem)
    if other:
        return ValueCheck(what, "not run", (), f"conditional on {other}"), 0
    return _check_pair(
        what, left, right, theorem.domain, work, floors, channels=_has_discard(left, right)
    )


def _leaf_checks(
    proof: object, work: int, whole: tuple[Diagram, Diagram, ValueCheck]
) -> list[ValueCheck]:
    """The check of each leaf with ``work`` units shared; the check ``whole`` stands for a leaf
    on the same two diagrams."""
    out: list[ValueCheck] = []
    leaves = _leaves(proof)
    for i, leaf in enumerate(leaves):
        kind = leaf.inference.kind
        if leaf.lhs is whole[0] and leaf.rhs is whole[1] and "parts" not in leaf.inference.data:
            out.append(replace(whole[2], what=kind))
            continue
        found, used = _check_theorem(kind, leaf, work // (len(leaves) - i))
        work -= used
        out.append(found)
        if found.status == "mismatch":
            break
    return out


def rests_on(pair: ValueCheck, proof: object) -> str:
    """What a claim rests on when its ``pair`` was compared at no value or only at counts below
    2, else empty."""
    from archytaszx.semantics.kernel import RestrictedProof, Theorem

    if not pair.reason or pair.status == "mismatch":
        return ""
    held = proof.proof if isinstance(proof, RestrictedProof) else proof
    if isinstance(held, Theorem):
        basis = "the kernel proof"
    else:
        basis = "the method" if proof is None else "the proof"
    if pair.status == "pass":
        ran = f"value check only at {pair.where()}, not at larger counts"
    else:
        ran = "no value check"
    return f"{ran} ({pair.reason}): the answer rests on {basis} alone"


def theorem_checks(theorem: Theorem | Symbolic, work: int = WORK_LIMIT) -> tuple[ValueCheck, ...]:
    """The checks of a theorem's own pair, then of the leaves of a kernel theorem; none when the
    check is off."""
    if not ENABLED.get():
        return ()
    with _trace.span("kernel.value_check"):
        share = work // 2 if _leaves(theorem) else work
        first, used = _check_theorem("pair", theorem, share)
        if first.status == "mismatch":
            return (first,)
        whole = (theorem.lhs, theorem.rhs, first)
        return (first, *_leaf_checks(theorem, work - used, whole))


def mismatch_of(checks: Iterable[ValueCheck]) -> ValueCheck | None:
    """The first mismatch among ``checks``."""
    return next((c for c in checks if c.status == "mismatch"), None)


def claim_check(
    left: Diagram,
    right: Diagram,
    clauses: Sequence[Clause] = (),
    assumptions: Iterable[DimensionConstraint] = (),
    channels: bool = False,
) -> ValueCheck:
    """The check of the claim ``left = right`` under ``clauses`` and assumed equations."""
    equations = [c.assumed.to_sympy() - c.equal_to.to_sympy() for c in assumptions]
    with _trace.span("prove.value_check"):
        return _check_pair("pair", left, right, clauses, WORK_LIMIT, None, equations, channels)[0]


def point_check(
    pairs: Sequence[tuple[Mapping[str, int], Diagram, Diagram]], channels: bool = False
) -> ValueCheck:
    """The check of each pair of diagrams, given with the values it stands for."""
    points: list[tuple[Mapping[str, int], ResidueCheck]] = []
    reason = ""
    with _trace.span("prove.value_check"):
        for at, left, right in pairs:
            found = residue_check(
                left, right, {}, seed=SEED.get(), work=WORK_LIMIT // len(pairs), channels=channels
            )
            if found.status == "not run":
                reason = reason or found.reason
                continue
            points.append((at, found))
            if found.status == "mismatch":
                return ValueCheck("pair", "mismatch", tuple(points))
    if not points:
        return ValueCheck("pair", "not run", (), reason)
    return ValueCheck("pair", "pass", tuple(points))


def checked(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    work: int = WORK_LIMIT,
    channels: bool = False,
) -> Decision:
    """``decision`` of ``left = right`` with its :attr:`Decision.checks` when it claims equality;
    UNKNOWN without its proof when one of them is a mismatch. ``channels`` marks an equality of
    the doubled diagrams at every size."""
    from archytaszx.semantics.decide import EqualityVerdict

    if not ENABLED.get() or not decision.claims_equal:
        return decision
    clauses = () if decision.restriction is None else decision.restriction.clauses
    equations = [c.assumed.to_sympy() - c.equal_to.to_sympy() for c in decision.assumptions]
    share = work // 2 if _leaves(decision.proof) else work
    with _trace.span("decide.value_check"):
        first, used = _check_pair(
            "pair", left, right, clauses, share, decision.floors_used, equations, channels
        )
        checks = [first]
        if first.status != "mismatch":
            checks += _leaf_checks(decision.proof, work - used, (left, right, first))
    bad = mismatch_of(checks)
    if bad is None:
        rests = rests_on(first, decision.proof)
        reason = f"{decision.reason}; {rests}" if rests else decision.reason
        return replace(decision, reason=reason, checks=tuple(checks))
    return replace(
        decision,
        verdict=EqualityVerdict.UNKNOWN,
        reason=f"{decision.reason}; withdrawn by the value check, {bad.text()}",
        stops=(*decision.stops, ("value_check", "mismatch")),
        proof=None,
        induction_proof=None,
        certificates=(),
        checks=tuple(checks),
    )
