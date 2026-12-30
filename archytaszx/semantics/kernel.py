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

"""The proof kernel: :class:`Theorem` values built only by its inference rules, and their
export to Lean 4.

A :class:`Theorem` states ``lhs = rhs`` for diagrams, every free multiplicity universally
quantified over the naturals; for diagrams with a discard, equality of their CPMs. A box whose
multiplicity is negative below ``x = v`` puts the side clause ``x >= v`` in the theorem's
``domain``; one negative under every floor of one symbol is refused. Only these rules build one:

* :func:`refl` -- ``d = d``;
* :func:`rule` -- ``d = d'`` for one recorded rewrite step, re-applied by the engine at a
  match the matcher rediscovers in ``d``; a pure rule's step may consume no discard;
* :func:`iso` -- ``a = b`` when their comparison views are isomorphic;
* :func:`contraction` -- ``a = b`` when their symbolic contractions agree, every symbol formal;
  :func:`local_contraction` -- the same for the parts of ``a`` and ``b`` off two regions that
  read as one diagram through cut wires in the same places;
* :func:`path_sum` -- ``a = b`` when their path sums reduce to one form; exported through the
  path-sum network proof of :mod:`archytaszx.semantics.lean_pathsum` when it covers the pair;
* :func:`congr` -- ``c = c'`` from ``a = b`` when a region of ``c`` reads as ``a`` through
  its cut wires and ``c'`` has it replaced by ``b``;
* :func:`symm`, :func:`trans` -- ``trans`` needs the middle diagrams identical id for id;

:func:`congr`, :func:`symm` and :func:`trans` keep each premise's restricting clauses
(:func:`restricting`) in their theorem's ``domain``; :func:`induction` keeps those not on its
index, step or offset symbol and refuses the rest; :func:`shift`, :func:`lift`, :func:`periodic`
and :func:`subst` refuse a premise restricted on a symbol they quantify or substitute;
* :func:`induction` -- ``start = goal`` from a base theorem at index 0, a theorem exposing
  one side's peeled successor at ``k + 1`` as a context around that side at ``k``, and a
  theorem from that context around the other side at ``k`` to the other peeled successor;
  with an offset ``s``, over both sides reading their copy index as ``copy index + s`` for
  every ``s``, the hypothesis at ``s + 1`` (inference kind ``induction_offset``);
* :func:`periodic` -- ``start = goal`` from theorems at ``index = 0 .. p - 1`` when both sides
  scale by one constant from ``index`` to ``index + p``;
* ``bounded_width``, ``open_width``, ``pattern_width``, ``affine_width`` -- one count, finitely.

:func:`check` turns a step-sequence :class:`~archytaszx.semantics.certificate.Certificate`, a
:class:`~archytaszx.semantics.prove.ProofCertificate` or an
:class:`~archytaszx.semantics.prove.InductionProof` into a Theorem, raising
:class:`KernelError` at the first piece that does not check. An induction certificate of
:mod:`archytaszx.semantics.induction` carries no re-checkable step and is refused.

:func:`lean` emits Lean 4 source. A theorem without free multiplicities goes through
:mod:`archytaszx.semantics.lean_net`: diagrams as tensor networks over ℂ in the bundled
``ArchytasZX`` library, each rule step an instance of a lemma proved there. An induction whose
chain boxes cancel or regroup goes through :mod:`archytaszx.semantics.lean_meet`. Otherwise, or
when that export does not cover the theorem, the source has no imports: an opaque ``Diagram``
type, one constant per diagram (a function of its free multiplicities), one axiom per rule
instance, isomorphism, algebraic meet, symbolic contraction, instantiation at 0, peeling and
context plug the kernel checked, and the theorem as their composition.

:func:`symbolic` proves ``left = right`` for every value of the dimensions and phases by the
normaliser of symbolic sums in ``ArchytasZX.SymNet`` (:class:`Symbolic`), through
:mod:`archytaszx.semantics.lean_sym`.
:func:`refutation` reads an UNEQUAL decision's counterexample as a :class:`Refutation`, which
:func:`lean` writes through :mod:`archytaszx.semantics.lean_refute` as a Lean proof that the
diagrams are not equal for every parameter value.
"""

from __future__ import annotations

import itertools
import math
import re
import weakref
from collections.abc import Callable, Collection, Iterator, Mapping, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import TYPE_CHECKING, TypeAlias, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra import numfield
from archytaszx.algebra.algebraic import NotAlgebraicError
from archytaszx.algebra.branch import simplify
from archytaszx.algebra.pathsum import PathSumError
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram import family_moves, family_parts
from archytaszx.diagram.bangbox import BangBoxDomainError, free_mult_symbols, index_symbols
from archytaszx.diagram.compare import isomorphic, isomorphism
from archytaszx.diagram.family_fuse import Joint, fuse
from archytaszx.diagram.family_glue import Context, at_terms, glue
from archytaszx.diagram.family_match import Legs, Piece, check_match
from archytaszx.diagram.general import Family, GeneralDiagram, general_issues
from archytaszx.diagram.generators import MIXED_ONLY
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, NodeId
from archytaszx.diagram.links import LinkError, Range
from archytaszx.diagram.ranges import (
    FALSE,
    Cond,
    RangeError,
    Term,
    both,
    conjuncts,
    equal,
    names_of,
    negated,
    num,
    show_cond,
    subst_cond,
    var,
)
from archytaszx.diagram.validate import undoubled, zero_copy_dimension
from archytaszx.memory import is_memory_error
from archytaszx.rewrite.engine import RewriteStep
from archytaszx.rewrite.normal_form import comparison_view, views_isomorphic
from archytaszx.rewrite.rule import assumed
from archytaszx.semantics import (
    lean_adder,
    lean_affine,
    lean_bounded,
    lean_family,
    lean_idx_family,
    lean_net,
    lean_open,
    lean_pattern,
    lean_refute,
    lean_sym,
    lean_tree,
    lean_values,
)
from archytaszx.semantics.boundary import DOMAIN_ERRORS, mismatch
from archytaszx.semantics.certificate import (
    Certificate,
    DerivationKind,
    _replay_one,
    compare_structure,
)
from archytaszx.semantics.defined import Defined, can_vanish, holds_where, needed_conditions
from archytaszx.semantics.denote import DenoteError
from archytaszx.semantics.induction import (
    CutRegion,
    _bare,
    _cut_extract,
    _extract,
    fed_replacement,
    replace_cut_region,
    replace_region,
    unfed,
)
from archytaszx.semantics.lean_fraction import export_fraction
from archytaszx.semantics.lean_scalar import ScalarUnsupported
from archytaszx.semantics.lean_stated import Hypothesis, LeanText, carry, restated, unstated
from archytaszx.semantics.prove import (
    _INDUCTION_ERRORS,
    InductionProof,
    InductionSide,
    ProofCertificate,
    _crosses,
    induction_base,
    induction_hypothesis,
    induction_successor,
)
from archytaszx.semantics.restrict import DIMENSION, EQ, Clause, Restriction, _all_symbols

if TYPE_CHECKING:
    from archytaszx.diagram.bangbox import BangBox
    from archytaszx.semantics.bounded_width import Span
    from archytaszx.semantics.contract_symbolic import SymbolicTensor


class KernelError(Exception):
    """A proof piece the kernel does not accept."""


_TOKEN = object()


def _same_boundary(lhs: Diagram, rhs: Diagram, conditional: bool) -> None:
    """KernelError when the sides have a boundary
    :func:`~archytaszx.semantics.boundary.mismatch`."""
    reason = mismatch(lhs, rhs, conditional)
    if reason is not None:
        raise KernelError(f"the two sides have different boundaries: {reason}")


@dataclass(frozen=True, eq=False)
class Inference:
    """The rule that built a theorem: ``kind`` is refl, rule, iso, algebraic, contraction,
    path_sum, peel, repeel, identity_slide, align_merge, power_split, box_split, chain_split,
    leg_move, regroup, w_fusion, phase_table, congr, symm, trans, instance, periodic,
    bounded_width, open_width, pattern_width, affine_width, induction, induction_offset,
    induction_param, induction_offset_param, phase_instance, subst, shift, or for general boxes
    relabel, tidy, removal, cut, parts, copies, join_items, wires, as_family, identities,
    straight, renamed_copies, fused, within, recursion, cases, no_values, without_boxes and
    scaled."""

    kind: str
    premises: tuple[Theorem, ...] = ()
    rule: str = ""
    detail: str = ""
    data: dict[str, object] = field(default_factory=dict)


class Theorem:
    """``lhs = rhs`` for every value of the free multiplicities, under ``assumptions``;
    ``domain`` holds the restriction clauses that produced it and ``origin`` the unrestricted
    pair they were substituted into."""

    __slots__ = ("assumptions", "domain", "inference", "lhs", "origin", "rhs")

    def __init__(
        self,
        token: object,
        lhs: Diagram,
        rhs: Diagram,
        inference: Inference,
        assumptions: tuple[str, ...] = (),
        domain: tuple[Clause, ...] = (),
        origin: tuple[Diagram, Diagram] | None = None,
        *,
        floors: bool = True,
    ) -> None:
        if token is not _TOKEN:
            raise KernelError("a Theorem is built only by the kernel's inference rules")
        self.lhs, self.rhs = lhs, rhs
        self.inference = inference
        self.assumptions = assumptions
        self.domain = _with_box_floors(lhs, rhs, domain) if floors else domain
        self.origin = origin
        conditional = bool(assumptions or self.domain) or not floors
        _same_boundary(lhs, rhs, conditional)

    def statement(self) -> str:
        """The quantifier part of the printed claim: ``for all ...`` over the free
        multiplicities, each restricted symbol by its clause."""
        return _claim_text(self)

    @property
    def variables(self) -> tuple[str, ...]:
        """The free multiplicities of both sides, sorted."""
        return tuple(sorted(free_mult_symbols(self.lhs) | free_mult_symbols(self.rhs)))

    def size(self) -> int:
        """The number of inferences."""
        return 1 + sum(p.size() for p in self.inference.premises)

    def axioms(self) -> list[str]:
        """The rule names of every rule inference, in proof order, repeats kept."""
        if self.inference.kind == "rule":
            return [self.inference.rule]
        return [name for p in self.inference.premises for name in p.axioms()]

    def leaves(self) -> set[str]:
        """The kinds of the inferences without premises."""
        if not self.inference.premises:
            return {self.inference.kind}
        return set().union(*(p.leaves() for p in self.inference.premises))


def statement(
    domain: Sequence[Clause], variables: Sequence[str], assumptions: Sequence[str] = ()
) -> str:
    """``for all n >= 2``, ``at n = 2``, ``for all n = 2*m + 1 (m >= 0)``, then the dimension
    clauses; empty when nothing is quantified or restricted."""
    from archytaszx.semantics.restrict import DIMENSION, EQ, FINITE, GE, SHIFT, SIDE

    fresh = {c.fresh for c in domain if c.fresh} | {c.symbol for c in domain if c.form == EQ}
    free = [v for v in variables if v not in fresh]
    parts: list[str] = []
    for c in domain:
        if c.form in (SHIFT, SIDE, FINITE):
            parts.append(_hypothesis(c))
            continue
        if c.kind == DIMENSION:
            continue
        if c.form == EQ:
            parts.append(f"at {c.symbol} = {c.c}")
        elif c.form == GE:
            parts.append(f"for all {c.symbol} >= {c.c} ({c.symbol} = {c.expression()})")
        else:
            parts.append(f"for all {c.symbol} = {c.expression()} ({c.fresh} >= 0)")
    if free:
        parts.insert(0, f"for all {', '.join(free)}")
    for c in domain:
        if c.kind != DIMENSION or c.form in (SHIFT, SIDE, FINITE):
            continue
        if c.form == EQ:
            parts.append(f"at {c.symbol} = {c.c}")
        elif f"{c.c} <= {c.symbol}" in assumptions:
            parts.append(f"for {c.symbol} >= {c.c}")
        else:
            parts.append(f"for every {c.symbol}")
    return ", ".join(parts)


def _open_floors(theorem: Theorem) -> dict[str, int]:
    """The least value of each dimension over which the steps ``open_width``, ``pattern_width``
    and ``affine_width`` of the proof hold."""
    out: dict[str, int] = {}
    if theorem.inference.kind in ("open_width", "pattern_width", "affine_width"):
        out[str(theorem.inference.data["dim"])] = int(str(theorem.inference.data["floor"]))
    for premise in theorem.inference.premises:
        for d, low in _open_floors(premise).items():
            out[d] = max(low, out.get(d, low))
    return out


def _claim_text(claim: Theorem | Symbolic) -> str:
    """:func:`statement` of ``claim``, then its integer symbols that are no multiplicity and no
    dimension, each with its declared sign and parity, then where its scalars are defined."""
    from archytaszx.semantics.decide import _free_symbols, _symbol_table, counts_from_zero
    from archytaszx.semantics.defined import defined_text
    from archytaszx.semantics.restrict import DIMENSION

    said = statement(claim.domain, claim.variables, claim.assumptions)
    sides = (claim.lhs, claim.rhs)
    families = [d.family for d in sides if d.family is not None]
    if families:
        names = ", ".join(sorted({n for f in families for n in f.open}))
        stated = dict.fromkeys(show_cond(c) for f in families for c in f.stated)
        return f"for all {names}" + (f" with {' and '.join(stated)}" if stated else "")
    counts = counts_from_zero(*sides)
    known = {name for c in claim.domain for name in (c.symbol, c.fresh)}
    for side in sides:
        dims, mults, _others = _free_symbols(side)
        known |= (dims - counts) | mults | index_symbols(side)
    parts = [said] if said else []
    if isinstance(claim, Theorem):
        free = set().union(*(_free_symbols(side)[0] for side in sides))
        floors = _open_floors(claim)
        parts += [f"for all {d} >= {floors[d]}" for d in sorted(floors) if d in free]
    for name, symbols in sorted(_symbol_table(*sides).items()):
        if name in known or not any(s.is_integer for s in symbols):
            continue
        kinds = [k for k in ("prime", "even", "odd") if any(getattr(s, f"is_{k}") for s in symbols)]
        low = (
            " >= 1"
            if any(s.is_positive for s in symbols)
            else " >= 0"
            if any(s.is_nonnegative for s in symbols)
            else ""
        )
        parts.append(f"for every {' '.join([*kinds, 'integer'])} {name}{low}")
    where = defined_text(*sides, clauses=[c for c in claim.domain if c.kind != DIMENSION])
    return ", ".join([*parts, *([f"where {where}"] if where else [])])


def _range_text(name: str, domain: object) -> str:
    """A Domain's interval, lattice and excluded points over ``name``, comma separated."""
    lo, hi = getattr(domain, "lo", None), getattr(domain, "hi", None)
    out: list[str] = []
    if lo is not None:
        out.append(f"{name} {'>' if getattr(domain, 'lo_strict', False) else '>='} {lo}")
    if hi is not None:
        out.append(f"{name} {'<' if getattr(domain, 'hi_strict', False) else '<='} {hi}")
    q = getattr(domain, "q", 0)
    if q:
        out.append(f"{name} in Z" if q == 1 else f"{name} in (1/{q})Z")
    step = getattr(domain, "step", None)
    if step is not None:
        out.append(f"{name} in {getattr(domain, 'offset', 0)} + {step}Z")
    out += [f"{name} != {v}" for v in getattr(domain, "excluded", ())]
    return ", ".join(out)


def _hypothesis(c: Clause) -> str:
    """A shift, side condition or finite clause as the hypothesis the theorem states."""
    from archytaszx.semantics.restrict import FINITE, SHIFT

    if c.form == SHIFT:
        inner = _range_text(c.fresh, c.fresh_domain)
        side = _range_text(c.symbol, c.domain) if c.domain is not None else ""
        extra = f"; {side}" if side else ""
        return f"for all {c.symbol} = {c.expression()} ({inner}{extra})"
    if c.form == FINITE:
        return f"at {c.symbol} in {{{', '.join(str(v) for v in c.values)}}}"
    return f"for {_range_text(c.symbol, c.domain)}"


def _merge(*groups: tuple[str, ...]) -> tuple[str, ...]:
    out: list[str] = []
    for group in groups:
        out += [a for a in group if a not in out]
    return tuple(out)


def _same(a: Diagram, b: Diagram) -> bool:
    return compare_structure(a, b).identical


def _clause_symbols(c: Clause) -> frozenset[str]:
    """The clause's symbol and its fresh symbol."""
    return frozenset(s for s in (c.symbol, c.fresh) if s)


def restricting(t: Theorem) -> tuple[Clause, ...]:
    """The clauses of ``t.domain`` that constrain a symbol free in its sides: the clause's
    symbol still free, or its fresh symbol free with a range narrower than the naturals (a
    ``fresh_domain``, a negative constant or a non-positive scale)."""
    from archytaszx.semantics.restrict import _all_symbols

    if not t.domain:
        return ()
    names = _all_symbols(t.lhs, t.rhs) | free_mult_symbols(t.lhs) | free_mult_symbols(t.rhs)
    out: list[Clause] = []
    for c in t.domain:
        narrow = c.fresh_domain is not None or c.c < 0 or c.a <= 0
        if c.symbol in names or (c.fresh and c.fresh in names and narrow):
            out.append(c)
    return tuple(out)


def _domain(*theorems: Theorem) -> tuple[Clause, ...]:
    """The restricting clauses of every theorem, in order, repeats dropped."""
    out: list[Clause] = []
    for t in theorems:
        out += [c for c in restricting(t) if c not in out]
    return tuple(out)


def _refuse_on(
    where: str,
    theorems: Sequence[Theorem],
    symbols: frozenset[str],
    by: Restriction | None = None,
    carried: Collection[Clause] = (),
) -> None:
    """Raise when a restricting clause of one of ``theorems`` names one of ``symbols``, is not
    in ``carried`` and is not :func:`_discharged` by ``by``."""
    for t in theorems:
        for c in restricting(t):
            if c in carried or (by is not None and _discharged(c, by)):
                continue
            if _clause_symbols(c) & symbols:
                raise KernelError(f"{where}: a premise holds only under {c.text() or c.symbol}")


def _lows(domain: Sequence[Clause]) -> dict[str, int]:
    """The least integer each symbol takes under ``domain``: a shift's fresh symbol by its
    range, a side condition's symbol by its own."""
    from archytaszx.semantics.restrict import SIDE

    out: dict[str, int] = {}
    for c in domain:
        side = c.symbol if c.form == SIDE else ""
        for name, dom in ((c.fresh, c.fresh_domain), (side, c.domain)):
            if not name or dom is None or dom.lo is None:
                continue
            low = math.ceil(dom.lo)
            if dom.lo_strict and low == dom.lo:
                low += 1
            out[name] = max(out.get(name, 0), low)
    return out


_MAX_FLOOR = 64


def _nonnegative_from(expr: sp.Expr, lows: Mapping[sp.Symbol, int]) -> bool:
    """Whether ``expr >= 0`` at every integer point with each symbol at least its value in
    ``lows`` and no power of a negative exponent: every factor so; or a polynomial of one
    symbol so at the lower end and at the integers on both sides of each real root; or no
    negative coefficient once ``x`` is ``low + x'`` and ``b^e`` is ``1 + (b - 1) e + t`` with
    ``t >= 0``."""
    powers = [p for p in expr.atoms(sp.Pow) if p.base.is_Integer]
    if not all(_nonnegative_from(p.exp, lows) for p in powers):
        return False
    if expr.is_Mul and all(_nonnegative_from(f, lows) for f in expr.args):
        return True
    symbols = sorted(expr.free_symbols, key=lambda s: str(s.name))
    if len(symbols) == 1 and expr.is_polynomial(*symbols):
        poly, low = sp.Poly(expr, *symbols), lows[symbols[0]]
        near = {int(sp.floor(r)) + i for r in sp.real_roots(poly) for i in (0, 1)}
        return bool(poly.LC() > 0) and all(
            poly.eval(v) >= 0 for v in {low, *(v for v in near if v > low)}
        )
    rest: dict[sp.Expr, sp.Expr] = {}
    moved = sp.expand(expr.xreplace({s: s + lows[s] for s in symbols}))
    for power in moved.atoms(sp.Pow):
        if power.base.is_Integer:
            if not _nonnegative_from(power.exp, dict.fromkeys(symbols, 0)):
                return False
            rest[power] = 1 + (power.base - 1) * power.exp + sp.Dummy(nonnegative=True)
    while rest and moved.has(*rest):
        moved = sp.expand(moved.xreplace(rest))
    names = sorted(moved.free_symbols, key=str)
    if not names:
        return bool(moved >= 0)
    return moved.is_polynomial(*names) and all(c >= 0 for c in sp.Poly(moved, *names).coeffs())


def _mult_floor(
    expr: sp.Expr, lows: Mapping[str, int], indices: Collection[str] = ()
) -> tuple[str, int] | None:
    """None when the multiplicity ``expr`` is non-negative at every point from ``lows`` on
    (:func:`_nonnegative_from`); else ``(x, v)``, ``expr`` of one symbol ``x`` outside
    ``indices`` non-negative from ``v`` on. KernelError when no such floor is found."""
    symbols = sorted(expr.free_symbols, key=lambda s: str(s.name))
    starts = {s: lows.get(str(s.name), 0) for s in symbols}
    if _nonnegative_from(expr, starts):
        return None
    if symbols and expr.is_polynomial(*symbols):
        poly = sp.Poly(expr, *symbols)
        top = poly.total_degree()
        if any(c < 0 for m, c in poly.terms() if sum(m) == top and top > 0):
            raise KernelError(f"the box multiplicity {expr} is negative for large values")
    free = [x for x in symbols if x.name not in indices]
    if len(free) == 1:
        (x,) = free
        for v in range(starts[x] + 1, starts[x] + _MAX_FLOOR):
            if _nonnegative_from(expr, {**starts, x: v}):
                return str(x.name), v
    where = " in some copy" if indices else ""
    raise KernelError(
        f"the box multiplicity {expr} is negative{where} and no floor of one symbol helps"
    )


def _every_copy_floor(
    d: Diagram, box: BangBox, count: sp.Expr, lows: Mapping[str, int]
) -> tuple[str, int] | None:
    """:func:`_mult_floor` of ``count``, reading the indices of the boxes around ``box``, each
    at least its value in the first copy, copy pair or tree level."""
    first: dict[str, int] = {}
    at = box.parent
    while at is not None:
        outer = d.bang_boxes[at]
        paired = None if outer.pair_of is None else d.bang_boxes[outer.pair_of].index
        for name, low in (
            (outer.index, 0),
            (paired, 0),
            (outer.pair_index, 1),
            (outer.level, 1),
            (outer.position, 0),
        ):
            if name is not None:
                first.setdefault(name, low)
        at = outer.parent
    return _mult_floor(count, {**lows, **first}, first)


def _index_ranges(
    d: Diagram, box: BangBox, values: Mapping[str, sp.Expr]
) -> dict[str, tuple[int, int | None]] | None:
    """The least and the greatest value of each index of the boxes around ``box``, None for a
    greatest value that is no number at ``values``; None when a box around has no copy there."""
    out: dict[str, tuple[int, int | None]] = {}
    at = box.parent
    while at is not None:
        outer = d.bang_boxes[at]
        owner = outer if outer.pair_of is None else d.bang_boxes[outer.pair_of]
        count = _count_at(owner, values)
        if count.is_number and count < (1 if owner is outer else 2):
            return None
        plain = outer.level is None and outer.position is None
        top = int(count) - 1 if count.is_Integer and plain else None
        for name, low, high in (
            (outer.index, 0, top),
            (None if owner is outer else owner.index, 0, top),
            (outer.pair_index, 1, top),
            (outer.level, 1, None),
            (outer.position, 0, None),
        ):
            if name is not None:
                out.setdefault(name, (low, high))
        at = outer.parent
    return out


def _count_at(box: BangBox, values: Mapping[str, sp.Expr]) -> sp.Expr:
    """The multiplicity of ``box`` with each symbol of ``values`` read as its expression."""
    count = box.multiplicity.to_sympy()
    put = {x: values[str(x.name)] for x in count.free_symbols if str(x.name) in values}
    return count.xreplace(put)


def _at_range_ends(expr: sp.Expr, ranges: Mapping[str, tuple[int, int | None]]) -> list[sp.Expr]:
    """Expressions that are all non-negative when ``expr`` is on ``ranges`` and only then: a
    bounded index ``expr`` is affine in is read at both ends, the only symbol of a polynomial
    also at the integers on both sides of each real root, any other index is kept."""
    out = [expr]
    for x in sorted(expr.free_symbols, key=lambda s: str(s.name)):
        low, high = ranges.get(str(x.name), (0, None))
        if high is None:
            continue
        ends: list[sp.Expr] = []
        for e in out:
            degree = sp.degree(e, x) if e.is_polynomial(x) else None
            if degree is None or (degree > 1 and e.free_symbols != {x}):
                ends.append(e)
                continue
            points = {low, high}
            if degree > 1:
                near = {int(sp.floor(r)) + i for r in sp.real_roots(sp.Poly(e, x)) for i in (0, 1)}
                points |= {v for v in near if low < v < high}
            ends += [e.xreplace({x: sp.Integer(v)}) for v in sorted(points)]
        out = ends
    return out


def _whole(expr: sp.Expr, ranges: Mapping[str, tuple[int, int | None]]) -> bool:
    """Whether ``expr``, of the indices ``ranges`` and with powers of exponents ``>= 0``, is an
    integer in every copy: no fraction in it, or a polynomial of degree ``g`` in each index that
    is one at ``g + 1`` values of the index in a row."""
    if all(c.is_Integer for c in expr.atoms(sp.Rational)):
        return True
    names = sorted(expr.free_symbols, key=lambda s: str(s.name))
    if not expr.is_polynomial(*names):
        return False
    out = [expr]
    for x in names:
        low = ranges[str(x.name)][0]
        steps = range(low, low + int(sp.degree(expr, x)) + 1)
        out = [e.xreplace({x: sp.Integer(v)}) for e in out for v in steps]
    return all(sp.expand(e).is_Integer for e in out)


def _floors_at(
    d: Diagram, box: BangBox, values: Mapping[str, sp.Expr], lows: Mapping[str, int]
) -> list[tuple[str, int]]:
    """The floors :func:`_mult_floor` finds for the count of ``box`` at ``values`` in every copy
    of the boxes around it; KernelError when it is negative or a fraction in some copy, or not
    found to be a whole number."""
    ranges = _index_ranges(d, box, values)
    if ranges is None:
        return []
    count = _count_at(box, values)
    known = {**lows, **{name: low for name, (low, _) in ranges.items()}}
    if all(str(s.name) in ranges for s in count.free_symbols) and not _whole(count, ranges):
        raise KernelError(f"the box multiplicity {box.multiplicity} is not a whole number")
    found = [_mult_floor(e, known, ranges) for e in _at_range_ends(count, ranges)]
    return [floor for floor in found if floor is not None]


def _with_box_floors(
    lhs: Diagram,
    rhs: Diagram,
    domain: tuple[Clause, ...],
    values: Mapping[str, sp.Expr] | None = None,
) -> tuple[Clause, ...]:
    """``domain`` with a side clause ``x >= v`` for each free multiplicity ``x`` whose boxes on
    either side are negative below ``v``, in some copy for a box reading a copy index, each
    symbol of ``values`` read as its expression; KernelError when a box multiplicity is negative
    under every floor."""
    from archytaszx.diagram.bangbox import index_symbols
    from archytaszx.semantics.restrict import MULTIPLICITY, SIDE

    def implied(c: Clause) -> bool:
        return c.form == SIDE and c.kind == MULTIPLICITY and c.source.startswith(f"{c.symbol} >= ")

    stated = _lows([c for c in domain if not implied(c)])
    domain = tuple(
        c for c in domain if not implied(c) or stated.get(c.symbol, 0) < _lows([c])[c.symbol]
    )
    lows = _lows(domain)
    needed: dict[str, int] = {}
    for d in (lhs, rhs):
        if d.family is not None:
            continue
        indices = index_symbols(d) if d.bang_boxes else frozenset()
        for box in d.bang_boxes.values():
            names = box.multiplicity.free_symbols
            if not names:
                continue
            known = {**lows, **needed}
            count = box.multiplicity.to_sympy()
            if values:
                floors = _floors_at(d, box, values, known)
            else:
                found = (
                    _every_copy_floor(d, box, count, known)
                    if names & indices
                    else _mult_floor(count, known)
                )
                floors = [] if found is None else [found]
            for name, low in floors:
                needed[name] = max(needed.get(name, 0), low)
    if not needed:
        return domain
    return (*domain, *(_floor_clause(x, v) for x, v in sorted(needed.items())))


def box_floors(lhs: Diagram, rhs: Diagram, domain: tuple[Clause, ...]) -> tuple[Clause, ...]:
    """The side clauses :func:`_with_box_floors` adds to ``domain``, a symbol its clauses fix
    or replace read as the value or the replacing expression."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.restrict import AFFINE, EQ, GE, MULTIPLICITY

    values = {
        c.symbol: c.a * Mult(c.fresh).to_sympy() + c.c
        for c in domain
        if c.kind == MULTIPLICITY and c.form in (AFFINE, GE) and c.fresh
    }
    values |= {c.symbol: sp.Rational(c.c) for c in domain if c.form == EQ}
    return tuple(c for c in _with_box_floors(lhs, rhs, domain, values) if c not in domain)


def _floor_clause(name: str, low: int) -> Clause:
    """The side clause ``name >= low`` on a multiplicity."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SIDE, Domain

    domain = Domain(lo=Fraction(low), q=1)
    return Clause(name, MULTIPLICITY, SIDE, source=f"{name} >= {low}", domain=domain)


@_trace.traced("kernel.refl")
def refl(d: Diagram) -> Theorem:
    """``d = d``."""
    return Theorem(_TOKEN, d, d, Inference("refl"))


def relabel(a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` for general boxes that differ only in the names of nodes, boxes and indices."""
    if a.family is None or not _same(a, b):
        raise KernelError("relabel: the general boxes differ")
    return Theorem(_TOKEN, a, b, Inference("relabel"))


def unscaled(d: Diagram) -> Diagram:
    """A diagram with general boxes with the scalar 1 and no scalars on its boxes."""
    if d.family is None or d.divisors:
        raise KernelError("scaled: no general boxes, or a scalar with a divisor")
    boxes = tuple(replace(b, copy_scalar=None) for b in d.family.boxes)
    return GeneralDiagram(replace(d.family, boxes=boxes), Scalar.one(), d.parameters)


@_trace.traced("kernel.scaled")
def scaled(t: Theorem, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when both have one total scalar
    (:func:`~archytaszx.semantics.box_scalars.match_scalars`) and ``t`` joins them without it."""
    from archytaszx.semantics.box_scalars import ScalarMatchError, match_scalars

    if a.parameters or b.parameters:
        raise KernelError("scaled: a parameter with a value")
    _expects("scaled", t, unscaled(a), unscaled(b))
    try:
        match_scalars(a, b)
    except ScalarMatchError as exc:
        raise KernelError(f"scaled: {exc}") from exc
    return Theorem(_TOKEN, a, b, Inference("scaled", (t,)))


def _of_moves(t: Theorem, name: str) -> None:
    """KernelError unless ``t`` holds for all values, without assumptions."""
    if t.assumptions or t.domain:
        raise KernelError(f"{name}: a premise with assumptions or a restriction")


@_trace.traced("kernel.tidy")
def tidied(t: Theorem, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when ``t`` joins their tidy forms
    (:func:`~archytaszx.diagram.family_moves.tidy`)."""
    _of_moves(t, "tidy")
    with _moving("tidy"):
        _valid(a, b)
        if not (_same(t.lhs, family_moves.tidy(a)) and _same(t.rhs, family_moves.tidy(b))):
            raise KernelError("tidy: the premise is not about the tidy forms")
    return Theorem(_TOKEN, a, b, Inference("tidy", (t,)))


def uncovered(d: Diagram) -> str | None:
    """The part of a diagram with general boxes that the Lean lemmas of their rules do not
    state, or None."""
    if d.family is None:
        return None
    if d.scalar.to_sympy() != 1 or d.divisors:
        return "a scalar"
    if any(box.copy_scalar is not None for box in d.family.boxes):
        return "a scalar on a box"
    if any(node.generator_type.name in MIXED_ONLY for _, node in d.family.nodes):
        return "a discard"
    return None


def channel_pairs(a: Diagram, b: Diagram) -> tuple[Pair, Pair | None]:
    """The doubled sides of a pair with a discard, and the sides at the counts at which neither
    has one, None when there are none."""
    from archytaszx.diagram.family_double import doubled, without_discard
    from archytaszx.diagram.mixed import is_pure

    with _moving("channels"):
        family_moves.aligned(a, b)
        if is_pure(a) and is_pure(b):
            raise KernelError("channels: no side has a discard")
        two = doubled(a), doubled(b)
        cond = without_discard(a, b)
        if cond == FALSE:
            return two, None
        bare = family_parts.with_used_dims(
            *(family_moves.tidy(family_parts.with_condition(d, cond)) for d in (a, b))
        )
        if not all(map(is_pure, bare)):
            raise KernelError("channels: a discard at counts at which there should be none")
        return two, (bare[0], bare[1])


@_trace.traced("kernel.channels")
def channels(t: Theorem, bare: Theorem | None, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` as channels when ``t`` joins the doubled sides, and as diagrams by ``bare`` at the
    counts at which neither has a discard (:func:`channel_pairs`)."""
    two, one = channel_pairs(a, b)
    _expects("channels", t, *two)
    if (one is None) != (bare is None):
        raise KernelError("channels: the counts without a discard need an equation of their own")
    if one is not None and bare is not None:
        _expects("channels", bare, *one)
    return Theorem(_TOKEN, a, b, Inference("channels", (t,) if bare is None else (t, bare)))


def _valid(*sides: Diagram) -> None:
    """KernelError on a side with a port copy without exactly one partner, or with a part that is
    :func:`uncovered`."""
    for side in sides:
        if (part := uncovered(side)) is not None:
            raise KernelError(f"{part} next to general boxes: no Lean lemma covers it")
        if isinstance(side, GeneralDiagram) and (issues := general_issues(side)):
            raise KernelError("; ".join(issues))


_MOVE_ERRORS = (family_moves.MoveError, RangeError, LinkError, BangBoxDomainError)
"""What the operations on general boxes raise where they do not apply."""


@contextmanager
def _moving(name: str) -> Iterator[None]:
    """Errors of a family move as KernelError."""
    try:
        yield
    except _MOVE_ERRORS as exc:
        raise KernelError(f"{name}: {exc}") from exc


def removal_rests(
    a: Diagram,
    b: Diagram,
    count: str,
    step: int,
    least: int,
    maps: tuple[family_moves.Embedding, family_moves.Embedding],
) -> tuple[Diagram, Diagram]:
    """What is left of ``a`` and of ``b`` at ``count + step`` without their copies at ``count``;
    KernelError when a removal fails or the two meet those copies at different slots."""
    with _moving("removal"):
        left = family_moves.remove(a, count, step, least, maps[0])
        right = family_moves.remove(b, count, step, least, maps[1])
        if left.tags != right.tags:
            raise KernelError("removal: the two sides meet the smaller diagram at different slots")
        rest = family_moves.aligned(left.rest, right.rest)
        assert a.family is not None
        at = family_moves.assumed_at_step(a.family, count, step, least)
        family_moves.same_kept(left, right, at)
    return left.rest, rest


@_trace.traced("kernel.removal")
def removal(
    a: Diagram,
    b: Diagram,
    count: str,
    step: int,
    least: int,
    maps: tuple[family_moves.Embedding, family_moves.Embedding],
    bases: Sequence[Theorem],
    rest: Theorem,
) -> Theorem:
    """``a = b`` for every value of ``count``: ``bases`` for the values below ``least + step``
    the conditions allow, in order, and ``rest`` for the :func:`removal_rests`, both sides at
    ``count + step`` being the sides at ``count`` joined to them at the same slots."""
    if a.family is None or b.family is None:
        raise KernelError("removal: a side without general boxes")
    for t in (*bases, rest):
        _of_moves(t, "removal")
    with _moving("removal"):
        _valid(a, b)
        family_moves.aligned(a, b)
        at = [k for k in range(least + step) if a.family.may(equal(var(count), num(k)))]
        if len(at) != len(bases):
            raise KernelError(f"removal: base cases needed at {count} = {at}")
        for k, t in zip(at, bases, strict=True):
            put = {count: k}
            if not (_same(t.lhs, a.substitute(put)) and _same(t.rhs, b.substitute(put))):
                raise KernelError(f"removal: the base case at {count} = {k} is another equation")
    left, right = removal_rests(a, b, count, step, least, maps)
    if not (_same(rest.lhs, left) and _same(rest.rhs, right)):
        raise KernelError("removal: the step is not about what the removals leave")
    data: dict[str, object] = {"count": count, "step": step, "least": least, "maps": maps}
    return Theorem(_TOKEN, a, b, Inference("removal", (*bases, rest), data=data))


def _alike(name: str, a: Diagram, b: Diagram) -> Diagram:
    """``b`` with the boundary items of ``a``; KernelError when a side is not well formed, the
    items differ, or the scalars or parameters do."""
    _valid(a, b)
    if repr(a.scalar) != repr(b.scalar) or a.parameters or b.parameters:
        raise KernelError(f"{name}: different scalars, or a parameter with a value")
    return family_moves.aligned(a, b)


def _expects(name: str, t: Theorem, a: Diagram, b: Diagram) -> None:
    _of_moves(t, name)
    if not (_same(t.lhs, a) and _same(t.rhs, b)):
        raise KernelError(f"{name}: a premise is about other diagrams")


Cuts: TypeAlias = Sequence[tuple[int, bool]]


def opened(a: Diagram, b: Diagram, cuts_a: Cuts, cuts_b: Cuts) -> tuple[Diagram, Diagram]:
    """``a`` and ``b`` with these links cut open, the same boundary items on both."""
    with _moving("cut"):
        _valid(a, b)
        left = family_parts.cut_links(a, cuts_a)
        return left, family_moves.aligned(left, family_parts.cut_links(b, cuts_b))


@_trace.traced("kernel.cut")
def cut(t: Theorem, a: Diagram, b: Diagram, cuts_a: Cuts, cuts_b: Cuts) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`opened` sides: the cut ends joined again in the
    same pairs."""
    _expects("cut", t, *opened(a, b, cuts_a, cuts_b))
    data: dict[str, object] = {"cuts": (tuple(cuts_a), tuple(cuts_b))}
    return Theorem(_TOKEN, a, b, Inference("cut", (t,), data=data))


Pair: TypeAlias = tuple[Diagram, Diagram]


def split_parts(
    a: Diagram, b: Diagram, nodes_a: frozenset[int], nodes_b: frozenset[int]
) -> tuple[Pair, Pair]:
    """The pair of these nodes and the pair of the others, each part of ``a`` with the same
    boundary items as that of ``b``; no link joins two parts."""
    with _moving("parts"):
        b = _alike("parts", a, b)
        assert a.family is not None and b.family is not None
        out = []
        for inside in (True, False):
            sides = []
            for d, nodes in ((a, nodes_a), (b, nodes_b)):
                assert d.family is not None
                every = frozenset(range(len(d.family.nodes)))
                sides.append(family_parts.part(d, nodes & every if inside else every - nodes))
            (left, tags), (right, others) = sides
            if tags != others:
                raise KernelError("parts: the parts have different boundary items")
            out.append((left, family_moves.aligned(left, right)))
    return out[0], out[1]


@_trace.traced("kernel.parts")
def parts(
    first: Theorem,
    second: Theorem,
    a: Diagram,
    b: Diagram,
    nodes_a: frozenset[int],
    nodes_b: frozenset[int],
) -> Theorem:
    """``a = b`` from the two equations of :func:`split_parts`."""
    one, two = split_parts(a, b, nodes_a, nodes_b)
    _expects("parts", first, *one)
    _expects("parts", second, *two)
    data: dict[str, object] = {"nodes": (nodes_a, nodes_b)}
    return Theorem(_TOKEN, a, b, Inference("parts", (first, second), data=data))


def copy_pair(
    a: Diagram,
    b: Diagram,
    index: Range,
    places: tuple[family_parts.Places, family_parts.Places],
    names: Sequence[str],
) -> Pair:
    """The nodes of each side at the place ``names`` of ``index``, their boundary slots at the
    same places."""
    with _moving("copies"):
        b = _alike("copies", a, b)
        if set(names) & (family_parts.names_in(a) | family_parts.names_in(b)):
            raise KernelError("copies: the names of the copy are not fresh")
        left, at = family_parts.one_copy(a, index, places[0], names)
        right, there = family_parts.one_copy(b, index, places[1], names)
        if at != there:
            raise KernelError("copies: a boundary slot has two places")
        return left, family_moves.aligned(left, right)


@_trace.traced("kernel.copies")
def each_copy(
    t: Theorem,
    a: Diagram,
    b: Diagram,
    index: Range,
    places: tuple[family_parts.Places, family_parts.Places],
    names: Sequence[str],
) -> Theorem:
    """``a = b`` when ``t`` is the :func:`copy_pair` equation for every tuple of ``index``: the
    sides are products of the copies."""
    _expects("copies", t, *copy_pair(a, b, index, places, names))
    data: dict[str, object] = {"index": index, "places": places, "names": tuple(names)}
    return Theorem(_TOKEN, a, b, Inference("copies", (t,), data=data))


def joined_items(a: Diagram, b: Diagram, groups: Sequence[Sequence[int]]) -> Pair:
    """Each group of boundary items as one, on both sides."""
    with _moving("join_items"):
        _valid(a, b)
        b = family_moves.aligned(a, b)
        left = family_parts.join_items(a, groups)
        return left, family_moves.aligned(left, family_parts.join_items(b, groups))


@_trace.traced("kernel.join_items")
def join_items(t: Theorem, a: Diagram, b: Diagram, groups: Sequence[Sequence[int]]) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`joined_items`: for all counts exactly one item of a
    group is there, the same one on both sides."""
    _expects("join_items", t, *joined_items(a, b, groups))
    data: dict[str, object] = {"groups": tuple(map(tuple, groups))}
    return Theorem(_TOKEN, a, b, Inference("join_items", (t,), data=data))


def wired(a: Diagram, b: Diagram, items_a: Sequence[int], items_b: Sequence[int]) -> Pair:
    """Both sides with an identity spider on these boundary items."""
    with _moving("wires"):
        _valid(a, b)
        left = family_parts.with_wires(a, items_a)
        return left, family_moves.aligned(left, family_parts.with_wires(b, items_b))


@_trace.traced("kernel.wires")
def wires(
    t: Theorem, a: Diagram, b: Diagram, items_a: Sequence[int], items_b: Sequence[int]
) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`wired` sides."""
    _expects("wires", t, *wired(a, b, items_a, items_b))
    data: dict[str, object] = {"items": (tuple(items_a), tuple(items_b))}
    return Theorem(_TOKEN, a, b, Inference("wires", (t,), data=data))


def as_families(a: Diagram, b: Diagram) -> Pair:
    """Both sides, the one without general boxes as a family without boxes."""
    with _moving("as_family"):
        if (a.family is None) == (b.family is None):
            raise KernelError("as_family: one side with general boxes and one without are needed")
        _valid(a, b)
        if a.family is None:
            a = family_parts.as_family(a, b)
        else:
            b = family_parts.as_family(b, a)
        _valid(a, b)
        return a, family_moves.aligned(a, b)


@_trace.traced("kernel.as_family")
def as_family(t: Theorem, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`as_families`."""
    _expects("as_family", t, *as_families(a, b))
    return Theorem(_TOKEN, a, b, Inference("as_family", (t,)))


def bare(a: Diagram, b: Diagram, nodes_a: Sequence[int], nodes_b: Sequence[int]) -> Pair:
    """Both sides without these identity spiders."""
    with _moving("identities"):
        _valid(a, b)
        left = family_parts.without_identities(a, nodes_a)
        return left, family_moves.aligned(left, family_parts.without_identities(b, nodes_b))


@_trace.traced("kernel.identities")
def identities(
    t: Theorem, a: Diagram, b: Diagram, nodes_a: Sequence[int], nodes_b: Sequence[int]
) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`bare` sides."""
    _expects("identities", t, *bare(a, b, nodes_a, nodes_b))
    data: dict[str, object] = {"nodes": (tuple(nodes_a), tuple(nodes_b))}
    return Theorem(_TOKEN, a, b, Inference("identities", (t,), data=data))


def straight_sides(a: Diagram, b: Diagram, nodes_a: Sequence[int], nodes_b: Sequence[int]) -> Pair:
    """Both sides with these X spiders written as Z spiders
    (:func:`~archytaszx.diagram.family_parts.straightened`)."""
    with _moving("straight"):
        _valid(a, b)
        left = family_parts.straightened(a, nodes_a)
        return left, family_moves.aligned(left, family_parts.straightened(b, nodes_b))


@_trace.traced("kernel.straight")
def straight(
    t: Theorem, a: Diagram, b: Diagram, nodes_a: Sequence[int], nodes_b: Sequence[int]
) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`straight_sides`."""
    _expects("straight", t, *straight_sides(a, b, nodes_a, nodes_b))
    data: dict[str, object] = {"nodes": (tuple(nodes_a), tuple(nodes_b))}
    return Theorem(_TOKEN, a, b, Inference("straight", (t,), data=data))


@_trace.traced("kernel.renamed_copies")
def renamed_copies(
    a: Diagram,
    b: Diagram,
    there: Sequence[Piece],
    back: Sequence[Piece],
    legs: Legs = ((), ()),
) -> Theorem:
    """``a = b`` when the pieces ``there`` map the node copies of ``a`` one to one onto those of
    ``b``, with the inverse ``back``, and keep nodes, links and boundary slots
    (:func:`~archytaszx.diagram.family_match.check_match`)."""
    with _moving("renamed_copies"):
        _valid(a, b)
        check_match(a, b, there, back, legs)
    data: dict[str, object] = {"there": tuple(there), "back": tuple(back)}
    if any(legs):
        data["legs"] = tuple(map(tuple, legs))
    return Theorem(_TOKEN, a, b, Inference("renamed_copies", data=data))


def fused_sides(
    a: Diagram, b: Diagram, joints_a: Sequence[Joint], joints_b: Sequence[Joint]
) -> Pair:
    """Both sides with the spiders or W nodes at these links fused, one joint after the other
    (:func:`~archytaszx.diagram.family_fuse.fuse`)."""
    with _moving("fused"):
        _valid(a, b)
        for joint in joints_a:
            a = fuse(a, joint)
        for joint in joints_b:
            b = fuse(b, joint)
        return a, family_moves.aligned(a, b)


@_trace.traced("kernel.fused")
def fused(
    t: Theorem,
    a: Diagram,
    b: Diagram,
    joints_a: Sequence[Joint],
    joints_b: Sequence[Joint],
) -> Theorem:
    """``a = b`` when ``t`` joins the :func:`fused_sides`."""
    _expects("fused", t, *fused_sides(a, b, joints_a, joints_b))
    data: dict[str, object] = {"joints": (tuple(map(tuple, joints_a)), tuple(map(tuple, joints_b)))}
    return Theorem(_TOKEN, a, b, Inference("fused", (t,), data=data))


@_trace.traced("kernel.within")
def within(t: Theorem, context: Context, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when the two are the sides of ``t`` in one ``context``."""
    _of_moves(t, "within")
    with _moving("within"):
        _valid(a, b)
        other = family_moves.aligned(t.lhs, t.rhs)
        if not (_same(a, glue(context, t.lhs)) and _same(b, glue(context, other))):
            raise KernelError("within: the sides are not those of the premise in the context")
    return Theorem(_TOKEN, a, b, Inference("within", (t,), data={"context": context}))


def _raised(f: Family, steps: Mapping[str, int]) -> dict[str, Term]:
    """The counts ``steps`` names, each its step larger; KernelError on another name, or without
    a step above 0."""
    if not steps.keys() <= set(f.counts) or not steps or min(steps.values()) < 1:
        raise KernelError("recursion: steps above 0 of counts are needed")
    return {n: var(n) + by for n, by in steps.items()}


def step_sides(
    a: Diagram, b: Diagram, steps: Mapping[str, int], context: Context
) -> tuple[Pair, Pair]:
    """``a`` with the counts ``steps`` larger against ``a`` in the context, and ``b`` in the
    context against ``b`` with the counts larger, where the conditions hold at both."""
    with _moving("recursion"):
        b = family_moves.aligned(a, b)
        f, around = a.family, context.around
        if f is None or around.family is None:
            raise KernelError("recursion: a side or a context without general boxes")
        put = _raised(f, steps)
        when = conjuncts(both(subst_cond(f.assumed, put), f.assumed))
        around = GeneralDiagram(replace(around.family, stated=when), around.scalar, {})
        context = Context(around, context.inner)
        whole = [at_terms(d, put, when) for d in (a, b)]
        inside = [glue(context, at_terms(d, {}, when)) for d in (a, b)]
        return (
            (whole[0], family_moves.aligned(whole[0], inside[0])),
            (inside[1], family_moves.aligned(inside[1], whole[1])),
        )


@_trace.traced("kernel.recursion")
def recursion(
    a: Diagram,
    b: Diagram,
    steps: Mapping[str, int],
    context: Context,
    bases: Sequence[tuple[Mapping[str, int], Theorem]],
    first: Theorem,
    second: Theorem,
) -> Theorem:
    """``a = b`` for all counts: ``bases`` prove it at numbers for some counts, ``first`` and
    ``second`` the :func:`step_sides`. Every allowed value is a base, or allowed with the counts
    ``steps`` smaller."""
    f = a.family
    if f is None or b.family is None:
        raise KernelError("recursion: a side without general boxes")
    with _moving("recursion"):
        _alike("recursion", a, b)
        _raised(f, steps)
        before = subst_cond(f.assumed, {n: var(n) - by for n, by in steps.items()})
        met = [before]
        for at, t in bases:
            _of_moves(t, "recursion")
            if not at or not at.keys() <= set(f.counts):
                raise KernelError("recursion: a base at a name that is no count")
            if not (_same(t.lhs, a.substitute(at)) and _same(t.rhs, b.substitute(at))):
                raise KernelError("recursion: a base is another equation")
            met.append(both(*(equal(var(n), num(k)) for n, k in at.items())))
        if f.may(*map(negated, met)):
            raise KernelError("recursion: a value that is no base and has no smaller one")
    one, two = step_sides(a, b, steps, context)
    _expects("recursion", first, *one)
    _expects("recursion", second, *two)
    data: dict[str, object] = {
        "steps": dict(steps),
        "context": context,
        "bases": tuple(dict(at) for at, _ in bases),
    }
    premises = (*(t for _, t in bases), first, second)
    return Theorem(_TOKEN, a, b, Inference("recursion", premises, data=data))


def two_cases(a: Diagram, b: Diagram, cond: Cond) -> tuple[Pair, Pair]:
    """The sides where ``cond`` holds, and where it does not."""
    yes, no = cond, negated(cond)
    pairs = [tuple(family_parts.with_condition(d, c) for d in (a, b)) for c in (yes, no)]
    return (pairs[0][0], pairs[0][1]), (pairs[1][0], pairs[1][1])


@_trace.traced("kernel.cases")
def cases(first: Theorem, second: Theorem, a: Diagram, b: Diagram, cond: Cond) -> Theorem:
    """``a = b`` from the equations of :func:`two_cases`."""
    with _moving("cases"):
        _valid(a, b)
        family_moves.aligned(a, b)
        for d in (a, b):
            f = d.family
            assert f is not None
            free = {*f.counts, *f.dims}.union(*map(names_of, f.stated))
            bound = {*f.indices}.union(*(w.range.names for w in f.wires))
            if not names_of(cond) <= free - bound:
                raise KernelError("cases: the condition names no count, dimension or fixed copy")
        one, two = two_cases(a, b, cond)
    _expects("cases", first, *one)
    _expects("cases", second, *two)
    return Theorem(_TOKEN, a, b, Inference("cases", (first, second), data={"cond": cond}))


@_trace.traced("kernel.no_values")
def no_values(a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when the conditions on the counts exclude every value."""
    with _moving("no_values"):
        family_moves.aligned(a, b)
        if a.family is None or a.family.may():
            raise KernelError("no_values: the conditions allow a value")
    return Theorem(_TOKEN, a, b, Inference("no_values"))


@_trace.traced("kernel.without_boxes")
def without_boxes(t: Theorem, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when no index is left and ``t`` joins the plain diagrams."""
    with _moving("without_boxes"):
        _valid(a, b)
        family_moves.aligned(a, b)
        pair = family_parts.plain_pair(a, b)
    _expects("without_boxes", t, *pair)
    return Theorem(_TOKEN, a, b, Inference("without_boxes", (t,)))


@_trace.traced("kernel.rule")
@_trace.traced("kernel.ranged")
def ranged(t: Theorem, a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when ``t`` joins them with their boxes read as index ranges
    (:func:`~archytaszx.semantics.box_listed.range_pair`)."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics.box_listed import range_pair

    try:
        pair = range_pair(a, b)
    except PathSumUnsupported as exc:
        raise KernelError(f"ranged: {exc}") from exc
    _expects("ranged", t, *pair)
    return Theorem(_TOKEN, a, b, Inference("ranged", (t,)))


def rule(d: Diagram, step: RewriteStep) -> Theorem:
    """``d = d'`` by re-applying ``step`` to ``d`` at its rediscovered match; a step of a pure
    rule must consume no discard."""
    from archytaszx.rewrite.rules_discard import MIXED_RULES

    if step.rule_name not in MIXED_RULES and any(
        n in d.nodes and d.nodes[n].generator_type.name in MIXED_ONLY
        for n in step.consumed_node_ids
    ):
        raise KernelError(f"the pure rule {step.rule_name} consumes a discard")
    failure, after = _replay_one(d.copy(), 0, step, True)
    if failure is not None:
        raise KernelError(failure)
    nodes = ", ".join(f"n{int(n)}" for n in sorted(step.consumed_node_ids, key=int))
    equations = tuple(c.equation for c in assumed(step.dimension_constraints))
    inference = Inference("rule", rule=step.rule_name, detail=nodes, data={"step": step})
    return Theorem(_TOKEN, d, after, inference, equations)


@_trace.traced("kernel.iso")
def iso(a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` for isomorphic comparison views."""
    if not (_same(a, b) or views_isomorphic(comparison_view(a), comparison_view(b))):
        raise KernelError("the diagrams have different comparison views")
    return Theorem(_TOKEN, a, b, Inference("iso"))


def _values(d: Diagram) -> list[sp.Expr]:
    """The coefficients of every Z and X spider of ``d`` and its scalar."""
    out = [d.scalar.to_sympy()]
    for node in d.nodes.values():
        if node.phase is None:
            continue
        if not node.phase.dim.is_concrete:
            raise KernelError("a spider parameter at a symbolic dimension")
        out += [node.phase.coefficient(k).to_sympy() for k in range(1, node.phase.dim.to_int())]
    return out


def _keyed(d: Diagram, cert: numfield.FieldCertificate, tokens: dict[str, int]) -> Diagram:
    """A copy of ``d`` with each spider coefficient replaced by an integer naming its field key,
    scalar one and no parameters."""
    out = d.copy()
    out.set_parameters({})
    out.set_scalar(Scalar.one())
    for nid, node in d.nodes.items():
        if node.phase is None:
            continue
        dim = node.phase.dim
        weights = {}
        for k in range(1, dim.to_int()):
            key = str(numfield.key(cert, node.phase.coefficient(k).to_sympy()))
            weights[k] = Scalar(sp.Integer(tokens.setdefault(key, len(tokens) + 2)))
        out.set_phase(nid, PhaseVector.from_weights(dim, weights))
    return out


@_trace.traced("kernel.algebraic")
def algebraic(a: Diagram, b: Diagram, cert: numfield.FieldCertificate | None = None) -> Theorem:
    """``a = b`` when a node renaming carries ``a`` onto ``b`` with every spider coefficient
    and the scalar equal in the number field of ``cert``: ``a = a'`` (``a`` with ``b``'s
    values), then :func:`iso`. ``cert`` is built from the values when not given; it is
    checked either way."""
    if a.bang_boxes or b.bang_boxes:
        raise KernelError("an algebraic meet of diagrams with bang boxes")
    values = _values(a) + _values(b)
    try:
        if cert is None:
            cert = numfield.certificate(values)
        numfield.check(cert)
        tokens: dict[str, int] = {}
        ka, kb = _keyed(a, cert, tokens), _keyed(b, cert, tokens)
        same_scalar = numfield.key(cert, a.scalar.to_sympy()) == numfield.key(
            cert, b.scalar.to_sympy()
        )
    except (numfield.NumberFieldError, NotAlgebraicError) as exc:
        raise KernelError(f"no number-field certificate: {exc}") from exc
    nodes = isomorphism(ka, kb, symmetric_legs=True)
    if nodes is None or not same_scalar:
        raise KernelError("the diagrams differ beyond equal algebraic values")
    target = a.copy()
    for nid in a.nodes:
        target.set_phase(nid, b.nodes[nodes[nid]].phase)
    target.set_scalar(b.scalar)
    step = Theorem(_TOKEN, a, target, Inference("algebraic", data={"field": cert}))
    return trans(step, iso(target, b))


@_trace.traced("kernel.contraction")
def contraction(
    a: Diagram,
    b: Diagram,
    max_steps: int = 64,
    contracted: tuple[Diagram, Diagram, SymbolicTensor, SymbolicTensor] | None = None,
) -> Theorem:
    """``a = b`` when the symbolic contractions of both (both doubled when either has a
    discard), every symbol formal, agree; ``contracted`` (a decision's ``(a, b, tensor_a,
    tensor_b)``) supplies them when it names these very diagrams, both pure."""
    from archytaszx.algebra.scalar import ScalarBudgetError
    from archytaszx.diagram.mixed import is_pure
    from archytaszx.semantics.check import compare_symbolic
    from archytaszx.semantics.contract_symbolic import (
        SymbolicContractionDomainError,
        SymbolicContractionUnsupportedError,
        contract_symbolic_pair,
    )

    try:
        if (
            contracted is not None
            and contracted[0] is a
            and contracted[1] is b
            and is_pure(a)
            and is_pure(b)
        ):
            left, right = contracted[2], contracted[3]
        else:
            left, right = contract_symbolic_pair(a, b, max_steps=max_steps)
        comparison = compare_symbolic(left, right)
    except (
        SymbolicContractionUnsupportedError,
        SymbolicContractionDomainError,
        ScalarBudgetError,
    ) as exc:
        raise KernelError(f"no symbolic contraction: {exc}") from exc
    if not comparison.matched:
        raise KernelError(f"the symbolic contractions differ: {comparison.reason}")
    return Theorem(_TOKEN, a, b, Inference("contraction"))


@_trace.traced("kernel.path_sum")
def path_sum(a: Diagram, b: Diagram) -> Theorem:
    """``a = b`` when :func:`~archytaszx.semantics.pathsum_diagram.compare_path_sums` reduces
    their path sums to one form."""
    from archytaszx.semantics.pathsum_diagram import compare_path_sums

    try:
        found = compare_path_sums(a, b)
    except PathSumError as exc:
        raise KernelError(f"no path sum: {exc}") from exc
    if found.status != "equal":
        raise KernelError(f"the path sums are not equal: {found.reason}")
    return Theorem(_TOKEN, a, b, Inference("path_sum"))


@_trace.traced("kernel.repeel")
def repeel(
    source: Diagram,
    index: str,
    a_last: frozenset[BangBoxId] = frozenset(),
    b_last: frozenset[BangBoxId] = frozenset(),
    a_first: frozenset[BangBoxId] = frozenset(),
    b_first: frozenset[BangBoxId] = frozenset(),
) -> Theorem:
    """``a = b`` for ``a`` and ``b`` two joint peels of ``source``'s boxes carrying ``index``
    (:func:`~archytaszx.diagram.bangbox.peel_owners`; when not all peel, of those whose
    multiplicity has a positive constant term), the boxes of ``a_last`` and of ``b_last``
    peeling their last copy, those of ``a_first`` and of ``b_first`` their first copy."""
    from archytaszx.diagram.bangbox import BangBoxError, peel_owners

    try:
        a = peel_owners(source, index, last=a_last, first=a_first).diagram
        b = peel_owners(source, index, last=b_last, first=b_first).diagram
    except BangBoxError:
        try:
            a = peel_owners(source, index, last=a_last, partial=True, first=a_first).diagram
            b = peel_owners(source, index, last=b_last, partial=True, first=b_first).diagram
        except BangBoxError as exc:
            raise KernelError(f"repeel: {exc}") from exc
    data: dict[str, object] = {"source": source, "index": index}
    if a_first or b_first:
        data["first"] = (a_first, b_first)
    return Theorem(_TOKEN, a, b, Inference("repeel", data=data))


@_trace.traced("kernel.peel")
def peel(
    d: Diagram,
    index: str,
    last: frozenset[BangBoxId] = frozenset(),
    first: frozenset[BangBoxId] = frozenset(),
) -> Theorem:
    """``d = d'`` for ``d'`` the joint peel of ``d``'s boxes carrying ``index``
    (:func:`~archytaszx.diagram.bangbox.peel_owners`; when not all peel, of those whose
    multiplicity has a positive constant term); the boxes of ``last`` peel their last copy,
    those of ``first`` their first."""
    from archytaszx.diagram.bangbox import BangBoxError, peel_owners

    try:
        after = peel_owners(d, index, last=last, first=first).diagram
    except BangBoxError:
        try:
            after = peel_owners(d, index, last=last, partial=True, first=first).diagram
        except BangBoxError as exc:
            raise KernelError(f"peel: {exc}") from exc
    data: dict[str, object] = {"index": index, "last": last}
    return Theorem(_TOKEN, d, after, Inference("peel", data=data))


def _slot_pattern(d: Diagram) -> tuple[tuple[tuple[object, int | None], ...], ...] | None:
    """Per boundary list, each slot's copy count and the first position of its box block
    (``groups``; None off a box); None when a slot lies in more than one box or in a box with a
    parent."""
    out: list[tuple[tuple[object, int | None], ...]] = []
    for refs in (d.boundary_inputs, d.boundary_outputs):
        rows: list[tuple[object, int | None]] = []
        first: dict[tuple[BangBoxId, int], int] = {}
        for i, ref in enumerate(refs):
            if any(box.port_scope for box in d.bang_boxes.values()):
                return None
            owners = [b for b, box in d.bang_boxes.items() if ref.node_id in box.node_scope]
            if not owners:
                rows.append((1, None))
                continue
            if len(owners) > 1 or d.bang_boxes[owners[0]].parent is not None:
                return None
            box = d.bang_boxes[owners[0]]
            block = next((j for j, g in enumerate(box.groups) if ref.node_id in g), -1)
            at = first.setdefault((box.id, block), i)
            rows.append((sp.expand(box.multiplicity.to_sympy()), at))
        out.append(tuple(rows))
    return tuple(out)


@_trace.traced("kernel.regroup")
def regroup(t: Theorem, lhs: Diagram, rhs: Diagram) -> Theorem:
    """``lhs = rhs`` from ``t`` when each is its side of ``t`` with only box groups changed and
    both pairs of sides lay out their slots alike (:func:`_slot_pattern`), so one slot
    permutation carries ``t``'s sides to ``lhs`` and ``rhs``."""
    for old, new in ((t.lhs, lhs), (t.rhs, rhs)):
        if set(old.bang_boxes) != set(new.bang_boxes):
            raise KernelError("regroup: the boxes differ")
        moved = old.copy()
        for box_id, box in new.bang_boxes.items():
            moved.set_bang_box_extension(box_id, groups=box.groups)
        if not _same(moved, new):
            raise KernelError("regroup: the sides differ beyond box groups")
    before = [_slot_pattern(d) for d in (t.lhs, t.rhs)]
    after = [_slot_pattern(d) for d in (lhs, rhs)]
    if None in before or None in after or before[0] != before[1] or after[0] != after[1]:
        raise KernelError("regroup: the sides lay out their slots differently")
    inference = Inference("regroup", (t,))
    return Theorem(_TOKEN, lhs, rhs, inference, t.assumptions, _domain(t))


@_trace.traced("kernel.identity_slide")
def identity_slide(d: Diagram, slid: Diagram, copy: frozenset[NodeId]) -> Theorem:
    """``d = slid`` when ``slid`` is one of
    :func:`~archytaszx.semantics.induction.identity_slides` of ``d`` and ``copy``: a phaseless
    Z(1 -> 1) holding a boundary slot removed (identity) and put on a wire into ``copy``, in the
    boxes of both its old neighbour and its new one."""
    from archytaszx.semantics.induction import identity_slides

    for candidate in identity_slides(d, copy):
        if _same(candidate, slid):
            return Theorem(_TOKEN, d, slid, Inference("identity_slide"))
    raise KernelError("identity_slide: the diagram is no identity slide of the other")


@_trace.traced("kernel.box_split")
def box_split(d: Diagram, split: Diagram, copy: frozenset[NodeId]) -> Theorem:
    """``d = split`` when ``split`` is one of
    :func:`~archytaszx.semantics.induction.boxed_splits` of ``d`` and ``copy``: a boxed spider
    unfused, in each of its boxes, into itself and a phaseless leaf (spider fusion in every
    copy)."""
    from archytaszx.semantics.induction import boxed_splits

    for candidate, _copy in boxed_splits(d, copy):
        if _same(candidate, split):
            return Theorem(_TOKEN, d, split, Inference("box_split"))
    raise KernelError("box_split: the diagram is no boxed spider split of the other")


def _align_group(d: Diagram, root: BangBoxId) -> list[BangBoxId]:
    """The alignment group of ``root`` when it may merge into one box: two or more top-level
    node-scope boxes without links, chains, trees, feeds, children or groups off the root, of one
    multiplicity, index and sheets flag, at most one copy scalar, pairwise disjoint scopes
    that meet no other box, and no box aligned to a member other than ``root``."""
    from archytaszx.diagram.bangbox import aligned_members

    members = aligned_members(d, root)
    boxes = [d.bang_boxes[m] for m in members]
    if len(members) < 2 or members[0] != root or boxes[0].align is not None:
        raise KernelError("align_merge: no alignment group at the box")
    head = boxes[0]
    for box in boxes:
        if (
            box.parent is not None
            or not box.node_scope
            or box.port_scope
            or box.links
            or box.cyclic
            or box.tree
            or box.feed is not None
            or box.pair_of is not None
            or (box.groups and box is not head)
            or box.sheets != head.sheets
            or box.index != head.index
            or sp.expand(box.multiplicity.to_sympy() - head.multiplicity.to_sympy()) != 0
        ):
            raise KernelError("align_merge: the aligned boxes differ in kind, count or index")
    if sum(box.copy_scalar is not None for box in boxes) > 1:
        raise KernelError("align_merge: two aligned boxes carry copy scalars")
    seen: set[NodeId] = set()
    for box in boxes:
        if seen & box.node_scope:
            raise KernelError("align_merge: the aligned scopes overlap")
        seen |= box.node_scope
    for box_id, box in d.bang_boxes.items():
        if box_id in members:
            continue
        if box.parent in members or box.align in members[1:]:
            raise KernelError("align_merge: a box lies in or aligns to a member")
        if box.node_scope & seen or any(r.node_id in seen for r in box.port_scope):
            raise KernelError("align_merge: another box meets the aligned scopes")
    return members


@_trace.traced("kernel.align_merge")
def align_merge(d: Diagram, merged: Diagram) -> Theorem:
    """``d = merged`` when ``merged`` is :func:`~archytaszx.diagram.bangbox.align_merged` of one
    alignment group of ``d`` passing :func:`_align_group`: copy j of each member wired to copy j
    of the others is copy j of one box over the union of their scopes."""
    from archytaszx.diagram.bangbox import BangBoxError, align_merged

    roots = sorted({b.align for b in d.bang_boxes.values() if b.align is not None})
    refusals: list[str] = []
    for root in roots:
        if root not in d.bang_boxes:
            continue
        try:
            _align_group(d, root)
            candidate = align_merged(d, root)
        except (KernelError, BangBoxError) as exc:
            refusals.append(f"box {root}: {exc}")
            continue
        if _same(candidate, merged):
            return Theorem(_TOKEN, d, merged, Inference("align_merge", data={"box": root}))
    raise KernelError(
        "align_merge: the diagram is no aligned box merge of the other"
        + (f" ({'; '.join(refusals)})" if refusals else "")
    )


def _chain_group(d: Diagram, root: BangBoxId) -> list[BangBoxId]:
    """The alignment group of ``root`` when it may be one chain box: two or more top-level
    open node-scope boxes without trees, feeds, groups, children or pair boxes, of one
    multiplicity, index and sheets flag, at least one with links and each link's ports in its
    own scope, at most one copy scalar, pairwise disjoint scopes that meet no other box."""
    from archytaszx.diagram.bangbox import aligned_members

    members = aligned_members(d, root)
    boxes = [d.bang_boxes[m] for m in members]
    if len(members) < 2 or members[0] != root or boxes[0].align is not None:
        raise KernelError("chain_split: no alignment group at the box")
    head = boxes[0]
    for box in boxes:
        if (
            box.parent is not None
            or not box.node_scope
            or box.port_scope
            or box.cyclic
            or box.tree
            or box.feed is not None
            or box.pair_of is not None
            or box.groups
            or box.sheets != head.sheets
            or box.index != head.index
            or sp.expand(box.multiplicity.to_sympy() - head.multiplicity.to_sympy()) != 0
        ):
            raise KernelError("chain_split: the aligned boxes differ in kind, count or index")
        scope = box.node_scope
        if any(p.node_id not in scope or q.node_id not in scope for p, q in box.links):
            raise KernelError("chain_split: a link leaves its box")
    if not any(box.links for box in boxes):
        raise KernelError("chain_split: no aligned box is a chain")
    if sum(box.copy_scalar is not None for box in boxes) > 1:
        raise KernelError("chain_split: two aligned boxes carry copy scalars")
    seen: set[NodeId] = set()
    for box in boxes:
        if seen & box.node_scope:
            raise KernelError("chain_split: the aligned scopes overlap")
        seen |= box.node_scope
    for box_id, box in d.bang_boxes.items():
        if box_id in members:
            continue
        if box.parent in members or box.align in members[1:] or box.pair_of in members:
            raise KernelError("chain_split: a box lies in, aligns to or pairs over a member")
        if box.node_scope & seen or any(r.node_id in seen for r in box.port_scope):
            raise KernelError("chain_split: another box meets the aligned scopes")
    return members


@_trace.traced("kernel.chain_split")
def chain_split(d: Diagram, split: Diagram) -> Theorem:
    """``d = split`` when ``d`` is :func:`~archytaszx.diagram.bangbox.chain_merged` of one
    alignment group of ``split`` passing :func:`_chain_group`, links in any order: copy j of a
    chain box over independent chains is copy j of each chain's aligned box."""
    from archytaszx.diagram.bangbox import BangBoxError, chain_merged

    roots = sorted({b.align for b in split.bang_boxes.values() if b.align is not None})
    for root in roots:
        if root not in split.bang_boxes or root not in d.bang_boxes:
            continue
        try:
            members = _chain_group(split, root)
            candidate = chain_merged(split, root)
        except (KernelError, BangBoxError):
            continue
        links = d.bang_boxes[root].links
        got = [link for m in members for link in split.bang_boxes[m].links]
        if len(set(links)) != len(links) or sorted(links, key=str) != sorted(got, key=str):
            continue
        candidate.set_bang_box_extension(root, links=links)
        if _same(candidate, d):
            return Theorem(_TOKEN, d, split, Inference("chain_split", data={"box": root}))
    raise KernelError("chain_split: the diagram is no chain box split of the other")


@_trace.traced("kernel.power_split")
def power_split(d: Diagram, split: Diagram) -> Theorem:
    """``d = split`` when ``split`` is :func:`~archytaszx.diagram.bangbox.split_power` of one
    box of ``d``: its ``b^(e + 1)`` copies as ``b`` boxes of ``b^e`` copies, box c reading the
    copy index as ``index + c b^e``."""
    from archytaszx.diagram.bangbox import BangBoxError, split_power

    for box_id in sorted(d.bang_boxes):
        try:
            candidate, _boxes = split_power(d, box_id)
        except BangBoxError:
            continue
        if _same(candidate, split):
            return Theorem(_TOKEN, d, split, Inference("power_split", data={"box": box_id}))
    raise KernelError("power_split: the diagram is no power box split of the other")


@_trace.traced("kernel.instance")
def instance(t: Theorem, symbol: str, value: object) -> Theorem:
    """``t`` with the free multiplicity ``symbol`` replaced by ``value`` (a
    :class:`~archytaszx.diagram.bangbox.Mult`) in boxes, scalar, phases and leg dimensions of
    both sides (:func:`~archytaszx.semantics.induction.rename_multiplicity`)."""
    from archytaszx.diagram.bangbox import BangBoxError, Mult, index_symbols
    from archytaszx.semantics.induction import rename_multiplicity

    if not isinstance(value, Mult):
        raise KernelError(f"instance: {value!r} is not a multiplicity")
    if symbol not in free_mult_symbols(t.lhs) | free_mult_symbols(t.rhs):
        raise KernelError(f"instance: {symbol!r} is not a free multiplicity")
    bound = index_symbols(t.lhs) | index_symbols(t.rhs)
    if symbol in bound or value.free_symbols & bound:
        raise KernelError("instance: a symbol is a copy index")
    _refuse_on("instance", (t,), frozenset({symbol}))
    errors: tuple[type[Exception], ...] = (*_INDUCTION_ERRORS, BangBoxError)
    try:
        lhs, rhs = (rename_multiplicity(d, symbol, value) for d in (t.lhs, t.rhs))
    except errors as exc:
        raise KernelError(f"instance raised {type(exc).__name__}: {exc}") from exc
    data: dict[str, object] = {"symbol": symbol, "value": value}
    inference = Inference("instance", (t,), detail=f"{symbol} = {value}", data=data)
    return Theorem(_TOKEN, lhs, rhs, inference, t.assumptions, _domain(t))


@_trace.traced("kernel.leg_move")
def leg_move(d: Diagram, moved: Diagram, copy: frozenset[NodeId]) -> Theorem:
    """``d = moved`` when ``moved`` is one of
    :func:`~archytaszx.semantics.induction.leg_moves` of ``d`` and ``copy``: legs moved between
    two unboxed spiders of one type wired together (spider fusion, then unfusion)."""
    from archytaszx.semantics.induction import leg_moves

    for candidate in leg_moves(d, copy):
        if _same(candidate, moved):
            return Theorem(_TOKEN, d, moved, Inference("leg_move"))
    raise KernelError("leg_move: the diagram is no leg move of the other")


@_trace.traced("kernel.w_fusion")
def w_fusion(d: Diagram) -> Theorem:
    """``d = d'`` for ``d'`` the :func:`~archytaszx.semantics.induction.w_fused` image of ``d``:
    a top-level box fed by one output leg of a W node, its copy re-checked by exact symbolic
    contraction to be ``c`` W(1 -> m) after a Z with weights ``w`` (``w_0 = 1``), fused into
    that leg (W associativity; the weighted Z moved before the W node, its only output)."""
    from archytaszx.semantics.induction import w_fused

    try:
        after = w_fused(d)
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"w_fusion raised {type(exc).__name__}: {exc}") from exc
    return Theorem(_TOKEN, d, after, Inference("w_fusion"))


@_trace.traced("kernel.phase_table")
def phase_table(d: Diagram, step: RewriteStep) -> Theorem:
    """``d = d'`` by re-applying the bilinear phase-table rewrite ``step`` of
    :mod:`archytaszx.rewrite.phase_table` at its match, one of the tables of ``d``."""
    from archytaszx.rewrite.phase_table import PhaseTableMatch, find_phase_tables, rewrite_one

    match = step.match
    if not isinstance(match, PhaseTableMatch) or match not in find_phase_tables(d):
        raise KernelError("phase_table: the match is no bilinear phase table of the diagram")
    after, again = rewrite_one(d, match)
    if again != step:
        raise KernelError("phase_table: the step differs from its replay")
    nodes = ", ".join(f"n{int(n)}" for n in step.consumed_node_ids)
    inference = Inference("phase_table", rule=step.rule_name, detail=nodes, data={"step": step})
    return Theorem(_TOKEN, d, after, inference)


def phase_tables(d: Diagram) -> Theorem:
    """``d = d'`` for ``d'`` the result of
    :func:`~archytaszx.rewrite.phase_table.rewrite_phase_tables` of ``d``, one table at a
    time."""
    from archytaszx.rewrite.phase_table import phase_table_steps

    out = refl(d)
    for _, step in phase_table_steps(d):
        nxt = phase_table(out.rhs, step)
        out = nxt if out.inference.kind == "refl" else trans(out, nxt)
    return out


def _plugged(d: Diagram, region: frozenset[NodeId], hypothesis: Diagram) -> tuple[Diagram, object]:
    """The part of ``d`` off ``region`` with its cut ends open, ``region`` read as
    ``hypothesis`` through cut wires; and where the region sits in ``d``'s boundary lists."""
    from archytaszx.semantics.induction import _copy_side, find_cut_region, scalar_ratio

    cut = find_cut_region(d, region, hypothesis)
    if cut is None:
        raise KernelError("the region is not the hypothesis diagram through cut wires")
    try:
        copy, held = _copy_side(d, cut, scalar_ratio(d.scalar, hypothesis.scalar))
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"the part off the region: {exc}") from exc
    place = {r: (0, i) for i, r in enumerate(cut.inputs)}
    place.update({r: (1, i) for i, r in enumerate(cut.outputs)})
    slots = tuple(
        place[r] for refs in (d.boundary_inputs, d.boundary_outputs) for r in refs if r in place
    )
    return copy, (held, slots)


@_trace.traced("kernel.contraction")
def local_contraction(
    a: Diagram,
    region_a: frozenset[NodeId],
    b: Diagram,
    region_b: frozenset[NodeId],
    hypothesis: Diagram,
    max_steps: int = 64,
) -> Theorem:
    """``a = b`` when ``region_a`` of ``a`` and ``region_b`` of ``b`` read as ``hypothesis``
    through cut wires in the same places, and the rest of each, cut ends open, meet by
    :func:`contraction`."""
    from archytaszx.semantics.induction import _interface

    copy_a, at_a = _plugged(a, region_a, hypothesis)
    copy_b, at_b = _plugged(b, region_b, hypothesis)
    if at_a != at_b:
        raise KernelError("the regions sit in different places of the two diagrams")
    if _interface(copy_a) != _interface(copy_b):
        raise KernelError("the parts off the regions have different interfaces")
    try:
        contraction(copy_a, copy_b, max_steps)
    except KernelError as exc:
        if "step budget" not in str(exc):
            raise
        contraction(copy_a, copy_b, 4 * max_steps)
    data: dict[str, object] = {
        "region_a": region_a,
        "region_b": region_b,
        "hypothesis": hypothesis,
        "parts": (copy_a, copy_b),
    }
    return Theorem(_TOKEN, a, b, Inference("contraction", data=data))


@_trace.traced("kernel.congr")
def congr(t: Theorem, context: Diagram, cut: CutRegion) -> Theorem:
    """``context = context'`` where ``cut``'s region of ``context`` reads as ``t.lhs`` through
    its cut wires and ``context'`` has it replaced by ``t.rhs``."""
    from archytaszx.semantics.induction import _cut_wires

    region = cut.region
    if not region <= frozenset(context.nodes):
        raise KernelError("congr: the region is not part of the context")
    cuts = _cut_wires(context, region)
    if dict(cut.cuts) != cuts:
        raise KernelError("congr: the cut wires are not the region's")
    held = [r for refs in (context.boundary_inputs, context.boundary_outputs) for r in refs]
    for refs, direction in ((cut.inputs, Direction.INPUT), (cut.outputs, Direction.OUTPUT)):
        wanted = [r for r in held if r.node_id in region and r.direction is direction]
        wanted += [r for r in cuts if r.direction is direction]
        if len(refs) != len(wanted) or set(refs) != set(wanted):
            raise KernelError("congr: the region's boundary is not its slots and cut ends")
    if can_vanish(t.lhs.scalar):
        raise KernelError("congr: the theorem's left side has a scalar that can be 0")
    try:
        if not isomorphic(_bare(_cut_extract(context, cut)), _bare(t.lhs)):
            raise KernelError("congr: the region is not the theorem's left side")
        plugged = replace_cut_region(context, cut, t.lhs, t.rhs, contiguous=False)
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"congr raised {type(exc).__name__}: {exc}") from exc
    data: dict[str, object] = {"cut": cut}
    inference = Inference("congr", (t,), data=data)
    return Theorem(_TOKEN, context, plugged, inference, t.assumptions, _domain(t))


@_trace.traced("kernel.symm")
def symm(t: Theorem) -> Theorem:
    """``rhs = lhs`` from ``lhs = rhs``."""
    return Theorem(_TOKEN, t.rhs, t.lhs, Inference("symm", (t,)), t.assumptions, _domain(t))


@_trace.traced("kernel.trans")
def trans(a: Theorem, b: Theorem) -> Theorem:
    """``a.lhs = b.rhs`` when ``a.rhs`` is ``b.lhs``."""
    if not _same(a.rhs, b.lhs):
        raise KernelError("trans: the middle diagrams differ")
    assumptions = _merge(a.assumptions, b.assumptions)
    return Theorem(_TOKEN, a.lhs, b.rhs, Inference("trans", (a, b)), assumptions, _domain(a, b))


def chain(start: Diagram, steps: Sequence[RewriteStep]) -> Theorem:
    """``start = d_n`` through every step in order."""
    out: Theorem | None = None
    current = start
    for step in steps:
        nxt = rule(current, step)
        out = nxt if out is None else trans(out, nxt)
        current = nxt.rhs
    return out if out is not None else refl(start)


@_trace.traced("kernel.induction")
def induction(
    start: Diagram,
    goal: Diagram,
    index: str,
    step_symbol: str,
    base: Theorem,
    side: InductionSide,
    expose: Theorem,
    region: frozenset[NodeId],
    step: Theorem,
    *,
    cut: CutRegion | None = None,
    tree: BangBoxId | None = None,
    offset: str | None = None,
    parameter: tuple[str, sp.Expr] | None = None,
) -> Theorem:
    """``start = goal`` for every value of ``index`` (see the module docstring); with ``cut``
    the region meets the rest at cut wires (a chain), with ``tree`` (a tree box id) it is the
    exposed diagram without the box that tree feeds. With ``offset`` (a fresh symbol ``s``)
    the claim inducted on is both sides with the box carrying ``index`` reading its copy index
    as ``copy index + s``, for every ``s``: at 0 both sides must not depend on ``s``, the
    successors read ``+ s`` and the hypothesis diagrams ``+ s + 1``. With ``parameter``
    ``(a, v)`` (``a`` a real symbol read only in node phases) the claim is for every real ``a``
    and the hypothesis diagrams read ``a = v``."""
    live = free_mult_symbols(start) | free_mult_symbols(goal)
    if index not in live or step_symbol in live:
        raise KernelError(f"{index!r} is not a free multiplicity or {step_symbol!r} is not fresh")
    k = step_symbol
    bound = frozenset(s for s in (index, k, offset) if s)
    moved = _parameter_move(start, goal, bound, parameter)
    if parameter is not None:
        bound |= {parameter[0]}
    _refuse_on("induction", (base, expose, step), bound)
    try:
        if not (_same(base.lhs, induction_base(start, index))):
            raise KernelError("the base theorem does not start at the start side at 0")
        if not _same(base.rhs, induction_base(goal, index)):
            raise KernelError("the base theorem does not end at the goal side at 0")
        own, other = (start, goal) if side is InductionSide.START else (goal, start)
        shift = _offset_shift(start, goal, index, k, offset)
        own_s, other_s = own, other
        if shift is not None:
            own_s, other_s = shift(own, index, 0), shift(other, index, 0)
        peeled = induction_successor(own_s, index, k)
        other_peeled = induction_successor(other_s, index, k)
        if peeled is None or other_peeled is None:
            raise KernelError("a successor has no single box to peel")
        if not _same(expose.lhs, peeled):
            raise KernelError("the exposing theorem does not start at the peeled successor")
        exposed = expose.rhs
        hypothesis = induction_hypothesis(own, index, k)
        other_k = induction_hypothesis(other, index, k)
        if shift is not None:
            hypothesis, other_k = shift(hypothesis, k, 1), shift(other_k, k, 1)
        if moved is not None:
            hypothesis, other_k = moved(hypothesis), moved(other_k)
        if cut is not None:
            if cut.region != region or not region <= frozenset(exposed.nodes):
                raise KernelError("the cut region is not the hypothesis region")
            if not isomorphic(_bare(_cut_extract(exposed, cut)), _bare(hypothesis)):
                raise KernelError("the cut region is not the hypothesis diagram")
            replaced = replace_cut_region(exposed, cut, hypothesis, other_k)
        elif tree is not None:
            tree_id = tree
            rest = unfed(exposed, tree_id)
            if region != frozenset(rest.nodes) or not isomorphic(rest, hypothesis):
                raise KernelError("the unfed exposed diagram is not the hypothesis diagram")
            replaced = fed_replacement(exposed, tree_id, hypothesis, other_k)
        else:
            if not region <= frozenset(exposed.nodes) or _crosses(exposed, region):
                raise KernelError(
                    "the hypothesis region is not a closed part of the exposed diagram"
                )
            if not isomorphic(_bare(_extract(exposed, region, with_boxes=True)), _bare(hypothesis)):
                raise KernelError("the hypothesis region is not the hypothesis diagram")
            replaced = replace_region(exposed, region, hypothesis, other_k)
        if not (_same(step.lhs, replaced) and _same(step.rhs, other_peeled)):
            raise KernelError("the step theorem does not run from the replaced to the other side")
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"rebuilding the induction raised {type(exc).__name__}: {exc}") from exc
    data: dict[str, object] = {
        "index": index,
        "step": k,
        "side": side,
        "peeled": peeled,
        "other_peeled": other_peeled,
        "own_k": hypothesis,
        "other_k": other_k,
        "replaced": replaced,
        "region": region,
        "exposed": exposed,
        "window": "cut" if cut is not None else "tree" if tree is not None else "region",
    }
    kind = "induction"
    if offset is not None:
        data["offset"] = offset
        kind = "induction_offset"
    if parameter is not None:
        data["parameter"] = parameter
        kind = f"{kind}_param"
    assumptions = _merge(base.assumptions, expose.assumptions, step.assumptions)
    inference = Inference(kind, (base, expose, step), data=data)
    return Theorem(_TOKEN, start, goal, inference, assumptions, _domain(base, expose, step))


@_trace.traced("kernel.periodic")
def periodic(start: Diagram, goal: Diagram, index: str, bases: Sequence[Theorem]) -> Theorem:
    """``start = goal`` for every value of ``index`` from ``bases[r]``, ``start = goal`` at
    ``index = r`` for ``r < p = len(bases)``, when both sides scale by one constant from
    ``index`` to ``index + p`` (:func:`~archytaszx.semantics.periodic.scaling`: ``index`` read
    only in the scalar and the multiplicity of at most one top-level chain box whose copy
    transfer matrix has a scalar power with period dividing ``p``)."""
    from archytaszx.semantics.decide import _instantiate_index
    from archytaszx.semantics.periodic import PeriodicError, scaling

    live = free_mult_symbols(start) | free_mult_symbols(goal)
    if index not in live or not bases:
        raise KernelError(f"{index!r} is not a free multiplicity or there is no base theorem")
    if any(b.domain for b in bases):
        raise KernelError("a base theorem holds under a restriction")
    step = len(bases)
    try:
        for value, base in enumerate(bases):
            if not _same(base.lhs, _instantiate_index(start, index, value)):
                raise KernelError(f"base {value} does not start at the start side at {value}")
            if not _same(base.rhs, _instantiate_index(goal, index, value)):
                raise KernelError(f"base {value} does not end at the goal side at {value}")
        ratios = [scaling(side, index, step) for side in (start, goal)]
    except PeriodicError as exc:
        raise KernelError(f"periodic: {exc}") from exc
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"rebuilding a base raised {type(exc).__name__}: {exc}") from exc
    if simplify(ratios[0] - ratios[1]) != 0:
        raise KernelError(f"periodic: the sides scale by {ratios[0]} and {ratios[1]}")
    data: dict[str, object] = {"index": index, "step": step, "ratio": ratios[0]}
    assumptions = _merge(*(b.assumptions for b in bases))
    return Theorem(_TOKEN, start, goal, Inference("periodic", tuple(bases), data=data), assumptions)


@_trace.traced("kernel.bounded_width")
def bounded_width(start: Diagram, goal: Diagram, proof: Sequence[Sequence[Span]]) -> Theorem:
    """``start = goal`` for every value of their one count from the spans ``proof``, checked by
    :func:`~archytaszx.semantics.bounded_width.holds` on the two sides read again."""
    from archytaszx.semantics import bounded_width as bw

    fam = bw.family(start, goal)
    if isinstance(fam, bw.Outside):
        raise KernelError(f"bounded width: {fam}")
    try:
        held = bw.holds(fam, proof)
    except bw.OverLimit as exc:
        raise KernelError(f"bounded width: {exc}") from exc
    if not held:
        raise KernelError("bounded width: the spans are no invariant of the two sides")
    data: dict[str, object] = {"index": fam.index, "width": fam.width, "period": fam.p}
    data["spans"] = proof
    return Theorem(_TOKEN, start, goal, Inference("bounded_width", data=data))


@_trace.traced("kernel.open_width")
def open_width(start: Diagram, goal: Diagram) -> Theorem:
    """``start = goal`` for every value of their one count and one dimension, by
    :func:`~archytaszx.semantics.open_width.holds` on the two sides: as operators over a symbolic
    dimension, and as matrices at each dimension where two labels may agree."""
    from archytaszx.semantics import open_width as ow
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    try:
        pair = ow.line(start, goal)
        held = ow.holds(pair)
    except (Outside, OverLimit) as exc:
        raise KernelError(f"open width: {exc}") from exc
    if not held:
        raise KernelError("open width: the sides differ as operators")
    data: dict[str, object] = {"index": pair.index, "dim": pair.dim, "small": pair.small}
    data |= {"steps": pair.above.steps, "floor": pair.floor}
    return Theorem(_TOKEN, start, goal, Inference("open_width", data=data))


@_trace.traced("kernel.pattern_width")
def pattern_width(start: Diagram, goal: Diagram) -> Theorem:
    """``start = goal`` for every value of their one count and one dimension, by
    :func:`~archytaszx.semantics.pattern_width.first_difference`: the sides as combinations of
    patterns of equal legs and named labels."""
    from archytaszx.semantics import pattern_width as pw
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    try:
        pair = pw.patterns(start, goal)
        found = pw.first_difference(pair)
    except (Outside, OverLimit) as exc:
        raise KernelError(f"patterns: {exc}") from exc
    if found is not None:
        raise KernelError(f"patterns: the sides differ at {found} copies as combinations")
    data: dict[str, object] = {"index": pair.index, "dim": pair.dim, "floor": pair.floor}
    data["steps"] = pair.steps
    return Theorem(_TOKEN, start, goal, Inference("pattern_width", data=data))


@_trace.traced("kernel.affine_width")
def affine_width(start: Diagram, goal: Diagram) -> Theorem:
    """``start = goal`` for every value of their one count and one dimension, by
    :func:`~archytaszx.semantics.affine_width.affine`: both sides as the same integer rows."""
    from archytaszx.semantics.affine_width import affine
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    try:
        pair = affine(start, goal)
    except (Outside, OverLimit) as exc:
        raise KernelError(f"integer maps: {exc}") from exc
    if pair.differ:
        raise KernelError(f"integer maps: {pair.differ}")
    data: dict[str, object] = {"index": pair.index, "dim": pair.dim, "floor": 1}
    data["steps"] = len(pair.terms)
    return Theorem(_TOKEN, start, goal, Inference("affine_width", data=data))


def _parameter_checked(start: Diagram, goal: Diagram, name: str, value: object) -> sp.Expr:
    """``value`` once ``name`` is read only in node phases of ``start`` and ``goal`` (in one at
    least) and ``value`` is real and free of copy indices and phase indices."""
    from archytaszx.algebra.phase import INDEX, INDEX2
    from archytaszx.semantics.induction import _all_free_symbols, _phase_symbols

    expr = sp.sympify(value)
    if name not in (_phase_symbols(start) | _phase_symbols(goal)):
        raise KernelError(f"{name!r} is not a phase parameter of the claim")
    for d in (start, goal):
        if name not in _phase_symbols(d) and name in _all_free_symbols(d):
            raise KernelError(f"{name!r} is read outside node phases")
    copies = index_symbols(start) | index_symbols(goal)
    names = {str(s) for s in expr.free_symbols}
    if names & copies or expr.free_symbols & {INDEX, INDEX2} or not expr.is_real:
        raise KernelError(f"{expr} is not a real value free of the copy and phase indices")
    return cast(sp.Expr, expr)


def _parameter_move(
    start: Diagram,
    goal: Diagram,
    bound: frozenset[str],
    parameter: tuple[str, sp.Expr] | None,
) -> Callable[[Diagram], Diagram] | None:
    """None without ``parameter``; else, once ``(a, v)`` passes :func:`_parameter_checked` and
    neither ``a`` nor ``v`` reads ``bound``, a function taking a diagram to it at ``a = v``."""
    from archytaszx.semantics.induction import substitute_parameter

    if parameter is None:
        return None
    name = parameter[0]
    value = _parameter_checked(start, goal, name, parameter[1])
    if name in bound or {str(s) for s in value.free_symbols} & bound:
        raise KernelError(f"the parameter {name!r} or its value reads the induction symbols")

    def moved(d: Diagram) -> Diagram:
        return substitute_parameter(d, name, value)

    return moved


@_trace.traced("kernel.phase_instance")
def phase_instance(
    t: Theorem, symbol: str, value: object, *, normalize: bool = False, expand: bool = True
) -> Theorem:
    """``t`` with the phase parameter ``symbol`` (no clause on it) replaced by the real
    ``value`` in both sides (:func:`_parameter_checked`), phases expanded (when ``expand``) and
    powers combined when ``normalize``."""
    from archytaszx.semantics.induction import substitute_parameter

    expr = _parameter_checked(t.lhs, t.rhs, symbol, value)
    _refuse_on("phase_instance", (t,), frozenset({symbol}))
    try:
        lhs, rhs = (
            substitute_parameter(d, symbol, expr, normalize=normalize, expand=expand)
            for d in (t.lhs, t.rhs)
        )
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"phase_instance raised {type(exc).__name__}: {exc}") from exc
    data: dict[str, object] = {"symbol": symbol, "value": expr}
    inference = Inference("phase_instance", (t,), detail=f"{symbol} = {expr}", data=data)
    return Theorem(_TOKEN, lhs, rhs, inference, t.assumptions, _domain(t))


def _offset_shift(
    start: Diagram, goal: Diagram, index: str, step_symbol: str, offset: str | None
) -> Callable[[Diagram, str, int], Diagram] | None:
    """None without ``offset``; else, once ``offset`` is checked fresh and both sides at
    ``index = 0`` are unchanged by it, a function taking a diagram, the multiplicity its box
    carries and ``c`` to that diagram reading ``copy index + offset + c``."""
    from archytaszx.semantics.induction import _all_free_symbols
    from archytaszx.semantics.prove import induction_offset

    if offset is None:
        return None
    names = _all_free_symbols(start) | _all_free_symbols(goal) | {index, step_symbol}
    names |= {b.index for d in (start, goal) for b in d.bang_boxes.values() if b.index}
    if offset in names:
        raise KernelError(f"the offset {offset!r} is not fresh")
    sym = sp.Symbol(offset, integer=True, nonnegative=True)
    for d in (start, goal):
        at_zero = induction_base(induction_offset(d, index, sym), index)
        if not _same(at_zero, induction_base(d, index)):
            raise KernelError("a side at 0 depends on the offset")

    def shifted(d: Diagram, carried: str, c: int) -> Diagram:
        return induction_offset(d, carried, sym + c)

    return shifted


@_trace.traced("kernel.subst")
def _states(lhs: Diagram, rhs: Diagram) -> bool:
    """Whether neither side has a discard."""
    from archytaszx.diagram.mixed import is_pure

    return is_pure(lhs) and is_pure(rhs)


def subst(
    t: Theorem, clause: Clause, lhs: Diagram | None = None, rhs: Diagram | None = None
) -> Theorem:
    """``lhs' = rhs'`` from ``t`` and one clause ``n = e`` or ``d = v``: both sides recomputed
    from ``t``'s by :func:`~archytaszx.semantics.restrict.apply_clause` and compared id for id
    with ``lhs`` and ``rhs`` when stated. A multiplicity shift ``n = s - c`` (``c > 0``) holds
    for ``s >= c``: the clause is kept with that ``fresh_domain``. A premise clause whose
    fresh range holds every value of ``clause`` does not block it. A theorem with a discard has
    no instance without one."""
    from dataclasses import replace

    from archytaszx.semantics.restrict import MULTIPLICITY, Domain, _all_symbols, apply_clause

    if not clause.substitutes:
        raise KernelError(f"subst: {clause.text()} substitutes nothing")
    if clause.fresh and clause.fresh in _all_symbols(t.lhs, t.rhs):
        raise KernelError(f"subst: {clause.fresh} is not fresh for the theorem")
    carried = _carried_floors(t, clause)
    _refuse_on("subst", (t,), frozenset({clause.symbol}), Restriction((clause,)), carried)
    if clause.kind == MULTIPLICITY and clause.fresh and clause.fresh_domain is None:
        if clause.a < 1 or (clause.c < 0 and clause.a != 1):
            raise KernelError(f"subst: {clause.text()} leaves the naturals")
        if clause.c < 0:
            clause = replace(clause, fresh_domain=Domain(lo=Fraction(-clause.c), q=1))
    try:
        new_l = apply_clause(t.lhs, clause)
        new_r = apply_clause(t.rhs, clause)
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"subst raised {type(exc).__name__}: {exc}") from exc
    if not _states(t.lhs, t.rhs) and _states(new_l, new_r):
        raise KernelError(
            f"subst: the theorem is about channels and neither side has a discard at "
            f"{clause.text()}"
        )
    for stated, computed in ((lhs, new_l), (rhs, new_r)):
        if stated is not None and not _same(stated, computed):
            raise KernelError(f"subst: a stated side is not the theorem's side at {clause.text()}")
    inference = Inference("subst", (t,), detail=clause.text(), data={"clause": clause})
    origin = t.origin if t.origin is not None else (t.lhs, t.rhs)
    return Theorem(
        _TOKEN,
        new_l if lhs is None else lhs,
        new_r if rhs is None else rhs,
        inference,
        t.assumptions,
        (*t.domain, clause, *(c for c in carried.values() if c is not None)),
        origin,
    )


def _carried_floors(t: Theorem, clause: Clause) -> dict[Clause, Clause | None]:
    """Each box floor ``n >= v`` and each shift from ``n >= v`` of ``t`` with the floor
    ``m >= ceil((v - c)/a)`` it puts on the fresh symbol of ``clause``, ``n = a*m + c`` on a
    multiplicity; None when every ``m`` meets it."""
    from archytaszx.semantics.restrict import AFFINE, GE, MULTIPLICITY

    if clause.kind != MULTIPLICITY or clause.form not in (AFFINE, GE) or not clause.fresh:
        return {}
    out: dict[Clause, Clause | None] = {}
    for c in restricting(t):
        floor = _box_floor(c) and c.symbol == clause.symbol
        if floor or (_guard_shift(c) and _floor_only(c.fresh_domain) and c.fresh == clause.symbol):
            low = -((clause.c - _lows([c])[clause.symbol]) // clause.a)
            out[c] = _floor_clause(clause.fresh, low) if low > 0 else None
    return out


def _shift_covered(t: Theorem, shift: Clause, restriction: Restriction) -> bool:
    """Whether ``shift``, from ``n >= v`` on, holds at each value of ``n`` in ``restriction``, an
    ``n = a*m + c`` or a side condition on ``n``, at which no box of ``t`` is negative."""
    if not (_guard_shift(shift) and _floor_only(shift.fresh_domain)):
        return False
    named = [r for r in restriction.clauses if shift.fresh in _clause_symbols(r)]
    if shift.symbol in {s for r in restriction.clauses for s in _clause_symbols(r)}:
        return False
    if any(r.substitutes for r in named):
        floor = _carried_floors(t, named[0]).get(shift, shift) if len(named) == 1 else shift
        if floor is shift:
            return False
        least = 0 if floor is None else _lows([floor])[named[0].fresh]
        name = named[0].fresh
    else:
        least, name = _lows([shift])[shift.fresh], shift.fresh
    lows = _lows([*named, *box_floors(t.lhs, t.rhs, tuple(named))])
    return least <= lows.get(name, 0)


def restricted(
    t: Theorem, left: Diagram, right: Diagram, restriction: Restriction, used: Sequence[str] = ()
) -> Theorem:
    """``t`` read as the restricted claim of ``left = right``, or of their doubles when a side
    has a discard: its sides must be the restricted pair, or isomorphic to it; ``used`` names
    the floors the proof assumed."""
    from archytaszx.diagram.mixed import double, is_pure

    try:
        _about_restricted(t.lhs, t.rhs, left, right, restriction)
    except KernelError:
        if is_pure(left) and is_pure(right):
            raise
        left, right = double(left), double(right)
        _about_restricted(t.lhs, t.rhs, left, right, restriction)
    floors = _floors_used(restriction, used)
    domain = (*restriction.clauses, *(c for c in _domain(t) if c not in restriction.clauses))
    return Theorem(
        _TOKEN,
        t.lhs,
        t.rhs,
        t.inference,
        _merge(t.assumptions, floors),
        domain,
        (left, right),
    )


def _about_restricted(
    lhs: Diagram,
    rhs: Diagram,
    left: Diagram,
    right: Diagram,
    restriction: Restriction,
    channels: bool = False,
) -> None:
    """Raises KernelError unless ``lhs`` and ``rhs`` are ``left`` and ``right`` with the clauses
    substituted, with ``channels`` or their doubles, or isomorphic to them."""
    from archytaszx.diagram.mixed import double
    from archytaszx.semantics.decide import DecideError
    from archytaszx.semantics.restrict import subst_pair

    try:
        pair = subst_pair(left, right, restriction)
    except (DecideError, *_INDUCTION_ERRORS) as exc:  # type: ignore[misc]
        raise KernelError(f"restricting raised {type(exc).__name__}: {exc}") from exc

    def matches(targets: Sequence[Diagram]) -> bool:
        return all(
            _same(side, target) or views_isomorphic(comparison_view(side), comparison_view(target))
            for side, target in zip((lhs, rhs), targets, strict=True)
        )

    if not matches(pair) and not (channels and matches([double(side) for side in pair])):
        raise KernelError("the theorem is not about the restricted pair")


def _floors_used(restriction: Restriction, used: Sequence[str]) -> tuple[str, ...]:
    """The ``c <= d`` floors of the dimension clauses ``d >= c`` a proof assumed."""
    from archytaszx.semantics.restrict import DIMENSION, GE

    return tuple(
        f"{c.c} <= {c.symbol}"
        for c in restriction.clauses
        if c.kind == DIMENSION and c.form == GE and c.symbol in used
    )


@_trace.traced("kernel.shift")
def shift(t: Theorem, left: Diagram, right: Diagram, clause: Clause) -> Theorem:
    """``left = right`` at ``n = a*m + c`` for every ``m``, from ``t`` about both sides with the
    clause ``n >= c`` or ``n = a*m + c`` substituted: each side rebuilt by
    :func:`~archytaszx.semantics.restrict.apply_clause` and matched to ``t``'s side id for id or
    by isomorphic comparison views; at ``n = c``, :func:`lift`."""
    from archytaszx.semantics.restrict import EQ, MULTIPLICITY, _all_symbols, apply_clause

    if clause.kind == MULTIPLICITY and clause.form == EQ:
        return lift(t, left, right, (clause,))
    if clause.kind != MULTIPLICITY or not clause.fresh or (clause.a == 1 and clause.c == 0):
        raise KernelError(f"shift: {clause.text()} is not n = a*m + c with a > 1 or c >= 1")
    live = free_mult_symbols(left) | free_mult_symbols(right)
    if clause.symbol not in live or clause.fresh in _all_symbols(left, right):
        raise KernelError(
            f"{clause.symbol!r} is not a free multiplicity or {clause.fresh!r} is not fresh"
        )
    try:
        peeled = apply_clause(left, clause)
        other = apply_clause(right, clause)
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"rebuilding the successor raised {type(exc).__name__}: {exc}") from exc
    body = _onto(t, peeled, other)
    _refuse_on("shift", (body,), _clause_symbols(clause))
    data: dict[str, object] = {
        "index": clause.symbol,
        "step": clause.fresh,
        "count": clause.c,
        "scale": clause.a,
        "peeled": peeled,
        "other_peeled": other,
    }
    domain = (clause, *(c for c in _domain(body) if c != clause))
    inference = Inference("shift", (body,), data=data)
    return Theorem(_TOKEN, left, right, inference, body.assumptions, domain, (left, right))


@_trace.traced("kernel.lift")
def lift(t: Theorem, left: Diagram, right: Diagram, clauses: Sequence[Clause]) -> Theorem:
    """``left = right`` under the multiplicity clauses ``clauses`` (``n = c``, ``n >= c``,
    ``n = a*m + c``), from ``t`` about both sides with the clauses substituted in order, matched
    to ``t``'s sides id for id or by isomorphic comparison views; the inference ``shift`` with
    scale 0, each clause as ``(n, a, c, m)`` under ``lift`` (``a = 0`` for ``n = c``)."""
    from archytaszx.semantics.restrict import EQ, MULTIPLICITY, _all_symbols, apply_clause

    live = free_mult_symbols(left) | free_mult_symbols(right)
    taken = _all_symbols(left, right)
    for clause in clauses:
        if clause.kind != MULTIPLICITY:
            raise KernelError(f"lift: {clause.text()} is not a multiplicity clause")
        if clause.symbol not in live:
            raise KernelError(f"{clause.symbol!r} is not a free multiplicity")
        if clause.form != EQ and (not clause.fresh or clause.fresh in taken):
            raise KernelError(f"lift: {clause.text()} has no fresh symbol")
    if len({c.symbol for c in clauses}) != len(clauses) or not clauses:
        raise KernelError("lift: one clause per multiplicity")
    try:
        peeled, other = left, right
        for clause in clauses:
            peeled, other = apply_clause(peeled, clause), apply_clause(other, clause)
    except _INDUCTION_ERRORS as exc:
        raise KernelError(f"rebuilding the instance raised {type(exc).__name__}: {exc}") from exc
    body = _onto(t, peeled, other)
    _refuse_on("lift", (body,), frozenset().union(*(_clause_symbols(c) for c in clauses)))
    data: dict[str, object] = {
        "index": clauses[0].symbol,
        "step": None,
        "count": clauses[0].c,
        "scale": 0,
        "fixed": tuple((c.symbol, c.c) for c in clauses if c.form == EQ),
        "lift": tuple(
            (c.symbol, 0, c.c, None) if c.form == EQ else (c.symbol, c.a, c.c, c.fresh)
            for c in clauses
        ),
        "peeled": peeled,
        "other_peeled": other,
    }
    inference = Inference("shift", (body,), data=data)
    domain = (*clauses, *(c for c in _domain(body) if c not in clauses))
    return Theorem(_TOKEN, left, right, inference, body.assumptions, domain, (left, right))


@dataclass(frozen=True, eq=False)
class RestrictedProof:
    """A proof of ``left = right`` under ``restriction``: ``family`` set when ``proof`` proves
    the unrestricted claim (specialised by subst), otherwise a proof about the restricted
    pair; ``floors_used`` names the floors a normaliser proof assumed."""

    proof: object
    restriction: Restriction
    left: Diagram
    right: Diagram
    family: bool
    floors_used: tuple[str, ...] = ()


@dataclass(frozen=True, eq=False)
class FiniteProof:
    """A proof of ``left = right`` under a ``restriction`` with finitely many values: one
    :class:`RestrictedProof` per value combination of its finite clauses."""

    instances: tuple[tuple[Mapping[str, Fraction], RestrictedProof], ...]
    restriction: Restriction
    left: Diagram
    right: Diagram


CHANNELS_NOTE = (
    "the equality of both sides as channels (of their doubled diagrams), a global phase left out"
)
"""The header note of an export about a mixed pair with a discard."""


CHANNELS_REFUTED = "both sides differ as channels (their doubled diagrams)"
"""The header note of a refutation of a mixed pair with a discard."""


@dataclass(frozen=True, eq=False)
class SizesProof:
    """A proof of ``left = right`` for a mixed pair: ``channels`` proves its doubles equal, and
    ``sizes`` the pair itself at each size at which neither side has a discard."""

    channels: object
    sizes: tuple[RestrictedProof, ...]
    left: Diagram
    right: Diagram


def _source_of(proof: object, describe: Callable[[Diagram], str] | None) -> str:
    """The Lean export of a proof; of a theorem with a discard, of its doubles."""
    from archytaszx.diagram.mixed import MixedError, double

    if isinstance(proof, Symbolic):
        return proof.source
    if isinstance(proof, FiniteProof):
        return finite_symbolic(proof, describe).source
    if isinstance(proof, RestrictedProof) and isinstance(proof.proof, Symbolic):
        return restricted_symbolic(proof, describe).source
    theorem = check(proof)
    if not _states(theorem.lhs, theorem.rhs) and theorem.lhs.family is None:
        try:
            return symbolic(double(theorem.lhs), double(theorem.rhs), describe=describe).source
        except (KernelError, MixedError):
            return lean(theorem, describe=describe)
    return lean(theorem, describe=describe)


def sizes_symbolic(proof: SizesProof, describe: Callable[[Diagram], str] | None = None) -> Symbolic:
    """The Lean proof of a :class:`SizesProof`: the theorem over the doubled diagrams, then in
    the namespace ``Size0``, ``Size1``, ... the theorem over the pair at each size; raises
    KernelError when the sizes are not those of
    :func:`~archytaszx.semantics.discard_sizes.size_restrictions`."""
    from archytaszx.semantics.discard_sizes import size_restrictions
    from archytaszx.semantics.lean_restrict import header

    channels = proof.channels
    base = channels.restriction if isinstance(channels, (RestrictedProof, FiniteProof)) else None
    wanted = size_restrictions(proof.left, proof.right, base)
    if wanted is None or tuple(s.restriction for s in proof.sizes) != wanted:
        raise KernelError("the sizes are not those without a discard")
    bodies: list[str] = []
    imports: list[str] = []
    notes = [CHANNELS_NOTE]
    for k, size in enumerate(proof.sizes):
        if size.family or not (_same(size.left, proof.left) and _same(size.right, proof.right)):
            raise KernelError("a size is not proved on the pair at that size")
        body, more, space = _nest(_source_of(size, describe), f"Size{k}")
        bodies.append(body)
        imports += more
        notes.append(
            f"{space}: at {size.restriction.text()}, where neither side has a discard, the "
            "equality of the diagrams themselves"
        )
    source = _source_of(channels, describe)
    if "\nimport " not in source:
        source = re.sub(
            r"^(namespace|end) ArchytasZX$", rf"\1 {OPAQUE_NS}", source, flags=re.MULTILINE
        )
    have = {ln for ln in source.splitlines() if ln.startswith("import ")}
    missing = [ln for ln in dict.fromkeys(imports) if ln not in have]
    source = header(source, "\n".join(notes))
    if missing:
        at = source.index("-/\n") + 3
        source = source[:at] + "\n".join(missing) + "\n" + source[at:]
    domain = () if base is None else base.clauses
    return Symbolic(proof.left, proof.right, "\n\n".join([source.rstrip(), *bodies]) + "\n", domain)


def finite_symbolic(
    proof: FiniteProof, describe: Callable[[Diagram], str] | None = None
) -> Symbolic:
    """The Lean proof of a :class:`FiniteProof`: each instance's export, then the case split
    over the finite clauses' values (:func:`~archytaszx.semantics.lean_finite.combine`); raises
    KernelError when the instances are not exactly the value combinations of the finite
    clauses, or an instance is not about ``left = right`` at its values."""
    from archytaszx.semantics.lean_finite import FiniteUnsupported, combine
    from archytaszx.semantics.restrict import DIMENSION, MULTIPLICITY

    finite = proof.restriction.finite
    if not finite:
        raise KernelError("the restriction has no clause with finitely many values")
    wanted = [
        {c.symbol: v for c, v in zip(finite, combo, strict=True)}
        for combo in itertools.product(*(c.values for c in finite))
    ]
    given = [dict(at) for at, _ in proof.instances]
    if given != wanted:
        raise KernelError(
            "the instances are not the value combinations of " + ", ".join(c.text() for c in finite)
        )
    sources: list[tuple[Mapping[str, Fraction], str]] = []
    for at, inner in proof.instances:
        if inner.restriction != proof.restriction.instance_at(at):
            raise KernelError(f"an instance is not restricted to {at}")
        if not (_same(inner.left, proof.left) and _same(inner.right, proof.right)):
            raise KernelError("an instance is about another pair")
        if isinstance(inner.proof, Symbolic):
            source = restricted_symbolic(inner, describe).source
        else:
            theorem = check(inner)
            own = inner.restriction.clauses
            if any(
                c not in own and not _discharged(c, inner.restriction) for c in restricting(theorem)
            ):
                raise KernelError("an instance holds only under a further restriction")
            source = lean(theorem, describe=describe)
        sources.append((at, source))
    integral = {
        c.symbol: c.kind in (MULTIPLICITY, DIMENSION)
        and all(v.denominator == 1 and v >= 0 for v in c.values)
        for c in finite
    }
    try:
        shared = all(inner.family for _, inner in proof.instances)
        source = combine(sources, integral, proof.restriction.text(), _var, shared)
    except FiniteUnsupported as exc:
        raise KernelError(f"no combined export: {exc}") from exc
    return Symbolic(proof.left, proof.right, source, proof.restriction.clauses)


def _discharged(clause: Clause, restriction: Restriction) -> bool:
    """Whether every value ``restriction`` allows for ``clause``'s free symbol lies in the
    clause's ``fresh_domain``: an ``eq`` value inside it, or a ``ge`` floor at or above its
    lower end on an unbounded integer domain."""
    from archytaszx.semantics.restrict import EQ, GE

    dom = clause.fresh_domain
    if dom is None or not clause.fresh:
        return False
    for r in restriction.clauses:
        if r.symbol != clause.fresh:
            continue
        if r.form == EQ:
            return dom.contains(r.c)
        if r.form == GE and r.domain is None:
            return (
                dom.hi is None
                and dom.q == 1
                and dom.step is None
                and not dom.excluded
                and dom.contains(r.c)
            )
    return False


def _kept(clause: Clause, restriction: Restriction) -> bool:
    """Whether ``clause`` is :func:`_discharged`, or one the theorem states: a box floor that no
    ``eq`` value breaks, or a shift whose symbols ``restriction`` leaves alone."""
    from archytaszx.semantics.restrict import EQ, SHIFT

    if _box_floor(clause):
        fixed = [r.c for r in restriction.clauses if r.symbol == clause.symbol and r.form == EQ]
        return clause.domain is not None and all(clause.domain.contains(v) for v in fixed)
    named = {s for r in restriction.clauses for s in _clause_symbols(r)}
    free = clause.form == SHIFT and clause.fresh_domain is not None
    return _discharged(clause, restriction) or (free and not named & _clause_symbols(clause))


@_trace.traced("proof.kernel_check")
def check(artefact: object) -> Theorem:
    """The theorem a certificate, proof certificate, induction proof or restricted proof
    establishes; KernelError when its sides, or those of a leaf recomputed by contraction or
    path sum, differ at random values (:mod:`~archytaszx.semantics.decision_check`)."""
    from archytaszx.semantics.decision_check import suspended

    with suspended():
        theorem = _check(artefact)
    check_values(theorem)
    return theorem


def check_values(claim: Theorem | Symbolic) -> None:
    """KernelError when a side of ``claim`` is :func:`~archytaszx.diagram.validate.undoubled` or
    its sides, or those of a recomputed leaf below it, differ at random values."""
    from archytaszx.semantics.decision_check import ENABLED, mismatch_of, theorem_checks

    fault = (undoubled(claim.lhs) or undoubled(claim.rhs)) if ENABLED.get() else None
    if fault is not None:
        raise KernelError(f"a side has {fault}")
    bad = mismatch_of(theorem_checks(claim))
    if bad is not None:
        raise KernelError(f"value check, {bad.text()}")


def _check(artefact: object) -> Theorem:
    """The theorem a certificate, proof certificate, induction proof or restricted proof
    establishes."""
    if isinstance(artefact, Theorem):
        return artefact
    if isinstance(artefact, RestrictedProof):
        inner = _check(artefact.proof)
        if not artefact.family:
            return restricted(
                inner, artefact.left, artefact.right, artefact.restriction, artefact.floors_used
            )
        held = restricting(inner)
        if any(
            not _kept(c, artefact.restriction)
            and not _shift_covered(inner, c, artefact.restriction)
            for c in held
        ):
            raise KernelError("a family proof holds only under a restriction")
        out = inner
        for clause in artefact.restriction.clauses:
            if clause.substitutes and not _pinned_box(inner, clause):
                out = subst(out, clause)
        known = {*held, *artefact.restriction.clauses}
        carried = tuple(c for c in out.domain if _box_floor(c) and c not in known)
        return Theorem(
            _TOKEN,
            out.lhs,
            out.rhs,
            out.inference,
            out.assumptions,
            (*held, *artefact.restriction.clauses, *carried),
            (inner.lhs, inner.rhs),
        )
    if isinstance(artefact, Certificate):
        if artefact.derivation.kind is not DerivationKind.STEP_SEQUENCE:
            raise KernelError("an induction certificate carries no re-checkable step")
        out = chain(artefact.initial, artefact.steps)
        if not _same(out.rhs, artefact.final):
            raise KernelError("the steps do not reach the recorded final diagram")
        return out
    if isinstance(artefact, ProofCertificate):
        for half, end in ((artefact.forward, artefact.start), (artefact.backward, artefact.goal)):
            if not _same(half.initial, end):
                raise KernelError("a proof half does not begin at its end of the goal")
        forward = _check(artefact.forward)
        backward = _check(artefact.backward)
        try:
            meet = iso(forward.rhs, backward.rhs)
        except KernelError as exc:
            try:
                meet = algebraic(forward.rhs, backward.rhs)
            except KernelError:
                raise exc from None
        return trans(forward, trans(meet, symm(backward)))
    if isinstance(artefact, InductionProof):
        return induction(
            artefact.start,
            artefact.goal,
            artefact.index,
            artefact.step_symbol,
            _check(artefact.base),
            artefact.side,
            _check(artefact.expose),
            artefact.region,
            _check(artefact.step),
        )
    raise KernelError(f"cannot check a {type(artefact).__name__}")


def _pinned_box(t: Theorem, clause: Clause) -> bool:
    """Whether ``clause`` is ``n = v`` on a box multiplicity of ``t``'s sides."""
    from archytaszx.semantics.restrict import EQ, MULTIPLICITY

    if clause.kind != MULTIPLICITY or clause.form != EQ:
        return False
    return clause.symbol in free_mult_symbols(t.lhs) | free_mult_symbols(t.rhs)


def instantiated(theorem: Theorem) -> tuple[Diagram, Diagram]:
    """``theorem``'s sides with every substituting clause of its domain applied to its family
    pair ``origin`` in order, as :func:`subst` applies them; its own sides without an origin."""
    from archytaszx.semantics.restrict import apply_clause

    if theorem.origin is None:
        return theorem.lhs, theorem.rhs
    left, right = theorem.origin
    for c in theorem.domain:
        if c.substitutes:
            left = apply_clause(left, c)
            right = apply_clause(right, c)
    return left, right


@dataclass(frozen=True, eq=False)
class Refutation:
    """The claim ``lhs = rhs`` for every parameter value, refuted at the values ``point``;
    ``source`` is its Lean export when already written; ``pinned``, the claim at ``point``
    alone (its export refutes the pair with ``point`` substituted)."""

    lhs: Diagram
    rhs: Diagram
    point: Mapping[str, object]
    source: str = ""
    pinned: bool = False


@dataclass(frozen=True, eq=False)
class Symbolic:
    """``lhs = rhs`` for every value of the dimensions and phases; ``source`` is its Lean
    proof by the normaliser of symbolic sums; ``domain`` holds the restriction clauses it was
    read under and ``assumptions`` the floors it assumed."""

    lhs: Diagram
    rhs: Diagram
    source: str
    domain: tuple[Clause, ...] = ()
    assumptions: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        """Compares the boundaries of the sides and looks for the conditions in ``source``."""
        _same_boundary(self.lhs, self.rhs, bool(self.domain or self.assumptions))
        if self.source and (missing := _unstated(self.source, "main", self)):
            raise KernelError(f"no Lean export: {UNSTATED} {missing}")

    @property
    def variables(self) -> tuple[str, ...]:
        """The free multiplicities of both sides, sorted."""
        return tuple(sorted(free_mult_symbols(self.lhs) | free_mult_symbols(self.rhs)))

    def statement(self) -> str:
        """The quantifier part of the printed claim, as :meth:`Theorem.statement`."""
        return _claim_text(self)


_RESTRICTED_OF: weakref.WeakKeyDictionary[RestrictedProof, Symbolic] = weakref.WeakKeyDictionary()
"""The :func:`restricted_symbolic` result of each live proof."""


def restricted_symbolic(
    proof: RestrictedProof, describe: Callable[[Diagram], str] | None = None
) -> Symbolic:
    """:func:`_restricted_symbolic`, kept while ``proof`` lives when ``describe`` is None."""
    if describe is not None:
        return _restricted_symbolic(proof, describe)
    out = _RESTRICTED_OF.get(proof)
    if out is None:
        out = _RESTRICTED_OF[proof] = _restricted_symbolic(proof, None)
    return out


def _restricted_symbolic(
    proof: RestrictedProof, describe: Callable[[Diagram], str] | None
) -> Symbolic:
    """The restricted claim of a :class:`RestrictedProof` over a normaliser proof: the family
    proof followed by its corollary at the clauses, or the restricted pair's proof under the
    floors it assumed."""
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, corollary, header

    inner = proof.proof
    if not isinstance(inner, Symbolic):
        raise KernelError("the restricted proof is not a normaliser proof")
    text = proof.restriction.text()
    if proof.family:
        note = f"restricted to {text}: the family theorem, then {_RESTRICTED}"
        try:
            source = corollary(inner.source, proof.restriction.clauses, "main", _var, note)
        except RestrictUnsupported as exc:
            raise KernelError(f"no corollary: {exc}") from exc
        if not diagram_level(source):
            source = _with_concrete(source, proof.left, proof.right, proof.restriction.clauses)
        return Symbolic(inner.lhs, inner.rhs, source, proof.restriction.clauses)
    _about_restricted(inner.lhs, inner.rhs, proof.left, proof.right, proof.restriction, True)
    floors = _floors_used(proof.restriction, proof.floors_used)
    shifted = _symbolic_shift(proof, describe)
    if shifted is not None:
        source = header(
            shifted, _pair_note(proof.restriction) + f"; {_lifted_note(proof.restriction)}"
        )
        return Symbolic(inner.lhs, inner.rhs, source, proof.restriction.clauses, floors)
    source = header(inner.source, _pair_note(proof.restriction) + _substituted(proof.restriction))
    return Symbolic(inner.lhs, inner.rhs, source, proof.restriction.clauses, floors)


def _symbolic_shift(
    proof: RestrictedProof, describe: Callable[[Diagram], str] | None
) -> str | None:
    """The normaliser's proof over the original diagrams: the family lemma of both networks,
    along each multiplicity clause in order split ``c`` times, and zeroed at ``n = c``; lifted
    by ``Equal.of_split_at`` and ``Equal.of_zero_at``, with the corollary over each ``n`` of a
    clause ``n >= c`` (``n = m + c``); at its clauses ``d = v``, restated over the original
    diagrams. None at a clause ``n = a*m + c`` with ``a > 1``, or when the normaliser
    declines."""
    from archytaszx.semantics.decide import dimension_floors
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, shift_corollary
    from archytaszx.semantics.restrict import DIMENSION, EQ, MULTIPLICITY, apply_clause

    subs = [c for c in proof.restriction.clauses if c.substitutes]
    dims = [c for c in subs if c.kind == DIMENSION and c.form == EQ]
    mults = [c for c in subs if c not in dims]
    if not subs or any(c.kind != MULTIPLICITY or (c.form != EQ and c.a != 1) for c in mults):
        return None
    steps = [c for c in mults if c.form != EQ]
    single = len(mults) == 1 and bool(steps)
    if single and steps[0].c < 1:
        return None
    floors = dimension_floors(proof.left, proof.right)
    for name, low in proof.restriction.floors.items():
        if name in proof.floors_used:
            floors[name] = max(floors.get(name, 1), low)
    try:
        left, right = proof.left, proof.right
        for c in dims:
            left, right = apply_clause(left, c), apply_clause(right, c)
        for c in dims:
            floors.pop(c.symbol, None)
        original = (
            ({c.symbol: c.c for c in dims}, [(left, proof.left), (right, proof.right)])
            if dims
            else None
        )
        if not mults and original is None:
            return None
        source = lean_sym.export_symbolic(
            left,
            right,
            describe=describe,
            floors=floors,
            shift=(steps[0].symbol, steps[0].c) if single else None,
            original=original,
            fixed=None if single or not mults else [(c.symbol, c.c, c.form == EQ) for c in mults],
        )
        return shift_corollary(source, steps) if steps else source
    except (lean_net.NetUnsupported, ScalarUnsupported, RestrictUnsupported, KernelError):
        return None


_RESTRICTED = "its corollary at the clauses"


def _pair_note(restriction: Restriction) -> str:
    subs = [f"{c.symbol} = {c.expression()}" for c in restriction.clauses if c.substitutes]
    return f"restricted to {restriction.text()}: the theorem about the restricted pair" + (
        f", substituted {', '.join(subs)}" if subs else ""
    )


def symbolic(
    left: Diagram, right: Diagram, describe: Callable[[Diagram], str] | None = None
) -> Symbolic:
    """The normaliser's proof of ``left = right``."""
    try:
        source = lean_sym.export_symbolic(left, right, describe=describe)
        return Symbolic(left, right, lean_values.lighter(source, left, right, describe=describe))
    except (lean_net.NetUnsupported, ScalarUnsupported) as exc:
        raise KernelError(f"no symbolic proof: {exc}") from exc


def refutation(decision: object, left: Diagram, right: Diagram) -> Refutation:
    """The refutation an UNEQUAL decision's counterexample gives."""
    from archytaszx.semantics.decide import Decision, EqualityVerdict

    if not isinstance(decision, Decision):
        raise KernelError(f"cannot read a {type(decision).__name__}")
    if decision.verdict is not EqualityVerdict.UNEQUAL or decision.counterexample is None:
        raise KernelError("the decision carries no counterexample")
    return Refutation(left, right, dict(decision.counterexample))


@_trace.traced("proof.build")
def from_decision(decision: object, left: Diagram, right: Diagram) -> Theorem:
    """``left = right`` from a decision's normal-form or saturation certificates, its induction
    theorem, or :func:`contraction` for a symbolic-contraction verdict. A DOUBLED decision gives
    the theorem over its doubled pair, read through its settling rung; ``left`` and ``right``
    are that pair or the diagrams it doubles."""
    from dataclasses import replace

    from archytaszx.diagram.mixed import double
    from archytaszx.semantics.decide import Decision, DecisionMethod

    if not isinstance(decision, Decision):
        raise KernelError(f"cannot read a {type(decision).__name__}")
    if decision.method is DecisionMethod.DOUBLED:
        pair, inner = decision.doubled, decision.inner_method
        if pair is None or inner is None or inner is DecisionMethod.DOUBLED:
            raise KernelError("a doubled verdict without its doubled pair and settling rung")
        if not (_same(left, pair[0]) and _same(right, pair[1])):
            for given, held in ((left, pair[0]), (right, pair[1])):
                if not (_same(double(given), held) or _same(given, held)):
                    raise KernelError("the doubled pair is not the doubling of left and right")
        return from_decision(replace(decision, method=inner, inner_method=None), *pair)
    if decision.method is DecisionMethod.INDUCTION and decision.induction_proof is not None:
        proved = _check(decision.induction_proof)
        _remember_induction(proved)
        return trans(trans(iso(left, proved.lhs), proved), iso(proved.rhs, right))
    if decision.method is DecisionMethod.NORMAL_FORM and len(decision.certificates) == 2:
        to_l, to_r = (_check(c) for c in decision.certificates)
        return trans(
            trans(iso(left, to_l.lhs), to_l),
            trans(iso(to_l.rhs, to_r.rhs), trans(symm(to_r), iso(to_r.lhs, right))),
        )
    if decision.method is DecisionMethod.SATURATION:
        out = refl(left)
        for certificate in decision.certificates:
            edge = _check(certificate)
            cur = out.rhs
            if views_isomorphic(comparison_view(cur), comparison_view(edge.lhs)):
                out = trans(out, trans(iso(cur, edge.lhs), edge))
            elif views_isomorphic(comparison_view(cur), comparison_view(edge.rhs)):
                out = trans(out, trans(iso(cur, edge.rhs), symm(edge)))
            else:
                raise KernelError("a saturation edge does not continue the path")
        return trans(out, iso(out.rhs, right))
    if decision.method is DecisionMethod.SYMBOLIC_CONTRACTION:
        return contraction(left, right)
    if decision.method is DecisionMethod.PATH_SUM:
        return path_sum(left, right)
    raise KernelError(f"a {decision.method.value} verdict carries no re-checkable proof")


_LEAN_KEYWORDS = frozenset(
    {"at", "axiom", "by", "def", "do", "else", "end", "from", "fun", "have", "if", "in"}
    | {"let", "match", "show", "then", "theorem", "with"}
)


def _var(name: str) -> str:
    """A Lean binder for a multiplicity name."""
    plain = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not re.match(r"[A-Za-z_]", plain) or plain in _LEAN_KEYWORDS:
        plain = "v_" + plain
    return plain


def _nat_expr(expr: sp.Expr) -> str:
    """A multiplicity expression as a Lean ``Nat`` term."""
    if expr.is_Integer and expr >= 0:
        return str(int(expr))
    if expr.is_Symbol:
        return _var(str(expr.name))
    if expr.is_Add or expr.is_Mul:
        op = " + " if expr.is_Add else " * "
        return "(" + op.join(_nat_expr(a) for a in expr.args) + ")"
    if expr.is_Pow:
        return f"({_nat_expr(expr.base)} ^ {_nat_expr(expr.exp)})"
    raise KernelError(f"no Lean natural for {expr}")


def _comment(text: str) -> str:
    return text.replace("-/", "- /").replace("/-", "/ -")


def _hyps(floors: Mapping[str, int]) -> str:
    """The hypotheses ``lo ≤ n → `` of ``floors``."""
    return "".join(f"{lo} ≤ {_var(v)} → " for v, lo in floors.items())


def _hyp_names(floors: Mapping[str, int]) -> list[str]:
    """The binders ``h_n`` of the hypotheses of ``floors``."""
    return [f"h_{_var(v)}" for v in floors]


def _floors_of(domain: Sequence[Clause], variables: Sequence[str]) -> dict[str, int]:
    """Each of ``variables`` with its least value above 0 under ``domain``: a multiplicity side
    clause's lower bound, or ``-c`` for the fresh ``n`` of a shift ``s = n + c`` with ``c < 0``
    (at least its range's lower bound)."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, SIDE

    out: dict[str, int] = {}
    for c in domain:
        if c.kind != MULTIPLICITY:
            continue
        if c.form == SIDE and c.domain is not None and c.domain.lo is not None:
            name, low = c.symbol, _lows([c]).get(c.symbol, 0)
        elif c.form == SHIFT and c.a == 1 and c.c < 0 and c.fresh:
            name, low = c.fresh, max(int(-c.c), _lows([c]).get(c.fresh, 0))
        else:
            continue
        if name in variables and low > 0:
            out[name] = max(out.get(name, 0), low)
    return out


class _Lean:
    """Accumulates declarations while proof terms are built."""

    def __init__(self, describe: Callable[[Diagram], str], semantic: bool = False) -> None:
        self.describe = describe
        self.semantic = semantic
        self.decls: list[str] = []
        self.diagrams: list[tuple[Diagram, str, tuple[str, ...]]] = []
        self.stated: dict[str, str] = {}
        self.count = 0
        self.subs: list[str] = []
        self.imports: list[str] = []
        self.depth = 0
        self.guards: dict[str, int] = {}
        self.step: dict[str, int] = {}
        self.counts: frozenset[str] = frozenset()
        self.where: dict[tuple[str, ...], str] = {}
        self.conditions: dict[tuple[str, ...], tuple[Defined, ...]] = {}

    def restrict(self, t: Theorem) -> None:
        """Declares, per set of counts that conditions of ``t``'s scalars read, one proposition
        over these counts that they hold; ``where`` holds each set with its name's ending."""
        groups: dict[tuple[str, ...], list[str]] = {}
        if not holds_where(t.lhs, t.rhs):
            return
        for c in needed_conditions(t.lhs, t.rhs):
            read = tuple(sorted(c.free_symbols & self.counts))
            groups.setdefault(read, []).append(c.text())
            self.conditions[read] = (*self.conditions.get(read, ()), c)
        for read, texts in sorted(groups.items()):
            end = "".join(f"_{_var(v)}" for v in read)
            self.where[read] = end
            kind = " → ".join([*["Nat"] * len(read), "Prop"])
            note = f"holds where the scalars are defined: {', '.join(sorted(texts))}"
            self.decls.append(f"/-- {_comment(note)} -/\naxiom Defined{end} : {kind}")

    def premise(self, read: tuple[str, ...], end: str) -> Hypothesis:
        """The premise that the conditions reading the counts ``read`` hold."""
        text = " ".join([f"Defined{end}", *(_var(v) for v in read)])
        return Hypothesis("", text, self.conditions[read])

    def defined(self, binders: Sequence[str]) -> tuple[str, str]:
        """The hypotheses ``Defined`` of a statement over ``binders``, those whose counts it
        holds, and their names as arguments."""
        held, names = "", ""
        for read, end in self.where.items():
            args = [_var(v) for v in read]
            if set(args) <= set(binders):
                held += f"{self.premise(read, end).printed()} "
                names += f" h_def{end}"
        return held, names

    def lemma(self, binders: Sequence[str]) -> tuple[str, str]:
        """:meth:`defined` for a lemma; KernelError when a condition reads a count."""
        if any(self.where):
            read = sorted({v for counts in self.where for v in counts})
            raise KernelError(
                "no Lean export: the scalars are defined only at some values of "
                f"{', '.join(read)}, which a lemma of the proof changes"
            )
        return self.defined(binders)

    def params(self, *diagrams: Diagram) -> tuple[str, ...]:
        """The multiplicities of ``diagrams`` and the symbols ``counts`` they hold anywhere
        else, sorted."""
        from archytaszx.semantics.decide import _free_symbols

        out: set[str] = set()
        for d in diagrams:
            dims, mults, others = _free_symbols(d)
            out |= mults | ((dims | others) & self.counts)
        return tuple(sorted(out))

    def variables(self, t: Theorem) -> tuple[str, ...]:
        """The parameters of both sides of ``t``."""
        return self.params(t.lhs, t.rhs)

    def at_least(self, e: sp.Expr, lo: int) -> bool:
        """Whether ``e``, linear with nonnegative coefficients, is at least ``lo`` at the floors
        of ``guards``."""
        e = sp.expand(sp.sympify(e))
        syms = sorted(e.free_symbols, key=str)
        if syms and (not e.is_polynomial(*syms) or sp.Poly(e, *syms).total_degree() > 1):
            return False
        if any(e.coeff(s) < 0 for s in syms):
            return False
        return bool(e.subs({s: self.guards.get(str(s), 0) for s in syms}) >= lo)

    def floors(self, t: Theorem, values: Mapping[str, sp.Expr] | None = None) -> dict[str, int]:
        """The floors of ``t``'s variables (:func:`_floors_of`) when each holds at its value
        (``values``, default the variable) from those of ``guards``, else none."""
        own = _floors_of(t.domain, self.variables(t))
        for v, lo in own.items():
            if not self.at_least((values or {}).get(v, sp.Symbol(v)), lo):
                return {}
        return own

    def inducted(self, t: Theorem, x: Diagram, y: Diagram, binders: Sequence[str]) -> str | None:
        """A contraction step over boxed diagrams through the induction theorem of
        :func:`_contraction_induction`, stated as a lemma ``fam<i>`` over its pair: at a shift
        ``m = n + c`` applied at ``n + c`` between instantiation axioms onto ``x`` and ``y``;
        the term itself when ``x``, ``y`` are the step's sides, else the axiom ``net<i>`` from
        a lemma ``fam<j> : x = y`` to the step; None at nesting depth :data:`INDUCTED_DEPTH`
        or when there is no such theorem."""
        if self.depth >= INDUCTED_DEPTH:
            return None
        found = _contraction_induction(x, y)
        if found is None:
            return None
        proof, shift = found
        self.counts |= _count_names(proof)
        saved = self.guards, self.step
        if "parts" in t.inference.data and shift is not None:
            self.guards, self.step = {}, {}
        try:
            values = {} if shift is None else {shift[1]: sp.Symbol(shift[0]) + shift[2]}
            floors = self.floors(proof, values)
            outer, self.guards = self.guards, floors
            self.depth += 1
            try:
                pb = [_var(v) for v in self.variables(proof)]
                body = self.term(proof)
            finally:
                self.depth -= 1
                self.guards = outer
            lemma = self.fresh("fam")
            given, h_def = self.lemma(pb)
            stmt = f"{given}{_hyps(floors)}{self.call(proof.lhs)} = {self.call(proof.rhs)}"
            head = f"∀ ({' '.join(pb)} : Nat), {stmt}" if pb else stmt
            names = [*pb, *h_def.split(), *_hyp_names(floors)]
            value = f"fun {' '.join(names)} => {body}" if names else body
            self.decls.append(f"theorem {lemma} : {head} :=\n  {value}")
            xb = [_var(v) for v in self.params(x, y)]
            held = " (by omega)" * len(floors)
            if shift is None:
                applied = f"({' '.join([lemma, *pb])}{h_def}{held})" if pb or h_def else lemma
            else:
                index, fresh, c = shift
                at = {fresh: f"({_var(index)} + {c})"}
                args = [at.get(v, _var(v)) for v in self.variables(proof)]
                note = f"instantiation at {fresh} = {index} + {c}"
                inst_l = self.axiom("inst", note, xb, self.call(proof.lhs, at), self.call(x))
                inst_r = self.axiom("inst", note, xb, self.call(proof.rhs, at), self.call(y))
                held = f"{h_def}{held}"
                applied = (
                    f"({inst_l}).symm.trans (({lemma} {' '.join(args)}{held}).trans ({inst_r}))"
                )
        finally:
            self.guards, self.step = saved
        if "parts" not in t.inference.data:
            return applied
        if shift is not None:
            lemma = self.fresh("fam")
            stmt = f"{given}{self.call(x)} = {self.call(y)}"
            head = f"∀ ({' '.join(xb)} : Nat), {stmt}" if xb else stmt
            names = [*xb, *h_def.split()]
            value = f"fun {' '.join(names)} => {applied}" if names else applied
            self.decls.append(f"theorem {lemma} : {head} :=\n  {value}")
        name = self.fresh("net")
        lhs, rhs = self.call(t.lhs), self.call(t.rhs)
        quant = f"∀ ({' '.join(binders)} : Nat), {given}" if binders else given
        note = (
            f"the diagrams are the parts off the two regions, plugged into one context, which "
            f"{lemma} proves equal"
        )
        self.decls.append(
            f"/-- {_comment(note)} -/\naxiom {name} : (type_of% @{lemma}) → {quant}{lhs} = {rhs}"
        )
        return f"({' '.join([name, lemma, *binders])}{h_def})"

    def contraction(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """A contraction step through a semantic proof of the two contracted diagrams (the
        parts off the regions for a local contraction): a sub-proof ``C<i>.main`` over their
        networks and the axiom ``net<i>`` from its statement to the step; None when neither
        diagram pair has a semantic proof."""
        x, y = cast("tuple[Diagram, Diagram]", t.inference.data.get("parts", (t.lhs, t.rhs)))
        if x.bang_boxes or y.bang_boxes or free_mult_symbols(x) or free_mult_symbols(y):
            return self.inducted(t, x, y, binders)
        return self.networks(x, y, t.lhs, t.rhs, binders, "parts" in t.inference.data)

    def base(self, t: Theorem) -> str:
        """An induction's base case through a semantic proof of its two sides, free of
        multiplicity symbols (:meth:`networks`), else its proof term."""
        x, y = t.lhs, t.rhs
        free = free_mult_symbols(x) or free_mult_symbols(y)
        if self.semantic and t.inference.kind != "refl" and not free:
            binders = [_var(v) for v in self.variables(t)]
            proved = self.networks(x, y, x, y, binders, False)
            if proved is not None:
                return proved
        return self.term(t)

    def networks(
        self,
        x: Diagram,
        y: Diagram,
        a: Diagram,
        b: Diagram,
        binders: Sequence[str],
        local: bool,
    ) -> str | None:
        """``a = b`` through a sub-proof ``C<i>.main`` over the networks of ``x`` and ``y``
        (the parts off the regions of ``a`` and ``b`` when ``local``) and the axiom ``net<i>``
        from its statement; None when the pair has no semantic proof."""
        tag = f"C{len(self.subs) + 1}"
        source = _semantic_pair(x, y)
        if source is None:
            return None
        body, imports, ns = _nest(source, tag)
        self.subs.append(body)
        self.imports += [i for i in imports if i not in self.imports]
        lhs, rhs = self.call(a), self.call(b)
        given, h_def = self.defined(binders)
        head = f"∀ ({' '.join(binders)} : Nat), {given}" if binders else given
        note = (
            "the diagrams are the parts off the two regions, plugged into one context, whose "
            f"networks {ns}.main proves equal"
            if local
            else f"the diagrams' networks are those {ns}.main proves equal"
        )
        name = self.fresh("net")
        self.decls.append(
            f"/-- {_comment(note)} -/\naxiom {name} : (type_of% @{ns}.main) → {head}{lhs} = {rhs}"
        )
        applied = f"{name} @{ns}.main"
        return f"({applied} {' '.join(binders)}{h_def})" if binders else f"({applied}{h_def})"

    def peeled(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """A peel step through :meth:`peel_net`."""
        return self.peel_net(t.lhs, t.rhs, binders, self.call(t.lhs), self.call(t.rhs))

    def repeeled(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """``(pa).symm.trans pb`` for ``pa`` and ``pb`` the :meth:`peel_net` proofs of the
        source equal to each side; None when either has none."""
        source = t.inference.data.get("source")
        from archytaszx.semantics import lean_linked

        if not isinstance(source, Diagram) or source.scalar != t.rhs.scalar:
            return None
        if lean_linked.export_peel(source, t.rhs) is None:
            return None
        a = self.peel_net(source, t.lhs, binders, self.call(source), self.call(t.lhs))
        if a is None:
            return None
        b = self.peel_net(source, t.rhs, binders, self.call(source), self.call(t.rhs))
        if b is None:
            return None
        return f"({a}).symm.trans ({b})"

    def peel_net(
        self, before: Diagram, after: Diagram, binders: Sequence[str], lhs: str, rhs: str
    ) -> str | None:
        """``lhs = rhs`` (the opaque forms of ``before`` and ``after``) through a proof
        ``P<i>.main`` that the two, written as linked diagrams, have equal digit sums
        (``evalL_peel``), and the axiom ``net<i>`` from its statement; None outside the form of
        :func:`lean_linked.export_peel` or when the scalars differ."""
        from archytaszx.semantics import lean_linked

        if not self.semantic or before.scalar != after.scalar:
            return None
        source = lean_linked.export_peel(before, after)
        if source is None:
            return None
        tail = (
            "each boundary link port the ghost of its slot ({ns}.gsL, {ns}.gsL'), with box groups "
            "{ns}.G and {ns}.G', each flat boundary position read at LDiagram.flatAt of its "
            "LDiagram.slotData, the phaseless phase index {ns}.zero read as the zero phase"
        )
        return self.linked_net(source, "P", tail, binders, lhs, rhs)

    def slid(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """An identity slide through :meth:`linked_net` of
        :func:`lean_linked.export_slide`; None outside its form or when the scalars differ."""
        from archytaszx.semantics import lean_linked

        if not self.semantic or t.lhs.scalar != t.rhs.scalar:
            return None
        source = lean_linked.export_slide(t.lhs, t.rhs)
        if source is None:
            return None
        tail = (
            "each boundary link port the ghost of its slot ({ns}.gsL, {ns}.gsL'), with box groups "
            "{ns}.G and {ns}.G', each flat boundary position read at LDiagram.flatAt of its "
            "LDiagram.slotData, the phaseless phase index {ns}.zero read as the zero phase"
        )
        return self.linked_net(source, "S", tail, binders, self.call(t.lhs), self.call(t.rhs))

    def merged(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """An align merge through :meth:`linked_net` of :func:`lean_merge.export_merge`; None
        outside its form."""
        from archytaszx.semantics import lean_merge

        source = lean_merge.export_merge(t.lhs, t.rhs)
        if source is None:
            return None
        tail = (
            "the digit sums being LDiagram.evalP with the pair boxes {ns}.ps (each box index read "
            "at the copy through cph and cdim, each aligned wire an entry of LDiagram.aligned), "
            "with box groups {ns}.G and {ns}.G', each flat boundary position read at "
            "LDiagram.flatAt of its LDiagram.slotData"
        )
        return self.linked_net(source, "M", tail, binders, self.call(t.lhs), self.call(t.rhs))

    def split(self, t: Theorem, binders: Sequence[str]) -> str | None:
        """A power split through :meth:`linked_net` of :func:`lean_split.export_split`; None
        outside its form."""
        from archytaszx.semantics import lean_split

        source = lean_split.export_split(t.lhs, t.rhs)
        if source is None:
            return None
        tail = (
            "the digit sums being LDiagram.evalX (each box index read at the copy through cph and "
            "cdim, each aligned wire an entry of LDiagram.aligned with its port boxes), the box's "
            "copies from the first box's copy count on read at the copy's digits"
        )
        return self.linked_net(source, "Q", tail, binders, self.call(t.lhs), self.call(t.rhs))

    def linked_net(
        self, source: str, stem: str, tail: str, binders: Sequence[str], lhs: str, rhs: str
    ) -> str:
        """``lhs = rhs`` through the proof ``<stem><i>.main`` of ``source`` that the linked
        diagrams ``L`` and ``L'`` have equal digit sums, and the axiom ``net<i>`` from its
        statement."""
        body, imports, ns = _nest(source, f"{stem}{len(self.subs) + 1}")
        self.subs.append(body)
        self.imports += [i for i in imports if i not in self.imports]
        given, h_def = self.defined(binders)
        head = f"∀ ({' '.join(binders)} : Nat), {given}" if binders else given
        note = (
            f"the diagrams are the linked diagrams {ns}.L and {ns}.L' times one scalar, whose "
            f"digit sums {ns}.main proves equal, {tail.format(ns=ns)}"
        )
        name = self.fresh("net")
        self.decls.append(
            f"/-- {_comment(note)} -/\naxiom {name} : (type_of% @{ns}.main) → {head}{lhs} = {rhs}"
        )
        applied = f"{name} @{ns}.main"
        return f"({applied} {' '.join(binders)}{h_def})" if binders else f"({applied}{h_def})"

    def succ_peel(
        self, d: Diagram, index: str, k: str, peeled: Diagram, binders: Sequence[str]
    ) -> str | None:
        """``d`` at ``index = k + 1`` equal to ``peeled`` through :meth:`peel_net`, with no
        floors on ``binders``."""
        from archytaszx.diagram.bangbox import Mult
        from archytaszx.semantics.induction import rename_multiplicity
        from archytaszx.semantics.prove import _with_scalar_index

        if any(v in binders for v in map(_var, self.step)):
            return None
        value = Mult(k) + 1
        before = _with_scalar_index(rename_multiplicity(d, index, value), index, value)
        s = {index: f"({_var(k)} + 1)"}
        return self.peel_net(before, peeled, binders, self.call(d, s), self.call(peeled))

    def fresh(self, stem: str) -> str:
        self.count += 1
        return f"{stem}{self.count}"

    def const(self, d: Diagram) -> tuple[str, tuple[str, ...]]:
        params = self.params(d)
        for other, name, ps in self.diagrams:
            if ps == params and _same(other, d):
                return name, ps
        name = f"d{len(self.diagrams)}"
        self.diagrams.append((d, name, params))
        kind = " → ".join(["Nat"] * len(params) + ["Diagram"])
        self.decls.append(f"/-- {_comment(self.describe(d))} -/\naxiom {name} : {kind}")
        return name, params

    def call(self, d: Diagram, subst: dict[str, str] | None = None) -> str:
        name, params = self.const(d)
        if not params:
            return name
        args = [(subst or {}).get(p, _var(p)) for p in params]
        return f"({name} {' '.join(args)})"

    def axiom(self, stem: str, note: str, binders: Sequence[str], lhs: str, rhs: str) -> str:
        if lhs == rhs:
            return "rfl"
        floors = {v: lo for v, lo in self.step.items() if _var(v) in binders}
        given, h_def = self.defined(binders)
        head = f"∀ ({' '.join(binders)} : Nat), {given}{_hyps(floors)}" if binders else given
        statement = f"{head}{lhs} = {rhs}"
        name = self.stated.get(statement)
        if name is None:
            name = self.fresh(stem)
            self.stated[statement] = name
            self.decls.append(f"/-- {_comment(note)} -/\naxiom {name} : {statement}")
        held = " (by omega)" * len(floors)
        if not binders:
            return f"({name}{h_def})" if h_def else name
        return f"({name} {' '.join(binders)}{h_def}{held})"

    def term(self, t: Theorem, floors: Mapping[str, int] | None = None) -> str:
        """``t``'s proof term; its step axioms carry the floors of ``t`` (or ``floors``) that
        ``guards`` holds."""
        saved = self.step
        own = _floors_of(t.domain, self.variables(t)) if floors is None else floors
        self.step = {v: lo for v, lo in own.items() if self.guards.get(v, 0) >= lo}
        try:
            return self.inference_term(t)
        finally:
            self.step = saved

    def inference_term(self, t: Theorem) -> str:
        inf = t.inference
        binders = [_var(v) for v in self.variables(t)]
        if inf.kind == "refl":
            return "rfl"
        if inf.kind == "rule":
            note = f"rule {inf.rule}" + (f" at {inf.detail}" if inf.detail else "")
            stem = "ax"
            if inf.rule.startswith("discard_"):
                stem = f"unproved_DISCARD_{inf.rule.removeprefix('discard_')}_"
            return self.axiom(stem, note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind == "iso":
            note = "isomorphic comparison views"
            return self.axiom("iso", note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind == "contraction" and self.semantic:
            proved = self.contraction(t, binders)
            if proved is not None:
                return proved
        if inf.kind == "path_sum":
            proved = self.networks(t.lhs, t.rhs, t.lhs, t.rhs, binders, False)
            if proved is not None:
                return proved
            note = "path sums reduce to one form"
            return self.axiom("path_sum", note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind == "peel" and self.semantic:
            proved = self.peeled(t, binders)
            if proved is not None:
                return proved
        if inf.kind == "repeel" and self.semantic:
            proved = self.repeeled(t, binders)
            if proved is not None:
                return proved
        if inf.kind == "identity_slide" and self.semantic:
            proved = self.slid(t, binders)
            if proved is not None:
                return proved
        if inf.kind == "align_merge" and self.semantic:
            proved = self.merged(t, binders)
            if proved is not None:
                return proved
        if inf.kind == "power_split" and self.semantic:
            proved = self.split(t, binders)
            if proved is not None:
                return proved
        if inf.kind in (
            "repeel",
            "peel",
            "identity_slide",
            "box_split",
            "align_merge",
            "chain_split",
            "leg_move",
            "power_split",
            "w_fusion",
            "phase_table",
        ):
            note = {
                "w_fusion": "copies of a W node fed by one W output leg fused into it",
                "phase_table": "a bilinear phase table between a binder and a splitter as a "
                "copy, a pair phase and a merge",
                "repeel": "two joint peels of one box family",
                "peel": "a joint peel of one box family",
                "identity_slide": "a boxed identity spider moved onto another wire",
                "box_split": "a boxed spider unfused in every copy",
                "align_merge": "copy-aligned boxes of one count merged into one box",
                "chain_split": "a chain box over independent chains split into aligned chains",
                "leg_move": "legs moved between two wired spiders of one type",
                "power_split": "a box of b^(e + 1) copies split into b boxes of b^e copies",
            }[inf.kind]
            return self.axiom(inf.kind, note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind in ("algebraic", "contraction"):
            note = (
                "equal values in a checked number field"
                if inf.kind == "algebraic"
                else "symbolic contractions agree, every symbol formal"
            )
            return self.axiom(inf.kind, note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind == "symm":
            inner = self.term(inf.premises[0])
            return inner if inner == "rfl" else f"({inner}).symm"
        if inf.kind == "trans":
            a, b = (self.term(p) for p in inf.premises)
            return b if a == "rfl" else a if b == "rfl" else f"({a}).trans ({b})"
        if inf.kind == "subst":
            return self.subst(t)
        if inf.kind == "instance":
            return self.instance(t)
        if inf.kind == "congr":
            return self.congr(t)
        if inf.kind == "regroup":
            return self.regroup(t)
        if inf.kind == "shift":
            raise KernelError("a shift has no opaque export")
        if inf.kind in ("phase_instance", "periodic") or (
            inf.kind.startswith("induction_") and inf.kind != "induction"
        ):
            note = {
                "phase_instance": f"a phase parameter instantiated ({inf.detail})",
                "periodic": "periodic in its index from checked bases",
            }.get(inf.kind, f"an {inf.kind} induction")
            return self.axiom(inf.kind, note, binders, self.call(t.lhs), self.call(t.rhs))
        if inf.kind != "induction":
            raise KernelError(f"an {inf.kind} inference has no opaque export")
        return self.induction(t)

    def subst(self, t: Theorem) -> str:
        """The premise stated as a lemma over its multiplicities, applied at the clause's
        value, between instantiation axioms onto the substituted sides."""
        from archytaszx.semantics.restrict import DIMENSION, EQ

        (prem,) = t.inference.premises
        clause = cast("Clause", t.inference.data["clause"])
        pb = [_var(v) for v in self.variables(prem)]
        at: dict[str, str] = {}
        values: dict[str, sp.Expr] = {}
        guard = (
            clause.fresh if clause.c < 0 and clause.a == 1 and clause.fresh in self.guards else ""
        )
        if clause.kind != DIMENSION:
            value = (
                str(clause.c)
                if clause.form == EQ
                else f"({_var(guard)} - {-clause.c})"
                if guard
                else (f"({clause.a} * {_var(clause.fresh)} + {clause.c})")
            )
            at[clause.symbol] = value
            values[clause.symbol] = (
                sp.Integer(clause.c)
                if clause.form == EQ
                else clause.a * sp.Symbol(clause.fresh) + clause.c
            )
        floors = self.floors(prem, values)
        outer, self.guards = self.guards, floors
        try:
            body = self.term(prem)
        finally:
            self.guards = outer
        given, h_def = self.lemma(pb)
        stmt = f"{given}{_hyps(floors)}{self.call(prem.lhs)} = {self.call(prem.rhs)}"
        lemma = self.fresh("fam")
        head = f"∀ ({' '.join(pb)} : Nat), {stmt}" if pb else stmt
        names = [*pb, *h_def.split(), *_hyp_names(floors)]
        proof = f"fun {' '.join(names)} => {body}" if names else body
        self.decls.append(f"theorem {lemma} : {head} :=\n  {proof}")
        args = [at.get(v, _var(v)) for v in self.variables(prem)]
        held = " (by omega)" * len(floors)
        applied = f"({' '.join([lemma, *args])}{h_def}{held})" if args or h_def else lemma
        binders = [_var(v) for v in self.variables(t)]
        note = f"instantiation at {clause.text()}"
        if guard:
            inst_l = self.guarded(note, binders, guard, self.call(prem.lhs, at), self.call(t.lhs))
            inst_r = self.guarded(note, binders, guard, self.call(prem.rhs, at), self.call(t.rhs))
            return f"({inst_l}).symm.trans (({applied}).trans ({inst_r}))"
        inst_l = self.axiom("inst", note, binders, self.call(prem.lhs, at), self.call(t.lhs))
        inst_r = self.axiom("inst", note, binders, self.call(prem.rhs, at), self.call(t.rhs))
        return f"({inst_l}).symm.trans (({applied}).trans ({inst_r}))"

    def guarded(self, note: str, binders: Sequence[str], v: str, lhs: str, rhs: str) -> str:
        """An instantiation axiom over ``binders`` under the hypothesis ``lo <= v`` (``lo`` from
        ``guards``), applied to the binders and ``h_v``."""
        if lhs == rhs:
            return "rfl"
        given, h_def = self.defined(binders)
        floor = f"{self.guards[v]} ≤ {_var(v)}"
        statement = f"∀ ({' '.join(binders)} : Nat), {given}{floor} → {lhs} = {rhs}"
        name = self.stated.get(statement)
        if name is None:
            name = self.fresh("inst")
            self.stated[statement] = name
            self.decls.append(f"/-- {_comment(note)} -/\naxiom {name} : {statement}")
        return f"({name} {' '.join(binders)}{h_def} h_{_var(v)})"

    def congr(self, t: Theorem) -> str:
        """The premise under a context axiom, between plug axioms onto both sides."""
        (prem,) = t.inference.premises
        binders = [_var(v) for v in self.variables(t)]
        hole = self.fresh("hole")
        arity = " → ".join(["Nat"] * len(binders) + ["Diagram", "Diagram"])
        self.decls.append(f"/-- a context around a region -/\naxiom {hole} : {arity}")
        ctx = f"({hole} {' '.join(binders)})" if binders else hole
        plug_l = self.axiom(
            "plug", "the region", binders, self.call(t.lhs), f"({ctx} {self.call(prem.lhs)})"
        )
        plug_r = self.axiom(
            "plug",
            "the region replaced",
            binders,
            self.call(t.rhs),
            f"({ctx} {self.call(prem.rhs)})",
        )
        return f"({plug_l}).trans ((congrArg {ctx} ({self.term(prem)})).trans ({plug_r}).symm)"

    def regroup(self, t: Theorem) -> str:
        """The premise under one slot layout axiom ``slots<i>``, between layout axioms onto
        both sides."""
        (prem,) = t.inference.premises
        binders = [_var(v) for v in self.variables(t)]
        lay = self.fresh("slots")
        arity = " → ".join(["Nat"] * len(binders) + ["Diagram", "Diagram"])
        note = "one permutation of the instantiated boundary slots, from the box groups"
        self.decls.append(f"/-- {note} -/\naxiom {lay} : {arity}")
        ctx = f"({lay} {' '.join(binders)})" if binders else lay
        sides = []
        for side, new, old in (("left", t.lhs, prem.lhs), ("right", t.rhs, prem.rhs)):
            lhs, rhs = self.call(new), f"({ctx} {self.call(old)})"
            proved = self.layout_net(new, old, binders, lhs, rhs, lay)
            note = f"the {side} side, its slots laid out by its box groups"
            sides.append(proved or self.axiom("lay", note, binders, lhs, rhs))
        lay_l, lay_r = sides
        return f"({lay_l}).trans ((congrArg {ctx} ({self.term(prem)})).trans ({lay_r}).symm)"

    def layout_net(
        self, new: Diagram, old: Diagram, binders: Sequence[str], lhs: str, rhs: str, lay: str
    ) -> str | None:
        """``lhs = rhs`` (``new`` and ``old`` under ``lay``) through a proof ``R<i>.main`` that
        ``new``'s slot layout permutes ``old``'s (``regroup_layout``) and the axiom ``net<i>``
        from its statement; None outside :func:`lean_regroup.export_regroup`."""
        from archytaszx.semantics import lean_regroup

        if not self.semantic:
            return None
        source = lean_regroup.export_regroup(new, old)
        if source is None:
            return None
        body, imports, ns = _nest(source, f"R{len(self.subs) + 1}")
        self.subs.append(body)
        self.imports += [i for i in imports if i not in self.imports]
        given, h_def = self.defined(binders)
        head = f"∀ ({' '.join(binders)} : Nat), {given}" if binders else given
        note = (
            f"the diagrams are the linked diagram {ns}.L times one scalar under the slot layouts "
            f"{ns}.G' and {ns}.G, and {lay} reads a flat boundary position through the lperm "
            f"{ns}.main proves one to one and onto"
        )
        name = self.fresh("net")
        self.decls.append(
            f"/-- {_comment(note)} -/\naxiom {name} : (type_of% @{ns}.main) → {head}{lhs} = {rhs}"
        )
        applied = f"{name} @{ns}.main"
        return f"({applied} {' '.join(binders)}{h_def})" if binders else f"({applied}{h_def})"

    def instance(self, t: Theorem) -> str:
        """The premise stated as a lemma over its multiplicities, applied at the instance's
        value, between instantiation axioms onto the instantiated sides."""
        (prem,) = t.inference.premises
        symbol = str(t.inference.data["symbol"])
        value = cast("sp.Expr", t.inference.data["value"].to_sympy())  # type: ignore[attr-defined]
        pb = [_var(v) for v in self.variables(prem)]
        stmt = f"{self.call(prem.lhs)} = {self.call(prem.rhs)}"
        lemma = self.fresh("fam")
        floors = self.floors(prem, {symbol: value})
        outer, self.guards = self.guards, floors
        try:
            body = self.term(prem)
        finally:
            self.guards = outer
        given, h_def = self.lemma(pb)
        head = f"theorem {lemma} : ∀ ({' '.join(pb)} : Nat), {given}{_hyps(floors)}{stmt}"
        names = [*pb, *h_def.split(), *_hyp_names(floors)]
        self.decls.append(f"{head} :=\n  fun {' '.join(names)} => {body}")
        at = {symbol: _nat_expr(value)}
        held = " (by omega)" * len(floors)
        applied = (
            f"({lemma} {' '.join(at.get(v, _var(v)) for v in self.variables(prem))}{h_def}{held})"
        )
        binders = [_var(v) for v in self.variables(t)]
        note = f"instantiation at {symbol} = {value}"
        inst_l = self.axiom("inst", note, binders, self.call(prem.lhs, at), self.call(t.lhs))
        inst_r = self.axiom("inst", note, binders, self.call(prem.rhs, at), self.call(t.rhs))
        return f"({inst_l}).symm.trans (({applied}).trans ({inst_r}))"

    def induction(self, t: Theorem, name: str | None = None) -> str:
        """The induction theorem ``name`` (default ``ind<i>``) over the other variables and the
        index, under the floors of the other variables (those of ``guards`` for a named one)."""
        index = str(t.inference.data["index"])
        own = dict(self.guards) if name is not None else self.floors(t)
        floors = {v: lo for v, lo in own.items() if v != index and v in self.variables(t)}
        saved = self.guards, self.step
        self.guards, self.step = floors, floors
        try:
            return self.induction_body(t, floors, name)
        finally:
            self.guards, self.step = saved

    def induction_body(self, t: Theorem, floors: Mapping[str, int], name: str | None) -> str:
        inf, data = t.inference, t.inference.data
        base, expose, step = inf.premises
        index, k = str(data["index"]), str(data["step"])
        side = data["side"]
        own, other = (t.lhs, t.rhs) if side is InductionSide.START else (t.rhs, t.lhs)
        others = [_var(v) for v in self.variables(t) if v != index]
        n, kv = _var(index), _var(k)
        z, s = {index: "0"}, {index: f"({kv} + 1)"}
        at_k = {index: kv}
        inst_s = self.axiom(
            "inst", f"{index} = 0", others, self.call(t.lhs, z), self.call(base.lhs)
        )
        inst_g = self.axiom(
            "inst", f"{index} = 0", others, self.call(t.rhs, z), self.call(base.rhs)
        )
        ok = [*others, kv]
        succ_own, succ_other = (
            self.succ_peel(side_d, index, k, peeled, ok)
            or self.axiom("peel", f"{index} = {k} + 1", ok, self.call(side_d, s), self.call(peeled))
            for side_d, peeled in (
                (own, cast("Diagram", data["peeled"])),
                (other, cast("Diagram", data["other_peeled"])),
            )
        )
        hole = self.fresh("hole")
        arity = " → ".join(["Nat"] * len(ok) + ["Diagram", "Diagram"])
        self.decls.append(f"/-- the exposed successor around a hole -/\naxiom {hole} : {arity}")
        ctx = f"({hole} {' '.join(ok)})"
        plug_own = self.axiom(
            "plug",
            "the hypothesis region",
            ok,
            self.call(expose.rhs),
            f"({ctx} {self.call(own, at_k)})",
        )
        plug_other = self.axiom(
            "plug",
            "the region replaced",
            ok,
            self.call(data["replaced"]),  # type: ignore[arg-type]
            f"({ctx} {self.call(other, at_k)})",
        )
        hyp = "ih" if side is InductionSide.START else "ih.symm"
        zero = f"({inst_s}).trans (({self.base(base)}).trans ({inst_g}).symm)"
        succ = (
            f"({succ_own}).trans (({self.term(expose)}).trans (({plug_own}).trans "
            f"((congrArg {ctx} {hyp}).trans (({plug_other}).symm.trans "
            f"(({self.term(step)}).trans ({succ_other}).symm)))))"
        )
        if side is not InductionSide.START:
            succ = f"({succ}).symm"
        name = name or self.fresh("ind")
        given, h_def = self.lemma([*others, n])
        binders = f"∀ ({' '.join([*others, n])} : Nat), {given}{_hyps(floors)}"
        intro = " ".join([*others, n, *h_def.split(), *_hyp_names(floors)])
        self.decls.append(
            f"theorem {name} : {binders}{self.call(t.lhs)} = {self.call(t.rhs)} := by\n"
            f"  intro {intro}\n  induction {n} with\n  | zero => exact {zero}\n"
            f"  | succ {kv} ih => exact {succ}"
        )
        held = " (by omega)" * len(floors)
        return f"({name} {' '.join([*others, n])}{h_def}{held})"


def _count_names(t: Theorem) -> frozenset[str]:
    """The integer symbols from 0 of ``t``'s sides, no dimension, and the multiplicities of every
    theorem and diagram in its proof."""
    from archytaszx.semantics.decide import counts_from_zero

    names: set[str] = set(counts_from_zero(t.lhs, t.rhs))
    todo, seen = [t], set()
    while todo:
        u = todo.pop()
        if id(u) in seen:
            continue
        seen.add(id(u))
        names.update(u.variables)
        todo += u.inference.premises
        for value in u.inference.data.values():
            if isinstance(value, Diagram):
                names |= free_mult_symbols(value)
    return frozenset(names)


def _summary(d: Diagram) -> str:
    return f"a diagram of {len(d.nodes)} nodes and {len(d.wires)} wires"


def _expanded(diagram: Diagram) -> Diagram:
    """``diagram`` with each phase written as a sum."""

    def terms(phase: Phase) -> Phase:
        return Phase(sp.expand(phase.to_sympy_turns()))

    out = diagram.copy()
    for nid, node in diagram.nodes.items():
        v = node.phase
        if type(v) is not PhaseVector or v.is_weighted:
            continue
        rule = None if v.stored_rule is None else terms(v.stored_rule)
        entries = {} if v.rule is None and rule is not None else v.entries()
        if rule is not None or entries:
            out.set_phase(nid, PhaseVector(v.dim, {k: terms(p) for k, p in entries.items()}, rule))
    return out


def _expanded_export(
    theorem: Theorem, name: str, describe: Callable[[Diagram], str] | None
) -> str | None:
    """The export of the pair with every phase written as a sum, when it has one that proves
    every step; None when no phase changes."""
    from archytaszx.semantics.lean_scaled import _equal_source

    a, b = theorem.lhs, theorem.rhs
    if name != "main" or theorem.assumptions or a.bang_boxes or b.bang_boxes:
        return None
    left, right = _expanded(a), _expanded(b)
    if _same(left, a) and _same(right, b):
        return None
    try:
        source = _equal_source(left, right, describe)
    except (lean_net.NetUnsupported, ScalarUnsupported, KernelError):
        return None
    if "\naxiom " in source or not source.startswith("/-\n"):
        return None
    text = "/-\n  Every phase is written as a sum.\n" + source.removeprefix("/-\n")
    return carry(text, source)


NO_GENERAL_EXPORT = "there is none for a refutation of general boxes with counts left open"


def lean(
    theorem: Theorem | Refutation | Symbolic,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    *,
    semantic: bool = True,
    guards: Mapping[str, int] | None = None,
) -> str:
    """Lean 4 source stating and proving ``theorem`` (see the module docstring); ``describe``
    gives each diagram's doc comment, ``semantic=False`` forces the opaque export; ``guards``
    (symbol to least value ``lo``) adds the hypotheses ``lo ≤ n`` to the opaque statement, to
    the instantiation axioms of substitutions ``s = n - c``, and to each lemma and step axiom
    whose theorem holds only from a floor the enclosing hypotheses give (discharged by
    ``omega``)."""
    inner = _EXPORTING.get()
    token = _EXPORTING.set(True)
    try:
        source, refused = "", None
        try:
            source = _stated(theorem, name, describe, semantic, guards)
        except KernelError as exc:
            refused = exc
        if (
            isinstance(theorem, Theorem)
            and semantic
            and not guards
            and (not theorem.domain or _guards(theorem) is not None)
            and (theorem.lhs.parameters or theorem.rhs.parameters)
            and (refused is not None or _OPAQUE_AXIOM.search(source))
        ):
            bound = _bound_export(theorem, name, describe)
            if bound is not None and not _unstated(bound, name, theorem):
                source, refused = bound, None
        if refused is not None:
            raise refused
    finally:
        _EXPORTING.reset(token)
    if inner or isinstance(theorem, Refutation):
        return source
    return values_noted(source, theorem, name)


def _stated(
    theorem: Theorem | Refutation | Symbolic,
    name: str,
    describe: Callable[[Diagram], str] | None,
    semantic: bool,
    guards: Mapping[str, int] | None = None,
) -> str:
    """:func:`lean` of the sides as they are given."""
    with lean_sym.memo():
        source = _lean(theorem, name, describe, semantic, guards)
    if isinstance(theorem, Refutation):
        return source
    if isinstance(theorem, Theorem) and not (theorem.domain or theorem.assumptions or guards):
        lighter = lean_values.lighter(source, theorem.lhs, theorem.rhs, name, describe)
        source = source if _unstated(lighter, name, theorem) else lighter
    if missing := _unstated(source, name, theorem):
        raise KernelError(f"no Lean export: {UNSTATED} {missing}")
    return source


UNSTATED = "no route states in its theorem that the scalars are defined only where"


def _unstated(source: str, name: str, claim: Theorem | Symbolic) -> str:
    """:func:`~archytaszx.semantics.lean_stated.unstated` for the claim's sides and clauses."""
    return unstated(source, name, (claim.lhs, claim.rhs), claim.domain)


_EXPORTING: ContextVar[bool] = ContextVar("exporting", default=False)


def values_noted(source: str, theorem: Theorem | Symbolic, name: str = "main") -> str:
    """``source``, an export of ``theorem``, with the header lines of
    :func:`~archytaszx.semantics.lean_restrict.narrower`."""
    from archytaszx.semantics.decide import _free_symbols, _symbol_table
    from archytaszx.semantics.lean_restrict import narrower

    sides = (theorem.lhs, theorem.rhs)
    if any(side.family is not None for side in sides):
        return source
    whole = {
        s
        for s, symbols in _symbol_table(*sides).items()
        if all(x.is_integer and x.is_nonnegative for x in symbols)
    }
    dims, _, others = (sorted(a | b) for a, b in zip(*map(_free_symbols, sides), strict=True))
    free = [s for s in others if s not in whole]
    return narrower(source, dims, free, theorem.domain, name, _var)


_NO_ROUTE: tuple[type[Exception], ...] = (
    lean_net.NetUnsupported,
    ScalarUnsupported,
    DenoteError,
    PathSumError,
    *DOMAIN_ERRORS,
)
"""What an export route raises on a pair outside its domain."""


def _semantic_sources(
    theorem: Theorem, name: str, describe: Callable[[Diagram], str] | None
) -> Iterator[str]:
    """The Lean files of the routes over the networks or the diagrams, in the order tried."""
    if _long_chain(theorem):
        try:
            yield lean_sym.export_forced(theorem.lhs, theorem.rhs, name)
        except (*_NO_ROUTE, ValueError):  # type: ignore[misc]
            pass
    source: str | None = None
    try:
        source = lean_net.export(theorem, name, describe)
    except _NO_ROUTE:
        pass
    if source is not None and ("\naxiom unproved_" not in source or "CuccInst.inst_lin" in source):
        yield source
    cucc = _cucc_net(theorem.lhs, theorem.rhs, name)
    if cucc is not None:
        yield cucc
    try:
        yield export_fraction(theorem.lhs, theorem.rhs, name, describe)
    except _NO_ROUTE:
        pass
    late = False
    try:
        yield lean_sym.export_symbolic(theorem.lhs, theorem.rhs, name, describe, brief=True)
    except lean_sym.Expansion:
        late = True
    except _NO_ROUTE:
        pass
    try:
        yield lean_sym.export_joined(theorem, name, describe)
    except _NO_ROUTE:
        pass
    path = _path_sum_export(theorem, name) if source is None else None
    if path is not None:
        yield path
    if late:
        try:
            yield lean_sym.export_symbolic(theorem.lhs, theorem.rhs, name, describe)
        except _NO_ROUTE:
            pass
    boxed = free_mult_symbols(theorem.lhs) & free_mult_symbols(theorem.rhs)
    counts = tuple(v for v in theorem.variables if v in boxed)
    family = None
    if counts == tuple(theorem.variables):
        family = lean_adder.export_family(theorem.lhs, theorem.rhs, counts, name)
    family = family or lean_family.export_family(theorem.lhs, theorem.rhs, counts, name)
    family = family or lean_idx_family.export_index(theorem.lhs, theorem.rhs, counts, name)
    family = family or lean_tree.export_tree(theorem.lhs, theorem.rhs, counts, name)
    if family is not None:
        yield family
    values = (
        None if theorem.assumptions else _values_export(theorem.lhs, theorem.rhs, name, describe)
    )
    if values is not None:
        yield values
    expanded = _expanded_export(theorem, name, describe)
    if expanded is not None:
        yield expanded
    if source is not None:
        yield source
    if theorem.variables and not theorem.assumptions:
        from archytaszx.semantics.lean_meet import export_meeting

        try:
            yield export_meeting(theorem.lhs, theorem.rhs, name)
        except _NO_ROUTE:
            pass
        from archytaszx.semantics.lean_hub import export_hub

        try:
            yield export_hub(theorem.lhs, theorem.rhs, name)
        except _NO_ROUTE:
            pass


def _lean(
    theorem: Theorem | Refutation | Symbolic,
    name: str,
    describe: Callable[[Diagram], str] | None,
    semantic: bool,
    guards: Mapping[str, int] | None,
) -> str:
    """:func:`lean` inside one :func:`lean_sym.memo` scope."""
    if zero := zero_copy_dimension(theorem.lhs, theorem.rhs):
        raise KernelError(f"no export: {zero}")
    if theorem.lhs.family is not None or theorem.rhs.family is not None:
        from archytaszx.semantics.lean_range_refute import export_general_refutation
        from archytaszx.semantics.lean_range_steps import export_general

        if isinstance(theorem, Symbolic):
            raise KernelError(f"no Lean export: {NO_GENERAL_EXPORT}")
        try:
            if isinstance(theorem, Refutation):
                return export_general_refutation(theorem.lhs, theorem.rhs, theorem.point, name)
            return export_general(theorem, name)
        except (*_NO_ROUTE, *_MOVE_ERRORS) as exc:  # type: ignore[misc]
            raise KernelError(f"no Lean export: {exc}") from exc
    if isinstance(theorem, Theorem) and theorem.inference.kind == "ranged":
        from archytaszx.semantics.box_listed import export_expanded

        try:
            return export_expanded(theorem, name)
        except (lean_net.NetUnsupported, ScalarUnsupported, *_MOVE_ERRORS) as exc:
            raise KernelError(f"no Lean export: {exc}") from exc
    if isinstance(theorem, Symbolic):
        if name == "main":
            return theorem.source
        if theorem.domain or theorem.assumptions:
            return _renamed(theorem.source, name)
        try:
            return lean_sym.export_symbolic(theorem.lhs, theorem.rhs, name, describe)
        except _NO_ROUTE as exc:
            raise KernelError(f"no symbolic proof: {exc}") from exc
    if isinstance(theorem, Refutation):
        if theorem.source and name == "main":
            return theorem.source
        try:
            return lean_refute.export_refutation(
                theorem.lhs, theorem.rhs, theorem.point, name, describe, pinned=theorem.pinned
            )
        except _NO_ROUTE as exc:
            raise KernelError(f"no Lean refutation: {exc}") from exc
    if not isinstance(theorem, Theorem):
        raise KernelError(f"lean takes a Theorem, got {type(theorem).__name__}")
    if theorem.domain:
        return _lean_restricted(theorem, name, describe, semantic)
    wide = {
        "affine_width": lean_affine.export_affine,
        "open_width": lean_open.export_open,
        "pattern_width": lean_pattern.export_pattern,
    }
    for rule in sorted(wide.keys() & set(theorem.leaves())):
        try:
            return wide[rule](theorem.lhs, theorem.rhs, name)
        except _NO_ROUTE as exc:
            raise KernelError(
                f"no Lean export of a family of bounded width at a symbolic dimension: {exc}"
            ) from exc
    if "bounded_width" in theorem.leaves():
        try:
            return lean_bounded.export_bounded(theorem.lhs, theorem.rhs, name)
        except _NO_ROUTE as exc:
            raise KernelError(f"no Lean export of a family of bounded width: {exc}") from exc
    if semantic and not guards:
        for source in _semantic_sources(theorem, name, describe):
            if not _unstated(source, name, theorem):
                return source
            source = restated(source, name, (theorem.lhs, theorem.rhs))
            if not _unstated(source, name, theorem):
                return source
    out = _Lean(describe or _summary, semantic)
    out.guards = dict(guards or {})
    out.counts = _count_names(theorem)
    out.restrict(theorem)
    if theorem.inference.kind == "induction":
        out.induction(theorem, name)
    else:
        binders = [_var(v) for v in out.variables(theorem)]
        body = out.term(theorem, out.guards)
        stmt = f"{out.call(theorem.lhs)} = {out.call(theorem.rhs)}"
        hyps = "".join(f"{lo} ≤ {_var(v)} → " for v, lo in out.guards.items())
        names = [f"h_{_var(v)}" for v in out.guards]
        given, h_def = out.defined(binders)
        names = [*binders, *h_def.split(), *names]
        head = f"∀ ({' '.join(binders)} : Nat), {given}{hyps}{stmt}" if binders else given + stmt
        body = f"fun {' '.join(names)} => {body}" if names else body
        out.decls.append(f"theorem {name} : {head} :=\n  {body}")
    notes = [f"  assumes {a}" for a in theorem.assumptions]
    if out.subs:
        header = [
            "/-",
            "  ArchytasZX proof export. Each axiom states one rewrite-rule instance, isomorphism,",
            "  algebraic meet, instantiation, peeling or context plug the ArchytasZX kernel",
            "  checked; each symbolic contraction is a theorem C<i>.main over the networks of the",
            "  two contracted diagrams, carried to the step by the axiom net<i> (the diagrams'",
            "  translation into those networks); Lean checks how they compose.",
            *notes,
            "-/",
            "",
            *out.imports,
            "",
            "\n\n".join(out.subs),
            "",
            f"namespace {OPAQUE_NS}",
            "",
            "axiom Diagram : Type",
        ]
        tail = f"end {OPAQUE_NS}"
    else:
        composed = [
            "  ArchytasZX proof export. Each axiom states one rewrite-rule instance, isomorphism,",
            "  algebraic meet, symbolic contraction, instantiation, peeling or context plug the",
            "  ArchytasZX kernel checked; Lean checks how they compose.",
        ]
        alone = [
            "  ArchytasZX proof export. Lean proves nothing here: the claim rests on the one axiom",
            "  below, a step only the ArchytasZX kernel checked.",
        ]
        header = [
            "/-",
            *(alone if proves_nothing("\n".join(out.decls)) else composed),
            *notes,
            "-/",
            "",
            "namespace ArchytasZX",
            "",
            "axiom Diagram : Type",
        ]
        tail = "end ArchytasZX"
    text = "\n".join([*header, "", "\n\n".join(out.decls), "", tail, ""])
    return LeanText(text, [out.premise(*x) for x in out.where.items()]) if out.where else text


INDUCTED_DEPTH = 2
"""The deepest nesting of contraction steps re-proved by induction in one opaque export."""

INDUCTED_SAMPLES = 4
"""How many default samples :func:`_contraction_induction` tries as the induction witness."""


def _contraction_induction(
    x: Diagram, y: Diagram
) -> tuple[Theorem, tuple[str, str, int] | None] | None:
    """``x = y`` by :func:`_induction_rung` and no shift; when every box multiplicity reading
    ``n`` is ``n + c`` (one integer ``c >= 1``), that rung's theorem over both sides at
    ``n = m - c`` (``m`` fresh) and the shift ``(n, m, c)``; None when neither gives a
    theorem."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, _all_symbols, apply_clause

    shifted = _offset_index(x, y)
    if shifted is None:
        proof = _induction_rung(x, y)
        return None if proof is None else (proof, None)
    index, c = shifted
    taken = _all_symbols(x, y)
    fresh = next(f"m{i}" for i in range(len(taken) + 1) if f"m{i}" not in taken)
    back = Clause(index, MULTIPLICITY, SHIFT, a=1, c=-c, fresh=fresh)
    try:
        xs, ys = apply_clause(x, back), apply_clause(y, back)
    except Exception:  # noqa: BLE001
        return None
    if free_mult_symbols(xs) | free_mult_symbols(ys) != {fresh}:
        return None
    proof = _induction_rung(xs, ys)
    return None if proof is None else (proof, (index, fresh, c))


def _offset_index(x: Diagram, y: Diagram) -> tuple[str, int] | None:
    """``(n, c)`` when ``n`` is the one free multiplicity of ``x`` and ``y`` and every box
    multiplicity reading it is ``n + c`` for one integer ``c >= 1``; else None."""
    names = free_mult_symbols(x) | free_mult_symbols(y)
    if len(names) != 1:
        return None
    (index,) = names
    offsets = set()
    for d in (x, y):
        for box in d.bang_boxes.values():
            expr = box.multiplicity.to_sympy()
            if index not in {str(s) for s in expr.free_symbols}:
                continue
            const, rest = sp.expand(expr).as_coeff_Add()
            if str(rest) != index or not const.is_Integer:
                return None
            offsets.add(int(const))
    if len(offsets) != 1:
        return None
    (c,) = offsets
    return (index, c) if c >= 1 else None


INDUCTED_KEPT = 16
"""How many induction theorems :data:`_INDUCTED` keeps, latest last."""

_INDUCTED: list[tuple[Diagram, Diagram, Theorem | None]] = []
"""Induction theorems by their sides: those of decisions read by :func:`from_decision` and
those :func:`_induction_rung` built or failed to build."""


def _remember_induction(
    proof: Theorem | None, x: Diagram | None = None, y: Diagram | None = None
) -> None:
    """``proof`` kept under its sides (or ``x``, ``y``)."""
    a = x if x is not None else proof.lhs if proof is not None else None
    b = y if y is not None else proof.rhs if proof is not None else None
    if a is None or b is None:
        return
    _INDUCTED.append((a, b, proof))
    del _INDUCTED[:-INDUCTED_KEPT]


def _recalled_induction(x: Diagram, y: Diagram) -> tuple[bool, Theorem | None]:
    """Whether an induction theorem of ``x = y`` (or its failure) with the same cancelled divisors
    is kept, and that theorem."""
    for a, b, proof in reversed(_INDUCTED):
        if (a.divisors, b.divisors) != (x.divisors, y.divisors):
            continue
        if _same(a, x) and _same(b, y):
            return True, proof
    return False, None


def _induction_rung(x: Diagram, y: Diagram) -> Theorem | None:
    """``x = y`` by the kept induction theorem of that pair (:data:`_INDUCTED`), else by the
    induction rung of :func:`~archytaszx.semantics.decide.decide_equal` (base case decided,
    step case by its step ladder, the kernel theorem built from both, the other symbols held at
    the first of :data:`INDUCTED_SAMPLES` default samples the oracle evaluates); None when the
    rung does not settle EQUAL with a kernel theorem of ``x = y``. A run out of memory is not
    kept."""
    kept, proof = _recalled_induction(x, y)
    if kept:
        return proof
    try:
        proof = _induction_rung_run(x, y)
    except (MemoryError, SystemError):
        return None
    _remember_induction(proof, x, y)
    return proof


def _induction_rung_run(x: Diagram, y: Diagram) -> Theorem | None:
    """:func:`_induction_rung` without the kept theorems."""
    from archytaszx.rewrite.engine import DEFAULT_GUARD
    from archytaszx.semantics import decide as dec
    from archytaszx.semantics.check import DEFAULT_TOLERANCE
    from archytaszx.semantics.contract_numeric import DEFAULT_MAX_ELEMENTS

    try:
        settled = dec._decide_by_induction(
            x,
            y,
            evaluated=dec.sample_grid(x, y)[:INDUCTED_SAMPLES],
            samples=None,
            rules=None,
            guard=DEFAULT_GUARD,
            max_samples=24,
            use_symbolic=True,
            max_depth=2,
            tolerance=DEFAULT_TOLERANCE,
            max_elements=DEFAULT_MAX_ELEMENTS,
            use_saturation=True,
            saturation_limits=dec.DECIDE_SATURATION_LIMITS,
        )
    except Exception as exc:
        if is_memory_error(exc):
            raise
        return None
    if isinstance(settled, str) or settled[0] is not dec.EqualityVerdict.EQUAL:
        return None
    proof = settled[3].get("induction_proof")
    if not isinstance(proof, Theorem) or not (_same(proof.lhs, x) and _same(proof.rhs, y)):
        return None
    return proof


OPAQUE_NS = "ArchytasZX.Opaque"
"""The namespace of the opaque diagrams in an export that imports the Lean library."""

_STEP_AXIOM = re.compile(r"^axiom (?!Diagram\b|Defined\w* :|d\d+\b)", re.MULTILINE)
_STEP_THEOREM = re.compile(r"^theorem (?:step|C)\d", re.MULTILINE)


def proves_nothing(source: str) -> bool:
    """Whether a Lean export has one step, declared as an axiom."""
    return (
        len(_STEP_AXIOM.findall(source)) == 1
        and _STEP_THEOREM.search(source) is None
        and f"namespace {OPAQUE_NS}" not in source
    )


_FINAL_DECL = re.compile(r"^(?:private\s+)?(?:theorem|lemma)\s+[^\s(:{\[]+", re.MULTILINE)

ENCODING_ONLY_LINE = (
    "lean: encoding-level only: the final theorem is about the exporter's encoding "
    "(network, path sum or symbolic form), not a DEqual theorem over the diagrams"
)
"""The certificate line of an export whose final theorem is not over the diagrams."""


def diagram_level(source: str) -> bool:
    """Whether the final theorem of a Lean export is over the diagrams: opaque diagrams, a
    ``DEqual`` statement, one that their texts are the same or different tensors or the same
    channel, or the values of two ``GFam``."""
    if "import ArchytasZX" not in source or f"namespace {OPAQUE_NS}" in source:
        return True
    starts = [m.start() for m in _FINAL_DECL.finditer(source)]
    if not starts:
        return False
    end = source.find(":=", starts[-1])
    stmt = source[starts[-1] : end if end >= 0 else None]
    if ": GFam where" in source and len(re.findall(r"\(F\d+ .*?\)\.ev σ", stmt)) == 2:
        return True
    return (
        re.search(r"\bDEqual\w*\b|\b(?:Same|Differ)(?:At|By|Tree|Words|Channel|Chain|G)?\b", stmt)
        is not None
    )


CHAIN_STEPS = 12
"""The fewest inferences of a chain proof written as one forced-sum check
(lean_sym.export_forced) when that applies."""


def _long_chain(theorem: Theorem) -> bool:
    """Whether ``theorem`` is a chain of :data:`CHAIN_STEPS` or more over a concrete pair."""
    x, y = theorem.lhs, theorem.rhs
    if theorem.inference.kind != "trans" or theorem.assumptions or theorem.variables:
        return False
    return not x.bang_boxes and not y.bang_boxes and theorem.size() >= CHAIN_STEPS


def _cucc_net(x: Diagram, y: Diagram, name: str = "main") -> str | None:
    """The export of ``x = y`` over the diagrams when it is a cuccaro adder instance
    (:func:`~archytaszx.semantics.lean_pathsum.export_cuccaro`), else None."""
    from archytaszx.semantics.lean_pathsum import export_cuccaro

    try:
        return export_cuccaro(x, y, name, diagrams=True)
    except (lean_net.NetUnsupported, ScalarUnsupported, PathSumError, ValueError):
        return None


def _path_sum_export(theorem: Theorem, name: str) -> str | None:
    """The path-sum export of ``theorem``'s own sides ending over the diagrams
    (:func:`~archytaszx.semantics.certify_decision.path_sum_proof`), for sides without boxes and
    multiplicity symbols; None when none applies."""
    from archytaszx.semantics.certify_decision import path_sum_proof

    x, y = theorem.lhs, theorem.rhs
    if x.bang_boxes or y.bang_boxes or free_mult_symbols(x) or free_mult_symbols(y):
        return None
    try:
        found, _ = path_sum_proof(x, y)
    except (lean_net.NetUnsupported, ValueError):
        return None
    if found is None or not diagram_level(found.source):
        return None
    return found.source if name == "main" else _renamed(found.source, name)


def _values_export(
    x: Diagram,
    y: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
) -> str | None:
    """The export of ``x = y`` by the networks' values at every boundary assignment
    (:func:`~archytaszx.semantics.lean_values.export_values`), ending over the diagrams; None
    when it does not apply."""
    from archytaszx.semantics.lean_values import export_values

    try:
        source = export_values(x, y, name, describe)
    except (lean_net.NetUnsupported, ScalarUnsupported):
        return None
    return source if diagram_level(source) else None


def _semantic_pair(
    x: Diagram,
    y: Diagram,
    diagrams: bool = False,
    factors: int | None = None,
    paths: bool = False,
) -> str | None:
    """Lean source whose theorem ``main`` proves ``x`` and ``y`` equal over their networks: the
    normaliser of symbolic sums, else the qubit or odd-prime path-sum network proof, else the
    normaliser's pass left out by ``brief``, with
    ``diagrams`` ending in ``main_diagrams`` over the diagrams; with ``paths`` the path-sum
    proofs only; None when none applies or the normaliser's proof holds more than ``factors``
    factors."""
    from archytaszx.semantics.lean_pathsum import export_net, export_qudit_net

    first = None if diagrams else _cucc_net(x, y)
    if first is not None:
        return first
    builders: tuple[Callable[[], str], ...] = (
        lambda: lean_sym.export_symbolic(x, y, "main", brief=True, factors=factors),
        lambda: export_net(x, y, diagrams=diagrams),
        lambda: export_qudit_net(x, y, diagrams=diagrams),
    )
    late = False
    for build in builders[1:] if paths else builders:
        try:
            return build()
        except lean_sym.Expansion:
            late = True
        except lean_net.NetTooLarge:
            return None
        except (lean_net.NetUnsupported, ScalarUnsupported, PathSumError, ValueError):
            continue
    if late:
        try:
            return lean_sym.export_symbolic(x, y, "main", factors=factors)
        except (lean_net.NetUnsupported, ScalarUnsupported, PathSumError, ValueError):
            pass
    return None


def _nest(source: str, tag: str) -> tuple[str, list[str], str]:
    """``source`` without its imports, its namespace ``N`` renamed ``N.tag`` and its tactic
    macros local; the imports and the new namespace."""
    lines = source.splitlines()
    imports = [ln for ln in lines if ln.startswith("import ")]
    ns = next(ln.split()[1] for ln in lines if ln.startswith("namespace "))
    body: list[str] = []
    for ln in lines:
        if ln.startswith("import "):
            continue
        if ln == f"namespace {ns}":
            ln = f"namespace {ns}.{tag}"
        elif ln == f"end {ns}":
            ln = f"end {ns}.{tag}"
        elif ln.startswith('macro "'):
            ln = "local " + ln
        body.append(ln)
    return "\n".join(body).strip(), imports, f"{ns}.{tag}"


_DECL_MAIN = re.compile(
    r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|axiom) (main(?:_[\w']*)?)(?![\w'])",
    re.MULTILINE,
)
"""A top-level declaration named ``main`` or ``main_<suffix>``."""


def _renamed(source: str, name: str) -> str:
    """``source`` with each top-level declaration ``main`` or ``main_<suffix>`` and every bare
    reference to it renamed to ``name`` or ``name_<suffix>``."""
    decls = set(_DECL_MAIN.findall(source))
    if not decls:
        raise KernelError("no theorem main in the export")
    pattern = "|".join(re.escape(x) for x in sorted(decls, key=len, reverse=True))
    text = re.sub(rf"(?<![\w.'])({pattern})(?![\w'])", lambda m: name + m[1][len("main") :], source)
    return carry(text, source)


def _lean_restricted(
    theorem: Theorem,
    name: str,
    describe: Callable[[Diagram], str] | None,
    semantic: bool,
    ranges: bool = True,
) -> str:
    """A restricted theorem's export: the family theorem with its corollary at the clauses, or
    the theorem about the restricted pair with the restriction in its header; boxes are read as
    index ranges only with ``ranges``."""
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, corollary, header

    guards = _guards(theorem)
    if guards is not None and semantic and not theorem.assumptions and len(guards) == 1:
        ((symbol, floor),) = guards.items()
        found = lean_idx_family.export_index(theorem.lhs, theorem.rhs, (symbol,), name, floor)
        found = found or lean_tree.export_tree(theorem.lhs, theorem.rhs, (symbol,), name)
        if found is not None:
            return found
    if guards is not None:
        bare = Theorem(
            _TOKEN, theorem.lhs, theorem.rhs, theorem.inference, theorem.assumptions, floors=False
        )
        held = ", ".join(f"{v} >= {lo}" for v, lo in guards.items())
        text = ", ".join(c.text() for c in theorem.domain if c.text())
        note = f"for {held}: {text} by instantiation axioms under the hypotheses {held}"
        if all(c.fresh not in guards for c in theorem.domain):
            note = (
                f"for {held}: the box floors, the hypotheses {held} of the theorem and of its "
                "lemmas and steps that hold only from them"
            )
        source = lean(bare, name, describe, semantic=semantic, guards=guards)
        if ranges and semantic and not theorem.assumptions and _OPAQUE_AXIOM.search(source):
            from archytaszx.algebra.pathsum import PathSumUnsupported
            from archytaszx.semantics.box_ranges import export_ranges

            try:
                return export_ranges(theorem.lhs, theorem.rhs, name, guards)
            except PathSumUnsupported:
                pass
        return header(source, note)
    origin = theorem.origin
    family_base = theorem
    while family_base.inference.kind == "subst" and not (
        origin is not None and family_base.lhs is origin[0] and family_base.rhs is origin[1]
    ):
        family_base = family_base.inference.premises[0]
    variables = family_base.variables
    ranged = tuple(
        c for c in theorem.domain if _guard_shift(c) or (_box_floor(c) and c.symbol in variables)
    )
    own = tuple(c for c in theorem.domain if c not in ranged)
    unpaired = Theorem(
        _TOKEN,
        family_base.lhs,
        family_base.rhs,
        family_base.inference,
        family_base.assumptions,
        ranged,
    )
    on_origin = origin is not None and family_base.lhs is origin[0] and family_base.rhs is origin[1]
    if on_origin and ranged and own and _guards(unpaired):
        held = ", ".join(c.text() for c in own if c.text())
        source = _lean_restricted(unpaired, name, describe, semantic, ranges=False)
        if semantic and _OPAQUE_AXIOM.search(source):
            bound = _clause_export(theorem, unpaired, name, describe, own, held)
            if bound is not None:
                return bound
        if semantic and _OPAQUE_AXIOM.search(source):
            concrete = _point_export(theorem, held)
            if concrete is not None and (
                len(concrete) <= RANGED_BYTES
                or ".indic" in concrete
                or "equal_collapse" in concrete
            ):
                return concrete
        source = header(source, f"restricted to {held}: the family theorem, then {_RESTRICTED}")
        try:
            return corollary(source, own, name, _var)
        except RestrictUnsupported as exc:
            raise KernelError(f"no corollary: {exc}") from exc
    base = theorem
    while base.inference.kind == "subst":
        base = base.inference.premises[0]
    plain = Theorem(_TOKEN, base.lhs, base.rhs, base.inference, base.assumptions, floors=False)
    text = ", ".join(c.text() for c in theorem.domain if c.text())
    family = origin is not None and base.lhs is origin[0] and base.rhs is origin[1]
    try:
        source = (_stated if family else lean)(plain, name, describe, semantic=semantic)
        if family and semantic and _OPAQUE_AXIOM.search(source):
            bound = _clause_export(theorem, plain, name, describe, theorem.domain, text)
            if bound is not None:
                return bound
    except KernelError:
        concrete = None
        if family and semantic:
            bound = _bound_export(plain, name, describe, theorem.domain)
            if bound is not None and not _unstated(bound, name, theorem):
                return _shorter(theorem, bound, text)
            concrete = _concrete_export(theorem, text, most=None) or _concrete_export(
                theorem, text, most=None, stuck=True
            )
        if concrete is None:
            raise
        return concrete
    if family:
        if semantic and _OPAQUE_AXIOM.search(source):
            concrete = _point_export(theorem, text)
            if concrete is not None:
                return concrete
        source = header(source, f"restricted to {text}: the family theorem, then {_RESTRICTED}")
        try:
            source = corollary(source, theorem.domain, name, _var)
        except RestrictUnsupported as exc:
            raise KernelError(f"no corollary: {exc}") from exc
        if semantic and not diagram_level(source) and theorem.origin is not None:
            source = _with_concrete(source, *theorem.origin, theorem.domain)
        over_ranges = semantic and "\nnamespace General\n" in source
        return _shorter(theorem, source, text) if over_ranges else source
    restriction = Restriction(theorem.domain)
    shifted = _lean_shift(plain, theorem, name, describe) if semantic else None
    if shifted is not None:
        return header(shifted, _pair_note(restriction) + f"; {_lifted_note(restriction)}")
    return header(source, _pair_note(restriction) + _substituted(restriction))


def _unbound_export(
    theorem: Theorem, name: str, describe: Callable[[Diagram], str] | None
) -> str | None:
    """The export of ``theorem`` from its box floors on, over every value of the symbols its sides
    bind to a number; None without a floor or such a symbol, when the sides bind one to two
    numbers or one side leaves it open, or when that export has an axiom."""
    left, right = theorem.lhs.copy(), theorem.rhs.copy()
    bound = bool(left.parameters or right.parameters)
    for one, other in ((left, right), (right, left)):
        for symbol in one.parameters.keys() & (other.parameters.keys() | _all_symbols(other)):
            if other.parameters.get(symbol) != one.parameters[symbol]:
                return None
    left.set_parameters({})
    right.set_parameters({})
    try:
        free = Theorem(_TOKEN, left, right, theorem.inference, theorem.assumptions, theorem.domain)
        if not (bound or free.domain):
            return None
        source = lean(free, name, describe)
    except KernelError:
        return None
    return None if _OPAQUE_AXIOM.search(source) else source


def _clause_export(
    theorem: Theorem,
    family: Theorem,
    name: str,
    describe: Callable[[Diagram], str] | None,
    given: Sequence[Clause],
    text: str,
) -> str | None:
    """The export of ``theorem``, named ``text`` in its header, without an axiom: at the point of
    its clauses, or that of ``family`` with its corollary at ``given``; None without either."""
    if not (family.lhs.parameters or family.rhs.parameters):
        point = _point_export(theorem, text)
        if point is not None and not (
            _OPAQUE_AXIOM.search(point) or _unstated(point, name, theorem)
        ):
            return point
    bound = _bound_export(family, name, describe, given)
    if bound is None or _unstated(bound, name, theorem):
        return None
    return _shorter(theorem, bound, text)


def _shorter(theorem: Theorem, source: str, text: str) -> str:
    """``source``, or the proof at the point of the clauses of ``theorem``, named ``text`` in its
    header, when that is shorter and has no axiom either."""
    point = _point_export(theorem, text)
    if point is None or len(point) >= len(source) or _OPAQUE_AXIOM.search(point):
        return source
    return source if _unstated(point, "main", theorem) else point


def _bound_export(
    theorem: Theorem,
    name: str,
    describe: Callable[[Diagram], str] | None,
    given: Sequence[Clause] = (),
) -> str | None:
    """:func:`_unbound_export` followed by its corollary at the clauses ``given`` and at ``s = v``
    for each symbol the sides bind to a number and ``given`` leaves out; None when they bind one
    to no natural number or the corollary cannot be stated."""
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, corollary, header

    clauses = list(given)
    for symbol, v in sorted({**theorem.lhs.parameters, **theorem.rhs.parameters}.items()):
        if not isinstance(v, int) or v < 0:
            return None
        if symbol not in {c.symbol for c in given}:
            clauses.append(Clause(symbol, DIMENSION, EQ, c=v))
    source = _unbound_export(theorem, name, describe)
    if source is None:
        return None
    text = ", ".join(c.text() for c in clauses if c.text())
    source = header(source, f"restricted to {text}: the family theorem, then {_RESTRICTED}")
    fresh = {c.fresh for c in clauses if c.fresh}
    if "\nnamespace General\n" in source:
        clauses = [c for c in clauses if not (_box_floor(c) and c.symbol in fresh)]
    try:
        return corollary(source, clauses, name, _var)
    except RestrictUnsupported:
        return None


INSTANCE_NODES = 1 << 8
"""The most nodes, estimated as each multiplicity value times both sides' node count, of an
instance :func:`_with_concrete` appends to a family export."""


def _with_concrete(family: str, left: Diagram, right: Diagram, clauses: Sequence[Clause]) -> str:
    """``family`` followed by the :func:`_concrete_sides` proof of ``left`` and ``right`` with
    every substituting clause applied, in the namespace ``ArchytasZX.Export.Inst``, when that
    proof is diagram level, else of their doubles when a side holds a discard; ``family``
    otherwise, also when a multiplicity value times the sides' node count exceeds
    :data:`INSTANCE_NODES`."""
    from archytaszx.diagram.mixed import discards, double
    from archytaszx.semantics.restrict import MULTIPLICITY, apply_clause

    size = len(left.nodes) + len(right.nodes)
    for c in clauses:
        if c.substitutes and c.kind == MULTIPLICITY and abs(c.c) * size > INSTANCE_NODES:
            return family

    try:
        for c in clauses:
            if c.substitutes:
                left = apply_clause(left, c)
                right = apply_clause(right, c)
    except _INDUCTION_ERRORS:
        return family
    text = ", ".join(c.text() for c in clauses)
    concrete = _concrete_sides(left, right, text)
    if (concrete is None or not diagram_level(concrete)) and (discards(left) or discards(right)):
        concrete = _concrete_sides(double(left), double(right), text, DOUBLED_NOTE)
    if concrete is None or not diagram_level(concrete):
        return family
    body, _, _ = _nest(concrete, "Inst")
    return carry(f"{family.rstrip()}\n\n{body}\n", family)


_OPAQUE_AXIOM = re.compile(r"^axiom ", re.MULTILINE)
"""A top-level axiom declaration in an opaque export."""


CONCRETE_NODES = 1 << 13
"""The most nodes of both instantiated sides for which :func:`_concrete_export` writes the
network proof; its size grows as the square of the node count (about N^2 / 2 bytes)."""

FORCED_NODES = 1 << 14
"""The most nodes of both instantiated sides for which :func:`_concrete_export` writes the proof
of a pair whose sums are all forced (lean_sym.export_forced), linear in the node count."""

CONCRETE_FACTORS = 14229
"""The most factors in the stated sums of the normaliser's network proof for which it replaces an
opaque family export; its Lean time and memory grow about with their number."""

CONCRETE_BYTES = 20_000_000
"""The most bytes of a :func:`_concrete_export` written in place of an opaque export; the
largest network proof the Lean check has accepted has 19.4 MB."""


def _concrete_export(
    theorem: Theorem,
    text: str,
    factors: int | None = None,
    most: int | None = CONCRETE_BYTES,
    *,
    stuck: bool = False,
) -> str | None:
    """The network proof of a restricted theorem's :func:`instantiated` sides when they have
    no free multiplicity and no bang box and at most :data:`FORCED_NODES` nodes and, by the
    normaliser, at most ``factors`` factors, with the restriction in its header; else None,
    also past ``most`` bytes; ``stuck`` as in :func:`_concrete_sides`."""
    lhs, rhs = theorem.lhs, theorem.rhs
    if theorem.variables or lhs.bang_boxes or rhs.bang_boxes:
        if theorem.origin is not None:
            copies = sum(_copies_floor(side, theorem.domain) for side in theorem.origin)
            if copies > FORCED_NODES:
                return None
        try:
            lhs, rhs = instantiated(theorem)
        except _INDUCTION_ERRORS:
            return None
    source = _concrete_sides(lhs, rhs, text, factors=factors, stuck=stuck)
    if source is None or most is None or len(source.encode()) <= most:
        return source
    return None


CHAIN_NODES = 36
"""The fewest nodes, by :func:`_copies_floor` over both family sides, at which
:func:`_chain_export` is tried before :func:`_concrete_export`."""

CHAIN_MOST = 25_300
"""The most nodes, counted as for :data:`CHAIN_NODES`, at which :func:`_chain_export` writes
the chain proof; at 25,287 nodes the Lean check takes 9.3 GB and 497 s."""


RANGED_BYTES = 180_000
"""The most characters of the concrete export of a theorem held under a range of its family,
the size to which Lean accepts it within 750 s; a proof with [Indicator] steps is instead held
to the limits of lean_pathsum.export_net, and one by `equal_collapse` to :data:`CONCRETE_BYTES`."""


def _point_export(theorem: Theorem, text: str) -> str | None:
    """:func:`_chain_export` at :data:`CHAIN_NODES` nodes or more, else :func:`_concrete_export`
    up to :data:`CONCRETE_FACTORS` factors, else :func:`_chain_export` at any size, else the
    normaliser on path sums without a canonical form."""
    return (
        _chain_export(theorem, text)
        or _concrete_export(theorem, text, CONCRETE_FACTORS)
        or _chain_export(theorem, text, 0)
        or _concrete_export(theorem, text, CONCRETE_FACTORS, stuck=True)
    )


def _chain_export(theorem: Theorem, text: str, fewest: int = CHAIN_NODES) -> str | None:
    """The chain induction proof (lean_chain.export_chain) of a restricted family theorem whose
    family pair has one free multiplicity, fixed by an equality clause, the pair's induction
    rung settling it through a chain cut, or else the pair proved as two-ended chain families
    (lean_chain.export_ends), checked at that multiplicity, with the restriction
    in its header, when both sides have ``fewest`` to :data:`CHAIN_MOST` nodes there;
    else None."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics.check import CheckError
    from archytaszx.semantics.lean_chain import export_chain, export_ends
    from archytaszx.semantics.lean_restrict import header
    from archytaszx.semantics.restrict import EQ

    if theorem.origin is None:
        return None
    nodes = sum(_copies_floor(side, theorem.domain) for side in theorem.origin)
    if not fewest <= nodes <= CHAIN_MOST:
        return None
    names = free_mult_symbols(theorem.origin[0]) | free_mult_symbols(theorem.origin[1])
    vals = {c.symbol: c.c for c in theorem.domain if c.form == EQ}
    if len(names) != 1 or next(iter(names)) not in vals:
        return None
    (index,) = names
    proof = _induction_rung(*theorem.origin)
    if proof is None:
        return None
    k = vals.pop(index)
    if proof.inference.data.get("window") == "cut":
        try:
            source = export_chain(proof, vals, checks=(k,))
        except (PathSumUnsupported, KernelError, CheckError, RecursionError):
            pass
        else:
            return header(
                source, f"restricted to {text}: the chain induction, checked at {index} = {k}"
            )
    try:
        source = export_ends(*theorem.origin, vals, checks=(k,))
    except (PathSumUnsupported, KernelError, CheckError, RecursionError):
        return None
    return header(
        source, f"restricted to {text}: the two-ended chain families, checked at {index} = {k}"
    )


def _copies_floor(diagram: Diagram, clauses: Sequence[Clause]) -> int:
    """A lower bound on the node count of ``diagram`` with the substituting multiplicity
    clauses of ``clauses`` applied in order: each node once per copy of every plain node-scope
    box holding it whose multiplicity becomes concrete, none under a pair, tree or fed box or
    a box left symbolic."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.restrict import EQ, MULTIPLICITY

    factors: dict[BangBoxId, int] = {}
    for box_id, box in diagram.bang_boxes.items():
        if not box.node_scope or box.is_pair or box.is_tree or box.is_fed:
            continue
        expr = box.multiplicity.to_sympy()
        for c in clauses:
            if not (c.substitutes and c.kind == MULTIPLICITY):
                continue
            value = sp.Integer(c.c) if c.form == EQ else c.a * Mult(c.fresh).to_sympy() + c.c
            for s in expr.free_symbols:
                if isinstance(s, sp.Symbol) and s.name == c.symbol:
                    expr = expr.subs(s, value)
        if not expr.free_symbols:
            factors[box_id] = int(expr)
    total = 0
    for node_id in diagram.nodes:
        count = 1
        for box_id, box in diagram.bang_boxes.items():
            if node_id in box.node_scope:
                count *= factors.get(box_id, 0)
        total += count
    return total


DOUBLED_NOTE = "over the doubled (CPM) diagrams"
"""The header note of an instance proved over the doubles of its sides."""


def _concrete_sides(
    lhs: Diagram,
    rhs: Diagram,
    text: str,
    over: str = "over its networks",
    factors: int | None = None,
    stuck: bool = False,
) -> str | None:
    """:func:`_concrete_export` on the instantiated sides ``lhs`` and ``rhs``, ``over`` in the
    header note; for path sums without a canonical form (:func:`_stuck_path_sums`) the proof at
    every boundary value only; with ``stuck`` only for those, by :func:`_normaliser_export`."""
    from archytaszx.semantics.lean_restrict import header

    if free_mult_symbols(lhs) | free_mult_symbols(rhs) or lhs.bang_boxes or rhs.bang_boxes:
        return None
    size = len(lhs.nodes) + len(rhs.nodes)
    if size > FORCED_NODES:
        return None
    source: str | None = None
    if size > CONCRETE_NODES:
        if stuck:
            return None
        try:
            source = lean_sym.export_forced(lhs, rhs)
        except (lean_net.NetUnsupported, ScalarUnsupported, ValueError):
            return None
        return header(source, f"restricted to {text}: the instantiated pair {over}; {SUBSTITUTED}")
    wide = {_wide_rule(lhs), _wide_rule(rhs)} - {None}
    if False in wide:
        return None
    unreduced = _stuck_path_sums(lhs, rhs)
    if stuck:
        if unreduced and not wide:
            source = _normaliser_export(lhs, rhs, factors)
    else:
        if not unreduced:
            source = _semantic_pair(lhs, rhs, diagrams=True, factors=factors, paths=bool(wide))
        if source is None:
            source = _values_export(lhs, rhs)
    if source is None:
        return None
    source = lean_values.lighter(source, lhs, rhs)
    return header(source, f"restricted to {text}: the instantiated pair {over}; {SUBSTITUTED}")


STUCK_WORK = 3_000_000
"""The most monomials read in the normaliser's attempt on a pair whose path sums reduce to no
canonical form; Lean takes 1015 s and 2.9 GB on the proof found in 2.72 million (dqc1/main at
n = 30)."""


def _normaliser_export(x: Diagram, y: Diagram, factors: int | None = None) -> str | None:
    """The normaliser's proof of ``x = y`` found within :data:`STUCK_WORK` monomials and
    at most ``factors`` factors, else None."""
    with lean_sym.work_limit(STUCK_WORK):
        for brief in (True, False):
            try:
                return lean_sym.export_symbolic(x, y, "main", brief=brief, factors=factors)
            except lean_sym.Expansion:
                continue
            except (lean_net.NetUnsupported, ScalarUnsupported, ValueError):
                return None
    return None


def _stuck_path_sums(x: Diagram, y: Diagram) -> bool:
    """Whether both diagrams are qubit path sums without amplitude atoms and the reduction of
    either leaves no canonical form or raises :class:`PathSumError`."""
    from archytaszx.algebra.pathsum import PathSum, PathSumError, canonical, reduce
    from archytaszx.semantics.pathsum_diagram import from_diagram

    with _trace.span("lean.concrete.path_sum_gate"):
        try:
            raws = (from_diagram(x, w_nodes=True), from_diagram(y, w_nodes=True))
        except (PathSumError, ValueError):
            return False
        sums = [r for r in raws if isinstance(r, PathSum) and not r.amps]
        if len(sums) != 2:
            return False
        try:
            return any(canonical(reduce(r)) is None for r in sums)
        except PathSumError:
            return True
        except ValueError:
            return False


WIDE_RULE = 1 << 16
"""The largest concrete dimension at which :func:`_concrete_export` reads a phase rule as a
table, the bound up to which the parser expands a rule."""


def _wide_rule(diagram: Diagram) -> bool | None:
    """Whether every phase rule of ``diagram`` over a concrete dimension above
    :data:`WIDE_RULE` is linear in the index; None without such a rule."""
    from archytaszx.semantics.pathsum_diagram import _linear_rule

    out: bool | None = None
    for node in diagram.nodes.values():
        pv = node.phase
        if pv is None or pv.stored_rule is None or not pv.dim.is_concrete:
            continue
        if pv.dim.to_int() > WIDE_RULE:
            if _linear_rule(node) is None:
                return False
            out = True
    return out


def _guard_shift(c: Clause) -> bool:
    """Whether ``c`` is a multiplicity shift ``s = n + c`` (``c < 0``) with a ``fresh_domain``."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT

    return (
        c.kind == MULTIPLICITY
        and c.form == SHIFT
        and c.a == 1
        and c.c < 0
        and c.fresh_domain is not None
    )


def _box_floor(c: Clause) -> bool:
    """Whether ``c`` is a multiplicity side clause ``n >= v``, ``v > 0``."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SIDE

    return c.kind == MULTIPLICITY and c.form == SIDE and _floor_only(c.domain)


def _guards(theorem: Theorem) -> dict[str, int] | None:
    """Each fresh symbol ``n`` with its least value ``-c``, each floored symbol with its floor,
    when the theorem has no restricted pair and every clause of its domain is a multiplicity
    shift ``s = n + c`` with ``c < 0`` or a multiplicity side clause ``n >= v`` (a box floor),
    ``n`` one of its variables; else None."""
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT

    if theorem.origin is not None or not theorem.domain:
        return None
    for c in theorem.domain:
        shift = c.kind == MULTIPLICITY and c.form == SHIFT and c.a == 1 and c.c < 0
        if not (shift and c.fresh in theorem.variables) and not (
            _box_floor(c) and c.symbol in theorem.variables
        ):
            return None
    return _floors_of(theorem.domain, theorem.variables)


def _floor_only(domain: object) -> bool:
    """Whether a Domain is the integers from a positive lower bound."""
    lo = getattr(domain, "lo", None)
    return (
        lo is not None
        and lo > 0
        and getattr(domain, "hi", None) is None
        and getattr(domain, "q", 0) in (0, 1)
        and getattr(domain, "step", None) is None
        and not getattr(domain, "excluded", ())
    )


def _substituted(restriction: Restriction) -> str:
    """``; SUBSTITUTED`` when a clause substitutes, else empty."""
    return f"; {SUBSTITUTED}" if any(c.substitutes for c in restriction.clauses) else ""


SUBSTITUTED = "the clauses substituted by the proof kernel, outside Lean"
"""The header note of an export whose theorem is about the restricted pair alone."""

SUBSTITUTED_IN_LEAN = "the clauses substituted in Lean, by main_text over the diagram texts"
"""The header note in place of :data:`SUBSTITUTED` when ``main_text`` covers the clauses."""

_SHIFTED = "stated over the original diagrams by peeling (Equal.of_split_at)"


def _lifted_note(restriction: Restriction) -> str:
    """How a restricted-pair theorem is carried to the original diagrams."""
    from archytaszx.semantics.restrict import DIMENSION, EQ

    subs = [c for c in restriction.clauses if c.substitutes]
    dims = [c.symbol for c in subs if c.kind == DIMENSION and c.form == EQ]
    parts = [_SHIFTED] if len(dims) < len(subs) else []
    if dims:
        parts.append(
            f"restated over the original diagrams with {', '.join(dims)} free "
            "(main_diagrams_original)"
        )
    return "; ".join(parts)


def _lean_shift(
    plain: Theorem, theorem: Theorem, name: str, describe: Callable[[Diagram], str] | None
) -> str | None:
    """The restricted-pair theorem carried to the original diagrams: through :func:`shift` at
    one clause ``n >= c`` or ``n = a*m + c``, through :func:`lift` at several multiplicity
    clauses or clauses ``n = c``, with the corollary over each ``n``, and restated over the
    original diagrams at its clauses ``d = v``; None when the one clause is ``n = m`` or the
    export declines."""
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, shift_corollary
    from archytaszx.semantics.restrict import DIMENSION, EQ, MULTIPLICITY, apply_clause

    subs = [c for c in theorem.domain if c.substitutes]
    if theorem.origin is None or not subs:
        return None
    dims = [c for c in subs if c.kind == DIMENSION and c.form == EQ]
    mults = [c for c in subs if c not in dims]
    if any(c.kind != MULTIPLICITY for c in mults):
        return None
    single = len(mults) == 1 and mults[0].form != EQ
    if single and mults[0].a == 1 and mults[0].c == 0:
        return None
    left0, right0 = theorem.origin
    try:
        mid_l, mid_r = left0, right0
        for c in dims:
            mid_l, mid_r = apply_clause(mid_l, c), apply_clause(mid_r, c)
        if single:
            body = shift(plain, mid_l, mid_r, mults[0])
        elif mults:
            body = lift(plain, mid_l, mid_r, mults)
        else:
            body = _onto(plain, mid_l, mid_r)
        original = (
            ({c.symbol: c.c for c in dims}, [(body.lhs, left0), (body.rhs, right0)])
            if dims
            else None
        )
        source = lean_net.export(body, name, describe, original=original)
        steps = [c for c in mults if c.form != EQ]
        return shift_corollary(source, steps, name) if steps else source
    except (KernelError, lean_net.NetUnsupported, ScalarUnsupported, RestrictUnsupported):
        return None


def _onto(t: Theorem, left: Diagram, right: Diagram) -> Theorem:
    """``t`` with its sides replaced by ``left`` and ``right`` through isomorphisms."""
    body = t
    if not _same(t.lhs, left):
        body = trans(iso(left, t.lhs), body)
    if not _same(t.rhs, right):
        body = trans(body, iso(t.rhs, right))
    return body
