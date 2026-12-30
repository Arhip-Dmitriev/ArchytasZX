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

"""Goal-directed proving: search for a derivation between two diagrams, certify it, check it.

:func:`prove_general` settles a goal in order: an interface that can never agree
(:func:`~archytaszx.semantics.decide.interface_reason`) is ``REFUTED``; when ``refute`` is set,
an oracle counterexample (:func:`~archytaszx.semantics.decide.refute_by_oracle`) is ``REFUTED``
with its Lean refutation (:func:`~archytaszx.semantics.decide.lean_refutation`), else
``NOT_FOUND``;
a :func:`~archytaszx.rewrite.tactics.search` that finds no path is ``NOT_FOUND``; a found path
is certified by :func:`certify_proof` and checked by :func:`check_proof`, giving ``PROVED`` or
``CHECK_FAILED``. A ``PROVED`` outcome whose sides differ at random values
(:mod:`~archytaszx.semantics.decision_check`) becomes ``CHECK_FAILED``.

A :class:`ProofCertificate` holds two ``STEP_SEQUENCE`` certificates: ``forward`` from
``start`` and ``backward`` from ``goal``. :func:`check_proof` checks, stopping at the first
failure: (a) ``start`` and ``goal`` pass validation and each half's initial diagram is
identical, id for id, to its end; (b) each half replays; (c) the two replayed diagrams have
isomorphic :func:`~archytaszx.rewrite.normal_form.comparison_view`; (d) the oracle finds no
counterexample between ``start`` and ``goal``. Zero evaluated samples passes (d), noted in its
reason.

:func:`prove_general` raises :class:`ProveGrammarError` when ``start`` or ``goal`` fails
validation.
A ``PROVED`` outcome whose steps recorded ``DEFERRED`` dimension constraints is conditional on
them; they are listed in :attr:`ProofOutcome.assumptions`.

When search finds no path and a multiplicity is free, :func:`prove_general` tries an
:class:`InductionProof`: the base case at 0 is proved the same way; for the step, one side's
peeled successor at ``k + 1`` is searched until a union of its regions is that side at ``k``,
the hypothesis replaces it by the other side at ``k``, and the result is proved against the
other side's peeled successor. :func:`check_proof` rebuilds and re-checks every piece.

Mixed operands (a discard on either side). :func:`prove_general` first searches with the discard
rules added (:func:`~archytaszx.rewrite.tactics.mixed_moves`) and returns a
:class:`MixedCertificate` of kind ``NATIVE`` holding the checked single-sheet proof. Otherwise,
and in :func:`prove_exhaustive_general`, it proves the doubled diagrams of both sides with the pure
machinery and returns a :class:`MixedCertificate` of kind ``DOUBLED`` in
:attr:`ProofOutcome.mixed`: both mixed diagrams, their doubled diagrams with the origin of
every node, and the inner pure proof, which is also
:attr:`ProofOutcome.certificate` or :attr:`ProofOutcome.induction`. :func:`check_mixed`
re-doubles both sides, requires them identical id for id to the stored doubled diagrams, and
checks the inner proof.

:func:`prove` and :func:`prove_exhaustive` join these with the outcome at the sizes the sides are
written with (:mod:`~archytaszx.semantics.as_written`).
"""

from __future__ import annotations

import enum
import functools
import inspect
import itertools
import threading
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import TYPE_CHECKING, Any, ParamSpec, TypeVar, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import DimensionError
from archytaszx.algebra.phase import PhaseError
from archytaszx.algebra.scalar import Scalar, ScalarError
from archytaszx.diagram.bangbox import (
    BangBoxError,
    Mult,
    free_mult_symbols,
    index_owners,
    instantiate_symbol,
    offset_index,
    peel_one,
    peel_owners,
    peels_first,
    substitute_count,
)
from archytaszx.diagram.compare import isomorphic
from archytaszx.diagram.generators import GeneratorError
from archytaszx.diagram.graph import Diagram, GraphError, NodeId
from archytaszx.diagram.mixed import Origin, double_with_origin, is_pure
from archytaszx.diagram.validate import ValidateError, require_one_role, undoubled, validate
from archytaszx.memory import memory_errors
from archytaszx.rewrite.cache import RewriteCache
from archytaszx.rewrite.exhaustive import (
    ExhaustedError,
    LayerReport,
    algebraic_search,
    exhaustive_search,
)
from archytaszx.rewrite.normal_form import algebraic_view, comparison_view, views_isomorphic
from archytaszx.rewrite.rule import DimensionConstraint, RewriteError, assumed
from archytaszx.rewrite.tactics import (
    DEFAULT_SEARCH_LIMITS,
    ProofPath,
    SearchLimits,
    SearchResult,
    Tactic,
    search,
    search_for,
)
from archytaszx.semantics.certificate import (
    Certificate,
    CertificateError,
    DerivationKind,
    ReplayResult,
    certify,
    compare_structure,
    replay,
)
from archytaszx.semantics.check import DEFAULT_TOLERANCE, CheckAssignmentValue, ComparisonResult
from archytaszx.semantics.contract_numeric import DEFAULT_MAX_ELEMENTS
from archytaszx.semantics.decide import (
    OracleRefutation,
    interface_reason,
    lean_refutation,
    oracle_summary,
    refute_by_oracle,
)
from archytaszx.semantics.induction import (
    InductionError,
    _all_free_symbols,
    _bare,
    _extract,
    find_hypothesis_region,
    rename_multiplicity,
    replace_region,
)

_CHECK_ERRORS: tuple[type[Exception], ...] = (
    BangBoxError,
    CertificateError,
    DimensionError,
    GeneratorError,
    GraphError,
    PhaseError,
    RewriteError,
    ScalarError,
    ValidateError,
)
_INDUCTION_ERRORS: tuple[type[Exception], ...] = (*_CHECK_ERRORS, InductionError)


if TYPE_CHECKING:
    from archytaszx.semantics.as_written import Written
    from archytaszx.semantics.decide import Decision
    from archytaszx.semantics.restrict import Restriction
    from archytaszx.semantics.undecided import Asked

P = ParamSpec("P")


class ProveError(Exception):
    """Base class for all errors raised by this module."""


class ProveGrammarError(ProveError):
    """A request is malformed: a wrong argument type or an out-of-range bound."""


class ProofStatus(enum.Enum):
    """What :func:`prove` established."""

    PROVED = "proved"
    REFUTED = "refuted"
    NOT_FOUND = "not_found"
    CHECK_FAILED = "check_failed"


def _assumed(certificates: Sequence[Certificate]) -> tuple[DimensionConstraint, ...]:
    """Every assumed dimension equation of ``certificates``' steps, by :func:`assumed`."""
    return assumed(
        c
        for certificate in certificates
        for step in certificate.steps
        for c in step.dimension_constraints
    )


@dataclass(frozen=True, slots=True, eq=False)
class ProofCertificate:
    """A found derivation as two step-sequence certificates: from ``start`` and from ``goal``."""

    start: Diagram
    goal: Diagram
    forward: Certificate
    backward: Certificate
    moves: tuple[str, ...]
    backward_moves: tuple[str, ...]

    def __post_init__(self) -> None:
        """Validate every field's type, in declaration order."""
        for name in ("start", "goal"):
            if not isinstance(getattr(self, name), Diagram):
                raise ProveGrammarError(f"ProofCertificate.{name} must be a Diagram")
        for name in ("forward", "backward"):
            value = getattr(self, name)
            if not isinstance(value, Certificate):
                raise ProveGrammarError(f"ProofCertificate.{name} must be a Certificate")
            if value.derivation.kind is not DerivationKind.STEP_SEQUENCE:
                raise ProveGrammarError(f"ProofCertificate.{name} must be a step sequence")
        for name in ("moves", "backward_moves"):
            value = getattr(self, name)
            if not isinstance(value, tuple) or not all(isinstance(m, str) for m in value):
                raise ProveGrammarError(f"ProofCertificate.{name} must be a tuple of str")

    @property
    def assumptions(self) -> tuple[DimensionConstraint, ...]:
        """Every ``DEFERRED`` dimension constraint of both halves, deduplicated in order."""
        return _assumed((self.forward, self.backward))

    @property
    def length(self) -> int:
        """The total number of steps in both halves."""
        return len(self.forward.steps) + len(self.backward.steps)


class InductionSide(enum.Enum):
    """Which side's successor the induction hypothesis rewrote."""

    START = "start"
    GOAL = "goal"


@dataclass(frozen=True, slots=True, eq=False)
class InductionProof:
    """``start == goal`` for every value of ``index`` from 0: ``base`` at 0; ``expose`` from
    ``side``'s peeled successor to a diagram whose ``region`` is that side at ``step_symbol``;
    ``step`` from that region replaced by the other side to the other peeled successor."""

    start: Diagram
    goal: Diagram
    index: str
    step_symbol: str
    base: ProofCertificate | InductionProof
    side: InductionSide
    expose: Certificate
    region: frozenset[NodeId]
    step: ProofCertificate | InductionProof

    @property
    def assumptions(self) -> tuple[DimensionConstraint, ...]:
        """Every assumed dimension equation of every piece, by :func:`assumed`."""
        return assumed((*self.base.assumptions, *_assumed((self.expose,)), *self.step.assumptions))

    @property
    def length(self) -> int:
        """The total number of rewrite steps in every piece."""
        return self.base.length + len(self.expose.steps) + self.step.length


Proof = ProofCertificate | InductionProof


def _with_scalar_index(diagram: Diagram, index: str, value: Mult) -> Diagram:
    """``diagram`` with ``index`` replaced by ``value`` in its scalar too."""
    if index not in diagram.scalar.free_symbols:
        return diagram
    working = diagram.copy()
    working.set_scalar(diagram.scalar.substitute({index: Scalar(value.to_sympy())}))
    return working


def induction_base(diagram: Diagram, index: str) -> Diagram:
    """``diagram`` with the multiplicity ``index`` at 0 in boxes, scalar, copy scalars, phases
    and leg dimensions."""
    if index in free_mult_symbols(diagram):
        return instantiate_symbol(diagram, index, 0)
    return substitute_count(diagram, index, 0)


def induction_hypothesis(diagram: Diagram, index: str, step_symbol: str) -> Diagram:
    """``diagram`` with ``index`` renamed to ``step_symbol``, scalar included."""
    renamed = rename_multiplicity(diagram, index, Mult(step_symbol))
    return _with_scalar_index(renamed, index, Mult(step_symbol))


def induction_renamed(diagram: Diagram, index: str, step_symbol: str) -> Diagram:
    """``diagram`` at ``step_symbol + 1``, unpeeled, scalar included."""
    value = Mult(step_symbol) + 1
    return _with_scalar_index(rename_multiplicity(diagram, index, value), index, value)


def induction_successor(diagram: Diagram, index: str, step_symbol: str) -> Diagram | None:
    """``diagram`` at ``step_symbol + 1`` with one copy peeled off its one box carrying the
    index, unpeeled when that box's multiplicity has no positive constant term (``b^(k + 1)``)
    and it is no tree box; with several such boxes (:func:`index_owners`), none nested in
    another and each with a positive constant term, one copy peeled off each
    (:func:`peel_owners`), when only some have one, off those; unpeeled when no box carries
    it; else None."""
    value = Mult(step_symbol) + 1
    renamed = _with_scalar_index(rename_multiplicity(diagram, index, value), index, value)
    owners = index_owners(renamed, step_symbol)
    if not owners:
        return renamed
    peelable = []
    for owner in owners:
        box = renamed.bang_boxes[owner]
        constant = sp.expand(box.multiplicity.to_sympy()).as_coeff_Add()[0]
        peelable.append(box.is_tree or (constant.is_Integer and constant >= 1))
    if len(owners) == 1:
        return peel_one(renamed, owners[0]).diagram if peelable[0] else renamed
    if not all(peelable):
        if not any(peelable) or any(renamed.bang_boxes[o].is_tree for o in owners):
            return None
        try:
            return peel_owners(renamed, step_symbol, partial=True).diagram
        except BangBoxError:
            return None
    try:
        return peel_owners(renamed, step_symbol).diagram
    except BangBoxError:
        return None


def peels_shifted(diagram: Diagram, index: str) -> bool:
    """Whether a box of :func:`index_owners` peels its first copy and reads a copy index."""
    boxes = [diagram.bang_boxes[b] for b in index_owners(diagram, index)]
    if len(boxes) == 1:
        return boxes[0].index is not None and peels_first(boxes[0])
    return any(box.index is not None and peels_first(box) for box in boxes)


def induction_offset(diagram: Diagram, index: str, by: sp.Expr) -> Diagram:
    """``diagram`` with the one box carrying ``index`` reading its copy index as
    ``copy index + by``, ``diagram`` itself when that box reads none; with several boxes
    (:func:`index_owners`), each that peels its first copy and reads an index so shifted."""
    owners = index_owners(diagram, index)
    if not owners:
        raise InductionError(f"no box carries {index!r}")
    if len(owners) == 1:
        if diagram.bang_boxes[owners[0]].index is None:
            return diagram
        return offset_index(diagram, owners[0], by)
    out = diagram
    for owner in owners:
        box = diagram.bang_boxes[owner]
        if box.index is not None and peels_first(box):
            out = offset_index(out, owner, by)
    return out


def offset_symbol(*diagrams: Diagram) -> sp.Symbol:
    """A natural-number symbol named in none of ``diagrams``."""
    taken: set[str] = set()
    for d in diagrams:
        taken |= _all_free_symbols(d)
        for box in d.bang_boxes.values():
            if box.index is not None:
                taken.add(box.index)
    name, suffix = "s", 0
    while name in taken:
        suffix += 1
        name = f"s{suffix}"
    return sp.Symbol(name, integer=True, nonnegative=True)


def _step_symbol(start: Diagram, goal: Diagram, index: str) -> str:
    """A multiplicity name free in neither diagram."""
    taken = free_mult_symbols(start) | free_mult_symbols(goal)
    taken |= start.scalar.free_symbols | goal.scalar.free_symbols
    name, suffix = "k", 0
    while name in taken or name == index:
        suffix += 1
        name = f"k{suffix}"
    return name


def certify_proof(path: ProofPath) -> ProofCertificate:
    """Certify ``path``'s forward results from its start and backward results from its goal."""
    if not isinstance(path, ProofPath):
        raise ProveGrammarError(f"path must be a ProofPath, got {type(path).__name__}")
    return ProofCertificate(
        start=path.start,
        goal=path.goal,
        forward=certify(path.start, path.forward_results, label="forward"),
        backward=certify(path.goal, path.backward_results, label="backward"),
        moves=path.moves,
        backward_moves=path.backward_moves,
    )


@dataclass(frozen=True, slots=True, eq=False)
class ProofCheck:
    """The outcome of :func:`check_proof`: a verdict, the first failure or a summary, and the
    evidence gathered up to it."""

    verified: bool
    reason: str
    forward_replay: ReplayResult | None
    backward_replay: ReplayResult | None
    meet_isomorphic: bool
    samples_checked: int
    counterexample: Mapping[str, CheckAssignmentValue] | None
    comparison: ComparisonResult | None


@dataclass(frozen=True, slots=True, eq=False)
class _DeferredOracle(OracleRefutation):
    """An oracle run with its deferred large samples."""

    deferred: tuple[Mapping[str, CheckAssignmentValue], ...] = ()


def _run_deferred(
    oracle: OracleRefutation,
    left: Diagram,
    right: Diagram,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> OracleRefutation:
    """``oracle``, or its deferred samples run when it evaluated none."""
    if isinstance(oracle, _DeferredOracle) and not oracle.evaluated and oracle.deferred:
        return refute_by_oracle(
            left,
            right,
            samples=oracle.deferred,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
        )
    return oracle


CERTIFY_SAMPLE_ELEMENTS = 2**20
"""The largest planned sample size certification's oracle evaluates before every smaller one."""


def _certify_oracle(
    left: Diagram,
    right: Diagram,
    *,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
    defer: bool = False,
) -> OracleRefutation:
    """:func:`refute_by_oracle` with samples planned above :data:`CERTIFY_SAMPLE_ELEMENTS`
    deferred: they run only when no smaller sample evaluates, or, with ``defer``, not at all,
    kept on the result for :func:`_run_deferred`."""
    from archytaszx.semantics.decide import _family, _planned_size, sample_grid

    family_l, family_r = _family(left), _family(right)
    candidates = tuple(samples) if samples is not None else sample_grid(family_l, family_r)
    sizes = [_planned_size(family_l, family_r, c) for c in candidates]
    large = [c for c, n in zip(candidates, sizes, strict=True) if n > CERTIFY_SAMPLE_ELEMENTS]
    if not large:
        return refute_by_oracle(
            left,
            right,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
        )
    small = [c for c, n in zip(candidates, sizes, strict=True) if n <= CERTIFY_SAMPLE_ELEMENTS]
    first = refute_by_oracle(
        left,
        right,
        samples=small,
        max_samples=max_samples,
        tolerance=tolerance,
        max_elements=max_elements,
    )
    if first.counterexample is not None or first.evaluated or defer:
        deferred = tuple(
            f"{dict(c)!r}: deferred (planned {n:g} elements, over {CERTIFY_SAMPLE_ELEMENTS})"
            for c, n in zip(candidates, sizes, strict=True)
            if n > CERTIFY_SAMPLE_ELEMENTS
        )
        return _DeferredOracle(
            first.evaluated,
            first.counterexample,
            first.comparison,
            (*first.refusals, *deferred),
            tuple(large),
        )
    return refute_by_oracle(
        left,
        right,
        samples=large,
        max_samples=max_samples,
        tolerance=tolerance,
        max_elements=max_elements,
    )


def _check_oracle_args(
    samples: object, max_samples: object, tolerance: object, max_elements: object
) -> None:
    """Raise ProveGrammarError on a malformed oracle argument."""
    if samples is not None and (
        isinstance(samples, (str, bytes))
        or not isinstance(samples, Sequence)
        or not all(isinstance(sample, Mapping) for sample in samples)
    ):
        raise ProveGrammarError("samples must be None or a Sequence of Mapping")
    for name, value, low in (("max_samples", max_samples, 0), ("max_elements", max_elements, 1)):
        if isinstance(value, bool) or not isinstance(value, int) or value < low:
            raise ProveGrammarError(f"{name} must be an int >= {low}, got {value!r}")
    if isinstance(tolerance, bool) or not isinstance(tolerance, (int, float)) or not tolerance >= 0:
        raise ProveGrammarError(f"tolerance must be a non-negative float, got {tolerance!r}")


def _invalid_reason(diagram: Diagram) -> str | None:
    """Why ``diagram`` fails validation, or None when it has no hard-failure issue."""
    errors = validate(diagram).errors
    if not errors:
        return None
    return f"fails validation: {'; '.join(issue.message for issue in errors)}"


def _check(
    certificate: ProofCertificate,
    rediscover: bool,
    oracle: OracleRefutation | None,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> ProofCheck:
    """:func:`check_proof` on validated arguments, reusing ``oracle`` for (d) when given."""
    replays: list[ReplayResult] = []

    def failed(reason: str, meet: bool = False) -> ProofCheck:
        forward = replays[0] if replays else None
        backward = replays[1] if len(replays) > 1 else None
        return ProofCheck(False, reason, forward, backward, meet, 0, None, None)

    for which, diagram in (("start", certificate.start), ("goal", certificate.goal)):
        invalid = _invalid_reason(diagram)
        if invalid is not None:
            return failed(f"{which} {invalid}")
    for label, half, end in (
        ("forward", certificate.forward, certificate.start),
        ("backward", certificate.backward, certificate.goal),
    ):
        structural = compare_structure(half.initial, end)
        if not structural.identical:
            which = "start" if label == "forward" else "goal"
            return failed(f"the {label} half does not begin at {which}: {structural.reason}")
    for label, half in (("forward", certificate.forward), ("backward", certificate.backward)):
        try:
            replayed = replay(half, rediscover=rediscover)
        except _CHECK_ERRORS as exc:
            return failed(f"the {label} half's replay raised {type(exc).__name__}: {exc}")
        replays.append(replayed)
        if not replayed.reproduced:
            return failed(f"the {label} half did not replay: {replayed.reason}")
    try:
        meet = views_isomorphic(
            comparison_view(replays[0].diagram), comparison_view(replays[1].diagram)
        )
    except _CHECK_ERRORS as exc:
        return failed(f"comparing the meet raised {type(exc).__name__}: {exc}")
    if not meet:
        try:
            meet = views_isomorphic(
                algebraic_view(replays[0].diagram), algebraic_view(replays[1].diagram)
            )
        except (*_CHECK_ERRORS, ValueError, ArithmeticError):  # type: ignore[misc]
            meet = False
    if not meet:
        return failed("the two halves end on diagrams with different comparison views")
    if oracle is None:
        oracle = _certify_oracle(
            certificate.start,
            certificate.goal,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
        )
    oracle = _run_deferred(
        oracle, certificate.start, certificate.goal, max_samples, tolerance, max_elements
    )
    checked = len(oracle.evaluated)
    if oracle.counterexample is not None:
        detail = oracle.comparison.reason if oracle.comparison is not None else ""
        return ProofCheck(
            False,
            f"oracle mismatch at {dict(oracle.counterexample)!r}: {detail}",
            replays[0],
            replays[1],
            True,
            checked,
            oracle.counterexample,
            oracle.comparison,
        )
    sampled = oracle_summary(checked, oracle.refusals)
    return ProofCheck(
        True,
        f"both halves replay and meet; {sampled}",
        replays[0],
        replays[1],
        True,
        checked,
        None,
        None,
    )


def _crosses(diagram: Diagram, region: frozenset[NodeId]) -> bool:
    """Whether a wire joins ``region`` to a node outside it."""
    return any((w.a.node_id in region) != (w.b.node_id in region) for w in diagram.wires)


def _check_piece(
    proof: Proof,
    rediscover: bool,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> str | None:
    """Why ``proof`` fails its check, or None when it passes."""
    if isinstance(proof, ProofCertificate):
        check = _check(proof, rediscover, None, samples, max_samples, tolerance, max_elements)
        return None if check.verified else check.reason
    return _check_induction(proof, rediscover, samples, max_samples, tolerance, max_elements)


def _check_induction(
    proof: InductionProof,
    rediscover: bool,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> str | None:
    """Why the induction ``proof`` fails, or None; every diagram is rebuilt from its two sides."""
    args = (rediscover, samples, max_samples, tolerance, max_elements)
    for which, diagram in (("start", proof.start), ("goal", proof.goal)):
        invalid = _invalid_reason(diagram)
        if invalid is not None:
            return f"{which} {invalid}"
    index, k = proof.index, proof.step_symbol
    live = free_mult_symbols(proof.start) | free_mult_symbols(proof.goal)
    if index not in live or k in live:
        return f"{index!r} is not a free multiplicity or {k!r} is not fresh"
    try:
        base_start = induction_base(proof.start, index)
        base_goal = induction_base(proof.goal, index)
        if not (
            compare_structure(proof.base.start, base_start).identical
            and compare_structure(proof.base.goal, base_goal).identical
        ):
            return "the base case is not the two sides at multiplicity 0"
        failure = _check_piece(proof.base, *args)
        if failure is not None:
            return f"the base case fails: {failure}"
        own, other = (
            (proof.start, proof.goal)
            if proof.side is InductionSide.START
            else (proof.goal, proof.start)
        )
        peeled = induction_successor(own, index, k)
        other_peeled = induction_successor(other, index, k)
        if peeled is None or other_peeled is None:
            return "a successor has no single box to peel"
        if not compare_structure(proof.expose.initial, peeled).identical:
            return "the exposing derivation does not begin at the peeled successor"
        replayed = replay(proof.expose, rediscover=rediscover)
        if not replayed.reproduced:
            return f"the exposing derivation did not replay: {replayed.reason}"
        exposed = replayed.diagram
        hypothesis = induction_hypothesis(own, index, k)
        if not proof.region <= frozenset(exposed.nodes) or _crosses(exposed, proof.region):
            return "the hypothesis region is not a closed part of the exposed diagram"
        region_diagram = _bare(_extract(exposed, proof.region, with_boxes=True))
        if not isomorphic(region_diagram, _bare(hypothesis), symmetric_legs=True):
            return "the hypothesis region is not the hypothesis diagram"
        replaced = replace_region(
            exposed, proof.region, hypothesis, induction_hypothesis(other, index, k)
        )
        if not (
            compare_structure(proof.step.start, replaced).identical
            and compare_structure(proof.step.goal, other_peeled).identical
        ):
            return "the step does not run from the rewritten successor to the other side's"
        failure = _check_piece(proof.step, *args)
        if failure is not None:
            return f"the step fails: {failure}"
    except _INDUCTION_ERRORS as exc:
        return f"rebuilding the induction raised {type(exc).__name__}: {exc}"
    return None


def check_proof(
    certificate: Proof,
    *,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
    rediscover: bool = True,
) -> ProofCheck:
    """Check ``certificate`` by the module docstring's steps (a) to (d); an
    :class:`InductionProof` piece by piece, then the oracle on its two sides."""
    if not isinstance(certificate, (ProofCertificate, InductionProof)):
        raise ProveGrammarError(
            f"certificate must be a ProofCertificate or InductionProof, got "
            f"{type(certificate).__name__}"
        )
    _check_oracle_args(samples, max_samples, tolerance, max_elements)
    if not isinstance(rediscover, bool):
        raise ProveGrammarError(f"rediscover must be a bool, got {rediscover!r}")
    options = (rediscover, None, samples, max_samples, tolerance, max_elements)
    if isinstance(certificate, InductionProof):
        return _values_held(certificate, _check_whole_induction(certificate, *options))
    return _values_held(certificate, _check(certificate, *options))


def _values_held(certificate: Proof, check: ProofCheck) -> ProofCheck:
    """``check``, not verified when the two ends differ at random values."""
    from archytaszx.semantics import decision_check

    if not check.verified or not decision_check.ENABLED.get():
        return check
    found = decision_check.claim_check(
        certificate.start, certificate.goal, (), certificate.assumptions
    )
    if found.status != "mismatch":
        return check
    return replace(check, verified=False, reason=f"{check.reason}; value check, {found.text()}")


def _check_whole_induction(
    proof: InductionProof,
    rediscover: bool,
    oracle: OracleRefutation | None,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> ProofCheck:
    """:func:`check_proof` of an induction proof, reusing ``oracle`` when given."""
    failure = _check_induction(proof, rediscover, samples, max_samples, tolerance, max_elements)
    if failure is not None:
        return ProofCheck(False, failure, None, None, False, 0, None, None)
    if oracle is None:
        oracle = _certify_oracle(
            proof.start,
            proof.goal,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
        )
    oracle = _run_deferred(oracle, proof.start, proof.goal, max_samples, tolerance, max_elements)
    checked = len(oracle.evaluated)
    if oracle.counterexample is not None:
        detail = oracle.comparison.reason if oracle.comparison is not None else ""
        return ProofCheck(
            False,
            f"oracle mismatch at {dict(oracle.counterexample)!r}: {detail}",
            None,
            None,
            True,
            checked,
            oracle.counterexample,
            oracle.comparison,
        )
    return ProofCheck(
        True,
        f"base and step check by replay and the hypothesis; "
        f"{oracle_summary(checked, oracle.refusals)}",
        None,
        None,
        True,
        checked,
        None,
        None,
    )


class MixedKind(enum.Enum):
    """How a :class:`MixedCertificate` proves its mixed equality."""

    DOUBLED = "doubled"
    NATIVE = "native"


@dataclass(frozen=True, slots=True, eq=False)
class MixedCertificate:
    """A proof that two mixed diagrams are equal.

    ``DOUBLED``: ``inner`` proves ``start_doubled`` equal to ``goal_doubled``, the doubled
    diagrams of ``start`` and ``goal``, whose nodes map back to them through the origins.
    ``NATIVE``: ``inner`` is a proof between ``start`` and ``goal`` themselves.
    """

    kind: MixedKind
    start: Diagram
    goal: Diagram
    inner: ProofCertificate | InductionProof
    start_doubled: Diagram | None = None
    goal_doubled: Diagram | None = None
    start_origin: Mapping[NodeId, Origin] | None = None
    goal_origin: Mapping[NodeId, Origin] | None = None

    def __post_init__(self) -> None:
        """Validate the kind, the diagrams and the inner proof."""
        if not isinstance(self.kind, MixedKind):
            raise ProveGrammarError(f"kind must be a MixedKind, got {self.kind!r}")
        if not isinstance(self.inner, (ProofCertificate, InductionProof)):
            raise ProveGrammarError("inner must be a ProofCertificate or InductionProof")
        doubled = (self.start_doubled, self.goal_doubled)
        if self.kind is MixedKind.DOUBLED and not all(isinstance(d, Diagram) for d in doubled):
            raise ProveGrammarError("a DOUBLED certificate needs both doubled diagrams")

    @property
    def length(self) -> int:
        """The number of steps of the inner proof."""
        return self.inner.length


def check_mixed(
    certificate: MixedCertificate,
    *,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
) -> ProofCheck:
    """Check ``certificate``: re-double both sides against the stored doubled diagrams, then
    :func:`check_proof` the inner proof."""
    if not isinstance(certificate, MixedCertificate):
        raise ProveGrammarError(
            f"certificate must be a MixedCertificate, got {type(certificate).__name__}"
        )
    if certificate.kind is MixedKind.DOUBLED:
        for side, stored in (
            (certificate.start, certificate.start_doubled),
            (certificate.goal, certificate.goal_doubled),
        ):
            assert stored is not None
            redone = double_with_origin(side).diagram
            same = compare_structure(redone, stored)
            if not same.identical:
                return ProofCheck(
                    False,
                    f"re-doubling differs from the stored diagram: {same.reason}",
                    None,
                    None,
                    False,
                    0,
                    None,
                    None,
                )
    inner = check_proof(
        certificate.inner,
        samples=samples,
        max_samples=max_samples,
        tolerance=tolerance,
        max_elements=max_elements,
    )
    if not inner.verified:
        return inner
    return replace(inner, reason=f"{certificate.kind.value}: {inner.reason}")


def _native_outcome(
    start: Diagram,
    goal: Diagram,
    moves: Sequence[Tactic] | None,
    limits: SearchLimits,
    bidirectional: bool,
    cache: RewriteCache | None,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    tolerance: float,
    max_elements: int,
) -> ProofOutcome | None:
    """A ``NATIVE`` proof of two mixed diagrams by search with the discard rules, checked;
    None when the interface differs, search finds no path or the check fails."""
    from archytaszx.rewrite.tactics import mixed_moves

    if interface_reason(start, goal) is not None:
        return None
    found = search(
        start,
        goal,
        moves=mixed_moves() if moves is None else moves,
        limits=limits,
        bidirectional=bidirectional,
        cache=cache,
    )
    if found.path is None:
        return None
    certificate = certify_proof(found.path)
    check = _check(certificate, True, None, samples, max_samples, tolerance, max_elements)
    if not check.verified:
        return None
    mixed = MixedCertificate(MixedKind.NATIVE, start, goal, certificate)
    return ProofOutcome(
        ProofStatus.PROVED,
        f"native: proved in {certificate.length} step(s), {len(certificate.forward.steps)} "
        f"forward and {len(certificate.backward.steps)} backward; {check.reason}",
        certificate=certificate,
        check=check,
        search=found,
        assumptions=certificate.assumptions,
        mixed=mixed,
    )


def _doubled_outcome(
    start: Diagram, goal: Diagram, prover: Callable[[Diagram, Diagram], ProofOutcome]
) -> ProofOutcome:
    """``prover`` on the doubled diagrams of ``start`` and ``goal``, wrapped as ``DOUBLED``."""
    left = double_with_origin(start)
    right = double_with_origin(goal)
    outcome = prover(left.diagram, right.diagram)
    inner = outcome.certificate if outcome.certificate is not None else outcome.induction
    mixed = (
        None
        if inner is None or outcome.status is not ProofStatus.PROVED
        else MixedCertificate(
            MixedKind.DOUBLED,
            start,
            goal,
            inner,
            left.diagram,
            right.diagram,
            left.origin,
            right.origin,
        )
    )
    return replace(outcome, reason=f"doubled: {outcome.reason}", mixed=mixed)


@dataclass(frozen=True, slots=True, eq=False)
class ProofOutcome:
    """A :func:`prove` verdict, its reason, and the evidence behind it; a restricted proof
    carries its ``restriction``, the unrestricted ``family`` outcome, ``family_holds`` when that
    outcome proved the claim, the ``restricted_pair`` it proved otherwise and the counterexample
    in the original symbols; ``refutation`` is the Lean refutation source of an oracle
    ``REFUTED``; ``instances`` holds, for a restriction with finitely many values, each
    instance's label and outcome (one certificate per instance)."""

    status: ProofStatus
    reason: str
    certificate: ProofCertificate | None = None
    check: ProofCheck | None = None
    search: SearchResult | None = None
    counterexample: Mapping[str, CheckAssignmentValue] | None = None
    assumptions: tuple[DimensionConstraint, ...] = ()
    induction: InductionProof | None = None
    mixed: MixedCertificate | None = None
    restriction: Restriction | None = None
    family: ProofOutcome | None = None
    family_holds: bool = False
    restricted_pair: tuple[Diagram, Diagram] | None = None
    counterexample_original: Mapping[str, CheckAssignmentValue] | None = None
    refutation: str | None = None
    instances: tuple[tuple[str, ProofOutcome], ...] = ()
    general: ProofOutcome | None = None
    """The outcome of the general forms, when this one is about the written sizes."""
    written: Written | None = None
    """The written sizes this outcome is about, None for the general forms."""
    decision: Decision | None = None
    """The decision behind an outcome at the written sizes that no search settled."""
    sizes: tuple[tuple[Restriction, ProofOutcome], ...] = ()
    """The sizes of a mixed proof at which neither side has a discard, each with the proof of
    the pair at that size."""
    asked: Asked | None = field(default=None, repr=False, compare=False)
    """The pair and restriction a NOT_FOUND is about."""

    @property
    def why(self) -> str:
        """For a NOT_FOUND: the class of the pair, whether a complete method exists for it and
        what to fix; else empty."""
        from archytaszx.semantics import undecided

        return undecided.of_proof(self)

    def __post_init__(self) -> None:
        """Validate every field's type, in declaration order."""
        if not isinstance(self.status, ProofStatus):
            raise ProveGrammarError(f"status must be a ProofStatus, got {self.status!r}")
        if not isinstance(self.reason, str):
            raise ProveGrammarError(f"reason must be a str, got {type(self.reason).__name__}")
        for name, kind in (
            ("certificate", ProofCertificate),
            ("check", ProofCheck),
            ("search", SearchResult),
        ):
            value = getattr(self, name)
            if value is not None and not isinstance(value, kind):
                raise ProveGrammarError(f"{name} must be a {kind.__name__} or None")
        if self.counterexample is not None and not isinstance(self.counterexample, Mapping):
            raise ProveGrammarError("counterexample must be a Mapping or None")
        if not isinstance(self.assumptions, tuple) or not all(
            isinstance(item, DimensionConstraint) for item in self.assumptions
        ):
            raise ProveGrammarError("assumptions must be a tuple of DimensionConstraint")
        if self.induction is not None and not isinstance(self.induction, InductionProof):
            raise ProveGrammarError("induction must be an InductionProof or None")

    @property
    def proved(self) -> bool:
        """True when the status is PROVED."""
        return self.status is ProofStatus.PROVED


def _settle_sizes(
    outcome: ProofOutcome,
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    run: Callable[..., ProofOutcome],
) -> ProofOutcome:
    """The mixed ``outcome`` joined with ``run`` on the pair at each size of ``restriction``
    where neither side has a discard: REFUTED when one of them is, no PROVED when one is not
    proved or the sizes are not found."""
    from archytaszx.semantics.decide import _family
    from archytaszx.semantics.discard_sizes import size_restrictions

    if outcome.status is ProofStatus.REFUTED:
        return outcome
    sides = _family(left), _family(right)
    sizes = size_restrictions(left, right, restriction)
    if sizes is None:
        return _unsettled(outcome, left, right, "the sizes without a discard are not determined")
    held: list[tuple[Restriction, ProofOutcome]] = []
    for size in sizes:
        one = _pair_only(*sides, size, run, None)
        where = f"at {size.text()}, where neither side has a discard"
        if one.status is ProofStatus.REFUTED:
            point = one.counterexample_original or {c.symbol: c.c for c in size.clauses}
            return replace(
                one,
                reason=f"{where}: {one.reason}",
                restriction=restriction,
                restricted_pair=None,
                counterexample=point,
                counterexample_original=None if restriction is None else point,
            )
        if not one.proved:
            return _unsettled(outcome, left, right, f"{where}: {one.reason}")
        held.append((size, one))
    if not outcome.proved or not held:
        return outcome
    settled = "; ".join(size.text() for size, _one in held)
    return replace(
        outcome,
        reason=f"{outcome.reason}; without a discard, proved as diagrams at {settled}",
        sizes=tuple(held),
    )


def _unsettled(outcome: ProofOutcome, start: Diagram, goal: Diagram, why: str) -> ProofOutcome:
    """``outcome``, NOT_FOUND with ``why`` in its text when it was PROVED."""
    from archytaszx.semantics.undecided import CHANNELS, Asked

    if not outcome.proved:
        return outcome
    asked = Asked(start, goal, said=CHANNELS)
    return ProofOutcome(
        ProofStatus.NOT_FOUND,
        f"proved as channels ({outcome.reason}); not proved {why}",
        search=outcome.search,
        restriction=outcome.restriction,
        asked=asked,
    )


def restricted_outcome(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str],
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    family_first: bool = True,
) -> ProofOutcome:
    """:func:`_restricted_steps`, a mixed pair's joined with its sizes without a discard
    (:func:`_settle_sizes`); on the restricted pair alone when that has none."""

    def steps(first: bool) -> ProofOutcome:
        return _restricted_steps(left, right, restrict, run, samples, first)

    return _sized(left, right, restrict, run, family_first, steps)


def _sized(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str],
    run: Callable[..., ProofOutcome],
    family_first: bool,
    steps: Callable[[bool], ProofOutcome],
) -> ProofOutcome:
    """``steps`` with ``family_first``, joined with the sizes without a discard of a mixed pair
    under ``restrict``."""
    from archytaszx.semantics.decide import DecideGrammarError
    from archytaszx.semantics.discard_sizes import size_restrictions
    from archytaszx.semantics.restrict import parse_restriction, validate

    if is_pure(left) and is_pure(right):
        return steps(family_first)
    try:
        restriction = validate(parse_restriction(restrict), left, right)
        sizes = size_restrictions(left, right, restriction)
    except DecideGrammarError as exc:
        raise ProveGrammarError(str(exc)) from exc
    if sizes is not None and not restriction.empty and restriction in sizes:
        return steps(False)
    out = steps(family_first)
    return _settle_sizes(out, left, right, None if restriction.empty else restriction, run)


def _restricted_steps(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str],
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    family_first: bool,
) -> ProofOutcome:
    """The three steps of a restricted proof: ``run`` on the family, kept when it proves the
    claim or refutes it in range; otherwise ``run`` on the restricted pair, ``samples`` read
    over its symbols. ``family_first=False`` runs the restricted pair only."""
    from archytaszx.semantics.decide import DecideGrammarError
    from archytaszx.semantics.restrict import (
        in_domain,
        parse_restriction,
        restricted_samples,
        subst_pair,
        to_original,
        validate,
    )

    if not isinstance(family_first, bool):
        raise ProveGrammarError(f"family_first must be a bool, got {family_first!r}")
    try:
        restriction = validate(parse_restriction(restrict), left, right)
    except DecideGrammarError as exc:
        raise ProveGrammarError(str(exc)) from exc
    if restriction.empty:
        return run(left, right, samples=samples)
    if not family_first:
        if restriction.finite:
            return _by_instances(left, right, restriction, run, samples)
        return _pair_only(left, right, restriction, run, samples)
    family = run(left, right, samples=samples)
    if family.proved:
        return replace(family, restriction=restriction, family=family, family_holds=True)
    point = family.counterexample
    if family.status is ProofStatus.REFUTED and point is not None and in_domain(restriction, point):
        return replace(
            family,
            restriction=restriction,
            family=family,
            counterexample_original=MappingProxyType(dict(point)),
        )
    if restriction.finite:
        return replace(_by_instances(left, right, restriction, run, samples), family=family)
    try:
        pair = subst_pair(left, right, restriction)
    except DecideGrammarError as exc:
        raise ProveGrammarError(str(exc)) from exc
    inner_samples = None if samples is None else restricted_samples(restriction, samples)
    inner = run(*pair, samples=inner_samples)
    original = None
    if inner.counterexample is not None:
        original = MappingProxyType(to_original(restriction, inner.counterexample))
        inner, original = _inside(inner, restriction, original, pair)
    return replace(
        inner,
        restriction=restriction,
        family=family,
        restricted_pair=pair,
        counterexample_original=original,
    )


def _by_instances(
    left: Diagram,
    right: Diagram,
    restriction: Restriction,
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
) -> ProofOutcome:
    """``run`` on each instance of the finite clauses: PROVED when every instance is, carrying
    each instance's outcome; the first REFUTED instance; else NOT_FOUND naming the instances
    left."""
    from archytaszx.semantics.undecided import Asked

    finite = restriction.finite
    done: list[tuple[str, ProofOutcome]] = []
    open_: list[str] = []
    asked: Asked | None = None
    for combo in itertools.product(*(c.values for c in finite)):
        at = {c.symbol: v for c, v in zip(finite, combo, strict=True)}
        label = ", ".join(f"{k} = {v}" for k, v in at.items())
        one = restricted_outcome(
            left, right, restriction.instance_at(at), run, samples, family_first=False
        )
        if one.status is ProofStatus.REFUTED:
            return replace(one, reason=f"instance {label}: {one.reason}", restriction=restriction)
        if one.proved:
            done.append((label, one))
        else:
            open_.append(label)
            asked = asked or Asked(left, right, restriction.instance_at(at))
    if open_ or not done:
        settled = f" (proved at {'; '.join(k for k, _o in done)})" if done else ""
        return ProofOutcome(
            ProofStatus.NOT_FOUND,
            f"instances left unproved: {'; '.join(open_)}{settled}",
            asked=asked,
            restriction=restriction,
            instances=tuple(done),
        )
    return ProofOutcome(
        ProofStatus.PROVED,
        f"every instance proved ({'; '.join(k for k, _o in done)}), one certificate each",
        restriction=restriction,
        instances=tuple(done),
    )


def _pair_only(
    left: Diagram,
    right: Diagram,
    restriction: Restriction,
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    **extra: object,
) -> ProofOutcome:
    """``run`` on the restricted pair alone, the outcome carrying the restriction, no family."""
    from archytaszx.semantics.decide import DecideGrammarError
    from archytaszx.semantics.restrict import restricted_samples, subst_pair, to_original

    try:
        pair = subst_pair(left, right, restriction)
    except DecideGrammarError as exc:
        raise ProveGrammarError(str(exc)) from exc
    inner_samples = None if samples is None else restricted_samples(restriction, samples)
    inner = run(*pair, samples=inner_samples, **extra)
    original = None
    if inner.counterexample is not None:
        original = MappingProxyType(to_original(restriction, inner.counterexample))
        inner, original = _inside(inner, restriction, original, pair)
    return replace(
        inner,
        restriction=restriction,
        family=None,
        family_holds=False,
        restricted_pair=pair,
        counterexample_original=original,
    )


def _inside(
    outcome: ProofOutcome,
    restriction: Restriction,
    original: MappingProxyType[str, CheckAssignmentValue],
    pair: tuple[Diagram, Diagram],
) -> tuple[ProofOutcome, MappingProxyType[str, CheckAssignmentValue]]:
    """``outcome`` and its counterexample in the original symbols; a REFUTED one whose
    counterexample lies outside the restriction's clauses and side conditions takes the first
    sample inside them at which the boundaries of ``pair`` differ, else turns NOT_FOUND."""
    from archytaszx.semantics.boundary import differ_at
    from archytaszx.semantics.decide import sample_grid
    from archytaszx.semantics.restrict import in_domain, to_original

    if outcome.status is not ProofStatus.REFUTED or in_domain(restriction, original):
        return outcome, original
    for point in sample_grid(*pair):
        at = MappingProxyType(to_original(restriction, point))
        if in_domain(restriction, at) and differ_at(*pair, point):
            moved = replace(
                outcome,
                reason=f"the boundaries differ at {dict(at)!r}",
                counterexample=MappingProxyType(dict(point)),
            )
            return moved, at
    return replace(
        outcome,
        status=ProofStatus.NOT_FOUND,
        reason=f"{outcome.reason}; that point lies outside {restriction.text()}",
        counterexample=None,
    ), original


class _Stopped(BaseException):
    """Raised in a layer callback to stop a search another search has made moot."""


def _restricted_exhaustive(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str],
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    on_layer: Callable[[LayerReport], None] | None,
    family_first: bool = True,
) -> ProofOutcome:
    """:func:`_exhaustive_steps`, joined with a mixed pair's sizes as in
    :func:`restricted_outcome`."""

    def steps(first: bool) -> ProofOutcome:
        return _exhaustive_steps(left, right, restrict, run, samples, on_layer, first)

    return _sized(left, right, restrict, run, family_first, steps)


def _exhaustive_steps(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str],
    run: Callable[..., ProofOutcome],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    on_layer: Callable[[LayerReport], None] | None,
    family_first: bool,
) -> ProofOutcome:
    """The restricted exhaustive proof: the family search and the restricted pair's search run
    side by side in two threads, time-sliced; the family's PROVED or in-range REFUTED wins,
    otherwise the restricted pair's outcome, the other search stopped at its next layer.
    ``family_first=False`` runs the restricted pair's search only."""
    from archytaszx.semantics.decide import DecideGrammarError
    from archytaszx.semantics.restrict import (
        in_domain,
        parse_restriction,
        restricted_samples,
        subst_pair,
        to_original,
        validate,
    )

    if not isinstance(family_first, bool):
        raise ProveGrammarError(f"family_first must be a bool, got {family_first!r}")
    try:
        restriction = validate(parse_restriction(restrict), left, right)
        pair = None if restriction.empty else subst_pair(left, right, restriction)
    except DecideGrammarError as exc:
        raise ProveGrammarError(str(exc)) from exc
    if pair is None:
        return run(left, right, samples=samples, on_layer=on_layer)
    if not family_first:
        return _pair_only(left, right, restriction, run, samples, on_layer=on_layer)
    inner_samples = None if samples is None else restricted_samples(restriction, samples)
    done = threading.Condition()
    results: dict[str, ProofOutcome | BaseException] = {}
    stop: set[str] = set()

    def layer(name: str) -> Callable[[LayerReport], None]:
        def report(item: LayerReport) -> None:
            if name in stop:
                raise _Stopped
            if on_layer is not None:
                on_layer(item)

        return report

    def work(name: str, a: Diagram, b: Diagram, pts: object) -> None:
        try:
            out: ProofOutcome | BaseException = run(a, b, samples=pts, on_layer=layer(name))
        except BaseException as exc:  # noqa: BLE001
            out = exc
        with done:
            results[name] = out
            done.notify_all()

    def decisive_family(out: ProofOutcome) -> bool:
        if out.proved:
            return True
        point = out.counterexample
        return (
            out.status is ProofStatus.REFUTED
            and point is not None
            and in_domain(restriction, point)
        )

    threads = [
        threading.Thread(target=work, args=("family", left, right, samples), daemon=True),
        threading.Thread(target=work, args=("pair", *pair, inner_samples), daemon=True),
    ]
    for thread in threads:
        thread.start()
    with done:
        while True:
            fam = results.get("family")
            inner = results.get("pair")
            if isinstance(fam, ProofOutcome) and decisive_family(fam):
                stop.add("pair")
                break
            if isinstance(inner, ProofOutcome) and (
                "family" in results or inner.proved or inner.status is ProofStatus.REFUTED
            ):
                stop.add("family")
                break
            if isinstance(inner, BaseException) and not isinstance(inner, _Stopped):
                stop.add("family")
                raise inner
            done.wait()
    fam = results.get("family")
    if isinstance(fam, ProofOutcome) and decisive_family(fam):
        if fam.proved:
            return replace(fam, restriction=restriction, family=fam, family_holds=True)
        point = fam.counterexample
        assert point is not None
        return replace(
            fam,
            restriction=restriction,
            family=fam,
            counterexample_original=MappingProxyType(dict(point)),
        )
    inner = results["pair"]
    assert isinstance(inner, ProofOutcome)
    original = None
    if inner.counterexample is not None:
        original = MappingProxyType(to_original(restriction, inner.counterexample))
        inner, original = _inside(inner, restriction, original, pair)
    return replace(
        inner,
        restriction=restriction,
        family=fam if isinstance(fam, ProofOutcome) else None,
        restricted_pair=pair,
        counterexample_original=original,
    )


def _search_summary(result: SearchResult) -> str:
    """``result``'s status and counters as one line."""
    return (
        f"search {result.status.value} after {result.depth} layer(s): {result.states} state(s), "
        f"{result.expanded} expanded, {result.applications} application(s), "
        f"{result.pruned} pruned, {len(result.failures)} failure(s)"
    )


@dataclass(frozen=True, slots=True)
class _Searcher:
    """The search settings every piece of one :func:`prove` call shares."""

    moves: Sequence[Tactic] | None
    limits: SearchLimits
    bidirectional: bool
    cache: RewriteCache | None


def _prove_piece(start: Diagram, goal: Diagram, run: _Searcher, depth: int) -> Proof | None:
    """A search proof of ``start == goal``, else an induction proof ``depth`` levels deep."""
    found = search(
        start,
        goal,
        moves=run.moves,
        limits=run.limits,
        bidirectional=run.bidirectional,
        cache=run.cache,
    )
    if found.path is not None:
        return certify_proof(found.path)
    if depth <= 0:
        return None
    return _induct(start, goal, run, depth)


def _induct(start: Diagram, goal: Diagram, run: _Searcher, depth: int) -> InductionProof | None:
    """An :class:`InductionProof` of ``start == goal`` on some free multiplicity, or None."""
    for index in sorted(free_mult_symbols(start) | free_mult_symbols(goal)):
        try:
            k = _step_symbol(start, goal, index)
            base_start, base_goal = induction_base(start, index), induction_base(goal, index)
            if _invalid_reason(base_start) or _invalid_reason(base_goal):
                continue
            base = _prove_piece(base_start, base_goal, run, depth - 1)
            if base is None:
                continue
            for side in (InductionSide.START, InductionSide.GOAL):
                own, other = (start, goal) if side is InductionSide.START else (goal, start)
                peeled = induction_successor(own, index, k)
                other_peeled = induction_successor(other, index, k)
                if peeled is None or other_peeled is None:
                    continue
                hypothesis = induction_hypothesis(own, index, k)
                _, hit = search_for(
                    peeled,
                    functools.partial(find_hypothesis_region, hypothesis=hypothesis),
                    moves=run.moves,
                    limits=run.limits,
                    cache=run.cache,
                )
                if hit is None:
                    continue
                region = cast(frozenset[NodeId], hit.value)
                replaced = replace_region(
                    hit.path.goal, region, hypothesis, induction_hypothesis(other, index, k)
                )
                step = _prove_piece(replaced, other_peeled, run, depth - 1)
                if step is None:
                    continue
                return InductionProof(
                    start=start.copy(),
                    goal=goal.copy(),
                    index=index,
                    step_symbol=k,
                    base=base,
                    side=side,
                    expose=certify(peeled, hit.path.forward_results, label="expose"),
                    region=region,
                    step=step,
                )
        except _INDUCTION_ERRORS:
            continue
    return None


DEFAULT_INDUCTION_DEPTH = 2


def _oracle_refuted(start: Diagram, goal: Diagram, oracle: OracleRefutation) -> ProofOutcome:
    """``REFUTED`` at the oracle's counterexample with its Lean refutation; ``NOT_FOUND``, the
    missing refutation named in its reason, when there is none."""
    from archytaszx.semantics.lean_net import NetUnsupported

    detail = oracle.comparison.reason if oracle.comparison is not None else ""
    reason = f"oracle mismatch at {dict(oracle.counterexample or {})!r}: {detail}"
    try:
        source = lean_refutation(start, goal, oracle.counterexample)
    except NetUnsupported as exc:
        return ProofOutcome(
            ProofStatus.NOT_FOUND,
            f"{reason}; not refuted: no Lean refutation ({exc})",
            counterexample=oracle.counterexample,
        )
    return ProofOutcome(
        ProofStatus.REFUTED, reason, counterexample=oracle.counterexample, refutation=source
    )


def _residual_refuted(
    start: Diagram, goal: Diagram, outcome: ProofOutcome, max_paths: int
) -> ProofOutcome:
    """``outcome`` REFUTED when both pure diagrams' path sums, residual sums evaluated exactly
    up to ``max_paths`` path variables, differ at a boundary index; else ``outcome`` with the
    comparison's reason appended."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics.pathsum_diagram import compare_path_sums

    if not (is_pure(start) and is_pure(goal)):
        return outcome
    try:
        found = compare_path_sums(start, goal, max_paths)
    except PathSumUnsupported:
        return outcome
    if found.status != "unequal" or found.left is None or found.right is None:
        return replace(outcome, reason=f"{outcome.reason}; {found.reason}")
    return ProofOutcome(
        ProofStatus.REFUTED,
        f"path sums differ at boundary index {found.index}: {found.left.to_complex()} vs "
        f"{found.right.to_complex()} ({found.reason})",
        counterexample=MappingProxyType({}),
    )


_Prover = TypeVar("_Prover", bound=Callable[..., ProofOutcome])


def _expanding(run: _Prover) -> _Prover:
    """``run`` on the pair with the ``=`` clauses put in when a side has a general box, NOT_FOUND
    while one keeps it."""

    @functools.wraps(run)
    def wrapped(start: Diagram, goal: Diagram, **options: Any) -> ProofOutcome:
        if not any(isinstance(x, Diagram) and x.family is not None for x in (start, goal)):
            return run(start, goal, **options)
        from archytaszx.semantics.decide import general_reason, numbers_put_in
        from archytaszx.semantics.undecided import general_boxes

        pair, at, rest = numbers_put_in(start, goal, options.pop("restrict", None))
        if any(x.family is not None for x in pair):
            asked = general_boxes(pair)
            return ProofOutcome(ProofStatus.NOT_FOUND, general_reason(*pair), asked=asked)
        found = run(*pair, restrict=None if rest.empty else rest, **options)
        point = found.counterexample_original or found.counterexample
        return replace(
            found,
            reason=f"at {at.text()}, general boxes expanded: {found.reason}",
            restriction=found.restriction or at,
            restricted_pair=found.restricted_pair or pair,
            counterexample_original=(
                None
                if point is None
                else MappingProxyType({**{c.symbol: c.c for c in at.clauses}, **point})
            ),
        )

    return cast(_Prover, wrapped)


def _asking(run: Callable[P, ProofOutcome]) -> Callable[P, ProofOutcome]:
    """``run`` with a NOT_FOUND outcome holding the pair and restriction it is about."""

    @functools.wraps(run)
    def asking(*args: P.args, **options: P.kwargs) -> ProofOutcome:
        from archytaszx.semantics.restrict import parse_restriction
        from archytaszx.semantics.undecided import Asked

        outcome = run(*args, **options)
        if outcome.status is not ProofStatus.NOT_FOUND or outcome.asked is not None:
            return outcome
        named = inspect.signature(run).bind(*args, **options).arguments
        restrict = named.get("restrict")
        at = None if restrict is None else parse_restriction(restrict)
        return replace(outcome, asked=Asked(named["start"], named["goal"], at))

    return asking


def _value_checked(run: Callable[P, ProofOutcome]) -> Callable[P, ProofOutcome]:
    """``run`` with a PROVED outcome CHECK_FAILED, without its proof, when the sides differ at
    random values (:mod:`~archytaszx.semantics.decision_check`), and saying so when no value was
    compared; the family's pair is checked too when the proof is the family's, doubled when it
    has discards."""

    @functools.wraps(run)
    def checking(*args: P.args, **options: P.kwargs) -> ProofOutcome:
        from archytaszx.semantics import decision_check

        if not decision_check.ENABLED.get():
            return run(*args, **options)
        named = inspect.signature(run).bind(*args, **options).arguments
        start, goal = named["start"], named["goal"]
        for name, side in (("start", start), ("goal", goal)):
            if isinstance(side, Diagram) and (fault := undoubled(side)):
                return ProofOutcome(ProofStatus.NOT_FOUND, f"the {name} has {fault}")
        with decision_check.suspended():
            outcome = run(*args, **options)
        if not outcome.proved:
            return outcome
        channels = bool(named.get("channels", False))
        clauses = () if outcome.restriction is None else outcome.restriction.clauses
        found = decision_check.claim_check(start, goal, clauses, outcome.assumptions, channels)
        checks = [found]
        if outcome.family_holds and found.status != "mismatch":
            doubled = channels or not (is_pure(start) and is_pure(goal))
            checks.append(decision_check.claim_check(start, goal, (), outcome.assumptions, doubled))
        bad = decision_check.mismatch_of(checks)
        if bad is not None:
            return ProofOutcome(
                ProofStatus.CHECK_FAILED,
                f"{outcome.reason}; withdrawn by the value check, {bad.text()}",
                search=outcome.search,
                restriction=outcome.restriction,
                restricted_pair=outcome.restricted_pair,
            )
        rests = decision_check.rests_on(found, outcome)
        return replace(outcome, reason=f"{outcome.reason}; {rests}") if rests else outcome

    return checking


@memory_errors
@_expanding
@_asking
@_value_checked
def prove_general(
    start: Diagram,
    goal: Diagram,
    *,
    moves: Sequence[Tactic] | None = None,
    limits: SearchLimits = DEFAULT_SEARCH_LIMITS,
    bidirectional: bool = True,
    cache: RewriteCache | None = None,
    refute: bool = True,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
    induction_depth: int = DEFAULT_INDUCTION_DEPTH,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    family_first: bool = True,
    enumerate_residual: bool = False,
    max_residual_paths: int = 6,
    channels: bool = False,
) -> ProofOutcome:
    """Prove ``start`` equal to ``goal`` by the module docstring's order: interface, oracle,
    search, certification and check, then induction over a free multiplicity when search
    finds no path, nesting at most ``induction_depth`` inductions (0 turns it off); under
    ``restrict``, by :func:`restricted_outcome`, the family skipped when ``family_first`` is
    False. With ``enumerate_residual``, an unrestricted pure pair left NOT_FOUND is REFUTED
    when the path-sum comparison with residual enumeration (at most ``max_residual_paths``
    path variables) finds a differing entry. A mixed pair is also proved at each size where
    neither side has a discard, on the pair at that size, unless ``channels``."""
    if not isinstance(family_first, bool):
        raise ProveGrammarError(f"family_first must be a bool, got {family_first!r}")
    if not isinstance(enumerate_residual, bool):
        raise ProveGrammarError(f"enumerate_residual must be a bool, got {enumerate_residual!r}")
    if (
        isinstance(max_residual_paths, bool)
        or not isinstance(max_residual_paths, int)
        or max_residual_paths < 0
    ):
        raise ProveGrammarError(
            f"max_residual_paths must be a nonnegative int, got {max_residual_paths!r}"
        )
    if enumerate_residual:
        outcome = prove_general(
            start,
            goal,
            moves=moves,
            limits=limits,
            bidirectional=bidirectional,
            cache=cache,
            refute=refute,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
            induction_depth=induction_depth,
            restrict=restrict,
            family_first=family_first,
            channels=channels,
        )
        if outcome.status is not ProofStatus.NOT_FOUND or restrict is not None:
            return outcome
        return _residual_refuted(start, goal, outcome, max_residual_paths)
    if restrict is not None:
        from archytaszx.semantics.decide import count_not_allowed

        refused = count_not_allowed(start, goal, restrict)
        if refused is not None:
            return ProofOutcome(
                ProofStatus.NOT_FOUND, refused.reason, restriction=refused.restriction
            )
        return restricted_outcome(
            start,
            goal,
            restrict,
            functools.partial(
                prove_general,
                moves=moves,
                limits=limits,
                bidirectional=bidirectional,
                cache=cache,
                refute=refute,
                max_samples=max_samples,
                tolerance=tolerance,
                max_elements=max_elements,
                induction_depth=induction_depth,
                channels=True,
            ),
            samples,
            family_first,
        )
    for name, value in (("start", start), ("goal", goal)):
        if not isinstance(value, Diagram):
            raise ProveGrammarError(f"{name} must be a Diagram, got {type(value).__name__}")
    if moves is not None and (
        isinstance(moves, (str, bytes))
        or not isinstance(moves, Sequence)
        or not all(isinstance(move, Tactic) for move in moves)
    ):
        raise ProveGrammarError("moves must be None or a Sequence of Tactic")
    if not isinstance(limits, SearchLimits):
        raise ProveGrammarError(f"limits must be a SearchLimits, got {type(limits).__name__}")
    for name, flag in (("bidirectional", bidirectional), ("refute", refute)):
        if not isinstance(flag, bool):
            raise ProveGrammarError(f"{name} must be a bool, got {flag!r}")
    if cache is not None and not isinstance(cache, RewriteCache):
        raise ProveGrammarError(f"cache must be a RewriteCache, got {type(cache).__name__}")
    _check_oracle_args(samples, max_samples, tolerance, max_elements)
    if (
        isinstance(induction_depth, bool)
        or not isinstance(induction_depth, int)
        or induction_depth < 0
    ):
        raise ProveGrammarError(f"induction_depth must be an int >= 0, got {induction_depth!r}")
    for name, value in (("start", start), ("goal", goal)):
        invalid = _invalid_reason(value)
        if invalid is not None:
            raise ProveGrammarError(f"{name} {invalid}")
    if not (is_pure(start) and is_pure(goal)):
        again = functools.partial(
            prove_general,
            moves=moves,
            limits=limits,
            bidirectional=bidirectional,
            cache=cache,
            refute=refute,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
            induction_depth=induction_depth,
        )
        native = _native_outcome(
            start,
            goal,
            moves,
            limits,
            bidirectional,
            cache,
            samples,
            max_samples,
            tolerance,
            max_elements,
        )
        outcome = native if native is not None else _doubled_outcome(start, goal, again)
        return outcome if channels else _settle_sizes(outcome, start, goal, None, again)

    interface = interface_reason(start, goal)
    if interface is not None:
        return ProofOutcome(ProofStatus.REFUTED, f"interfaces never agree: {interface}")
    oracle: OracleRefutation | None = None
    if refute:
        oracle = _certify_oracle(
            start,
            goal,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
            defer=True,
        )
        if oracle.counterexample is not None:
            return _oracle_refuted(start, goal, oracle)
    found = search(
        start, goal, moves=moves, limits=limits, bidirectional=bidirectional, cache=cache
    )
    if found.path is None:
        run = _Searcher(moves, limits, bidirectional, cache)
        inducted = _induct(start, goal, run, induction_depth) if induction_depth else None
        if inducted is None:
            return ProofOutcome(ProofStatus.NOT_FOUND, _search_summary(found), search=found)
        check = _check_whole_induction(
            inducted, True, oracle, samples, max_samples, tolerance, max_elements
        )
        if not check.verified:
            return ProofOutcome(
                ProofStatus.CHECK_FAILED,
                f"induction proof check failed: {check.reason}",
                check=check,
                search=found,
                counterexample=check.counterexample,
                induction=inducted,
            )
        assumptions = inducted.assumptions
        return ProofOutcome(
            ProofStatus.PROVED,
            f"proved by induction on {inducted.index} from 0 in {inducted.length} step(s) after "
            f"{_search_summary(found)}; {check.reason}",
            check=check,
            search=found,
            assumptions=assumptions,
            induction=inducted,
        )
    certificate = certify_proof(found.path)
    check = _check(certificate, True, oracle, samples, max_samples, tolerance, max_elements)
    if not check.verified:
        return ProofOutcome(
            ProofStatus.CHECK_FAILED,
            f"proof check failed: {check.reason}",
            certificate=certificate,
            check=check,
            search=found,
            counterexample=check.counterexample,
        )
    assumptions = certificate.assumptions
    conditional = (
        f", conditional on the {len(assumptions)} deferred dimension constraint(s) in assumptions"
        if assumptions
        else ""
    )
    return ProofOutcome(
        ProofStatus.PROVED,
        f"proved in {certificate.length} step(s), {len(certificate.forward.steps)} forward and "
        f"{len(certificate.backward.steps)} backward{conditional}; {check.reason}",
        certificate=certificate,
        check=check,
        search=found,
        assumptions=assumptions,
    )


@memory_errors
@_expanding
@_asking
@_value_checked
def prove_exhaustive_general(
    start: Diagram,
    goal: Diagram,
    *,
    refute: bool = True,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
    on_layer: Callable[[LayerReport], None] | None = None,
    algebraic: bool = False,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    family_first: bool = True,
    channels: bool = False,
) -> ProofOutcome:
    """Prove ``start`` equal to ``goal`` by :func:`~archytaszx.rewrite.exhaustive.exhaustive_search`
    (or, with ``algebraic``, :func:`~archytaszx.rewrite.exhaustive.algebraic_search`) over every
    registered rule, after the interface and oracle refutation rungs of :func:`prove_general`;
    no limit bounds the search; under ``restrict``, by :func:`restricted_outcome`, the family
    skipped when ``family_first`` is False; the sizes without a discard as in
    :func:`prove_general`."""
    if not isinstance(family_first, bool):
        raise ProveGrammarError(f"family_first must be a bool, got {family_first!r}")
    if restrict is not None:
        return _restricted_exhaustive(
            start,
            goal,
            restrict,
            functools.partial(
                prove_exhaustive_general,
                refute=refute,
                max_samples=max_samples,
                tolerance=tolerance,
                max_elements=max_elements,
                algebraic=algebraic,
                channels=True,
            ),
            samples,
            on_layer,
            family_first,
        )
    for name, value in (("start", start), ("goal", goal)):
        if not isinstance(value, Diagram):
            raise ProveGrammarError(f"{name} must be a Diagram, got {type(value).__name__}")
        invalid = _invalid_reason(value)
        if invalid is not None:
            raise ProveGrammarError(f"{name} {invalid}")
    _check_oracle_args(samples, max_samples, tolerance, max_elements)
    if not (is_pure(start) and is_pure(goal)):
        again = functools.partial(
            prove_exhaustive_general,
            refute=refute,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
            on_layer=on_layer,
            algebraic=algebraic,
        )
        outcome = _doubled_outcome(start, goal, again)
        return outcome if channels else _settle_sizes(outcome, start, goal, None, again)
    interface = interface_reason(start, goal)
    if interface is not None:
        return ProofOutcome(ProofStatus.REFUTED, f"interfaces never agree: {interface}")
    oracle: OracleRefutation | None = None
    if refute:
        oracle = _certify_oracle(
            start,
            goal,
            samples=samples,
            max_samples=max_samples,
            tolerance=tolerance,
            max_elements=max_elements,
            defer=True,
        )
        if oracle.counterexample is not None:
            return _oracle_refuted(start, goal, oracle)
    if algebraic:
        for name, value in (("start", start), ("goal", goal)):
            try:
                algebraic_view(value)
            except (ValueError, ArithmeticError) as exc:
                raise ProveGrammarError(
                    f"{name}: algebraic search needs concrete dimensions and algebraic "
                    f"parameters: {exc}"
                ) from exc
    try:
        search = algebraic_search if algebraic else exhaustive_search
        path = search(start, goal, on_layer=on_layer)
    except ExhaustedError as exc:
        return ProofOutcome(ProofStatus.NOT_FOUND, f"exhaustive search: {exc}")
    certificate = certify_proof(path)
    check = _check(certificate, True, oracle, samples, max_samples, tolerance, max_elements)
    if not check.verified:
        return ProofOutcome(
            ProofStatus.CHECK_FAILED,
            f"proof check failed: {check.reason}",
            certificate=certificate,
            check=check,
            counterexample=check.counterexample,
        )
    return ProofOutcome(
        ProofStatus.PROVED,
        f"proved exhaustively in {certificate.length} step(s), "
        f"{len(certificate.forward.steps)} forward and {len(certificate.backward.steps)} "
        f"backward; {check.reason}",
        certificate=certificate,
        check=check,
        assumptions=certificate.assumptions,
    )


def _settled(
    search_at: Callable[[], ProofOutcome] | None,
    left: Diagram,
    right: Diagram,
    at: Restriction | None,
    refute: bool,
) -> ProofOutcome:
    """The outcome of deciding ``left = right`` under ``at``, or of ``search_at`` when that is
    settled and the decision is :func:`~archytaszx.semantics.as_written.searchable`."""
    from archytaszx.semantics.as_written import searchable
    from archytaszx.semantics.decide import EqualityVerdict, decide_general

    decision = decide_general(left, right, restrict=at, family_first=False)
    if search_at is not None and searchable(decision):
        searched = search_at()
        if searched.status in (ProofStatus.PROVED, ProofStatus.REFUTED):
            return searched
    status = {
        EqualityVerdict.EQUAL: ProofStatus.PROVED,
        EqualityVerdict.UNEQUAL: ProofStatus.REFUTED if refute else ProofStatus.NOT_FOUND,
    }.get(decision.verdict, ProofStatus.NOT_FOUND)
    found = status is ProofStatus.REFUTED
    return ProofOutcome(
        status,
        f"decided {decision.verdict.value} by {decision.method.value}: {decision.reason}",
        counterexample=decision.counterexample if found else None,
        counterexample_original=decision.counterexample_original if found else None,
        refutation=decision.refutation if found else None,
        restriction=decision.restriction,
        decision=decision,
    )


@memory_errors
def prove(
    start: Diagram,
    goal: Diagram,
    *,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    **options: Any,
) -> ProofOutcome:
    """Prove ``start`` equal to ``goal`` at the sizes they are written with: the
    :func:`prove_general` outcome, with its options, when it settles these, else a proof or
    decision at them with the first outcome as :attr:`ProofOutcome.general`."""
    from archytaszx.semantics import as_written
    from archytaszx.semantics.restrict import parse_restriction

    clauses = None if restrict is None else parse_restriction(restrict)
    if isinstance(start, Diagram) and isinstance(goal, Diagram):
        require_one_role(start, goal)
    start, goal, clauses = as_written.kept_apart(start, goal, clauses, names=False)
    general = prove_general(start, goal, restrict=clauses, **options)
    options.pop("family_first", None)
    if options.get("samples"):
        del options["samples"]
    whole = options.get("moves") is None and not options.get("channels", False)

    def again(a: Diagram, b: Diagram, at: Restriction | None) -> ProofOutcome:
        search_at = functools.partial(
            prove_general, a, b, restrict=at, family_first=False, **options
        )
        if not whole:
            return search_at()
        return _settled(search_at, a, b, at, options.get("refute", True))

    return as_written.proved(start, goal, clauses, general, again)


@memory_errors
def prove_exhaustive(
    start: Diagram,
    goal: Diagram,
    *,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    **options: Any,
) -> ProofOutcome:
    """Prove ``start`` equal to ``goal`` at the sizes they are written with: the
    :func:`prove_exhaustive_general` outcome, with its options, when it settles these, else a
    decision at them with the first outcome as :attr:`ProofOutcome.general`."""
    from archytaszx.semantics import as_written
    from archytaszx.semantics.restrict import parse_restriction

    clauses = None if restrict is None else parse_restriction(restrict)
    if isinstance(start, Diagram) and isinstance(goal, Diagram):
        require_one_role(start, goal)
    start, goal, clauses = as_written.kept_apart(start, goal, clauses, names=False)
    general = prove_exhaustive_general(start, goal, restrict=clauses, **options)
    if options.get("channels", False):
        return general
    return as_written.proved(
        start,
        goal,
        clauses,
        general,
        lambda a, b, at: _settled(None, a, b, at, options.get("refute", True)),
    )
