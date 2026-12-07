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

"""Rule: a left-hand pattern, right-hand builder, side conditions, quantifiers, and exact scalar.

:class:`Rule` is a frozen value object performing no graph surgery. :class:`Pattern` is the
abstract seam later phases implement to add new rewrite shapes. :class:`Match` is a
``typing.Protocol``, so each pattern defines its own match type carrying whatever location
data it needs. :class:`BuildResult` is the generic engine/builder contract:
:func:`archytaszx.rewrite.engine.apply` splices from its fields alone. :class:`Quantifiers` is
declared metadata only in this phase; Phases 7 and 10 make it checkable.
"""

from __future__ import annotations

import abc
import enum
from collections import Counter
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from typing import Protocol

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram, NodeId, PortRef, Wire


class RewriteError(Exception):
    """Base class for all errors raised anywhere in :mod:`archytaszx.rewrite`."""


class RewriteDomainError(RewriteError):
    """A value or state is outside the mathematical domain a rewrite operation requires.

    Raised for: a match whose ``side_condition_outcomes`` do not exactly cover, or do not
    all pass, its rule's conditions; a builder whose ``scalar_introduced`` disagrees with its
    rule's; a match whose ``shared_dim``, ``bindings``, ``dimension_constraints`` or
    ``side_condition_outcomes`` disagree with a fresh
    :func:`~archytaszx.rewrite.match.resolve_fusion_match`, or that re-resolves as a non-match; a
    phase whose entries fall outside the shared dimension once reattached; a wire or boundary
    entry naming a consumed port absent from ``port_mapping``; a rewrite introducing a hard
    validation issue the input did not carry.
    """


class RewriteGrammarError(RewriteError):
    """A rewrite request is malformed independent of mathematical domain.

    Raised for: a value object built outside its own contract (a :class:`ConstraintSource`
    whose kind and reference disagree, a :class:`DimensionConstraint` whose ``bound_here`` is
    ill-shaped or disagrees with its outcome, a :class:`Rule` field of the wrong type, with a
    repeated ``side_conditions`` name, or disagreeing with its builder's); a match handed to
    a builder that does not take its type; a request
    :func:`~archytaszx.rewrite.match.resolve_fusion_match` cannot evaluate at all (equal node ids,
    a node absent from the diagram, a wire not incident on both or not in ``diagram.wires``,
    a wire endpoint or boundary entry naming an unknown node or out-of-range index); a
    :class:`BuildResult` that is not the working diagram it was given, or that names a node,
    port or wire it does not have, repeats an id, maps a surviving port onto a consumed node,
    is not injective, or names a non-consumed node in ``phase_substitutions``; a
    ``port_mapping`` collapsing one wire's endpoints onto a single port or leaving
    :func:`~archytaszx.rewrite.engine.apply`'s wire-count postcondition violated; an unknown rule
    name at :func:`~archytaszx.rewrite.rules_library.lookup_rule`.
    """


@dataclass(frozen=True, slots=True)
class SideCondition:
    """One named entry in a :class:`Pattern`'s declared condition list.

    Metadata about the pattern, declared once (see ``FUSION_SIDE_CONDITIONS`` in
    :mod:`archytaszx.rewrite.match`); the per-candidate result lives in
    :class:`SideConditionOutcome`. A pattern may declare a condition it always reports True,
    as a structural fact for the certificate to carry.
    """

    name: str
    description: str


@dataclass(frozen=True, slots=True)
class SideConditionOutcome:
    """The result of one named :class:`SideCondition` against one match candidate.

    ``deferred`` is True for an outcome that passed on an assumed rather than verified
    dimension equality, mirroring
    :class:`archytaszx.diagram.validate.ValidationIssue`'s convention.
    """

    name: str
    passed: bool
    detail: str
    deferred: bool = False


class ConstraintSourceKind(enum.Enum):
    """Which kind of check produced a :class:`DimensionConstraint`."""

    CONNECTING_PAIR = "connecting_pair"
    """The two legs the consumed wire joins, related to each other. The only kind whose
    :attr:`DimensionConstraint.equal_to` is another leg's dimension rather than the running
    shared dimension."""

    SURVIVING_LEG = "surviving_leg"
    """One surviving leg, identified by :attr:`ConstraintSource.port_ref`, related to the
    shared dimension as of the check."""

    NODE_PHASE = "node_phase"
    """One node's phase vector dimension, identified by :attr:`ConstraintSource.node_id`,
    related to the shared dimension as of the check."""


@dataclass(frozen=True, slots=True)
class ConstraintSource:
    """*Which* check produced a :class:`DimensionConstraint` -- the record's identity key.

    :mod:`archytaszx.rewrite.match` records at most one constraint per source, replacing an
    entry it re-derives in place. :meth:`__post_init__` enforces that ``CONNECTING_PAIR``
    carries neither reference, ``SURVIVING_LEG`` exactly ``port_ref``, and ``NODE_PHASE``
    exactly ``node_id``. Build through :meth:`connecting_pair`, :meth:`surviving_leg` or
    :meth:`node_phase`.
    """

    kind: ConstraintSourceKind
    port_ref: PortRef | None = None
    node_id: NodeId | None = None

    def __post_init__(self) -> None:
        """Reject any (kind, reference) combination the kind's own contract forbids."""
        if self.kind is ConstraintSourceKind.CONNECTING_PAIR:
            expected = self.port_ref is None and self.node_id is None
        elif self.kind is ConstraintSourceKind.SURVIVING_LEG:
            expected = self.port_ref is not None and self.node_id is None
        else:
            expected = self.port_ref is None and self.node_id is not None
        if not expected:
            raise RewriteGrammarError(
                f"ConstraintSource kind {self.kind.value!r} does not accept "
                f"port_ref={self.port_ref!r}, node_id={self.node_id!r}"
            )

    @classmethod
    def connecting_pair(cls) -> ConstraintSource:
        """The consumed wire's own two legs, related to each other."""
        return cls(ConstraintSourceKind.CONNECTING_PAIR)

    @classmethod
    def surviving_leg(cls, port_ref: PortRef) -> ConstraintSource:
        """The surviving leg at ``port_ref`` (``(NodeId, Direction, index)``)."""
        return cls(ConstraintSourceKind.SURVIVING_LEG, port_ref=port_ref)

    @classmethod
    def node_phase(cls, node_id: NodeId) -> ConstraintSource:
        """The phase vector on node ``node_id``."""
        return cls(ConstraintSourceKind.NODE_PHASE, node_id=node_id)

    def __str__(self) -> str:
        if self.kind is ConstraintSourceKind.CONNECTING_PAIR:
            return "connecting pair"
        if self.kind is ConstraintSourceKind.SURVIVING_LEG:
            ref = self.port_ref
            assert ref is not None  # invariant, enforced in __post_init__
            return f"surviving leg {ref.node_id}.{ref.direction.value}[{ref.index}]"
        return f"phase on node {self.node_id}"


class ConstraintOutcome(enum.Enum):
    """Why a :class:`DimensionConstraint` was recorded: the unify deferred, or it bound.

    A unify that was a bare syntactic identity is never recorded at all.
    """

    DEFERRED = "deferred"
    """:meth:`~archytaszx.algebra.dimension.Dim.unify` could not decide the equality at all."""

    BOUND = "bound"
    """:meth:`~archytaszx.algebra.dimension.Dim.unify` succeeded, but only by binding a free
    symbol -- decided, but only under that binding."""


@dataclass(frozen=True, slots=True)
class DimensionConstraint:
    """One dimension equality a rewrite assumed rather than verified as a syntactic identity.

    For ``SURVIVING_LEG`` and ``NODE_PHASE``, ``assumed`` is the leg's or phase's own ``Dim``
    with every binding accumulated so far substituted in, and ``equal_to`` is the shared
    dimension as of that check. For ``CONNECTING_PAIR``, both are raw leg dims.

    ``bound_here`` is exactly what this check's own ``Dim.unify`` bound: empty when
    ``DEFERRED``, and the name-sorted ``UnifyResult.bindings`` when ``BOUND``. It may hold a
    binding to a non-concrete ``Dim``, unlike the running ``bindings`` accumulator. A detail
    string must read what a check bound off this field, never by intersecting symbol
    occurrences in ``assumed``/``equal_to``.
    """

    assumed: Dim
    equal_to: Dim
    source: ConstraintSource
    outcome: ConstraintOutcome
    bound_here: tuple[tuple[str, Dim], ...] = ()

    def __post_init__(self) -> None:
        """Require ``bound_here`` non-empty iff ``outcome`` is ``BOUND``, and a tuple of
        ``(str, Dim)`` pairs."""
        if self.outcome is ConstraintOutcome.BOUND and not self.bound_here:
            raise RewriteGrammarError(
                f"DimensionConstraint with outcome=BOUND must carry a non-empty "
                f"bound_here, got {self.bound_here!r}"
            )
        if self.outcome is ConstraintOutcome.DEFERRED and self.bound_here:
            raise RewriteGrammarError(
                f"DimensionConstraint with outcome=DEFERRED must carry an empty "
                f"bound_here, got {self.bound_here!r}"
            )
        if not isinstance(self.bound_here, tuple) or not all(
            isinstance(entry, tuple)
            and len(entry) == 2
            and isinstance(entry[0], str)
            and isinstance(entry[1], Dim)
            for entry in self.bound_here
        ):
            raise RewriteGrammarError(
                f"DimensionConstraint.bound_here must be a tuple of (str, Dim) pairs, "
                f"got {self.bound_here!r}"
            )

    @property
    def deferred(self) -> bool:
        """True iff ``unify`` could not decide this equality (as opposed to binding for it)."""
        return self.outcome is ConstraintOutcome.DEFERRED

    def __str__(self) -> str:
        return f"{self.assumed} == {self.equal_to} ({self.outcome.value}, {self.source})"

    @property
    def equation(self) -> str:
        """The bare equation ``a = b``, a symbolic side first, then the shorter side."""
        a, b = (str(x.to_sympy()) for x in (self.assumed, self.equal_to))
        key = {s: (s.lstrip("-").isdigit(), len(s), s) for s in (a, b)}
        first, second = sorted((a, b), key=key.__getitem__)
        return f"{first} = {second}"


def _equation_key(constraint: DimensionConstraint) -> frozenset[sp.Expr]:
    """Both sides of ``constraint``, expanded, as an unordered pair."""
    return frozenset(sp.expand(x.to_sympy()) for x in (constraint.assumed, constraint.equal_to))


def assumed(
    constraints: Iterable[DimensionConstraint],
) -> tuple[DimensionConstraint, ...]:
    """The ``DEFERRED`` and ``BOUND`` entries of ``constraints`` that are not identities, one
    per equation up to orientation and equal sympy forms, first occurrence order kept."""
    seen: set[frozenset[sp.Expr]] = set()
    kept: list[DimensionConstraint] = []
    for constraint in constraints:
        key = _equation_key(constraint)
        if len(key) < 2 or key in seen:
            continue
        seen.add(key)
        kept.append(constraint)
    return tuple(kept)


class DimensionGuardKind(enum.Enum):
    """Which arithmetic predicate a :class:`DimensionGuard` tests on a matched dimension."""

    PRIME = "prime"
    COMPOSITE = "composite"
    AT_LEAST = "at_least"
    EQUALS = "equals"
    DIVISIBLE_BY = "divisible_by"


_VALUED_GUARD_KINDS = frozenset(
    {
        DimensionGuardKind.AT_LEAST,
        DimensionGuardKind.EQUALS,
        DimensionGuardKind.DIVISIBLE_BY,
    }
)
"""The kinds requiring :attr:`DimensionGuard.value`; the rest forbid it."""


class GuardOutcome(enum.Enum):
    """The three-valued verdict of :meth:`DimensionGuard.evaluate`."""

    PASSED = "passed"
    FAILED = "failed"
    UNDECIDED = "undecided"
    """The dimension is absent or not concrete, so the predicate was not evaluated."""


@dataclass(frozen=True, slots=True)
class DimensionGuard:
    """One arithmetic restriction a rule places on the dimension its match resolves to.

    ``value`` is required for ``AT_LEAST``, ``EQUALS`` and ``DIVISIBLE_BY``, and forbidden
    for ``PRIME`` and ``COMPOSITE``. :meth:`evaluate` is three-valued and never guesses: a
    non-concrete dimension is ``UNDECIDED``, never assumed either way.
    """

    kind: DimensionGuardKind
    value: int | None = None

    def __post_init__(self) -> None:
        """Require ``value`` exactly for the kinds taking one, as a positive non-bool int."""
        if not isinstance(self.kind, DimensionGuardKind):
            raise RewriteGrammarError(
                f"DimensionGuard.kind must be a DimensionGuardKind, got {self.kind!r}"
            )
        needs_value = self.kind in _VALUED_GUARD_KINDS
        if needs_value and self.value is None:
            raise RewriteGrammarError(
                f"DimensionGuard kind {self.kind.value!r} requires a value, got None"
            )
        if not needs_value and self.value is not None:
            raise RewriteGrammarError(
                f"DimensionGuard kind {self.kind.value!r} takes no value, got {self.value!r}"
            )
        if self.value is None:
            return
        if isinstance(self.value, bool) or not isinstance(self.value, int):
            raise RewriteGrammarError(
                f"DimensionGuard.value must be an int (never a bool), got {self.value!r}"
            )
        if self.value < 1:
            raise RewriteGrammarError(f"DimensionGuard.value must be >= 1, got {self.value!r}")

    def evaluate(self, dim: Dim | None) -> GuardOutcome:
        """Test this guard at ``dim``: ``UNDECIDED`` unless ``dim`` is a concrete ``Dim``.

        ``d == 1`` is neither prime nor composite, so both ``PRIME`` and ``COMPOSITE``
        report ``FAILED`` there.
        """
        if dim is None or not dim.is_concrete:
            return GuardOutcome.UNDECIDED
        value = dim.to_int()
        if self.kind is DimensionGuardKind.PRIME:
            held = bool(sp.isprime(value))
        elif self.kind is DimensionGuardKind.COMPOSITE:
            held = value >= 2 and not bool(sp.isprime(value))
        else:
            bound = self.value
            assert bound is not None  # invariant, enforced in __post_init__
            if self.kind is DimensionGuardKind.AT_LEAST:
                held = value >= bound
            elif self.kind is DimensionGuardKind.EQUALS:
                held = value == bound
            else:
                held = value % bound == 0
        return GuardOutcome.PASSED if held else GuardOutcome.FAILED

    def __str__(self) -> str:
        if self.value is None:
            return f"d is {self.kind.value}"
        if self.kind is DimensionGuardKind.AT_LEAST:
            return f"d >= {self.value}"
        if self.kind is DimensionGuardKind.EQUALS:
            return f"d == {self.value}"
        return f"d divisible by {self.value}"


@dataclass(frozen=True, slots=True)
class Quantifiers:
    """Declared quantifier metadata: which leg-count, dimension and other names a rule ranges over.

    ``leg_counts``, ``dimensions`` and ``parameters`` (phase indices, multipliers, positions,
    masks) name the variables the rule's equation is stated over. Not consulted in this phase.
    """

    leg_counts: tuple[str, ...] = ()
    dimensions: tuple[str, ...] = ()
    parameters: tuple[str, ...] = ()


class Match(Protocol):
    """Structural protocol every concrete match type (e.g. ``FusionMatch``) must satisfy.

    Rule-specific location data lives on the concrete match type;
    :mod:`archytaszx.rewrite.engine` never reads it, receiving what it needs through
    :class:`BuildResult`.
    """

    @property
    def side_condition_outcomes(self) -> tuple[SideConditionOutcome, ...]:
        """Every named side condition the pattern checked for this candidate, and its outcome."""
        ...

    @property
    def dimension_constraints(self) -> tuple[DimensionConstraint, ...]:
        """Every dimension equality this match assumed rather than verified as an identity.

        Source-keyed: at most one entry per :class:`ConstraintSource`. See
        :mod:`archytaszx.rewrite.match`'s module docstring, "Dimension constraints".
        """
        ...

    @property
    def all_side_conditions_passed(self) -> bool:
        """True iff every entry of :attr:`side_condition_outcomes` passed.

        Vacuously True over an empty or incomplete tuple; full coverage is
        :func:`check_side_condition_coverage`'s job.
        """
        ...

    @property
    def support_node_ids(self) -> tuple[NodeId, ...]:
        """Every node id this match reads or rewrites, ascending and deduplicated."""
        ...


@dataclass(frozen=True, slots=True)
class BuildResult:
    """What a rule's right-hand builder hands back to :mod:`archytaszx.rewrite.engine`.

    ``diagram`` is the same working diagram the builder was given, mutated in place to add
    the replacement node(s); the builder never removes matched nodes or touches wires and
    boundaries, and :func:`~archytaszx.rewrite.engine.apply` checks ``diagram is working`` by
    object identity. ``new_node_ids`` reports every node created, in a deterministic order.
    """

    diagram: Diagram
    new_node_ids: tuple[NodeId, ...]
    consumed_node_ids: tuple[NodeId, ...]
    consumed_wires: tuple[Wire, ...]
    port_mapping: Mapping[PortRef, PortRef]
    scalar_introduced: Scalar
    new_wires: tuple[Wire, ...] = ()
    """Wires joining new nodes, which :func:`~archytaszx.rewrite.engine.apply` adds after
    remapping. A builder never edits the wire set itself.
    """
    phase_substitutions: Mapping[NodeId, Mapping[str, Dim]] | None = None
    """Per-node bindings a builder actually substituted into a phase's entries. ``None``
    means the rule re-derived nothing; :func:`~archytaszx.rewrite.engine.apply` then records an
    empty mapping. There is no match-side counterpart to compare this against.
    """


class Pattern(abc.ABC):
    """A left-hand-side pattern: locates every occurrence of some rewrite shape in a diagram."""

    locality_radius: int = 3
    """How many wire hops beyond a match's support this pattern's decision can read."""

    @abc.abstractmethod
    def find_matches(self, diagram: Diagram) -> tuple[Match, ...]:
        """Return every occurrence of this pattern in ``diagram``, in a deterministic order.

        Must never mutate ``diagram``. Implementations must never return a candidate whose
        side conditions did not all pass -- see :attr:`Match.all_side_conditions_passed`.
        """
        raise NotImplementedError

    def order_key(self, match: Match) -> tuple[object, ...]:
        """The key :meth:`find_matches` orders its result by: ``find_matches(D) ==
        tuple(sorted(find_matches(D), key=self.order_key))``."""
        return tuple(int(node_id) for node_id in match.support_node_ids)

    def verify(self, diagram: Diagram, match: Match) -> bool:
        """Whether ``match`` is a match of this pattern in ``diagram``: by default, whether
        :meth:`find_matches` rediscovers it."""
        return match in self.find_matches(diagram)

    def find_matches_anchored(
        self, diagram: Diagram, anchors: frozenset[NodeId]
    ) -> tuple[Match, ...]:
        """Filters :meth:`find_matches` to the matches whose support meets ``anchors``."""
        return tuple(
            match
            for match in self.find_matches(diagram)
            if not anchors.isdisjoint(match.support_node_ids)
        )


RuleBuilder = Callable[[Diagram, Match], BuildResult]
"""The right-hand-side builder signature: consumes a working diagram and a located match.

Mutates and returns the diagram it was given, never the original passed to
:func:`archytaszx.rewrite.engine.apply`.
"""


@dataclass(frozen=True, slots=True)
class Rule:
    """A frozen, named rewrite rule: pattern, builder, side conditions, quantifiers, and scalar.

    ``name`` is a stable identifier a certificate can reference. ``side_conditions`` declares
    every named entry :attr:`pattern` reports on. ``scalar_introduced`` is the exact scalar
    this rule introduces on every application; :mod:`archytaszx.rewrite.engine` checks a builder's
    against it. ``__post_init__`` validates every field's type, including that
    ``scalar_introduced`` is a ``Scalar`` and never a bare ``float``.

    ``scalar_in_dim``, when set, evaluates that scalar at the matched dimension, and
    ``scalar_introduced`` is it written in the rule's own quantified dimension symbol.
    ``scalar_in_match`` takes precedence over both, for a scalar depending on a matched leg
    count as well as on the dimension.
    """

    name: str
    pattern: Pattern
    builder: RuleBuilder
    side_conditions: tuple[SideCondition, ...]
    quantifiers: Quantifiers
    scalar_introduced: Scalar
    scalar_in_dim: Callable[[Dim], Scalar] | None = None
    dimension_guards: tuple[DimensionGuard, ...] = ()
    scalar_in_match: Callable[[Match], Scalar] | None = None
    automatic: bool = True
    """Whether the automatic layers (normal form, saturation, tactics) may use this rule."""

    def scalar_for(self, dim: Dim | None) -> Scalar:
        """The exact scalar this rule introduces at ``dim``.

        Raises :class:`RewriteGrammarError` when ``scalar_in_match`` is set, a dimension
        alone not determining this rule's scalar; :meth:`scalar_for_match` answers instead.
        """
        if self.scalar_in_match is not None:
            raise RewriteGrammarError(
                f"rule {self.name!r} sets scalar_in_match, so its scalar is not a function "
                "of the dimension alone; call scalar_for_match(match)"
            )
        if self.scalar_in_dim is None or dim is None:
            return self.scalar_introduced
        return self.scalar_in_dim(dim)

    def scalar_for_match(self, match: Match) -> Scalar:
        """The exact scalar this rule introduces at ``match``.

        Delegates to :meth:`scalar_for` at the match's own ``shared_dim`` unless
        ``scalar_in_match`` is set.
        """
        if self.scalar_in_match is not None:
            return self.scalar_in_match(match)
        return self.scalar_for(getattr(match, "shared_dim", None))

    def __post_init__(self) -> None:
        """Validate every field's type, the same way every other value object here does."""
        if not isinstance(self.name, str) or not self.name:
            raise RewriteGrammarError(f"rule name must be a non-empty str, got {self.name!r}")
        if not isinstance(self.pattern, Pattern):
            raise RewriteGrammarError(
                f"rule {self.name!r}: pattern must be a Pattern, got {type(self.pattern).__name__}"
            )
        if not callable(self.builder):
            raise RewriteGrammarError(
                f"rule {self.name!r}: builder must be callable, got {type(self.builder).__name__}"
            )
        if not isinstance(self.side_conditions, tuple) or not all(
            isinstance(condition, SideCondition) for condition in self.side_conditions
        ):
            raise RewriteGrammarError(
                f"rule {self.name!r}: side_conditions must be a tuple of SideCondition, "
                f"got {self.side_conditions!r}"
            )
        # check_side_condition_coverage compares outcome names against a *set* of declared
        # names, where a repeated name collapses and one outcome covers both entries.
        repeated_condition_names = sorted(
            name
            for name, count in Counter(condition.name for condition in self.side_conditions).items()
            if count > 1
        )
        if repeated_condition_names:
            raise RewriteGrammarError(
                f"rule {self.name!r}: side_conditions declares the name(s) "
                f"{repeated_condition_names!r} more than once; each declared condition needs "
                "its own name for a match's outcomes to cover it"
            )
        if not isinstance(self.quantifiers, Quantifiers):
            raise RewriteGrammarError(
                f"rule {self.name!r}: quantifiers must be a Quantifiers, "
                f"got {type(self.quantifiers).__name__}"
            )
        if not isinstance(self.scalar_introduced, Scalar):
            raise RewriteGrammarError(
                f"rule {self.name!r}: scalar_introduced must be a Scalar, "
                f"got {type(self.scalar_introduced).__name__}"
            )
        if not isinstance(self.dimension_guards, tuple) or not all(
            isinstance(guard, DimensionGuard) for guard in self.dimension_guards
        ):
            raise RewriteGrammarError(
                f"rule {self.name!r}: dimension_guards must be a tuple of DimensionGuard, "
                f"got {self.dimension_guards!r}"
            )
        if self.scalar_in_dim is not None and not callable(self.scalar_in_dim):
            raise RewriteGrammarError(
                f"rule {self.name!r}: scalar_in_dim must be callable or None, "
                f"got {type(self.scalar_in_dim).__name__}"
            )
        if not isinstance(self.automatic, bool):
            raise RewriteGrammarError(
                f"rule {self.name!r}: automatic must be a bool, got {self.automatic!r}"
            )
        if self.scalar_in_match is not None and not callable(self.scalar_in_match):
            raise RewriteGrammarError(
                f"rule {self.name!r}: scalar_in_match must be callable or None, "
                f"got {type(self.scalar_in_match).__name__}"
            )
        # A builder declares the tuple it expects by setting a `side_conditions` attribute
        # on the callable; a Rule wrapping it must agree, or the two give contradictory
        # verdicts on the same match. A builder with no such attribute is unconstrained.
        builder_side_conditions = getattr(self.builder, "side_conditions", None)
        if (
            builder_side_conditions is not None
            and tuple(builder_side_conditions) != self.side_conditions
        ):
            raise RewriteGrammarError(
                f"rule {self.name!r}: side_conditions {self.side_conditions!r} disagrees "
                f"with its builder's own declared side_conditions "
                f"{tuple(builder_side_conditions)!r} -- a builder that declares its own "
                "side_conditions (see check_side_condition_coverage) must be wrapped in a "
                "Rule that agrees with it exactly, so there is exactly one source of truth "
                "for which conditions a match must cover, not two verdicts kept in sync by "
                "hand"
            )

        # A pattern that carries its own dimension_guards is the one that actually gates
        # matching; a Rule declaring a different tuple would advertise a restriction the
        # matcher does not apply. A pattern with no such attribute is unconstrained.
        pattern_guards = getattr(self.pattern, "dimension_guards", None)
        if pattern_guards is not None and tuple(pattern_guards) != self.dimension_guards:
            raise RewriteGrammarError(
                f"rule {self.name!r}: dimension_guards {self.dimension_guards!r} disagrees "
                f"with its pattern's own dimension_guards {tuple(pattern_guards)!r} -- the "
                "pattern's guards are what gate matching, so a Rule must declare exactly "
                "the guards its pattern enforces, never a restriction the matcher does not "
                "apply"
            )


def check_side_condition_coverage(
    match: Match, side_conditions: tuple[SideCondition, ...], context: str
) -> None:
    """Verify ``match`` carries a complete, all-passing outcome for every declared condition.

    Requires the set of ``outcome.name`` to equal exactly the set of ``condition.name``,
    with no duplicates, and only then that every outcome passed. ``context`` (typically a
    rule name) is folded into the message. Both :func:`archytaszx.rewrite.engine.apply` and each
    rule's own builder call this first, a builder being reachable directly. Raises
    :class:`RewriteDomainError`.
    """
    outcomes = match.side_condition_outcomes
    outcome_names = [outcome.name for outcome in outcomes]
    seen: set[str] = set()
    duplicates: set[str] = set()
    for name in outcome_names:
        if name in seen:
            duplicates.add(name)
        else:
            seen.add(name)

    declared_names = {condition.name for condition in side_conditions}
    reported_names = set(outcome_names)
    missing = declared_names - reported_names
    unexpected = reported_names - declared_names
    if duplicates or missing or unexpected:
        raise RewriteDomainError(
            f"{context}: side_condition_outcomes do not exactly cover the declared side "
            f"conditions (duplicate={sorted(duplicates)}, missing={sorted(missing)}, "
            f"unexpected={sorted(unexpected)})"
        )

    failed = [outcome.name for outcome in outcomes if not outcome.passed]
    if failed:
        raise RewriteDomainError(f"{context}: match has failing side condition(s) {failed}")
