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

"""Sound, incomplete decision of diagram equality as families over every free symbol.

:func:`decide_general` climbs a ladder and stops at the first rung that settles:

1. ``INTERFACE``: boundary arity differs as a polynomial in the free multiplicities, or a
   boundary dimension pair has no solution.
2. ``NORMAL_FORM``: both :func:`~archytaszx.rewrite.normal_form.normal_form` results agree.
3. ``ORACLE_COUNTEREXAMPLE``: the numeric oracle, on the original diagrams, mismatches at a
   small deterministic assignment.
4. ``SATURATION``: an :class:`~archytaszx.rewrite.egraph.EGraph` holding both original
   diagrams, saturated within ``saturation_limits``, merges their e-classes.
5. ``SYMBOLIC_CONTRACTION``: both symbolic contractions agree with every symbol formal;
   ``SYMBOLIC_WITNESS``: otherwise, one entry of the two contractions, evaluated at a sample
   assignment and an index tuple the difference's deltas pin, differs.
   ``PATH_SUM``: both diagrams, every dimension a concrete power of two (or of one odd prime
   ``p``, over Z_p) and every generator one the path sum translates
   (:mod:`archytaszx.semantics.pathsum_diagram`), reduce to one canonical path sum
   (:mod:`archytaszx.algebra.pathsum`); canonical forms that differ give a
   ``SYMBOLIC_WITNESS`` at a boundary index.
6. ``INDUCTION``: a recursively decided base case plus a proved step case on one
   multiplicity index.

Mixed operands (a discard on either side, or ``mixed=True``) are ``DOUBLED``: the ladder runs
unchanged on both doubled diagrams, the settling rung recorded as ``inner_method``. Without
``mixed=True``, the sizes at which neither side has a discard are decided on the pair at that
size: ``UNEQUAL`` when one is unequal there, ``EQUAL`` only when all are equal, each kept in
:attr:`Decision.sizes`.

``EQUAL`` comes only from rungs 2, 4, 5 (symbolic contraction or path sum) and 6; ``UNEQUAL`` only
from rung 1, an oracle counterexample or a symbolic witness; every other outcome is
``UNKNOWN``. :func:`decide_general` reports an ``UNEQUAL`` not settled by rung 1 only with its
Lean refutation
(:attr:`Decision.refutation`, :func:`lean_refutation`), else ``UNEQUAL_UNCERTIFIED``, and an
``EQUAL`` only with its proof (:attr:`Decision.proof`), else ``EQUAL_UNCERTIFIED``. A
normal-form match needs rung 3 to find no mismatch before it is reported; ``DEFERRED``
dimension constraints its derivations assumed are carried in :attr:`Decision.assumptions`. A
saturation merge yields one certificate per edge of
:meth:`~archytaszx.rewrite.egraph.EGraph.explain`'s path, each from its edge's parent to its
child; each must replay onto a diagram whose comparison view is isomorphic to its child's, and
their ``DEFERRED`` constraints become the assumptions; sides sharing one e-node need none. An
oracle mismatch counts only above ``tolerance`` times the larger entry magnitude (at least 1),
at an assignment satisfying every symbol's sympy assumptions. Induction proves ``EQUAL`` only
from base 0. The parameter environment never enters a verdict;
:attr:`Decision.parameters_agree` reports it. :func:`interface_reason`,
:func:`refute_by_oracle` and :func:`refute_by_symbolic_witness` run rung 1, rung 3 and the
witness search alone.

:func:`decide_equal` is :func:`decide_general` joined with the decision at the sizes the sides are
written with (:mod:`~archytaszx.semantics.as_written`).
"""

from __future__ import annotations

import contextlib
import contextvars
import enum
import itertools
import math
import os
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from types import MappingProxyType
from typing import TYPE_CHECKING, Any, NamedTuple, Self, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import DimensionError
from archytaszx.algebra.laurent import LaurentError
from archytaszx.algebra.pathsum import PathSumError
from archytaszx.algebra.phase import PhaseError, PhaseUndefinedError
from archytaszx.algebra.scalar import Scalar, ScalarError, ScalarUndefinedError
from archytaszx.diagram.bangbox import (
    BangBoxError,
    MalformedCopyError,
    expand_concrete_boxes,
    free_mult_symbols,
    index_symbols,
    instantiate_symbol,
    substitute_count,
)
from archytaszx.diagram.graph import Diagram, Direction
from archytaszx.diagram.mixed import MixedDomainError, MixedError, double, is_pure
from archytaszx.diagram.validate import (
    ValidationReport,
    require_one_role,
    undoubled,
    validate_or_raise,
    zero_copy_dimension,
)
from archytaszx.memory import memory_errors
from archytaszx.rewrite.egraph import EGraph, SaturationLimits, SaturationReport, SaturationStop
from archytaszx.rewrite.engine import DEFAULT_GUARD, TerminationGuard
from archytaszx.rewrite.normal_form import (
    NormalForm,
    comparison_view,
    normal_form,
    same_normal_form,
    views_isomorphic,
)
from archytaszx.rewrite.rule import DimensionConstraint, RewriteError, Rule, assumed
from archytaszx.semantics.boundary import (
    DOMAIN_ERRORS,
    conflict_at,
    differ_at,
    leg_dimensions,
    never_agree,
    symbolic_mismatch,
)
from archytaszx.semantics.certificate import Certificate, CertificateError, certify, replay
from archytaszx.semantics.check import (
    DEFAULT_TOLERANCE,
    CheckAssignmentValue,
    CheckError,
    ComparisonResult,
    EntryWitness,
    EqualityMode,
    compare,
    compare_symbolic,
    find_entry_witness,
    provably_apart,
)
from archytaszx.semantics.contract_numeric import DEFAULT_MAX_ELEMENTS, ContractError
from archytaszx.semantics.contract_symbolic import (
    SymbolicContractionError,
    SymbolicTensor,
    contract_symbolic,
)
from archytaszx.semantics.denote import DenoteError
from archytaszx.semantics.induction import (
    InductionError,
    InductionResult,
    StepDischarge,
    Verdict,
    _least_offset,
    choose_index,
    prove_by_induction,
    settles_step,
)
from archytaszx.semantics.pathsum_diagram import PathSumComparison
from archytaszx.semantics.undecided import Limit

if TYPE_CHECKING:
    from archytaszx.semantics.as_written import Written
    from archytaszx.semantics.bounded_width import Settled
    from archytaszx.semantics.decision_check import ValueCheck
    from archytaszx.semantics.kernel import Theorem
    from archytaszx.semantics.restrict import Restriction
    from archytaszx.semantics.undecided import Asked
    from archytaszx.semantics.valuecount import Generalised


class DecideError(Exception):
    """Base class for all errors raised by this module."""


class DecideGrammarError(DecideError):
    """A request is malformed: a wrong argument type or an out-of-range bound."""


class ClauseError(DecideGrammarError):
    """A diagram has no expansion with a clause put in."""


class EqualityVerdict(enum.Enum):
    """What :func:`decide_general` established; the uncertified verdicts carry no proof or Lean
    refutation."""

    EQUAL = "equal"
    UNEQUAL = "unequal"
    EQUAL_UNCERTIFIED = "equal_uncertified"
    UNEQUAL_UNCERTIFIED = "unequal_uncertified"
    UNKNOWN = "unknown"


class DecisionMethod(enum.Enum):
    """The ladder rung that settled a :class:`Decision`, or ``NONE``."""

    INTERFACE = "interface"
    NORMAL_FORM = "normal_form"
    SATURATION = "saturation"
    PATH_SUM = "path_sum"
    SYMBOLIC_CONTRACTION = "symbolic_contraction"
    INDUCTION = "induction"
    ORACLE_COUNTEREXAMPLE = "oracle_counterexample"
    SYMBOLIC_WITNESS = "symbolic_witness"
    DOUBLED = "doubled"
    NONE = "none"


@dataclass(frozen=True, slots=True, eq=False)
class Decision:
    """A verdict, the rung behind it, and the evidence each rung produced.

    ``induction_reversed`` is True when :attr:`induction` was run with ``right`` as its left
    side. ``saturation`` is the saturation rung's report whenever that rung's saturation
    finished. ``witness`` is the differing entry behind a ``SYMBOLIC_WITNESS`` verdict, whose
    assignment is also :attr:`counterexample`. A restricted decision carries its
    ``restriction``, the unrestricted ``family`` decision, ``family_holds`` when that decision
    was EQUAL, the ``restricted_pair`` it decided otherwise, the counterexample in the original
    symbols as ``counterexample_original``, and the dimension floors a symbolic contraction
    needed as ``floors_used``. ``refutation`` is the Lean refutation source of an UNEQUAL
    verdict not settled by the interface; ``proof`` is the proof of an EQUAL verdict;
    ``induction_proof`` is the kernel theorem of an INDUCTION verdict whose step case was
    settled by rewriting.
    """

    verdict: EqualityVerdict
    method: DecisionMethod
    reason: str
    left_nf: NormalForm | None = None
    right_nf: NormalForm | None = None
    certificates: tuple[Certificate, ...] = ()
    counterexample: Mapping[str, CheckAssignmentValue] | None = None
    comparison: ComparisonResult | None = None
    induction: InductionResult | None = None
    samples_checked: int = 0
    assumptions: tuple[DimensionConstraint, ...] = ()
    parameters_agree: bool = True
    induction_reversed: bool = False
    saturation: SaturationReport | None = None
    witness: EntryWitness | None = None
    inner_method: DecisionMethod | None = None
    doubled: tuple[Diagram, Diagram] | None = None
    restriction: Restriction | None = None
    family: Decision | None = None
    family_holds: bool = False
    counterexample_original: Mapping[str, CheckAssignmentValue] | None = None
    restricted_pair: tuple[Diagram, Diagram] | None = None
    floors_used: Mapping[str, int] | None = None
    refutation: str | None = None
    proof: object | None = None
    induction_proof: Theorem | None = None
    stops: tuple[tuple[str, str], ...] = ()
    """One (rung, stop code) per rung tried, in ladder order."""
    base_case: Decision | None = None
    """The induction rung's base-case Decision, when the rung reached it."""
    contracted: tuple[Diagram, Diagram, SymbolicTensor, SymbolicTensor] | None = None
    """The pair a SYMBOLIC_CONTRACTION verdict decided (without parameters) and its two
    contractions."""
    instances: tuple[tuple[Mapping[str, Fraction], Decision], ...] = ()
    """Each finite-clause value combination of a restricted decision decided instance by
    instance, with its equal decision."""
    sizes: tuple[tuple[Restriction, Decision], ...] = ()
    """The sizes of a doubled decision at which neither side has a discard, each with the equal
    decision of the pair at that size."""
    general: Decision | None = None
    """The decision of the general forms, when this one is about the written sizes."""
    written: Written | None = None
    """The written sizes this decision is about, None for the general forms."""
    checks: tuple[ValueCheck, ...] = ()
    """The residue checks of a claimed equality: the pair, then each unproved leaf of its
    proof."""
    asked: Asked | None = field(default=None, repr=False, compare=False)
    """The pair and restriction an UNKNOWN is about."""
    limits: tuple[Limit, ...] = field(default=(), repr=False, compare=False)
    """What stopped each method of an UNKNOWN, one per method in ladder order."""

    @property
    def why(self) -> str:
        """For an UNKNOWN: the class of the pair, whether a complete method exists for it, the
        limit that stopped it and what to fix; else empty."""
        from archytaszx.semantics import undecided

        return undecided.of_decision(self)

    def __post_init__(self) -> None:
        """Validate the enum and text fields' types."""
        if not isinstance(self.verdict, EqualityVerdict):
            raise DecideGrammarError(f"verdict must be an EqualityVerdict, got {self.verdict!r}")
        if not isinstance(self.method, DecisionMethod):
            raise DecideGrammarError(f"method must be a DecisionMethod, got {self.method!r}")
        if not isinstance(self.reason, str):
            raise DecideGrammarError(f"reason must be a str, got {type(self.reason).__name__}")

    @property
    def decided(self) -> bool:
        """True when the verdict is EQUAL or UNEQUAL."""
        return self.verdict in (EqualityVerdict.EQUAL, EqualityVerdict.UNEQUAL)

    @property
    def holds_uncertified(self) -> bool:
        """True when the verdict is EQUAL_UNCERTIFIED or UNEQUAL_UNCERTIFIED."""
        return self.verdict in (
            EqualityVerdict.EQUAL_UNCERTIFIED,
            EqualityVerdict.UNEQUAL_UNCERTIFIED,
        )

    @property
    def claims_equal(self) -> bool:
        """True when the verdict is EQUAL or EQUAL_UNCERTIFIED."""
        return self.verdict in (EqualityVerdict.EQUAL, EqualityVerdict.EQUAL_UNCERTIFIED)

    @property
    def claims_unequal(self) -> bool:
        """True when the verdict is UNEQUAL or UNEQUAL_UNCERTIFIED."""
        return self.verdict in (EqualityVerdict.UNEQUAL, EqualityVerdict.UNEQUAL_UNCERTIFIED)


DIMENSION_SAMPLE_VALUES: tuple[int, ...] = (2, 3, 4, 1)
MULTIPLICITY_SAMPLE_VALUES: tuple[int, ...] = (0, 1, 2, 3)
_SCALAR_DEGREE_SAMPLED = 8
"""The largest count sampled for the degree of a scalar."""
PHASE_SAMPLE_VALUES: tuple[CheckAssignmentValue, ...] = (
    sp.Rational(1, 3),
    sp.Rational(1, 4),
    0,
    sp.Rational(1, 2),
)
INTEGER_SAMPLE_POOL: tuple[int, ...] = (1, 2, 0, 3, -1, 4, 5, -2, 6, 7, -3, 8)
RATIONAL_SAMPLE_POOL: tuple[CheckAssignmentValue, ...] = (
    *PHASE_SAMPLE_VALUES,
    1,
    2,
    sp.Rational(-1, 3),
    sp.Rational(-1, 4),
    -1,
    sp.Rational(-1, 2),
    -2,
)
DECIDE_SATURATION_LIMITS = SaturationLimits(
    max_iterations=3, max_enodes=128, max_applications=1024, node_margin=4
)
_MAX_GRID_PRODUCT = 4096
_NESTED: contextvars.ContextVar[bool] = contextvars.ContextVar("decide_nested", default=False)
_PHASE_TABLES: contextvars.ContextVar[bool] = contextvars.ContextVar(
    "decide_phase_tables", default=os.environ.get("ARCHYTASZX_PHASE_TABLES") != "0"
)
"""Whether :func:`decide_general` rewrites bilinear phase tables first
(:func:`~archytaszx.rewrite.phase_table.rewrite_phase_tables`); on unless the environment sets
``ARCHYTASZX_PHASE_TABLES=0``."""
_POINT_FAMILY: contextvars.ContextVar[
    tuple[Diagram, Diagram, Mapping[str, int], Diagram, Diagram] | None
] = contextvars.ContextVar("decide_point_family", default=None)
"""The unrestricted pair, the integer point values and the restricted pair of the point claim
being decided."""


class _Source(NamedTuple):
    """The pair :func:`_decide` runs on, the pair before its phase tables were rewritten, and
    the early path-sum comparison of the latter, None when there was none, and whether each
    later one gave an answer."""

    pair: tuple[Diagram, Diagram]
    original: tuple[Diagram, Diagram]
    early: PathSumComparison | str | None
    later: list[bool]

    def holds(self, left: Diagram, right: Diagram) -> bool:
        """Whether ``left`` and ``right`` are the pair."""
        return self.pair[0] is left and self.pair[1] is right


_SOURCE: contextvars.ContextVar[_Source | None] = contextvars.ContextVar(
    "decide_source", default=None
)
"""The source of the pair being decided."""
_USE_PATH_SUM: contextvars.ContextVar[bool] = contextvars.ContextVar(
    "decide_use_path_sum", default=True
)
_RESIDUAL_PATHS: contextvars.ContextVar[int | None] = contextvars.ContextVar(
    "decide_residual_paths", default=None
)
"""True inside an induction base case's :func:`decide_general`, which is not certified."""
_STEP_LADDER: tuple[StepDischarge, ...] = (
    StepDischarge.UNIFORM_REWRITE,
    StepDischarge.INDUCTION_REWRITE,
    StepDischarge.SYMBOLIC_CONTRACTION,
    StepDischarge.CHAIN_WINDOW,
    StepDischarge.TREE_WINDOW,
    StepDischarge.HYPOTHESIS_REWRITE,
)
_ORACLE_ERRORS: tuple[type[Exception], ...] = (
    *DOMAIN_ERRORS,
    CheckError,
    ContractError,
    DenoteError,
)
_NORMAL_FORM_ERRORS: tuple[type[Exception], ...] = (
    *DOMAIN_ERRORS,
    CertificateError,
    RewriteError,
)
_SYMBOLIC_ERRORS: tuple[type[Exception], ...] = (
    *DOMAIN_ERRORS,
    CheckError,
    DenoteError,
    PathSumError,
    SymbolicContractionError,
)
_SAMPLE_ERRORS: tuple[type[Exception], ...] = (*_ORACLE_ERRORS, MemoryError)
_SIZE_REFUSALS = ("ContractSizeError:", "MemoryError:")
"""How a refusal of :func:`_oracle_compare` for size begins."""
_INDUCTION_ERRORS: tuple[type[Exception], ...] = (
    *_ORACLE_ERRORS,
    InductionError,
    RewriteError,
    SymbolicContractionError,
)


def _free_symbols(diagram: Diagram) -> tuple[frozenset[str], frozenset[str], frozenset[str]]:
    """``diagram``'s free symbols split into (dimension, multiplicity, phase-or-scalar)."""
    diagram = diagram.carrier
    mults = set(free_mult_symbols(diagram))
    dims: set[str] = set()
    others: set[str] = set(diagram.scalar.free_symbols)
    for box in diagram.bang_boxes.values():
        if box.copy_scalar is not None:
            others |= box.copy_scalar.free_symbols
    for node in diagram.nodes.values():
        for port in (*node.outputs, *node.inputs):
            dims |= port.dim.free_symbols
        if node.phase is not None:
            dims |= node.phase.dim.free_symbols
            others |= node.phase.free_symbols
    dims -= mults
    others -= mults | dims | index_symbols(diagram)
    return frozenset(dims), frozenset(mults), frozenset(others)


def _symbol_table(*diagrams: Diagram) -> dict[str, frozenset[sp.Symbol]]:
    """Every free sympy symbol of ``diagrams``, grouped by name."""
    exprs: list[sp.Expr] = []
    symbols: set[sp.Symbol] = set()
    for diagram in (side.carrier for side in diagrams):
        exprs.append(diagram.scalar.to_sympy())
        for box in diagram.bang_boxes.values():
            exprs.append(box.multiplicity.to_sympy())
            if box.copy_scalar is not None:
                exprs.append(box.copy_scalar.to_sympy())
        for node in diagram.nodes.values():
            exprs.extend(port.dim.to_sympy() for port in (*node.outputs, *node.inputs))
            if node.phase is not None:
                symbols |= node.phase.sympy_symbols()
    for expr in set(exprs):
        symbols |= expr.free_symbols
    table: dict[str, set[sp.Symbol]] = {}
    for symbol in symbols:
        table.setdefault(str(symbol.name), set()).add(symbol)
    return {name: frozenset(symbols) for name, symbols in table.items()}


def counts_from_zero(*diagrams: Diagram) -> frozenset[str]:
    """The integer symbols of ``diagrams`` declared nonnegative but not positive that are no
    multiplicity and leave every dimension nonzero at 0."""
    mults: frozenset[str] = frozenset().union(*map(free_mult_symbols, diagrams))
    dims = {
        port.dim.to_sympy()
        for diagram in diagrams
        for node in diagram.nodes.values()
        for port in (*node.outputs, *node.inputs)
    }
    return frozenset(
        name
        for name, symbols in _symbol_table(*diagrams).items()
        if name not in mults
        and all(s.is_integer and s.is_nonnegative and not s.is_positive for s in symbols)
        and all(e.xreplace({s: sp.Integer(0) for s in symbols}) != 0 for e in dims)
    )


def _satisfies(value: CheckAssignmentValue, symbols: frozenset[sp.Symbol]) -> bool:
    """Whether ``value`` meets every stated sympy assumption of every symbol in ``symbols``."""
    expr = sp.sympify(value)
    for symbol in symbols:
        for key, expected in symbol.assumptions0.items():
            actual = getattr(expr, f"is_{key}", None)
            if actual is not None and bool(actual) is not bool(expected):
                return False
    return True


def _admissible(
    assignment: Mapping[str, CheckAssignmentValue], table: Mapping[str, frozenset[sp.Symbol]]
) -> bool:
    """Whether every value of ``assignment`` meets its symbol's assumptions in ``table``."""
    try:
        return all(
            _satisfies(value, table.get(name, frozenset())) for name, value in assignment.items()
        )
    except (sp.SympifyError, TypeError):
        return False


def _assumption_samples(symbols: frozenset[sp.Symbol]) -> tuple[CheckAssignmentValue, ...]:
    """Up to four pool values meeting ``symbols``' assumptions, integers for an integer symbol,
    cycled to four."""
    integer = any(symbol.is_integer for symbol in symbols)
    pool = INTEGER_SAMPLE_POOL if integer else RATIONAL_SAMPLE_POOL
    chosen = [value for value in pool if _satisfies(value, symbols)][: len(PHASE_SAMPLE_VALUES)]
    return tuple(itertools.islice(itertools.cycle(chosen), len(PHASE_SAMPLE_VALUES)))


def _floor_samples(floor: int) -> tuple[int, ...]:
    """The first four values at least ``floor`` of 2, 3, 4, 1, 5, 6, ..."""
    order = itertools.chain(DIMENSION_SAMPLE_VALUES, itertools.count(5))
    return tuple(itertools.islice((v for v in order if v >= floor), len(DIMENSION_SAMPLE_VALUES)))


def _sample_values(
    left: Diagram, right: Diagram, floors: Mapping[str, int] | None = None
) -> dict[str, tuple[CheckAssignmentValue, ...]]:
    """Every samplable free symbol of either diagram, mapped to the sample values of its role
    and assumptions, a count that is also a dimension as a dimension; a dimension with a floor in
    ``floors`` samples from that floor and its phase-vector floor."""
    dims_l, mults_l, others_l = _free_symbols(left)
    dims_r, mults_r, others_r = _free_symbols(right)
    mults = mults_l | mults_r
    dims = (dims_l | dims_r) - mults
    others = (others_l | others_r) - mults - dims
    table = _symbol_table(left, right)
    both = mults & leg_dimensions(left, right) if mults else frozenset[str]()
    values: dict[str, tuple[CheckAssignmentValue, ...]] = {}
    for name in sorted(mults | dims | others):
        if name in both:
            values[name] = DIMENSION_SAMPLE_VALUES
        elif name in mults:
            values[name] = MULTIPLICITY_SAMPLE_VALUES
        elif name in dims and floors and name in floors:
            low = max(floors[name], dimension_floors(left, right).get(name, 1))
            values[name] = _floor_samples(low)
        elif name in dims:
            values[name] = DIMENSION_SAMPLE_VALUES
        else:
            chosen = _assumption_samples(table.get(name, frozenset()))
            if chosen:
                values[name] = chosen
    return values


def sample_grid(
    left: Diagram, right: Diagram, floors: Mapping[str, int] | None = None
) -> tuple[Mapping[str, CheckAssignmentValue], ...]:
    """The default assignments over both diagrams' free symbols: diagonals first, then the
    remaining index tuples by (largest index, index sum, tuple); ``floors`` raises the samples
    of the dimensions it names."""
    values = _sample_values(left, right, floors)
    names = tuple(values)
    width = len(DIMENSION_SAMPLE_VALUES)
    if not names:
        return (MappingProxyType({}),)
    diagonals = [tuple([i] * len(names)) for i in range(width)]
    if width ** len(names) <= _MAX_GRID_PRODUCT:
        rest = sorted(
            (t for t in itertools.product(range(width), repeat=len(names)) if t not in diagonals),
            key=lambda t: (max(t), sum(t), t),
        )
    else:
        rest = [
            tuple(i if j == position else base for j in range(len(names)))
            for base in range(width)
            for position in range(len(names))
            for i in range(width)
            if i != base
        ]
    ordered: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for index_tuple in (*diagonals, *rest):
        if index_tuple not in seen:
            seen.add(index_tuple)
            ordered.append(index_tuple)
    grid = [
        MappingProxyType({name: values[name][i] for name, i in zip(names, t, strict=True)})
        for t in ordered
    ]
    top = MULTIPLICITY_SAMPLE_VALUES[-1]
    for name, degree in sorted(_phase_degrees(left, right, values).items()):
        for v in range(top + 1, degree + 1):
            point = {k: values[k][0] for k in names}
            point[name] = v
            grid.append(MappingProxyType(point))
    return tuple(grid)


def _phase_degrees(
    left: Diagram, right: Diagram, values: Mapping[str, tuple[CheckAssignmentValue, ...]]
) -> dict[str, int]:
    """Each multiplicity symbol in ``values`` sampled at :data:`MULTIPLICITY_SAMPLE_VALUES`
    mapped to the largest degree in it of a node phase polynomial, or of a term of the scalar up
    to :data:`_SCALAR_DEGREE_SAMPLED`, of ``left`` or ``right``."""
    names = {n for n, v in values.items() if v is MULTIPLICITY_SAMPLE_VALUES}
    if not names:
        return {}
    exprs: list[sp.Expr] = []
    degrees: dict[str, int] = {}
    for diagram in (left, right):
        scalar = diagram.scalar.to_sympy()
        if any(str(x) in names for x in scalar.free_symbols):
            for term in sp.Add.make_args(sp.expand(scalar)):
                for base, exponent in (f.as_base_exp() for f in sp.Mul.make_args(term)):
                    if str(base) in names and exponent.is_Integer and exponent > 0:
                        degree = min(int(exponent), _SCALAR_DEGREE_SAMPLED)
                        degrees[str(base)] = max(degrees.get(str(base), 0), degree)
        for node in diagram.carrier.nodes.values():
            pv = node.phase
            if pv is None or not pv.free_symbols & names:
                continue
            if pv.stored_rule is not None:
                exprs.append(pv.stored_rule.to_sympy_turns())
            if pv.rule is not None or pv.stored_rule is None:
                exprs.extend(ph.to_sympy_turns() for ph in pv.entries().values())
    for expr in exprs:
        for sym in expr.free_symbols:
            if str(sym) not in names:
                continue
            try:
                degree = sp.Poly(expr, sym).degree()
            except sp.PolynomialError:
                continue
            degrees[str(sym)] = max(degrees.get(str(sym), 0), degree)
    return degrees


def _family(diagram: Diagram) -> Diagram:
    """A copy of ``diagram`` with an empty parameter environment."""
    view = diagram.copy()
    view.set_parameters({})
    return view


_never_agree = _trace.traced("decide.interface")(never_agree)


def _check_args(
    left: object,
    right: object,
    rules: object,
    guard: object,
    samples: object,
    max_samples: object,
    use_symbolic: object,
    use_induction: object,
    max_depth: object,
    tolerance: object,
    max_elements: object,
    use_saturation: object,
    saturation_limits: object,
) -> None:
    """Raise DecideGrammarError on any malformed :func:`decide_general` argument."""
    for name, value in (("left", left), ("right", right)):
        if not isinstance(value, Diagram):
            raise DecideGrammarError(f"{name} must be a Diagram, got {type(value).__name__}")
    if rules is not None and (
        isinstance(rules, (str, bytes))
        or not isinstance(rules, Sequence)
        or not all(isinstance(rule, Rule) for rule in rules)
    ):
        raise DecideGrammarError("rules must be None or a Sequence of Rule")
    if not isinstance(guard, TerminationGuard):
        raise DecideGrammarError(f"guard must be a TerminationGuard, got {type(guard).__name__}")
    if samples is not None and (
        isinstance(samples, (str, bytes))
        or not isinstance(samples, Sequence)
        or not all(isinstance(sample, Mapping) for sample in samples)
    ):
        raise DecideGrammarError("samples must be None or a Sequence of Mapping")
    for name, value, low in (
        ("max_samples", max_samples, 0),
        ("max_depth", max_depth, 0),
        ("max_elements", max_elements, 1),
    ):
        if isinstance(value, bool) or not isinstance(value, int) or value < low:
            raise DecideGrammarError(f"{name} must be an int >= {low}, got {value!r}")
    for name, value in (
        ("use_symbolic", use_symbolic),
        ("use_induction", use_induction),
        ("use_saturation", use_saturation),
    ):
        if not isinstance(value, bool):
            raise DecideGrammarError(f"{name} must be a bool, got {value!r}")
    if not isinstance(saturation_limits, SaturationLimits):
        raise DecideGrammarError(
            f"saturation_limits must be a SaturationLimits, got {type(saturation_limits).__name__}"
        )
    if isinstance(tolerance, bool) or not isinstance(tolerance, (int, float)) or not tolerance >= 0:
        raise DecideGrammarError(f"tolerance must be a non-negative float, got {tolerance!r}")


@dataclass(frozen=True, slots=True)
class _OracleRun:
    """The oracle rung's outcome: evaluated samples, the first mismatch if any, and why each
    refused sample was refused."""

    evaluated: tuple[Mapping[str, CheckAssignmentValue], ...]
    mismatch: Mapping[str, CheckAssignmentValue] | None
    comparison: ComparisonResult | None
    refusals: tuple[str, ...] = ()
    deferred: tuple[Mapping[str, CheckAssignmentValue], ...] = ()
    """Samples planning more than ``max_planned`` elements, kept unevaluated."""


def _doubled_order_withheld(left: Diagram, right: Diagram) -> str | None:
    """Why two doubled diagrams cannot be compared box by box, or None: a node-scope box with
    boundary slots that lacks the sheets flag, or whose slots do not split evenly between the
    plain and conjugate halves of a boundary list."""
    for diagram in (left, right):
        for box in diagram.bang_boxes.values():
            if not box.is_node_scope:
                continue
            for refs in (diagram.boundary_outputs, diagram.boundary_inputs):
                half = len(refs) // 2
                slots = [i for i, r in enumerate(refs) if r.node_id in box.node_scope]
                if not slots:
                    continue
                plain = sum(1 for i in slots if i < half)
                if not box.sheets or 2 * half != len(refs) or 2 * plain != len(slots):
                    return (
                        "a node-scope bang box with boundary slots has no plain/conjugate "
                        "split, so expanding it after doubling would order its copies "
                        "differently from doubling after expanding"
                    )
    return None


def _oracle_stop(oracle: _OracleRun) -> str:
    """The oracle rung's stop code."""
    if oracle.mismatch is not None:
        return "mismatch"
    if not oracle.evaluated:
        return "none_evaluated"
    return "refused" if oracle.refusals else "no_mismatch"


def _symbolic_stop(reason: str, matched: bool) -> str:
    """The symbolic rung's stop code from its comparison reason."""
    if matched:
        return "equal"
    if "declined" in reason or "skipped" in reason:
        if "meets the rest" in reason:
            return "declined.box_meets_wire"
        if "budget" in reason:
            return "declined.scalar_budget"
        return "declined.other"
    if "replicated factors differ" in reason:
        return "indeterminate.replicated_factors"
    if reason.startswith("indeterminate"):
        return "indeterminate"
    return "entries_differ"


def _induction_stops(reason: str) -> list[tuple[str, str]]:
    """The induction rung's stop codes, forward and reversed, from its reason."""
    forward, _, reversed_part = reason.partition("reversed:")

    def code(text: str) -> str:
        return "base_not_proved" if "base case" in text else "step_not_discharged"

    out = [("induction", code(forward))]
    if reversed_part:
        out.append(("induction_reversed", code(reversed_part)))
    return out


class _NotWellFormed(DecideError):
    """A side of the pair, or the pair at some values, is not a well-formed diagram."""


def _fault(diagram: Diagram) -> str | None:
    """The hard-failure issues of ``diagram``, or None."""
    from archytaszx.diagram.validate import validate

    return "; ".join(issue.message for issue in validate(diagram).errors) or None


_WIRING = re.compile("unknown_node|port_|duplicate_boundary|boundary_direction")
"""How the kind of a wiring fault begins."""


def _broken(report: ValidationReport) -> str | None:
    """The wiring faults of ``report``, or None."""
    kept = (i for i in report.errors if _WIRING.match(i.kind.value))
    return "; ".join(issue.message for issue in kept) or None


def _raise_if_malformed(exc: Exception, at: Mapping[str, CheckAssignmentValue]) -> None:
    """Raise :class:`_NotWellFormed` when ``exc`` refuses a malformed diagram."""
    from archytaszx.semantics.contract_numeric import ContractValidationError

    broken = isinstance(exc, ContractValidationError) and _broken(exc.report)
    if broken or isinstance(exc, MalformedCopyError):
        where = f" at {dict(at)!r}" if at else ""
        raise _NotWellFormed(f"a side is not a well-formed diagram{where}: {exc}") from exc


def _well_formed_at(
    left: Diagram, right: Diagram, point: Mapping[str, CheckAssignmentValue]
) -> tuple[Diagram, Diagram]:
    """The pair instantiated at ``point``; :class:`_NotWellFormed` when a side is malformed,
    CheckGrammarError when it has another fault there."""
    from archytaszx.diagram.validate import validate
    from archytaszx.semantics.check import CheckGrammarError, instantiate

    try:
        pair = instantiate(left, point), instantiate(right, point)
    except MalformedCopyError as exc:
        _raise_if_malformed(exc, point)
        raise
    for name, side in zip(("left", "right"), pair, strict=True):
        if fault := _broken(validate(side)):
            why = f"the {name} side at {dict(point)!r} is not a well-formed diagram: {fault}"
            raise _NotWellFormed(why)
    for name, side in zip(("left", "right"), pair, strict=True):
        if fault := _fault(side):
            raise CheckGrammarError(f"the {name} side has no diagram at {dict(point)!r}: {fault}")
    return pair


def _refused(why: str, restrict: Restriction | str | Mapping[str, str] | None) -> Decision:
    """UNKNOWN for a pair with a malformed side."""
    from archytaszx.semantics.restrict import parse_restriction

    return Decision(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        f"{why}; no comparison is made",
        restriction=None if restrict is None else parse_restriction(restrict),
    )


@_trace.traced("decide.oracle.sample")
def _oracle_compare(
    left: Diagram,
    right: Diagram,
    assignment: Mapping[str, CheckAssignmentValue],
    table: Mapping[str, frozenset[sp.Symbol]],
    tolerance: float,
    max_elements: int,
) -> tuple[str | None, ComparisonResult | None]:
    """(refusal, mismatch): why the oracle could not evaluate ``assignment`` (None when it did),
    and its EXACT comparison's mismatch above ``tolerance * max(1, largest entry modulus)``, which
    :func:`~archytaszx.semantics.check.compare` confirms, where both sides are defined."""
    from archytaszx.semantics.defined import undefined_expression

    if not _admissible(assignment, table):
        return "breaks a symbol's assumptions", None
    try:
        result = compare(
            left,
            right,
            assignment,
            mode=EqualityMode.EXACT,
            tolerance=tolerance,
            max_elements=max_elements,
            relative=True,
        )
    except _SAMPLE_ERRORS as exc:
        _raise_if_malformed(exc, assignment)
        return f"{type(exc).__name__}: {exc}", None
    if result.matched:
        return None, None
    for side in (left, right):
        if undefined := undefined_expression(side, assignment):
            return undefined, None
    return None, result


_SIZE_GROWTH = 16
"""How many times the largest evaluated sample's size a later oracle sample may plan."""
_DEFERRED_SIZE = float(1 << 20)
"""Rung 3 evaluates samples planning at most this many elements; larger ones are deferred."""


def _planned_size(
    left: Diagram, right: Diagram, assignment: Mapping[str, CheckAssignmentValue]
) -> float:
    """The larger boundary-dimension product of the two sides instantiated at ``assignment``,
    or infinity when either does not instantiate."""
    from archytaszx.semantics.check import instantiate

    size = 1
    try:
        for diagram in (left, right):
            inst = instantiate(diagram, dict(assignment))
            product = 1
            for ref in (*inst.boundary_outputs, *inst.boundary_inputs):
                node = inst.nodes[ref.node_id]
                legs = node.outputs if ref.direction is Direction.OUTPUT else node.inputs
                product *= inst.resolve_dim(legs[ref.index].dim).to_int()
            size = max(size, product)
    except Exception:  # noqa: BLE001
        return math.inf
    try:
        return float(size)
    except OverflowError:
        return math.inf


def _interleave_degenerate(
    left: Diagram, right: Diagram, ordered: Sequence[Mapping[str, CheckAssignmentValue]]
) -> list[Mapping[str, CheckAssignmentValue]]:
    """``ordered`` with its degenerate points (a multiplicity below 1 or a dimension below 2)
    and the rest alternated, each kept in its given order, starting with the first point's
    kind."""
    dims_l, mults_l, _ = _free_symbols(left)
    dims_r, mults_r, _ = _free_symbols(right)
    mults = mults_l | mults_r
    dims = (dims_l | dims_r) - mults

    def degenerate(point: Mapping[str, CheckAssignmentValue]) -> bool:
        for name, value in point.items():
            if not isinstance(value, int) or isinstance(value, bool):
                continue
            if (name in mults and value < 1) or (name in dims and value < 2):
                return True
        return False

    low = [p for p in ordered if degenerate(p)]
    high = [p for p in ordered if not degenerate(p)]
    if not low or not high:
        return list(ordered)
    first, second = (low, high) if degenerate(ordered[0]) else (high, low)
    out: list[Mapping[str, CheckAssignmentValue]] = []
    for pair in itertools.zip_longest(first, second):
        out.extend(p for p in pair if p is not None)
    return out


@_trace.traced("decide.oracle")
def _run_oracle(
    left: Diagram,
    right: Diagram,
    candidates: Sequence[Mapping[str, CheckAssignmentValue]],
    max_samples: int,
    tolerance: float,
    max_elements: int,
    fallback_point: bool = False,
    max_planned: float = math.inf,
    by_size: bool = False,
) -> _OracleRun:
    """Compare ``left`` and ``right`` at each candidate (with ``by_size``, degenerate and other
    points alternated, each in increasing planned size; else in the given order) until
    ``max_samples`` evaluate or one mismatches; a candidate the oracle refuses, that breaks an
    assumption, or that plans more than both 16 times the largest evaluated size and 2^20
    elements is skipped, and with ``fallback_point`` the smallest admissible point is queued
    after the first refusal; a candidate planning more than ``max_planned`` elements is
    deferred unevaluated, one that does not instantiate goes to the oracle for its refusal, and
    with a finite ``max_planned`` every tensor the oracle allocates is capped at
    ``_SIZE_GROWTH * max_planned`` elements."""
    if math.isfinite(max_planned):
        max_elements = min(max_elements, int(_SIZE_GROWTH * max_planned))
    from archytaszx.semantics.defined import defined_conditions

    table, conditions = _symbol_table(left, right), defined_conditions(left, right)
    evaluated: list[Mapping[str, CheckAssignmentValue]] = []
    refusals: list[str] = []
    seen = [dict(c) for c in candidates]
    fallback = _smallest_admissible(left, right, table) if fallback_point else None
    if by_size:
        sizes = [_planned_size(left, right, c) for c in candidates]
        ordered = [c for _, c in sorted(zip(sizes, candidates), key=lambda pair: pair[0])]
        queue = _interleave_degenerate(left, right, ordered)
    else:
        queue = list(candidates)
    largest = 0.0
    deferred: list[Mapping[str, CheckAssignmentValue]] = []
    while queue:
        if len(evaluated) >= max_samples:
            break
        assignment = MappingProxyType(dict(queue.pop(0)))
        planned = _planned_size(left, right, assignment)
        if math.isfinite(planned) and planned > max_planned:
            deferred.append(assignment)
            continue
        if (
            evaluated
            and math.isfinite(planned)
            and planned > max(_SIZE_GROWTH * largest, _DEFERRED_SIZE)
        ):
            refusals.append(
                f"{dict(assignment)!r}: larger than needed (planned {planned:g} elements, "
                f"over {_SIZE_GROWTH} x the largest evaluated {largest:g})"
            )
            continue
        failed = next((c for c in conditions if c.holds(assignment) is not True), None)
        refusal, mismatch = (
            _oracle_compare(left, right, assignment, table, tolerance, max_elements)
            if failed is None
            else (failed.refusal(assignment), None)
        )
        if refusal is not None:
            refusals.append(f"{dict(assignment)!r}: {refusal}")
            if fallback is not None and dict(fallback) not in seen:
                seen.append(dict(fallback))
                queue.insert(0, fallback)
            continue
        evaluated.append(assignment)
        largest = max(largest, planned)
        if mismatch is not None:
            return _OracleRun(
                tuple(evaluated), assignment, mismatch, tuple(refusals), tuple(deferred)
            )
    return _OracleRun(tuple(evaluated), None, None, tuple(refusals), tuple(deferred))


_ADMISSIBLE_SEARCH = 64


def _smallest_admissible(
    left: Diagram, right: Diagram, table: Mapping[str, frozenset[sp.Symbol]]
) -> Mapping[str, CheckAssignmentValue] | None:
    """The point giving each free symbol its least value meeting its assumptions: a
    multiplicity from 0, or from 1 when it is a dimension too, a dimension from its floor, any
    other symbol its first sample; None when a symbol has none."""
    dims_l, mults_l, others_l = _free_symbols(left)
    dims_r, mults_r, others_r = _free_symbols(right)
    mults = mults_l | mults_r
    dims = (dims_l | dims_r) - mults
    others = (others_l | others_r) - mults - dims
    floors, legs = dimension_floors(left, right), leg_dimensions(left, right)
    point: dict[str, CheckAssignmentValue] = {}
    for name in sorted(mults | dims | others):
        symbols = table.get(name, frozenset())
        chosen: CheckAssignmentValue | None
        if name in others:
            pool = _assumption_samples(symbols)
            chosen = pool[0] if pool else None
        else:
            low = int(name in legs) if name in mults else floors.get(name, 1)
            chosen = next(
                (v for v in range(low, low + _ADMISSIBLE_SEARCH) if _satisfies(v, symbols)), None
            )
        if chosen is None:
            return None
        point[name] = chosen
    return MappingProxyType(point) if point else None


def oracle_summary(checked: int, refusals: Sequence[str]) -> str:
    """One line on an oracle run that found no mismatch: how many samples evaluated, and how
    many were refused, with the first refusal."""
    head = (
        "no oracle sample evaluated"
        if checked == 0
        else (f"no oracle mismatch in {checked} sample(s)")
    )
    if not refusals:
        return head
    return f"{head}; {len(refusals)} sample(s) refused, first at {refusals[0]}"


def interface_reason(left: Diagram, right: Diagram) -> str | None:
    """Why the interfaces of ``left`` and ``right``, as families, can never agree, or None."""
    for name, value in (("left", left), ("right", right)):
        if not isinstance(value, Diagram):
            raise DecideGrammarError(f"{name} must be a Diagram, got {type(value).__name__}")
        if value.family is not None:
            return None
    return _never_agree(_family(left), _family(right))


def interface_point(
    left: Diagram, right: Diagram, decision: Decision
) -> Mapping[str, CheckAssignmentValue] | None:
    """The first sample inside the clauses of an interface ``decision`` at which the boundaries of
    ``left`` and ``right`` differ, in the original symbols; samples at the written values first."""
    from archytaszx.semantics.restrict import Restriction, in_domain, to_original

    rr, pair = decision.restriction, decision.restricted_pair
    written = {**right.parameters, **left.parameters}
    if decision.method is not DecisionMethod.INTERFACE or (rr is None and not written):
        return None
    if rr is None:
        rr, pair = Restriction(()), (left, right)
    if pair is None:
        return None
    grid = [to_original(rr, s) for s in sample_grid(_family(pair[0]), _family(pair[1]))]
    at_written = [{s: written.get(s, v) for s, v in point.items()} for point in grid]
    for point in (*at_written, *(grid if decision.restriction is not None else ())):
        if not (in_domain(rr, point) and differ_at(left, right, point)):
            continue
        if not any(conflict_at(side, point) for side in (left, right)):
            return dict(point)
    return None


@dataclass(frozen=True, slots=True, eq=False)
class OracleRefutation:
    """The samples the oracle evaluated, and the first counterexample with its comparison."""

    evaluated: tuple[Mapping[str, CheckAssignmentValue], ...]
    counterexample: Mapping[str, CheckAssignmentValue] | None
    comparison: ComparisonResult | None
    refusals: tuple[str, ...] = ()

    @property
    def refuted(self) -> bool:
        """True when a counterexample was found."""
        return self.counterexample is not None


def refute_by_oracle(
    left: Diagram,
    right: Diagram,
    *,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
) -> OracleRefutation:
    """Rung 3 alone: compare both families at ``samples`` (default :func:`sample_grid`) until
    ``max_samples`` evaluate or one mismatches."""
    _check_args(
        left,
        right,
        None,
        DEFAULT_GUARD,
        samples,
        max_samples,
        True,
        True,
        0,
        tolerance,
        max_elements,
        True,
        DECIDE_SATURATION_LIMITS,
    )
    family_l = _family(left)
    family_r = _family(right)
    candidates = tuple(samples) if samples is not None else sample_grid(family_l, family_r)
    run = _run_oracle(
        family_l,
        family_r,
        candidates,
        max_samples,
        tolerance,
        max_elements,
        samples is None,
        by_size=samples is None,
    )
    return OracleRefutation(run.evaluated, run.mismatch, run.comparison, run.refusals)


def _confirm_mismatch(
    left: Diagram,
    right: Diagram,
    assignment: Mapping[str, CheckAssignmentValue],
    tolerance: float,
    max_elements: int,
) -> ComparisonResult | None:
    """The oracle's mismatching comparison at ``assignment`` as :func:`_oracle_compare` judges
    it, or None."""
    table = _symbol_table(left, right)
    return _oracle_compare(left, right, assignment, table, tolerance, max_elements)[1]


def dimension_floors(*diagrams: Diagram) -> dict[str, int]:
    """The least value each bare dimension symbol can take for every phase vector over it in
    ``diagrams`` to be defined: one above its largest stored index."""
    floors: dict[str, int] = {}
    for diagram in diagrams:
        for node in diagram.carrier.nodes.values():
            if node.phase is None:
                continue
            indices = [*node.phase.entries(), *node.phase.weights()]
            if not indices:
                continue
            dim = node.phase.dim.to_sympy()
            if dim.is_Symbol:
                name = str(dim.name)
                floors[name] = max(floors.get(name, 1), max(indices) + 1)
    return floors


@dataclass(frozen=True, slots=True)
class _SymbolicRun:
    """The symbolic rung's outcome: whether the contractions matched, a reason, and both
    contractions when they were built over equal boundaries."""

    matched: bool
    reason: str
    tensors: tuple[SymbolicTensor, SymbolicTensor] | None = None
    floors_used: Mapping[str, int] | None = None
    difference: Scalar | None = None
    cause: str = ""


def _merged_floors(
    left: Diagram, right: Diagram, floors: Mapping[str, int] | None
) -> dict[str, int]:
    """The phase-vector floors of both diagrams combined with ``floors`` by maximum."""
    merged = dimension_floors(left, right)
    for name, low in (floors or {}).items():
        merged[name] = max(merged.get(name, 1), low)
    return merged


@_trace.traced("decide.symbolic_contraction")
def _symbolic_match(
    left: Diagram, right: Diagram, floors: Mapping[str, int] | None = None
) -> _SymbolicRun:
    """Whether both symbolic contractions agree exactly over equal boundaries, and a reason;
    with ``floors``, compared again under them when they disagree without."""
    interface = symbolic_mismatch(left, right)
    if interface is not None:
        return _SymbolicRun(
            False,
            f"symbolic contraction skipped: {interface}",
            cause=f"the boundaries of the sides are not read as the same: {interface}",
        )
    side = "left"
    try:
        tensor_l = contract_symbolic(left)
        side = "right"
        tensor_r = contract_symbolic(right)
        side = ""
        result = compare_symbolic(
            tensor_l, tensor_r, dimension_floors=dimension_floors(left, right)
        )
        if not result.matched and floors:
            floored = compare_symbolic(
                tensor_l, tensor_r, dimension_floors=_merged_floors(left, right, floors)
            )
            if floored.matched:
                used = MappingProxyType(dict(floors))
                return _SymbolicRun(True, floored.reason, (tensor_l, tensor_r), used)
    except _SYMBOLIC_ERRORS as exc:
        return _SymbolicRun(
            False,
            f"symbolic contraction declined: {type(exc).__name__}: {exc}",
            cause=f"no closed form of the {side} side: {exc}" if side else f"not compared: {exc}",
        )
    return _SymbolicRun(
        result.matched,
        result.reason,
        (tensor_l, tensor_r),
        difference=result.difference,
        cause=f"both sides have one, and whether they are equal is open: {result.reason}",
    )


def _dimension_names(*diagrams: Diagram) -> frozenset[str]:
    """Every symbol in a leg dimension of ``diagrams``."""
    names: set[str] = set()
    for diagram in diagrams:
        for node in diagram.nodes.values():
            for leg in (*node.inputs, *node.outputs):
                names |= leg.dim.free_symbols
    return frozenset(names)


MAX_FACTOR_TERMS = 48
"""The most terms of an expression in many atoms that :func:`_integer_roots` factors."""
MAX_FACTOR_ATOMS = 8
"""The most atoms of a long expression that :func:`_integer_roots` factors."""


def _atom_count(expr: sp.Expr) -> int:
    """The number of different non-numeric bases of the factors of the terms of ``expr``."""
    return len(
        {
            factor.as_base_exp()[0] if isinstance(factor, sp.Pow) else factor
            for term in sp.Add.make_args(expr)
            for factor in sp.Mul.make_args(term)
            if not factor.is_number
        }
    )


def _integer_roots(expr: sp.Expr, symbol: sp.Symbol) -> list[int]:
    """The integer roots in ``symbol`` of the factors of ``expr`` that are polynomials in
    ``symbol`` alone; none when ``expr`` is above :data:`MAX_FACTOR_TERMS` in more than
    :data:`MAX_FACTOR_ATOMS` atoms."""
    roots: list[int] = []
    if len(sp.Add.make_args(expr)) > MAX_FACTOR_TERMS and _atom_count(expr) > MAX_FACTOR_ATOMS:
        return roots
    for factor in sp.Mul.make_args(sp.factor(expr)):
        base = factor.base if isinstance(factor, sp.Pow) and factor.exp.is_positive else factor
        if base.free_symbols != {symbol}:
            continue
        try:
            poly = sp.Poly(base, symbol)
        except sp.PolynomialError:
            continue
        roots += [int(r) for r in poly.ground_roots() if r.is_integer]
    return roots


def _congruence_constants(expr: sp.Expr, symbol: sp.Symbol) -> list[int]:
    """The nonzero integer constant terms of the arguments of the ``ModDelta`` atoms of ``expr``
    with modulus ``symbol``."""
    from archytaszx.algebra.scalar import ModDelta

    out: list[int] = []
    for atom in expr.atoms(ModDelta):
        arg, modulus = atom.args
        if modulus != symbol:
            continue
        constant = sp.expand(arg).as_coeff_Add()[0]
        if constant.is_Integer and constant != 0:
            out.append(int(constant))
    return out


def root_points(
    difference: Scalar,
    candidates: Sequence[Mapping[str, CheckAssignmentValue]],
    dimensions: frozenset[str],
) -> tuple[Mapping[str, CheckAssignmentValue], ...]:
    """Each candidate with every dimension symbol of ``difference`` raised to the smallest value
    above the integer roots of ``difference`` in it, when the candidate's value is not above,
    then to the next value not dividing every constant of the congruence atoms modulo it."""
    expr = difference.to_sympy()
    raised: dict[str, int] = {}
    constants: dict[str, list[int]] = {}
    for symbol in sorted(expr.free_symbols, key=lambda x: str(x.name)):
        name = str(symbol.name)
        if name in dimensions:
            roots = _integer_roots(expr, symbol)
            if roots:
                raised[name] = max(roots) + 1
            constants[name] = _congruence_constants(expr, symbol)
    out: list[dict[str, CheckAssignmentValue]] = []
    for candidate in candidates:
        point = dict(candidate)
        for name, low in raised.items():
            value = point.get(name)
            if isinstance(value, int) and value < low:
                point[name] = low
        for name, cs in constants.items():
            value = point.get(name)
            if isinstance(value, int) and value >= 1 and cs:
                while all(c % value == 0 for c in cs):
                    value += 1
                point[name] = value
        if point != dict(candidate) and point not in out and point not in candidates:
            out.append(point)
    return tuple(MappingProxyType(point) for point in out)


def _witness_assignments(
    left: Diagram,
    right: Diagram,
    candidates: Sequence[Mapping[str, CheckAssignmentValue]],
    restricted: Mapping[str, int] | None = None,
) -> tuple[Mapping[str, CheckAssignmentValue], ...]:
    """``candidates`` that meet every symbol's assumptions, every dimension floor and every
    floor in ``restricted``, and at which every scalar is defined and no dimensions conflict
    (:func:`~archytaszx.semantics.boundary.conflict_at`)."""
    from archytaszx.semantics.defined import defined_conditions

    table = _symbol_table(left, right)
    conditions = defined_conditions(left, right)
    floors = _merged_floors(left, right, restricted)
    return tuple(
        candidate
        for candidate in candidates
        if _admissible(candidate, table)
        and all(
            not isinstance(candidate.get(name), int) or candidate[name] >= low
            for name, low in floors.items()
        )
        and all(c.holds(candidate) for c in conditions)
        and not any(conflict_at(side, candidate) for side in (left, right))
    )


@_trace.traced("decide.counterexample_search")
@_trace.traced("decide.path_sum")
def _path_sum_rung(
    left: Diagram, right: Diagram, parameters: Mapping[str, int], *, family_only: bool = False
) -> PathSumComparison | str:
    """The path-sum rung's comparison, or why the pair is outside its class; a pair outside it
    on its symbols is compared again instantiated at ``parameters`` unless ``family_only``
    (:func:`_compare_at_point`)."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics.pathsum_diagram import compare_path_sums

    paths = _RESIDUAL_PATHS.get()
    try:
        return compare_path_sums(left, right, paths)
    except PathSumUnsupported as exc:
        why = f"path_sum: not applicable ({exc})"
    if not parameters or family_only:
        return why
    return _compare_at_point(left, right, parameters, why)


@_trace.traced("decide.counterexample_search")
@_trace.traced("decide.path_sum")
def _path_sum_point(
    left: Diagram, right: Diagram, parameters: Mapping[str, int], why: str
) -> PathSumComparison | str:
    """:func:`_compare_at_point`, traced as the path-sum rung."""
    return _compare_at_point(left, right, parameters, why)


def _compare_at_point(
    left: Diagram, right: Diagram, parameters: Mapping[str, int], why: str
) -> PathSumComparison | str:
    """The pair instantiated at ``parameters`` compared by path sums: a difference is unequal at
    that point, an agreement unknown for the family; a refused comparison gives its message
    after ``why``, the family's refusal text."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics.pathsum_diagram import compare_path_sums

    paths = _RESIDUAL_PATHS.get()
    try:
        at_l, at_r = _well_formed_at(left, right, parameters)
        found = compare_path_sums(at_l, at_r, paths)
    except (PathSumUnsupported, CheckError, *DOMAIN_ERRORS) as exc:  # type: ignore[misc]
        return f"{why}; at {dict(parameters)!r}: {exc}"
    point = tuple(sorted(parameters.items()))
    if found.status == "equal":
        return replace(
            found,
            status="unknown",
            reason=f"path_sum: equal at {dict(point)!r} only, not over the family",
            point=point,
        )
    return replace(found, reason=f"{found.reason} at {dict(point)!r}", point=point)


def _symbolic_witness(
    left: Diagram,
    right: Diagram,
    tensors: tuple[SymbolicTensor, SymbolicTensor],
    candidates: Sequence[Mapping[str, CheckAssignmentValue]],
    tolerance: float,
    floors: Mapping[str, int] | None = None,
) -> EntryWitness | None:
    """The first entry where the two contractions differ at an admissible candidate."""
    try:
        return find_entry_witness(
            *tensors, _witness_assignments(left, right, candidates, floors), tolerance=tolerance
        )
    except _SYMBOLIC_ERRORS:
        return None


def _one_sided_index(left: Diagram, right: Diagram) -> tuple[int, ...] | None:
    """A boundary index at which two concrete diagrams differ
    (:func:`~archytaszx.semantics.lean_refute.differ_at`), the support points of the first side
    with a symbolic contraction tried first; None when there is none."""
    from archytaszx.semantics.check import support_points
    from archytaszx.semantics.lean_refute import differ_at

    for side in (right, left):
        try:
            tensor = contract_symbolic(side)
        except _SYMBOLIC_ERRORS:
            continue
        names = tuple(axis.index for axis in tensor.axes)
        if tensor.is_variable_rank or not all(dim.is_concrete for dim in tensor.dims()):
            return None
        if tensor.entry.free_symbols - set(names):
            return None
        extents = tuple(dim.to_int() for dim in tensor.dims())
        for point in support_points(tensor.entry, names, extents):
            try:
                found = differ_at(left, right, point)
            except DenoteError:
                return None
            if found is not None:
                return found
        return None
    return None


def refute_by_symbolic_witness(
    left: Diagram,
    right: Diagram,
    *,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    tolerance: float = DEFAULT_TOLERANCE,
) -> EntryWitness | None:
    """The symbolic witness search alone, at ``samples`` (default :func:`sample_grid`); None
    when the contractions are unavailable, agree, or no differing entry is found."""
    _check_args(
        left,
        right,
        None,
        DEFAULT_GUARD,
        samples,
        0,
        True,
        True,
        0,
        tolerance,
        1,
        True,
        DECIDE_SATURATION_LIMITS,
    )
    family_l = _family(left)
    family_r = _family(right)
    run = _symbolic_match(family_l, family_r)
    if run.matched or run.tensors is None:
        return None
    candidates = tuple(samples) if samples is not None else sample_grid(family_l, family_r)
    return _symbolic_witness(family_l, family_r, run.tensors, candidates, tolerance)


@dataclass(frozen=True, slots=True)
class _SaturationRun:
    """The saturation rung's outcome: its report, the edge certificates and their ``DEFERRED``
    constraints when the sides merged, and a reason."""

    report: SaturationReport | None
    certificates: tuple[Certificate, ...] | None
    assumptions: tuple[DimensionConstraint, ...]
    reason: str
    cause: str = ""


def _saturation_limit(report: SaturationReport, limits: SaturationLimits) -> str:
    """What ended a rewriting search that reached no common diagram."""
    stop = report.stop_reason
    if stop is SaturationStop.ITERATION_LIMIT:
        return f"stopped after max_iterations = {limits.max_iterations} rounds (saturation_limits)"
    if stop is SaturationStop.APPLICATION_LIMIT:
        most = limits.max_applications
        return f"stopped after max_applications = {most} rule uses (saturation_limits)"
    if stop is SaturationStop.ENODE_LIMIT:
        return (
            f"stopped at the limit of stored diagrams (max_enodes = {limits.max_enodes} in "
            "saturation_limits, or their total size)"
        )
    text = "the rewrite rules lead to no diagram that both sides reach"
    if report.pruned:
        text += (
            f" ({report.pruned} result(s) more than node_margin = {limits.node_margin} nodes "
            "above the larger side were left out)"
        )
    return text


@_trace.traced("decide.saturation")
def _run_saturation(
    left: Diagram, right: Diagram, rules: Sequence[Rule] | None, limits: SaturationLimits
) -> _SaturationRun:
    """Saturate an e-graph rooted at ``left`` and ``right``, then certify and replay every edge
    of the path between them."""
    graph = EGraph()
    report: SaturationReport | None = None
    try:
        first = graph.add(left)
        second = graph.add(right)
        report = graph.saturate(rules, limits=limits)
        edges = graph.explain(first, second)
        if edges is None:
            return _SaturationRun(
                report,
                None,
                (),
                f"no merge after {report.iterations} round(s) and {len(graph)} e-node(s), "
                f"stopped by {report.stop_reason.value}",
                _saturation_limit(report, limits),
            )
        certificates: list[Certificate] = []
        for position, edge in enumerate(edges):
            certificate = certify(
                graph.diagram(edge.parent),
                [edge.result],
                label=f"saturation edge {position}: {edge.rule_name}",
            )
            replayed = replay(certificate, rediscover=False)
            if not replayed.reproduced:
                return _SaturationRun(
                    report, None, (), f"edge {position} did not replay: {replayed.reason}"
                )
            child = comparison_view(graph.diagram(edge.child))
            if not views_isomorphic(comparison_view(certificate.final), child):
                return _SaturationRun(
                    report, None, (), f"edge {position} does not reach its child e-node"
                )
            certificates.append(certificate)
    except _NORMAL_FORM_ERRORS as exc:
        return _SaturationRun(report, None, (), f"failed: {type(exc).__name__}: {exc}")
    deferred = assumed(
        c
        for certificate in certificates
        for step in certificate.steps
        for c in step.dimension_constraints
    )
    reason = f"{len(edges)} edge(s)" if edges else "0 edge(s), both sides one e-node"
    return _SaturationRun(report, tuple(certificates), deferred, reason)


def _induction_assumptions(
    base: Decision, result: InductionResult
) -> tuple[DimensionConstraint, ...]:
    """``base``'s assumptions, then every assumed dimension equation of ``result``'s tier
    steps, by :func:`assumed`."""
    steps = (c for tier in result.tiers for step in tier.steps for c in step.dimension_constraints)
    return assumed((*base.assumptions, *steps))


def _instantiate_index(diagram: Diagram, index: str, value: int) -> Diagram:
    """``diagram`` with multiplicity ``index`` set to ``value`` in boxes, scalar, copy scalars,
    phases and leg dimensions."""
    if index in free_mult_symbols(diagram):
        diagram = instantiate_symbol(diagram, index, value)
    else:
        diagram = substitute_count(diagram, index, value)
    validate_or_raise(diagram)
    return diagram


def _restrict_samples(
    samples: Sequence[Mapping[str, CheckAssignmentValue]],
    index: str,
    left: Diagram,
    right: Diagram,
) -> tuple[Mapping[str, CheckAssignmentValue], ...]:
    """``samples`` without ``index`` and cut to the free symbols of ``left`` and ``right``,
    deduplicated in order."""
    names = set(_sample_values(left, right)) - {index}
    restricted: list[Mapping[str, CheckAssignmentValue]] = []
    for sample in samples:
        cut = MappingProxyType({k: v for k, v in sample.items() if k in names})
        if cut not in restricted:
            restricted.append(cut)
    return tuple(restricted)


def _base_witness(
    left: Diagram,
    right: Diagram,
    index: str,
    base: int,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    tolerance: float,
    max_elements: int,
) -> dict[str, CheckAssignmentValue]:
    """The first evaluated sample, ``index`` dropped, at which the oracle evaluates both sides
    with ``index`` set to ``base``; empty when none does."""
    for sample in evaluated:
        witness = {name: value for name, value in sample.items() if name != index}
        try:
            compare(
                left,
                right,
                {**witness, index: base},
                tolerance=tolerance,
                max_elements=max_elements,
                confirm=False,
            )
        except _SAMPLE_ERRORS:
            continue
        return witness
    return {}


@memory_errors
def decide_general(
    left: Diagram,
    right: Diagram,
    *,
    rules: Sequence[Rule] | None = None,
    guard: TerminationGuard = DEFAULT_GUARD,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None = None,
    max_samples: int = 24,
    use_symbolic: bool = True,
    use_induction: bool = True,
    max_depth: int = 2,
    tolerance: float = DEFAULT_TOLERANCE,
    max_elements: int = DEFAULT_MAX_ELEMENTS,
    use_saturation: bool = True,
    saturation_limits: SaturationLimits = DECIDE_SATURATION_LIMITS,
    mixed: bool = False,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    describe: Callable[[Diagram], str] | None = None,
    prove_equal: bool = True,
    use_path_sum: bool = True,
    family_first: bool = True,
    enumerate_residual: bool = False,
    max_residual_paths: int = 6,
    value_check: bool = True,
    check_seed: int | None = None,
) -> Decision:
    """Decide whether ``left`` and ``right`` are equal for every value of their free symbols,
    or for the values ``restrict`` covers; ``describe`` gives the Lean refutation's and the
    proof's diagram comments.

    Runs the module docstring's ladder; ``samples`` replaces :func:`sample_grid` for the
    oracle rung and, cut to its symbols, for the induction base case; ``max_depth`` bounds
    nested induction; ``rules`` also replaces the saturation rung's default rules. The
    induction step is tried left-to-right, then right-to-left. When either side has a
    discard, or ``mixed`` is set, the ladder runs on both doubled diagrams and the decision
    is ``DOUBLED``, the rung that settled it in ``inner_method``. A restriction with clauses
    runs :func:`decide_restricted`. ``prove_equal=False`` leaves EQUAL unproved and unchanged;
    ``use_path_sum=False`` turns the path-sum rung off; ``family_first=False`` decides a
    restricted claim on the restricted pair alone; ``enumerate_residual=True`` lets the
    path-sum rung evaluate residual sums of at most ``max_residual_paths`` path variables
    exactly at boundary points, for an UNEQUAL only. A claimed equality is compared at random
    values (:mod:`~archytaszx.semantics.decision_check`) and becomes UNKNOWN when its sides
    differ; ``value_check=False`` turns this off and ``check_seed`` replaces its seed.
    """
    from archytaszx.semantics import decision_check

    if not isinstance(value_check, bool):
        raise DecideGrammarError(f"value_check must be a bool, got {value_check!r}")
    if check_seed is not None and (isinstance(check_seed, bool) or not isinstance(check_seed, int)):
        raise DecideGrammarError(f"check_seed must be an int, got {check_seed!r}")
    if not isinstance(family_first, bool):
        raise DecideGrammarError(f"family_first must be a bool, got {family_first!r}")
    if not isinstance(prove_equal, bool):
        raise DecideGrammarError(f"prove_equal must be a bool, got {prove_equal!r}")
    if not isinstance(use_path_sum, bool):
        raise DecideGrammarError(f"use_path_sum must be a bool, got {use_path_sum!r}")
    if not isinstance(enumerate_residual, bool):
        raise DecideGrammarError(f"enumerate_residual must be a bool, got {enumerate_residual!r}")
    if (
        isinstance(max_residual_paths, bool)
        or not isinstance(max_residual_paths, int)
        or max_residual_paths < 0
    ):
        raise DecideGrammarError(
            f"max_residual_paths must be a nonnegative int, got {max_residual_paths!r}"
        )
    if zero := zero_copy_dimension(*(x for x in (left, right) if isinstance(x, Diagram))):
        raise DecideGrammarError(zero)
    if any(isinstance(side, Diagram) and side.family is not None for side in (left, right)):
        try:
            return _decide_general_boxes(
                left,
                right,
                restrict,
                lambda a, b, rest: decide_general(
                    a,
                    b,
                    rules=rules,
                    guard=guard,
                    samples=samples,
                    max_samples=max_samples,
                    use_symbolic=use_symbolic,
                    use_induction=use_induction,
                    max_depth=max_depth,
                    tolerance=tolerance,
                    max_elements=max_elements,
                    use_saturation=use_saturation,
                    saturation_limits=saturation_limits,
                    mixed=mixed,
                    restrict=rest,
                    describe=describe,
                    prove_equal=prove_equal,
                    use_path_sum=use_path_sum,
                    family_first=family_first,
                    enumerate_residual=enumerate_residual,
                    max_residual_paths=max_residual_paths,
                    value_check=value_check,
                    check_seed=check_seed,
                ),
            )
        except _NotWellFormed as exc:
            return _refused(str(exc), restrict)
    for name, side in (("left", left), ("right", right)):
        if isinstance(side, Diagram) and (fault := _fault(side)):
            return _refused(f"the {name} side is not a well-formed diagram: {fault}", restrict)
        if value_check and isinstance(side, Diagram) and (fault := undoubled(side)):
            return _refused(f"the {name} side has {fault}", restrict)
    token = _USE_PATH_SUM.set(use_path_sum)
    residual = _RESIDUAL_PATHS.set(max_residual_paths if enumerate_residual else None)
    try:
        with decision_check.suspended():
            decision = _decide_equal(
                left,
                right,
                rules=rules,
                guard=guard,
                samples=samples,
                max_samples=max_samples,
                use_symbolic=use_symbolic,
                use_induction=use_induction,
                max_depth=max_depth,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
                mixed=mixed,
                restrict=restrict,
                describe=describe,
                prove_equal=prove_equal,
                family_first=family_first,
            )
        _check_counterexample(decision, left, right)
    except _NotWellFormed as exc:
        return _refused(str(exc), restrict)
    except (BangBoxError, DecideGrammarError) as exc:
        counts = isinstance(exc, BangBoxError) or isinstance(exc.__cause__, BangBoxError)
        refused = count_not_allowed(left, right, restrict) if counts else None
        if refused is None and isinstance(exc, ClauseError):
            refused = _no_diagram(str(exc), restrict)
        if refused is None:
            raise
        return refused
    finally:
        _RESIDUAL_PATHS.reset(residual)
        _USE_PATH_SUM.reset(token)
    decision = _where_defined(decision, left, right)
    if not value_check:
        return _asked(decision, left, right, restrict)
    decision = _at_box_floors(decision, left, right)
    seeded = decision_check.SEED.set(
        decision_check.SEED.get() if check_seed is None else check_seed
    )
    try:
        decision = decision_check.checked(decision, left, right, channels=mixed)
    finally:
        decision_check.SEED.reset(seeded)
    return _asked(decision, left, right, restrict)


def _check_counterexample(decision: Decision, left: Diagram, right: Diagram) -> None:
    """Raise :class:`_NotWellFormed` when a side is malformed at an UNEQUAL's point."""
    if decision.verdict is not EqualityVerdict.UNEQUAL or decision.counterexample is None:
        return
    pair = decision.restricted_pair or (left, right)
    if any(side.family is not None for side in pair):
        return
    try:
        _well_formed_at(*pair, decision.counterexample)
    except (CheckError, *DOMAIN_ERRORS):  # type: ignore[misc]
        return


def _asked(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str] | None,
) -> Decision:
    """``decision``, an UNKNOWN holding the pair and restriction it is about."""
    from archytaszx.semantics.restrict import parse_restriction
    from archytaszx.semantics.undecided import Asked

    if decision.verdict is not EqualityVerdict.UNKNOWN or decision.asked is not None:
        return decision
    at = None if restrict is None else parse_restriction(restrict)
    return replace(decision, asked=Asked(left, right, at))


def general_reason(*diagrams: Diagram) -> str:
    """The counts that keep the general boxes of ``diagrams`` symbolic, as a sentence."""
    from archytaszx.semantics.box_scalars import unmatched

    names = sorted({n for d in diagrams if d.family is not None for n in d.family.open})
    part = unmatched(*diagrams) if len(diagrams) == 2 else None
    held = f" ({part})" if part else ""
    return (
        f"general boxes with symbolic {', '.join(names)}: "
        f"no rule decides them for every value{held}; "
        f"give values, for example {names[0]} = 3"
    )


def numbers_put_in(
    left: Diagram, right: Diagram, restrict: Restriction | str | Mapping[str, str] | None
) -> tuple[tuple[Diagram, Diagram], Restriction, Restriction]:
    """The pair with the ``=`` clauses of ``restrict`` put in, those clauses, and the others."""
    from archytaszx.semantics.restrict import EQ, Restriction, parse_restriction, subst_pair
    from archytaszx.semantics.restrict import validate as validate_restriction

    clauses = parse_restriction(restrict).clauses
    fixed = Restriction(tuple(c for c in clauses if c.form == EQ))
    rest = Restriction(tuple(c for c in clauses if c.form != EQ))
    if fixed.empty:
        return (left, right), fixed, rest
    fixed = validate_restriction(fixed, left, right)
    return subst_pair(left, right, fixed), fixed, rest


_FEW_NODES = 64


def _least_points(left: Diagram, right: Diagram) -> list[dict[str, int]]:
    """The least counts at which every general box has a copy, and the least ones allowed."""
    from archytaszx.semantics.decision_check import least_counts

    found = [least_counts(left, right, filled) for filled in (True, False)]
    out: list[dict[str, int]] = []
    for at in found:
        if at is not None and at not in out:
            out.append(at)
    return out


def _least_samples(
    left: Diagram, right: Diagram, samples: tuple[Mapping[str, CheckAssignmentValue], ...]
) -> tuple[Mapping[str, CheckAssignmentValue], ...]:
    """The other values of ``samples`` at the :func:`_least_points`, and at those with one count
    larger by 1."""
    points = [
        point
        for least in _least_points(left, right)
        for point in (least, *({**least, n: least[n] + 1} for n in least))
    ]
    names = {n for d in (left, right) if d.family is not None for n in d.family.counts}
    out: list[Mapping[str, CheckAssignmentValue]] = []
    for point in points:
        for s in samples:
            new = {**{k: v for k, v in s.items() if k not in names}, **point}
            if new not in out:
                out.append(new)
    return tuple(MappingProxyType(dict(s)) for s in out)


def _refuted_at_least_counts(
    left: Diagram,
    right: Diagram,
    rest: Restriction,
    again: Callable[[Diagram, Diagram, Restriction | None], Decision],
) -> tuple[Mapping[str, int], Decision] | None:
    """The point and the UNEQUAL decision of ``again`` at one of the :func:`_least_points` and
    every dimension 2 or 3, or the least two its phases take, for sides of at most
    :data:`_FEW_NODES` nodes."""
    from archytaszx.semantics.restrict import Restriction

    dims = {n for d in (left, right) if d.family is not None for n in d.family.dims}
    low = dimension_floors(left, right)
    for least, more in itertools.product(_least_points(left, right), (0, 1)):
        at = {**least, **{n: max(low.get(n, 1), 2) + more for n in sorted(dims)}}
        if not all(c.contains(at[c.symbol]) for c in rest.clauses if c.symbol in at):
            continue
        try:
            pair = left.substitute(at), right.substitute(at)
        except DOMAIN_ERRORS:
            continue
        if any(d.family is not None or len(d.nodes) > _FEW_NODES for d in pair):
            continue
        clauses = tuple(c for c in rest.clauses if c.symbol not in at)
        found = again(*pair, Restriction(clauses) if clauses else None)
        if found.verdict is EqualityVerdict.UNEQUAL:
            return at, found
    return None


def _decide_open_counts(
    left: Diagram,
    right: Diagram,
    at: Restriction,
    rest: Restriction,
    again: Callable[[Diagram, Diagram, Restriction | None], Decision],
) -> Decision:
    """EQUAL with a kernel proof, else UNEQUAL at sampled counts or by ``again`` at the least
    ones, else UNKNOWN; ``at`` is what was put in, ``rest`` the clauses the samples keep to."""
    from archytaszx.semantics.restrict import Restriction
    from archytaszx.semantics.restrict import validate as validate_restriction

    fixed = {c.symbol: c.c for c in at.clauses}
    where = f"at {at.text()}: " if fixed else ""
    from archytaszx.semantics.family_proof import general_proof

    def equal(proof: Theorem) -> Decision:
        names = ", ".join(proof.variables)
        return Decision(
            EqualityVerdict.EQUAL,
            DecisionMethod.INDUCTION if proof.size() > 1 else DecisionMethod.NORMAL_FORM,
            f"{where}the general boxes agree for every allowed {names}",
            proof=proof,
            restriction=None if at.empty else at,
            restricted_pair=None if at.empty else (left, right),
        )

    proof = general_proof(left, right, ())
    if proof is not None:
        return equal(proof)
    grid = sample_grid(left, right)
    if not rest.empty:
        rest = validate_restriction(rest, left, right)
    for samples in (grid, _least_samples(left, right, grid)):
        kept = [
            s
            for s in samples
            if all(c.symbol not in s or c.contains(s[c.symbol]) for c in rest.clauses)
        ]
        run = _run_oracle(
            left, right, kept, 24, DEFAULT_TOLERANCE, DEFAULT_MAX_ELEMENTS, by_size=True
        )
        if run.mismatch is not None:
            break
    if run.mismatch is None:
        stopped: list[str] = []
        proof = general_proof(left, right, stopped=stopped)
        if proof is not None:
            return equal(proof)
        refuted = _refuted_at_least_counts(left, right, rest, again)
        if refuted is not None:
            values, found = refuted
            point = {**values, **(found.counterexample_original or found.counterexample or {})}
            shown = ", ".join(f"{n} = {v}" for n, v in values.items())
            both = Restriction((*at.clauses, *rest.clauses))
            return replace(
                found,
                reason=f"{where}general boxes expanded at {shown}: {found.reason}",
                counterexample=MappingProxyType(point),
                counterexample_original=MappingProxyType({**fixed, **point}),
                restriction=None if both.empty else both,
            )
        from archytaszx.semantics.undecided import general_boxes

        return Decision(
            EqualityVerdict.UNKNOWN,
            DecisionMethod.NONE,
            general_reason(left, right),
            asked=general_boxes((left, right), searched=True, stopped=stopped),
        )
    said = run.comparison.reason if run.comparison is not None else ""
    return Decision(
        EqualityVerdict.UNEQUAL,
        DecisionMethod.ORACLE_COUNTEREXAMPLE,
        f"{where}general boxes expanded, oracle mismatch at {dict(run.mismatch)!r}: {said}",
        counterexample=run.mismatch,
        counterexample_original=MappingProxyType({**fixed, **run.mismatch}),
        comparison=run.comparison,
        samples_checked=len(run.evaluated),
        restriction=None if at.empty and rest.empty else Restriction((*at.clauses, *rest.clauses)),
    )


def _decide_general_boxes(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str] | None,
    again: Callable[[Diagram, Diagram, Restriction | None], Decision],
) -> Decision:
    """The decision of ``again`` on the pair with the ``=`` clauses of ``restrict`` put in, UNKNOWN
    while a side keeps a general box."""
    from archytaszx.semantics.decision_check import checked

    try:
        pair, at, rest = numbers_put_in(left, right, restrict)
    except ClauseError as exc:
        return _no_diagram(str(exc), restrict)
    if any(side.family is not None for side in pair):
        found = _where_defined(_decide_open_counts(*pair, at, rest, again), *pair)
        return checked(found, *pair)
    found = again(*pair, None if rest.empty else rest)
    point = found.counterexample_original or found.counterexample
    return replace(
        found,
        reason=f"at {at.text()}, general boxes expanded: {found.reason}",
        restricted_pair=found.restricted_pair or pair,
        restriction=found.restriction or at,
        counterexample_original=(
            None
            if point is None
            else MappingProxyType({**{c.symbol: c.c for c in at.clauses}, **point})
        ),
    )


def count_not_allowed(
    left: Diagram, right: Diagram, restrict: Restriction | str | Mapping[str, str] | None
) -> Decision | None:
    """UNKNOWN when putting in the clauses of ``restrict`` gives a box a negative or fractional
    count, else None."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics import restrict as R
    from archytaszx.semantics.defined import counts_where

    if restrict is None:
        return None
    clauses = R.parse_restriction(restrict)
    clauses = R.Restriction(tuple(c for c in clauses.clauses if c.form == R.EQ))
    if clauses.empty:
        return None
    try:
        clauses = R.validate(clauses, left, right)
        counts_where(left, right, clauses)
    except DecideGrammarError:
        return None
    except kernel.KernelError as exc:
        return Decision(
            EqualityVerdict.UNKNOWN,
            DecisionMethod.NONE,
            f"{exc}, so there is no diagram",
            restriction=clauses,
        )
    return None


def _at_box_floors(decision: Decision, left: Diagram, right: Diagram) -> Decision:
    """``decision``, an EQUAL naming the least counts at which no box of either side has a
    negative count, UNKNOWN when none are found."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.defined import counts_where

    if not decision.claims_equal:
        return decision
    try:
        note = counts_where(left, right, decision.restriction)
    except kernel.KernelError as exc:
        return Decision(
            EqualityVerdict.UNKNOWN,
            DecisionMethod.NONE,
            f"{exc}; at sizes without a negative count: {decision.reason}",
            parameters_agree=decision.parameters_agree,
        )
    return replace(decision, reason=decision.reason + note) if note else decision


def _where_defined(decision: Decision, left: Diagram, right: Diagram) -> Decision:
    """``decision``, an EQUAL naming the values at which every scalar of the pair is defined."""
    from archytaszx.semantics.defined import holds_where

    note = holds_where(left, right, decision.restriction) if decision.claims_equal else ""
    return replace(decision, reason=decision.reason + note) if note else decision


@memory_errors
def decide_equal(
    left: Diagram,
    right: Diagram,
    *,
    restrict: Restriction | str | Mapping[str, str] | None = None,
    **options: Any,
) -> Decision:
    """Decide whether ``left`` and ``right`` are equal at the sizes they are written with: the
    :func:`decide_general` decision, with its options, when it settles these, else the
    decision at them with the first one as :attr:`Decision.general`."""
    from archytaszx.semantics import as_written
    from archytaszx.semantics.restrict import parse_restriction

    clauses = None if restrict is None else parse_restriction(restrict)
    if isinstance(left, Diagram) and isinstance(right, Diagram):
        require_one_role(left, right)
    left, right, clauses = as_written.kept_apart(left, right, clauses, names=False)
    general = decide_general(left, right, restrict=clauses, **options)
    options.pop("family_first", None)
    if options.get("samples"):
        del options["samples"]
    return as_written.decided(
        left,
        right,
        clauses,
        general,
        lambda a, b, at: decide_general(a, b, restrict=at, family_first=False, **options),
    )


def _extended(diagram: Diagram) -> bool:
    """Whether ``diagram`` holds a chain, indexed or copy-scalar bang box."""
    return any(box.is_extended for box in diagram.bang_boxes.values())


def _no_diagram(why: str, restrict: Restriction | str | Mapping[str, str] | None) -> Decision:
    """UNKNOWN for a pair with a side that is no diagram at the numbers put in."""
    from archytaszx.semantics.restrict import parse_restriction

    return Decision(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        f"{why}, so there is no diagram",
        restriction=None if restrict is None else parse_restriction(restrict),
    )


def _no_expansion(why: str, restrict: Restriction | str | Mapping[str, str] | None) -> Decision:
    """UNKNOWN for a pair with a box whose written number of copies cannot be made."""
    from archytaszx.semantics.restrict import parse_restriction

    return Decision(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        f"a box with a written number of copies has no expansion: {why}",
        restriction=None if restrict is None else parse_restriction(restrict),
    )


def _decide_equal(
    left: Diagram,
    right: Diagram,
    *,
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    use_symbolic: bool,
    use_induction: bool,
    max_depth: int,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
    mixed: bool,
    restrict: Restriction | str | Mapping[str, str] | None,
    describe: Callable[[Diagram], str] | None,
    prove_equal: bool,
    family_first: bool = True,
) -> Decision:
    """:func:`decide_general` after its own argument checks."""
    _check_args(
        left,
        right,
        rules,
        guard,
        samples,
        max_samples,
        use_symbolic,
        use_induction,
        max_depth,
        tolerance,
        max_elements,
        use_saturation,
        saturation_limits,
    )
    options: dict[str, object] = {
        "rules": rules,
        "guard": guard,
        "samples": samples,
        "max_samples": max_samples,
        "use_symbolic": use_symbolic,
        "use_induction": use_induction,
        "max_depth": max_depth,
        "tolerance": tolerance,
        "max_elements": max_elements,
        "use_saturation": use_saturation,
        "saturation_limits": saturation_limits,
        "mixed": mixed,
    }
    if _extended(left) or _extended(right):
        try:
            left, right = expand_concrete_boxes(left), expand_concrete_boxes(right)
        except BangBoxError as exc:
            return _no_expansion(str(exc), restrict)
        except (PhaseUndefinedError, ScalarUndefinedError) as exc:
            return _no_diagram(f"{exc} in one of the copies", restrict)
        except (DimensionError, PhaseError, ScalarError) as exc:
            return _no_expansion(f"{exc} at one of the copies", restrict)
    settled = _congruence_first(left, right) if restrict is None and not mixed else None
    if settled is not None:
        return _certify(settled, left, right, describe, prove_equal)
    early = _compare_early(left, right) if restrict is None else None
    if isinstance(early, PathSumComparison) and _entries_differ(early):
        return _certify(_entry_decision(early, True), left, right, describe, prove_equal)
    rewritten: tuple[str, ...] = ()
    if _PHASE_TABLES.get():
        from archytaszx.rewrite.phase_table import rewrite_phase_tables

        left_rw, notes_l = rewrite_phase_tables(left)
        right_rw, notes_r = rewrite_phase_tables(right)
        rewritten = (*(f"left {n}" for n in notes_l), *(f"right {n}" for n in notes_r))
    pair = (left_rw, right_rw) if rewritten else (left, right)
    source = _Source(pair, (left, right), early, [])
    token = _SOURCE.set(source)
    try:
        raw = _decide_rewritten(
            *pair,
            restrict,
            family_first,
            describe,
            prove_equal,
            options,
            certify=not rewritten,
        )
    finally:
        _SOURCE.reset(token)
    if not rewritten:
        return raw
    lifted = _lift_tables(raw, left, right, left_rw, right_rw, describe, prove_equal)
    if lifted is None:
        token = _SOURCE.set(source._replace(pair=(left, right)))
        try:
            return _decide_rewritten(
                left, right, restrict, family_first, describe, prove_equal, options
            )
        finally:
            _SOURCE.reset(token)
    return replace(
        lifted,
        stops=(("rewrite", "phase_table:pair"), *lifted.stops),
        reason=f"{lifted.reason}; phase tables rewritten exactly: {'; '.join(rewritten)}",
    )


def _lift_tables(
    raw: Decision,
    left: Diagram,
    right: Diagram,
    left_rw: Diagram,
    right_rw: Diagram,
    describe: Callable[[Diagram], str] | None,
    prove_equal: bool,
) -> Decision | None:
    """The uncertified decision ``raw`` of the phase-table rewrites ``left_rw = right_rw``
    certified for ``left = right``: an EQUAL proof joined to both sides' table steps, an
    UNEQUAL refutation built on the original pair; None for a restricted, doubled or
    undecided ``raw`` and when either certificate fails."""
    from archytaszx.semantics import kernel

    if raw.restriction is not None or raw.doubled is not None:
        return None
    if raw.verdict is EqualityVerdict.UNEQUAL:
        done = _certify(raw, left, right, describe, prove_equal)
        return done if done.verdict is EqualityVerdict.UNEQUAL else None
    if raw.verdict is not EqualityVerdict.EQUAL:
        return None
    if _NESTED.get() or not prove_equal:
        return raw
    done = _certify(raw, left_rw, right_rw, describe, prove_equal)
    if done.verdict is not EqualityVerdict.EQUAL or done.proof is None:
        return None
    try:
        middle = kernel.check(done.proof)
        joined = kernel.trans(
            kernel.phase_tables(left),
            kernel.trans(middle, kernel.symm(kernel.phase_tables(right))),
        )
    except kernel.KernelError:
        return None
    return replace(done, proof=joined)


def _decide_rewritten(
    left: Diagram,
    right: Diagram,
    restrict: Restriction | str | Mapping[str, str] | None,
    family_first: bool,
    describe: Callable[[Diagram], str] | None,
    prove_equal: bool,
    options: dict[str, object],
    certify: bool = True,
) -> Decision:
    """The restricted or plain decision of ``left`` and ``right``, certified when
    ``certify``."""
    if restrict is not None:
        from archytaszx.semantics.restrict import parse_restriction, validate

        restriction = validate(parse_restriction(restrict), left, right)
        if not restriction.empty:
            decision = decide_restricted(
                left, right, restriction, family_first=family_first, **options
            )
            return (
                _finished(decision, left, right, describe, prove_equal, options)
                if certify
                else decision
            )
    decision = _decide(left, right, floors=None, **options)  # type: ignore[arg-type]
    decision = _settle_sizes(decision, left, right, None, options)
    if not certify:
        return decision
    return _finished(decision, left, right, describe, prove_equal, options)


def _finished(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None,
    prove_equal: bool,
    options: Mapping[str, object],
) -> Decision:
    """``decision`` certified, or when undecided the UNEQUAL one at a size read from its terms
    (:func:`~archytaszx.semantics.constructed.refuted`)."""
    from archytaszx.semantics.constructed import refuted

    if (
        decision.verdict is EqualityVerdict.UNKNOWN
        and not _NESTED.get()
        and options.get("use_symbolic")
        and options.get("samples") is None
        and not options.get("mixed")
    ):
        with _trace.span("decide.constructed_size"):
            found = refuted(left, right, decision, describe)
        if found is not None and found.verdict is EqualityVerdict.UNEQUAL:
            return found
        decision = found or decision
        with _trace.span("decide.ranges"):
            decision = _over_ranges(decision, left, right)
        if decision.claims_equal:
            return decision
    return _certify(decision, left, right, describe, prove_equal)


def _over_ranges(decision: Decision, left: Diagram, right: Diagram) -> Decision:
    """EQUAL when both sides of the UNKNOWN ``decision`` with their boxes read as index ranges
    have a proof (:func:`~archytaszx.semantics.kernel.ranged`), else ``decision`` with what stopped
    that."""
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.semantics import kernel
    from archytaszx.semantics.box_listed import range_pair
    from archytaszx.semantics.family_proof import general_proof
    from archytaszx.semantics.undecided import Limit

    def stopped(cause: str) -> Decision:
        return replace(decision, limits=(*decision.limits, Limit("index ranges", cause)))

    restricted = decision.restriction is not None and not decision.restriction.empty
    if restricted or not (left.bang_boxes and right.bang_boxes):
        return decision
    cut: list[str] = []
    try:
        found = general_proof(*range_pair(left, right), stopped=cut)
        if found is None:
            where = f" (the search was cut off at {cut[0]})" if cut else ""
            return stopped(f"the rules for general boxes give no proof{where}")
        proof = kernel.ranged(found, left, right)
    except (PathSumUnsupported, kernel.KernelError) as exc:
        return stopped(f"the boxes have no such reading with a Lean proof: {exc}")
    names = ", ".join(proof.variables)
    return Decision(
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION if proof.size() > 2 else DecisionMethod.NORMAL_FORM,
        f"the boxes read as index ranges agree for every allowed {names}",
        proof=proof,
    )


def _settle_sizes(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    options: dict[str, object],
) -> Decision:
    """The doubled ``decision`` of a mixed pair joined with the decisions at the sizes of
    ``restriction`` where neither side has a discard: UNEQUAL when one of them is, no EQUAL when
    one is undecided or the sizes are not found."""
    from archytaszx.semantics.discard_sizes import size_restrictions
    from archytaszx.semantics.restrict import to_original
    from archytaszx.semantics.undecided import CHANNELS, Asked

    if options.get("mixed") or (is_pure(left) and is_pure(right)) or decision.claims_unequal:
        return decision
    with _trace.span("decide.sizes"):
        sizes = size_restrictions(left, right, restriction)
        held: list[tuple[Restriction, Decision]] = []
        why = "" if sizes is not None else "the sizes without a discard are not determined"
        asked = Asked(left, right, said=CHANNELS)
        for size in sizes or ():
            one = decide_restricted(
                _family(left), _family(right), size, family_first=False, **options
            )
            where = f"at {size.text()}, where neither side has a discard"
            if one.claims_unequal:
                point = MappingProxyType(to_original(size, one.counterexample or {}))
                return replace(
                    one,
                    reason=f"{where}: {one.reason}",
                    restriction=restriction,
                    restricted_pair=None,
                    counterexample=point,
                    counterexample_original=None if restriction is None else point,
                )
            if not one.claims_equal:
                why = f"{where}: {one.reason}"
                asked = Asked(_family(left), _family(right), size)
                break
            held.append((size, one))
    if not decision.claims_equal or not (why or held):
        return decision
    if why:
        return replace(
            decision,
            verdict=EqualityVerdict.UNKNOWN,
            method=DecisionMethod.NONE,
            reason=f"equal as channels ({decision.reason}); undecided {why}",
            asked=asked,
        )
    settled = "; ".join(f"at {size.text()} by {one.method.value}" for size, one in held)
    loose = any(one.verdict is EqualityVerdict.EQUAL_UNCERTIFIED for _size, one in held)
    return replace(
        decision,
        verdict=EqualityVerdict.EQUAL_UNCERTIFIED if loose else decision.verdict,
        reason=f"{decision.reason}; without a discard, equal as diagrams {settled}",
        sizes=tuple(held),
    )


def refuted_pair(
    left: Diagram, right: Diagram, point: Mapping[str, CheckAssignmentValue] | None
) -> tuple[Diagram, Diagram, Mapping[str, CheckAssignmentValue] | None, bool]:
    """The pure pair a refutation at ``point`` is about, ``point`` over its symbols, and whether
    it is the mixed pair at a size without a discard; else the pair or its doubles."""
    from archytaszx.semantics.discard_sizes import point_pair

    if is_pure(left) and is_pure(right):
        return left, right, point, False
    sized = point_pair(left, right, point)
    if sized is not None:
        return (*sized, True)
    return double(left), double(right), point, False


def lean_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, CheckAssignmentValue] | None,
    describe: Callable[[Diagram], str] | None = None,
    index: Sequence[int] | None = None,
    pinned: bool = False,
) -> str:
    """The Lean refutation of ``left = right`` at ``point`` (or a default sample point), over
    the pair at ``point``'s size when neither side has a discard there and the doubled diagrams
    when either family has one, the boundary values ``index`` tried
    first, of the pair with ``point`` substituted when ``pinned``; raises
    :class:`~archytaszx.semantics.lean_net.NetUnsupported` when there is none."""
    from archytaszx.semantics.lean_net import NetUnsupported
    from archytaszx.semantics.lean_refute import export_refutation

    try:
        left, right, point, sized = refuted_pair(left, right, point)
    except MixedError as exc:
        raise NetUnsupported(str(exc)) from exc
    if sized and index is not None:
        ports = len(left.boundary_inputs) + len(left.boundary_outputs)
        index = index if len(index) == ports else None
    try:
        return export_refutation(
            left, right, dict(point or {}), describe=describe, index=index, pinned=pinned
        )
    except NetUnsupported:
        raise
    except Exception as exc:
        raise NetUnsupported(f"{type(exc).__name__}: {exc}") from exc


def _certify(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None,
    prove_equal: bool,
) -> Decision:
    """``decision`` with its Lean refutation when UNEQUAL past rung 1 and with its proof when
    EQUAL and ``prove_equal``; the uncertified verdict, the missing one named in its reason,
    when there is none."""
    from archytaszx.semantics.lean_net import NetUnsupported

    if _NESTED.get():
        return decision
    if decision.verdict is EqualityVerdict.EQUAL:
        if not prove_equal:
            return decision
        from archytaszx.semantics.certify_decision import decision_proof

        try:
            with _trace.span("decide.proof"):
                proof, why = decision_proof(decision, left, right, describe)
        except RecursionError as exc:
            proof, why = None, f"proof builder: {type(exc).__name__}: {exc}"
        if proof is None:
            return replace(
                decision,
                stops=(*decision.stops, ("proof", "no_proof")),
                verdict=EqualityVerdict.EQUAL_UNCERTIFIED,
                reason=f"{decision.reason}; uncertified: no proof the kernel re-checks ({why})",
            )
        return replace(decision, proof=proof)
    if decision.verdict is not EqualityVerdict.UNEQUAL:
        return decision
    if decision.method is DecisionMethod.INTERFACE or (
        decision.method is DecisionMethod.DOUBLED
        and decision.inner_method is DecisionMethod.INTERFACE
    ):
        from archytaszx.semantics.refute_check import recheck_interface

        failed = recheck_interface(left, right)
        if failed is None:
            return decision
        return replace(
            decision,
            stops=(*decision.stops, ("refutation", "recheck_failed")),
            verdict=EqualityVerdict.UNEQUAL_UNCERTIFIED,
            reason=f"{decision.reason}; uncertified: {failed}",
        )
    point = decision.counterexample
    if decision.restriction is not None and decision.counterexample_original is not None:
        point = decision.counterexample_original
    induced = decision.induction
    if point is None and induced is not None and induced.counterexample is not None:
        point = {**dict(induced.witness), induced.index: induced.counterexample}
    at_cx = point is decision.counterexample or (
        point is not None and point is decision.counterexample_original
    )
    pinned = decision.restriction is not None and not decision.restriction.empty
    witness = decision.witness
    index = witness.index if witness is not None and at_cx else None
    comparison = decision.comparison
    if index is None and comparison is not None and at_cx:
        index = comparison.index
    try:
        with _trace.span("decide.refutation"):
            source = lean_refutation(left, right, point, describe, index, pinned)
    except NetUnsupported as exc:
        from archytaszx.semantics.refute_check import RecheckFailed

        code = "recheck_failed" if isinstance(exc, RecheckFailed) else "no_lean"
        return replace(
            decision,
            stops=(*decision.stops, ("refutation", code)),
            verdict=EqualityVerdict.UNEQUAL_UNCERTIFIED,
            reason=f"{decision.reason}; uncertified: no Lean refutation ({exc})",
        )
    return replace(decision, refutation=source)


def decide_restricted(
    left: Diagram,
    right: Diagram,
    restriction: Restriction,
    *,
    family_first: bool = True,
    **options: object,
) -> Decision:
    """:func:`_restricted_ladder`, a mixed pair's joined with its sizes without a discard
    (:func:`_settle_sizes`); on the restricted pair alone when that has none."""
    if not isinstance(family_first, bool):
        raise DecideGrammarError(f"family_first must be a bool, got {family_first!r}")
    mixed = not options.get("mixed") and not (is_pure(left) and is_pure(right))
    if mixed and not restriction.finite:
        from archytaszx.semantics.discard_sizes import size_restrictions

        sizes = size_restrictions(left, right, restriction)
        if sizes is not None and any(size == restriction for size in sizes):
            return _restricted_ladder(left, right, restriction, family_first=False, **options)
        decision = _restricted_ladder(
            left, right, restriction, family_first=family_first, **options
        )
        return _settle_sizes(decision, left, right, restriction, options)
    return _restricted_ladder(left, right, restriction, family_first=family_first, **options)


def _restricted_ladder(
    left: Diagram,
    right: Diagram,
    restriction: Restriction,
    *,
    family_first: bool,
    **options: object,
) -> Decision:
    """The restricted decision: for a point claim first :func:`_point_sums`; then the family
    decided first, its EQUAL kept and an in-range
    counterexample kept, otherwise the ladder on the restricted pair under the restriction's
    floors; ``family_first=False``, or a point claim whose restricted pair the oracle refutes
    (:func:`_point_refuted`), runs the ladder on the restricted pair alone. An undecided
    pair under a bounded or punctured range is EQUAL_UNCERTIFIED when its contractions'
    difference vanishes on that range."""
    from archytaszx.semantics.restrict import (
        in_domain,
        range_point,
        restricted_samples,
        subst_pair,
        to_original,
        vanishes_on_range,
    )
    from archytaszx.semantics.undecided import Asked

    def finish(d: Decision) -> Decision:
        if restriction.certifiable:
            return d
        point = d.counterexample_original or d.counterexample
        if (
            d.verdict is EqualityVerdict.UNEQUAL
            and point is not None
            and not in_domain(restriction, point)
        ):
            return replace(
                d,
                verdict=EqualityVerdict.UNKNOWN,
                method=DecisionMethod.NONE,
                reason=f"{d.reason}; that point lies outside {restriction.text()}",
                counterexample=None,
                counterexample_original=None,
            )
        return d

    if restriction.finite:
        finite = restriction.finite
        settled: list[str] = []
        left_open: list[str] = []
        asked: Asked | None = None
        held: list[tuple[Mapping[str, Fraction], Decision]] = []
        loose: list[str] = []
        last: Decision | None = None
        for combo in itertools.product(*(c.values for c in finite)):
            at = {c.symbol: v for c, v in zip(finite, combo, strict=True)}
            label = ", ".join(f"{k} = {v}" for k, v in at.items())
            one = decide_restricted(
                left, right, restriction.instance_at(at), family_first=family_first, **options
            )
            if one.verdict in (EqualityVerdict.UNEQUAL, EqualityVerdict.UNEQUAL_UNCERTIFIED):
                return replace(
                    one,
                    reason=f"instance {label}: {one.reason}",
                    restriction=restriction,
                )
            if one.verdict in (EqualityVerdict.EQUAL, EqualityVerdict.EQUAL_UNCERTIFIED):
                settled.append(label)
                held.append((MappingProxyType(dict(at)), one))
                if one.verdict is EqualityVerdict.EQUAL_UNCERTIFIED:
                    loose.append(label)
                last = one
            else:
                left_open.append(label)
                asked = asked or Asked(left, right, restriction.instance_at(at))
        if left_open or last is None:
            return Decision(
                EqualityVerdict.UNKNOWN,
                DecisionMethod.NONE,
                f"instances left undecided: {'; '.join(left_open)}"
                + (f" (equal at {'; '.join(settled)})" if settled else ""),
                restriction=restriction,
                asked=asked,
            )
        summary = f"every instance equal ({'; '.join(settled)})"
        if loose:
            summary += f"; uncertified: instances without a proof: {'; '.join(loose)}"
        return replace(
            last,
            verdict=EqualityVerdict.EQUAL_UNCERTIFIED if loose else EqualityVerdict.EQUAL,
            reason=summary,
            restriction=restriction,
            family=None,
            family_holds=False,
            restricted_pair=None,
            instances=tuple(held),
        )
    family: Decision | None = None
    if family_first and restriction.instance and options.get("use_symbolic", True):
        at_point = _point_sums(left, right, restriction)
        if at_point is not None:
            return at_point
    if family_first and restriction.instance and options.get("samples") is None:
        with _trace.span("decide.restriction.point_oracle"):
            family_first = not _point_refuted(left, right, restriction, options)
    if family_first:
        with _trace.span("decide.restriction.family"):
            family = _decide(left, right, floors=None, **options)  # type: ignore[arg-type]
        if family.verdict is EqualityVerdict.EQUAL:
            return finish(
                replace(family, restriction=restriction, family=family, family_holds=True)
            )
    with _trace.span("decide.restriction.substitute"):
        pair = subst_pair(left, right, restriction)
    if family is not None and family.verdict is EqualityVerdict.UNEQUAL:
        point = family.counterexample
        induced = family.induction
        if point is None and induced is not None and induced.counterexample is not None:
            point = {**dict(induced.witness), induced.index: induced.counterexample}
        if family.method is DecisionMethod.INTERFACE:
            reason = _never_agree(_family(pair[0]), _family(pair[1]))
            if reason is not None:
                return finish(
                    replace(
                        family,
                        reason=reason,
                        restriction=restriction,
                        family=family,
                        restricted_pair=pair,
                    )
                )
        elif point is not None and in_domain(restriction, point):
            return finish(
                replace(
                    family,
                    restriction=restriction,
                    family=family,
                    counterexample_original=MappingProxyType(dict(point)),
                )
            )
        elif (
            point is not None
            and options.get("use_symbolic", True)
            and any(
                int(point.get(name, 0)) > MULTIPLICITY_SAMPLE_VALUES[-1]
                for name in free_mult_symbols(left) | free_mult_symbols(right)
            )
        ):
            claimed = _refuted_at_claim(left, right, restriction)
            if claimed is not None:
                return finish(claimed)
    samples = options.get("samples")
    if samples is not None:
        options = {**options, "samples": restricted_samples(restriction, samples)}  # type: ignore[arg-type]
    elif not restriction.certifiable:
        grid = sample_grid(_family(pair[0]), _family(pair[1]), restriction.floors)
        inside = tuple(p for p in grid if in_domain(restriction, to_original(restriction, p)))
        options = {**options, "samples": inside}
    point_values = _point_values(restriction)
    token = _POINT_FAMILY.set(None if point_values is None else (left, right, point_values, *pair))
    try:
        with _trace.span("decide.restriction.pair"):
            inner = _decide(*pair, floors=restriction.floors, **options)  # type: ignore[arg-type]
    finally:
        _POINT_FAMILY.reset(token)
    if (
        inner.verdict is EqualityVerdict.UNKNOWN
        and restriction.ranged
        and options.get("use_symbolic", True)
    ):
        with _trace.span("decide.restriction.range"):
            family_l, family_r = _family(pair[0]), _family(pair[1])
            run = _symbolic_match(family_l, family_r, restriction.floors)
            tensors = run.tensors
            on = None
            probe = None
            if tensors is not None and not run.matched:
                tl, tr = tensors
                same = (not tl.is_variable_rank and not tr.is_variable_rank) or (
                    (tl.groups, tl.shared, tl.layout) == (tr.groups, tr.shared, tr.layout)
                )
                if same and tl.dims() == tr.dims():
                    difference = (tl.entry - tr.entry).to_sympy()
                    on = vanishes_on_range(restriction, difference)
                    point = None if on is not None else range_point(restriction, difference)
                    if point is not None and is_pure(family_l) and is_pure(family_r):
                        grid = sample_grid(family_l, family_r, restriction.floors)
                        filled = [{**base, **point} for base in grid[:4]] or [point]
                        probe = _run_oracle(
                            family_l,
                            family_r,
                            filled,
                            1,
                            cast(float, options.get("tolerance", DEFAULT_TOLERANCE)),
                            cast(int, options.get("max_elements", DEFAULT_MAX_ELEMENTS)),
                        )
        if probe is not None and probe.mismatch is not None:
            inner = Decision(
                EqualityVerdict.UNEQUAL,
                DecisionMethod.ORACLE_COUNTEREXAMPLE,
                f"oracle mismatch at {dict(probe.mismatch)!r}, a point of the range where the "
                "symbolic contractions' difference is nonzero (interval reduction): "
                f"{probe.comparison.reason if probe.comparison else ''}",
                counterexample=probe.mismatch,
                comparison=probe.comparison,
                samples_checked=inner.samples_checked + len(probe.evaluated),
            )
        elif on is not None:
            inner = replace(
                inner,
                verdict=EqualityVerdict.EQUAL_UNCERTIFIED,
                method=DecisionMethod.SYMBOLIC_CONTRACTION,
                reason=f"symbolic contractions agree on {on}: their difference vanishes there "
                "(interval reduction); uncertified: the kernel has no proof of the vanishing",
                counterexample=None,
            )
    original = None
    reason = inner.reason
    if inner.counterexample is not None:
        original = MappingProxyType(to_original(restriction, inner.counterexample))
        where = ", ".join(f"{k} = {v}" for k, v in original.items())
        reason = f"{reason}; in the original symbols at {where}"
    return finish(
        replace(
            inner,
            reason=reason,
            restriction=restriction,
            family=family,
            family_holds=False,
            restricted_pair=pair,
            counterexample_original=original,
            samples_checked=(0 if family is None else family.samples_checked)
            + inner.samples_checked,
        )
    )


def _boundary_bits(diagram: Diagram, values: Mapping[str, Any]) -> float | None:
    """A lower bound on log2 of the boundary-dimension product of ``diagram`` at ``values``,
    read from the boxes without expanding them: each boundary port counted by the product of
    its covering boxes' multiplicities, a dimension that is not an integer at ``values`` taken
    as 1; infinity when the bound exceeds a float; None when a port's count is not an integer
    there or its covering boxes are not one nesting chain."""
    from archytaszx.diagram.bangbox import port_multiplicity

    def at(expr: sp.Expr) -> sp.Expr:
        return expr.xreplace(
            {s: sp.Integer(int(values[s.name])) for s in expr.free_symbols if s.name in values}
        )

    total = 0.0
    try:
        for ref in (*diagram.boundary_inputs, *diagram.boundary_outputs):
            mult = port_multiplicity(diagram, ref)
            if mult is None:
                return None
            count = at(sp.sympify(mult))
            if not count.is_Integer:
                return None
            legs = diagram.nodes[ref.node_id].legs(ref.direction)
            dim = at(diagram.resolve_dim(legs[ref.index].dim).to_sympy())
            if dim.is_Integer and dim > 1 and count > 0:
                total += int(count) * math.log2(int(dim))
    except OverflowError:
        return math.inf
    except (KeyError, IndexError, TypeError, ValueError, DimensionError):
        return None
    return total


_POINT_NODES = 1 << 12
"""The most nodes a point claim's restricted pair may expand to for the point oracle."""


def _expanded_nodes(diagram: Diagram, values: Mapping[str, Any]) -> int | None:
    """The node count of ``diagram`` with its boxes expanded at ``values``, read from the box
    multiplicities: each node counted by the product of its covering boxes' multiplicities;
    None at a tree box or a multiplicity that is not an integer there."""
    boxes = diagram.bang_boxes.values()
    if any(box.is_tree for box in boxes):
        return None
    total = 0
    for node_id in diagram.nodes:
        count = sp.Integer(1)
        for box in boxes:
            if node_id in box.node_scope:
                count = count * box.multiplicity.to_sympy()
        count = count.xreplace(
            {s: sp.Integer(int(values[s.name])) for s in count.free_symbols if s.name in values}
        )
        if not count.is_Integer:
            return None
        total += max(int(count), 0)
    return total


def _point_values(restriction: Restriction) -> Mapping[str, int] | None:
    """The integer values of a point claim fixing only dimensions and multiplicities; else
    None."""
    from archytaszx.semantics.restrict import DIMENSION, MULTIPLICITY

    if not restriction.instance or any(
        c.kind not in (MULTIPLICITY, DIMENSION) for c in restriction.clauses
    ):
        return None
    if not all(isinstance(c.c, int) and not isinstance(c.c, bool) for c in restriction.clauses):
        return None
    return MappingProxyType({c.symbol: c.c for c in restriction.clauses})


def _boundary_extents(diagram: Diagram) -> tuple[int, ...] | None:
    """The concrete boundary dimensions of ``diagram``, sorted; None when one is not
    concrete."""
    out: list[int] = []
    try:
        for ref in (*diagram.boundary_outputs, *diagram.boundary_inputs):
            legs = diagram.nodes[ref.node_id].legs(ref.direction)
            dim = diagram.resolve_dim(legs[ref.index].dim)
            if not dim.is_concrete:
                return None
            out.append(dim.to_int())
    except (KeyError, IndexError, DimensionError):
        return None
    return tuple(sorted(out))


def _plain_entry(entry: Scalar, values: Mapping[str, int]) -> bool:
    """Whether ``entry`` has no sum, delta, gcd or residue atom and no denominator other than
    a rational times powers of the symbols of ``values``."""
    from archytaszx.algebra.scalar import ModDelta, ModGcd, ModResidue

    expr = entry.to_sympy()
    if expr.atoms(sp.Sum, ModDelta, ModGcd, ModResidue):
        return False
    point = {symbol for symbol in expr.free_symbols if str(symbol.name) in values}
    for term in sp.Add.make_args(sp.expand(expr)):
        _numerator, denominator = sp.fraction(sp.together(term))
        for factor in sp.Mul.make_args(denominator):
            base = factor.base if isinstance(factor, sp.Pow) else factor
            if not (base.is_Rational or base in point):
                return False
    return True


def _point_witness(
    left: Diagram, right: Diagram, tolerance: float
) -> tuple[EntryWitness, Scalar, Scalar] | None:
    """An entry where the point claim's pair ``left``, ``right`` differs, with the family's two
    entries there with the symbols free: the unrestricted
    pair of :data:`_POINT_FAMILY` contracted symbolically, its entries at the all-zeros and
    all-ones boundary indices evaluated with the symbols free, kept only when
    :func:`_plain_entry`, then at the point values, exactly; None when the family is unset or
    not for this pair, its boundary does not match the pair's, or no such entry differs by
    more than ``tolerance`` times the larger modulus (at least 1)."""
    point = _POINT_FAMILY.get()
    if point is None or left is not point[3] or right is not point[4]:
        return None
    family_l, family_r, values = _family(point[0]), _family(point[1]), point[2]
    if symbolic_mismatch(family_l, family_r) is not None:
        return None
    try:
        with _trace.span("decide.point_witness"):
            tensor_l = contract_symbolic(family_l)
            tensor_r = contract_symbolic(family_r)
            if tensor_l.is_variable_rank or tensor_r.is_variable_rank:
                return None
            names = tuple(axis.index for axis in tensor_l.axes)
            if tuple(axis.index for axis in tensor_r.axes) != names:
                return None
            dims = tensor_l.substitute(values).dims()
            if tensor_r.substitute(values).dims() != dims or not all(
                dim.is_concrete for dim in dims
            ):
                return None
            extents = tuple(dim.to_int() for dim in dims)
            scalar_values: dict[Any, Any] = dict(values)
            if not _boundary_extents(left) == _boundary_extents(right) == tuple(sorted(extents)):
                return None
            for index in dict.fromkeys((tuple(0 for _ in extents), tuple(1 % e for e in extents))):
                free_l = tensor_l.value_at(index)
                free_r = tensor_r.value_at(index)
                if not (_plain_entry(free_l, values) and _plain_entry(free_r, values)):
                    continue
                at_l = free_l.substitute(scalar_values).simplify()
                at_r = free_r.substitute(scalar_values).simplify()
                if at_l.free_symbols or at_r.free_symbols:
                    continue
                if (at_l - at_r).simplify().is_zero:
                    continue
                value_l, value_r = at_l.to_complex(), at_r.to_complex()
                scale = max(1.0, abs(value_l), abs(value_r))
                if abs(value_l - value_r) > tolerance * scale and provably_apart(
                    at_l - at_r, tolerance * scale
                ):
                    witness = EntryWitness(MappingProxyType({}), index, value_l, value_r)
                    return witness, free_l, free_r
    except _SYMBOLIC_ERRORS:
        return None
    return None


def _point_sums(left: Diagram, right: Diagram, restriction: Restriction) -> Decision | None:
    """The decision of the pair at the values of ``restriction`` by :func:`_compare_early`, None
    when that gives no answer."""
    from archytaszx.semantics.restrict import subst_pair, to_original

    if len(left.nodes) + len(right.nodes) <= EARLY_NODES or not (is_pure(left) and is_pure(right)):
        return None
    with _trace.span("decide.restriction.point_sums"):
        pair = subst_pair(left, right, restriction)
        found = _compare_early(*pair)
    if not isinstance(found, PathSumComparison):
        return None
    if found.status == "equal":
        inner = Decision(
            EqualityVerdict.EQUAL,
            DecisionMethod.PATH_SUM,
            found.reason,
            stops=(("path_sum", "equal"),),
        )
    elif _entries_differ(found):
        inner = _entry_decision(found, True)
    else:
        return None
    return replace(
        inner,
        restriction=restriction,
        restricted_pair=pair,
        counterexample_original=(
            None
            if inner.counterexample is None
            else MappingProxyType(to_original(restriction, inner.counterexample))
        ),
    )


def _refuted_at_claim(left: Diagram, right: Diagram, restriction: Restriction) -> Decision | None:
    """UNEQUAL at the values a point claim fixes when the path sums there differ
    (:func:`_compare_at_point`), else None."""
    values = _point_values(restriction)
    if values is None or not _USE_PATH_SUM.get() or not (is_pure(left) and is_pure(right)):
        return None
    found = _path_sum_point(_family(left), _family(right), values, "the claimed point")
    if isinstance(found, str) or found.status != "unequal":
        return None
    if found.index is not None:
        inner = _entry_decision(found, True)
    else:
        inner = Decision(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.SYMBOLIC_WITNESS,
            f"path sums differ: {found.reason}",
            stops=(("path_sum", "unequal"),),
            counterexample=MappingProxyType(dict(found.point)),
        )
    return replace(
        inner,
        restriction=restriction,
        counterexample_original=inner.counterexample,
    )


def _point_refuted(
    left: Diagram, right: Diagram, restriction: Restriction, options: Mapping[str, object]
) -> bool:
    """Whether the oracle mismatches on the restricted pair of a point claim at a sample of at
    most ``_DEFERRED_SIZE`` planned elements."""
    from archytaszx.semantics.restrict import DIMENSION, MULTIPLICITY, subst_pair

    if options.get("mixed") or not (is_pure(left) and is_pure(right)):
        return False
    if _never_agree(_family(left), _family(right)) is not None:
        return False
    values = {c.symbol: c.c for c in restriction.clauses if c.kind in (MULTIPLICITY, DIMENSION)}
    bound = math.log2(_DEFERRED_SIZE)
    if any(
        (bits or 0.0) > bound + 1e-9 for bits in (_boundary_bits(d, values) for d in (left, right))
    ):
        return False
    if any((_expanded_nodes(d, values) or 0) > _POINT_NODES for d in (left, right)):
        return False
    pair = subst_pair(left, right, restriction)
    family_l, family_r = _family(pair[0]), _family(pair[1])
    oracle = _run_oracle(
        family_l,
        family_r,
        sample_grid(family_l, family_r, restriction.floors),
        cast(int, options.get("max_samples", 24)),
        cast(float, options.get("tolerance", DEFAULT_TOLERANCE)),
        cast(int, options.get("max_elements", DEFAULT_MAX_ELEMENTS)),
        True,
        _DEFERRED_SIZE,
        by_size=True,
    )
    return oracle.mismatch is not None


def _cuccaro_first(left: Diagram, right: Diagram, parameters_agree: bool) -> Decision | None:
    """EQUAL for a pair that :func:`~archytaszx.semantics.lean_pathsum.cuccaro_cells` accepts;
    else None."""
    from archytaszx.semantics.lean_pathsum import cuccaro_cells
    from archytaszx.semantics.pathsum_diagram import cuccaro_reason

    cells = cuccaro_cells(left, right)
    if cells is None:
        return None
    return Decision(
        EqualityVerdict.EQUAL,
        DecisionMethod.PATH_SUM,
        cuccaro_reason(cells),
        parameters_agree=parameters_agree,
        stops=(("path_sum", "equal"),),
    )


def _mixed_path_sum_first(left: Diagram, right: Diagram, parameters_agree: bool) -> Decision | None:
    """The path-sum rung's decision on a pair that
    :func:`~archytaszx.semantics.pathsum_mixed.is_mixed_pair` accepts, when it settles; else
    None."""
    from archytaszx.semantics.pathsum_mixed import is_mixed_pair

    if not is_mixed_pair(left, right):
        return None
    found = _path_sum_rung(left, right, {})
    if isinstance(found, str) or found.status not in ("equal", "unequal"):
        return None
    stops = (("path_sum", found.status),)
    if found.status == "unequal" and found.index is None:
        return Decision(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.SYMBOLIC_WITNESS,
            f"path sums differ: {found.reason}; mixed path sum before the other rungs",
            parameters_agree=parameters_agree,
            stops=stops,
            counterexample=MappingProxyType(dict(found.point)),
        )
    if found.status == "equal":
        return Decision(
            EqualityVerdict.EQUAL,
            DecisionMethod.PATH_SUM,
            f"{found.reason}; mixed path sum before the other rungs",
            parameters_agree=parameters_agree,
            stops=stops,
        )
    return _entry_decision(found, parameters_agree)


def _entry_decision(found: PathSumComparison, parameters_agree: bool) -> Decision:
    """UNEQUAL at the boundary index of ``found``, both entries its own."""
    assert found.index is not None and found.left is not None and found.right is not None
    witness = EntryWitness(
        MappingProxyType(dict(found.point)),
        found.index,
        found.left.to_complex(),
        found.right.to_complex(),
    )
    return Decision(
        EqualityVerdict.UNEQUAL,
        DecisionMethod.SYMBOLIC_WITNESS,
        f"path sums differ at boundary index {witness.index}: "
        f"{witness.left} vs {witness.right} ({found.reason})",
        parameters_agree=parameters_agree,
        stops=(("path_sum", "unequal"),),
        counterexample=witness.assignment,
        comparison=ComparisonResult(
            EqualityMode.EXACT,
            False,
            f"entry {witness.index} differs by {witness.deviation}",
            witness.deviation,
        ),
        witness=witness,
    )


PATH_SUM_TERMS = 1 << 13
"""The most phase terms of the sums :func:`_compare_sums` reduces, or :data:`PATH_SUM_GROWTH`
times those the larger of the two starts with."""
PATH_SUM_GROWTH = 2
EARLY_NODES = 400
"""The most nodes of a pair whose path sums are not compared before its rewriting."""


def _compare_sums(left: Diagram, right: Diagram) -> PathSumComparison | str:
    """The first answer for a pair without bound parameters or bang boxes of the comparison of a
    cuccaro adder altered in one cell
    (:func:`~archytaszx.semantics.cuccaro_cell.cell_difference`), of
    :func:`~archytaszx.semantics.pathsum_open.open_difference` and the path-sum comparison, both
    within :data:`PATH_SUM_TERMS`, and of
    :func:`~archytaszx.semantics.pathsum_adjoint.adjoint_difference`, else why there is none."""
    from archytaszx.algebra.pathsum import PathSumUnsupported, term_limit
    from archytaszx.semantics.cuccaro_cell import cell_difference
    from archytaszx.semantics.pathsum_adjoint import adjoint_difference
    from archytaszx.semantics.pathsum_diagram import compare_path_sums
    from archytaszx.semantics.pathsum_open import open_difference

    if any(d.bang_boxes or d.parameters for d in (left, right)):
        return "a parameter or a bang box"
    cell = cell_difference(left, right)
    if cell is not None and _entries_differ(cell):
        return cell
    with term_limit(PATH_SUM_TERMS, PATH_SUM_GROWTH):
        opened = open_difference(left, right)
    if opened is not None and _entries_differ(opened):
        return opened
    try:
        with term_limit(PATH_SUM_TERMS, PATH_SUM_GROWTH):
            found = compare_path_sums(left, right)
        if found.status != "unknown":
            return found
        why = found.reason
    except PathSumUnsupported as exc:
        why = str(exc)
    return adjoint_difference(left, right) or why


def _path_sum_difference(left: Diagram, right: Diagram) -> PathSumComparison | None:
    """The answer of :func:`_compare_sums` when it is an UNEQUAL at an entry with two different
    values, on the pair before its phase tables were rewritten and only when
    :func:`_compare_early` did not run."""
    source = _SOURCE.get()
    known = source if source is not None and source.holds(left, right) else None
    if known is not None:
        if known.early is not None or known.later:
            return None
        left, right = known.original
    found = _compare_sums(_family(left), _family(right))
    differ = not isinstance(found, str) and _entries_differ(found)
    if known is not None:
        known.later.append(differ)
    return found if differ and not isinstance(found, str) else None


def _concrete_pure(left: Diagram, right: Diagram) -> bool:
    """Whether path sums are on and both sides are pure, of one interface, without a bang box or
    a symbolic dimension."""
    return (
        _USE_PATH_SUM.get()
        and is_pure(left)
        and is_pure(right)
        and not any(d.bang_boxes or _dimension_names(d) for d in (left, right))
        and symbolic_mismatch(left, right) is None
    )


def _congruence_first(left: Diagram, right: Diagram) -> Decision | None:
    """EQUAL for a concrete pair that
    :func:`~archytaszx.semantics.pathsum_congruence.congruent_diagrams` settles, else None."""
    from archytaszx.semantics.pathsum_congruence import congruent_diagrams

    if left.parameters or right.parameters or not _concrete_pure(left, right):
        return None
    reason = congruent_diagrams(left, right)
    if reason is None:
        return None
    return Decision(
        EqualityVerdict.EQUAL,
        DecisionMethod.PATH_SUM,
        reason,
        parameters_agree=True,
        stops=(("path_sum", "equal"),),
    )


def _compare_early(left: Diagram, right: Diagram) -> PathSumComparison | str | None:
    """:func:`_compare_sums` of a concrete pair of more than :data:`EARLY_NODES` nodes that
    :func:`~archytaszx.semantics.lean_pathsum.cuccaro_cells` does not accept, else None."""
    from archytaszx.semantics.lean_pathsum import cuccaro_cells

    if len(left.nodes) + len(right.nodes) <= EARLY_NODES or not _concrete_pure(left, right):
        return None
    left, right = _family(left), _family(right)
    return None if cuccaro_cells(left, right) is not None else _compare_sums(left, right)


def _entries_differ(found: PathSumComparison | None) -> bool:
    """Whether ``found`` is an UNEQUAL with an index and two different values there."""
    return (
        found is not None
        and found.status == "unequal"
        and found.index is not None
        and found.left is not None
        and found.right is not None
        and found.left != found.right
    )


def _decide(
    left: Diagram,
    right: Diagram,
    *,
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    max_samples: int,
    use_symbolic: bool,
    use_induction: bool,
    max_depth: int,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
    mixed: bool,
    floors: Mapping[str, int] | None,
) -> Decision:
    """The ladder of :func:`decide_general`, sampling and contracting under ``floors``."""
    if mixed or not (is_pure(left) and is_pure(right)):
        doubled: tuple[Diagram, Diagram] | None = None
        try:
            doubled = (double(left), double(right))
            withheld = _doubled_order_withheld(*doubled)
        except MixedDomainError as exc:
            withheld = str(exc)
        if doubled is None or withheld is not None:
            family_l, family_r = _family(left), _family(right)
            candidates = (
                tuple(samples) if samples is not None else sample_grid(family_l, family_r, floors)
            )
            oracle = _run_oracle(
                family_l,
                family_r,
                candidates,
                max_samples,
                tolerance,
                max_elements,
                samples is None,
                by_size=samples is None,
            )
            checked = len(oracle.evaluated)
            withheld_stops = (("doubled", "withheld"), ("oracle", _oracle_stop(oracle)))
            if oracle.mismatch is not None:
                return Decision(
                    EqualityVerdict.UNEQUAL,
                    DecisionMethod.ORACLE_COUNTEREXAMPLE,
                    f"oracle mismatch at {dict(oracle.mismatch)!r} (expanded, then doubled): "
                    f"{oracle.comparison.reason if oracle.comparison else ''}",
                    counterexample=oracle.mismatch,
                    comparison=oracle.comparison,
                    samples_checked=checked,
                    stops=withheld_stops,
                )
            return Decision(
                EqualityVerdict.UNKNOWN,
                DecisionMethod.NONE,
                f"doubled comparison withheld: {withheld}; "
                f"{oracle_summary(checked, oracle.refusals)} (expanded, then doubled)",
                samples_checked=checked,
                stops=withheld_stops,
            )
        point_family = _POINT_FAMILY.get()
        family = None
        if point_family is not None and left is point_family[3] and right is point_family[4]:
            with contextlib.suppress(MixedDomainError):
                family = (double(point_family[0]), double(point_family[1]))
        token = _POINT_FAMILY.set(
            None if family is None or point_family is None else (*family, point_family[2], *doubled)
        )
        try:
            inner = _decide(
                *doubled,
                mixed=False,
                floors=floors,
                rules=rules,
                guard=guard,
                samples=samples,
                max_samples=max_samples,
                use_symbolic=use_symbolic,
                use_induction=use_induction,
                max_depth=max_depth,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
            )
        finally:
            _POINT_FAMILY.reset(token)
        return replace(
            inner,
            method=DecisionMethod.DOUBLED,
            inner_method=inner.method,
            doubled=doubled,
            stops=(("doubled", "doubled"), *inner.stops),
            reason=f"doubled, {inner.method.value}: {inner.reason}",
        )
    parameters_agree = dict(left.parameters) == dict(right.parameters)
    family_l = _family(left)
    family_r = _family(right)

    interface = _never_agree(family_l, family_r)
    if interface is not None:
        return Decision(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.INTERFACE,
            interface,
            parameters_agree=parameters_agree,
        )

    if _USE_PATH_SUM.get():
        early = _cuccaro_first(family_l, family_r, parameters_agree) or _mixed_path_sum_first(
            family_l, family_r, parameters_agree
        )
        if early is not None:
            return early

    nf_l: NormalForm | None = None
    nf_r: NormalForm | None = None
    certificates: tuple[Certificate, ...] = ()
    nf_assumptions: tuple[DimensionConstraint, ...] = ()
    nf_reason = "normal forms differ"
    nf_equal = False
    try:
        with _trace.span("decide.normal_form"):
            nf_l = normal_form(family_l, rules=rules, guard=guard, replayed=True)
            nf_r = normal_form(family_r, rules=rules, guard=guard, replayed=True)
        certificates = (
            certify(nf_l.source, nf_l.results, label="left normal form"),
            certify(nf_r.source, nf_r.results, label="right normal form"),
        )
        nf_assumptions = assumed((*nf_l.assumed_constraints, *nf_r.assumed_constraints))
        nf_equal = same_normal_form(nf_l, nf_r)
    except _NORMAL_FORM_ERRORS as exc:
        nf_l = nf_r = None
        certificates = ()
        nf_assumptions = ()
        nf_equal = False
        nf_reason = f"normal form failed: {type(exc).__name__}: {exc}"

    saturation: SaturationReport | None = None

    def finish(
        verdict: EqualityVerdict,
        method: DecisionMethod,
        reason: str,
        *,
        assumptions: tuple[DimensionConstraint, ...],
        proofs: tuple[Certificate, ...] = certificates,
        **evidence: object,
    ) -> Decision:
        return Decision(
            verdict,
            method,
            reason,
            left_nf=nf_l,
            right_nf=nf_r,
            certificates=proofs,
            assumptions=assumptions,
            parameters_agree=parameters_agree,
            saturation=saturation,
            stops=tuple(stops),
            limits=tuple(limits.values()) if verdict is EqualityVerdict.UNKNOWN else (),
            **evidence,  # type: ignore[arg-type]
        )

    stops: list[tuple[str, str]] = [("normal_form", "agree" if nf_equal else "differ")]
    limits: dict[str, Limit] = {}

    candidates = tuple(samples) if samples is not None else sample_grid(family_l, family_r, floors)
    oracle = _run_oracle(
        family_l,
        family_r,
        candidates,
        max_samples,
        tolerance,
        max_elements,
        samples is None,
        _DEFERRED_SIZE,
        by_size=samples is None,
    )
    checked = len(oracle.evaluated)
    stops.append(("oracle", _oracle_stop(oracle)))

    def deferred_check() -> Decision | None:
        """The oracle on the deferred large samples: an UNEQUAL on a mismatch, else None."""
        nonlocal checked
        if not oracle.deferred:
            return None
        late = _run_oracle(
            family_l, family_r, oracle.deferred, max_samples, tolerance, max_elements
        )
        checked += len(late.evaluated)
        stops.append(("oracle_deferred", _oracle_stop(late)))
        if late.mismatch is None:
            return None
        return finish(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.ORACLE_COUNTEREXAMPLE,
            f"oracle mismatch at {dict(late.mismatch)!r} (a deferred large sample): "
            f"{late.comparison.reason if late.comparison else ''}",
            assumptions=(),
            counterexample=late.mismatch,
            comparison=late.comparison,
            samples_checked=checked,
        )

    if oracle.mismatch is not None:
        return finish(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.ORACLE_COUNTEREXAMPLE,
            f"oracle mismatch at {dict(oracle.mismatch)!r}: "
            f"{oracle.comparison.reason if oracle.comparison else ''}",
            assumptions=(),
            counterexample=oracle.mismatch,
            comparison=oracle.comparison,
            samples_checked=checked,
        )
    sampled = oracle_summary(checked, oracle.refusals)
    if nf_equal:
        if checked == 0:
            late_decision = deferred_check()
            if late_decision is not None:
                return late_decision
            sampled = oracle_summary(checked, oracle.refusals)
        conditional = (
            f", conditional on the assumed dimension equation(s) "
            f"{', '.join(c.equation for c in nf_assumptions)}"
            if nf_assumptions
            else ""
        )
        return finish(
            EqualityVerdict.EQUAL,
            DecisionMethod.NORMAL_FORM,
            f"normal forms agree{conditional}; {sampled}",
            assumptions=nf_assumptions,
            samples_checked=checked,
        )

    notes = [nf_reason, sampled]
    if use_saturation:
        run = _run_saturation(family_l, family_r, rules, saturation_limits)
        saturation = run.report
        stops.append(
            (
                "saturation",
                "merged"
                if run.certificates is not None
                else (run.report.stop_reason.value if run.report is not None else "error"),
            )
        )
        if run.certificates is not None:
            conditional = (
                ", conditional on the assumed dimension equation(s) "
                f"{', '.join(c.equation for c in run.assumptions)}; {sampled}"
                if run.assumptions
                else ""
            )
            return finish(
                EqualityVerdict.EQUAL,
                DecisionMethod.SATURATION,
                f"saturation merged both sides along {run.reason}{conditional}",
                assumptions=run.assumptions,
                proofs=run.certificates,
                samples_checked=checked,
            )
        notes.append(f"saturation: {run.reason}")
        limits["rewriting"] = Limit("rewriting", run.cause or run.reason)
    else:
        notes.append("saturation disabled")
        limits["rewriting"] = Limit("rewriting", "switched off (use_saturation)")
    if use_symbolic:
        found_point = _point_witness(left, right, tolerance)
        if found_point is not None:
            point_witness, family_entry_l, family_entry_r = found_point
            stops.append(("symbolic", "point_witness:family"))
            return finish(
                EqualityVerdict.UNEQUAL,
                DecisionMethod.SYMBOLIC_WITNESS,
                f"symbolic contractions differ at boundary index {point_witness.index}: "
                f"{point_witness.left} vs {point_witness.right} (point_witness:family: the "
                f"unrestricted contractions' entries {family_entry_l} vs {family_entry_r} "
                "at the point values)",
                assumptions=(),
                counterexample=point_witness.assignment,
                comparison=ComparisonResult(
                    EqualityMode.EXACT,
                    False,
                    f"entry {point_witness.index} differs by {point_witness.deviation}",
                    point_witness.deviation,
                ),
                samples_checked=checked,
                witness=point_witness,
            )
        difference = _path_sum_difference(left, right) if _USE_PATH_SUM.get() else None
        if difference is not None:
            return _entry_decision(difference, parameters_agree)
        symbolic = _symbolic_match(family_l, family_r, floors)
        stops.append(("symbolic", _symbolic_stop(symbolic.reason, symbolic.matched)))
        if symbolic.matched:
            return finish(
                EqualityVerdict.EQUAL,
                DecisionMethod.SYMBOLIC_CONTRACTION,
                f"symbolic contractions agree: {symbolic.reason}",
                assumptions=(),
                samples_checked=checked,
                floors_used=symbolic.floors_used,
                contracted=(
                    None
                    if symbolic.tensors is None or left.parameters or right.parameters
                    else (left, right, *symbolic.tensors)
                ),
            )
        extra: tuple[Mapping[str, CheckAssignmentValue], ...] = ()
        if symbolic.difference is not None:
            extra = root_points(
                symbolic.difference, candidates, _dimension_names(family_l, family_r)
            )
        witness = (
            None
            if symbolic.tensors is None
            else _symbolic_witness(
                family_l, family_r, symbolic.tensors, (*candidates, *extra), tolerance, floors
            )
        )
        if extra:
            cross = _run_oracle(
                family_l, family_r, extra, max_samples, tolerance, max_elements, False
            )
            checked += len(cross.evaluated)
            if witness is None and cross.mismatch is not None:
                return finish(
                    EqualityVerdict.UNEQUAL,
                    DecisionMethod.ORACLE_COUNTEREXAMPLE,
                    f"oracle mismatch at {dict(cross.mismatch)!r}: "
                    f"{cross.comparison.reason if cross.comparison else ''}",
                    assumptions=(),
                    counterexample=cross.mismatch,
                    comparison=cross.comparison,
                    samples_checked=checked,
                )
        if witness is not None:
            stops[-1] = ("symbolic", "differ")
            return finish(
                EqualityVerdict.UNEQUAL,
                DecisionMethod.SYMBOLIC_WITNESS,
                "symbolic contractions differ at "
                + (f"{dict(witness.assignment)!r}, " if witness.assignment else "")
                + f"boundary index {witness.index}: {witness.shown}",
                assumptions=(),
                counterexample=witness.assignment,
                comparison=ComparisonResult(
                    EqualityMode.EXACT,
                    False,
                    f"entry {witness.index} differs by {witness.deviation}",
                    witness.deviation,
                ),
                samples_checked=checked,
                witness=witness,
            )
        notes.append(f"symbolic: {symbolic.reason}")
        limits["closed form"] = Limit("closed form", symbolic.cause)
    else:
        notes.append("symbolic contraction disabled")
        limits["closed form"] = Limit("closed form", "switched off (use_symbolic)")
    pending_point: tuple[dict[str, int], str, int, int] | None = None

    def settle_path_sum(
        settled_ps: PathSumComparison | str, at: tuple[int, int] | None = None
    ) -> Decision | None:
        """The path-sum rung's stop and note (in place at ``at``, the stop and note indices),
        and its decision when it settles."""
        stop = (
            "path_sum",
            "not_applicable"
            if isinstance(settled_ps, str)
            else "residual_enum"
            if settled_ps.residual_enum
            else settled_ps.status
            if settled_ps.status in ("equal", "unequal")
            else "residual",
        )
        note = settled_ps if isinstance(settled_ps, str) else settled_ps.reason
        if at is None:
            stops.append(stop)
        else:
            stops[at[0]] = stop
        if isinstance(settled_ps, str) or settled_ps.status not in ("equal", "unequal"):
            limits["path sums"] = Limit("path sums", note.removeprefix("path_sum: "))
            if at is None:
                notes.append(note)
            else:
                notes[at[1]] = note
            return None
        if settled_ps.status == "equal":
            return finish(
                EqualityVerdict.EQUAL,
                DecisionMethod.PATH_SUM,
                f"{settled_ps.reason}; {sampled}",
                assumptions=(),
                samples_checked=checked,
            )
        if settled_ps.index is None:
            return finish(
                EqualityVerdict.UNEQUAL,
                DecisionMethod.SYMBOLIC_WITNESS,
                f"path sums differ: {settled_ps.reason}",
                assumptions=(),
                counterexample=MappingProxyType(dict(settled_ps.point)),
                samples_checked=checked,
            )
        assert settled_ps.left is not None and settled_ps.right is not None
        ps_witness = EntryWitness(
            MappingProxyType(dict(settled_ps.point)),
            settled_ps.index,
            settled_ps.left.to_complex(),
            settled_ps.right.to_complex(),
        )
        return finish(
            EqualityVerdict.UNEQUAL,
            DecisionMethod.SYMBOLIC_WITNESS,
            f"path sums differ at boundary index {ps_witness.index}: "
            f"{ps_witness.left} vs {ps_witness.right} ({settled_ps.reason})",
            assumptions=(),
            counterexample=ps_witness.assignment,
            comparison=ComparisonResult(
                EqualityMode.EXACT,
                False,
                f"entry {ps_witness.index} differs by {ps_witness.deviation}",
                ps_witness.deviation,
            ),
            samples_checked=checked,
            witness=ps_witness,
        )

    def point_check() -> Decision | None:
        """The deferred path-sum comparison at the pair's parameters, settled in place."""
        nonlocal pending_point
        if pending_point is None:
            return None
        at_parameters, why, stop_at, note_at = pending_point
        pending_point = None
        return settle_path_sum(
            _path_sum_point(family_l, family_r, at_parameters, why), (stop_at, note_at)
        )

    def bounded_width() -> Decision | None:
        """The bounded-width rung's decision, else None with its reason noted."""
        rung = _decide_bounded_width(family_l, family_r)
        if isinstance(rung, tuple):
            verdict, method, reason, evidence = rung
            equal = verdict is EqualityVerdict.EQUAL
            stops.append(("bounded_width", "proved" if equal else "refuted"))
            return finish(
                verdict,
                method,
                reason,
                assumptions=(),
                samples_checked=checked,
                **evidence,  # type: ignore[arg-type]
            )
        stops.append(("bounded_width", rung.code))
        notes.append(f"bounded width: {rung}")
        limits["bounded width"] = Limit("bounded width", str(rung))
        return None

    live = free_mult_symbols(family_l) | free_mult_symbols(family_r)
    if _USE_PATH_SUM.get():
        ps_parameters = dict(left.parameters) if parameters_agree else {}
        defer = bool(ps_parameters) and use_induction and max_depth > 0 and bool(live)
        known = _SOURCE.get()
        if (
            known is not None
            and known.original == known.pair
            and known.holds(left, right)
            and isinstance(known.early, PathSumComparison)
            and known.early.status == "equal"
        ):
            settled_ps: PathSumComparison | str = known.early
        else:
            settled_ps = _path_sum_rung(family_l, family_r, ps_parameters, family_only=defer)
        if defer and isinstance(settled_ps, str):
            pending_point = (ps_parameters, settled_ps, len(stops), len(notes))
        decided_ps = settle_path_sum(settled_ps)
        if decided_ps is not None:
            return decided_ps
    else:
        limits["path sums"] = Limit("path sums", "switched off (use_path_sum)")

    if use_symbolic and symbolic.tensors is None and not live and not left.parameters:
        found_index = _one_sided_index(family_l, family_r)
        if found_index is not None:
            stops.append(("support", "differ"))
            return finish(
                EqualityVerdict.UNEQUAL,
                DecisionMethod.SYMBOLIC_WITNESS,
                f"entries differ at boundary index {found_index}: the support of one side's "
                "contraction, both entries summed exactly there",
                assumptions=(),
                counterexample=MappingProxyType({}),
                comparison=ComparisonResult(
                    EqualityMode.EXACT,
                    False,
                    f"entry {found_index} differs",
                    float("inf"),
                    index=found_index,
                ),
                samples_checked=checked,
            )

    induction_base: Decision | None = None
    if use_induction and max_depth > 0 and live:
        settled = _decide_by_induction(
            family_l,
            family_r,
            evaluated=oracle.evaluated,
            samples=samples,
            rules=rules,
            guard=guard,
            max_samples=max_samples,
            use_symbolic=use_symbolic,
            max_depth=max_depth,
            tolerance=tolerance,
            max_elements=max_elements,
            use_saturation=use_saturation,
            saturation_limits=saturation_limits,
            floors=floors,
        )
        if isinstance(settled, str) and nf_l is not None and nf_r is not None:
            settled = _induction_on_normal_forms(
                settled,
                nf_l,
                nf_r,
                certificates,
                evaluated=oracle.evaluated,
                samples=samples,
                rules=rules,
                guard=guard,
                max_samples=max_samples,
                use_symbolic=use_symbolic,
                max_depth=max_depth,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
                floors=floors,
            )
        proved = not isinstance(settled, str) and settled[0].value.startswith("equal")
        if not proved:
            point_decision = point_check()
            if point_decision is not None:
                return point_decision
        stops.extend(_induction_stops(settled if isinstance(settled, str) else settled[2]))
        if isinstance(settled, str):
            notes.append(f"induction: {settled}")
            induction_base = getattr(settled, "base", None)
            limits["induction"] = Limit("induction", getattr(settled, "cause", "") or settled)
        else:
            verdict, method, reason, evidence = settled
            unproved = verdict is EqualityVerdict.EQUAL and evidence.get("induction_proof") is None
            if (unproved or verdict is EqualityVerdict.UNKNOWN) and not _INDUCING.get():
                bounded = bounded_width()
                if bounded is not None:
                    return bounded
            if verdict is not EqualityVerdict.UNKNOWN:
                code = "proved" if verdict.value.startswith("equal") else "refuted"
                stops[:] = [x for x in stops if not x[0].startswith("induction")]
                stops.append(("induction", code))
            if verdict is EqualityVerdict.UNKNOWN:
                late_decision = point_check() or deferred_check()
                if late_decision is not None:
                    return late_decision
                limits["induction"] = Limit("induction", reason)
                reason = "; ".join([*notes, f"induction: {reason}"])
            own = cast("tuple[DimensionConstraint, ...]", evidence.pop("assumptions", ()))
            return finish(
                verdict,
                method,
                reason,
                assumptions=own,
                samples_checked=checked,
                **evidence,  # type: ignore[arg-type]
            )
    elif not use_induction:
        notes.append("induction disabled")
        limits["induction"] = Limit("induction", "switched off (use_induction)")
    elif not live:
        notes.append("no multiplicity symbol to induct on")
    else:
        notes.append("induction depth exhausted")
        limits["induction"] = Limit(
            "induction", f"no level left for {_named(live)}: max_depth is used up"
        )

    if use_induction and max_depth > 0 and live and not _INDUCING.get():
        bounded = bounded_width()
        if bounded is not None:
            return bounded
    late_decision = point_check() or deferred_check()
    if late_decision is not None:
        return late_decision
    return finish(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        "; ".join(notes),
        assumptions=(),
        samples_checked=checked,
        base_case=induction_base,
    )


class _Unsettled(str):
    """An induction rung's reason for not settling, with the base-case Decision it reached and
    the step that stopped it."""

    base: Decision | None
    cause: str

    def __new__(cls, text: str, base: Decision | None = None, cause: str = "") -> Self:
        out = super().__new__(cls, text)
        out.base = base
        out.cause = cause
        return out


def _named(names: Iterable[str]) -> str:
    return ", ".join(sorted(names))


def _base_limit(index: str, base: int, decision: Decision) -> str:
    """What stopped the base case ``decision`` of an induction."""
    inner = "; ".join(f"{x.method}: {x.cause}" for x in decision.limits)
    return (
        f"the case {index} = {base} is not proved{f' ({inner})' if inner else ''}; compare it "
        f"alone with {index} = {base} given"
    )


def _step_limit(index: str, result: InductionResult) -> str:
    """What stopped the step case ``result`` of an induction."""
    causes = [t.limit for t in result.tiers if t.limit]
    return f"the step from {index} to {index} + 1 is not proved: {'; '.join(causes)}"


@_trace.traced("decide.induction")
def _decide_by_induction(
    left: Diagram, right: Diagram, **options: Any
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """:func:`_induction_rung` with the shifted route (:func:`_decide_shifted`) only when no
    induction rung is running."""
    outer = not _INDUCING.get()
    token = _INDUCING.set(True)
    try:
        settled = _induction_rung(left, right, shift=outer, **options)
        unproved = isinstance(settled, str) or (
            settled[0] is EqualityVerdict.EQUAL and settled[3].get("induction_proof") is None
        )
        if outer and unproved:
            regrouped = _regrouped_induction(left, right)
            if regrouped is not None:
                return regrouped
        if outer and isinstance(settled, str):
            lifted = _generalized_induction(left, right, **options)
            if lifted is not None:
                return lifted
        if outer and unproved:
            met = _meeting_induction(left, right, **options)
            if met is not None:
                return met
        return settled
    finally:
        _INDUCING.reset(token)


def _regrouped_induction(
    left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | None:
    """An EQUAL carrying :func:`~archytaszx.semantics.radix_window.digits_induction`'s,
    :func:`~archytaszx.semantics.radix_window.register_rewrite`'s or
    :func:`~archytaszx.semantics.radix_window.regrouped_induction`'s
    kernel theorem over the one free multiplicity; None when it does not settle."""
    from archytaszx.semantics import kernel, radix_window

    mults = free_mult_symbols(left) | free_mult_symbols(right)
    if len(mults) != 1:
        return None
    (index,) = mults
    k = "k" if index != "k" else "k1"
    errors: tuple[type[Exception], ...] = (
        radix_window.RadixWindowError,
        kernel.KernelError,
        *_INDUCTION_ERRORS,
    )
    for route, how in (
        (radix_window.digits_induction, "digits passed through one register"),
        (radix_window.register_rewrite, "digit circuits read as maps of one register"),
    ):
        with _trace.span("decide.induction.digits"):
            try:
                proof = route(left, right, index, k)
            except errors:
                continue
        how += f"; induction over {index} by the radix window; holds for {index} >= 0; "
        how += "kernel proof built"
        evidence: dict[str, object] = {"induction_proof": proof, "assumptions": proof.assumptions}
        return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, how, evidence
    with _trace.span("decide.induction.regrouped"):
        try:
            theorem = radix_window.regrouped_induction(left, right, index, k)
        except errors:
            return None
    reason = (
        "slot nodes grouped and chain boxes split into aligned chains; induction over "
        f"{index} by the radix window, the grouping undone by regroup; holds for {index} >= 0; "
        "kernel proof built"
    )
    return (
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        reason,
        {"induction_proof": theorem, "assumptions": ()},
    )


REFUTED_SIZES = (1, 2)
"""The copy counts at which :func:`_refuted_at` compares the two sides."""

REFUTED_NODES = 12
"""The most nodes of both sides at one size that :func:`_refuted_at` gives to the ladder."""


def _refuted_at(
    left: Diagram, right: Diagram, index: str, size: int, tolerance: float, max_elements: int
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | None:
    """The UNEQUAL of both sides at ``index = size`` by path sums, or where they do not apply
    by the ladder without induction and contraction, confirmed on the sides or, where these are
    too large, by the two exact entries of the path sums; else None."""
    try:
        pair = _instantiate_index(left, index, size), _instantiate_index(right, index, size)
    except DOMAIN_ERRORS:
        return None
    point: Mapping[str, CheckAssignmentValue] | None = None
    try:
        compared = _compare_sums(*pair)
    except _SAMPLE_ERRORS:
        return None
    if isinstance(compared, str):
        if len(pair[0].nodes) + len(pair[1].nodes) > REFUTED_NODES:
            return None
        token = _NESTED.set(True)
        try:
            found = decide_general(
                *pair, samples=[], use_induction=False, use_symbolic=False, value_check=False
            )
        except DecideError:
            return None
        finally:
            _NESTED.reset(token)
        point = found.counterexample if found.verdict is EqualityVerdict.UNEQUAL else None
    elif compared.status == "unequal":
        point = dict(compared.point)
    if point is None:
        return None
    lifted = MappingProxyType({**dict(point), index: size})
    table = _symbol_table(left, right)
    refusal, confirmed = _oracle_compare(left, right, lifted, table, tolerance, max_elements)
    if confirmed is None:
        if refusal is None or not refusal.startswith(_SIZE_REFUSALS):
            return None
        if isinstance(compared, str) or not _entries_differ(compared) or not _concrete_pure(*pair):
            return None
        exact = _entry_decision(compared, True)
        assert exact.witness is not None
        return (
            exact.verdict,
            exact.method,
            f"the instance {index}={size} refuted: {exact.reason}",
            {
                "counterexample": lifted,
                "comparison": exact.comparison,
                "witness": replace(exact.witness, assignment=lifted),
                "assumptions": (),
            },
        )
    return (
        EqualityVerdict.UNEQUAL,
        DecisionMethod.ORACLE_COUNTEREXAMPLE,
        f"the instance {index}={size} refuted at {dict(lifted)!r}",
        {"counterexample": lifted, "comparison": confirmed, "assumptions": ()},
    )


def _meeting_induction(
    left: Diagram, right: Diagram, *, tolerance: float, max_elements: int, **_: Any
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | None:
    """The refutation of :func:`_refuted_at` at :data:`REFUTED_SIZES`, else an EQUAL carrying
    :func:`~archytaszx.semantics.meeting.meeting_induction`'s kernel theorem over the first
    multiplicity that settles; None when none does."""
    from archytaszx.semantics import kernel, meeting

    mults = free_mult_symbols(left) | free_mult_symbols(right)
    names = itertools.chain(("k",), (f"k{i}" for i in itertools.count(1)))
    k = next(name for name in names if name not in mults)
    errors: tuple[type[Exception], ...] = (
        meeting.MeetingError,
        kernel.KernelError,
        *_INDUCTION_ERRORS,
    )
    with _trace.span("decide.induction.meeting"):
        for index in sorted(mults):
            for size in REFUTED_SIZES:
                refuted = _refuted_at(left, right, index, size, tolerance, max_elements)
                if refuted is not None:
                    return refuted
            try:
                theorem = meeting.meeting_induction(left, right, index, k)
            except errors:
                continue
            reason = (
                f"induction over {index} with several copies peeled per step, cancelled "
                f"where they meet or regrouped; holds for {index} >= 0; kernel proof built"
            )
            return (
                EqualityVerdict.EQUAL,
                DecisionMethod.INDUCTION,
                reason,
                {"induction_proof": theorem, "assumptions": ()},
            )
    return None


def _generalized_induction(
    left: Diagram, right: Diagram, **options: Any
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | None:
    """An EQUAL of :func:`_induction_rung` on the pair with one phase constant ``c`` read by
    the index made a real symbol ``a``
    (:func:`~archytaszx.semantics.induction.generalized_constant`), its kernel theorem taken
    at ``a = c`` (:func:`~archytaszx.semantics.kernel.phase_instance`); None when no such
    EQUAL carries a kernel theorem."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import _phase_symbols, generalized_constant

    mults = free_mult_symbols(left) | free_mult_symbols(right)
    if (_phase_symbols(left) | _phase_symbols(right)) - mults:
        return None
    for index in sorted(mults):
        found = generalized_constant(left, right, index)
        if found is None:
            continue
        lifted_l, lifted_r, name, c = found
        lifted: dict[str, Any] = {**options, "evaluated": [], "samples": None}
        with _trace.span("decide.induction.generalized", name):
            settled = _induction_rung(lifted_l, lifted_r, shift=False, **lifted)
        if isinstance(settled, str) or settled[0] is not EqualityVerdict.EQUAL:
            continue
        verdict, method, reason, evidence = settled
        theorem = evidence.get("induction_proof")
        if theorem is None:
            continue
        try:
            moved = kernel.phase_instance(cast("kernel.Theorem", theorem), name, c)
            theorem = kernel.trans(
                kernel.iso(left, moved.lhs),
                kernel.trans(moved, kernel.iso(moved.rhs, right)),
            )
        except kernel.KernelError:
            continue
        return (
            verdict,
            method,
            f"for every real {name} in place of {c}: {reason}; taken at {name} = {c}",
            {**evidence, "induction_proof": theorem},
        )
    return None


_INDUCING: contextvars.ContextVar[bool] = contextvars.ContextVar("decide_inducing", default=False)


def _induction_on_normal_forms(
    unsettled: str,
    nf_l: NormalForm,
    nf_r: NormalForm,
    certificates: Sequence[Certificate],
    **options: Any,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """:func:`_decide_by_induction` on the two normal forms when either side reduced; an EQUAL
    keeps its kernel theorem as left -> left normal form = right normal form <- right (the
    normal-form certificates around the induction theorem); otherwise ``unsettled``."""
    if not (nf_l.results or nf_r.results) or len(certificates) != 2:
        return unsettled
    with _trace.span("decide.induction.normal_forms"):
        settled = _decide_by_induction(nf_l.diagram, nf_r.diagram, **options)
    if isinstance(settled, str) or settled[0] is not EqualityVerdict.EQUAL:
        return unsettled
    verdict, method, reason, evidence = settled
    theorem = evidence.get("induction_proof")
    if theorem is not None:
        from archytaszx.semantics import kernel

        try:
            to_l, to_r = (kernel.check(c) for c in certificates)
            proved = cast("kernel.Theorem", theorem)
            theorem = kernel.trans(
                kernel.trans(to_l, kernel.iso(to_l.rhs, proved.lhs)),
                kernel.trans(
                    proved, kernel.trans(kernel.iso(proved.rhs, to_r.rhs), kernel.symm(to_r))
                ),
            )
        except kernel.KernelError as exc:
            theorem = None
            reason = f"{reason}; the normal-form certificates do not join it: {exc}"
    return (
        verdict,
        method,
        f"on the normal forms: {reason}",
        {
            **evidence,
            "induction_proof": theorem,
            "assumptions": _joined(
                evidence, (*nf_l.assumed_constraints, *nf_r.assumed_constraints)
            ),
        },
    )


def _induction_rung(
    left: Diagram,
    right: Diagram,
    *,
    shift: bool,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    max_samples: int,
    use_symbolic: bool,
    max_depth: int,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
    floors: Mapping[str, int] | None = None,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """The induction rung: a settled (verdict, method, reason, evidence), or why it did not
    settle; with ``shift``, a base of 1 from a box ``index - c`` first tries
    :func:`_decide_shifted`."""
    try:
        index = choose_index(left, right)
    except InductionError as exc:
        return str(exc)
    base: int | None = None
    pair: tuple[Diagram, Diagram] | None = None
    for candidate in (0, 1):
        try:
            pair = (
                _instantiate_index(left, index, candidate),
                _instantiate_index(right, index, candidate),
            )
        except DOMAIN_ERRORS:
            continue
        base = candidate
        break
    if base is None or pair is None:
        return _Unsettled(
            f"neither {index}=0 nor {index}=1 instantiates both sides",
            cause=f"no case to start from: the sides exist at neither {index} = 0 nor {index} = 1",
        )
    shift_reason = ""
    if shift and base != 0 and _least_offset(left, right, index) < 0:
        shifted = _decide_shifted(
            left,
            right,
            index,
            -_least_offset(left, right, index),
            evaluated=evaluated,
            samples=samples,
            rules=rules,
            guard=guard,
            max_samples=max_samples,
            use_symbolic=use_symbolic,
            max_depth=max_depth,
            tolerance=tolerance,
            max_elements=max_elements,
            use_saturation=use_saturation,
            saturation_limits=saturation_limits,
        )
        if not isinstance(shifted, str):
            return shifted
        shift_reason = f"; shifted: {shifted}"
    base_options: dict[str, object] = {
        "rules": rules,
        "guard": guard,
        "samples": None if samples is None else _restrict_samples(samples, index, *pair),
        "max_samples": max_samples,
        "use_symbolic": use_symbolic,
        "use_induction": True,
        "max_depth": max_depth - 1,
        "tolerance": tolerance,
        "max_elements": max_elements,
        "use_saturation": use_saturation,
        "saturation_limits": saturation_limits,
    }
    with _trace.span("decide.induction.base"):
        token = _NESTED.set(True)
        try:
            base_decision = (
                decide_general(pair[0], pair[1], **base_options)  # type: ignore[arg-type]
                if floors is None
                else _decide(pair[0], pair[1], mixed=False, floors=floors, **base_options)  # type: ignore[arg-type]
            )
        finally:
            _NESTED.reset(token)
    if (
        base_decision.verdict is EqualityVerdict.UNEQUAL
        and base_decision.counterexample is not None
    ):
        lifted = MappingProxyType({**dict(base_decision.counterexample), index: base})
        confirmed = _confirm_mismatch(left, right, lifted, tolerance, max_elements)
        if confirmed is not None:
            return (
                EqualityVerdict.UNEQUAL,
                DecisionMethod.ORACLE_COUNTEREXAMPLE,
                f"base case {index}={base} refuted at {dict(lifted)!r}",
                {
                    "counterexample": lifted,
                    "comparison": confirmed,
                    "assumptions": (),
                    "base_case": base_decision,
                },
            )
    if base_decision.verdict is not EqualityVerdict.EQUAL:
        return _Unsettled(
            f"base case {index}={base} not proved: {base_decision.reason}",
            base_decision,
            _base_limit(index, base, base_decision),
        )

    witness = _base_witness(left, right, index, base, evaluated, tolerance, max_elements)
    reasons: list[str] = []
    causes: list[str] = []
    from archytaszx.semantics.induction import _phase_symbols

    attempts = [(False, witness), (True, witness)]
    if witness and set(witness) & (_phase_symbols(left) | _phase_symbols(right)):
        attempts += [(False, {}), (True, {})]
    for reversed_, held in attempts:
        first, second = (right, left) if reversed_ else (left, right)
        try:
            with _trace.span("decide.induction.step", "reversed" if reversed_ else "forward"):
                result = prove_by_induction(
                    first,
                    second,
                    index=index,
                    base=base,
                    witness=held,
                    ladder=_STEP_LADDER,
                    rules=rules,
                    tolerance=tolerance,
                    max_elements=max_elements,
                    proved_base=(*(pair[::-1] if reversed_ else pair), base_decision),
                    formal=not held,
                )
        except _INDUCTION_ERRORS as exc:
            reasons.append(f"step case declined: {type(exc).__name__}: {exc}")
            causes.append(f"the step from {index} to {index} + 1 is not set up: {exc}")
            continue
        if result.verdict is Verdict.REFUTED and result.counterexample is not None:
            lifted = MappingProxyType({**witness, index: result.counterexample})
            confirmed = _confirm_mismatch(left, right, lifted, tolerance, max_elements)
            if confirmed is not None:
                return (
                    EqualityVerdict.UNEQUAL,
                    DecisionMethod.ORACLE_COUNTEREXAMPLE,
                    f"induction refuted the claim at {dict(lifted)!r}",
                    {
                        "counterexample": lifted,
                        "comparison": confirmed,
                        "induction": result,
                        "induction_reversed": reversed_,
                        "assumptions": (),
                        "base_case": base_decision,
                    },
                )
        if not result.proved:
            reasons.append(f"step case over {index} not proved: {result.reason}")
            causes.append(_step_limit(index, result))
            continue
        proof = (
            f"base case {index}={base} proved by {base_decision.method.value}; step case "
            f"proved by {result.discharge.value if result.discharge else 'none'}"
            f"{' with sides reversed' if reversed_ else ''}"
        )
        if base != 0:
            return (
                EqualityVerdict.UNKNOWN,
                DecisionMethod.NONE,
                f"{proof}; proved for {index} >= {base} only, {index}=0 does not instantiate",
                {
                    "induction": result,
                    "induction_reversed": reversed_,
                    "assumptions": (),
                    "base_case": base_decision,
                },
            )
        from archytaszx.semantics.induction_kernel import induction_theorem

        with _trace.span("decide.induction.kernel"):
            theorem, why = induction_theorem(
                left, right, result, reversed_, pair, base_decision, rules
            )
        built = "kernel proof built" if theorem is not None else f"no kernel proof: {why}"
        return (
            EqualityVerdict.EQUAL,
            DecisionMethod.INDUCTION,
            f"{proof}; holds for {index} >= 0; {built}",
            {
                "induction": result,
                "induction_reversed": reversed_,
                "assumptions": _induction_assumptions(base_decision, result),
                "induction_proof": theorem,
                "base_case": base_decision,
            },
        )
    opened = _decide_carry_open(
        left,
        right,
        index,
        evaluated=evaluated,
        rules=rules,
        guard=guard,
        max_samples=max_samples,
        use_symbolic=use_symbolic,
        max_depth=max_depth,
        tolerance=tolerance,
        max_elements=max_elements,
        use_saturation=use_saturation,
        saturation_limits=saturation_limits,
    )
    if not isinstance(opened, str):
        return opened
    periodic = _decide_periodic(
        left,
        right,
        index,
        rules=rules,
        guard=guard,
        tolerance=tolerance,
        max_elements=max_elements,
        use_saturation=use_saturation,
        saturation_limits=saturation_limits,
    )
    if not isinstance(periodic, str):
        return periodic
    counted = _decide_value_count(
        left,
        right,
        evaluated=evaluated,
        rules=rules,
        guard=guard,
        max_samples=max_samples,
        use_symbolic=use_symbolic,
        max_depth=max_depth,
        tolerance=tolerance,
        max_elements=max_elements,
        use_saturation=use_saturation,
        saturation_limits=saturation_limits,
    )
    if not isinstance(counted, str):
        return counted
    columns = _decide_column_count(left, right)
    if not isinstance(columns, str):
        return columns
    return _Unsettled(
        "; reversed: ".join(reasons)
        + f"; carry open: {opened}; periodic: {periodic}{shift_reason}; value count: {counted}"
        + f"; columns: {columns}",
        base_decision,
        "; ".join(dict.fromkeys(causes)),
    )


def _decide_column_count(
    left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL when :func:`~archytaszx.semantics.columns.induct_rows` proves the pair with its
    column boxes counted by a free ``m`` (:func:`~archytaszx.semantics.columns.generalise`) and
    its rows index ``n`` renamed ``s + c``: the kernel theorem carried back by
    :func:`~archytaszx.semantics.kernel.subst` at ``s = n - c`` and by
    :func:`~archytaszx.semantics.kernel.instance` at ``m = n``; else why not."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics import kernel
    from archytaszx.semantics.columns import ColumnsError, generalise, induct_rows, specialised
    from archytaszx.semantics.induction import (
        _all_free_symbols,
        _fresh_symbol_name,
        rename_multiplicity,
    )
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, Clause

    found = generalise(left, right)
    if found is None:
        return "no rows box beside column boxes on both sides"
    index = found.index
    c = max(0, -_least_offset(found.left, found.right, index))
    errors: tuple[type[Exception], ...] = (
        ColumnsError,
        kernel.KernelError,
        BangBoxError,
        *_INDUCTION_ERRORS,
    )
    with _trace.span("decide.induction.columns"):
        try:
            if c:
                taken = _all_free_symbols(found.left) | _all_free_symbols(found.right)
                s = _fresh_symbol_name("s", taken | {found.symbol})
                pair = [
                    rename_multiplicity(d, index, Mult(s) + c) for d in (found.left, found.right)
                ]
                inner = induct_rows(pair[0], pair[1], s)
                back = kernel.subst(inner, Clause(s, MULTIPLICITY, SHIFT, a=1, c=-c, fresh=index))
                theorem = kernel.trans(
                    kernel.iso(found.left, back.lhs),
                    kernel.trans(back, kernel.iso(back.rhs, found.right)),
                )
            else:
                theorem = induct_rows(found.left, found.right, index)
            carried = specialised(theorem, found, left, right)
        except errors as exc:
            return f"{index} rows, columns counted by {found.symbol}: {exc}"
    shifted = f" ({index} = s + {c}, carried back by subst)" if c else ""
    return (
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        (
            f"columns counted by {found.symbol}: induction over the {index} rows{shifted}; "
            f"holds for {index} >= {c}; kernel proof carried to {found.symbol} = {index} by "
            "instance"
        ),
        {"induction_proof": carried, "assumptions": ()},
    )


def _decide_value_count(
    left: Diagram,
    right: Diagram,
    *,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    **options: Any,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL when the induction rung settles the pair with its power box count ``b^e`` counted
    by a free ``N`` (:func:`~archytaszx.semantics.valuecount.generalise`) EQUAL; its kernel
    theorem carried back at ``N = b^e`` (:func:`~archytaszx.semantics.valuecount.specialised`);
    else why not. The base case is tried only after :func:`_value_count_step` proves the step."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.valuecount import generalise, specialised

    found = generalise(left, right)
    if found is None:
        return "no single power box count"
    stepped = _value_count_step(found.left, found.right, found.symbol, options)
    if stepped is not None:
        copied = _value_count_by_copies(found, left, right)
        if not isinstance(copied, str):
            return copied
        return f"{found.power.to_sympy()} counted by {found.symbol}: {stepped}; copies: {copied}"
    power = found.power.to_sympy()
    points: list[Mapping[str, CheckAssignmentValue]] = []
    for point in evaluated:
        values = {s: point.get(str(s)) for s in power.free_symbols}
        if all(isinstance(v, int) for v in values.values()):
            points.append({**point, found.symbol: int(power.xreplace(values))})
    with _trace.span("decide.induction.value_count"):
        settled = _decide_by_induction(
            found.left, found.right, evaluated=points, samples=None, **options
        )
    label = f"{power} counted by {found.symbol}"
    if isinstance(settled, str):
        return f"{label}: {settled}"
    verdict, _method, reason, evidence = settled
    if verdict is not EqualityVerdict.EQUAL:
        return f"{label}: {verdict.value}: {reason}"
    theorem = evidence.get("induction_proof")
    if not isinstance(theorem, kernel.Theorem):
        return f"{label}: equal with no kernel proof: {reason}"
    try:
        carried = specialised(theorem, found, left, right)
    except kernel.KernelError as exc:
        return f"{label}: the kernel refused {found.symbol} = {power}: {exc}"
    return (
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        f"{label}: {reason}; kernel proof carried to {found.symbol} = {power} by instance",
        {**evidence, "induction_proof": carried},
    )


def _value_count_by_copies(
    found: Generalised, left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL when :func:`~archytaszx.semantics.lemmas.induct_by_copies` proves ``found``'s pair
    over its free count, the kernel theorem carried back at ``N = b^e``
    (:func:`~archytaszx.semantics.valuecount.specialised`); else why not."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.lemmas import LemmaError, induct_by_copies
    from archytaszx.semantics.valuecount import specialised

    errors: tuple[type[Exception], ...] = (
        LemmaError,
        kernel.KernelError,
        BangBoxError,
        *_INDUCTION_ERRORS,
    )
    with _trace.span("decide.induction.value_count.copies"):
        try:
            theorem = induct_by_copies(found.left, found.right, found.symbol)
            carried = specialised(theorem, found, left, right)
        except errors as exc:
            return str(exc)
    power = found.power.to_sympy()
    return (
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        (
            f"{power} counted by {found.symbol}: induction over {found.symbol} with a per-copy "
            f"lemma; kernel proof carried to {found.symbol} = {power} by instance"
        ),
        {"induction_proof": carried, "assumptions": ()},
    )


def _value_count_step(
    left: Diagram, right: Diagram, symbol: str, options: Mapping[str, Any]
) -> str | None:
    """None when the step case over ``symbol`` from 0 is proved in one direction with the base
    not looked at (:func:`~archytaszx.semantics.induction.settles_step`); else why
    neither direction proves it."""
    reasons: list[str] = []
    with _trace.span("decide.induction.value_count.step"):
        for first, second in ((left, right), (right, left)):
            try:
                why = settles_step(
                    first,
                    second,
                    index=symbol,
                    base=0,
                    ladder=_STEP_LADDER,
                    rules=options.get("rules"),
                    tolerance=options["tolerance"],
                    max_elements=options["max_elements"],
                )
            except _INDUCTION_ERRORS as exc:
                reasons.append(f"step case declined: {type(exc).__name__}: {exc}")
                continue
            if why is None:
                return None
            reasons.append(f"step case over {symbol} not proved: {why}")
    return "; reversed: ".join(reasons)


def _decide_shifted(
    left: Diagram,
    right: Diagram,
    index: str,
    c: int,
    *,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    samples: Sequence[Mapping[str, CheckAssignmentValue]] | None,
    **options: Any,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL for ``index >= c`` when the induction rung settles both sides with ``index``
    renamed ``s + c`` (``s`` fresh) EQUAL; its kernel theorem carried back by
    :func:`~archytaszx.semantics.kernel.subst` at ``s = index - c`` (domain ``index >= c``);
    else why not."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import (
        _all_free_symbols,
        _fresh_symbol_name,
        rename_multiplicity,
    )
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, Clause

    s = _fresh_symbol_name("s", _all_free_symbols(left) | _all_free_symbols(right))

    def moved(
        points: Sequence[Mapping[str, CheckAssignmentValue]],
    ) -> list[Mapping[str, CheckAssignmentValue]]:
        out: list[Mapping[str, CheckAssignmentValue]] = []
        for point in points:
            rest = {k: v for k, v in point.items() if k != index}
            value = point.get(index)
            if value is None:
                out.append(rest)
            elif isinstance(value, int) and value >= c:
                out.append({**rest, s: value - c})
        return out

    try:
        pair = tuple(rename_multiplicity(d, index, Mult(s) + c) for d in (left, right))
    except _INDUCTION_ERRORS as exc:
        return f"{index} = {s} + {c}: {type(exc).__name__}: {exc}"
    settled = _decide_by_induction(
        pair[0],
        pair[1],
        evaluated=moved(evaluated),
        samples=None if samples is None else moved(samples),
        **options,
    )
    if isinstance(settled, str):
        return f"{index} = {s} + {c}: {settled}"
    verdict, method, reason, evidence = settled
    if verdict is not EqualityVerdict.EQUAL:
        return f"{index} = {s} + {c}: {verdict.value}: {reason}"
    theorem = evidence.get("induction_proof")
    built = ""
    if isinstance(theorem, kernel.Theorem):
        clause = Clause(s, MULTIPLICITY, SHIFT, a=1, c=-c, fresh=index)
        try:
            back = kernel.subst(theorem, clause)
            theorem = kernel.trans(
                kernel.iso(left, back.lhs),
                kernel.trans(back, kernel.iso(back.rhs, right)),
            )
            built = f"; kernel proof carried to {index} >= {c} by subst at {s} = {index} - {c}"
        except kernel.KernelError as exc:
            theorem, built = None, f"; no kernel proof: subst at {s} = {index} - {c}: {exc}"
    reason = (
        f"with {index} = {s} + {c}: {reason}; holds for {index} >= {c} ({index} < {c} does not "
        f"instantiate){built}"
    )
    return verdict, method, reason, {**evidence, "induction_proof": theorem}


def _decide_periodic(
    left: Diagram,
    right: Diagram,
    index: str,
    *,
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL when each side reads ``index`` only in its scalar and at most one chain box's
    multiplicity, the transfer matrix of each such chain has a scalar power, both sides scale
    by one constant from ``index`` to ``index + p`` (``p`` the periods' least common multiple,
    :mod:`~archytaszx.semantics.periodic`), and the pairs at ``index = 0 .. p - 1`` are equal,
    with a kernel theorem by :func:`~archytaszx.semantics.kernel.periodic` when each pair's
    decision gives one; else why not."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.periodic import PeriodicError, chain_period, scaling

    try:
        periods = [chain_period(side, index) for side in (left, right)]
        if all(p is None for p in periods):
            return "neither side holds a chain over the index"
        step = math.lcm(*(p[0] for p in periods if p is not None))
        ratios = [scaling(side, index, step) for side in (left, right)]
    except PeriodicError as exc:
        return str(exc)
    if simplify(ratios[0] - ratios[1]) != 0:
        return (
            f"the two sides scale by {ratios[0]} and {ratios[1]} from {index} to {index} + {step}"
        )
    bases: list[tuple[Decision, tuple[Diagram, Diagram]]] = []
    token = _NESTED.set(True)
    try:
        for value in range(step):
            pair = (
                _instantiate_index(left, index, value),
                _instantiate_index(right, index, value),
            )
            base = decide_general(
                *pair,
                rules=rules,
                guard=guard,
                use_induction=False,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
            )
            if base.verdict is not EqualityVerdict.EQUAL:
                return f"the pair at {index} = {value} is {base.verdict.value}"
            bases.append((base, pair))
    except DOMAIN_ERRORS as exc:
        return f"{type(exc).__name__}: {exc}"
    finally:
        _NESTED.reset(token)

    def proved(base: Decision, pair: tuple[Diagram, Diagram]) -> Theorem:
        try:
            return kernel.from_decision(base, *pair)
        except kernel.KernelError:
            return kernel.contraction(*pair)

    theorem: object = None
    try:
        theorem = kernel.periodic(left, right, index, [proved(b, p) for b, p in bases])
        built = "kernel proof built"
    except kernel.KernelError as exc:
        built = f"no kernel proof: {exc}"
    reason = (
        f"periodic: each side scales by {ratios[0]} from {index} to {index} + {step} (a scalar "
        f"power of each chain's transfer matrix) and the pairs at {index} = 0 .. {step - 1} are "
        f"equal; {built}"
    )
    evidence = {
        "induction_proof": theorem,
        "assumptions": assumed(c for b, _p in bases for c in b.assumptions),
    }
    return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, reason, evidence


class _Unbounded(str):
    """The bounded-width rung's reason for not settling, with its stop code."""

    code: str

    def __new__(cls, text: str, code: str) -> Self:
        out = super().__new__(cls, text)
        out.code = code
        return out


@_trace.traced("decide.bounded_width")
def _decide_bounded_width(
    left: Diagram, right: Diagram, at: Mapping[str, CheckAssignmentValue] = MappingProxyType({})
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | _Unbounded:
    """EQUAL or UNEQUAL for a pair over one count at fixed dimensions whose copies are linked
    with bounded width (:mod:`~archytaszx.semantics.bounded_width`): an invariant span with its
    kernel theorem, or the least count that differs with an entry computed again on the diagrams
    there, its point joined with ``at``; else why not."""
    from archytaszx.semantics import bounded_width as bw
    from archytaszx.semantics import kernel

    fam = bw.family(left, right)
    if isinstance(fam, bw.Outside):
        opened = _decide_open_width(left, right) or _decide_patterns(left, right)
        opened = opened or _decide_affine(left, right)
        return opened or _Unbounded(str(fam), "outside")
    size = f"cuts of dimension {fam.left.width} and {fam.right.width}"
    size += f", copies of period {fam.p}" if fam.p > 1 else ""
    try:
        settled = bw.settle(fam)
        found = settled.difference
        if found is None:
            theorem = kernel.bounded_width(left, right, settled.spans)
            reason = (
                f"bounded width ({size}): the {settled.dimension}-dimensional span of the joint "
                f"cut states holds the start, is mapped into itself by every copy and is killed "
                f"by the end; kernel proof built"
            )
            evidence: dict[str, object] = {"induction_proof": theorem}
            return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, reason, evidence
        point = _admissible_point(left, right, settled)
        entries = None if point is None else bw.entries_at(left, right, fam.index, found)
    except bw.OverLimit as exc:
        return _Unbounded(f"{size}: {exc}", "over_limit")
    except LaurentError as exc:
        return _Unbounded(f"{size}: {exc}", "outside")
    except kernel.KernelError as exc:
        return _Unbounded(f"{size}: {exc}", "error")
    except DOMAIN_ERRORS as exc:
        return _Unbounded(f"{size}: {type(exc).__name__}: {exc}", "error")
    if point is None:
        return _Unbounded(f"{size}: they differ at {fam.index} = {found.count} only", "not_allowed")
    if entries is None or entries[0] == entries[1]:
        return _Unbounded(f"{size}: the entry found does not differ", "recheck_failed")
    one, two = (e.to_complex() for e in entries)
    texts = (str(entries[0]), str(entries[1])) if one == two else ("", "")
    point = MappingProxyType({**at, **point})
    witness = EntryWitness(point, found.index, one, two, *texts)
    before = f", equal at every smaller {fam.index}" if found.count else ""
    reason = (
        f"bounded width ({size}): the sides differ at {fam.index} = {found.count}{before}: "
        f"boundary index {found.index}: {witness.shown}"
    )
    gap = f"entry {found.index} differs by {witness.deviation}"
    evidence = {
        "counterexample": point,
        "comparison": ComparisonResult(EqualityMode.EXACT, False, gap, witness.deviation),
        "witness": witness,
    }
    return EqualityVerdict.UNEQUAL, DecisionMethod.SYMBOLIC_WITNESS, reason, evidence


@_trace.traced("decide.open_width")
def _decide_open_width(
    left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | _Unbounded | None:
    """EQUAL or UNEQUAL for a pair over one count on one wire of a symbolic dimension
    (:mod:`~archytaszx.semantics.open_width`): its kernel theorem, or the least dimension tried
    that differs, settled there by :func:`_decide_bounded_width`; else why not, None for a pair of
    another shape."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics import open_width as ow
    from archytaszx.semantics.bounded_width import Outside, OverLimit
    from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate

    try:
        pair = ow.line(left, right)
        least = ow.least_dimension(pair, 0)
        if least is None and ow.first_difference(pair.above) is None:
            theorem = kernel.open_width(left, right)
            small = f", and as matrices at {pair.dim} = " if pair.small else ""
            small += ", ".join(map(str, pair.small))
            reason = (
                f"open width: on one wire of dimension {pair.dim} the sides agree at the first "
                f"{pair.above.steps} values of {pair.index} as combinations of as many operators "
                f"at every {pair.dim} >= {pair.open_from}{small}; kernel proof built"
            )
            evidence: dict[str, object] = {"induction_proof": theorem}
            return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, reason, evidence
        least = ow.least_dimension(pair) if least is None else least
    except Outside:
        return None
    except OverLimit as exc:
        return _Unbounded(f"one wire of symbolic dimension: {exc}", "over_limit")
    except kernel.KernelError as exc:
        return _Unbounded(f"one wire of symbolic dimension: {exc}", "error")
    size = f"one wire of dimension {pair.dim}"
    if least is None:
        return _Unbounded(f"{size}: the sides differ only as symbolic operators", "undecided")
    if not _admissible({pair.dim: least}, _symbol_table(left, right)):
        return _Unbounded(f"{size}: they differ at {pair.dim} = {least} only", "not_allowed")
    clause = validate(parse_restriction({pair.dim: f"= {least}"}), left, right)
    settled = _decide_bounded_width(*subst_pair(left, right, clause), {pair.dim: least})
    if isinstance(settled, _Unbounded) or settled[0] is not EqualityVerdict.UNEQUAL:
        said = settled if isinstance(settled, _Unbounded) else "found equal"
        return _Unbounded(f"{size}: not confirmed at {pair.dim} = {least}: {said}", "undecided")
    verdict, method, reason, evidence = settled
    return verdict, method, f"at {pair.dim} = {least}: {reason}", evidence


@_trace.traced("decide.patterns")
def _decide_patterns(
    left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | _Unbounded | None:
    """EQUAL or UNEQUAL for a pair over one count and one symbolic dimension whose nodes treat all
    labels alike but named ones (:mod:`~archytaszx.semantics.pattern_width`): its kernel theorem,
    or one of the least five dimensions settled as unequal by :func:`_decide_bounded_width`; else
    why not, None for a pair of another shape."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics import pattern_width as pw
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    size = "patterns of equal legs"
    try:
        pair = pw.patterns(left, right)
        if pw.first_difference(pair) is None:
            theorem = kernel.pattern_width(left, right)
            reason = (
                f"{size}: the sides agree at the first {pair.steps} values of {pair.index} as "
                f"combinations of as many patterns at every {pair.dim} >= {pair.floor}; kernel "
                "proof built"
            )
            evidence: dict[str, object] = {"induction_proof": theorem}
            return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, reason, evidence
    except Outside:
        return None
    except OverLimit as exc:
        return _Unbounded(f"{size}: {exc}", "over_limit")
    except kernel.KernelError as exc:
        return _Unbounded(f"{size}: {exc}", "error")
    found = _unequal_at(left, right, pair.dim, pair.floor)
    if isinstance(found, str):
        why = found or "the sides differ only as combinations of patterns"
        return _Unbounded(f"{size}: {why}", "undecided")
    return found


def _unequal_at(
    left: Diagram, right: Diagram, dim: str, least: int
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """UNEQUAL at one of the five dimensions from ``least`` by :func:`_decide_bounded_width`; else
    the dimension that it does not settle, empty when the sides are equal at each."""
    from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate

    table = _symbol_table(left, right)
    for d in range(least, least + 5):
        if not _admissible({dim: d}, table):
            continue
        clause = validate(parse_restriction({dim: f"= {d}"}), left, right)
        settled = _decide_bounded_width(*subst_pair(left, right, clause), {dim: d})
        if isinstance(settled, _Unbounded):
            return f"not settled at {dim} = {d}: {settled}"
        verdict, method, reason, evidence = settled
        if verdict is EqualityVerdict.UNEQUAL:
            return verdict, method, f"at {dim} = {d}: {reason}", evidence
    return ""


@_trace.traced("decide.affine")
def _decide_affine(
    left: Diagram, right: Diagram
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | _Unbounded | None:
    """EQUAL or UNEQUAL for a pair over one count and one symbolic dimension whose copies are
    integer maps of the labels (:mod:`~archytaszx.semantics.affine_width`): its kernel
    theorem, or :func:`_unequal_at`; else why not, None for a pair of another shape."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.affine_width import affine
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    size = "integer maps of labels"
    try:
        pair = affine(left, right)
        if not pair.differ:
            theorem = kernel.affine_width(left, right)
            reason = (
                f"{size}: the maps of the sides are the same integer matrix at every {pair.index}, "
                f"by a recurrence of {len(pair.terms)} terms, and so the sides agree at every "
                f"{pair.dim}; kernel proof built"
            )
            evidence: dict[str, object] = {"induction_proof": theorem}
            return EqualityVerdict.EQUAL, DecisionMethod.INDUCTION, reason, evidence
    except Outside:
        return None
    except OverLimit as exc:
        return _Unbounded(f"{size}: {exc}", "over_limit")
    except kernel.KernelError as exc:
        return _Unbounded(f"{size}: {exc}", "error")
    found = _unequal_at(left, right, pair.dim, 2)
    if isinstance(found, str):
        why = f"{pair.differ}, {found}" if found else pair.differ
        return _Unbounded(f"{size}: {why}", "undecided")
    return found


def _admissible_point(
    left: Diagram, right: Diagram, settled: Settled
) -> Mapping[str, CheckAssignmentValue] | None:
    """The assignment of the difference of ``settled``, its turns moved by whole periods into the
    symbols' assumptions; None when a symbol allows none."""
    found = settled.difference
    assert found is not None
    table = _symbol_table(left, right)
    whole = settled.tables.ring.scale
    out: dict[str, CheckAssignmentValue] = {settled.fam.index: found.count}
    for name, turns in found.turns.items():
        value = sp.Rational(turns.numerator, turns.denominator)
        moved = (value, value + whole, value - whole)
        allowed = (v for v in moved if _admissible({name: v}, table))
        chosen = next(allowed, None)
        if chosen is None:
            return None
        out[name] = chosen
    return MappingProxyType(out) if _admissible(out, table) else None


def _decide_carry_open(
    left: Diagram,
    right: Diagram,
    index: str,
    *,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    max_samples: int,
    use_symbolic: bool,
    max_depth: int,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL by induction on the pair with the carry left open after the chain
    (:func:`~archytaszx.semantics.carry_open.open_carry`, either side holding the chain), the
    open pair proved by this rung and the closed pair decided without induction; else why
    not."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.carry_open import CHAIN_END_CUTS, open_carry

    reasons: list[str] = []
    for flipped in (False, True):
        first, second = (right, left) if flipped else (left, right)
        try:
            carry = open_carry(first, second, index)
        except _INDUCTION_ERRORS as exc:
            reasons.append(str(exc))
            continue
        with _trace.span("decide.induction.carry_open"):
            inner = _decide_by_induction(
                carry.left_open,
                carry.right_open,
                evaluated=evaluated,
                samples=None,
                rules=rules,
                guard=guard,
                max_samples=max_samples,
                use_symbolic=use_symbolic,
                max_depth=max_depth,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
            )
        if isinstance(inner, str) or inner[0] is not EqualityVerdict.EQUAL:
            reasons.append("the open pair is not proved by induction")
            continue
        _verdict, _method, inner_reason, evidence = inner
        token = _NESTED.set(True)
        try:
            closing = decide_general(
                carry.closed,
                second,
                rules=rules,
                guard=guard,
                use_induction=False,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
            )
        finally:
            _NESTED.reset(token)
        if closing.verdict is not EqualityVerdict.EQUAL:
            reasons.append(f"the closed pair is {closing.verdict.value}")
            continue
        theorem: object = None
        why = ""
        proof = evidence.get("induction_proof")
        if proof is None:
            why = "the open pair has no kernel proof"
        else:
            try:
                opened = kernel.congr(kernel.check(proof), first, carry.cut)
                closed = kernel.from_decision(closing, opened.rhs, second)
                theorem = kernel.trans(opened, closed)
                if flipped:
                    theorem = kernel.symm(theorem)
            except kernel.KernelError as exc:
                why = f"the kernel refused a piece: {exc}"
        built = "kernel proof built" if theorem is not None else f"no kernel proof: {why}"
        side = "right" if flipped else "left"
        reason = (
            f"carry left open after the {side} side's chain: {inner_reason}; the closed pair "
            f"is equal by {closing.method.value}; {built}"
        )
        return (
            EqualityVerdict.EQUAL,
            DecisionMethod.INDUCTION,
            reason,
            {
                **evidence,
                "induction_proof": theorem,
                "assumptions": _joined(evidence, closing.assumptions),
            },
        )
    for which in CHAIN_END_CUTS:
        cut_open = _decide_open_ends(
            left,
            right,
            index,
            which,
            evaluated=evaluated,
            rules=rules,
            guard=guard,
            max_samples=max_samples,
            use_symbolic=use_symbolic,
            max_depth=max_depth,
            tolerance=tolerance,
            max_elements=max_elements,
            use_saturation=use_saturation,
            saturation_limits=saturation_limits,
        )
        if not isinstance(cut_open, str):
            return cut_open
        reasons.append(f"chain ends ({which}): {cut_open}")
    return "; ".join(reasons)


def _decide_open_ends(
    left: Diagram,
    right: Diagram,
    index: str,
    which: str,
    *,
    evaluated: Sequence[Mapping[str, CheckAssignmentValue]],
    rules: Sequence[Rule] | None,
    guard: TerminationGuard,
    max_samples: int,
    use_symbolic: bool,
    max_depth: int,
    tolerance: float,
    max_elements: int,
    use_saturation: bool,
    saturation_limits: SaturationLimits,
) -> tuple[EqualityVerdict, DecisionMethod, str, dict[str, object]] | str:
    """EQUAL by induction on the pair with the wires from the link ends ``which`` of both chains
    over ``index`` cut (:func:`~archytaszx.semantics.carry_open.open_chain_ends`), the context
    and closed pairs decided without induction; else why not."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.carry_open import open_chain_ends

    try:
        ends = open_chain_ends(left, right, index, which)
    except _INDUCTION_ERRORS as exc:
        return str(exc)
    with _trace.span("decide.induction.open_ends"):
        inner = _decide_by_induction(
            ends.left_open,
            ends.right_open,
            evaluated=evaluated,
            samples=None,
            rules=rules,
            guard=guard,
            max_samples=max_samples,
            use_symbolic=use_symbolic,
            max_depth=max_depth,
            tolerance=tolerance,
            max_elements=max_elements,
            use_saturation=use_saturation,
            saturation_limits=saturation_limits,
        )
    if isinstance(inner, str) or inner[0] is not EqualityVerdict.EQUAL:
        return "the open pair is not proved by induction"
    _verdict, _method, inner_reason, evidence = inner
    token = _NESTED.set(True)
    try:
        sides = [
            decide_general(
                a,
                b,
                rules=rules,
                guard=guard,
                use_induction=False,
                tolerance=tolerance,
                max_elements=max_elements,
                use_saturation=use_saturation,
                saturation_limits=saturation_limits,
            )
            for a, b in ((left, ends.context), (ends.closed, right))
        ]
    finally:
        _NESTED.reset(token)
    for name, side in zip(("context", "closed"), sides, strict=True):
        if side.verdict is not EqualityVerdict.EQUAL:
            return f"the {name} pair is {side.verdict.value}"
    theorem: object = None
    why = ""
    proof = evidence.get("induction_proof")
    if proof is None:
        why = "the open pair has no kernel proof"
    else:
        try:
            lead = kernel.from_decision(sides[0], left, ends.context)
            opened = kernel.congr(kernel.check(proof), ends.context, ends.cut)
            closed = kernel.from_decision(sides[1], opened.rhs, right)
            theorem = kernel.trans(kernel.trans(lead, opened), closed)
        except kernel.KernelError as exc:
            why = f"the kernel refused a piece: {exc}"
    built = "kernel proof built" if theorem is not None else f"no kernel proof: {why}"
    reason = (
        f"chain ends ({which}) cut on both sides: {inner_reason}; the context and closed pairs "
        f"are equal by {sides[0].method.value} and {sides[1].method.value}; {built}"
    )
    return (
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        reason,
        {
            **evidence,
            "induction_proof": theorem,
            "assumptions": _joined(evidence, (*sides[0].assumptions, *sides[1].assumptions)),
        },
    )


def _joined(
    evidence: Mapping[str, object], more: Iterable[DimensionConstraint]
) -> tuple[DimensionConstraint, ...]:
    """The assumptions of an induction ``evidence``, then ``more``, by :func:`assumed`."""
    own = cast("tuple[DimensionConstraint, ...]", evidence.get("assumptions", ()))
    return assumed((*own, *more))
