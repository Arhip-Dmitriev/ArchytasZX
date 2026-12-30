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

"""REPL commands over a :class:`Session`: load, show, rules, match, apply, check, normalize,
decide, saturate, prove, induct, certificate, translate, name, names, undo, reset, detail and
help.

A command line is ``WORD args``; a line whose first word is not a command name or alias is
``load <line>``. ``@NAME`` stands for a named diagram wherever a diagram source is expected
(``@start`` and ``@current`` are built in).

No command sees the notation mode. :func:`execute` returns an :class:`Outcome` of blocks:
:class:`Text` (mode-independent lines) and :class:`State` (an engine object). Only
:func:`format_outcome` reads the mode, rendering each State with
:func:`~archytaszx.repl.printer.render`; DIRAC output therefore holds no graph listing.
:func:`detail_text` shows a command's full payload with every diagram state as
:func:`~archytaszx.repl.printer.render_detail` (listing and Dirac side by side).

:func:`execute` raises only :class:`CommandError` subclasses, the engine error chained as
``__cause__``; :func:`run` never raises for an ``Exception``, turning it into an ``ok=False``
outcome and storing an :class:`ErrorDetail` as ``session.last_detail``.

Numeric checks run only at user-supplied assignments or
:func:`~archytaszx.semantics.decide.sample_grid` points, overridden by supplied values; the
parameter environment is used only as the induction witness for non-multiplicity symbols.

Failure reports state the Dirac-level outcome of both sides, an oracle counterexample where
one exists, otherwise the furthest-simplified states and the bound that was hit.
"""

from __future__ import annotations

import copy
import difflib
import os
import re
import textwrap
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import partial
from types import MappingProxyType
from typing import TextIO, TypeAlias

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra.dimension import DimensionError
from archytaszx.algebra.phase import PhaseError
from archytaszx.algebra.scalar import ScalarError
from archytaszx.diagram.bangbox import (
    BangBoxError,
    Mult,
    free_mult_symbols,
    index_symbols,
    instantiate_symbol,
)
from archytaszx.diagram.general import GeneralDiagram
from archytaszx.diagram.generators import GeneratorError
from archytaszx.diagram.graph import Diagram, Direction, GraphError, NodeId, PortRef, Wire
from archytaszx.diagram.mixed import MixedError, Sheet, double, double_with_origin, is_pure, purify
from archytaszx.diagram.scalable import (
    ScalableDiagram,
    ScalableError,
    ScaleId,
    from_scalable,
    to_scalable,
)
from archytaszx.diagram.validate import ValidateError, require_one_role
from archytaszx.memory import memory_errors
from archytaszx.repl import zxdraw
from archytaszx.repl.blocktext import BlockTextError, source_text
from archytaszx.repl.parser import (
    ParseError,
    ParseGrammarError,
    RuleStep,
    apply_step,
    parse,
    parse_step,
)
from archytaszx.repl.printer import (
    DEFAULT_MODE,
    NotationMode,
    PrinterError,
    dirac,
    drawing,
    render,
    render_detail,
    render_dirac,
    render_graph,
)
from archytaszx.rewrite.cache import CacheError
from archytaszx.rewrite.egraph import (
    DEFAULT_LIMITS,
    EGraph,
    Extraction,
    SaturationReport,
)
from archytaszx.rewrite.engine import DEFAULT_GUARD, RewriteResult, RewriteStep, apply
from archytaszx.rewrite.match_template import TemplatePattern
from archytaszx.rewrite.normal_form import NormalForm, normal_form
from archytaszx.rewrite.rule import RewriteError, Rule
from archytaszx.rewrite.rules_library import RULES, fixed_template_scalar, lookup_rule
from archytaszx.rewrite.sheet import (
    SheetStep,
    dissolve,
    enclose,
    fuse_sheet,
    join_scales,
    kill_scale,
    split_scale,
)
from archytaszx.rewrite.tactics import DEFAULT_SEARCH_LIMITS
from archytaszx.semantics import kernel
from archytaszx.semantics.as_written import (
    Written,
    answer,
    bound,
    decision_claim,
    heavy,
    kept_apart,
    own_number,
    proof_claim,
    readings,
    searchable,
    written,
)
from archytaszx.semantics.boundary import differ_at
from archytaszx.semantics.certificate import (
    Certificate,
    CertificateError,
    CheckMethod,
    Derivation,
    DerivationKind,
    VerificationReport,
    certify,
    compare_structure,
    verify,
)
from archytaszx.semantics.check import (
    DEFAULT_TOLERANCE,
    CheckAssignmentValue,
    CheckError,
    ComparisonResult,
    EqualityMode,
    compare,
)
from archytaszx.semantics.contract_numeric import ContractError
from archytaszx.semantics.contract_symbolic import SymbolicContractionError
from archytaszx.semantics.decide import (
    DECIDE_SATURATION_LIMITS,
    ClauseError,
    DecideError,
    DecideGrammarError,
    Decision,
    DecisionMethod,
    EqualityVerdict,
    _family,
    decide_general,
    interface_point,
    numbers_put_in,
    refuted_pair,
    sample_grid,
)
from archytaszx.semantics.decision_check import (
    ValueCheck,
    mismatch_of,
    rests_on,
    theorem_checks,
)
from archytaszx.semantics.defined import (
    counts_where,
    defined_conditions,
    defined_text,
    holds_where,
)
from archytaszx.semantics.denote import DenoteError
from archytaszx.semantics.discard_sizes import size_restrictions
from archytaszx.semantics.induction import (
    DEFAULT_MAX_STEPS,
    InductionError,
    InductionResult,
    Verdict,
    prove_by_induction,
)
from archytaszx.semantics.interop import (
    InteropError,
    RoundTripReport,
    SheetCheck,
    check_round_trip,
    check_sheet_step,
)
from archytaszx.semantics.lean_fraction import unproved_scalars
from archytaszx.semantics.lean_imports import named_imports
from archytaszx.semantics.lean_net import (
    has_conditions,
    has_network,
    has_phase_count,
    has_plain_phases,
    without_lemma,
)
from archytaszx.semantics.lean_range_bridge import with_ranges
from archytaszx.semantics.lean_range_text import RangeUnread
from archytaszx.semantics.lean_restrict import header
from archytaszx.semantics.lean_text import GENERAL_TEXT, UNREAD, TextUnread, stated, with_text
from archytaszx.semantics.prove import (
    InductionProof,
    ProofCertificate,
    ProofCheck,
    ProofOutcome,
    ProofStatus,
    ProveError,
    check_proof,
    prove_exhaustive_general,
    prove_general,
)
from archytaszx.semantics.refute_check import recheck_interface
from archytaszx.semantics.restrict import EQ, Clause, Restriction, parse_restriction, validate


class CommandError(Exception):
    """Base class for all errors raised by this module."""


class CommandGrammarError(CommandError):
    """A malformed command line: unknown option, bad assignment, missing argument."""


class CommandDomainError(CommandError):
    """A well-formed command the session or the engine cannot carry out."""


_ENGINE_ERRORS: tuple[type[Exception], ...] = (
    BangBoxError,
    CacheError,
    CertificateError,
    CheckError,
    ContractError,
    DecideError,
    DenoteError,
    DimensionError,
    GeneratorError,
    GraphError,
    InductionError,
    InteropError,
    MixedError,
    ParseError,
    PhaseError,
    PrinterError,
    ProveError,
    RewriteError,
    ScalableError,
    ScalarError,
    SymbolicContractionError,
    ValidateError,
)
_ORACLE_ERRORS: tuple[type[Exception], ...] = (
    BangBoxError,
    CheckError,
    ContractError,
    DenoteError,
    DimensionError,
    GeneratorError,
    GraphError,
    PhaseError,
    ScalarError,
    ValidateError,
    MemoryError,
)
_NO_DIAGRAM = "no diagram loaded; use load"
_INDENT = "  "


# -- blocks, outcomes, session -------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Text:
    """Mode-independent output text."""

    text: str

    def __post_init__(self) -> None:
        """Type check: CommandGrammarError on a non-str."""
        if not isinstance(self.text, str):
            raise CommandGrammarError(f"Text.text must be a str, got {type(self.text).__name__}")


@dataclass(frozen=True, slots=True)
class State:
    """An engine state that :func:`format_outcome` renders with ``printer.render``."""

    state: object


@dataclass(frozen=True, slots=True)
class Proof:
    """A proof artefact that :func:`format_outcome` writes out with :func:`proof_text`."""

    proof: object


Block: TypeAlias = "Text | State | Proof"


@dataclass(frozen=True, slots=True)
class Outcome:
    """One command's result: its canonical name, success, output blocks, full payload, and
    whether it changed the session state."""

    command: str
    ok: bool
    blocks: tuple[Block, ...]
    detail: object | None
    changed: bool

    def __post_init__(self) -> None:
        """Type checks: CommandGrammarError on a bad field."""
        if not isinstance(self.command, str):
            raise CommandGrammarError("Outcome.command must be a str")
        if not isinstance(self.ok, bool) or not isinstance(self.changed, bool):
            raise CommandGrammarError("Outcome.ok and Outcome.changed must be bool")
        if not isinstance(self.blocks, tuple) or not all(
            isinstance(b, (Text, State, Proof)) for b in self.blocks
        ):
            raise CommandGrammarError("Outcome.blocks must be a tuple of Text, State or Proof")


@dataclass(frozen=True, slots=True)
class ErrorDetail:
    """A failed line: the line, the command, the exception class chain (``__cause__`` order),
    its messages, and the current diagram at the time."""

    line: str
    command: str
    error_types: tuple[str, ...]
    messages: tuple[str, ...]
    state: Diagram | None

    def __post_init__(self) -> None:
        """Type checks: CommandGrammarError on a bad field."""
        if not isinstance(self.line, str) or not isinstance(self.command, str):
            raise CommandGrammarError("ErrorDetail.line and command must be str")
        for name in ("error_types", "messages"):
            value = getattr(self, name)
            if not isinstance(value, tuple) or not all(isinstance(v, str) for v in value):
                raise CommandGrammarError(f"ErrorDetail.{name} must be a tuple of str")
        if self.state is not None and not isinstance(self.state, Diagram):
            raise CommandGrammarError("ErrorDetail.state must be a Diagram or None")


ProofArtefact: TypeAlias = (
    "Certificate | ProofCertificate | InductionProof | kernel.Theorem | kernel.Refutation"
    " | kernel.Symbolic | kernel.RestrictedProof | kernel.FiniteProof | kernel.SizesProof"
)


@dataclass(frozen=True, slots=True)
class _Snapshot:
    """The undoable part of a session, taken before a state-changing command."""

    command: str
    current: Diagram | None
    start: Diagram | None
    results: tuple[RewriteResult, ...]
    scalable: ScalableDiagram | None
    sheet_steps: tuple[SheetStep, ...]


@dataclass(frozen=True, slots=True, eq=False)
class _Sides:
    """The two sides that ``proof`` is about, as they were given; ``general`` when they are the
    expansions of a pair with a general box."""

    proof: object
    left: Diagram
    right: Diagram
    general: bool = False


@dataclass(slots=True)
class Session:
    """REPL state: the current diagram, the derivation start and its replayable results, named
    diagrams, the scalable form and its sheet steps, the stored certificate (and the witness an
    induction certificate verifies at) and the latest proof, each with the sides it is about,
    the latest detail payload, the undo stack, the directory relative FILE paths resolve
    against, and whether decide evaluates stuck residual path sums (``tgateenum``)."""

    current: Diagram | None = None
    start: Diagram | None = None
    results: list[RewriteResult] = field(default_factory=list)
    names: dict[str, Diagram] = field(default_factory=dict)
    scalable: ScalableDiagram | None = None
    sheet_steps: list[SheetStep] = field(default_factory=list)
    certificate: ProofArtefact | None = None
    certificate_witness: dict[str, CheckAssignmentValue] | None = None
    last_proof: (
        ProofOutcome
        | InductionResult
        | ProofCertificate
        | kernel.Theorem
        | kernel.Refutation
        | kernel.Symbolic
        | None
    ) = None
    compared: _Sides | None = None
    certified: _Sides | None = None
    no_proof: str | None = None
    channels: bool = False
    induct_pair: tuple[Diagram, Diagram] | None = None
    induct_restriction: tuple[Restriction, Diagram, Diagram, bool] | None = None
    last_detail: object | None = None
    undo_stack: list[_Snapshot] = field(default_factory=list)
    base: str = ""
    tgateenum: bool = False

    def hold(self, proof: object, sides: tuple[Diagram, Diagram]) -> None:
        """Sets the latest proof together with the sides it is about."""
        self.last_proof = proof  # type: ignore[assignment]
        self.compared = _Sides(proof, *sides) if proof is not None else None

    def emit(self, which: str) -> ProofArtefact:
        """Stores the certificate ``which`` selects, with its sides when it is the latest
        proof's."""
        artefact, witness, proved = _emit(self, which)
        self.certificate, self.certificate_witness, self.certified = artefact, witness, None
        held = self.compared
        if proved and held is not None and held.proof is self.last_proof:
            self.certified = _Sides(artefact, held.left, held.right, held.general)
        return artefact

    def _snapshot(self, command: str) -> _Snapshot:
        return _Snapshot(
            command,
            self.current,
            self.start,
            tuple(self.results),
            self.scalable,
            tuple(self.sheet_steps),
        )

    def _restore(self, snap: _Snapshot) -> None:
        self.current = snap.current
        self.start = snap.start
        self.results = list(snap.results)
        self.scalable = snap.scalable
        self.sheet_steps = list(snap.sheet_steps)


@dataclass(frozen=True, slots=True)
class _Pair:
    """A comparison payload: its title, both sides, and the engine result."""

    title: str
    left: Diagram
    right: Diagram
    payload: object


# -- small helpers -------------------------------------------------------------------------


def _one_line(text: object) -> str:
    """``str(text)`` with whitespace runs collapsed; the type name when ``str`` fails."""
    try:
        shown = str(text)
    except Exception:  # noqa: BLE001
        shown = type(text).__name__
    return " ".join(shown.split())


def _expr(value: object) -> str:
    """``sstr`` of a value's sympy form (or ``str``), ``**`` shown as ``^``."""
    to_sympy = getattr(value, "to_sympy", None)
    text = sp.sstr(to_sympy()) if callable(to_sympy) else str(value)
    return str(text).replace("**", "^")


def _dirac(diagram: Diagram) -> str:
    try:
        return " ".join(render_dirac(diagram).splitlines())
    except PrinterError as exc:
        return f"unavailable ({_one_line(exc)})"


def _assignment_text(assignment: Mapping[str, object]) -> str:
    if not assignment:
        return "(no symbols)"
    return ", ".join(f"{k} = {_expr(assignment[k])}" for k in sorted(assignment))


def _count(n: int, noun: str) -> str:
    return f"{n} {noun}" if n == 1 else f"{n} {noun}s"


def _free_symbols(diagram: Diagram) -> tuple[frozenset[str], frozenset[str], frozenset[str]]:
    """``diagram``'s free symbols as (all, dimension, multiplicity); a multiplicity symbol is
    never also a dimension."""
    dims: set[str] = set()
    others: set[str] = set(diagram.scalar.free_symbols)
    for node in diagram.carrier.nodes.values():
        for port in (*node.inputs, *node.outputs):
            dims |= port.dim.free_symbols
        if node.phase is not None:
            dims |= node.phase.dim.free_symbols
            others |= node.phase.free_symbols
    mults = set(free_mult_symbols(diagram))
    dims -= mults
    bound = index_symbols(diagram)
    if diagram.family is not None:
        bound |= diagram.family.indices
    everything = (dims | others | mults) - bound
    return frozenset(everything), frozenset(dims - bound), frozenset(mults)


def _require_current(session: Session) -> Diagram:
    if session.current is None:
        raise CommandDomainError(_NO_DIAGRAM)
    return session.current


def _start(session: Session) -> Diagram:
    _require_current(session)
    assert session.start is not None
    return session.start


def _ok(command: str, blocks: Iterable[Block], detail: object, changed: bool = False) -> Outcome:
    return Outcome(command, True, tuple(blocks), detail, changed)


def _fail(command: str, blocks: Iterable[Block], detail: object) -> Outcome:
    return Outcome(command, False, tuple(blocks), detail, False)


_IDENT_RE = re.compile(r"[A-Za-z_]\w*")
_NAME_RE = re.compile(r"@([A-Za-z_]\w*)")
_VALUE_RE = re.compile(r"(-?[0-9]{1,18})(?:/([0-9]{1,18}))?")
_AGAINST_RE = re.compile(r"(?:^|\s)against(?:\s|$)")


def _resolve(session: Session, text: str) -> tuple[Diagram, str]:
    """The diagram ``text`` names (``@NAME`` or a source) and a description of its origin."""
    source = text.strip()
    if not source:
        raise CommandGrammarError("expected a diagram source or @NAME")
    named = _NAME_RE.fullmatch(source)
    if named is not None:
        name = named[1]
        if name in ("start", "current"):
            diagram = session.start if name == "start" else session.current
            if diagram is None:
                raise CommandDomainError(_NO_DIAGRAM)
            return diagram.copy(), f"@{name}"
        if name not in session.names:
            raise CommandDomainError(f"no diagram named {name!r}; names lists them")
        return session.names[name].copy(), f"@{name}"
    parsed = parse(source)
    if isinstance(parsed, RuleStep):
        raise CommandGrammarError("a rule step names no diagram; use apply")
    return parsed.diagram, f"{parsed.form.value} input"


def _value(text: str) -> CheckAssignmentValue:
    match = _VALUE_RE.fullmatch(text)
    if match is None:
        raise CommandGrammarError(f"{text!r} is not an int or a p/q rational")
    if match[2] is None:
        return int(match[1])
    if int(match[2]) == 0:
        raise CommandGrammarError(f"{text!r} divides by zero")
    value = sp.Rational(int(match[1]), int(match[2]))
    return int(value) if value.is_Integer else value


def _split_against(text: str) -> tuple[str, str | None]:
    found = _AGAINST_RE.search(text)
    if found is None:
        return text, None
    target = text[found.end() :].strip()
    if not target:
        raise CommandGrammarError("against needs a diagram source or @NAME")
    return text[: found.start()], target


def _options(text: str, *, allow_on: bool) -> tuple[str | None, dict[str, CheckAssignmentValue]]:
    """``[on SYMBOL] [NAME=VALUE ...]`` (comma or space separated) as (symbol, assignment)."""
    tokens = [t for t in re.split(r"[\s,]+", re.sub(r"\s*=\s*", "=", text.strip())) if t]
    on: str | None = None
    assignment: dict[str, CheckAssignmentValue] = {}
    position = 0
    while position < len(tokens):
        token = tokens[position]
        position += 1
        if allow_on and token == "on":
            if on is not None or position >= len(tokens):
                raise CommandGrammarError("on takes exactly one multiplicity symbol")
            on = tokens[position]
            position += 1
            if not _IDENT_RE.fullmatch(on):
                raise CommandGrammarError(f"{on!r} is not a symbol name")
            continue
        name, sep, value = token.partition("=")
        if not sep or not _IDENT_RE.fullmatch(name):
            raise CommandGrammarError(f"expected NAME=VALUE, got {token!r}")
        if name in assignment:
            raise CommandGrammarError(f"{name} is assigned twice")
        assignment[name] = _value(value)
    return on, assignment


def _check_supplied(
    assignment: Mapping[str, CheckAssignmentValue], diagrams: Sequence[Diagram]
) -> None:
    """Refuse a supplied name free in no diagram, or a value outside its symbol's role."""
    free: set[str] = set()
    dims: set[str] = set()
    mults: set[str] = set()
    for diagram in diagrams:
        a, d, m = _free_symbols(diagram)
        free |= a
        dims |= d
        mults |= m
    unknown = sorted(set(assignment) - free)
    if unknown:
        raise CommandDomainError(
            f"{', '.join(unknown)} not free in the compared diagrams (free: "
            f"{', '.join(sorted(free)) or 'none'})"
        )
    for name, value in assignment.items():
        if name in mults and not (isinstance(value, int) and value >= 0):
            raise CommandDomainError(f"multiplicity {name} needs an int >= 0, got {value}")
        if name in dims and not (isinstance(value, int) and value >= 1):
            raise CommandDomainError(f"dimension {name} needs an int >= 1, got {value}")


def _samples(
    left: Diagram, right: Diagram, supplied: Mapping[str, CheckAssignmentValue]
) -> tuple[dict[str, CheckAssignmentValue], ...]:
    """``sample_grid(left, right)`` with ``supplied`` overriding, deduplicated in order."""
    seen: set[tuple[tuple[str, CheckAssignmentValue], ...]] = set()
    chosen: list[dict[str, CheckAssignmentValue]] = []
    for point in sample_grid(left, right):
        sample = {**dict(point), **supplied}
        key = tuple(sorted(sample.items()))
        if key not in seen:
            seen.add(key)
            chosen.append(sample)
    return tuple(chosen)


def _pair(session: Session, target: str | None) -> tuple[Diagram, Diagram]:
    """(start, current), or (current, TARGET) when a target is given."""
    current = _require_current(session)
    if target is None:
        return _start(session), current
    other = _resolve(session, target)[0]
    require_one_role(current, other)
    return current, other


def _pair_args(session: Session, args: str) -> tuple[Diagram, Diagram]:
    """``[against] [TARGET]``."""
    text = args.strip()
    if text == "against" or text.startswith(("against ", "against\t")):
        text = text[len("against") :].strip()
        if not text:
            raise CommandGrammarError("against needs a diagram source or @NAME")
    return _pair(session, text or None)


def _dirac_at(diagram: Diagram) -> str:
    """The Dirac text of ``diagram`` at its parameters."""
    try:
        text = dirac(diagram, bound=True).instance_text
    except PrinterError:
        text = None
    return _dirac(diagram) if text is None else " ".join(text.splitlines())


def _dirac_outcome(
    left: Diagram, right: Diagram, relation: str, said: _Said | None = None
) -> list[Block]:
    sides = (_dirac(left), _dirac(right))
    if said is not None:
        sides = (_dirac_at(said.left), _dirac_at(said.right))
    return [
        Text(f"dirac outcome: left {relation} right"),
        Text(f"{_INDENT}left:  {sides[0]}"),
        Text(f"{_INDENT}right: {sides[1]}"),
    ]


def _simplified(
    left: Diagram,
    right: Diagram,
    left_nf: NormalForm | None = None,
    right_nf: NormalForm | None = None,
) -> list[Block]:
    """Both sides' normal forms as State blocks with the guard bound, computing missing ones."""
    blocks: list[Block] = []
    if left.family is not None or right.family is not None:
        return blocks
    for side, diagram, nf in (("left", left, left_nf), ("right", right, right_nf)):
        if nf is None:
            try:
                nf = normal_form(diagram)
            except _ENGINE_ERRORS as exc:
                blocks.append(Text(f"furthest-simplified {side}: unavailable ({_one_line(exc)})"))
                continue
        blocks.append(
            Text(
                f"furthest-simplified {side} (normal form, {_count(len(nf.results), 'step')}, "
                f"stop {nf.outcome.stop_reason.value}"
                f"{_guard_text(nf.outcome.stop_reason.value)}):"
            )
        )
        blocks.append(State(nf.diagram))
    return blocks


def _counterexample_line(assignment: Mapping[str, object], reason: str | None) -> Text:
    tail = f": {_one_line(reason)}" if reason else ""
    return Text(f"counterexample: {_assignment_text(assignment)}{tail}")


# -- commands ------------------------------------------------------------------------------

Handler = Callable[[Session, str], Outcome]


def _cmd_load(session: Session, args: str) -> Outcome:
    diagram, origin = _resolve(session, args)
    session.current = diagram
    session.start = diagram
    session.results = []
    session.last_proof, session.compared = None, None
    session.no_proof = None
    session.channels = False
    session.certificate, session.certificate_witness = None, None
    return _ok("load", [Text(f"loaded {origin}"), State(diagram)], diagram, True)


def _cmd_show(session: Session, args: str) -> Outcome:
    what = args.strip()
    if not what:
        current = _require_current(session)
        return _ok("show", [State(current)], current)
    if what == "derivation":
        derivation = certify(
            _start(session), session.results, label="session derivation"
        ).derivation
        line = Text(f"derivation: {_count(len(session.results), 'step')} from the start diagram")
        return _ok("show", [line, State(derivation)], derivation)
    if what == "start":
        start = _start(session)
        return _ok("show", [State(start)], start)
    word, *rest = what.split(None, 1)
    if word == "text":
        named = _resolve(session, rest[0])[0] if rest else _require_current(session)
        try:
            text = source_text(named)
        except BlockTextError as exc:
            raise CommandDomainError(str(exc)) from exc
        return _ok("show", [Text(text)], named)
    if what == "scalable":
        if session.scalable is None:
            raise CommandDomainError("no scalable diagram; use translate")
        return _ok("show", [State(session.scalable)], session.scalable)
    if what == "certificate":
        if session.certificate is None:
            raise CommandDomainError("no certificate; use certificate emit")
        artefact = session.certificate
        return _ok("show", _proof_blocks(artefact), artefact)
    diagram, _origin = _resolve(session, what)
    return _ok("show", [State(diagram)], diagram)


def _cmd_double(session: Session, args: str) -> Outcome:
    what = args.strip()
    diagram = _require_current(session) if not what else _resolve(session, what)[0]
    doubled = double(diagram)
    line = Text(
        f"double: {_count(len(doubled.nodes), 'node')}; outputs plain then conjugate, inputs "
        "plain then conjugate"
    )
    return _ok("double", [line, State(doubled)], doubled)


def _cmd_purify(session: Session, args: str) -> Outcome:
    what = args.strip()
    diagram = _require_current(session) if not what else _resolve(session, what)[0]
    pure, env = purify(diagram)
    where = ", ".join(str(i + 1) for i in env) if env else "none"
    line = Text(f"purify: environment = output(s) {where}")
    return _ok("purify", [line, State(pure)], pure)


def _rule_lines(name: str) -> list[str]:
    rule = lookup_rule(name)
    guards = ", ".join(
        g.kind.value if g.value is None else f"{g.kind.value} {g.value}"
        for g in rule.dimension_guards
    )
    return [
        f"rule: {name}",
        (
            f"{_INDENT}quantifiers: leg counts {', '.join(rule.quantifiers.leg_counts) or 'none'}; "
            f"dimensions {', '.join(rule.quantifiers.dimensions) or 'none'}"
            + (
                f"; parameters {', '.join(rule.quantifiers.parameters)}"
                if rule.quantifiers.parameters
                else ""
            )
        ),
        f"{_INDENT}side conditions: {', '.join(c.name for c in rule.side_conditions) or 'none'}",
        f"{_INDENT}dimension guards: {guards or 'none'}",
        f"{_INDENT}scalar: {_rule_scalar(rule)}",
    ]


def _rule_scalar(rule: Rule) -> str:
    """The scalar a rule introduces, or "per match" for a template rule whose scalar varies."""
    if (
        isinstance(rule.pattern, TemplatePattern)
        and fixed_template_scalar(rule.pattern.axiom) is None
    ):
        return "per match (docs/manual, The Rule Library)"
    return _expr(rule.scalar_introduced)


def _rule_name(text: str) -> str:
    from archytaszx.rewrite.rules_discard import MIXED_RULES

    name = text.strip()
    if name not in RULES and name not in MIXED_RULES:
        known = [*RULES, *MIXED_RULES]
        raise CommandDomainError(f"no rule {name!r}{_did_you_mean(name, known)} (rules lists them)")
    return name


def _did_you_mean(word: str, known: Iterable[str], cutoff: float = 0.6) -> str:
    """``; did you mean 'X'?`` for the closest name in ``known``, else ``""``."""
    close = difflib.get_close_matches(word, list(known), n=1, cutoff=cutoff)
    return f"; did you mean {close[0]!r}?" if close else ""


def _cmd_rules(session: Session, args: str) -> Outcome:
    lines = _rule_lines(_rule_name(args)) if args.strip() else list(RULES)
    return _ok("rules", [Text(line) for line in lines], Text("\n".join(lines)))


def _cmd_match(session: Session, args: str) -> Outcome:
    current = _require_current(session)
    names = [_rule_name(args)] if args.strip() else list(RULES)
    lines: list[str] = []
    for name in names:
        try:
            matches = lookup_rule(name).pattern.find_matches(current)
        except _ENGINE_ERRORS as exc:
            lines.append(f"{name}: matcher refused ({_one_line(exc)})")
            continue
        for index, found in enumerate(matches):
            nodes = ", ".join(f"n{int(n)}" for n in sorted(found.support_node_ids, key=int))
            lines.append(f"#{index} {name} at {nodes}")
    if not any(line.startswith("#") for line in lines):
        lines.append("no matches")
    return _ok("match", [Text(line) for line in lines], Text("\n".join(lines)))


def _cmd_apply(session: Session, args: str) -> Outcome:
    current = _require_current(session)
    step = parse_step(f"apply {args.strip()}")
    result = apply_step(current, step)
    session.results.append(result)
    session.current = result.diagram
    return _ok("apply", [State(result)], result, True)


def _cmd_check(session: Session, args: str) -> Outcome:
    head, target = _split_against(args)
    _on, supplied = _options(head, allow_on=False)
    given = _pair(session, target)
    *sides, valued = kept_apart(*given, None)
    pair = (sides[0], sides[1])
    _check_supplied(supplied, pair)
    declared = {c.symbol: c.c for c in valued.clauses if c.symbol not in supplied} if valued else {}
    supplied = {**supplied, **declared}
    general = _check(session, target, supplied, *pair)
    if declared:
        line = f"check: at {_assignment_text(declared)}, the value that one side declares"
        general = replace(general, blocks=(*general.blocks, Text(line)))

    def again(left: Diagram, right: Diagram, at: Restriction | None, said: _Said) -> Outcome:
        fixed = {c.symbol: c.c for c in at.clauses} if at is not None else {}
        return _check(session, target, {**supplied, **fixed}, left, right, said)

    outcome = _as_written(session, pair, None, general, again, supplied, counts_open=False)
    return _read_as(outcome, given, None, pair)


@dataclass(frozen=True, slots=True)
class _Checked:
    """A numeric comparison's text and the sample its sides differ at."""

    text: str
    differs_at: Mapping[str, CheckAssignmentValue] | None = None


def _check(
    session: Session,
    target: str | None,
    supplied: Mapping[str, CheckAssignmentValue],
    left: Diagram,
    right: Diagram,
    said: _Said | None = None,
) -> Outcome:
    """The samples of ``left`` and ``right`` with ``supplied`` fixed, compared numerically."""
    where = said.text if said is not None else ""
    sides = _given(left, right, said)
    if said is not None and said.apart is not None:
        refuted = _refutation(left, right, supplied, pinned=bool(supplied), late=said.late)
        session.hold(refuted, sides)
        session.no_proof = "the check built no Lean refutation"
        session.certificate, session.certificate_witness = None, None
        head = f"check: mismatch{where}: {said.apart}"
        body = [*_dirac_outcome(left, right, "!=", said), _disproof(refuted, "the boundaries")]
        return _fail("check", [Text(head), *body], _Pair("check", left, right, _Checked(head, {})))
    samples = _samples(left, right, supplied)
    conditions = defined_conditions(left, right)
    refusals: list[str] = []
    evaluated = 0
    for sample in samples:
        missing = _uncovered(sample, (left, right))
        if missing:
            refusals.append(f"{_assignment_text(sample)} (no sample value for {missing})")
            continue
        failed = next((c for c in conditions if c.holds(sample) is not True), None)
        if failed is not None:
            refusals.append(f"{_assignment_text(sample)} ({failed.refusal(sample)})")
            continue
        try:
            result = compare(left, right, sample)
        except _ORACLE_ERRORS as exc:
            if not differ_at(left, right, sample):
                refusals.append(f"{_assignment_text(sample)} ({_one_line(exc)})")
                continue
            result = ComparisonResult(
                EqualityMode.EXACT, False, "the boundaries have different sizes", float("inf")
            )
        evaluated += 1
        if not result.matched:
            payload = _Pair(
                "check", left, right, _Checked(_comparison_text(sample, result), sample)
            )
            refuted = _refutation(left, right, sample)
            session.hold(refuted, sides)
            session.no_proof = "the check built no Lean refutation"
            session.certificate, session.certificate_witness = None, None
            blocks = [
                Text(f"check: mismatch{where} after {_count(evaluated, 'sample')}"),
                *_dirac_outcome(left, right, "!=", said),
                _disproof(refuted, "the oracle"),
                _counterexample_line(sample, result.reason),
            ]
            return _fail("check", blocks, payload)
    if target is not None:
        session.last_proof, session.compared = None, None
        session.no_proof = "the last check compared samples and built no certificate"
        session.certificate, session.certificate_witness = None, None
    names = sorted(set().union(*(set(s) for s in samples)))
    over = f" over {', '.join(names)}" if names else ""
    counted = f"check: no mismatch{where} in {_count(evaluated, 'sample')}{over}"
    lines = [f"{counted} (numeric, {_TOLERANCE_TEXT}; not a proof)"]
    if refusals:
        lines.append(f"{_count(len(refusals), 'sample')} refused, first at {refusals[0]}")
    payload = _Pair("check", left, right, _Checked("\n".join(lines)))
    if evaluated == 0:
        return _fail(
            "check",
            [Text(f"check{where}: no sample could be evaluated"), *map(Text, lines)],
            payload,
        )
    return _ok("check", [Text(line) for line in lines], payload)


_TOLERANCE_TEXT = f"tolerance {DEFAULT_TOLERANCE:.0e}".replace("e-0", "e-")
"""The absolute tolerance of the numeric comparisons, as printed."""


def _comparison_text(sample: Mapping[str, object], result: ComparisonResult) -> str:
    return (
        f"mismatch at {_assignment_text(sample)}: {result.reason} "
        f"(max deviation {result.max_abs_deviation:g}, mode {result.mode.value})"
    )


def _uncovered(sample: Mapping[str, object], diagrams: Sequence[Diagram]) -> str:
    """The free symbols of ``diagrams`` that ``sample`` leaves to the parameter environment,
    comma separated, or ``""``."""
    free: set[str] = set()
    for diagram in diagrams:
        free |= _free_symbols(diagram)[0]
    return ", ".join(sorted(free - set(sample)))


def _guard_text(stop: str) -> str:
    """The guard bound behind a normal-form stop reason value, or ``""`` at a fixpoint."""
    bounds = {
        "step_limit": f"guard max_steps {DEFAULT_GUARD.max_steps}",
        "node_limit": f"guard max_nodes {DEFAULT_GUARD.max_nodes}",
        "loop_detected": "guard loop detection",
    }
    return f" ({bounds[stop]})" if stop in bounds else ""


def _no_general(command: str, *diagrams: Diagram) -> None:
    """CommandDomainError when one of ``diagrams`` has a general box."""
    for diagram in diagrams:
        if diagram.family is not None:
            names = ", ".join(diagram.family.open)
            raise CommandDomainError(
                f"{command} does not take general boxes; write values for {names}, "
                f"for example count {diagram.family.open[0]} = 3"
            )


def _cmd_normalize(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("normalize takes no arguments")
    _no_general("normalize", _require_current(session))
    nf = normal_form(_require_current(session))
    session.current = nf.diagram
    session.results.extend(nf.results)
    stop = nf.outcome.stop_reason.value
    line = Text(f"normalized in {_count(len(nf.results), 'step')}: {stop}{_guard_text(stop)}")
    return _ok("normalize", [State(nf.diagram), line], nf, bool(nf.results))


_FOR_RE = re.compile(r"(?:^|\s)for\s")


_ONLY_RE = re.compile(r"(?:^|\s)only\s*$")


def _split_for(text: str) -> tuple[str, Restriction | None, bool]:
    """``text`` without a trailing ``[only] for CLAUSE, ...``, those clauses parsed, and
    ``family_first`` (False after ``only``)."""
    found = list(_FOR_RE.finditer(text))
    if not found:
        if _ONLY_RE.search(text):
            raise CommandGrammarError("only needs a for clause")
        return text, None, True
    last = found[-1]
    head = text[: last.start()]
    only = _ONLY_RE.search(head)
    if only is not None:
        head = head[: only.start()]
    return head, parse_restriction(text[last.end() :]), only is None


def _for_text(restriction: Restriction | None, family_first: bool = True) -> str:
    if restriction is None or not restriction.clauses:
        return ""
    return f" for {restriction.text()}" + ("" if family_first else " (restricted pair only)")


def _every(restriction: Restriction) -> str:
    return ", ".join(dict.fromkeys(c.symbol for c in restriction.clauses))


Again = Callable[[Diagram, Diagram, Restriction | None, "_Said"], Outcome]


@dataclass(frozen=True, slots=True)
class _Said:
    """How a comparison at written sizes prints: the words after its verdict and both sides,
    their parameters bound to those sizes;
    ``whole`` when its restriction only states those sizes, ``apart`` why the interfaces differ
    there, ``late`` when a Lean refutation is written only on request."""

    text: str
    left: Diagram
    right: Diagram
    whole: bool
    apart: str | None
    late: bool


def _given(left: Diagram, right: Diagram, said: _Said | None) -> tuple[Diagram, Diagram]:
    """The sides as the texts give them."""
    return (left, right) if said is None else (said.left, said.right)


_PROOF_STATE = (
    "last_proof",
    "compared",
    "no_proof",
    "channels",
    "certificate",
    "certificate_witness",
    "certified",
    "induct_pair",
    "induct_restriction",
)


def _claim(outcome: Outcome) -> tuple[bool | None, Mapping[str, object] | None, str]:
    """Whether ``outcome`` claims equality (None when open), the point it differs at, and how
    or why."""
    result = outcome.detail.payload if isinstance(outcome.detail, _Pair) else None
    point: Mapping[str, object] | None = None
    if isinstance(result, Decision):
        how = f"{_verdict_text(result.verdict)} by {result.method.value}"
        return *decision_claim(result), how if result.claims_equal else result.reason
    if isinstance(result, ProofOutcome):
        return *proof_claim(result), "proved" if result.proved else result.reason
    if isinstance(result, InductionResult):
        if result.counterexample is not None:
            point = {**dict(result.witness), result.index: result.counterexample}
            point = result.counterexample_original or point
        if result.proved:
            return True, None, "proved by induction"
        return (False if result.verdict is Verdict.REFUTED else None), point, result.reason
    if isinstance(result, _Checked):
        return (result.differs_at is None), result.differs_at, "no sample differs"
    return None, None, ""


def _general_line(
    left: Diagram, right: Diagram, restriction: Restriction | None, general: Outcome
) -> Text:
    """What ``general`` says of the two sides with their sizes as symbols."""
    names = ", ".join(sorted(_free_symbols(left)[0] | _free_symbols(right)[0]))
    over = _for_text(restriction) or f" for every {names}"
    if restriction is not None:
        given = {**left.parameters, **right.parameters}.keys() - {
            c.symbol for c in restriction.clauses
        }
        rest = ", ".join(s for s in names.split(", ") if s in given)
        over += f" and every {rest}" if rest else ""
    equal, point, how = _claim(general)
    if equal is None:
        return Text(f"general form: not decided{over}" + (f" ({_one_line(how)})" if how else ""))
    if equal and isinstance(general.detail, _Pair) and general.detail.title == "check":
        return Text(f"general form: {how}")
    if equal:
        verb, _, by = how.partition(" by ")
        by = f" by {by}" if by else ""
        return Text(f"general form: {verb}{over}{by} (to certify it, write the sizes as symbols)")
    at = f"they differ at {_assignment_text(point)}" if point else _one_line(how)
    clause = "" if over.startswith(" for every ") else over
    return Text(f"general form: not equal in general{clause}: {at}")


def _as_written(
    session: Session,
    pair: tuple[Diagram, Diagram],
    restriction: Restriction | None,
    general: Outcome,
    again: Again,
    given: Iterable[str] = (),
    counts_open: bool = True,
) -> Outcome:
    """``general``, or the outcome of ``again`` at the sizes both texts give when ``general``
    does not settle these."""
    outcome = _at_written_sizes(session, pair, restriction, general, again, given, counts_open)
    if any(side.family is not None for side in pair):
        for name in ("compared", "certified"):
            if (sides := getattr(session, name)) is not None:
                setattr(session, name, replace(sides, general=True))
    return outcome


def _at_written_sizes(
    session: Session,
    pair: tuple[Diagram, Diagram],
    restriction: Restriction | None,
    general: Outcome,
    again: Again,
    given: Iterable[str] = (),
    counts_open: bool = True,
) -> Outcome:
    """The outcome that :func:`_as_written` gives."""
    left, right = pair
    clauses = restriction.clauses if restriction is not None else ()
    sizes = written(left, right, set(given), clauses)
    kept = Restriction(tuple(c for c in clauses if c.symbol not in sizes.differing))
    state = {name: getattr(session, name) for name in _PROOF_STATE}

    def run_at(
        a: Diagram, b: Diagram, at: Restriction | None, _step: Written, apart: str | None
    ) -> Outcome:
        text = f" as written ({sizes.text()}){_for_text(kept)}"
        late = bool(apart and heavy(left, right, sizes))
        said = _Said(text, *bound(left, right, sizes), kept.empty, apart, late)
        with _trace.span("output.bound_values"):
            return again(a, b, at, said)

    equal, point, _how = _claim(general)
    found = answer(
        left,
        right,
        restriction,
        (equal, point),
        run_at,
        lambda outcome: _claim(outcome)[:2],
        _ENGINE_ERRORS,
        set(given),
        counts_open,
    )
    if found is None:
        return general
    line = _general_line(left, right, restriction, general)
    one, holds, failed = found.result, found.equal, found.failed
    elsewhere = equal is False and holds is None and not sizes.differing
    alone = own_number(left, right, sizes) and (failed or heavy(left, right, sizes))
    if elsewhere and (clauses or alone):
        failed = failed or ("" if one is None else _claim(one)[2])
        one = None
    elif not sizes.differing and (holds is None or (holds and sizes.loose)):
        for name, value in state.items():
            setattr(session, name, value)
        said_at = (
            f"at {sizes.text()}: equal" if holds else f"as written ({sizes.text()}): not decided"
        )
        why = failed or ("" if holds or one is None else _claim(one)[2])
        tail = Text(said_at + (f" ({_one_line(why)})" if why else ""))
        if equal is None:
            own = () if one is None or holds else (b for b in one.blocks if _is_why(b))
            return replace(general, blocks=(*general.blocks, tail, *own))
        detail = one.detail if one is not None and not holds else general.detail
        head = Text(f"{general.command}: {line.text.removeprefix('general form: ')}")
        return _fail(general.command, [head, *general.blocks[1:], tail], detail)
    if one is None:
        session.last_proof, session.compared = None, None
        session.certificate, session.certificate_witness = None, None
        session.no_proof = f"the sides as written were not decided: {failed}"
        head = Text(
            f"{general.command}: unknown as written ({sizes.text()}){_for_text(kept)}: {failed}"
        )
        return _fail(general.command, [head, line], Text(head.text))
    blocks = list(one.blocks)
    if holds and sizes.loose and isinstance(blocks[0], Text):
        blocks[0] = Text(blocks[0].text.replace(" as written (", " at (", 1))
    if holds and found.at is not found.sizes:
        free = ", ".join(s for s in sizes.shared if s not in found.at.shared)
        blocks.append(Text(f"the proof holds for every {free} at {found.at.text()}"))
    return replace(one, blocks=(*blocks, line))


def _verdict_text(verdict: EqualityVerdict) -> str:
    """The verdict as printed: equal, unequal, equal (uncertified), unequal (uncertified),
    unknown."""
    if verdict is EqualityVerdict.EQUAL_UNCERTIFIED:
        return "equal (uncertified)"
    if verdict is EqualityVerdict.UNEQUAL_UNCERTIFIED:
        return "unequal (uncertified)"
    return str(verdict.value)


def _check_line(checks: Sequence[ValueCheck]) -> str:
    """The value check's outcome on the pair and, counted, on the proof's leaves."""
    pair, leaves = checks[0], checks[1:]
    if pair.status == "pass":
        where = pair.where()
        line = "residue check: the sides agree at random values modulo two primes"
        line += f" for {where}" if where else ""
        line += f", larger counts not run ({_one_line(pair.reason)})" if pair.reason else ""
    else:
        line = f"residue check: the pair was not run ({_one_line(pair.reason)})"
    if leaves:
        passed = sum(c.status == "pass" for c in leaves)
        line += f"; proof leaves: {passed} of {len(leaves)} agree"
        missing = next((c for c in leaves if c.status != "pass"), None)
        if missing is not None:
            line += f", {len(leaves) - passed} not run ({_one_line(missing.reason)})"
    return line


def _at_value(outcome: Outcome) -> Outcome:
    """``outcome`` without its line on every value of the restricted symbols."""
    lines = (b for b in outcome.blocks if not (isinstance(b, Text) and _EVERY in b.text))
    return replace(outcome, blocks=tuple(lines))


def _read_as(
    outcome: Outcome,
    given: tuple[Diagram, Diagram],
    restriction: Restriction | None,
    pair: tuple[Diagram, Diagram],
) -> Outcome:
    """``outcome`` with a line for each name that the other side makes one side read as fewer
    numbers, and one for the clauses of ``restriction`` that exclude no value of their name."""
    lines = [f"reading: {text}" for text in readings(*given)]
    if restriction is not None:
        try:
            left = {c.symbol for c in validate(restriction, *pair).clauses}
        except (ClauseError, DecideGrammarError):
            left = {c.symbol for c in restriction.clauses}
        idle = [c for c in restriction.clauses if c.symbol not in left]
        if idle:
            said = ", ".join(c.raw or c.text() for c in idle)
            lines.append(f"reading: 'for {said}' changes nothing: every value here satisfies it")
    return replace(outcome, blocks=(*outcome.blocks, *(Text(line) for line in lines)))


def _cmd_decide(session: Session, args: str) -> Outcome:
    text, restriction, family_first = _split_for(args)
    given = _pair_args(session, text)
    left, right, restriction = kept_apart(*given, asked := restriction)
    pair = (left, right)
    general = _decide(session, *pair, restriction, family_first)
    if restriction is not asked:
        general = _at_value(general)
    again = partial(_decide_at, session, "decide")
    return _read_as(
        _as_written(session, pair, restriction, general, again), given, restriction, pair
    )


def _decide_at(
    session: Session,
    command: str,
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    said: _Said,
) -> Outcome:
    return _decide(session, left, right, restriction, False, said, command)


def _why(said: str) -> list[Block]:
    """The line of what an undecided comparison is about, none for no text."""
    return [Text(f"why: {said}")] if said else []


def _is_why(block: Block) -> bool:
    return isinstance(block, Text) and block.text.startswith("why: ")


def _where_text(left: Diagram, right: Diagram, restriction: Restriction | None) -> str:
    """The values at which the scalars are defined and no box has a negative count."""
    try:
        counts = counts_where(left, right, restriction)
    except kernel.KernelError as exc:
        counts = f"; only at sizes where no box has a negative count: {exc}"
    return holds_where(left, right, restriction) + counts


_EVERY = ": holds for every "


def _family_line(
    command: str, left: Diagram, right: Diagram, restriction: Restriction | None
) -> str:
    """The line of a restricted claim that its family proof covers."""
    where = defined_text(left, right)
    at = f"where the scalars are defined, {where} " if where else ""
    try:
        counts = counts_where(left, right).replace("; for ", "with ")
    except kernel.KernelError:
        counts = "only at sizes where no box has a negative count"
    at += f"{counts}, " if counts else ""
    at += "" if is_pure(left) and is_pure(right) else "for the doubled diagrams "
    return f"{command}{_EVERY}{_every(restriction)} {at}(family proof specialised)"  # type: ignore[arg-type]


def _expanded(
    left: Diagram, right: Diagram, restriction: Restriction | None, said: _Said | None
) -> tuple[tuple[Diagram, Diagram], Restriction | None, _Said] | None:
    """A pair with a general box expanded at the values of ``restriction``, the other clauses and
    how it prints; None for a plain pair or one that keeps a general box."""
    if restriction is None or (left.family is None and right.family is None):
        return None
    try:
        pair, _at, rest = numbers_put_in(left, right, restriction)
    except ClauseError:
        return None
    if any(side.family is not None for side in pair):
        return None
    if said is None:
        said = _Said(f"{_for_text(restriction)}, expanded", *pair, False, None, False)
    return pair, None if rest.empty else rest, replace(said, left=pair[0], right=pair[1])


def _decide(
    session: Session,
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    family_first: bool,
    said: _Said | None = None,
    command: str = "decide",
) -> Outcome:
    """The decision of ``left = right`` under ``restriction``, printed as ``said`` states it."""
    opened = _expanded(left, right, restriction, said)
    if opened is not None:
        pair, rest, said = opened
        return _decide(session, *pair, rest, family_first, said, command)
    sides = _given(left, right, said)
    described: dict[int, tuple[Diagram, str]] = {}

    def describe(d: Diagram) -> str:
        """The Dirac line of ``d``, rendered once per diagram object."""
        seen = described.get(id(d))
        if seen is None or seen[0] is not d:
            seen = described[id(d)] = (d, _math(d, True))
        return seen[1]

    decision = decide_general(
        left,
        right,
        restrict=restriction,
        describe=describe,
        family_first=family_first,
        enumerate_residual=session.tgateenum,
    )
    restricted = decision.restriction is not None
    payload = _Pair(command, left, right, decision)
    head = (
        f"{command}: {_verdict_text(decision.verdict)}"
        f"{said.text if said is not None else _for_text(decision.restriction, family_first)} by "
        f"{decision.method.value}: {decision.reason}"
    )
    session.certificate, session.certificate_witness = None, None
    session.last_proof, session.compared, session.no_proof = None, None, None
    session.channels = decision.doubled is not None
    proof_pair = (left, right) if decision.doubled is None else decision.doubled
    if restricted and not decision.family_holds and decision.restricted_pair is not None:
        proof_pair = decision.restricted_pair if decision.doubled is None else decision.doubled
    if decision.claims_equal:
        blocks: list[Block] = [Text(head)]
        if restricted and decision.family_holds:
            blocks.append(Text(_family_line(command, left, right, decision.restriction)))
        if decision.doubled is not None and decision.inner_method is not None:
            blocks.append(Text("proof: of the doubled diagrams (DOUBLED)"))
        for size, one in decision.sizes:
            blocks.append(
                Text(f"proof: of the diagrams at {size.text()}, without a discard: {one.reason}")
            )
        evidence = decision.proof
        if said is not None and said.whole and isinstance(evidence, kernel.RestrictedProof):
            evidence = evidence.proof
        session.hold(evidence, sides)
        if evidence is None:
            session.no_proof = f"the decide built no proof: it rests on {decision.method.value}"
            blocks.append(
                Text(
                    "proof: none the kernel re-checks; the verdict rests on "
                    f"{decision.method.value}"
                )
            )
        else:
            assumed = _lean_note(session)
            line = "proof: re-checkable; certificate kernel"
            if not assumed.startswith("; no Lean export"):
                line += " / certificate lean"
            blocks.append(Text(line + assumed))
            condition = _symbolic_condition(evidence)
            if condition:
                blocks.append(Text(f"proof: conditional on {condition}"))
        if decision.floors_used:
            floors = ", ".join(f"{d} >= {c}" for d, c in decision.floors_used.items())
            blocks.append(Text(f"proof: assumes the dimension floor(s) {floors}"))
        if decision.checks:
            blocks.append(Text(_check_line(decision.checks)))
        if decision.assumptions:
            blocks.append(
                Text(
                    "conditional on "
                    f"{_count(len(decision.assumptions), 'assumed dimension equation')}"
                )
            )
        if decision.verdict is EqualityVerdict.EQUAL:
            return _ok(command, blocks, payload)
        return _fail(command, blocks, payload)
    relation = {
        EqualityVerdict.UNEQUAL: "!=",
        EqualityVerdict.UNEQUAL_UNCERTIFIED: "!=?",
    }.get(decision.verdict, "?=")
    blocks = [Text(head), *_dirac_outcome(left, right, relation, said)]
    point = decision.counterexample
    if restricted and decision.counterexample_original is not None:
        point = decision.counterexample_original
    named = None if point else interface_point(left, right, decision)
    point = point or named
    apart = decision.verdict is not EqualityVerdict.UNKNOWN
    if apart and restricted and not point and decision.restriction is not None:
        from archytaszx.semantics.restrict import to_original

        point = to_original(decision.restriction, {}) or None
    if decision.verdict is EqualityVerdict.UNEQUAL:
        late = said is not None and said.late
        refuted = _refutation(
            left, right, point, decision.refutation, restricted or bool(named), late
        )
        session.hold(refuted, sides)
        if refuted is None:
            session.no_proof = "the decide built no Lean refutation"
        blocks.append(_disproof(refuted, decision.method.value))
    elif decision.verdict is EqualityVerdict.UNEQUAL_UNCERTIFIED:
        session.no_proof = "the decide built no Lean refutation"
        blocks.append(_disproof(None, decision.method.value))
    else:
        session.no_proof = f"the decide built no certificate: {_one_line(decision.reason)}"
        blocks += _why(decision.why)
    if point is not None:
        reason = decision.comparison.reason if decision.comparison is not None else None
        cex = _counterexample_line(point, reason)
        if decision.verdict is not EqualityVerdict.UNEQUAL:
            cex = Text(f"uncertified {cex.text}")
        blocks.append(cex)
    elif decision.induction is not None and decision.induction.counterexample is not None:
        blocks.append(_induction_counterexample(decision.induction))
    elif decision.method is not DecisionMethod.INTERFACE:
        blocks += _simplified(*proof_pair, decision.left_nf, decision.right_nf)
        if decision.saturation is not None:
            limits = DECIDE_SATURATION_LIMITS
            blocks.append(
                Text(
                    f"bound: saturation stop {decision.saturation.stop_reason.value} (limits "
                    f"{limits.max_iterations} iterations, {limits.max_enodes} e-nodes, "
                    f"{limits.max_applications} applications)"
                )
            )
    return _fail(command, blocks, payload)


def _at_counts(diagram: Diagram, point: Mapping[str, CheckAssignmentValue]) -> Diagram:
    """``diagram`` with the values ``point`` gives to its counts, and to the names its ranges
    read, put in."""
    if isinstance(diagram, GeneralDiagram):
        return diagram.substitute({n: point[n] for n in diagram.family.open if n in point})
    for name in sorted(free_mult_symbols(diagram) & set(point)):
        if name in free_mult_symbols(diagram):
            diagram = instantiate_symbol(diagram, name, int(point[name]))
    return diagram


def _refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, CheckAssignmentValue] | None,
    source: str | None = None,
    pinned: bool = False,
    late: bool = False,
) -> kernel.Refutation | None:
    """The refutation of ``left = right`` at ``point`` with its Lean export (``source`` when
    given, none yet when ``late``), pinned to ``point`` when ``pinned``, or None when it has
    none; a mixed pair's over its doubles, or over the pair at ``point``'s size without a
    discard. The export of general boxes states the pair for every count, else at ``point``."""
    whole = kernel.Refutation(left, right, dict(point or {}))
    general = left.family is not None or right.family is not None
    if general:
        try:
            left, right = _at_counts(left, point or {}), _at_counts(right, point or {})
        except BangBoxError:
            return None
        free = _free_symbols(left)[0] | _free_symbols(right)[0]
        point = {k: v for k, v in (point or {}).items() if k in free}
    note = ""
    if not (is_pure(left) and is_pure(right)):
        given = dict(point or {})
        try:
            left, right, point, sized = refuted_pair(left, right, point)
        except MixedError:
            return None
        fixed = {k: v for k, v in given.items() if k not in (point or {})}
        note = kernel.CHANNELS_REFUTED
        if sized:
            note = f"the diagrams at {_assignment_text(fixed)}, where neither side has a discard"
    if not source:
        ref = kernel.Refutation(left, right, dict(point or {}), pinned=pinned)
        if late and not note:
            return ref
        for one in (whole, ref) if general else (ref,):
            try:
                source = kernel.lean(one, describe=lambda d: _math(d, True))
                break
            except kernel.KernelError:
                continue
        else:
            return None
    if note:
        source = _channel_noted(source, note)
    where = {**whole.point, **(point or {})} if general else point
    return kernel.Refutation(left, right, dict(where or {}), source, pinned)


NOTHING = "opaque diagrams, the whole claim an axiom: Lean proves nothing"
"""What an opaque export of one axiom proves."""

_ASSUMED = re.compile(r"lean: (.*(?:an axiom|unproved step).*)")

LEAN_SAYS = "; certificate lean says which steps Lean proves"
"""The end of the proof line of a family, or of a proof by a rule without a Lean lemma, whose
export decide does not make."""


def _unexported(proof: object) -> str:
    """The ``; no Lean export: ...`` note of a proof of general boxes or of a family of bounded
    width whose Lean file cannot be written; else empty."""
    if not isinstance(proof, kernel.Theorem):
        return ""
    general = proof.lhs.family is not None or proof.rhs.family is not None
    open_dim = {"open_width", "pattern_width", "affine_width"}
    if not general and not open_dim & set(proof.leaves()):
        return ""
    try:
        kernel.lean(proof)
    except kernel.KernelError as exc:
        return f"; {_one_line(exc)}"
    return ""


def _lean_note(session: Session) -> str:
    """``; Lean: `` and what the Lean export of the latest proof takes as axioms, as
    ``certificate lean`` says it, or :data:`LEAN_SAYS`; empty when it proves every step. The
    export is made only for a pair with a node, scalars or a condition that has no Lean form, a
    count in a phase, or a phase the normaliser does not read in a proof by contraction."""
    held, proof = session.compared, session.last_proof
    if held is None:
        return ""
    if isinstance(proof, kernel.RestrictedProof):
        proof = proof.proof
    if isinstance(proof, kernel.Symbolic):
        assumed = _axioms_how(proof.source)
        return f"; Lean: {assumed}" if assumed else ""
    if held.left.family is not None or held.right.family is not None:
        if not isinstance(proof, kernel.Theorem):
            return f"; no Lean export: {kernel.NO_GENERAL_EXPORT}"
        return _unexported(proof) or LEAN_SAYS
    if held.left.bang_boxes or held.right.bang_boxes:
        return _unexported(proof) or LEAN_SAYS
    scalars = unproved_scalars(held.left, held.right)
    known = has_network(held.left) and has_network(held.right)
    counted = has_phase_count(held.left) or has_phase_count(held.right)
    leaves = proof.leaves() if isinstance(proof, kernel.Theorem) else set()
    read = has_plain_phases(held.left) and has_plain_phases(held.right)
    plain = not counted and (read or not leaves & {"contraction", "path_sum"})
    if not scalars and plain and known and has_conditions(held.left, held.right):
        rules = proof.axioms() if isinstance(proof, kernel.Theorem) else ()
        return LEAN_SAYS if without_lemma(rules) else ""
    probe = copy.copy(session)
    probe.certificate, probe.certified = None, None
    try:
        outcome = _kernel(probe, "lean", "notexts")
    except CommandError as exc:
        return f"; no Lean export: {_one_line(exc)}"
    if not outcome.ok:
        last = outcome.blocks[-1]
        return f"; no Lean export: {last.text if isinstance(last, Text) else 'none'}"
    lines = [_ASSUMED.fullmatch(b.text) for b in outcome.blocks[:-1] if isinstance(b, Text)]
    said = next((m[1] for m in lines if m), "")
    if not said:
        return ""
    why = f" ({SCALARS_UNPROVED})" if scalars else ""
    return f"; Lean: {said}{why}"


SCALARS_UNPROVED = "no Lean proof here that the two scalars are equal"


def _disproof(ref: kernel.Refutation | None, method: str) -> Text:
    if ref is not None:
        return Text("disproof: re-checkable; certificate lean")
    return Text(f"disproof: none Lean re-checks; the verdict rests on {method}")


def _induction_counterexample(result: InductionResult) -> Text:
    witness = f" with {_assignment_text(result.witness)}" if result.witness else ""
    reason = result.comparison.reason if result.comparison is not None else result.reason
    return Text(f"counterexample: {result.index} = {result.counterexample}{witness}: {reason}")


def _cmd_saturate(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("saturate takes no arguments")
    current = _require_current(session)
    graph = EGraph()
    root = graph.add(current)
    report = graph.saturate(None, limits=DEFAULT_LIMITS)
    extraction = graph.extract(graph.class_of(root))
    chained = extraction.root == root
    if chained:
        session.results.extend(extraction.results)
        session.current = extraction.diagram
        if not extraction.results:
            session.current = current
    else:
        session.current = session.start = extraction.diagram
        session.results = []
    blocks: list[Block] = [State(session.current), Text(_saturation_line(report, extraction))]
    if not chained:
        blocks.append(Text("derivation restarted at the extracted diagram"))
    changed = bool(extraction.results) or not chained
    return _ok("saturate", blocks, (extraction, report), changed)


def _saturation_line(report: SaturationReport, extraction: Extraction) -> str:
    bound = ""
    if report.stop_reason.value != "saturated":
        limits = DEFAULT_LIMITS
        bound = (
            f" (limits {limits.max_iterations} iterations, {limits.max_enodes} e-nodes, "
            f"{limits.max_applications} applications)"
        )
    return (
        f"saturation {report.stop_reason.value}{bound}: "
        f"{_count(report.iterations, 'iteration')}, "
        f"{report.enodes_added} e-node(s) added, {_count(report.merges, 'merge')}, "
        f"{_count(report.applications, 'application')}; extracted cost {extraction.cost} "
        f"in {_count(len(extraction.results), 'step')}"
    )


def _cmd_prove(session: Session, args: str) -> Outcome:
    words = args.split(maxsplit=1)
    exhaustive = bool(words) and words[0] == "exhaustive"
    algebraic = False
    if exhaustive:
        args = words[1] if len(words) > 1 else ""
        more = args.split(maxsplit=1)
        algebraic = bool(more) and more[0] == "algebraic"
        if algebraic:
            args = more[1] if len(more) > 1 else ""
    args, restriction, family_first = _split_for(args)
    given = _pair_args(session, args)
    left, right, restriction = kept_apart(*given, asked := restriction)
    pair = (left, right)
    general = _prove(session, exhaustive, algebraic, *pair, restriction, None, family_first)
    if restriction is not asked:
        general = _at_value(general)

    def again(a: Diagram, b: Diagram, at: Restriction | None, said: _Said) -> Outcome:
        search = partial(_prove, session, exhaustive, algebraic, a, b, at, said)
        if said.apart is not None:
            return search()
        settled = _decide_at(session, "prove", a, b, at, said)
        found = settled.detail.payload if isinstance(settled.detail, _Pair) else None
        if exhaustive or not isinstance(found, Decision) or not searchable(found):
            return settled
        state = {name: getattr(session, name) for name in _PROOF_STATE}
        searched = search()
        if _claim(searched)[0] is not None:
            return searched
        for name, value in state.items():
            setattr(session, name, value)
        return settled

    return _read_as(
        _as_written(session, pair, restriction, general, again), given, restriction, pair
    )


def _prove(
    session: Session,
    exhaustive: bool,
    algebraic: bool,
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    said: _Said | None,
    family_first: bool = False,
) -> Outcome:
    """The proof search for ``left = right`` under ``restriction``, printed as ``said`` states
    it."""
    opened = _expanded(left, right, restriction, said)
    if opened is not None:
        pair, rest, said = opened
        return _prove(session, exhaustive, algebraic, *pair, rest, said, family_first)
    outcome = (
        prove_exhaustive_general(
            left, right, algebraic=algebraic, restrict=restriction, family_first=family_first
        )
        if exhaustive
        else prove_general(
            left,
            right,
            restrict=restriction,
            family_first=family_first,
            enumerate_residual=session.tgateenum,
        )
    )
    sides = _given(left, right, said)
    session.hold(outcome, sides)
    session.no_proof = f"the last prove built no certificate: {_one_line(outcome.reason)}"
    session.certificate, session.certificate_witness = None, None
    session.channels = outcome.mixed is not None
    payload = _Pair("prove", left, right, outcome)
    head = (
        f"prove: {outcome.status.value}"
        f"{said.text if said is not None else _for_text(outcome.restriction, family_first)}: "
        f"{outcome.reason}"
    )
    if outcome.proved:
        kind = "induction" if outcome.induction is not None else "search"
        if outcome.mixed is not None and outcome.mixed.kind.value == "doubled":
            kind = f"{kind} on the doubled diagrams (DOUBLED)"
        elif outcome.mixed is not None:
            kind = f"{kind} with the discard rules (NATIVE)"
        blocks: list[Block] = [Text(head + _where_text(left, right, outcome.restriction))]
        for label, one in outcome.instances:
            blocks.append(Text(f"prove: instance {label}: {one.reason}"))
        if outcome.restriction is not None:
            artefact = outcome.certificate if outcome.certificate is not None else outcome.induction
            if outcome.family_holds:
                blocks.append(Text(_family_line("prove", left, right, outcome.restriction)))
            whole = said is not None and said.whole
            if artefact is not None and outcome.mixed is None and not whole:
                restricted = kernel.RestrictedProof(
                    artefact, outcome.restriction, left, right, outcome.family_holds
                )
                session.hold(restricted, sides)
        sized = _sizes_proof(outcome, left, right)
        if sized is not None:
            session.hold(sized, sides)
        blocks.append(Text(f"proof by {kind}; certificate emits it{_lean_note(session)}"))
        return _ok("prove", blocks, payload)
    point = outcome.counterexample
    if outcome.restriction is not None and outcome.counterexample_original is not None:
        point = outcome.counterexample_original
    refuted = None
    if point is not None and outcome.status is ProofStatus.REFUTED:
        own = outcome.refutation if outcome.restriction is None else None
        refuted = _refutation(left, right, point, own, outcome.restriction is not None)
    plain = outcome.status is ProofStatus.REFUTED and point is None
    relation = "!=" if refuted is not None or plain else "?="
    blocks = [Text(head), *_dirac_outcome(left, right, relation, said)]
    if point is not None:
        reason = None
        if outcome.check is not None and outcome.check.comparison is not None:
            reason = outcome.check.comparison.reason
        if outcome.status is ProofStatus.REFUTED:
            session.hold(refuted if refuted is not None else outcome, sides)
            session.certificate, session.certificate_witness = None, None
            blocks.append(_disproof(refuted, "the oracle"))
        line = _counterexample_line(point, reason)
        if refuted is None and outcome.status is not ProofStatus.CHECK_FAILED:
            line = Text(f"uncertified {line.text}")
        blocks.append(line)
    elif outcome.status is ProofStatus.CHECK_FAILED and outcome.check is not None:
        blocks.append(Text(f"check failed: {outcome.check.reason}"))
    elif outcome.status is ProofStatus.CHECK_FAILED:
        blocks += _why(outcome.why)
    elif outcome.status is not ProofStatus.REFUTED:
        blocks += _why(outcome.why)
        blocks += _simplified(*(outcome.restricted_pair or (left, right)))
        limits = DEFAULT_SEARCH_LIMITS
        status = outcome.search.status.value if outcome.search is not None else "none"
        blocks.append(
            Text(
                f"bound: search {status} (limits depth {limits.max_depth}, states "
                f"{limits.max_states}, applications {limits.max_applications})"
            )
        )
    return _fail("prove", blocks, payload)


def _sizes_proof(outcome: ProofOutcome, left: Diagram, right: Diagram) -> kernel.SizesProof | None:
    """The proofs of a mixed ``outcome`` over the doubled diagrams and at each size without a
    discard, or None without such a size."""
    base = outcome.certificate if outcome.certificate is not None else outcome.induction
    if not outcome.sizes or base is None:
        return None
    left, right = _family(left), _family(right)
    sizes: list[kernel.RestrictedProof] = []
    for size, one in outcome.sizes:
        held = one.certificate if one.certificate is not None else one.induction
        sizes.append(kernel.RestrictedProof(held, size, left, right, False))
    rr = outcome.restriction
    channels: object = base
    if rr is not None:
        channels = kernel.RestrictedProof(base, rr, left, right, outcome.family_holds)
    return kernel.SizesProof(channels, tuple(sizes), left, right)


def _size_failure(left: Diagram, right: Diagram, restriction: Restriction | None) -> str | None:
    """The first size of a mixed pair under ``restriction`` without a discard at which decide
    does not give EQUAL, with its reason; None when there is none."""
    sizes = size_restrictions(left, right, restriction)
    if sizes is None:
        return "at the sizes without a discard, which are not determined"
    for size in sizes:
        one = decide_general(left, right, restrict=size, family_first=False)
        if not one.claims_equal:
            return f"at {size.text()}, without a discard: {one.reason}"
    return None


def _cmd_induct(session: Session, args: str) -> Outcome:
    args, restriction, family_first = _split_for(args)
    head, target = _split_against(args)
    index, supplied = _options(head, allow_on=True)
    given = _pair(session, target)
    pair = kept_apart(*given, restriction, names=False)[:2]
    general = _induct(session, *pair, target, index, supplied, restriction, family_first)
    at = partial(_decide_at, session, "induct")
    outcome = _as_written(session, pair, restriction, general, at, supplied)
    return _read_as(outcome, given, restriction, pair)


def _induct_general(
    session: Session,
    left: Diagram,
    right: Diagram,
    index: str | None,
    supplied: Mapping[str, CheckAssignmentValue],
    restriction: Restriction | None,
) -> Outcome:
    """The induction on the count ``index`` for general boxes: from smaller values of it, and of
    one more count where needed; what is not proved goes to decide."""
    from archytaszx.semantics.family_proof import count_proof

    if restriction is not None:
        raise CommandDomainError(
            "induct with general boxes takes no for clause; the count statement states conditions"
        )
    if not (is_pure(left) and is_pure(right)):
        raise CommandDomainError("induct with general boxes takes no discard")
    _check_supplied(supplied, (left, right))
    given = left, right
    if supplied:
        left, right = left.substitute(supplied), right.substitute(supplied)
    families = [d.family for d in (left, right) if d.family is not None]
    counts = sorted({n for f in families for n in f.counts if n in f.open})
    if not counts:
        raise CommandDomainError("no count of a general box is left without a value")
    if index is not None and index not in counts:
        raise CommandDomainError(f"{index} is no count of a general box ({', '.join(counts)})")
    chosen = index if index is not None else counts[0]
    proof = count_proof(left, right, chosen)
    text = f"induct: no induction over {chosen} found; decide:"
    if proof is not None:
        try:
            kernel.check_values(proof)
        except kernel.KernelError as exc:
            text = f"induct: the induction over {chosen} is withdrawn by the {exc}; decide:"
            proof = None
    if proof is None:
        settled = _decide(session, left, right, None, False, None, "induct")
        return replace(settled, blocks=(Text(text), *settled.blocks))
    decision = Decision(
        EqualityVerdict.EQUAL,
        DecisionMethod.INDUCTION,
        f"the general boxes agree for every allowed {', '.join(proof.variables)}",
        proof=proof,
    )
    session.hold(proof, given if not supplied else (left, right))
    session.no_proof = None
    session.certificate, session.certificate_witness = None, None
    session.channels = False
    blocks: list[Block] = [
        Text(f"induct: proved over {chosen}: {decision.reason}"),
        *_dirac_outcome(left, right, "="),
        Text(
            f"{_count(proof.size(), 'kernel inference')}; certificate emits it{_lean_note(session)}"
        ),
    ]
    return _ok("induct", blocks, _Pair("induct", left, right, decision))


def _induct(
    session: Session,
    left: Diagram,
    right: Diagram,
    target: str | None,
    index: str | None,
    supplied: Mapping[str, CheckAssignmentValue],
    restriction: Restriction | None,
    family_first: bool,
) -> Outcome:
    """The induction on ``index`` for ``left = right``, the symbols ``supplied`` held at their
    values."""
    if left.family is not None or right.family is not None:
        return _induct_general(session, left, right, index, supplied, restriction)
    given = left, right
    mixed = not (is_pure(left) and is_pure(right))
    if mixed:
        left, right = double(left), double(right)
    _check_supplied(supplied, (left, right))
    if index is not None and index in supplied:
        raise CommandDomainError(f"{index} is the induction index; it takes no value")
    all_l, _d, mults_l = _free_symbols(left)
    all_r, _d, mults_r = _free_symbols(right)
    live = sorted(mults_l | mults_r)
    if not live:
        raise CommandDomainError("no bang box: induct needs a free multiplicity symbol")
    if index is not None and index not in live:
        raise CommandDomainError(f"{index} is no free multiplicity symbol ({', '.join(live)})")
    if index is None and live[0] in supplied:
        raise CommandDomainError(f"{live[0]} is the induction index; it takes no value")
    chosen = index if index is not None else live[0]
    env = {**dict(right.parameters), **dict(left.parameters)}
    required = (all_l | all_r) - mults_l - mults_r
    witness: dict[str, CheckAssignmentValue] = {
        name: env[name] for name in sorted(required) if name in env
    }
    witness.update(supplied)
    held = {name for name in live if name != chosen}
    fixed = set()
    if restriction is not None:
        fixed = {c.symbol for c in restriction.clauses if c.form == "eq"}
    missing = sorted((required | held) - set(witness) - fixed)
    if missing:
        raise CommandDomainError(
            f"induct holds {', '.join(missing)} at a value; supply NAME=VALUE for each"
        )
    result = prove_by_induction(
        left, right, index=index, witness=witness, restrict=restriction, family_first=family_first
    )
    session.hold(result, given)
    session.no_proof = None
    if target is not None or not result.proved:
        session.no_proof = f"the last induct built no certificate: {_one_line(result.reason)}"
    session.certificate, session.certificate_witness = None, None
    session.channels = mixed
    session.induct_pair = (left, right)
    session.induct_restriction = None
    rr = result.restriction if isinstance(result.restriction, Restriction) else None
    if rr is not None:
        pair = result.restricted_pair if not result.family_holds else None
        session.induct_pair = pair or (left, right)
        session.induct_restriction = (rr, left, right, result.family_holds)
    payload = _Pair("induct", left, right, result)
    discharge = result.discharge.value if result.discharge is not None else "none"
    over = result.index
    if rr is not None and not result.family_holds:
        clause = next((c for c in rr.clauses if c.fresh == result.index), None)
        if clause is not None:
            over = f"{result.index} ({clause.symbol} = {clause.expression()})"
    line = (
        f"induct: {result.verdict.value}{_for_text(rr, family_first)} over {over} from "
        f"{result.base_value} "
        f"via {discharge}: {result.reason}"
    )
    if result.proved:
        line += _where_text(left, right, rr)
    blocks: list[Block] = [Text(line), Text(f"witness: {_assignment_text(result.witness)}")]
    if rr is not None and result.family_holds and result.proved:
        blocks.append(Text(_family_line("induct", left, right, rr)))
    if result.proved and mixed:
        blocks.append(Text(f"induct: {kernel.CHANNELS_NOTE}"))
        differs = _size_failure(*given, rr)
        if differs is not None:
            blocks.append(Text(f"induct: not proved for the diagrams {differs}"))
            return _fail("induct", blocks, payload)
    if result.proved:
        blocks.append(
            Text(
                f"induction certificate available; certificate emits it{_lean_note(session)}"
                if result.derivation is not None
                else "no induction certificate was built"
            )
        )
        return _ok("induct", blocks, payload)
    refuted = None
    boundary = result.verdict is Verdict.REFUTED and result.base is None and not result.tiers
    if result.counterexample is not None:
        point = {**dict(result.witness), result.index: result.counterexample}
        if result.counterexample_original is not None:
            point = dict(result.counterexample_original)
        refuted = _refutation(left, right, point, pinned=rr is not None)
        if refuted is None and not boundary:
            blocks[0] = Text(f"{line}; not reported refuted: no Lean refutation")
    plain = boundary or (result.verdict is Verdict.REFUTED and result.counterexample is None)
    relation = "!=" if refuted is not None or plain else "?="
    blocks += _dirac_outcome(left, right, relation)
    if result.counterexample is not None:
        session.hold(refuted if refuted is not None else result, given)
        session.certificate, session.certificate_witness = None, None
        blocks.append(_disproof(refuted, "the boundaries" if boundary else "the oracle"))
        if rr is not None and result.counterexample_original is not None:
            blocks.append(_counterexample_line(point, None))
        else:
            blocks.append(_induction_counterexample(result))
    elif result.verdict is Verdict.REFUTED:
        pass
    elif result.discharge is not None:
        blocks += [Text(f"tier {t.discharge.value}: {_one_line(t.reason)}") for t in result.tiers]
        blocks.append(
            Text(f"bound: only the {result.discharge.value} tier settled the step; not a proof")
        )
    else:
        blocks += _simplified(left, right)
        for tier in result.tiers:
            blocks.append(Text(f"tier {tier.discharge.value}: {_one_line(tier.reason)}"))
        blocks.append(
            Text(f"bound: no discharge tier settled the step (max_steps {DEFAULT_MAX_STEPS})")
        )
    return _fail("induct", blocks, payload)


def _session_certificate(session: Session) -> Certificate:
    return certify(_start(session), session.results, label="session derivation")


def _emit(
    session: Session, which: str
) -> tuple[ProofArtefact, dict[str, CheckAssignmentValue] | None, bool]:
    """The certificate ``which`` selects: ``derivation``, ``induction``, ``proof``, or ``""``
    for the latest proof artefact falling back to the session derivation; and whether
    it is the latest proof's."""
    proof = session.last_proof
    if which in ("", "proof") and isinstance(
        proof,
        (
            ProofCertificate,
            kernel.Theorem,
            kernel.Refutation,
            kernel.Symbolic,
            kernel.RestrictedProof,
            kernel.FiniteProof,
            kernel.SizesProof,
        ),
    ):
        return proof, None, True
    if which in ("", "proof") and isinstance(proof, ProofOutcome) and proof.proved:
        artefact = proof.certificate if proof.certificate is not None else proof.induction
        if artefact is not None:
            return artefact, None, True
    if (
        which in ("", "induction")
        and isinstance(proof, InductionResult)
        and proof.proved
        and proof.derivation is not None
    ):
        certificate = Certificate(proof.derivation, CheckMethod.INDUCTION)
        return certificate, dict(proof.witness), True
    if which == "induction" and isinstance(proof, ProofOutcome) and proof.induction is not None:
        return proof.induction, None, True
    if which == "" and session.no_proof is not None:
        raise CommandDomainError(
            f"{session.no_proof}; certificate emit derivation exports the session derivation"
        )
    if which in ("", "derivation"):
        session.channels = False
        return _session_certificate(session), None, False
    if which == "induction" and isinstance(proof, InductionResult) and proof.proved:
        raise CommandDomainError(f"the last induct built no certificate: {proof.reason}")
    raise CommandDomainError(f"no {which} certificate; prove or induct first")


def _artefact_line(artefact: ProofArtefact) -> str:
    if isinstance(artefact, Certificate):
        return (
            f"certificate: {artefact.check_method.value}, {artefact.derivation.kind.value}, "
            f"{_count(len(artefact.steps), 'step')}"
        )
    if isinstance(artefact, ProofCertificate):
        return f"certificate: proof, {_count(artefact.length, 'step')}"
    if isinstance(artefact, kernel.Theorem):
        return f"certificate: kernel theorem, {_count(artefact.size(), 'inference')}"
    if isinstance(artefact, kernel.Refutation):
        point = _assignment_text(artefact.point) if artefact.point else "no parameters"
        return f"certificate: refutation at {point}"
    if isinstance(artefact, kernel.Symbolic):
        return "certificate: normal form of symbolic sums"
    if isinstance(artefact, kernel.SizesProof):
        at = "; ".join(size.restriction.text() for size in artefact.sizes)
        channels = _artefact_line(artefact.channels).removeprefix("certificate: ")  # type: ignore[arg-type]
        return f"certificate: {channels}, as channels; as diagrams at {at}"
    if isinstance(artefact, kernel.FiniteProof):
        return (
            f"certificate: restricted proof for {artefact.restriction.text()}, "
            f"{_count(len(artefact.instances), 'instance')} by cases"
        )
    if isinstance(artefact, kernel.RestrictedProof):
        how = "the family proof specialised" if artefact.family else "the restricted pair"
        return f"certificate: restricted proof for {artefact.restriction.text()}, {how}"
    return f"certificate: induction proof over {artefact.index}, {_count(artefact.length, 'step')}"


def _math(diagram: Diagram, u: bool) -> str:
    """The Dirac line of ``diagram`` without a leading catalog name."""
    try:
        text = " ".join(render_dirac(diagram, unicode=u).splitlines())
    except PrinterError as exc:
        return f"[no Dirac form: {_one_line(exc)}]"
    named = re.match(r"[^\s|<>⟨⟩=]+ = (.+)", text)
    return named.group(1) if named else text


def _because(step: RewriteStep, backwards: bool) -> str:
    nodes = ", ".join(f"n{int(n)}" for n in sorted(step.consumed_node_ids, key=int))
    where = f" at {nodes}" if nodes else ""
    return f"by {step.rule_name}{where}{', read backwards' if backwards else ''}"


def _chain(derivation: Derivation, u: bool, backwards: bool = False) -> list[tuple[str, str]]:
    """``(diagram, justification)`` rows of a step sequence, reversed when ``backwards``."""
    states, _failure = _replayed_states(derivation)
    texts = [_math(x, u) if isinstance(x, Diagram) else f"[{x}]" for x in states]
    rows = [(texts[0], "")]
    rows += [(texts[k], _because(step, False)) for k, step in enumerate(derivation.steps, 1)]
    if not backwards:
        return rows
    flipped = [(rows[-1][0], "")]
    for k in range(len(rows) - 1, 0, -1):
        flipped.append((rows[k - 1][0], _because(derivation.steps[k - 1], True)))
    return flipped


def _display(rows: list[tuple[str, str]], u: bool) -> list[str]:
    """Rows as ``  A`` then ``= B    (by rule)`` lines, justifications aligned."""
    width = max(len(text) for text, _ in rows)
    out = []
    for k, (text, why) in enumerate(rows):
        head = f"{'  ' if k == 0 else '= '}{text}"
        out.append(f"{head.ljust(width + 2)}    ({why})" if why else head)
    return out


def _merge(rows: list[tuple[str, str]], more: list[tuple[str, str]]) -> list[tuple[str, str]]:
    """``rows`` then ``more``, joined at a shared diagram or by the meeting of the halves."""
    if rows and more and rows[-1][0] == more[0][0]:
        return rows + more[1:]
    return rows + [(more[0][0], "the same diagram"), *more[1:]] if more else rows


def _proof_rows(proof: ProofArtefact, u: bool) -> list[tuple[str, str]] | None:
    """The equality chain of a step-sequence proof, None for an induction."""
    if isinstance(proof, Certificate):
        if proof.derivation.kind is DerivationKind.STEP_SEQUENCE:
            return _chain(proof.derivation, u)
        return None
    if isinstance(proof, ProofCertificate):
        forward = _chain(proof.forward.derivation, u)
        return _merge(forward, _chain(proof.backward.derivation, u, backwards=True))
    return None


def proof_text(proof: ProofArtefact, *, unicode: bool = False) -> str:
    """``proof`` written as a theorem and its proof: a chain of equalities, each justified by
    the rule applied, or a base case and an inductive step; closed by an end mark."""
    u = unicode
    end = "∎" if u else "QED"
    if isinstance(proof, Certificate):
        left, right = proof.initial, proof.final
    elif isinstance(proof, (ProofCertificate, InductionProof)):
        left, right = proof.start, proof.goal
    elif isinstance(proof, (kernel.RestrictedProof, kernel.FiniteProof, kernel.SizesProof)):
        left, right = proof.left, proof.right
    else:
        left, right = proof.lhs, proof.rhs
    lines = [
        "Theorem.",
        f"  {_math(left, u)}",
        f"    = {_math(right, u)}",
        "",
        *_proof_body(proof, u),
    ]
    method = proof.check_method.value if isinstance(proof, Certificate) else "replay"
    lines.append(f"{end}  (checked by {method.replace('_', ' ')})")
    return "\n".join(lines)


def _proof_body(proof: ProofArtefact, u: bool, depth: int = 0) -> list[str]:
    pad = _INDENT * depth
    rows = _proof_rows(proof, u)
    if rows is not None:
        if len(rows) == 1:
            return [f"{pad}Proof. Both sides are the same diagram."]
        return [f"{pad}Proof.", *(pad + _INDENT + line for line in _display(rows, u))]
    if isinstance(proof, Certificate):
        d = proof.derivation
        claim = d.induction
        index = claim.symbol if claim else "n"
        base = claim.base_value if claim else 0
        lines = [f"{pad}Proof by induction on {index}."]
        held = ", ".join(claim.held_symbolic) if claim and claim.held_symbolic else ""
        if held:
            lines.append(f"{pad}{_INDENT}({held} held symbolic.)")
        names = ("Base case", "Inductive step") if len(d.children) == 2 else None
        for k, child in enumerate(d.children):
            title = names[k] if names else f"Part {k + 1}"
            if names and k == 0:
                title += f" ({index} = {base})"
            if names and k == 1:
                title += f" (assume the claim at {index}, show it at {index} + 1)"
            how = claim.step_discharge if (names and k == 1 and claim) else ""
            lines.append(f"{pad}{_INDENT}{title}{', by ' + how if how else ''}.")
            lines += _proof_body(Certificate(child), u, depth + 2)[1:] or [
                f"{pad}{_INDENT * 2}(no rewrite steps)"
            ]
        return lines
    if isinstance(proof, kernel.SizesProof):
        lines = [f"{pad}Proof. As channels:"]
        lines += _proof_body(proof.channels, u, depth + 1)  # type: ignore[arg-type]
        for size in proof.sizes:
            lines.append(f"{pad}At {size.restriction.text()}, without a discard:")
            lines += _proof_body(size, u, depth + 1)
        return lines
    if isinstance(proof, kernel.FiniteProof):
        lines = [f"{pad}Proof by cases on {proof.restriction.text()}."]
        for at, case in proof.instances:
            lines.append(f"{pad}{_INDENT}Case {_assignment_text(at)}.")
            lines += _proof_body(case, u, depth + 2)
        return lines
    if isinstance(proof, kernel.RestrictedProof):
        how = "the family proof specialised" if proof.family else "a proof of the restricted pair"
        inner = proof.proof
        if isinstance(inner, (Certificate, ProofCertificate, InductionProof)):
            return [
                f"{pad}Proof. Under {proof.restriction.text()}, by {how}:",
                *_proof_body(inner, u, depth + 1),
            ]
        line = _artefact_line(inner).removeprefix("certificate: ")  # type: ignore[arg-type]
        return [f"{pad}Proof. Under {proof.restriction.text()}, by {how} ({line})."]
    assert isinstance(proof, InductionProof)
    region = ", ".join(f"n{int(n)}" for n in sorted(proof.region, key=int))
    side = "left" if proof.side.value == "start" else "right"
    idx, sym = proof.index, proof.step_symbol
    return [
        f"{pad}Proof by induction on {idx}.",
        f"{pad}{_INDENT}Base case ({idx} = 0).",
        *_proof_body(proof.base, u, depth + 2)[1:],
        f"{pad}{_INDENT}Inductive step. Assume the claim at {idx} = {sym}; at {idx} = {sym} + 1:",
        f"{pad}{_INDENT * 2}the {side} side contains its own instance at {sym} (nodes {region}):",
        *(pad + _INDENT * 3 + line for line in _display(_chain(proof.expose.derivation, u), u)),
        f"{pad}{_INDENT * 2}replacing it by the induction hypothesis, the other side follows:",
        *_proof_body(proof.step, u, depth + 3)[1:],
    ]


def _cmd_certificate(session: Session, args: str) -> Outcome:
    words = args.split(None, 1)
    action = words[0] if words else "emit"
    rest = words[1] if len(words) > 1 else ""
    if action == "emit":
        which = rest.strip()
        if which not in ("", "derivation", "induction", "proof"):
            raise CommandGrammarError("certificate emit [derivation|induction|proof]")
        artefact = session.emit(which)
        return _ok("certificate", _proof_blocks(artefact), artefact)
    if action == "show":
        if rest.strip():
            raise CommandGrammarError("certificate show takes no arguments")
        if session.certificate is None:
            raise CommandDomainError("no certificate; use certificate emit")
        artefact = session.certificate
        return _ok("certificate", _proof_blocks(artefact), artefact)
    if action == "verify":
        return _verify(session, rest)
    if action in ("kernel", "lean"):
        return _kernel(session, action, rest.strip())
    raise CommandGrammarError(
        f"unknown certificate action {action!r}; use emit, verify, show, kernel or lean"
    )


WRITE_CHUNK = 1 << 22
"""The characters of a Lean export written at a time."""


def _head(source: str) -> str:
    """The text of ``source`` before its first ``-/``."""
    end = source.find("-/")
    return source if end < 0 else source[:end]


def _write(handle: TextIO, text: str) -> None:
    """Writes ``text`` in ``WRITE_CHUNK`` pieces."""
    handle.writelines(text[i : i + WRITE_CHUNK] for i in range(0, len(text), WRITE_CHUNK))


def _symbolic_condition(evidence: object) -> str:
    """The dimension constraints a normaliser proof takes as hypotheses, or ``""``."""
    if isinstance(evidence, kernel.Symbolic):
        evidence = evidence.source
    if not isinstance(evidence, str):
        return ""
    for line in _head(evidence).splitlines():
        line = line.strip()
        if line.startswith("assumes the dimension constraints "):
            return line.removeprefix("assumes the dimension constraints ").removesuffix(
                " (hypotheses of the theorem)"
            )
    return ""


def _symbolic_of(artefact: ProofArtefact) -> kernel.Symbolic | None:
    """The normaliser's proof of the equality ``artefact`` claims, or None."""
    pair: tuple[Diagram, Diagram] | None = None
    if isinstance(artefact, Certificate):
        pair = (artefact.initial, artefact.final)
    elif isinstance(artefact, (ProofCertificate, InductionProof)):
        pair = (artefact.start, artefact.goal)
    if pair is None:
        return None
    try:
        return kernel.symbolic(*pair, describe=lambda d: _math(d, True))
    except kernel.KernelError:
        return None


def _rederive(session: Session) -> kernel.Theorem | None:
    """A kernel theorem for the last induct's pair from a proof search, or None."""
    if session.induct_pair is None or not isinstance(session.certificate, Certificate):
        return None
    if session.certificate.check_method is not CheckMethod.INDUCTION:
        return None
    outcome = prove_general(*session.induct_pair)
    artefact = outcome.certificate if outcome.certificate is not None else outcome.induction
    if not outcome.proved or artefact is None:
        return None
    try:
        if session.induct_restriction is not None:
            rr, left, right, family = session.induct_restriction
            return kernel.check(kernel.RestrictedProof(artefact, rr, left, right, family))
        return kernel.check(artefact)
    except kernel.KernelError:
        return None


def _unread(source: str, blocks: list[Block], reason: str) -> str:
    """``source`` with ``reason`` in its header, why its texts were not read; ``blocks`` gets it."""
    blocks.append(Text(f"lean: {UNREAD}: {reason}"))
    note = f"{UNREAD}: {reason}".replace("/-", "/ -").replace("-/", "- /")
    doc, end = source.find("/-!"), source.find("-/")
    if not 0 <= doc < end:
        return header(source, note)
    said = textwrap.fill(f"{note[0].upper()}{note[1:]}.", 98)
    return f"{source[:end].rstrip()}\n\n{said}\n{source[end:]}"


def _texted(
    session: Session,
    source: str,
    blocks: list[Block],
    domain: Sequence[Clause] = (),
    point: Mapping[str, object] | None = None,
) -> str:
    """``source`` ending over the texts of the compared pair, a refutation at ``point``, or as it
    is; ``blocks`` gets the line that says which; for a theorem without parameters the header note
    on the substituted clauses of ``domain`` follows it."""
    try:
        sides = session.certified
        if sides is None or sides.proof is not session.certificate:
            raise TextUnread("the certificate is not of a compared pair")
        ranged = "\ntheorem unscaled " in source and "\n/-- Both sides with their scalars" in source
        if ranged or None not in (sides.left.family, sides.right.family):
            said, texted = with_ranges(source, sides.left, sides.right)
        elif sides.general:
            raise TextUnread(GENERAL_TEXT)
        else:
            texted = with_text(source, sides.left, sides.right, point)
            said = stated(texted) or "the export has a main_text"
    except (TextUnread, RangeUnread) as exc:
        return _unread(source, blocks, _one_line(exc))
    except (LookupError, ValueError, RecursionError, ParseError) as exc:
        return _unread(source, blocks, f"no match of text and proof ({type(exc).__name__})")
    blocks.append(Text(f"lean: {said}"))
    closed = re.search(r"^theorem main_diagrams :\s+DEqual ", source, re.MULTILINE) is not None
    if closed and all(c.form == EQ for c in domain if c.substitutes):
        head = _head(texted)
        fixed = head.replace(kernel.SUBSTITUTED, kernel.SUBSTITUTED_IN_LEAN)
        texted = fixed + texted[len(head) :]
    return texted


def _kernel(session: Session, action: str, path: str) -> Outcome:
    """``certificate kernel`` checks the certificate in the proof kernel; ``certificate lean
    [notexts] [FILE]`` also prints its Lean 4 export, stated over the diagram texts unless
    ``notexts`` is given, or writes it to FILE."""
    if action == "kernel" and path:
        raise CommandGrammarError("certificate kernel takes no arguments")
    read = session if action == "lean" else None
    if read is not None and re.match(r"notexts(\s|$)", path):
        read, path = None, path[len("notexts") :].strip()
    if path and session.base and not os.path.isabs(path):
        path = os.path.join(session.base, path)
    blocks: list[Block] = []
    if session.certificate is None:
        session.certificate = session.emit("")
        blocks.append(Text(f"emitted {_artefact_line(session.certificate)}"))
    if isinstance(session.certificate, kernel.Refutation):
        return _kernel_refutation(session.certificate, action, path, blocks, read)
    if isinstance(session.certificate, kernel.Symbolic):
        return _kernel_symbolic(session.certificate, action, path, blocks, session.channels, read)
    if isinstance(session.certificate, kernel.RestrictedProof) and isinstance(
        session.certificate.proof, kernel.Symbolic
    ):
        try:
            restricted = kernel.restricted_symbolic(session.certificate)
        except kernel.KernelError as exc:
            text = f"kernel: rejected: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        return _kernel_symbolic(restricted, action, path, blocks, session.channels, read)
    if isinstance(session.certificate, (kernel.FiniteProof, kernel.SizesProof)):
        sized = isinstance(session.certificate, kernel.SizesProof)
        try:
            combined = (kernel.sizes_symbolic if sized else kernel.finite_symbolic)(
                session.certificate,  # type: ignore[arg-type]
                lambda d: _math(d, True),
            )
        except (kernel.KernelError, *_ORACLE_ERRORS) as exc:  # type: ignore[misc]
            text = f"kernel: rejected: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        return _kernel_symbolic(combined, action, path, blocks, session.channels, read)
    try:
        theorem = kernel.check(session.certificate)
    except (kernel.KernelError, *_ORACLE_ERRORS) as exc:  # type: ignore[misc]
        rederived = _rederive(session)
        if rederived is None:
            sym = _symbolic_of(session.certificate)
            if sym is not None:
                blocks.append(
                    Text(
                        f"kernel: {_one_line(exc)}; proved by the normal form of "
                        "symbolic sums instead"
                    )
                )
                if session.certified is not None:
                    session.certified = replace(session.certified, proof=sym)
                session.certificate = sym
                return _kernel_symbolic(sym, action, path, blocks, session.channels, read)
            text = f"kernel: rejected: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        theorem = rederived
        blocks.append(Text(f"kernel: {_one_line(exc)}; re-derived a re-checkable proof by search"))
    if action == "lean" and not (is_pure(theorem.lhs) and is_pure(theorem.rhs)):
        try:
            sym = kernel.symbolic(
                double(theorem.lhs), double(theorem.rhs), describe=lambda d: _math(d, True)
            )
        except (kernel.KernelError, MixedError):
            sym = None
        if sym is not None:
            blocks.append(
                Text(
                    "lean: the doubled diagrams' equality, which is the CPMs' "
                    "(docs/manual, Mixed States)"
                )
            )
            return _kernel_symbolic(sym, action, path, blocks, True, read)
    left, right = _math(theorem.lhs, False), _math(theorem.rhs, False)
    names = ", ".join(dict.fromkeys(theorem.axioms())) or "none"
    stated = theorem.statement()
    over = f" {stated}" if stated else ""
    blocks.append(Text(f"kernel: theorem {left} = {right}{over}"))
    substs = _count_subst(theorem)
    extra = f" ({substs} subst)" if substs else ""
    blocks.append(Text(f"  {_count(theorem.size(), 'inference')}{extra}; rules: {names}"))
    blocks += [Text(f"  assumes {a}") for a in theorem.assumptions]
    channels = session.channels or not (is_pure(theorem.lhs) and is_pure(theorem.rhs))
    if channels:
        blocks.append(Text(f"  {kernel.CHANNELS_NOTE}"))
    if action == "lean":
        source = kernel.lean(theorem, describe=lambda d: _math(d, True))
        if read is not None:
            source = _texted(read, source, blocks, theorem.domain)
        source = named_imports(_channel_noted(source) if channels else source)
        if "verified normaliser" in _head(source):
            blocks.append(
                Text("lean: tensor-network semantics, the normal form computed by the Lean kernel")
            )
        elif assumed := _axioms_how(source):
            blocks.append(Text(f"lean: {assumed}"))
        else:
            note = "every step proved"
            if "scalars are not compared" in _head(source):
                note += ", the diagrams' scalars not compared"
            blocks.append(Text(f"lean: tensor-network semantics, {note}"))
        if not kernel.diagram_level(source):
            blocks.append(Text(kernel.ENCODING_ONLY_LINE))
        if kernel.SUBSTITUTED in _head(source):
            blocks.append(Text(_SUBSTITUTED_LINE))
        condition = _symbolic_condition(source)
        if condition:
            blocks.append(Text(f"lean: conditional on {condition}"))
        if path:
            try:
                with open(path, "w", encoding="utf-8") as handle:
                    _write(handle, source)
            except OSError as exc:
                raise CommandDomainError(f"cannot write {path}: {exc}") from exc
            blocks.append(Text(f"lean: wrote {path}"))
        else:
            blocks.append(Text(source.rstrip("\n")))
    return _ok("certificate", blocks, theorem)


_SUBSTITUTED_LINE = (
    "lean: the theorem is about the diagrams with the clauses substituted; the proof kernel did "
    "the substitution, Lean did not"
)


def _count_subst(theorem: kernel.Theorem) -> int:
    """The number of subst inferences in ``theorem``'s proof."""
    own = 1 if theorem.inference.kind == "subst" else 0
    return own + sum(_count_subst(p) for p in theorem.inference.premises)


def _axioms_how(source: str) -> str:
    """What a Lean export takes as axioms, for the lean line and the proof line; empty when it
    declares none."""
    if "\naxiom " not in source:
        return ""
    if f"namespace {kernel.OPAQUE_NS}" in source:
        proved = _count(source.count("\naxiom net"), "symbolic contraction")
        return f"opaque diagrams, every step an axiom but {proved} proved over networks"
    if "import ArchytasZX" not in source:
        if kernel.proves_nothing(source):
            return NOTHING
        return "opaque diagrams, every step an axiom"
    if kernel.proves_nothing(source):
        return "tensor-network semantics, the one step an axiom: Lean proves nothing"
    unproved = source.count("\naxiom ")
    return f"tensor-network semantics, {unproved} unproved step(s)"


_PATH_SUM_HEAD = re.compile(r"path-sum proof|path sum|qudit network proof", re.IGNORECASE)


def _symbolic_how(source: str) -> tuple[str, str]:
    """The proof kind of a symbolic export, for the lean line and the verify line."""
    if "verified normaliser" in source:
        return "the normal form computed by the Lean kernel", "by the normal form of symbolic sums"
    if _PATH_SUM_HEAD.search(_head(source)):
        return "a path-sum proof over the networks", "by a path-sum proof over the networks"
    return "proved over the networks", "over the networks"


def _channel_noted(source: str, note: str = kernel.CHANNELS_NOTE) -> str:
    """``source`` with ``note`` in its header, once."""
    return source if note in _head(source) else header(source, note)


def _kernel_symbolic(
    sym: kernel.Symbolic,
    action: str,
    path: str,
    blocks: list[Block],
    channels: bool = False,
    read: Session | None = None,
) -> Outcome:
    """``certificate kernel`` states the equality, of the channels when ``channels``;
    ``certificate lean`` exports its proof, over the texts of ``read``'s pair when given."""
    try:
        kernel.check_values(sym)
    except kernel.KernelError as exc:
        text = f"kernel: rejected: {_one_line(exc)}"
        return _fail("certificate", [*blocks, Text(text)], Text(text))
    left, right = _math(sym.lhs, False), _math(sym.rhs, False)
    claim = f"{sym.statement()}," if sym.domain else "for every dimension and phase,"
    opaque = f"namespace {kernel.OPAQUE_NS}" in sym.source
    by = "the proof kernel" if opaque else "the normal form of symbolic sums"
    blocks.append(Text(f"kernel: {left} = {right} {claim} by {by}"))
    if channels:
        blocks.append(Text(f"  {kernel.CHANNELS_NOTE}"))
    blocks += [Text(f"  assumes {a}") for a in sym.assumptions]
    condition = _symbolic_condition(sym)
    if condition:
        blocks.append(Text(f"  assumes {condition}"))
    if action == "lean":
        source = kernel.values_noted(sym.source, sym)
        if read is not None:
            source = _texted(read, source, blocks, sym.domain)
        source = named_imports(_channel_noted(source) if channels else source)
        how = f"tensor-network semantics, {_symbolic_how(source)[0]}"
        blocks.append(Text(f"lean: {_axioms_how(source) or how}"))
        if not kernel.diagram_level(source):
            blocks.append(Text(kernel.ENCODING_ONLY_LINE))
        if kernel.SUBSTITUTED in _head(source):
            blocks.append(Text(_SUBSTITUTED_LINE))
        if path:
            try:
                with open(path, "w", encoding="utf-8") as handle:
                    _write(handle, source)
            except OSError as exc:
                raise CommandDomainError(f"cannot write {path}: {exc}") from exc
            blocks.append(Text(f"lean: wrote {path}"))
        else:
            blocks.append(Text(source.rstrip("\n")))
    return _ok("certificate", blocks, sym)


def _kernel_refutation(
    ref: kernel.Refutation,
    action: str,
    path: str,
    blocks: list[Block],
    read: Session | None = None,
) -> Outcome:
    """``certificate kernel`` states a refutation; ``certificate lean`` exports its Lean proof,
    over the texts of ``read``'s pair when given."""
    point = _assignment_text(ref.point) if ref.point else "no parameters"
    left, right = _math(ref.lhs, False), _math(ref.rhs, False)
    blocks.append(Text(f"kernel: refutation of {left} = {right}, differing at {point}"))
    if action == "lean":
        try:
            source = named_imports(kernel.lean(ref, describe=lambda d: _math(d, True)))
        except kernel.KernelError as exc:
            text = f"lean: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        head = _head(source)
        how = (
            "the boundaries differ in size"
            if "differ in size" in head
            else "the leg dimensions differ"
            if "interface refutation" in head
            else f"refuted by ball arithmetic at {point}"
            if "ball arithmetic" in head
            else f"refuted exactly at {point}"
        )
        blocks.append(Text(f"lean: tensor-network semantics, {how}"))
        if not kernel.diagram_level(source):
            blocks.append(Text(kernel.ENCODING_ONLY_LINE))
        if read is not None:
            source = _texted(read, source, blocks, point=ref.point)
        if path:
            try:
                with open(path, "w", encoding="utf-8") as handle:
                    _write(handle, source)
            except OSError as exc:
                raise CommandDomainError(f"cannot write {path}: {exc}") from exc
            blocks.append(Text(f"lean: wrote {path}"))
        else:
            blocks.append(Text(source.rstrip("\n")))
    return _ok("certificate", blocks, ref)


def _proof_blocks(artefact: ProofArtefact) -> list[Block]:
    if isinstance(
        artefact,
        (
            kernel.Theorem,
            kernel.Refutation,
            kernel.Symbolic,
            kernel.RestrictedProof,
            kernel.FiniteProof,
            kernel.SizesProof,
        ),
    ):
        return [Text(_artefact_line(artefact))]
    return [Text(_artefact_line(artefact)), Proof(artefact)]


def _verify_refutation(artefact: kernel.Refutation, blocks: list[Block]) -> Outcome:
    point = _assignment_text(artefact.point) if artefact.point else "no parameters"
    if not artefact.point and recheck_interface(artefact.lhs, artefact.rhs) is None:
        text = "verify: verified: the boundaries of the diagrams differ; certificate lean proves it"
        return _ok("certificate", [*blocks, Text(text)], Text(text))
    try:
        comparison = compare(artefact.lhs, artefact.rhs, dict(artefact.point))
    except _ORACLE_ERRORS as exc:
        if differ_at(artefact.lhs, artefact.rhs, artefact.point):
            text = (
                f"verify: verified: the boundaries of the diagrams differ at {point}; "
                "certificate lean proves it"
            )
            return _ok("certificate", [*blocks, Text(text)], Text(text))
        text = f"verify: no evaluation at {point}: {_one_line(exc)}"
        return _fail("certificate", [*blocks, Text(text)], Text(text))
    if comparison.matched:
        text = f"verify: failed: the diagrams agree at {point}"
        return _fail("certificate", [*blocks, Text(text)], comparison)
    text = f"verify: verified: the diagrams differ at {point}; certificate lean proves it"
    return _ok("certificate", [*blocks, Text(text)], comparison)


def _verified_values(
    artefact: object, claim: kernel.Theorem | kernel.Symbolic, said: str, blocks: list[Block]
) -> Outcome:
    """The verified outcome of ``claim`` with its value check, failed when the sides differ."""
    checks = theorem_checks(claim)
    bad = mismatch_of(checks)
    if bad is not None:
        text = f"verify: failed: value check, {bad.text()}"
        return _fail("certificate", [*blocks, Text(text)], Text(text))
    rests = rests_on(checks[0], claim) if checks else ""
    text = f"verify: verified: {said}" + (f"; {rests}" if rests else "")
    return _ok("certificate", [*blocks, Text(text)], artefact)


def _verify(session: Session, args: str) -> Outcome:
    _on, supplied = _options(args, allow_on=False)
    blocks: list[Block] = []
    artefact = session.certificate
    if artefact is None:
        artefact = session.emit("")
        blocks.append(Text(f"emitted {_artefact_line(artefact)}"))
    blocks.append(Text(f"verifying {_artefact_line(artefact)}"))
    if isinstance(artefact, kernel.Theorem):
        said = _unexported(artefact) or "; certificate lean exports it"
        return _verified_values(artefact, artefact, f"the proof kernel built it{said}", blocks)
    if isinstance(artefact, kernel.Refutation):
        return _verify_refutation(artefact, blocks)
    if isinstance(artefact, kernel.Symbolic):
        text = f"verify: verified: certificate lean proves it {_symbolic_how(artefact.source)[1]}"
        return _ok("certificate", [*blocks, Text(text)], artefact)
    if isinstance(artefact, kernel.SizesProof):
        try:
            kernel.sizes_symbolic(artefact)
        except (kernel.KernelError, *_ORACLE_ERRORS) as exc:  # type: ignore[misc]
            text = f"verify: failed: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        text = "verify: verified: as channels, and as diagrams at every size without a discard"
        return _ok("certificate", [*blocks, Text(text)], artefact)
    if isinstance(artefact, kernel.FiniteProof):
        try:
            kernel.finite_symbolic(artefact)
        except (kernel.KernelError, *_ORACLE_ERRORS) as exc:  # type: ignore[misc]
            text = f"verify: failed: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        text = "verify: verified: every instance re-checked; certificate lean exports the cases"
        return _ok("certificate", [*blocks, Text(text)], artefact)
    if isinstance(artefact, kernel.RestrictedProof):
        try:
            if isinstance(artefact.proof, kernel.Symbolic):
                held: kernel.Theorem | kernel.Symbolic = kernel.restricted_symbolic(artefact)
            else:
                held = kernel.check(artefact)
        except (kernel.KernelError, *_ORACLE_ERRORS) as exc:  # type: ignore[misc]
            text = f"verify: failed: {_one_line(exc)}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        said = "the proof kernel built it; certificate lean exports it"
        return _verified_values(artefact, held, said, blocks)
    if isinstance(artefact, Certificate):
        left, right = artefact.initial, artefact.final
        _check_supplied(supplied, (left, right))
        if artefact.check_method is CheckMethod.INDUCTION:
            witness = session.certificate_witness or {}
            clash = sorted(k for k, v in supplied.items() if k not in witness or witness[k] != v)
            if clash:
                raise CommandDomainError(
                    f"an induction certificate verifies only at its witness "
                    f"{_assignment_text(witness)}; {', '.join(clash)} differs"
                )
            points: tuple[dict[str, CheckAssignmentValue], ...] = (dict(witness),)
        else:
            points = _samples(left, right, supplied)
        report: VerificationReport | None = None
        refusals: list[str] = []
        evaluated = 0
        for point in points:
            induction = artefact.check_method is CheckMethod.INDUCTION
            missing = "" if induction else _uncovered(point, (left, right))
            if missing:
                refusals.append(f"{_assignment_text(point)} (no sample value for {missing})")
                continue
            try:
                report = verify(artefact, point)
            except _ORACLE_ERRORS as exc:
                refusals.append(f"{_assignment_text(point)} ({_one_line(exc)})")
                continue
            evaluated += 1
            if not report.verified:
                blocks += [
                    Text(f"verify: failed at {_assignment_text(point)}: {report.reason}"),
                    *_dirac_outcome(left, right, "?="),
                ]
                if report.comparison is not None and not report.comparison.matched:
                    blocks.append(_counterexample_line(point, report.comparison.reason))
                return _fail("certificate", blocks, report)
        note = ""
        if refusals:
            note = f"; {_count(len(refusals), 'point')} refused, first at {refusals[0]}"
        if report is None:
            text = f"verify: no point evaluated{note}"
            return _fail("certificate", [*blocks, Text(text)], Text(text))
        cases = "base and successor cases" if report.child_comparisons else "both ends"
        text = (
            f"verify: steps replayed exactly; {cases} agree numerically at "
            f"{_count(evaluated, 'point')} ({_TOLERANCE_TEXT}){note}"
        )
        blocks.append(Text(text))
        return _ok("certificate", blocks, report)
    left, right = artefact.start, artefact.goal
    _check_supplied(supplied, (left, right))
    samples = _samples(left, right, supplied)
    piecewise = isinstance(artefact, InductionProof) and not supplied
    check = check_proof(artefact, samples=None if piecewise else samples, max_samples=len(samples))
    if not check.verified:
        blocks += [Text(f"verify: failed: {check.reason}"), *_dirac_outcome(left, right, "?=")]
        if check.counterexample is not None:
            reason = check.comparison.reason if check.comparison is not None else None
            blocks.append(_counterexample_line(check.counterexample, reason))
        return _fail("certificate", blocks, check)
    blocks.append(Text(f"verify: verified: {check.reason}"))
    return _ok("certificate", blocks, check)


_SCALE_RE = r"s?([0-9]{1,9})"
_REF_RE = r"n([0-9]{1,9})\.(out|in)([0-9]{1,9})"


def _scale(text: str) -> ScaleId:
    match = re.fullmatch(_SCALE_RE, text.strip())
    if match is None:
        raise CommandGrammarError(f"{text!r} is not a scale id like s0")
    return ScaleId(int(match[1]))


def _mult(text: str) -> Mult | int:
    """A multiplicity: ``+`` of ``*`` products of ints and symbols."""
    total: Mult | None = None
    terms = text.split("+")
    for term in terms:
        product: Mult | None = None
        for factor in term.split("*"):
            word = factor.strip()
            if re.fullmatch(r"[0-9]{1,18}", word):
                piece = Mult(int(word))
            elif _IDENT_RE.fullmatch(word):
                piece = Mult(word)
            else:
                raise CommandGrammarError(f"{text!r} is not a multiplicity (ints, symbols, +, *)")
            product = piece if product is None else product * piece
        assert product is not None
        total = product if total is None else total + product
    assert total is not None
    if len(terms) == 1 and re.fullmatch(r"\s*[0-9]{1,18}\s*", text):
        return int(text)
    return total


def _port(node: str, side: str, index: str) -> PortRef:
    direction = Direction.OUTPUT if side == "out" else Direction.INPUT
    return PortRef(NodeId(int(node)), direction, int(index))


def _sheet_step(s: ScalableDiagram, op: str, rest: str) -> SheetStep:
    words = rest.split()
    if op in ("dissolve", "kill"):
        if len(words) != 1:
            raise CommandGrammarError(f"translate {op} S")
        return (dissolve if op == "dissolve" else kill_scale)(s, _scale(words[0]))
    if op == "split":
        if len(words) < 2:
            raise CommandGrammarError("translate split S FIRST")
        return split_scale(s, _scale(words[0]), _mult(" ".join(words[1:])))
    if op == "join":
        if len(words) != 2:
            raise CommandGrammarError("translate join S S")
        return join_scales(s, _scale(words[0]), _scale(words[1]))
    if op == "enclose":
        found = re.fullmatch(
            r"(n?[0-9]{1,9}(?:\s*,\s*n?[0-9]{1,9})*)(?:\s+x\s+(.+))?", rest.strip()
        )
        if found is None:
            raise CommandGrammarError("translate enclose nA, nB [x MULT]")
        nodes = [NodeId(int(t.strip().lstrip("n"))) for t in found[1].split(",")]
        multiplicity = 1 if found[2] is None else _mult(found[2])
        return enclose(s, nodes, multiplicity=multiplicity)
    if op == "fuse":
        found = re.fullmatch(rf"{_REF_RE}\s*--\s*{_REF_RE}", rest.strip())
        if found is None:
            raise CommandGrammarError("translate fuse nA.outI -- nB.inJ")
        wire = Wire(_port(found[1], found[2], found[3]), _port(found[4], found[5], found[6]))
        return fuse_sheet(s, wire)
    raise CommandGrammarError(
        f"unknown translate operation {op!r}; use back, dissolve, split, join, enclose, kill, fuse"
    )


def _cmd_translate(session: Session, args: str) -> Outcome:
    words = args.split(None, 1)
    if not words:
        current = _require_current(session)
        report = check_round_trip(current, samples=sample_grid(current, current))
        session.scalable = report.scalable
        session.sheet_steps = []
        status = "ok" if report.ok else "failed"
        blocks: list[Block] = [
            Text(f"round trip {status}: {report.reason}"),
            State(report.scalable),
        ]
        if not report.ok:
            blocks += _dirac_outcome(current, report.back, "?=")
            if report.counterexample is not None:
                blocks.append(_counterexample_line(report.counterexample, None))
        return Outcome("translate", report.ok, tuple(blocks), report, True)
    op, rest = words[0], (words[1] if len(words) > 1 else "")
    if op == "back":
        if rest.strip():
            raise CommandGrammarError("translate back takes no arguments")
        if session.scalable is None:
            raise CommandDomainError("no scalable diagram; use translate")
        back = from_scalable(session.scalable)
        blocks = [State(back)]
        existing = session.current
        if existing is not None and not session.sheet_steps:
            back = existing
            blocks = [Text("translated back; no sheet step, the current diagram stands")]
            blocks.append(State(existing))
        elif existing is not None and compare_structure(back, existing).identical:
            blocks.insert(0, Text("translated back; identical to the current diagram"))
        else:
            session.current = session.start = back
            session.results = []
            blocks.insert(
                0, Text("translated back; derivation restarted at the translated diagram")
            )
        session.scalable = None
        session.sheet_steps = []
        return _ok("translate", blocks, back, True)
    blocks = []
    if session.scalable is None:
        session.scalable = to_scalable(_require_current(session))
        blocks.append(Text("translated the current diagram to scalable notation"))
    step = _sheet_step(session.scalable, op, rest)
    session.scalable = step.after
    session.sheet_steps.append(step)
    before: Diagram | None = None
    after: Diagram | None = None
    samples: tuple[dict[str, CheckAssignmentValue], ...] = ()
    try:
        before, after = from_scalable(step.before), from_scalable(step.after)
        samples = _samples(before, after, {})
    except _ENGINE_ERRORS:
        before = after = None
    check = check_sheet_step(step, samples=samples)
    blocks += [State(step), Text(f"sheet step {'ok' if check.ok else 'failed'}: {check.reason}")]
    if not check.ok and before is not None and after is not None:
        blocks += _dirac_outcome(before, after, "?=")
        if check.counterexample is not None:
            blocks.append(_counterexample_line(check.counterexample, None))
    return Outcome("translate", check.ok, tuple(blocks), check, True)


def _cmd_name(session: Session, args: str) -> Outcome:
    name = args.strip()
    if not _IDENT_RE.fullmatch(name):
        raise CommandGrammarError(f"name NAME: {name!r} is not an identifier")
    if name in ("start", "current"):
        raise CommandDomainError(f"{name} is built in")
    current = _require_current(session)
    session.names[name] = current.copy()
    return _ok("name", [Text(f"named @{name}")], current)


_DEFINE_RE = re.compile(r"@?([A-Za-z_]\w*)\s*=\s*(.+)", re.DOTALL)


def _cmd_define(session: Session, args: str) -> Outcome:
    match = _DEFINE_RE.fullmatch(args.strip())
    if match is None:
        raise CommandGrammarError("expected @NAME = SOURCE")
    name, source = match[1], match[2]
    if name in ("start", "current"):
        raise CommandDomainError(f"{name} is built in")
    diagram, _ = _resolve(session, source)
    session.names[name] = diagram.copy()
    return _ok("define", [Text(f"named @{name}"), State(diagram)], diagram)


def _cmd_names(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("names takes no arguments")
    lines = [f"@{n}: {_dirac(session.names[n])}" for n in sorted(session.names)] or ["no names"]
    return _ok("names", [Text(line) for line in lines], Text("\n".join(lines)))


def _cmd_undo(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("undo takes no arguments")
    if not session.undo_stack:
        raise CommandDomainError("nothing to undo")
    snap = session.undo_stack.pop()
    session._restore(snap)
    blocks: list[Block] = [Text(f"undid {snap.command}")]
    if session.current is not None:
        blocks.append(State(session.current))
    return _ok("undo", blocks, session.current)


def _cmd_reset(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("reset takes no arguments")
    current = _require_current(session)
    session.start = current
    session.results = []
    return _ok("reset", [Text("derivation restarted at the current diagram")], current, True)


def _cmd_detail(session: Session, args: str) -> Outcome:
    if args.strip():
        raise CommandGrammarError("detail takes no arguments")
    if session.last_detail is None:
        raise CommandDomainError("nothing to detail yet")
    return _ok("detail", [Text(detail_text(session.last_detail))], session.last_detail)


def _cmd_help(session: Session, args: str) -> Outcome:
    word = args.strip()
    if not word:
        lines = [HELP[name] for name in sorted(HELP)]
        lines.append(f"aliases: {', '.join(f'{a} = {c}' for a, c in sorted(ALIASES.items()))}")
        lines.append("any other line is load <line>")
    else:
        name = ALIASES.get(word, word)
        if name not in HELP:
            raise CommandDomainError(f"no command {word!r}; help lists them")
        lines = [HELP[name]]
    return _ok("help", [Text(line) for line in lines], Text("\n".join(lines)))


COMMANDS: Mapping[str, Handler] = MappingProxyType(
    {
        "load": _cmd_load,
        "show": _cmd_show,
        "double": _cmd_double,
        "purify": _cmd_purify,
        "rules": _cmd_rules,
        "match": _cmd_match,
        "apply": _cmd_apply,
        "check": _cmd_check,
        "normalize": _cmd_normalize,
        "decide": _cmd_decide,
        "saturate": _cmd_saturate,
        "prove": _cmd_prove,
        "induct": _cmd_induct,
        "certificate": _cmd_certificate,
        "translate": _cmd_translate,
        "name": _cmd_name,
        "define": _cmd_define,
        "names": _cmd_names,
        "undo": _cmd_undo,
        "reset": _cmd_reset,
        "detail": _cmd_detail,
        "help": _cmd_help,
    }
)
"""Every command by canonical name."""

ALIASES: Mapping[str, str] = MappingProxyType(
    {
        "list-rules": "rules",
        "save": "name",
        "cert": "certificate",
        "normalise": "normalize",
    }
)
"""Alternative command names."""

HELP: Mapping[str, str] = MappingProxyType(
    {
        "load": "load SOURCE|@NAME -- read a diagram (Dirac, DSL or listing); any non-command "
        "line is load",
        "show": "show [derivation|start|scalable|certificate|text [@NAME|SOURCE]|@NAME|SOURCE] "
        "-- show a state, or a diagram as DSL text",
        "double": "double [@NAME|SOURCE] -- the doubled pure diagram of a mixed one (the "
        "current diagram by default)",
        "purify": "purify [@NAME|SOURCE] -- the purification of a mixed diagram, its "
        "environment outputs named",
        "rules": "rules [RULE] -- rule names, or one rule's quantifiers, side conditions, "
        "dimension guards and scalar (alias list-rules)",
        "match": "match [RULE] -- matches in the current diagram, all rules when none",
        "apply": (
            "apply RULE [at INT | at nI, nJ] [with NAME = VALUE, ...] -- rewrite the current "
            "diagram at a match, a template rule's free values set"
        ),
        "check": "check [NAME=VALUE ...] [against TARGET] -- numeric check of start vs current "
        "(or current vs TARGET) at the sample grid, supplied values overriding; not a proof",
        "normalize": "normalize -- reduce the current diagram to normal form",
        "decide": "decide [against] [TARGET] [[only] for CLAUSE, ...] -- decide equality of "
        "start vs current (or current vs TARGET), restricted to the clauses when given",
        "saturate": "saturate -- equality saturation, then extract the cheapest diagram",
        "prove": (
            "prove [exhaustive [algebraic]] [against] [TARGET] [[only] for CLAUSE, ...] -- "
            "tactic search for a proof, restricted to the clauses when given; "
            "exhaustive: fair search over every rule, unbounded; algebraic: free values over "
            "the algebraic numbers, by iterative deepening"
        ),
        "induct": "induct [on SYMBOL] [NAME=VALUE ...] [against TARGET] [[only] for CLAUSE, "
        "...] -- symbolic-n proof by induction, restricted to the clauses when given",
        "certificate": "certificate [emit [derivation|induction|proof] | verify [NAME=VALUE "
        "...] | show | kernel | lean [notexts] [FILE]] -- emit, verify, show, kernel-check or "
        "export a certificate to Lean 4; notexts leaves out the theorem over the diagram texts",
        "translate": "translate [back | dissolve S | split S FIRST | join S S | enclose nA, nB "
        "[x MULT] | kill S | fuse nA.outI -- nB.inJ] -- scalable notation and sheet steps",
        "name": "name NAME -- store the current diagram as @NAME (alias save)",
        "define": "define NAME = SOURCE -- store a diagram as @NAME without loading it; "
        "also written @NAME = SOURCE",
        "names": "names -- list named diagrams",
        "undo": "undo -- revert the last state-changing command",
        "reset": "reset -- restart the derivation at the current diagram",
        "detail": "detail -- the last command's full payload, listing and Dirac side by side",
        "help": "help [CMD] -- this text, or one command's usage",
        "dirac": "dirac -- Dirac notation",
        "zx": "zx -- ZX diagrams drawn with matplotlib (alias of zxrender)",
        "zxrender": "zxrender -- ZX diagrams drawn with matplotlib",
        "zxunicode": "zxunicode -- ZX diagrams drawn on a Unicode grid",
        "zxascii": "zxascii -- ZX diagrams drawn on an ASCII grid",
        "both": "both -- Dirac notation and ZX drawings",
        "raw": "raw -- full ZX graph listings, nothing summarised or capped",
        "listing": "listing -- toggle the ZX graph listing under each drawing",
        "doubled": "doubled -- toggle drawing mixed diagrams doubled, the conjugate sheet shaded",
        "publication": "publication -- toggle the paper's notation in ZX drawings",
        "config": "config [KEY VALUE | save | reset] -- image settings: size, color, format, "
        "publication",
        "history": "history -- list the lines entered this session",
        "quit": "quit -- leave the shell",
        "exit": "exit -- leave the shell",
    }
)
"""Usage line per command, shell-only commands included."""


def command_names() -> tuple[str, ...]:
    """Every command name and alias, sorted."""
    return tuple(sorted({*COMMANDS, *ALIASES}))


# -- dispatch ------------------------------------------------------------------------------


def _split(line: str) -> tuple[str, str]:
    """(canonical command, arguments); a non-command line is ``load`` of the whole line."""
    text = line.strip()
    if _DEFINE_RE.fullmatch(text) and text.startswith("@"):
        return "define", text.split("#", 1)[0].strip()
    parts = text.split(None, 1)
    word, rest = parts[0], (parts[1] if len(parts) > 1 else "")
    name = ALIASES.get(word, word)
    if name not in COMMANDS or (rest.lstrip().startswith("=") and name != "apply"):
        return "load", text
    return name, rest.split("#", 1)[0].strip()


_STATE_CHANGING = frozenset({"load", "apply", "normalize", "saturate", "translate", "reset"})
_LABEL_WIDTH = 60


def _label(line: str) -> str:
    """``line`` on one line, cut to ``_LABEL_WIDTH`` characters with ``...``."""
    text = _one_line(line)
    return text if len(text) <= _LABEL_WIDTH else text[: _LABEL_WIDTH - 3] + "..."


def execute(session: Session, line: str) -> Outcome:
    """Run one command line on ``session``; raises only :class:`CommandError`. A failed
    command leaves the undoable state as it was; a changing load, apply, normalize or saturate
    drops the scalable form and its sheet steps."""
    if not isinstance(session, Session):
        raise CommandGrammarError(f"session must be a Session, got {type(session).__name__}")
    if not isinstance(line, str):
        raise CommandGrammarError(f"line must be a str, got {type(line).__name__}")
    if not line.strip():
        raise CommandGrammarError("empty command")
    name, args = _split(line)
    snap = session._snapshot(_label(line)) if name in _STATE_CHANGING else None
    try:
        outcome = memory_errors(COMMANDS[name])(session, args)
    except CommandError:
        if snap is not None:
            session._restore(snap)
        raise
    except Exception as exc:
        if snap is not None:
            session._restore(snap)
        kind = CommandGrammarError if isinstance(exc, ParseGrammarError) else CommandDomainError
        raise kind(_one_line(exc) or type(exc).__name__) from exc
    except BaseException:
        if snap is not None:
            session._restore(snap)
        raise
    if snap is not None and outcome.changed:
        session.undo_stack.append(snap)
        if name in ("load", "apply", "normalize", "saturate"):
            session.scalable = None
            session.sheet_steps = []
    session.last_detail = outcome.detail
    return outcome


def run(session: Session, line: str) -> Outcome:
    """:func:`execute`, with every ``Exception`` turned into an ``ok=False`` outcome whose
    :class:`ErrorDetail` becomes ``session.last_detail``."""
    try:
        return execute(session, line)
    except Exception as exc:  # noqa: BLE001
        text = line if isinstance(line, str) else repr(line)
        name = _split(text)[0] if isinstance(line, str) and text.strip() else ""
        chain: list[BaseException] = []
        cursor: BaseException | None = exc
        while cursor is not None and cursor not in chain:
            chain.append(cursor)
            cursor = cursor.__cause__
        state = session.current if isinstance(session, Session) else None
        detail = ErrorDetail(
            text,
            name,
            tuple(type(e).__name__ for e in chain),
            tuple(_one_line(e) for e in chain),
            state.copy() if state is not None else None,
        )
        if isinstance(session, Session):
            session.last_detail = detail
        message = _one_line(exc) or type(exc).__name__
        if name == "load" and isinstance(line, str):
            word = text.split(None, 1)[0]
            hint = _did_you_mean(word, command_names(), cutoff=0.75)
            if hint and word not in COMMANDS:
                message += hint
        blocks = (Text(f"error: {message}"), Text("(detail shows the engine detail)"))
        return Outcome(name, False, blocks, detail, False)


def format_outcome(
    outcome: Outcome,
    mode: NotationMode = DEFAULT_MODE,
    *,
    unicode: bool = False,
    zx_style: str = "matplot",
    listing: bool = False,
    doubled: bool = False,
) -> str:
    """``outcome``'s blocks joined by newlines: Text as is, State via ``printer.render`` in
    ``mode``, Proof via :func:`proof_text`; ZX and BOTH draw each diagram in ``zx_style``, its
    graph listing under it when ``listing``; with ``doubled`` a mixed diagram is drawn doubled,
    its conjugate sheet shaded."""
    if not isinstance(outcome, Outcome):
        raise CommandGrammarError(f"outcome must be an Outcome, got {type(outcome).__name__}")
    if not isinstance(mode, NotationMode):
        raise CommandGrammarError(f"mode must be a NotationMode, got {mode!r}")
    if zx_style not in zxdraw.STYLES:
        raise CommandGrammarError(f"unknown ZX drawing style {zx_style!r}")

    def draw(diagram: Diagram) -> str:
        view = zxdraw.View(diagram)
        if doubled and not is_pure(diagram):
            twin = double_with_origin(diagram)
            shaded = frozenset(n for n, o in twin.origin.items() if o.sheet is Sheet.CONJUGATE)
            view = zxdraw.View(twin.diagram, shaded=shaded)
        text = zxdraw.draw(view, zx_style)
        return f"{text}\n{render_graph(diagram)}" if listing else text

    parts: list[str] = []
    with drawing(draw if mode in (NotationMode.ZX, NotationMode.BOTH) else None):
        for block in outcome.blocks:
            if isinstance(block, Text):
                parts.append(block.text)
                continue
            try:
                if isinstance(block, Proof):
                    parts.append(proof_text(block.proof, unicode=unicode))  # type: ignore[arg-type]
                    continue
                parts.append(render(block.state, mode, unicode=unicode))
            except Exception as exc:  # noqa: BLE001
                parts.append(f"render: unavailable ({type(exc).__name__}: {_one_line(exc)})")
    return "\n".join(parts)


# -- detail --------------------------------------------------------------------------------


def _indent(lines: Iterable[str], depth: int = 1) -> list[str]:
    pad = _INDENT * depth
    return [pad + line if line else line for line in lines]


def _failure_text(exc: BaseException) -> str:
    return f"{type(exc).__name__}: {_one_line(exc)}"


def _state_lines(label: str, state: object, unicode: bool, note: str = "") -> list[str]:
    """``<label>:`` (then ``note``) and the state's ``render_detail`` block indented, or
    ``<label>: unavailable (<reason>)``."""
    try:
        body = render_detail(state, unicode=unicode)
    except Exception as exc:  # noqa: BLE001
        return [f"{label}: unavailable ({_failure_text(exc)})"]
    head = f"{label}: {note}" if note else f"{label}:"
    return [head, *_indent(body.splitlines())]


def _step_line(index: int | None, step: RewriteStep) -> str:
    consumed = ", ".join(f"n{int(n)}" for n in sorted(step.consumed_node_ids, key=int)) or "none"
    new = ", ".join(f"n{int(n)}" for n in sorted(step.new_node_ids, key=int)) or "none"
    label = "step" if index is None else f"step {index}"
    return (
        f"{label}: {step.rule_name} (consumed {consumed}, new {new}, "
        f"scalar {_expr(step.scalar_introduced)})"
    )


def _results_lines(initial: Diagram, results: Sequence[RewriteResult], u: bool) -> list[str]:
    lines = _state_lines("state 0", initial, u)
    for index, result in enumerate(results, 1):
        lines.append(_step_line(index, result.step))
        lines += _state_lines(f"state {index}", result.diagram, u)
    return lines


def _replayed_states(derivation: Derivation) -> tuple[list[Diagram | str], str | None]:
    """Each state from re-applying the recorded steps to ``initial`` (a replayed step must equal
    its record), a reason string for each state not reached, the last state replaced by the
    recorded ``final``; with the first failure, or None."""
    working = derivation.initial.copy()
    states: list[Diagram | str] = [working]
    failure: str | None = None
    for index, step in enumerate(derivation.steps, 1):
        if failure is not None:
            states.append(f"not reached: {failure}")
            continue
        prefix = f"step {index} ({step.rule_name}) failed"
        try:
            result = apply(working, lookup_rule(step.rule_name), step.match)
        except Exception as exc:  # noqa: BLE001
            failure = f"{prefix}: {_failure_text(exc)}"
        else:
            if result.step == step:
                working = result.diagram
                states.append(working)
                continue
            failure = f"{prefix}: the replayed step differs from the record"
        states.append(failure)
    if derivation.steps:
        states[-1] = derivation.final
    return states, failure


def _derivation_lines(derivation: Derivation, u: bool) -> list[str]:
    """Header, induction claim, every state recovered by re-applying the recorded steps, then
    the children, nested."""
    head = f"derivation: {derivation.kind.value}, {_count(len(derivation.steps), 'step')}"
    if derivation.label:
        head += f", label {derivation.label!r}"
    body: list[str] = []
    claim = derivation.induction
    if claim is not None:
        body.append(
            f"induction over {claim.symbol} from {claim.base_value}, step discharge "
            f"{claim.step_discharge or 'unstated'}, held symbolic "
            f"{', '.join(claim.held_symbolic) or 'none'}"
        )
    states, failure = _replayed_states(derivation)
    last = len(derivation.steps)
    for index, state in enumerate(states):
        if index:
            body.append(_step_line(index, derivation.steps[index - 1]))
        if isinstance(state, str):
            body.append(f"state {index}: unavailable ({state})")
            continue
        note = f"recorded final (replay {failure})" if index == last and failure else ""
        body += _state_lines(f"state {index}", state, u, note)
    if not derivation.steps:
        try:
            same = compare_structure(derivation.initial, derivation.final).identical
        except Exception:  # noqa: BLE001
            same = False
        if not same:
            body += _state_lines("final", derivation.final, u)
    two = derivation.induction is not None and len(derivation.children) == 2
    for position, child in enumerate(derivation.children):
        label = ("base", "step")[position] if two else f"child {position}"
        body += [f"{label}:", *_indent(_derivation_lines(child, u))]
    return [head, *_indent(body)]


def _proof_lines(proof: ProofCertificate | InductionProof | Certificate, u: bool) -> list[str]:
    if isinstance(proof, Certificate):
        return [
            f"certificate: {proof.check_method.value}",
            *_indent(_derivation_lines(proof.derivation, u)),
        ]
    if isinstance(proof, ProofCertificate):
        return [
            (
                f"proof: {_count(proof.length, 'step')} (forward {len(proof.forward.steps)}, "
                f"backward {len(proof.backward.steps)})"
            ),
            f"{_INDENT}moves: {', '.join(proof.moves) or 'none'}",
            f"{_INDENT}backward moves: {', '.join(proof.backward_moves) or 'none'}",
            *_indent(_state_lines("start", proof.start, u)),
            *_indent(_state_lines("goal", proof.goal, u)),
            f"{_INDENT}forward:",
            *_indent(_proof_lines(proof.forward, u), 2),
            f"{_INDENT}backward:",
            *_indent(_proof_lines(proof.backward, u), 2),
        ]
    region = ", ".join(f"n{int(n)}" for n in sorted(proof.region, key=int)) or "none"
    lines = [
        (
            f"induction proof: over {proof.index}, step symbol {proof.step_symbol}, side "
            f"{proof.side.value}, region {region}, {_count(proof.length, 'step')}"
        ),
        *_indent(_state_lines("start", proof.start, u)),
        *_indent(_state_lines("goal", proof.goal, u)),
    ]
    for name, piece in (("base", proof.base), ("expose", proof.expose), ("step", proof.step)):
        lines += [f"{_INDENT}{name}:", *_indent(_proof_lines(piece, u), 2)]
    return lines


def _comparison_line(label: str, comparison: ComparisonResult) -> str:
    text = (
        f"{label}: {'matched' if comparison.matched else 'mismatch'} "
        f"({comparison.mode.value}, max deviation {comparison.max_abs_deviation:g}): "
        f"{_one_line(comparison.reason)}"
    )
    if comparison.recovered_lambda is not None:
        text += f", lambda {comparison.recovered_lambda}"
    return text


def _assumption_lines(decision: Decision | ProofOutcome) -> list[str]:
    lines = [f"assumptions: {len(decision.assumptions) or 'none'}"]
    for c in decision.assumptions:
        source = c.source.kind.value
        if c.source.port_ref is not None:
            source += f" {c.source.port_ref}"
        if c.source.node_id is not None:
            source += f" n{c.source.node_id}"
        lines.append(f"{_INDENT}{c.assumed} = {c.equal_to} ({source}, {c.outcome.value})")
    return lines


def _nf_lines(label: str, nf: NormalForm, u: bool) -> list[str]:
    outcome = nf.outcome
    return [
        f"{label}: normal form, {_count(len(nf.results), 'step')}, {outcome.stop_reason.value}",
        (
            f"{_INDENT}steps attempted {outcome.steps_attempted}, scalar accumulated "
            f"{_expr(outcome.scalar_accumulated)}, key {nf.key}"
        ),
        *_indent(_results_lines(nf.source, nf.results, u)),
        *_indent(_state_lines("reduced", nf.diagram, u)),
    ]


def _decision_lines(decision: Decision, u: bool) -> list[str]:
    lines = [
        f"decision: {decision.verdict.value} by {decision.method.value}",
        f"{_INDENT}reason: {decision.reason}",
        *([f"{_INDENT}why: {decision.why}"] if decision.why else []),
        f"{_INDENT}samples checked: {decision.samples_checked}",
        f"{_INDENT}parameters agree: {decision.parameters_agree}",
        *_indent(_assumption_lines(decision)),
    ]
    if decision.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {_assignment_text(decision.counterexample)}")
    if decision.witness is not None:
        w = decision.witness
        lines.append(
            f"{_INDENT}witness: {_assignment_text(w.assignment)} at index {w.index}: "
            f"left {w.left}, right {w.right}"
        )
    if decision.comparison is not None:
        lines.append(_INDENT + _comparison_line("comparison", decision.comparison))
    if decision.saturation is not None:
        lines += _indent(_report_lines(decision.saturation))
    for label, nf in (("left", decision.left_nf), ("right", decision.right_nf)):
        if nf is not None:
            lines += _indent(_nf_lines(label, nf, u))
    for index, certificate in enumerate(decision.certificates):
        lines += _indent([f"certificate {index}:", *_indent(_proof_lines(certificate, u))])
    if decision.induction is not None:
        if decision.induction_reversed:
            lines.append(f"{_INDENT}induction ran with the right side as its left side")
        lines += _indent(_induction_lines(decision.induction, u))
    return lines


def _report_lines(report: SaturationReport) -> list[str]:
    lines = [
        (
            f"saturation: {report.stop_reason.value}, {_count(report.iterations, 'iteration')}, "
            f"{report.enodes_added} e-node(s) added, {_count(report.merges, 'merge')}, "
            f"{_count(report.applications, 'application')}, {report.redundant} redundant, "
            f"{report.pruned} pruned, {len(report.failed)} failed"
        )
    ]
    for failed in report.failed:
        lines.append(
            f"{_INDENT}failed: {failed.rule_name} at e-node {failed.enode}: "
            f"{_one_line(failed.message)}"
        )
    return lines


def _induction_lines(result: InductionResult, u: bool) -> list[str]:
    ob = result.obligation
    lines = [
        f"induction: {result.verdict.value} over {result.index} from {result.base_value}",
        f"{_INDENT}reason: {result.reason}",
        f"{_INDENT}witness: {_assignment_text(result.witness)}",
        f"{_INDENT}step symbol: {ob.step_symbol}",
        f"{_INDENT}held symbolic: {', '.join(sorted(ob.held_symbolic)) or 'none'}",
    ]
    if result.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {result.index} = {result.counterexample}")
    if result.base is not None:
        lines.append(_INDENT + _comparison_line("base comparison", result.base))
    if result.comparison is not None:
        lines.append(_INDENT + _comparison_line("comparison", result.comparison))
    for tier in result.tiers:
        settled = "settled" if tier.settled else "declined"
        lines.append(f"{_INDENT}tier {tier.discharge.value}: {settled}: {_one_line(tier.reason)}")
        if tier.counterexample is not None:
            lines.append(f"{_INDENT * 2}counterexample: {result.index} = {tier.counterexample}")
        for index, comparison in enumerate(tier.comparisons):
            lines.append(_INDENT * 2 + _comparison_line(f"comparison {index}", comparison))
        for index, step in enumerate(tier.steps, 1):
            lines.append(_INDENT * 2 + _step_line(index, step))
    for label, diagram in (
        ("left at base", ob.left_at_base),
        ("right at base", ob.right_at_base),
        ("left at k", ob.left_at_k),
        ("right at k", ob.right_at_k),
        ("left at successor", ob.left_at_successor),
        ("right at successor", ob.right_at_successor),
    ):
        lines += _indent(_state_lines(label, diagram, u))
    if result.derivation is not None:
        lines += _indent(_derivation_lines(result.derivation, u))
    return lines


def _outcome_lines(outcome: ProofOutcome, u: bool) -> list[str]:
    lines = [
        f"proof outcome: {outcome.status.value}",
        f"{_INDENT}reason: {outcome.reason}",
        *([f"{_INDENT}why: {outcome.why}"] if outcome.why else []),
        *_indent(_assumption_lines(outcome)),
    ]
    if outcome.search is not None:
        s = outcome.search
        lines.append(
            f"{_INDENT}search: {s.status.value}, depth {s.depth}, {s.states} state(s), "
            f"{s.expanded} expanded, {s.applications} application(s), {s.pruned} pruned"
        )
    if outcome.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {_assignment_text(outcome.counterexample)}")
    if outcome.check is not None:
        lines += _indent(_check_lines(outcome.check, u))
    for piece in (outcome.certificate, outcome.induction):
        if piece is not None:
            lines += _indent(_proof_lines(piece, u))
    return lines


def _replay_lines(label: str, replay: object, u: bool) -> list[str]:
    """``<label>: reproduced|not reproduced: <reason>``, each step record, the replayed
    diagram, then each child replay, nested."""
    from archytaszx.semantics.certificate import ReplayResult

    if not isinstance(replay, ReplayResult):
        return [f"{label}: {replay!r}"]
    done = "reproduced" if replay.reproduced else "not reproduced"
    lines = [f"{label}: {done}: {_one_line(replay.reason)}"]
    for step in replay.steps:
        done = "reproduced" if step.reproduced else "not reproduced"
        lines.append(
            f"{_INDENT}step {step.index + 1} {step.rule_name}: {done}: {_one_line(step.reason)}"
        )
    lines += _indent(_state_lines("replayed", replay.diagram, u))
    for index, child in enumerate(replay.children):
        lines += _indent(_replay_lines(f"child {index}", child, u))
    return lines


def _check_lines(check: ProofCheck, u: bool) -> list[str]:
    lines = [
        f"proof check: {'verified' if check.verified else 'failed'}",
        f"{_INDENT}reason: {check.reason}",
        f"{_INDENT}meet isomorphic: {check.meet_isomorphic}",
        f"{_INDENT}samples checked: {check.samples_checked}",
    ]
    if check.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {_assignment_text(check.counterexample)}")
    if check.comparison is not None:
        lines.append(_INDENT + _comparison_line("comparison", check.comparison))
    for label, replay in (
        ("forward replay", check.forward_replay),
        ("backward replay", check.backward_replay),
    ):
        if replay is not None:
            lines += _indent(_replay_lines(label, replay, u))
    return lines


def _verification_lines(report: VerificationReport, u: bool) -> list[str]:
    lines = [
        f"verification: {'verified' if report.verified else 'failed'}, {report.check_method.value}",
        f"{_INDENT}reason: {report.reason}",
        f"{_INDENT}assignment: {_assignment_text(report.assignment)}",
        f"{_INDENT}mode: {report.mode.value}",
    ]
    if report.comparison is not None:
        lines.append(_INDENT + _comparison_line("comparison", report.comparison))
    for index, comparison in enumerate(report.child_comparisons):
        lines.append(_INDENT + _comparison_line(f"child {index}", comparison))
    return lines + _indent(_replay_lines("replay", report.replay, u))


def _argument_text(value: object) -> str:
    """A sheet-step argument: ports and wires as in the graph listing, containers in
    parentheses, anything else via :func:`_expr`."""
    if isinstance(value, PortRef):
        side = "out" if value.direction is Direction.OUTPUT else "in"
        return f"n{value.node_id}.{side}{value.index}"
    if isinstance(value, Wire):
        return f"{_argument_text(value.a)} -- {_argument_text(value.b)}"
    if isinstance(value, (tuple, list, frozenset, set)):
        texts = [_argument_text(v) for v in value]
        if isinstance(value, (frozenset, set)):
            texts.sort()
        return "(" + ", ".join(texts) + ")"
    return _expr(value)


def _sheet_lines(step: SheetStep, u: bool) -> list[str]:
    arguments = ", ".join(f"{k}={_argument_text(v)}" for k, v in step.arguments)
    return [
        f"sheet step: {step.operation}({arguments})",
        *_indent(_state_lines("before", step.before, u)),
        *_indent(_state_lines("after", step.after, u)),
    ]


def _sheet_check_lines(check: SheetCheck, u: bool) -> list[str]:
    lines = [
        f"sheet check: {'ok' if check.ok else 'failed'}: {check.reason}",
        (
            f"{_INDENT}replayed {check.replayed}, valid {check.valid}, oracle ok "
            f"{check.oracle_ok}, {check.samples_evaluated} sample(s) evaluated"
        ),
    ]
    if check.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {_assignment_text(check.counterexample)}")
    return lines + _indent(_sheet_lines(check.step, u))


def _round_trip_lines(report: RoundTripReport, u: bool) -> list[str]:
    lines = [
        f"round trip: {'ok' if report.ok else 'failed'}",
        f"{_INDENT}reason: {report.reason}",
        (
            f"{_INDENT}identical {report.identical}, family equal {report.family_equal}, "
            f"stripped ok {report.stripped_ok}, oracle ok {report.oracle_ok}, "
            f"{report.samples_evaluated} sample(s) evaluated"
        ),
    ]
    if report.counterexample is not None:
        lines.append(f"{_INDENT}counterexample: {_assignment_text(report.counterexample)}")
    return [
        *lines,
        *_indent(_state_lines("scalable", report.scalable, u)),
        *_indent(_state_lines("back", report.back, u)),
    ]


def _extraction_lines(extraction: Extraction, report: SaturationReport, u: bool) -> list[str]:
    lines = [
        *_report_lines(report),
        (
            f"extraction: e-class {extraction.eclass}, e-node {extraction.enode}, root e-node "
            f"{extraction.root}, cost {extraction.cost}, "
            f"{_count(len(extraction.results), 'step')}"
        ),
    ]
    for index, result in enumerate(extraction.results, 1):
        lines.append(f"{_INDENT}{_step_line(index, result.step)}")
        lines += _indent(_state_lines(f"state {index}", result.diagram, u))
    return lines + _state_lines("extracted", extraction.diagram, u)


def _error_lines(error: ErrorDetail, u: bool) -> list[str]:
    lines = [f"error in {error.command or 'input'}: {error.line}"]
    lines += [
        f"{_INDENT}{kind}: {message}"
        for kind, message in zip(error.error_types, error.messages, strict=False)
    ]
    if error.state is not None:
        lines += _indent(_state_lines("current", error.state, u))
    return lines


def _detail_lines(payload: object, u: bool) -> list[str]:
    """The detail of one payload, as lines."""
    if isinstance(payload, (Diagram, ScalableDiagram)):
        return _state_lines("state", payload, u)
    if isinstance(payload, (Text, _Checked)):
        return payload.text.splitlines()
    if isinstance(payload, State):
        return _detail_lines(payload.state, u)
    if isinstance(payload, RewriteResult):
        return [_step_line(None, payload.step), *_state_lines("result", payload.diagram, u)]
    if isinstance(payload, NormalForm):
        return _nf_lines("normalize", payload, u)
    if isinstance(payload, Derivation):
        return _derivation_lines(payload, u)
    if isinstance(payload, (Certificate, ProofCertificate, InductionProof)):
        return _proof_lines(payload, u)
    if isinstance(payload, Decision):
        return _decision_lines(payload, u)
    if isinstance(payload, ProofOutcome):
        return _outcome_lines(payload, u)
    if isinstance(payload, InductionResult):
        return _induction_lines(payload, u)
    if isinstance(payload, ProofCheck):
        return _check_lines(payload, u)
    if isinstance(payload, VerificationReport):
        return _verification_lines(payload, u)
    if isinstance(payload, SheetStep):
        return _sheet_lines(payload, u)
    if isinstance(payload, SheetCheck):
        return _sheet_check_lines(payload, u)
    if isinstance(payload, RoundTripReport):
        return _round_trip_lines(payload, u)
    if isinstance(payload, SaturationReport):
        return _report_lines(payload)
    if isinstance(payload, ComparisonResult):
        return [_comparison_line("comparison", payload)]
    if isinstance(payload, _Pair):
        return [
            f"{payload.title}:",
            *_indent(_state_lines("left", payload.left, u)),
            *_indent(_state_lines("right", payload.right, u)),
            *_indent(_detail_lines(payload.payload, u)),
        ]
    if isinstance(payload, ErrorDetail):
        return _error_lines(payload, u)
    if isinstance(payload, tuple):
        if (
            len(payload) == 2
            and isinstance(payload[0], Extraction)
            and isinstance(payload[1], SaturationReport)
        ):
            return _extraction_lines(payload[0], payload[1], u)
        return [line for item in payload for line in _detail_lines(item, u)]
    return [repr(payload)]


def detail_text(payload: object, *, unicode: bool = False) -> str:
    """The full payload with every diagram state as listing and Dirac side by side, each
    preceded by its header lines; ``detail: unavailable (<reason>)`` when it cannot be
    printed."""
    if not isinstance(unicode, bool):
        raise CommandGrammarError(f"unicode must be a bool, got {unicode!r}")
    try:
        return "\n".join(_detail_lines(payload, unicode))
    except Exception as exc:  # noqa: BLE001
        return f"detail: unavailable ({_failure_text(exc)})"
