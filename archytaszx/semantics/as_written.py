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

"""The sides of a comparison at the sizes their texts give.

A side's written values are its parameters that name a free symbol of it. :func:`written`
splits them into the symbols the two sides give different values and the shared ones,
:func:`at_differing` substitutes the first kind side by side, :func:`at_written` both kinds,
and :meth:`Written.clauses` states the second kind as a
:class:`~archytaszx.semantics.restrict.Restriction`. :func:`answer` runs a comparison again at
those sizes when its answer for the general forms does not settle them, by the runs of
:func:`tries`; :func:`decided` and :func:`proved` apply it to a decision and a proof search.
"""

from __future__ import annotations

import contextlib
import itertools
import re
from collections.abc import Callable, Collection, Mapping
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Generic, TypeVar

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim, DimensionError
from archytaszx.algebra.phase import PhaseError
from archytaszx.algebra.scalar import Scalar, ScalarError
from archytaszx.diagram.bangbox import BangBoxError, Mult, free_mult_symbols
from archytaszx.diagram.general import GeneralDiagram
from archytaszx.diagram.graph import Diagram, Node, Numeral, Port
from archytaszx.diagram.validate import _symbol_role
from archytaszx.semantics.restrict import (
    AFFINE,
    EQ,
    FINITE,
    MULTIPLICITY,
    SIDE,
    Clause,
    Restriction,
    _all_symbols,
    _fresh,
    apply_clause,
    excluded,
    parse_restriction,
    planned,
    subst_one,
    subst_pair,
    validate,
)

if TYPE_CHECKING:
    from archytaszx.diagram.general import Family
    from archytaszx.semantics.decide import Decision
    from archytaszx.semantics.prove import ProofOutcome

SMALL = 32
"""The copied nodes up to which the first run takes every written value."""
NODE_LIMIT = 256
LEG_LIMIT = 4096
"""The most copied nodes and legs of a pair run at every written value."""
INTERFACE_LIMIT = 20_000
"""The most copied nodes and legs of a pair whose interfaces are compared there."""

T = TypeVar("T")
Point = Mapping[str, object]
Claim = tuple[bool | None, Point | None]
"""Whether a result claims equality (None when open), and the point it differs at."""


@dataclass(frozen=True, slots=True)
class Written:
    """The written values of a pair: ``differing`` maps a symbol to its (left, right) values,
    ``shared`` a symbol to its one value, and ``loose`` holds the shared symbols that the other
    side leaves free."""

    differing: Mapping[str, tuple[int, int]]
    shared: Mapping[str, int]
    loose: frozenset[str]

    def text(self) -> str:
        """``left: d = 3, d1 = 2; right: d = 2, d1 = 3; both: n = 4``, or ``d = 2``."""
        both = ", ".join(f"{s} = {v}" for s, v in self.shared.items())
        if not self.differing:
            return both
        sides = [
            f"{name}: " + ", ".join(f"{s} = {v[k]}" for s, v in self.differing.items())
            for k, name in enumerate(("left", "right"))
        ]
        return "; ".join([*sides, *([f"both: {both}"] if both else [])])

    def clauses(self) -> Restriction:
        """The shared values as ``= v`` clauses."""
        return parse_restriction({s: f"= {v}" for s, v in self.shared.items()})

    @property
    def fixed(self) -> Mapping[str, int]:
        """The shared values of the symbols that no side leaves free."""
        return {s: v for s, v in self.shared.items() if s not in self.loose}

    def holds_at(self, point: Mapping[str, object]) -> bool:
        """Whether ``point`` has the fixed values."""
        return all(point.get(s) == v for s, v in self.fixed.items())


def _values(diagram: Diagram) -> dict[str, int]:
    free = _all_symbols(diagram)
    return {s: int(v) for s, v in sorted(diagram.parameters.items()) if s in free}


def _left_free(
    side: Diagram, pair: tuple[Diagram, Diagram], clauses: Collection[Clause]
) -> set[str]:
    """The free symbols of ``side`` with every count and dimension that ``clauses`` fix put in."""
    from archytaszx.semantics.decide import ClauseError

    if clauses:
        fixed = tuple(
            c for c in validate(Restriction(tuple(clauses)), *pair).clauses if c.form == EQ
        )
        try:
            side = subst_one(side, Restriction(fixed))
        except ClauseError:
            return set(_all_symbols(side)) - {c.symbol for c in fixed}
    return set(_all_symbols(side))


def written(
    left: Diagram, right: Diagram, given: Collection[str] = (), clauses: Collection[Clause] = ()
) -> Written:
    """The written values of ``left`` and ``right`` without those of the symbols ``given``, and
    without the shared ones of the symbols in ``clauses``; a symbol is loose when a side leaves it
    free under the clauses."""
    a, b = _values(left), _values(right)
    a, b = ({s: v for s, v in side.items() if s not in given} for side in (a, b))
    differing = {s: (a[s], b[s]) for s in a if s in b and a[s] != b[s]}
    shared = {s: v for s, v in sorted({**a, **b}.items()) if s not in differing}
    shared = {s: v for s, v in shared.items() if s not in {c.symbol for c in clauses}}
    pair = (left, right)
    free_l, free_r = (_left_free(side, pair, clauses if shared else ()) for side in pair)
    loose = frozenset(
        s for s in shared if (s not in a and s in free_l) or (s not in b and s in free_r)
    )
    return Written(differing, shared, loose)


def _at(diagram: Diagram, values: Mapping[str, int]) -> Diagram:
    clauses = parse_restriction({s: f"= {v}" for s, v in values.items()})
    return subst_one(diagram, validate(clauses, diagram, diagram))


def _expands(side: Diagram, name: str) -> bool:
    """Whether ``side`` with the value it binds ``name`` to put in has at most :data:`NODE_LIMIT`
    copied nodes and :data:`LEG_LIMIT` legs."""
    nodes, legs = _copies(side, {name: side.parameters[name]})
    return name not in free_mult_symbols(side) or (nodes <= NODE_LIMIT and legs <= LEG_LIMIT)


def _put_in(side: Diagram, name: str, other: Diagram) -> Diagram:
    """``side`` with the value it binds ``name`` to put in; where that does not :func:`_expands` or
    has no diagram, with ``name`` renamed."""
    from archytaszx.semantics.decide import ClauseError

    value = side.parameters[name]
    if _expands(side, name):
        with contextlib.suppress(ClauseError):
            return _at(side, {name: value})
    taken = {*_all_symbols(side, other), *side.parameters, *other.parameters}
    taken |= _index_names(side) | _index_names(other)
    new = _fresh(name, taken)
    out = apply_clause(side, Clause(name, MULTIPLICITY, AFFINE, fresh=new))
    out.bind_parameter(new, value)
    return out


def _outside(
    left: Diagram, right: Diagram, clauses: Collection[Clause], side: Diagram, name: str
) -> bool:
    """Whether a clause on ``name`` excludes the value ``side`` binds it to."""
    if all(c.symbol != name for c in clauses):
        return False
    plan = planned(Restriction(tuple(clauses)), left, right)
    return any(c.symbol == name and excluded(side, c) for c in plan.clauses)


def _node_as(node: Node, symbols: Mapping[str, sp.Symbol]) -> Node:
    """``node`` with each name of ``symbols`` read as that symbol in its legs and phase."""

    def port(p: Port) -> Port:
        expr = p.dim.to_sympy()
        held = {s: symbols[s.name] for s in expr.free_symbols if s.name in symbols}
        return Port(Dim.from_sympy(expr.xreplace(held))) if held else p

    phase = node.phase
    if phase is not None:
        own = phase.free_symbols | phase.dim.free_symbols
        phase = phase.substitute({n: s for n, s in symbols.items() if n in own})
    ins, outs = (tuple(port(p) for p in side) for side in (node.inputs, node.outputs))
    return replace(node, inputs=ins, outputs=outs, phase=phase)


def _with_symbols(diagram: Diagram, symbols: Mapping[str, sp.Symbol]) -> Diagram:
    """``diagram`` with each name of ``symbols`` read as that symbol in its phases, scalar, copy
    scalars, leg dimensions and cancelled divisors."""
    if not symbols:
        return diagram

    def read(expr: sp.Expr) -> sp.Expr:
        return expr.xreplace({s: symbols[s.name] for s in expr.free_symbols if s.name in symbols})

    scalars: dict[str | Scalar, int | sp.Expr | Scalar] = {n: Scalar(s) for n, s in symbols.items()}
    if isinstance(diagram, GeneralDiagram):
        family = diagram.family.map(
            lambda node: _node_as(node, symbols), lambda scalar: scalar.substitute(scalars)
        )
        out: Diagram = GeneralDiagram(family, diagram.scalar.substitute(scalars), {})
    else:
        out = diagram.substitute({name: Scalar(s) for name, s in symbols.items()})
        for node_id, node in sorted(diagram.nodes.items()):
            new = _node_as(node, symbols)
            if new.phase is not None and new.phase != node.phase:
                out.set_phase(node_id, new.phase)
            legs = ([p.dim for p in side] for side in (new.inputs, new.outputs))
            out.set_port_dims(node_id, *legs)
    out.set_parameters(diagram.parameters)
    out.set_source(diagram.source)
    out.set_written_roles(diagram.written_roles)

    out.set_divisors(
        (place, read(power), tuple((x, read(size)) for x, size in sizes))
        for place, power, sizes in diagram.divisors
    )
    return out


def _index_names(diagram: Diagram) -> set[str]:
    """The names of the copy indices of ``diagram``."""
    return {
        name
        for box in diagram.carrier.bang_boxes.values()
        for name in (box.index, box.pair_index, box.level, box.position)
        if name is not None
    }


def _uses(diagram: Diagram) -> dict[str, set[sp.Symbol]]:
    """The symbols of each name that ``diagram`` holds, and those of the dimensions and counts its
    text declares or reads."""
    from archytaszx.semantics.decide import _symbol_table

    makers: dict[str, Callable[[str], Dim | Mult]] = {
        "dimension": Dim.symbol,
        "multiplicity": Mult.symbol,
    }
    out = {name: set(symbols) for name, symbols in _symbol_table(diagram).items()}
    for name, role in diagram.written_roles:
        if role in makers:
            out.setdefault(name, set()).add(makers[role](name).to_sympy())
    return out


def joined(left: Diagram, right: Diagram) -> tuple[Diagram, Diagram]:
    """The pair with one symbol per name, which has the assumptions of every use on both sides.
    Names of copy indices stay, and so does a pair with a value that has no form under these
    assumptions."""
    uses = [_uses(side) for side in (left, right)]
    bound = _index_names(left) | _index_names(right)
    found: dict[str, sp.Symbol] = {}
    for name in sorted((uses[0].keys() | uses[1].keys()) - bound):
        both = uses[0].get(name, set()) | uses[1].get(name, set())
        if len(both) < 2:
            continue
        roles = {_symbol_role(s): s for s in both}
        for role in ("dimension", "multiplicity", "exponent"):
            if role in roles:
                found[name] = roles[role]
                break
        else:
            facts = {k: v for s in both for k, v in s.assumptions0.items()}
            if all(facts[k] == v for s in both for k, v in s.assumptions0.items()):
                found[name] = sp.Symbol(name, **facts)
    try:
        a, b = (
            _with_symbols(side, {n: s for n, s in found.items() if own.get(n, {s}) != {s}})
            for side, own in zip((left, right), uses, strict=True)
        )
    except (DimensionError, PhaseError, ScalarError):
        return left, right
    return a, b


def _set_text(symbol: sp.Symbol) -> tuple[str, str]:
    """What ``symbol`` stands for, and the numbers it ranges over."""
    kind = {"dimension": "a dimension", "multiplicity": "a count", "exponent": "an exponent"}
    role = _symbol_role(symbol)
    if role in kind:
        return kind[role], f"a whole number, {int(bool(symbol.is_positive))} or more"
    if symbol.is_integer:
        return "a whole number", "a whole number"
    return ("a real number", "a real number") if symbol.is_real else ("a number", "any number")


def readings(left: Diagram, right: Diagram) -> tuple[str, ...]:
    """One sentence per name that :func:`joined` reads as fewer numbers on one side than the
    text of that side alone says."""
    sides = ("left", "right")
    before = [_uses(side) for side in (left, right)]
    after = [_uses(side) for side in joined(left, right)]
    out = []
    for name in sorted(before[0].keys() & before[1].keys()):
        whole = [one[name] for one in after]
        if len(whole[0] | whole[1]) != 1:
            continue
        (symbol,) = whole[0]
        kind, numbers = _set_text(symbol)
        wider = [k for k in (0, 1) if all(_set_text(s)[1] != numbers for s in before[k][name])]
        if len(wider) == 1:
            (k,) = wider
            so = "" if kind == numbers else f"{numbers}, "
            out.append(f"{name} is {kind} on the {sides[1 - k]}, so {so}on both sides")
    return tuple(out)


def kept_apart(
    left: Diagram, right: Diagram, restriction: Restriction | None, names: bool = True
) -> tuple[Diagram, Diagram, Restriction | None]:
    """The pair with a symbol that one side binds and the other leaves free told apart: a value
    written as a number is put into its own side, and with ``names`` the value of a declared name
    is a clause on both, refused when the clauses exclude it. A clause that excludes a number whose
    symbol the other side does not have goes with it, and a large number stays under a name that a
    clause sets to it. The names left are :func:`joined`."""
    if not (isinstance(left, Diagram) and isinstance(right, Diagram)):
        return left, right, restriction
    sides = [left, right]
    clauses = list(restriction.clauses) if restriction is not None else []
    changed = False
    bound_names = [(i, s) for i, side in enumerate((left, right)) for s in sorted(side.parameters)]
    for k, name in bound_names:
        other = sides[1 - k]
        if name in other.parameters or name not in sides[k].parameters:
            continue
        value = sides[k].parameters[name]
        if name not in _all_symbols(other):
            if isinstance(value, Numeral) and _outside(left, right, clauses, sides[k], name):
                sides[k] = _put_in(sides[k], name, other)
                clauses = [c for c in clauses if c.symbol != name]
                changed = True
        elif isinstance(value, Numeral):
            same = any(c.symbol == name and c.form == EQ and c.c == value for c in clauses)
            if not same or _expands(sides[k], name):
                sides[k] = _put_in(sides[k], name, other)
        elif names and name in _all_symbols(sides[k]):
            validate(Restriction(tuple(clauses)), left, right)
            clauses = [c for c in clauses if c.symbol != name]
            clauses += parse_restriction({name: f"= {value}"}).clauses
            changed = True
    found = restriction
    if changed:
        found = Restriction(tuple(clauses)) if clauses else None
    return *joined(sides[0], sides[1]), found


def at_differing(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Each side with its own values of the differing symbols substituted."""
    if not sizes.differing:
        return left, right
    return (
        _at(left, {s: v[0] for s, v in sizes.differing.items()}),
        _at(right, {s: v[1] for s, v in sizes.differing.items()}),
    )


def at_written(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Each side with every written value substituted."""
    a, b = at_differing(left, right, sizes)
    free_a, free_b = _all_symbols(a), _all_symbols(b)
    return (
        _at(a, {s: v for s, v in sizes.shared.items() if s in free_a}),
        _at(b, {s: v for s, v in sizes.shared.items() if s in free_b}),
    )


def _apart(
    left: Diagram, right: Diagram, sizes: Written, clauses: Collection[Clause]
) -> str | None:
    """Why the interfaces differ at every written value under ``clauses``; None also under a
    side condition or a clause of finitely many values."""
    from archytaszx.semantics.decide import interface_reason

    pair = at_written(left, right, sizes)
    free = _all_symbols(*pair)
    held = tuple(c for c in clauses if c.symbol in free)
    if any(c.form in (SIDE, FINITE) for c in held):
        return None
    if held:
        pair = subst_pair(*pair, validate(Restriction(held), *pair))
    return interface_reason(*pair)


def bound(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Copies of both sides, their parameters set to the written values."""
    out = []
    for k, side in enumerate((left, right)):
        values = {**sizes.shared, **{s: v[k] for s, v in sizes.differing.items()}}
        free = _all_symbols(side)
        copy = side.copy()
        copy.set_parameters({s: v for s, v in values.items() if s in free})
        out.append(copy)
    return out[0], out[1]


def _copies(diagram: Diagram, values: Mapping[str, int]) -> tuple[int, int]:
    """The copied nodes and copied legs of ``diagram`` at ``values``, a count left open taken
    as 1."""
    if diagram.family is not None:
        return _general_copies(diagram.family, values)
    count: dict[object, int] = {}
    for key, box in diagram.bang_boxes.items():
        over = diagram.bang_boxes[box.pair_of] if box.pair_of is not None else box
        expr = over.multiplicity.to_sympy()
        expr = expr.subs({s: values[s.name] for s in expr.free_symbols if s.name in values})
        k = max(int(expr), 0) if expr.is_Integer else 1
        count[key] = k * (k - 1) // 2 if box.pair_of is not None else k
    nodes = 0
    for node in diagram.nodes:
        here = 1
        for key, box in diagram.bang_boxes.items():
            if node in box.node_scope:
                here *= count[key]
        nodes += here
    legs = sum(count[key] * len(box.port_scope) for key, box in diagram.bang_boxes.items())
    return nodes, legs


def _general_copies(family: Family, values: Mapping[str, int]) -> tuple[int, int]:
    """:func:`_copies` of a general form, counted up to the limits; 0 where counts stay open or
    are refused."""
    from archytaszx.diagram.links import copies

    try:
        at = family.given(values)
    except BangBoxError:
        return 0, 0
    if at.open:
        return 0, 0
    nodes = legs = 0
    for home in at.homes:
        for _ in itertools.islice(copies(at.range_of(home), {}), NODE_LIMIT + 1):
            nodes += 1
    for _, box in at.legs:
        for _ in itertools.islice(copies(at.range_of(box), {}), LEG_LIMIT + 1):
            legs += 1
    return nodes, legs


def _load(left: Diagram, right: Diagram, sizes: Written) -> tuple[int, int]:
    """The copied nodes and legs of both sides at ``sizes``."""
    each = [
        _copies(side, {**sizes.shared, **{s: v[k] for s, v in sizes.differing.items()}})
        for k, side in enumerate((left, right))
    ]
    return each[0][0] + each[1][0], each[0][1] + each[1][1]


def heavy(left: Diagram, right: Diagram, sizes: Written) -> str:
    """Which limit the pair is above at ``sizes``, or an empty text."""
    nodes, legs = _load(left, right, sizes)
    if nodes > NODE_LIMIT:
        return f"{nodes} copied nodes, above the limit of {NODE_LIMIT}"
    if legs > LEG_LIMIT:
        return f"{legs} copied legs, above the limit of {LEG_LIMIT}"
    return ""


def own_number(left: Diagram, right: Diagram, sizes: Written) -> bool:
    """Whether a symbol of one side alone stands for a number."""
    pairs = ((left, right), (right, left))
    return any(
        isinstance(side.parameters.get(s), Numeral) and s not in _all_symbols(other)
        for side, other in pairs
        for s in sizes.fixed
    )


def large_number(left: Diagram, right: Diagram, sizes: Written) -> bool:
    """Whether the pair is above a limit and has an :func:`own_number`."""
    return bool(heavy(left, right, sizes)) and own_number(left, right, sizes)


def tries(left: Diagram, right: Diagram, sizes: Written) -> tuple[Written, ...]:
    """The sizes to run at, in order: every written value; above :data:`SMALL` copied nodes
    first the dimensions with the shared counts open; no pair above a limit."""
    over = heavy(left, right, sizes)
    if not over and _load(left, right, sizes)[0] <= SMALL:
        return (sizes,)
    counts = free_mult_symbols(left) | free_mult_symbols(right)
    dims = {s: v for s, v in sizes.shared.items() if s not in counts}
    first = replace(sizes, shared=dims, loose=sizes.loose & set(dims))
    some = bool(dims) and len(dims) < len(sizes.shared) and not heavy(left, right, first)
    return (*((first,) if some else ()), *(() if over else (sizes,)))


@dataclass(frozen=True, slots=True)
class Answer(Generic[T]):
    """The run at written sizes: ``result`` at ``at`` (part of ``sizes`` when the counts stay
    open), None with ``failed`` saying why; ``equal`` is its claim, ``apart`` why the
    interfaces differ there."""

    sizes: Written
    at: Written
    result: T | None
    equal: bool | None
    apart: str | None
    failed: str = ""


Again = Callable[[Diagram, Diagram, Restriction | None, Written, str | None], T]


def _why(exc: Exception) -> str:
    """The message of ``exc`` on one line, in words for a value that is not a number."""
    text = " ".join(str(exc).split())
    if re.search(r"\b(zoo|nan)\b", text):
        return "a scalar or phase is undefined at these sizes"
    return text


def answer(
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    general: Claim,
    again: Again[T],
    claim: Callable[[T], Claim],
    errors: tuple[type[Exception], ...],
    given: Collection[str] = (),
    counts_open: bool = True,
) -> Answer[T] | None:
    """The first run ``again`` of :func:`tries` that settles the pair at its written sizes, else
    the last one; None when ``general`` answers for them. Without ``counts_open`` every run is
    at all of them."""
    clauses = restriction.clauses if restriction is not None else ()
    sizes = written(left, right, given, clauses)
    equal, point = general
    if not sizes.differing and (
        equal is True or not sizes.fixed or (equal is False and sizes.holds_at(point or {}))
    ):
        return None
    kept = tuple(c for c in clauses if c.symbol not in sizes.differing)
    small = sum(_load(left, right, sizes)) <= INTERFACE_LIMIT
    try:
        apart = _apart(left, right, sizes, kept) if small else None
    except errors as exc:
        return Answer(sizes, sizes, None, None, None, _why(exc))
    elsewhere = not sizes.differing and equal is False and point is None and apart is not None
    if elsewhere and not large_number(left, right, sizes):
        return None
    found = Answer[T](sizes, sizes, None, None, apart, heavy(left, right, sizes))
    runs = (sizes,) if apart is not None else tries(left, right, sizes)
    for at in runs if counts_open else [at for at in runs if at is sizes]:
        clause = Restriction((*kept, *at.clauses().clauses))
        try:
            result = again(
                *at_differing(left, right, sizes), None if clause.empty else clause, at, apart
            )
        except errors as exc:
            found = Answer(sizes, at, None, None, apart, _why(exc))
            continue
        said, where = claim(result)
        if said is False and at is not sizes and not sizes.holds_at({**at.shared, **(where or {})}):
            continue
        found = Answer(sizes, at, result, said, apart)
        if said is not None:
            break
    return found


def _errors() -> tuple[type[Exception], ...]:
    """The errors of a run that leave its pair undecided."""
    from archytaszx.algebra.dimension import DimensionError
    from archytaszx.algebra.phase import PhaseError
    from archytaszx.algebra.scalar import ScalarError
    from archytaszx.diagram.generators import GeneratorError
    from archytaszx.diagram.graph import GraphError
    from archytaszx.diagram.mixed import MixedError
    from archytaszx.rewrite.rule import RewriteError
    from archytaszx.semantics.certificate import CertificateError
    from archytaszx.semantics.check import CheckError
    from archytaszx.semantics.contract_numeric import ContractError
    from archytaszx.semantics.contract_symbolic import SymbolicContractionError
    from archytaszx.semantics.decide import DecideError
    from archytaszx.semantics.denote import DenoteError
    from archytaszx.semantics.induction import InductionError
    from archytaszx.semantics.prove import ProveError

    return (
        BangBoxError,
        CertificateError,
        CheckError,
        ContractError,
        DecideError,
        DenoteError,
        DimensionError,
        GeneratorError,
        GraphError,
        InductionError,
        MixedError,
        PhaseError,
        ProveError,
        RewriteError,
        ScalarError,
        SymbolicContractionError,
    )


def decision_claim(decision: Decision) -> Claim:
    """The claim of a decision."""
    if decision.claims_equal:
        return True, None
    point: Point | None = decision.counterexample_original or decision.counterexample
    induced = decision.induction
    if point is None and induced is not None and induced.counterexample is not None:
        point = {**dict(induced.witness), induced.index: induced.counterexample}
    return (False if decision.claims_unequal else None), point


def searchable(decision: Decision) -> bool:
    """Whether a search may settle what ``decision`` says: an open verdict, or one by the
    interfaces, the oracle or normal forms."""
    from archytaszx.semantics.decide import DecisionMethod as By

    method = decision.inner_method or decision.method
    known = decision.claims_equal or decision.claims_unequal
    return not known or method in (By.INTERFACE, By.ORACLE_COUNTEREXAMPLE, By.NORMAL_FORM)


def proof_claim(outcome: ProofOutcome) -> Claim:
    """The claim of a proof search."""
    from archytaszx.semantics.prove import ProofStatus

    if outcome.proved:
        return True, None
    point = outcome.counterexample_original or outcome.counterexample
    return (False if outcome.status is ProofStatus.REFUTED else None), point


def decided(
    left: Diagram,
    right: Diagram,
    restriction: Restriction | None,
    general: Decision,
    again: Callable[[Diagram, Diagram, Restriction | None], Decision],
) -> Decision:
    """``general``, or the decision of ``again`` at the written sizes with ``general`` as its
    :attr:`~archytaszx.semantics.decide.Decision.general`."""
    from archytaszx.semantics.decide import Decision, DecisionMethod, EqualityVerdict
    from archytaszx.semantics.undecided import Asked

    found = answer(
        left,
        right,
        restriction,
        decision_claim(general),
        lambda a, b, at, _sizes, _apart: again(a, b, at),
        decision_claim,
        _errors(),
    )
    if found is None:
        return general
    text = found.sizes.text()
    if found.equal and found.sizes.loose:
        return replace(general, reason=f"{general.reason}; at {text}: equal")
    if found.result is not None and found.equal is not None:
        reason = f"as written ({text}): {found.result.reason}"
        return replace(found.result, reason=reason, general=general, written=found.sizes)
    why = found.failed or (found.result.reason if found.result is not None else "no run")
    return Decision(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        f"as written ({text}): not decided: {why}",
        general=general,
        written=found.sizes,
        stops=() if found.result is None else found.result.stops,
        asked=Asked(left, right, restriction),
    )


def proved(
    start: Diagram,
    goal: Diagram,
    restriction: Restriction | None,
    general: ProofOutcome,
    again: Callable[[Diagram, Diagram, Restriction | None], ProofOutcome],
) -> ProofOutcome:
    """``general``, or the outcome of ``again`` at the written sizes with ``general`` as its
    :attr:`~archytaszx.semantics.prove.ProofOutcome.general`."""
    from archytaszx.semantics.prove import ProofOutcome, ProofStatus
    from archytaszx.semantics.undecided import Asked

    found = answer(
        start,
        goal,
        restriction,
        proof_claim(general),
        lambda a, b, at, _sizes, _apart: again(a, b, at),
        proof_claim,
        _errors(),
    )
    if found is None:
        return general
    text = found.sizes.text()
    if found.equal and found.sizes.loose:
        return replace(general, reason=f"{general.reason}; at {text}: equal")
    if found.result is not None and found.equal is not None:
        reason = f"as written ({text}): {found.result.reason}"
        return replace(found.result, reason=reason, general=general, written=found.sizes)
    why = found.failed or (found.result.reason if found.result is not None else "no run")
    return ProofOutcome(
        ProofStatus.NOT_FOUND,
        f"as written ({text}): not decided: {why}",
        general=general,
        written=found.sizes,
        asked=Asked(start, goal, restriction),
    )
