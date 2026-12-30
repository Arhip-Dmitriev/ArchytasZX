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

"""What an undecided comparison is about, in a few sentences.

:func:`of_decision` and :func:`of_proof` name the class of the pair, whether a complete method
for the class exists, is in this program and which limit stopped it, and what to fix to reach
such a class. The classes are the pairs of one fixed size, the families of bounded width
(:mod:`~archytaszx.semantics.bounded_width`), the grids, the other families over counts, and
the pairs with symbolic dimensions.
"""

from __future__ import annotations

import contextlib
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import INDEX
from archytaszx.diagram.graph import BangBoxId, Diagram
from archytaszx.diagram.mixed import double, is_pure

if TYPE_CHECKING:
    from archytaszx.semantics.as_written import Written
    from archytaszx.semantics.decide import Decision
    from archytaszx.semantics.prove import ProofOutcome
    from archytaszx.semantics.restrict import Restriction

FAULT = (
    "Two checks of the program contradict each other on this pair. That is a fault of the "
    "program, and nothing is claimed about the pair."
)
GRID = (
    "The pair holds a grid (a chain of chains linked copy by copy). No method can decide all "
    "such pairs, even at a fixed dimension, as they express the tilings of a rectangle by square "
    "tiles; this pair may still have a proof."
)
COUNTERS = (
    "No method can decide all families over one count and every dimension whose copies are linked "
    "by three or more wires, as they express the runs of machines with two counters; this pair may "
    "still have a proof."
)
CHANNELS = (
    "The sides are equal as channels. At the sizes where neither side has a discard they are "
    "compared as diagrams, global phase included, and that comparison is not settled."
)
SEARCH = (
    "prove looks for one chain of rewrites within its limits, so finding none says nothing "
    "about equality."
)
_TRIED = range(66)
_WIRE_NOTE = re.compile(r"bounded width: one wire of (?:symbolic )?dimension[^:]*: (.*?)(?:; |$)")
_PATTERN_NOTE = re.compile(r"bounded width: patterns of equal legs: (.*?)(?:; |$)")
_AFFINE_NOTE = re.compile(r"bounded width: integer maps of labels: (.*?)(?:; |$)")
_WIDTH_NOTE = re.compile(r"bounded width: (cuts of .*?)(?:; |$)")


@dataclass(frozen=True, slots=True)
class Asked:
    """The pair a comparison was about and its restriction, or the sentences themselves."""

    left: Diagram
    right: Diagram
    restriction: Restriction | None = None
    said: str = ""


@dataclass(frozen=True, slots=True)
class Limit:
    """What stopped one method of a comparison, as the method states it."""

    method: str
    cause: str


@dataclass(frozen=True, slots=True)
class _Ran:
    """The rungs' stop codes of a comparison, its reason text and what stopped each method."""

    stops: Mapping[str, str]
    text: str
    search: bool = False
    limits: tuple[Limit, ...] = ()


def of_decision(decision: Decision) -> str:
    """The sentences for ``decision``, empty when it is settled or holds no pair."""
    from archytaszx.semantics.decide import EqualityVerdict

    if decision.verdict is not EqualityVerdict.UNKNOWN or decision.asked is None:
        return ""
    if decision.asked.said:
        return decision.asked.said
    stops = dict(decision.stops)
    if "value_check" in stops or stops.get("bounded_width") == "recheck_failed":
        return FAULT
    ran = _Ran(stops, decision.reason, limits=decision.limits)
    return _sentences(decision.asked, decision.written, ran)


def of_proof(outcome: ProofOutcome) -> str:
    """The sentences for ``outcome``, empty when it is settled or holds no pair."""
    from archytaszx.semantics.prove import ProofStatus

    if outcome.status is ProofStatus.CHECK_FAILED and outcome.check is None:
        return FAULT
    if outcome.status is not ProofStatus.NOT_FOUND or outcome.asked is None:
        return ""
    if outcome.asked.said:
        return outcome.asked.said
    if outcome.counterexample is not None:
        return (
            "The sides differ numerically at the counterexample; no Lean refutation of it could "
            "be built. decide compares the pair by its other methods."
        )
    if outcome.decision is not None and outcome.decision.claims_unequal:
        return "decide finds the sides unequal; this run was told not to refute."
    said = _sentences(outcome.asked, outcome.written, _Ran({}, "", True))
    return f"{SEARCH} {said}"


def general_boxes(
    pair: tuple[Diagram, Diagram], *, searched: bool = False, stopped: Sequence[str] = ()
) -> Asked:
    """The asked pair of a comparison that a general box with open counts stops; ``searched``
    when its rules were tried, ``stopped`` the sizes at which that search was cut off."""
    from archytaszx.semantics.box_scalars import ScalarMatchError, match_scalars
    from archytaszx.semantics.kernel import KernelError, uncovered, unscaled

    names = _and(sorted({n for d in pair if d.family is not None for n in d.family.open}))
    text = f"The pair holds a general box over {names};"
    bare, doubled = pair, all(d.family is not None for d in pair)
    if doubled:
        with contextlib.suppress(KernelError, ScalarMatchError):
            match_scalars(*pair)
            bare = (unscaled(pair[0]), unscaled(pair[1]))
    found = dict.fromkeys(part for d in bare if (part := uncovered(d)) is not None)
    parts = tuple(part for part in found if not (doubled and part == "a discard"))
    if not searched:
        text += " this command compares such pairs at given values only."
    elif parts:
        text += f" the rules for every value do not cover {_and(parts)} next to such a box."
    elif stopped:
        text += f" the search for a proof for every value was cut off at {_and(stopped)}."
    else:
        text += (
            " the rules for every value (each copy alone, matched copies, fusion, induction and "
            "recursion over a count) give no proof, which says nothing about equality."
        )
    said = f"{text} With {names} fixed, the boxes are expanded and that size is compared."
    return Asked(*pair, said=said)


# -- the pair -------------------------------------------------------------------------------


def _sentences(asked: Asked, written: Written | None, ran: _Ran) -> str:
    from archytaszx.semantics.as_written import at_written
    from archytaszx.semantics.boundary import DOMAIN_ERRORS
    from archytaszx.semantics.decide import DecideError

    try:
        if written is not None:
            left, right = at_written(asked.left, asked.right, written)
            asked = Asked(left, right, _kept(asked.restriction, left, right))
        if asked.left.family is not None or asked.right.family is not None:
            return general_boxes((asked.left, asked.right)).said
        pair = _Pair.of(asked)
        return f"{_classified(pair, ran)}{_stopped(pair, ran, written is not None)}"
    except (DecideError, *DOMAIN_ERRORS) as exc:  # type: ignore[misc]
        return f"The class of the pair could not be read: {type(exc).__name__}: {exc}."


def _kept(restriction: Restriction | None, *diagrams: Diagram) -> Restriction | None:
    """The clauses of ``restriction`` over the free symbols of ``diagrams``."""
    from archytaszx.semantics.restrict import Restriction, _all_symbols

    if restriction is None:
        return None
    free = _all_symbols(*diagrams)
    return Restriction(tuple(c for c in restriction.clauses if c.symbol in free))


@dataclass(frozen=True, slots=True)
class _Pair:
    """An asked pair with its restriction substituted, its open dimensions, counts and other
    symbols by the names it was asked with."""

    asked: Asked
    left: Diagram
    right: Diagram
    dims: tuple[str, ...]
    counts: tuple[str, ...]
    others: tuple[str, ...]

    @classmethod
    def of(cls, asked: Asked) -> _Pair:
        """``asked`` read."""
        from archytaszx.diagram.bangbox import index_symbols
        from archytaszx.semantics.decide import _family, _free_symbols
        from archytaszx.semantics.restrict import EQ, subst_pair, validate

        left, right = _family(asked.left), _family(asked.right)
        fixed: set[str] = set()
        view = (left, right) if is_pure(left) and is_pure(right) else (double(left), double(right))
        if asked.restriction is not None and not asked.restriction.empty:
            clauses = validate(asked.restriction, left, right)
            if clauses.finite:
                clauses = clauses.instance_at({c.symbol: c.values[0] for c in clauses.finite})
            fixed = {c.symbol for c in clauses.clauses if c.form == EQ}
            view = subst_pair(*view, clauses)
        one, two = _free_symbols(left), _free_symbols(right)
        counts = one[1] | two[1]
        dims = (one[0] | two[0]) - counts
        others = (one[2] | two[2]) - counts - dims
        bound = index_symbols(left) | index_symbols(right)
        names = (tuple(sorted(found - fixed - bound)) for found in (dims, counts, others))
        return cls(Asked(left, right, asked.restriction), *view, *names)

    def at(self, names: Iterable[str]) -> tuple[str, _Pair] | None:
        """The pair with ``names`` at their least allowed values, and those values in words;
        None when one has no small value."""
        from archytaszx.semantics.decide import dimension_floors
        from archytaszx.semantics.restrict import Restriction, parse_restriction

        given = () if self.asked.restriction is None else self.asked.restriction.clauses
        floors = dimension_floors(self.asked.left, self.asked.right)
        names = tuple(names)
        values: dict[str, int] = {}
        for name in names:
            own = [c for c in given if c.symbol == name]
            low = max(2, floors.get(name, 1))
            tried = (v for v in _TRIED if v >= low and all(c.contains(v) for c in own))
            found = next(tried, None)
            if found is None:
                return None
            values[name] = found
        fixed = parse_restriction({name: f"= {v}" for name, v in values.items()})
        rest = tuple(c for c in given if c.symbol not in values)
        pair = Asked(self.asked.left, self.asked.right, Restriction((*rest, *fixed.clauses)))
        return ", ".join(f"{name} = {v}" for name, v in values.items()), _Pair.of(pair)


# -- the classes ----------------------------------------------------------------------------


def _classified(pair: _Pair, ran: _Ran) -> str:
    if _is_grid(pair.left) or _is_grid(pair.right):
        return f"{GRID} {_advice(pair)}"
    if pair.dims:
        if len(pair.dims) == len(pair.counts) == 1:
            return _open_dimension(pair, ran)
        over = _and((*pair.dims, *pair.counts))
        text = (
            f"The pair is about every {over}, and for symbolic dimensions the program has no "
            "complete method."
        )
        return f"{text}{_real_shift(pair)} {_advice(pair)}"
    if not pair.counts:
        return _finite(pair, ran)
    if len(pair.counts) > 1:
        return (
            f"The pair is a family over the counts {_and(pair.counts)}; the program's complete "
            f"method covers one count. {_advice(pair)}"
        )
    return _one_count(pair, ran)


def _stopped(pair: _Pair, ran: _Ran, written: bool) -> str:
    """One sentence per method that a pair with boxes stopped; else empty."""
    if not (pair.left.bang_boxes or pair.right.bang_boxes) or not ran.limits:
        return ""
    alone = len(pair.counts) == 1 and not pair.dims
    said = [x for x in ran.limits if not (alone and x.method == "bounded width")]
    changes = [
        text
        for text, made in (
            ("each discard doubled", "doubled" in ran.stops),
            ("phase tables rewritten", "rewrite" in ran.stops),
            ("the written sizes put in", written),
        )
        if made
    ]
    where = f", with node and box numbers after {_and(changes)}" if changes else ""
    causes = "".join(f" {x.method.capitalize()}: {x.cause}." for x in said)
    return f" What stopped each method{where}:{causes}" if said else ""


def _real_shift(pair: _Pair) -> str:
    """What an integer parameter would add when an unboxed X(1 -> 1) over D has the phase
    ``c k / D``, ``c`` reading a real parameter; else empty."""
    for d in (pair.left, pair.right):
        boxed = {n for box in d.bang_boxes.values() for n in box.node_scope}
        for node_id, node in sorted(d.nodes.items()):
            if node.generator_type.name != "X" or node_id in boxed or node.phase is None:
                continue
            rule = getattr(node.phase, "rule", None)
            if rule is None:
                continue
            amount = sp.simplify(rule.to_sympy_turns() * node.phase.dim.to_sympy() / INDEX)
            names = sorted({s.name for s in amount.free_symbols} & set(pair.others))
            if names and INDEX not in amount.free_symbols and not amount.is_integer:
                kind = "is a real parameter" if len(names) == 1 else "are real parameters"
                return (
                    " The phase of the X spider is a shift of its register only at integer values "
                    f"of {_and(names)}, which {kind} here (count declares an integer)."
                )
    return ""


def _finite(pair: _Pair, ran: _Ran) -> str:
    where = f", for every value of {_and(pair.others)}" if pair.others else ""
    text = (
        f"The pair has one fixed size{where}: comparing all entries exactly is a complete method "
        "when its scalars are algebraic numbers and its phases rational or linear in the symbols."
    )
    if ran.search:
        return text
    oracle = ran.stops.get("oracle")
    if oracle in ("none_evaluated", "refused"):
        return f"{text} The program did not carry it through: the reason gives the refused size."
    if oracle == "no_mismatch":
        tried = " at the values tried" if pair.others else ""
        return (
            f"{text} The program found no difference in floating point{tried}, and its exact "
            "methods did not settle the pair."
        )
    return f"{text} The program's exact methods did not settle the pair."


def _open_dimension(pair: _Pair, ran: _Ran) -> str:
    from archytaszx.semantics import affine_width as aw
    from archytaszx.semantics import open_width as ow
    from archytaszx.semantics import pattern_width as pw
    from archytaszx.semantics.bounded_width import Outside, OverLimit

    (dim,), (count,) = pair.dims, pair.counts
    text = f"The pair is a family over the count {count} at every dimension {dim}"
    classes: tuple[tuple[Callable[[Diagram, Diagram], object], str, str, re.Pattern[str]], ...] = (
        (
            ow.line,
            f"one wire of dimension {dim} through Fourier boxes and spiders with phases at "
            + "named labels",
            " on one wire",
            _WIRE_NOTE,
        ),
        (
            pw.patterns,
            "chains of Z, W, T and Ti nodes alone",
            " whose nodes treat all labels alike but the named ones",
            _PATTERN_NOTE,
        ),
        (
            aw.affine,
            "copies of Z and X spiders and Fourier boxes that map labels by an integer matrix",
            " whose copies are integer maps of the labels",
            _AFFINE_NOTE,
        ),
    )
    outside = []
    for read, only, shape, noted in classes:
        try:
            read(pair.left, pair.right)
        except Outside as exc:
            outside.append(f"{only} ({exc})")
            continue
        except OverLimit as exc:
            return f"{text}{shape}; a limit stopped the program's method: {exc}. {_advice(pair)}"
        text = f"{text}{shape}, and the program has a method for this class"
        note = noted.search(ran.text)
        if note is None:
            return f"{text}{'.' if ran.search else '; it did not run in this comparison.'}"
        return f"{text}, which did not settle it: {note[1]}. {_advice(pair)}"
    linked = max(len(box.links) for d in (pair.left, pair.right) for box in d.bang_boxes.values())
    limit = f" {COUNTERS}" if linked >= 3 else ""
    return (
        f"{text}, and for symbolic dimensions the program has a method only for {outside[0]}, for "
        f"{outside[1]} and for {outside[2]}.{limit} {_advice(pair)}"
    )


def _one_count(pair: _Pair, ran: _Ran) -> str:
    from archytaszx.semantics import bounded_width as bw

    (count,) = pair.counts
    fam = bw.family(pair.left, pair.right)
    if isinstance(fam, bw.Outside):
        text = (
            f"The pair is a family over the count {count} at fixed dimensions, outside the class "
            f"for which the program has a complete method (bounded width): {fam}."
        )
        if "laid out alike" in str(fam):
            text += " Writing both sides with their open legs in the same groups may bring it in."
        return f"{text} {_advice(pair)}"
    text = (
        f"The pair is a family over the count {count} whose copies are linked with bounded "
        f"width (cuts of dimension {fam.left.width} and {fam.right.width})."
    )
    over = fam.over()
    if over is not None:
        known = "A complete method for this class is in the program"
        return f"{text} {known}; a limit stopped it: {over}. {_advice(pair)}"
    if ran.search:
        return f"{text} decide has a complete method for this class."
    code = ran.stops.get("bounded_width")
    note = _WIDTH_NOTE.search(ran.text)
    said = f": {note[1]}" if note else ""
    if code == "over_limit":
        return f"{text} The complete method for this class met a limit{said}. {_advice(pair)}"
    if code == "not_allowed":
        return (
            f"{text} The complete method for this class found a difference only at values that "
            f"the symbols do not allow{said}."
        )
    if code == "error":
        return f"{text} The complete method for this class failed on it{said}."
    return f"{text} The complete method for this class did not run in this comparison."


def _advice(pair: _Pair) -> str:
    """The least set of symbols to fix that brings ``pair`` into a class with a complete
    method, with values at which it is there."""
    from archytaszx.semantics import bounded_width as bw

    for kept in pair.counts:
        fixed = (*pair.dims, *(c for c in pair.counts if c != kept))
        found = pair.at(fixed) if fixed else None
        if found is None:
            continue
        fam = bw.family(found[1].left, found[1].right)
        if isinstance(fam, bw.Family) and fam.over() is None:
            return (
                f"With {_and(fixed)} fixed, for example {found[0]}, the program has a complete "
                f"method for every {kept}."
            )
    sizes = (*pair.dims, *pair.counts)
    found = pair.at(sizes)
    example = "" if found is None else f", for example {found[0]}"
    return f"With {_and(sizes)} fixed{example}, the pair is finite and its entries can be compared."


def _is_grid(diagram: Diagram) -> bool:
    """Whether a box linked in a chain lies in a box whose links join the copies of its nodes,
    both of symbolic count."""
    boxes = diagram.bang_boxes

    def above(box_id: BangBoxId) -> Iterable[BangBoxId]:
        parent = boxes[box_id].parent
        while parent is not None:
            yield parent
            parent = boxes[parent].parent

    return any(
        box.links
        and box.multiplicity.free_symbols
        and any(
            boxes[outer].multiplicity.free_symbols
            and any(p.node_id in box.node_scope for link in boxes[outer].links for p in link)
            for outer in above(box_id)
        )
        for box_id, box in boxes.items()
    )


# -- words ----------------------------------------------------------------------------------


def _and(names: Iterable[str]) -> str:
    """``a``, ``a and b`` or ``a, b and c``."""
    *first, last = names
    return f"{', '.join(first)} and {last}" if first else last
