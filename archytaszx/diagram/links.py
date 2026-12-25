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

"""Families of ports and wires over index ranges, and the check that every port copy has
exactly one partner.

A :class:`Range` lists index names, each an integer or a word, and a guard. A :class:`Wires` is
one ``link`` (two ends), or one ``inputs`` / ``outputs`` item: its own names, a guard, and per
end a port with one term per index of the port.

:func:`member` turns "the copy ``u`` of a port is an end of these wires" into a condition
without quantifiers, by solving the end terms for the names. :func:`fits` asks four questions
per port: an end outside the range, two wires of one family on one copy, two families on one
copy, a copy no family meets. Every answer holds for all values of the counts.
"""

from __future__ import annotations

import itertools
from collections.abc import Hashable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Generic, Literal, TypeAlias, TypeVar

from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Lin,
    Point,
    Quot,
    RangeError,
    Read,
    Step,
    Term,
    Values,
    Word,
    at_most,
    both,
    conjuncts,
    equal,
    holds,
    names_of,
    negated,
    num,
    positions,
    quotient,
    satisfiable,
    show,
    show_cond,
    subst,
    subst_cond,
    subst_term,
    term_value,
    value,
    var,
    well_formed,
)

P = TypeVar("P", bound=Hashable)

Tuple: TypeAlias = tuple[int | tuple[int, ...], ...]
"""The index values of one copy."""


class LinkError(Exception):
    """A family of wires that leaves some port copy without exactly one partner, or that the
    check does not cover."""


@dataclass(frozen=True, slots=True)
class Range:
    """Index names in order, each :func:`~archytaszx.diagram.ranges.var` or a bare word, and the
    guard over them."""

    vars: tuple[Term, ...] = ()
    guard: Cond = TRUE

    @property
    def names(self) -> tuple[str, ...]:
        """The index names."""
        return tuple(_name_of(v) for v in self.vars)

    def bind(self, terms: Sequence[Term]) -> dict[str, Term]:
        """Each index name with its term."""
        if len(terms) != len(self.vars):
            raise RangeError(f"{len(self.vars)} index terms expected, got {len(terms)}")
        return dict(zip(self.names, terms, strict=True))

    def at(self, terms: Sequence[Term]) -> Cond:
        """``terms`` lie in the range: the guard, and per word its length, base and digits."""
        values = self.bind(terms)
        parts = []
        for v, term in zip(self.vars, terms, strict=True):
            if isinstance(v, Word):
                if not isinstance(term, Word):
                    raise RangeError(f"the index {v.name} is a word")
                base = subst(v.base, values)
                parts += [equal(term.length, subst(v.size, values)), well_formed(term, base)]
                if term.name:
                    parts.append(equal(term.base, base))
            elif isinstance(term, Word):
                raise RangeError(f"the index {_name_of(v)} is a number")
        return both(*parts, subst_cond(self.guard, values))

    def renamed(self, suffix: str) -> tuple[Term, ...]:
        """The index names with ``suffix`` added, as terms."""
        values: dict[str, Term] = {}
        for v in self.vars:
            name = _name_of(v)
            if isinstance(v, Word):
                values[name] = Word(name + suffix, subst(v.size, values), subst(v.base, values))
            else:
                values[name] = var(name + suffix)
        return tuple(values.values())

    def given(self, values: Values) -> Range:
        """This range with counts replaced."""
        return Range(
            tuple(subst_term(v, values) for v in self.vars), subst_cond(self.guard, values)
        )


def _name_of(v: Term) -> str:
    name = v.name
    assert name is not None
    return name


End: TypeAlias = tuple[P, tuple[Term, ...]]


@dataclass(frozen=True, slots=True)
class Wires(Generic[P]):
    """One family: a ``link`` joining its two ends, or a boundary block listing its ends copy by
    copy; ``text`` is the statement as written."""

    kind: Literal["link", "inputs", "outputs"]
    range: Range
    ends: tuple[End[P], ...]
    text: str = field(default="", compare=False)

    def given(self, values: Values) -> Wires[P]:
        """This family with counts replaced."""
        ends = tuple((p, tuple(subst_term(t, values) for t in terms)) for p, terms in self.ends)
        return Wires(self.kind, self.range.given(values), ends, self.text)


# -- the inverse of one end --------------------------------------------------------------------


class _Inverse:
    """The names of a family as terms of the tuple ``u`` of one end."""

    def __init__(self, wires: Wires[P], end: int, u: Sequence[Term]) -> None:
        self.wires, self.u = wires, tuple(u)
        self.terms = wires.ends[end][1]
        self.words = {v.name: v for v in wires.range.vars if isinstance(v, Word)}
        self.open = set(wires.range.names)
        self.sol: dict[str, Term] = {}
        self.conds: list[Cond] = []

    def solved(self, item: Term | Cond) -> bool:
        return not names_of(item) & self.open

    def give(self, name: str, term: Term) -> None:
        self.sol[name] = term
        self.open.discard(name)

    def equations(self) -> Iterator[tuple[Lin, Lin]]:
        """``(term, value)``: term over the names, value over ``u``."""
        for term, u in zip(self.terms, self.u, strict=True):
            if isinstance(term, Lin) and isinstance(u, Lin):
                yield term, u
            elif isinstance(term, Word) and isinstance(u, Word):
                yield term.length, u.length
            else:
                raise RangeError("a word index meets a number")
        for part in conjuncts(self.wires.range.guard):
            if part.kind == "eq":
                yield part.term, num(0)
        for name, word in self.words.items():
            got = self.sol.get(name)
            if isinstance(got, Word):
                yield word.size, got.length

    def number(self, term: Lin, given: Lin) -> bool:
        """Solve ``term == given`` for its one unsolved name; whether that worked."""
        left = [
            (a, c)
            for a, c in term.coeffs
            if (a in self.open if isinstance(a, str) else not self.solved(Lin(0, ((a, 1),))))
        ]
        if len(left) != 1:
            return False
        name, c = left[0]
        if not isinstance(name, str) or name in self.words:
            return False
        rest = subst(term - Lin(0, ((name, c),)), self.sol)
        whole = (given - rest) * (1 if c > 0 else -1)
        if abs(c) > 1:
            self.conds.append(equal(quotient(whole, abs(c), True), num(0)))
            whole = quotient(whole, abs(c), False)
        self.give(name, whole)
        return True

    def digit_of(self, word: Word, at: Lin) -> Lin | None:
        """A candidate for the digit ``word[at]``: a read of the same base position, steps that
        write aside, in another end term or a guard equality."""
        wanted = _base_position(word, at)
        for term, given in self.equations():
            for atom, c in term.coeffs:
                if not isinstance(atom, Read) or _base_position(atom.word, atom.at) != wanted:
                    continue
                rest = term - Lin(0, ((atom, c),))
                if abs(c) == 1 and self.solved(rest):
                    return (given - subst(rest, self.sol)) * c
        return None

    def word(self, term: Word, given: Word) -> bool:
        """Undo the steps of ``term`` from ``given``; whether that worked."""
        found: list[tuple[str, Lin]] = []

        def digit(step: Step, got: Lin) -> None:
            name = step.digit.name
            if name is not None and name in self.open:
                found.append((name, got))

        now = term
        while now.steps:
            step = now.steps[-1]
            now = now.before
            if step.kind == "last":
                digit(step, given.digit(given.length - 1))
                given = given.then(Step("init"))
            elif step.kind == "first":
                digit(step, given.digit(num(0)))
                given = given.then(Step("tail"))
            elif step.kind == "rev":
                given = given.then(step)
            elif step.kind == "put":
                old = self.digit_of(now, step.at) if self.solved(step.at) else None
                if old is None:
                    return False
                at = subst(step.at, self.sol)
                digit(step, given.digit(at))
                given = given.then(Step("put", old, at))
            else:
                gone = now.length - 1 if step.kind == "init" else num(0)
                old = self.digit_of(now, gone)
                if old is None:
                    return False
                given = given.then(Step("last" if step.kind == "init" else "first", old))
        self.give(term.name, given)
        for name, got in found:
            if name in self.open:
                self.give(name, got)
        return True

    def step(self) -> bool:
        """Solve one more name; whether there was one."""
        if any(self.number(term, given) for term, given in self.equations()):
            return True
        return any(
            isinstance(term, Word)
            and isinstance(u, Word)
            and term.name in self.open
            and self.word(term, u)
            for term, u in zip(self.terms, self.u, strict=True)
        )


def _base_position(word: Word, at: Lin) -> tuple[str, Lin]:
    """The base word and the position in it that ``word[at]`` reads when not written."""
    turn, shift, _ = positions(word)
    return word.name, at * turn + shift


def member(wires: Wires[P], end: int, u: Sequence[Term]) -> tuple[Cond, dict[str, Term]]:
    """``(condition, names)``: when the condition holds, the wire at ``names`` ends in the copy
    ``u``."""
    inverse = _Inverse(wires, end, u)
    while inverse.open and inverse.step():
        pass
    if inverse.open:
        lost = ", ".join(sorted(inverse.open))
        raise LinkError(f"{wires.text}: no inverse found for [{lost}]")
    sol = inverse.sol
    back = [equal(subst_term(t, sol), x) for t, x in zip(inverse.terms, inverse.u, strict=True)]
    inside = wires.range.at([sol[name] for name in wires.range.names])
    return both(*inverse.conds, inside, *back), sol


# -- text --------------------------------------------------------------------------------------


def range_text(rng: Range, parent: Range | None = None) -> str:
    """``j<n, w in b^j when COND``: the indices ``rng`` adds to those of ``parent``."""
    skip = 0 if parent is None else len(parent.vars)
    seen = set(rng.names[:skip])
    held = set() if parent is None else set(conjuncts(parent.guard))
    left = [c for c in conjuncts(rng.guard) if c not in held]
    own = set(rng.names)
    items: list[str] = []
    chain = ""

    def flush() -> None:
        nonlocal chain
        if chain:
            items.append(chain)
        chain = ""

    for v in rng.vars[skip:]:
        name = _name_of(v)
        if isinstance(v, Word):
            flush()
            size = show(v.size)
            items.append(f"{name} in {show(v.base)}^{size if size.isalnum() else f'({size})'}")
            left = [c for c in left if c != at_most(num(0), v.size)]
            seen.add(name)
            continue
        opening = [c for c in left if c.kind == "le" and names_of(c) & own - seen == {name}]
        zero = at_most(num(0), var(name))
        if not chain.endswith(f"<{name}"):
            flush()
            first = next(
                (c for c in opening if show_cond(c).endswith((f"<{name}", f"<={name}"))), zero
            )
            left = [c for c in left if c != first]
            chain = "" if first == zero else show_cond(first)
        seen.add(name)
        for c in left:
            head, sign, tail = show_cond(c).partition("<")
            strict = sign == "<" and not tail.startswith("=")
            if c.kind != "le" or head != name or not (strict or chain):
                continue
            fresh = names_of(c) & own - seen
            if fresh and (tail.removeprefix("=") not in fresh or not _follows(rng, name, fresh)):
                continue
            chain = (chain or name) + sign + tail
            left = [d for d in left if d != c]
            break
        else:
            chain = chain or f"0<={name}"
        if not chain.endswith(tuple(f"<{n}" for n in own - seen)):
            flush()
    flush()
    text = ", ".join(items)
    if left:
        text += f" when {show_cond(both(*left))}"
    return text


def _follows(rng: Range, name: str, fresh: frozenset[str]) -> bool:
    """Whether ``fresh`` is the one index after ``name``."""
    after = rng.names[rng.names.index(name) + 1 :][:1]
    return set(after) == fresh


def end_text(name: str, terms: Sequence[Term]) -> str:
    """``port[terms]``."""
    return f"{name}[{', '.join(map(show, terms))}]" if terms else name


def _bare(term: Term) -> str | None:
    if isinstance(term, Word):
        return None if term.steps or not term.name else term.name
    return term.name


def wires_text(wires: Wires[P], names: Mapping[P, str], ports: Mapping[P, Range]) -> str:
    """The statement of ``wires``: ``link a[..] -> b[..] when COND`` or ``inputs (a, b)[..]``."""
    own, bound = set(wires.range.names), set[str]()
    held: set[Cond] = set()
    for port, terms in wires.ends:
        free = {n for t in terms if (n := _bare(t)) is not None} & own
        if free - bound:
            held |= set(conjuncts(ports[port].at(terms)))
            bound |= free
    if wires.kind == "link":
        text = "link " + " -> ".join(end_text(names[p], terms) for p, terms in wires.ends)
    elif len(wires.ends) == 1:
        port, terms = wires.ends[0]
        text = f"{wires.kind} {end_text(names[port], terms)}"
    else:
        block = ", ".join(names[p] for p, _ in wires.ends)
        text = f"{wires.kind} {end_text(f'({block})', wires.ends[0][1])}"
    left = [c for c in conjuncts(wires.range.guard) if c not in held]
    return f"{text} when {show_cond(both(*left))}" if left else text


# -- the check ---------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Misfit(Generic[P]):
    """One failed question: the port, what is wrong, and the families involved."""

    port: P
    what: str
    texts: tuple[str, ...] = ()


def fits(
    ports: Mapping[P, Range], wires: Sequence[Wires[P]], assumed: Cond = TRUE
) -> Misfit[P] | None:
    """The first way in which some copy of a port has not exactly one partner for some counts
    satisfying ``assumed``, or None. :class:`Undecided` past the step limit."""
    met: dict[P, list[tuple[Wires[P], int]]] = {port: [] for port in ports}
    for family in wires:
        for i, (port, _) in enumerate(family.ends):
            met[port].append((family, i))
    for port, families in met.items():
        found: list[tuple[Cond, str]] = []
        u = ports[port].renamed("'")
        inside = both(assumed, ports[port].at(u))
        for family, i in families:
            own = both(assumed, family.range.at(family.range.vars))
            terms = family.ends[i][1]
            if satisfiable(own, negated(ports[port].at(terms))):
                return Misfit(port, "an end outside its range", (family.text,))
            cond, sol = member(family, i, terms)
            same = [equal(sol[_name_of(v)], v) for v in family.range.vars]
            if satisfiable(own, negated(both(cond, *same))):
                return Misfit(port, "two partners", (family.text,))
            found.append((member(family, i, u)[0], family.text))
        for (a, text_a), (b, text_b) in itertools.combinations(found, 2):
            if satisfiable(inside, a, b):
                return Misfit(port, "two partners", (text_a, text_b))
        if satisfiable(inside, *(negated(cond) for cond, _ in found)):
            return Misfit(port, "no partner")
    return None


# -- copies at numbers -------------------------------------------------------------------------

_Interval: TypeAlias = tuple[int | None, int | None]


def unbounded(rng: Range) -> str | None:
    """The first index without a lower and an upper bound from the guard, or None."""
    names = {n for n, v in zip(rng.names, rng.vars, strict=True) if isinstance(v, Lin)}
    known: set[tuple[str, bool]] = set()

    def ready(atom: object, up: bool) -> bool:
        if isinstance(atom, str):
            return atom not in names or (atom, up) in known
        if isinstance(atom, Quot) and not atom.rest:
            return all(ready(a, up == (c > 0)) for a, c in atom.of.coeffs)
        return True

    rows = [
        (part.term * sign).coeffs
        for part in conjuncts(rng.guard)
        if part.kind in ("le", "eq")
        for sign in ((1,) if part.kind == "le" else (1, -1))
    ]
    grown = True
    while grown:
        grown = False
        for row in rows:
            for atom, c in row:
                if not isinstance(atom, str) or (atom, c > 0) in known:
                    continue
                if all(b == atom or ready(b, d < 0) for b, d in row):
                    known.add((atom, c > 0))
                    grown = True
    lost = [n for n in rng.names if n in names and not {(n, True), (n, False)} <= known]
    return lost[0] if lost else None


def _interval(atom: object, box: Mapping[str, _Interval], at: Point) -> _Interval:
    """Bounds of ``atom`` from the bounds in ``box`` of the names not in ``at``."""
    if isinstance(atom, str):
        return box.get(atom, (None, None))
    term = Lin(0, ((atom, 1),)) if isinstance(atom, Read | Quot) else Lin()
    if names_of(term) <= at.keys():
        here = value(term, at)
        return here, here
    if isinstance(atom, Quot):
        if atom.rest:
            return 0, atom.by - 1
        low, high = _bounds(atom.of, box, at)
        return (
            None if low is None else low // atom.by,
            None if high is None else high // atom.by,
        )
    assert isinstance(atom, Read)
    if names_of(atom.word.base) <= at.keys():
        return 0, max(value(atom.word.base, at) - 1, 0)
    return 0, None


def _bounds(term: Lin, box: Mapping[str, _Interval], at: Point) -> _Interval:
    low: int | None = term.const
    high: int | None = term.const
    for atom, c in term.coeffs:
        a, b = _interval(atom, box, at)
        if c < 0:
            a, b = b, a
        low = None if low is None or a is None else low + c * a
        high = None if high is None or b is None else high + c * b
    return low, high


def _narrowed(rows: Sequence[Lin], names: Sequence[str], at: Point) -> dict[str, _Interval]:
    """Bounds of ``names`` from the rows ``row <= 0``."""
    box: dict[str, _Interval] = {
        n: (v, v) if isinstance(v := at.get(n), int) else (None, None) for n in names
    }
    box |= {n: (v, v) for n, v in at.items() if isinstance(v, int)}
    for _ in range(2 * len(names) + 2):
        before = dict(box)
        for row in rows:
            for atom, c in row.coeffs:
                if not isinstance(atom, str) or atom in at:
                    continue
                rest = _bounds(row - Lin(0, ((atom, c),)), box, at)[0]
                if rest is None:
                    continue
                low, high = box[atom]
                if c > 0:
                    new = (-rest) // c
                    box[atom] = low, new if high is None else min(high, new)
                else:
                    new = -((-rest) // -c)
                    box[atom] = new if low is None else max(low, new), high
        if box == before:
            break
    return box


def copies(rng: Range, at: Point, first: int = 0) -> Iterator[dict[str, int | tuple[int, ...]]]:
    """Every value of the index names from the ``first`` on at the counts and earlier indices
    ``at``, in lexicographic order, with ``at``."""
    parts = conjuncts(rng.guard)
    rows = [p.term for p in parts if p.kind in ("le", "eq")]
    rows += [p.term * -1 for p in parts if p.kind == "eq"]
    numbers = [_name_of(v) for v in rng.vars if isinstance(v, Lin)]

    def go(i: int, here: dict[str, int | tuple[int, ...]]) -> Iterator[Point]:
        known = [p for p in parts if names_of(p) <= here.keys()]
        if not all(holds(p, here) for p in known):
            return
        if i == len(rng.vars):
            yield dict(here)
            return
        v = rng.vars[i]
        values: Iterator[int | tuple[int, ...]]
        if isinstance(v, Word):
            size, base = value(v.size, here), value(v.base, here)
            values = itertools.product(range(base), repeat=size) if size >= 0 else iter(())
        else:
            low, high = _narrowed(rows, numbers, here)[_name_of(v)]
            if low is None or high is None:
                raise RangeError(f"the index {v.name} has no bound")
            values = iter(range(low, high + 1))
        for x in values:
            yield from go(i + 1, {**here, _name_of(v): x})

    for point in go(first, dict(at)):
        yield dict(point)


def tuple_at(terms: Sequence[Term], at: Point) -> Tuple:
    """The index values ``terms`` take at numbers."""
    return tuple(term_value(t, at) for t in terms)


def partners(
    ports: Mapping[P, Range], wires: Sequence[Wires[P]], at: Point, limit: int
) -> tuple[P, Tuple, str] | None:
    """The first port copy at the counts ``at`` without exactly one partner, None when each has
    one; :class:`RangeError` past ``limit`` copies."""
    count: dict[tuple[P, Tuple], int] = {}
    for port, rng in ports.items():
        for point in copies(rng, at):
            count[port, tuple_at(rng.vars, point)] = 0
            if len(count) > limit:
                raise RangeError(f"more than {limit} copies")
    meetings = ((family, point) for family in wires for point in copies(family.range, at))
    for steps, (family, point) in enumerate(meetings):
        if steps > limit:
            raise RangeError(f"more than {limit} wires")
        for port, terms in family.ends:
            try:
                copy = port, tuple_at(terms, point)
            except RangeError:
                return port, (), "an end outside its range"
            if copy not in count:
                return *copy, "an end outside its range"
            count[copy] += 1
    for (port, copy_at), met in count.items():
        if met != 1:
            return port, copy_at, "two partners" if met else "no partner"
    return None


def smallest_misfit(
    ports: Mapping[P, Range],
    wires: Sequence[Wires[P]],
    counts: Sequence[str],
    assumed: Cond = TRUE,
    *,
    total: int = 5,
    limit: int = 2000,
) -> tuple[P, Tuple, str, dict[str, int]] | None:
    """The first failing port copy at counts of the smallest sum, up to ``total``."""
    for size in range(total + 1):
        for point in itertools.product(range(size + 1), repeat=len(counts)):
            at = dict(zip(counts, point, strict=True))
            if sum(point) != size or not holds(assumed, at):
                continue
            try:
                found = partners(ports, wires, at, limit)
            except RangeError:
                continue
            if found is not None:
                return *found, at
    return None
