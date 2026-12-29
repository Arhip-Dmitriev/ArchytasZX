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

"""Terms and conditions over copy indices, and their exact decision for every value.

A :class:`Lin` is a linear term over atoms: a name, a digit read :class:`Read` of a
:class:`Word`, or a remainder or quotient :class:`Quot` by a number. A word is a function from
the positions ``0 .. length - 1`` to digits below its base; a read outside them is 0. A
:class:`Cond` is an and/or tree of ``term <= 0`` and ``term == 0``.

:func:`satisfiable` decides whether some integers and words satisfy a list of conditions: a
read of a written word becomes a case split, reads of one word at equal positions are equal,
and the rest is the Omega test (Pugh 1991). Past :data:`STEP_LIMIT` steps it raises
:class:`Undecided`.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterable, Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass
from functools import lru_cache
from math import gcd
from typing import Literal, TypeAlias


class RangeError(Exception):
    """A term, condition or range outside the supported class."""


class Undecided(RangeError):
    """No answer of :func:`satisfiable` within the step limit."""


STEP_LIMIT: ContextVar[int] = ContextVar("range_step_limit", default=2_000_000)
"""The most elimination steps of one :func:`satisfiable` call."""


@dataclass(frozen=True, slots=True)
class Read:
    """The digit of ``word`` at position ``at``."""

    word: Word
    at: Lin


@dataclass(frozen=True, slots=True)
class Quot:
    """``of // by``, or ``of % by`` with ``rest``; ``by`` is positive."""

    of: Lin
    by: int
    rest: bool


Atom: TypeAlias = str | Read | Quot


@dataclass(frozen=True, slots=True)
class Lin:
    """``const`` plus each atom times its coefficient, atoms in a fixed order."""

    const: int = 0
    coeffs: tuple[tuple[Atom, int], ...] = ()

    def __add__(self, other: Lin | int) -> Lin:
        if isinstance(other, int):
            return Lin(self.const + other, self.coeffs)
        table = dict(self.coeffs)
        for atom, c in other.coeffs:
            table[atom] = table.get(atom, 0) + c
        return Lin(self.const + other.const, _ordered(table))

    def __sub__(self, other: Lin | int) -> Lin:
        return self + (other * -1)

    def __mul__(self, factor: int) -> Lin:
        if not factor:
            return Lin()
        return Lin(self.const * factor, tuple((a, c * factor) for a, c in self.coeffs))

    @property
    def is_number(self) -> bool:
        """True iff no atom is left."""
        return not self.coeffs

    @property
    def name(self) -> str | None:
        """The name this term is, or None."""
        if self.const == 0 and len(self.coeffs) == 1:
            atom, c = self.coeffs[0]
            if c == 1 and isinstance(atom, str):
                return atom
        return None


def _ordered(table: Mapping[Atom, int]) -> tuple[tuple[Atom, int], ...]:
    return tuple(sorted(((a, c) for a, c in table.items() if c), key=lambda p: _atom_key(p[0])))


def _atom_key(atom: Atom) -> tuple[int, str]:
    return (0, atom) if isinstance(atom, str) else (1, show_atom(atom))


def num(value: int) -> Lin:
    """The constant ``value``."""
    return Lin(value)


def var(name: str) -> Lin:
    """The integer ``name``."""
    return Lin(0, ((name, 1),))


MARK = "\u00b7"
"""In every name the engine makes; the grammar has no name with it."""


def hidden(stem: str, k: int) -> str:
    """The ``k``-th made name of a kind, unlike any name of a program."""
    return f"{stem}{MARK}{k}"


StepKind: TypeAlias = Literal["put", "first", "last", "init", "tail", "rev"]


@dataclass(frozen=True, slots=True)
class Step:
    """One change of a word: ``put`` a digit at a position, add a ``first`` or ``last`` digit,
    drop the last (``init``) or first (``tail``) digit, or reverse (``rev``)."""

    kind: StepKind
    digit: Lin = Lin()
    at: Lin = Lin()


_GROWN = {"first": 1, "last": 1, "init": -1, "tail": -1}


@dataclass(frozen=True, slots=True)
class Word:
    """The word ``name`` (empty name: the empty word) of ``size`` digits below ``base``, after
    ``steps``."""

    name: str
    size: Lin
    base: Lin
    steps: tuple[Step, ...] = ()

    @property
    def length(self) -> Lin:
        """The number of digits after the steps."""
        return self.size + sum(_GROWN.get(step.kind, 0) for step in self.steps)

    def then(self, *steps: Step) -> Word:
        """This word after ``steps``."""
        return Word(self.name, self.size, self.base, self.steps + steps)

    @property
    def before(self) -> Word:
        """This word without its last step."""
        return Word(self.name, self.size, self.base, self.steps[:-1])

    def digit(self, at: Lin) -> Lin:
        """The digit at ``at`` as a term."""
        return Lin(0, ((Read(self, at), 1),))


Term: TypeAlias = Lin | Word
EMPTY = Word("", num(0), num(1))


@dataclass(frozen=True, slots=True)
class Cond:
    """``and`` / ``or`` over ``parts``, or ``term <= 0`` (``le``), ``term == 0`` (``eq``)."""

    kind: Literal["and", "or", "le", "eq"]
    parts: tuple[Cond, ...] = ()
    term: Lin = Lin()


TRUE = Cond("and")
FALSE = Cond("or")


def both(*parts: Cond) -> Cond:
    """The conjunction, flattened, repeats dropped."""
    flat: dict[Cond, None] = {}
    for part in parts:
        flat.update(dict.fromkeys(part.parts if part.kind == "and" else (part,)))
    return next(iter(flat)) if len(flat) == 1 else Cond("and", tuple(flat))


def either(*parts: Cond) -> Cond:
    """The disjunction, flattened, repeats dropped."""
    flat: dict[Cond, None] = {}
    for part in parts:
        flat.update(dict.fromkeys(part.parts if part.kind == "or" else (part,)))
    return next(iter(flat)) if len(flat) == 1 else Cond("or", tuple(flat))


def conjuncts(cond: Cond) -> tuple[Cond, ...]:
    """The parts of a conjunction, else ``cond`` alone."""
    return cond.parts if cond.kind == "and" else (cond,)


def at_most(a: Lin, b: Lin) -> Cond:
    """``a <= b``."""
    return Cond("le", term=a - b)


def below(a: Lin, b: Lin) -> Cond:
    """``a < b``."""
    return Cond("le", term=a - b + 1)


def negated(cond: Cond) -> Cond:
    """The negation, pushed to the leaves."""
    if cond.kind == "and":
        return either(*map(negated, cond.parts))
    if cond.kind == "or":
        return both(*map(negated, cond.parts))
    if cond.kind == "le":
        return Cond("le", term=cond.term * -1 + 1)
    return either(Cond("le", term=cond.term + 1), Cond("le", term=cond.term * -1 + 1))


def equal(a: Term, b: Term) -> Cond:
    """``a == b``; for words equal lengths and equal digits at every written position, both
    reading one base word through one position map."""
    if isinstance(a, Lin) and isinstance(b, Lin):
        return Cond("eq", term=a - b)
    if not isinstance(a, Word) or not isinstance(b, Word):
        raise RangeError(f"a word and a number are compared: {show(a)} and {show(b)}")
    (turn_a, shift_a, at_a), (turn_b, shift_b, at_b) = positions(a), positions(b)
    if a.name and b.name and (a.name, turn_a, shift_a) != (b.name, turn_b, shift_b):
        raise Undecided(f"not shown: the words {show(a)} and {show(b)} are not compared")
    parts = [equal(a.length, b.length)]
    for at in dict.fromkeys((*at_a, *at_b)):
        outside = below(at, num(0)), at_most(a.length, at)
        parts.append(either(*outside, equal(a.digit(at), b.digit(at))))
    return both(*parts)


def positions(word: Word) -> tuple[int, Lin, list[Lin]]:
    """``(e, c, written)``: position t reads the base word at ``e t + c`` unless written."""
    turn, shift, size = 1, num(0), word.size
    written: list[Lin] = []
    for step in word.steps:
        if step.kind == "put":
            written.append(step.at)
        elif step.kind == "first":
            written = [num(0), *(at + 1 for at in written)]
            shift = shift - turn
        elif step.kind == "last":
            written.append(size)
        elif step.kind == "tail":
            written = [at - 1 for at in written]
            shift = shift + turn
        elif step.kind == "rev":
            written = [size - 1 - at for at in written]
            turn, shift = -turn, shift + (size - 1) * turn
        size = size + _GROWN.get(step.kind, 0)
    return turn, shift, written


def well_formed(word: Word, base: Lin) -> Cond:
    """Every written position inside the word, every written digit below ``base``, no digit
    dropped from an empty word."""
    parts = [at_most(num(0), word.size)]
    size = word.size
    for step in word.steps:
        if step.kind == "put":
            parts += [at_most(num(0), step.at), below(step.at, size)]
        if step.kind in ("put", "first", "last"):
            parts += [at_most(num(0), step.digit), below(step.digit, base)]
        if step.kind in ("init", "tail"):
            parts.append(at_most(num(1), size))
        size = size + _GROWN.get(step.kind, 0)
    return both(*parts)


Values: TypeAlias = Mapping[str, Term]


def subst(term: Lin, values: Values) -> Lin:
    """``term`` with each name of ``values`` replaced."""
    out = num(term.const)
    for atom, c in term.coeffs:
        if isinstance(atom, str):
            new = values.get(atom, var(atom))
            if isinstance(new, Word):
                raise RangeError(f"the word {atom} is used as a number")
        elif isinstance(atom, Read):
            new = read(subst_word(atom.word, values), subst(atom.at, values))
        else:
            new = quotient(subst(atom.of, values), atom.by, atom.rest)
        out = out + new * c
    return out


def shortened(term: Term) -> Term:
    """``term``, for a word without each digit that is added and dropped again."""
    if not isinstance(term, Word):
        return term
    steps: list[Step] = []
    for step in term.steps:
        undone = {"init": "last", "tail": "first"}.get(step.kind)
        if steps and undone == steps[-1].kind:
            steps.pop()
        else:
            steps.append(step)
    return Word(term.name, term.size, term.base, tuple(steps))


def subst_word(word: Word, values: Values) -> Word:
    """``word`` with each name of ``values`` replaced, its own name included."""
    new = values.get(word.name) if word.name else None
    if new is None:
        new = Word(word.name, subst(word.size, values), subst(word.base, values))
    elif not isinstance(new, Word):
        raise RangeError(f"the number {word.name} is used as a word")
    return new.then(
        *(Step(s.kind, subst(s.digit, values), subst(s.at, values)) for s in word.steps)
    )


def subst_term(term: Term, values: Values) -> Term:
    """:func:`subst` or :func:`subst_word`."""
    return subst_word(term, values) if isinstance(term, Word) else subst(term, values)


def subst_cond(cond: Cond, values: Values) -> Cond:
    """``cond`` with each name of ``values`` replaced, comparisons of numbers evaluated."""
    if cond.kind == "and":
        parts = [subst_cond(p, values) for p in cond.parts]
        return FALSE if FALSE in parts else both(*parts)
    if cond.kind == "or":
        parts = [subst_cond(p, values) for p in cond.parts]
        return TRUE if TRUE in parts else either(*parts)
    out = Cond(cond.kind, term=subst(cond.term, values))
    if out.term.is_number:
        return TRUE if holds(out, {}) else FALSE
    return out


def read(word: Word, at: Lin) -> Lin:
    """The digit of ``word`` at ``at``."""
    return word.digit(at)


def quotient(of: Lin, by: int, rest: bool) -> Lin:
    """``of // by`` or ``of % by``."""
    if by < 1:
        raise RangeError(f"division by {by}")
    if of.is_number:
        return num(of.const % by if rest else of.const // by)
    return Lin(0, ((Quot(of, by, rest), 1),))


def names_of(item: Term | Cond) -> frozenset[str]:
    """Every name ``item`` reads."""
    if isinstance(item, Cond):
        if item.kind in ("and", "or"):
            return frozenset[str]().union(*map(names_of, item.parts))
        return names_of(item.term)
    if isinstance(item, Word):
        parts = [item.size, item.base, *(t for s in item.steps for t in (s.digit, s.at))]
        own = {item.name} if item.name else set[str]()
        return frozenset(own).union(*map(names_of, parts))
    out: set[str] = set()
    for atom, _ in item.coeffs:
        if isinstance(atom, str):
            out.add(atom)
        elif isinstance(atom, Read):
            out |= names_of(atom.word) | names_of(atom.at)
        else:
            out |= names_of(atom.of)
    return frozenset(out)


def words_of(item: Term | Cond) -> frozenset[Word]:
    """Every word ``item`` reads, those inside its steps too, without steps."""
    inside: list[Term | Cond] = []
    own = set[Word]()
    if isinstance(item, Cond):
        inside = [*item.parts, item.term]
    elif isinstance(item, Word):
        inside = [item.size, item.base, *(t for s in item.steps for t in (s.digit, s.at))]
        if item.name:
            own.add(Word(item.name, item.size, item.base))
    else:
        for atom, _ in item.coeffs:
            if isinstance(atom, Read):
                inside += [atom.word, atom.at]
            elif not isinstance(atom, str):
                inside.append(atom.of)
    return frozenset(own).union(*map(words_of, inside))


# -- values at numbers -------------------------------------------------------------------------

Point: TypeAlias = Mapping[str, "int | tuple[int, ...]"]


def value(term: Lin, at: Point) -> int:
    """``term`` at numbers."""
    out = term.const
    for atom, c in term.coeffs:
        if isinstance(atom, str):
            here = at[atom]
            assert isinstance(here, int)
            out += c * here
        elif isinstance(atom, Read):
            digits, i = word_value(atom.word, at), value(atom.at, at)
            out += c * (digits[i] if 0 <= i < len(digits) else 0)
        else:
            of = value(atom.of, at)
            out += c * (of % atom.by if atom.rest else of // atom.by)
    return out


def word_value(word: Word, at: Point) -> tuple[int, ...]:
    """The digits of ``word`` at numbers; :class:`RangeError` on a write or drop outside it."""
    given = at[word.name] if word.name else ()
    assert isinstance(given, tuple)
    digits = list(given)
    for step in word.steps:
        if step.kind == "put":
            i = value(step.at, at)
            if not 0 <= i < len(digits):
                raise RangeError(f"{show(word)} writes position {i} of {len(digits)}")
            digits[i] = value(step.digit, at)
        elif step.kind == "first":
            digits.insert(0, value(step.digit, at))
        elif step.kind == "last":
            digits.append(value(step.digit, at))
        elif step.kind == "rev":
            digits.reverse()
        else:
            if not digits:
                raise RangeError(f"{show(word)} drops a digit of an empty word")
            digits.pop(0 if step.kind == "tail" else -1)
    return tuple(digits)


def term_value(term: Term, at: Point) -> int | tuple[int, ...]:
    """:func:`value` or :func:`word_value`."""
    return word_value(term, at) if isinstance(term, Word) else value(term, at)


def holds(cond: Cond, at: Point) -> bool:
    """``cond`` at numbers."""
    if cond.kind == "and":
        return all(holds(p, at) for p in cond.parts)
    if cond.kind == "or":
        return any(holds(p, at) for p in cond.parts)
    here = value(cond.term, at)
    return here <= 0 if cond.kind == "le" else here == 0


# -- text --------------------------------------------------------------------------------------


def show_atom(atom: Atom) -> str:
    """``atom`` as the language writes it."""
    if isinstance(atom, str):
        return atom
    if isinstance(atom, Read):
        word = show(atom.word)
        return f"{word if _tight(atom.word) else f'({word})'}[{show(atom.at)}]"
    inner = show(atom.of)
    return f"{inner if inner.isidentifier() else f'({inner})'}{'%' if atom.rest else '//'}{atom.by}"


def _tight(word: Word) -> bool:
    return not word.steps or word.steps[-1].kind not in ("first", "last")


def show(term: Term) -> str:
    """``term`` as the language writes it, positive parts first."""
    if isinstance(term, Word):
        text, tight = term.name or '""', True
        for step in term.steps:
            if step.kind == "put":
                text = text if tight else f"({text})"
                text, tight = f"{text}[{show(step.at)}:={show(step.digit)}]", True
            elif step.kind == "first":
                text, tight = f"{_digit_text(step.digit)}++{text}", False
            elif step.kind == "last":
                text, tight = f"{text}++{_digit_text(step.digit)}", False
            else:
                text, tight = f"{step.kind}({text})", True
        return text
    out = ""
    for atom, c in sorted(term.coeffs, key=lambda p: p[1] < 0):
        shown = show_atom(atom)
        if abs(c) != 1:
            shown = f"{abs(c)}*{shown if isinstance(atom, str | Read) else f'({shown})'}"
        out += ("-" if c < 0 else "+" if out else "") + shown
    if term.const or not out:
        out += f"+{term.const}" if out and term.const > 0 else str(term.const)
    return out


def _digit_text(term: Lin) -> str:
    text = show(term)
    return text if text.isalnum() else f"({text})"


def show_cond(cond: Cond) -> str:
    """``cond`` as the language writes it, negative parts on the right."""
    if cond.kind in ("and", "or"):
        if not cond.parts:
            return "0=0" if cond.kind == "and" else "0=1"
        shown = [f"({show_cond(p)})" if p.parts else show_cond(p) for p in cond.parts]
        return f" {cond.kind} ".join(shown)
    left = Lin(max(cond.term.const, 0), tuple((a, c) for a, c in cond.term.coeffs if c > 0))
    right = left - cond.term
    if cond.kind == "le" and left.const == 1:
        return f"{show(left - 1)}<{show(right)}"
    return f"{show(left)}{'<=' if cond.kind == 'le' else '='}{show(right)}"


# -- decision ----------------------------------------------------------------------------------

_Row: TypeAlias = tuple[dict[str, int], int]


class _Search:
    """One :func:`satisfiable` call: fresh names, digits already named, steps left."""

    def __init__(self) -> None:
        self.fresh = itertools.count()
        self.left = STEP_LIMIT.get()
        self.side: list[Cond] = []
        self.known: dict[Atom, Lin] = {}
        self.bases: dict[str, list[tuple[Lin, Lin, Lin]]] = {}

    def spend(self, steps: int) -> None:
        """Count ``steps`` against the limit."""
        self.left -= steps
        if self.left < 0:
            raise Undecided(f"not shown within {STEP_LIMIT.get()} steps")

    def name(self) -> Lin:
        return var(f"${next(self.fresh)}")

    def plain(self, term: Lin) -> Lin:
        """``term`` over names alone, its reads and quotients defined in ``side``."""
        out = num(term.const)
        for atom, c in term.coeffs:
            out = out + (var(atom) if isinstance(atom, str) else self.atom(atom)) * c
        return out

    def atom(self, atom: Read | Quot) -> Lin:
        self.spend(1)
        if isinstance(atom, Quot):
            of = self.plain(atom.of)
            whole = self.known.get(Quot(of, atom.by, False))
            if whole is None:
                whole = self.known[Quot(of, atom.by, False)] = self.name()
                rest = of - whole * atom.by
                self.side += [at_most(num(0), rest), below(rest, num(atom.by))]
            return of - whole * atom.by if atom.rest else whole
        at, word = self.plain(atom.at), atom.word
        if Read(word, at) in self.known:
            return self.known[Read(word, at)]
        digit = self.known[Read(word, at)] = self.name()
        if not word.steps:
            self.base_read(word, at, digit)
            return digit
        step, low = word.steps[-1], word.before
        size = self.plain(low.length)
        if step.kind == "rev":
            self.side.append(equal(digit, self.plain(low.digit(size - 1 - at))))
            return digit
        if step.kind in ("put", "first", "last"):
            place = {"put": self.plain(step.at), "first": num(0), "last": size}[step.kind]
            here, new = equal(at, place), self.plain(step.digit)
        else:
            here = at_most(size - 1, at) if step.kind == "init" else below(at, num(0))
            new = num(0)
        under = at + {"first": -1, "tail": 1}.get(step.kind, 0)
        self.side += [
            either(negated(here), equal(digit, new)),
            either(here, equal(digit, self.plain(low.digit(under)))),
        ]
        return digit

    def base_read(self, word: Word, at: Lin, digit: Lin) -> None:
        """The digit's range, and its equality with reads of the word, of the same size, at equal
        positions."""
        size = self.plain(word.size)
        inside = both(at_most(num(0), at), below(at, size))
        ranged = both(at_most(num(0), digit), below(digit, self.plain(word.base)))
        self.side += [either(negated(inside), ranged), either(inside, equal(digit, num(0)))]
        reads = self.bases.setdefault(word.name, [])
        for other, long, seen in reads:
            apart = (below(at, other), below(other, at), below(size, long), below(long, size))
            self.side.append(either(*apart[: 2 if size == long else 4], equal(digit, seen)))
        reads.append((at, size, digit))

    def flat(self, cond: Cond) -> Cond:
        if cond.kind in ("and", "or"):
            return Cond(cond.kind, tuple(self.flat(p) for p in cond.parts))
        return Cond(cond.kind, term=self.plain(cond.term))

    def run(self, conds: Iterable[Cond]) -> bool:
        todo = [self.flat(c) for c in conds]
        return self.branch([*todo, *self.side], [], [], [])

    def branch(
        self, todo: list[Cond], eqs: list[_Row], les: list[_Row], ors: list[tuple[Cond, ...]]
    ) -> bool:
        """Whether some choice of one part per disjunction is satisfiable: parts that cannot hold
        are dropped, a last part is asserted, then the shortest disjunction is split into
        exclusive cases."""
        eqs, les, ors, todo = list(eqs), list(les), list(ors), list(todo)
        while True:
            if not _assert(todo, eqs, les, ors) or not self.omega(eqs, les):
                return False
            todo, left = [], []
            for parts in ors:
                able = tuple(p for p in parts if self.able(p, eqs, les))
                if len(able) > 1:
                    left.append(able)
                else:
                    todo.append(Cond("or", able))
            ors = left
            if not todo:
                break
        if not ors:
            return True
        ors.sort(key=len)
        first = ors[0]
        return any(
            self.branch([part, *map(negated, first[:i])], eqs, les, ors[1:])
            for i, part in enumerate(first)
        )

    def able(self, cond: Cond, eqs: list[_Row], les: list[_Row]) -> bool:
        """Whether the parts of ``cond`` that are no disjunction hold with the rows."""
        eqs, les = list(eqs), list(les)
        return _assert([cond], eqs, les, []) and self.omega(eqs, les)

    # -- the Omega test

    def omega(self, eqs: Sequence[_Row], les: Sequence[_Row]) -> bool:
        """Whether ``row == 0`` for ``eqs`` and ``row <= 0`` for ``les`` has an integer solution."""
        self.spend(1 + len(eqs) + len(les))
        solved = self.solve(list(eqs), list(les))
        if solved is None:
            return False
        tight: dict[tuple[tuple[str, int], ...], int] = {}
        for row, const in solved:
            row = {k: c for k, c in row.items() if c}
            if not row:
                if const > 0:
                    return False
                continue
            g = gcd(*row.values())
            key = tuple(sorted((k, c // g) for k, c in row.items()))
            bound = -((-const) // g)
            tight[key] = max(tight.get(key, bound), bound)
        if not tight:
            return True
        return self.eliminate([(dict(k), c) for k, c in tight.items()])

    def solve(self, eqs: list[_Row], les: list[_Row]) -> list[_Row] | None:
        """``les`` after eliminating every equality, None when one has no solution."""
        while eqs:
            row, const = eqs.pop()
            row = {k: c for k, c in row.items() if c}
            if not row:
                if const:
                    return None
                continue
            g = gcd(*row.values())
            if const % g:
                return None
            row, const = {k: c // g for k, c in row.items()}, const // g
            key = min(row, key=lambda k: (abs(row[k]), k))
            a = row[key]
            if abs(a) == 1:
                image: _Row = {k: -c * a for k, c in row.items() if k != key}, -const * a
            else:
                m, sign = abs(a) + 1, 1 if a > 0 else -1
                centred = {k: sign * _centred(c, m) for k, c in row.items() if k != key}
                image = {**centred, f"${next(self.fresh)}": -sign * m}, sign * _centred(const, m)
                eqs.append((row, const))
            eqs = [_put(r, key, image) for r in eqs]
            les = [_put(r, key, image) for r in les]
            self.spend(1 + len(les))
        return les

    def eliminate(self, rows: list[_Row]) -> bool:
        """Whether nonempty ``row <= 0`` rows have an integer solution."""
        sides: dict[str, tuple[list[int], list[int]]] = {}
        for row, _ in rows:
            for k, c in row.items():
                sides.setdefault(k, ([], []))[c > 0].append(abs(c))

        def exact(k: str) -> bool:
            low, up = sides[k]
            return not low or not up or max(low) == 1 or max(up) == 1

        key = min(sides, key=lambda k: (not exact(k), len(sides[k][0]) * len(sides[k][1]), k))
        rest = [r for r in rows if key not in r[0]]
        low = [r for r in rows if r[0].get(key, 0) < 0]
        up = [r for r in rows if r[0].get(key, 0) > 0]
        self.spend(len(low) * len(up))

        def shadow(dark: bool) -> list[_Row]:
            out = list(rest)
            for (p, c), (q, e) in itertools.product(low, up):
                a, b = -p[key], q[key]
                row = {k: b * p.get(k, 0) + a * q.get(k, 0) for k in sorted({*p, *q}) if k != key}
                out.append((row, b * c + a * e + ((a - 1) * (b - 1) if dark else 0)))
            return out

        if exact(key):
            return self.omega([], shadow(False))
        if not self.omega([], shadow(False)):
            return False
        if self.omega([], shadow(True)):
            return True
        most = max(r[0][key] for r in up)
        for row, const in low:
            a = -row[key]
            for i in range((a * most - a - most) // most + 1):
                if self.omega([(row, const + i)], rows):
                    return True
        return False


def _assert(
    todo: list[Cond], eqs: list[_Row], les: list[_Row], ors: list[tuple[Cond, ...]]
) -> bool:
    """Add the conditions of ``todo`` to the three lists; False on an empty disjunction."""
    while todo:
        cond = todo.pop()
        if cond.kind == "and":
            todo.extend(cond.parts)
        elif cond.kind == "or":
            if not cond.parts:
                return False
            if len(cond.parts) == 1:
                todo.append(cond.parts[0])
            else:
                ors.append(cond.parts)
        else:
            row = {a: c for a, c in cond.term.coeffs if isinstance(a, str)}
            (eqs if cond.kind == "eq" else les).append((row, cond.term.const))
    return True


def _centred(c: int, m: int) -> int:
    """The remainder of ``c`` by ``m`` nearest to 0."""
    return c - m * ((2 * c + m) // (2 * m))


def _put(row: _Row, key: str, image: _Row) -> _Row:
    """``row`` with ``key`` replaced by ``image``."""
    table, const = dict(row[0]), row[1]
    c = table.pop(key, 0)
    if c:
        for k, v in image[0].items():
            table[k] = table.get(k, 0) + c * v
        const += c * image[1]
    return {k: v for k, v in table.items() if v}, const


@lru_cache(maxsize=1 << 15)
def _satisfied(conds: tuple[Cond, ...], limit: int) -> bool:
    """:func:`satisfiable` with ``limit`` as the step limit in force."""
    del limit
    return _Search().run(conds)


def satisfiable(*conds: Cond) -> bool:
    """Whether some integers and words satisfy every condition; :class:`Undecided` past the
    step limit."""
    return _satisfied(conds, STEP_LIMIT.get())
