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

"""Reader of index terms, conditions and ranges: ``w[t:=x]``, ``j+1<n and w[j]=0``,
``l<n, w in b^l``.

A name is an index of the scope given, or a count of the program. The first name of a
comparison chain (``j<n``) is at least 0.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Collection, Mapping

from archytaszx.diagram.links import Range, unbounded
from archytaszx.diagram.ranges import (
    EMPTY,
    FALSE,
    TRUE,
    Cond,
    Lin,
    RangeError,
    Step,
    StepKind,
    Term,
    Word,
    at_most,
    below,
    both,
    either,
    equal,
    negated,
    num,
    quotient,
    show,
    var,
)

_TOKEN = re.compile(
    r"\s*(?:(?P<int>[0-9]+)|(?P<name>[A-Za-z_]\w*)|(?P<op>\+\+|//|:=|\.\.|<=|>=|!=|==|\"\"|[-+*%<>=()\[\]^,]))"
)
_COMPARISONS: Mapping[str, Callable[[Lin, Lin], Cond]] = {
    "<": below,
    "<=": at_most,
    ">": lambda a, b: below(b, a),
    ">=": lambda a, b: at_most(b, a),
}
_WORD_CALLS: Mapping[str, StepKind] = {"rev": "rev", "init": "init", "tail": "tail"}


class RangeTextError(RangeError):
    """Text that is no index term, condition or range."""


def _tokens(text: str) -> list[str]:
    out, pos = [], 0
    text = text.rstrip()
    while pos < len(text):
        match = _TOKEN.match(text, pos)
        if match is None:
            raise RangeTextError(f"{text!r} is no index expression at {text[pos:]!r}")
        out.append(match[match.lastgroup or 0])
        pos = match.end()
    return out


class RangeReader:
    """One recursive descent over ``text``; ``scope`` maps index names to their terms."""

    def __init__(self, text: str, scope: Mapping[str, Term], counts: Collection[str]) -> None:
        self.text, self.scope, self.counts = text, scope, counts
        self.tokens, self.pos = _tokens(text), 0

    def error(self, message: str) -> RangeTextError:
        return RangeTextError(f"{self.text.strip()!r}: {message}")

    def peek(self, *wanted: str) -> bool:
        return self.pos < len(self.tokens) and self.tokens[self.pos] in wanted

    def take(self, *wanted: str) -> str | None:
        """The next token when it is one of ``wanted``."""
        if not self.peek(*wanted):
            return None
        self.pos += 1
        return self.tokens[self.pos - 1]

    def need(self, wanted: str) -> None:
        if self.take(wanted) is None:
            raise self.error(f"{wanted!r} expected")

    def end(self) -> None:
        """No token left."""
        if self.pos < len(self.tokens):
            raise self.error(f"unexpected {self.tokens[self.pos]!r}")

    def number(self, term: Term) -> Lin:
        if isinstance(term, Word):
            raise self.error(f"the word {show(term)} is used as a number")
        return term

    # -- conditions

    def cond(self) -> Cond:
        parts = [self.conjunction()]
        while self.take("or"):
            parts.append(self.conjunction())
        return either(*parts)

    def conjunction(self) -> Cond:
        parts = [self.unit()]
        while self.take("and"):
            parts.append(self.unit())
        return both(*parts)

    def unit(self) -> Cond:
        if self.take("not"):
            return negated(self.unit())
        start = self.pos
        if self.take("("):
            try:
                inner = self.cond()
                self.need(")")
                if self.pos == len(self.tokens) or self.peek("and", "or", ")"):
                    return inner
            except RangeTextError:
                pass
            self.pos = start
        return self.comparison()

    def comparison(self) -> Cond:
        left, parts = self.term(), list[Cond]()
        while (op := self.take("<", "<=", ">", ">=", "=", "==", "!=")) is not None:
            right = self.term()
            if op in _COMPARISONS:
                parts.append(_COMPARISONS[op](self.number(left), self.number(right)))
            else:
                same = equal(left, right)
                parts.append(negated(same) if op == "!=" else same)
            left = right
        if not parts:
            raise self.error("a comparison is expected")
        return both(*parts)

    # -- terms

    def term(self) -> Term:
        parts = [self.sum()]
        while self.take("++"):
            parts.append(self.sum())
        if len(parts) == 1:
            return parts[0]
        words = [i for i, part in enumerate(parts) if isinstance(part, Word)]
        if len(words) != 1:
            raise self.error("'++' joins one word and digits")
        at = words[0]
        word = parts[at]
        assert isinstance(word, Word)
        word = word.then(*(Step("last", self.number(d)) for d in parts[at + 1 :]))
        return word.then(*(Step("first", self.number(d)) for d in reversed(parts[:at])))

    def sum(self) -> Term:
        out: Term = self.number(self.product()) * -1 if self.take("-") else self.product()
        while (op := self.take("+", "-")) is not None:
            right = self.number(self.product())
            out = self.number(out) + (right if op == "+" else right * -1)
        return out

    def product(self) -> Term:
        out = self.primary()
        while (op := self.take("*", "%", "//")) is not None:
            left, right = self.number(out), self.number(self.primary())
            if op == "*":
                if not left.is_number and not right.is_number:
                    raise self.error("a product of two indices or counts")
                out = left * right.const if right.is_number else right * left.const
            elif not right.is_number:
                raise self.error(f"{op!r} by a number only")
            else:
                out = quotient(left, right.const, op == "%")
        return out

    def primary(self) -> Term:
        out = self.atom()
        while self.take("["):
            if not isinstance(out, Word):
                raise self.error(f"{show(out)} is no word")
            at = self.number(self.term())
            out = (
                out.then(Step("put", self.number(self.term()), at))
                if self.take(":=")
                else out.digit(at)
            )
            self.need("]")
        return out

    def atom(self) -> Term:
        if self.pos == len(self.tokens):
            raise self.error("an index term is expected")
        token = self.tokens[self.pos]
        self.pos += 1
        if token.isdigit():
            return num(int(token))
        if token == "(":
            inner = self.term()
            self.need(")")
            return inner
        if token == '""':
            return EMPTY
        if token in _WORD_CALLS and self.take("("):
            inner = self.term()
            self.need(")")
            if not isinstance(inner, Word):
                raise self.error(f"{token} takes a word")
            return inner.then(Step(_WORD_CALLS[token]))
        if token in self.scope:
            return self.scope[token]
        if token in self.counts:
            return var(token)
        if token.isidentifier():
            raise self.error(f"unknown index or count {token!r}")
        raise self.error(f"unexpected {token!r}")


def read_term(text: str, scope: Mapping[str, Term], counts: Collection[str]) -> Term:
    """The index term ``text``."""
    reader = RangeReader(text, scope, counts)
    term = reader.term()
    reader.end()
    return term


def read_cond(text: str, scope: Mapping[str, Term], counts: Collection[str]) -> Cond:
    """The condition ``text``."""
    reader = RangeReader(text, scope, counts)
    cond = reader.cond()
    reader.end()
    return cond


def split_top(text: str) -> list[str]:
    """``text`` split at the commas outside brackets."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        depth += (ch in "([{") - (ch in ")]}")
        if ch == "," and depth == 0:
            out.append(text[start:i].strip())
            start = i + 1
    out.append(text[start:].strip())
    return out


_WHEN = re.compile(r"\bwhen\b")
_IN = re.compile(r"(?P<name>[A-Za-z_]\w*)\s+in\s+(?P<base>\w+)\s*\^(?P<size>.+)")
_FIRST = re.compile(r"\s*(?P<name>[A-Za-z_]\w*)\s*<")


def split_when(text: str) -> tuple[str, str | None]:
    """``text`` before and after ``when``."""
    parts = _WHEN.split(text)
    if len(parts) > 2:
        raise RangeTextError(f"{text!r} has two 'when'")
    return parts[0].strip(), parts[1].strip() if len(parts) == 2 else None


def read_range(text: str, parent: Range, counts: Collection[str]) -> Range:
    """``RANGES [when COND]`` added to the indices of ``parent``."""
    body, when = split_when(text)
    scope: dict[str, Term] = dict(zip(parent.names, parent.vars, strict=True))
    guard = [parent.guard]

    def add(name: str, term: Term) -> None:
        if name in counts or name in _RESERVED:
            raise RangeTextError(f"{text.strip()!r}: the index {name!r} is a count or a keyword")
        scope[name] = term

    for item in split_top(body):
        if (word := _IN.fullmatch(item)) is not None:
            if word["name"] in scope:
                raise RangeTextError(f"{text.strip()!r}: index {word['name']!r} appears twice")
            size, base = (read_term(word[k], scope, counts) for k in ("size", "base"))
            if isinstance(size, Word) or isinstance(base, Word):
                raise RangeTextError(f"{item!r}: a length and a base are numbers")
            add(word["name"], Word(word["name"], size, base))
            guard.append(at_most(num(0), size))
            continue
        first = _FIRST.match(item)
        new = [
            t
            for t in dict.fromkeys(_tokens(item))
            if t.isidentifier() and t not in scope and t not in counts and t not in _RESERVED
        ]
        for name in new:
            add(name, var(name))
        if first is not None and first["name"] in new:
            guard.append(at_most(num(0), var(first["name"])))
        guard.append(read_cond(item, scope, counts))
    if when is not None:
        guard.append(read_cond(when, scope, counts))
    out = Range(tuple(scope.values()), both(*guard))
    if (lost := unbounded(out)) is not None:
        raise RangeTextError(
            f"{text.strip()!r}: the index {lost!r} needs a lower and an upper bound"
        )
    return out


_RESERVED = frozenset({"and", "or", "not", "in", "when", "as", "rev", "init", "tail", "val"})

__all__ = [
    "FALSE",
    "TRUE",
    "RangeReader",
    "RangeTextError",
    "read_cond",
    "read_range",
    "read_term",
    "split_top",
    "split_when",
]
