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

"""The hypotheses of the final theorem of a Lean file as data, and whether they state where the
scalars of its pair are defined."""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, Self

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.semantics.defined import Defined, needed_conditions

if TYPE_CHECKING:
    from archytaszx.diagram.graph import Diagram
    from archytaszx.semantics.restrict import Clause

__all__ = [
    "Bound",
    "Hypothesis",
    "LeanText",
    "bound",
    "carry",
    "held",
    "left_out",
    "unstated",
    "with_left_out",
]


@dataclass(frozen=True)
class Bound:
    """``symbol ≠ value``, ``value < symbol`` or ``value ≤ symbol`` for a symbol of ``type``."""

    symbol: str
    relation: Literal["≠", "<", "≤"]
    value: int
    type: Literal["ℕ", "ℤ"] = "ℕ"

    def text(self, name: str) -> str:
        """The proposition in Lean, the symbol called ``name`` there."""
        if self.relation == "≠":
            return f"{name} ≠ {self.value}"
        return f"{self.value} {self.relation} {name}"

    def implies(self, condition: Defined) -> bool:
        point = condition.excluded
        if point is None or str(point[0].name) != self.symbol:
            return False
        if self.relation == "≠":
            return bool(point[1] == self.value)
        return bool(self.value + (self.relation == "<") > point[1])


@dataclass(frozen=True)
class Hypothesis:
    """The proposition ``text`` a theorem assumes under ``name``, a premise without one, and what
    it says of the symbols of the pair."""

    name: str
    text: str
    facts: tuple[Bound | Defined, ...]

    def printed(self) -> str:
        """The hypothesis as the theorem writes it."""
        return f"({self.name} : {self.text})" if self.name else f"{self.text} →"

    def implies(self, condition: Defined) -> bool:
        return any(
            f.implies(condition) if isinstance(f, Bound) else _same(f, condition)
            for f in self.facts
        )


def bound(
    name: str,
    lean: str,
    symbol: object,
    relation: Literal["≠", "<", "≤"],
    value: int,
) -> Hypothesis:
    """The hypothesis ``name`` that a :class:`Bound` of ``symbol``, a natural number called
    ``lean`` in the file, holds."""
    fact = Bound(str(symbol), relation, int(value))
    return Hypothesis(name, fact.text(lean), (fact,))


class LeanText(str):
    """A Lean file with the hypotheses ``held`` of its final theorem."""

    held: tuple[Hypothesis, ...]

    def __new__(cls, text: str, held: Iterable[Hypothesis] = ()) -> Self:
        out = super().__new__(cls, text)
        out.held = tuple(held)
        return out

    def __reduce__(self) -> tuple[type[LeanText], tuple[str, tuple[Hypothesis, ...]]]:
        """Copies and pickles hold the hypotheses."""
        return LeanText, (str(self), self.held)


def held(source: str) -> tuple[Hypothesis, ...]:
    """The hypotheses handed over with ``source``, none for a plain string."""
    return source.held if isinstance(source, LeanText) else ()


def carry(text: str, source: str) -> str:
    """``text``, made from ``source``, with the hypotheses of ``source``."""
    return LeanText(text, source.held) if isinstance(source, LeanText) else text


def left_out(pair: tuple[Diagram, Diagram], names: Mapping[str, str]) -> list[Hypothesis]:
    """The hypotheses ``h_def`` for the single values at which ``pair`` is undefined, of the
    counts ``names`` maps to their Lean names; the other conditions are not covered."""
    points = [c.excluded for c in needed_conditions(*pair)]
    kept = [p for p in points if p is not None and str(p[0].name) in names and p[1] >= 0]
    return [bound(f"h_def{i}", names[str(x.name)], x, "≠", int(v)) for i, (x, v) in enumerate(kept)]


def with_left_out(
    text: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    names: Mapping[str, str],
    assumed: Iterable[Hypothesis] = (),
) -> str:
    """``text``, whose theorem ``name`` binds ``(n : ℕ)`` last and assumes ``assumed``, with
    :func:`left_out` as further hypotheses."""
    given = left_out(pair, names)
    head = re.search(rf"^theorem {re.escape(name)} .*\(n : ℕ\)", text, re.MULTILINE)
    if not given or head is None:
        return text
    said = "".join(f" {h.printed()}" for h in given)
    return LeanText(text[: head.end()] + said + text[head.end() :], [*assumed, *given])


def unstated(
    source: str, name: str, pair: tuple[Diagram, Diagram], clauses: Sequence[Clause] = ()
) -> str:
    """The conditions of ``pair`` under ``clauses`` that no hypothesis handed over with ``source``
    implies, empty when none; all of them when a theorem ``name`` or ``name_diagrams`` does not
    hold exactly these hypotheses."""
    conditions = needed_conditions(*pair, clauses)
    if not conditions:
        return ""
    given = held(source)
    if not given or not _printed(source, name, given):
        left = {c.text() for c in conditions}
    else:
        left = {c.text() for c in conditions if not any(h.implies(c) for h in given)}
    return ", ".join(sorted(left))


_WHERE = re.compile(r"\(h_(?:def|base)\w* :|\bDefined\w*(?: [\w']+)* →")


def _printed(source: str, name: str, given: Sequence[Hypothesis]) -> bool:
    """Whether the theorems ``name`` and ``name_diagrams`` in the fewest namespaces hold each
    hypothesis once as printed, and no other one on where a scalar is defined."""
    texts = [h.printed() for h in given]
    own = sum(1 for t in texts if _WHERE.match(t))
    said = _statements(source, name)
    return bool(said) and all(
        all(s.count(t) == 1 for t in texts) and len(_WHERE.findall(s)) == own for s in said
    )


def _statements(source: str, name: str) -> list[str]:
    """The statements of the theorems ``name`` and ``name_diagrams`` of ``source`` that stand in
    the fewest namespaces, comments left out."""
    source = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    theorem = rf"theorem {re.escape(name)}(?:_diagrams)?(?![\w'.])(.*?):="
    found: dict[int, list[str]] = {}
    spaces: list[str] = []
    for m in re.finditer(
        rf"^(?:namespace (\S+)|end (\S+)|{theorem})", source, re.MULTILINE | re.DOTALL
    ):
        if m[1]:
            spaces.append(m[1])
        elif m[2]:
            if spaces and spaces[-1] == m[2]:
                spaces.pop()
        else:
            found.setdefault(sum(s.count(".") + 1 for s in spaces), []).append(m[3])
    return found[min(found)] if found else []


def _same(a: Defined, b: Defined) -> bool:
    """Whether two conditions are one, up to the sign of the base."""
    return (
        a.ranges == b.ranges
        and a.exponent == b.exponent
        and sp.expand(a.base) in (sp.expand(b.base), sp.expand(-b.base))
    )
