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
from collections.abc import Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, Self

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.phase import INDEX, INDEX2
from archytaszx.semantics.defined import Defined, needed_conditions

if TYPE_CHECKING:
    from archytaszx.diagram.graph import Diagram
    from archytaszx.semantics.restrict import Clause

__all__ = [
    "Bound",
    "Hypothesis",
    "LeanText",
    "binders",
    "bound",
    "carry",
    "held",
    "hypotheses",
    "own_symbols",
    "typed",
    "unstated",
    "with_left_out",
    "written",
]

Names = Mapping[str, tuple[str, str]]
"""The Lean name and type, ``ℕ``, ``ℝ`` or ``ℂ``, per symbol."""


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


def written(c: Defined, names: Names) -> str:
    """The condition ``c`` as a Lean proposition, empty when it reads a symbol without a name or
    has no exact form."""
    from archytaszx.semantics.lean_net import NetUnsupported, _Export

    if not c.free_symbols <= names.keys():
        return ""
    out = _Export(lambda d: "")
    out.sym.params.update(names)
    out.sc.nats |= {raw for raw, (_, kind) in names.items() if kind == "ℕ"}
    try:
        return out.condition(c)
    except NetUnsupported:
        return ""


def hypotheses(conditions: Iterable[Defined], names: Names, start: int = 0) -> list[Hypothesis]:
    """The ``conditions`` as hypotheses ``h_def`` numbered from ``start``, those :func:`written`
    has no text for left out."""
    out: list[Hypothesis] = []
    for c in conditions:
        name, point = f"h_def{start + len(out)}", c.excluded
        lean, kind = ("", "") if point is None else names.get(str(point[0].name), ("", ""))
        if point is not None and kind == "ℕ":
            if point[1] >= 0:
                out.append(bound(name, lean, point[0], "≠", int(point[1])))
        elif text := written(c, names):
            out.append(Hypothesis(name, text, (c,)))
    return out


def typed(nats: Mapping[str, str], reals: Mapping[str, str]) -> dict[str, tuple[str, str]]:
    """The :data:`Names` of natural and of real symbols."""
    return {x: (t, "ℕ") for x, t in nats.items()} | {x: (t, "ℝ") for x, t in reals.items()}


def own_symbols(
    pair: tuple[Diagram, Diagram], names: Names, taken: Collection[str] = ()
) -> dict[str, tuple[str, str]]:
    """Lean names, apart from ``names`` and ``taken``, of the symbols that only the conditions of
    ``pair`` read; the indices of the boxes left out."""
    from archytaszx.semantics.lean_net import parameter_name

    boxes = [b for d in pair if d.family is None for b in d.bang_boxes.values()]
    indices = {str(x) for b in boxes for x in (b.index, b.pair_index) if x is not None}
    indices |= {x for d in pair if d.family is not None for x in d.family.indices}
    out: dict[str, tuple[str, str]] = {}
    exprs = [e for c in needed_conditions(*pair) for e in (c.base, c.exponent) if e is not None]
    for x in sorted({x for e in exprs for x in e.free_symbols} - {INDEX, INDEX2}, key=str):
        raw = str(x.name)
        if raw in {*names, *indices, *out} or (x.is_integer and not x.is_nonnegative):
            continue
        lean = parameter_name(raw)
        while lean in {*taken, *(t for t, _ in (*names.values(), *out.values()))}:
            lean += "'"
        out[raw] = (lean, "ℕ" if x.is_integer else "ℝ" if x.is_real else "ℂ")
    return out


def with_left_out(
    text: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    names: Names,
    assumed: Iterable[Hypothesis] = (),
) -> str:
    """``text``, whose theorem ``name`` binds ``(n : ℕ)`` last and assumes ``assumed``, with the
    conditions of ``pair`` as further hypotheses, their own symbols bound before them."""
    head = re.search(rf"^theorem {re.escape(name)} .*\(n : ℕ\)", text, re.MULTILINE)
    if head is None or not (conditions := needed_conditions(*pair)):
        return text
    more = own_symbols(pair, names)
    given = hypotheses(conditions, {**names, **more})
    if not given:
        return text
    said = binders(more) + "".join(f" {h.printed()}" for h in given)
    return LeanText(text[: head.end()] + said + text[head.end() :], [*assumed, *given])


def binders(names: Names) -> str:
    """``(p_m : ℕ) (s : ℂ)``, each after a blank."""
    return "".join(f" ({x} : {kind})" for x, kind in names.values())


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
    theorem = rf"theorem {re.escape(name)}(?:_diagrams)?(?![\w'.])(.*?)(?::=|\n  \| )"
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
