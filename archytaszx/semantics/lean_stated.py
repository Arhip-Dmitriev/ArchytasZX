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
from dataclasses import dataclass, replace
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
    "restated",
    "top_binders",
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
    has no text for left out and those of one text joined."""
    out: list[Hypothesis] = []
    for c in conditions:
        name, point = f"h_def{start + len(out)}", c.excluded
        lean, kind = ("", "") if point is None else names.get(str(point[0].name), ("", ""))
        if point is not None and kind == "ℕ":
            if point[1] >= 0:
                out.append(bound(name, lean, point[0], "≠", int(point[1])))
        elif text := written(c, names):
            same = next((i for i, h in enumerate(out) if h.text == text), None)
            if same is None:
                out.append(Hypothesis(name, text, (c,)))
            else:
                out[same] = replace(out[same], facts=(*out[same].facts, c))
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


def top_binders(text: str) -> list[tuple[str, str]]:
    """The names and the type of each binder ``(x y : type)`` of ``text``, nested ones left out."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch == "(":
            depth += 1
            start = i + 1 if depth == 1 else start
        elif ch == ")":
            depth -= 1
            if not depth:
                names, _, kind = text[start:i].partition(" : ")
                out.append((names, kind))
    return out


_BOUND = re.compile(r"(?: \((?:[^()]|\([^()]*\))*\))*(?=\s*:)")
_FORALL = re.compile(r" : (?:∀ \([^()]* : ℕ\), 0 < \w+ → )?∀(?: \([^()]* : [ℕℂ]\))+,")


def restated(
    source: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    named: Mapping[str, str] | None = None,
) -> str:
    """``source`` with the conditions of ``pair`` as hypotheses of its final theorems, which bind
    the symbols of ``pair`` as ``named`` says, without it under their own names; unchanged when a
    symbol has no binder or another theorem reads them."""
    if held(source) or not (conditions := needed_conditions(*pair)):
        return source
    given: list[Hypothesis] = []
    text, passed = source, ""
    for m in reversed(_theorems(source, name)):
        every = _FORALL.match(m[3])
        head = every or _BOUND.match(m[3])
        if head is None:
            return source
        end, bound = head.end(), top_binders(head[0])
        names = _bound_names(bound, pair, named)
        if names is None:
            return source
        more = own_symbols(pair, names, {x for xs, _ in bound for x in xs.split()})
        given = hypotheses(conditions, {**names, **more})
        said = binders(more) + "".join(f" {h.printed()}" for h in given)
        passed = "".join(f" {t}" for t, _ in more.values()) + "".join(f" {h.name}" for h in given)
        at = m.start(3) + end
        rest = text[at:]
        if every:
            said = f" ∀{said},"
            goal, proof = m[3][3:].rstrip(), rest[rest.index(":=") + 2 : rest.index("\n\n")]
            took = re.sub(r"0 < \w+ →", "(h_low : _)", re.sub(r"[∀,]", "", head[0][3:]))
            took = " ".join(xs for xs, _ in top_binders(took))
            rest = (
                f"{rest[: rest.index(':=')]}:=\n  fun {took}{passed} =>\n"
                f"    (show {goal} from{proof}) {took}{rest[rest.index(chr(10) * 2) :]}"
            )
        if m[0].startswith(f"theorem {name}_diagrams"):
            rest = re.sub(rf"\({name}((?: [\w']+)+)\)", rf"({name}\1{passed})", rest)
        text = text[:at] + said + rest
    calls = re.findall(rf"(?<![\w'.])(?<!theorem ){name}(?![\w'.])[^\n]*", _bare(text))
    if not given or any(f"{passed})" not in c for c in calls):
        return source
    return LeanText(text, given)


def _bound_names(
    bound: Sequence[tuple[str, str]],
    pair: tuple[Diagram, Diagram],
    named: Mapping[str, str] | None,
) -> dict[str, tuple[str, str]] | None:
    """The binders, called as ``named`` says or like the symbol, of the symbols that the conditions
    and the sides of ``pair`` read; None when one has none."""
    from archytaszx.diagram.bangbox import free_mult_symbols
    from archytaszx.semantics.check import _diagram_free_symbols
    from archytaszx.semantics.kernel import _var
    from archytaszx.semantics.lean_net import parameter_name

    if any(d.family is not None for d in pair):
        return None
    kinds = {x: kind for names, kind in bound for x in names.split()}
    seen = _diagram_free_symbols(pair[0]) | _diagram_free_symbols(pair[1])
    counts = free_mult_symbols(pair[0]) | free_mult_symbols(pair[1])
    ports = [p for d in pair for v in d.nodes.values() for p in (*v.outputs, *v.inputs)]
    dims = frozenset[str]().union(*(p.dim.free_symbols for p in ports))

    def way(raw: str, kind: str) -> str:
        own = (parameter_name(raw), _var(raw)) if named is None else (named.get(raw, ""),)
        ways = {t for t in own if kinds.get(t) == kind}
        return ways.pop() if len(ways) == 1 else ""

    if not all(way(raw, "ℕ") for raw in (counts | dims) & seen):
        return None
    out: dict[str, tuple[str, str]] = {}
    exprs = [e for c in needed_conditions(*pair) for e in (c.base, c.exponent) if e is not None]
    for x in {x for e in exprs for x in e.free_symbols if str(x.name) in seen}:
        raw = str(x.name)
        for kind in ("ℕ",) if x.is_integer else ("ℝ", "ℂ"):
            if lean := way(raw, kind):
                out[raw] = (lean, kind)
        if raw not in out:
            return None
    return out if len({t for t, _ in out.values()}) == len(out) else None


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


def _bare(source: str) -> str:
    """``source`` with blank comments."""
    return re.sub(r"/-.*?-/", lambda m: " " * len(m[0]), source, flags=re.DOTALL)


def _statements(source: str, name: str) -> list[str]:
    """The statements of :func:`_theorems`."""
    return [m[3] for m in _theorems(source, name)]


def _theorems(source: str, name: str) -> list[re.Match[str]]:
    """The theorems ``name`` and ``name_diagrams`` of ``source`` that stand in the fewest
    namespaces, comments blank, the statement as group 3."""
    source = _bare(source)
    theorem = rf"theorem {re.escape(name)}(?:_diagrams)?(?![\w'.])(.*?)(?::=|\n  \| )"
    found: dict[int, list[re.Match[str]]] = {}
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
            found.setdefault(sum(s.count(".") + 1 for s in spaces), []).append(m)
    return found[min(found)] if found else []


def _same(a: Defined, b: Defined) -> bool:
    """Whether two conditions are one, up to the sign of the base."""
    return (
        a.ranges == b.ranges
        and a.exponent == b.exponent
        and sp.expand(a.base) in (sp.expand(b.base), sp.expand(-b.base))
    )
