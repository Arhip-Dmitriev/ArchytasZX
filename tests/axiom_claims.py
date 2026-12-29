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

"""The axioms of a Lean export against the numeric contraction at small values: each axiom that
equates two diagrams evaluated at counts from its floors and dimensions from 1, and the
hypotheses of an axiom over the tensor semantics against those of the theorem."""

from __future__ import annotations

import itertools
import re
from collections.abc import Iterator
from dataclasses import dataclass, field
from typing import Any, Self

import numpy as np
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.bangbox import index_symbols
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import kernel, lean_net
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import _free_symbols, _symbol_table

COUNTS = 3
"""How many values of each count, from its floor."""

DIMS = (1, 2, 3)
MORE = (4, 5, 6)
"""Further dimensions and integers for sides with a divisor."""

OTHERS = (sp.Rational(1, 2), sp.Rational(2, 7), sp.Rational(3, 5))
"""The values of the first, second and third other parameter."""

LARGEST = 1 << 16
"""The most entries of a tensor contracted here."""

_CLAIM = re.compile(
    r"^axiom (\w+) : (?:\(type_of% @?[\w.]+\) → )?(?:∀ \(([\w ]+) : Nat\), )?"
    r"(?:Defined[^→]* → )*((?:\d+ ≤ \w+ → )*)(.+) = (.+)$",
    re.MULTILINE,
)
_SIDE = re.compile(r"\(?(d\d+)((?: (?:\w+|\([^()]*\)))*)\)?")
_HOLE = re.compile(r"\(\(?((?:hole|slots)\d+)((?: \w+)*)\)? (\(?d\d+.*)\)")


@dataclass
class Report:
    """What became of the axioms of one export: false with a point, true at a number of points,
    not evaluated with the reason."""

    false: dict[str, str] = field(default_factory=dict)
    held: dict[str, int] = field(default_factory=dict)
    open: dict[str, str] = field(default_factory=dict)


class _Watch:
    """Records the opaque writers and the axioms over the semantics while open."""

    def __enter__(self) -> Self:
        self.writers: list[Any] = []
        self.steps: list[tuple[str, Any, Any]] = []
        writer: Any = kernel._Lean
        net: Any = lean_net._Export
        self.saved = writer.__init__, net.axiom
        begin, axiom = self.saved

        def init(it: Any, *args: Any, **kw: Any) -> None:
            begin(it, *args, **kw)
            self.writers.append(it)

        def record(it: Any, stem: str, note: str, a: Any, b: Any, k: Any) -> Any:
            out = axiom(it, stem, note, a, b, k)
            self.steps.append((it.unproved[-1], a.source, b.source))
            return out

        writer.__init__, net.axiom = init, record
        return self

    def __exit__(self, *_: object) -> None:
        writer: Any = kernel._Lean
        net: Any = lean_net._Export
        writer.__init__, net.axiom = self.saved


def _groups(d: Diagram) -> list[frozenset[str]]:
    """The dimensions, multiplicities and other parameters of ``d``, no index symbol."""
    return [group - index_symbols(d) for group in _free_symbols(d)]


def _divides(d: Diagram) -> bool:
    """Whether a phase, a weight or a scalar of ``d`` has a divisor that holds a symbol."""
    parts = [str(d.scalar), *(str(n.phase) for n in d.nodes.values() if n.phase is not None)]
    parts += [str(b.copy_scalar) for b in d.bang_boxes.values() if b.copy_scalar is not None]
    return any(re.search(r"/\s*(?:[^\W\d]|\()|\*\*\s*\(?-", part) for part in parts)


def _value(d: Diagram, point: dict[str, Any]) -> Any:
    names = frozenset().union(*_groups(d))
    plain = instantiate(d, {n: v for n, v in point.items() if n in names})
    return contract(plain, max_elements=LARGEST).tensor


def _points(*sides: Diagram) -> Iterator[dict[str, Any]]:
    """Values of the dimensions, of the integer and of the other parameters."""
    groups = [_groups(d) for d in sides]
    mults = {n for g in groups for n in g[1]}
    dims = sorted({n for g in groups for n in g[0]} - mults)
    others = sorted({n for g in groups for n in g[2]} - mults - set(dims))
    whole = {n for n, found in _symbol_table(*sides).items() if any(s.is_integer for s in found)}
    rest = dict(zip((n for n in others if n not in whole), itertools.cycle(OTHERS)))
    sizes = [n for n in others if n in whole]
    first = (*DIMS, *MORE) if any(map(_divides, sides)) else DIMS
    for values in itertools.product(first, repeat=len(dims) + len(sizes)):
        yield {**dict(zip([*dims, *sizes], values, strict=True)), **rest}


_Pairs = Iterator[tuple[Diagram, Diagram, dict[str, Any], dict[str, Any]]]


def _check(report: Report, name: str, pairs: _Pairs) -> None:
    """Evaluates both sides at each point; a point where a side has no value is left out."""
    held, last = 0, "no point"
    for x, y, px, py in pairs:
        try:
            a, b = _value(x, px), _value(y, py)
        except Exception as exc:  # noqa: BLE001
            last = f"{type(exc).__name__}: {exc}"[:160]
            continue
        if not _same(np.asarray(a), np.asarray(b)):
            report.false[name] = f"{px} {py}"
            return
        held += 1
    if held:
        report.held[name] = held
    else:
        report.open[name] = last


def _opaque(writer: Any, source: str, report: Report) -> None:
    table = {name: (d, params) for d, name, params in writer.diagrams}
    holes: dict[str, list[tuple[str, str, str, list[str], dict[str, int]]]] = {}
    for text in writer.decls:
        found = _CLAIM.search(text)
        if found is None or found[0] not in source:
            continue
        name, binders, floors, lhs, rhs = found.groups()
        names = (binders or "").split()
        low = {v: int(lo) for lo, v in re.findall(r"(\d+) ≤ (\w+) → ", floors)}
        least = {v: low.get(v, 0) for v in names}
        if hole := _HOLE.fullmatch(rhs):
            holes.setdefault(hole[1], []).append((name, lhs, hole[3], hole[2].split(), least))
            continue
        read = _read(table, lhs, rhs)
        if read is None:
            report.open[name] = "not read"
            continue
        _check(report, name, ((x, y, px, py) for (x, y), (px, py) in _applied(*read, least)))
    for plugs in holes.values():
        _context(report, table, plugs)


_Table = dict[str, tuple[Diagram, tuple[str, ...]]]
_Read = tuple[list[Diagram], list[tuple[str, ...]], list[list[str]]]


def _read(table: _Table, *sides: str) -> _Read | None:
    """The diagrams of the sides, their parameters and the arguments given to them."""
    found = [_SIDE.fullmatch(s) for s in sides]
    if any(s is None or s[1] not in table for s in found):
        return None
    drawn = [table[s[1]] for s in found if s]
    args = [re.findall(r"\w+|\([^()]*\)", s[2]) for s in found if s]
    return [d for d, _ in drawn], [ps for _, ps in drawn], args


def _context(
    report: Report, table: _Table, plugs: list[tuple[str, str, str, list[str], dict[str, int]]]
) -> None:
    """Evaluates the two axioms of a context: where the two regions have one value, the two
    diagrams around them have one value."""
    names = " ".join(p[0] for p in plugs)
    read = _read(table, *(s for p in plugs for s in p[1:3])) if len(plugs) == 2 else None
    if read is None or plugs[0][3:] != plugs[1][3:]:
        report.open[names] = "not read"
        return
    held, last = 0, "no point"
    for drawn, at in _applied(*read, plugs[0][4]):
        try:
            whole, region, whole2, region2 = (
                np.asarray(_value(d, p)) for d, p in zip(drawn, at, strict=True)
            )
        except Exception as exc:  # noqa: BLE001
            last = f"{type(exc).__name__}: {exc}"[:160]
            continue
        if not _same(region, region2):
            last = "the regions differ"
        elif not _same(whole, whole2):
            report.false[names] = f"{at[0]} {at[2]}"
            return
        else:
            held += 1
    if held:
        report.held[names] = held
    else:
        report.open[names] = last


def _same(a: Any, b: Any) -> bool:
    """Equal shapes and entries, up to rounding."""
    size = max(1.0, float(np.abs(a).max(initial=0)), float(np.abs(b).max(initial=0)))
    return a.shape == b.shape and np.allclose(a, b, atol=1e-8 * size)


def _applied(
    sides: list[Diagram],
    params: list[tuple[str, ...]],
    args: list[list[str]],
    floors: dict[str, int],
) -> Iterator[tuple[list[Diagram], list[dict[str, Any]]]]:
    """The sides and the point of each at its arguments, for the counts from ``floors``."""
    for counts in itertools.product(*(range(lo, lo + COUNTS) for lo in floors.values())):
        at = dict(zip(floors, counts, strict=True))
        own = [
            {p: int(sp.sympify(a, locals=at)) for p, a in zip(ps, some, strict=True)}
            for ps, some in zip(params, args, strict=True)
        ]
        for rest in _points(*sides):
            yield sides, [{**rest, **values} for values in own]


def hypotheses(statement: str) -> list[str]:
    """The binders ``(h : P)`` of a statement whose names begin with ``h``."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(statement):
        if c == "(":
            start = i if depth == 0 else start
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0 and re.match(r"\(h\w* :", statement[start : i + 1]):
                out.append(statement[start : i + 1])
        elif c == ":" and depth == 0:
            break
    return out


def unstated(source: str) -> list[str]:
    """The axioms that leave out a hypothesis of ``main`` or, over opaque diagrams, a
    ``Defined`` whose counts they hold."""
    if given := re.findall(r"^axiom (Defined\w*) : (.*)$", source, re.MULTILINE):
        reads = {name: set(name.split("_")[1:]) for name, _ in given}
        out = []
        for name, claim in re.findall(r"^axiom (\w+) : (.* = .*)$", source, re.MULTILINE):
            bound = re.search(r"∀ \(([\w ]+) : Nat\)", claim)
            held = set(bound[1].split()) if bound else set()
            due = [d for d, read in reads.items() if read <= held]
            out += [name] if any(not re.search(rf"\b{d}\b", claim) for d in due) else []
        return out
    main = re.search(r"^theorem main (.*?) :=", source, re.MULTILINE | re.DOTALL)
    if main is None:
        return []
    needed = hypotheses(main[1])
    return [
        line.split()[1]
        for line in re.findall(r"^axiom unproved_.*$", source, re.MULTILINE)
        if any(h not in line for h in needed)
    ]


def judge(watch: _Watch, source: str) -> Report:
    """What became of the axioms of ``source``, written while ``watch`` was open."""
    report = Report()
    for name, x, y in watch.steps:
        if f"\naxiom {name} " in source:
            if x is None or y is None:
                report.open[name] = "no diagram"
            else:
                _step(report, name, x, y)
    for writer in watch.writers:
        _opaque(writer, source, report)
    return report


def examine(theorem: kernel.Theorem, semantic: bool = True) -> tuple[str, Report]:
    """The export of ``theorem`` and what became of its axioms."""
    with _Watch() as watch:
        source = kernel.lean(theorem, semantic=semantic)
    return source, judge(watch, source)


def _step(report: Report, name: str, x: Diagram, y: Diagram) -> None:
    """Evaluates the diagrams of a step with their own scalars."""
    counts = sorted({n for d in (x, y) for n in _free_symbols(d)[1]})

    def pairs() -> _Pairs:
        for values in itertools.product(range(COUNTS), repeat=len(counts)):
            for rest in _points(x, y):
                point = {**rest, **dict(zip(counts, values, strict=True))}
                yield x, y, point, point

    _check(report, name, pairs())


__all__ = ["Report", "examine", "hypotheses", "judge", "unstated"]
