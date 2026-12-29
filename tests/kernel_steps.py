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

"""Evaluates both sides of every theorem the kernel builds at small values, and the diagrams an
induction takes from the claim."""

from __future__ import annotations

import itertools
import math
import re
import time
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from typing import Any, Self

import numpy as np
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.bangbox import index_symbols
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.mixed import double, is_pure
from archytaszx.semantics import kernel
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import _free_symbols, _symbol_table
from archytaszx.semantics.prove import InductionSide

COUNTS = (1, 2, 0, 3)
DIMS = (2, 3)
OTHERS = (sp.Rational(1, 2), sp.Rational(2, 7), sp.Rational(3, 5))
LARGEST = 1 << 14
"""The most entries of a tensor contracted here."""

_Point = dict[str, Any]


def value(d: Diagram, point: _Point, channel: bool = False) -> Any:
    """The tensor of ``d`` at ``point``, of its double for a ``channel``."""
    names = frozenset().union(*_free_symbols(d)) - index_symbols(d)
    plain = instantiate(d, {n: v for n, v in point.items() if n in names})
    plain = double(plain) if channel else plain
    return np.asarray(contract(plain, max_elements=LARGEST).tensor)


def points(
    *sides: Diagram, floors: dict[str, int] | None = None, more: tuple[str, ...] = ()
) -> Iterator[_Point]:
    """Small values of every symbol of ``sides`` and of the counts ``more``, the counts from
    ``floors``."""
    groups = [[g - index_symbols(d) for g in _free_symbols(d)] for d in sides]
    counts = sorted({n for g in groups for n in g[1]} | set(more))
    dims = sorted({n for g in groups for n in g[0]} - set(counts))
    others = sorted({n for g in groups for n in g[2]} - set(counts) - set(dims))
    whole = {n for n, found in _symbol_table(*sides).items() if any(s.is_integer for s in found)}
    sizes = [n for n in others if n in whole]
    rest = dict(zip((n for n in others if n not in whole), itertools.cycle(OTHERS)))
    low = floors or {}
    lows = [low.get(n, 0) for n in counts]
    large = [[max(low.get(n, 0) - DIMS[0], 0) + v for v in DIMS] for n in [*dims, *sizes]]
    for size in itertools.product(*large):
        for count in itertools.product(COUNTS, repeat=len(counts)):
            yield {
                **rest,
                **dict(zip([*dims, *sizes], size, strict=True)),
                **{n: lo + v for n, lo, v in zip(counts, lows, count, strict=True)},
            }


def _floors(t: kernel.Theorem) -> dict[str, int]:
    """The least value of each symbol under the conditions of ``t``."""
    out = {c.symbol: int(c.c) for c in t.domain if c.form in ("ge", "eq", "affine")}
    for c in t.domain:
        if c.fresh and c.fresh_domain is not None and c.fresh_domain.lo is not None:
            out[c.fresh] = math.ceil(c.fresh_domain.lo)
    for text in t.assumptions:
        found = re.fullmatch(r"(\d+) <= (\w+)", text)
        if found:
            out[found[2]] = max(int(found[1]), out.get(found[2], 0))
    return out


def _meets(t: kernel.Theorem, at: _Point) -> bool:
    """Whether ``at`` lies in every condition of ``t`` on a symbol it holds and meets every
    equation it assumes."""
    for text in t.assumptions:
        left, equal, right = text.partition(" = ")
        if equal and sp.sympify(left, locals=at) != sp.sympify(right, locals=at):
            return False
    return all(c.contains(at[c.symbol]) for c in t.domain if c.symbol in at) and all(
        c.fresh_domain.contains(at[c.fresh])
        for c in t.domain
        if c.fresh in at and c.fresh_domain is not None
    )


@dataclass
class Steps:
    """Records what became of each theorem built while open: ``held`` and ``open`` by the kind
    of its inference, ``false`` with the kind and the point."""

    most: int = 4
    seconds: float = 1.0
    held: Counter[str] = field(default_factory=Counter)
    open: Counter[str] = field(default_factory=Counter)
    false: list[tuple[str, _Point, Diagram, Diagram]] = field(default_factory=list)
    seen: set[tuple[object, ...]] = field(default_factory=set)
    kept: list[Diagram] = field(default_factory=list)

    def __enter__(self) -> Self:
        theorem: Any = kernel.Theorem
        self.saved = begin = theorem.__init__

        def init(it: Any, *args: Any, **kw: Any) -> None:
            begin(it, *args, **kw)
            self.theorem(it)

        theorem.__init__ = init
        return self

    def __exit__(self, *_: object) -> None:
        theorem: Any = kernel.Theorem
        theorem.__init__ = self.saved

    def theorem(self, t: kernel.Theorem) -> None:
        """Evaluates ``t`` and, for an induction, what it takes from the claim."""
        kind = t.inference.kind
        if kind == "rule":
            kind = f"rule {t.inference.rule}"
        floors = _floors(t)
        given = (*t.assumptions, *(repr(c) for c in t.domain))
        if any(not re.fullmatch(r"\d+ <= \w+|[^=<>]+ = [^=<>]+", x) for x in t.assumptions):
            self.open[f"{kind}, under {t.assumptions}"] += 1
            return
        if t.assumptions or any(c.form != "ge" for c in t.domain):
            kind += ", under a condition"
        self.pair(kind, t.lhs, t.rhs, floors=floors, keep=lambda at: _meets(t, at), given=given)
        if t.inference.kind == "induction":
            data: Any = t.inference.data
            index, k = data["index"], data["step"]
            own, other = t.lhs, t.rhs
            if data["side"] is not InductionSide.START:
                own, other = other, own
            low = {**floors, k: floors.get(index, 0)}
            for name, whole, piece, more in (
                ("peeled", own, data["peeled"], 1),
                ("peeled", other, data["other_peeled"], 1),
                ("hypothesis", own, data["own_k"], 0),
                ("hypothesis", other, data["other_k"], 0),
            ):
                self.pair(f"induction, {name}", whole, piece, (index, k, more), low)
            self.pair("induction, replaced", data["exposed"], data["replaced"], floors=low)

    def pair(
        self,
        kind: str,
        x: Diagram,
        y: Diagram,
        shift: tuple[str, str, int] | None = None,
        floors: dict[str, int] | None = None,
        keep: Callable[[_Point], bool] = lambda _: True,
        given: tuple[str, ...] = (),
    ) -> None:
        """Evaluates ``x`` and ``y`` at the points that ``keep`` accepts; with ``shift``
        ``(a, b, c)`` ``x`` is taken at a = b + c."""
        key = (kind, id(x), id(y), shift, given, *sorted((floors or {}).items()))
        if key in self.seen:
            return
        self.seen.add(key)
        self.kept += [x, y]
        held, began = 0, time.monotonic()
        channel = not (is_pure(x) and is_pure(y))
        for at in points(x, y, floors=floors, more=() if shift is None else (shift[1],)):
            left = at
            if shift is not None:
                a, b, c = shift
                left = {**at, a: at[b] + c}
            try:
                if not keep(at):
                    continue
                u, v = value(x, left, channel), value(y, at, channel)
            except Exception:  # noqa: BLE001
                u = v = None
            if u is not None and v is not None:
                size = max(1.0, float(np.abs(u).max(initial=0)))
                if u.shape != v.shape or not np.allclose(u, v, atol=1e-8 * size):
                    self.false.append((kind, at, x, y))
                    return
                held += 1
            if held >= self.most or time.monotonic() - began > self.seconds:
                break
        (self.held if held else self.open)[kind] += 1


__all__ = ["Steps", "points", "value"]
