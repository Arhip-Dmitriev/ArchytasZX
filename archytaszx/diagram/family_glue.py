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

"""Diagrams with general boxes put into a context, and at other values of their counts.

A :class:`Context` is a diagram whose last boundary items are inner: each joins its slots to
boundary slots of one of the diagrams put in, named by the item and the index terms there.
:func:`glue` builds the whole as one family.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import TypeAlias

from archytaszx.diagram.family_moves import (
    Key,
    MoveError,
    _draft,
    _family,
    _own,
    _Piece,
    _reading,
    reading_parts,
)
from archytaszx.diagram.general import (
    Family,
    GeneralDiagram,
    _scalar_read,
    general_issues,
    node_read,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.links import Wires
from archytaszx.diagram.ranges import (
    Cond,
    Term,
    Values,
    names_of,
    negated,
    satisfiable,
    subst_term,
    words_of,
)


@dataclass(frozen=True)
class Slots:
    """The boundary slots ``terms`` of item ``item`` of the diagram put in at place ``part``."""

    part: int
    item: int
    terms: tuple[Term, ...] = ()


@dataclass(frozen=True)
class Context:
    """``around`` with its last ``len(inner)`` boundary items joined to the slots ``inner``."""

    around: GeneralDiagram
    inner: tuple[Slots, ...]


def glue(context: Context, parts: Sequence[Diagram]) -> GeneralDiagram:
    """``context`` with ``parts`` in it; MoveError unless every boundary slot of every part is
    joined exactly once."""
    k = _draft(context.around)
    if any(d.parameters or d.divisors for d in (context.around, *parts)):
        raise MoveError("a parameter with a value, or a divisor")
    items = [i for i, w in enumerate(k.wires) if w.kind != "link"]
    if len(context.inner) > len(items):
        raise MoveError("more inner items than boundary items")
    inner = items[len(items) - len(context.inner) :]
    drafts = [_draft(d) for d in parts]
    readings = dict(k.readings)
    slots: list[list[Wires[Key]]] = []
    pieces, boxes = list(k.pieces), list(k.boxes)
    links: list[Wires[Key]] = []
    scalar = k.scalar
    for n, d in enumerate(drafts):
        if (d.counts, d.dims) != (k.counts, k.dims) or satisfiable(k.assumed, negated(d.assumed)):
            raise MoveError("a part with other counts, or with conditions the context lacks")
        for name, reading in d.readings:
            if readings.setdefault(name, reading) != reading:
                raise MoveError(f"two meanings of {name}")
        wires = [_keyed(w, n) for w in d.wires]
        slots.append([w for w in wires if w.kind != "link"])
        links += [w for w in wires if w.kind == "link"]
        pieces += [_shifted(p, n, len(boxes)) for p in d.pieces]
        up = len(boxes)
        boxes += [replace(b, parent=None if b.parent is None else b.parent + up) for b in d.boxes]
        scalar = scalar * d.scalar
    for i, to in zip(inner, context.inner, strict=True):
        w = k.wires[i]
        if not (0 <= to.part < len(parts) and 0 <= to.item < len(slots[to.part])):
            raise MoveError("no boundary item at this position")
        x = slots[to.part][to.item]
        known = {*k.counts, *k.dims, *w.range.names}
        if not frozenset[str]().union(*map(names_of, to.terms)) <= known:
            raise MoveError(f"{w.text}: a name that is no index of it")
        if satisfiable(k.assumed, _own(w.range), negated(x.range.at(to.terms))):
            raise MoveError(f"{w.text}: a slot outside the range of {x.text!r}")
        if w.kind == x.kind:
            raise MoveError(f"{w.text}: two ends on one side")
        values = x.range.bind(to.terms)
        key, terms = x.ends[0]
        end = key, tuple(subst_term(t, values) for t in terms)
        links.append(Wires("link", w.range, (w.ends[0], end), f"slot {w.text}"))
    names = {n for n, _ in readings.items()} | set(k.counts) | set(k.dims)
    if names & {n for b in boxes for n in b.range.names}:
        raise MoveError("an index with the name of a reading or a count")
    k.wires = [w for i, w in enumerate(k.wires) if i not in inner] + links
    k.pieces, k.boxes, k.scalar = pieces, boxes, scalar
    k.readings = tuple(readings.items())
    return k.finish()


_Keys: TypeAlias = tuple[str, int, Key]


def _keyed(w: Wires[Key], n: int) -> Wires[Key]:
    ends: tuple[tuple[_Keys, tuple[Term, ...]], ...] = tuple((("part", n, k), t) for k, t in w.ends)
    return Wires(w.kind, w.range, ends, w.text)


def _shifted(piece: _Piece, n: int, up: int) -> _Piece:
    """``piece`` of part ``n``, its boxes ``up`` places later."""
    ports = [
        replace(p, key=("part", n, p.key), box=None if p.box is None else p.box + up)
        for p in piece.ports
    ]
    return replace(piece, home=None if piece.home is None else piece.home + up, ports=ports)


def _fixed_words(f: Family) -> frozenset[str]:
    """The names the sizes and bases of the words that no index binds read."""
    inner = frozenset(f.indices)
    found: list[tuple[Term | Cond, frozenset[str]]] = [(c, frozenset()) for c in f.stated]
    found += [(b.range.guard, inner) for b in f.boxes]
    for w in f.wires:
        own = inner.union(w.range.names)
        found += [(w.range.guard, own), *((t, own) for _, terms in w.ends for t in terms)]
    for _, reading in f.readings:
        found += [(part, inner) for part in reading_parts(reading)]
    out = frozenset[str]()
    for item, bound in found:
        for word in words_of(item):
            if word.name not in bound:
                out |= names_of(word.size) | names_of(word.base)
    return out


def at_terms(diagram: Diagram, values: Values, stated: Sequence[Cond]) -> GeneralDiagram:
    """``diagram`` with terms over counts put for counts, all at once, under the conditions
    ``stated``."""
    f = _family(diagram)
    if diagram.parameters or diagram.divisors:
        raise MoveError("a parameter with a value, or a divisor")
    if not values.keys() <= set(f.counts):
        raise MoveError("a value for a name that is no count")
    if not frozenset[str]().union(*map(names_of, values.values())) <= set(f.counts):
        raise MoveError("a value that reads another name than a count")
    moved = {n for n, t in values.items() if t.name != n}
    if _fixed_words(f) & moved:
        raise MoveError("a fixed word changes with a count")
    scalar = _scalar_read(diagram.scalar, values)
    assert scalar is not None
    family = replace(
        f,
        stated=tuple(stated),
        nodes=tuple((name, node_read(node, values)) for name, node in f.nodes),
        boxes=tuple(
            replace(
                b,
                range=b.range.given(values),
                copy_scalar=_scalar_read(b.copy_scalar, values),
            )
            for b in f.boxes
        ),
        wires=tuple(w.given(values) for w in f.wires),
        readings=tuple((n, _reading(r, values)) for n, r in f.readings),
    )
    out = GeneralDiagram(family, scalar, {})
    if issues := general_issues(out):
        raise MoveError("; ".join(issues))
    return out


@dataclass(frozen=True)
class Branch:
    """The values ``put`` of the counts under the conditions ``when``, proved from the values
    ``points``, terms over the same counts, each put into ``context`` at its place."""

    put: Values
    when: Cond
    points: tuple[Values, ...]
    context: Context


__all__ = ["Branch", "Context", "Slots", "at_terms", "glue"]
