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

"""The text of a :mod:`~archytaszx.semantics.lean_pattern` or
:mod:`~archytaszx.semantics.lean_affine` export compared with its two diagrams.

:func:`compare` reads the definitions and the statement back out of the text: nodes by their number,
phases as turns per label, wires, open legs, boxes, links, counts and scalars. A node of the text
that the diagram does not have must be a ``Z(1 -> 1)`` without phase, read as a wire."""

from __future__ import annotations

import ast
import re
from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from archytaszx.algebra.laurent import Laurent, LaurentRing, split_turns
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.open_width import S, W

Port = tuple[int, bool, int]
"""Node, output or not, place."""

Phase = dict[int, tuple[Fraction, dict[str, Fraction]]]
"""Label to turns and multiples of the symbols, where they are not zero."""

_SIDE = re.compile(
    r"^def F(\w) : FamDiagram where\n  base := \{\n    nodes := (.*),\n    wires := (.*),\n"
    r"    outs := (.*),\n    ins := (.*),\n    boxes := (.*) \}\n  links := (.*)$",
    re.MULTILINE,
)
_COPIES = re.compile(
    r"^def c(\w) : Cn := \{ a := (\d+), b := (\d+)(?:, g0 := (.*), g1 := (.*))? \}$", re.MULTILINE
)
_CAL = re.compile(
    r"^def cal : Cal where\n  dims := \[\]\n  tab := (.*)\n  M := (\d+)\n  phi := .*$", re.MULTILINE
)
_MAIN = re.compile(
    r"^theorem (\S+) (?:\(([^:()]*) : ℝ\) )?\(d : ℕ\) \(hd : (\d+) ≤ d\) \(n : ℕ\) :\n"
    r"    DEqual \(env cal d (\[.*\])\) (1|\(sca .*\)) \(FL\.famExpand (.*)\)\n"
    r"      (1|\(sca .*\)) \(FR\.famExpand (.*)\) := by$",
    re.MULTILINE,
)
_COUNT = re.compile(r"\(?(?:(\d+) \* )?n(?: \+ (\d+))?\)?\Z")


def _value(text: str) -> Any:
    """A Lean literal as Python tuples, lists, names and numbers."""
    text = re.sub(r"\.([A-Z]\w*)", r"'\1'", text)
    text = text.replace("⟨", "(").replace("⟩", ",)")
    for lean, python in (("true", "True"), ("false", "False"), ("none", "None")):
        text = re.sub(rf"\b{lean}\b", python, text)
    return ast.literal_eval(text)


def _port(ref: PortRef) -> Port:
    return (int(ref.node_id), ref.direction is Direction.OUTPUT, ref.index)


def _need(same: bool, what: str) -> None:
    """:class:`NetUnsupported` naming ``what`` unless ``same``."""
    if not same:
        raise NetUnsupported(f"the written text differs from the pair in {what}")


def _one(found: Sequence[Any], what: str) -> Any:
    """The only element of ``found``."""
    _need(len(found) == 1, what)
    return found[0]


def _joined(ends: Sequence[tuple[Any, Any]], added: set[int]) -> dict[Any, Any]:
    """Each end to its partner, the nodes ``added`` read as wires."""
    out: dict[Any, Any] = {}
    for a, b in ends:
        _need(a not in out and b not in out and a != b, "a leg that is joined twice")
        out[a], out[b] = b, a
    for x in added:
        a, b = out.pop((x, True, 0), None), out.pop((x, False, 0), None)
        _need(a is not None and b is not None, "an open leg of a node of the text")
        _need(a != (x, False, 0), "a ring of the text")
        out[a], out[b] = b, a
    return out


def _nodes(found: Sequence[Any], diagram: Diagram, tab: Sequence[Phase]) -> set[int]:
    """The nodes of the text compared with those of ``diagram``: the added ones."""
    nodes = {x[0]: x[1:] for x in found}
    _need(len(nodes) == len(found), "its node numbers")
    _need(all(x[3] < len(tab) for x in found), "a phase that its table does not have")
    for nid, node in diagram.nodes.items():
        kind, dim, at, outs, ins = nodes.pop(int(nid), (None,) * 5)
        _need(kind == node.generator_type.name, f"the kind of node {nid}")
        _need(dim == 0 and not any(outs) and not any(ins), f"a dimension of node {nid}")
        _need((len(outs), len(ins)) == (len(node.outputs), len(node.inputs)), f"node {nid}'s legs")
        phase: Phase = {}
        if node.phase is not None:
            turns = {
                int(k): split_turns(v.to_sympy_turns()) for k, v in node.phase.entries().items()
            }
            phase = {k: (c % 1, ks) for k, (c, ks) in turns.items() if c % 1 or ks}
        _need(phase == tab[at], f"the phases of node {nid}")
    for x, (kind, dim, at, outs, ins) in nodes.items():
        plain = (kind, dim, outs, ins) == ("Z", 0, [0], [0]) and not tab[at]
        _need(plain, f"node {x}, which only the text has")
    return set(nodes)


def _number(text: str | None, ring: LaurentRing) -> Laurent:
    """A scalar ``(El, denominator)`` of the text."""
    if text is None:
        return ring.one
    numbers, den = _value(text)
    symbols = [x for x in ring.names if x not in (W, S)]
    units = [(W, 1), (S, 1), *((x, ring.scale) for x in symbols)]
    terms = []
    for ks, cs in numbers:
        parts = {x: Fraction(k, by) for (x, by), k in zip(units, ks, strict=False) if k}
        terms.append((Cyclo(ring.m, {i: Fraction(c, den) for i, c in enumerate(cs) if c}), parts))
    return bw.element(ring, terms)


def _side(
    found: Sequence[str],
    copies: Sequence[str],
    diagram: Diagram,
    numbers: tuple[Laurent, Laurent],
    tab: Sequence[Phase],
) -> None:
    """One side of the text compared with ``diagram``."""
    nodes, wires, outs, ins, boxes, links = map(_value, found)
    added = _nodes(nodes, diagram, tab)
    opened = [*diagram.boundary_outputs, *diagram.boundary_inputs]
    ends: list[tuple[Any, Any]] = [(_port(w.a), _port(w.b)) for w in diagram.wires]
    ends += [(_port(r), ("open", i)) for i, r in enumerate(opened)]
    read = [*wires, *((x, ("open", i)) for i, x in enumerate([*outs, *ins]))]
    read += [pair for l1, l2, e1, e2 in links for pair in ((l1, e1), (l2, e2))]
    _need(len(outs) == len(diagram.boundary_outputs), "its open legs")
    _need(_joined(ends, set()) == _joined(read, added), "its wires and open legs")
    kept = diagram.bang_boxes.values()
    _need([x[0] for x in boxes] == list(range(len(boxes))), "its box numbers")
    _need(
        sorted((sorted(x[3]), *x[1:3], x[4]) for x in boxes)
        == sorted((sorted(map(int, b.node_scope)), 0, None, []) for b in kept),
        "its boxes",
    )
    _need(
        sorted((l1, l2) for l1, l2, _e1, _e2 in links)
        == sorted((_port(p), _port(q)) for b in kept for p, q in b.links),
        "its links",
    )
    a, b, start, ratio = copies
    for box in kept:
        name = _one(sorted(box.multiplicity.free_symbols), "its count")
        _need(bw._linear(box.multiplicity.to_sympy(), name) == (int(a), int(b)), "its count")
    ring = numbers[0].ring
    _need(_number(start or None, ring) == numbers[0], "its scalar")
    _need(_number(ratio or None, ring) == numbers[1], "its scalar per count")


def compare(
    source: str,
    diagrams: tuple[Diagram, Diagram],
    numbers: tuple[tuple[Laurent, Laurent], tuple[Laurent, Laurent]],
    least: int,
) -> None:
    """:class:`NetUnsupported` naming the first place where ``source`` is not about the pair
    with the scalars ``numbers`` at 0 and per count from the dimension ``least`` on."""
    ring = numbers[0][0].ring
    symbols = [x for x in ring.names if x not in (W, S)]
    table, order = _one(_CAL.findall(source), "its phases")
    _need(int(order) == ring.m, "the order of its root of unity")
    tab: list[Phase] = [
        {
            k: (
                Fraction(e, ring.m) % 1,
                {x: Fraction(c, ring.scale) for x, c in zip(symbols, ks, strict=False) if c},
            )
            for k, (e, ks) in enumerate(row)
            if e % ring.m or any(ks)
        }
        for row in _value(table)
    ]
    sides = {x[0]: x[1:] for x in _SIDE.findall(source)}
    copies = {x[0]: x[1:] for x in _COPIES.findall(source)}
    _need(sorted(sides) == sorted(copies) == ["L", "R"], "its sides")
    for tag, diagram, two_numbers in zip("LR", diagrams, numbers, strict=True):
        _side(sides[tag], copies[tag], diagram, two_numbers, tab)
    _name, bound, floor, given, one, count, two, counted = _one(
        _MAIN.findall(source), "its statement"
    )
    _need(int(floor) == least, "the least dimension")
    names = bound.split()
    over = "" if ring.scale == 1 else f" / {ring.scale}"
    _need(len(names) == len(set(names)) == len(symbols), "its symbols")
    _need(given == f"[{', '.join(x + over for x in names)}]", "its symbols")
    for tag, unit, said in (("L", one, count), ("R", two, counted)):
        a, b, start, ratio = copies[tag]
        many = _COUNT.match(said)
        held = many and (many[1] or "1", many[2] or "0")
        _need((("0", said) if said.isdecimal() else held) == (a, b), "its counts")
        plain = _number(start or None, ring) == ring.one == _number(ratio or None, ring)
        _need(unit == ("1" if plain else f"(sca cal d {given} c{tag} n)"), "its scalars")


__all__ = ["compare"]
