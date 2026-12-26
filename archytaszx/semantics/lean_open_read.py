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

"""Reads the two diagrams of a Lean file on one wire of any dimension back and compares them.

:func:`read_back` parses the main theorem, the ``FamDiagram`` texts ``FL`` and ``FR``, the table of
phase vectors and the scalars, walks each side from its output to its input and compares the
nodes, phases, copies and scalars with those met on the same walk through the diagram. A phaseless
``Z(1 -> 1)`` outside the copies counts as a piece of wire.
"""

from __future__ import annotations

import ast
import re
from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Any

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.laurent import common_ring
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.bounded_width import element
from archytaszx.semantics.open_width import powers_of
from archytaszx.semantics.periodic import shift_ratio

Phase = dict[int, sp.Expr]
Cell = tuple[str, Phase]
Walk = list[Any]
"""The :data:`Cell` of each node along the wire, those of the copies as ``(count, nodes)``."""


class ReadBackError(Exception):
    """The Lean text states another pair."""


def _value(text: str) -> Any:
    """A Lean term of tuples, lists, numbers and constructor names."""
    text = re.sub(r"\btrue\b", "1", text.translate(str.maketrans("⟨⟩", "()")))
    text = re.sub(r"\b(false)\b", "0", text)
    text = re.sub(r"\.([A-Z]\w*)", r"'\1'", text)
    text = re.sub(r"\bnone\b", "None", text)
    try:
        return ast.literal_eval(text)
    except (SyntaxError, ValueError) as exc:
        raise ReadBackError(f"unread term {text[:80]}") from exc


def _field(text: str, name: str) -> Any:
    """The value of the field ``name``, which ends with its line."""
    found = re.search(rf"\b{name} := (.*?),?(?: }})?$", text, re.MULTILINE)
    if found is None:
        raise ReadBackError(f"no field {name}")
    return _value(found[1])


def _block(text: str, head: str) -> str:
    """The definition that starts with ``head``, to the next empty line."""
    parts = text.split(f"\n{head}")
    if len(parts) != 2:
        raise ReadBackError(f"{len(parts) - 1} definitions {head}")
    return parts[1].split("\n\n")[0]


class _Lean:
    """The statement and the definitions it reads."""

    def __init__(self, text: str, name: str, named: Mapping[str, str]) -> None:
        self.text = text
        self.symbols = {k: sp.Symbol(v, real=True) for k, v in named.items()}
        self.n, self.d = sp.symbols("n d", positive=True)
        main = re.search(
            rf"^theorem {name} (?:\(([\w ]+) : ℝ\) )?\(d : ℕ\) \(hd : (\d+) ≤ d\) \(n : ℕ\) :\s+"
            r"DEqual \(env cal d (\[.*?\])\) (.+?) \(FL\.famExpand (.+?)\)\s+"
            r"(.+?) \(FR\.famExpand (.+?)\) := by$",
            text,
            re.MULTILINE,
        )
        if main is None:
            raise ReadBackError("the main theorem has another form")
        if (main[1] or "").split() != list(named):
            raise ReadBackError("the main theorem binds other symbols")
        self.floor = int(main[2])
        self.values = [self.number(x) for x in main[3][1:-1].split(",") if x.strip()]
        self.vals = main[3]
        self.scalars, self.counts = (main[4], main[6]), (main[5], main[7])
        cal = _block(text, "def cal : Cal where")
        if _field(cal, "dims") != []:
            raise ReadBackError("the table names further dimensions")
        self.m, self.tab = _field(cal, "M"), _field(cal, "tab")

    def number(self, text: str) -> sp.Expr:
        """An expression in ``n`` and the symbols."""
        if not re.fullmatch(r"[\w\s*+/()]+", text):
            raise ReadBackError(f"unread expression {text}")
        return sp.sympify(text.strip(), locals={**self.symbols, "n": self.n}, rational=True)

    def turns(self, e: int, ks: Sequence[int]) -> sp.Expr:
        """``e / M`` turns and ``ks`` times the values of the main theorem."""
        if len(ks) > len(self.values):
            raise ReadBackError("a phase reads a parameter that is not given")
        return sp.Rational(e, self.m) + sum(k * v for k, v in zip(ks, self.values, strict=False))

    def walk(self, side: str) -> Walk:
        """The nodes of ``side`` from its output to its input."""
        text = _block(self.text, f"def F{side} : FamDiagram where")
        count = self.number(self.counts[side == "R"])
        nodes = {}
        for x, kind, dim, ph, outs, ins in _field(text, "nodes"):
            if (dim, outs, ins) != (0, [0], [0]) or x in nodes:
                raise ReadBackError(f"node {x} has another shape")
            nodes[x] = kind, {a: self.turns(*t) for a, t in enumerate(self.tab[ph])}
        partner = {}
        for p, q in _field(text, "wires"):
            partner[p], partner[q] = q, p
        owner: dict[int, Any] = {}
        ends: dict[Any, Any] = {}
        boxes, links = _field(text, "boxes"), _field(text, "links")
        for (_b, parent, multiplicity, scope, inner), link in zip(boxes, links, strict=True):
            if (parent, multiplicity, inner) != (0, None, []):
                raise ReadBackError("a box has another shape")
            out, into, before, after = link
            owner |= dict.fromkeys(scope, link)
            ends[into] = after
            partner[before], partner[after] = out, before
        ((out,), (last,)) = _field(text, "outs"), _field(text, "ins")
        done: Walk = []
        seen: set[int] = set()
        at = out
        while True:
            x, isout, leg = at
            if (isout, leg) != (1, 0) or x in seen:
                raise ReadBackError("the nodes are on no single wire")
            seen.add(x)
            link = owner.get(x)
            if link is None:
                done.append(nodes[x])
            else:
                if at == link[0]:
                    done.append((count, []))
                done[-1][1].append(nodes[x])
            leave = (x, 0, 0)
            if leave == last:
                break
            at = ends[leave] if leave in ends else partner[leave]
        if len(seen) != len(nodes):
            raise ReadBackError("a node is not on the wire")
        return done

    def scalar(self, side: str) -> tuple[sp.Expr, sp.Expr]:
        """The scalar at the count 0 and the factor of each copy."""
        said = self.scalars[side == "R"]
        text = _block(self.text, f"def c{side} : Cn := ")
        if said == "1":
            return sp.Integer(1), sp.Integer(1)
        if said != f"(sca cal d {self.vals} c{side} n)":
            raise ReadBackError(f"the scalar {said} has another form")
        found = re.search(r"g0 := (.*), g1 := (.*) }$", text, re.MULTILINE)
        if found is None:
            raise ReadBackError("no scalar in the side")
        start, factor = (self.element(*_value(x)) for x in found.groups())
        return start, factor

    def element(self, terms: Sequence[tuple[list[int], list[int]]], den: int) -> sp.Expr:
        """An ``El`` over ``den`` as an expression in the dimension and the symbols."""
        out = sp.Integer(0)
        for ks, cs in terms:
            w, s, *rest = [*ks, 0, 0][: max(2, len(ks))]
            if w:
                raise ReadBackError("a scalar reads a root of unity of the dimension")
            root = sum(
                c * sp.exp(2 * sp.pi * sp.I * sp.Rational(k, self.m)) for k, c in enumerate(cs)
            )
            out += (
                root * sp.exp(2 * sp.pi * sp.I * self.turns(0, rest)) * self.d ** sp.Rational(-s, 2)
            )
        return out / den


def _walk(diagram: Diagram) -> Walk:
    """The nodes of ``diagram`` from its output to its input."""
    partner = {}
    for wire in diagram.wires:
        partner[wire.a], partner[wire.b] = wire.b, wire.a
    owner = {x: box for box in diagram.bang_boxes.values() for x in box.node_scope}
    done: Walk = []
    ((at,), (last,)) = diagram.boundary_outputs, diagram.boundary_inputs
    met = 0
    while True:
        if at.direction is not Direction.OUTPUT:
            raise ReadBackError("the diagram has another shape")
        node, box = diagram.nodes[at.node_id], owner.get(at.node_id)
        met += 1
        phase = node.phase
        cell = (
            node.generator_type.name,
            {}
            if phase is None
            else {int(a): phase.get(a).to_sympy_turns() for a in phase.entries()},
        )
        if box is None:
            done.append(cell)
        else:
            if at == box.links[0][0]:
                done.append((box.multiplicity.to_sympy(), []))
            done[-1][1].append(cell)
        leave = PortRef(at.node_id, Direction.INPUT, 0)
        if leave == last:
            break
        at = partner[leave]
    if met != len(diagram.nodes):
        raise ReadBackError("the diagram has another shape")
    return done


def _plain(e: sp.Expr) -> sp.Expr:
    """``e`` with its symbols by name only."""
    return e.xreplace({x: sp.Symbol(str(x)) for x in e.free_symbols})


def _same_cells(a: Sequence[Cell], b: Sequence[Cell]) -> bool:
    """Whether the nodes agree one by one, phases up to whole turns."""

    def turns(x: Phase, y: Phase) -> bool:
        return all(
            sp.expand(_plain(sp.sympify(x.get(k, 0))) - _plain(sp.sympify(y.get(k, 0)))).is_Integer
            for k in {*x, *y}
        )

    return len(a) == len(b) and all(
        k == j and turns(x, y) for (k, x), (j, y) in zip(a, b, strict=True)
    )


def _same_scalar(a: sp.Expr, b: sp.Expr, dim: str) -> bool:
    """Whether ``a`` and ``b``, whose dimension is ``d``, are equal as sums of exponentials."""
    known = sp.Symbol(dim, positive=True)
    one = powers_of(_plain(sp.sympify(a)).xreplace({sp.Symbol(dim): known}), known)
    two = powers_of(_plain(sp.sympify(b)).xreplace({sp.Symbol("d"): known}), known)
    splits = [(Fraction(0), parts) for _c, parts in (*one, *two)]
    ring = common_ring([c for c, _parts in (*one, *two)], splits)
    return element(ring, one) == element(ring, two)


def _is_box(part: Any) -> bool:
    return isinstance(part[1], list)


def _pieces(walk: Walk) -> list[Any]:
    """``walk`` as cells outside the copies, wires left out, in turn with ``(count, cells)``."""
    out: list[Any] = [[]]
    for part in walk:
        if _is_box(part):
            out += [part, []]
        elif part[0] != "Z" or any(sp.sympify(x) % 1 != 0 for x in part[1].values()):
            out[-1].append(part)
    return out


def read_back(
    text: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    dim: str,
    index: str,
    named: Mapping[str, str],
    floor: int,
) -> None:
    """:class:`ReadBackError` unless ``text`` states ``pair``; ``named`` maps the real variables of
    the theorem to the symbols, ``dim`` and ``index`` are the pair's dimension and count, ``floor``
    the least dimension."""
    lean = _Lean(text, name, named)
    if lean.floor != floor:
        raise ReadBackError(f"the theorem starts at d = {lean.floor}, not at {floor}")
    for side, diagram in zip("LR", pair, strict=True):
        dims = {
            str(p.dim.to_sympy()) for x in diagram.nodes.values() for p in (*x.outputs, *x.inputs)
        }
        if dims != {dim}:
            raise ReadBackError("the wires have another dimension")
        said, meant = _pieces(lean.walk(side)), _pieces(_walk(diagram))
        if len(said) != len(meant):
            raise ReadBackError(f"side {side} has another number of chains")
        for x, y in zip(said[::2], meant[::2], strict=True):
            if not _same_cells(x, y):
                raise ReadBackError(f"side {side} has other nodes beside its copies")
        for (a, x), (b, y) in zip(said[1::2], meant[1::2], strict=True):
            rename = {sp.Symbol("n"): sp.Symbol(index)}
            if sp.expand(_plain(a).xreplace(rename) - _plain(b)) != 0 or not _same_cells(x, y):
                raise ReadBackError(f"side {side} has other copies")
        start, factor = lean.scalar(side)
        value = diagram.scalar.to_sympy()
        at_zero = value.xreplace({x: sp.Integer(0) for x in value.free_symbols if str(x) == index})
        ratio = shift_ratio(diagram, index, 1)
        if not _same_scalar(at_zero, start, dim) or not _same_scalar(ratio, factor, dim):
            raise ReadBackError(f"side {side} has another scalar")
