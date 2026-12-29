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

"""Lean export of a base case without an open count: ``GFam.Map`` from the diagram at numbers to
the one with a node per copy."""

from __future__ import annotations

import itertools
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from archytaszx.diagram.general import Family, GeneralDiagram, _node_at
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Tuple, Wires, copies, tuple_at
from archytaszx.diagram.ranges import Word, value
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import (
    SAME,
    FamWriter,
    WordText,
    _Alt,
    _cases,
    _Fam,
    _label,
    _pick,
    _proof,
)

Copy = tuple[int, Tuple]
"""A family and the values of its indices."""

NONE = "exfalso; first | gom | (simp [rd] at h; done) | (simp [rd] at h; omega)"
"""The proof that a condition fails at numbers."""

WORDS = 16
"""The most values of one word index in a base case."""


@dataclass
class Unrolled:
    """A diagram with a node per copy, and the copy each port, node, link and item was."""

    diagram: GeneralDiagram
    ports: list[Copy]
    nodes: list[Copy]
    links: list[Copy]
    items: list[Copy]
    put: Mapping[str, int]


def _texts(values: Tuple) -> list[str]:
    """The Lean text of each index value."""
    return [
        str(v) if isinstance(v, int) else WordText(f"[{', '.join(map(str, v))}]") for v in values
    ]


def unrolled(diagram: Diagram, put: Mapping[str, int]) -> Unrolled:
    """``diagram`` at the counts ``put``, in the order of
    :meth:`~archytaszx.diagram.general.Family.expand`."""
    whole = diagram.family
    assert whole is not None
    f = whole.given(put).map(lambda node: _node_at(node, put), lambda s: s)
    refs = {ref: i for i, ref in enumerate(whole.ports)}
    at: dict[tuple[PortRef, Tuple], PortRef] = {}
    nodes: list[tuple[str, Node]] = []
    origin: list[Copy] = []
    for i, (name, node) in enumerate(f.nodes):
        for point in copies(f.range_of(f.homes[i]), {}):
            copy, tuples = f._copy_of(node, i, point)
            index = dict.fromkeys(Direction, 0)
            for port, found in tuples.items():
                for values in found:
                    new = PortRef(NodeId(len(nodes)), port.direction, index[port.direction])
                    index[port.direction] += 1
                    at[port, tuple(values)] = new
            origin.append((i, tuple(tuple_at(f.range_of(f.homes[i]).vars, point))))
            nodes.append((f"{name}{len(nodes)}", copy))
    wires: list[Wires[PortRef]] = []
    links: list[Copy] = []
    items: list[Copy] = []
    first = 0
    for w in f.wires:
        for point in copies(w.range, {}):
            values = tuple(tuple_at(w.range.vars, point))
            ends = [(at[p, tuple(tuple_at(terms, point))], ()) for p, terms in w.ends]
            if w.kind == "link":
                wires.append(Wires("link", Range(), tuple(ends), w.text))
                links.append((sum(x.kind == "link" for x in f.wires[: f.wires.index(w)]), values))
                continue
            for k, end in enumerate(ends):
                wires.append(Wires(w.kind, Range(), (end,), w.text))
                items.append((first + k, values))
        first += 0 if w.kind == "link" else len(w.ends)
    family = Family(
        f.counts, f.dims, f.stated, tuple(nodes), (), (None,) * len(nodes), (), tuple(wires)
    )
    back = {new: (refs[old], values) for (old, values), new in at.items()}
    made = GeneralDiagram(family, diagram.scalar, diagram.parameters)
    return Unrolled(made, [back[ref] for ref in family.ports], origin, links, items, put)


def _by_words(x: _Alt, lines: Mapping[Tuple, str], put: Mapping[str, int]) -> str:
    """The lines of the copies of ``x``, split by the numbers, then by each word."""
    names = [str(v.name) for v in x.range.vars]
    numbers = [i for i, v in enumerate(x.range.vars) if not isinstance(v, Word)]
    words = [i for i, v in enumerate(x.range.vars) if isinstance(v, Word)]
    found = dict.fromkeys(tuple(values[i] for i in numbers) for values in lines)
    where = " ∨ ".join(
        "(" + " ∧ ".join(f"{x.binders[i]} = {v}" for i, v in zip(numbers, at, strict=True)) + ")"
        for at in found
    )
    ways = " | ".join("⟨" + ", ".join(["rfl"] * len(numbers)) + "⟩" for _ in found)
    text, pad = "", "    · "
    if numbers:
        text, pad = f"    · rcases (by gom : {where}) with {ways}\n", "      · "
    for at in found:
        here = {**put, **{names[i]: v for i, v in zip(numbers, at, strict=True)}}
        lists = []
        lead = pad
        for i in words:
            v = x.range.vars[i]
            assert isinstance(v, Word)
            size, base = value(v.size, here), value(v.base, here)
            if size < 0 or base**size > WORDS:
                raise NetUnsupported("a base case with many values of a word index")
            every = list(itertools.product(range(base), repeat=size))
            lists.append(every)
            y, shown = x.binders[i], _texts(tuple(every))
            text += (
                f"{lead}have e{i} := mem_wordsOf (b := {base}) (k := {size}) (w := {y}) "
                "(by gd) (by gd)\n"
            )
            lead = " " * len(pad)
            text += (
                f"{lead}rw [show wordsOf {base} {size} = [{', '.join(shown)}] from rfl] at e{i}\n"
            )
            text += f"{lead}simp only [List.mem_cons, List.not_mem_nil, or_false] at e{i}\n"
            text += f"{lead}{'exact e' + str(i) + '.elim' if not every else ''}".rstrip() + "\n"
        if not all(lists):
            continue
        rows = list(itertools.product(*lists))
        text = text.rstrip() + "\n"
        split = " | ".join("rfl" for _ in lists[0])
        text += f"{lead}rcases e{words[0]} with {split}"
        for i, every in zip(words[1:], lists[1:], strict=True):
            text += f" <;> rcases e{i} with {' | '.join('rfl' for _ in every)}"
        text += "\n"
        for row in rows:
            values: list[int | tuple[int, ...]] = [0] * len(names)
            for i, n in zip(numbers, at, strict=True):
                values[i] = n
            for i, w in zip(words, row, strict=True):
                values[i] = w
            line = lines.get(tuple(values), NONE)
            text += f"{lead}· {line}\n"
    return text


def unroll_lemma(out: FamWriter, a: _Fam, source: str, c: _Fam, u: Unrolled, beta: str = "") -> str:
    """``GFam.Map`` from ``source``, which is ``a`` at numbers, to ``c``, its slots by ``beta``
    when given: its name."""
    params, assumed = c.params, c.family.assumed
    args = out.args(params)

    def old(x: Copy) -> str:
        return _label(x[0], _texts(x[1]))

    def there(stem: str, xs: Sequence[Copy]) -> str:
        return out.named(params, assumed, stem, [(old(x), _label(i, [])) for i, x in enumerate(xs)])

    def back(stem: str, xs: Sequence[Copy]) -> str:
        return out.named(params, assumed, stem, [(_label(i, []), old(x)) for i, x in enumerate(xs)])

    f, g = there("f", u.ports), back("g", u.ports)
    fn, gn = there("u", u.nodes), back("w", u.nodes)
    beta = beta or back("b", u.items)
    out.beta = beta
    lab = f"(first | rfl | glab | (simp [{f}, {g}, {fn}, {gn}, {beta}] <;> omega))"
    name = out.fresh("m")

    def new(i: int, n: int) -> str:
        return _pick(i, n, _proof([], lab))

    def was(x: Copy, alts: Sequence[_Alt]) -> str:
        return _pick(x[0], len(alts), _proof(_texts(x[1]), lab))

    def split(on: str, alts: Sequence[_Alt], xs: Sequence[Copy], one: Callable[[int], str]) -> str:
        """A bullet with a line per copy of the families ``alts``."""
        if not alts:
            return f"  · rintro {on} h\n    exact h.elim\n"
        text = f"  · rintro {on} {_cases(alts)}\n"
        for i, x in enumerate(alts):
            mine = [k for k, c in enumerate(xs) if c[0] == i]
            if not mine:
                text += "    · exfalso; omega\n"
            elif not x.names:
                text += f"    · {one(mine[0])}\n"
            elif x.words:
                out.heads.add("import ArchytasZX.RangeWords")
                text += _by_words(x, {xs[k][1]: one(k) for k in mine}, u.put)
            else:
                where = " ∨ ".join(
                    "("
                    + " ∧ ".join(f"{n} = {v}" for n, v in zip(x.binders, xs[k][1], strict=True))
                    + ")"
                    for k in mine
                )
                ways = " | ".join("⟨" + ", ".join(["rfl"] * len(x.names)) + "⟩" for _ in mine)
                text += f"    · rcases (by omega : {where}) with {ways}\n"
                text += "".join(f"      · {one(k)}\n" for k in mine)
        return text

    def each(on: str, alts: Sequence[_Alt], one: Callable[[int], str]) -> str:
        if not alts:
            return f"  · rintro {on} h\n    exact h.elim\n"
        lines = "".join(f"    · {one(i)}\n" for i in range(len(alts)))
        return f"  · rintro {on} {_cases(alts)}\n{lines}"

    def node(k: int) -> str:
        kind = f"(first | rfl | ({SAME}) | (simp [{fn}, {f}, NK.map]; done))"
        return f"exact ⟨{new(k, len(c.nodes))}, by {lab}, by {kind}⟩"

    ports, joins, slots, nodes = len(c.ports), len(c.joins), len(c.slots), len(c.nodes)
    assert (ports, nodes) == (len(u.ports), len(u.nodes))
    assert (joins, slots) == (len(u.links), len(u.items))
    out.decls.append(
        f"theorem {name} {out.binders(params, assumed)} :\n"
        f"    GFam.Map {source} {c.call} ({f} {args}) ({g} {args})\n"
        f"      ({fn} {args}) ({gn} {args}) ({beta} {args}) := by\n  constructor\n"
        + split(
            "p",
            a.ports,
            u.ports,
            lambda k: f"exact ⟨{new(k, ports)}, by {lab}, by {lab}, by {lab}, by {lab}⟩",
        )
        + each("p", c.ports, lambda i: f"exact ⟨{was(u.ports[i], a.ports)}, by {lab}⟩")
        + split("k", a.joins, u.links, lambda k: f"exact Or.inl {new(k, joins)}")
        + each("k", c.joins, lambda i: f"exact Or.inl {was(u.links[i], a.joins)}")
        + each("b", c.slots, lambda i: f"exact ⟨{was(u.items[i], a.slots)}, by {lab}⟩")
        + split(
            "b",
            a.slots,
            u.items,
            lambda k: f"exact ⟨{_label(k, [])}, {new(k, slots)}, by {lab}⟩",
        )
        + split("n", a.nodes, u.nodes, node)
        + each("n", c.nodes, lambda i: f"exact ⟨{was(u.nodes[i], a.nodes)}, by {lab}⟩")
    )
    return name


__all__ = ["Unrolled", "unroll_lemma", "unrolled"]
