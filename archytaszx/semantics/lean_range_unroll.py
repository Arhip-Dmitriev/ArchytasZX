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

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from archytaszx.diagram.general import Family, GeneralDiagram, _node_at
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, copies, tuple_at
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import (
    SAME,
    FamWriter,
    _Alt,
    _cases,
    _Fam,
    _label,
    _pick,
    _proof,
)

Copy = tuple[int, tuple[int, ...]]
"""A family and the values of its indices."""


@dataclass
class Unrolled:
    """A diagram with a node per copy, and the copy each port, node, link and item was."""

    diagram: GeneralDiagram
    ports: list[Copy]
    nodes: list[Copy]
    links: list[Copy]
    items: list[Copy]


def _numbers(found: tuple[object, ...]) -> tuple[int, ...]:
    out = tuple(v for v in found if isinstance(v, int))
    if len(out) != len(found):
        raise NetUnsupported("a word index in the Lean export of a general box")
    return out


def unrolled(diagram: Diagram, put: Mapping[str, int]) -> Unrolled:
    """``diagram`` at the counts ``put``, in the order of
    :meth:`~archytaszx.diagram.general.Family.expand`."""
    whole = diagram.family
    assert whole is not None
    f = whole.given(put).map(lambda node: _node_at(node, put), lambda s: s)
    refs = {ref: i for i, ref in enumerate(whole.ports)}
    at: dict[tuple[PortRef, tuple[int, ...]], PortRef] = {}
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
                    at[port, _numbers(tuple(values))] = new
            origin.append((i, _numbers(tuple(tuple_at(f.range_of(f.homes[i]).vars, point)))))
            nodes.append((f"{name}{len(nodes)}", copy))
    wires: list[Wires[PortRef]] = []
    links: list[Copy] = []
    items: list[Copy] = []
    first = 0
    for w in f.wires:
        for point in copies(w.range, {}):
            values = _numbers(tuple(tuple_at(w.range.vars, point)))
            ends = [(at[p, _numbers(tuple(tuple_at(terms, point)))], ()) for p, terms in w.ends]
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
    return Unrolled(made, [back[ref] for ref in family.ports], origin, links, items)


def unroll_lemma(out: FamWriter, a: _Fam, source: str, c: _Fam, u: Unrolled, beta: str = "") -> str:
    """``GFam.Map`` from ``source``, which is ``a`` at numbers, to ``c``, its slots by ``beta``
    when given: its name."""
    params, assumed = c.params, c.family.assumed
    args = out.args(params)

    def old(x: Copy) -> str:
        return _label(x[0], [str(v) for v in x[1]])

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
        return _pick(x[0], len(alts), _proof([str(v) for v in x[1]], lab))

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
