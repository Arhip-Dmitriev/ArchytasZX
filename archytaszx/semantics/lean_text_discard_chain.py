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

"""The Lean text of a side with discards in a chain.

``Q`` is the text's diagram with each discard as a wire to a further open end and ``K`` its copy
with the links, ``Diagram.famOf`` of ``Q``. The export's doubled template ``F`` is ``K`` doubled,
both with their links open: ``FamDoubled`` relates the two.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass

from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.lean_text_discard import (
    Port,
    RawNode,
    Undoubled,
    conjugates,
    halves,
    listed,
    node_of,
    pair_of,
    port_of,
    roles_of,
    rows_of,
)

_NODE = re.compile(r"⟨(\d+), \.(\w+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\]⟩")
_PORT = re.compile(r"⟨(\d+), (true|false), (\d+)⟩")
_BOX = re.compile(r"⟨(\d+), (\d+), none, \[([^\]]*)\], \[([^\]]*)\]⟩")

Wire = tuple[Port, Port]
Link = tuple[Port, Port, Port, Port]


@dataclass(frozen=True, slots=True)
class Chained:
    """A side with discards and links: ``base`` its opened diagram, ``family`` its copy with links,
    ``over`` the export's template, the Lean text ``defined`` before the text and ``proved`` after
    it, the numbers ``outs`` of outputs and ``slots`` of ports, the links in Lean, the number of
    copies, the added nodes of the copy and of the export's template."""

    base: str
    family: str
    over: str
    defined: str
    proved: str
    outs: int
    slots: int
    links: str
    count: str
    added: str
    thin: str
    box: str


@dataclass(frozen=True, slots=True)
class Template:
    """A copy with links: its nodes, wires, outputs, inputs, boxes in Lean and links."""

    nodes: list[RawNode]
    wires: list[Wire]
    outs: list[Port]
    ins: list[Port]
    boxes: list[str]
    links: list[Link]

    def lean(self, name: str, said: str) -> str:
        """The Lean definition ``name``."""
        links = [f"⟨{', '.join(port_of(p) for p in link)}⟩" for link in self.links]
        return (
            f"\n/-- {said} -/\ndef {name} : FamDiagram where\n  base :=\n"
            f"    {{ nodes := {listed([node_of(n) for n in self.nodes])},\n"
            f"      wires := {listed([pair_of(w) for w in self.wires])},\n"
            f"      outs := {listed([port_of(p) for p in self.outs])},\n"
            f"      ins := {listed([port_of(p) for p in self.ins])},\n"
            f"      boxes := {listed(self.boxes)} }}\n"
            f"  links := {listed(links)}\n"
        )


def _ints(text: str) -> list[int]:
    return [int(x) for x in text.split(",") if x.strip()]


def template(fields: dict[str, str]) -> Template:
    """The template with these ``fields`` of an export."""

    def ports(name: str) -> list[Port]:
        return [(int(a), b == "true", int(c)) for a, b, c in _PORT.findall(fields[name])]

    nodes: list[RawNode] = [
        (int(a), k, int(d), int(p), _ints(o), _ints(i))
        for a, k, d, p, o, i in _NODE.findall(fields["nodes"])
    ]
    w, q = ports("wires"), ports("links")
    return Template(
        nodes,
        list(zip(w[::2], w[1::2], strict=True)),
        ports("outs"),
        ports("ins"),
        [m[0] for m in _BOX.finditer(fields["boxes"])],
        list(zip(q[::4], q[1::4], q[2::4], q[3::4], strict=True)),
    )


def _dim(nodes: dict[int, RawNode], p: Port) -> int:
    n = nodes[p[0]]
    return (n[4] if p[1] else n[5])[p[2]]


def with_ends(t: Template) -> tuple[Template, list[int]]:
    """``Diagram.famOf``: ``t``, whose links have only their first two ports, with a Z spider on
    each joint and each open end of its links, and the ids of these spiders."""
    on = {p for link in t.links for p in link[:2]}
    held = {n[0]: n for n in t.nodes}
    fresh = max(held) + 1
    joints = [w for w in t.wires if w[0] in on and w[1] in on]
    opens = [p for p in (*t.ins, *t.outs) if p in on]

    def near(p: Port) -> Port:
        for k, w in enumerate(joints):
            if p in w:
                return fresh + k, not p[1], 0
        if p in opens:
            return fresh + len(joints) + opens.index(p), not p[1], 0
        for a, b in t.wires:
            if p in (a, b):
                return b if p == a else a
        raise Undoubled("a chain end that is on no wire")

    def far(p: Port) -> Port:
        return (fresh + len(joints) + opens.index(p), p[1], 0) if p in opens else p

    dims = [_dim(held, p) for p in (*(w[0] for w in joints), *opens)]
    more: list[RawNode] = [(fresh + k, "Z", d, 0, [d], [d]) for k, d in enumerate(dims)]
    whole = Template(
        [*t.nodes, *more],
        [w for w in t.wires if w[0] not in on and w[1] not in on],
        [far(p) for p in t.outs],
        [far(p) for p in t.ins],
        t.boxes,
        [(a, b, near(a), near(b)) for a, b, *_ in t.links],
    )
    return whole, [n[0] for n in more]


def chained(
    i: int,
    read: Diagram,
    fields: dict[str, str],
    over: tuple[str, str, str],
    binder: tuple[str, str],
    env: str,
    unfold: str,
) -> Chained:
    """Side ``i``: ``read`` the text's diagram, ``fields`` the export's template, ``over`` its name,
    the ids of its added nodes and the number of copies, ``binder`` the open names with and without
    their type."""
    name, thin, count = over
    big = template(fields)
    rank, gs, first, twins, caps = halves(read)
    if gs - set(caps):
        raise Undoubled("a discard outside the chain in a text with a chain")
    if any(n[1] not in ("Z", "X", "F") for n in big.nodes):
        raise Undoubled("a node other than Z, X, F and G in a chain with discards")
    roles = roles_of(big.wires, first, twins)
    held = {n[0]: n for n in big.nodes}
    rows = rows_of(read, rank, roles, held)
    fresh = max(rank.values(), default=0) + 1

    def port(ref: PortRef) -> Port:
        return rank[ref.node_id], ref.direction is Direction.OUTPUT, ref.index

    boxes = [read.bang_boxes[b] for b in sorted(read.bang_boxes)]
    if len(boxes) != 1 or len(big.boxes) != 1 or boxes[0].cyclic or boxes[0].port_scope:
        raise Undoubled("discards beside a ring, several chains or a repeated leg")
    box = f"⟨0, 0, none, {sorted(rank[n] for n in boxes[0].node_scope)}, []⟩"
    opened: list[RawNode] = []
    for n, j in rank.items():
        if j in gs:
            if len(read.nodes[n].inputs) != 1:
                raise Undoubled("a discard on the output side")
            d = held[caps[j]][2]
            opened.append((j, "Z", d, 0, [d], [d]))
        else:
            own = held[roles[j][0]]
            opened.append((j, own[1], own[2], own[3], own[4], own[5]))
    outs = [port(p) for p in read.boundary_outputs]
    ins = [port(p) for p in read.boundary_inputs]
    ends = [(g, True, 0) for g in sorted(gs)]
    none = (0, False, 0)
    text = Template(
        opened,
        sorted(((port(w.a), port(w.b)) for w in read.wires), key=min),
        outs,
        [*ins, *ends],
        [box],
        [(port(a), port(b), none, none) for a, b in boxes[0].links],
    )
    own, added = with_ends(text)

    extra: dict[int, dict[int, int]] = {}

    def twin(r: int, p: Port) -> Port:
        if p[0] in gs:
            return caps[p[0]], False, r
        if p[0] >= fresh:
            return extra[p[0]][r], p[1], p[2]
        if r and roles[p[0]][2] and p[1]:
            return roles[p[0]][3], p[1], p[2]
        return roles[p[0]][r], p[1], p[2]

    listed_links = {link[:2]: link for link in big.links}
    for r in (0, 1):
        for link in own.links:
            other = listed_links.get((twin(r, link[0]), twin(r, link[1])))
            if other is None:
                raise Undoubled("the proof takes the links in another direction")
            for p, q in zip(link[2:], other[2:], strict=True):
                if p[0] >= fresh:
                    extra.setdefault(p[0], {})[r] = q[0]
                if twin(r, p) != q:
                    raise Undoubled("the proof joins the ends of a chain in another way")
    known = set(big.wires)
    if any((twin(r, a), twin(r, b)) not in known for a, b in own.wires for r in (0, 1)):
        raise Undoubled("the proof is over other wires than the text's or in another direction")

    a = f"K{i}"
    vs, bind = binder
    slots = len(outs) + len(ins)
    fs = [n for n in own.nodes if n[1] == "F"]
    os = [n for n in own.nodes if n[1] != "F" and n[0] not in gs]
    size = fresh + len(added)

    def place(r: int, j: int) -> int:
        if j in gs:
            return caps[j] if r == 0 else 0
        if j >= fresh:
            return extra[j][r] if r < 2 else 0
        return roles[j][r]

    table = [[place(r, j) for j in range(size)] for r in range(4)]
    conj = [held[roles[j][1]][3] if j in roles else 0 for j in range(size)]
    legs = [p for link in own.links for p in link]
    kept = len(ins)
    before = [*own.ins[:kept], *legs, *own.ins[kept:]]
    order = [
        *big.ins[:kept],
        *(twin(0, p) for p in legs),
        *big.ins[kept:],
        *(twin(1, p) for p in legs),
    ]
    parts = " ".join(
        listed([node_of(n) for n in part]) for part in (os, fs, [n for n in opened if n[0] in gs])
    )
    whole = f"({a}.base.opn {a}.links)", f"({name}.base.opn {name}.links)"

    def shut(t: str) -> str:
        return (
            "⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,\n"
            f"    Diagram.WF_of_WFb (show ({t}.base.opn {t}.links).WFb by decide +kernel),\n"
            "    by decide +kernel, by decide +kernel⟩"
        )

    def checks(k: int) -> str:
        return ", ".join(["by decide +kernel"] * k)

    base = f"Q{i}"
    defined = (
        f"\n/-- The diagram of side {i}, each discard a wire to an end behind the inputs. -/\n"
        f"def {base} : Diagram :=\n"
        f"  {{ nodes := {listed([node_of(n) for n in text.nodes])},\n"
        f"    wires := {listed([pair_of(w) for w in text.wires])},\n"
        f"    outs := {listed([port_of(p) for p in text.outs])},\n"
        f"    ins := {listed([port_of(p) for p in text.ins])},\n"
        f"    boxes := {listed(text.boxes)} }}\n"
        + own.lean(a, f"{base} with a spider on each end of its chains.")
        + f"\n/-- The nodes of {name} by their role and the node of {a}. -/\n"
        f"def {a}_c (r x : ℕ) : ℕ := (({table} : List (List ℕ)).getD r []).getD x 0\n"
        f"\n/-- The phase row of the conjugate of each node. -/\n"
        f"def {a}_p (n : DNode) : ℕ := if n.ph = 0 then 0 else ({conj} : List ℕ).getD n.id 0\n"
        f"\n/-- The inputs of {a}, the ends of its links and its discarded ends. -/\n"
        f"def {a}_i : List Port := {listed([port_of(p) for p in before])}\n"
        f"\n/-- The inputs of {name} and the ends of its links, those of each half together. -/\n"
        f"def {a}_j : List Port := {listed([port_of(p) for p in order])}\n"
        f"\ntheorem {a}_shut : Diagram.Shut {a}.base {a}.links {box} :=\n  {shut(a)}\n"
        f"\ntheorem {a}_shut' : Diagram.Shut {name}.base {name}.links {big.boxes[0]} :=\n"
        f"  {shut(name)}\n"
        f"\ntheorem {a}_open : Diagram.Doubled {{ {whole[0]} with ins := {a}_i }}\n"
        f"    {{ {whole[1]} with ins := {a}_j }} {len(outs)} "
        f"({slots} + (Diagram.ends4 {a}.links).length)\n"
        f"    ({a}.base.bnd.drop {slots}) {parts}\n    {a}_c {a}_p :=\n  ⟨{checks(18)}⟩\n"
        f"\ntheorem {a}_dbl : Diagram.FamDoubled {a}.base {name}.base {a}.links {name}.links\n"
        f"    {box} {big.boxes[0]}\n"
        f"    {len(outs)} {slots} ({a}.base.bnd.drop {slots})\n"
        f"    {parts}\n    {a}_c {a}_p {a}_i {a}_j :=\n"
        f"  ⟨{a}_shut, {a}_shut', {a}_open, {checks(4)},\n    {checks(8)}⟩\n"
    )
    by_copy = f"{{ {env} with mult := fun _ => {count} }}"
    proved = conjugates(a, bind, by_copy, unfold, rows) + (
        f"\n/-- {name} has the value of {a} with the ends of its discards traced out. -/\n"
        f"theorem {a}_holds {bind} : Holds ({env}) {name}.base\n"
        f"    (({name}.famExpand {count}).thinAll {thin}) (fun _ => {count}) {len(outs)} {slots}\n"
        f"    ({a}.base.shapeTo ({by_copy}) (fun _ => {count}) {slots})\n"
        f"    fun u u' => {a}.base.famTraced {a}.links {count} ({by_copy})\n"
        f"      ({a}.base.bnd.drop {slots}) {slots} u u' :=\n"
        f"  Holds.thin (F := {name}) (holds_linked {a}_dbl rfl ({a}_flat {vs})\n"
        f"    (Diagram.conj_listed ({a}_flat {vs}) ({a}_conj {vs}) (by decide +kernel))\n"
        "    rfl (by decide +kernel))\n"
        f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) ({a}_flat {vs})\n"
    )
    pairs = listed([pair_of((x, y)) for x, y, *_ in own.links])
    return Chained(
        base,
        a,
        name,
        defined,
        proved,
        len(outs),
        slots,
        pairs,
        count,
        str(added),
        thin,
        box,
    )


def names_of(sides: Sequence[Chained]) -> tuple[str, str]:
    """The export's templates of both sides."""
    return sides[0].over, sides[1].over


__all__ = ["Chained", "Template", "chained", "names_of", "template", "with_ends"]
