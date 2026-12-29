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

"""The Lean text of a side with discards and copies.

``A`` is the text's diagram with each discard as a wire to a further open end. The export's doubled
diagram ``D`` has the value of ``A`` with these ends traced out: ``Doubled`` relates ``A`` to ``D``
with a Z spider on each wire that ``D`` has for a discard outside the boxes (``Cuts``).
"""

from __future__ import annotations

import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass

from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.mixed import discards, double_with_origin

Port = tuple[int, bool, int]
RawNode = tuple[int, str, int, int, list[int], list[int]]

_BOX = re.compile(r"⟨(\d+), (\d+), none, \[([^\]]*)\], \[([^\]]*)\]⟩")
_PORT = re.compile(r"⟨(\d+), (true|false), (\d+)⟩")


class Undoubled(Exception):
    """The export's diagram is not one that the lemma on discards covers."""


@dataclass(frozen=True, slots=True)
class Traced:
    """A side whose discards are open: ``name`` of its diagram, the Lean text ``defined`` before
    the text and ``proved`` after it, the numbers ``outs`` of outputs and ``slots`` of ports."""

    name: str
    defined: str
    proved: str
    outs: int
    slots: int


def port_of(p: Port) -> str:
    return f"⟨{p[0]}, {str(p[1]).lower()}, {p[2]}⟩"


def pair_of(w: tuple[Port, Port]) -> str:
    return f"({port_of(w[0])}, {port_of(w[1])})"


def node_of(n: RawNode) -> str:
    return f"⟨{n[0]}, .{n[1]}, {n[2]}, {n[3]}, {n[4]}, {n[5]}⟩"


def listed(items: Sequence[str]) -> str:
    return "[" + ", ".join(items) + "]"


def _diagram(
    name: str,
    said: str,
    nodes: Sequence[RawNode],
    wires: Sequence[tuple[Port, Port]],
    ends: tuple[Sequence[Port], Sequence[Port]],
    boxes: Sequence[str],
) -> str:
    return (
        f"\n/-- {said} -/\ndef {name} : Diagram :=\n"
        f"  {{ nodes := {listed([node_of(n) for n in nodes])},\n"
        f"    wires := {listed([pair_of(w) for w in wires])},\n"
        f"    outs := {listed([port_of(p) for p in ends[0]])},\n"
        f"    ins := {listed([port_of(p) for p in ends[1]])},\n"
        f"    boxes := {listed(boxes)} }}\n"
        f"\ntheorem {name}_ok : {name}.WFb ∧ True := ⟨by decide +kernel, trivial⟩\n"
    )


def roles_of(
    raw: Sequence[tuple[Port, Port]], first: dict[int, int], twins: dict[int, list[int]]
) -> dict[int, tuple[int, int, int, int]]:
    """For each node its copy, its conjugate's node and the two more nodes of a conjugate ``F``."""
    after = {a[0]: b[0] for a, b in raw if a[1] and not b[1]}
    out = {}
    for j, own in first.items():
        two = twins[j]
        if len(two) == 1:
            out[j] = (own, two[0], 0, 0)
            continue
        heads = [x for x in two if x not in {after.get(y) for y in two}]
        if len(two) != 3 or len(heads) != 1:
            raise Undoubled("the proof has another form of the conjugate of a node")
        b = after.get(heads[0], -1)
        c = after.get(b, -1)
        if {heads[0], b, c} != set(two):
            raise Undoubled("the proof has another form of the conjugate of a node")
        out[j] = (own, heads[0], b, c)
    return out


def halves(
    read: Diagram,
) -> tuple[dict[NodeId, int], set[int], dict[int, int], dict[int, list[int]], dict[int, int]]:
    """The places of the nodes of ``read``, its discards among them, and in the doubled diagram the
    place of each node, those of its conjugate and those of the discards inside the boxes."""
    rank = {n: j for j, n in enumerate(sorted(read.nodes))}
    both = double_with_origin(read)
    place = {n: j for j, n in enumerate(sorted(both.diagram.nodes))}
    first: dict[int, int] = {}
    twins: dict[int, list[int]] = {}
    caps: dict[int, int] = {}
    for n, back in both.origin.items():
        j = rank[back.node]
        if back.sheet.name == "PLAIN":
            first[j] = place[n]
        elif back.sheet.name == "CONJUGATE":
            twins.setdefault(j, []).append(place[n])
        else:
            caps[j] = place[n]
    return rank, {rank[g] for g in discards(read)}, first, twins, caps


def rows_of(
    read: Diagram,
    rank: dict[NodeId, int],
    roles: dict[int, tuple[int, int, int, int]],
    held: dict[int, RawNode],
) -> list[tuple[str, int, int, int]]:
    """Kind, dimension and phase row of each node with a phase, and the row of its conjugate."""
    out = set()
    for n, j in rank.items():
        if j not in roles:
            continue
        (_, kind, dim, p, _, _), q = held[roles[j][0]], held[roles[j][1]][3]
        if p == q == 0:
            continue
        legs = (*read.nodes[n].outputs, *read.nodes[n].inputs)
        if kind == "X" and any(str(leg.dim) != "2" for leg in legs):
            raise Undoubled("a phase on an X spider of dimension other than 2 beside a discard")
        if kind not in ("Z", "X") or p == 0:
            raise Undoubled("a weight in a text with discards and copies")
        out.add((kind, dim, p, q))
    return sorted(out)


def traced(
    i: int,
    read: Diagram,
    raw: tuple[list[RawNode], list[tuple[Port, Port]], tuple[list[Port], list[Port]], str],
    name: str,
    binder: tuple[str, str],
    env: str,
    unfold: str,
) -> Traced:
    """Side ``i``: ``read`` the text's diagram, ``raw`` the nodes, wires, boundary and boxes of the
    export's diagram ``name``, ``binder`` the open names with and without their type."""
    nodes, wires, (raw_outs, raw_ins), raw_boxes = raw
    rank, gs, first, twins, caps = halves(read)
    roles = roles_of(wires, first, twins)
    held = {n[0]: n for n in nodes}
    rows = rows_of(read, rank, roles, held)

    def port(ref: PortRef) -> Port:
        return rank[ref.node_id], ref.direction is Direction.OUTPUT, ref.index

    fresh = 1 + max(held)
    outside = sorted(gs - set(caps))
    caps |= {g: fresh + k for k, g in enumerate(outside)}

    def twin(r: int, p: Port) -> Port:
        if p[0] in gs:
            return caps[p[0]], False, r
        if r and roles[p[0]][2] and p[1]:
            return roles[p[0]][3], p[1], p[2]
        return roles[p[0]][r], p[1], p[2]

    # the diagram with its discards open
    direct: dict[int, tuple[Port, Port]] = {}
    own_wires: list[tuple[Port, Port]] = []
    known = set(wires)
    for w in read.wires:
        s, t = port(w.a), port(w.b)
        if s[0] in gs:
            s, t = t, s
        if t[0] in outside:
            if (twin(0, s), twin(1, s)) not in known:
                raise Undoubled("the proof joins the two halves in another direction")
            direct[t[0]] = (twin(0, s), twin(1, s))
        else:
            if (twin(0, s), twin(0, t)) not in known:
                s, t = t, s
            if any((twin(r, s), twin(r, t)) not in known for r in (0, 1)):
                raise Undoubled("the proof is over other wires than the text's")
        own_wires.append((s, t))

    def dim(p: Port) -> int:
        n = held[p[0]]
        return (n[4] if p[1] else n[5])[p[2]]

    opened: list[RawNode] = []
    for n, j in rank.items():
        if j in gs:
            if len(read.nodes[n].inputs) != 1:
                raise Undoubled("a discard on the output side")
            d = dim(direct[j][0]) if j in direct else held[caps[j]][2]
            opened.append((j, "Z", d, 0, [d], [d]))
        else:
            own = held[roles[j][0]]
            opened.append((j, own[1], own[2], own[3], own[4], own[5]))
    own_boxes = _own_boxes(read, rank, raw_boxes, lambda p: twin(0, p))
    outs = [port(p) for p in read.boundary_outputs]
    ins = [port(p) for p in read.boundary_inputs]
    ends = [(g, True, 0) for g in sorted(gs)]
    a = f"A{i}"
    vs, bind = binder
    defined = _diagram(
        a,
        f"Side {i}, each discard a wire to a further end behind the inputs.",
        opened,
        own_wires,
        (outs, [*ins, *ends]),
        own_boxes,
    )

    # the doubled diagram with a spider at each discard
    steps = []
    last, now_nodes, now_wires = name, list(nodes), list(wires)
    for k, g in enumerate(outside):
        p, q = direct[g]
        x, d = caps[g], dim(p)
        rest = [w for w in now_wires if w != (p, q)]
        now_nodes = [*now_nodes, (x, "Z", d, 0, [], [d, d])]
        now_wires = [(p, (x, False, 0)), (q, (x, False, 1)), *rest]
        new = f"E{i}_{k}"
        defined += _diagram(
            new,
            f"{last}, the wire of discard {g} cut by a spider.",
            now_nodes,
            now_wires,
            (raw_outs, raw_ins),
            [m[0] for m in _BOX.finditer(raw_boxes)],
        )
        checks = ", ".join(["by decide +kernel"] * 8)
        defined += (
            f"\ntheorem {new}_cut : Diagram.Bent {last} {new} {x} {d} {port_of(p)} {port_of(q)}\n"
            f"    {listed([pair_of(w) for w in rest])} :=\n  ⟨{checks}⟩\n"
        )
        steps.append((last, new))
        last = new
    cuts = f"(.none {last})"
    for old, new in reversed(steps):
        well = " ".join(f"(Diagram.WF_of_WFb {x}_ok.1)" for x in (old, new))
        cuts = f"(.cut {new}_cut {well} {cuts})"
    kinds = {n[0]: n[1] for n in opened}
    fs = [n for n in opened if kinds[n[0]] == "F"]
    os = [n for n in opened if kinds[n[0]] != "F" and n[0] not in gs]
    table = [
        [
            caps[j] if j in gs and r == 0 else (0 if j in gs else roles[j][r])
            for j in range(len(rank))
        ]
        for r in range(4)
    ]
    names = f"{a}_c"
    slots = len(outs) + len(ins)
    parts = " ".join(
        listed([node_of(n) for n in part]) for part in (os, fs, [n for n in opened if n[0] in gs])
    )
    facts = ", ".join(["by decide +kernel"] * 18)
    conj = [held[roles[j][1]][3] if j in roles else 0 for j in range(len(rank))]
    defined += (
        f"\n/-- The nodes of {last} by their role and the node of {a}. -/\n"
        f"def {names} (r x : ℕ) : ℕ := (({table} : List (List ℕ)).getD r []).getD x 0\n"
        f"\n/-- The phase row of the conjugate of each node. -/\n"
        f"def {a}_p (n : DNode) : ℕ := if n.ph = 0 then 0 else ({conj} : List ℕ).getD n.id 0\n"
        f"\ntheorem {a}_dbl : Diagram.Doubled {a} {last} {len(outs)} {slots}"
        f" ({a}.bnd.drop {slots})\n"
        f"    {parts}\n    {names} {a}_p :=\n  ⟨{facts}⟩\n"
    )
    proved = (
        conjugates(a, bind, env, unfold, rows)
        + f"\n/-- {name} has the value of {a} with the ends of its discards traced out. -/\n"
        f"theorem {a}_traces {bind} : Diagram.Traces {a} {name} ({env}) {len(outs)} {slots} :=\n"
        f"  Diagram.traces_of {a}_dbl (Diagram.WF_of_WFb {a}_ok.1)"
        f" (Diagram.WF_of_WFb {last}_ok.1)\n"
        f"    {cuts} _ ({a}_flat {vs}) (Diagram.conj_listed ({a}_flat {vs}) ({a}_conj {vs})\n"
        f"      (by decide +kernel))\n"
    )
    return Traced(a, defined, proved, len(outs), slots)


def conjugates(
    a: str, bind: str, env: str, unfold: str, rows: Sequence[tuple[str, int, int, int]]
) -> str:
    """The theorems that phase row 0 is zero and that the phase rows ``rows`` are conjugate."""
    table = listed([f"(.{kind}, {d}, {x}, {y})" for kind, d, x, y in rows])
    split = "List.forall_mem_cons.2 ⟨?_, " * len(rows)
    split += "fun _ h => absurd h List.not_mem_nil" + "⟩" * len(rows)
    each = "".join(
        f"  · exact .of{kind}{' rfl' if kind == 'X' else ''} fun k => by\n"
        f"      simp only [{unfold}]\n      conj_phase\n"
        for kind, *_ in rows
    )
    return (
        f"\ntheorem {a}_flat {bind} (j : ℕ) : ({env}).phase 0 j = 0 := by\n"
        f"  first | rfl | simp [{unfold}]\n"
        f"\ntheorem {a}_conj {bind} : ∀ r ∈ ({table} : List (Kind × ℕ × ℕ × ℕ)),\n"
        f"    ConjRow ({env}) r.1 r.2.1 r.2.2.1 r.2.2.2 := by\n  refine {split}\n{each}"
    )


def _own_boxes(
    read: Diagram, rank: dict[NodeId, int], raw_boxes: str, twin: Callable[[Port], Port]
) -> list[str]:
    """The boxes of the text's diagram with the multiplicity indices of the export's."""
    found = [
        (m[2], {int(x) for x in m[3].split(",") if x.strip()}, set(_PORT.findall(m[4])))
        for m in _BOX.finditer(raw_boxes)
    ]
    out = []
    for k, box in enumerate(read.bang_boxes[b] for b in sorted(read.bang_boxes)):
        if box.links or box.parent is not None or box.index is not None:
            raise Undoubled("a chain, a nested repeat or an index in a text with discards")
        if len(box.port_scope) > 1:
            raise Undoubled("several repeated legs in one line of a text with discards")
        nodes = sorted(rank[n] for n in box.node_scope)
        ports = [
            (rank[p.node_id], p.direction is Direction.OUTPUT, p.index) for p in box.port_scope
        ]
        seen = {twin((x, True, 0))[0] for x in nodes}
        legs = {(str(q[0]), str(q[1]).lower(), str(q[2])) for q in map(twin, ports)}
        mult = {m for m, xs, ps in found if (seen and seen <= xs) or (legs and legs <= ps)}
        if len(mult) != 1:
            raise Undoubled("the proof is over other boxes than the text's")
        out.append(f"⟨{k}, {mult.pop()}, none, {nodes}, {listed([port_of(p) for p in ports])}⟩")
    return out


__all__ = [
    "Traced",
    "Undoubled",
    "conjugates",
    "halves",
    "listed",
    "node_of",
    "pair_of",
    "port_of",
    "roles_of",
    "rows_of",
    "traced",
]
