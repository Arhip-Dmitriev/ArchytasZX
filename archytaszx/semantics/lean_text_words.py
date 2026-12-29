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

"""``main_text`` for exports over ``IDiagram`` terms, whose copies are named by index words.

Such an export ends in ``DEqual (powE d fun _ _ => 0) … (idxL.expand n) … (idxR.expand n)``. Lean
reads each ``tree`` line as links (:func:`as_links`), writes the text by index words and compares it
with the term, by ``sideT_ok`` of ``ArchytasZX/ReadTree.lean``.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass

from archytaszx.diagram.bangbox import BangBox
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.lean_net import _KINDS
from archytaszx.semantics.lean_text_open import Open, bound, used_names

_TREE = re.compile(r"^(\s*)tree(\s+\w+\s*:\s*)(\w+\.\w+)\s*<-\s*(.*?)\s*$")
_ENV = re.compile(r"\(?powE (\S+|\(\d+ : ℕ\)) fun _ _ => 0\)?")
_NODE = re.compile(
    r"⟨\"[A-Za-z]+\d+\", fun \w+ => [^\n]*?, \.(\w+), fun _ _ => (\d+), fun _ _ => 0, "
    r"fun (?:_|n) _ => ([^\n]*?), fun (?:_|n) _ => ([^\n]*?)⟩"
)
_LEGS = re.compile(r"\[(?:(\d+)(?:, \1)*)?\]|List\.replicate \([^()]*\) (\d+)")
_SIZE = re.compile(r"[\w\s+*^()]+")


class Unworded(Exception):
    """An export or a text that :func:`side` does not cover."""


@dataclass(frozen=True, slots=True)
class Term:
    """An ``IDiagram`` of an export: its name, the namespace of its theorems and the dimension index
    of each node."""

    name: str
    space: str
    dims: tuple[int, ...]
    kinds: tuple[str, ...]


def as_links(text: str) -> str:
    """``text`` with ``tree B: r <- p, q`` as ``chain B: p -> r, q -> r``."""

    def row(line: str) -> str:
        m = _TREE.match(line)
        if m is None:
            return line
        links = ", ".join(f"{p.strip()} -> {m[3]}" for p in m[4].split(","))
        return f"{m[1]}chain{m[2]}{links}"

    return re.sub(r"[^\n;]+", lambda m: row(m[0]), text)


def without_trees(text: str) -> str:
    """``text`` without its trees and the ``repeat`` lines of their boxes."""
    rows = re.split(r"[\n;]", text)
    trees = {m[2].strip(" \t:") for row in rows if (m := _TREE.match(row))}
    kept = []
    for row in rows:
        box = re.match(r"\s*repeat\b[^:]*\bas\s+(\w+)", row)
        if _TREE.match(row) is None and (box is None or box[1] not in trees):
            kept.append(row)
    return "\n".join(kept)


def _fits(read: Diagram, box: BangBox) -> None:
    """Unworded unless ``box`` meets the conditions of ``Src.fitT``."""
    outs, ins = list(read.boundary_outputs), list(read.boundary_inputs)
    here = [p for p in (*outs, *ins) if p.node_id in box.node_scope]
    if box.links or box.pair_of is not None or box.parent is not None or box.align is not None:
        raise Unworded("a chain, pairs or a box in a box next to templates")
    if not box.tree:
        if len(here) > 1:
            raise Unworded("a repeated part with more than one open leg")
        return
    root, kids = box.tree_parent, list(box.tree)
    if root is None or len(kids) < 2 or len(set(kids)) < len(kids):
        raise Unworded("a tree without two different children")
    legs = (root, *kids)
    if any(p.node_id not in box.node_scope for p in legs) or root.direction is Direction.OUTPUT:
        raise Unworded("a tree that does not hang from an input of its box")
    if any(p.direction is Direction.INPUT for p in kids):
        raise Unworded("a tree with a child on an input")
    if any(p not in kids for p in here):
        raise Unworded("a tree with an open leg that no child hangs from")
    if not any(outs[i : i + len(kids)] == kids for i in range(len(outs))):
        raise Unworded("the outputs of a tree are not side by side in the order of its children")
    left = [
        w for w in read.wires if (w.a.node_id in box.node_scope) != (w.b.node_id in box.node_scope)
    ]
    if len(left) != 1 or root not in (left[0].a, left[0].b):
        raise Unworded("a tree wired to the rest by other legs than the one it hangs from")


def open_names(texts: Sequence[str]) -> dict[str, str]:
    """The export's variables ``d`` and ``n`` with the texts' names for them, when the texts leave
    one dimension and one count open."""
    found: dict[str, list[str]] = {"dim": [], "count": []}
    for text in texts:
        for m in re.finditer(r"(?:^|[\n;])\s*(dim|count)\s+([^\n;]*)", text):
            found[m[1]] += [x.strip() for x in m[2].split(",") if "=" not in x]
    out = {}
    for variable, kind in (("d", "dim"), ("n", "count")):
        names = list(dict.fromkeys(found[kind]))
        if len(names) > 1:
            raise Unworded(f"the proof has one {kind}, the texts leave {', '.join(names)} open")
        if names:
            out[variable] = names[0]
    return out


def term_space(source: str, name: str) -> str | None:
    """The namespace of the theorems on the definition ``name`` of ``source``."""
    space = re.search(rf"\ntheorem {name}_expand [^\n]*= (\w+)\.[LR]\.expand n := rfl", source)
    return space and space[1]


def term(source: str, name: str) -> Term:
    """The definition ``name`` of ``source``."""
    at = source.index(f"\ndef {name} : IDiagram :=")
    body = source[at : source.index("wires :=", at)]
    space = term_space(source, name)
    rows = _NODE.findall(body)
    if space is None or len(rows) != body.count('⟨"'):
        raise Unworded("the proof has phases or dimensions that depend on the copy")
    dims = []
    for _, dim, *legs in rows:
        held = [_LEGS.fullmatch(x) for x in legs]
        if any(m is None or (m[1] or m[2] or dim) != dim for m in held):
            raise Unworded("the proof has a node with legs of different dimensions")
        dims.append(int(dim))
    return Term(name, space, tuple(dims), tuple(k for k, *_ in rows))


def _port(p: PortRef, rank: dict[int, int]) -> str:
    """``p`` in Lean."""
    side = "true" if p.direction is Direction.OUTPUT else "false"
    return f"⟨{rank[int(p.node_id)]}, {side}, {p.index}⟩"


def _based(read: Diagram, of: Term) -> tuple[str, str]:
    """The text's nodes and box in Lean by the dimension indices of ``of``, and the box's count."""
    rank = {int(n): i for i, n in enumerate(sorted(read.nodes))}
    nodes = [read.nodes[n] for n in sorted(read.nodes)]
    kinds = tuple(_KINDS.get(n.generator_type.name, "") for n in nodes)
    if kinds != of.kinds:
        raise Unworded("the proof lists the nodes in another order than the text")
    if not set(kinds) <= {"Z", "X", "F", "T", "Ti"}:
        raise Unworded("a node other than Z, X, F, T and Ti in a text with a tree")
    boxes = list(read.bang_boxes.values())
    if len(boxes) != 1:
        raise Unworded("a side without one repeated part")
    box = boxes[0]
    _fits(read, box)
    rows = [
        f"⟨{i}, .{k}, {d}, 0, [{', '.join([str(d)] * len(n.outputs))}], "
        f"[{', '.join([str(d)] * len(n.inputs))}]⟩"
        for i, (n, k, d) in enumerate(zip(nodes, kinds, of.dims, strict=True))
    ]
    inner = ", ".join(str(rank[int(n)]) for n in sorted(box.node_scope))
    legs = ", ".join(sorted(_port(p, rank) for p in box.port_scope))
    count = str(box.multiplicity.to_sympy()).replace("**", " ^ ")
    if not _SIZE.fullmatch(count):
        raise Unworded(f"the count {count}")
    count = re.sub(r"[A-Za-z_]\w*", lambda m: bound(m[0]), count)
    body = f"{{ nodes := [{', '.join(rows)}],\n    wires := [], outs := [], ins := [],\n"
    return f"{body}    boxes := [⟨0, 0, none, [{inner}], [{legs}]⟩] }}", f"({count})"


def side(
    i: int,
    quoted: tuple[str, str],
    free: Open,
    env: str,
    goal: str,
    read: Diagram,
    of: Term,
    scalar: str,
    tactic: str,
) -> str:
    """The Lean text of side ``i``: ``quoted`` the text and the text with links for trees, ``env``,
    ``goal`` and ``scalar`` the environment, the diagram and the scalar in the export's theorem;
    ``tactic`` proves the scalar."""
    if _ENV.fullmatch(env.strip()) is None:
        raise Unworded("the proof has phases")
    t, b = f"T{i}", f"T{i}b" if quoted[0] != quoted[1] else f"T{i}"
    vs, at = " ".join(free.bound), " ".join(free.shifted())
    based, count = _based(read, of)

    def shifted(said: str) -> str:
        for x in map(bound, free.positive):
            said = re.sub(rf"(?<![\w.'\"]){re.escape(x)}(?![\w'\"])", f"({x} + 1)", said)
        return said

    def code(name: str) -> str:
        return str(int.from_bytes(name.encode(), "big"))

    pairs = list(zip(free.names, free.shifted(), strict=True))
    given = "[" + ", ".join(f'("{x}", {y})' for x, y in pairs) + "]"
    codes = "[" + ", ".join(f"({code(x)}, {y})" for x, y in pairs) + "]"
    keys = ", ".join(map(code, free.names))
    plus = ", ".join(map(code, free.positive))
    held = "(PosIn.nil _)"
    for x in reversed(free.positive):
        value = f"(c := {code(x)}) (v := ({bound(x)} + 1)) (cs := {codes})"
        held = f"(PosIn.cons {value} rfl (Nat.succ_pos _) {held})"
    src, whole = f"({t}_src {at})", f"({shifted(env)})"
    base = f"({{ {env} with mult := fun _ => {count} }})"

    def sym(what: str) -> str:
        return f"sym% {what} {b} false B{i} {base} {free.standing}"

    def fact(tail: str, said: str) -> str:
        return f"theorem {t}_{tail} : ∀ {vs} : ℕ, {said} := krfl\n"

    def dims(field: str, *ports: str) -> str:
        lists = [f"{src}.{field}.map fun w => {src}.dia.portDim w.{p}" for p in ports]
        return f"({lists[0]}) = {lists[1]}"

    out = [f"\n/-- The text of side {i}. -/\ndef {t} : String := {quoted[0]}\n"]
    out.append(f"theorem {t}_chars : {t} = String.ofList (chars% {t}) := krfl\n")
    if b != t:
        said = f"The text {t}, its tree lines as links"
        out.append(f"/-- {said}. -/\ndef {b} : String := {quoted[1]}\n")
        out.append(f"theorem {b}_chars : {b} = String.ofList (chars% {b}) := krfl\n")
    own = ", ".join(
        f"{t}_{x} {vs}" for x in ("once", "mixed", "typed", "linked", "ends", "sc", "ec")
    )
    same = " ".join(f"({t}_{x} {vs})" for x in ("nodes", "wires", "outs", "ins"))
    ends = f"{src}.outs.all (·.out) && {src}.ins.all (!·.out) && {src}.fitT"
    form = shifted(goal)
    hyps = "".join(f" ({h} : {said})" for h, said in free.hyps)
    good = f"{of.space}.good{of.name[-1]}"
    out += [
        (
            f"/-- The nodes and the box of side {i} by the dimensions of {of.name}. -/\n"
            f"def B{i} : Diagram :=\n  {based}\n"
        ),
        (
            f"/-- What side {i} says. -/\nnoncomputable def {t}_src {free.binder} : Read.Src :=\n"
            f"  {sym('src')}\n"
        ),
        (
            f"/-- What side {i} says, its sizes as typed. -/\n"
            f"noncomputable def {t}_text {free.binder} : Read.Src :=\n  {sym('text')}\n"
        ),
        f"def {t}_scalars {free.binder} : List Ex := {sym('scalars')}\n",
        f"noncomputable def {t}_copies {free.binder} : List (Ex × ℕ) := {sym('copies')}\n",
        (
            f"theorem {t}_codes {free.binder} : codes {given} = some {codes} :=\n"
            f"  codes_zip [{', '.join(chr(34) + x + chr(34) for x in free.names)}] [{keys}] "
            f"[{', '.join(free.shifted())}] krfl krfl\n"
        ),
        fact("keyed", f"readV [{plus}] [{keys}] {codes} (chars% {b}) = some ({t}_text {at})"),
        f"theorem {t}_form {free.binder} : {t}_text {at} = {src} := by\n  text_sizes [powE]\n",
        (
            f"theorem {t}_tree {free.binder} : ReadTree {given} {t} {src} :=\n"
            f"  readTree_of ({t}_codes {vs}) {t}_chars {b}_chars krfl krfl\n"
            f"    ((readC_ofV (ks := [{keys}]) {held} rfl ({t}_keyed {vs})).trans\n"
            f"      (congrArg some ({t}_form {vs})))\n"
        ),
        fact("once", f"{src}.onceb = true"),
        fact("mixed", f"{src}.mixed = false"),
        fact("typed", dims("wires", "1", "2")),
        fact("linked", dims("links", "2.1", "2.2")),
        fact("ends", f"({ends}) = true"),
        fact("sc", f"{src}.scalar = {t}_scalars {at}"),
        fact("ec", f"{src}.eachC = {t}_copies {at}"),
        *(fact(x, f"{src}.byWords.{x} = ({form}).{x}") for x in ("wires", "outs", "ins")),
        (
            f"theorem {t}_nodes {free.binder} :\n    List.Forall₂ (NodeT {src}.env {whole} "
            f"{form.rpartition(' ')[2]}) {src}.idx.nodes {of.name}.nodes := by\n  alike_by\n"
        ),
        (
            f"theorem {t}_side {free.binder} : SideT {given} {t} {whole}\n"
            f"    (totL ({t}_scalars {at}) ({t}_copies {at})) ({form}) :=\n"
            f"  sideT_ok ({t}_tree {vs}) ⟨{own}⟩\n    ({good} _) {same}\n"
        ),
        (
            f"theorem {t}_total {free.binder}{hyps} :\n"
            f"    totL ({t}_scalars {vs}) ({t}_copies {vs}) = 1 * {scalar} := by\n"
            f"  unfold {t}_scalars {t}_copies\n  {tactic}\n"
        ),
    ]
    return "\n".join(out)


def closing(free: Open, proof: str) -> str:
    """The Lean text of ``main_text``."""
    vs, at = " ".join(free.bound), " ".join(free.shifted())
    hyps = "".join(f" ({h} : {said})" for h, said in free.hyps)
    shift = "".join(
        f"  obtain ⟨{x}, rfl⟩ : ∃ m, {x} = m + 1 := ⟨{x} - 1, by omega⟩\n"
        for x in map(bound, free.positive)
    )
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    return f"""
/-- For these values of the open names the two texts are read and are the same tensor. -/
theorem main_text {free.binder}{hyps} : SameTree {free.values} T0 T1 := by
{shift}  exact sameTree_of {used_names(free.names)}
    ({proof}) rfl (T0_side {vs}) (T1_side {vs})
    (T0_total {at}{pos}) (T1_total {at}{pos})
"""


__all__ = [
    "Term",
    "Unworded",
    "as_links",
    "closing",
    "open_names",
    "side",
    "term",
    "term_space",
    "without_trees",
]
