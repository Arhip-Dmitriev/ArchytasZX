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

"""Texts whose boxes have links, against the copied diagram of an export.

An export states such a side as ``(F.famExpand k).thinAll xs``, ``F`` a template with a phaseless
Z(1->1) on each joint and each open end of the links, or as ``D.expandOpen c k``. :func:`linked`
reads the template from the export and writes the diagram of the text by the same indices;
``ArchytasZX/ReadSymFam.lean`` has the theorems over the two.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass

Port = tuple[int, bool, int]

_PORT = re.compile(r"⟨(\d+), (true|false), (\d+)⟩")
_NODE = re.compile(r"⟨(\d+), \.\w+, \d+, \d+, \[[^\]]*\], \[[^\]]*\]⟩")
_BOX = re.compile(r"⟨\d+, \d+, (?:none|\(?some \d+\)?), \[[^\]]*\], \[[^\]]*\]⟩")


@dataclass(frozen=True, slots=True)
class Linked:
    """A side with links: ``base`` the name and ``defined`` the Lean definition of the text's
    diagram, ``links`` the links in Lean, ``count`` the number of copies, ``goal`` the side in the
    export's theorem, ``facts`` the closed conditions as ``(name, statement)`` and ``proof`` the
    theorem that uses them; ``outs`` the number of open output legs; ``ring`` for a ring whether its
    count at 0 is ``none`` or ``some``; ``bare`` for a template without copies; ``ends`` the boxes
    of its open output legs; ``family`` the template whose phases read the copy index."""

    base: str
    defined: str
    links: str
    count: str
    goal: str
    fit: str
    lemma: str
    outs: str
    ring: str = ""
    bare: bool = False
    ends: str = ""
    family: str = ""


class Unlinked(Exception):
    """A copied diagram of a form that :func:`linked` does not read."""


def held_definition(source: str, name: str, kind: str) -> str:
    """The definition ``name`` of type ``kind``."""
    at = source.rfind(f"\ndef {name} : {kind} ")
    if at < 0:
        raise Unlinked(f"no template {name}")
    return source[at : source.index("\n\n", at + 1)]


def list_field(body: str, name: str) -> str:
    """The list in the field ``name`` of ``body``."""
    at = body.find(f"{name} := [")
    if at < 0:
        return "[]"
    start = at + len(name) + 4
    depth = 0
    for i in range(start, len(body)):
        depth += (body[i] in "[⟨") - (body[i] in "]⟩")
        if depth == 0:
            return body[start : i + 1]
    raise Unlinked("a template of another form")


def _lean(port: Port) -> str:
    return f"⟨{port[0]}, {str(port[1]).lower()}, {port[2]}⟩"


def _pair(wire: tuple[Port, Port]) -> str:
    return f"({_lean(wire[0])}, {_lean(wire[1])})"


def _ports(text: str) -> list[Port]:
    return [(int(a), b == "true", int(c)) for a, b, c in _PORT.findall(text)]


def _ordered(wires: list[tuple[Port, Port]]) -> list[tuple[Port, Port]]:
    """The wires in the order of ``Read.wireLe``: by the lower end."""
    return sorted(wires, key=min)


@dataclass(frozen=True, slots=True)
class Copies:
    """A copied side as an export states it: the template ``name``, the function ``form`` that
    copies it, the chain given to it, the nodes ``thin`` removed after it, the number of copies and
    for a ring whether its count at 0 is ``none`` or ``some``."""

    name: str
    form: str
    chain: str
    thin: str
    count: str
    ring: str


def _thinned(term: str, args: Callable[[str], list[str]]) -> tuple[list[str], str]:
    """The arguments of ``term`` without ``.thinAll xs``, and ``xs``."""
    parts = args(term)
    inner, _, form = parts[0].rpartition(".")
    if form == "thinAll" and len(parts) == 2 and inner[:1] + inner[-1:] == "()":
        return args(inner[1:-1]), parts[1]
    return parts, "[]"


def copies(source: str, term: str, args: Callable[[str], list[str]]) -> Copies:
    """The parts of the side ``term``."""
    parts, thin = _thinned(term, args)
    ring = ""
    if parts[0] in ("sideL", "sideR") and len(parts) == 2:
        cases = re.search(
            rf"\ndef {parts[0]} : ℕ → Diagram\n  \| 0 => (.*)\n  \| n \+ 1 => (.*)\n", source
        )
        if cases is None:
            raise Unlinked("a side by cases of another form")
        ring = "none" if "famExpand 0" in cases[1] else "some"
        above, thin = _thinned(cases[2][1:-1], args)
        above[-1] = re.sub(r"\(n \+ 1\)|\bn \+ 1\b", "n", above[-1])
        parts = [*above[:-1], re.sub(r"\bn\b", lambda _: parts[1], above[-1])]
    name, _, form = parts[0].partition(".")
    if len(parts) != {"famExpand": 2, "expandOpen": 3}.get(form):
        raise Unlinked(f"the proof expands a diagram by {form or 'copies'}")
    return Copies(name, form, parts[1] if len(parts) == 3 else "", thin, parts[-1], ring)


def linked(
    source: str,
    i: int,
    term: str,
    text_ends: tuple[list[tuple[Port, Port]], list[Port], list[Port], int, list[tuple[Port, Port]]],
    args: Callable[[str], list[str]],
    cyclic: bool = False,
    rows: tuple[int, int] | None = None,
) -> Linked:
    """Side ``i``, stated as ``term``; ``cyclic`` for a text with rings; ``text_ends`` holds the
    wires, outputs, inputs, the number of nodes and the links of the text; ``rows`` the numbers of
    phase rows that all copies share and that each copy has when phases read the copy index."""
    wires, outs, ins, count, tied = text_ends
    held = copies(source, term, args)
    name, form, thin, times, ring = held.name, held.form, held.thin, held.count, held.ring
    if form == "expandOpen":
        return _open(source, i, name, held.chain, times, text_ends)
    body = held_definition(source, name, "FamDiagram")
    if re.search(r"^  (?:pairs|dim|legs) := ", body, re.MULTILINE):
        raise Unlinked("the copies are linked in pairs or differ in their legs or dimensions")
    if (ph := re.search(r"^  ph := (\w+)", body, re.MULTILINE)) and not re.search(
        rf"\ndef {ph[1]} : [^\n]* := \[\]", source
    ):
        raise Unlinked("a phase that depends on the copy")
    indexed = "\n  ph := [(" in body
    if indexed and (rows is None or ring):
        raise Unlinked("a phase that depends on the copy")
    nodes = [m[0] for m in _NODE.finditer(list_field(body, "nodes")) if int(m[1]) < count]
    base = f"Q{i}"
    links = re.findall(rf"⟨({_PORT.pattern}), ({_PORT.pattern}), ", list_field(body, "links"))
    pairs = ", ".join(f"({m[0]}, {m[4]})" for m in links)
    _same_links(tied, pairs)
    boxes = _BOX.findall(list_field(body, "boxes"))
    defined = _diagram(i, nodes, _ordered(wires), outs, ins, boxes)
    if not boxes:
        if len(nodes) != len(_NODE.findall(list_field(body, "nodes"))):
            raise Unlinked("a side without copies that has added nodes")
        return Linked(base, defined, "[]", times, term, "", "", f"{base}.outs.length", ring, True)
    added = {int(m[1]) for m in _NODE.finditer(list_field(body, "nodes"))} - set(range(count))
    if added != {int(x) for x in re.findall(r"\d+", thin)}:
        raise Unlinked("a statement that keeps nodes added at chain ends")
    joined = {q for ab in tied for q in ab}
    listed_wires = _ports(list_field(body, "wires"))
    free = [w for w in _ordered(wires) if not joined & {*w}]
    if list(zip(listed_wires[::2], listed_wires[1::2], strict=True)) != free:
        raise Unlinked("the proof lists the wires in another order")
    if ring and not cyclic:
        raise Unlinked("a ring against a chain with open ends")
    if indexed and rows is not None:
        ends = f"({name}.base.outs.map {name}.base.legChain)"
        shared, own = rows
        fit = f"chkBy {{pairs}} {{dims}} {ends} {{dia}} {base} [{pairs}] {name} {thin} {{readers}}"
        return Linked(
            base,
            defined,
            f"[{pairs}]",
            times,
            term,
            f"{fit} {shared} ({shared} + {own})",
            "sideBy_ok",
            f"(outN (fun _ => {times}) {ends})",
            ends=ends,
            family=name,
        )
    inner = {int(x) for x in re.findall(r"\d+", boxes[0].split("[", 1)[1].split("]")[0])}
    legged = any(q[0] in inner and q not in joined for q in (*outs, *ins))
    if len(boxes) == 1 and not ring and not legged:
        chain = f"⟨{boxes[0]}, [{pairs}]⟩"
        return Linked(
            base,
            defined,
            f"({chain} : DChain).links",
            times,
            term,
            f"(chkSO {{pairs}} {{dims}} {{dia}} {base} {chain} "
            f"&& chkFold {base} {chain} {name} {thin})",
            "sideSX_ok",
            f"{base}.outs.length",
        )
    ends = f"({name}.base.outs.map {name}.base.legChain)"
    fit = f"chkSF {{pairs}} {{dims}} {ends} {{dia}} {base} [{pairs}] {name} {thin}"
    if not ring:
        fit = f"({fit} && famly {{dia}} [{pairs}])"
    return Linked(
        base,
        defined,
        f"[{pairs}]",
        times,
        term,
        fit,
        "sideSL_ok" if ring else "sideSF_ok",
        f"(outN (fun _ => {times}) {ends})",
        ring,
        ends=ends,
    )


def _same_links(tied: list[tuple[Port, Port]], stated: str) -> None:
    """Nothing when the links ``tied`` of the text are the pairs of ports in ``stated``."""
    held = _ports(stated)
    if list(zip(held[::2], held[1::2], strict=True)) != tied:
        raise Unlinked("the proof takes the links in another order or direction")


def _open(
    source: str,
    i: int,
    name: str,
    chain: str,
    count: str,
    text_ends: tuple[list[tuple[Port, Port]], list[Port], list[Port], int, list[tuple[Port, Port]]],
) -> Linked:
    """Side ``i`` stated as ``name.expandOpen chain count``."""
    wires = text_ends[0]
    body = held_definition(source, name, "Diagram")
    held = _ports(list_field(body, "wires"))
    if list(zip(held[::2], held[1::2], strict=True)) != _ordered(wires):
        raise Unlinked("the proof lists the wires in another order")
    _same_links(text_ends[4], held_definition(source, chain, "DChain"))
    return Linked(
        name,
        "",
        f"{chain}.links",
        count,
        f"{name}.expandOpen {chain} {count}",
        f"chkSO {{pairs}} {{dims}} {{dia}} {name} {chain}",
        "sideSO_ok",
        f"{name}.outs.length",
    )


def _diagram(
    i: int,
    nodes: list[str],
    wires: list[tuple[Port, Port]],
    outs: list[Port],
    ins: list[Port],
    boxes: list[str],
) -> str:
    """The Lean definition of the text's diagram of side ``i``."""

    def listed(items: list[str]) -> str:
        return "[" + ", ".join(items) + "]"

    return (
        f"\n/-- The diagram of side {i}'s text, by the indices of the template. -/\n"
        f"def Q{i} : Diagram :=\n"
        f"  {{ nodes := {listed(nodes)},\n"
        f"    wires := {listed([_pair(w) for w in wires])},\n"
        f"    outs := {listed([_lean(p) for p in outs])},\n"
        f"    ins := {listed([_lean(p) for p in ins])},\n"
        f"    boxes := {listed(boxes)} }}\n"
    )


__all__ = [
    "Copies",
    "Linked",
    "Unlinked",
    "copies",
    "held_definition",
    "linked",
    "list_field",
]
