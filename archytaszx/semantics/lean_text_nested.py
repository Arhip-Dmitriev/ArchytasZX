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

"""``main_text`` for exports whose texts have pairs, chains or boxes in boxes with sizes and phases
by copy index.

Lean reads the lines without what is particular to such boxes (:func:`plain_lines`) at each copy,
keeps the rest in ``Nested``, writes the text by index words and compares it with the export's
``IDiagram``, by ``sideWords_ok`` of ``ArchytasZX/ReadWords.lean``.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.diagram.bangbox import BangBox
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.lean_net import _KINDS
from archytaszx.semantics.lean_text_open import Open, bound, used_names
from archytaszx.semantics.lean_text_words import Unworded

_BOX = re.compile(r"^\s*(repeat|pairs)\b([^:]*)")
_PORTS = re.compile(r"^\s*(left|right)\s+(\w+)\s*:\s*(.*?)\s*$")
_OWN = re.compile(r"\s*(?:pairs|left|right|align)\b|\s*repeat\b[^:]*\s(?:in|index)\s")
_PHASES = {"FamQram": "↓FamQram.phase1, ↓FamQram.phase3, FamQram.φq"}
_PHASE = re.compile(
    r"phase\{(?:\d+:1/2|(?P<k>[A-Za-z]\w*):(?:(?P=k)/2\^\w+|-?[A-Za-z]\w*\*(?P=k)/2\^\w+"
    r"|-\([A-Za-z]\w*\*(?P=k)(?:\)/2\^\w+|/2\^\w+\))))\}"
)
_SIZE = re.compile(r"[12]|2\^(?:\w+|\(\w+\+\d+\))")


@dataclass(frozen=True, slots=True)
class Lines:
    """A text's plain lines, the indices of its boxes and of its boxes in boxes, for each box the
    one around it and whether it is of pairs, and the aligned boxes."""

    text: str
    index: tuple[str, ...]
    inner: tuple[str, ...]
    up: tuple[int | None, ...]
    pair: tuple[bool, ...]
    align: tuple[tuple[int, int], ...]


def _after(word: str, said: str) -> str | None:
    """The word behind ``word`` in ``said``."""
    m = re.search(rf"\b{word}\s+(\w+)", said)
    return m[1] if m else None


def _last(names: list[str]) -> tuple[str, ...]:
    """``names`` each once, in the order of their last places, as ``List.dedup``."""
    return tuple(reversed(dict.fromkeys(reversed(names))))


def plain_lines(text: str) -> Lines:
    """``text`` as ``plainLine`` writes it: boxes in boxes and pairs as boxes, ``left P: p`` and
    ``right P: p`` as links ``p -> p``, no ``index`` and no ``align``."""
    names: list[str] = []
    around: list[str | None] = []
    pair: list[bool] = []
    of: dict[str, str | None] = {}
    index: list[str] = []
    inner: list[str] = []
    aligned: list[tuple[str, str]] = []
    rows = re.split(r"[\n;]", text)
    for row in rows:
        if m := _BOX.match(row):
            pairs = m[1] == "pairs"
            name = _after("pairs", m[0]) if pairs else _after("as", m[2])
            up = _after("of" if pairs else "in", m[2])
            if name is None:
                raise Unworded("a repeated part without a name next to pairs or boxes in boxes")
            names.append(name)
            around.append(up)
            pair.append(pairs)
            if pairs:
                of[name] = up
            elif (j := _after("index", m[2])) is not None:
                (index if up is None else inner).append(j)
        elif m := re.match(r"\s*align\s+(\w+)\s+with\s+(\w+)\s*$", row):
            aligned.append((m[1], m[2]))
    out = []
    for row in rows:
        said = row
        if m := _BOX.match(row):
            head = f"repeat 0 as {_after('pairs', m[0])}" if m[1] == "pairs" else m[0]
            said = re.sub(r"\s+(?:index|in)\s+\w+", "", head) + row[m.end() :]
        elif m := _PORTS.match(row):
            box = m[2] if m[1] == "left" else of.get(m[2])
            ports = re.split(r"\s*,\s*", m[3])
            said = f"chain {box}: " + ", ".join(f"{p} -> {p}" for p in ports)
        elif re.match(r"\s*align\b", row):
            said = ""
        out.append(said)
    try:
        ups = tuple(None if x is None else names.index(x) for x in around)
        align = tuple((names.index(a), names.index(b)) for a, b in aligned)
    except ValueError as exc:
        raise Unworded("a line names a repeated part that is not there") from exc
    once = _last(index), _last(inner)
    return Lines("\n".join(out), *once, ups, tuple(pair), align)


def nested(text: str) -> bool:
    """Whether ``text`` has a line that only this reader covers."""
    return any(_OWN.match(row) for row in re.split(r"[\n;]", text))


def _around(box: BangBox) -> object:
    """The box that ``box`` is in or pairs."""
    return box.pair_of if box.pair_of is not None else box.parent


def _homes(read: Diagram) -> dict[int, BangBox]:
    """The innermost box of each node that is in one."""
    out: dict[int, BangBox] = {}
    for box in read.bang_boxes.values():
        for n in box.node_scope:
            old = out.get(int(n))
            if old is None or box.parent == old.id:
                out[int(n)] = box
            elif old.parent != box.id:
                raise Unworded("a node in two repeated parts, neither in the other")
    return out


def fits(read: Diagram) -> None:
    """Unworded unless ``read`` meets the conditions of ``Nested.fit``."""
    boxes = read.bang_boxes
    if any(b.tree or b.feed is not None for b in boxes.values()):
        raise Unworded("a tree next to pairs or boxes in boxes")
    if any(b.cyclic or b.sheets or b.port_scope for b in boxes.values()):
        raise Unworded("a cyclic chain or repeated legs next to pairs or boxes in boxes")
    if any(b.copy_scalar is not None for b in boxes.values()):
        raise Unworded("a copy scalar in a text with pairs or boxes in boxes")
    plain = {b.id for b in boxes.values() if _around(b) is None}
    if any(_around(b) is not None and _around(b) not in plain for b in boxes.values()):
        raise Unworded("a repeated part in one that is itself in another")
    if any(len(b.links) > 1 or (b.links and b.pair_of is not None) for b in boxes.values()):
        raise Unworded("a repeated part with more than one link")
    kinds = {_KINDS.get(n.generator_type.name, "") for n in read.nodes.values()}
    if not kinds <= {"Z", "X", "F", "T", "Ti", "B", "S"}:
        raise Unworded("a node other than Z, X, F, T, Ti, B and S next to pairs or boxes in boxes")
    home = _homes(read)
    ends = {p for b in boxes.values() for link in b.links for p in link}

    def finer(p: PortRef, q: PortRef) -> bool:
        a, b = home.get(int(p.node_id)), home.get(int(q.node_id))
        spider = _KINDS[read.nodes[p.node_id].generator_type.name] in ("Z", "X")
        if b is None or not spider or p in ends or q in ends:
            return False
        if a is None:
            return _around(b) is None
        if b.pair_of is not None and (p in b.left_ports) == (p in b.right_ports):
            return False
        return _around(b) == a.id or b.align == a.id

    for w in read.wires:
        a, b = home.get(int(w.a.node_id)), home.get(int(w.b.node_id))
        if (a and a.id) == (b and b.id) or finer(w.a, w.b) or finer(w.b, w.a):
            continue
        if (w.a in ends) == (w.b in ends):
            raise Unworded("a wire between repeated parts that are not one in the other or aligned")
    for ports, way in (
        (read.boundary_outputs, Direction.OUTPUT),
        (read.boundary_inputs, Direction.INPUT),
    ):
        at = [home[int(p.node_id)] for p in ports if int(p.node_id) in home]
        if any(_around(b) is not None for b in at):
            raise Unworded("an open leg in pairs or in a box in a box")
        if len({b.id for b in at}) < len(at):
            raise Unworded("a repeated part with more than one open leg on a side")
        if any(p.direction is not way for p in ports):
            raise Unworded("an output on an input leg or an input on an output leg")


def sizes_covered(text: str) -> None:
    """Unworded for a size other than 1, 2 and a power of 2."""
    bare = re.sub(r"phase\s*\{[^}]*\}", "", text)
    for m in re.finditer(r"=\s*[A-Za-z]\w*\(([^\n;#]*)\)", bare):
        for size in m[1].split(","):
            said = re.sub(r"\s+|\bliteral\b", "", size)
            if "->" not in size and _SIZE.fullmatch(said) is None:
                raise Unworded(f"the size {size.strip()} next to pairs or boxes in boxes")


def phases_covered(text: str) -> None:
    """Unworded for a phase other than ``{m: 1/2}``, ``{k: k/2^n}`` and ``{k: ±v*k/2^n}``."""
    for m in re.finditer(r"\bphase\b[^\n;#]*", text):
        if _PHASE.fullmatch(re.sub(r"\s", "", m[0])) is None:
            raise Unworded(f"{m[0].strip()} next to pairs, chains by index or boxes in boxes")


def tower_tactic(said: str, goal: str) -> str | None:
    """The tactic for a scalar ``2^a*(2^b)^(2^n)`` that is the export's ``rt 2 ^ 2 ^ n``."""
    m = re.fullmatch(r"2\^\((.*)\)\*\(2\^\((.*)\)\)\^\(2\^(\w+)\)", re.sub(r"\s", "", said))
    held = "" if m is None else re.sub(rf"\b{m[3]}\b|\d+|[-+*/^()]", "", m[1] + " " + m[2])
    if m is None or held.strip() or goal.strip("() ") != f"rt 2 ^ 2 ^ {bound(m[3])}":
        return None
    n = sp.Symbol(m[3], integer=True, nonnegative=True)
    a, b = (sp.sympify(x.replace("^", "**"), locals={m[3]: n}) for x in (m[1], m[2]))
    return "scal_tower" if sp.expand(a + 2**n * b - 2**n / 2) == 0 else None


def nested_side(
    i: int,
    quoted: tuple[str, str],
    said: Lines,
    frees: tuple[Open, Open],
    env: str,
    goal: str,
    spec: tuple[str, str],
    scalar: str,
    tactic: str,
) -> str:
    """The Lean text of side ``i``: ``quoted`` the text and its plain lines, ``frees`` the open
    names without and with the indices, ``env``, ``goal`` and ``scalar`` the environment, the
    diagram and the scalar in the export's theorem, ``spec`` the namespace of its theorems and the
    name of its phases; ``tactic`` proves the scalar."""
    t, b = f"T{i}", f"T{i}b"
    free, whole = frees
    vs, at = " ".join(free.bound), " ".join(free.shifted())
    idx, count = goal.partition(".")[0], free.shifted()[0]

    def shifted(form: str) -> str:
        for x in map(bound, free.positive):
            form = re.sub(rf"(?<![\w.'\"]){re.escape(x)}(?![\w'\"])", f"({x} + 1)", form)
        return form

    def code(name: str) -> str:
        return str(int.from_bytes(name.encode(), "big"))

    def strings(names: tuple[str, ...]) -> str:
        return "[" + ", ".join(f'"{x}"' for x in names) + "]"

    pairs = list(zip(whole.names, whole.shifted(), strict=True))
    given = "[" + ", ".join(f'("{x}", {y})' for x, y in pairs) + "]"
    own = "[" + ", ".join(f'("{x}", {y})' for x, y in pairs[: len(free.names)]) + "]"
    codes = "[" + ", ".join(f"({code(x)}, {y})" for x, y in pairs) + "]"
    keys = ", ".join(map(code, whole.names))
    plus = ", ".join(map(code, free.positive))
    held = "(PosIn.nil _)"
    for x in reversed(free.positive):
        held = f"(PosIn.cons (c := {code(x)}) (v := {bound(x)} + 1) rfl (Nat.succ_pos _) {held})"

    def sym(what: str) -> str:
        return f"sym% {what} {b} false B{i} (powE 2 fun _ _ => 0) {whole.standing}"

    ups = "[" + ", ".join("none" if x is None else f"some {x}" for x in said.up) + "]"
    pair = "[" + ", ".join(str(x).lower() for x in said.pair) + "]"
    align = "[" + ", ".join(f"({a}, {c})" for a, c in said.align) + "]"
    ij = f"{'i' if said.index else '_'} {'j' if said.inner else '_'}"
    copy = " ".join(["i"] * len(said.index) + ["j"] * len(said.inner))
    none = " 0" * len(said.index + said.inner)
    words = f"({t}_n {vs})"
    rows = f"(lines (lex (chars% {t}) 0 0 0))"
    e, d = f"({shifted(env)})", f"({shifted(goal)})"
    phases = _PHASES.get(spec[1].partition(".")[0], spec[1])
    good = f"{spec[0]}.good{idx[-1]}"
    ok = f"{good} _"
    pos = " (Nat.succ_pos _)" * len(free.positive)
    hyps = "".join(f" ({h} : {x})" for h, x in free.hyps)
    outs, ins = f"{words}.base.outs", f"{words}.base.ins"
    facts = " ".join(f"({t}_{x} {vs})" for x in ("nodes", "wires", "outs", "ins", "sc", "each"))

    def fact(tail: str, claim: str) -> str:
        return f"theorem {t}_{tail} : ∀ {vs} : ℕ, {claim} := krfl\n"

    out = [
        f"\n/-- The text of side {i}. -/\ndef {t} : String := {quoted[0]}\n",
        f"theorem {t}_chars : {t} = String.ofList (chars% {t}) := krfl\n",
        f"/-- The text {t} by `plainLine`. -/\ndef {b} : String := {quoted[1]}\n",
        f"theorem {b}_chars : {b} = String.ofList (chars% {b}) := krfl\n",
        f"def B{i} : Diagram := ⟨[], [], [], [], []⟩\n",
        (
            f"/-- What side {i} says at the copies of its boxes. -/\n"
            f"noncomputable def {t}_src {whole.binder} : Read.Src :=\n  {sym('text')}\n"
        ),
        f"def {t}_scalars {whole.binder} : List Ex := {sym('scalars')}\n",
        (
            f"theorem {t}_codes {whole.binder} : codes {given} = some {codes} :=\n"
            f"  codes_zip {strings(whole.names)} [{keys}] [{', '.join(whole.shifted())}]\n"
            "    krfl krfl\n"
        ),
        (
            f"theorem {t}_keyed : ∀ {' '.join(whole.bound)} : ℕ,\n"
            f"    readV [{plus}] [{keys}] {codes} (chars% {b}) =\n"
            f"      some ({t}_src {' '.join(whole.shifted())}) := krfl\n"
        ),
        (
            f"/-- Side {i} by copies. -/\nnoncomputable def {t}_n {free.binder} : Nested :=\n"
            f"  ⟨fun {ij} => {t}_src {at} {copy}, {ups}, {pair}, {align}⟩\n"
        ),
        (
            f"theorem {t}_of : WordsOf (chars% {t}) (chars% {b}) {strings(said.index)} "
            f"{strings(said.inner)}\n    {ups} {pair} {align}\n"
            f"    {rows} ({rows}.filterMap boxLine) :=\n"
            "  ⟨rfl, rfl, krfl, krfl, krfl, krfl, krfl, krfl, krfl, krfl, krfl⟩\n"
        ),
        (
            f"theorem {t}_words {free.binder} : ReadWords {own} {t} {words} :=\n"
            f"  readWords_of {t}_chars {b}_chars {t}_of (fun {ij} => {t}_codes {vs} {copy})\n"
            f"    fun {ij} => readC_ofV (ks := [{keys}])\n"
            f"      {held} rfl ({t}_keyed {vs} {copy})\n"
        ),
        fact("once", f"{words}.base.onceb = true"),
        fact("fit", f"{words}.fit = true"),
        fact("sc", f"{words}.base.scalar = {t}_scalars {at}{none}"),
        fact("each", f"{words}.base.each = []"),
        fact("ends", f"({outs}.all (·.out) && {ins}.all (!·.out)) = true"),
        (
            f"theorem {t}_good {free.binder} : {words}.good := by\n  have := {t}_ends {vs}\n"
            "  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this\n"
            f"  refine ⟨{t}_fit {vs}, by aligned_alike, ?_, this.1, this.2⟩\n"
            f"  rcases {free.bound[0]} with _ | _ <;> joins_alike\n"
        ),
        (
            "set_option maxHeartbeats 1000000 in\n"
            f"theorem {t}_nodes {free.binder} : List.Forall₂ (NodeW {words}.env {e} {count})\n"
            f"    {words}.idx.nodes {idx}.nodes := by\n  words_nodes [{t}_n, {t}_src, {phases}]\n"
        ),
        (
            f"theorem {t}_wires {free.binder} :\n"
            f"    WiresW {count} {words}.idx.wires {idx}.wires := by\n"
            f"  rcases {free.bound[0]} with _ | _ <;> words_wires\n"
        ),
        fact("outs", f"{words}.byWords.outs = {d}.outs"),
        fact("ins", f"{words}.byWords.ins = {d}.ins"),
        (
            f"theorem {t}_side {free.binder} : SideWords {own} {t} {e}\n"
            f"    (totL ({t}_scalars {at}{none}) []) {d} :=\n"
            f"  sideWords_ok ({t}_words {vs}) ({t}_once {vs}) ({t}_good {vs})\n"
            f"    (by first | exact {ok} | exact {good}{pos} | exact {ok}{pos})\n    {facts}\n"
        ),
        (
            f"theorem {t}_total {free.binder}{hyps} :\n"
            f"    totL ({t}_scalars {vs}{none}) [] = 1 * {scalar} := by\n"
            f"  unfold {t}_scalars\n  {tactic}\n"
        ),
    ]
    return "\n".join(out)


def nested_closing(free: Open, proof: str, names: tuple[str, str]) -> str:
    """The Lean text of ``main_text``; ``names`` are the two terms of the export."""
    vs, at = " ".join(free.bound), " ".join(free.shifted())
    hyps = "".join(f" ({h} : {said})" for h, said in free.hyps)
    shift = "".join(
        f"  obtain ⟨{x}, rfl⟩ : ∃ m, {x} = m + 1 := ⟨{x} - 1, by omega⟩\n"
        for x in map(bound, free.positive)
    )
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    return f"""
/-- For these values of the open names the two texts are read and are the same tensor. -/
theorem main_text {free.binder}{hyps} : SameWords {free.values} T0 T1 := by
{shift}  exact sameWords_of {used_names(free.names)}
    ({proof}) (by simp [IDiagram.expand, {names[0]}, {names[1]}]) (T0_side {vs}) (T1_side {vs})
    (T0_total {at}{pos}) (T1_total {at}{pos})
"""


__all__ = [
    "Lines",
    "fits",
    "nested",
    "nested_closing",
    "nested_side",
    "phases_covered",
    "plain_lines",
    "sizes_covered",
    "tower_tactic",
]
