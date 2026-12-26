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

"""The theorem of a Lean export stated over the two diagram texts.

:func:`with_text` appends ``T0`` and ``T1``, the DSL block texts, and
``main_text : Same T0 T1`` to an export that ends in ``DEqual`` over its diagrams. The Lean reader
``ArchytasZX/Read.lean`` gives the texts their meaning. A side is matched with its diagram
character by character, or, for a long text of plain nodes and wires, in pieces that the kernel
writes out from the diagram (``ArchytasZX/ReadPage.lean``).
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.lean_meet import WIRE_NODES
from archytaszx.semantics.lean_net import _KINDS, parameter_name
from archytaszx.semantics.lean_read import unread

READ_MOST = 6_000
"""The most characters of a text read character by character when it can go in pieces."""

READ_LIMIT = 30_000
"""The most characters of a text read character by character."""

PIECE = 2_048
"""The most characters of one piece."""

UNREAD = "the diagram texts were not read by Lean"

_NOTEXTS = "certificate lean notexts leaves this part out and needs less time and memory"


def stated(source: str) -> str | None:
    """What the ``main_text`` of ``source`` says and where its texts come from, or None when it
    has none of a known form."""
    if not re.search(r"^theorem main_text : Same T0 T1 :=$", source, re.MULTILINE):
        return None
    origins = [
        re.search(rf"^/-- The text of side {i}, ([^.:]*)[.:]", source, re.MULTILINE) for i in (0, 1)
    ]
    texts = "; ".join(f"T{i} is {m[1]}" for i, m in enumerate(origins) if m is not None)
    what = "channel" if "(cls% true T0 " in source else "tensor"
    return (
        "main_text states that the diagram texts T0 and T1, at the sizes they give, are the same "
        f"{what}; {texts}; {_NOTEXTS}"
    )


_ENDINGS = ("main_at", "main_diagrams")

_HEAD = """
/-! ## The texts -/

open ArchytasZX.Read

set_option maxRecDepth 100000000
set_option exponentiation.threshold 1000000
set_option linter.all false
"""


class TextUnread(Exception):
    """An export or a text that :func:`with_text` does not cover."""


@dataclass(frozen=True, slots=True)
class _Ending:
    """The last theorem ``DEqual env s0 d0 s1 d1`` of an export, its proof term, its statement
    and the namespace it is in."""

    proof: str
    stated: str
    env: str
    scalars: tuple[str, str]
    diagrams: tuple[str, str]
    space: str
    start: int


@dataclass(frozen=True, slots=True)
class _Raw:
    """A ``Diagram`` read from the export: nodes ``(id, kind, dim, ph, outs, ins)``, wires, outs,
    ins, and the number of boxes."""

    nodes: list[tuple[int, str, int, int, list[int], list[int]]]
    wires: list[tuple[_Port, _Port]]
    outs: list[_Port]
    ins: list[_Port]
    boxes: int


_Port = tuple[int, bool, int]


def _args(term: str) -> list[str]:
    """The function and the arguments of an application, split at top-level blanks."""
    out: list[str] = []
    depth, cur = 0, ""
    for c in term:
        depth += (c in "([⟨{") - (c in ")]⟩}")
        if c.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += c
    return [*out, cur] if cur else out


def _bare(term: str) -> str:
    """``term`` without the parentheses around the whole of it."""
    term = term.strip()
    while term.startswith("(") and term.endswith(")") and len(_args(term)) == 1:
        inner = term[1:-1].strip()
        depth = 0
        for c in inner:
            depth += (c == "(") - (c == ")")
            if depth < 0:
                return term
        term = inner
    return term


def _quote(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def _split_binders(text: str) -> tuple[list[tuple[list[str], str]], str]:
    """The leading groups ``(x y : T)`` of ``text`` as names and type, and what follows them."""
    groups: list[tuple[list[str], str]] = []
    text = text.strip()
    while text.startswith("("):
        depth = 0
        stop = 0
        for stop, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if depth == 0:
                break
        names, colon, kind = text[1:stop].partition(" : ")
        if not colon:
            break
        groups.append((names.split(), kind.strip()))
        text = text[stop + 1 :].strip()
    return groups, text


def _at_values(name: str, stated: str, values: Mapping[str, int]) -> tuple[str, str]:
    """``stated``, the text of theorem ``name`` after its name, at ``values``: the statement
    without binders and the proof of it."""
    given, rest = _split_binders(re.sub(r"\s+", " ", stated))
    if not rest.startswith(":"):
        raise TextUnread("the export's last theorem has another form")
    rest = rest[1:].strip()
    if rest.startswith("∀"):
        more, rest = _split_binders(rest[1:])
        given, rest = given + more, rest.removeprefix(",").strip()
    used = []
    for names, kind in given:
        for x in names:
            if kind in ("ℝ", "ℂ"):
                raise TextUnread(f"the proof is over the number {x}")
            if kind != "ℕ":
                used.append("(by decide)")
            elif x in values:
                used.append(f"({values[x]} : ℕ)")
                rest = re.sub(rf"(?<![\w.']){re.escape(x)}(?![\w'])", f"({values[x]} : ℕ)", rest)
            else:
                raise TextUnread(f"the texts give {x} no value")
    return rest, " ".join([name, *used])


def _ending(source: str, values: Mapping[str, int]) -> _Ending:
    """The export's last theorem over its diagrams, its variables at ``values``; TextUnread for
    another form."""
    at, name = max((source.rfind(f"\ntheorem {n} "), n) for n in _ENDINGS)
    if re.search(r"import ArchytasZX\.Open(Width|Pattern)\b", source):
        raise TextUnread("the theorem is over templates and their copies, at every dimension")
    if at < 0 and "import ArchytasZX.BoundedWidth" in source:
        raise TextUnread("the theorem is over templates and their copies, at every count")
    if at < 0 and "\ndef FA : FamDiagram" in source:
        raise TextUnread(f"the theorem is over the boxed diagram at every count, with {WIRE_NODES}")
    if at < 0 and "\ndef LA : Diagram" in source:
        raise TextUnread("the theorem is over the boxed diagram at every count")
    if at < 0:
        raise TextUnread("the export does not end in a theorem over the diagrams")
    stated, proof = _at_values(
        name, source[at + len(f"\ntheorem {name} ") : source.index(":=", at)], values
    )
    parts = _args(stated)
    if len(parts) != 6 or parts[0] != "DEqual":
        raise TextUnread("the export's last theorem is not an equality of diagrams")
    open_at: list[tuple[str, int]] = []
    for m in re.finditer(r"^(namespace|end) (\S+)$", source[:at], re.MULTILINE):
        if m[1] == "namespace":
            open_at.append((m[2], m.start()))
        elif open_at and open_at[-1][0] == m[2]:
            open_at.pop()
    if not open_at:
        raise TextUnread("an export outside a namespace")
    space, start = open_at[-1]
    if not source.rstrip().endswith(f"\nend {space}"):
        raise TextUnread("the export goes on after its theorem over the diagrams")
    _, env, s0, d0, s1, d1 = parts
    return _Ending(proof, stated, env, (s0, s1), (d0, d1), space, start)


_PORT = re.compile(r"⟨(\d+), (true|false), (\d+)⟩")
_NODE = re.compile(r"⟨(\d+), \.(\w+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\]⟩")


def _raw(source: str, name: str) -> _Raw:
    """The definition ``name`` of the export."""
    at = source.find(f"def {name} : Diagram :=")
    if at < 0:
        raise TextUnread(f"no diagram {name}")
    stop = source.find("\n\n", at)
    body = source[at:stop]
    for part in set(re.findall(rf"\b{name}[nw]_\d+", body)):
        head = f"def {part} : "
        i = source.find(head)
        if i < 0:
            raise TextUnread(f"no part {part}")
        j = source.index(":=", i) + 2
        body = re.sub(rf"\b{part}\b", source[j : source.index("\n\n", j)], body)
    fields = re.split(r"\b(nodes|wires|outs|ins|boxes) := ", body)
    held = dict(zip(fields[1::2], fields[2::2], strict=False))

    def ints(text: str) -> list[int]:
        return [int(x) for x in text.split(",") if x.strip()]

    def ports(field: str) -> list[_Port]:
        found = _PORT.findall(held.get(field, ""))
        return [(int(a), b == "true", int(c)) for a, b, c in found]

    nodes = [
        (int(a), k, int(d), int(p), ints(o), ints(i))
        for a, k, d, p, o, i in _NODE.findall(held.get("nodes", ""))
    ]
    ends = ports("wires")
    boxes = held.get("boxes", "")
    count = len(re.findall(r"⟨\d+, \d+, (?:none|\(?some \d+\)?), \[", boxes))
    return _Raw(
        nodes, list(zip(ends[::2], ends[1::2], strict=True)), ports("outs"), ports("ins"), count
    )


def _port(ref: PortRef, rank: dict[int, int]) -> _Port:
    return rank[int(ref.node_id)], ref.direction is Direction.OUTPUT, ref.index


def _agree(read: Diagram, raw: _Raw) -> None:
    """TextUnread unless ``raw`` has the nodes, wires and boundary of ``read`` in the text's
    order of nodes."""
    if len(read.nodes) != len(raw.nodes):
        raise TextUnread("the proof is over another form of the diagram")
    if len(read.bang_boxes) != raw.boxes:
        raise TextUnread("the proof is over other boxes than the text's")
    rank = {int(n): i for i, n in enumerate(sorted(read.nodes))}
    for (i, node), (j, kind, _, _, outs, ins) in zip(
        ((rank[int(n)], read.nodes[n]) for n in sorted(read.nodes)), raw.nodes, strict=True
    ):
        if i != j or (len(node.outputs), len(node.inputs)) != (len(outs), len(ins)):
            raise TextUnread("the proof numbers the nodes in another order")
        if kind.replace("ZW", "Z") != _KINDS.get(node.generator_type.name):
            raise TextUnread("the proof is over other generators than the text's")
    wires = {frozenset((_port(w.a, rank), _port(w.b, rank))) for w in read.wires}
    if wires != {frozenset(w) for w in raw.wires}:
        raise TextUnread("the proof is over other wires than the text's")
    if [_port(p, rank) for p in read.boundary_outputs] != raw.outs or [
        _port(p, rank) for p in read.boundary_inputs
    ] != raw.ins:
        raise TextUnread("the proof orders the open legs otherwise")


def _phases(source: str, ending: _Ending) -> tuple[str, str, str]:
    """The phase table with rational values as ``ΦQ``, the parameters it takes, and the names that
    unfold the environment to it."""
    f = _args(_bare(ending.env))
    while len(f) == 1 and _bare(f[0]) != f[0]:
        f = _args(_bare(f[0]))
    flat = re.search(
        rf"\ndef {f[0]} [^\n]*phase := fun _ _ => 0\b", source.replace("noncomputable ", "")
    )
    if flat:
        return "def ΦQ : ℕ → ℕ → ℚ := fun _ _ => 0", "", f"{f[0]}, ΦQ"
    at = source.find("\nnoncomputable def Φ ", ending.start)
    if at < 0:
        raise TextUnread("no phase table")
    body = source[at + len("\nnoncomputable def Φ ") : source.index("\n\n", at)]
    if f[0].endswith(".env"):
        given, unfold = _args(_bare(f[0][:-4]))[1:], "F, Fam.env, Φ, ΦQ"
    else:
        given, unfold = f[1:], "E, Φ, ΦQ"
    return "def ΦQ " + body.replace("ℝ", "ℚ"), " ".join(given), unfold


def _chunked(items: Iterable[tuple[str, int, int]]) -> list[list[tuple[str, int, int]]]:
    """``(text, kind, key)`` in runs of one key and at most :data:`PIECE` characters."""
    out: list[list[tuple[str, int, int]]] = []
    size = 0
    for item in items:
        if out and out[-1][0][2] == item[2] and size + len(item[0]) <= PIECE:
            out[-1].append(item)
            size += len(item[0])
        else:
            out.append([item])
            size = len(item[0])
    return out


def _tree(values: Sequence[int], width: int) -> str:
    """``values`` packed at ``width`` bits, 64 a leaf, as a ``Tr``."""
    leaves = [
        sum(v << (width * i) for i, v in enumerate(values[a : a + 64]))
        for a in range(0, max(len(values), 1), 64)
    ]
    size = 1
    while size < len(leaves):
        size *= 2
    leaves += [0] * (size - len(leaves))

    def go(first: int, step: int) -> str:
        if step >= size:
            return f"(.l {hex(leaves[first])})"
        return f"(.n {go(first, 2 * step)} {go(first + step, 2 * step)})"

    return go(0, 1)


def _code(name: str) -> int:
    return int.from_bytes(name.encode(), "big")


def _table(names: Sequence[str], ends: Sequence[tuple[_Port, _Port]], raw: _Raw) -> str:
    """The ``Tab`` that matches the text's names and wires ``ends`` with ``raw``."""
    arity = max(max(len(n[4]), len(n[5])) for n in raw.nodes)
    width = 1 << max(0, (arity - 1).bit_length()) if arity > 1 else 1

    def key(p: _Port) -> int:
        return (2 * p[0] + (not p[1])) * width + p[2]

    bits = (2 * len(raw.nodes) * width).bit_length()
    where = {}
    for j, (a, b) in enumerate(raw.wires):
        where[a, b] = j, 0
        where[b, a] = j, 1
    at = [where[e] for e in ends]
    span = max(1, len(raw.wires)).bit_length()
    back = [0] * len(raw.wires)
    for j, (p, _) in enumerate(at):
        back[p] = j
    name_bits = 8 * max(map(len, names))
    turned = sum(s << j for j, (_, s) in enumerate(at))
    legs = sum(len(n[4]) + len(n[5]) for n in raw.nodes)
    packed = [key(a) + (key(b) << bits) for a, b in raw.wires]
    return (
        f"{{ nm := {_tree([_code(g) for g in names], name_bits)}, nw := {name_bits},\n"
        f"    wk := {_tree(packed, 2 * bits)},\n"
        f"    pi := {_tree([p for p, _ in at], span)},\n"
        f"    ro := {_tree(back, span)},\n"
        f"    sw := {hex(turned)}, P := {width}, K := {bits}, W := {len(raw.wires)}, "
        f"J := {span}, c := {legs} }}"
    )


_LINE = re.compile(r"    ([A-Za-z_]\w*)( = [A-Za-z]\w*\([^\n#]*\n)")
_WIRE = re.compile(r"([A-Za-z_]\w*)\.(out|in)(\d+) -- ([A-Za-z_]\w*)\.(out|in)(\d+)")


@dataclass(frozen=True, slots=True)
class _Lines:
    """A text cut into its lines before the nodes, node lines ``(name, rest)``, wires and lines
    after them."""

    before: str
    nodes: list[tuple[str, str]]
    wires: list[re.Match[str]]
    after: str
    values: list[tuple[str, int]]


def _lines(text: str) -> _Lines | None:
    """``text`` indented by four blanks with its wires on one line; None when it is not
    declarations, nodes of at most ``2 * PIECE`` characters, wires and then the boundary and
    scalar."""
    rows = [f"    {row.strip()}\n" for row in text.splitlines() if row.strip()]
    if any("#" in row or len(row) > 2 * PIECE for row in rows if not row.startswith("    wire ")):
        return None
    node = [_LINE.fullmatch(row) for row in rows]
    first = next((i for i, m in enumerate(node) if m), len(rows))
    last = first
    while last < len(rows) and node[last]:
        last += 1
    stop = last
    while stop < len(rows) and rows[stop].startswith("    wire "):
        stop += 1
    if first == last or last == stop:
        return None
    if any(m for m in node[stop:]) or any(r.startswith("    wire ") for r in rows[stop:]):
        return None
    wires: list[re.Match[str]] = []
    for row in rows[last:stop]:
        for item in row[9:-1].split(", "):
            m = _WIRE.fullmatch(item)
            if m is None:
                return None
            wires.append(m)
    values: list[tuple[str, int]] = []
    for row in rows[:first]:
        word, _, rest = row.strip().partition(" ")
        if word not in ("dim", "count"):
            return None
        for item in rest.split(","):
            v = re.fullmatch(r"\s*(\w+) = (\d+)\s*", item)
            if v is None:
                return None
            values.append((v[1], int(v[2])))
    if any(r.split()[0] not in ("inputs", "outputs", "scalar") for r in rows[stop:]):
        return None
    names = [m for m in node[first:last] if m]
    return _Lines(
        "".join(rows[:first]), [(m[1], m[2]) for m in names], wires, "".join(rows[stop:]), values
    )


_Kind = tuple[str, int, int, tuple[int, ...], tuple[int, ...]]


def _paged(i: int, lines: _Lines, raw: _Raw, ending: _Ending, phase: str) -> str:
    """The Lean text of side ``i`` by pieces."""
    tag, page = f"T{i}", f"TP{i}"
    dia, env = ending.diagrams[i], ending.env
    name = _bare(dia)
    rank = {n: j for j, (n, _) in enumerate(lines.nodes)}
    kinds: dict[tuple[str, _Kind], int] = {}
    rows = []
    for (label, rest), node in zip(lines.nodes, raw.nodes, strict=True):
        form = (rest, (*node[1:4], tuple(node[4]), tuple(node[5])))
        rows.append((f"    {label}{rest}", kinds.setdefault(form, len(kinds)), len(label)))
    forms: dict[tuple[int, str, int, str], int] = {}
    ends = []
    cuts = []
    count = len(lines.wires)
    for j, w in enumerate(lines.wires):
        ends.append(
            ((rank[w[1]], w[2] == "out", int(w[3])), (rank[w[4]], w[5] == "out", int(w[6])))
        )
        close = ", " if j < count - 1 else "\n"
        shape = (len(w[1]), f".{w[2]}{w[3]} -- ", len(w[4]), f".{w[5]}{w[6]}{close}")
        if j < count - 1:
            cuts.append((w[0] + close, forms.setdefault(shape, len(forms)), 0))
        else:
            tail, last = w[0] + close, shape
    if not forms:
        raise TextUnread("one wire only")
    node_runs, wire_runs = _chunked(rows), _chunked(cuts)
    nn = [f"{tag}_n{j}" for j in range(len(node_runs))]
    wn = [f"{tag}_w{j}" for j in range(len(wire_runs))]
    out = [f"\n/-- The start of the text of side {i}. -/\ndef {tag}_a : String := "]
    out.append(_quote(lines.before) + "\n")
    for label, run in zip([*nn, *wn], [*node_runs, *wire_runs], strict=True):
        out.append(f"\ndef {label} : String := {_quote(''.join(x[0] for x in run))}\n")
    out.append(f"\ndef {tag}_z : String := {_quote(tail)}\n")
    out.append(f"\ndef {tag}_b : String := {_quote(lines.after)}\n")

    def listed(items: Iterable[object]) -> str:
        return "[" + ", ".join(map(str, items)) + "]"

    out.append(
        f"\n/-- The text of side {i}: its pieces in order. -/\ndef {tag} : String :=\n"
        f'  String.join ({tag}_a :: ({listed(nn)} ++ "    wire " :: '
        f"(({listed(wn)} ++ [{tag}_z]) ++ [{tag}_b])))\n"
    )
    ps = listed(f"({_code(a)}, {v})" for a, v in lines.values)
    tails = listed(_quote(rest) for rest, _ in kinds)
    nodes = listed(f"⟨0, .{k}, {d}, {p}, {list(o)}, {list(n)}⟩" for _, (k, d, p, o, n) in kinds)
    out.append(f"\ndef {page}_ps : List (ℕ × ℕ) := {ps}\n")
    out.append(f"\ndef {page}_tails : List String := {tails}\n")
    out.append(f"\ndef {page}_nodes : List DNode := {nodes}\n")
    names = [n for n, _ in lines.nodes]
    out.append(f"\ndef B{i} : Tab :=\n  {_table(names, ends, raw)}\n")
    for (_, held), j in kinds.items():
        kind, d, p = held[0], held[1], held[2]
        if kind in ("Z", "X"):
            out.append(f"""
def {page}_{j} : Tm := tm% {page}_ps {page}_tails {page}_nodes {j}

theorem {page}_{j}_p :
    ∀ p ∈ [((false, {page}_{j}.es.getD [], 0, {d}, {p}) : PhC)], PhC.OK {env} p := by
  {phase}
""")
            ph = f"TPh.zx (by decide) (by decide) ({page}_{j}_p _ List.mem_cons_self)"
        else:
            out.append(f"\ndef {page}_{j} : Tm := tm% {page}_ps {page}_tails {page}_nodes {j}\n")
            ph = "⟨rfl, rfl, by decide⟩" if kind in ("B", "S") else "trivial"
        out.append(f"""
theorem {page}_{j}_ok : TmOK {page}_ps {page}_{j} :=
  ⟨krfl, fun _ _ _ => param_nil krfl, krfl, rfl⟩

theorem {page}_{j}_e : TmE {env} {page}_{j} := ⟨rfl, rfl, rfl, rfl, by decide, {ph}⟩
""")

    def every(suffix: str) -> str:
        heads = "".join(f"(List.forall_mem_cons.2 ⟨{page}_{j}{suffix}, " for j in kinds.values())
        return heads + "by simp" + "⟩)" * len(kinds)

    def written(f: tuple[int, str, int, str]) -> str:
        return f"ws% {f[0]} {_quote(f[1])} {f[2]} {_quote(f[3])}"

    np = listed(
        f"⟨num% {t}, {r[0][2]}, {listed(x[1] for x in r)}⟩"
        for t, r in zip(nn, node_runs, strict=True)
    )
    wp = listed(
        f"⟨num% {t}, {listed(x[1] for x in r)}⟩" for t, r in zip(wn, wire_runs, strict=True)
    )
    first, *rest_forms = forms
    out.append(f"""
noncomputable def {page} : ℕ → Tm := sel {page}_0 {listed(f"{page}_{j}" for j in kinds.values())}

def {page}z : Ws := {written(last)}

def {page}w0 : Ws := {written(first)}

def {page}wl : List Ws := {page}w0 :: {listed(written(f) for f in rest_forms)}

noncomputable def {page}w : ℕ → Ws := sel {page}w0 {page}wl

def {page}np : List NP := {np}

def {page}wp : List WP := {wp}
""")
    for t in (*nn, *wn, f"{tag}_z"):
        out.append(f"\ntheorem {t}_pc : Pc {t} (num% {t}) := ⟨chars% {t}, krfl, krfl⟩\n")

    def each(labels: Sequence[str]) -> str:
        return "".join(f".cons {t}_pc (" for t in labels) + ".nil" + ")" * len(labels)

    start = "Pre.nil"
    if lines.before:
        start = f"{tag}_a_ok"
        out.append(
            f"\ntheorem {start} : Pre {page}_ps {tag}_a :=\n"
            f"  Pre.of (toks% {tag}_a) (l := chars% {tag}_a) krfl krfl\n"
        )
    fits = "w.a.lx [.p 45, .p 45] = true ∧ w.b.lx [.p 44] = true"
    out.append(f"""
theorem {tag}_L : chkL B{i} {name} = true := krfl

theorem {tag}_N : goNP B{i}.ν {page} {page}np {name}.nodes = true := krfl

theorem {tag}_W : goWP B{i}.ν B{i}.pk B{i}.π B{i}.ρ B{i}.s B{i}.P B{i}.K B{i}.W {page}w {page}z
    (num% {tag}_z) {page}wp 0 = true := krfl

theorem {tag}_b_ok : Post {page}_ps B{i}.ν {name} (scz% {page}_ps {tag}_b) (ioz% {page}_ps {tag}_b)
    (usz% {tag}_b) {tag}_b := ⟨chars% {tag}_b, krfl, krfl⟩

theorem {page}w_all : ∀ w ∈ {page}wl, {fits} := by
  have : ({page}wl.all fun w => w.a.lx [.p 45, .p 45] && w.b.lx [.p 44]) = true := krfl
  simpa only [List.all_eq_true, Bool.and_eq_true] using this

theorem {page}w_ok : ∀ i, ({page}w i).a.lx [.p 45, .p 45] = true ∧
    ({page}w i).b.lx [.p 44] = true :=
  fun i => sel_all (p := fun w => {fits}) (d := {page}w0)
    ({page}w_all {page}w0 (List.mem_cons_self (a := {page}w0))) {page}wl {page}w_all i

theorem {tag}_side : Side false false {name}.outs.length {tag} {env}
    (totL (scz% {page}_ps {tag}_b) []) {name} :=
  side_page (ps := {page}_ps) (T := B{i}) (tb := {page}) (wb := {page}w) (z := {page}z) {name}_chk
    (sel_all (p := TmOK {page}_ps) {page}_0_ok _ {every("_ok")})
    (sel_all (p := TmE {env}) {page}_0_e _ {every("_e")})
    {page}w_ok ⟨krfl, krfl⟩ {tag}_L {tag}_N ({each(nn)}) {tag}_W ({each(wn)}) {tag}_z_pc
    {start} {tag}_b_ok krfl (by decide) (by decide) (by decide) rfl
""")
    return "".join(out)


def _read(
    i: int, text: str, source: str, ending: _Ending, doubled: tuple[bool, bool], phase: str
) -> str:
    """The Lean text of side ``i`` read character by character; ``doubled``: whether the pair
    and this side hold a discard."""
    dia, env = ending.diagrams[i], ending.env
    parts = _args(_bare(dia))
    name, _, form = parts[0].partition(".")
    both, own = (str(x).lower() for x in doubled)
    classes = f"(cls% {both} T{i} {name})"
    lists = f"(scs% T{i}) (ecs% T{i})"
    given = f"{lists} {both} {own} {name}"
    total = f"totL {lists}"
    value = f"({total} * (starRingEnd ℂ) ({total}))" if doubled[0] else f"({total})"
    outs = f"(outs% {both} T{i})"
    target = f"({dia})" if parts[1:] else name
    keys = ""
    if form not in ("", "expandK", "expandKs", "expandOpen"):
        raise TextUnread(f"the proof expands a diagram by {form}")
    if form == "expandOpen":
        chain, copies = parts[1], parts[2]
        outs = f"(outc% {name} {chain} {copies})"
        check = f"chkO (legs% {name}) {outs} {copies} {env}"
        given += f" {chain}"
        side = "sideO_ok (by decide +kernel) (fun _ => rfl)"
    elif form == "" or not _raw(source[ending.start :], name).boxes:
        check = f"chkP (tab% {both} T{i} {name}) (Env.dimv {env})"
        well = f"(Diagram.WF_of_WFb {name}_ok.1)"
        side = f"sideP_ok {name}_chk" if form == "" else f"sideN_ok {well} (by decide +kernel)"
    else:
        check = f"chkB (legs% {name}) {outs} {env}"
        side = f"sideB_ok (Diagram.WF_of_WFb {name}_ok.1)"
        if form == "expandKs":
            target = f"({name}.expandK {parts[2]})"
            keys = f"\ntheorem T{i}_keys : {_bare(parts[1])} = {name}.keySig := by decide +kernel\n"
    return f"""
/-- The text of side {i}. -/
def T{i} : String := {_quote(text)}

theorem T{i}_chars : T{i} = String.ofList (chars% T{i}) := krfl

theorem T{i}_phases : ∀ p ∈ {classes}, PhC.OK {env} p := by
  {phase}

/-- What the text of side {i} says. -/
def T{i}_src : ArchytasZX.Read.Src := src% T{i}

theorem T{i}_read : readL (chars% T{i}) = some T{i}_src := krfl

theorem T{i}_src_chk : {check} {classes} {given}
    (some T{i}_src) = true := krfl

theorem T{i}_chk : {check} {classes} {given}
    (readL (chars% T{i})) = true :=
  chk_of (f := {check} {classes} {given}) T{i}_read T{i}_src_chk

theorem T{i}_side : Side {both} {own} {outs} T{i} {env}
    {value} {target} :=
  {side} T{i}_phases rfl T{i}_chars T{i}_chk
{keys}"""


def _imported(source: str, module: str) -> str:
    """``source`` with ``import module`` as its first import."""
    at = re.search(r"^import ", source, re.MULTILINE)
    if at is None:
        raise TextUnread("an export without imports")
    return f"{source[: at.start()]}import {module}\n{source[at.start() :]}"


def with_text(source: str, left: Diagram, right: Diagram) -> str:
    """``source`` ending in ``main_text`` over the block texts of ``left`` and ``right``;
    TextUnread when the export or a text is not covered."""
    from archytaszx.diagram.mixed import discards, double
    from archytaszx.repl.blocktext import BlockTextError, source_text
    from archytaszx.repl.parser import parse_dsl

    if "\naxiom " in source:
        raise TextUnread("the export rests on axioms")
    given_l, given_r = (
        {str(s): v for s, v in side.parameters.items() if isinstance(v, int)}
        for side in (left, right)
    )
    values = {s: v for s, v in {**given_l, **given_r}.items() if v == given_r.get(s, v)}
    ending = _ending(source, {parameter_name(x): v for x, v in values.items()})
    texts, origins = [], []
    for side in (left, right):
        try:
            text = source_text(side)
            texts.append(_plain(text))
            origins.append(_origin(side, text, texts[-1]))
        except BlockTextError as exc:
            raise TextUnread(str(exc)) from exc
    held = [bool(discards(side)) for side in (left, right)]
    phases, given, unfold = _phases(source, ending)
    phase = f"text_phases ({f'ΦQ {given}' if given else 'ΦQ'}) [{unfold}]"
    if any("weight" in text for text in texts):
        used = [x for x in ("Δ", "Ψ", "A") if f"def {x} " in source[ending.start :]]
        names = ", ".join([*unfold.split(", ")[:-1], *used])
        phase = f"{phase.replace('text_phases', 'text_weights')} [{names}]"
    out = [_HEAD, f"\n/-- The phases, rational. -/\n{phases}\n"]
    keyed = []
    for i, text in enumerate(texts):
        _covered(text, (given_l, given_r)[i])
        read = parse_dsl(text)
        name, _, form = _args(_bare(ending.diagrams[i]))[0].partition(".")
        raw = _raw(source[ending.start :], name)
        if any(held) and read.bang_boxes:
            raise TextUnread("a repeated part together with a discard")
        _agree(double(read) if any(held) else read, raw)
        lines = _lines(text) if form == "" and not any(held) and len(text) > READ_MOST else None
        if lines is not None and all(n[1] != "ZW" for n in raw.nodes):
            out.append(_paged(i, lines, raw, ending, phase))
            continue
        if len(text) > READ_LIMIT:
            raise TextUnread(f"side {i} has {len(text)} characters")
        out.append(_read(i, text, source, ending, (any(held), held[i]), phase))
        if form == "expandKs":
            keyed.append(f"T{i}_keys")
    for i, origin in enumerate(origins):
        mark = f"/-- The text of side {i}"
        at = next(k for k, part in enumerate(out) if mark in part)
        out[at] = out[at].replace(mark, f"{mark}, {origin}", 1)
    out.append("\n/-- The export at the texts' values. -/\ntheorem main_here :\n")
    out.append(f"    {ending.stated} :=\n  {ending.proof}\n")
    proof = "main_here"
    if keyed:
        proof = f"(by have h := {proof}; rw [{', '.join(keyed)}] at h; exact h)"
    out.append(f"""
/-- The two texts are read and are the same tensor. -/
theorem main_text : Same T0 T1 :=
  same_of (c := 1) {proof} rfl T0_side T1_side (by scal) (by scal)

end {ending.space}
""")
    body = source.rstrip()
    body = body[: body.rindex(f"\nend {ending.space}")]
    return _imported(body + "\n" + "".join(out), "ArchytasZX.ReadPage")


def _sums_of_roots(value: str) -> None:
    """TextUnread when the constant ``value`` holds a root of a root or of a sum, or a fractional
    power of a negative number."""
    if re.search(r"\(-\s*\d+\)\s*\^\s*\([^()]*/", value):
        raise TextUnread("a scalar has a fractional power of a negative number")
    for m in re.finditer(r"sqrt\(", value):
        depth, stop = 1, m.end()
        while depth and stop < len(value):
            depth += (value[stop] == "(") - (value[stop] == ")")
            stop += 1
        inner = value[m.end() : stop - 1]
        if re.search(r"sqrt|[-+]|\bI\b|\bpi\b", inner):
            raise TextUnread("a scalar has the root of a sum")


def _exponentials(row: str, sizes: Mapping[str, int]) -> None:
    """TextUnread when a weight in ``row`` holds an exponential, or a scalar one of another angle
    than 0 to pi without pi/2, 2*pi and -pi, with its names at ``sizes``."""
    if re.search(r"\bweight\s*\{[^}]*\bexp\(", row):
        raise TextUnread("a weight has an exponential")
    for m in re.finditer(r"\bexp\(", row):
        depth, stop = 1, m.end()
        while depth and stop < len(row):
            depth += (row[stop] == "(") - (row[stop] == ")")
            stop += 1
        inner = row[m.end() : stop - 1]
        names = {x: sp.Symbol(x) for x in re.findall(r"[A-Za-z_]\w*", inner)}
        names.update({x: sp.Integer(v) for x, v in sizes.items() if x in names})
        names.update({"pi": sp.pi, "I": sp.I, "sqrt": sp.sqrt, "exp": sp.exp})
        turn = sp.simplify(sp.sympify(inner.replace("^", "**"), locals=names) / (sp.I * sp.pi))
        if turn.is_Rational and turn not in (-1, 2) and (not 0 <= turn <= 1 or turn.q == 2):
            raise TextUnread(f"a scalar has the exponential of {inner}")


def _plain(text: str) -> str:
    """``text`` without its comments; TextUnread for other characters than printable ASCII."""
    if re.search(r"[^\n -~]", text):
        raise TextUnread("the text has characters that Lean does not read")
    rows = [row.split("#", 1)[0].rstrip() for row in text.split("\n")]
    return "\n".join(rows).rstrip("\n") + "\n"


def _origin(side: Diagram, text: str, plain: str) -> str:
    """Where ``plain``, the stated form of ``side``'s ``text``, comes from."""
    if text != side.source:
        return "written by ArchytasZX"
    return "as typed" if text.rstrip("\n") + "\n" == plain else "as typed without its comments"


_UNREAD_WORDS = ("tree", "pairs", "align", "left", "right", "let")


def _covered(text: str, sizes: Mapping[str, int]) -> None:
    """TextUnread when the Lean reader does not read ``text``, or the proofs do not cover it."""
    for row in text.splitlines():
        word = row.split(None, 1)[0] if row.strip() else ""
        if word in _UNREAD_WORDS:
            raise TextUnread(f"the text has a {word} statement")
        if re.match(r"\s*repeat\b[^:]*\sin\s", row):
            raise TextUnread("the text has a repeated part in another one")
        if "scalar " in row or "weight" in row:
            _sums_of_roots(row)
            _exponentials(row, sizes)
    why = unread(text)
    if why is not None:
        raise TextUnread(why)
