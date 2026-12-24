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

"""Lean output for a fold (:mod:`archytaszx.diagram.fold`): the folded diagram as a
``FamDiagram`` (its node box, each chain link an ``FLink``), the original diagram ``O`` and
``main : isoOK (F.famExpand k) O π po pi = true`` (``ArchytasZX/FoldIso.lean``) by
``decide +kernel`` on the expansion written out (``ArchytasZX/FoldFast.lean``). Both sides carry a
phaseless identity ``.I`` behind every boundary port at a link end (:func:`with_idents`), so the
theorem is about ``O`` with those identities inserted. The renaming ``π`` and the boundary orders
``po``, ``pi`` are read off the Lean expansion (:func:`expansion_probe`, evaluated by Lean)
matched to ``O`` by :func:`match`.
"""

from __future__ import annotations

import ast
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace

from archytaszx.diagram.fold import FoldResult
from archytaszx.diagram.graph import Diagram, Direction, PortRef

LPort = tuple[int, bool, int]
"""A Lean port: node id, output side or not, position."""

LNode = tuple[int, str, int, int, tuple[int, ...], tuple[int, ...]]
"""A Lean ``DNode``: id, kind, dimension index, phase index, output and input leg dims."""

_KINDS = {
    "Z": "Z",
    "X": "X",
    "F": "F",
    "T": "T",
    "Ti": "Ti",
    "W": "W",
    "B": "B",
    "S": "S",
    "G": "G",
}


_DISCARD = object()
"""The ``phases`` key of the discard's coefficient index."""


class FoldExportError(Exception):
    """The fold cannot be written in Lean (a generator without a ``Kind``, a copy scalar)."""


@dataclass(frozen=True)
class LDiag:
    """A Lean ``Diagram`` without boxes."""

    nodes: tuple[LNode, ...]
    wires: tuple[tuple[LPort, LPort], ...]
    outs: tuple[LPort, ...]
    ins: tuple[LPort, ...]


def _lport(ref: PortRef) -> LPort:
    return (int(ref.node_id), ref.direction is Direction.OUTPUT, ref.index)


def lean_diagram(d: Diagram, dims: dict[object, int], phases: dict[object, int]) -> LDiag:
    """``d`` (box-free view) with dimension and phase indices from ``dims`` and ``phases``,
    which grow by first use (phase index 0: no phase); every discard ``G`` takes one index of
    its own, used by no other generator, so its coefficient vector is a free reading."""
    nodes: list[LNode] = []
    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        kind = _KINDS.get(node.generator_type.name)
        if kind is None:
            raise FoldExportError(f"no Lean Kind for generator {node.generator_type.name}")

        def di(x: object) -> int:
            return dims.setdefault(x, len(dims))

        legs = [*node.outputs, *node.inputs]
        if kind == "G":
            ph = phases.setdefault(_DISCARD, len(phases) + 1)
        elif node.phase is None or node.phase.is_zero:
            ph = 0
        else:
            ph = phases.setdefault(node.phase, len(phases) + 1)
        nodes.append(
            (
                int(nid),
                kind,
                di(legs[0].dim) if legs else 0,
                ph,
                tuple(di(p.dim) for p in node.outputs),
                tuple(di(p.dim) for p in node.inputs),
            )
        )
    wires = tuple((_lport(w.a), _lport(w.b)) for w in d.wires)
    return LDiag(
        tuple(nodes),
        wires,
        tuple(_lport(r) for r in d.boundary_outputs),
        tuple(_lport(r) for r in d.boundary_inputs),
    )


def with_idents(D: LDiag, ends: Sequence[LPort], fresh: int) -> tuple[LDiag, dict[LPort, LPort]]:
    """``D`` with a phaseless identity (ids ``fresh``, ``fresh + 1``, ...) behind each boundary
    port of ``ends``, and each such port's identity-side partner."""
    dim_of = {n[0]: n for n in D.nodes}
    nodes, wires = list(D.nodes), list(D.wires)
    outs, ins = list(D.outs), list(D.ins)
    partner: dict[LPort, LPort] = {}
    for i, p in enumerate(ends):
        x = fresh + i
        n = dim_of[p[0]]
        dim = (n[4] if p[1] else n[5])[p[2]]
        nodes.append((x, "I", dim, 0, (dim,), (dim,)))
        if p[1]:
            wires.append((p, (x, False, 0)))
            outs[outs.index(p)] = (x, True, 0)
            partner[p] = (x, False, 0)
        else:
            wires.append(((x, True, 0), p))
            ins[ins.index(p)] = (x, False, 0)
            partner[p] = (x, True, 0)
    return LDiag(tuple(nodes), tuple(wires), tuple(outs), tuple(ins)), partner


@dataclass(frozen=True)
class FamFold:
    """The folded side: base diagram (link wires dropped), box node ids, links (l1, l2, e1, e2)."""

    base: LDiag
    box: tuple[int, ...]
    links: tuple[tuple[LPort, LPort, LPort, LPort], ...]


def fold_sides(original: Diagram, result: FoldResult) -> tuple[FamFold, LDiag]:
    """The Lean folded family and the original, both with identities at the boundary link
    ends."""
    if len(result.folds) != 1:
        raise FoldExportError("one fold expected")
    fold = result.folds[0]
    folded = result.folded
    box = folded.bang_boxes[fold.box]
    if box.copy_scalar is not None or folded.scalar != original.scalar:
        raise FoldExportError("scalars differ")
    dims: dict[object, int] = {}
    phases: dict[object, int] = {}
    O = lean_diagram(original, dims, phases)
    Fd = lean_diagram(folded, dims, phases)
    fresh = max(n[0] for n in O.nodes) + 1
    bnd = set(Fd.outs) | set(Fd.ins)
    links = [(_lport(p), _lport(q)) for p, q in box.links]
    f_ends = [e for pq in links for e in pq if e in bnd]
    rep = {int(n): i for i, n in enumerate(fold.blocks[0])}
    k = len(fold.blocks)

    def at(p: LPort, m: int) -> LPort:
        return (int(fold.blocks[m][rep[p[0]]]), p[1], p[2])

    o_ends = [at(e, k - 1 if e == p else 0) for p, q in links for e in (p, q) if e in bnd]
    Fi, _ = with_idents(Fd, f_ends, fresh)
    Oi, _ = with_idents(O, o_ends, fresh)
    fadj: dict[LPort, LPort] = {}
    for a, b in Fi.wires:
        fadj[a], fadj[b] = b, a
    flinks = []
    drop: set[tuple[LPort, LPort]] = set()
    for p, q in links:
        e1, e2 = fadj[p], fadj[q]
        drop |= {(p, e1), (e1, p), (q, e2), (e2, q)}
        flinks.append((p, q, e1, e2))
    base = replace(Fi, wires=tuple(w for w in Fi.wires if w not in drop))
    return FamFold(base, tuple(int(n) for n in sorted(fold.blocks[0])), tuple(flinks)), Oi


def _lp(p: LPort) -> str:
    return f"⟨{p[0]}, {'true' if p[1] else 'false'}, {p[2]}⟩"


def _ln(xs: Sequence[int]) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def _lnode(n: LNode) -> str:
    return f"⟨{n[0]}, .{n[1]}, {n[2]}, {n[3]}, {_ln(n[4])}, {_ln(n[5])}⟩"


def _ldiag(D: LDiag, boxes: str = "[]", pad: str = "    ") -> str:
    return (
        "{ nodes := ["
        + ", ".join(_lnode(n) for n in D.nodes)
        + "],\n"
        + pad
        + "wires := ["
        + ", ".join(f"({_lp(a)}, {_lp(b)})" for a, b in D.wires)
        + "],\n"
        + pad
        + "outs := ["
        + ", ".join(map(_lp, D.outs))
        + "],\n"
        + pad
        + "ins := ["
        + ", ".join(map(_lp, D.ins))
        + "],\n"
        + pad
        + f"boxes := {boxes} }}"
    )


def _lfam(F: FamFold) -> str:
    links = ", ".join(f"⟨{_lp(a)}, {_lp(b)}, {_lp(c)}, {_lp(d)}⟩" for a, b, c, d in F.links)
    return (
        "{ base :=\n    "
        + _ldiag(F.base, f"[⟨0, 0, none, {_ln(F.box)}, []⟩]", "      ")
        + f",\n    links := [{links}] }}"
    )


def _header(ns: str, F: FamFold, O: LDiag) -> str:
    return (
        "import ArchytasZX.FoldFast\n\n"
        f"namespace ArchytasZX\n\nnamespace {ns}\n\n"
        "/-- The folded diagram. -/\n"
        f"def F : FamDiagram :=\n  {_lfam(F)}\n\n"
        "/-- The original diagram, identities behind its boundary link ends. -/\n"
        f"def O : Diagram :=\n  {_ldiag(O)}\n\n"
    )


def expansion_probe(ns: str, F: FamFold, O: LDiag, k: int) -> str:
    """A Lean file printing each node of the plain expansion ``F.X k`` (the node ids and
    boundary of ``F.famExpand k`` without pair boxes) with its (template id, copy), then that
    expansion as nodes, wires, outputs and inputs."""
    return _header(ns, F, O) + (
        f"def E : Diagram := F.X {k}\n\n"
        f"#eval IO.println (reprStr ((E.nodes.zip (F.org {k})).map fun p => (p.1.id, p.2)))\n\n"
        "#eval IO.println (reprStr\n"
        "  (E.nodes.map fun n => (n.id, toString (repr n.kind), n.dim, n.ph, n.outs, n.ins),\n"
        "  E.wires.map fun w => ((w.1.node, w.1.out, w.1.pos), (w.2.node, w.2.out, w.2.pos)),\n"
        "  E.outs.map fun p => (p.node, p.out, p.pos),\n"
        "  E.ins.map fun p => (p.node, p.out, p.pos)))\n\n"
        f"end {ns}\n\nend ArchytasZX\n"
    )


def parse_probe(text: str) -> tuple[dict[int, tuple[int, int]], LDiag]:
    """The origins and the diagram printed by :func:`expansion_probe`."""
    clean = text.strip().replace("true", "True").replace("false", "False")
    first, body = clean.split("\n(", 1)
    body = "(" + body
    org = {a: (x, j) for a, x, j in ast.literal_eval(first.replace("\n", " "))}
    nodes, wires, outs, ins = ast.literal_eval(body.replace("\n", " "))
    kind = {f"ArchytasZX.Kind.{k}": k for k in (*_KINDS, "I")}
    return org, LDiag(
        tuple((n[0], kind[n[1]], n[2], n[3], tuple(n[4]), tuple(n[5])) for n in nodes),
        tuple((tuple(a), tuple(b)) for a, *b in wires),
        tuple(map(tuple, outs)),
        tuple(map(tuple, ins)),
    )


def match(
    X: LDiag, O: LDiag, org: Mapping[int, tuple[int, int]], blocks: Sequence[Sequence[int]]
) -> tuple[dict[int, int], list[int], list[int]] | str:
    """The renaming of ``X``'s node ids (``org``: id -> (template id, copy)) onto ``O``'s, copy
    ``j`` of the representative at position ``i`` onto ``blocks[j][i]``, and the boundary orders
    with ``O.outs[t]`` the renamed ``X.outs[po[t]]`` and ``O.ins[t]`` the renamed
    ``X.ins[pi[t]]``; or a message saying what fails."""
    rep = {int(n): i for i, n in enumerate(blocks[0])}
    ren_id: dict[int, int] = {}
    for n in X.nodes:
        x, j = org[n[0]]
        ren_id[n[0]] = int(blocks[j][rep[x]]) if x in rep else x
    if sorted(ren_id.values()) != sorted(n[0] for n in O.nodes):
        return "renaming is not onto O's nodes"

    def ren(p: LPort) -> LPort:
        return (ren_id[p[0]], p[1], p[2])

    orders: list[list[int]] = []
    for xs, os_ in ((X.outs, O.outs), (X.ins, O.ins)):
        at = {ren(p): t for t, p in enumerate(xs)}
        if set(at) != set(os_):
            return "boundary ports differ"
        orders.append([at[p] for p in os_])
    return ren_id, orders[0], orders[1]


def _link_wires(F: FamFold, k: int, cp: Mapping[tuple[int, int], int]) -> list[tuple[LPort, LPort]]:
    """The wires ``linkWires`` adds for ``F``'s links at ``k`` copies (``cp``: (template id,
    copy) -> id)."""

    def at(j: int, q: LPort) -> LPort:
        return (cp[(q[0], j)], q[1], q[2])

    box = set(F.box)
    fan = {p for w in F.base.wires for p, q in (w, w[::-1]) if p[0] not in box and q[0] in box}

    def end(q: LPort) -> LPort:
        return (q[0], q[1], q[2] + (k - 1) * sum((q[0], q[1], i) in fan for i in range(q[2])))

    out: list[tuple[LPort, LPort]] = []
    for l1, l2, *es in F.links:
        e1, e2 = map(end, es)
        out.append((e2, at(0, l2)))
        out += [(at(j, l1), at(j + 1, l2)) for j in range(k - 1)]
        out.append((at(k - 1, l1), e1))
    return out


@dataclass(frozen=True)
class DeqData:
    """The data of ``fold_deq`` for ``permB po pi (F.famExpand k)`` against ``O``: the label
    table, the two wire-label offsets, the wire-label renaming and the node order."""

    labs: tuple[tuple[int, int], ...]
    o1: int
    o2: int
    ren: tuple[tuple[int, int], ...]
    order: tuple[int, ...]


def deq_data(
    F: FamFold,
    O: LDiag,
    X: LDiag,
    org: Mapping[int, tuple[int, int]],
    k: int,
    ren_id: Mapping[int, int],
    po: Sequence[int],
    pin: Sequence[int],
) -> DeqData | str:
    """The :class:`DeqData` with ``X`` the plain expansion read by :func:`expansion_probe`, or
    a message saying what fails."""
    cp = {v: n for n, v in org.items()}
    wires = list(X.wires) + _link_wires(F, k, cp)
    nb = len(O.outs) + len(O.ins)
    o1, o2 = nb, nb + len(wires)
    if len(wires) != len(O.wires):
        return f"wires {len(wires)} vs {len(O.wires)}"
    o_at: dict[frozenset[LPort], int] = {frozenset(w): i for i, w in enumerate(O.wires)}
    ren: list[tuple[int, int]] = []
    for j, (p, q) in enumerate(wires):
        key = frozenset({(ren_id[p[0]], p[1], p[2]), (ren_id[q[0]], q[1], q[2])})
        if key not in o_at:
            return f"wire {j} has no image"
        ren.append((o1 + j, o2 + o_at[key]))
    ren += [(b, a) for a, b in ren]
    dim_x = {n[0]: n for n in X.nodes}
    dim_o = {n[0]: n for n in O.nodes}

    def pdim(nodes: Mapping[int, LNode], p: LPort) -> int:
        n = nodes[p[0]]
        return (n[4] if p[1] else n[5])[p[2]]

    outs = [X.outs[t] for t in po]
    ins = [X.ins[t] for t in pin]
    labs = [(i, pdim(dim_x, p)) for i, p in enumerate(outs + ins)]
    labs += [(o1 + j, pdim(dim_x, w[0])) for j, w in enumerate(wires)]
    labs += [(o2 + i, pdim(dim_o, w[0])) for i, w in enumerate(O.wires)]
    x_pos = {ren_id[n[0]]: t for t, n in enumerate(X.nodes)}
    order = tuple(x_pos[n[0]] for n in O.nodes)
    return DeqData(tuple(labs), o1, o2, tuple(ren), order)


def _lpairs(xs: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in xs) + "]"


def _mask(xs: Sequence[int]) -> int:
    """The number with the bits ``xs``."""
    out = 0
    for x in xs:
        out |= 1 << x
    return out


def _table(b: int, pairs: Sequence[tuple[int, int]]) -> int:
    """The number whose ``b``-bit entry ``a`` is ``c``, for each pair ``(a, c)``."""
    out = 0
    for a, c in pairs:
        out |= c << (b * a)
    return out


def _bits(xs: Sequence[int]) -> int:
    """The bits that hold every entry of ``xs``."""
    return max([1, *(x.bit_length() for x in xs)])


def _lnet(D: LDiag, off: int) -> str:
    """``D.toNet off`` written out."""
    at = {p: i for i, p in enumerate(D.outs + D.ins)}
    for j, w in enumerate(D.wires):
        for p in w:
            at.setdefault(p, off + j)
    nodes = ", ".join(
        f"⟨.{n[1]}, {_ln([at[(n[0], True, i)] for i in range(len(n[4]))])}, "
        f"{_ln([at[(n[0], False, i)] for i in range(len(n[5]))])}, {n[2]}, {n[3]}⟩"
        for n in D.nodes
    )
    ints, bnd = range(off, off + len(D.wires)), range(len(D.outs) + len(D.ins))
    return f"{{ nodes := [{nodes}],\n    int := {_ln(ints)},\n    bnd := {_ln(bnd)} }}"


def _packed_wires(D: LDiag, P: int, K: int) -> int:
    """``DBridge.packW P K D.wires``."""

    def key(p: LPort) -> int:
        return (2 * p[0] + (not p[1])) * P + p[2]

    return sum((key(a) + (key(b) << K)) << (2 * K * j) for j, (a, b) in enumerate(D.wires))


def theorem_file(
    ns: str,
    F: FamFold,
    O: LDiag,
    X: LDiag,
    org: Mapping[int, tuple[int, int]],
    k: int,
    ren_id: Mapping[int, int],
    po: Sequence[int],
    pin: Sequence[int],
    deq: DeqData,
) -> str:
    """The Lean file stating ``main : isoOK (F.famExpand k) O π po pi = true`` and ``deq``:
    ``permB po pi (F.famExpand k)`` and ``O`` are ``DEqual`` at every environment with label
    table ``L``. ``X`` and ``org`` are read by :func:`expansion_probe`; the expansion ``E``, its
    link wires ``W`` and both networks ``A``, ``B`` are written out, each checked by one
    ``decide +kernel`` (``ArchytasZX/FoldFast.lean``)."""
    ren_sorted = sorted((a, b) for a, b in ren_id.items() if a != b)
    links = _link_wires(F, k, {v: n for n, v in org.items()})
    Y = replace(
        X,
        wires=X.wires + tuple(links),
        outs=tuple(X.outs[t] for t in po),
        ins=tuple(X.ins[t] for t in pin),
    )
    at = {b - deq.o2: a - deq.o1 for a, b in deq.ren if a < deq.o2}
    order_w = [at[i] for i in range(len(O.wires))]
    legs = [len(s) for D in (Y, O) for n in D.nodes for s in (n[4], n[5])]
    P = max(legs)
    K = _bits([(2 * n[0] + 2) * P for D in (Y, O) for n in D.nodes])
    b = _bits([d for _, d in deq.labs])
    bi, bn = _bits([c for _, c in ren_sorted]), _bits([c for _, c in deq.ren])
    bi, bn = max(bi, b), max(bn, b)
    T = _table(bn, deq.labs)
    famX = f"(Diagram.permB {_ln(po)} {_ln(pin)} (F.famExpand {k}))"
    return _header(ns, F, O) + (
        f"/-- The plain expansion of `F` at {k} copies. -/\n"
        f"def E : Diagram :=\n  {_ldiag(X)}\n\n"
        "/-- The wires of `F`'s links. -/\n"
        "def W : List (Port × Port) := ["
        + ", ".join(f"({_lp(p)}, {_lp(q)})" for p, q in links)
        + "]\n\n"
        f"theorem X_eq : F.X {k} = E := by decide +kernel\n\n"
        f"theorem links_eq : F.links.flatMap (F.linkWires {k}) = W := by decide +kernel\n\n"
        f"theorem expand_eq : F.famExpand {k} = {{ E with wires := E.wires ++ W }} := by\n"
        f"  rw [F.famExpand_links {k} rfl rfl rfl rfl, links_eq, X_eq]\n\n"
        "/-- The renaming of the expansion's node ids onto `O`'s. -/\n"
        f"def π : List (ℕ × ℕ) := {_lpairs(ren_sorted)}\n\n"
        f"/-- `F` expanded at {k} copies is `O` up to node ids and boundary order. -/\n"
        f"theorem main : Diagram.isoOK (F.famExpand {k}) O π {_ln(po)} {_ln(pin)} = true := by\n"
        "  rw [expand_eq]\n"
        f"  exact Diagram.isoF_ok (p := {_ln(deq.order)})\n"
        f"    (q := {_ln(order_w)})\n"
        f"    (b := {bi}) (R := {_table(bi, ren_sorted)})\n"
        f"    (M := {_mask([a for a, _ in ren_sorted])}) (by decide +kernel)\n\n"
        "/-- The label table: boundary slots, the expansion's wires, `O`'s wires. -/\n"
        f"def L : List (ℕ × ℕ) := {_lpairs(deq.labs)}\n\n"
        "/-- The wire-label renaming between the two networks. -/\n"
        f"def πN : List (ℕ × ℕ) := {_lpairs(deq.ren)}\n\n"
        "/-- The expansion's network. -/\n"
        f"def A : Net :=\n  {_lnet(Y, deq.o1)}\n\n"
        "/-- `O`'s network. -/\n"
        f"def B : Net :=\n  {_lnet(O, deq.o2)}\n\n"
        f"/-- `F` expanded at {k} copies, boundary read at `po`, `pi`, is `O` as a tensor. -/\n"
        f"theorem deq (E : Env) (hL : E.labs = L) (s : ℂ) : DEqual E s {famX} s O := by\n"
        "  rw [expand_eq]\n"
        f"  exact fold_deqF (o₁ := {deq.o1}) (o₂ := {deq.o2}) (A := A) (B := B) (πN := πN)\n"
        f"    (p := {_ln(deq.order)})\n"
        f"    (P := {P}) (K := {K}) (b := {bn}) (W₁ := {_packed_wires(Y, P, K)})\n"
        f"    (W₂ := {_packed_wires(O, P, K)})\n"
        f"    (R := {_table(bn, deq.ren)})\n"
        f"    (M := {_mask([a for a, _ in deq.ren])}) (T := {T})\n"
        f"    (ML := {_mask([a for a, _ in deq.labs])})\n"
        f"    (MI := {_mask(range(deq.o1, deq.o1 + len(Y.wires)))}) s hL\n"
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n\n"
        f"end {ns}\n\nend ArchytasZX\n"
    )


__all__ = [
    "DeqData",
    "FamFold",
    "FoldExportError",
    "LDiag",
    "deq_data",
    "expansion_probe",
    "fold_sides",
    "lean_diagram",
    "match",
    "parse_probe",
    "theorem_file",
    "with_idents",
]
