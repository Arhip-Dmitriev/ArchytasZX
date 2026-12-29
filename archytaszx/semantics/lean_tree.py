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

"""Lean export of a tree box on a state that is one W node with a leg per leaf.

:func:`export_tree` splits the sides into the copy of the box, the state above it and the state on
the W node, proves that the copy is a weighted W node and that the states are equal, and applies
``tree_pieces`` (ArchytasZX/TreePiece.lean) to the two proofs.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, BangBoxError, instantiate_symbol
from archytaszx.diagram.compare import isomorphic
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, GraphError, NodeId, PortRef
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_scalar import ScalarUnsupported

CHECKED = 5
"""The number of counts at which the tree is compared with the engine's expansion."""

_THEOREM = re.compile(r"theorem main_diagrams :\s+DEqual E (.+?) (D\w) (.+?) (D\w) := by")
_NODE = re.compile(r"⟨(\d+), \.(\w+), (\d+), (\d+), \[([\d, ]*)\], \[([\d, ]*)\]⟩")
_WIRE = re.compile(r"\(⟨(\d+), (true|false), (\d+)⟩, ⟨(\d+), (true|false), (\d+)⟩\)")


class _Unread(Exception):
    """A pair or a piece this exporter does not state."""


def _need(ok: object, what: str) -> None:
    if not ok:
        raise _Unread(what)


@dataclass(frozen=True)
class _Tree:
    """The copy of the box, the states over and beside it, the children of a copy, the dimension
    and the scalars: per copy, of the left side and of the right side."""

    cell: Diagram
    state: Diagram
    other: Diagram
    b: int
    d: int
    ratio: sp.Expr
    left: sp.Expr
    right: sp.Expr


def _part(
    d: Diagram, nodes: Iterable[NodeId], outs: Sequence[PortRef], ins: Sequence[PortRef]
) -> Diagram:
    """The nodes ``nodes`` and the wires among them with the boundary ``outs``, ``ins``."""
    out, at = Diagram(), dict[NodeId, NodeId]()
    for n in sorted(nodes):
        x = d.nodes[n]
        at[n] = out.add_node(
            x.generator_type, [p.dim for p in x.inputs], [p.dim for p in x.outputs], x.phase
        )

    def to(p: PortRef) -> PortRef:
        _need(p.node_id in at, "a leg outside the part")
        return PortRef(at[p.node_id], p.direction, p.index)

    for w in d.sorted_wires():
        if w.a.node_id in at and w.b.node_id in at:
            out.add_wire(to(w.a), to(w.b))
    out.set_boundary_outputs([to(p) for p in outs])
    out.set_boundary_inputs([to(p) for p in ins])
    return out


def _partner(d: Diagram, p: PortRef) -> PortRef:
    """The leg wired to ``p``."""
    for w in d.wires:
        if p in (w.a, w.b):
            return w.b if w.a == p else w.a
    raise _Unread("a leg without a wire")


def _bare(box: BangBox) -> bool:
    """Whether ``box`` has nothing but a scope, a count, a tree and a scalar per copy."""
    odd = box.parent, box.pair_of, box.level, box.position, box.feed, box.align, box.index
    return not (any(x is not None for x in odd) or box.links or box.cyclic or box.sheets) and not (
        box.groups or box.left_ports or box.right_ports
    )


def _read(lhs: Diagram, rhs: Diagram, n: sp.Symbol) -> _Tree:
    """The tree of ``lhs`` and the W node of ``rhs`` over the count ``n``."""
    for d in (lhs, rhs):
        _need(d.family is None and not d.parameters and not d.divisors, "general boxes or values")
        _need(len(d.bang_boxes) == 1 and not d.boundary_inputs, "several boxes or inputs")
        dims = {p.dim.to_sympy() for x in d.nodes.values() for p in x.inputs + x.outputs}
        _need(len(dims) == 1 and all(e.is_Integer and e > 1 for e in dims), "the dimension")
    size = int(next(iter(dims)))
    box, fan = (next(iter(d.bang_boxes.values())) for d in (lhs, rhs))
    root, b = box.tree_parent, len(box.tree)
    _need(_bare(box) and _bare(fan) and root is not None and b > 0, "the boxes")
    assert root is not None
    _need(not box.port_scope and not fan.node_scope and not fan.tree, "the scopes")
    _need(tuple(lhs.boundary_outputs) == box.tree and fan.copy_scalar is None, "the outputs")
    _need(box.multiplicity.to_sympy() == n, "the depth")
    _need(simplify(fan.multiplicity.to_sympy() - b**n) == 0, "the number of legs")
    _need(tuple(rhs.boundary_outputs) == tuple(fan.port_scope), "the right outputs")
    (leg,) = fan.port_scope
    hub = rhs.nodes[leg.node_id]
    _need(hub.generator_type == W_NODE, "the right node")
    _need(len(hub.outputs) == 1 == len(hub.inputs), "the right node's legs")
    top = _partner(lhs, root)
    below = _partner(rhs, PortRef(hub.id, Direction.INPUT, 0))
    _need(top.node_id not in box.node_scope and below.node_id != hub.id, "the states")
    outside = set(lhs.nodes) - box.node_scope
    crossing = sum((w.a.node_id in outside) != (w.b.node_id in outside) for w in lhs.wires)
    _need(crossing == 1, "a second wire into the box")
    one = Scalar.one() if box.copy_scalar is None else box.copy_scalar
    return _Tree(
        _part(lhs, box.node_scope, box.tree, [root]),
        _part(lhs, outside, [top], []),
        _part(rhs, set(rhs.nodes) - {hub.id}, [below], []),
        b,
        size,
        one.to_sympy(),
        lhs.scalar.to_sympy(),
        rhs.scalar.to_sympy(),
    )


def _add(out: Diagram, part: Diagram) -> dict[NodeId, NodeId]:
    """The nodes and wires of ``part`` put into ``out``."""
    at = {}
    for n in sorted(part.nodes):
        x = part.nodes[n]
        at[n] = out.add_node(
            x.generator_type, [p.dim for p in x.inputs], [p.dim for p in x.outputs], x.phase
        )
    for w in part.sorted_wires():
        a, b = (PortRef(at[p.node_id], p.direction, p.index) for p in (w.a, w.b))
        out.add_wire(a, b)
    return at


def tree_at(cell: Diagram, state: Diagram, b: int, m: int) -> Diagram:
    """``treeD`` with ``m`` copies: copy ``t`` hangs from edge ``t`` over the edges ``b t + 1 + k``,
    ``state`` over edge 0, the free edges the outputs."""
    out = Diagram()
    top = _add(out, state)
    (p,) = state.boundary_outputs
    edges = [PortRef(top[p.node_id], p.direction, p.index)]
    (root,) = cell.boundary_inputs
    for t in range(m):
        at = _add(out, cell)
        out.add_wire(edges[t], PortRef(at[root.node_id], root.direction, root.index))
        edges += [PortRef(at[q.node_id], q.direction, q.index) for q in cell.boundary_outputs]
    out.set_boundary_outputs(edges[m:])
    return out


def _wire_node(d: int, outs: int, weight: PhaseVector | None) -> Diagram:
    """A W node with ``outs`` outputs, under the weights ``weight`` if given."""
    out, dim = Diagram(), Dim(d)
    hub = out.add_node(W_NODE, [dim], [dim] * outs) if weight is None else None
    if weight is not None:
        top = out.add_node(Z_SPIDER, [dim], [dim], weight)
        hub = out.add_node(W_NODE, [dim], [dim] * outs)
        out.add_wire(PortRef(top, Direction.OUTPUT, 0), PortRef(hub, Direction.INPUT, 0))
        out.set_boundary_inputs([PortRef(top, Direction.INPUT, 0)])
    assert hub is not None
    if weight is None:
        out.set_boundary_inputs([PortRef(hub, Direction.INPUT, 0)])
    out.set_boundary_outputs([PortRef(hub, Direction.OUTPUT, k) for k in range(outs)])
    return out


def _compared(t: _Tree, sides: tuple[Diagram, Diagram], symbol: str) -> None:
    """Refuses a pair whose expansions are not the two trees at each checked count."""
    for n in range(CHECKED):
        copies = sum(t.b**i for i in range(n))
        own = (
            tree_at(t.cell, t.state, t.b, copies),
            tree_at(_wire_node(t.d, t.b**n, None), t.other, t.b**n, 1),
        )
        for side, mine in zip(sides, own, strict=True):
            whole = instantiate_symbol(side, symbol, n)
            whole.set_scalar(Scalar.one())
            _need(isomorphic(whole, mine, symmetric_legs=True), "the engine's expansion differs")


def _value_of(other: Diagram, d: int) -> tuple[int, list[int]]:
    """The value ``j`` of the X spider ``other`` with phase ``-j k / d`` turns at ``k``, and the
    whole turns between."""
    (node,) = other.nodes.values() if len(other.nodes) == 1 else (None,)
    if node is None or node.generator_type != X_SPIDER or len(node.outputs) != 1:
        raise _Unread("the state on the W node is not one X spider")
    _need(node.phase is None or not node.phase.is_weighted, "a weighted state")
    turns = [
        sp.Integer(0) if node.phase is None else node.phase.at(sp.Integer(k)) for k in range(d)
    ]
    _need(all(x.is_Rational for x in turns), "the phases of the state")
    for j in range(d):
        whole = [x % 1 + sp.Rational(j * k, d) for k, x in enumerate(turns)]
        if all(x.is_Integer for x in whole):
            return j, [int(x) for x in whole]
    raise _Unread("the state on the W node is not a basis state")


@dataclass(frozen=True)
class _Proved:
    """A proved piece: its Lean text, the names and texts of its diagrams, its scalars."""

    text: str
    names: tuple[str, str]
    sides: tuple[str, str]
    scalars: tuple[str, str]

    def dims(self) -> dict[int, int]:
        """The value of each dimension index in use."""
        used = {
            int(x)
            for side in self.sides
            for m in _NODE.finditer(side)
            for x in (m[3], *re.findall(r"\d+", m[5]), *re.findall(r"\d+", m[6]))
        }
        body = self.text.split("def Δ", 1)[1].split("\n\n", 1)[0]
        if "ℕ := 2 ^ k" in body:
            return {k: 2**k for k in used}
        table = {int(a): int(b) for a, b in re.findall(r"\| (\d+) => \((\d+) : ℕ\)", body)}
        _need(used <= table.keys(), "the dimensions of a piece")
        return {k: table[k] for k in used}


def _piece(left: Diagram, right: Diagram, ns: str) -> _Proved:
    """The proof of ``left = right`` as the namespace ``ns``."""
    from archytaszx.semantics.decide import decide_equal
    from archytaszx.semantics.kernel import Theorem, lean

    proof = decide_equal(left, right).proof
    _need(isinstance(proof, Theorem), "a piece is not proved")
    assert isinstance(proof, Theorem)
    source = lean(proof, "main")
    head = re.search(r"^namespace (ArchytasZX\.\S+)$", source, re.MULTILINE)
    found = _THEOREM.search(source)
    if head is None or found is None or re.search(r"^axiom |\bsorry\b", source, re.MULTILINE):
        raise _Unread("a piece without a Lean proof over its diagrams")
    body = source.split(head[0], 1)[1].rsplit(f"end {head[1]}", 1)[0]
    texts = []
    for name, side in ((found[2], left), (found[4], right)):
        text = re.search(rf"def {name} : Diagram :=\n(.*?)\n\n", source, re.DOTALL)
        _need(text is not None and _same(text[1], side), "a piece's diagrams")
        assert text is not None
        texts.append(text[1])
    return _Proved(
        f"namespace {ns}\n{body}end {ns}\n",
        (found[2], found[4]),
        (texts[0], texts[1]),
        (found[1], found[3]),
    )


def _same(text: str, d: Diagram) -> bool:
    """Whether the nodes, wires and boundary of ``text`` are those of ``d`` in order."""
    at = {n: i for i, n in enumerate(sorted(d.nodes))}

    def port(p: PortRef) -> tuple[int, bool, int]:
        return at[p.node_id], p.direction is Direction.OUTPUT, p.index

    nodes = [
        (int(m[1]), m[2].removesuffix("W") or "W", m[5].count(",") + bool(m[5]), len(m[6].split()))
        for m in _NODE.finditer(text)
    ]
    own = [
        (at[n], d.nodes[n].generator_type.name, d.nodes[n].num_outputs, d.nodes[n].num_inputs)
        for n in at
    ]
    wires = {
        frozenset({(int(m[1]), m[2] == "true", int(m[3])), (int(m[4]), m[5] == "true", int(m[6]))})
        for m in _WIRE.finditer(text)
    }
    ends = [
        [(int(a), o == "true", int(k)) for a, o, k in re.findall(r"⟨(\d+), (\w+), (\d+)⟩", line)]
        for line in re.findall(r"(?:outs|ins) := (\[.*?\])(?:,\n| \})", text)
    ]
    return (
        nodes == own
        and wires == {frozenset({port(w.a), port(w.b)}) for w in d.wires}
        and ends == [[port(p) for p in d.boundary_outputs], [port(p) for p in d.boundary_inputs]]
    )


def _moved(text: str, dims: dict[int, int], odd: int) -> str:
    """The diagram ``text`` with each dimension its own index and the vector ``p`` at
    ``2 p + odd``."""

    def legs(x: str) -> str:
        return ", ".join(str(dims[int(k)]) for k in re.findall(r"\d+", x))

    return _NODE.sub(
        lambda m: (
            f"⟨{m[1]}, .{m[2]}, {dims[int(m[3])]}, {2 * int(m[4]) + odd}, "
            f"[{legs(m[5])}], [{legs(m[6])}]⟩"
        ),
        text,
    )


def _number(text: str) -> sp.Expr:
    """A closed Lean term over ``rt 2`` and the root ``om M`` in ``z`` and ``r``."""
    plain = re.sub(r"\((\d+) : ℂ\)", r"\1", text)
    plain = re.sub(r"\bom \d+", "z", plain).replace("rt 2", "r")
    _need(re.fullmatch(r"[\dzr()+\-*/^ ]+", plain), "a coefficient")
    return sp.sympify(plain.replace("^", "**"), {"z": sp.Symbol("z"), "r": sp.Symbol("r")})


def _weight_lemma(piece: _Proved, p: int, at: int, value: str, name: str) -> str:
    """The proof that entry ``at`` of the weight vector ``p`` of ``piece`` is ``value``."""
    row = re.search(
        rf"^  \| {p} => fun v => (.+) \* ex \(Φ {p} v\) \* "
        r"\(\(\((\[.*\]) : List \(List ℕ\)\)\.getD v \[\]\)\.map A\)\.prod$",
        piece.text,
        re.MULTILINE,
    )
    turn = re.search(
        rf"^  \| {p} => fun v => \(\(\[([\d, ]*)\] : List ℕ\)\.getD v 0 : ℕ\) / "
        r"\(\((\d+) : ℕ\) : ℝ\)$",
        piece.text,
        re.MULTILINE,
    )
    if row is None or turn is None:
        raise _Unread("the form of the weights")
    big = int(turn[2])
    _need(big % 8 == 0, "the root of unity of the weights")
    _need(set(re.findall(r"\bom (\d+)", piece.text)) <= {str(big)}, "several roots of unity")
    atoms = dict(re.findall(r"^  \| (\d+) => (.+)$", _block(piece.text, "def A :"), re.MULTILINE))
    rows = [re.findall(r"\d+", x) for x in re.findall(r"\[([\d, ]*)\]", row[2][1:-1])]
    exps = [int(x) for x in re.findall(r"\d+", turn[1])]
    own = rows[at] if at < len(rows) else []
    _need(all(a in atoms for a in own), "the atoms of the weights")
    exp = exps[at] if at < len(exps) else 0
    z, r = sp.symbols("z r")
    total = _number(row[1]) * z**exp * sp.prod([_number(atoms[a]) for a in own]) - _number(value)
    total = sp.expand(total.subs(r, z ** (big // 8) + z ** (7 * big // 8)))
    _need(total.is_polynomial(z), "a coefficient with an inverse")
    quotient, rest = sp.div(sp.Poly(total, z), sp.Poly(z ** (big // 2) + 1, z))
    _need(rest.is_zero, f"entry {at} of the weights is not {value}")
    cofactor = re.sub(r"\bz\b", f"om {big}", str(quotient.as_expr()).replace("**", "^"))
    cofactor = re.sub(r"(?<![\w^.])(\d+)/(\d+)", r"(\1 / \2 : ℂ)", cofactor)
    product = "".join(f"({atoms[a]} * " for a in own) + "1" + ")" * len(own)
    return "\n".join(
        [
            f"theorem {name} : Cell.E.coef {p} {at} = {value} := by",
            f"  have h : om {big} ^ {big // 2} = -1 := om_half {big // 2} (by norm_num)",
            f"  have hr : rt 2 = om {big} ^ {big // 8} + om {big} ^ (7 * {big // 8}) :=",
            f"    rt_sub2 {big} {big // 8} (by norm_num) (by norm_num)",
            f"  change {row[1]} * ex ((({exp} : ℕ) : ℝ) / (({big} : ℕ) : ℝ)) * {product} = {value}",
            "  rw [← om_eq_ex, hr]",
            f"  linear_combination ({cofactor}) * h",
            "",
        ]
    )


def _block(text: str, start: str) -> str:
    """The definition of ``text`` from ``start`` to the next blank line."""
    _need(start in text, f"no {start}")
    return text.split(start, 1)[1].split("\n\n", 1)[0]


def _closed(text: str) -> str:
    """``text`` as one argument: a number or in one pair of parentheses."""
    while text[0] == "(" and _spans(text) and text[1] == "(" and _spans(text[1:-1]):
        text = text[1:-1]
    return text if text.isdigit() or _spans(text) else f"({text})"


def _spans(text: str) -> bool:
    """Whether the first parenthesis of ``text`` closes at its end."""
    depth = 0
    for i, x in enumerate(text):
        depth += (x == "(") - (x == ")")
        if depth == 0:
            return x == ")" and i == len(text) - 1
    return False


def _once(first: str, second: str) -> str:
    """``second`` without the macros that ``first`` has."""
    pattern = r"set_option hygiene false in\n/--[^\n]*-/\nmacro [^\n]*\n"
    held = set(re.findall(pattern, first))
    return re.sub(pattern, lambda m: "" if m[0] in held else m[0], second)


@same_boundary(None)
def export_tree(
    lhs: Diagram, rhs: Diagram, symbols: tuple[str, ...], name: str = "main"
) -> str | None:
    """Lean source proving ``lhs = rhs`` at every count, a tree box on a state against a W node with
    a leg per leaf on a state, from the proofs of its pieces; None when the pair is another or a
    piece has no proof."""
    if len(symbols) != 1:
        return None
    for flipped in (False, True):
        sides = (rhs, lhs) if flipped else (lhs, rhs)
        if not any(b.tree for b in sides[0].bang_boxes.values()):
            continue
        try:
            return _text(sides, symbols[0], name, flipped)
        except (_Unread, BangBoxError, GraphError, ScalarUnsupported):
            continue
    return None


def _text(sides: tuple[Diagram, Diagram], symbol: str, name: str, flipped: bool) -> str:
    """The Lean file of a tree against a W node."""
    from archytaszx.semantics.lean_pathsum import _scalars

    counts = [b.multiplicity.to_sympy() for b in sides[0].bang_boxes.values()]
    n = next((x for e in counts for x in e.free_symbols if str(x) == symbol), None)
    _need(n is not None, "the count")
    t = _read(*sides, n)
    _need(not (t.left.free_symbols or t.ratio.free_symbols), "a scalar of the tree with symbols")
    _need(t.right.free_symbols <= {n} and t.left != 0, "the scalar of the W node")
    start = simplify(t.right.subs(n, 0) / t.left)
    rate = simplify(t.right.subs(n, 1) / t.right.subs(n, 0)) if start != 0 else sp.Integer(0)
    _need(start != 0 and rate != 0, "a scalar 0")
    _need(simplify(t.right - t.left * start * rate**n) == 0, "the scalar's growth")
    value, whole = _value_of(t.other, t.d)
    _compared(t, sides, symbol)

    lefts = (t.cell.copy(), t.state.copy())
    lefts[0].set_scalar(Scalar(t.ratio))
    other = t.other.copy()
    other.set_scalar(Scalar(start))
    weights = PhaseVector.from_weights(Dim(t.d), {a: Scalar(rate) for a in range(1, t.d)})
    cell = _piece(lefts[0], _wire_node(t.d, t.b, weights), "Cell")
    root = _piece(lefts[1], other, "Root")
    _need(cell.scalars[1].strip("()") == "1" == root.scalars[0].strip("()"), "a piece's scalars")
    top = _NODE.findall(cell.sides[1])
    state = _NODE.findall(root.sides[1])
    _need([x[1] for x in top] == ["ZW", "W"] and [x[1] for x in state] == ["X"], "a piece's nodes")
    (_, _, δ, p, _, _), (_, _, δ1, q, _, _) = top[0], state[0]

    sc = _scalars()
    s, r = (_closed(sc.text(sc.model(x))) for x in (t.left, rate))
    c, v = _closed(cell.scalars[0]), _closed(root.scalars[1])
    grown = f"{s} * {c} ^ heapN {t.b} n"
    right = f"{s} * {v} * {r} ^ n"
    tree = f"((treeD cell state {t.b} (heapN {t.b} n)).expand n)"
    hub = f"((treeD (wNode {t.d} ({t.b} ^ n)) state' ({t.b} ^ n) 1).expand n)"
    terms = [f"({grown}) {tree}", f"({right}) {hub}"]
    where = "Root.E, Root.Φ"
    turns = ", ".join(f"⟨{z}, by norm_num [{where}]⟩" for z in whole)
    proof = [
        "  (tree_pieces (f₁ := Cell.Δ) (f₂ := Root.Δ)",
        f"    (δ := {δ}) (p := {p}) (δ' := {δ1}) (q := {q}) (j := {value})",
        "    (fun _ => rfl) (fun _ => rfl)" + " (by decide +kernel)" * 3,
        "   " + " (by decide +kernel)" * 2 + " rfl rfl" + " (by decide +kernel)" * 2,
        "   " + " (by decide +kernel)" * 4,
        "    cell_eq Root.main_diagrams (by decide)",
        f"    (fun k hk => ex_congr_int (by interval_cases k; exacts [{turns}]))",
        f"    weight_zero weight_one {s} n){'.symm' if flipped else ''}",
    ]
    lines = [
        "/-",
        "  ArchytasZX proof export. A box whose copies hang from each other in a tree of depth n,",
        "  on a state, is one W node with a leg per leaf on a state.",
        "  cell is one copy of the box, state what is above the box and state' what is on the W",
        f"  node. treeD puts state on edge 0 and a copy of cell on each of the heapN {t.b} n nodes",
        f"  of the tree of depth n; heapN {t.b} n = 1 + {t.b} + ... + {t.b} ^ (n - 1). A dimension",
        "  is its own index; the phase and weight vectors 2 p and 2 p + 1 are the vectors p of the",
        "  namespaces Cell and Root.",
        "  The step from the boxed diagrams to the two treeD terms is made by the program and not",
        "  proved in Lean: it compared their copies, not their scalars, with its own expansion at",
        f"  n = 0, ..., {CHECKED - 1}.",
        f"  {name} proves the two terms, with the scalars of both sides, equal for every n.",
        "-/",
        "",
        "import ArchytasZX",
        "",
        "namespace ArchytasZX.Export.Tree",
        "",
        "open ArchytasZX",
        "",
        cell.text,
        _once(cell.text, root.text),
        "/-- One copy of the box. -/",
        "def cell : Diagram :=",
        _moved(cell.sides[0], cell.dims(), 0),
        "",
        "/-- What is above the box. -/",
        "def state : Diagram :=",
        _moved(root.sides[0], root.dims(), 1),
        "",
        "/-- What is on the W node. -/",
        "def state' : Diagram :=",
        _moved(root.sides[1], root.dims(), 1),
        "",
        "/-- The dimensions and the phase and weight vectors. -/",
        "noncomputable def E : Env := joinE Cell.E Root.E",
        "",
        "/-- A copy of the box is a weight and a W node. -/",
        f"theorem cell_eq : DEqual Cell.E {c} Cell.{cell.names[0]} 1 (wCell {δ} {p} {t.b}) := by",
        "  have h := Cell.main_diagrams",
        f"  rwa [show Cell.{cell.names[1]} = wCell {δ} {p} {t.b} from by decide +kernel] at h",
        "",
        _weight_lemma(cell, int(p), 0, "1", "weight_zero"),
        _weight_lemma(cell, int(p), value, r, "weight_one"),
        f"theorem {name} (n : ℕ) :",
        f"    DEqual E {terms[1 if flipped else 0]}",
        f"      {terms[0 if flipped else 1]} :=",
        *proof,
        "",
        "end ArchytasZX.Export.Tree",
        "",
    ]
    return "\n".join(lines)
