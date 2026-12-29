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

"""A boxed diagram as an ``IDiagram`` of the Lean library: a template per node, wire and boundary
slot, its copies listed by index words.

:func:`templates` reads plain boxes, chains, pair boxes, repeated ports, wires from outside into a
box and tree boxes; :meth:`Templates.at` makes the copies at a count, and :func:`checked` compares
them with the engine's own expansion.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, instantiate_symbol
from archytaszx.diagram.compare import isomorphic
from archytaszx.diagram.general import _node_at
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef

KINDS = {"Z": ".Z", "X": ".X", "F": ".F", "T": ".T", "Ti": ".Ti", "W": ".W", "B": ".B", "S": ".S"}
"""The Lean generator of a node type."""


CHECKED = 6
"""How many counts :func:`templates` compares."""

FAMILY = 16
"""The phase of place ``i`` that reads the copy index ``v`` has the index ``i + 1 + 16 * v``."""


class IdxUnsupported(Exception):
    """A diagram that is not written as an ``IDiagram``."""


@dataclass(frozen=True)
class Nat:
    """``sum of c * atom + const``, cut off at 0; an atom is a name or ``(base, exponent)``."""

    terms: tuple[tuple[str | tuple[int, Nat], int], ...] = ()
    const: int = 0

    def __add__(self, other: Nat | int) -> Nat:
        if isinstance(other, int):
            return Nat(self.terms, self.const + other)
        found = dict(self.terms)
        for atom, c in other.terms:
            found[atom] = found.get(atom, 0) + c
        return Nat(tuple((a, c) for a, c in found.items() if c), self.const + other.const)

    def __mul__(self, c: int) -> Nat:
        return Nat(tuple((a, c * x) for a, x in self.terms), c * self.const)

    def __sub__(self, other: Nat | int) -> Nat:
        return self + (-other if isinstance(other, int) else other * -1)

    def value(self, at: Mapping[str, int]) -> int:
        """The number at the values of the names."""
        out = self.const
        for atom, c in self.terms:
            out += c * (at[atom] if isinstance(atom, str) else atom[0] ** atom[1].value(at))
        return max(out, 0)

    def text(self, names: Mapping[str, str]) -> str:
        """The number in Lean, the names replaced."""

        def one(atom: str | tuple[int, Nat], c: int) -> str:
            if isinstance(atom, str):
                shown = names[atom]
            else:
                shown = f"{atom[0]} ^ {_closed(atom[1].text(names))}"
            return shown if c == 1 else f"{c} * {_closed(shown)}"

        plus = [one(a, c) for a, c in self.terms if c > 0]
        minus = [one(a, -c) for a, c in self.terms if c < 0]
        plus += [str(self.const)] if self.const > 0 or not plus else []
        minus += [str(-self.const)] if self.const < 0 else []
        text = " + ".join(plus)
        if minus:
            text += " - " + (minus[0] if len(minus) == 1 else f"({' + '.join(minus)})")
        return text


def _closed(text: str) -> str:
    return text if text.isalnum() else f"({text})"


COUNT, FIRST, SECOND = Nat((("n", 1),)), Nat((("c0", 1),)), Nat((("c1", 1),))
ZERO, ONE = Nat(), Nat((), 1)
NAMES = {"n": "n", "c0": "c.getD 0 0", "c1": "c.getD 1 0"}
WORDS = {"n": "n", "c0": "c.getD 0 0", "c1": "c.getD 1 0"}


@dataclass(frozen=True)
class Copies:
    """The index words of a template: ``one``, ``upto N``, ``pairs N``, ``tree b N``, ``leaves b N``
    (the last level of a tree with a child number), ``none N`` (the empty word when ``N = 0``) or
    ``some N`` (when not); with ``outer`` each behind every number below ``outer``."""

    kind: str = "one"
    count: Nat = ONE
    base: int = 0
    outer: Nat | None = None

    def words(self, n: int) -> list[tuple[int, ...]]:
        """The words at the count ``n``."""
        if self.outer is not None:
            inner = replace(self, outer=None).words(n)
            return [(v, *w) for v in range(self.outer.value({"n": n})) for w in inner]
        m = self.count.value({"n": n})
        if self.kind == "upto":
            return [(j,) for j in range(m)]
        if self.kind == "pairs":
            return [(j, k) for j in range(m) for k in range(j + 1, m)]
        if self.kind == "tree":
            return [(k, p) for k in range(m) for p in range(self.base**k)]
        if self.kind == "leaves":
            return [
                (m - 1, p, i)
                for p in range(self.base ** (m - 1) if m else 0)
                for i in range(self.base)
            ]
        return [()] if self.kind == "one" or (self.kind == "none") == (m == 0) else []

    def text(self) -> str:
        """The function of ``n`` in Lean."""
        if self.outer is not None:
            inner = replace(self, outer=None).text().split(" => ", 1)[1]
            inner = inner if self.kind == "one" else f"({inner})"
            return f"fun n => over {_closed(self.outer.text(NAMES))} {inner}"
        name = {"upto": "upto", "pairs": "pairsTo", "none": "ifNone", "some": "ifSome"}
        name |= {"tree": f"treeTo {self.base}", "leaves": f"leavesOf {self.base}"}
        if self.kind == "one":
            return "fun _ => one"
        return f"fun n => {name[self.kind]} {_closed(self.count.text(NAMES))}"


@dataclass(frozen=True)
class End:
    """A leg as a function of the word: node template, copy (None for the word), side, position."""

    node: int
    copy: tuple[Nat, ...] | None
    out: bool
    pos: Nat

    def text(self) -> str:
        """The function of ``n`` and the word in Lean."""
        copy = "c" if self.copy is None else f"[{', '.join(x.text(WORDS) for x in self.copy)}]"
        return f"⟨{self.node}, {copy}, {'true' if self.out else 'false'}, {self.pos.text(WORDS)}⟩"


@dataclass(frozen=True)
class Item:
    """A wire template with two ends, or a slot template with one; over ``leaves`` the last index
    says which of ``ends`` it is."""

    name: str
    copies: Copies
    ends: tuple[End, ...]

    def text(self) -> str:
        """The template in Lean."""
        texts = [e.text() for e in self.ends]
        if self.copies.kind == "leaves":
            chosen = texts[-1]
            for i, text in reversed(list(enumerate(texts[:-1]))):
                chosen = f"if c.getD 2 0 = {i} then {text} else {chosen}"
            texts = [chosen]
        ends = ", ".join(map(_function, texts))
        return f'⟨"{self.name}", {self.copies.text()}, {ends}⟩'


def _function(body: str) -> str:
    """``fun n c => body``, unused names as ``_``."""
    plain = body.replace(".", " ").replace("(", " ").replace("[", " ").replace("⟨", " ")
    words = plain.replace(")", " ").replace("]", " ").replace(",", " ").replace("⟩", " ").split()
    return f"fun {'n' if 'n' in words else '_'} {'c' if 'c' in words else '_'} => {body}"


@dataclass(frozen=True)
class Template:
    """A node: its copies, its dimension and second dimension or phase as indices, and per side the
    legs as ``(how many, dimension index)``."""

    name: str
    node: Node
    copies: Copies
    dim: Nat
    ph: Nat
    outs: tuple[tuple[Nat, Nat], ...]
    ins: tuple[tuple[Nat, Nat], ...]
    index: str | None = None
    """The name of the copy index its phase reads."""

    def text(self) -> str:
        """The template in Lean."""

        def side(legs: Sequence[tuple[Nat, Nat]]) -> str:
            parts: list[str] = []
            single: list[str] = []
            for count, dim in legs:
                if count == ONE:
                    single.append(dim.text(WORDS))
                    continue
                parts += [f"[{', '.join(single)}]"] if single else []
                single = []
                parts.append(
                    f"List.replicate {_closed(count.text(WORDS))} {_closed(dim.text(WORDS))}"
                )
            parts += [f"[{', '.join(single)}]"] if single or not parts else []
            return " ++ ".join(parts)

        parts = (self.dim.text(WORDS), self.ph.text(WORDS), side(self.outs), side(self.ins))
        kind = KINDS[self.node.generator_type.name]
        functions = ", ".join(map(_function, parts))
        return f'⟨"{self.name}", {self.copies.text()}, {kind}, {functions}⟩'


@dataclass
class Templates:
    """The templates of one side; ``phases`` holds the phase of index ``i + 1`` at place ``i``."""

    nodes: list[Template] = field(default_factory=list)
    wires: list[Item] = field(default_factory=list)
    outs: list[Item] = field(default_factory=list)
    ins: list[Item] = field(default_factory=list)
    phases: list[PhaseVector] = field(default_factory=list)

    def text(self) -> str:
        """The ``IDiagram`` in Lean."""

        def block(items: Sequence[Template | Item]) -> str:
            return "[" + ",\n     ".join(x.text() for x in items) + "]"

        return (
            f"{{ nodes :=\n    {block(self.nodes)},\n    wires :=\n    {block(self.wires)},\n"
            f"    outs :=\n    {block(self.outs)},\n    ins :=\n    {block(self.ins)} }}"
        )

    def at(self, n: int, base: Dim, symbol: str = "n") -> Diagram:
        """The copies at the count ``symbol = n``, the dimensions powers of ``base``."""
        out = Diagram()
        made: dict[tuple[int, tuple[int, ...]], NodeId] = {}
        for t, x in enumerate(self.nodes):
            whole = _node_at(x.node, {symbol: n})
            for word in x.copies.words(n):
                if x.index is not None:
                    whole = _node_at(x.node, {symbol: n, x.index: word[0]})
                at = _point(n, word)
                ins, outs = (
                    [base ** e.value(at) for count, e in legs for _ in range(count.value(at))]
                    for legs in (x.ins, x.outs)
                )
                made[t, word] = out.add_node(whole.generator_type, ins, outs, whole.phase)

        def ref(end: End, word: tuple[int, ...]) -> PortRef:
            at = _point(n, word)
            copy = word if end.copy is None else tuple(c.value(at) for c in end.copy)
            side = Direction.OUTPUT if end.out else Direction.INPUT
            return PortRef(made[end.node, copy], side, end.pos.value(at))

        for w in self.wires:
            for word in w.copies.words(n):
                out.add_wire(ref(w.ends[0], word), ref(w.ends[1], word))

        def slots(items: Sequence[Item]) -> list[PortRef]:
            return [
                ref(b.ends[w[2] if b.copies.kind == "leaves" else 0], w)
                for b in items
                for w in b.copies.words(n)
            ]

        out.set_boundary_outputs(slots(self.outs))
        out.set_boundary_inputs(slots(self.ins))
        return out


def _point(n: int, word: Sequence[int]) -> dict[str, int]:
    return {"n": n} | {f"c{i}": v for i, v in enumerate(word)}


def least(sides: Sequence[Diagram], symbol: str) -> int:
    """The smallest count with no negative box count."""
    counts = [b.multiplicity.to_sympy() for d in sides for b in d.bang_boxes.values()]
    name = {x for c in counts for x in c.free_symbols if str(x) == symbol}
    for n in range(8):
        if all(c.subs(dict.fromkeys(name, n)) >= 0 for c in counts):
            return n
    raise IdxUnsupported("the box counts are negative at small counts")


class _Reader:
    """The templates of one diagram over the count ``symbol``."""

    def __init__(
        self, d: Diagram, symbol: str, base: sp.Expr, low: int, phases: list[PhaseVector]
    ) -> None:
        if d.family is not None or d.parameters or d.divisors:
            raise IdxUnsupported("a diagram with general boxes, given values or divisors")
        self.d, self.symbol, self.base, self.low = d, symbol, base, low
        self.out = Templates(phases=phases)
        self.place = {n: i for i, n in enumerate(sorted(d.nodes))}
        self.name = {n: f"{d.nodes[n].generator_type.name}{int(n)}" for n in d.nodes}
        self.home: dict[NodeId, BangBox] = {}
        self.fans: dict[PortRef, Nat] = {}
        self.first: dict[PortRef, BangBox] = {}
        self.last: dict[PortRef, BangBox] = {}
        self.sided: dict[PortRef, BangBox] = {}
        for box in sorted(d.bang_boxes.values(), key=lambda b: b.parent is not None):
            self.box(box)
        for w in d.wires:
            for x, y in ((w.a, w.b), (w.b, w.a)):
                own, home = self.home.get(x.node_id), self.home.get(y.node_id)
                if own is not None and home is not None and home.parent is not None:
                    if home.parent != own.id and self.aligned(own, home) and own.parent is None:
                        home = d.bang_boxes[home.parent]
                        own = None
                    elif home.parent == own.id:
                        own = None
                elif own is None and home is not None and home.parent is not None:
                    raise IdxUnsupported("a wire from outside to a box in a box")
                if own is not None or home is None or y in self.first or y in self.last:
                    continue
                if home.pair_of is not None or x in self.fans or y in self.sided:
                    raise IdxUnsupported("a wire from outside to a pair box or a repeated leg")
                self.fans[x] = self.count(home)

    @staticmethod
    def aligned(a: BangBox, b: BangBox) -> bool:
        """Whether copy ``j`` of one box is wired to copy ``j`` of the other."""
        return a.align == b.id or b.align == a.id

    # -- numbers

    def number(self, x: sp.Expr, box: BangBox | None = None) -> Nat:
        """A sum of the count, the indices of ``box`` and powers of numbers."""
        names = {self.symbol: "n"}
        if box is not None:
            own = [box.index, box.pair_index]
            if box.parent is not None:
                own.insert(0, self.d.bang_boxes[box.parent].index)
            names |= {i: f"c{k}" for k, i in enumerate(own) if i}
            if box.pair_of is not None:
                names |= {str(self.d.bang_boxes[box.pair_of].index): "c0"}
                names |= {str(box.pair_index): "c1"}
        out = Nat()
        for term in sp.Add.make_args(sp.expand(x)):
            c, atom = term.as_coeff_Mul()
            if not c.is_Integer:
                raise IdxUnsupported(f"the number {x}")
            if atom == 1:
                out = out + int(c)
            elif atom.is_Symbol and str(atom) in names:
                out = out + Nat(((names[str(atom)], int(c)),))
            elif atom.is_Pow and atom.base.is_Integer and atom.base > 0:
                out = out + Nat((((int(atom.base), self.number(atom.exp, box)), int(c)),))
            else:
                raise IdxUnsupported(f"the number {x}")
        return out

    def count(self, box: BangBox) -> Nat:
        """The number of copies."""
        return self.number(box.multiplicity.to_sympy())

    def power(self, x: sp.Expr, box: BangBox | None) -> Nat:
        """The exponent of a power of the base dimension."""
        if x == 1:
            return Nat()
        if x == self.base:
            return ONE
        if x.is_Mul:
            out = Nat()
            for part in x.args:
                out = out + self.power(part, box)
            return out
        if x.is_Pow and x.base == self.base:
            return self.number(x.exp, box)
        if x.is_Integer and self.base.is_Integer and x % self.base == 0:
            return ONE + self.power(x / self.base, box)
        raise IdxUnsupported(f"the dimension {x}")

    # -- boxes

    def box(self, box: BangBox) -> None:
        """The home of the nodes, the repeated legs and the ends of a chain or tree."""
        odd = box.feed, box.level, box.position
        if any(x is not None for x in odd) or box.sheets or box.cyclic or box.groups:
            raise IdxUnsupported("a fed, doubled, cyclic or indexed tree box")
        above = None if box.parent is None else self.d.bang_boxes[box.parent]
        if above is not None and (
            above.parent is not None
            or above.links
            or above.tree
            or above.pair_of is not None
            or box.tree
            or box.pair_of is not None
            or box.port_scope
        ):
            raise IdxUnsupported("a box in a box that is not a repeat box in a plain repeat box")
        other = None if box.align is None else self.d.bang_boxes[box.align]
        if other is not None and (
            self.count(other) != self.count(box) or other.links or other.tree or box.tree
        ):
            raise IdxUnsupported("aligned boxes of another form")
        if any(self.home.get(n, above) is not above for n in box.node_scope):
            raise IdxUnsupported("a node in two boxes")
        self.home |= dict.fromkeys(box.node_scope, box)
        for p in box.port_scope:
            if p in self.fans or p.node_id in self.home:
                raise IdxUnsupported("a leg repeated by two boxes")
            self.fans[p] = self.count(box)
        if box.pair_of is not None:
            n = self.count(self.d.bang_boxes[box.pair_of])
            for p in box.left_ports:
                self.fans[p] = n - FIRST - 1
            for p in box.right_ports:
                self.fans[p] = FIRST
            if box.left_ports & box.right_ports or self.sided.keys() & (
                box.left_ports | box.right_ports
            ):
                raise IdxUnsupported("a leg of two pair boxes")
            self.sided |= dict.fromkeys(box.left_ports | box.right_ports, box)
        for p, q in box.links:
            self.last[p] = self.first[q] = box
        if box.tree and box.tree_parent is not None:
            self.first[box.tree_parent] = box
            self.last |= dict.fromkeys(box.tree, box)

    def words(self, n: NodeId) -> Copies:
        """The copies of a node."""
        box = self.home.get(n)
        if box is None:
            return Copies()
        if box.pair_of is not None:
            return Copies("pairs", self.count(self.d.bang_boxes[box.pair_of]))
        if box.tree:
            return Copies("tree", self.count(box), len(box.tree))
        return Copies("upto", self.count(box), outer=self.over(box))

    def over(self, box: BangBox) -> Nat | None:
        """The number of copies of the box around ``box``."""
        return None if box.parent is None else self.count(self.d.bang_boxes[box.parent])

    # -- legs

    def end(self, p: PortRef, copy: tuple[Nat, ...] | None = None, at: Nat = ZERO) -> End:
        """The leg ``at`` of the port ``p`` in ``copy``."""
        node = self.d.nodes[p.node_id]
        for j in range(p.index):
            at = at + self.fans.get(PortRef(p.node_id, p.direction, j), ONE)
        if copy is not None and any(x.terms for x, _ in self._before(node, p) if x != ONE):
            raise IdxUnsupported("a repeated leg before a leg of a chain or pair")
        return End(self.place[p.node_id], copy, p.direction is Direction.OUTPUT, at)

    def _before(self, node: Node, p: PortRef) -> list[tuple[Nat, int]]:
        """The numbers of legs of the ports before ``p`` that read an index."""
        found = (self.fans.get(PortRef(node.id, p.direction, j), ONE) for j in range(p.index))
        return [(x, 0) for x in found if any(a in ("c0", "c1") for a, _ in x.terms)]

    def shown(self, p: PortRef) -> str:
        """``Z3.out0``."""
        side = "out" if p.direction is Direction.OUTPUT else "in"
        return f"{self.name[p.node_id]}.{side}{p.index}"

    def zero(self, box: BangBox) -> bool:
        """Whether the box can have no copy."""
        return self.count(box).value({"n": self.low}) == 0

    def outer(self, p: PortRef, box: BangBox) -> tuple[Copies, End]:
        """The open end ``p`` of a chain or tree: when it is there, and its leg."""
        n = self.count(box)
        over, front = self.over(box), () if box.parent is None else (FIRST,)
        when = Copies("some", n, outer=over) if self.zero(box) else Copies(outer=over)
        if box.tree:
            if p in self.last:
                raise IdxUnsupported("a wire from the last level of a tree")
            return when, self.end(p, (ZERO, ZERO))
        return when, self.end(p, (*front, ZERO if p in self.first else n - 1))

    def wire(self, a: PortRef, b: PortRef) -> None:
        """The copies of a wire."""
        name = f"{self.shown(a)} - {self.shown(b)}"
        home = [self.home.get(p.node_id) for p in (a, b)]
        out = self.out.wires
        if home[0] is home[1]:
            if a in self.first or a in self.last or b in self.first or b in self.last:
                raise IdxUnsupported("an open end of a box wired to the box itself")
            if a in self.fans or b in self.fans:
                raise IdxUnsupported("a wire between repeated legs")
            out.append(Item(name, self.words(a.node_id), (self.end(a), self.end(b))))
            return
        ports = (a, b)
        for k in (0, 1):
            p, q, own, other = ports[k], ports[1 - k], home[k], home[1 - k]
            if own is not None and own.pair_of is not None:
                side = self.sided.get(q)
                if side is not own or p in self.fans:
                    raise IdxUnsupported("a wire of a pair box to a leg that is not its own")
                left = q in own.left_ports
                far = (
                    self.end(q, (FIRST,), SECOND - FIRST - 1)
                    if left
                    else self.end(q, (SECOND,), FIRST)
                )
                ends = (self.end(p), far)
                out.append(Item(name, self.words(p.node_id), ends if k == 0 else ends[::-1]))
                return
        opened = [p in self.first or p in self.last for p in ports]
        if any(opened):
            whens: list[Copies] = []
            ends_: list[End] = []
            inside = {b.parent for b, x in zip(home, opened, strict=True) if x and b is not None}
            around = inside.pop()
            front = () if around is None else (FIRST,)
            if inside:
                raise IdxUnsupported("a wire between boxes in different boxes")
            for p, box, is_open in zip(ports, home, opened, strict=True):
                if is_open:
                    assert box is not None
                    when, end = self.outer(p, box)
                    whens.append(when)
                    ends_.append(end)
                elif (None if box is None else box.id) == around and p not in self.fans:
                    ends_.append(self.end(p, front))
                else:
                    raise IdxUnsupported("an open end of a box wired to a repeated leg")
            kept = {w for w in whens if w.kind != "one"}
            if len(kept) > 1:
                raise IdxUnsupported("a wire between open ends of two boxes that can be empty")
            out.append(Item(name, kept.pop() if kept else whens[0], (ends_[0], ends_[1])))
            return
        for k in (0, 1):
            p, q, own, other = ports[k], ports[1 - k], home[k], home[1 - k]
            if own is None and other is not None:
                if q in self.fans:
                    raise IdxUnsupported("a wire between repeated legs")
                ends = (self.end(p, (), FIRST), self.end(q))
                out.append(Item(name, self.words(q.node_id), ends if k == 0 else ends[::-1]))
                return
            if own is None or other is None or q in self.fans:
                continue
            if other.parent == own.id:
                ends = (self.end(p, (FIRST,), SECOND), self.end(q))
            elif self.aligned(own, other) and own.parent is None and other.parent is not None:
                ends = (self.end(p, (SECOND,), FIRST), self.end(q))
            elif self.aligned(own, other) and own.parent == other.parent and p not in self.fans:
                ends = (self.end(p), self.end(q))
            else:
                continue
            out.append(Item(name, self.words(q.node_id), ends if k == 0 else ends[::-1]))
            return
        raise IdxUnsupported("a wire between two boxes")

    def partner(self, p: PortRef) -> tuple[str, PortRef | int]:
        """The far end of the port, or its slot."""
        for w in self.d.wires:
            if p in (w.a, w.b):
                return "wire", w.b if p == w.a else w.a
        for kind, refs in (("out", self.d.boundary_outputs), ("in", self.d.boundary_inputs)):
            if p in refs:
                return kind, refs.index(p)
        raise IdxUnsupported("a free leg")

    def links(self, box: BangBox) -> None:
        """The wires inside a chain or tree, and the wire that stays when there is no copy."""
        n, over = self.count(box), self.over(box)
        front, last = ((), FIRST) if over is None else ((FIRST,), SECOND)
        for p, q in box.links:
            name = f"{self.shown(p)} - next {self.shown(q)}"
            ends = (self.end(p), self.end(q, (*front, last + 1)))
            self.out.wires.append(Item(name, Copies("upto", n - 1, outer=over), ends))
            if self.zero(box):
                (one, x), (two, y) = self.partner(p), self.partner(q)
                if one != "wire" or two != "wire" or len(box.links) > 1:
                    raise IdxUnsupported("an empty chain at the boundary")
                assert isinstance(x, PortRef) and isinstance(y, PortRef)
                homes = [self.home.get(z.node_id) for z in (x, y)]
                if (
                    any((None if h is None else h.id) != box.parent for h in homes)
                    or {x, y} & self.fans.keys()
                ):
                    raise IdxUnsupported("an empty chain between boxes")
                name = f"{self.shown(y)} - {self.shown(x)}"
                item = Item(
                    name, Copies("none", n, outer=over), (self.end(y, front), self.end(x, front))
                )
                self.out.wires.append(item)
        if box.tree_parent is None:
            return
        b = len(box.tree)
        for i, p in enumerate(box.tree):
            name = f"{self.shown(p)} - child {i} {self.shown(box.tree_parent)}"
            child = self.end(box.tree_parent, (FIRST + 1, SECOND * b + i))
            self.out.wires.append(Item(name, Copies("tree", n - 1, b), (self.end(p), child)))

    # -- boundary

    def slots(self, refs: Sequence[PortRef], out: list[Item]) -> None:
        """The boundary slots of one side."""
        seen = set[int]()
        for p in refs:
            name, box = self.shown(p), self.home.get(p.node_id)
            if box is None:
                n = self.fans.get(p)
                item = (
                    Item(name, Copies(), (self.end(p, ()),))
                    if n is None
                    else Item(name, Copies("upto", n), (self.end(p, (), FIRST),))
                )
                out.append(item)
                continue
            if box.tree:
                self.leaves(box, refs, out, seen)
                continue
            if box.parent is None and (p in self.first or p in self.last):
                when, end = self.outer(p, box)
                if when != Copies():
                    raise IdxUnsupported("an empty chain at the boundary")
                out.append(Item(name, when, (end,)))
                continue
            if id(box) in seen or p in self.fans or box.parent is not None:
                raise IdxUnsupported("several boundary slots of one box")
            seen.add(id(box))
            out.append(Item(name, self.words(p.node_id), (self.end(p),)))

    def leaves(
        self, box: BangBox, refs: Sequence[PortRef], out: list[Item], seen: set[int]
    ) -> None:
        """The slots of the last level of a tree, copy by copy."""
        if id(box) in seen:
            return
        seen.add(id(box))
        root = box.tree_parent
        if tuple(p for p in refs if self.home.get(p.node_id) is box) != box.tree or root is None:
            raise IdxUnsupported("a tree whose children are not the boundary slots in order")
        b, n = len(box.tree), self.count(box)
        if self.zero(box):
            kind, far = self.partner(root)
            if kind != "wire" or not isinstance(far, PortRef) or far.node_id in self.home:
                raise IdxUnsupported("an empty tree at the boundary")
            out.append(Item(self.shown(far), Copies("none", n), (self.end(far, ()),)))
        name = " ".join(map(self.shown, box.tree))
        ends = tuple(self.end(p, (FIRST, SECOND)) for p in box.tree)
        out.append(Item(name, Copies("leaves", n, b), ends))

    # -- the whole

    def phase(self, node: Node) -> tuple[Nat, str | None]:
        """The index of a phase, 0 for none, and the copy index it reads."""
        phase, box = node.phase, self.home.get(node.id)
        if phase is None or phase.is_zero:
            return Nat(), None
        read = phase.free_symbols - {self.symbol}
        plain = box is not None and box.parent is None and box.pair_of is None and not box.tree
        if phase.is_weighted or (read and not (plain and box and read == {box.index})):
            raise IdxUnsupported("a weighted phase or one that reads another index")
        if phase not in self.out.phases:
            self.out.phases.append(phase)
        at = Nat((), self.out.phases.index(phase) + 1)
        if not read:
            return at, None
        return Nat((("c0", FAMILY),)) + at, min(read)

    def read(self) -> Templates:
        """The templates."""
        d, out = self.d, self.out
        for n in sorted(d.nodes):
            node, box = d.nodes[n], self.home.get(n)
            kind = node.generator_type.name
            if kind not in KINDS:
                raise IdxUnsupported(f"a node of type {kind}")

            def side(node: Node, way: Direction, box: BangBox | None) -> list[tuple[Nat, Nat]]:
                return [
                    (
                        self.fans.get(PortRef(node.id, way, j), ONE),
                        self.power(leg.dim.to_sympy(), box),
                    )
                    for j, leg in enumerate(node.legs(way))
                ]

            outs, ins = side(node, Direction.OUTPUT, box), side(node, Direction.INPUT, box)
            legs, index = outs + ins, None
            if kind in "BS":
                pair = ins if kind == "B" else outs
                dim, ph = pair[0][1], pair[1][1]
            else:
                dim = legs[0][1]
                ph, index = self.phase(node)
                if any(x != dim for _, x in legs):
                    raise IdxUnsupported("a node with legs of several dimensions")
            words = self.words(n)
            sides = tuple(outs), tuple(ins)
            out.nodes.append(Template(self.name[n], node, words, dim, ph, *sides, index))
        if len(out.phases) > FAMILY and any(x.index for x in out.nodes):
            raise IdxUnsupported("too many phases beside one that reads an index")
        for w in sorted(d.wires, key=lambda w: w.sort_key()):
            self.wire(w.a, w.b)
        for x in d.bang_boxes.values():
            self.links(x)
        self.slots(d.boundary_outputs, out.outs)
        self.slots(d.boundary_inputs, out.ins)
        return out


def templates(sides: Sequence[Diagram], symbol: str, base: sp.Expr) -> tuple[list[Templates], int]:
    """The templates of each side over one list of phases, and the least count; compared with the
    engine's expansion at :data:`CHECKED` counts from the least on. :class:`IdxUnsupported` when a
    side has another form or the copies differ."""
    low, phases = least(sides, symbol), list[PhaseVector]()
    out = [_Reader(d, symbol, base, low, phases).read() for d in sides]
    for d, t in zip(sides, out, strict=True):
        checked(d, t, symbol, base, range(low, low + CHECKED))
    return out, low


def checked(d: Diagram, t: Templates, symbol: str, base: sp.Expr, counts: Sequence[int]) -> None:
    """:class:`IdxUnsupported` unless the copies of ``t`` are the expansion of ``d`` as a graph at
    each count, the scalars aside."""
    for n in counts:
        whole = instantiate_symbol(d, symbol, n)
        whole.set_scalar(Scalar.one())
        if not isomorphic(whole, t.at(n, Dim.from_sympy(base), symbol), symmetric_legs=True):
            raise IdxUnsupported(f"the copies at {symbol} = {n} are not the engine's expansion")
