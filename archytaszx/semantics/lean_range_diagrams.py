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

"""Two families over ranges as the expansions of diagrams with boxes, in Lean.

:func:`sides` reads and :func:`diagrams` writes each side as an ``IDiagram``: a template per node,
wire and boundary slot, the copies listed by ``cells`` or ``pairsTo``. The proofs of ``Good`` and
``Reads`` name the place of every leg and the leg of every port; what is left are linear facts for
``omega``. :func:`checked` compares the written templates with the engine's own copies.
"""

from __future__ import annotations

import ast
import operator
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from itertools import product

from archytaszx.algebra.phase import PhaseError
from archytaszx.algebra.scalar import ScalarError
from archytaszx.diagram.bangbox import (
    BangBoxDomainError,
    free_mult_symbols,
    instantiate_symbol,
    substitute_count,
)
from archytaszx.diagram.compare import isomorphic
from archytaszx.diagram.general import _node_at
from archytaszx.diagram.generators import (
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
)
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import Range
from archytaszx.diagram.ranges import (
    Cond,
    Lin,
    at_most,
    below,
    conjuncts,
    names_of,
    num,
    subst,
    var,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import FamWriter, _cases, _Fam, _pick, nat, own_dim

KINDS = {
    Z_SPIDER: "Z",
    X_SPIDER: "X",
    FOURIER_BOX: "F",
    TRIANGLE: "T",
    TRIANGLE_INVERSE: "Ti",
    W_NODE: "W",
}
"""The Lean generator of a node type with legs of one dimension."""

Names = Mapping[str, str]
POS = "position"
"""The name of a leg's place in the list of its side."""


def term(t: Lin, names: Names) -> str:
    """``t``, at least 0 wherever it is read, as a natural number."""
    if any(not isinstance(a, str) for a, _ in t.coeffs):
        raise NetUnsupported("an index read from a word or a quotient")
    plus = Lin(max(t.const, 0), tuple((a, c) for a, c in t.coeffs if c > 0))
    minus = Lin(max(-t.const, 0), tuple((a, -c) for a, c in t.coeffs if c < 0))
    text = nat(plus, names)
    return text if minus == Lin() else f"({text} - {nat(minus, names)})"


def _list(terms: Sequence[str]) -> str:
    return f"[{', '.join(terms)}]"


def _limits(name: str, parts: Sequence[Cond]) -> tuple[list[Lin], list[Lin]]:
    """The ``low`` of each ``low <= name`` and the ``high`` of each ``name < high``."""
    low, high = [], []
    for p in parts:
        c = dict(p.term.coeffs).get(name, 0) if p.kind == "le" else 0
        if c == -1:
            low.append(p.term + var(name))
        elif c == 1:
            high.append(var(name) + 1 - p.term)
    return low, high


@dataclass(frozen=True)
class Words:
    """The index words of a range: ``cells`` with one bound per digit, or ``pairs`` below one."""

    kind: str
    names: tuple[str, ...]
    bounds: tuple[Lin, ...]

    @staticmethod
    def of(rng: Range) -> Words:
        """The words of ``rng``."""
        names = tuple(str(v.name) for v in rng.vars)
        parts = conjuncts(rng.guard)
        if len(names) == 2:
            j, k = map(var, names)
            for high in _limits(names[1], parts)[1]:
                need = {at_most(num(0), j), below(j, k), below(k, high)}
                more = {below(j, high), at_most(num(0), k)}
                if need <= set(parts) <= need | more and not names_of(high) & set(names):
                    return Words("pairs", names, (high,))
        bounds = []
        for n in names:
            high_ = [x for x in _limits(n, parts)[1] if not names_of(x) & set(names)]
            if len(high_) != 1:
                raise NetUnsupported("a range that is no box, nested box or pair box")
            bounds.append(high_[0])
        want = {at_most(num(0), var(n)) for n in names}
        want |= {below(var(n), b) for n, b in zip(names, bounds, strict=True)}
        if want != set(parts) or len(names) > 3:
            raise NetUnsupported("a range that is no box, nested box or pair box")
        return Words("cells", names, tuple(bounds))

    def text(self, params: Names) -> str:
        """The list of the words."""
        if self.kind == "pairs":
            return f"pairsTo {term(self.bounds[0], params)}"
        return f"cells {_list([term(b, params) for b in self.bounds])}"

    @property
    def lemma(self) -> str:
        return "mem_pairs" if self.kind == "pairs" else f"mem_cells{len(self.names)}"

    @property
    def once(self) -> str:
        return "nodup_pairsTo _" if self.kind == "pairs" else "nodup_cells _"

    def member(self, terms: Sequence[str]) -> str:
        """The proof that ``terms`` is one of the words."""
        inner = ", ".join([*terms, "by omega" if terms else "trivial", "rfl"])
        return f"({self.lemma}.2 ⟨{inner}⟩)"

    def at(self) -> dict[str, str]:
        """The digits of the word ``c`` in a template."""
        return {n: f"c.getD {i} 0" for i, n in enumerate(self.names)}

    def own(self) -> dict[str, str]:
        """The digits as variables of a proof."""
        return {n: f"v{i}" for i, n in enumerate(self.names)}

    def opened(self) -> str:
        """The pattern of a word."""
        return "⟨" + ", ".join([*self.own().values(), "h", "rfl"]) + "⟩"


@dataclass(frozen=True)
class Leg:
    """The legs of one port of a node: from place ``start`` on, one per value of the index
    ``extra`` from ``low`` on, ``size`` in all."""

    ref: PortRef
    home: tuple[str, ...]
    extra: str | None
    start: Lin
    low: Lin
    size: Lin

    @property
    def names(self) -> tuple[str, ...]:
        return self.home if self.extra is None else (*self.home, self.extra)

    def value(self) -> dict[str, Lin]:
        """The index ``extra`` of the leg at a place."""
        return {} if self.extra is None else {self.extra: var(POS) + self.low - self.start}


@dataclass(frozen=True)
class End:
    """The leg of ``port`` at ``terms`` over the indices of a wire or slot."""

    port: Leg
    terms: tuple[Lin, ...]

    @property
    def copy(self) -> tuple[Lin, ...]:
        return self.terms[: len(self.port.home)]

    @property
    def place(self) -> Lin:
        """Its place in the list of its side."""
        put = dict(zip(self.port.home, self.copy, strict=True))
        start = subst(self.port.start, put)
        if self.port.extra is None:
            return start
        return start + self.terms[-1] - subst(self.port.low, put)

    def text(self, names: Names) -> str:
        """The leg in Lean."""
        copy, ref = _list([term(t, names) for t in self.copy]), self.port.ref
        out = "true" if ref.direction is Direction.OUTPUT else "false"
        return f"⟨{int(ref.node_id)}, {copy}, {out}, {term(self.place, names)}⟩"

    def back(self, names: Sequence[str]) -> tuple[Lin, ...]:
        """The indices ``names`` of the wire over those of the port."""
        out = []
        for n in names:
            for own, t in zip(self.port.names, self.terms, strict=True):
                if t.coeffs == ((n, 1),):
                    out.append(var(own) - t.const)
                    break
            else:
                raise NetUnsupported("an end of a wire without one of its indices")
        return tuple(out)


@dataclass
class Tables:
    """The dimensions and phases of both sides: the Lean text of each index."""

    dims: list[str] = field(default_factory=list)
    phases: list[tuple[int, str]] = field(default_factory=list)

    def dim(self, text: str) -> int:
        if text not in self.dims:
            self.dims.append(text)
        return self.dims.index(text)


class Side:
    """One diagram as an ``IDiagram`` named ``name``, over the family ``fam``."""

    def __init__(self, name: str, fam: _Fam, w: FamWriter, tables: Tables) -> None:
        self.name, self.fam, self.w, self.tables = name, fam, w, tables
        f = fam.family
        if any(k != "link" and len(e) > 1 for k, e in ((w.kind, w.ends) for w in f.wires)):
            raise NetUnsupported("several boundary slots of one box")
        self.counts = {n: fam.params[n] for n in f.counts}
        self.words = [Words.of(f.range_of(h)) for h in f.homes]
        self.dims: list[int] = []
        self.phase: list[int] = []
        for i in range(len(f.nodes)):
            self.node(i)
        self.legs = {ref: self.leg(ref) for ref in f.ports}
        self.joins = [(Words.of(x.range), [self.end(*e) for e in x.ends]) for x in fam.links]
        self.slots = {
            kind: [
                (i, Words.of(x.range), self.end(*x.ends[0]))
                for i, x in enumerate(fam.items)
                if x.kind == kind
            ]
            for kind in ("outputs", "inputs")
        }
        self.places: dict[PortRef, tuple[str, int, Words, End]] = {}
        for i, (words, ends) in enumerate(self.joins):
            for end, way in zip(ends, ("fst", "snd"), strict=True):
                self.put(way, i, words, end)
        for kind, way in (("outputs", "out"), ("inputs", "inp")):
            for i, (_, words, end) in enumerate(self.slots[kind]):
                self.put(way, i, words, end)
        if self.places.keys() != self.legs.keys():
            raise NetUnsupported("a leg without a wire")
        self.back = {
            ref: (way, i, end.back(words.names))
            for ref, (way, i, words, end) in self.places.items()
        }

    # -- the parts -------------------------------------------------------------------------------

    def node(self, i: int) -> None:
        """The dimension and the phase of node ``i`` as indices of the tables."""
        node, alt = self.fam.family.nodes[i][1], self.fam.nodes[i]
        if node.generator_type not in KINDS:
            raise NetUnsupported(f"a box around {node.generator_type.name}")
        out, dim = self.w.printer(self.fam, alt), own_dim(node)
        if any(p.dim != dim for p in (*node.inputs, *node.outputs)):
            raise NetUnsupported("a node with legs of several dimensions")
        self.dims.append(self.tables.dim(out.sym.render(dim.to_sympy(), "ℕ", "ℕ")))
        pv = node.phase
        if pv is None or pv.is_zero:
            self.phase.append(0)
            return
        if pv.is_weighted:
            raise NetUnsupported("a weighted spider in a box")
        self.tables.phases.append((len(alt.names), out.phase_body(pv)))
        self.phase.append(len(self.tables.phases))

    def leg(self, ref: PortRef) -> Leg:
        """The legs of a port."""
        f = self.fam.family
        start = num(0)
        for i in range(ref.index):
            start = start + self.leg(PortRef(ref.node_id, ref.direction, i)).size
        home = self.words[int(ref.node_id)].names
        rng = f.ports[ref]
        extra = [str(v.name) for v in rng.vars[len(home) :]]
        if tuple(str(v.name) for v in rng.vars[: len(home)]) != home:
            raise NetUnsupported("a leg with other index names than its node")
        if not extra:
            return Leg(ref, home, None, start, num(0), num(1))
        parts = conjuncts(rng.guard)
        low, high = _limits(extra[0], parts)
        around = {*conjuncts(f.range_of(f.homes[int(ref.node_id)]).guard)}
        want = around | {at_most(x, var(extra[0])) for x in low}
        want |= {below(var(extra[0]), x) for x in high}
        if len(extra) > 1 or len(low) != 1 or len(high) != 1 or not set(parts) <= want:
            raise NetUnsupported("a leg over two indices of its own")
        return Leg(ref, home, extra[0], start, low[0], high[0] - low[0])

    def end(self, ref: PortRef, terms: Sequence[object]) -> End:
        found = tuple(t for t in terms if isinstance(t, Lin))
        if len(found) != len(terms):
            raise NetUnsupported("a word index")
        return End(self.legs[ref], found)

    def put(self, way: str, i: int, words: Words, end: End) -> None:
        if end.port.ref in self.places:
            raise NetUnsupported("a leg at the ends of two wires")
        self.places[end.port.ref] = way, i, words, end

    def side(self, node: int, out: bool) -> list[Leg]:
        """The ports of one side of a node, in order."""
        way = Direction.OUTPUT if out else Direction.INPUT
        found = [x for r, x in self.legs.items() if int(r.node_id) == node and r.direction is way]
        return sorted(found, key=lambda x: x.ref.index)

    def listed(self, node: int, out: bool, names: Names) -> str:
        """The dimension indices of the legs of one side."""
        dim, parts, single = str(self.dims[node]), list[str](), list[str]()
        for x in self.side(node, out):
            if x.extra is None:
                single.append(dim)
                continue
            parts += [_list(single)] if single else []
            single = []
            parts.append(f"List.replicate {term(x.size, names)} {dim}")
        parts += [_list(single)] if single or not parts else []
        return " ++ ".join(parts)

    # -- the diagram -----------------------------------------------------------------------------

    @property
    def args(self) -> str:
        """The counts as arguments."""
        return "".join(f" {x}" for x in self.counts.values())

    @property
    def head(self) -> str:
        """The counts as parameters."""
        return f" ({' '.join(self.counts.values())} : ℕ)" if self.counts else ""

    def phase_index(self, i: int, names: Names) -> str:
        """The phase index of a copy of node ``i``."""
        if not self.phase[i]:
            return "0"
        digits = [names[n] for n in self.words[i].names]
        packed = digits.pop() if digits else "0"
        while digits:
            packed = f"Nat.pair ({digits.pop()}) ({packed})"
        return f"Nat.pair {self.phase[i]} ({packed})"

    def shown(self, ref: PortRef) -> str:
        way = "out" if ref.direction is Direction.OUTPUT else "in"
        return f"{self.fam.family.nodes[int(ref.node_id)][0]}.{way}{ref.index}"

    def declared(self) -> str:
        """The ``IDiagram``."""
        params = self.counts
        nodes, wires = [], []
        for i, (name, node) in enumerate(self.fam.family.nodes):
            at = {**params, **self.words[i].at()}
            nodes.append(
                f'⟨"{name}", fun _ => {self.words[i].text(params)}, '
                f".{KINDS[node.generator_type]}, fun _ c => {self.dims[i]}, "
                f"fun _ c => {self.phase_index(i, at)}, fun _ c => {self.listed(i, True, at)}, "
                f"fun _ c => {self.listed(i, False, at)}⟩"
            )
        for words, ends in self.joins:
            at = {**params, **words.at()}
            name = " - ".join(self.shown(e.port.ref) for e in ends)
            texts = ", ".join(f"fun _ c => {e.text(at)}" for e in ends)
            wires.append(f'⟨"{name}", fun _ => {words.text(params)}, {texts}⟩')

        def slots(kind: str) -> list[str]:
            return [
                f'⟨"{self.shown(e.port.ref)}", fun _ => {words.text(params)}, '
                f"fun _ c => {e.text({**params, **words.at()})}⟩"
                for _, words, e in self.slots[kind]
            ]

        def block(items: Sequence[str]) -> str:
            return "[" + ",\n     ".join(items) + "]"

        return (
            f"def {self.name}{self.head} : IDiagram :=\n"
            f"  {{ nodes :=\n    {block(nodes)},\n    wires :=\n    {block(wires)},\n"
            f"    outs :=\n    {block(slots('outputs'))},\n"
            f"    ins :=\n    {block(slots('inputs'))} }}"
        )

    # -- tables over the places of the legs ------------------------------------------------------

    def label(self, x: Leg, names: Names) -> str:
        """The port of ``x`` at the place ``POS`` of its side."""
        terms = [subst(var(n), x.value()) for n in x.names]
        return f"({list(self.legs).index(x.ref)}, {_list([term(t, names) for t in terms])}, [])"

    def spot(self, x: Leg, names: Names) -> str:
        """The place of ``x`` in the wires and slots."""
        way, i, terms = self.back[x.ref]
        return f".{way} {i} {_list([term(subst(t, x.value()), names) for t in terms])}"

    def table(self, stem: str, kind: str, entry: Callable[[Leg, Names], str], rest: str) -> str:
        """A function of the legs, by node, side and place."""
        rows = ""
        for i in range(len(self.words)):
            names = {n: f"e.copy.getD {k} 0" for k, n in enumerate(self.words[i].names)}
            names |= {**self.counts, POS: "e.pos"}
            for out in (True, False):
                legs = self.side(i, out)
                if not legs:
                    continue
                text = entry(legs[-1], names)
                for x in reversed(legs[:-1]):
                    stop = term(x.start + x.size, names)
                    text = f"if e.pos < {stop} then {entry(x, names)} else {text}"
                rows += f"\n  | {i}, {'true' if out else 'false'} => {text}"
        return (
            f"def {stem}{self.name}{self.head} (e : IEnd) : {kind} :=\n"
            f"  match e.node, e.out with{rows}\n  | _, _ => {rest}"
        )

    def through(self, x: Leg, names: Names, last: str) -> str:
        """The proof that a :meth:`table` has the entry of ``x`` at the leg that ``names`` gives,
        ``last`` proving the equation of the entries."""
        legs = self.side(int(x.ref.node_id), x.ref.direction is Direction.OUTPUT)
        out = last
        for k in reversed(range(legs.index(x) + 1)):
            if k == len(legs) - 1:
                continue
            stop = f"{names[POS]} < {term(legs[k].start + legs[k].size, names)}"
            if legs[k] == x:
                out = f"Eq.trans (if_pos (by show {stop}; omega)) ({out})"
            else:
                out = f"Eq.trans (if_neg (by show ¬ ({stop}); omega)) ({out})"
        return out

    # -- proofs about one leg --------------------------------------------------------------------

    def names_at(self, end: End, names: Names) -> dict[str, str]:
        """The digits of the copy and the place of ``end``."""
        out = {**self.counts, POS: f"({term(end.place, names)})"}
        for n, t in zip(end.port.home, end.copy, strict=True):
            out[n] = f"({term(t, names)})"
        return out

    def in_side(self, end: End, names: Names) -> str:
        """The place of ``end`` is below the number of legs."""
        at, ref = self.names_at(end, names), end.port.ref
        text = self.listed(int(ref.node_id), ref.direction is Direction.OUTPUT, at)
        return f"(by show {at[POS]} < ({text}).length; glen)"

    def is_leg(self, end: End, names: Names) -> str:
        """``Leg`` of ``end``."""
        words = self.words[int(end.port.ref.node_id)]
        member = words.member([term(t, names) for t in end.copy])
        return f"⟨_, rfl, {member}, {self.in_side(end, names)}⟩"

    def dim_of(self, end: End, names: Names) -> str:
        """The dimension index of ``end``."""
        at, ref = self.names_at(end, names), end.port.ref
        node, out = int(ref.node_id), ref.direction is Direction.OUTPUT
        return (
            f"(legDim_all (X := {self.name}{self.args}) (n := 0) (e := {end.text(names)}) "
            f"(a := {self.dims[node]}) rfl (by intro y hy; "
            f"change y ∈ ({self.listed(node, out, at)} : List ℕ) at hy; gside) "
            f"{self.in_side(end, names)})"
        )

    def at_place(self, end: End, names: Names, words: Words) -> str:
        """The place of ``end`` is its wire or slot, at the word of ``words``."""
        at = self.names_at(end, names)
        way, i, terms = self.back[end.port.ref]
        here = _list([term(subst(t, end.port.value()), at) for t in terms])
        there = _list([names[n] for n in words.names])
        last = f"congrArg (Place.{way} {i}) (by show ({here} : List ℕ) = {there}; gword)"
        return self.through(end.port, at, last)

    def same_leg(self, a: str, b: str) -> str:
        """Two legs of one side, as written by :meth:`End.text`, are equal."""
        one, two = (re.fullmatch(r"⟨\d+, (\[.*?\]), (?:true|false), (.*)⟩", x) for x in (a, b))
        assert one is not None and two is not None
        return (
            f"(iend_congr (by show ({one[1]} : List ℕ) = {two[1]}; gword) "
            f"(by show ({one[2]} : ℕ) = {two[2]}; omega))"
        )

    # -- the diagram is good ---------------------------------------------------------------------

    def every_leg(self, one: Callable[[Leg, dict[str, str], str], str]) -> str:
        """``legs_by`` with the proof ``one`` for each port, over the digits of the copy and ``k``,
        its third argument the text of the leg."""
        rows = []
        for i, words in enumerate(self.words):
            names = {**self.counts, **words.own(), POS: "k"}
            text = f"(by\n      intro c hc\n      obtain {words.opened()} := {words.lemma}.1 hc\n"
            text += "      refine ⟨fun k hk => ?_, fun k hk => ?_⟩\n"
            for out in (True, False):
                legs = self.side(i, out)
                if not legs:
                    text += "      · exact absurd hk (Nat.not_lt_zero k)\n"
                    continue
                total = term(legs[-1].start + legs[-1].size, names)
                text += (
                    f"      · replace hk : k < {total} := lt_of_lt_of_eq hk "
                    f"(by show ({self.listed(i, out, names)}).length = {total}; glen)\n"
                )
                ways = [
                    f"{term(x.start, names)} ≤ k ∧ k < {term(x.start + x.size, names)}"
                    for x in legs
                ]
                here = f"⟨{i}, {_list(list(words.own().values()))}, {str(out).lower()}, k⟩"
                pattern = " | ".join("hq" for _ in ways)
                text += f"        rcases (by omega : {' ∨ '.join(ways)}) with {pattern}\n"
                for x in legs:
                    text += f"        · exact {one(x, names, here)}\n"
            rows.append(text.rstrip("\n") + ")")
        return f"legs_by ({_each(rows)})"

    def placed(self, x: Leg, names: Names, here: str) -> str:
        """The leg ``here`` is the one at its place."""
        way, i, words, end = self.places[x.ref]
        terms = self.back[x.ref][2]
        found = [f"({term(subst(t, x.value()), names)})" for t in terms]
        at = {**self.counts, **dict(zip(words.names, found, strict=True))}
        last = f"congrArg (Place.{way} {i}) (by show ({self.word_of(x, names)} : List ℕ) = "
        last += f"{_list(found)}; gword)"
        return (
            f"at_{way} ({self.through(x, names, last)}) rfl {words.member(found)} "
            f"{self.same_leg(end.text(at), here)}"
        )

    def word_of(self, x: Leg, names: Names) -> str:
        """The word of the wire or slot of ``x``."""
        return self.spot(x, names).split(" ", 2)[2]

    def good(self, binders: str) -> str:
        """The theorem that every leg has one place."""

        def ends(words: Words, one: Callable[[dict[str, str]], str]) -> str:
            names = {**self.counts, **words.own()}
            return (
                f"(by\n      intro c hc\n      obtain {words.opened()} := {words.lemma}.1 hc\n"
                f"      exact {one(names)})"
            )

        def slot(words: Words, end: End) -> str:
            return ends(words, lambda q: f"⟨{self.is_leg(end, q)}, {self.at_place(end, q, words)}⟩")

        def wire(words: Words, both: Sequence[End]) -> str:
            def text(q: dict[str, str]) -> str:
                a, b = (f"⟨{self.is_leg(e, q)}, {self.at_place(e, q, words)}⟩" for e in both)
                x, y = (self.dim_of(e, q) for e in both)
                return f"⟨{a}, {b}, Eq.trans {x} (Eq.symm {y})⟩"

            return ends(words, text)

        def once(words: Sequence[Words]) -> str:
            return _each([f"({w.once})" for w in words])

        kinds = [KINDS[n.generator_type] for _, n in self.fam.family.nodes]
        fits = {"Z": "trivial", "X": "trivial", "W": "rfl"}
        outs, ins = self.slots["outputs"], self.slots["inputs"]
        parts = [
            once(self.words),
            once([w for _, w, _ in outs]),
            once([w for _, w, _ in ins]),
            once([w for w, _ in self.joins]),
            _each([slot(w, e) for _, w, e in outs]),
            _each([slot(w, e) for _, w, e in ins]),
            _each([wire(w, e) for w, e in self.joins]),
            self.every_leg(self.placed),
            _each([f"(fun _ _ => {fits.get(k, '⟨rfl, rfl⟩')})" for k in kinds]),
        ]
        body = "".join(f"\n  · exact {p}" for p in parts)
        return (
            f"theorem good{self.name} {binders} : ({self.name}{self.args}).Good 0 := by\n"
            f"  refine Good.of_places (loc{self.name}{self.args}){' ?_' * len(parts)}{body}"
        )

    # -- the family is the diagram ---------------------------------------------------------------

    def port_end(self, ref: PortRef) -> tuple[End, dict[str, str]]:
        """The leg of a port over the indices of its family."""
        x = self.legs[ref]
        names = {**self.counts, **{n: f"v{i}" for i, n in enumerate(x.names)}}
        return End(x, tuple(var(n) for n in x.names)), names

    def leg_table(self) -> str:
        """The leg of each port."""
        rows = ""
        for i, ref in enumerate(self.legs):
            end, names = self.port_end(ref)
            rows += f"\n  | ({i}, {_list([names[n] for n in end.port.names])}, []) => "
            rows += end.text(names)
        return (
            f"def leg{self.name}{self.head} (p : Lab) : IEnd :=\n"
            f"  match p with{rows}\n  | _ => ⟨0, [], true, 0⟩"
        )

    def num_table(self) -> str:
        """The slot family of each boundary template."""
        order = [i for kind in ("outputs", "inputs") for i, _, _ in self.slots[kind]]
        rows = "".join(f" | {j} => {i}" for j, i in enumerate(order))
        return f"def num{self.name} (j : ℕ) : ℕ :=\n  match j with{rows} | _ => 0"

    def reads(self, binders: str, args: str) -> str:
        """The theorem that the family is the diagram."""
        fam, refs = self.fam, list(self.legs)
        env = f"(Env0 {args})"

        def over(alts: Sequence[object], on: str, one: Callable[[int], str]) -> str:
            if not alts:
                return "exact fun _ h => h.elim"
            rows = "".join(f"\n    · exact {one(i)}" for i in range(len(alts)))
            return f"rintro {on} {_cases(alts)}{rows}"  # type: ignore[arg-type]

        def port(i: int) -> str:
            end, q = self.port_end(refs[i])
            dim = f"congrArg {env}.dimv {self.dim_of(end, q)}"
            return f"⟨{self.is_leg(end, q)}, {dim}, rfl, rfl⟩"

        def inverse(i: int) -> str:
            end, q = self.port_end(refs[i])
            at = self.names_at(end, q)
            there = _list([q[n] for n in end.port.names])
            here = self.label(end.port, at)
            last = (
                f"congrArg (fun l => (({i}, l, []) : Lab)) (by show ({here[here.index('[') : -5]}"
            )
            last += f" : List ℕ) = {there}; gword)"
            return self.through(end.port, at, last)

        def onto(x: Leg, names: dict[str, str], here: str) -> str:
            i = refs.index(x.ref)
            terms = [f"({term(subst(var(n), x.value()), names)})" for n in x.names]
            q = {**self.counts, **dict(zip(x.names, terms, strict=True))}
            text = self.port_end(x.ref)[0].text(q)
            own = _pick(i, len(refs), "⟨" + ", ".join([*terms, "rfl", "by gd"]) + "⟩")
            return f"⟨({i}, {_list(terms)}, []), {own}, {self.same_leg(text, here)}⟩"

        def ends(j: int, q: dict[str, str]) -> list[tuple[str, str, str]]:
            out = []
            for e in self.joins[j][1]:
                terms = [term(t, q) for t in e.terms]
                at = {
                    **self.counts,
                    **{n: f"({t})" for n, t in zip(e.port.names, terms, strict=True)},
                }
                label = f"({refs.index(e.port.ref)}, {_list(terms)}, [])"
                out.append((label, self.port_end(e.port.ref)[0].text(at), e.text(q)))
            return out

        def link(j: int) -> str:
            words = self.joins[j][0]
            q = {**self.counts, **words.own()}
            same = ", ".join(self.same_leg(b, a) for _, a, b in ends(j, q))
            digits = [q[n] for n in words.names]
            return (
                f"⟨_, List.mem_of_getElem? (i := {j}) rfl, {_list(digits)}, "
                f"{words.member(digits)}, {same}⟩"
            )

        def opened(words: Words, body: str) -> str:
            return (
                f"(by\n      intro c hc\n      obtain {words.opened()} := {words.lemma}.1 hc\n"
                f"      exact {body})"
            )

        def link_back(j: int) -> str:
            words = self.joins[j][0]
            q = {**self.counts, **words.own()}
            found = ends(j, q)
            same = ", ".join(self.same_leg(a, b) for _, a, b in found)
            own = "⟨" + ", ".join([*(q[n] for n in words.names), "rfl", "by gd"]) + "⟩"
            pair = ", ".join(x for x, _, _ in found)
            return opened(words, f"⟨({pair}), {_pick(j, len(self.joins), own)}, {same}⟩")

        order = [(i, w, e) for kind in ("outputs", "inputs") for i, w, e in self.slots[kind]]

        def slot(i: int, words: Words, e: End) -> str:
            q = {**self.counts, **words.own()}
            own = "⟨" + ", ".join([*(q[n] for n in words.names), "rfl", "by gd"]) + "⟩"
            at = {**self.counts}
            at |= {n: f"({term(t, q)})" for n, t in zip(e.port.names, e.terms, strict=True)}
            a = self.port_end(e.port.ref)[0].text(at)
            body = f"⟨{_pick(i, len(order), own)}, {self.same_leg(a, e.text(q))}⟩"
            return opened(words, body)

        def slot_back(i: int) -> str:
            j = [k for k, _, _ in order].index(i)
            words = order[j][1]
            member = words.member([f"v{k}" for k in range(len(words.names))])
            return f"mem_slotL (num := num{self.name}) {j} rfl {member}"

        def copy(i: int) -> str:
            words = self.words[i]
            digits = list(words.own().values())
            here = f"⟨_, {i}, rfl, {_list(digits)}, {words.member(digits)}, rfl⟩"
            kind = KINDS[fam.family.nodes[i][1].generator_type]
            if kind not in "ZX":
                return f"⟨{here}, rfl⟩"
            tag, dim = self.phase[i], self.tables.dims[self.dims[i]]
            index = self.phase_index(i, words.own())
            same = f"phase{tag} {args}" + "".join(f" {v}" for v in digits if tag)
            body = "0"
            if tag:
                body = self.w.printer(fam, fam.nodes[i]).phase_body(
                    fam.family.nodes[i][1].phase  # type: ignore[arg-type]
                )
            return (
                f"⟨{here}, by\n        show NK.{kind} ({dim}) "
                f"(fun k => ex ({env}.phase ({index}) k)) =\n"
                f"          NK.{kind} ({dim}) (fun k => ex ({body}))\n"
                f"        exact congrArg (NK.{kind} _) (funext fun k => congrArg ex "
                f"(congrFun ({same}) k))⟩"
            )

        def copy_back(i: int) -> str:
            words = self.words[i]
            own = "⟨" + ", ".join([*words.own().values(), "rfl", "by gd"]) + "⟩"
            return opened(words, _pick(i, len(self.words), own))

        parts = [
            over(fam.ports, "p", port),
            f"refine inj_of (port{self.name}{self.args}) ?_\n    " + over(fam.ports, "p", inverse),
            f"exact {self.every_leg(onto)}",
            over(fam.joins, "k", link),
            f"exact {_each([link_back(j) for j in range(len(self.joins))])}",
            f"exact {_each([slot(*x) for x in order])}",
            over(fam.slots, "b", slot_back),
            over(fam.nodes, "x", copy),
            f"exact {_each([copy_back(i) for i in range(len(self.words))])}",
        ]
        body = "".join(f"\n  · {p}" for p in parts)
        return (
            f"theorem reads{self.name} {binders} :\n"
            f"    ({self.name}{self.args}).Reads 0 {env} ({fam.name} {args} hp) "
            f"(leg{self.name}{self.args}) num{self.name} := by\n"
            f"  constructor{body}"
        )


def _each(proofs: Sequence[str]) -> str:
    """The proof of a statement about each member of a list."""
    out = "fun _ h => absurd h List.not_mem_nil"
    for p in reversed(proofs):
        out = f"List.forall_mem_cons.2 ⟨{p}, {out}⟩"
    return out


def _env(params: str, args: str, tables: Tables) -> list[str]:
    """The environment of both sides and what it has at each phase index."""
    names = [f"ph{i + 1}" for i in range(len(tables.phases))]
    out, rows = [], ""
    lemmas = [
        f"theorem phase0 {params} : (Env0 {args}).phase 0 = fun _ => 0 := by\n  "
        + "funext k; simp [Env0]"
    ]
    for i, (arity, body) in enumerate(tables.phases, 1):
        digits = [f"v{k}" for k in range(arity)]
        binder = f" ({' '.join(digits)} : ℕ)" if digits else ""
        out.append(f"noncomputable def {names[i - 1]} {params}{binder} : ℕ → ℝ := fun k => {body}")
        reads, at = [], "i.unpair.2"
        for k in range(arity):
            reads.append(at if k == arity - 1 else f"{at}.unpair.1")
            at += ".unpair.2"
        rows += f" | {i} => {names[i - 1]} {args}" + "".join(f" ({x})" for x in reads)
        packed = digits[-1] if digits else "0"
        for v in reversed(digits[:-1]):
            packed = f"Nat.pair {v} ({packed})"
        lemmas.append(
            f"theorem phase{i} {params}{binder} :\n"
            f"    (Env0 {args}).phase (Nat.pair {i} ({packed})) = "
            f"{names[i - 1]} {args}{''.join(f' {v}' for v in digits)} := by\n"
            "  funext k; simp only [Env0, Nat.unpair_pair]"
        )
    dims = "".join(f" | {i} => {x}" for i, x in enumerate(tables.dims))
    out.append(
        f"noncomputable def Env0 {params} : Env :=\n"
        f"  {{ dimv := fun i => match i with{dims} | _ => 1,\n"
        f"    phase := fun i => match i.unpair.1 with{rows} | _ => fun _ => 0,\n"
        "    labs := [] }"
    )
    return [*out, *lemmas]


def sides(w: FamWriter, fams: tuple[_Fam, _Fam]) -> tuple[Side, Side]:
    """Both sides over one environment; NetUnsupported for a form that is not written."""
    tables = Tables()
    if fams[0].params != fams[1].params or fams[0].family.assumed != fams[1].family.assumed:
        raise NetUnsupported("two sides with other counts or dimensions")
    left, right = Side("Lhs", fams[0], w, tables), Side("Rhs", fams[1], w, tables)
    for kind in ("outputs", "inputs"):
        one, two = (
            [(i, x.kind, x.bounds, s.dims[int(e.port.ref.node_id)]) for i, x, e in s.slots[kind]]
            for s in (left, right)
        )
        if one != two:
            raise NetUnsupported("two sides with other boundary slots")
    return left, right


def diagrams(
    w: FamWriter, pair: tuple[Side, Side], factors: tuple[str, str], proved: str, name: str
) -> list[str]:
    """The declarations up to the theorem ``name``: the expansions of ``pair`` with the scalars
    ``factors`` are equal at all counts. ``proved`` is the theorem that the values of the families
    are, a factor ``""`` left out there."""
    left, right = pair
    fam = left.fam
    binders = w.binders(fam.params, fam.family.assumed)
    params = binders[: binders.rindex("(hp : ")].rstrip()
    args = w.args(fam.params, "").rstrip()
    out = _env(params, args, left.tables)
    for s in pair:
        out += [
            s.declared(),
            s.table("loc", "Place", s.spot, ".out 0 []"),
            s.table("port", "Lab", s.label, "(0, [], [])"),
            s.leg_table(),
            s.num_table(),
            s.good(binders),
            s.reads(binders, args),
        ]
    ends = [{i: e for x in s.slots.values() for i, _, e in x} for s in pair]

    def dim(i: int) -> str:
        texts = []
        for s, own in zip(pair, ends, strict=True):
            over = [str(v.name) for v in s.fam.items[i].range.vars]
            names = dict(zip(over, fam.slots[i].binders, strict=True))
            texts.append(s.dim_of(own[i], {**s.counts, **names}))
        return f"Eq.trans {texts[0]} (Eq.symm {texts[1]})"

    rows = "".join(f"\n    · exact {dim(i)}" for i in range(len(fam.slots)))
    dims = f"rintro b {_cases(fam.slots)}{rows}" if rows else "exact fun _ h => h.elim"
    same = f"{proved} {args} hp σ"
    if not factors[0]:
        same = f"Eq.trans (one_mul _) ({same})"
    if not factors[1]:
        same = f"Eq.trans ({same}) (Eq.symm (one_mul _))"
    one, two = (x or "1" for x in factors)
    out.append(
        "/-- The two diagrams with their scalars are the same tensor at every count. -/\n"
        f"theorem {name} {binders} :\n"
        f"    DEqual (Env0 {args}) ({one}) (({left.name}{left.args}).expand 0)\n"
        f"      ({two}) (({right.name}{right.args}).expand 0) := by\n"
        f"  refine reads_equal (goodLhs {args} hp) (goodRhs {args} hp) (readsLhs {args} hp)\n"
        f"    (readsRhs {args} hp) rfl ?_ (fun σ => {same})\n  · {dims}"
    )
    return out


# -- the templates against the engine ------------------------------------------------------------

COUNTS = range(4)
"""The values of each count at which the copies are compared."""
_NODE = re.compile(
    r'⟨"([^"]*)", fun _ => (.*?), \.(\w+), fun _ c => (.*?), fun _ c => (.*?), '
    r"fun _ c => (.*?), fun _ c => (.*?)⟩"
)
_LEG = r"fun _ c => ⟨(\d+), \[(.*?)\], (true|false), (.*?)⟩"
_WIRE = re.compile(rf'⟨"[^"]*", fun _ => (.*?), {_LEG}, {_LEG}⟩')
_SLOT = re.compile(rf'⟨"[^"]*", fun _ => (.*?), {_LEG}⟩')


_SIGNS: dict[type, Callable[..., object]] = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
}


def _number(text: str, at: Mapping[str, int], word: Sequence[int]) -> object:
    """A list or number of a template at a word."""
    plain = re.sub(r"c\.getD (\d) 0", lambda m: f"({word[int(m[1])]})", text)
    plain = re.sub(r"\bp_\w+'*", lambda m: f"({at[m[0]]})", plain)
    plain = re.sub(
        r"List\.replicate ([\d\s()+*-]*?) (\d+)(?=$| \+\+)", r"[\2] * (\1)", plain
    ).replace("++", "+")

    def value(x: ast.expr) -> object:
        if isinstance(x, ast.Constant) and isinstance(x.value, int):
            return x.value
        if isinstance(x, ast.List):
            return [value(y) for y in x.elts]
        if isinstance(x, ast.BinOp) and type(x.op) in _SIGNS:
            return _SIGNS[type(x.op)](value(x.left), value(x.right))
        raise NetUnsupported(f"unread text in a template: {text}")

    try:
        return value(ast.parse(plain.strip(), mode="eval").body)
    except SyntaxError as exc:
        raise NetUnsupported(f"unread text in a template: {text}") from exc


def _index_words(text: str, at: Mapping[str, int]) -> list[tuple[int, ...]]:
    """The words of ``cells`` or ``pairsTo``."""
    kind, rest = text.split(" ", 1)
    found = _number(rest, at, ())
    if kind == "pairsTo" and isinstance(found, int):
        return [(j, k) for j in range(found) for k in range(j + 1, found)]
    if kind != "cells" or not isinstance(found, list):
        raise NetUnsupported(f"unread text in a template: {text}")
    return list(product(*map(range, found)))


def copies(side: Side, at: Mapping[str, int]) -> Diagram:
    """The copies that the Lean text of ``side`` lists at the counts ``at``, a phase read by its
    index from the node of the family it is written from."""
    text = re.sub(r"\s+", " ", side.declared())
    m = re.search(r"nodes := (.*), wires := (.*), outs := (.*), ins := (.*) \}$", text)
    assert m is not None
    values = {side.counts[n]: v for n, v in at.items()}
    out, made = Diagram(), dict[tuple[int, tuple[int, ...]], NodeId]()
    f = side.fam.family
    rows = _NODE.findall(m[1])
    if len(rows) != len(f.nodes):
        raise NetUnsupported("the templates of the nodes are not read back")
    for t, (_, words, kind, dim, phase, outs, ins) in enumerate(rows):
        node = f.nodes[t][1]
        if kind != KINDS[node.generator_type] or int(dim) != side.dims[t]:
            raise NetUnsupported("the templates of the nodes are not read back")
        width = own_dim(node)
        for word in _index_words(words, values):
            index = {n: v for n, v in zip(side.words[t].names, word, strict=True)}
            wanted = side.phase_index(t, {n: str(v) for n, v in index.items()})
            read = phase
            for k, v in enumerate(word):
                read = read.replace(f"c.getD {k} 0", str(v))
            if read != wanted:
                raise NetUnsupported("a phase index is not read back")
            legs = [_number(x, values, word) for x in (ins, outs)]
            if any(not isinstance(x, list) or set(x) - {side.dims[t]} for x in legs):
                raise NetUnsupported("the legs of a template are not read back")
            whole = _node_at(node, {**at, **index})
            size = whole.phase.dim if whole.phase else width
            enter, leave = ([size] * len(x) for x in legs if isinstance(x, list))
            made[t, word] = out.add_node(whole.generator_type, enter, leave, whole.phase)

    def ref(row: Sequence[str], word: Sequence[int]) -> PortRef:
        copy = _number(f"[{row[1]}]", values, word)
        way = Direction.OUTPUT if row[2] == "true" else Direction.INPUT
        place = _number(row[3], values, word)
        assert isinstance(copy, list) and isinstance(place, int)
        return PortRef(made[int(row[0]), tuple(copy)], way, place)

    for row in _WIRE.findall(m[2]):
        for word in _index_words(row[0], values):
            out.add_wire(ref(row[1:5], word), ref(row[5:], word))
    for text_, put in ((m[3], out.set_boundary_outputs), (m[4], out.set_boundary_inputs)):
        put(
            [
                ref(row[1:], word)
                for row in _SLOT.findall(text_)
                for word in _index_words(row[0], values)
            ]
        )
    return out


def checked(side: Side, d: Diagram, ranges: Diagram) -> None:
    """NetUnsupported unless the copies in the Lean text and the scalar of ``ranges``, the form of
    ``d`` over ranges, are the engine's expansion of ``d`` at each choice of :data:`COUNTS`."""
    names = sorted(free_mult_symbols(d))
    if names != sorted(side.counts):
        raise NetUnsupported("the templates have other counts than the diagram")
    for at in product(COUNTS, repeat=len(names)):
        values = dict(zip(names, at, strict=True))
        try:
            whole, now = _expanded(d, values), copies(side, values)
            now.set_scalar(ranges.substitute(values).scalar)
        except (ScalarError, PhaseError) as exc:
            raise NetUnsupported(f"a scalar or a phase has no value at {names} = {at}") from exc
        except BangBoxDomainError as exc:
            raise NetUnsupported(f"no expansion at {names} = {at}: {exc}") from exc
        if whole.scalar != now.scalar or not isomorphic(whole, now, symmetric_legs=True):
            raise NetUnsupported(f"the copies at {names} = {at} are not the engine's expansion")


def _expanded(d: Diagram, values: Mapping[str, int]) -> Diagram:
    """``d`` with its boxes expanded at these counts."""
    for n, k in values.items():
        if n in free_mult_symbols(d):
            d = instantiate_symbol(d, n, k)
        d = substitute_count(d, n, k)
    return d.copy()


__all__ = ["Side", "checked", "diagrams", "sides"]
