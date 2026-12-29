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

"""Bang boxes read as index ranges.

:func:`as_ranges`: a box of ``N`` copies is the range ``0 <= j < N``, a pair box the range
``0 <= j < k < N`` over its box, a repeated port a range of legs; scalars are kept
apart. :func:`export_ranges` is the Lean proof of two such diagrams.
"""

from __future__ import annotations

import itertools
import re
from dataclasses import replace
from typing import Literal

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, Mult, free_mult_symbols
from archytaszx.diagram.general import Box, Family, GeneralDiagram, general_issues, port_text
from archytaszx.diagram.graph import BangBoxId, Diagram, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.ranges import Cond, Lin, at_most, below, both, num, show, subst, var


def _linear(mult: Mult) -> Lin:
    """A multiplicity as a sum of counts."""
    out = num(0)
    for term in sp.Add.make_args(sp.expand(mult.to_sympy())):
        c, x = term.as_coeff_Mul()
        if c < 0:
            raise PathSumUnsupported("a multiplicity can be negative")
        if x.is_Symbol:
            out = out + var(str(x)) * int(c)
        elif x == 1:
            out = out + num(int(c))
        else:
            raise PathSumUnsupported("a multiplicity is no sum of counts")
    return out


def _dims(node: Node) -> set[str]:
    """The dimension symbols of a node's legs."""
    return {x for p in (*node.inputs, *node.outputs) for x in p.dim.free_symbols}


def _within(name: str, low: Lin, high: Lin) -> Cond:
    """``low <= name < high``."""
    return both(at_most(low, var(name)), below(var(name), high))


class _Reader:
    """The boxes of one diagram as ranges."""

    def __init__(self, d: Diagram) -> None:
        self.d = d
        self.ids = {n: NodeId(i) for i, n in enumerate(sorted(d.nodes))}
        used = {str(b.index) for b in d.bang_boxes.values()} | free_mult_symbols(d)
        used |= {str(b.pair_index) for b in d.bang_boxes.values()}
        for node in d.nodes.values():
            used |= {x for p in (*node.inputs, *node.outputs) for x in p.dim.free_symbols}
            used |= set() if node.phase is None else node.phase.free_symbols
        self.fresh = (n for i in itertools.count() if (n := f"i{i}") not in used)
        self.boxes: list[Box] = []
        self.of: dict[BangBoxId, int] = {}
        self.homes: dict[NodeId, int] = {}
        self.legs: dict[PortRef, int] = {}
        self.pairs: set[int] = set()
        self.right: dict[PortRef, int] = {}
        self.wires: list[Wires[PortRef]] = []
        for bid, box in sorted(d.bang_boxes.items(), key=lambda x: x[1].pair_of is not None):
            self.add(bid, box)
        self.names: dict[NodeId, str] = {}
        for i in self.ids:
            stem = f"{d.nodes[i].generator_type.name.lower()}{self.homes.get(i, '')}"
            taken = sum(x.split("_")[0] == stem for x in self.names.values())
            self.names[i] = f"{stem}_{taken}"

    def ref(self, p: PortRef) -> PortRef:
        """The port in the range form."""
        return PortRef(self.ids[p.node_id], p.direction, p.index)

    def ports_of(self, p: PortRef) -> Range:
        """The range of a port."""
        at = self.legs.get(p, self.homes.get(p.node_id))
        return Range() if at is None else self.boxes[at].range

    def put(self, rng: Range, parent: int | None = None) -> int:
        """A new range and its place."""
        self.boxes.append(Box(f"R{len(self.boxes)}", rng, parent))
        return len(self.boxes) - 1

    def add(self, bid: BangBoxId, box: BangBox) -> None:
        """The range of one box and of the legs it repeats."""
        if box.parent is not None or box.links or box.cyclic or box.sheets or box.tree:
            raise PathSumUnsupported("a nested, linked, doubled or tree box is not read as a range")
        if box.align is not None or box.feed is not None or box.level or box.position:
            raise PathSumUnsupported("an aligned or fed box is not read as a range")
        if any(n in self.homes for n in box.node_scope):
            raise PathSumUnsupported("a node lies in two boxes")
        counts = {x for b in self.d.bang_boxes.values() for x in b.multiplicity.free_symbols}
        if {str(box.index), str(box.pair_index)} & counts:
            raise PathSumUnsupported("a box index has the name of a count")
        if box.pair_of is not None:
            self.pair(bid, box, box.pair_of)
            return
        j, count = box.index or next(self.fresh), _linear(box.multiplicity)
        rng = Range((var(j),), _within(j, num(0), count))
        self.of[bid] = self.put(rng)
        self.homes |= dict.fromkeys(box.node_scope, self.of[bid])
        for p in box.port_scope:
            self.grow(p, self.of[bid])

    def grow(self, p: PortRef, at: int) -> None:
        """One leg at ``p`` per copy of the range ``at``."""
        if p in self.legs or p.node_id in self.homes:
            raise PathSumUnsupported("a leg is repeated by two boxes")
        self.legs[p] = at

    def pair(self, bid: BangBoxId, box: BangBox, of: BangBoxId) -> None:
        """A pair box: its range, and a leg per partner at the ports it joins."""
        base = self.d.bang_boxes[of]
        if of not in self.of or box.port_scope or not box.pair_index:
            raise PathSumUnsupported("a pair box over no plain box is not read as a range")
        names, count = self.boxes[self.of[of]].range.names, _linear(base.multiplicity)
        if len(names) != 1:
            raise PathSumUnsupported("a pair box over a range with several indices")
        j = names[0]
        k, i = box.pair_index, next(self.fresh)
        first, upper = _within(j, num(0), count), _within(k, var(j) + 1, count)
        self.of[bid] = self.put(Range((var(j), var(k)), both(at_most(num(0), var(j)), upper)))
        self.pairs.add(self.of[bid])
        self.right |= dict.fromkeys(box.right_ports, self.of[bid])
        self.homes |= dict.fromkeys(box.node_scope, self.of[bid])
        for refs, name, cond in (
            (box.left_ports, k, upper),
            (box.right_ports, i, _within(i, num(0), var(j))),
        ):
            legs = Range((var(j), var(name)), both(first, cond))
            for p in sorted(refs, key=PortRef.sort_key):
                if p in self.legs or self.homes.get(p.node_id) != self.of[of]:
                    raise PathSumUnsupported("a port of a pair box lies outside its box")
                self.legs[p] = self.put(legs, self.of[of])

    def wire(self, a: PortRef, b: PortRef) -> Wires[PortRef]:
        """The copies of one wire."""
        for x, y in ((a, b), (b, a)):
            if x not in self.legs and x.node_id not in self.homes and y.node_id in self.homes:
                if y in self.legs:
                    raise PathSumUnsupported("a wire joins a repeated leg and a free one")
                self.grow(x, self.homes[y.node_id])
        own_a, own_b = self.ports_of(a), self.ports_of(b)
        text = f"link {self.shown(a)} -> {self.shown(b)}"
        if own_a.vars == own_b.vars:
            return Wires(
                "link", own_a, ((self.ref(a), own_a.vars), (self.ref(b), own_b.vars)), text
            )
        for (p, own), (q, other) in (((a, own_a), (b, own_b)), ((b, own_b), (a, own_a))):
            place = self.homes.get(p.node_id)
            if place in self.pairs and p not in self.legs and q in self.right:
                ends = {p: own.vars, q: own.vars[::-1]}
                if self.right[q] == place and len(other.vars) == 2:
                    return Wires(
                        "link", own, ((self.ref(a), ends[a]), (self.ref(b), ends[b])), text
                    )
        raise PathSumUnsupported("a wire joins two boxes")

    def shown(self, p: PortRef) -> str:
        """The name of a port."""
        return port_text(self.names[p.node_id], self.ref(p))

    def slots(self, kind: Literal["inputs", "outputs"], refs: list[PortRef]) -> None:
        """The boundary slots of one side, in order."""
        for p in refs:
            rng = self.ports_of(p)
            home = self.homes.get(p.node_id)
            if home is not None and [self.homes.get(q.node_id) for q in refs].count(home) > 1:
                raise PathSumUnsupported("a box has several boundary slots")
            self.wires.append(
                Wires(kind, rng, ((self.ref(p), rng.vars),), f"{kind} {self.shown(p)}")
            )

    def scalar(self) -> list[tuple[sp.Expr, tuple[Lin, bool]]]:
        """The copy scalars, each with the count of its box and whether it is one per pair."""
        out = []
        for box in self.d.bang_boxes.values():
            if box.copy_scalar is None:
                continue
            c = box.copy_scalar.to_sympy()
            if {str(x) for x in c.free_symbols} & {str(box.index), str(box.pair_index)}:
                raise PathSumUnsupported("a copy scalar reads its index")
            of = box if box.pair_of is None else self.d.bang_boxes[box.pair_of]
            out.append((c, (_linear(of.multiplicity), box.pair_of is not None)))
        return out

    def read(self) -> GeneralDiagram:
        """The diagram in the range form."""
        d = self.d
        for w in d.wires:
            self.wires.append(self.wire(w.a, w.b))
        self.slots("inputs", list(d.boundary_inputs))
        self.slots("outputs", list(d.boundary_outputs))
        dims = {
            x for n in d.nodes.values() for p in (*n.inputs, *n.outputs) for x in p.dim.free_symbols
        }
        family = Family(
            counts=tuple(sorted(free_mult_symbols(d))),
            dims=tuple(sorted(dims)),
            stated=(),
            nodes=tuple(
                (self.names[n], replace(d.nodes[n], id=self.ids[n])) for n in sorted(d.nodes)
            ),
            boxes=tuple(self.boxes),
            homes=tuple(self.homes.get(n) for n in sorted(d.nodes)),
            legs=tuple(
                sorted(
                    ((self.ref(p), i) for p, i in self.legs.items()), key=lambda x: x[0].sort_key()
                )
            ),
            wires=tuple(self.wires),
        )
        out = GeneralDiagram(family, Scalar.one(), {})
        if issues := general_issues(out):
            raise PathSumUnsupported(f"the boxes are not read as ranges: {issues[0]}")
        return out


def as_ranges(d: Diagram) -> GeneralDiagram:
    """``d`` without its scalars, its boxes as index ranges, its nodes named by kind and box;
    :class:`PathSumUnsupported` for a nested, linked, tree, aligned or fed box, and for a copy
    scalar that reads its index."""
    if d.parameters or d.divisors or d.family is not None:
        raise PathSumUnsupported("a diagram with given values or divisors is not read as ranges")
    return _Reader(d).read()


def _scalar_text(d: Diagram) -> str:
    """The scalar of ``d`` and its copy scalars to the number of their copies, in Lean."""
    from archytaszx.semantics.lean_scalar import Scalars, ScalarUnsupported

    def name(x: sp.Symbol) -> str:
        return f"p_{x}"

    def other(x: sp.Symbol) -> tuple[str, str]:
        raise ScalarUnsupported(f"the scalar reads {x}")

    known = set(free_mult_symbols(d)) | {x for n in d.nodes.values() for x in _dims(n)}
    sc = Scalars(name, other, lambda _: "(by omega)", nats=known)
    try:
        out = [sc.text(sc.model(d.scalar.to_sympy()))]
        for c, (count, paired) in _Reader(d).scalar():
            n = "(" + show(subst(count, {n: var(f"p_{n}") for n in known})) + ")"
            power = f"({n} * ({n} - 1) / 2)" if paired else n
            out.append(f"({sc.text(sc.model(c))}) ^ {power}")
    except ScalarUnsupported as exc:
        raise PathSumUnsupported(f"a scalar has no Lean text: {exc}") from exc
    if sc.opaques:
        raise PathSumUnsupported("a scalar has no Lean text")
    return " * ".join(f"({x})" for x in out)


_NOTE = """  The boxes of the program are read as ranges of indices: `n` copies are the indices
  0 <= j < n, the copies of a pair box the indices 0 <= j < k < n. `main` has the scalar of each
  side times its copy scalars, each to the number of its copies.
"""
_STATED = re.compile(
    r"^theorem unscaled ((?:\([^\n]*\) )+)\(σ : Lab → ℕ\) :\n    (\(F\d+ [^\n]*\)\.ev σ) = "
    r"(\(F\d+ [^\n]*\)\.ev σ) :=",
    re.MULTILINE,
)


def export_ranges(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean 4 source proving ``left = right`` over the diagrams at every count, their boxes read
    by :func:`as_ranges`; :class:`PathSumUnsupported` when no proof is found."""
    from archytaszx.semantics.family_proof import general_proof
    from archytaszx.semantics.kernel import KernelError, lean
    from archytaszx.semantics.lean_net import NetUnsupported

    a, b = as_ranges(left), as_ranges(right)
    scalars = _scalar_text(left), _scalar_text(right)
    found = general_proof(a, b)
    if found is None:
        raise PathSumUnsupported("no proof over the ranges of the boxes")
    try:
        source = lean(found, "unscaled")
    except (KernelError, NetUnsupported) as exc:
        raise PathSumUnsupported(f"the proof over the ranges has no export: {exc}") from exc
    stated = _STATED.search(source)
    end = source.rfind("\nend ")
    if stated is None or "\naxiom " in source or "\n-/\n" not in source or end < 0:
        raise PathSumUnsupported("the proof over the ranges has no export")
    args = " ".join(m[1] for m in re.finditer(r"\(([^():]+) :", stated[1]))
    main = (
        "\n/-- Both sides with their scalars have the same entries at every count. -/\n"
        f"theorem {name} {stated[1]}(σ : Lab → ℕ) :\n"
        f"    ({scalars[0]}) * {stated[2]} =\n      ({scalars[1]}) * {stated[3]} := by\n"
        f"  rw [unscaled {args} σ]\n"
        "  first | rfl | (congr 1; ring) | (congr 1; field_simp; done) "
        "| (congr 1; field_simp; ring)\n"
    )
    if scalars[0] == scalars[1]:
        main = main[: main.rindex("\n  first") + 1]
    source = source[:end].rstrip() + "\n" + main + source[end:]
    return source.replace("\n-/\n", f"\n{_NOTE}-/\n", 1)


__all__ = ["as_ranges", "export_ranges"]
