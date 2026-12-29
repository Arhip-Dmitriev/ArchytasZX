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

"""Lean export of a pair of bounded width at every dimension (``ArchytasZX/OpenWidth.lean``).

A side is written as one template ``FamDiagram`` over the dimension ``0``, its nodes numbered from
the output to the input, beside the ``Word`` of their kinds and phase vectors that ``okW`` compares
it with. The recurrences of the middles ``P^n c1 Q^n`` above the labels and at each smaller
dimension are those of :func:`~archytaszx.semantics.recurrence.recurrence`; the kernel of
Lean checks them (``agree``, ``agreeAt``). An empty segment beside a chain is written as a
phaseless ``Z(1 -> 1)``.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any

from archytaszx.algebra.laurent import (
    Laurent,
    LaurentError,
    LaurentRing,
    Terms,
    common_ring,
    split_turns,
)
from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import bounded_width as bw
from archytaszx.semantics import lean_stated
from archytaszx.semantics import open_width as ow
from archytaszx.semantics.lean_bounded import _list, _names, _polynomials, _square
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_open_read import ReadBackError, read_back

_ROOTS = {2: 8, 3: 12, 5: 5}

MAX_SIZE = 3000
"""The most integers in the middles of the counts that a check compares."""
MAX_PRODUCTS = 120_000
"""The most products of integers in the matrices of a check at one dimension."""

_HEADER = """import ArchytasZX.OpenWidth

/-!
# A family of bounded width on one wire of any dimension

`{name}`: the two sides, `FL` and `FR`, are the same tensor up to the scalars `sca`, at every
dimension `d ≥ {floor}`, every count `n` and all real parameters. Each side is one template with its
copies linked in chains: `FamDiagram.famExpand n` is the diagram with `n` copies in every chain. An
open link end stands behind a phaseless `Z(1 -> 1)`.

`wL` and `wR` are the nodes along the wire (`okW`). `big` checks them as combinations of `F^k` and
`|a⟩⟨b|` with `w = e^(2πi/d)` and `s = 1/√d` as variables, at every `d ≥ {bound}`, where no two
labels agree mod `d`{small}. Both checks compare the parts of
the sides one by one, or else the first counts, and check that the next one is a combination of
these, `D v_r = Σ cs_i v_i` (`OW.all_powers`); `OW.open_width` turns them
into the equality at every count.
-/

namespace ArchytasZX.Export

open ArchytasZX ArchytasZX.Diagram ArchytasZX.BW ArchytasZX.OW

set_option maxRecDepth 100000
"""


@dataclass
class _Wire:
    """A side: ``outs`` the ``(kind, phase index)`` outside the chains and ``boxes`` those of each,
    both from the output to the input, with ``a n + b`` copies."""

    outs: list[list[tuple[str, int]]]
    boxes: list[list[tuple[str, int]]] = field(default_factory=list)
    a: int = 1
    b: int = 0

    def word(self) -> str:
        """The ``Word``."""
        cells = (
            _list(_list(f"(.{kind}, {ph})" for kind, ph in seg) for seg in group)
            for group in (self.outs, self.boxes)
        )
        return f"⟨{', '.join(cells)}⟩"

    def template(self) -> str:
        """The ``FamDiagram``."""
        names: list[list[int]] = []
        nodes, wires, scopes, links = [], [], [], []
        order = [
            seg
            for k, out in enumerate(self.outs)
            for seg in ([out, self.boxes[k]] if k < len(self.boxes) else [out])
        ]
        at = 0
        for seg in order:
            names.append(list(range(at, at + len(seg))))
            nodes += [f"⟨{x}, .{k}, 0, {ph}, [0], [0]⟩" for x, (k, ph) in enumerate(seg, at)]
            wires += [f"(⟨{x}, false, 0⟩, ⟨{x + 1}, true, 0⟩)" for x in names[-1][:-1]]
            at += len(seg)
        for k in range(len(self.boxes)):
            before, own, after = names[2 * k : 2 * k + 3]
            scopes.append(f"⟨{k}, 0, none, {_list(own)}, []⟩")
            links.append(
                f"⟨⟨{own[0]}, true, 0⟩, ⟨{own[-1]}, false, 0⟩, "
                f"⟨{before[-1]}, false, 0⟩, ⟨{after[0]}, true, 0⟩⟩"
            )
        return (
            f"  base := {{\n    nodes := {_list(nodes)},\n    wires := {_list(wires)},\n"
            f"    outs := [⟨0, true, 0⟩],\n    ins := [⟨{at - 1}, false, 0⟩],\n"
            f"    boxes := {_list(scopes)} }}\n  links := {_list(links)}"
        )


class _Phases:
    """The table of phase vectors, each the values from label 0 to its last."""

    def __init__(self) -> None:
        self.rows: list[dict[int, tuple[Fraction, Mapping[str, Fraction]]]] = [{}]

    def index(self, diagram: Diagram, node: Any) -> int:
        """The index of the phase vector of ``node``."""
        phase = diagram.nodes[node].phase
        row: dict[int, tuple[Fraction, Mapping[str, Fraction]]] = {}
        if phase is not None:
            for a in sorted(phase.entries()):
                const, parts = split_turns(phase.get(a).to_sympy_turns())
                if const % 1 or parts:
                    row[int(a)] = (const % 1, parts)
        if row not in self.rows:
            self.rows.append(row)
        return self.rows.index(row)

    def text(self, ring: LaurentRing, params: Sequence[str]) -> str:
        """``Cal.tab``."""
        out = []
        for row in self.rows:
            cells = []
            for a in range(max(row, default=-1) + 1):
                const, parts = row.get(a, (Fraction(0), {}))
                ks = [int(parts.get(x, Fraction(0)) * ring.scale) for x in params]
                cells.append(f"({int(const * ring.m)}, {_list(ks if any(ks) else [])})")
            out.append(_list(cells))
        return _list(out)


def _wire(diagram: Diagram, word: ow._Word, phases: _Phases) -> _Wire:
    """``word`` as a :class:`_Wire`."""
    out = _Wire([[]])
    copies = set()
    for part, names in zip(word.parts, word.names, strict=True):
        cells = [(diagram.nodes[x].generator_type.name, phases.index(diagram, x)) for x in names]
        if isinstance(part, tuple):
            copies.add(part[1:])
            out.boxes.append(cells)
            out.outs.append([])
        else:
            out.outs[-1] += cells
    if len(copies) > 1:
        raise NetUnsupported("the chains of a side have different counts")
    for a, b in copies:
        out.a, out.b = a, b
    out.outs = [seg or [("Z", 0)] for seg in out.outs]
    return out


def _element(ring: LaurentRing, value: Laurent) -> str:
    """``value`` times its denominator as an ``El`` in ``w``, ``s`` and the parameters."""
    params = [x for x in ring.names if x not in (ow.W, ow.S)]
    order = [ring.names.index(x) for x in (ow.W, ow.S, *params)]
    cells = []
    for key, vec in value.terms.items():
        ks = [key[i] for i in order]
        ks[:2] = [k // ring.scale for k in ks[:2]]
        while ks and not ks[-1]:
            ks.pop()
        cs = list(vec)
        while cs and not cs[-1]:
            cs.pop()
        cells.append(f"({_list(ks)}, {_list(cs)})")
    return _list(cells)


def _coefficient(ring: LaurentRing, terms: Terms) -> str:
    """``terms`` as an ``El`` over its denominator."""
    value: Laurent = bw.element(ring, terms)
    return f"({_element(ring, value)}, {value.den})"


def _terms(value: Laurent) -> Terms:
    """``value`` as numbers times exponentials."""
    ring = value.ring
    return [
        (
            Cyclo(ring.m, {i: Fraction(x, value.den) for i, x in enumerate(vec) if x}),
            {x: Fraction(k, ring.scale) for x, k in zip(ring.names, key, strict=True) if k},
        )
        for key, vec in value.terms.items()
    ]


def _rule(ring: LaurentRing, pair: ow.Pair) -> tuple[int, str]:
    """The recurrence of the middles of ``pair`` as ``D`` and ``cs``, empty for sides with the same
    parts."""
    if pair.left == pair.right:
        return 1, "[]"
    return _written(ring, _recurrence(ring, pair))


def _recurrence(ring: LaurentRing, pair: ow.Pair) -> list[Laurent]:
    """The recurrence of the middles of ``pair`` over ``ring``."""
    found = pair.recurrence()
    if found is None:
        raise NetUnsupported("no short recurrence of the copies was found")
    size = pair.size(len(found)) * ring.degree
    if size > MAX_SIZE:
        raise NetUnsupported(f"the check in Lean would hold {size} numbers (limit {MAX_SIZE})")
    return [bw.element(ring, _terms(c)) for c in found]


def _shared(line: ow.Line) -> tuple[Terms, list[Terms]]:
    """The common factor of both sides' scalars per copy that holds their powers of ``s``, and
    the rest of each."""
    ratios = [w.ratio for w in line.words]
    powers = {parts.get(ow.S, Fraction(0)) for terms in ratios for _c, parts in terms}
    if len(powers) == 1:
        rest = [
            [(c, {x: q for x, q in parts.items() if x != ow.S}) for c, parts in terms]
            for terms in ratios
        ]
        return [(Cyclo.rational(1), {ow.S: powers.pop()})], rest
    if ratios[0] != ratios[1]:
        raise NetUnsupported("the scalars per copy hold different sums of powers of the dimension")
    return ratios[0], [ow.ONE, ow.ONE]


def _matrix_rule(ring: LaurentRing, line: ow.Line, d: int) -> tuple[int, str]:
    """:func:`_rule` at dimension ``d`` by matrices with the powers of ``s`` in the scalars kept,
    checked in this form."""
    pair = line.matrices(d, line.words)
    if pair.left == pair.right:
        return 1, "[]"
    factor, rest = _shared(line)
    bare = [replace(w, ratio=r) for w, r in zip(line.words, rest, strict=True)]
    found = _recurrence(ring, line.matrices(d, bare))
    shared = bw.element(ring, factor)
    power = ring.one
    for i in reversed(range(len(found))):
        power = power * shared
        found[i] = found[i] * power
    if not _follows(pair, found):
        raise NetUnsupported(f"the recurrence at {line.dim} = {d} does not hold as Lean reads it")
    return _written(ring, found)


def _follows(pair: ow.Pair, found: Sequence[Laurent]) -> bool:
    """Whether the sides of ``pair`` agree at the first ``len(found)`` counts and the next middles
    are the combination ``found`` of these."""
    sides = (pair.left, pair.right)
    ring = pair.left.p.ring
    middles = [s.c1 for s in sides]
    sums: list[dict[Any, Laurent]] = [{}, {}]
    for c in found:
        if pair.left.at(middles[0]) != pair.right.at(middles[1]):
            return False
        c = bw.element(ring, _terms(c))
        for out, y in zip(sums, middles, strict=True):
            for k, x in y.terms.items():
                out[k] = out[k] + c * x if k in out else c * x
        middles = [s.p * y * s.q for s, y in zip(sides, middles, strict=True)]
    return all(
        {k: x for k, x in out.items() if x} == dict(y.terms)
        for out, y in zip(sums, middles, strict=True)
    )


def _written(ring: LaurentRing, values: Sequence[Laurent]) -> tuple[int, str]:
    """The recurrence ``values`` as ``D`` and ``cs``."""
    den = math.lcm(1, *(c.den for c in values))
    cells = []
    for c in values:
        vecs = {k: tuple(den // c.den * x for x in v) for k, v in c.terms.items()}
        cells.append(_element(ring, Laurent(ring, vecs)))
    return den, _list(cells)


def _ring(line: ow.Line, d: int = 0) -> LaurentRing:
    """The ring of both sides' numbers, with the roots of unity and ``√d`` of a small ``d``."""
    order = 1
    if d:
        primes = _square(d)[1]
        if any(p not in _ROOTS for p in primes):
            raise NetUnsupported(f"the check at {line.dim} = {d} needs the square root of {d}")
        order = math.lcm(d, *(_ROOTS[p] for p in primes))
    terms = [t for w in line.words for r in w.nodes() for group in r.values() for t in group]
    terms += [t for w in line.words for group in (w.start, w.ratio) for t in group]
    splits = [(Fraction(0), parts) for _c, parts in terms]
    splits += [(Fraction(0), {ow.W: Fraction(1)}), (Fraction(0), {ow.S: Fraction(1)})]
    return common_ring([c for c, _parts in terms], splits, order)


def _dense(pair: tuple[Diagram, Diagram], line: ow.Line) -> int:
    """The Fourier matrices in both sides, those of an X spider two, a chain's copies in the first
    step and beside it counted."""
    out = 0
    for diagram, word in zip(pair, line.words, strict=True):
        for part, names in zip(word.parts, word.names, strict=True):
            copies = part[1] + part[2] if isinstance(part, tuple) else 1
            kinds = [diagram.nodes[x].generator_type.name for x in names]
            out += copies * (kinds.count("F") + 2 * kinds.count("X"))
    return out


def export_open(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean source proving ``left = right`` at every dimension and count; :class:`NetUnsupported`
    when the pair is outside the Lean model."""
    try:
        line = ow.line(left, right)
        ring = _ring(line)
        rules = {0: _rule(ring, line.above)}
        fine: dict[int, LaurentRing] = {}
        for d in line.small:
            pair = line.equal_at(d)
            if pair is None:
                raise NetUnsupported(f"the sides differ at {line.dim} = {d}")
            if isinstance(pair.left.p, ow.Matrix):
                fine[d] = _ring(line, d)
                work = _dense((left, right), line) * d**3 * fine[d].degree ** 2
                if work > MAX_PRODUCTS:
                    raise NetUnsupported(
                        f"the matrices at {line.dim} = {d} would need {work} products in Lean "
                        f"(limit {MAX_PRODUCTS})"
                    )
            rules[d] = _matrix_rule(fine[d], line, d) if d in fine else _rule(ring, pair)
    except (bw.Outside, bw.OverLimit, LaurentError) as exc:
        raise NetUnsupported(str(exc)) from exc
    phases = _Phases()
    wires = [_wire(d, w, phases) for d, w in zip((left, right), line.words, strict=True)]
    symbols = [x for x in ring.names if x not in (ow.W, ow.S)]
    names = _names(symbols)
    params = _list([a if ring.scale == 1 else f"{a} / {ring.scale}" for a in names])
    bind = f"({' '.join(names)} : ℝ) " if names else ""
    bound = line.exact_above + 1
    small = ", ".join(map(str, line.small))
    phi, quotient, rest, primes = _polynomials(ring.m)
    lines = [
        _HEADER.format(
            name=name,
            floor=line.floor,
            bound=line.open_from,
            small=f"; `fin` checks them at d = {small}, with labels mod `d` or as matrices"
            if small
            else "",
        ),
        "/-- The phase vectors as `(e, ks)`: `e / M` turns and `ks` times the parameters. -/",
        "def cal : Cal where",
        "  dims := []",
        f"  tab := {phases.text(ring, symbols)}",
        f"  M := {ring.m}",
        f"  phi := {_list(phi)}",
        "",
    ]
    units = []
    for tag, said, wire, word in zip("LR", ("left", "right"), wires, line.words, strict=True):
        numbers = [_coefficient(ring, t) for t in (word.start, word.ratio)]
        units.append(all(x == "([([], [1])], 1)" for x in numbers))
        scalar = "" if units[-1] else f", g0 := {numbers[0]}, g1 := {numbers[1]}"
        lines += [
            f"/-- The {said} side. -/",
            f"def F{tag} : FamDiagram where\n{wire.template()}",
            "",
            f"/-- The nodes of the {said} side along the wire. -/",
            f"def w{tag} : Word := {wire.word()}",
            "",
            f"/-- The copies and the scalar of the {said} side. -/",
            f"def c{tag} : Cn := {{ a := {wire.a}, b := {wire.b}{scalar} }}",
            "",
            f"theorem fit{tag} : Fit F{tag} w{tag} :=",
            "  ⟨by decide +kernel, rfl, by decide +kernel, fun _ => rfl⟩",
            "",
        ]
    lines += [f"def cs : List El := {rules[0][1]}", ""]
    for d in line.small:
        lines += [f"/-- The recurrence at d = {d}. -/", f"def at{d} : AtD where"]
        if d in fine:
            parts = zip(("phi", "f", "g", "ps"), _polynomials(fine[d].m), strict=True)
            k, over = _square(d)
            lines += [
                f"  r := {fine[d].m // ring.m}",
                *(f"  {x} := {_list(value)}" for x, value in parts),
                f"  k := {k}",
                f"  l := {_list(over)}",
            ]
        else:
            lines += ["  op := true"]
        lines += [
            f"  D := {rules[d][0]}",
            f"  cs := {rules[d][1]}",
            "",
        ]
    lines += [
        f"theorem big : agree (large cal) ⟨{bound}, 0⟩ cal.phi wL wR cL cR {rules[0][0]} cs =",
        "    true := by decide +kernel",
        "",
        "/-- The data at the small dimensions. -/",
        "def at_ : ℕ → AtD",
    ]
    for d in line.small:
        lines += [f"  | {d} => at{d}"]
    lines += ["  | _ => {}", ""]
    for d in line.small:
        lines += [
            f"theorem fin_{d} : agreeAt cal wL wR cL cR {d} (at_ {d}) = true := by decide +kernel",
            "",
        ]
    lines += [
        f"theorem fin : ∀ d < {bound}, {line.floor} ≤ d → agreeAt cal wL wR cL cR d (at_ d) = true",
        "  | d, h1, h2 => by",
    ]
    if line.small:
        lines += [
            "    interval_cases d",
            *(f"    · exact fin_{d}" for d in line.small),
        ]
    else:
        lines += ["    omega"]
    goal = [
        "1" if unit else f"(sca cal d {params} c{tag} n)"
        for tag, unit in zip("LR", units, strict=True)
    ]
    copies = [(f"{w.a} * n" if w.a != 1 else "n") + (f" + {w.b}" if w.b else "") for w in wires]
    texts = [c if c == "n" else f"({c})" for c in copies]
    ones = [f"sca_one (c := c{tag}) rfl rfl" for tag, unit in zip("LR", units, strict=True) if unit]
    lines += [
        "",
        "/-- The two sides equal at every dimension and every count. -/",
        f"theorem {name} {bind}(d : ℕ) (hd : {line.floor} ≤ d) (n : ℕ) :",
        f"    DEqual (env cal d {params}) {goal[0]} (FL.famExpand {texts[0]})",
        f"      {goal[1]} (FR.famExpand {texts[1]}) := by",
        f"  have h := open_width (C := cal) {params}",
        f"    (f := {_list(quotient)}) (g := {_list(rest)}) (ps := {_list(primes)})",
        "    (by decide +kernel) fitL fitR (cl := cL) (cr := cR) (by decide) (by decide)",
        f"    (lo := {line.floor}) (by decide) (by decide +kernel) big at_ fin d hd n",
        *(
            f"  have h{tag} : c{tag}.a * n + c{tag}.b = {c} := by\n"
            f"    change {w.a} * n + {w.b} = _\n    omega"
            for tag, w, c in zip("LR", wires, copies, strict=True)
        ),
        "  rw [hL, hR] at h",
        *(f"  rw [{x}] at h" for x in ones),
        "  exact h",
        "",
        "end ArchytasZX.Export",
        "",
    ]
    text = "\n".join(lines)
    try:
        read_back(
            text,
            name,
            (left, right),
            line.dim,
            line.index,
            dict(zip(names, symbols, strict=True)),
            line.floor,
        )
    except ReadBackError as exc:
        raise NetUnsupported(f"the text does not read back as the pair: {exc}") from exc
    names_of = lean_stated.typed(
        {line.index: "n", line.dim: "d"}, dict(zip(map(str, symbols), names, strict=True))
    )
    floor = lean_stated.bound("hd", "d", line.dim, "≤", line.floor)
    return lean_stated.with_left_out(text, name, (left, right), names_of, [floor])


__all__ = ["export_open"]
