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

"""Lean output for the Fourier constant adder and the Draper adder families. export_family
compares both sides, as expressions in the multiplicity, with the family's diagrams, then
instantiates both sides of a theorem in its one multiplicity at ``0 … CHECKED`` and compares each
flat export (networks, dimension and phase tables, listed labels, scalars) with the networks
``engL k`` and ``engR k`` over ``engE d k`` of ArchytasZX/AdderFamFcaEng.lean (``FcaEng``) or
ArchytasZX/AdderFamDraperEng.lean (``DraperEng``); on a match it writes those exports as
literals, ``decide`` checks of ``engL k`` and ``engR k`` against them, and the theorem by
``FcaEng.engFam`` or ``DraperEng.engFamS``, then both boxed sides as ``FamDiagram`` literals
(fam_literal) checked against ``FamFca.D0`` / ``D1`` or ``FamDraper.D0`` / ``D1`` by ``rfl`` and
the diagram-level theorem by ``FamFca.famFca`` or ``FamDraper.famDraper``, and None otherwise.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass

import sympy  # type: ignore[import-untyped]

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.phase import INDEX, INDEX2
from archytaszx.diagram.graph import Diagram, Direction
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_stated import restated

CHECKED = 5
"""The largest multiplicity at which export_family compares the exports."""


def _tri(j: int) -> int:
    return j * (j - 1) // 2


def _off(n: int, m: int) -> int:
    return sum(n - 1 - k for k in range(m))


def _node(kind: str, outs: list[int], ins: list[int], dim: int = 0, ph: int = 0) -> str:
    return f"⟨.{kind}, [{', '.join(map(str, outs))}], [{', '.join(map(str, ins))}], {dim}, {ph}⟩"


def _net(nodes: list[str], summed: range, bnd: range) -> str:
    return (
        f"⟨([{', '.join(nodes)}] : List Node), [{', '.join(map(str, summed))}], "
        f"[{', '.join(map(str, bnd))}]⟩"
    )


def eng_l(n: int) -> str:
    """``FcaEng.engL n`` as the exporter prints a network."""
    p = _tri(n)

    def cb(j: int) -> int:
        return 2 * n + 8 * j

    def a0(j: int, m: int) -> int:
        return 10 * n + _tri(j) + m

    def a2(m: int, j: int) -> int:
        return 10 * n + p + _off(n, m) + j - m - 1

    def a5(m: int, j: int) -> int:
        return 10 * n + 2 * p + _off(n, m) + j - m - 1

    def a9(j: int, m: int) -> int:
        return 10 * n + 3 * p + _tri(j) + m

    nodes: list[str] = []
    for j in range(n):
        b = cb(j)
        nodes += [
            _node("F", [b + 1], [b]),
            _node("Z", [b + 3], [b + 2], 0, j + 1),
            _node("F", [b + 5], [b + 4]),
            _node("F", [b + 6], [b + 5]),
            _node("F", [b + 7], [b + 6]),
        ]
    later = [list(range(m + 1, n)) for m in range(n)]
    nodes += [_node("Z", [cb(j)], [n + j] + [a0(j, m) for m in range(j)]) for j in range(n)]
    nodes += [_node("Z", [cb(j) + 2] + [a2(j, t) for t in later[j]], [cb(j) + 1]) for j in range(n)]
    nodes += [_node("Z", [cb(j) + 4] + [a5(j, t) for t in later[j]], [cb(j) + 3]) for j in range(n)]
    nodes += [_node("Z", [j], [cb(j) + 7] + [a9(j, m) for m in range(j)]) for j in range(n)]
    nodes += [
        _node("ZP 0 0 (1)", [a0(j, m)], [a2(m, j)], j - m) for m in range(n) for j in later[m]
    ]
    nodes += [
        _node("ZP 0 0 (-1)", [a9(j, m)], [a5(m, j)], j - m) for m in range(n) for j in later[m]
    ]
    return _net(nodes, range(2 * n, 10 * n + 4 * p), range(2 * n))


def eng_r(n: int) -> str:
    """``FcaEng.engR n`` as the exporter prints a network."""
    if n == 0:
        nodes = [_node("Z", [0], []), _node("X", [1], [0]), _node("Z", [], [1])]
        return _net(nodes, range(2), range(0))
    b = 2 * n * n + 8 * n

    def d_i(t: int) -> int:
        return n if t == 0 else t - 1

    def bout(t: int) -> int:
        return b + 1 if t + 1 == n else b + 4 + t

    def bin_(t: int) -> int:
        return b if t == 0 else b + 3 + t

    def sv(t: int) -> int:
        return b + 3 if t == 0 else (b + 2 if t == n else b + n + 2 + t)

    h, x, e = (
        _node("Z", [b], [], n),
        _node("X", [b + 2], [b + 1], n - 1, n + 1),
        _node("Z", [], [b + 3], n),
    )
    bs = [_node("B", [bout(t)], [bin_(t), n + t], d_i(t)) for t in range(n)]
    ss = [_node("S", [sv(t), t], [sv(t + 1)], d_i(t)) for t in range(n)]
    nodes = [h, *bs, x, *ss, e] if n == 1 else [h, x, e, *bs, *ss]
    return _net(nodes, range(b, b + 2 * n + 2), range(2 * n))


def eng_labs(n: int) -> list[tuple[int, int]]:
    """The labels of ``FcaEng.engLabs n`` with a dimension index other than ``0``."""
    if n == 0:
        return []
    b = 2 * n * n + 8 * n
    labs = [(b, n), (b + 1, n - 1), (b + 2, n - 1), (b + 3, n)]
    labs += [(b + 4 + t, t) for t in range(n - 1)] + [(b + n + 3 + t, t) for t in range(n - 1)]
    return sorted(p for p in labs if p[1])


def eng_dims(n: int, d: str) -> list[str]:
    """The dimension table of ``FcaEng.engE d n`` and ``DraperEng.engE d n`` as the exporter
    prints it."""
    return [d, *(f"({d} ^ {i + 1})" for i in range(1, n)), "1"]


def eng_phases(n: int, d: str) -> list[str]:
    """The phase table of ``FcaEng.engE d n`` as the exporter prints it."""

    def turn(c: int, e: int) -> str:
        return f"fun k => (0) + (if k = 0 then 0 else (({c} : ℝ) * (k : ℝ) * (({d} : ℝ) ^ {e})⁻¹))"

    if n == 0:
        return ["fun _ => 0"]
    return ["fun _ => 0", *(turn(2, n - p + 1) for p in range(1, n + 1)), turn(-2, n)]


def drp_l(n: int) -> str:
    """``DraperEng.engL n`` as the exporter prints a network."""
    p = _tri(n)

    def cb(j: int) -> int:
        return 4 * n + 11 * j

    def i2(m: int, j: int) -> int:
        return _off(n, m) + j - m - 1

    def a0(j: int, m: int) -> int:
        return 15 * n + _tri(j) + m

    def a2(m: int, j: int) -> int:
        return 15 * n + p + i2(m, j)

    def a7(j: int, m: int) -> int:
        return 15 * n + 2 * p + _tri(j) + m

    def g8o(m: int) -> int:
        return 15 * n + 3 * p + _off(n, m) + m

    def a8(m: int, j: int) -> int:
        return 15 * n + 3 * p + i2(m, j) + m + 1

    def a10(m: int, j: int) -> int:
        return 15 * n + 4 * p + n + i2(m, j)

    def a14(j: int, m: int) -> int:
        return 15 * n + 5 * p + n + _tri(j) + m

    nodes: list[str] = []
    for j in range(n):
        b = cb(j)
        nodes += [
            _node("F", [b + 1], [b]),
            _node("Z", [b + 2, b + 3], [2 * n + 2 * j]),
            _node("Z", [b + 6], [b + 4, b + 5]),
            _node("F", [b + 5], [b + 3]),
            _node("F", [b + 8], [b + 7]),
            _node("F", [b + 9], [b + 8]),
            _node("F", [b + 10], [b + 9]),
        ]
    later = [list(range(m + 1, n)) for m in range(n)]
    nodes += [
        _node("Z", [cb(j)], [2 * n + 2 * j + 1] + [a0(j, m) for m in range(j)]) for j in range(n)
    ]
    nodes += [_node("Z", [cb(j) + 4] + [a2(j, t) for t in later[j]], [cb(j) + 1]) for j in range(n)]
    nodes += [_node("Z", [2 * j], [cb(j) + 2] + [a7(j, m) for m in range(j)]) for j in range(n)]
    nodes += [_node("Z", [g8o(j)] + [a8(j, t) for t in later[j]], [cb(j) + 6]) for j in range(n)]
    nodes += [_node("Z", [cb(j) + 7] + [a10(j, t) for t in later[j]], [g8o(j)]) for j in range(n)]
    nodes += [
        _node("Z", [2 * j + 1], [cb(j) + 10] + [a14(j, m) for m in range(j)]) for j in range(n)
    ]
    pairs = [(m, j) for m in range(n) for j in later[m]]
    nodes += [_node("ZP 0 0 (1)", [a0(j, m)], [a2(m, j)], j - m) for m, j in pairs]
    nodes += [_node("ZP 0 0 (1)", [a7(j, m)], [a8(m, j)], j - m) for m, j in pairs]
    nodes += [_node("ZP 0 0 (-1)", [a14(j, m)], [a10(m, j)], j - m) for m, j in pairs]
    return _net(nodes, range(4 * n, 16 * n + 6 * p), range(4 * n))


_POFS = (0, 3, 4, 7, 1, 2, 8, 5, 6)
"""The spec's label offsets of the roles ``0 … 8`` at ``n = 1``."""


def drp_r(n: int) -> str:
    """``DraperEng.engR n`` as the exporter prints a network."""
    if n == 0:
        nodes = [
            _node("Z", [0], []),
            _node("Z", [], [1]),
            _node("Z", [2], []),
            _node("Z", [], [3]),
            _node("Z", [1, 4], [0]),
            _node("X", [3], [2, 4]),
        ]
        return _net(nodes, range(5), range(0))
    b = 16 * n + 6 * _tri(n)

    def rl(k: int) -> int:
        return b + (_POFS[k] if n == 1 else k)

    def d_i(t: int) -> int:
        return n if t == 0 else t - 1

    def bv(c: int, t: int) -> int:
        return rl(4 + 3 * c) if t + 1 == n else rl(9 + 2 * t + c)

    def bw(c: int, t: int) -> int:
        return rl(2 * c) if t == 0 else bv(c, t - 1)

    def sv(c: int, t: int) -> int:
        if t == 0:
            return rl(2 * c + 1)
        return rl(5 + 3 * c) if t == n else rl(9 + 2 * (n - 1) + 2 * (t - 1) + c)

    def bn(c: int, t: int) -> str:
        return _node("B", [bv(c, t)], [bw(c, t), 2 * n + 2 * t + c], d_i(t))

    def sn(c: int, t: int) -> str:
        return _node("S", [sv(c, t), 2 * t + c], [sv(c, t + 1)], d_i(t))

    h = [_node("Z", [rl(2 * c)], [], n) for c in range(2)]
    e = [_node("Z", [], [rl(2 * c + 1)], n) for c in range(2)]
    z = _node("Z", [rl(5), rl(6)], [rl(4)], n - 1)
    x = _node("X", [rl(8)], [rl(7), rl(6)], n - 1)
    if n == 1:
        nodes = [h[0], bn(0, 0), sn(0, 0), e[0], h[1], bn(1, 0), sn(1, 0), e[1], z, x]
    else:
        nodes = [h[0], e[0], h[1], e[1], z, x]
        nodes += [bn(c, t) for t in range(n) for c in range(2)]
        nodes += [sn(c, t) for t in range(n) for c in range(2)]
    return _net(nodes, range(b, b + 4 * n + 5), range(4 * n))


def drp_labs(n: int) -> list[tuple[int, int]]:
    """The labels of ``DraperEng.engLabs n`` with a dimension index other than ``0``."""
    b = 16 * n + 6 * _tri(n)
    role = {o: k for k, o in enumerate(_POFS)} if n == 1 else {}

    def edim(k: int) -> int:
        if k < 4:
            return 0
        if k < 9:
            return n
        if k < 9 + 2 * (n - 1):
            return (k - 9) // 2 + 1
        return (k - 9 - 2 * (n - 1)) // 2 + 1

    labs = []
    for o in range(4 * n + 5):
        t = edim(role.get(o, o))
        labs.append((b + o, n if t == 0 else t - 1))
    return sorted(p for p in labs if p[1])


def drp_phases(n: int, d: str) -> list[str]:
    """The phase table of ``DraperEng.engE d n`` as the exporter prints it."""
    return ["fun _ => 0"]


def _fam_ix(e: object, base: str) -> tuple[int, str | None]:
    """The static index and the index function, if any, of the dimension ``e`` as a power of
    ``base``."""
    b = sympy.Symbol(base, positive=True) if not base.isdigit() else sympy.Integer(int(base))
    ex = (
        sympy.sympify(str(e)).subs(sympy.Symbol(base), b)
        if not base.isdigit()
        else sympy.sympify(str(e))
    )
    if ex == 1:
        a = sympy.Integer(0)
    elif ex == b:
        a = sympy.Integer(1)
    else:
        a = sympy.simplify(sympy.expand_log(sympy.log(ex, b), force=True))
    if a.is_Integer:
        return (0, "fun n _ => n") if a == 0 else (int(a) - 1, None)
    s = str(a).replace("**", " ^ ")
    return 0, f"fun n j => if {s} = 0 then n else {s} - 1"


def _turns(turns: sympy.Expr, text: str) -> sympy.Expr:
    """The expression ``text`` over the leg values ``x``, ``y`` and the symbols of ``turns``."""
    names = {str(s): s for s in turns.free_symbols}
    return sympy.sympify(text, locals=names | {"x": INDEX, "y": INDEX2})


def _is_turns(turns: sympy.Expr, text: str) -> bool:
    """Whether ``turns`` is the expression ``text`` over the leg values ``x``, ``y``, the
    copies ``j``, ``m``, the count ``n`` and the base."""
    return bool(simplify(turns - _turns(turns, text)) == 0)


def turn_ratio(turns: sympy.Expr, text: str) -> sympy.Expr:
    """``turns`` over the expression ``text``, simplified."""
    return simplify(turns / _turns(turns, text))


SHIFT_PHASES = (("2*d**(j-n)*x", "fun _ j => j + 1"), ("-2*d**(-n)*x", "fun n _ => n + 1"))
"""The unary phases of the adder families and their indices."""


def _fam_port(r: object) -> str:
    out = "true" if r.direction is Direction.OUTPUT else "false"  # type: ignore[attr-defined]
    return f"⟨{int(r.node_id)}, {out}, {r.index}⟩"  # type: ignore[attr-defined]


def fam_literal(dg: Diagram, base: str, phases: tuple[tuple[str, str], ...] = SHIFT_PHASES) -> str:
    """The boxed diagram ``dg`` as a ``FamDiagram`` term: node boxes, chain links, pair boxes and
    the phase, dimension and leg indices, dimensions read as powers of ``base``, unary phases by
    ``phases`` (turns in ``d``, ``n``, ``j`` and ``x``, and the phase index); ValueError for a
    phase or a second binder dimension the term cannot state."""
    pair_nodes = {
        int(x): b for b in dg.bang_boxes.values() if b.pair_of is not None for x in b.node_scope
    }
    nodes: list[str] = []
    phs: list[str] = []
    dms: list[str] = []
    legs: list[str] = []
    pairs: list[str] = []
    for x in sorted(dg.nodes):
        nd = dg.nodes[x]
        g = nd.generator_type.name
        outs: list[int] = []
        ins: list[int] = []
        for out, ps in ((True, nd.outputs), (False, nd.inputs)):
            for i, p in enumerate(ps):
                s, f = _fam_ix(p.dim, base)
                (outs if out else ins).append(s)
                if f:
                    legs.append(f"(⟨{int(x)}, {'true' if out else 'false'}, {i}⟩, {f})")
        dim, kind = 0, g
        if g in ("B", "S"):
            dim, f = _fam_ix(nd.inputs[0].dim if g == "B" else nd.outputs[0].dim, base)
            if f:
                dms.append(f"({int(x)}, {f})")
            low = nd.inputs[1].dim if g == "B" else nd.outputs[1].dim
            at, f = _fam_ix(low, base)
            if f:
                phs.append(f"({int(x)}, {f})")
            elif at:
                raise ValueError(f"second dimension {low} of node {int(x)}")
        elif g == "Zp":
            turns = nd.phase.pair.to_sympy_turns()  # type: ignore[union-attr]
            sgn = next((c for c in (1, -1) if _is_turns(turns, f"{c}*{base}**(j-m-1)*x*y")), None)
            if sgn is None:
                raise ValueError(f"pair phase {turns}")
            kind = f"ZP 0 0 ({sgn})"
            dms.append(f"({int(x)}, fun _ c => c)")
        else:
            dim, f = _fam_ix(nd.outputs[0].dim if nd.outputs else nd.inputs[0].dim, base)
            if f:
                dms.append(f"({int(x)}, {f})")
            rule = getattr(nd.phase, "rule", None) if nd.phase is not None else None
            if rule is not None:
                turns = rule.to_sympy_turns()
                found = (f for text, f in phases if _is_turns(turns, re.sub(r"\bd\b", base, text)))
                index = next(found, None)
                if index is None:
                    raise ValueError(f"phase {turns}")
                phs.append(f"({int(x)}, {index})")
        lit = (
            f"⟨{int(x)}, .{kind}, {dim}, 0, [{', '.join(map(str, outs))}], "
            f"[{', '.join(map(str, ins))}]⟩"
        )
        if int(x) in pair_nodes:
            b = pair_nodes[int(x)]
            left = _fam_port(next(iter(b.left_ports)))
            right = _fam_port(next(iter(b.right_ports)))
            pairs.append(f"⟨{b.id}, {b.pair_of}, {left}, {right}, {lit}⟩")
        else:
            nodes.append(lit)
    partner = {}
    for w in dg.wires:
        partner[w.a] = w.b
        partner[w.b] = w.a
    links: list[str] = []
    boxes: list[str] = []
    drop: set[frozenset[object]] = set()
    for b in sorted(dg.bang_boxes.values(), key=lambda b: b.id):
        if b.pair_of is not None:
            continue
        boxes.append(
            f"⟨{b.id}, 0, none, [{', '.join(str(int(x)) for x in sorted(b.node_scope))}], []⟩"
        )
        for l1, l2 in b.links:
            e1, e2 = partner[l1], partner[l2]
            drop |= {frozenset((l1, e1)), frozenset((l2, e2))}
            links.append(f"⟨{_fam_port(l1)}, {_fam_port(l2)}, {_fam_port(e1)}, {_fam_port(e2)}⟩")
    wires = [
        f"({_fam_port(w.a)}, {_fam_port(w.b)})"
        for w in sorted(dg.wires, key=lambda w: w.sort_key())
        if int(w.a.node_id) not in pair_nodes
        and int(w.b.node_id) not in pair_nodes
        and frozenset((w.a, w.b)) not in drop
    ]
    outs_l = ", ".join(map(_fam_port, dg.boundary_outputs))
    ins_l = ", ".join(map(_fam_port, dg.boundary_inputs))
    return (
        f"{{ base := {{ nodes := [{', '.join(nodes)}], wires := [{', '.join(wires)}], "
        f"outs := [{outs_l}], ins := [{ins_l}], boxes := [{', '.join(boxes)}] }}, "
        f"links := [{', '.join(links)}], pairs := [{', '.join(pairs)}], ph := [{', '.join(phs)}], "
        f"dim := [{', '.join(dms)}], legs := [{', '.join(legs)}] }}"
    )


_FCA = """
count n
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
g4 = Z(1 -> 1, d) phase{k: 2*d^(j - n)*k}
g5 = Z(1 -> 2, d)
g6 = F(d)
g7 = F(d)
g8 = F(d)
g9 = Z(2 -> 1, d)
g10 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
wire g2.out0 -- g4.in0, g4.out0 -- g5.in0, g5.out0 -- g6.in0, g6.out0 -- g7.in0
wire g7.out0 -- g8.in0, g8.out0 -- g9.in0, g5.out1 -- g10.in0, g10.out0 -- g9.in1
repeat n as C0 index j: g0, g1, g2, g4, g5, g6, g7, g8, g9
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
pairs P3 of C0 index m: g10
left P3: g5.out1
right P3: g9.in1
inputs g0.in0
outputs g9.out0
"""
"""The boxed Fourier constant adder, the diagram of FamFca.D0, in the engine's language."""

_FCA_SPEC = """
count n
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
s = X(1 -> 1, d^n) phase{k: -2*k/d^n}
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- s.in0, s.out0 -- t.in0, t.out0 -- e.in0
repeat n as V index j: b
chain V: b.out0 -> b.in0
repeat n as U index j: t
chain U: t.in0 -> t.out0
inputs b.in1
outputs t.out1
"""
"""Its shift, the diagram of FamFca.D1, in the engine's language."""

_DRAPER = """
count n
g0 = Z(2 -> 1, d)
g1 = F(d)
g2 = Z(1 -> 2, d)
g3 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
g4 = Z(1 -> 2, d)
g5 = Z(2 -> 1, d)
g6 = F(d)
g7 = Z(2 -> 1, d)
g8 = Z(1 -> 2, d)
g9 = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
g10 = Z(1 -> 2, d)
g11 = F(d)
g12 = F(d)
g13 = F(d)
g14 = Z(2 -> 1, d)
g15 = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out1 -- g3.in0, g3.out0 -- g0.in1
wire g2.out0 -- g5.in0, g4.out1 -- g6.in0, g6.out0 -- g5.in1, g4.out0 -- g7.in0
wire g5.out0 -- g8.in0, g8.out1 -- g9.in0, g9.out0 -- g7.in1, g8.out0 -- g10.in0
wire g10.out0 -- g11.in0, g11.out0 -- g12.in0, g12.out0 -- g13.in0, g13.out0 -- g14.in0
wire g10.out1 -- g15.in0, g15.out0 -- g14.in1
repeat n as C0 index j: g0, g1, g2, g4, g5, g6, g7, g8, g10, g11, g12, g13, g14
pairs P0 of C0 index m: g3
left P0: g2.out1
right P0: g0.in1
pairs P3 of C0 index m: g9
left P3: g8.out1
right P3: g7.in1
pairs P6 of C0 index m: g15
left P6: g10.out1
right P6: g14.in1
inputs g4.in0, g0.in0
outputs g7.out0, g14.out0
scalar d^(n/2)
"""
"""The boxed Draper adder, the diagram of FamDraper.D0, in the engine's language."""

_DRAPER_SPEC = """
count n
ha = Z(0 -> 1, literal 1)
ba = B(d^j, d)
ta = S(d^j, d)
ea = Z(1 -> 0, literal 1)
wire ha.out0 -- ba.in0, ta.out0 -- ea.in0
hb = Z(0 -> 1, literal 1)
bb = B(d^j, d)
tb = S(d^j, d)
eb = Z(1 -> 0, literal 1)
wire hb.out0 -- bb.in0, tb.out0 -- eb.in0
z = Z(1 -> 2, d^n)
x = X(2 -> 1, d^n)
wire ba.out0 -- z.in0, bb.out0 -- x.in0, z.out1 -- x.in1
wire z.out0 -- ta.in0, x.out0 -- tb.in0
repeat n as V index j: ba, bb
chain V: ba.out0 -> ba.in0, bb.out0 -> bb.in0
repeat n as U index j: ta, tb
chain U: ta.in0 -> ta.out0, tb.in0 -> tb.out0
inputs ba.in1, bb.in1
outputs ta.out1, tb.out1
scalar d^(n/2)
"""
"""Its register sum, the diagram of FamDraper.D1, in the engine's language."""


@dataclass(frozen=True)
class Family:
    """An adder family: its Lean namespace, export tag, mirrors of ``engL``, ``engR``,
    ``engLabs`` and the phase table, whether its scalars are ``1`` (else equal), the
    namespace and theorem of its diagram-level family, and the texts of its two sides."""

    ns: str
    tag: str
    left: Callable[[int], str]
    right: Callable[[int], str]
    labs: Callable[[int], list[tuple[int, int]]]
    phases: Callable[[int, str], list[str]]
    unit_scalar: bool
    fam_ns: str
    fam_thm: str
    texts: tuple[str, str]


FAMILIES = (
    Family(
        "FcaEng",
        "Fca",
        eng_l,
        eng_r,
        eng_labs,
        eng_phases,
        True,
        "FamFca",
        "famFca",
        (_FCA, _FCA_SPEC),
    ),
    Family(
        "DraperEng",
        "Draper",
        drp_l,
        drp_r,
        drp_labs,
        drp_phases,
        False,
        "FamDraper",
        "famDraper",
        (_DRAPER, _DRAPER_SPEC),
    ),
)
"""The families export_family tries, in order."""


def base_dimension(dg: Diagram) -> str | None:
    """The dimension of the first boundary leg, a symbol or a number, or None."""
    for r in dg.boundary_inputs:
        nd = dg.nodes[r.node_id]
        d = str(
            nd.inputs[r.index].dim if r.direction is Direction.INPUT else nd.outputs[r.index].dim
        )
        return d if d.isidentifier() or d.isdigit() else None
    return None


def box_indices(side: Diagram) -> tuple[str, str] | None:
    """The index of the boxes of ``side`` and the second index of its pair boxes, ``j`` and ``m``
    where it has none; None when two boxes differ in one."""
    boxes = side.bang_boxes.values()
    own = {b.index for b in boxes if b.index is not None} or {"j"}
    second = {b.pair_index for b in boxes if b.pair_index is not None} or {"m"} - own or {"j"}
    return (own.pop(), second.pop()) if len(own) == len(second) == 1 else None


def reference(side: Diagram, text: str, symbol: str, d: str) -> Diagram | None:
    """The diagram of ``text`` with its count ``n``, dimension ``d`` and box indices ``j`` and
    ``m`` renamed to ``symbol``, ``d`` and those of ``side``, and the scalar and sizes of
    ``side``, when ``side`` is that diagram up to a renaming of nodes and boxes, every dimension
    and phase equal as an expression; None otherwise."""
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.repl.parser import parse_dsl

    names = box_indices(side)
    if names is None or len({d, symbol, *names, "k", "x", "y"}) < 7:
        return None
    if d.isdigit() and "d" in (symbol, *names):
        return None
    own = {"n": symbol, "d": "d" if d.isdigit() else d, "j": names[0], "m": names[1]}
    size = side.parameters.get(d)
    body = re.sub(r"\b[ndjm]\b", lambda m: own[m[0]], text)
    ref = parse_dsl(f"dim {own['d']}{'' if size is None else f' = {size}'}{body}")
    if d.isdigit():
        ref = ref.substitute({"d": int(d)})
    ref.set_scalar(side.scalar)
    ref.set_parameters(dict(side.parameters))
    return ref if isomorphic(side, ref) else None


def _same_family(lhs: Diagram, rhs: Diagram, symbol: str, fam: Family, d: str) -> bool:
    """Whether the sides are the family's diagrams (:func:`reference`) with the same literals,
    their scalars both ``1`` or equal as the family states."""
    scalars = [lhs.scalar.to_sympy(), rhs.scalar.to_sympy()]
    if fam.unit_scalar and any(s != 1 for s in scalars):
        return False
    if not fam.unit_scalar and simplify(scalars[0] - scalars[1]) != 0:
        return False
    for side, text in zip((lhs, rhs), fam.texts, strict=True):
        ref = reference(side, text, symbol, d)
        if ref is None or fam_literal(side, d) != fam_literal(ref, d):
            return False
    return True


def _matches(lhs: Diagram, rhs: Diagram, symbol: str, fam: Family) -> str | None:
    """The dimension symbol when the sides are the family's diagrams (:func:`_same_family`)
    and their exports at ``0 … CHECKED`` its networks, None otherwise."""
    from archytaszx.diagram.bangbox import instantiate_symbol
    from archytaszx.semantics import lean_net

    base = base_dimension(lhs)
    if base is None or not _same_family(lhs, rhs, symbol, fam, base):
        return None
    d: str | None = None
    for k in (1, *range(2, CHECKED + 1), 0):
        left, right = instantiate_symbol(lhs, symbol, k), instantiate_symbol(rhs, symbol, k)
        sl, sr = left.scalar.to_sympy(), right.scalar.to_sympy()
        if fam.unit_scalar and (sl != 1 or sr != 1):
            return None
        if not fam.unit_scalar and simplify(sl - sr) != 0:
            return None
        ex = lean_net._Export(lambda _: "")
        a, b = ex.labelled(left), ex.labelled(right)
        if a.net.lean() != fam.left(k) or b.net.lean() != fam.right(k):
            return None
        if k > 0:
            d = d or ex.dims[0]
            if d != base:
                return None
            if ex.dims != eng_dims(k, d) or ex.phases != fam.phases(k, d):
                return None
        elif ex.dims != ["1"] or ex.phases != fam.phases(0, ""):
            return None
        if sorted((x, i) for x, i in ex.labs.items() if i) != fam.labs(k):
            return None
    return d


@same_boundary(None)
def export_family(
    lhs: Diagram,
    rhs: Diagram,
    symbols: tuple[str, ...],
    name: str = "main",
) -> str | None:
    """Lean source proving ``lhs = rhs`` at every value of the one multiplicity in ``symbols``
    by the first family in FAMILIES whose diagrams are the sides and whose ``engL`` and
    ``engR`` match the exports at ``0 … CHECKED``; None unless one matches."""
    from archytaszx.diagram.bangbox import instantiate_symbol
    from archytaszx.semantics import lean_net

    if len(symbols) != 1:
        return None
    found: tuple[Family, str] | None = None
    for fam in FAMILIES:
        try:
            d = _matches(lhs, rhs, symbols[0], fam)
        except (lean_net.NetUnsupported, ValueError, KeyError, TypeError, AttributeError):
            d = None
        if d is not None:
            found = (fam, d)
            break
    if found is None:
        return None
    fam, d = found
    ns = fam.ns
    hd = f"(by norm_num : 0 < {d})" if d.isdigit() else "hd"
    lits: list[str] = []
    for k in range(CHECKED + 1):
        ex = lean_net._Export(lambda _: "")
        left = ex.labelled(instantiate_symbol(lhs, symbols[0], k)).net.lean()
        right = ex.labelled(instantiate_symbol(rhs, symbols[0], k)).net.lean()
        lits += [
            f"/-- The left side's export at multiplicity {k}. -/",
            f"def litL{k} : Net := {left}",
            "",
            f"/-- The right side's export at multiplicity {k}. -/",
            f"def litR{k} : Net := {right}",
            "",
            f"theorem engL_lit{k} : {ns}.engL {k} = litL{k} := by decide +kernel",
            "",
            f"theorem engR_lit{k} : {ns}.engR {k} = litR{k} := by decide +kernel",
            "",
        ]
    if fam.unit_scalar:
        thm, binder, eq = "engFam", "", f"Equal ({ns}.engE {d} n) 1 ({ns}.engL n) 1 ({ns}.engR n)"
        note: list[str] = []
    else:
        thm, binder = "engFamS", " (s : ℂ)"
        eq = f"Equal ({ns}.engE {d} n) s ({ns}.engL n) s ({ns}.engR n)"
        note = [
            "  Both sides carry the same scalar at every n; the theorem holds for every",
            "  common scalar s.",
        ]
    if d.isdigit():
        stmt = f"∀ (n : ℕ){binder}, {eq}"
        proof = f"{ns}.{thm} {d} {hd}"
    else:
        stmt = f"∀ ({d} : ℕ), 0 < {d} → ∀ (n : ℕ){binder}, {eq}"
        proof = f"fun {d} hd => {ns}.{thm} {d} hd"
    sc = "1" if fam.unit_scalar else "s"
    deq = f"DEqual ({ns}.engE {d} n) {sc} (famL.famExpand n) {sc} (famR.famExpand n)"
    fproof = f"{fam.fam_ns}.{fam.fam_thm} {d} {hd} n"
    over = "n"
    if not fam.unit_scalar:
        over, fproof = "n s", f"({fproof}).common s"
    if d.isdigit():
        fstmt = f"∀ (n : ℕ){binder}, {deq}"
        fbody = [f"  fun {over} => by rw [famL_eq, famR_eq]; exact {fproof}"]
    else:
        fstmt = f"∀ ({d} : ℕ), 0 < {d} → ∀ (n : ℕ){binder}, {deq}"
        fbody = [f"  fun {d} hd {over} => by rw [famL_eq, famR_eq]; exact {fproof}"]
    fam_lines = [
        "/-- The left side as a boxed diagram. -/",
        f"def famL : FamDiagram := {fam_literal(lhs, d)}",
        "",
        "/-- The right side as a boxed diagram. -/",
        f"def famR : FamDiagram := {fam_literal(rhs, d)}",
        "",
        f"theorem famL_eq : famL = {fam.fam_ns}.D0 := rfl",
        "",
        f"theorem famR_eq : famR = {fam.fam_ns}.D1 := rfl",
        "",
        f"theorem {name}_diagrams : {fstmt} :=",
        *fbody,
        "",
    ]
    lines = [
        "/-",
        "  ArchytasZX proof export. Both sides at multiplicity n are the networks",
        f"  {ns}.engL n and {ns}.engR n over {ns}.engE d n (their exports at",
        f"  n = 0 … {CHECKED} below, checked by decide); {ns}.{thm} proves them equal.",
        *note,
        "  Both boxed sides as FamDiagram literals (famL, famR), checked equal to",
        f"  {fam.fam_ns}.D0 and {fam.fam_ns}.D1 by rfl; {fam.fam_ns}.{fam.fam_thm} proves their",
        "  expansions at every n the same tensor.",
        "-/",
        "",
        "import ArchytasZX",
        "",
        f"namespace ArchytasZX.Export.{fam.tag}",
        "",
        "open ArchytasZX",
        "",
        *lits,
        f"theorem {name} : {stmt} :=",
        f"  {proof}",
        "",
        *fam_lines,
        f"end ArchytasZX.Export.{fam.tag}",
        "",
    ]
    return restated("\n".join(lines), name, (lhs, rhs), {symbols[0]: "n", d: d})
