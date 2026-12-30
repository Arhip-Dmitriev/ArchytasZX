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

"""A library of stated lemmas: named identities between two diagrams over one symbol.

Each lemma is proved once, with the symbol formal, by its own prover or by
:func:`~archytaszx.semantics.decide.decide_general` with no oracle sample, and kept with its
kernel theorem (:func:`proved`). An instance at a value of the symbol (:func:`instance`) is a
kernel theorem by symbolic contraction of the instantiated sides; :func:`rewrite` finds an
instance's left side inside a larger diagram through cut wires and replaces it by the right
side under :func:`~archytaszx.semantics.kernel.congr`.

:func:`expose_by_insertion` splits spiders off a peeled copy and inserts identities
(:data:`SPLIT_BIND`, four F boxes, a triangle pair) until the hypothesis reads through cut
wires; :func:`induct_by_insertion` proves a lemma by induction over such exposures, and
:func:`induct_by_copies` a value-count family whose peeled copies meet by a :data:`COPIES`
lemma (:func:`close_rests`).
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import pairwise
from typing import TYPE_CHECKING, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp, simplify
from archytaszx.algebra.dimension import Dim, DimensionError
from archytaszx.algebra.phase import INDEX, Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import (
    DIM_BINDER,
    DIM_SPLITTER,
    FOURIER_BOX,
    X_SPIDER,
    Z_SPIDER,
    GeneratorType,
)
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef

if TYPE_CHECKING:
    from archytaszx.semantics.induction import CutRegion
    from archytaszx.semantics.kernel import Theorem


class LemmaError(Exception):
    """A lemma is unknown, unproved, or has no instance where one was asked for."""


@dataclass(frozen=True, slots=True)
class Lemma:
    """A named identity ``build(e)[0] = build(e)[1]`` for every value ``e`` of ``symbol``,
    proved by ``prove`` (both sides formal to a kernel theorem) when given; with
    ``proves_instances``, ``prove`` also proves the sides at any value."""

    name: str
    symbol: str
    statement: str
    build: Callable[[sp.Expr], tuple[Diagram, Diagram]]
    prove: Callable[[Diagram, Diagram, str], object] | None = None
    values: Callable[[Diagram], list[sp.Expr]] | None = None
    proves_instances: bool = False


def _out(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.OUTPUT, index)


def _in(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.INPUT, index)


def _shift(d: Diagram, dim: Dim, sign: int) -> NodeId:
    """An X(1 -> 1) over ``dim`` with phase ``-sign k / dim``: the shift by ``sign``."""
    rule = Phase(-sign * INDEX / dim.to_sympy()) if sign else None
    return d.add_node(X_SPIDER, [dim], [dim], phase=PhaseVector(dim, rule=rule))


def _carry_sides(p: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: (top, low) bound by B(2, 2^p), shifted by one over 2^(p + 1), split by
    S(2, 2^p). Right: F on top; the bound register shifted by one, weight -1 off index 0,
    shifted back, scalar -1 (a sign at the all-ones index); F^3 on top; low shifted by one
    over 2^p."""
    two = Dim(2)
    low = Dim.from_sympy(2**p)
    reg = Dim.from_sympy(2 ** (p + 1))

    left = Diagram()
    b = left.add_node(DIM_BINDER, [two, low], [reg])
    x = _shift(left, reg, 1)
    s = left.add_node(DIM_SPLITTER, [reg], [two, low])
    left.add_wire(_out(b), _in(x))
    left.add_wire(_out(x), _in(s))
    left.set_boundary_inputs([_in(b, 0), _in(b, 1)])
    left.set_boundary_outputs([_out(s, 0), _out(s, 1)])

    right = Diagram()
    f = right.add_node(FOURIER_BOX, [two], [two])
    rb = right.add_node(DIM_BINDER, [two, low], [reg])
    u = _shift(right, reg, 1)
    g = right.add_node(
        Z_SPIDER, [reg], [reg], phase=PhaseVector(reg, weight_rule=Scalar(sp.Integer(-1)))
    )
    v = _shift(right, reg, -1)
    rs = right.add_node(DIM_SPLITTER, [reg], [two, low])
    f1, f2, f3 = (right.add_node(FOURIER_BOX, [two], [two]) for _ in range(3))
    lx = _shift(right, low, 1)
    for a, z in ((f, rb), (rb, u), (u, g), (g, v), (v, rs), (f1, f2), (f2, f3)):
        right.add_wire(_out(a), _in(z))
    right.add_wire(_out(rs, 0), _in(f1))
    right.add_wire(_out(rs, 1), _in(lx))
    right.set_boundary_inputs([_in(f), _in(rb, 1)])
    right.set_boundary_outputs([_out(f3), _out(lx)])
    right.set_scalar(Scalar(sp.Integer(-1)))
    return left, right


CARRY_SHIFT = Lemma(
    name="carry_shift",
    symbol="p",
    statement=(
        "the shift by one over 2^(p + 1), with the top bit and the low 2^p register bound by "
        "B(2, 2^p), is the top bit flipped when the low register is all ones, then the low "
        "register shifted by one over 2^p"
    ),
    build=_carry_sides,
)

_AND_LEFT = """
count p
c = Z(1 -> 2, literal 2)
t = T(literal 2)
z = Z(1 -> 1, literal 2)
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
wire c.out1 -- t.in0, t.out0 -- z.in0, c.out0 -- b.in0, h.out0 -- b.in1
repeat p as V index m: c, t, b
chain V: b.out0 -> b.in1
inputs c.in0
outputs b.out0, z.out0
"""

_AND_RIGHT = """
count p
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
zt = Z(0 -> 1, literal 2)
bb = B(literal 2, literal 2^p)
u = X(1 -> 1, literal 2^(p + 1)) phase{k: -k/2^(p + 1)}
g = Z(1 -> 1, literal 2^(p + 1)) weight{k: -1}
v = X(1 -> 1, literal 2^(p + 1)) phase{k: k/2^(p + 1)}
ss = S(literal 2, literal 2^p)
f = F(literal 2)
tr = T(literal 2)
wire h.out0 -- b.in1, b.out0 -- bb.in1, zt.out0 -- bb.in0, bb.out0 -- u.in0, u.out0 -- g.in0
wire g.out0 -- v.in0, v.out0 -- ss.in0, ss.out0 -- f.in0, f.out0 -- tr.in0
repeat p as V index m: b
chain V: b.out0 -> b.in1
inputs b.in0
outputs ss.out1, tr.out0
scalar -1/sqrt(2)
"""


def _and_sides(p: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: p bits, each copied into a triangle gathered by one Z spider (the AND wire), and
    bound by a B chain into a 2^p register. Right: the bits bound into the register, then
    (|0> + [register all ones] |1>) on the AND wire: the register bound under |+>, shifted by
    one over 2^(p + 1), sign -1 off index 0, shifted back, split, F then T on the top wire,
    scalar -1/sqrt(2)."""
    return _dsl_sides(_AND_LEFT, _AND_RIGHT, p)


def _dsl_sides(left: str, right: str, p: sp.Expr) -> tuple[Diagram, Diagram]:
    """The DSL texts ``left`` and ``right`` parsed, the count ``p`` renamed to ``p``'s value;
    fresh copies of the pair memoised in :data:`_PARSED`."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.induction import rename_multiplicity

    value = sp.sympify(p).xreplace(
        {s: Mult.symbol(s.name).to_sympy() for s in sp.sympify(p).free_symbols}
    )
    key = (left, right, value)
    if key not in _PARSED:
        out: list[Diagram] = []
        for text in (left, right):
            diagram = parse_dsl(text)
            if value != Mult.symbol("p").to_sympy():
                diagram = rename_multiplicity(diagram, "p", Mult._from_expr(value))
            out.append(diagram)
        _PARSED[key] = (out[0], out[1])
    a, b = _PARSED[key]
    return a.copy(), b.copy()


_PARSED: dict[tuple[str, str, sp.Expr], tuple[Diagram, Diagram]] = {}
"""Both sides built by :func:`_dsl_sides`, keyed by the two texts and the count's value."""


AND_REGISTER = Lemma(
    name="and_register",
    symbol="p",
    statement=(
        "p bits copied into triangles gathered by one Z spider give |0> + AND |1>, which is "
        "|0> + [register all ones] |1> on the bits bound into a 2^p register"
    ),
    build=_and_sides,
)

_GATED_LEFT = _AND_LEFT.replace("z = Z(1 -> 1, literal 2)", "z = Z(2 -> 1, literal 2)").replace(
    "inputs c.in0", "inputs c.in0, z.in1"
)

_GATED_RIGHT = (
    _AND_RIGHT.replace("tr = T(literal 2)", "tr = T(literal 2)\nzz = Z(2 -> 1, literal 2)")
    .replace("f.out0 -- tr.in0", "f.out0 -- tr.in0, tr.out0 -- zz.in0")
    .replace("inputs b.in0", "inputs b.in0, zz.in1")
    .replace("outputs ss.out1, tr.out0", "outputs ss.out1, zz.out0")
)

AND_GATED = Lemma(
    name="and_gated",
    symbol="p",
    statement=("and_register with the gathering Z spider taking one more input, on both sides"),
    build=lambda p: _dsl_sides(_GATED_LEFT, _GATED_RIGHT, p),
)

_SPLIT_LEFT = """
count p
s = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
c = Z(1 -> 2, literal 2)
t = T(literal 2)
z = Z(2 -> 1, literal 2)
wire s.out0 -- c.in0, c.out1 -- t.in0, t.out0 -- z.in0, s.out1 -- e.in0
repeat p as U index m: s, c, t
chain U: s.in0 -> s.out1
inputs s.in0, z.in1
outputs c.out0, z.out0
"""

_SPLIT_RIGHT = """
count p
zt = Z(0 -> 1, literal 2)
bb = B(literal 2, literal 2^p)
u = X(1 -> 1, literal 2^(p + 1)) phase{k: -k/2^(p + 1)}
g = Z(1 -> 1, literal 2^(p + 1)) weight{k: -1}
v = X(1 -> 1, literal 2^(p + 1)) phase{k: k/2^(p + 1)}
ss = S(literal 2, literal 2^p)
f = F(literal 2)
tr = T(literal 2)
zz = Z(2 -> 1, literal 2)
s = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire zt.out0 -- bb.in0, bb.out0 -- u.in0, u.out0 -- g.in0, g.out0 -- v.in0, v.out0 -- ss.in0
wire ss.out0 -- f.in0, f.out0 -- tr.in0, tr.out0 -- zz.in0, ss.out1 -- s.in0, s.out1 -- e.in0
repeat p as U index m: s
chain U: s.in0 -> s.out1
inputs bb.in1, zz.in1
outputs s.out0, zz.out0
scalar -1/sqrt(2)
"""

AND_SPLIT = Lemma(
    name="and_split",
    symbol="p",
    statement=(
        "a 2^p register split by an S chain into p bits, each copied into a triangle gathered "
        "with one more input by one Z spider, is the register tested for all ones as in "
        "and_register, then split"
    ),
    build=lambda p: _dsl_sides(_SPLIT_LEFT, _SPLIT_RIGHT, p),
)

_ZERO_LEFT = """
count p
r = B(literal 2, literal 2^(m + 1))
zr = X(0 -> 1, literal 2)
wire zr.out0 -- r.in0
repeat p as R index m: r, zr
chain R: r.out0 -> r.in1
inputs r.in1
outputs r.out0
"""

_ZERO_RIGHT = """
count p
zr = X(0 -> 1, literal 2^p)
r = B(literal 2^p, literal 2)
wire zr.out0 -- r.in0
inputs r.in1
outputs r.out0
"""

ZERO_REGISTER = Lemma(
    name="zero_register",
    symbol="p",
    statement=(
        "a bit bound under p zero bits by a B chain is the bit bound under one zero 2^p register"
    ),
    build=lambda p: _dsl_sides(_ZERO_LEFT, _ZERO_RIGHT, p),
)


def _radix_dims(value: sp.Expr) -> tuple[Dim, Dim]:
    """The top and low dimensions ``(s, t)`` of a :data:`COOLEY_TUKEY` value: a pair ``(s, t)``,
    or ``t`` alone with ``s`` the formal symbol ``d``."""
    if isinstance(value, sp.Tuple):
        return Dim.from_sympy(value[0]), Dim.from_sympy(value[1])
    return Dim.symbol("d"), Dim.from_sympy(value)


def _cooley_tukey_sides(
    value: sp.Expr, amount: int = 1, shifted: bool = True
) -> tuple[Diagram, Diagram]:
    """Left: (top, low) of dims ``(s, t)`` bound by B(s, t), shifted by ``amount`` over ``s*t``,
    split by S(s, t). Right: F on top, a Z spider of phase ``amount k/(s t)`` with two pair
    legs, F^3; low through a Z spider, shifted by ``amount`` over ``t``, through a Z spider; pair
    phases ``x y/(s t)`` from the top spider to the low input spider and ``-x y/(s t)`` to the
    low output spider. Without ``shifted``, no phase and a wire for each shift."""
    from archytaszx.algebra.phase import INDEX2, PairPhase
    from archytaszx.diagram.generators import PAIR_PHASE

    top, low = _radix_dims(value)
    reg = Dim.from_sympy(top.to_sympy() * low.to_sympy())
    whole = reg.to_sympy()

    left = Diagram()
    b = left.add_node(DIM_BINDER, [top, low], [reg])
    end = b
    if shifted:
        end = _shift(left, reg, amount)
        left.add_wire(_out(b), _in(end))
    s = left.add_node(DIM_SPLITTER, [reg], [top, low])
    left.add_wire(_out(end), _in(s))
    left.set_boundary_inputs([_in(b, 0), _in(b, 1)])
    left.set_boundary_outputs([_out(s, 0), _out(s, 1)])

    right = Diagram()
    f = right.add_node(FOURIER_BOX, [top], [top])
    m = right.add_node(
        Z_SPIDER,
        [top],
        [top, top, top],
        phase=PhaseVector(top, rule=Phase(amount * INDEX / whole)) if amount else None,
    )
    f1, f2, f3 = (right.add_node(FOURIER_BOX, [top], [top]) for _ in range(3))
    zi = right.add_node(Z_SPIDER, [low, low], [low])
    end = zi
    if shifted:
        end = _shift(right, low, amount)
        right.add_wire(_out(zi), _in(end))
    zo = right.add_node(Z_SPIDER, [low, low], [low])
    p0, p1 = (
        right.add_node(
            PAIR_PHASE,
            [top],
            [low],
            phase=PairPhase(low, top, Phase(sign * INDEX * INDEX2 / whole)),
        )
        for sign in (1, -1)
    )
    for a, i, z, j in (
        (f, 0, m, 0),
        (m, 0, f1, 0),
        (f1, 0, f2, 0),
        (f2, 0, f3, 0),
        (m, 1, p0, 0),
        (p0, 0, zi, 1),
        (m, 2, p1, 0),
        (p1, 0, zo, 1),
        (end, 0, zo, 0),
    ):
        right.add_wire(_out(a, i), _in(z, j))
    right.set_boundary_inputs([_in(f), _in(zi)])
    right.set_boundary_outputs([_out(f3), _out(zo)])
    return left, right


def _cooley_tukey_values(diagram: Diagram) -> list[sp.Expr]:
    """``(s, t)`` per binder B(s, t) of ``diagram`` feeding an X(1 -> 1) over ``s*t``."""
    partners = _partners(diagram)
    found: list[sp.Expr] = []
    for node_id, node in sorted(diagram.nodes.items()):
        if node.generator_type is not DIM_BINDER:
            continue
        nxt = partners.get(_out(node_id))
        if nxt is None or diagram.nodes[nxt.node_id].generator_type is not X_SPIDER:
            continue
        value = sp.Tuple(node.inputs[0].dim.to_sympy(), node.inputs[1].dim.to_sympy())
        if value not in found:
            found.append(value)
    return found


COOLEY_TUKEY = Lemma(
    name="cooley_tukey",
    symbol="t",
    statement=(
        "the shift by one over s*t, with the top s register and the low t register bound by "
        "B(s, t), is the low register shifted by one over t, its input and output values read "
        "into pair phases x y/(s t) and -x y/(s t) against the Fourier side of the top register, "
        "which carries phase k/(s t)"
    ),
    build=_cooley_tukey_sides,
    values=_cooley_tukey_values,
)


def _two_shifts(top: Dim, low: Dim) -> Diagram:
    """B(s, t), the shift by one over ``s*t``, S(s, t), twice in series."""
    reg = Dim.from_sympy(top.to_sympy() * low.to_sympy())
    out = Diagram()
    ends: list[tuple[NodeId, NodeId]] = []
    for _ in range(2):
        b = out.add_node(DIM_BINDER, [top, low], [reg])
        x = _shift(out, reg, 1)
        s = out.add_node(DIM_SPLITTER, [reg], [top, low])
        out.add_wire(_out(b), _in(x))
        out.add_wire(_out(x), _in(s))
        ends.append((b, s))
    (b1, s1), (b2, s2) = ends
    out.add_wire(_out(s1, 0), _in(b2, 0))
    out.add_wire(_out(s1, 1), _in(b2, 1))
    out.set_boundary_inputs([_in(b1, 0), _in(b1, 1)])
    out.set_boundary_outputs([_out(s2, 0), _out(s2, 1)])
    return out


def _prove_two_shift(left: Diagram, right: Diagram, _symbol: str) -> object:
    """``left = right`` for :data:`COOLEY_TUKEY_2` at the binder dims of ``left``: ``left`` =
    two shift-by-one blocks (symbolic contraction), :data:`COOLEY_TUKEY` rewritten on each,
    the result = ``right`` by symbolic contraction."""
    from archytaszx.semantics import kernel

    binder = next(n for n in left.nodes.values() if n.generator_type is DIM_BINDER)
    middle = _two_shifts(binder.inputs[0].dim, binder.inputs[1].dim)
    theorem = kernel.contraction(left, middle)
    for _ in range(2):
        step = cast("kernel.Theorem | None", rewrite(theorem.rhs, COOLEY_TUKEY))
        if step is None:
            raise LemmaError("cooley_tukey does not apply to a shift-by-one block")
        theorem = kernel.trans(theorem, step)
    return kernel.trans(theorem, kernel.contraction(theorem.rhs, right))


COOLEY_TUKEY_2 = Lemma(
    name="cooley_tukey_2",
    symbol="t",
    statement=(
        "the shift by two over s*t, with the top s register and the low t register bound by "
        "B(s, t), is the low register shifted by two over t, its input and output values read "
        "into pair phases x y/(s t) and -x y/(s t) against the Fourier side of the top register, "
        "which carries phase 2 k/(s t)"
    ),
    build=lambda value: _cooley_tukey_sides(value, 2),
    prove=_prove_two_shift,
    values=_cooley_tukey_values,
    proves_instances=True,
)


def _binder_values(
    diagram: Diagram, path: Sequence[object], flipped: bool = False
) -> list[sp.Expr]:
    """``(s, t)`` per binder B(s, t) of ``diagram`` (B(t, s) when ``flipped``) followed on its
    output by single-output nodes of the generator types ``path``."""
    partners = _partners(diagram)
    found: list[sp.Expr] = []
    for node_id, node in sorted(diagram.nodes.items()):
        if node.generator_type is not DIM_BINDER:
            continue
        at: NodeId | None = node_id
        for kind in path:
            nxt = None if at is None else partners.get(_out(at))
            at = nxt.node_id if nxt is not None else None
            if at is None or diagram.nodes[at].generator_type is not kind:
                at = None
                break
        if at is None:
            continue
        dims = [port.dim.to_sympy() for port in node.inputs]
        value = sp.Tuple(*(reversed(dims) if flipped else dims))
        if value not in found:
            found.append(value)
    return found


def _contracted(left: Diagram, right: Diagram, _symbol: str) -> object:
    """``left = right`` by :func:`~archytaszx.semantics.kernel.contraction`."""
    from archytaszx.semantics import kernel

    return kernel.contraction(left, right)


def _shift_amount(phase: PhaseVector | None, whole: sp.Expr) -> int | None:
    """The integer ``a`` of an X spider's phase ``-a k/whole``, else None."""
    if phase is None:
        return None
    if phase.is_weighted or phase.entries():
        return None
    if phase.rule is None:
        return 0
    amount = simplify(-phase.rule.to_sympy_turns() * whole / INDEX)
    return int(amount) if amount.is_Integer else None


def _shift_sides(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """:func:`_cooley_tukey_sides` at a value ``(s, t, amount)``, or at ``t`` and amount 3."""
    if isinstance(value, sp.Tuple):
        return _cooley_tukey_sides(sp.Tuple(value[0], value[1]), int(value[2]))
    return _cooley_tukey_sides(value, 3)


def _shift_values(diagram: Diagram) -> list[sp.Expr]:
    """``(s, t, a)`` per binder B(s, t) of ``diagram`` feeding a shift by an integer ``a``, not
    1 or 2, over ``s*t``."""
    partners = _partners(diagram)
    found: list[sp.Expr] = []
    for node_id, node in sorted(diagram.nodes.items()):
        if node.generator_type is not DIM_BINDER:
            continue
        nxt = partners.get(_out(node_id))
        if nxt is None or diagram.nodes[nxt.node_id].generator_type is not X_SPIDER:
            continue
        amount = _shift_amount(diagram.nodes[nxt.node_id].phase, node.outputs[0].dim.to_sympy())
        if amount is None or amount in (1, 2):
            continue
        value = sp.Tuple(*(port.dim.to_sympy() for port in node.inputs), sp.Integer(amount))
        if value not in found:
            found.append(value)
    return found


COOLEY_TUKEY_N = Lemma(
    name="cooley_tukey_n",
    symbol="t",
    statement=(
        "the shift by a fixed integer a over s*t, with the top s register and the low t register "
        "bound by B(s, t), is the low register shifted by a over t, its input and output values "
        "read into pair phases x y/(s t) and -x y/(s t) against the Fourier side of the top "
        "register, which carries phase a k/(s t)"
    ),
    build=_shift_sides,
    prove=_contracted,
    values=_shift_values,
    proves_instances=True,
)


def _fourier_radix_sides(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: (top, low) of dims ``(s, t)`` bound by B(s, t), F over ``s*t``, split by S(t, s),
    the s output first. Right: F on top into a Z copy, its first leg out, its second through a
    pair phase ``x y/(s t)`` onto a Z spider on low, then F over ``t``."""
    from archytaszx.algebra.phase import INDEX2, PairPhase
    from archytaszx.diagram.generators import PAIR_PHASE

    top, low = _radix_dims(value)
    reg = Dim.from_sympy(top.to_sympy() * low.to_sympy())

    left = Diagram()
    b = left.add_node(DIM_BINDER, [top, low], [reg])
    f = left.add_node(FOURIER_BOX, [reg], [reg])
    s = left.add_node(DIM_SPLITTER, [reg], [low, top])
    left.add_wire(_out(b), _in(f))
    left.add_wire(_out(f), _in(s))
    left.set_boundary_inputs([_in(b, 0), _in(b, 1)])
    left.set_boundary_outputs([_out(s, 1), _out(s, 0)])

    right = Diagram()
    ft = right.add_node(FOURIER_BOX, [top], [top])
    hub = right.add_node(Z_SPIDER, [top], [top, top])
    turns = Phase(INDEX * INDEX2 / reg.to_sympy())
    pair = right.add_node(PAIR_PHASE, [top], [low], phase=PairPhase(low, top, turns))
    zi = right.add_node(Z_SPIDER, [low, low], [low])
    fl = right.add_node(FOURIER_BOX, [low], [low])
    right.add_wire(_out(ft), _in(hub))
    right.add_wire(_out(hub, 1), _in(pair))
    right.add_wire(_out(pair), _in(zi, 1))
    right.add_wire(_out(zi), _in(fl))
    right.set_boundary_inputs([_in(ft), _in(zi)])
    right.set_boundary_outputs([_out(hub), _out(fl)])
    return left, right


FOURIER_RADIX = Lemma(
    name="fourier_radix",
    symbol="t",
    statement=(
        "F over s*t between B(s, t) and S(t, s) is F over s on the top input, whose value is the "
        "low output and is read into a pair phase x y/(s t) against the low input, and F over t "
        "on the low input, whose value is the top output"
    ),
    build=_fourier_radix_sides,
    prove=_contracted,
    values=lambda diagram: _binder_values(diagram, (FOURIER_BOX, DIM_SPLITTER)),
    proves_instances=True,
)


def _inverse_radix_sides(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: (low, top) of dims ``(s, t)`` bound by B(t, s), three F over ``s*t``, split by
    S(s, t). Right: the s input into a Z copy, its first leg through three F, its second through
    a pair phase ``-x y/(s t)`` onto a Z spider after three F over ``t`` on the t input."""
    from archytaszx.algebra.phase import INDEX2, PairPhase
    from archytaszx.diagram.generators import PAIR_PHASE

    top, low = _radix_dims(value)
    reg = Dim.from_sympy(top.to_sympy() * low.to_sympy())

    def cube(d: Diagram, start: PortRef | None, dim: Dim) -> tuple[NodeId, NodeId]:
        nodes = [d.add_node(FOURIER_BOX, [dim], [dim]) for _ in range(3)]
        if start is not None:
            d.add_wire(start, _in(nodes[0]))
        for a, z in pairwise(nodes):
            d.add_wire(_out(a), _in(z))
        return nodes[0], nodes[-1]

    left = Diagram()
    b = left.add_node(DIM_BINDER, [low, top], [reg])
    _first, last = cube(left, _out(b), reg)
    s = left.add_node(DIM_SPLITTER, [reg], [top, low])
    left.add_wire(_out(last), _in(s))
    left.set_boundary_inputs([_in(b, 1), _in(b, 0)])
    left.set_boundary_outputs([_out(s, 0), _out(s, 1)])

    right = Diagram()
    hub = right.add_node(Z_SPIDER, [top], [top, top])
    _first, ft = cube(right, _out(hub, 0), top)
    turns = Phase(-INDEX * INDEX2 / reg.to_sympy())
    pair = right.add_node(PAIR_PHASE, [top], [low], phase=PairPhase(low, top, turns))
    first, fl = cube(right, None, low)
    zo = right.add_node(Z_SPIDER, [low, low], [low])
    right.add_wire(_out(hub, 1), _in(pair))
    right.add_wire(_out(fl), _in(zo, 0))
    right.add_wire(_out(pair), _in(zo, 1))
    right.set_boundary_inputs([_in(hub), _in(first)])
    right.set_boundary_outputs([_out(ft), _out(zo)])
    return left, right


INVERSE_RADIX = Lemma(
    name="inverse_radix",
    symbol="t",
    statement=(
        "F^3 over s*t between B(t, s) and S(s, t) is F^3 over s on the low input, whose value is "
        "read into a pair phase -x y/(s t) against the low output, and F^3 over t on the top input"
    ),
    build=_inverse_radix_sides,
    prove=_contracted,
    values=lambda diagram: _binder_values(
        diagram, (FOURIER_BOX, FOURIER_BOX, FOURIER_BOX, DIM_SPLITTER), flipped=True
    ),
    proves_instances=True,
)

RADIX_PASS = Lemma(
    name="radix_pass",
    symbol="t",
    statement=(
        "B(s, t) then S(s, t) is, on the top wire, F, a Z spider and F^3, and on the low wire two "
        "Z spiders taking pair phases x y/(s t) and -x y/(s t) from the top Z spider"
    ),
    build=lambda value: _cooley_tukey_sides(value, 0, shifted=False),
    prove=_contracted,
    values=lambda diagram: _binder_values(diagram, (DIM_SPLITTER,)),
    proves_instances=True,
)


def _pair_wires_sides(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: B(s, t) then S(s, t). Right: a Z(1 -> 1) on each wire."""
    left, _right = _cooley_tukey_sides(value, 0, shifted=False)
    right = Diagram()
    ends = [right.add_node(Z_SPIDER, [dim], [dim]) for dim in _radix_dims(value)]
    right.set_boundary_inputs([_in(z) for z in ends])
    right.set_boundary_outputs([_out(z) for z in ends])
    return left, right


PAIR_WIRES = Lemma(
    name="pair_wires",
    symbol="t",
    statement="B(s, t) then S(s, t) is the identity on both wires",
    build=_pair_wires_sides,
    prove=_contracted,
    values=lambda diagram: _binder_values(diagram, (DIM_SPLITTER,)),
    proves_instances=True,
)


def _low_first(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """The sides of :data:`PAIR_WIRES` with the low wire first."""
    left, right = _pair_wires_sides(value)
    for side in (left, right):
        side.set_boundary_inputs(side.boundary_inputs[::-1])
        side.set_boundary_outputs(side.boundary_outputs[::-1])
    return left, right


PAIR_WIRES_LOW = Lemma(
    name="pair_wires_low",
    symbol="t",
    statement="B(s, t) then S(s, t) is the identity on both wires, the low wire written first",
    build=_low_first,
    prove=_contracted,
    values=lambda diagram: _binder_values(diagram, (DIM_SPLITTER,)),
    proves_instances=True,
)


def _radix_values(diagram: Diagram) -> list[sp.Expr]:
    """The symbolic multiplicities ``m`` of the chain boxes of ``diagram`` holding a leg of
    dimension ``d^e`` (``d`` the dimension symbol), in box order."""
    base = Dim.symbol("d").to_sympy()
    found: list[sp.Expr] = []
    for _box_id, box in sorted(diagram.bang_boxes.items()):
        value = box.multiplicity.to_sympy()
        if not box.links or not value.free_symbols or value in found:
            continue
        dims = (
            p.dim.to_sympy()
            for n in box.node_scope
            for p in (*diagram.nodes[n].inputs, *diagram.nodes[n].outputs)
        )
        if any(e.is_Pow and e.base == base for e in dims):
            found.append(value)
    return found


_ROW_BIND_LEFT = """
dim d
count p
zy = Z(1 -> 2, d)
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
pq = Zp(in: [d], out: [d^p]) phase{x, y: x*y/d^(p+1)}
zr = Z(2 -> 1, d^p)
wire h.out0 -- b.in0, b.out0 -- zr.in0, zy.out1 -- pq.in0, pq.out0 -- zr.in1
repeat p as V index j: b
chain V: b.out0 -> b.in0
inputs zy.in0, b.in1
outputs zy.out0, zr.out0
"""

_ROW_BIND_RIGHT = """
dim d
count p
zy = Z(1 -> 2, d)
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
zi = Z(2 -> 1, d)
pa = Zp(1 -> 1, d) phase{x, y: x*y/d^(j+2)}
wire h.out0 -- b.in0, zi.out0 -- b.in1, zy.out1 -- pa.in0, pa.out0 -- zi.in1
repeat p as V index j: b
repeat p as W index j: zi, pa
align W with V
chain V: b.out0 -> b.in0
inputs zy.in0, zi.in0
outputs zy.out0, b.out0
"""

ROW_BIND = Lemma(
    name="row_bind",
    symbol="p",
    statement=(
        "a pair phase x y/d^(p + 1) between a d wire and the d^p register bound from p digits "
        "by a B(d^j, d) chain is one pair phase x y/d^(j + 2) on each digit j before the chain"
    ),
    build=lambda p: _dsl_sides(_ROW_BIND_LEFT, _ROW_BIND_RIGHT, p),
    values=_radix_values,
)

_ROW_SPLIT_LEFT = """
dim d
count p
zy = Z(1 -> 2, d)
zr = Z(2 -> 1, d^p)
s = S(d^j, d)
e = Z(1 -> 0, literal 1)
pq = Zp(in: [d], out: [d^p]) phase{x, y: -x*y/d^(p+1)}
wire zr.out0 -- s.in0, s.out0 -- e.in0, zy.out1 -- pq.in0, pq.out0 -- zr.in1
repeat p as U index j: s
chain U: s.in0 -> s.out0
inputs zy.in0, zr.in0
outputs zy.out0, s.out1
"""

_ROW_SPLIT_RIGHT = """
dim d
count p
zy = Z(1 -> 2, d)
s = S(d^j, d)
e = Z(1 -> 0, literal 1)
zo = Z(2 -> 1, d)
pa = Zp(1 -> 1, d) phase{x, y: -x*y/d^(j+2)}
wire s.out1 -- zo.in0, zy.out1 -- pa.in0, pa.out0 -- zo.in1, s.out0 -- e.in0
repeat p as U index j: s
repeat p as W index j: zo, pa
align W with U
chain U: s.in0 -> s.out0
inputs zy.in0, s.in0
outputs zy.out0, zo.out0
"""

ROW_SPLIT = Lemma(
    name="row_split",
    symbol="p",
    statement=(
        "a pair phase -x y/d^(p + 1) between a d wire and a d^p register split into p digits by "
        "an S(d^j, d) chain is one pair phase -x y/d^(j + 2) on each digit j after the chain"
    ),
    build=lambda p: _dsl_sides(_ROW_SPLIT_LEFT, _ROW_SPLIT_RIGHT, p),
    values=_radix_values,
)

_TOP_BIND_LEFT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b0 = B(literal 1, d)
b = B(d^(j + 1), d)
wire h.out0 -- b0.in0, b0.out0 -- b.in0
repeat p as V index j: b
chain V: b.out0 -> b.in0
inputs b0.in1, b.in1
outputs b.out0
"""

_TOP_BIND_RIGHT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
top = B(d, d^p)
wire h.out0 -- b.in0, b.out0 -- top.in1
repeat p as V index j: b
chain V: b.out0 -> b.in0
inputs top.in0, b.in1
outputs top.out0
"""

TOP_BIND = Lemma(
    name="top_bind",
    symbol="p",
    statement=(
        "a top digit bound by B(1, d), then p digits by a B(d^(j + 1), d) chain, is the p digits "
        "bound by a B(d^j, d) chain under the top digit by B(d, d^p)"
    ),
    build=lambda p: _dsl_sides(_TOP_BIND_LEFT, _TOP_BIND_RIGHT, p),
    prove=lambda left, right, index: induct_by_insertion(left, right, index),
    values=_radix_values,
)

_TOP_SPLIT_LEFT = """
dim d
count p
s = S(d^(j + 1), d)
s0 = S(literal 1, d)
e = Z(1 -> 0, literal 1)
wire s.out0 -- s0.in0, s0.out0 -- e.in0
repeat p as U index j: s
chain U: s.in0 -> s.out0
inputs s.in0
outputs s0.out1, s.out1
"""

_TOP_SPLIT_RIGHT = """
dim d
count p
top = S(d, d^p)
s = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire top.out1 -- s.in0, s.out0 -- e.in0
repeat p as U index j: s
chain U: s.in0 -> s.out0
inputs top.in0
outputs top.out0, s.out1
"""

TOP_SPLIT = Lemma(
    name="top_split",
    symbol="p",
    statement=(
        "a d^(p + 1) register split into p digits by an S(d^(j + 1), d) chain and the top digit "
        "by S(1, d) is the top digit split off by S(d, d^p), the rest by an S(d^j, d) chain"
    ),
    build=lambda p: _dsl_sides(_TOP_SPLIT_LEFT, _TOP_SPLIT_RIGHT, p),
    prove=lambda left, right, index: induct_by_insertion(left, right, index),
    values=_radix_values,
)

_LOW_SPLIT_LEFT = """
dim d
count p
s = S(d, d^(j + 1))
s0 = S(d, literal 1)
e = Z(1 -> 0, literal 1)
wire s.out1 -- s0.in0, s0.out1 -- e.in0
repeat p as U index j: s
chain U: s.in0 -> s.out1
inputs s.in0
outputs s0.out0, s.out0
"""

_LOW_SPLIT_RIGHT = """
dim d
count p
low = S(d^p, d)
s = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire low.out0 -- s.in0, s.out1 -- e.in0
repeat p as U index j: s
chain U: s.in0 -> s.out1
inputs low.in0
outputs low.out1, s.out0
"""

LOW_SPLIT = Lemma(
    name="low_split",
    symbol="p",
    statement=(
        "a d^(p + 1) register split into p digits by an S(d, d^(j + 1)) chain and the low digit "
        "by S(d, 1) is the low digit split off by S(d^p, d), the rest by an S(d, d^j) chain"
    ),
    build=lambda p: _dsl_sides(_LOW_SPLIT_LEFT, _LOW_SPLIT_RIGHT, p),
    prove=lambda left, right, index: induct_by_insertion(left, right, index),
    values=_radix_values,
)

_LOW_BIND_LEFT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b0 = B(d, literal 1)
b = B(d, d^(j + 1))
wire h.out0 -- b0.in1, b0.out0 -- b.in1
repeat p as V index j: b
chain V: b.out0 -> b.in1
inputs b0.in0, b.in0
outputs b.out0
"""

_LOW_BIND_RIGHT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
low = B(d^p, d)
wire h.out0 -- b.in1, b.out0 -- low.in0
repeat p as V index j: b
chain V: b.out0 -> b.in1
inputs low.in1, b.in0
outputs low.out0
"""

LOW_BIND = Lemma(
    name="low_bind",
    symbol="p",
    statement=(
        "a low digit bound by B(d, 1), then p digits by a B(d, d^(j + 1)) chain, is the p digits "
        "bound by a B(d, d^j) chain over the low digit by B(d^p, d)"
    ),
    build=lambda p: _dsl_sides(_LOW_BIND_LEFT, _LOW_BIND_RIGHT, p),
    prove=lambda left, right, index: induct_by_insertion(left, right, index),
    values=_radix_values,
)

_BOUND_DIGITS = """
count {n}
h = Z(0 -> 1, literal 1)
b = B({d}^j, {d})
s = S({d}^j, {d})
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- s.in0, s.out0 -- e.in0
repeat {n} as V index j: b
chain V: b.out0 -> b.in0
repeat {n} as U index j: s
chain U: s.in0 -> s.out0
inputs b.in1
outputs s.out1
"""


def bound_digits(dim: Dim, index: str) -> Diagram:
    """``index`` digits over ``dim`` bound by a B(dim^j, dim) chain, digit 0 the top one, and
    split again by an S(dim^j, dim) chain."""
    from archytaszx.repl.parser import parse_dsl

    value = dim.to_sympy()
    token = f"literal {value}" if value.is_Integer else str(value)
    return parse_dsl(_BOUND_DIGITS.format(n=index, d=token))


_RADIX_ADD_LEFT = """
dim d
count p
ba = B(d, d^p)
bb = B(d, d^p)
z = Z(1 -> 2, d^(p + 1))
x = X(2 -> 1, d^(p + 1))
sa = S(d, d^p)
sb = S(d, d^p)
wire ba.out0 -- z.in0, z.out0 -- sa.in0, z.out1 -- x.in1, bb.out0 -- x.in0, x.out0 -- sb.in0
inputs ba.in0, ba.in1, bb.in0, bb.in1
outputs sa.out0, sa.out1, sb.out0, sb.out1
"""

_RADIX_ADD_RIGHT = """
dim d
count p
za = Z(1 -> 2, d)
fa = F(d)
fb = F(d)
hub = Z(2 -> 4, d)
g1 = F(d)
g2 = F(d)
g3 = F(d)
zl = Z(1 -> 2, d^p)
xl = X(2 -> 1, d^p)
rb = Z(2 -> 1, d^p)
pb = Zp(in: [d], out: [d^p]) phase{x, y: x*y/d^(p+1)}
ra = Z(2 -> 1, d^p)
pa = Zp(in: [d], out: [d^p]) phase{x, y: x*y/d^(p+1)}
rs = Z(2 -> 1, d^p)
ps = Zp(in: [d], out: [d^p]) phase{x, y: -x*y/d^(p+1)}
wire za.out0 -- fa.in0, fa.out0 -- hub.in1, fb.out0 -- hub.in0, hub.out0 -- g1.in0
wire g1.out0 -- g2.in0, g2.out0 -- g3.in0, hub.out1 -- ps.in0, ps.out0 -- rs.in1
wire hub.out2 -- pa.in0, pa.out0 -- ra.in1, hub.out3 -- pb.in0, pb.out0 -- rb.in1
wire rb.out0 -- xl.in0, zl.out1 -- xl.in1, zl.out0 -- ra.in0, xl.out0 -- rs.in0
inputs za.in0, zl.in0, fb.in0, rb.in0
outputs za.out1, ra.out0, g3.out0, rs.out0
"""

RADIX_ADD = Lemma(
    name="radix_add",
    symbol="p",
    statement=(
        "a d^(p + 1) adder on registers bound from a top digit and a d^p register by B(d, d^p), "
        "split by S(d, d^p), is the d^p adder on the low registers and, on the top digits, F "
        "into a Z hub, F^3 out, the hub read into pair phases x y/d^(p + 1) against the low "
        "addend before the adder and the low copied register after it, and -x y/d^(p + 1) "
        "against the low sum"
    ),
    build=lambda p: _dsl_sides(_RADIX_ADD_LEFT, _RADIX_ADD_RIGHT, p),
    values=_radix_values,
)

ROW_SPLIT_UP = Lemma(
    name="row_split_up",
    symbol="p",
    statement=(
        "a pair phase x y/d^(p + 1) between a d wire and a d^p register split into p digits by "
        "an S(d^j, d) chain is one pair phase x y/d^(j + 2) on each digit j after the chain"
    ),
    build=lambda p: _dsl_sides(
        _ROW_SPLIT_LEFT.replace("-x*y", "x*y"), _ROW_SPLIT_RIGHT.replace("-x*y", "x*y"), p
    ),
    values=_radix_values,
)

LIBRARY: tuple[Lemma, ...] = (
    CARRY_SHIFT,
    AND_REGISTER,
    AND_GATED,
    AND_SPLIT,
    ZERO_REGISTER,
    COOLEY_TUKEY,
    COOLEY_TUKEY_2,
    ROW_BIND,
    ROW_SPLIT,
    TOP_BIND,
    TOP_SPLIT,
    RADIX_ADD,
    ROW_SPLIT_UP,
    COOLEY_TUKEY_N,
    FOURIER_RADIX,
    LOW_SPLIT,
    INVERSE_RADIX,
    LOW_BIND,
)

_SPLIT_BIND_LEFT = """
count p
s = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
wire s.out1 -- e.in0, h.out0 -- b.in1, s.out0 -- b.in0
repeat p as U index m: s
chain U: s.in0 -> s.out1
repeat p as V index m: b
chain V: b.out0 -> b.in1
align U with V
inputs s.in0
outputs b.out0
"""

_SPLIT_BIND_RIGHT = """
count p
z = Z(1 -> 1, literal 2^p)
inputs z.in0
outputs z.out0
"""

SPLIT_BIND = Lemma(
    name="split_bind",
    symbol="p",
    statement=(
        "a 2^p register split by an S chain into p bits and bound back by an aligned B chain is "
        "the identity"
    ),
    build=lambda p: _dsl_sides(_SPLIT_BIND_LEFT, _SPLIT_BIND_RIGHT, p),
)

INSERTIONS: tuple[Lemma, ...] = (SPLIT_BIND,)


_QFT_LEFT = """
dim d
count p
a = Z(2 -> 1, d)
f = F(d)
c = Z(1 -> 2, d)
w = Zp(1 -> 1, d) phase{x, y: d^(j - m - 1)*x*y}
wire a.out0 -- f.in0, f.out0 -- c.in0, c.out1 -- w.in0, w.out0 -- a.in1
repeat p as C index j: a, f, c
pairs P of C index m: w
left P: c.out1
right P: a.in1
inputs a.in0
outputs c.out0
"""

_QFT_RIGHT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
f = F(d^p)
t = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in0, b.out0 -- f.in0, f.out0 -- t.in0, t.out1 -- e.in0
repeat p as V index j: b
chain V: b.out0 -> b.in0
repeat p as U index j: t
chain U: t.in0 -> t.out1
inputs b.in1
outputs t.out0
"""

_INVERSE_QFT_LEFT = """
dim d
count p
c = Z(1 -> 2, d)
f0 = F(d)
f1 = F(d)
f2 = F(d)
a = Z(2 -> 1, d)
w = Zp(1 -> 1, d) phase{x, y: -d^(j - m - 1)*x*y}
wire c.out0 -- f0.in0, f0.out0 -- f1.in0, f1.out0 -- f2.in0, f2.out0 -- a.in0
wire c.out1 -- w.in0, w.out0 -- a.in1
repeat p as C index j: c, f0, f1, f2, a
pairs P of C index m: w
left P: c.out1
right P: a.in1
inputs c.in0
outputs a.out0
"""

_INVERSE_QFT_RIGHT = """
dim d
count p
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
f0 = F(d^p)
f1 = F(d^p)
f2 = F(d^p)
t = S(d^j, d)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- f0.in0, f0.out0 -- f1.in0, f1.out0 -- f2.in0
wire f2.out0 -- t.in0, t.out0 -- e.in0
repeat p as V index j: b
chain V: b.out0 -> b.in1
repeat p as U index j: t
chain U: t.in0 -> t.out0
inputs b.in0
outputs t.out1
"""

_LOW_SPLIT_BIND_LEFT = """
dim d
count p
s = S(d, d^j)
e = Z(1 -> 0, literal 1)
h = Z(0 -> 1, literal 1)
b = B(d, d^j)
wire s.out1 -- e.in0, h.out0 -- b.in1, s.out0 -- b.in0
repeat p as U index j: s
chain U: s.in0 -> s.out1
repeat p as V index j: b
chain V: b.out0 -> b.in1
align V with U
inputs s.in0
outputs b.out0
"""

_TOP_SPLIT_BIND_LEFT = """
dim d
count p
s = S(d^j, d)
e = Z(1 -> 0, literal 1)
h = Z(0 -> 1, literal 1)
b = B(d^j, d)
wire s.out0 -- e.in0, h.out0 -- b.in0, s.out1 -- b.in1
repeat p as U index j: s
chain U: s.in0 -> s.out0
repeat p as V index j: b
chain V: b.out0 -> b.in0
align V with U
inputs s.in0
outputs b.out0
"""

_LOW_SPLIT_BIND_RIGHT = """
dim d
count p
z = Z(1 -> 1, d^p)
inputs z.in0
outputs z.out0
"""


def _pair_counts(diagram: Diagram) -> list[sp.Expr]:
    """The symbolic multiplicities of the boxes of ``diagram`` that a pair box is over."""
    owners = {box.pair_of for box in diagram.bang_boxes.values() if box.pair_of is not None}
    found: list[sp.Expr] = []
    for owner in sorted(owners):
        value = diagram.bang_boxes[owner].multiplicity.to_sympy()
        if value.is_Symbol and value not in found:
            found.append(value)
    return found


def _windowed(left: Diagram, right: Diagram, index: str) -> object:
    """``left = right`` by :func:`~archytaszx.semantics.radix_window._window_induction` on
    ``right``, reversed."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.radix_window import _window_induction

    return kernel.symm(_window_induction(right, left, index, "k"))


QFT_FOURIER = Lemma(
    name="qft_fourier",
    symbol="p",
    statement=(
        "F on wire j, then the pair phases x_m y_j/d^(m - j + 1) for m > j, over p wires, is F "
        "over d^p with wire 0 the top digit of its input and the low digit of its output"
    ),
    build=lambda p: _dsl_sides(_QFT_LEFT, _QFT_RIGHT, p),
    prove=_windowed,
    values=_pair_counts,
)

INVERSE_QFT_FOURIER = Lemma(
    name="inverse_qft_fourier",
    symbol="p",
    statement=(
        "the pair phases -x_m y_j/d^(m - j + 1) for m > j, then F^3 on wire j, over p wires, is "
        "F^3 over d^p with wire 0 the low digit of its input and the top digit of its output"
    ),
    build=lambda p: _dsl_sides(_INVERSE_QFT_LEFT, _INVERSE_QFT_RIGHT, p),
    prove=_windowed,
    values=_pair_counts,
)

LOW_SPLIT_BIND = Lemma(
    name="low_split_bind",
    symbol="p",
    statement=(
        "a d^p register split by an S(d, d^j) chain, low digit first, and bound back by an "
        "aligned B(d, d^j) chain is the identity"
    ),
    build=lambda p: _dsl_sides(_LOW_SPLIT_BIND_LEFT, _LOW_SPLIT_BIND_RIGHT, p),
    values=_radix_values,
)

TOP_SPLIT_BIND = Lemma(
    name="top_split_bind",
    symbol="p",
    statement=(
        "a d^p register split by an S(d^j, d) chain, top digit first, and bound back by an "
        "aligned B(d^j, d) chain is the identity"
    ),
    build=lambda p: _dsl_sides(_TOP_SPLIT_BIND_LEFT, _LOW_SPLIT_BIND_RIGHT, p),
    values=_radix_values,
)


def _fourier_values(diagram: Diagram) -> list[sp.Expr]:
    """The dimensions of the F boxes of ``diagram`` followed by three more."""
    partners = _partners(diagram)
    found: list[sp.Expr] = []
    for node_id, node in sorted(diagram.nodes.items()):
        at: PortRef | None = _in(node_id)
        for _ in range(4):
            if at is None or diagram.nodes[at.node_id].generator_type is not FOURIER_BOX:
                break
            at = partners.get(_out(at.node_id))
        else:
            value = node.inputs[0].dim.to_sympy()
            if value not in found:
                found.append(value)
    return found


def _four_fourier_sides(value: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: four F over dimension ``value`` in series. Right: a Z(1 -> 1)."""
    theorem = cast("Theorem", _fourier_identity(Dim.from_sympy(value)))
    return theorem.lhs, theorem.rhs


FOUR_FOURIER = Lemma(
    name="four_fourier",
    symbol="d",
    statement="four F over d in series are the identity",
    build=_four_fourier_sides,
    prove=lambda left, _right, _symbol: _fourier_identity(
        next(iter(left.nodes.values())).inputs[0].dim
    ),
    values=_fourier_values,
    proves_instances=True,
)

_DIGIT_PHASE_LEFT = """
dim d
count p
s = S(d, d^j)
e = Z(1 -> 0, literal 1)
w = Z(1 -> 1, d) phase{k: c*d^j*k}
wire s.out1 -- e.in0, s.out0 -- w.in0
repeat p as U index j: s
chain U: s.in0 -> s.out1
repeat p as W index j: w
align W with U
inputs s.in0
outputs w.out0
"""

_DIGIT_PHASE_RIGHT = """
dim d
count p
z = Z(1 -> 1, d^p) phase{k: c*k}
s = S(d, d^j)
e = Z(1 -> 0, literal 1)
wire z.out0 -- s.in0, s.out1 -- e.in0
repeat p as U index j: s
chain U: s.in0 -> s.out1
inputs z.in0
outputs s.out0
"""

DIGIT_PHASE = Lemma(
    name="digit_phase",
    symbol="p",
    statement=(
        "the phases c d^j k_j on the digits of an S(d, d^j) chain over p copies, low digit first, "
        "are the phase c k on its d^p register, for every real c"
    ),
    build=lambda p: _dsl_sides(_DIGIT_PHASE_LEFT, _DIGIT_PHASE_RIGHT, p),
    values=_radix_values,
)


def _unary_turns(node: Node) -> sp.Expr | None:
    """The turns of a Z(1 -> 1)'s phase rule, or None."""
    if node.generator_type is not Z_SPIDER or len(node.inputs) != 1 or len(node.outputs) != 1:
        return None
    rule = None if node.phase is None else getattr(node.phase, "rule", None)
    return None if rule is None else powsimp(rule.to_sympy_turns())


def _factored_sides(factor: sp.Expr, expand: bool, p: sp.Expr) -> tuple[Diagram, Diagram]:
    """Both sides of :data:`DIGIT_PHASE` at ``p`` with ``factor`` for ``c``."""
    from archytaszx.semantics.induction import substitute_parameter

    left, right = DIGIT_PHASE.build(p)
    return (
        substitute_parameter(left, "c", factor, expand=expand),
        substitute_parameter(right, "c", factor, expand=expand),
    )


def _digit_phases(diagram: Diagram) -> Iterator[Lemma]:
    """:data:`DIGIT_PHASE` at the factor ``c`` of each boxed phase rule ``c d^j k`` turns, the
    factor expanded, then as written."""
    from archytaszx.semantics import kernel

    for box in diagram.bang_boxes.values():
        if len(box.node_scope) != 1 or box.links or box.index is None:
            continue
        node = diagram.nodes[next(iter(box.node_scope))]
        turns = _unary_turns(node)
        if turns is None:
            continue
        at = next((s for s in turns.free_symbols if s.name == box.index), None)
        if at is None:
            continue
        written = powsimp(turns / (node.inputs[0].dim.to_sympy() ** at * INDEX))
        for factor, expand in ((sp.expand(written), True), (written, False)):
            if factor.free_symbols & {at, INDEX}:
                continue

            def prove(
                _left: Diagram,
                _right: Diagram,
                _symbol: str,
                factor: sp.Expr = factor,
                expand: bool = expand,
            ) -> object:
                theorem = cast("Theorem", proved(DIGIT_PHASE))
                return kernel.phase_instance(theorem, "c", factor, normalize=True, expand=expand)

            yield Lemma(
                name=f"digit_phase, c = {factor}" + ("" if expand else " as written"),
                symbol="p",
                statement=DIGIT_PHASE.statement,
                build=partial(_factored_sides, factor, expand),
                prove=prove,
                values=_radix_values,
            )


def _fourier_phase_sides(dim: Dim, factor: sp.Expr, _value: sp.Expr) -> tuple[Diagram, Diagram]:
    """Left: F, Z(1 -> 1) with the phase ``factor k``, three F over ``dim``. Right: X(1 -> 1)
    with the phase ``- factor k``."""
    left, right = Diagram(), Diagram()

    def spider(d: Diagram, kind: GeneratorType, sign: int) -> NodeId:
        return d.add_node(
            kind,
            [dim],
            [dim],
            phase=PhaseVector(dim, rule=Phase(powsimp(sp.expand(sign * factor * INDEX)))),
        )

    row = [left.add_node(FOURIER_BOX, [dim], [dim]), spider(left, Z_SPIDER, 1)]
    row += [left.add_node(FOURIER_BOX, [dim], [dim]) for _ in range(3)]
    for a, b in pairwise(row):
        left.add_wire(_out(a), _in(b))
    left.set_boundary_inputs([_in(row[0])])
    left.set_boundary_outputs([_out(row[-1])])
    x = spider(right, X_SPIDER, -1)
    right.set_boundary_inputs([_in(x)])
    right.set_boundary_outputs([_out(x)])
    return left, right


def _fourier_phases(diagram: Diagram) -> Iterator[Lemma]:
    """For each unboxed Z(1 -> 1) with a phase ``c k`` between F boxes: F, the phase and three F
    over ``D`` are the X spider with the phase ``-c k``, by contraction (``c D`` an integer)."""
    boxed = {n for box in diagram.bang_boxes.values() for n in box.node_scope}
    partners = _partners(diagram)
    for node_id, node in sorted(diagram.nodes.items()):
        turns = None if node_id in boxed else _unary_turns(node)
        ends = (partners.get(_in(node_id)), partners.get(_out(node_id)))
        if turns is None or any(
            e is None or diagram.nodes[e.node_id].generator_type is not FOURIER_BOX for e in ends
        ):
            continue
        factor, dim = sp.expand(turns / INDEX), node.inputs[0].dim
        if INDEX in factor.free_symbols:
            continue
        yield Lemma(
            name=f"fourier_phase over {dim}, c = {factor}",
            symbol="d",
            statement="F, the phase c k and three F over D are an X spider with the phase -c k",
            build=partial(_fourier_phase_sides, dim, factor),
            prove=_contracted,
            values=lambda _diagram: [Dim.symbol("d").to_sympy()],
            proves_instances=True,
        )


def _spider_sides(
    kind: GeneratorType, dim: Dim, turns: sp.Expr, expanded: sp.Expr, _value: sp.Expr
) -> tuple[Diagram, Diagram]:
    """One spider with one input, one output and the phase ``turns``; the same with
    ``expanded``."""
    out: list[Diagram] = []
    for rule in (turns, expanded):
        d = Diagram()
        x = d.add_node(kind, [dim], [dim], phase=PhaseVector(dim, rule=Phase(rule)))
        d.set_boundary_inputs([_in(x)])
        d.set_boundary_outputs([_out(x)])
        out.append(d)
    return out[0], out[1]


def _expanded_phases(diagram: Diagram) -> Iterator[Lemma]:
    """For each unboxed Z or X with one input, one output and a phase rule that is not expanded:
    the spider with the rule expanded, by contraction."""
    boxed = {n for box in diagram.bang_boxes.values() for n in box.node_scope}
    for node_id, node in sorted(diagram.nodes.items()):
        rule = None if node.phase is None else getattr(node.phase, "rule", None)
        if node_id in boxed or rule is None or len(node.inputs) != 1 or len(node.outputs) != 1:
            continue
        if node.generator_type not in (Z_SPIDER, X_SPIDER):
            continue
        dim, turns = node.inputs[0].dim, rule.to_sympy_turns()
        expanded = powsimp(sp.expand(turns))
        if Phase(expanded) == rule:
            continue
        yield Lemma(
            name=f"expanded phase {turns} of {node.generator_type.name} over {dim}",
            symbol="d",
            statement="a spider with its phase expanded",
            build=partial(_spider_sides, node.generator_type, dim, turns, expanded),
            prove=_contracted,
            values=lambda _diagram: [Dim.symbol("d").to_sympy()],
            proves_instances=True,
        )


def phase_lemmas(diagram: Diagram) -> tuple[Lemma, ...]:
    """The expanded phase, digit phase and Fourier phase lemmas at the phases of ``diagram``."""
    return (*_expanded_phases(diagram), *_digit_phases(diagram), *_fourier_phases(diagram))


REGISTERS: tuple[Lemma, ...] = (
    QFT_FOURIER,
    INVERSE_QFT_FOURIER,
    LOW_SPLIT_BIND,
    TOP_SPLIT_BIND,
    FOUR_FOURIER,
)


def lemma(name: str) -> Lemma:
    """The library, insertion, register or per-copy lemma called ``name``."""
    for entry in (*LIBRARY, *INSERTIONS, *REGISTERS, *COPIES):
        if entry.name == name:
            return entry
    raise LemmaError(f"no lemma named {name!r}")


def sides(entry: Lemma, value: sp.Expr | None = None) -> tuple[Diagram, Diagram]:
    """Both sides of ``entry`` at ``value``, or with the symbol formal."""
    symbol = Dim.symbol(entry.symbol).to_sympy()
    return entry.build(symbol if value is None else sp.sympify(value))


_PROVED: dict[str, object] = {}


def proved(entry: Lemma) -> object:
    """The kernel theorem of ``entry`` with its symbol formal, proved on first use by its
    ``prove``, else by :func:`~archytaszx.semantics.decide.decide_general` with no oracle
    sample."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import EqualityVerdict, decide_general

    if entry.name in _PROVING:
        raise LemmaError(f"lemma {entry.name} is being proved")
    if entry.name not in _PROVED:
        _PROVING.add(entry.name)
        try:
            left, right = sides(entry)
            if entry.prove is not None:
                _PROVED[entry.name] = entry.prove(left, right, entry.symbol)
            else:
                decision = decide_general(left, right, samples=[], value_check=False)
                if decision.verdict is not EqualityVerdict.EQUAL:
                    raise LemmaError(f"lemma {entry.name} is not proved: {decision.verdict.value}")
                _PROVED[entry.name] = kernel.from_decision(decision, left, right)
        finally:
            _PROVING.discard(entry.name)
    return _PROVED[entry.name]


_PROVING: set[str] = set()


def _substituted(
    entry: Lemma, theorem: object, value: sp.Expr, left: Diagram, right: Diagram
) -> object | None:
    """``left = right`` by :func:`~archytaszx.semantics.kernel.subst` of ``theorem`` at
    ``symbol = s + c`` (``value`` one symbol plus an integer, the symbol a box multiplicity of
    ``theorem``; a negative ``c`` holds for ``s >= -c``) between isomorphisms; else None."""
    from archytaszx.diagram.bangbox import free_mult_symbols
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import DecideGrammarError
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, Clause

    t = cast("kernel.Theorem", theorem)
    symbols = sorted(value.free_symbols, key=lambda s: str(s.name))
    if len(symbols) != 1 or entry.symbol not in free_mult_symbols(t.lhs):
        return None
    offset = sp.expand(value - symbols[0])
    if not offset.is_Integer:
        return None
    clause = Clause(entry.symbol, MULTIPLICITY, SHIFT, a=1, c=int(offset), fresh=symbols[0].name)
    try:
        moved = kernel.subst(t, clause)
        return kernel.trans(
            kernel.iso(left, moved.lhs), kernel.trans(moved, kernel.iso(moved.rhs, right))
        )
    except (kernel.KernelError, DecideGrammarError):
        return None


def _renamed(
    entry: Lemma, theorem: object, value: sp.Expr, left: Diagram, right: Diagram
) -> object | None:
    """``left = right`` by :func:`~archytaszx.semantics.kernel.instance` of ``theorem`` at
    ``symbol = value`` between isomorphisms; else None."""
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics import kernel

    t = cast("kernel.Theorem", theorem)
    try:
        moved = kernel.instance(t, entry.symbol, Mult._from_expr(value))
        return kernel.trans(
            kernel.iso(left, moved.lhs), kernel.trans(moved, kernel.iso(moved.rhs, right))
        )
    except kernel.KernelError:
        return None


def instance(entry: Lemma, value: sp.Expr) -> object:
    """The kernel theorem of ``entry`` at ``value``, by substitution into its proved theorem, by
    symbolic contraction or path sums of both sides, for a lemma with its own prover by
    :func:`~archytaszx.semantics.kernel.instance` of its proved theorem, else by a decision with
    no oracle sample; at ``value = s - c`` it holds for ``s >= c``."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import EqualityVerdict, decide_general

    theorem = proved(entry)
    left, right = sides(entry, value)
    shifted = _substituted(entry, theorem, sp.sympify(value), left, right)
    if shifted is not None:
        return shifted
    if entry.proves_instances and entry.prove is not None:
        return entry.prove(left, right, entry.symbol)
    try:
        return kernel.contraction(left, right)
    except kernel.KernelError as exc:
        try:
            return kernel.path_sum(left, right)
        except kernel.KernelError:
            pass
        renamed = (
            None
            if entry.prove is None
            else _renamed(entry, theorem, sp.sympify(value), left, right)
        )
        if renamed is not None:
            return renamed
        decision = decide_general(left, right, samples=[], value_check=False)
        if decision.verdict is not EqualityVerdict.EQUAL:
            raise LemmaError(f"lemma {entry.name} at {value}: {exc}") from exc
        try:
            return kernel.from_decision(decision, left, right)
        except kernel.KernelError as again:
            raise LemmaError(f"lemma {entry.name} at {value}: {again}") from again


def _values(diagram: Diagram, entry: Lemma) -> list[sp.Expr]:
    """``entry``'s own ``values`` of ``diagram``, else the symbolic values ``e``, ``e - 1`` and
    ``e - 2`` of its symbol for each dimension ``2^e`` of ``diagram``, in order of first
    appearance."""
    if entry.values is not None:
        return entry.values(diagram)
    found: list[sp.Expr] = []
    for _node_id, node in sorted(diagram.nodes.items()):
        for port in (*node.inputs, *node.outputs):
            expr = port.dim.to_sympy()
            if expr.is_Pow and expr.base == 2 and expr.exp.free_symbols:
                for value in (expr.exp, sp.expand(expr.exp - 1), sp.expand(expr.exp - 2)):
                    if value not in found:
                        found.append(value)
    return found


def _regions(diagram: Diagram, pattern: Diagram) -> Iterator[frozenset[NodeId]]:
    """Node sets of ``diagram`` holding ``pattern``'s generator types in its counts and joined
    by wires as ``pattern``'s nodes are."""
    nodes = sorted(pattern.nodes)
    candidates = [
        [
            n
            for n in sorted(diagram.nodes)
            if diagram.nodes[n].generator_type is pattern.nodes[p].generator_type
        ]
        for p in nodes
    ]
    adjacency = {(w.a.node_id, w.b.node_id) for w in diagram.wires}
    adjacency |= {(b, a) for a, b in adjacency}
    pattern_edges = {(w.a.node_id, w.b.node_id) for w in pattern.wires}
    seen: set[frozenset[NodeId]] = set()

    def extend(chosen: list[NodeId]) -> Iterator[list[NodeId]]:
        if len(chosen) == len(nodes):
            yield chosen
            return
        position = len(chosen)
        for n in candidates[position]:
            if n in chosen:
                continue
            ok = all(
                (chosen[nodes.index(a)], n) in adjacency
                for a, b in pattern_edges
                if b == nodes[position] and a in nodes[:position]
            ) and all(
                (n, chosen[nodes.index(b)]) in adjacency
                for a, b in pattern_edges
                if a == nodes[position] and b in nodes[:position]
            )
            if ok:
                yield from extend([*chosen, n])

    for chosen in extend([]):
        region = frozenset(chosen)
        if region not in seen:
            seen.add(region)
            yield region


def rewrite(diagram: Diagram, entry: Lemma) -> object | None:
    """``diagram = diagram'`` by :func:`~archytaszx.semantics.kernel.congr` of an instance of
    ``entry`` whose left side ``diagram`` holds through cut wires, ``diagram'`` holding its
    right side there; None when no instance is found."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import find_cut_region

    for value in _values(diagram, entry):
        try:
            left, _right = sides(entry, value)
        except DimensionError:
            continue
        for region in _regions(diagram, left):
            cut = find_cut_region(diagram, region, left)
            if cut is None:
                continue
            theorem = instance(entry, value)
            try:
                return kernel.congr(theorem, diagram, cut)  # type: ignore[arg-type]
            except kernel.KernelError:
                continue
    return None


def rewrite_all(diagram: Diagram) -> object:
    """``diagram = diagram'`` by :func:`rewrite` with each library lemma in turn, each as long
    as it applies, at most ``_MAX_REWRITES`` times (reflexivity when none applies)."""
    from archytaszx.semantics import kernel

    theorem = kernel.refl(diagram)
    for entry in LIBRARY:
        for _ in range(_MAX_REWRITES):
            if entry.name in _PROVING:
                break
            try:
                step = cast("kernel.Theorem | None", rewrite(theorem.rhs, entry))
            except LemmaError:
                break
            if step is None:
                break
            theorem = kernel.trans(theorem, step)
    return theorem


_MAX_REWRITES = 4


def _owner_cores(diagram: Diagram, index: str) -> frozenset[NodeId] | None:
    """The union of the chain cores (scope, and the nodes off it reached from its link-in ends
    without passing a scope node) of every chain box of ``diagram`` carrying ``index``; None
    when there is none or a core's head meets its tail."""
    from archytaszx.diagram.bangbox import index_owners
    from archytaszx.semantics.induction import box_core

    owners = [b for b in index_owners(diagram, index) if diagram.bang_boxes[b].links]
    if not owners:
        return None
    region: frozenset[NodeId] = frozenset()
    for owner in owners:
        core = box_core(diagram, owner)
        if core is None:
            return None
        region |= core
    return region


def close_by_cores(a: Diagram, b: Diagram, index: str) -> object:
    """``a = b`` by an isomorphism, else by
    :func:`~archytaszx.semantics.kernel.local_contraction` over the chain cores of the boxes
    carrying ``index`` (:func:`_owner_cores`), read on ``a`` as an open diagram."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import _open_region

    try:
        return kernel.iso(a, b)
    except kernel.KernelError:
        pass
    region_a, region_b = _owner_cores(a, index), _owner_cores(b, index)
    if region_a is None or region_b is None:
        raise kernel.KernelError("no chain cores carrying the index on both sides")
    return kernel.local_contraction(a, region_a, b, region_b, _open_region(a, region_a))


def close_with_lemmas(replaced: Diagram, target: Diagram, source: Diagram, index: str) -> object:
    """``replaced = target`` (``target`` the joint peel of ``source``'s boxes carrying
    ``index``): library lemmas rewritten on ``replaced`` (:func:`rewrite_all`), and on
    ``target`` as it is or re-peeled with every first-peeling chain box peeling its last copy
    (:func:`~archytaszx.semantics.kernel.repeel`), the two results closed by
    :func:`close_by_cores`."""
    from archytaszx.diagram.bangbox import index_owners, peels_first
    from archytaszx.semantics import kernel

    there = cast("kernel.Theorem", rewrite_all(replaced))
    firsts = frozenset(b for b in index_owners(source, index) if peels_first(source.bang_boxes[b]))
    starts = [kernel.refl(target)]
    if firsts:
        try:
            moved = kernel.repeel(source, index, frozenset(), firsts)
            if kernel._same(moved.lhs, target):
                starts.insert(0, moved)
        except kernel.KernelError:
            pass
    reasons: list[str] = []
    for start in starts:
        back = kernel.trans(start, cast("kernel.Theorem", rewrite_all(start.rhs)))
        try:
            middle = cast("kernel.Theorem", close_by_cores(there.rhs, back.rhs, index))
        except kernel.KernelError as exc:
            reasons.append(str(exc))
            continue
        return kernel.trans(there, kernel.trans(middle, kernel.symm(back)))
    raise kernel.KernelError("lemma window: " + ("; ".join(reasons) or "no lemma applies"))


def _partners(diagram: Diagram) -> dict[PortRef, PortRef]:
    """Each wired port of ``diagram`` mapped to the port at the wire's other end."""
    out: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        out[wire.a], out[wire.b] = wire.b, wire.a
    return out


def _wire(diagram: Diagram, a: PortRef, b: PortRef) -> None:
    """``a`` and ``b`` wired, the output end first."""
    if a.direction is Direction.INPUT:
        a, b = b, a
    diagram.add_wire(a, b)


def _split_off(
    diagram: Diagram, v: NodeId, moved: frozenset[PortRef], via: PortRef
) -> tuple[Diagram, NodeId, NodeId, NodeId]:
    """``diagram`` with spider ``v`` as three spiders of its type in series: a phaseless leaf
    holding ``via``'s wire and the legs ``moved``, a phaseless 1 -> 1 middle, and a hub with
    ``v``'s phase and other legs, ``via``'s place wired to the middle; and leaf, middle, hub."""
    if any(v in box.node_scope for box in diagram.bang_boxes.values()):
        raise LemmaError("a boxed spider")
    node = diagram.nodes[v]
    partner = _partners(diagram)
    out = diagram.copy()
    dirs = (Direction.INPUT, Direction.OUTPUT)
    keep = {d: [i for i in range(len(node.legs(d))) if PortRef(v, d, i) not in moved] for d in dirs}
    hub = out.add_node(
        node.generator_type,
        [node.inputs[i].dim for i in keep[Direction.INPUT]],
        [node.outputs[i].dim for i in keep[Direction.OUTPUT]],
        phase=node.phase,
    )
    hub_of = {PortRef(v, d, i): PortRef(hub, d, j) for d in dirs for j, i in enumerate(keep[d])}
    legs = {
        d: [r for r in (via, *sorted(moved, key=PortRef.sort_key)) if r.direction is d]
        for d in dirs
    }
    dim = node.legs(via.direction)[via.index].dim
    toward = Direction.OUTPUT if via.direction is Direction.INPUT else Direction.INPUT
    leaf = out.add_node(
        node.generator_type,
        [node.inputs[r.index].dim for r in legs[Direction.INPUT]]
        + [dim] * (toward is Direction.INPUT),
        [node.outputs[r.index].dim for r in legs[Direction.OUTPUT]]
        + [dim] * (toward is Direction.OUTPUT),
    )
    leaf_of = {r: PortRef(leaf, d, j) for d in dirs for j, r in enumerate(legs[d])}
    mid = out.add_node(node.generator_type, [dim], [dim])
    for wire in list(out.wires):
        if v in (wire.a.node_id, wire.b.node_id):
            out.remove_wire(wire.a, wire.b)
    for leg, far in sorted(partner.items(), key=lambda item: item[0].sort_key()):
        if leg.node_id == v:
            if far.node_id == v:
                raise LemmaError("a spider with a self-loop")
            _wire(out, leaf_of.get(leg) or hub_of[leg], far)
    _wire(out, PortRef(leaf, toward, len(legs[toward])), PortRef(mid, via.direction, 0))
    _wire(out, PortRef(mid, toward, 0), hub_of[via])
    out.set_boundary_inputs([leaf_of.get(r) or hub_of.get(r, r) for r in diagram.boundary_inputs])
    out.set_boundary_outputs([leaf_of.get(r) or hub_of.get(r, r) for r in diagram.boundary_outputs])
    out.remove_node(v)
    return out, leaf, mid, hub


def _fusion(diagram: Diagram, a: NodeId, b: NodeId) -> tuple[object, NodeId]:
    """``diagram = diagram'`` by spider fusion of ``a`` and ``b``, and the fused node."""
    from archytaszx.rewrite.engine import apply
    from archytaszx.rewrite.match import FusionMatch
    from archytaszx.rewrite.rules_library import SPIDER_FUSION
    from archytaszx.semantics import kernel

    for match in SPIDER_FUSION.pattern.find_matches(diagram):
        if isinstance(match, FusionMatch) and {match.a_id, match.b_id} == {a, b}:
            step = apply(diagram, SPIDER_FUSION, match).step
            (fused,) = step.new_node_ids
            return kernel.rule(diagram, step), fused
    raise LemmaError("the spiders do not fuse")


def _split_theorem(
    diagram: Diagram, split: Diagram, leaf: NodeId, mid: NodeId, hub: NodeId
) -> object:
    """``diagram = split`` for a :func:`_split_off` result: two spider fusions, reversed."""
    from archytaszx.semantics import kernel

    first, fused = _fusion(split, mid, hub)
    t = cast("kernel.Theorem", first)
    second, _ = _fusion(t.rhs, leaf, fused)
    whole = kernel.trans(t, cast("kernel.Theorem", second))
    return kernel.symm(kernel.trans(whole, kernel.iso(whole.rhs, diagram)))


def _fourier_identity(dim: Dim) -> object:
    """Four F boxes over ``dim`` in series = a phaseless Z(1 -> 1), by Fourier cancellation."""
    from archytaszx.rewrite.engine import apply
    from archytaszx.rewrite.rules_library import FOURIER_CANCELLATION
    from archytaszx.semantics import kernel

    chain = Diagram()
    boxes = [chain.add_node(FOURIER_BOX, [dim], [dim]) for _ in range(4)]
    for a, b in pairwise(boxes):
        chain.add_wire(_out(a), _in(b))
    chain.set_boundary_inputs([_in(boxes[0])])
    chain.set_boundary_outputs([_out(boxes[-1])])
    for match in FOURIER_CANCELLATION.pattern.find_matches(chain):
        return kernel.rule(chain, apply(chain, FOURIER_CANCELLATION, match).step)
    raise LemmaError("no Fourier cancellation")


def _triangle_identity(dim: Dim) -> object:
    """A phaseless Z(1 -> 1) over ``dim`` = Ti, then a Z(1 -> 2) with one leg on a phaseless
    Z effect, then T, by symbolic contraction."""
    from archytaszx.diagram.generators import TRIANGLE, TRIANGLE_INVERSE
    from archytaszx.semantics import kernel

    plain = Diagram()
    z = plain.add_node(Z_SPIDER, [dim], [dim])
    plain.set_boundary_inputs([_in(z)])
    plain.set_boundary_outputs([_out(z)])
    pair = Diagram()
    ti = pair.add_node(TRIANGLE_INVERSE, [dim], [dim])
    c = pair.add_node(Z_SPIDER, [dim], [dim, dim])
    e = pair.add_node(Z_SPIDER, [dim], [])
    t = pair.add_node(TRIANGLE, [dim], [dim])
    for a, b in ((_out(ti), _in(c)), (_out(c, 0), _in(e)), (_out(c, 1), _in(t))):
        pair.add_wire(a, b)
    pair.set_boundary_inputs([_in(ti)])
    pair.set_boundary_outputs([_out(t)])
    return kernel.contraction(plain, pair)


def _inserted(
    diagram: Diagram, mid: NodeId, hub: NodeId, kind: str
) -> tuple[object, frozenset[NodeId], frozenset[NodeId]]:
    """``diagram = diagram'`` with the Z(1 -> 1) ``mid`` replaced by an identity of ``kind``
    (``split_bind``: :data:`SPLIT_BIND`; ``fourier``: four F boxes; ``triangle``:
    :func:`_triangle_identity`), the inserted nodes on ``hub``'s side (the B chain; the last F
    box; T and the Z(1 -> 2)) and the other inserted nodes."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import find_cut_region

    dim = diagram.nodes[mid].inputs[0].dim
    if kind == "split_bind":
        expr = dim.to_sympy()
        if not (expr.is_Pow and expr.base == 2 and expr.exp.free_symbols):
            raise LemmaError("not a register of symbolic width")
        identity = kernel.symm(cast("kernel.Theorem", instance(SPLIT_BIND, expr.exp)))
    elif kind == "triangle":
        identity = cast("kernel.Theorem", _triangle_identity(dim))
    else:
        identity = kernel.symm(cast("kernel.Theorem", _fourier_identity(dim)))
    cut = find_cut_region(diagram, frozenset({mid}), identity.lhs)
    if cut is None:
        raise LemmaError("the middle spider is not the identity")
    t = kernel.congr(identity, diagram, cut)
    after = t.rhs
    new = frozenset(after.nodes) - frozenset(diagram.nodes)
    neighbours: dict[NodeId, set[NodeId]] = {n: set() for n in after.nodes}
    for wire in after.wires:
        neighbours[wire.a.node_id].add(wire.b.node_id)
        neighbours[wire.b.node_id].add(wire.a.node_id)
    inner = {n for n in neighbours[hub] if n in new}
    if kind == "split_bind":
        todo = list(inner)
        while todo:
            n = todo.pop()
            for m in neighbours[n]:
                if (
                    m in new
                    and m not in inner
                    and after.nodes[m].generator_type is not DIM_SPLITTER
                ):
                    inner.add(m)
                    todo.append(m)
    elif kind == "triangle":
        inner |= {
            m
            for n in inner
            for m in neighbours[n]
            if m in new and after.nodes[m].generator_type is Z_SPIDER
        }
    return t, frozenset(inner), new - frozenset(inner)


def _insertion_options(
    diagram: Diagram, v: NodeId, copy: frozenset[NodeId]
) -> list[tuple[PortRef, str]]:
    """Per leg of ``v`` wired off ``copy`` to an unboxed node or a chain end: that leg with
    each identity kind fitting its dimension (:func:`_inserted`)."""
    boxed = frozenset(n for box in diagram.bang_boxes.values() for n in box.node_scope)
    ends = frozenset(p for box in diagram.bang_boxes.values() for link in box.links for p in link)
    out: list[tuple[PortRef, str]] = []
    for leg, far in sorted(_partners(diagram).items(), key=lambda item: item[0].sort_key()):
        if leg.node_id != v or far.node_id in copy or (far.node_id in boxed and far not in ends):
            continue
        expr = diagram.nodes[v].legs(leg.direction)[leg.index].dim.to_sympy()
        if expr.is_Pow and expr.base == 2 and expr.exp.free_symbols:
            out.append((leg, "split_bind"))
        if expr == 2:
            out.append((leg, "triangle"))
        out.append((leg, "fourier"))
    return out


def expose_by_insertion(
    peeled: Diagram, copies: Sequence[frozenset[NodeId]], hypothesis: Diagram
) -> tuple[Theorem, CutRegion, frozenset[NodeId]] | None:
    """``peeled = exposed``, the cut reading ``hypothesis`` in ``exposed`` and the copy, for the
    first of ``copies`` that gives one: every unboxed Z spider off the copy wired into it and
    holding no boundary slot split (:func:`_split_off`) on a wire of
    :func:`_insertion_options`, its middle replaced by an identity (:func:`_inserted`), the
    region every node off the copy not reached from the leaves and other inserted nodes
    without passing the copy, a hub or an inner inserted node; None when no choice reads as
    ``hypothesis``."""
    from itertools import product

    from archytaszx.semantics import kernel

    boxed = frozenset(n for box in peeled.bang_boxes.values() for n in box.node_scope)
    slots = frozenset(r.node_id for r in (*peeled.boundary_inputs, *peeled.boundary_outputs))
    partner = _partners(peeled)
    for copy in copies:
        spiders = [
            v
            for v in sorted(peeled.nodes)
            if v not in copy
            and v not in boxed
            and v not in slots
            and peeled.nodes[v].generator_type is Z_SPIDER
            and any(leg.node_id == v and far.node_id in copy for leg, far in partner.items())
        ]
        if not spiders:
            from archytaszx.semantics.induction import find_cut_region

            direct = find_cut_region(peeled, frozenset(peeled.nodes) - copy, hypothesis)
            if direct is not None:
                return kernel.refl(peeled), direct, copy
            continue
        if len(spiders) > _MAX_INSERTED:
            continue
        choices = [_insertion_options(peeled, v, copy) for v in spiders]
        for combo in product(*choices):
            try:
                found = _expose_with(peeled, copy, hypothesis, spiders, combo)
            except (kernel.KernelError, LemmaError, DimensionError):
                continue
            if found is not None:
                return (*found, copy)
    return None


_MAX_INSERTED = 3


def _expose_with(
    peeled: Diagram,
    copy: frozenset[NodeId],
    hypothesis: Diagram,
    spiders: list[NodeId],
    combo: tuple[tuple[PortRef, str], ...],
) -> tuple[Theorem, CutRegion] | None:
    """:func:`expose_by_insertion` at one choice of wire and identity per spider."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import find_cut_region

    theorem = kernel.refl(peeled)
    leaves: set[NodeId] = set()
    blocked: set[NodeId] = set()
    for v, (via, kind) in zip(spiders, combo, strict=True):
        current = theorem.rhs
        moved = frozenset(
            leg
            for leg, far in _partners(current).items()
            if leg.node_id == v and far.node_id in copy
        )
        split, leaf, mid, hub = _split_off(current, v, moved, via)
        step = cast("kernel.Theorem", _split_theorem(current, split, leaf, mid, hub))
        inserted, inner, outer = _inserted(split, mid, hub, kind)
        theorem = kernel.trans(theorem, kernel.trans(step, cast("kernel.Theorem", inserted)))
        leaves |= {leaf, *outer}
        blocked |= {hub, *inner}
    exposed = theorem.rhs
    neighbours: dict[NodeId, set[NodeId]] = {n: set() for n in exposed.nodes}
    for wire in exposed.wires:
        neighbours[wire.a.node_id].add(wire.b.node_id)
        neighbours[wire.b.node_id].add(wire.a.node_id)
    reached = set(copy) | leaves
    todo = list(leaves)
    while todo:
        n = todo.pop()
        for m in neighbours[n]:
            if m not in reached and m not in blocked:
                reached.add(m)
                todo.append(m)
    cut = find_cut_region(exposed, frozenset(exposed.nodes) - frozenset(reached), hypothesis)
    return None if cut is None else (theorem, cut)


def induct_by_insertion(left: Diagram, right: Diagram, index: str) -> object:
    """``left = right`` for every value of ``index`` by
    :func:`~archytaszx.semantics.kernel.induction`: the base by symbolic contraction, one
    side's peeled successor (as it is or re-peeled at its chains' last copies,
    :func:`_repeels`) exposed by :func:`expose_by_insertion` and its hypothesis replaced by the
    other side's, the step closed by :func:`close_by_cores` on the other peeled successor as it
    is or re-peeled; each side tried in turn."""
    from archytaszx.diagram.bangbox import BangBoxError
    from archytaszx.diagram.validate import ValidateError
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import (
        InductionError,
        _fresh_step_symbol,
        copy_candidates,
        replace_cut_region,
    )
    from archytaszx.semantics.prove import (
        InductionSide,
        induction_base,
        induction_hypothesis,
        induction_renamed,
        induction_successor,
    )

    k = _fresh_step_symbol(left, right, index, "k")
    base = kernel.contraction(induction_base(left, index), induction_base(right, index))
    reasons: list[str] = []
    for side, own, other in ((InductionSide.START, left, right), (InductionSide.GOAL, right, left)):
        peeled = induction_successor(own, index, k)
        other_peeled = induction_successor(other, index, k)
        if peeled is None or other_peeled is None:
            reasons.append(f"{side.value}: no single box to peel")
            continue
        own_k, other_k = (induction_hypothesis(d, index, k) for d in (own, other))
        found = None
        for start in _repeels(induction_renamed(own, index, k), peeled, k):
            copy = frozenset(start.rhs.nodes) - frozenset(own_k.nodes)
            candidates = copy_candidates(start.rhs, frozenset(own_k.nodes), copy)
            found = expose_by_insertion(start.rhs, candidates, own_k)
            if found is not None:
                found = (kernel.trans(start, found[0]), found[1], found[2])
                break
        if found is None:
            reasons.append(f"{side.value}: no insertion exposes the hypothesis")
            continue
        expose, cut, _copy = found
        errors = (kernel.KernelError, InductionError, BangBoxError, ValidateError)
        try:
            replaced = replace_cut_region(expose.rhs, cut, own_k, other_k)
        except errors as exc:
            reasons.append(f"{side.value}: {exc}")
            continue
        for back in _repeels(induction_renamed(other, index, k), other_peeled, k):
            try:
                there = cast("kernel.Theorem", close_by_cores(replaced, back.rhs, k))
                step = kernel.trans(there, kernel.symm(back))
                return kernel.induction(
                    left, right, index, k, base, side, expose, cut.region, step, cut=cut
                )
            except errors as exc:
                reasons.append(f"{side.value}: {exc}")
    raise LemmaError("; ".join(reasons))


def _repeels(source: Diagram, peeled: Diagram, index: str) -> list[Theorem]:
    """``peeled = peeled`` and, when a chain box of ``source`` carrying ``index`` peels its
    first copy, ``peeled = p'`` with every such box peeling its last copy
    (:func:`~archytaszx.semantics.kernel.repeel`)."""
    from archytaszx.diagram.bangbox import index_owners, peels_first
    from archytaszx.semantics import kernel

    out: list[Theorem] = [kernel.refl(peeled)]
    firsts = frozenset(b for b in index_owners(source, index) if peels_first(source.bang_boxes[b]))
    if firsts:
        try:
            moved = kernel.repeel(source, index, frozenset(), firsts)
        except kernel.KernelError:
            return out
        if kernel._same(moved.lhs, peeled):
            out.append(kernel.trans(kernel.iso(peeled, moved.lhs), moved))
    return out


_COPY_LEFT = """
count p
g0 = Z(1 -> 2, literal 2)
g1 = Z(1 -> 2, literal 2)
g3 = S(literal 2, literal 2^j)
g4 = Z(1 -> 0, literal 1)
g5 = X(2 -> 1, literal 2)
g6 = X(1 -> 1, literal 2) phase{1: 1/2}
g7 = T(literal 2)
g8 = Z(2 -> 1, literal 2)
g9 = T(literal 2)
g10 = Ti(literal 2)
g11 = X(2 -> 1, literal 2)
wire g3.out1 -- g4.in0, g3.out0 -- g5.in1, g0.out1 -- g5.in0, g5.out0 -- g6.in0
wire g6.out0 -- g7.in0, g7.out0 -- g8.in1, g1.out1 -- g9.in0, g9.out0 -- g8.in0
wire g8.out0 -- g10.in0, g10.out0 -- g11.in1
repeat p as C index j: g0, g3, g5, g6, g7
chain C: g3.in0 -> g3.out1
inputs g0.in0, g1.in0, g11.in0, g3.in0
outputs g1.out0, g0.out0, g11.out0
scalar sqrt(2)
"""

_COPY_RIGHT = """
count p
h = Z(0 -> 1, literal 1)
b = B(literal 2, literal 2^m)
z = Z(1 -> 2, literal 2^p)
xs = X(1 -> 2, literal 2^p)
cap = Z(2 -> 0, literal 2^p)
sr = S(literal 2, literal 2^m)
er = Z(1 -> 0, literal 1)
hr = Z(0 -> 1, literal 1)
br = B(literal 2, literal 2^m)
c = Z(1 -> 2, literal 2)
pb = B(literal 2^p, literal 2)
qb = B(literal 2^(p + 1), literal 2)
g = Z(1 -> 0, literal 2^(p + 2)) phase{3: 1/2}
f0 = F(literal 2)
y = Z(1 -> 2, literal 2)
f1 = F(literal 2)
f2 = F(literal 2)
f3 = F(literal 2)
s = S(literal 2, literal 2^m)
e = Z(1 -> 0, literal 1)
wire h.out0 -- b.in1, b.out0 -- z.in0, z.out0 -- s.in0, s.out1 -- e.in0
wire sr.out1 -- er.in0, sr.out0 -- br.in0, hr.out0 -- br.in1, br.out0 -- cap.in1
wire z.out1 -- xs.in0, xs.out0 -- pb.in0, xs.out1 -- cap.in0, c.out1 -- pb.in1, pb.out0 -- qb.in0
wire y.out1 -- qb.in1, qb.out0 -- g.in0
wire f0.out0 -- y.in0, y.out0 -- f1.in0, f1.out0 -- f2.in0, f2.out0 -- f3.in0
repeat p as V index m: b
chain V: b.out0 -> b.in1
repeat p as UR index m: sr
chain UR: sr.in0 -> sr.out1
repeat p as Q index m: br
chain Q: br.out0 -> br.in1
align UR with Q
repeat p as U index m: s
chain U: s.in0 -> s.out1
inputs b.in0, c.in0, f0.in0, sr.in0
outputs c.out0, s.out0, f3.out0
"""

QRAM_COPY = Lemma(
    name="qram_copy",
    symbol="p",
    statement=(
        "p address bits, each flipped unless it matches the bit of a 2^p register R split by an "
        "S chain, gathered with a data bit through triangles into a controlled flip of the "
        "target, is the address bound into a 2^p register less R (split and bound back), "
        "tested for 0 with the data bit and the Fourier-side target"
    ),
    build=lambda p: _dsl_sides(_COPY_LEFT, _COPY_RIGHT, p),
    prove=induct_by_insertion,
)

COPIES: tuple[Lemma, ...] = (QRAM_COPY,)


def close_rests(a: Diagram, b: Diagram) -> object:
    """``a = b`` by an isomorphism, else by :func:`~archytaszx.semantics.kernel.congr` of a
    :data:`COPIES` instance whose left side ``a`` holds through cut wires, :data:`SPLIT_BIND`
    rewritten on the result as long as it applies, and :func:`close_by_cores` over a free
    multiplicity's chain cores."""
    from archytaszx.diagram.bangbox import free_mult_symbols
    from archytaszx.semantics import kernel
    from archytaszx.semantics.induction import find_cut_region

    try:
        return kernel.iso(a, b)
    except kernel.KernelError:
        pass
    reasons: list[str] = []
    for entry in COPIES:
        for value in _values(a, entry):
            try:
                lhs, _rhs = sides(entry, value)
            except DimensionError:
                continue
            for region in _regions(a, lhs):
                cut = find_cut_region(a, region, lhs)
                if cut is None:
                    continue
                try:
                    theorem = kernel.congr(cast("kernel.Theorem", instance(entry, value)), a, cut)
                except (kernel.KernelError, LemmaError) as exc:
                    reasons.append(str(exc))
                    continue
                for _ in range(_MAX_REWRITES):
                    step = cast("kernel.Theorem | None", rewrite(theorem.rhs, SPLIT_BIND))
                    if step is None:
                        break
                    theorem = kernel.trans(theorem, step)
                for symbol in sorted(free_mult_symbols(theorem.rhs)):
                    try:
                        closed = cast("kernel.Theorem", close_by_cores(theorem.rhs, b, symbol))
                    except kernel.KernelError as exc:
                        reasons.append(str(exc))
                        continue
                    return kernel.trans(theorem, closed)
    raise LemmaError("rests: " + ("; ".join(reasons) or "no copy lemma applies"))


def induct_by_copies(left: Diagram, right: Diagram, index: str) -> Theorem:
    """``left = right`` for every value of ``index`` by
    :func:`~archytaszx.semantics.kernel.induction`: the base by a decision with no oracle
    sample, one side's peeled successor exposed by :func:`expose_by_insertion` and its
    hypothesis replaced by the other side's, the other side's peeled successor exposed by
    :func:`~archytaszx.semantics.induction.expose_cut`, and the parts off the two hypothesis
    regions met by :func:`close_rests`; each side tried in turn."""
    from archytaszx.diagram.bangbox import BangBoxError
    from archytaszx.diagram.validate import ValidateError
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import EqualityVerdict, decide_general
    from archytaszx.semantics.induction import (
        InductionError,
        _fresh_step_symbol,
        _open_region,
        copy_candidates,
        expose_cut,
        find_cut_region,
        replace_cut_region,
    )
    from archytaszx.semantics.induction_kernel import NoInductionTheorem, _steps_theorem
    from archytaszx.semantics.prove import (
        InductionSide,
        induction_base,
        induction_hypothesis,
        induction_successor,
    )

    k = _fresh_step_symbol(left, right, index, "k")
    errors = (kernel.KernelError, LemmaError, InductionError, BangBoxError, ValidateError)
    reasons: list[str] = []
    base: kernel.Theorem | None = None
    for side, own, other in ((InductionSide.START, left, right), (InductionSide.GOAL, right, left)):
        peeled = induction_successor(own, index, k)
        other_peeled = induction_successor(other, index, k)
        if peeled is None or other_peeled is None:
            reasons.append(f"{side.value}: no single box to peel")
            continue
        own_k, other_k = (induction_hypothesis(d, index, k) for d in (own, other))
        copy = frozenset(peeled.nodes) - frozenset(own_k.nodes)
        found = expose_by_insertion(
            peeled, copy_candidates(peeled, frozenset(own_k.nodes), copy), own_k
        )
        held = frozenset(other_peeled.nodes) - frozenset(other_k.nodes)
        there = expose_cut(
            other_peeled, copy_candidates(other_peeled, frozenset(other_k.nodes), held), other_k
        )
        if found is None or there is None:
            reasons.append(f"{side.value}: a hypothesis is not exposed")
            continue
        expose, cut, _copy = found
        exposed, other_cut, steps = there
        try:
            replaced = replace_cut_region(expose.rhs, cut, own_k, other_k)
            rest = frozenset(expose.rhs.nodes) - cut.region
            other_rest = frozenset(exposed.nodes) - other_cut.region
            rests = cast(
                "kernel.Theorem",
                close_rests(_open_region(exposed, other_rest), _open_region(replaced, rest)),
            )
            placed = find_cut_region(exposed, other_rest, rests.lhs)
            if placed is None:
                raise LemmaError("the other rest is not its open diagram")
            moved = kernel.trans(
                _steps_theorem(other_peeled, steps), kernel.congr(rests, exposed, placed)
            )
            step = kernel.trans(kernel.iso(replaced, moved.rhs), kernel.symm(moved))
            if base is None:
                at_left, at_right = induction_base(left, index), induction_base(right, index)
                decision = decide_general(at_left, at_right, samples=[], value_check=False)
                if decision.verdict is not EqualityVerdict.EQUAL:
                    raise LemmaError(f"base: {decision.verdict.value}")
                base = kernel.from_decision(decision, at_left, at_right)
            return kernel.induction(
                left, right, index, k, base, side, expose, cut.region, step, cut=cut
            )
        except (*errors, NoInductionTheorem) as exc:
            reasons.append(f"{side.value}: {exc}")
    raise LemmaError("; ".join(reasons))


__all__ = [
    "AND_REGISTER",
    "CARRY_SHIFT",
    "COPIES",
    "INSERTIONS",
    "LIBRARY",
    "QRAM_COPY",
    "SPLIT_BIND",
    "Lemma",
    "LemmaError",
    "close_by_cores",
    "close_rests",
    "close_with_lemmas",
    "expose_by_insertion",
    "induct_by_copies",
    "induct_by_insertion",
    "instance",
    "lemma",
    "proved",
    "rewrite",
    "rewrite_all",
    "sides",
]
