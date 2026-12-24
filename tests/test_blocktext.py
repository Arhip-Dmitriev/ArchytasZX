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

"""Diagrams written as DSL block text and read back."""

from __future__ import annotations

import pickle
from collections.abc import Callable, Sequence

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase, Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult
from archytaszx.diagram.compare import compare_structure
from archytaszx.diagram.generators import REGISTRY
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.repl.blocktext import BlockTextError, block_text, reads_as, source_text
from archytaszx.repl.commands import Session, run
from archytaszx.repl.embed import Program
from archytaszx.repl.parser import parse_dsl

D = Dim.symbol("d")
E = Dim.symbol("e")
D3 = Dim.concrete(3)
K = sp.Symbol("d", integer=True, positive=True)


def out(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.OUTPUT, index)


def inp(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.INPUT, index)


def one(
    gen: str, ins: Sequence[Dim], outs: Sequence[Dim], phase: PhaseVector | None = None
) -> Diagram:
    """The diagram of one node, every leg on the boundary."""
    d = Diagram()
    n = d.add_node(REGISTRY.get(gen), ins, outs, phase)
    d.set_boundary_inputs([inp(n, i) for i in range(len(ins))])
    d.set_boundary_outputs([out(n, i) for i in range(len(outs))])
    return d


def pair() -> tuple[Diagram, NodeId, NodeId]:
    """A plus state wired to a copy spider."""
    d = Diagram()
    a = d.add_node(REGISTRY.get("Z"), [], [D])
    b = d.add_node(REGISTRY.get("Z"), [D], [D, D])
    d.add_wire(out(a), inp(b))
    d.set_boundary_outputs([out(b, 1), out(b, 0)])
    return d, a, b


def round_trip(d: Diagram) -> str:
    text = block_text(d)
    back = parse_dsl(text)
    assert compare_structure(d, back).identical, text
    assert d.scalar == back.scalar
    assert dict(d.parameters) == dict(back.parameters)
    back.set_source(None)
    assert block_text(back) == text
    return text


ONE_NODE: dict[str, tuple[Callable[[], Diagram], str]] = {
    "Z": (lambda: one("Z", [D3], [D3, D3]), "Z(1 -> 2, literal 3)"),
    "Z symbolic": (lambda: one("Z", [D], [D, D]), "Z(1 -> 2, d)"),
    "Z phase": (
        lambda: one("Z", [D3], [D3], PhaseVector(D3, {1: Phase.turns(sp.Rational(1, 3))})),
        "Z(1 -> 1, literal 3) phase{1: 1/3}",
    ),
    "X zero phase": (
        lambda: one("X", [D3], [D3], PhaseVector(D3)),
        "X(1 -> 1, literal 3) phase{0: 0}",
    ),
    "Z rule": (
        lambda: one("Z", [D], [D], PhaseVector(D, rule=Phase(INDEX**2 / K))),
        "phase{k: k^2/d}",
    ),
    "Z weight": (
        lambda: one("Z", [D3], [D3], PhaseVector(D3, weights={2: Scalar(sp.sqrt(2))})),
        "Z(1 -> 1, literal 3) weight{2: sqrt(2)}",
    ),
    "Z phase and weight": (
        lambda: one(
            "Z",
            [D3],
            [D3],
            PhaseVector(D3, {1: Phase.symbol("a")}, weights={2: Scalar(sp.Integer(5))}),
        ),
        "phase{1: a} weight{2: 5}",
    ),
    "Z no legs": (
        lambda: one("Z", [], [], PhaseVector(D, {1: Phase.turns(sp.Rational(1, 2))})),
        "Z(0 -> 0, d) phase{1: 1/2}",
    ),
    "X": (lambda: one("X", [D, D], []), "X(2 -> 0, d)"),
    "W": (lambda: one("W", [D3], [D3, D3, D3]), "W(1 -> 3, literal 3)"),
    "F": (lambda: one("F", [D3], [D3]), "F(literal 3)"),
    "T": (lambda: one("T", [D], [D]), "T(d)"),
    "Ti": (lambda: one("Ti", [D], [D]), "Ti(d)"),
    "B": (lambda: one("B", [D, E], [D * E]), "B(d, e)"),
    "S": (lambda: one("S", [D3 * D3], [D3, D3]), "S(literal 3, literal 3)"),
    "G effect": (lambda: one("G", [D], []), "G(1 -> 0, d)"),
    "G state": (lambda: one("G", [], [D3]), "G(0 -> 1, literal 3)"),
    "Zp": (
        lambda: one("Zp", [E], [D], PairPhase(D, E, Phase(INDEX * INDEX2 / K))),
        "Zp(in: [e], out: [d]) phase{x, y: x*y/d}",
    ),
}


@pytest.mark.parametrize("name", list(ONE_NODE))
def test_generators(name: str) -> None:
    make, line = ONE_NODE[name]
    assert line in round_trip(make())


@pytest.mark.parametrize(
    "value",
    [
        sp.Integer(0),
        sp.Rational(-3, 7),
        sp.sqrt(2) / 2,
        sp.exp(2 * sp.I * sp.pi / 3),
        1 + 2 * sp.I,
        K ** sp.Rational(-1, 2),
        (K - 1) / K,
        Scalar.symbol("c").to_sympy() * sp.sqrt(3),
    ],
)
def test_scalars(value: sp.Expr) -> None:
    d, _, _ = pair()
    d.set_scalar(Scalar(value))
    assert "scalar " in round_trip(d)


def test_scalar_alone() -> None:
    d = Diagram()
    assert round_trip(d) == "scalar 1"
    d.set_scalar(Scalar(sp.Rational(1, 2)))
    assert round_trip(d) == "scalar 1/2"


def test_wires_and_order() -> None:
    d, _, _ = pair()
    assert round_trip(d) == (
        "dim d\ng0 = Z(0 -> 1, d)\ng1 = Z(1 -> 2, d)\nwire g0.out0 -- g1.in0\n"
        "outputs g1.out1, g1.out0"
    )
    turned = Diagram()
    a = turned.add_node(REGISTRY.get("Z"), [D], [D])
    b = turned.add_node(REGISTRY.get("Z"), [D], [D])
    turned.add_wire(out(b), out(a))
    turned.set_boundary_inputs([inp(b), inp(a)])
    assert "wire g0.out0 -- g1.out0\ninputs g1.in0, g0.in0" in round_trip(turned)


def test_values() -> None:
    d, _, _ = pair()
    d.set_parameters({"d": 5})
    assert round_trip(d).startswith("dim d = 5\n")
    p = one("Z", [D], [D], PhaseVector(D, {1: Phase.symbol("a")}))
    p.set_parameters({"a": 2, "d": 3})
    assert round_trip(p).startswith("dim d = 3\nlet a = 2\n")


def test_removed_nodes() -> None:
    d, a, b = pair()
    d.remove_node(a)
    d.set_boundary_inputs([inp(b)])
    text = block_text(d)
    assert "g1 = Z(1 -> 2, d)" in text
    assert list(parse_dsl(text).nodes) == [0]


def test_large_phase_table() -> None:
    dim = Dim.concrete(4096)
    table = {i: Phase.turns(sp.Rational(i * i % 4096, 4096)) for i in range(1, 4096)}
    text = round_trip(one("Z", [dim], [dim], PhaseVector(dim, table)))
    assert ", 5: 25/4096, " in text


def boxed(count: Mult, **options: object) -> tuple[Diagram, NodeId]:
    """``count`` copies of a one-in, one-out Z."""
    d = one("Z", [D], [D])
    d.add_bang_box(count, node_scope=frozenset({NodeId(0)}), **options)  # type: ignore[arg-type]
    return d, NodeId(0)


def test_boxes() -> None:
    assert "count n\n" in round_trip(boxed(Mult.symbol("n"))[0])
    assert "repeat n as b0: g0" in round_trip(boxed(Mult.symbol("n"))[0])
    assert "repeat literal 4 as b0: g0" in round_trip(boxed(Mult(4))[0])
    j = Mult.symbol("j").to_sympy()
    d, _ = boxed(Mult.symbol("n"), index="j", copy_scalar=Scalar(1 / (j + 1)))
    text = round_trip(d)
    assert "repeat n as b0 index j: g0" in text and "copy scalar b0: 1/(j + 1)" in text


def test_port_box_and_parent() -> None:
    d, _ = boxed(Mult.symbol("n"))
    d.add_bang_box(
        Mult.symbol("m"), port_scope=frozenset({out(NodeId(0))}), parent=next(iter(d.bang_boxes))
    )
    assert "repeat m as b1 in b0: g0.out0" in round_trip(d)


def test_chain() -> None:
    d = one("Z", [D, D], [D, D])
    n = NodeId(0)
    d.add_bang_box(
        Mult.symbol("n"), node_scope=frozenset({n}), links=((out(n, 1), inp(n, 1)),), index="j"
    )
    assert "chain b0: g0.out1 -> g0.in1" in round_trip(d)


def test_name_clash() -> None:
    g = Dim.symbol("g1")
    text = round_trip(one("Z", [g], [g]))
    assert "_g0 = Z(1 -> 1, g1)" in text


def _two_kinds() -> Diagram:
    return one("Z", [D], [D], PhaseVector(D, {1: Phase.symbol("d")}))


def _reserved() -> Diagram:
    return one("Z", [D], [D], PhaseVector(D, {1: Phase.symbol("E")}))


def _loose() -> Diagram:
    d, _, _ = pair()
    d.set_boundary_outputs([])
    return d


def _sheets() -> Diagram:
    return boxed(Mult.symbol("n"), sheets=True)[0]


def _feed() -> Diagram:
    d = boxed(Mult.symbol("n"))[0]
    box = next(iter(d.bang_boxes))
    d.set_bang_box_extension(box, feed=box, feed_port=inp(NodeId(0)))
    return d


def _groups() -> Diagram:
    return boxed(Mult.symbol("n"), groups=(frozenset({NodeId(0)}),))[0]


@pytest.mark.parametrize(
    ("make", "message"),
    [
        (_two_kinds, "d names both a "),
        (_reserved, "no block text"),
        (_loose, "is on no wire or boundary"),
        (_sheets, "box 0 has doubled sheets"),
        (_feed, "box 0 has a feed"),
        (_groups, "box 0 has groups"),
    ],
)
def test_refusals(make: Callable[[], Diagram], message: str) -> None:
    with pytest.raises(BlockTextError, match=message):
        block_text(make())


def test_source_text() -> None:
    typed = "a = Z(0 -> 1, literal 3)\nb = F(literal 3)\nwire a -> b"
    typed = typed.replace("wire a -> b", "a -> b")
    d = parse_dsl(typed)
    assert source_text(d) == typed == source_text(d.copy())
    assert reads_as(typed, d) and block_text(d) != typed
    changed = d.copy()
    changed.multiply_scalar(Scalar(sp.Integer(2)))
    assert source_text(changed) == block_text(changed)
    assert not reads_as(typed, changed)
    assert pickle.loads(pickle.dumps(d)).source is None


def test_program_and_command() -> None:
    d, _, _ = pair()
    azx = Program()
    text = azx.text(d)
    assert text == block_text(d)
    assert azx.load(d).ok
    assert azx("show text") == text
    session = Session()
    assert run(session, "load " + "\n" + text).ok
    assert session.current is not None and session.current.source is not None
    shown = run(session, "show text @start")
    assert shown.ok and shown.blocks[0].text.strip() == text  # type: ignore[union-attr]


def test_decide_reads_the_text() -> None:
    d, _, _ = pair()
    e = Diagram()
    n = e.add_node(REGISTRY.get("Z"), [], [D, D])
    e.set_boundary_outputs([out(n, 0), out(n, 1)])
    azx = Program()
    result = azx.decide(d, e)
    assert result.ok and "equal" in result.text
    session = azx._shell.session
    assert session.start is not None
    assert source_text(session.start).strip() == block_text(d)
    assert source_text(session.names["azx_target"]).strip() == block_text(e)
