"""Every field of a box, node, port, wire and diagram is compared and hashed, or named here with the
reason it is left out."""

from __future__ import annotations

import copy
from dataclasses import fields
from typing import Any

import numpy as np
import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox, Mult
from archytaszx.diagram.compare import (
    canonical_form,
    canonical_key,
    compare_structure,
    isomorphic,
)
from archytaszx.diagram.general import Box, Family, GeneralDiagram
from archytaszx.diagram.graph import (
    BangBoxId,
    Diagram,
    Direction,
    Node,
    NodeId,
    Port,
    PortRef,
    Wire,
)
from archytaszx.diagram.mixed import double
from archytaszx.diagram.validate import undoubled
from archytaszx.repl.parser import parse_dsl
from archytaszx.rewrite.cache import fingerprint
from archytaszx.semantics import kernel
from archytaszx.semantics.check import score
from archytaszx.semantics.decide import DecisionMethod, EqualityVerdict, decide_equal
from archytaszx.semantics.decision_check import suspended
from archytaszx.semantics.induction import prove_by_induction
from archytaszx.semantics.prove import ProofStatus, prove

TEXT = """count n, k
a = Z(2 -> 3, literal 3) phase{1: 1/7}
g = X(1 -> 1, literal 3) phase{1: 1/5}
h = X(1 -> 1, literal 3) phase{1: 1/5}
e = Z(1 -> 1, literal 3)
wire a.out0 -- g.in0
repeat n as A: a
repeat k as B: g
repeat k as C: h
inputs a.in0, a.in1, h.in0, e.in0
outputs a.out1, a.out2, g.out0, h.out0, e.out0"""


def port(node: int, side: Direction, index: int) -> PortRef:
    return PortRef(NodeId(node), side, index)


IN, OUT = Direction.INPUT, Direction.OUTPUT
A0, A1 = port(0, OUT, 0), port(0, OUT, 1)
LINK = {"links": ((A1, port(0, IN, 0)),)}
TREE = {"tree": (A0, A1)}
B, C = BangBoxId(1), BangBoxId(2)
Change = tuple[dict[str, Any], dict[str, Any]]
BOX: dict[str, tuple[Change, ...]] = {
    "multiplicity": (({}, {"multiplicity": Mult("m")}),),
    "node_scope": (({}, {"node_scope": frozenset((NodeId(0), NodeId(3)))}),),
    "port_scope": (
        ({}, {"port_scope": frozenset((A0,))}),
        ({"port_scope": frozenset((A0,))}, {"port_scope": frozenset((A1,))}),
    ),
    "parent": (({}, {"parent": B}), ({"parent": B}, {"parent": C})),
    "sheets": (({}, {"sheets": True}),),
    "links": (({}, LINK), (LINK, {"links": ((A1, port(0, IN, 1)),)})),
    "cyclic": ((LINK, {"cyclic": True}),),
    "index": (({}, {"index": "j"}),),
    "copy_scalar": (({}, {"copy_scalar": Scalar.rational(2)}),),
    "pair_of": (({}, {"pair_of": B}), ({"pair_of": B}, {"pair_of": C})),
    "pair_index": (({}, {"pair_index": "m"}),),
    "left_ports": (
        ({}, {"left_ports": frozenset((A0,))}),
        ({"left_ports": frozenset((A0,))}, {"left_ports": frozenset((A1,))}),
    ),
    "right_ports": (
        ({}, {"right_ports": frozenset((A0,))}),
        ({"right_ports": frozenset((A0,))}, {"right_ports": frozenset((A1,))}),
    ),
    "tree": (({}, TREE), (TREE, {"tree": (A1, A0)})),
    "tree_parent": ((TREE, {"tree_parent": port(0, IN, 0)}),),
    "level": ((TREE, {"level": "L"}),),
    "position": ((TREE, {"position": "P"}),),
    "feed": (({}, {"feed": B}), ({"feed": B}, {"feed": C})),
    "feed_port": (({}, {"feed_port": port(0, IN, 0)}),),
    "groups": (({}, {"groups": (frozenset((NodeId(0),)),)}),),
    "align": (({}, {"align": B}), ({"align": B}, {"align": C})),
}
LEFT_OUT = {
    BangBox: {"id": "a name; the boxes that refer to it are compared by the box they mean"},
    Node: {"id": "a name; wires, boundary and boxes are compared through it"},
    Port: {},
    PortRef: {"_hash": "computed from the other three"},
    Wire: {"_hash": "computed from the two ends"},
    Box: {"name": "a name"},
    Diagram: {
        "_wires_view": "the wires again",
        "_wires_order": "the wires again",
        "_next_id": "the name the next node gets",
        "_next_bang_box_id": "the name the next box gets",
        "_source": "the text it was read from, no part of the value",
        "_roles": "how the text used its names, read by the role check of two sides",
        "_divisors": "divisors the diagram no longer shows, read by the check where it is defined",
    },
    GeneralDiagram: {"_carrier": "computed from the family"},
    Family: {},
}
COMPARED = {
    BangBox: set(BOX),
    Node: {"generator_type", "inputs", "outputs", "phase"},
    Port: {"dim"},
    PortRef: {"node_id", "direction", "index"},
    Wire: {"a", "b"},
    Box: {"range", "parent", "copy_scalar"},
    Diagram: {
        "_nodes",
        "_wires",
        "_boundary_inputs",
        "_boundary_outputs",
        "_scalar",
        "_parameters",
        "_bang_boxes",
    },
    GeneralDiagram: {"_family"},
    Family: {
        "counts",
        "dims",
        "stated",
        "nodes",
        "boxes",
        "homes",
        "legs",
        "wires",
        "readings",
    },
}


def held(kind: Any) -> set[str]:
    """The fields of ``kind``: its slots, or its dataclass fields."""
    if issubclass(kind, Diagram):
        return set(kind.__slots__) - {"__weakref__"}
    slots = kind.__dict__.get("__slots__", ())
    return {f.name for f in fields(kind)} | set(slots) - {"__weakref__", "__dict__"}


@pytest.mark.parametrize("kind", list(COMPARED), ids=lambda k: k.__name__)
def test_each_field_is_compared_or_named_with_a_reason(kind: type) -> None:
    assert not COMPARED[kind] & set(LEFT_OUT[kind])
    assert held(kind) == COMPARED[kind] | set(LEFT_OUT[kind])


def base() -> Diagram:
    d = parse_dsl(TEXT)
    assert [n.generator_type.name for n in d.nodes.values()] == ["Z", "X", "X", "Z"]
    return d


def boxed(changes: dict[str, Any]) -> Diagram:
    """The base diagram with fields of its first box set, unvalidated."""
    d = base()
    box = copy.copy(d.bang_boxes[BangBoxId(0)])
    for name, value in changes.items():
        object.__setattr__(box, name, value)
    d._bang_boxes[BangBoxId(0)] = box
    return d


def told_apart(a: Diagram, b: Diagram) -> None:
    """Every comparison and every hash tells ``a`` from ``b``."""
    assert not compare_structure(a, b).identical
    assert compare_structure(a, copy.deepcopy(a)).identical
    assert fingerprint(a).global_key != fingerprint(b).global_key
    for symmetric in (False, True):
        assert not isomorphic(a, b, symmetric_legs=symmetric)
        assert isomorphic(a, copy.deepcopy(a), symmetric_legs=symmetric)
        assert canonical_key(a, symmetric_legs=symmetric) != canonical_key(
            b, symmetric_legs=symmetric
        )
        assert canonical_form(a, symmetric_legs=symmetric) != canonical_form(
            b, symmetric_legs=symmetric
        )


@pytest.mark.parametrize(
    ("before", "change"),
    [c for cases in BOX.values() for c in cases],
    ids=[f"{name}{i}" for name, cases in BOX.items() for i, _ in enumerate(cases)],
)
def test_a_change_of_one_box_field_is_seen(before: dict[str, Any], change: dict[str, Any]) -> None:
    told_apart(boxed(before), boxed({**before, **change}))


def test_a_change_of_one_node_or_diagram_field_is_seen() -> None:
    d = base()
    first = d.nodes[NodeId(0)]
    five = Port(Dim(5))
    changes: list[tuple[str, Any]] = [
        ("generator_type", d.nodes[NodeId(1)].generator_type),
        ("inputs", (five, first.inputs[1])),
        ("outputs", (five, *first.outputs[1:])),
        ("phase", None),
    ]
    assert {name for name, _ in changes} == COMPARED[Node]
    for name, value in changes:
        other = base()
        node = copy.copy(first)
        object.__setattr__(node, name, value)
        other._nodes[NodeId(0)] = node
        told_apart(d, other)
    for name, value in (
        ("_wires", {Wire(port(0, OUT, 0), port(2, IN, 0))}),
        ("_boundary_inputs", [d.boundary_inputs[2], *d.boundary_inputs[1::-1], port(3, IN, 0)]),
        ("_boundary_outputs", list(d.boundary_outputs[::-1])),
        ("_scalar", Scalar.rational(3)),
        ("_parameters", {"n": 2}),
        ("_bang_boxes", {}),
    ):
        other = base()
        setattr(other, name, value)
        other._wires_view = other._wires_order = None
        told_apart(d, other)


def test_a_box_with_doubled_sheets_is_not_the_plain_box() -> None:
    text = """count n
a = Z(1 -> 3, literal 3)
b = Z(1 -> 3, literal 3)
g = X(1 -> 1, literal 3) phase{1: 1/5}
wire a.out0 -- g.in0, g.out0 -- b.out1, a.out1 -- b.out0
repeat n as A index j: a, b
pairs P of A index m: g
left P: a.out0
right P: b.out1
inputs a.in0, b.in0
outputs a.out2, b.out2"""
    plain = parse_dsl(text)
    doubled = parse_dsl(text)
    at = next(b for b, box in doubled.bang_boxes.items() if box.pair_of is None)
    box = copy.copy(doubled.bang_boxes[at])
    object.__setattr__(box, "sheets", True)
    doubled._bang_boxes[at] = box
    for n, same in ((1, True), (2, False)):
        x, y = (score(d, {"n": n}, max_elements=3**15).tensor for d in (plain, doubled))
        assert np.allclose(x, y) is same
    told_apart(plain, doubled)
    for make in (kernel.iso, kernel.algebraic):
        with pytest.raises(kernel.KernelError):
            make(plain, doubled)


def test_doubled_sheets_on_a_boundary_that_is_not_doubled_give_no_claim() -> None:
    text = """count n; count m
a = X(1 -> 1, literal 2) phase{1: 1/3}
b = X(1 -> 1, literal 2) phase{1: 1/5}
c = X(1 -> 1, literal 2) phase{1: 1/7}
repeat m as A: a
repeat n as B: b, c
inputs a.in0, b.in0, c.in0
outputs a.out0, b.out0, c.out0"""
    plain, marked = parse_dsl(text), parse_dsl(text)
    marked.set_bang_box_sheets(max(marked.bang_boxes), True)
    for n, same in ((1, True), (2, False)):
        x, y = (score(d, {"m": 0, "n": n}).tensor for d in (plain, marked))
        assert np.allclose(x, y) is same
    assert undoubled(plain) is None and undoubled(double(plain)) is None
    assert undoubled(marked) is not None
    far = [parse_dsl(text.replace("literal 2", "literal 97")) for _ in range(2)]
    far[1].set_bang_box_sheets(max(far[1].bang_boxes), True)
    found = decide_equal(*far)
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "doubled sheets" in found.reason
    refused = prove(*far)
    assert refused.status is ProofStatus.NOT_FOUND and "doubled sheets" in refused.reason
    with suspended():
        wrong = prove(*far)
    assert wrong.proved
    with pytest.raises(kernel.KernelError, match="doubled sheets"):
        kernel.check(wrong.certificate or wrong.induction)
    inducted = prove_by_induction(*far, index="n", witness={"m": 1})
    assert not inducted.proved and "doubled sheets" in inducted.reason


def test_a_doubled_chain_keeps_its_normal_form() -> None:
    text = """count n
a = Z(1 -> 1, literal 3) phase{{1: 1/3}}
e = Z(1 -> 1, literal 3)
g = G(1 -> 0, literal 3)
{}wire e.out0 -- g.in0{}
repeat n as A: a
chain A: a.out0 -> a.in0
inputs a.in0, e.in0
outputs {}"""
    left = parse_dsl(text.format("", "", "a.out0"))
    behind = ("p = Z(1 -> 1, literal 3)\n", ", a.out0 -- p.in0", "p.out0")
    right = parse_dsl(text.format(*behind))
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.EQUAL
    assert found.inner_method is DecisionMethod.NORMAL_FORM
