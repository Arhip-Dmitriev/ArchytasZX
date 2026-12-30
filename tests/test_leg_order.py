"""Texts that differ only in the leg order of spiders whose legs boxes name are one diagram."""

from __future__ import annotations

import itertools

import numpy as np
import pytest

from archytaszx.diagram.compare import canonical_form, canonical_key, isomorphic
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.validate import validate
from archytaszx.repl.parser import parse_dsl, parse_listing
from archytaszx.semantics import kernel
from archytaszx.semantics.check import score
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from tests.test_box_ports import FORMS
from tests.test_named_legs import FED, TEXTS

ORDERS = list(itertools.permutations(range(4)))
ALTERED = {
    "phase of the pair box": ("(j+3*m)/11", "(j+4*m)/11"),
    "phase of the spider": ("1/5", "2/5"),
    "phase on the link": ("1/3", "2/3"),
    "sides of the pair box": ("left P: a.L\nright P: a.R", "left P: a.R\nright P: a.L"),
    "link and open leg": ("a.C", "a.E"),
}


def _text(form: str, order: tuple[int, ...], change: tuple[str, str] | None = None) -> str:
    text: str = FORMS[form]
    if change is not None:
        assert change[0] in text
        old, new = change
        text = text.replace(old, "#").replace(new, old).replace("#", new)
    for name, index in zip("CLRE", order, strict=True):
        text = text.replace(f"a.{name}", f"a.out{index}")
    return text


def _values(diagram: Diagram, n: int) -> np.ndarray:
    return np.asarray(score(diagram, {"n": n, "k": 1}, max_elements=2**24).tensor)


@pytest.mark.parametrize("form", FORMS)
def test_every_leg_order_is_the_same_diagram(form: str) -> None:
    base = parse_dsl(_text(form, ORDERS[0]))
    for order in ORDERS:
        other = parse_dsl(_text(form, order))
        assert isomorphic(base, other, symmetric_legs=True), order
        assert canonical_key(base, symmetric_legs=True) == canonical_key(other, symmetric_legs=True)
        assert canonical_form(base, symmetric_legs=True) == canonical_form(
            other, symmetric_legs=True
        )
        assert kernel.iso(base, other)


@pytest.mark.parametrize("change", ALTERED)
@pytest.mark.parametrize("form", FORMS)
def test_an_altered_pair_is_another_diagram_in_every_order(form: str, change: str) -> None:
    base = parse_dsl(_text(form, ORDERS[0]))
    for order in ORDERS:
        other = parse_dsl(_text(form, order, ALTERED[change]))
        if validate(other).errors:
            continue
        same = all(np.allclose(_values(base, n), _values(other, n)) for n in range(3))
        if isomorphic(base, other, symmetric_legs=True):
            assert same, order
        elif not same:
            with pytest.raises(kernel.KernelError):
                kernel.iso(base, other)


def _reordered(diagram: Diagram, node: NodeId, way: Direction, order: tuple[int, ...]) -> Diagram:
    """``diagram`` with the legs of ``node`` on one side permuted, the boxes' ports with them."""

    def to(ref: PortRef) -> PortRef:
        if (ref.node_id, ref.direction) != (node, way):
            return ref
        return PortRef(node, way, order[ref.index])

    out = diagram.copy()
    for w in diagram.sorted_wires():
        out.remove_wire(w.a, w.b)
    for w in diagram.sorted_wires():
        out.add_wire(to(w.a), to(w.b))
    out.set_boundary_inputs([to(r) for r in diagram.boundary_inputs])
    out.set_boundary_outputs([to(r) for r in diagram.boundary_outputs])
    for bid, box in diagram.bang_boxes.items():
        out.set_bang_box_extension(
            bid,
            links=tuple((to(p), to(q)) for p, q in box.links),
            left_ports=frozenset(map(to, box.left_ports)),
            right_ports=frozenset(map(to, box.right_ports)),
            tree=tuple(map(to, box.tree)),
            tree_parent=box.tree_parent and to(box.tree_parent),
            feed_port=box.feed_port and to(box.feed_port),
        )
    return out


@pytest.mark.parametrize("name", [*TEXTS, "fed"])
def test_a_permutation_that_carries_the_ports_of_the_boxes_along_is_accepted(name: str) -> None:
    diagram = parse_listing(FED) if name == "fed" else parse_dsl(TEXTS[name])
    seen = 0
    for nid, node in diagram.nodes.items():
        for way in Direction:
            for order in itertools.permutations(range(len(node.legs(way)))):
                if node.generator_type.name not in "ZX" or order == tuple(sorted(order)):
                    continue
                other = _reordered(diagram, nid, way, order)
                assert not validate(other).errors
                assert isomorphic(diagram, other, symmetric_legs=True)
                assert kernel.iso(diagram, other)
                seen += 1
    assert seen


@pytest.mark.parametrize("order", [(3, 0, 1, 2), (2, 3, 0, 1)])
def test_an_order_is_decided_equal_at_every_count(order: tuple[int, ...]) -> None:
    base = parse_dsl(_text("chain", ORDERS[0]))
    found = decide_equal(base, parse_dsl(_text("chain", order)))
    assert found.verdict is EqualityVerdict.EQUAL and found.proof is not None
    for change in ("phase of the pair box", "phase of the spider"):
        other = parse_dsl(_text("chain", order, ALTERED[change]))
        assert decide_equal(base, other).verdict is EqualityVerdict.UNEQUAL
