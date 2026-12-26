"""Taking the copies of a smaller count out of a general box, and what the kernel proves with it."""

from __future__ import annotations

import pytest

from archytaszx.diagram.family_moves import Embedding, MoveError, blocks_of, remove, tidy
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import Range, copies
from archytaszx.diagram.ranges import Term, num, subst_term, term_value, var
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

from .test_general_box import CLUSTER, DOUBLE, MIRROR, PAIRS, RING, TREE, TRIPLE

OPEN_CHAIN = """count n
v = Z(1 -> 1) phase{k: k/d}
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[0] when n>=1
outputs v.out0[n-1] when n>=1"""


def port(node: int, side: str, index: int) -> PortRef:
    return PortRef(NodeId(node), Direction.OUTPUT if side == "o" else Direction.INPUT, index)


def moved(diagram: Diagram, slots: dict[int, PortRef], **shifts: int) -> Embedding:
    """Each index plus its shift."""
    assert diagram.family is not None
    maps: list[tuple[Term, ...]] = []
    for box in diagram.family.boxes:
        up: dict[str, Term] = {n: var(n) + shifts[n] for n in box.range.names if n in shifts}
        maps.append(tuple(subst_term(v, up) for v in box.range.vars))
    return Embedding(tuple(maps), slots)


def points(rng: Range, at: dict[str, int]) -> list[tuple[int | tuple[int, ...], ...]]:
    """The index tuples of a range at ``at``."""
    return [tuple(p[n] for n in rng.names) for p in copies(rng, at)]


def sizes(diagram: Diagram, at: dict[str, int]) -> list[int]:
    """The slots of each boundary block at ``at``."""
    return [len(points(w.range, at)) for w in blocks_of(diagram)]


def refs(diagram: Diagram, at: dict[str, int]) -> list[list[PortRef]]:
    """The ports of each boundary block of the expanded diagram, one list per item with one
    end."""
    plain = diagram.substitute(dict(at))
    side = {"inputs": iter(plain.boundary_inputs), "outputs": iter(plain.boundary_outputs)}
    sized = zip(blocks_of(diagram), sizes(diagram, at), strict=True)
    return [[next(side[w.kind]) for _ in range(n)] for w, n in sized]


def joined(
    diagram: Diagram, count: str, step: int, embedding: Embedding, at: dict[str, int]
) -> tuple[Diagram, Diagram]:
    """The diagram at ``count + step``, and the one at ``count`` joined to what is left."""
    assert diagram.family is not None
    found = remove(diagram, count, step, 1, embedding)
    small, rest = diagram.substitute(dict(at)), found.rest.substitute(dict(at))
    here, there = refs(diagram, at), refs(found.rest, at)
    out = small.copy()
    new = {
        i: out.add_node(
            n.generator_type, [p.dim for p in n.inputs], [p.dim for p in n.outputs], n.phase
        )
        for i, n in rest.nodes.items()
    }

    def placed(ref: PortRef) -> PortRef:
        return PortRef(new[ref.node_id], ref.direction, ref.index)

    for wire in rest.wires:
        out.add_wire(placed(wire.a), placed(wire.b))
    items = blocks_of(diagram)
    slot = {
        k: dict(zip(points(w.range, at), ports, strict=True))
        for k, (w, ports) in enumerate(zip(items, here, strict=True))
    }
    ends: list[dict[object, PortRef]] = [{} for _ in items]
    for (what, k), block, ports in zip(found.tags, blocks_of(found.rest), there, strict=True):
        for point, ref in zip(points(block.range, at), ports, strict=True):
            if what == "slot":
                out.add_wire(slot[k][point], placed(ref))
            else:
                ends[k][point] = placed(ref)
    for key, stays in found.kept.items():
        for k, rng, terms in stays:
            for point in points(rng, at):
                values = {**at, **dict(zip(rng.names, point, strict=True))}
                ends[k][tuple(term_value(t, values) for t in terms)] = slot[key][point]
    sides: dict[str, list[PortRef]] = {"inputs": [], "outputs": []}
    big = {**at, count: at[count] + step}
    for k, w in enumerate(items):
        sides[w.kind] += [ends[k][p] for p in points(w.range, big)]
    out.set_boundary_inputs(sides["inputs"])
    out.set_boundary_outputs(sides["outputs"])
    return diagram.substitute(dict(big)), out


@pytest.mark.parametrize(
    ("text", "count", "step", "slots", "at"),
    [
        (OPEN_CHAIN, "n", 1, {}, [{"n": 1}, {"n": 2}]),
        (CLUSTER, "a", 1, {}, [{"a": 1, "b": 2, "c": 1}, {"a": 2, "b": 1, "c": 2}]),
        (CLUSTER, "c", 1, {}, [{"a": 2, "b": 1, "c": 1}]),
        (PAIRS, "n", 1, {0: port(0, "o", 0)}, [{"n": 1}, {"n": 2}]),
        (PAIRS, "n", 1, {0: port(0, "i", 0)}, [{"n": 2}]),
        (TRIPLE, "n", 1, {0: port(0, "o", 0)}, [{"n": 2}, {"n": 3}]),
        (DOUBLE, "n", 1, {}, [{"n": 1}, {"n": 2}, {"n": 3}]),
        (DOUBLE, "n", 2, {}, [{"n": 1}, {"n": 2}]),
        (TREE, "n", 1, {}, [{"n": 1, "b": 2}, {"n": 2, "b": 2}]),
    ],
)
def test_the_rest_joined_to_the_smaller_diagram_is_the_larger(
    text: str, count: str, step: int, slots: dict[int, PortRef], at: list[dict[str, int]]
) -> None:
    diagram = parse_dsl(text)
    for point in at:
        larger, glued = joined(diagram, count, step, moved(diagram, slots), point)
        assert decide_equal(larger, glued).verdict is EqualityVerdict.EQUAL
        tidied = tidy(remove(diagram, count, step, 1, moved(diagram, slots)).rest)
        rest = remove(diagram, count, step, 1, moved(diagram, slots)).rest
        assert (
            decide_equal(rest.substitute(dict(point)), tidied.substitute(dict(point))).verdict
            is EqualityVerdict.EQUAL
        )


def test_a_wrong_embedding_is_refused() -> None:
    def refused(text: str, why: str, embedding: Embedding | None = None, **shifts: int) -> None:
        d = parse_dsl(text)
        with pytest.raises(MoveError, match=why):
            remove(d, "n" if "count n" in text else "a", 1, 1, embedding or moved(d, {}, **shifts))

    refused(OPEN_CHAIN, "outside the range", j=2)
    refused(OPEN_CHAIN, "no inverse", Embedding(((num(0),),)))
    refused(OPEN_CHAIN, "index terms", Embedding(()))
    refused(OPEN_CHAIN, "R1", Embedding(((var("n") - 1 - var("j"),),)))
    refused(RING, "R1")
    refused(RING, "R1", j=1)
    refused(MIRROR, "R1")
    refused(CLUSTER, "R1", Embedding(((var("i"), var("b") - 1 - var("j"), var("k")),)))
    refused(PAIRS, "R2")
    refused(PAIRS, "R2", moved(parse_dsl(PAIRS), {0: port(0, "o", 1)}))
    refused(PAIRS, "R2", moved(parse_dsl(PAIRS), {0: port(1, "i", 0)}))
    refused(PAIRS.replace("v = Z", "v = X"), "R2", moved(parse_dsl(PAIRS), {0: port(0, "o", 0)}))
    refused(OPEN_CHAIN.replace("k/d", "j*k/d"), "R3", j=1)
    refused(OPEN_CHAIN.replace("k/d", "n*k/d"), "R3")
    refused(OPEN_CHAIN, "slot", moved(parse_dsl(OPEN_CHAIN), {0: port(0, "o", 0)}))
    refused(OPEN_CHAIN + "\nscalar 2^n", "scalar reads n")
    remove(parse_dsl(OPEN_CHAIN), "n", 1, 1, moved(parse_dsl(OPEN_CHAIN), {}, j=1))
    remove(
        parse_dsl(OPEN_CHAIN.replace("k/d", "j*k/d")), "n", 1, 1, moved(parse_dsl(OPEN_CHAIN), {})
    )


@pytest.mark.parametrize("node", ["Z(1 -> 1) phase{k: k/d}", "X(1 -> 1)", "Z(2 -> 1)", "Z(1 -> 1)"])
def test_only_an_identity_spider_between_links_is_taken_out(node: str) -> None:
    ends = "s0.in0, q.in1" if "2 ->" in node else "s0.in0"
    text = f"""count n
s0 = Z(1 -> 1); t = Z(1 -> 1); q = {node}; v = X(1 -> 1) phase{{k: k/d}}
repeat j<n as V: v
link s0.out0 -> v.in0[0] when n>=1
link v.out0[j] -> v.in0[j+1] when j+1<n
link v.out0[n-1] -> q.in0 when n>=1
link s0.out0 -> q.in0 when n=0
link q.out0 -> t.in0
inputs {ends}
outputs t.out0"""
    a = parse_dsl(text)
    if node == "Z(1 -> 1)":
        assert kernel.bare(a, a, (2,), (2,))[0].family is not None
    else:
        with pytest.raises(kernel.KernelError, match="no identity spider"):
            kernel.bare(a, a, (2,), (2,))
    for place in ((0,), (1,), (2, 2), (9,)):
        with pytest.raises(kernel.KernelError):
            kernel.bare(a, a, place, ())
