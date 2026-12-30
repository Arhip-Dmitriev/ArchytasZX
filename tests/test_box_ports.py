"""Boxes with a link or an aligned wire and a pair box over them, in every port order, and no
verdict from a side that is not well formed."""

from __future__ import annotations

import itertools

import numpy as np
import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.diagram.bangbox import MalformedCopyError, instantiate_symbol, peel_one
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.repl.commands import Session, format_outcome, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import check
from archytaszx.semantics.check import score
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

ENDS = "i = Z(1 -> 1, literal 2)\no = Z(1 -> 1, literal 2)\n"
NODES = """h = X(1 -> 1, literal 2) phase{1: 1/3}
a = Z(1 -> 4, literal 2) phase{1: 1/5}
g = X(1 -> 1, literal 2) phase{1: (j+3*m)/11}
"""
WIRES = "wire h.out0 -- a.in0, a.L -- g.in0, g.out0 -- a.R, "
PAIR = "pairs P of A index m: g\nleft P: a.L\nright P: a.R\n"
FORMS = {
    "chain": (
        "count n\n" + ENDS + NODES + WIRES + "i.out0 -- h.in0, a.C -- o.in0\n"
        "repeat n as A index j: h, a\nchain A: a.C -> h.in0\n" + PAIR + "inputs i.in0\n"
        "outputs o.out0, a.E"
    ),
    "cyclic": (
        "count n\n" + NODES + WIRES + "a.C -- h.in0\n"
        "repeat n as A index j: h, a\nchain A: a.C -> h.in0 cyclic\n" + PAIR + "outputs a.E"
    ),
    "aligned": (
        "count n\nb = X(1 -> 1, literal 2) phase{1: 1/9}\n" + NODES + WIRES + "a.C -- b.in0\n"
        "repeat n as A index j: h, a\nrepeat n as B: b\nalign B with A\n" + PAIR + "inputs h.in0\n"
        "outputs b.out0, a.E"
    ),
}
ORDERS = list(itertools.permutations(range(4)))


def _text(form: str, order: tuple[int, ...]) -> str:
    text = FORMS[form]
    for name, port in zip("CLRE", order, strict=True):
        text = text.replace(f"a.{name}", f"a.out{port}")
    return text


def _by_hand(form: str, n: int) -> str:
    """The text of the ``n`` copies without boxes: port 0 the link, port 1 open, then the pairs."""
    lines, wires, used = [], [], dict.fromkeys(range(n), 2)
    for i in range(n):
        lines.append(f"h{i} = X(1 -> 1, literal 2) phase{{1: 1/3}}")
        lines.append(f"a{i} = Z(1 -> {n + 1}, literal 2) phase{{1: 1/5}}")
        wires.append(f"h{i}.out0 -- a{i}.in0")
    for i, j in itertools.combinations(range(n), 2):
        lines.append(f"g{i}x{j} = X(1 -> 1, literal 2) phase{{1: {i + 3 * j}/11}}")
        wires += [f"a{i}.out{used[i]} -- g{i}x{j}.in0", f"g{i}x{j}.out0 -- a{j}.out{used[j]}"]
        used[i] += 1
        used[j] += 1
    outs = [f"a{i}.out1" for i in range(n)]
    if form == "chain":
        ends = [p for i in range(n) for p in (f"h{i}.in0", f"a{i}.out0")]
        ends = ["i.out0", *ends, "o.in0"]
        wires += [f"{p} -- {q}" for p, q in zip(ends[::2], ends[1::2], strict=True)]
        lines += ENDS.splitlines()
        tail = "inputs i.in0\noutputs " + ", ".join(["o.out0", *outs])
    elif form == "cyclic":
        wires += [f"a{i}.out0 -- h{(i + 1) % n}.in0" for i in range(n)]
        tail = "outputs " + ", ".join(outs)
    else:
        lines += [f"b{i} = X(1 -> 1, literal 2) phase{{1: 1/9}}" for i in range(n)]
        wires += [f"a{i}.out0 -- b{i}.in0" for i in range(n)]
        tail = "inputs " + ", ".join(f"h{i}.in0" for i in range(n))
        tail += "\noutputs " + ", ".join([*(f"b{i}.out0" for i in range(n)), *outs])
    return "\n".join([*lines, "wire " + ", ".join(wires), tail])


@pytest.mark.parametrize(("form", "n"), [("chain", 0), *itertools.product(FORMS, (1, 2, 3, 4))])
def test_every_port_order_has_the_values_of_the_copies_written_out(form: str, n: int) -> None:
    want = score(parse_dsl(_by_hand(form, n)), {}).tensor
    for order in ORDERS:
        got = score(parse_dsl(_text(form, order)), {"n": n}).tensor
        assert got.shape == want.shape and np.allclose(got, want), order


@pytest.mark.parametrize("how", [{}, {"last": True}, {"first": True}])
def test_a_peeled_copy_keeps_the_values(how: dict[str, bool]) -> None:
    for order in ORDERS[::5]:
        whole = parse_dsl(_text("chain", order).replace("repeat n", "repeat n+1"))
        box = next(b.id for b in whole.bang_boxes.values() if b.links)
        peeled = peel_one(whole, box, **how).diagram
        for n in (0, 1, 2):
            env = {"n": n}
            assert np.allclose(score(peeled, env).tensor, score(whole, env).tensor), order


@pytest.mark.parametrize("form", FORMS)
def test_a_reordered_text_is_equal_and_an_altered_one_is_not(form: str) -> None:
    left, right = (parse_dsl(_text(form, order)) for order in ((3, 0, 1, 2), (0, 1, 2, 3)))
    other = parse_dsl(_text(form, (0, 1, 2, 3)).replace("3*m", "4*m"))
    for n in (2, 4):
        a, b, c = (instantiate_symbol(g, "n", n) for g in (left, right, other))
        assert decide_equal(a, b).verdict is EqualityVerdict.EQUAL
        assert decide_equal(a, c).verdict is EqualityVerdict.UNEQUAL


LINK_LAST = """count n
a = X(1 -> 4, literal 2) phase{1: %s}
g = X(1 -> 1, literal 2) phase{1: %s}
wire a.out0 -- g.in0, g.out0 -- a.out1
repeat n as A index j: a
chain A: a.out3 -> a.in0
pairs P of A index m: g
left P: a.out0
right P: a.out1
inputs a.in0
outputs %s"""
EQUAL_AT_FOUR = [
    ("1/4", "0", "0", "0", "a.O, a.C"),
    ("1/2", "0", "0", "0", "a.O, a.C"),
    ("1/4", "1/2", "0", "1/2", "a.O, a.C"),
    ("1/2", "0", "0", "1/2", "a.O, a.C"),
    ("1/4", "1/4", "0", "1/4", "a.O, a.C"),
    ("0", "0", "1/2", "0", "a.O, a.C"),
    ("1/4", "0", "1/2", "0", "a.O, a.C"),
    ("0", "1/2", "1/2", "1/2", "a.O, a.C"),
    ("1/4", "1/2", "1/2", "1/2", "a.O, a.C"),
    ("1/2", "0", "1/2", "1/2", "a.O, a.C"),
    ("0", "1/4", "1/2", "1/4", "a.O, a.C"),
    ("1/4", "1/4", "1/2", "1/4", "a.O, a.C"),
    ("0", "0", "1/4", "0", "a.O, a.C"),
    ("1/2", "0", "1/4", "0", "a.O, a.C"),
    ("0", "1/2", "1/4", "1/2", "a.O, a.C"),
    ("1/2", "0", "1/4", "1/2", "a.O, a.C"),
    ("0", "1/4", "1/4", "1/4", "a.O, a.C"),
]
"""Phases of ``a`` and ``g`` on the left, then on the right, and the right side's outputs."""


@pytest.mark.parametrize("pair", EQUAL_AT_FOUR)
def test_a_link_port_after_the_pair_ports_gives_no_wrong_unequal(pair: tuple[str, ...]) -> None:
    a, g, b, h, outs = pair
    outs = outs.replace("a.C", "a.out3").replace("a.O", "a.out2")
    session = Session()
    run(session, "define @r = " + LINK_LAST % (b, h, outs))
    run(session, "load " + LINK_LAST % (a, g, "a.out3, a.out2"))
    said = format_outcome(run(session, "decide against @r for n = 4"))
    assert said.startswith("decide: equal for n = 4"), said


def _twice(phase: str) -> Diagram:
    """A diagram with one port both wired and open."""
    text = f"a = X(1 -> 2, literal 2) phase{{1: {phase}}}\nb = Z(1 -> 1, literal 2)\n"
    good = parse_dsl(text + "wire a.out0 -- b.in0\ninputs a.in0\noutputs b.out0, a.out1")
    first, second = good.boundary_outputs
    node = second.node_id
    wired = next(r for w in good.wires for r in (w.a, w.b) if r.node_id == node)
    good.set_boundary_outputs((first, wired))
    return good


@pytest.mark.parametrize("phase", ["1/3", "1/7"])
def test_no_verdict_from_a_malformed_side(phase: str) -> None:
    good = parse_dsl("a = X(1 -> 2, literal 2) phase{1: 1/3}\ninputs a.in0\noutputs a.out0, a.out1")
    for left, right in (
        (_twice("1/3"), _twice(phase)),
        (good, _twice(phase)),
        (_twice(phase), good),
    ):
        found = decide_equal(left, right)
        assert found.verdict is EqualityVerdict.UNKNOWN
        assert "is not a well-formed diagram" in found.reason


@pytest.mark.parametrize("error", [False, True])
@pytest.mark.parametrize("other", ["1/3", "1/4"])
def test_no_verdict_when_a_value_gives_a_malformed_diagram(
    error: bool, other: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    def broken(diagram: Diagram, resolved: object) -> Diagram:
        if error:
            raise MalformedCopyError("the copies of a box are not wired one to one")
        return _twice("1/3")

    text = (
        "count n\na = X(1 -> 1, literal 2) phase{1: %s}\nrepeat n: a\ninputs a.in0\noutputs a.out0"
    )
    left, right = parse_dsl(text % "1/3"), parse_dsl(text % other)
    monkeypatch.setattr(check, "_expand_bang_boxes", broken)
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "well-formed diagram" in found.reason


def _mixed_legs() -> Diagram:
    """A spider with legs of dimension d^p and d^q, one of them capped."""
    diagram = Diagram()
    d = Dim.symbol("d")
    p, q = d ** Dim.symbol("p"), d ** Dim.symbol("q")
    a = diagram.add_node(Z_SPIDER, [], [p, q])
    b = diagram.add_node(Z_SPIDER, [p], [])
    diagram.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
    diagram.set_boundary_outputs([PortRef(a, Direction.OUTPUT, 1)])
    return diagram


def test_a_value_where_only_dimensions_differ_is_passed_over() -> None:
    found = decide_equal(_mixed_legs(), _mixed_legs())
    assert found.verdict is EqualityVerdict.EQUAL
    apart = [{"d": 2, "p": 1, "q": 2}]
    assert decide_equal(_mixed_legs(), _mixed_legs(), samples=apart).verdict is found.verdict


@pytest.mark.parametrize("same", [False, True])
def test_a_malformed_value_among_values_where_dimensions_differ_gives_unknown(
    same: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    substitute = Diagram.substitute

    def broken(diagram: Diagram, values: dict[str, int]) -> Diagram:
        if {"p", "q"} <= values.keys() and (values["p"] == values["q"]) is same:
            return _twice("1/3")
        return substitute(diagram, values)

    monkeypatch.setattr(Diagram, "substitute", broken)
    found = decide_equal(_mixed_legs(), _mixed_legs())
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "not a well-formed diagram" in found.reason


def test_prove_refuses_a_malformed_value_with_the_reason(monkeypatch: pytest.MonkeyPatch) -> None:
    text = (
        "count n\na = X(1 -> 1, literal 2) phase{1: 1/3}\nrepeat n: a\ninputs a.in0\noutputs a.out0"
    )
    session = Session()
    run(session, "define @r = " + text)
    run(session, "load " + text)
    monkeypatch.setattr(check, "_expand_bang_boxes", lambda *_: _twice("1/3"))
    said = format_outcome(run(session, "prove against @r"))
    assert "not a well-formed diagram" in said, said
