"""Two legs of a spider swapped in the wires while the boxes keep their port names: the same diagram
up to leg order only where the values agree."""

from __future__ import annotations

import itertools
from collections.abc import Iterator

import numpy as np
import pytest

from archytaszx.diagram import compare
from archytaszx.diagram.compare import canonical_form, canonical_key, isomorphic
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.diagram.validate import validate
from archytaszx.repl import commands
from archytaszx.repl.parser import parse_dsl, parse_listing
from archytaszx.semantics import induction, kernel
from archytaszx.semantics.check import score
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.decision_check import suspended
from archytaszx.semantics.induction import Verdict, prove_by_induction
from archytaszx.semantics.prove import ProofStatus, check_proof, prove, prove_exhaustive

PAIR = """count n
a = {a}(1 -> 3, literal {d}) phase{{1: 1/7}}
g = {g}(1 -> 1, literal {d}) phase{{1: 1/5}}
wire a.out0 -- g.in0, g.out0 -- a.out1
repeat n as A index j: a
pairs P of A index m: g
left P: a.out0
right P: a.out1
inputs a.in0
outputs a.out2"""
CHAIN = """count n
i = Z(1 -> 1, literal 3)
o = Z(1 -> 1, literal 3)
h = X(1 -> 1, literal 3) phase{1: 1/3}
a = Z(1 -> 4, literal 3) phase{1: 1/5}
g = X(1 -> 1, literal 3) phase{1: (j+3*m)/11}
wire h.out0 -- a.in0, a.out1 -- g.in0, g.out0 -- a.out2, i.out0 -- h.in0, a.out0 -- o.in0
repeat n as A index j: h, a
chain A: a.out0 -> h.in0
pairs P of A index m: g
left P: a.out1
right P: a.out2
inputs i.in0
outputs o.out0, a.out3"""
ALIGNED = """count n
b = X(1 -> 1, literal 3) phase{1: 1/9}
a = Z(1 -> 4, literal 3) phase{1: 1/5}
g = X(1 -> 1, literal 3) phase{1: (j+3*m)/11}
wire a.out1 -- g.in0, g.out0 -- a.out2, a.out0 -- b.in0
repeat n as A index j: a
repeat n as B: b
align B with A
pairs P of A index m: g
left P: a.out1
right P: a.out2
inputs a.in0
outputs b.out0, a.out3"""
TEXTS = {
    "pair": PAIR.format(a="Z", g="X", d=3),
    "pair on X": PAIR.format(a="X", g="X", d=3),
    "pair, Z gate": PAIR.format(a="Z", g="Z", d=3),
    "pair, qubits": PAIR.format(a="Z", g="X", d=2),
    "pair beside a box": PAIR.format(a="Z", g="X", d=3)
    .replace("count n", "count n, k")
    .replace("inputs a.in0", "q = X(1 -> 1, literal 3)\nrepeat k as C: q\ninputs a.in0, q.in0")
    .replace("outputs a.out2", "outputs a.out2, q.out0"),
    "pair in a chain": CHAIN,
    "pair and aligned box": ALIGNED,
    "two links": """count n
a = Z(2 -> 2, literal 3)
i = X(1 -> 1, literal 3) phase{1: 1/7}
k = X(1 -> 1, literal 3) phase{1: 1/9}
wire i.out0 -- a.in0, a.out0 -- k.in0
repeat n as A: a
chain A: a.out0 -> a.in0, a.out1 -> a.in1
inputs i.in0, a.in1
outputs k.out0, a.out1""",
    "cyclic": """count n
a = X(2 -> 2, literal 3) phase{1: 1/5}
h = X(1 -> 1, literal 3) phase{1: 1/3}
wire a.out0 -- h.in0, h.out0 -- a.in0
repeat n as A: a, h
chain A: h.out0 -> a.in0 cyclic
inputs a.in1
outputs a.out1""",
    "cyclic, two links": """count n
a = Z(2 -> 2, literal 3)
h = X(1 -> 1, literal 3) phase{1: 1/3}
c = Z(1 -> 2, literal 3)
wire a.out0 -- h.in0, h.out0 -- a.in0, a.out1 -- c.in0, c.out0 -- a.in1
repeat n as A: a, h, c
chain A: h.out0 -> a.in0, c.out0 -> a.in1 cyclic
outputs c.out1""",
    "tree": """count n
r = X(1 -> 1, literal 3) phase{1: 1/7}
t = X(1 -> 3, literal 3) phase{1: v/5}
wire r.out0 -- t.in0
repeat n as T: t
tree T: t.in0 <- t.out0, t.out1 level u position v
inputs r.in0
outputs t.out0, t.out1, t.out2""",
    "boxes on legs": """count n
a = Z(1 -> 3, literal 3) phase{1: 1/5}
b = X(1 -> 1, literal 3) phase{1: 1/9}
c = X(1 -> 1, literal 3) phase{1: 1/3}
wire a.out0 -- b.in0, a.out1 -- c.in0
repeat n as A: b
repeat n as B: c
inputs a.in0
outputs b.out0, c.out0, a.out2""",
}
FED = """graph: 3 nodes, 1 wires, 0 inputs -> 3 outputs
  scalar: 1
  parameters: none
  nodes:
    n0  Z  in: []  out: [d, d]
    n1  Z  in: [d]  out: [d, d]  boxes: !0
    n2  X  in: [d]  out: [d, d]  boxes: !1
  wires:
    n0.out0 -- n1.in0
  inputs: []
  outputs: [n0.out1, n2.out0, n2.out1]
  bang boxes:
    !0  x n + 1  nodes: n1  tree: n1.in0 <- n1.out0, n1.out1  level: u  position: v
    !1  x 2^(n + 1)  nodes: n2  index: m  feed: !0 -> n2.in0"""
ALIKE = ["pair, Z gate", "pair, qubits", "cyclic", "cyclic, two links", "boxes on legs"]


def _swapped(diagram: Diagram) -> Iterator[Diagram]:
    """``diagram`` with two legs of a spider swapped in its wires and boundary lists, each valid
    choice."""
    for nid, node in sorted(diagram.nodes.items()):
        for way in Direction:
            refs = [PortRef(nid, way, i) for i in range(len(node.legs(way)))]
            for p, q in itertools.combinations(refs, 2):
                to = {p: q, q: p}
                out = diagram.copy()
                for w in diagram.sorted_wires():
                    out.remove_wire(w.a, w.b)
                for w in diagram.sorted_wires():
                    out.add_wire(to.get(w.a, w.a), to.get(w.b, w.b))
                out.set_boundary_inputs([to.get(r, r) for r in diagram.boundary_inputs])
                out.set_boundary_outputs([to.get(r, r) for r in diagram.boundary_outputs])
                if not validate(out).errors:
                    yield out


def _alike(a: Diagram, b: Diagram) -> bool:
    """Whether the values agree at n = 0, 1, 2."""
    for n in range(3):
        x, y = (score(d, {"n": n, "k": 1}, max_elements=3**15).tensor for d in (a, b))
        if x.shape != y.shape or not np.allclose(x, y):
            return False
    return True


def _accepted(a: Diagram, b: Diagram) -> bool:
    try:
        kernel.iso(a, b)
    except kernel.KernelError:
        return False
    return True


@pytest.mark.parametrize("name", TEXTS)
def test_swapped_legs_are_the_same_only_where_the_values_agree(name: str) -> None:
    diagram = parse_dsl(TEXTS[name])
    for other in _swapped(diagram):
        same = isomorphic(diagram, other, symmetric_legs=True)
        key, form = canonical_form(diagram, symmetric_legs=True)
        other_key, other_form = canonical_form(other, symmetric_legs=True)
        assert canonical_key(other, symmetric_legs=True) == other_key
        assert (key == other_key) is same
        if form is not None and other_form is not None:
            assert (form == other_form) is same
        accepted = _accepted(diagram, other)
        assert accepted is same
        if accepted:
            assert _alike(diagram, other)


@pytest.mark.parametrize("name", ALIKE)
def test_legs_that_are_alike_stay_the_same(name: str) -> None:
    diagram = parse_dsl(TEXTS[name])
    others = list(_swapped(diagram))
    assert others and all(_accepted(diagram, other) for other in others)


@pytest.mark.parametrize("name", ["pair", "pair on X", "pair in a chain", "pair and aligned box"])
def test_swapped_pair_ports_have_no_proof(name: str) -> None:
    diagram = parse_dsl(TEXTS[name])
    others = [other for other in _swapped(diagram) if not _alike(diagram, other)]
    assert others
    for other in others:
        assert not _accepted(diagram, other) and not _accepted(other, diagram)


def test_no_verdict_equal_where_the_values_are_out_of_reach() -> None:
    diagram = parse_dsl(PAIR.format(a="Z", g="X", d=60))
    (other,) = _swapped(diagram)
    for clauses in (None, "n = 2"):
        found = decide_equal(diagram, other, restrict=clauses)
        assert found.verdict is not EqualityVerdict.EQUAL
        assert not prove(diagram, other, restrict=clauses).proved
    assert decide_equal(diagram, diagram.copy()).verdict is EqualityVerdict.EQUAL


def test_a_fed_leg_is_swapped_in_no_valid_diagram() -> None:
    diagram = parse_listing(FED)
    for other in _swapped(diagram):
        assert isomorphic(diagram, other, symmetric_legs=True)


@pytest.mark.parametrize("clauses", [None, "n = 2", "n >= 2"])
def test_a_wrong_comparison_gives_no_proof(
    clauses: str | None, monkeypatch: pytest.MonkeyPatch
) -> None:
    diagram = parse_dsl(PAIR.format(a="Z", g="X", d=60))
    (other,) = _swapped(diagram)
    monkeypatch.setattr(compare, "named_ports", lambda _: frozenset())
    assert isomorphic(diagram, other, symmetric_legs=True)
    with suspended():
        wrong = prove(diagram, other, restrict=clauses)
    assert wrong.proved and wrong.certificate is not None
    for run in (prove, prove_exhaustive) if clauses is None else (prove,):
        found = run(diagram, other, restrict=clauses)
        assert found.status is ProofStatus.CHECK_FAILED
        assert found.certificate is None and found.induction is None and not found.family_holds
        assert "withdrawn by the value check, pair: the sides differ" in found.reason
        assert "contradict each other" in found.why
    checked = check_proof(wrong.certificate)
    assert not checked.verified and "value check" in checked.reason
    with pytest.raises(kernel.KernelError, match="value check"):
        kernel.check(wrong.certificate)


def test_no_command_prints_a_proof_of_a_wrong_comparison(monkeypatch: pytest.MonkeyPatch) -> None:
    text = PAIR.format(a="Z", g="X", d=60)
    swapped = text.replace("a.out0 -- g.in0, g.out0 -- a.out1", "a.out1 -- g.in0, g.out0 -- a.out0")
    monkeypatch.setattr(compare, "named_ports", lambda _: frozenset())
    session = commands.Session()
    commands.run(session, f"define @r = {swapped}")
    commands.run(session, f"load {text}")
    for line in ("prove against @r", "prove against @r for n = 2", "decide against @r"):
        outcome = commands.execute(session, line)
        said = commands.format_outcome(outcome)
        assert not outcome.ok and "withdrawn by the value check" in said
        assert "holds for every" not in said and "certificate emits it" not in said
        assert not commands.run(session, "certificate lean").ok


def test_a_wrong_induction_step_gives_no_proof(monkeypatch: pytest.MonkeyPatch) -> None:
    spider = "count n; a = Z(1 -> 1, literal 3) phase{{1: {}}}"
    text = f"{spider}; repeat n as A: a; inputs a.in0; outputs a.out0"
    left, right = (parse_dsl(text.format(p)) for p in ("1/3", "2/3"))
    tier = induction.TierOutcome(induction.StepDischarge.CHAIN_WINDOW, True, "settled")
    monkeypatch.setattr(induction, "_run_tier", lambda *_, **__: tier)
    with suspended():
        assert prove_by_induction(left, right, certify_proof=False).proved
    for clauses in (None, "n >= 2"):
        found = prove_by_induction(left, right, certify_proof=False, restrict=clauses)
        assert found.verdict is Verdict.INCONCLUSIVE and not found.family_holds
        assert "withdrawn by the value check, pair: the sides differ" in found.reason
