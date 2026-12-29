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

"""Chain links through a child box (REMAINING_BUGS_SPEC 72.6): copy j of the child in one chain
copy is linked to copy j in the next, whichever count is instantiated first."""

from __future__ import annotations

import os

import pytest

from archytaszx.diagram.bangbox import BangBoxGrammarError, instantiate_symbol, peel_one
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.check import compare
from archytaszx.semantics.lean_net import check, lean_project

RING = """dim d
count n, l
v = Z(1 -> 2, d)
u = Z(1 -> 1, d)
wire v.out1 -- v.in0
repeat n as R: v, u
repeat l as C in R: v
chain R: v.out1 -> v.in0 cyclic
inputs u.in0
outputs v.out0, u.out0"""
"""n rings of l spiders: spider j of row m wired to spider j of row m + 1 (mod n)."""

GRID = """dim d
count n, l
v = Z(2 -> 3, d)
hv = F(d)
hh = F(d)
hs = X(0 -> 1, d)
he = Z(1 -> 0, d)
vs = X(0 -> 1, d)
ve = Z(1 -> 0, d)
wire hv.out0 -- v.in0, hh.out0 -- v.in1, hs.out0 -- hh.in0, v.out1 -- he.in0
wire vs.out0 -- hv.in0, v.out2 -- ve.in0
repeat n as R: v, hv, hh, hs, he
repeat l as C in R: v, hv, hh
chain C: v.out1 -> hh.in0
chain R: v.out2 -> hv.in0
repeat l as PH: vs
repeat l as PT: ve
outputs v.out0"""
"""The n x l grid graph state: rows chained through the column box C, the vertical ends in the
boxes PH and PT beside the row chain."""


def _ring(n: int, l: int) -> str:
    lines = ["dim d"] + [f"u{r} = Z(1 -> 1, d)" for r in range(n)]
    lines += [f"v{r}_{c} = Z(1 -> 2, d)" for r in range(n) for c in range(l)]
    lines.append(
        "wire "
        + ", ".join(f"v{r}_{c}.out1 -- v{(r + 1) % n}_{c}.in0" for r in range(n) for c in range(l))
    )
    lines.append("inputs " + ", ".join(f"u{r}.in0" for r in range(n)))
    outs = [x for r in range(n) for x in [*(f"v{r}_{c}.out0" for c in range(l)), f"u{r}.out0"]]
    lines.append("outputs " + ", ".join(outs))
    return "\n".join(lines)


def _grid(n: int, l: int, shift: int = 0, head: bool = False, tail: bool = False) -> str:
    """The flat n x l grid; with ``head`` (``tail``) the top (bottom) vertical legs are
    boundary inputs (outputs)."""
    lines = ["dim d"]
    wires, inputs, ends = [], [], []
    for r in range(n):
        lines += [f"hs{r} = X(0 -> 1, d)", f"he{r} = Z(1 -> 0, d)"]
        for c in range(l):
            lines += [f"v{r}_{c} = Z(2 -> 3, d)", f"hv{r}_{c} = F(d)", f"hh{r}_{c} = F(d)"]
            wires += [f"hv{r}_{c}.out0 -- v{r}_{c}.in0", f"hh{r}_{c}.out0 -- v{r}_{c}.in1"]
            wires.append(f"{f'hs{r}.out0' if c == 0 else f'v{r}_{c - 1}.out1'} -- hh{r}_{c}.in0")
            if r == 0 and head:
                inputs.append(f"hv0_{c}.in0")
                continue
            up = f"vs{c}.out0" if r == 0 else f"v{r - 1}_{(c + shift) % l}.out2"
            wires.append(f"{up} -- hv{r}_{c}.in0")
        wires.append(f"v{r}_{l - 1}.out1 -- he{r}.in0")
    for c in range(l):
        lines += [] if head else [f"vs{c} = X(0 -> 1, d)"]
        lines += [] if tail else [f"ve{c} = Z(1 -> 0, d)"]
        top = f"v{n - 1}_{c}.out2" if n else (None if head else f"vs{c}.out0")
        bottom = None if tail else f"ve{c}.in0"
        if top is None and bottom is None:
            lines.append(f"id{c} = Z(1 -> 1, d)")
            inputs.append(f"id{c}.in0")
            ends.append(f"id{c}.out0")
        elif top is None:
            inputs.append(f"{bottom}")
        elif bottom is None:
            ends.append(top)
        else:
            wires.append(f"{top} -- {bottom}")
    if wires:
        lines.append("wire " + ", ".join(wires))
    if inputs:
        lines.append("inputs " + ", ".join(inputs))
    outputs = [f"v{r}_{c}.out0" for r in range(n) for c in range(l)]
    lines.append("outputs " + ", ".join(outputs + ends))
    return "\n".join(lines)


def _at(text: str, order: tuple[str, str], n: int, l: int) -> Diagram:
    diagram = parse_dsl(text)
    for name in order:
        diagram = instantiate_symbol(diagram, name, {"n": n, "l": l}[name])
    return diagram


@pytest.mark.parametrize("order", [("n", "l"), ("l", "n")])
@pytest.mark.parametrize(("n", "l"), [(1, 1), (2, 2), (2, 3), (3, 2)])
def test_a_cyclic_chain_through_a_child_links_copy_to_copy(
    order: tuple[str, str], n: int, l: int
) -> None:
    result = compare(_at(RING, order, n, l), parse_dsl(_ring(n, l)), {"d": 2})
    assert result.matched, result.reason


@pytest.mark.parametrize("order", [("n", "l"), ("l", "n")])
@pytest.mark.parametrize(("n", "l"), [(1, 1), (2, 2), (2, 3), (3, 2), (3, 1)])
def test_an_open_chain_through_a_child_is_the_grid(order: tuple[str, str], n: int, l: int) -> None:
    result = compare(_at(GRID, order, n, l), parse_dsl(_grid(n, l)), {"d": 2})
    assert result.matched, result.reason


def test_a_shifted_grid_differs() -> None:
    assert not compare(_at(GRID, ("n", "l"), 2, 2), parse_dsl(_grid(2, 2, 1)), {"d": 2}).matched


def test_the_column_chain_has_no_peel() -> None:
    diagram = parse_dsl(GRID)
    column = next(box for box in diagram.bang_boxes.values() if box.parent is not None)
    with pytest.raises(BangBoxGrammarError, match="through a child box"):
        peel_one(diagram, column.id)


@pytest.mark.parametrize("reverse", [False, True])
@pytest.mark.parametrize(("k", "l"), [(0, 1), (1, 2), (2, 2), (1, 3)])
def test_the_row_chain_peels_through_its_child(reverse: bool, k: int, l: int) -> None:
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import rename_multiplicity

    text = (
        GRID.replace("chain R: v.out2 -> hv.in0", "chain R: hv.in0 -> v.out2") if reverse else GRID
    )
    diagram = rename_multiplicity(parse_dsl(text), "n", Mult("s") + 1)
    row = next(box for box in diagram.bang_boxes.values() if box.parent is None and box.links)
    peeled = peel_one(diagram, row.id).diagram
    at = {"s": k, "l": l, "d": 2}
    expected = instantiate_symbol(instantiate_symbol(diagram, "s", k), "l", l)
    result = compare(instantiate_symbol(instantiate_symbol(peeled, "s", k), "l", l), expected, at)
    assert result.matched, result.reason
    if not reverse:
        assert compare(expected, parse_dsl(_grid(k + 1, l)), at).matched


def _open_grid(head: bool, tail: bool) -> str:
    """GRID with the top (``head``) or bottom (``tail``) vertical legs on the boundary."""
    text = GRID
    inputs, outputs = "", ["v.out0"]
    if head:
        text = text.replace("repeat l as PH: vs\n", "").replace("vs = X(0 -> 1, d)\n", "")
        text = text.replace("vs.out0 -- hv.in0, ", "")
        inputs = "inputs hv.in0\n"
    if tail:
        text = text.replace("repeat l as PT: ve\n", "").replace("ve = Z(1 -> 0, d)\n", "")
        text = text.replace(", v.out2 -- ve.in0", "").replace("wire v.out2 -- ve.in0\n", "")
        outputs.append("v.out2")
    return text.replace("outputs v.out0", inputs + "outputs " + ", ".join(outputs))


@pytest.mark.parametrize(("head", "tail"), [(True, False), (False, True), (True, True)])
@pytest.mark.parametrize("order", [("n", "l"), ("l", "n")])
@pytest.mark.parametrize(("n", "l"), [(0, 2), (1, 1), (2, 3)])
def test_a_chain_end_at_a_boundary_slot_is_the_open_grid(
    head: bool, tail: bool, order: tuple[str, str], n: int, l: int
) -> None:
    diagram = _at(_open_grid(head, tail), order, n, l)
    result = compare(diagram, parse_dsl(_grid(n, l, head=head, tail=tail)), {"d": 2})
    assert result.matched, result.reason
    if n >= 2:
        shifted = parse_dsl(_grid(n, l, 1, head=head, tail=tail))
        assert not compare(diagram, shifted, {"d": 2}).matched


@pytest.mark.parametrize(("head", "tail"), [(True, False), (False, True), (True, True)])
@pytest.mark.parametrize("reverse", [False, True])
def test_a_chain_with_a_boundary_end_peels(head: bool, tail: bool, reverse: bool) -> None:
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import rename_multiplicity

    text = _open_grid(head, tail)
    if reverse:
        text = text.replace("chain R: v.out2 -> hv.in0", "chain R: hv.in0 -> v.out2")
    diagram = rename_multiplicity(parse_dsl(text), "n", Mult("s") + 1)
    row = next(box for box in diagram.bang_boxes.values() if box.parent is None and box.links)
    peeled = peel_one(diagram, row.id).diagram
    for k, l in [(0, 1), (2, 3)]:
        at = {"s": k, "l": l, "d": 2}
        got = instantiate_symbol(instantiate_symbol(peeled, "s", k), "l", l)
        expected = instantiate_symbol(instantiate_symbol(diagram, "s", k), "l", l)
        assert compare(got, expected, at).matched


BINDERS = """count n, l
b = B(literal 2, literal 2^m)
u = X(0 -> 1, literal 2)
w = Z(1 -> 0, literal 2)
wire u.out0 -- w.in0
repeat n as R index m: b, u, w
repeat l as C in R: b
chain R: b.out0 -> b.in1
inputs b.in1, b.in0
outputs b.out0"""
"""l binder chains B(2, 2^m) side by side, their dimension 1 heads and 2^n tails on the
boundary."""


def _binders(n: int, l: int, shift: int = 0) -> str:
    lines = [f"b{r}_{c} = B(literal 2, literal {2**r})" for c in range(l) for r in range(n)]
    wires, inputs, outputs = [], [], []
    for r in range(n):
        lines += [f"u{r} = X(0 -> 1, literal 2)", f"w{r} = Z(1 -> 0, literal 2)"]
        wires.append(f"u{r}.out0 -- w{r}.in0")
    for c in range(l):
        if n == 0:
            lines.append(f"i{c} = Z(1 -> 1, literal 1)")
        inputs.append(f"b0_{c}.in1" if n else f"i{c}.in0")
        outputs.append(f"b{n - 1}_{c}.out0" if n else f"i{c}.out0")
    for r in range(n):
        for c in range(l):
            inputs.append(f"b{r}_{c}.in0")
            if r + 1 < n:
                wires.append(f"b{r}_{c}.out0 -- b{r + 1}_{(c + shift) % l}.in1")
    if wires:
        lines.append("wire " + ", ".join(wires))
    lines += ["inputs " + ", ".join(inputs), "outputs " + ", ".join(outputs)]
    return "\n".join(lines)


@pytest.mark.parametrize("order", [("n", "l"), ("l", "n")])
@pytest.mark.parametrize(("n", "l"), [(0, 1), (1, 2), (2, 1), (2, 2), (3, 2)])
def test_boundary_chain_ends_reading_the_index_take_its_end_values(
    order: tuple[str, str], n: int, l: int
) -> None:
    diagram = _at(BINDERS, order, n, l)
    result = compare(diagram, parse_dsl(_binders(n, l)), {"n": n})
    assert result.matched, result.reason
    if n >= 2 and l >= 2:
        assert not compare(diagram, parse_dsl(_binders(n, l, 1)), {"n": n}).matched


def test_boundary_chain_ends_reading_the_index_peel() -> None:
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import rename_multiplicity

    diagram = rename_multiplicity(parse_dsl(BINDERS), "n", Mult("s") + 1)
    row = next(box for box in diagram.bang_boxes.values() if box.parent is None and box.links)
    peeled = peel_one(diagram, row.id).diagram
    for k, l in [(0, 1), (1, 2), (2, 2)]:
        got = instantiate_symbol(instantiate_symbol(peeled, "s", k), "l", l)
        assert compare(got, parse_dsl(_binders(k + 1, l)), {"s": k}).matched


def _grid_pair(s: int) -> tuple[Diagram, Diagram]:
    """Boxed cluster_state_2d's translation (vertical CZ^s) and its specification."""
    from pathlib import Path

    from benchmarks import ir, translate
    from benchmarks.subject import _load, spec_context

    subject = _load(Path(__file__).parents[1] / "benchmarks/subjects/cluster_state_2d.py")
    eq = subject.equations[0]
    c = eq.circuit("n", "d")
    gates = tuple(
        ir.Chain(
            g.count,
            tuple(ir.CZ(h.c, h.t, s) if isinstance(h, ir.CZ) else h for h in g.body),
            g.carries,
        )
        if isinstance(g, ir.Chain)
        else g
        for g in c.gates
    )
    c = ir.Circuit(c.wires, gates, c.registers, c.dims, c.scalar)
    body = translate.translate(c, translate.Context(values={}, literal=frozenset())).body
    spec = eq.specification(spec_context(subject, None, None, False))
    return parse_dsl("dim d\ncount n\n" + body), parse_dsl("dim d\ncount n\n" + spec)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_the_boxed_grid_cluster_state_is_its_graph_state(n: int) -> None:
    from archytaszx.semantics.check import instantiate

    left, right = _grid_pair(1)
    assert compare(
        instantiate(left, {"n": n, "d": 3}), instantiate(right, {"n": n, "d": 3}), {}
    ).matched
    if n >= 2:
        left, right = _grid_pair(-1)
        both = (instantiate(left, {"n": n, "d": 3}), instantiate(right, {"n": n, "d": 3}))
        assert not compare(*both, {}).matched


def test_instantiating_a_count_fills_it_into_node_dimensions() -> None:
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.semantics.induction import rename_multiplicity

    diagram = rename_multiplicity(parse_dsl(BINDERS), "n", Mult("s") + 1)
    row = next(box for box in diagram.bang_boxes.values() if box.parent is None and box.links)
    peeled = peel_one(diagram, row.id).diagram
    for order in [("s", "l"), ("l", "s")]:
        got = peeled
        for name in order:
            got = instantiate_symbol(got, name, 2)
        for node in got.nodes.values():
            assert all(not p.dim.free_symbols for p in (*node.inputs, *node.outputs))
            assert node.phase is None or not node.phase.free_symbols


def _link_identity(text: str, gen: str) -> str:
    """``text`` (GRID or an open grid) with the node ``gen`` between the row link and hv.in0."""
    text = text.replace("hv = F(d)\n", f"hv = F(d)\ni = {gen}\n")
    text = text.replace("repeat n as R: v, hv, hh, hs, he", "repeat n as R: v, hv, hh, hs, he, i")
    text = text.replace("repeat l as C in R: v, hv, hh", "repeat l as C in R: v, hv, hh, i")
    text = text.replace("chain R: v.out2 -> hv.in0", "chain R: v.out2 -> i.in0")
    text = text.replace("wire hv.out0 -- v.in0,", "wire i.out0 -- hv.in0, hv.out0 -- v.in0,")
    text = text.replace("vs.out0 -- hv.in0", "vs.out0 -- i.in0")
    return text.replace("inputs hv.in0", "inputs i.in0")


def _binder_identity(gen: str, tail: bool = False) -> str:
    """BINDERS with the node ``gen`` between the row link and b.in1 (b.out0 with ``tail``)."""
    text = BINDERS.replace(
        "b = B(literal 2, literal 2^m)\n", f"b = B(literal 2, literal 2^m)\ni = {gen}\n"
    )
    text = text.replace("index m: b, u, w", "index m: b, u, w, i")
    text = text.replace("repeat l as C in R: b", "repeat l as C in R: b, i")
    if tail:
        text = text.replace("chain R: b.out0 -> b.in1", "chain R: i.out0 -> b.in1")
        text = text.replace("wire u.out0 -- w.in0", "wire u.out0 -- w.in0, b.out0 -- i.in0")
        return text.replace("outputs b.out0", "outputs i.out0")
    text = text.replace("chain R: b.out0 -> b.in1", "chain R: b.out0 -> i.in0")
    text = text.replace("wire u.out0 -- w.in0", "wire u.out0 -- w.in0, i.out0 -- b.in1")
    return text.replace("inputs b.in1, b.in0", "inputs i.in0, b.in0")


def _link_identity_pair(case: int) -> tuple[str, str, str]:
    """A diagram, it with an identity on its zipped chain link, and with a non-identity there."""
    if case >= 4:
        dim = "2^m" if case == 4 else "2^(m+1)"
        return (
            BINDERS,
            _binder_identity(f"Z(1 -> 1, literal {dim})", case == 5),
            _binder_identity(f"F(literal {dim})", case == 5),
        )
    base = GRID if case == 0 else _open_grid(case != 2, case != 1)
    return base, _link_identity(base, "Z(1 -> 1, d)"), _link_identity(base, "F(d)")


@pytest.mark.parametrize("case", range(6))
def test_an_identity_on_a_zipped_chain_link_is_removed(case: int) -> None:
    from archytaszx.semantics.decide import decide_equal

    base, identity, other = _link_identity_pair(case)
    decision = decide_equal(parse_dsl(base), parse_dsl(identity), samples=[])
    assert decision.verdict.value == "equal", decision.reason
    assert decision.proof is not None
    assert decide_equal(parse_dsl(base), parse_dsl(other), samples=[]).verdict.value != "equal"
    swapped = identity.replace("hv = F(d)", "hv = Z(1 -> 1, d)")
    if swapped != identity:
        assert decide_equal(parse_dsl(base), parse_dsl(swapped)).verdict.value != "equal"


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.parametrize("case", [4, 5])
def test_lean_checks_the_link_identity_removal_export(case: int, tmp_path: object) -> None:
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import decide_equal

    base, identity, _ = _link_identity_pair(case)
    left, right = parse_dsl(base), parse_dsl(identity)
    theorem = kernel.from_decision(decide_equal(left, right, samples=[]), left, right)
    for semantic in (False, True):
        source = kernel.lean(theorem, "main", semantic=semantic)
        ok, output = check(source, f"{tmp_path}/link{case}{semantic}.lean")
        assert ok, output
        assert ": error" not in output and "sorry" not in output, output


SCALED = """dim d
count n, l
v = Z(1 -> 1, d)
u = Z(1 -> 1, d)
repeat n as R index i: v, u
repeat l as C in R: v
copy scalar C: 2^n
scalar 3^n"""
"""Copies of a box whose copy scalar reads the parent count, under a diagram scalar reading it."""


def test_instantiating_a_count_fills_it_into_the_scalar_and_copy_scalars() -> None:
    from archytaszx.semantics.decide import _instantiate_index
    from archytaszx.semantics.prove import induction_base

    d = parse_dsl(SCALED)
    got = instantiate_symbol(d, "n", 2)
    assert str(got.scalar) == "9"
    assert [str(b.copy_scalar) for b in got.bang_boxes.values()] == ["4", "4"]
    assert str(instantiate_symbol(got, "l", 2).scalar) == "2304"
    got = _instantiate_index(d, "n", 3)
    assert str(got.scalar) == "27"
    assert [str(b.copy_scalar) for b in got.bang_boxes.values()] == ["8", "8", "8"]
    assert str(induction_base(d, "n").scalar) == "1"


def test_a_child_copy_scalar_is_taken_per_parent_copy_in_either_order() -> None:
    from archytaszx.semantics.check import instantiate

    d = parse_dsl(SCALED)
    for order in [("n", "l"), ("l", "n")]:
        got = d
        for name in order:
            got = instantiate_symbol(got, name, 2)
        assert str(got.scalar) == "2304"
    assert str(instantiate(d, {"n": 2, "l": 2, "d": 2}).scalar) == "2304"
    assert str(instantiate(d, {"n": 2, "l": 3, "d": 2}).scalar) == str(9 * 2 ** (2 * 2 * 3))


NESTED_PAIRS = (
    """graph: 2 nodes, 2 wires, 0 inputs -> 1 output
  scalar: 1
  parameters: none
  nodes:
    n0  Z  in: []  out: [d, d, d]  boxes: !0 > !1
    n1  F  in: [d]  out: [d]  boxes: !0 > !2
  wires:
    n0.out1 -- n1.in0
    n0.out2 -- n1.out0
  inputs: []
  outputs: [n0.out0]
  bang boxes:
    !0  x l  nodes: n0, n1
      !1  x n + 1  nodes: n0  index: j  copy scalar: 3^j
      !2  x 1  nodes: n1  copy scalar: 2^(j + m)  pairs of: !1 index: m  left: n0.out1"""
    "  right: n0.out2"
)
"""A pair box with a copy scalar over an indexed box, both under a live box."""


def test_a_nested_pair_copy_scalar_is_taken_per_parent_copy_in_either_order() -> None:
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.graph import BangBoxId
    from archytaszx.diagram.validate import validate
    from archytaszx.repl.parser import parse_listing
    from archytaszx.semantics.check import instantiate

    d = parse_listing(NESTED_PAIRS)
    expected = str(2 ** (2 * 6) * 3 ** (2 * 3))
    results = []
    for order in [("n", "l"), ("l", "n")]:
        got = d
        for name in order:
            got = instantiate_symbol(got, name, 2)
        assert str(got.scalar) == expected
        assert not validate(got).errors
        assert len(got.nodes) == 12
        results.append(got)
    assert isomorphic(results[0], results[1])
    assert str(instantiate(d, {"n": 2, "l": 2, "d": 2}).scalar) == expected
    peeled = peel_one(d, BangBoxId(1)).diagram
    for order in [("n", "l"), ("l", "n")]:
        got = peeled
        for name in order:
            got = instantiate_symbol(got, name, 2)
        assert str(got.scalar) == expected
        assert isomorphic(got, results[0])


NESTED_PAIRS_DSL = """dim d
count n, l
a = Z(0 -> 3, d)
f = F(d)
wire a.out1 -- f.in0, a.out2 -- f.out0
outputs a.out0
repeat l as L: a, f
repeat n + 1 as B index j in L: a
pairs Q of B index m in L: f
copy scalar B: 3^j
copy scalar Q: 2^(j + m)
left Q: a.out1
right Q: a.out2"""
"""NESTED_PAIRS in the DSL, the pair box nested by ``in L``."""


def test_a_dsl_pair_box_takes_an_in_parent() -> None:
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.repl.parser import ParseDomainError, parse_listing

    d = parse_dsl(NESTED_PAIRS_DSL)
    assert isomorphic(d, parse_listing(NESTED_PAIRS))
    assert [b.parent for b in d.bang_boxes.values()] == [None, 0, 0]
    with pytest.raises(ParseDomainError, match="overlap"):
        parse_dsl(NESTED_PAIRS_DSL.replace("index m in L", "index m"))


TREE_BOX = "tree: n1.in0 <- n1.out0, n1.out1  level: L  position: P  copy scalar: 2^L*3^P"
"""A binary tree box's fields, its copy scalar reading its level and position."""

NESTED_TREE = f"""graph: 2 nodes, 1 wires, 0 inputs -> 2 outputs
  scalar: 1
  parameters: none
  nodes:
    n0  Z  in: []  out: [d]  boxes: !0
    n1  Z  in: [d]  out: [d, d]  phase[d]: {{1: P/8 + L/16}} turns  boxes: !0 > !1
  wires:
    n0.out0 -- n1.in0
  inputs: []
  outputs: [n1.out0, n1.out1]
  bang boxes:
    !0  x l + 1  nodes: n0, n1
      !1  x n + 1  nodes: n1  {TREE_BOX}"""
"""A binary tree box reading its level and position, under a live box."""

FED_TOP = f"""graph: 3 nodes, 1 wires, 0 inputs -> 1 output
  scalar: 1
  parameters: none
  nodes:
    n0  Z  in: []  out: [d, d]  boxes: !0
    n1  Z  in: [d]  out: [d, d]  boxes: !1
    n2  X  in: [d]  out: []  boxes: !2
  wires:
    n0.out0 -- n1.in0
  inputs: []
  outputs: [n0.out1]
  bang boxes:
    !0  x l + 1  nodes: n0
    !1  x n + 1  nodes: n1  {TREE_BOX}
    !2  x 2^(n + 1)  nodes: n2  index: m  copy scalar: 5^m  feed: !1 -> n2.in0"""
"""A binary tree box feeding an indexed box, beside a live box."""

TREE_FACTOR = 2 * (4 * 12)
"""The tree copy scalar over depth 2."""


def _both_orders(d: Diagram, expected: str) -> Diagram:
    """``d`` at n = l = 1 in both instantiation orders, checked against ``expected``, validity
    and each other; the first result."""
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.validate import validate

    results = []
    for order in [("n", "l"), ("l", "n")]:
        got = d
        for name in order:
            got = instantiate_symbol(got, name, 1)
        assert str(got.scalar) == expected
        assert not validate(got).errors
        results.append(got)
    assert isomorphic(results[0], results[1])
    return results[0]


def _peel_agrees(d: Diagram, box_id: int, first: Diagram, expected: str) -> None:
    """Peeling ``box_id`` off ``d`` then instantiating n = l = 1 in either order gives
    ``first``."""
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.graph import BangBoxId

    peeled = peel_one(d, BangBoxId(box_id)).diagram
    for order in [("n", "l"), ("l", "n")]:
        got = peeled
        for name in order:
            got = instantiate_symbol(got, name, 1)
        assert str(got.scalar) == expected
        assert isomorphic(got, first)


def test_a_nested_tree_box_agrees_in_either_order_and_with_a_peel() -> None:
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.graph import BangBoxId
    from archytaszx.repl.parser import parse_listing
    from archytaszx.semantics.check import instantiate

    d = parse_listing(NESTED_TREE)
    expected = str(TREE_FACTOR**2)
    first = _both_orders(d, expected)
    assert len(first.nodes) == 8 and len(first.boundary_outputs) == 8
    direct = instantiate(d, {"n": 1, "l": 1, "d": 2})
    assert str(direct.scalar) == expected
    assert isomorphic(direct, instantiate(first, {"d": 2}))
    _peel_agrees(d, 0, first, expected)
    with pytest.raises(BangBoxGrammarError):
        peel_one(d, BangBoxId(1))


def test_a_fed_box_nested_under_a_live_box_agrees_in_either_order_and_with_a_peel() -> None:
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.graph import BangBoxId
    from archytaszx.diagram.validate import validate
    from archytaszx.repl.parser import ParseDomainError, parse_listing
    from archytaszx.semantics.check import instantiate

    top = parse_listing(FED_TOP)
    nested = (
        FED_TOP.replace("boxes: !1", "boxes: !0 > !1")
        .replace("boxes: !2", "boxes: !0 > !2")
        .replace("nodes: n0\n", "nodes: n0, n1, n2\n")
        .replace("    !1", "      !1")
        .replace("    !2", "      !2")
    )
    with pytest.raises(ParseDomainError, match="nested"):
        parse_listing(nested)
    d = top.copy()
    for box_id in sorted(d.bang_boxes, reverse=True):
        d.remove_bang_box(box_id)
    live, tree, fed = (top.bang_boxes[BangBoxId(i)] for i in range(3))
    parent = d.add_bang_box(live.multiplicity, node_scope=frozenset(top.nodes))
    tree_id = d.add_bang_box(
        tree.multiplicity,
        node_scope=tree.node_scope,
        parent=parent,
        tree=tree.tree,
        tree_parent=tree.tree_parent,
        level=tree.level,
        position=tree.position,
        copy_scalar=tree.copy_scalar,
    )
    d.add_bang_box(
        fed.multiplicity,
        node_scope=fed.node_scope,
        parent=parent,
        index=fed.index,
        copy_scalar=fed.copy_scalar,
        feed=tree_id,
        feed_port=fed.feed_port,
    )
    assert any("nested" in issue.message for issue in validate(d).errors)
    expected = str((TREE_FACTOR * 5**6) ** 2)
    first = _both_orders(d, expected)
    assert len(first.nodes) == 16 and len(first.boundary_outputs) == 2
    assert isomorphic(instantiate(d, {"n": 1, "l": 1, "d": 2}), instantiate(first, {"d": 2}))
    _peel_agrees(d, int(parent), first, expected)
    with pytest.raises(BangBoxGrammarError):
        peel_one(d, tree_id)


NESTED_INDEX = """graph: 2 nodes, 1 wires, 0 inputs -> 1 output
  scalar: 1
  parameters: none
  nodes:
    n0  Z  in: []  out: [d]  boxes: !0
    n1  Z  in: [d]  out: [d]  phase[d]: {1: j/8} turns  boxes: !0 > !1
  wires:
    n0.out0 -- n1.in0
  inputs: []
  outputs: [n1.out0]
  bang boxes:
    !0  x l + 1  nodes: n0, n1
      !1  x n + 1  nodes: n1  index: j"""
"""An indexed box reading its index, under a live box."""


def test_sibling_copies_of_an_indexed_box_share_its_index_name() -> None:
    from archytaszx.diagram.graph import BangBoxId
    from archytaszx.diagram.validate import IssueKind, validate
    from archytaszx.repl.parser import ParseDomainError, parse_listing

    d = parse_listing(NESTED_INDEX)
    for got in (peel_one(d, BangBoxId(0)).diagram, instantiate_symbol(d, "l", 1)):
        assert len([b for b in got.bang_boxes.values() if b.index == "j"]) == 2
        assert not validate(got).errors
        reader = next(n for n in got.nodes.values() if n.phase is not None)
        stray = next(
            nid
            for nid in got.nodes
            if all(nid not in b.node_scope for b in got.bang_boxes.values() if b.index == "j")
        )
        got.set_phase(stray, reader.phase)
        kinds = [issue.kind for issue in validate(got).errors]
        assert IssueKind.BANGBOX_INDEX_OUT_OF_SCOPE in kinds
    stray_line = "out: [d]  phase[d]: {1: j/8} turns  boxes: !0\n"
    with pytest.raises(ParseDomainError, match="outside its scope"):
        parse_listing(NESTED_INDEX.replace("out: [d]  boxes: !0\n", stray_line))


NESTED_AT_ZERO = "dim d; count m, p; v = Z(1 -> 1, d); "
"""The first lines of a box with a chained or tree box in it."""

ZERO_CHAIN = NESTED_AT_ZERO + (
    "w = Z(1 -> 1, d); repeat m as V: v, w; repeat p as U in V: w; "
    "chain U: w.out0 -> w.in0; inputs v.in0, w.in0; outputs v.out0, w.out0"
)
ZERO_TREE = NESTED_AT_ZERO + (
    "w = Z(1 -> 2, d); repeat m as V: v, w; repeat p as U in V: w; "
    "tree U: w.in0 <- w.out0, w.out1; inputs v.in0, w.in0; outputs v.out0, w.out0, w.out1"
)
ONE_WIRE = "dim d; v = Z(1 -> 1, d); inputs v.in0; outputs v.out0"
EMPTY = "dim d; a = Z(0 -> 1, d); b = Z(1 -> 0, d); wire a.out0 -- b.in0; scalar 1/d"
UNCHAINED = "dim d; count m; v = Z(1 -> 1, d); repeat m as V: v; inputs v.in0; outputs v.out0"


@pytest.mark.parametrize("nested", [ZERO_CHAIN, ZERO_TREE])
@pytest.mark.parametrize("copies", [0, 1, 2])
def test_no_copies_of_a_box_leave_nothing_of_its_chain_or_tree(nested: str, copies: int) -> None:
    from archytaszx.diagram.bangbox import free_mult_symbols

    values = {"m": 0, "p": copies}
    for order in [("m", "p"), ("p", "m")]:
        got = parse_dsl(nested)
        for name in order:
            if name in free_mult_symbols(got):
                got = instantiate_symbol(got, name, values[name])
        assert not (got.nodes or got.wires or got.bang_boxes)
        assert not (got.boundary_inputs or got.boundary_outputs)


@pytest.mark.parametrize("nested", [ZERO_CHAIN, ZERO_TREE])
@pytest.mark.parametrize("copies", [1, 2, 3])
def test_a_chain_or_tree_at_no_copies_leaves_a_wire_per_copy_of_the_box_around_it(
    nested: str, copies: int
) -> None:
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.diagram.validate import validate

    d = parse_dsl(nested)
    first = instantiate_symbol(instantiate_symbol(d, "m", copies), "p", 0)
    inner = instantiate_symbol(d, "p", 0)
    assert not validate(inner).errors
    last = instantiate_symbol(inner, "m", copies)
    assert len(last.boundary_inputs) == len(last.boundary_outputs) == 2 * copies
    assert isomorphic(first, last)


THROUGH = (
    "dim d; count m, p; x = Z(0 -> 1, d); y = {}; w = Z(1 -> 1, d); a = Z(0 -> 1, d); "
    "b = X(1 -> 0, d); wire x.out0 -- w.in0, w.out0 -- y.in0, a.out0 -- b.in0; "
    "repeat m as V: w, a, b; repeat p as U in V: w; chain U: w.out0 -> w.in0"
)
"""A nested chain between two spiders outside both boxes."""


@pytest.mark.parametrize("end", ["Z(1 -> 0, d)", "X(1 -> 0, d)"])
@pytest.mark.parametrize("m", [0, 1, 2, 3])
@pytest.mark.parametrize("p", [0, 1, 2])
def test_a_nested_chain_between_outside_spiders_agrees_in_either_order(
    end: str, m: int, p: int
) -> None:
    d = parse_dsl(THROUGH.format(end))
    got = []
    for order in [{"m": m, "p": p}, {"p": p, "m": m}]:
        at = d
        for name, value in order.items():
            if any(name in b.multiplicity.free_symbols for b in at.bang_boxes.values()):
                at = instantiate_symbol(at, name, value)
        got.append(at)
    assert compare(got[0], got[1], {"d": 3}).matched


def test_no_copies_of_a_box_leave_nothing_of_a_fed_box_in_it() -> None:
    from archytaszx.diagram.graph import BangBoxId
    from archytaszx.repl.parser import parse_listing

    top = parse_listing(FED_TOP.replace("x l + 1", "x l").replace("n + 1", "n"))
    d = top.copy()
    for box_id in sorted(d.bang_boxes, reverse=True):
        d.remove_bang_box(box_id)
    live, tree, fed = (top.bang_boxes[BangBoxId(i)] for i in range(3))
    parent = d.add_bang_box(live.multiplicity, node_scope=frozenset(top.nodes))
    tree_id = d.add_bang_box(
        tree.multiplicity,
        node_scope=tree.node_scope,
        parent=parent,
        tree=tree.tree,
        tree_parent=tree.tree_parent,
        level=tree.level,
        position=tree.position,
        copy_scalar=tree.copy_scalar,
    )
    d.add_bang_box(
        fed.multiplicity,
        node_scope=fed.node_scope,
        parent=parent,
        index=fed.index,
        copy_scalar=fed.copy_scalar,
        feed=tree_id,
        feed_port=fed.feed_port,
    )
    first = instantiate_symbol(d, "l", 0)
    last = instantiate_symbol(instantiate_symbol(d, "n", 1), "l", 0)
    for got in (first, last):
        assert not (got.nodes or got.wires or got.bang_boxes or got.boundary_outputs)
        assert str(got.scalar) == "1"


@pytest.mark.parametrize("nested", [ZERO_CHAIN, ZERO_TREE])
@pytest.mark.parametrize(
    ("other", "answer"), [(ONE_WIRE, "unequal"), (EMPTY, "equal"), (UNCHAINED, "equal")]
)
def test_the_answer_at_no_copies_of_a_box_around_a_chain(
    nested: str, other: str, answer: str
) -> None:
    from archytaszx.repl.commands import Session, format_outcome, run

    session = Session()
    assert run(session, f"define @r = {other}").ok and run(session, f"load {nested}").ok
    said = format_outcome(run(session, "decide against @r for m = 0"))
    assert said.startswith(f"decide: {answer} for m = 0")


@pytest.mark.parametrize(
    ("other", "answer"),
    [
        ("repeat m as V: v, w; inputs v.in0, w.in0; outputs v.out0, w.out0", "equal"),
        ("repeat m as V: v; inputs v.in0, w.in0; outputs v.out0, w.out0", "unequal"),
    ],
)
def test_the_answer_at_no_copies_of_a_chain_in_a_box(other: str, answer: str) -> None:
    from archytaszx.repl.commands import Session, format_outcome, run

    session = Session()
    right = f"dim d; count m; v = Z(1 -> 1, d); w = Z(1 -> 1, d); {other}"
    assert run(session, f"define @r = {right}").ok and run(session, f"load {ZERO_CHAIN}").ok
    said = format_outcome(run(session, "decide against @r for p = 0"))
    assert said.startswith(f"decide: {answer} ")


TREE_WITH_BOX = (
    "count n, m, k; a = Z(1 -> 1, literal 2); b = Z(1 -> 2, literal 2); "
    "c = X(1 -> 1, literal 2) phase{1: 1/3}; repeat n as A: a, b, c; repeat m as B in A: b, c; "
    "repeat k as C in B: c; tree B: b.in0 <- b.out0, b.out1; "
    "inputs a.in0, b.in0, c.in0; outputs a.out0, b.out0, b.out1, c.out0"
)
"""A tree box that holds a box with boundary slots, in a live box."""


@pytest.mark.parametrize(
    "sizes", [(0, 0, 0), (1, 0, 1), (2, 0, 2), (1, 1, 1), (2, 1, 2), (1, 2, 1)]
)
def test_a_tree_box_with_a_box_in_it_agrees_in_every_order(sizes: tuple[int, int, int]) -> None:
    import itertools

    from archytaszx.diagram.bangbox import free_mult_symbols
    from archytaszx.diagram.validate import validate

    n, m, k = sizes
    legs = n * (1 + 1 + k * (2**m - 1)), n * (1 + 2**m + k * (2**m - 1))
    found = []
    for order in itertools.permutations(zip("nmk", sizes, strict=True)):
        got = parse_dsl(TREE_WITH_BOX)
        for name, value in order:
            if name in free_mult_symbols(got):
                got = instantiate_symbol(got, name, value)
        assert not validate(got).errors
        assert (len(got.boundary_inputs), len(got.boundary_outputs)) == legs
        found.append(got)
    for other in found[1:] if sum(legs) <= 12 else ():
        assert compare(found[0], other, {}).matched


@pytest.mark.parametrize(
    ("scope", "answer"), [("a, b", "equal"), ("a", "unequal"), ("a, b, c", "unequal")]
)
def test_the_answer_at_no_copies_of_a_tree_with_a_box_in_it(scope: str, answer: str) -> None:
    from archytaszx.repl.commands import Session, format_outcome, run

    session = Session()
    nodes = [f"{v} = Z(1 -> 1, literal 2)" for v in scope.split(", ")]
    ends = [", ".join(f"{v}.{p}0" for v in scope.split(", ")) for p in ("in", "out")]
    right = f"count n; {'; '.join(nodes)}; repeat n: {scope}; inputs {ends[0]}; outputs {ends[1]}"
    assert run(session, f"define @r = {right}").ok and run(session, f"load {TREE_WITH_BOX}").ok
    said = format_outcome(run(session, "decide against @r for m = 0"))
    assert said.startswith(f"decide: {answer} "), said
