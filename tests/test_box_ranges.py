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

"""Bang boxes read as index ranges, and the Lean export over them."""

from __future__ import annotations

import os

import numpy as np
import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.diagram.bangbox import instantiate_symbol, substitute_count
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.box_ranges import as_ranges, export_ranges, range_pair
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, decide_equal


def _graph(
    head: str = "Z(0 -> 3, d)",
    pair: str = "F(d)",
    count: str = "n + 1",
    pairs: str = "",
    copies: str = "",
    scalar: str = "1",
) -> str:
    """A spider per copy and a node per pair of copies."""
    return f"""dim d
count n
repeat {count} as V index j: v
v = {head}
pairs P of V index m: f
f = {pair}
left P: v.out1
right P: v.out2
wire v.out1 -- f.in0, f.out0 -- v.out2
outputs v.out0
{pairs}
{copies}
scalar {scalar}
"""


def _circuit(count: str = "n + 1", pair: str = "F(d)", scalars: str = "") -> str:
    """The same from X spiders through a Fourier box, the pair nodes between two Z spiders."""
    return f"""dim d
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = Z(2 -> 1, d)
g3 = Z(1 -> 2, d)
g4 = {pair}
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g2.out0 -- g3.in0, g3.out1 -- g4.in0, g4.out0 -- g2.in1
repeat {count} as C index j: g0, g1, g2, g3
pairs P of C index m: g4
left P: g3.out1
right P: g2.in1
outputs g3.out0
{scalars}
"""


FAN = """dim d
count n
z = Z(1 -> 2, d) phase{1: a}
f = F(d)
repeat n as B: f
wire z.out1 -- f.in0
inputs z.in0
outputs f.out0, z.out0
"""
"""A spider outside a box with a leg into every copy."""

SCALED = (
    _circuit(scalars="copy scalar P: sqrt(d)\nscalar d^(-n/2 - 1/2)"),
    _graph(pairs="copy scalar P: d^(1/2)", copies="copy scalar V: d^(-1/2)"),
)


def _at(text: str, n: int) -> tuple[Diagram, Diagram]:
    """The program at ``n`` copies by its boxes, and by its ranges."""
    d = parse_dsl(text)
    family = as_ranges(d)
    return substitute_count(instantiate_symbol(d, "n", n), "n", n), family.substitute({"n": n})


@pytest.mark.parametrize("n", range(4))
@pytest.mark.parametrize("text", [_graph(), _circuit("n"), FAN], ids=["graph", "circuit", "fan"])
def test_the_ranges_give_the_copies_of_the_boxes(text: str, n: int) -> None:
    boxed, ranged = _at(text, n)
    assert ranged.family is None
    assert len(boxed.nodes) == len(ranged.nodes) and len(boxed.wires) == len(ranged.wires)
    assert decide_equal(boxed, ranged).verdict is EqualityVerdict.EQUAL


def test_an_index_phase_is_read_in_its_range() -> None:
    text = (
        "dim d\ncount n\nrepeat n as V index j: v\nv = Z(0 -> 1, d) phase{k: j*k/d}\noutputs v.out0"
    )
    boxed, ranged = _at(text, 3)
    assert decide_equal(boxed, ranged).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize(
    "text",
    [
        "dim d\ncount n\nrepeat n as C: v\nv = Z(1 -> 2, d)\nchain C: v.out1 -> v.in0\n",
        "dim d\ncount n\nrepeat n as C: v\nv = Z(0 -> 2, d)\noutputs v.out0, v.out1",
        "dim d\ncount n\nrepeat 2^n as C: v\nv = Z(0 -> 1, d)\noutputs v.out0",
    ],
    ids=["chain", "slots", "power"],
)
def test_a_box_that_is_no_range_is_refused(text: str) -> None:
    with pytest.raises(PathSumUnsupported):
        as_ranges(parse_dsl(text))


def test_the_export_has_the_scalars_of_both_sides_and_no_axiom() -> None:
    source = export_ranges(parse_dsl(SCALED[0]), parse_dsl(SCALED[1]))
    assert "\naxiom " not in source and "sorry" not in source
    assert K.diagram_level(source)
    main = source[source.index("theorem main ") :]
    assert main.count("(p_n+1) * ((p_n+1) - 1) / 2") == 2


ALTERED = {
    "pair node": (_circuit(), _graph(pair="Z(1 -> 1, d) phase{k: k/d}")),
    "copies": (_circuit(), _graph(count="n + 2")),
    "spider": (_circuit(), _graph(head="X(0 -> 3, d)")),
}


@pytest.mark.parametrize("name", ALTERED)
def test_an_altered_pair_is_not_exported(name: str) -> None:
    left, right = map(parse_dsl, ALTERED[name])
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(PathSumUnsupported):
        export_ranges(left, right)


def _fan(rule: str, scalar: str = "1", state: str = "t", wires: str = "") -> str:
    """A state per copy on a spider, its phase the ``rule`` of the index."""
    extra = "s = Ti(d); r = T(d)" if wires else ""
    return f"""dim d
count n
z = Z(1 -> 2, d)
t = T(d); e = X(1 -> 0, d) phase{{k: {rule}}}
{extra}
{wires or "wire t.out0 -- e.in0"}
repeat n as C index j: {state}, e
wire z.out1 -- t.in0
inputs z.in0
outputs z.out0
copy scalar C: {scalar}
"""


_THREE = "wire t.out0 -- s.in0, s.out0 -- r.in0, r.out0 -- e.in0"
RANGED = {
    "reversed": (_fan("j*k/d"), _fan("(n-1-j)*k/d"), _fan("(n-j)*k/d")),
    "scalars": (
        _fan("j*k/d", "2^j"),
        _fan("(n-1-j)*k/d", "2^(n-1-j)"),
        _fan("(n-1-j)*k/d", "2^(n-j)"),
    ),
    "three boxes in a copy": (
        _fan("j*k/d", state="t, s, r", wires=_THREE),
        _fan("(n-1-j)*k/d"),
        _fan("(n-j)*k/d"),
    ),
}
"""A pair equal once its boxes are ranges, and its right side altered."""


@pytest.mark.parametrize("name", RANGED)
def test_boxes_read_as_ranges_decide_pairs_the_other_rules_leave_open(name: str) -> None:
    left, right, altered = map(parse_dsl, RANGED[name])
    found = decide_equal(left, right)
    assert found.claims_equal
    assert isinstance(found.proof, K.Theorem)
    assert found.proof.inference.kind == "ranged"
    assert not decide_equal(left, altered).claims_equal
    with pytest.raises(K.KernelError):
        K.ranged(found.proof.inference.premises[0], left, altered)


def test_the_export_about_the_expansions_is_read_back(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import lean_range_diagrams as D

    left, right, _ = map(parse_dsl, RANGED["reversed"])
    proof = decide_equal(left, right).proof
    assert isinstance(proof, K.Theorem)
    source = K.lean(proof)
    main = source[source.index("theorem main ") :]
    assert "DEqual (Env0 " in main
    assert "((Lhs p_n).expand 0)" in main
    whole = D.Side.declared
    monkeypatch.setattr(
        D.Side, "declared", lambda self: whole(self).replace("cells [p_n]", "cells [p_n+1]", 1)
    )
    with pytest.raises(PathSumUnsupported):
        range_pair(left, right)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


CLASH = """dim d
count n, m
v = Z(0 -> 3, d) phase{{1: ({j} + 1)/5}}
p = Zp(2 -> 0, d) phase{{x, y: {t}*x*y*({i} + 2*{j} + 1)/7}}
w = X(0 -> 1, d)
wire v.out1 -- p.in0, v.out2 -- p.in1
repeat {count} as V index {j}: v
pairs P of V index {i}: p
left P: v.out1
right P: v.out2
repeat m as W: w
outputs v.out0, w.out0
"""


@pytest.mark.parametrize("count", ["n", "m", "m + 1", "n + m"])
@pytest.mark.parametrize(("j", "i"), [("j", "m"), ("m", "i"), ("n", "m")])
def test_an_index_with_the_name_of_a_count_is_another_name(count: str, j: str, i: str) -> None:
    """The same values as with names of its own, equal to itself and not to another phase."""
    clash = parse_dsl(CLASH.format(count=count, j=j, i=i, t=1))
    plain = parse_dsl(CLASH.format(count=count, j="a", i="b", t=1))
    other = parse_dsl(CLASH.format(count=count, j="a", i="b", t=2))
    for n, m in ((0, 0), (1, 2), (2, 1), (2, 2)):
        values = []
        for side in (clash, plain):
            for name, value in (("n", n), ("m", m)):
                side = instantiate_symbol(side, name, value) if name in _counts(side) else side
            side = side.substitute({"d": 2})
            values.append(np.asarray(contract(side).tensor))
        assert values[0].shape == values[1].shape and np.allclose(values[0], values[1])
    decision = decide_equal(clash, parse_dsl(CLASH.format(count=count, j=j, i=i, t=1)))
    assert decision.verdict is EqualityVerdict.EQUAL
    assert isinstance(decision.proof, K.Theorem)
    assert "theorem main" in K.lean(decision.proof, "main")
    assert not decide_equal(clash, other).claims_equal


NESTED = """dim d
count n, j
v = Z(0 -> 1, d) phase{{1: ({i} + 1)/5}}
w = X(0 -> 1, d)
u = X(0 -> 1, d)
repeat n as V index {i}: v, w
repeat {i} as W in V: w
repeat j as U: u
outputs v.out0, w.out0, u.out0
"""


def test_a_number_of_copies_given_by_an_index_follows_its_new_name() -> None:
    """A nested box with as many copies as the index of the box around it."""
    clash, plain = (parse_dsl(NESTED.format(i=i)) for i in ("j", "a"))
    for n, j in ((0, 1), (2, 1), (3, 0), (3, 2)):
        left, right = (
            np.asarray(contract(instantiate(x, {"n": n, "j": j, "d": 2})).tensor)
            for x in (clash, plain)
        )
        assert left.shape == right.shape and np.allclose(left, right)


def _counts(diagram: Diagram) -> set[str]:
    return {x for b in diagram.bang_boxes.values() for x in b.multiplicity.free_symbols}


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_export_and_refuses_altered_ones(tmp_path: object) -> None:
    """The scalar of one side, and a link of one side, changed."""
    source = export_ranges(parse_dsl(SCALED[0]), parse_dsl(SCALED[1]))
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/graph.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output
    at = source.index("theorem main ")
    for old, new in (("(p_n+1)) * ((", "(p_n+2)) * (("), ("(F1 ", "(F2 ")):
        assert old in source[at:]
        bad = source[:at] + source[at:].replace(old, new, 1)
        if old == "(F1 ":
            bad = source[:at] + source[at:].replace("(F2 ", "(F3 ", 1)
        ok, _ = L.check(bad, f"{tmp_path}/graph_bad.lean")
        assert not ok


TI = "dim d; {0} = Ti(literal 4); repeat d as V index j: {0}; inputs {0}.in0; outputs {0}.out0"


def test_one_scalar_on_both_sides_is_closed_by_the_rewrite() -> None:
    source = export_ranges(parse_dsl(TI.format("a")), parse_dsl(TI.format("b")))
    main = source[source.index("theorem main ") :]
    assert "rw [unscaled" in main and "first | rfl" not in main


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_one_scalar_on_both_sides(tmp_path: object) -> None:
    source = export_ranges(parse_dsl(TI.format("a")), parse_dsl(TI.format("b")))
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/one.lean")
    assert ok and "sorryAx" not in output, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_export_about_the_expansions(tmp_path: object) -> None:
    left, right, _ = map(parse_dsl, RANGED["scalars"])
    proof = decide_equal(left, right).proof
    assert isinstance(proof, K.Theorem)
    source = K.lean(proof)
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/ranged.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output
    at = source.index("def Rhs ")
    bad = source[:at] + source[at:].replace("cells [p_n]", "cells [p_n+1]", 1)
    assert bad != source
    ok, _ = L.check(bad, f"{tmp_path}/ranged_bad.lean")
    assert not ok
