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

import itertools
import os

import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.diagram.bangbox import free_mult_symbols, instantiate_symbol, substitute_count
from archytaszx.diagram.compare import isomorphic
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.ranges import equal, num, var
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.box_listed import as_ranges, range_pair
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.family_proof import general_proof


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


HEAD = "dim d\ncount n\n"
NESTED = f"""{HEAD}count m
repeat n as A index j: v, w
repeat m as B index i in A: w
v = Z(1 -> 1, d)
w = X(1 -> 1, d) phase{{k: i*j*k/d}}
wire v.out0 -- w.in0
inputs v.in0
outputs w.out0"""
SHAPES = {
    "chain": f"""{HEAD}repeat n as C index j: v
v = Z(2 -> 2, d) phase{{k: j*k/d}}
chain C: v.out0 -> v.in0
inputs v.in0, v.in1
outputs v.out1, v.out0""",
    "chain between two nodes": f"""{HEAD}repeat n as C: v
v = Z(2 -> 2, d)
a = X(1 -> 1, d)
b = F(d)
wire a.out0 -- v.in0, v.out0 -- b.in0
chain C: v.out0 -> v.in0
inputs v.in1, a.in0
outputs b.out0, v.out1""",
    "ring": f"""{HEAD}repeat n as C: v, w
v = Z(2 -> 2, d)
w = F(d)
wire v.out0 -- w.in0, w.out0 -- v.in0
chain C: w.out0 -> v.in0 cyclic
inputs v.in1
outputs v.out1""",
    "slots": f"""{HEAD}repeat n as C: v, w
v = Z(1 -> 1, d)
w = X(1 -> 1, d)
a = Z(1 -> 1, d)
inputs v.in0, a.in0, w.in0
outputs w.out0, v.out0, a.out0""",
    "nested": NESTED,
    "two boxes": f"""{HEAD}count m
repeat n as A index j: v
repeat m as B index j: w
v = Z(1 -> 1, d) phase{{k: j*k/d}}
w = X(1 -> 1, d) phase{{k: 2*j*k/d}}
wire v.out0 -- w.in0
inputs v.in0
outputs w.out0""",
    "aligned": f"""{HEAD}repeat n as A index j: v
repeat n as B index l: w
align B with A
v = F(d)
w = Z(1 -> 1, d) phase{{k: l*k/d}}
wire v.out0 -- w.in0
inputs v.in0
outputs w.out0""",
    "legs in copies": f"""{HEAD}count m
z = Z(1 -> 1, d)
repeat n as A: z
box B x m ports z.out0 in A
inputs z.in0
outputs z.out0""",
    "pairs in a chain": f"""{HEAD}repeat n as V index j: v
v = Z(2 -> 4, d)
chain V: v.out3 -> v.in1
pairs P of V index m: f
f = Z(1 -> 1, d) phase{{k: k*(j+2*m)/d}}
left P: v.out1
right P: v.out2
wire v.out1 -- f.in0, f.out0 -- v.out2
inputs v.in0, v.in1
outputs v.out3, v.out0""",
    "scalars": f"""{HEAD}repeat n as C index j: v
v = Z(1 -> 1, d)
copy scalar C: 2^j/d
scalar 3^n
inputs v.in0
outputs v.out0""",
}


@pytest.mark.parametrize("name", SHAPES)
def test_the_ranges_are_the_boxes_at_small_counts(name: str) -> None:
    d = parse_dsl(SHAPES[name])
    ranged = as_ranges(d, True)
    assert ranged.family is not None
    names = sorted(free_mult_symbols(d))
    seen = 0
    for at in itertools.product(range(4), repeat=len(names)):
        numbers = dict(zip(names, at, strict=True))
        if not ranged.family.may(*(equal(var(k), num(v)) for k, v in numbers.items())):
            assert 0 in at
            continue
        boxed = d
        for k, v in numbers.items():
            boxed = substitute_count(instantiate_symbol(boxed, k, v), k, v)
        now = ranged.substitute(numbers)
        assert now.family is None and boxed.scalar == now.scalar
        assert isomorphic(boxed, now, symmetric_legs=True)
        seen += 1
    assert seen >= 3


def test_an_index_phase_is_read_in_its_range() -> None:
    text = (
        "dim d\ncount n\nrepeat n as V index j: v\nv = Z(0 -> 1, d) phase{k: j*k/d}\noutputs v.out0"
    )
    boxed, ranged = _at(text, 3)
    assert decide_equal(boxed, ranged).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize(
    "text",
    [
        "dim d\ncount n\nrepeat 2^n as C: v\nv = Z(0 -> 1, d)\noutputs v.out0",
        NESTED.replace("outputs w.out0", "outputs v.out1, w.out0").replace("Z(1 -> 1", "Z(1 -> 2"),
    ],
    ids=["power", "slots of two depths"],
)
def test_a_box_that_is_no_range_is_refused(text: str) -> None:
    with pytest.raises(PathSumUnsupported):
        as_ranges(parse_dsl(text))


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


def _nested(phase: str, outer: str = "n", inner: str = "m") -> str:
    return (
        "dim d\ncount m, n\nz = Z(1 -> 2, d); g = Z(1 -> 1, d)\n"
        f"t = T(d); e = X(1 -> 0, d) phase{{k: {phase}}}\nwire t.out0 -- e.in0\n"
        f"repeat {outer} as A index j: g, t, e\nrepeat {inner} as B index i in A: t, e\n"
        "wire z.out1 -- g.in0, g.out0 -- t.in0\ninputs z.in0\noutputs z.out0"
    )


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
    "inner box reversed": (
        _nested("(j+2*i)*k/d"),
        _nested("(j+2*(m-1-i))*k/d"),
        _nested("(j+2*(m-i))*k/d"),
    ),
    "boxes exchanged": (
        _nested("(j+2*i)*k/d"),
        _nested("(i+2*j)*k/d", "m", "n"),
        _nested("(i+3*j)*k/d", "m", "n"),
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


@pytest.mark.parametrize("scalar", ["1/n", "1/(n-1)"])
def test_a_scalar_without_a_value_at_a_small_count_stops_the_reading(scalar: str) -> None:
    left, right, _ = (parse_dsl(f"{x}\nscalar {scalar}") for x in RANGED["reversed"])
    with pytest.raises(PathSumUnsupported, match="has no value at"):
        range_pair(left, right)
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "a scalar or a phase has no value at" in found.why


@pytest.mark.parametrize("old, new", [("/d}", "/((n-4)*d)}"), ("/d}", "/d}\nscalar 1/(n-4)")])
def test_a_side_without_a_value_at_a_count_has_no_export(old: str, new: str) -> None:
    left, right = (parse_dsl(x.replace(old, new)) for x in RANGED["reversed"][:2])
    found = decide_equal(left, right)
    assert found.claims_equal
    assert "n != 4" in found.reason
    assert isinstance(found.proof, K.Theorem)
    with pytest.raises(K.KernelError, match="has a value only where n != 4"):
        K.lean(found.proof)


def test_what_stops_the_reading_as_ranges_is_named() -> None:
    weighted = _fan("j*k/d").replace("X(1 -> 0, d)", "Z(1 -> 0, d)").replace("T(d)", "F(d)")
    weighted = weighted.replace("j*k/d}", "%s*k/d} weight{1: 2}")
    found = decide_equal(parse_dsl(weighted % "j"), parse_dsl(weighted % "(n-1-j)"))
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "Index ranges: the boxes have no such reading with a Lean proof: a weighted" in found.why
    halves = _fan("k/d").replace("repeat n ", "repeat 2*n ")
    two = _fan("k/d").replace("Z(1 -> 2, d)\n", "Z(1 -> 3, d)\n")
    two += "u = T(d); f = X(1 -> 0, d) phase{k: k/d}\nwire u.out0 -- f.in0\n"
    two += "repeat n as D: u, f\nwire z.out2 -- u.in0\n"
    found = decide_equal(parse_dsl(halves), parse_dsl(two))
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert "Index ranges: " in found.why


def test_the_export_about_the_expansions_is_read_back(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import lean_range_diagrams as D

    left, right, _ = map(parse_dsl, RANGED["reversed"])
    proof = decide_equal(left, right).proof
    assert isinstance(proof, K.Theorem)
    source = K.lean(proof)
    main = source[source.index("theorem main ") :]
    assert "DEqual (Env0 " in main
    assert "Not proved in Lean: that `Lhs` and `Rhs` are the diagrams" in source
    assert "((Lhs p_n).expand 0)" in main
    whole = D.Side.declared
    monkeypatch.setattr(
        D.Side, "declared", lambda self: whole(self).replace("cells [p_n]", "cells [p_n+1]", 1)
    )
    with pytest.raises(PathSumUnsupported):
        range_pair(left, right)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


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


def test_the_copies_of_an_inner_box_have_no_outer_box() -> None:
    """The box with the pinned index of a box around it stands alone; unequal phases, no proof."""
    text = """dim d
count m, n
z = Z(1 -> 2, d); g = Z(1 -> 1, d)
t = Z(1 -> 1, d)
e = Z(1 -> 0, d) phase{k: PHASE*k/d}
wire t.out0 -- e.in0
repeat m as C index j: g, t, e
repeat n as B index i in C: t, e
wire z.out1 -- g.in0, g.out0 -- t.in0
inputs z.in0
outputs z.out0
scalar 1
"""
    left, right = (parse_dsl(text.replace("PHASE", p)) for p in ("j*i", "((n-1-i)+2*(m-1-j))"))
    assert general_proof(*range_pair(left, right)) is None
