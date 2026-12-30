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
import re

import numpy as np
import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import instantiate_symbol, substitute_count
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, format_outcome, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.box_ranges import as_ranges, export_ranges, ranges_of
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_range import _whole_turns
from archytaszx.semantics.lean_stated import LeanText, held, unstated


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


def _line(
    extra: bool = True, gate: str = "F(d)", start: str = "X(0 -> 1, d)", count: str = "n"
) -> str:
    """Spiders in a row with a gate between two, each with a further unit when ``extra``."""
    more = f"s = {start}\nf = F(d)\nwire s.out0 -- f.in0, f.out0 -- v.in1" if extra else ""
    return f"""dim d
count n
a = Z(0 -> 1, d)
b = Z(1 -> 0, d)
h = {gate}
v = Z({2 if extra else 1} -> 2, d)
{more}
wire a.out0 -- h.in0, h.out0 -- v.in0, v.out1 -- b.in0
repeat {count} as C: h, v{", s, f" if extra else ""}
chain C: v.out1 -> h.in0
outputs v.out0
"""


def _grid(gate: str = "F(d)", top: str = "X(0 -> 1, d)", scalar: str = "((n)^2 - 2*(n))/2") -> str:
    """The graph state of an n by n grid."""
    return f"""dim d
count n
v = Z(2 -> 3, d)
hv = {gate}
hh = F(d)
hs = X(0 -> 1, d)
he = Z(1 -> 0, d)
vs = {top}
ve = Z(1 -> 0, d)
wire hv.out0 -- v.in0, hh.out0 -- v.in1, hs.out0 -- hh.in0, v.out1 -- he.in0
wire vs.out0 -- hv.in0, v.out2 -- ve.in0
repeat n as R: v, hv, hh, hs, he
repeat n as C in R: v, hv, hh
chain C: v.out1 -> hh.in0
chain R: v.out2 -> hv.in0
repeat n as PH: vs
repeat n as PT: ve
outputs v.out0
scalar d^({scalar})
"""


ROWS = """dim d
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = Z(2 -> 2, d)
g3 = F(d)
g4 = X(0 -> 1, d)
g5 = Z(1 -> 0, d)
g6 = X(0 -> 1, d)
g7 = F(d)
g8 = Z(2 -> 2, d)
g9 = F(d)
g10 = X(0 -> 1, d)
g11 = Z(1 -> 0, d)
g12 = Z(1 -> 2, d)
g13 = Z(2 -> 1, d)
g14 = F(d)
g15 = Z(1 -> 1, d)
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g3.out0 -- g2.in1, g4.out0 -- g3.in0
wire g2.out1 -- g5.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in0, g9.out0 -- g8.in1
wire g10.out0 -- g9.in0, g8.out1 -- g11.in0, g2.out0 -- g12.in0, g8.out0 -- g13.in0
wire g12.out1 -- g14.in0, g14.out0 -- g13.in1, g13.out0 -- g15.in0
repeat n as C0: g0, g1, g2, g3, g15
chain C0: g2.out1 -> g3.in0
repeat n - 1 as C1: g6, g7, g8, g9, g10, g11, g12, g13, g14
chain C1: g13.out0 -> g12.in0
repeat n as C1i in C1: g6, g7, g8, g9, g12, g13, g14
chain C1i: g8.out1 -> g9.in0
outputs g12.out0, g15.out0
scalar d^(n*(n - 1)/2 - n/2)
"""
"""The same state made row by row, the last row a box of its own."""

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
@pytest.mark.parametrize(
    "text",
    [_graph(), _circuit("n"), FAN, _line(), _line(False)],
    ids=["graph", "circuit", "fan", "line", "plain line"],
)
def test_the_ranges_give_the_copies_of_the_boxes(text: str, n: int) -> None:
    boxed, ranged = _at(text, n)
    assert ranged.family is None
    assert len(boxed.nodes) == len(ranged.nodes) and len(boxed.wires) == len(ranged.wires)
    assert decide_equal(boxed, ranged).verdict is EqualityVerdict.EQUAL


NESTED_SLOTS = """dim d
count n, m
i = Z(0 -> 1, d)
q = X(0 -> 1, d)
r = Z(1 -> 0, d)
wire q.out0 -- r.in0
w = X(0 -> 1, d)
repeat n as A: i, w, q, r
repeat m as B in A: i
outputs i.out0, w.out0
"""
"""Slots of a box and of a box inside it: copy by copy of the outer one, i w i w."""


PAIR_SLOT = """dim d
count n
v = Z(0 -> 1, d) phase{k: k/3}
e = X(0 -> 1, d) phase{k: k^2/3}
repeat n as V index j: v
pairs P of V index m: e
outputs v.out0, e.out0
"""


PORT_SLOTS = """dim d
count n
v = Z(0 -> 2, d) phase{k: k/3}
w = X(0 -> 1, d) phase{k: k^2/3}
repeat n as B: v.out0, v.out1, w.out0
outputs v.out0, w.out0, v.out1
"""
"""Ports repeated by one box: all copies of a port, then those of the next."""


def _values(d: Diagram) -> np.ndarray:
    """The entries at d = 2 without the scalar."""
    d = d.copy()
    d.set_scalar(Scalar.one())
    return np.asarray(contract(d.substitute({"d": 2})).tensor)


@pytest.mark.parametrize("n", [1, 2, 3])
def test_repeated_ports_keep_the_order_of_their_slots(n: int) -> None:
    boxed, ranged = map(_values, _at(PORT_SLOTS, n))
    assert boxed.shape == ranged.shape and np.allclose(boxed, ranged)


def test_nested_slots_are_expanded_copy_by_copy_of_the_outer_box() -> None:
    boxed = instantiate_symbol(instantiate_symbol(parse_dsl(NESTED_SLOTS), "n", 2), "m", 1)
    kinds = [boxed.nodes[p.node_id].generator_type.name for p in boxed.boundary_outputs]
    assert kinds == ["Z", "X", "Z", "X"]


@pytest.mark.parametrize("n", [1, 2, 3])
@pytest.mark.parametrize("text", [_grid(), ROWS], ids=["grid", "rows"])
def test_nested_boxes_with_links_are_read_as_ranges(text: str, n: int) -> None:
    boxed, ranged = _at(text, n)
    boxed.set_scalar(Scalar.one())
    assert ranged.family is None
    assert decide_equal(boxed, ranged).verdict is EqualityVerdict.EQUAL


def test_a_negative_count_is_a_condition_of_the_export() -> None:
    left, right = parse_dsl(ROWS), parse_dsl(_grid())
    a, b = ranges_of(left, right)
    assert a.family is not None and b.family is not None
    assert a.family.stated == b.family.stated and len(a.family.stated) == 1
    with pytest.raises(PathSumUnsupported, match="negative"):
        export_ranges(left, right)


def test_the_grid_is_exported_from_one_copy_on() -> None:
    source = export_ranges(parse_dsl(ROWS), parse_dsl(_grid()), floors={"n": 1})
    assert "\naxiom " not in source and "sorry" not in source and K.diagram_level(source)
    assert "1 ≤ p_n" in source[source.index("theorem main ") :]


@pytest.mark.parametrize(
    "text",
    [_grid("Z(1 -> 1, d)"), _grid(top="Z(0 -> 1, d)"), _grid(scalar="((n)^2 - n)/2")],
    ids=["gate", "start", "scalar"],
)
def test_an_altered_grid_is_not_exported(text: str) -> None:
    with pytest.raises(PathSumUnsupported):
        export_ranges(parse_dsl(ROWS), parse_dsl(text), floors={"n": 1})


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
        NESTED_SLOTS,
        PAIR_SLOT,
    ],
    ids=["chain", "slots", "power", "nested slots", "pair slot"],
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


def test_a_long_map_is_proved_field_by_field(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import lean_range_match

    pair = parse_dsl(_line()), parse_dsl(_line(False))
    whole = export_ranges(*pair)
    monkeypatch.setattr(lean_range_match, "_FIELD_CHARS", 0)
    split = export_ranges(*pair)
    maps = re.findall(r"^theorem (m\d+) .*\n    GFam\.Map .*\n.* :=\n", split, re.MULTILINE)
    assert maps and "_into " not in whole
    assert all(f"theorem {m}_{field} " in split for m in maps for field in lean_range_match._FIELDS)
    assert split[split.index("theorem main ") :] == whole[whole.index("theorem main ") :]


ALTERED = {
    "pair node": (_circuit(), _graph(pair="Z(1 -> 1, d) phase{k: k/d}")),
    "copies": (_circuit(), _graph(count="n + 2")),
    "spider": (_circuit(), _graph(head="X(0 -> 3, d)")),
    "unit": (_line(start="Z(0 -> 1, d)"), _line(False)),
    "gate": (_line(), _line(False, "Z(1 -> 1, d)")),
    "length": (_line(), _line(False, count="n + 1")),
}


@pytest.mark.parametrize("name", ALTERED)
def test_an_altered_pair_is_not_exported(name: str) -> None:
    left, right = map(parse_dsl, ALTERED[name])
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(PathSumUnsupported):
        export_ranges(left, right)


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
def test_lean_proves_a_row_of_spiders_and_refuses_altered_ones(tmp_path: object) -> None:
    """A spider of the left side and the scalar of one side changed."""
    source = export_ranges(parse_dsl(_line()), parse_dsl(_line(False)))
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/line.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output
    kind, at = source.index("  kind n := "), source.index("theorem main ")
    first = source.index("NK.X", kind)
    assert first < source.index("\n", kind)
    spider = source[:first] + "NK.Z" + source[first + 4 :]
    scalar = source[:at] + source[at:].replace("((1)) * (F1", "((2)) * (F1", 1)
    for bad in (spider, scalar):
        assert bad != source
        ok, _ = L.check(bad, f"{tmp_path}/line_bad.lean")
        assert not ok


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


TI = "count d; {0} = Ti(literal 4); repeat d as V index j: {0}; inputs {0}.in0; outputs {0}.out0"


def test_one_scalar_on_both_sides_is_closed_by_the_rewrite() -> None:
    source = export_ranges(parse_dsl(TI.format("a")), parse_dsl(TI.format("b")))
    main = source[source.index("theorem main ") :]
    assert "rw [unscaled" in main and "first | rfl" not in main


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_one_scalar_on_both_sides(tmp_path: object) -> None:
    source = export_ranges(parse_dsl(TI.format("a")), parse_dsl(TI.format("b")))
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/one.lean")
    assert ok and "sorryAx" not in output, output


TURNED = "dim d; count n; {0}; repeat j<n as V: v; repeat j<n as U: u; {1}"
CASES = [
    (
        "v = Z(1 -> 1, d) phase{k: k*j/d}; u = Z(1 -> 1, d) phase{1: j/4}",
        "link v.out0[j] -> u.in0[n-1-j]; inputs v.in0[j]; outputs u.out0[j]",
    ),
    (
        "v = X(1 -> 1, literal 3); u = Z(1 -> 1, literal 3) phase{k: 2*k*j/3}",
        "link v.out0[j] -> u.in0[n-1-j]; inputs v.in0[j]; outputs u.out0[j]",
    ),
]
"""Copies linked in reverse, whose phases at n-1-j are kept up to a whole turn."""


def _turned(nodes: str, wires: str, path: str) -> str:
    """The Lean file of a pair and the same with the two nodes in the other order."""
    v, u = nodes.split("; ")
    left, right = (parse_dsl(TURNED.format(x, wires)) for x in (f"{v}; {u}", f"{u}; {v}"))
    session = Session()
    session.current = left
    assert run(session, f"define @r = {TURNED.format(f'{u}; {v}', wires)}").ok
    assert decide_equal(left, right).verdict is EqualityVerdict.EQUAL
    assert run(session, "decide against @r").ok
    outcome = run(session, f"certificate lean {path}")
    assert outcome.ok, format_outcome(outcome)
    with open(path, encoding="utf-8") as handle:
        return handle.read()


@pytest.mark.parametrize(("nodes", "wires"), CASES)
def test_a_phase_moved_by_a_whole_turn_names_the_turn(
    nodes: str, wires: str, tmp_path: object
) -> None:
    assert "GFam.ex_turn (" in _turned(nodes, wires, f"{tmp_path}/turn.lean")


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(("nodes", "wires"), CASES)
def test_lean_proves_a_phase_moved_by_a_whole_turn(
    nodes: str, wires: str, tmp_path: object
) -> None:
    """Also with another phase in one side, which Lean refuses."""
    source = _turned(nodes, wires, f"{tmp_path}/turn.lean")
    ok, output = L.check(source, f"{tmp_path}/turn.lean")
    assert ok and "sorryAx" not in output, output
    old = "(1 : ℝ) / 4" if "/4" in nodes else "(2 : ℝ) / 3"
    assert old in source
    ok, _ = L.check(source.replace(old, "(1 : ℝ) / 5", 1), f"{tmp_path}/turn_bad.lean")
    assert not ok


def test_a_whole_turn_is_read_only_from_a_sum_or_product() -> None:
    def phase(text: str) -> PhaseVector:
        found = parse_dsl(f"dim d; {text}; outputs a.out0").nodes
        ((_, node),) = found.items()
        assert node.phase is not None
        return node.phase

    old, new = phase("a = Z(0 -> 1, d) phase{1: j/4}"), phase("a = Z(0 -> 1, d) phase{1: 3/4}")
    names = {"j": "v0", "w": "w0"}
    assert _whole_turns(old, {"j": "(Int.toNat ((-1) * (1 : ℤ)))"}, new, names)
    for text in ("(rd w0 v0)", "(if v0 = 0 then 1 else 2)", "(v0 / 2)", "(v0 % 2)", "w0.length"):
        assert _whole_turns(old, {"j": text}, new, names) == []


@pytest.mark.parametrize(
    ("clause", "stated"),
    [
        ("n = 3, d = 2", "F1 (3 : ℕ) (2 : ℕ) "),
        ("n >= 2", "(h_p_n_ge : 2 ≤ p_n)"),
        ("n = 2*r + 1", "F1 (2 * r + 1) p_d "),
    ],
)
def test_the_corollary_of_an_export_over_ranges_states_the_clause(clause: str, stated: str) -> None:
    from archytaszx.semantics.lean_restrict import corollary
    from archytaszx.semantics.restrict import parse_restriction

    side = parse_dsl("dim d\ncount n\na = Z(1 -> 1, d)\nrepeat n: a\n")
    source = corollary(export_ranges(side, side), parse_restriction(clause).clauses)
    assert stated in source[source.rindex("/--") :]


def test_a_clause_on_a_symbol_without_a_binder_is_refused() -> None:
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, corollary
    from archytaszx.semantics.restrict import parse_restriction

    side = parse_dsl("dim d\ncount n\na = Z(1 -> 1, d)\nrepeat n: a\n")
    with pytest.raises(RestrictUnsupported, match="no binder of m"):
        corollary(export_ranges(side, side), parse_restriction("m >= 2").clauses)


def test_the_value_that_holds_is_tried_first() -> None:
    from archytaszx.semantics.lean_range_match import _reached, _value

    plain, likely = _value("f1", 3), _value("f1", 3, [1])
    assert likely.startswith(f"by first | ({_reached(1, 3)}) | (simp only [f1")
    assert sorted(plain.removeprefix("by first | ").split(" | ")) == sorted(
        likely.removeprefix("by first | ").split(" | ")
    )
    assert _value("f1", 1, [0]) == _value("f1")


def _shared(factor: str) -> tuple[Diagram, Diagram]:
    """The two rows of :func:`_line` with the scalar ``factor`` on both."""
    left, right = (f"{_line(extra).rstrip()}\nscalar {factor}\n" for extra in (True, False))
    return parse_dsl(left), parse_dsl(right)


@pytest.mark.parametrize(
    ("factor", "stated"),
    [("1/(n - 2)", "p_n ≠ 2"), ("1/(d - 5)", "p_d ≠ 5"), ("1/n", "p_n ≠ 0"), ("1/(n + 1)", "")],
)
def test_a_condition_on_a_count_or_dimension_is_a_hypothesis(factor: str, stated: str) -> None:
    pair = _shared(factor)
    source = export_ranges(*pair)
    [goal] = re.findall(r"^theorem main\b(.*?)\(σ", source, re.MULTILINE | re.DOTALL)
    assert re.findall(r"\(h_def\d+ : ([^)]*)\)", goal) == ([stated] if stated else [])
    assert unstated(source, "main", pair) == ""
    if stated:
        for other in ("7 ≤ 7", stated.replace("≠", "=")):
            changed = LeanText(source.replace(f": {stated})", f": {other})"), held(source))
            assert unstated(changed, "main", pair) != ""


@pytest.mark.slow
@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("factor", ["1/(n - 2)", "1/(d - 5)"])
def test_lean_proves_both_rows_with_a_condition(factor: str, tmp_path: object) -> None:
    ok, output = L.check(export_ranges(*_shared(factor)), f"{tmp_path}/shared.lean")
    assert ok and "sorry" not in output, output


def _swapped(extra: bool, links: tuple[str, str] = ("v", "u")) -> str:
    """Two spiders per copy, each linked to the one that ``links`` names in the next copy, the
    first with a further unit when ``extra``."""
    more = "s = X(0 -> 1, d)\nf = F(d)\nwire s.out0 -- f.in0, f.out0 -- u.in1" if extra else ""
    return f"""dim d
count n
a = Z(1 -> 1, d)
b = X(0 -> 1, d)
c = X(1 -> 0, d)
u = Z({2 if extra else 1} -> 2, d)
v = F(d)
e = F(d)
{more}
wire a.out0 -- u.in0, b.out0 -- v.in0, u.out0 -- c.in0, v.out0 -- e.in0
repeat n as R: u, v{", s, f" if extra else ""}
chain R: u.out0 -> {links[0]}.in0, v.out0 -> {links[1]}.in0
inputs a.in0
outputs e.out0, u.out1"""


@pytest.mark.parametrize("copies", [1, 2, 3])
def test_a_chain_from_one_port_to_the_other_and_back_is_read_as_ranges(copies: int) -> None:
    def values(diagram: Diagram) -> np.ndarray:
        return np.asarray(contract(instantiate(diagram, {"d": 3, "n": copies})).tensor)

    crossed, straight = (parse_dsl(_swapped(False, x)) for x in (("v", "u"), ("u", "v")))
    assert np.allclose(values(as_ranges(crossed)), values(crossed))
    assert np.allclose(values(crossed), values(straight)) == (copies == 1)


def test_a_crossed_chain_against_a_straight_one_has_no_export() -> None:
    crossed, straight = parse_dsl(_swapped(True)), parse_dsl(_swapped(False, ("u", "v")))
    assert decide_equal(crossed, straight).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(PathSumUnsupported, match="no proof over the ranges"):
        export_ranges(crossed, straight)


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_a_crossed_chain_and_refuses_a_straight_one(tmp_path: object) -> None:
    source = export_ranges(parse_dsl(_swapped(True)), parse_dsl(_swapped(False)))
    ok, output = L.check(source, f"{tmp_path}/crossed.lean")
    assert ok and "sorry" not in output, output
    one, two = (parse_dsl(_swapped(x, ("u", "v"))) for x in (True, False))
    other = export_ranges(one, two)
    left = re.search(r"def F1 [\s\S]*?(?=\n\n)", source)
    wrong = re.search(r"def F1 [\s\S]*?(?=\n\n)", other)
    assert left is not None and wrong is not None and left[0] != wrong[0]
    ok, _ = L.check(source.replace(left[0], wrong[0]), f"{tmp_path}/crossed_bad.lean")
    assert not ok


TWO = "dim d\ncount n\na = Z(0 -> 1, d)\nb = X(1 -> 0, d)\nwire a.out0 -- b.in0\n"
WITHIN = """dim d
count n, m
a = Z(0 -> 1, d)
b = X(1 -> 0, d)
c = Z(0 -> 1, d)
e = X(1 -> 0, d)
wire a.out0 -- b.in0, c.out0 -- e.in0
repeat m as R: a, b, c, e
"""


@pytest.mark.parametrize(
    ("apart", "together"),
    [
        ("repeat 60*n as A index j: a\nrepeat 60*n as B index j: b\n", "repeat 60*n as A: a, b\n"),
        ("repeat n as C in R: a\nrepeat n as D in R: b\n", "repeat n as C in R: a, b\n"),
    ],
)
def test_a_wire_between_two_boxes_is_not_read_copy_by_copy(apart: str, together: str) -> None:
    """Every copy of the one box is wired to every copy of the other."""
    head = WITHIN if " in R" in apart else TWO
    left, right = parse_dsl(head + apart), parse_dsl(head + together)
    with pytest.raises(PathSumUnsupported, match="two boxes"):
        ranges_of(left, right)
    ranges_of(right, right)
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL


CHAIN = """dim d
count n
s = Z(0 -> 1, d)
a = Z(1 -> 2, d)
e = Z(1 -> 1, d)
wire s.out0 -- a.in0, a.out0 -- e.in0
repeat n as C: a
chain C: a.out0 -> a.in0
outputs e.out0, a.out1
"""
FUSED = """dim d
count n
z = Z(0 -> 2, d)
repeat n: z.out1
outputs z.out0, z.out1
"""


def test_a_chain_of_spiders_is_one_spider_at_every_count() -> None:
    source = export_ranges(parse_dsl(CHAIN), parse_dsl(FUSED))
    assert "\naxiom " not in source and "theorem main (p_n p_d : ℕ)" in source


@pytest.mark.parametrize(
    ("old", "new"), [("e = Z(", "e = X("), ("a = Z(1 -> 2, d)", "a = Z(1 -> 2, d) phase{1: 1/3}")]
)
def test_an_altered_chain_is_not_exported(old: str, new: str) -> None:
    assert old in CHAIN
    with pytest.raises(PathSumUnsupported):
        export_ranges(parse_dsl(CHAIN.replace(old, new)), parse_dsl(FUSED))


def test_a_chain_at_a_count_keeps_the_file_over_its_networks() -> None:
    session = Session()
    session.current = parse_dsl(CHAIN)
    session.names["b"] = parse_dsl(FUSED)
    for clause, ranged in (("n = 2", False), ("n = 2*m", True)):
        assert run(session, f"decide against @b for {clause}").ok
        source = format_outcome(run(session, "certificate lean notexts"))
        assert "\naxiom " not in source
        assert ("namespace General" in source) is ranged


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_a_chain_of_spiders(tmp_path: object) -> None:
    """Also with another kind of spider at the end of the chain, which Lean refuses."""
    source = export_ranges(parse_dsl(CHAIN), parse_dsl(FUSED))
    ok, output = L.check(source + "\n#print axioms General.main\n", f"{tmp_path}/chain.lean")
    assert ok and "[propext, Classical.choice, Quot.sound]" in output, output
    kind = source.index("  kind n := ")
    at = source.index("NK.Z", kind)
    assert at < source.index("\n", kind)
    ok, _ = L.check(source[:at] + "NK.X" + source[at + 4 :], f"{tmp_path}/chain_bad.lean")
    assert not ok
