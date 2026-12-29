"""Equations between general boxes proved for every value of the counts, and altered ones."""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator
from types import SimpleNamespace
from typing import Any, cast

import pytest

from archytaszx.diagram import family_moves, family_parts
from archytaszx.diagram.family_double import doubled
from archytaszx.diagram.family_moves import Embedding
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.links import Range
from archytaszx.diagram.mixed import double
from archytaszx.diagram.ranges import at_most, both, num, var
from archytaszx.repl import commands
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_range_refute
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.decision_check import least_counts
from archytaszx.semantics.family_proof import general_proof
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range_read import ReadBackError, read_back
from archytaszx.semantics.lean_range_steps import RangeExport, export_general, lean_text

from .test_as_written import compared
from .test_family_moves import moved, port
from .test_general_box import CHAIN, CLUSTER, DOUBLE, FFT, PAIRS, TREE, TRIPLE

CLUSTER_TWICE = """count a, b, c
v = Z(3 -> 4); h = Z(1 -> 1) phase{k: k/d}; g = Z(1 -> 1) phase{k: -k/d}
repeat i<a, j<b, k<c as Q: v
repeat i<a, j<b, k<c when i+1<a as EE: h,g
link v.out0[i,j,k] -> h.in0[i,j,k] when i+1<a
link h.out0[i,j,k] -> g.in0[i,j,k]
link g.out0[i,j,k] -> v.in0[i+1,j,k] when i+1<a
link v.out1[i,j,k] -> v.in1[i,j+1,k] when j+1<b
link v.out2[i,j,k] -> v.in2[i,j,k+1] when k+1<c
inputs v.in0[0,j,k]
inputs v.in1[i,0,k]
inputs v.in2[i,j,0]
outputs v.out0[i,j,k] when i=a-1
outputs v.out1[i,j,k] when j=b-1
outputs v.out2[i,j,k] when k=c-1
outputs v.out3[i,j,k]"""

TRIPLE_TWICE = """count n
v = Z(1 -> 4); g = X(3 -> 0); h = Z(1 -> 1) phase{k: k/d}; e = Z(1 -> 1) phase{k: -k/d}
repeat j<n as V: v
repeat j<k<m<n as T: g,h,e
repeat j<k<m<n in V: v.out1
repeat i<j<m<n in V: v.out2
repeat i<k<j<n in V: v.out3
link v.out1[j,k,m] -> h.in0[j,k,m]
link h.out0[j,k,m] -> e.in0[j,k,m]
link e.out0[j,k,m] -> g.in0[j,k,m]
link v.out2[j,i,m] -> g.in1[i,j,m]
link v.out3[j,i,k] -> g.in2[i,k,j]
inputs v.in0[j]
outputs v.out0[j]"""

FFT_TWICE = """count n >= 1
g = Z(2 -> 2); h = Z(1 -> 1) phase{k: k/d}; e = Z(1 -> 1) phase{k: -k/d}
repeat l<n, r in 2^(n-1) as B: g,h,e
link e.out0[l,r] -> g.in0[l+1, r[l:=0]] when l+1<n and r[l]=0
link e.out0[l,r] -> g.in1[l+1, r[l:=0]] when l+1<n and r[l]=1
link g.out1[l,r] -> g.in0[l+1, r[l:=1]] when l+1<n and r[l]=0
link g.out1[l,r] -> g.in1[l+1, r[l:=1]] when l+1<n and r[l]=1
inputs g.in0[l,r], g.in1[l,r] when l=0
link g.out0[l,r] -> h.in0[l,r]
link h.out0[l,r] -> e.in0[l,r]
outputs e.out0[l,r], g.out1[l,r] when l+1=n"""

TREE_TWICE = """count n, b >= 1
v = Z(1 -> 1); h = Z(1 -> 1) phase{k: k/d}; e = Z(1 -> 1) phase{k: -k/d}
repeat l<n, w in b^l as V: v,h,e
link h.out0[l,w] -> e.in0[l,w]
link e.out0[l,w] -> v.in0[l,w]
repeat x<b in V: v.out0
link v.out0[l,w,x] -> h.in0[l+1, w++x] when l+1<n
inputs h.in0[l,w] when l=0
outputs v.out0[l,w,x] when l+1=n"""

PAIRS_TWICE = """count n
v = Z(1 -> 3); p = X(2 -> 0); h = Z(1 -> 1) phase{k: k/d}; e = Z(1 -> 1) phase{k: -k/d}
repeat j<n as V: v
repeat j<k<n as P: p,h,e
repeat j<k<n in V: v.out1
repeat i<j in V: v.out2
link v.out1[j,k] -> h.in0[j,k]
link h.out0[j,k] -> e.in0[j,k]
link e.out0[j,k] -> p.in0[j,k]
link v.out2[j,i] -> p.in1[i,j]
inputs v.in0[j]
outputs v.out0[j]"""

DOUBLE_TWICE = """count n
v = Z(1 -> 1); h = Z(1 -> 1) phase{k: k/d}; e = Z(1 -> 1) phase{k: -k/d}
repeat 1<=j<=n as V: v,h,e
link h.out0[j] -> e.in0[j]
link e.out0[j] -> v.in0[j]
link v.out0[j] -> h.in0[2*j] when 2*j<=n
inputs h.in0[j] when j%2=1
outputs v.out0[j] when 2*j>n"""

SITE = """count n
v = Z(1 -> 1) phase{k: 2*k/d}
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[0] when n>=1
outputs v.out0[n-1] when n>=1"""

SITES = """count n
v = Z(1 -> 1) phase{k: k/d}; w = Z(1 -> 1) phase{k: k/d}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[0] when n>=1
outputs w.out0[n-1] when n>=1"""


CHAIN_ONE = CHAIN.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: 2*k/d}")

CHAIN_TWO = """count n
h = Z(0 -> 1); t = Z(1 -> 0); v = Z(1 -> 1) phase{k: k/d}; w = Z(1 -> 1) phase{k: k/d}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<n
link h.out0 -> v.in0[0] when n>=1
link w.out0[n-1] -> t.in0 when n>=1
link h.out0 -> t.in0 when n=0"""


RING_ONE = """count n
v = Z(1 -> 1) phase{k: 2*k/d}
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
link v.out0[n-1] -> v.in0[0] when n>=1"""

RING_TWO = """count n
v = Z(1 -> 1) phase{k: k/d}; w = Z(1 -> 1) phase{k: k/d}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<n
link w.out0[n-1] -> v.in0[0] when n>=1"""


def _worded(ring: str) -> str:
    """A ring for every word of ``m`` digits."""
    text = re.sub(r"\[([^]]*)\]", r"[\1,r]", ring)
    return text.replace("count n", "count n, m").replace("j<n as", "j<n, r in 2^m as")


EQUATIONS = {
    "chain": (CHAIN_ONE, CHAIN_TWO, "2*k/d", "k/d"),
    "ring": (RING_ONE, RING_TWO, "2*k/d", "k/d"),
    "ring of words": (_worded(RING_ONE), _worded(RING_TWO), "2*k/d", "k/d"),
    "open chain": (SITE, SITES, "2*k/d", "k/d"),
    "pairs": (PAIRS, PAIRS_TWICE, "-k/d", "k/d"),
    "triple": (TRIPLE, TRIPLE_TWICE, "-k/d", "k/d"),
    "double": (DOUBLE, DOUBLE_TWICE, "-k/d", "k/d"),
    "tree": (TREE, TREE_TWICE, "-k/d", "k/d"),
    "butterfly": (FFT, FFT_TWICE, "-k/d", "k/d"),
    "cluster": (CLUSTER, CLUSTER_TWICE, "-k/d", "k/d"),
}


@pytest.mark.parametrize("name", EQUATIONS)
def test_proved_for_every_count_and_refuted_when_altered(name: str) -> None:
    left, right, old, new = EQUATIONS[name]
    found = decide_equal(parse_dsl(left), parse_dsl(right))
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
    kernel.check(found.proof)
    source = kernel.lean(found.proof)
    assert "theorem main " in source and "sorry" not in source and "\naxiom " not in source
    altered = decide_equal(parse_dsl(left.replace(old, new)), parse_dsl(right.replace(old, new)))
    assert (left + right).count(old) and altered.verdict is EqualityVerdict.UNEQUAL


@pytest.mark.parametrize("line", ["", "\ncopy scalar V: 2"])
def test_the_export_of_a_box_with_w_nodes(line: str) -> None:
    text = "count n\nw = W(1 -> 2)\nrepeat {0}<n as V: w\n"
    text += "inputs w.in0[{0}]\noutputs w.out0[{0}], w.out1[{0}]" + line
    found = decide_equal(parse_dsl(text.format("j")), parse_dsl(text.format("i")))
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
    assert "GFam.gW" in kernel.lean(found.proof)


def steps(t: kernel.Theorem) -> Iterator[kernel.Theorem]:
    yield t
    for premise in t.inference.premises:
        yield from steps(premise)


@pytest.mark.parametrize(
    ("name", "counts"),
    [
        ("chain", "n"),
        ("ring", "n"),
        ("pairs", "n"),
        ("triple", "n"),
        ("double", "n"),
        ("cluster", "abc"),
    ],
)
def test_proved_by_induction_alone(name: str, counts: str) -> None:
    left, right, old, new = EQUATIONS[name]
    proof = general_proof(parse_dsl(left), parse_dsl(right), ("induction",))
    assert proof is not None
    used = [t.inference.data["count"] for t in steps(proof) if t.inference.kind == "removal"]
    assert set(used) == set(counts)
    if name != "cluster":
        a, b = (parse_dsl(t.replace(old, new)) for t in (left, right))
        assert general_proof(a, b, ("induction",)) is None


def test_phases_that_read_an_index_or_digits() -> None:
    def sites(first: str, second: str) -> str:
        both = SITES.replace("v = Z(1 -> 1) phase{k: k/d}", f"v = Z(1 -> 1) phase{{k: {first}}}")
        return both.replace("w = Z(1 -> 1) phase{k: k/d}", f"w = Z(1 -> 1) phase{{k: {second}}}")

    def layer(phase: str) -> str:
        return f"count n >= 1\ng = Z(1 -> 1) phase{{k: {phase}}}\nrepeat r in 2^n as B: g\n"

    ends = "inputs g.in0[r]\noutputs g.out0[r]"
    two = "h = Z(1 -> 1) phase{k: %s}\nrepeat r in 2^n as C: h\nlink g.out0[r] -> h.in0[r]\n"
    after = "inputs g.in0[r]\noutputs h.out0[r]"
    cases = [
        (SITE.replace("2*k/d", "n*k/d"), sites("j*k/d", "(n-j)*k/d"), EqualityVerdict.EQUAL),
        (SITE.replace("2*k/d", "j*k/d"), sites("j*k/d", "(j+1)*k/d"), EqualityVerdict.UNEQUAL),
        (
            layer("2*val(r)*k/d") + ends,
            layer("val(r)*k/d") + two % "val(r)*k/d" + after,
            EqualityVerdict.EQUAL,
        ),
        (
            layer("r[0]*k/d") + ends,
            layer("r[n-1]*k/d") + two % "0*k/d" + after,
            EqualityVerdict.UNEQUAL,
        ),
        (
            SITE.replace("2*k/d", "j*k/d"),
            SITE.replace("2*k/d", "(n-1-j)*k/d"),
            EqualityVerdict.UNKNOWN,
        ),
    ]
    for left, right, verdict in cases:
        assert decide_equal(parse_dsl(left), parse_dsl(right)).verdict is verdict


def test_the_removal_rule_checks_its_premises() -> None:
    a, b = parse_dsl(SITE), parse_dsl(SITES)
    proof = general_proof(a, b, ("induction",))
    assert proof is not None
    (t,) = [t for t in steps(proof) if t.inference.kind == "removal"][:1]
    a, b = t.lhs, t.rhs
    *bases, rest = t.inference.premises
    same = moved(a, {}), moved(b, {})
    assert kernel.removal(a, b, "n", 1, 1, same, bases, rest).inference.kind == "removal"

    def refused(why: str, *args: object) -> None:
        with pytest.raises(kernel.KernelError, match=why):
            kernel.removal(*args)  # type: ignore[arg-type]

    refused("outside the range", a, b, "n", 1, 1, (moved(a, {}, j=2), same[1]), bases, rest)
    refused("no inverse", a, b, "n", 1, 1, (Embedding(((num(0),),)), same[1]), bases, rest)
    refused("base cases needed", a, b, "n", 1, 1, same, bases[1:], rest)
    refused("base cases needed", a, b, "n", 1, 2, same, bases, rest)
    refused("base case at n = 1", a, b, "n", 1, 1, same, [rest], rest)
    refused("not about what", a, b, "n", 1, 1, same, bases, bases[0])
    assert a.family is not None
    plain = SITES.replace("w = Z(1 -> 1) phase{k: k/d}", "w = Z(1 -> 1)")
    altered = family_parts.with_condition(parse_dsl(plain), both(*a.family.stated))
    refused("base case at n = 1", a, altered, "n", 1, 1, same, bases, rest)
    hubs = moved(parse_dsl(PAIRS), {0: port(0, "o", 1)})
    with pytest.raises(kernel.KernelError, match="R2"):
        kernel.removal_rests(parse_dsl(PAIRS), parse_dsl(PAIRS), "n", 1, 1, (hubs, hubs))


def test_the_other_rules_check_their_premises() -> None:
    a, b = parse_dsl(SITE), parse_dsl(SITES)
    assert a.family is not None
    other, index, own = kernel.relabel(a, a), a.family.boxes[0].range, {0: (var("j"),)}
    attempts: list[Callable[[], object]] = [
        lambda: kernel.tidied(other, a, b),
        lambda: kernel.cut(other, a, b, [(0, False)], [(1, False)]),
        lambda: kernel.cut(other, a, b, [(0, False)], [(0, False)]),
        lambda: kernel.cut(other, a, a, [(1, False)], [(1, False)]),
        lambda: kernel.join_items(other, a, a, [(0, 1)]),
        lambda: kernel.wires(other, a, a, [0], [0]),
        lambda: kernel.no_values(a, b),
        lambda: kernel.without_boxes(other, a, b),
        lambda: kernel.cases(other, other, a, a, at_most(var("n"), num(3))),
        lambda: kernel.parts(other, other, b, b, frozenset({0}), frozenset({0})),
        lambda: kernel.each_copy(other, a, a, index, (own, own), ["x"]),
    ]
    for attempt in attempts:
        with pytest.raises(kernel.KernelError):
            attempt()
    x, _ = kernel.opened(a, a, [(0, False)], [(0, False)])
    for places, why in [
        ((var("j"), num(0)), "a boundary slot has two places"),
        ((var("j") + 1, var("j") + 1), "without a place"),
    ]:
        with pytest.raises(kernel.KernelError, match=why):
            kernel.copy_pair(x, x, index, ({0: (places[0],)}, {0: (places[1],)}), ["x"])
    with pytest.raises(kernel.KernelError, match="fresh"):
        kernel.copy_pair(x, x, index, ({0: (var("j"),)}, {0: (var("j"),)}), ["n"])
    with pytest.raises(family_moves.MoveError, match="joins two parts"):
        family_parts.part(b, frozenset({0}))


LAYER = """count {n}
v = Z(1 -> 1) phase{{k: {p}*k/d}}
repeat {s}<=j<{n} as V: v
inputs v.in0[j]
outputs v.out0[j]"""
TURN = """count {n}
v = Z(1 -> 1); u = Z(1 -> 1) phase{{k: k/d}}
repeat 10<=j<=2*{n}-10 as V: v
repeat 10<=j<=2*{n}-10 as U: u
link v.out0[j] -> u.in0[{p}] when 10<=j and j<=2*{n}-10
inputs v.in0[j]
outputs u.out0[j]"""
HUB = """count n, b >= 2
h = Z(1 -> 2); u = Z(1 -> 0) phase{{k: {p}*k/d}}
repeat w in b^n as H: h
repeat w in b^n, t<n when t>={s} and w[t+1]=1 as U: u
repeat t<n when t>={s} and w[t+1]=1 in H: h.out1
link h.out1[w,t] -> u.in0[w,t]
inputs h.in0[w]
outputs h.out0[w]"""


MADE = (
    "index_0",
    "wire_0",
    "reading_0",
    "copy_0",
    "digits_0",
    "j_apart",
    "index",
    "wires",
    "copies",
)


@pytest.mark.parametrize("name", MADE)
def test_a_name_of_the_program_is_no_made_name(name: str) -> None:
    pairs = [
        (LAYER.format(n="n", s=5, p="j"), LAYER.format(n="n", s=5, p=name)),
        (LAYER.format(n="n", s=5, p=f"(j+{name})"), LAYER.format(n="n", s=5, p="(2*j)")),
        (TURN.format(n=name, p="j"), TURN.format(n=name, p=f"2*{name}-j")),
    ]
    for text, other in pairs:
        found = decide_equal(parse_dsl(text), parse_dsl(other))
        assert found.verdict is not EqualityVerdict.EQUAL
    a = parse_dsl(LAYER.format(n=name, s=0, p="x"))
    b = parse_dsl(LAYER.replace("j", "i").format(n=name, s=0, p="x"))
    assert decide_equal(a, b).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize("start", [3, 5])
def test_a_word_keeps_its_size_in_an_induction(start: int) -> None:
    a, b = (parse_dsl(HUB.format(s=start, p=p)) for p in ("1", "0"))
    assert decide_equal(a, b).verdict is not EqualityVerdict.EQUAL
    assert general_proof(a, b) is None


@pytest.mark.parametrize("phase", ["%s[5]", "val(%s[5..n-1])"])
def test_two_fixed_words_keep_their_own_names(phase: str) -> None:
    net = (
        "count n\nh = Z(1 -> 1); v = Z(1 -> 1) phase{k: PHASE*k/d}\nrepeat w in 2^n as H: h\n"
        "repeat w in 2^n, x in 2^n as V: v\nrepeat x in 2^n in H: h.out0\n"
        "link h.out0[w,x] -> v.in0[w,x]\ninputs h.in0[w]\noutputs v.out0[w,x]"
    )
    a, b = (parse_dsl(net.replace("PHASE", phase % name)) for name in "wx")
    assert decide_equal(a, b).verdict is not EqualityVerdict.EQUAL
    assert general_proof(a, b) is None


def test_the_copies_and_cases_rules_refuse_other_indices() -> None:
    a, b = (parse_dsl(LAYER.format(n="n", s=0, p=p)) for p in ("j", "0"))
    index = Range((var("i"),), at_most(num(-9), var("i")))
    shifted = {0: (var("j") - 9,)}
    with pytest.raises(kernel.KernelError, match="can be negative"):
        kernel.copy_pair(a, b, index, (shifted, shifted), ("c",))
    grid = "count n\nv = Z(1 -> 1) phase{k: %s*k/d}\nrepeat i<n, j<n as V: v\n"
    grid += "inputs v.in0[i,j]\noutputs v.out0[i,j]"
    x, y = parse_dsl(grid % "i"), parse_dsl(grid % "j")
    assert x.family is not None
    own = {0: (var("i"), var("j"))}
    with pytest.raises(kernel.KernelError, match="one name for each"):
        kernel.copy_pair(x, y, x.family.boxes[0].range, (own, own), ("c", "c"))
    cond = at_most(num(1), var("j"))
    halves = [kernel.relabel(*pair) for pair in kernel.two_cases(a, a, cond)]
    with pytest.raises(kernel.KernelError, match="names no count"):
        kernel.cases(halves[0], halves[1], a, a, cond)


@pytest.mark.parametrize("phases", [("w[5]+x[6]", "x[5]+w[6]"), ("w[5]", "x[5]")])
def test_the_words_of_two_nested_boxes_differ(phases: tuple[str, str]) -> None:
    text = (
        "count n\nh = Z(1 -> 1); v = Z(1 -> 1) phase{k: (PHASE)*k/d}\nrepeat w in 2^n as H: h\n"
        "repeat w in 2^n, x in 2^n as V: v\nrepeat x in 2^n in H: h.out0\n"
        "link h.out0[w,x] -> v.in0[w,x]\ninputs h.in0[w]\noutputs v.out0[w,x]"
    )
    a, b = (parse_dsl(text.replace("PHASE", p)) for p in phases)
    assert decide_equal(a, b).verdict is not EqualityVerdict.EQUAL
    assert decide_equal(a, a).verdict is EqualityVerdict.EQUAL


def test_the_least_allowed_counts_refute() -> None:
    row = "count n >= 4\n" + LAYER.format(n="n", s=0, p="%s").split("\n", 1)[1]
    found = decide_equal(parse_dsl(row % "1"), parse_dsl(row % "0"))
    assert found.verdict is EqualityVerdict.UNEQUAL
    assert found.counterexample is not None and found.counterexample["n"] == 4
    assert decide_equal(parse_dsl(row % "j"), parse_dsl(row % "j")).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize("least", [4, 17, 100])
def test_the_value_check_runs_at_the_least_allowed_count(least: int) -> None:
    row = f"count n >= {least}\n" + LAYER.format(n="n", s=0, p="%s").split("\n", 1)[1]
    pair = parse_dsl(row % "j"), parse_dsl(row % "j")
    assert least_counts(*pair) == {"n": least}
    (check, *_) = decide_equal(*pair).checks
    assert check.status == "pass"
    assert {point["n"] for point, _ in check.points} == {least}
    changed = decide_equal(parse_dsl(row % "1"), pair[1])
    if least == 100:
        assert changed.verdict is not EqualityVerdict.EQUAL
        return
    assert changed.verdict is EqualityVerdict.UNEQUAL
    assert changed.counterexample is not None and changed.counterexample["n"] == least


def test_a_box_that_is_empty_at_small_counts_is_refuted() -> None:
    row = "count n, m\nv = Z(1 -> 1) phase{k: %s*k/d}\nrepeat m+3<=j<n as V: v\n"
    row += "inputs v.in0[j]\noutputs v.out0[j]"
    changed = decide_equal(parse_dsl(row % "1"), parse_dsl(row % "0"))
    assert changed.verdict is EqualityVerdict.UNEQUAL
    assert changed.counterexample is not None
    assert changed.counterexample["n"] > changed.counterexample["m"] + 3 - 1


def test_the_value_check_says_when_no_count_can_be_expanded() -> None:
    text = (
        "count n >= 40\nv = Z(1 -> 1)\nrepeat x in 2^n as V: v\ninputs v.in0[x]\noutputs v.out0[x]"
    )
    (check, *_) = decide_equal(parse_dsl(text), parse_dsl(text)).checks
    assert check.status == "not run" and "no allowed counts" in check.reason


def test_boundary_items_of_two_dimensions_are_not_aligned() -> None:
    text = "count n\ndim d, e\nv = Z(1 -> 1, %s)\nrepeat j<n as V: v\n"
    text += "inputs v.in0[j]\noutputs v.out0[j]"
    with pytest.raises(kernel.KernelError, match="different dimensions"):
        kernel.opened(parse_dsl(text % "d"), parse_dsl(text % "e"), (), ())


def _scalars(name: str) -> tuple[str, str]:
    """The ring with scalars on its boxes, on both sides or in the scalar of the other."""
    split = RING_TWO.replace("as V: v,w", "as V: v\nrepeat j<n as U: w")
    return {
        "same": (f"{RING_ONE}\ncopy scalar V: 2", f"{RING_TWO}\ncopy scalar V: 2"),
        "index": (f"{RING_ONE}\ncopy scalar V: 2^j", f"{RING_TWO}\ncopy scalar V: 2^j"),
        "parts": (
            f"{RING_ONE}\ncopy scalar V: 1/d",
            f"{split}\ncopy scalar V: 1/sqrt(d)\ncopy scalar U: 1/sqrt(d)",
        ),
        "flip": (f"{RING_ONE}\ncopy scalar V: 2^j", f"{RING_TWO}\ncopy scalar V: 2^(n-1-j)"),
        "power": (f"{RING_ONE}\ncopy scalar V: 1/sqrt(d)", f"{RING_TWO}\nscalar 1/sqrt(d)^n"),
    }[name]


@pytest.mark.parametrize(
    ("name", "old", "new"),
    [
        ("same", "V: 2", "V: 3"),
        ("index", "2^j", "2^(j+1)"),
        ("parts", "U: 1/sqrt(d)", "U: 1/d"),
        ("flip", "2^(n-1-j)", "2^(n-j)"),
        ("power", "scalar 1/sqrt(d)^n", "scalar 1/sqrt(d)^(n+1)"),
    ],
)
def test_scalars_on_the_boxes_are_stated_in_the_export(name: str, old: str, new: str) -> None:
    left, right = _scalars(name)
    pair = parse_dsl(left), parse_dsl(right)
    found = decide_equal(*pair)
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
    kernel.check(found.proof)
    text = kernel.lean(found.proof)
    assert "GFam.rate" in text and "sorry" not in text
    other = pair[0], parse_dsl(right.replace(old, new))
    with pytest.raises(ReadBackError):
        read_back(text, "main", other, {"p_n": "n", "p_d": "d"})
    with pytest.raises(kernel.KernelError, match="scaled"):
        kernel.scaled(found.proof.inference.premises[0], *other)
    assert decide_equal(*other).verdict is EqualityVerdict.UNEQUAL


def test_scalars_that_are_not_matched_leave_the_pair_open() -> None:
    left, right = (
        f"{text}\ncopy scalar V: {x}"
        for text, x in ((RING_ONE, "(-1)^j"), (RING_TWO, "(-1)^(n+1+j)"))
    )
    found = decide_equal(parse_dsl(left), parse_dsl(right))
    assert found.verdict is EqualityVerdict.UNKNOWN and "different scalars" in found.reason


_LOST = """count n
v = Z(1 -> 2)%s; g = G(1 -> 0)
repeat {0}<n as V: v,g
link v.out1[{0}] -> g.in0[{0}]
inputs v.in0[{0}]
outputs v.out0[{0}]"""


def test_a_discard_is_decided_on_the_doubled_pair() -> None:
    left, right = (_LOST.replace("%s", x) for x in (" phase{1: 1/3}", ""))
    pair = parse_dsl(left.replace("{0}", "j")), parse_dsl(right.replace("{0}", "j"))
    proof = general_proof(*pair)
    assert proof is not None and proof.inference.kind == "channels"
    kernel.check(proof)
    text = kernel.lean(proof)
    assert "theorem main " in text and "theorem main_without_discard " in text
    two, bare = kernel.channel_pairs(*pair)
    assert bare is not None
    read_back(text, "main", two, {"p_n": "n", "p_d": "d"})
    read_back(text, "main_without_discard", bare, {"p_n": "n", "p_d": "d"})
    with pytest.raises(kernel.KernelError, match="equation of their own"):
        kernel.channels(proof.inference.premises[0], None, *pair)
    for x in pair:
        for n in (0, 1, 2):
            put = {"n": n, "d": 2}
            made = doubled(x).substitute(put), double(x.substitute(put))
            assert decide_equal(*made).verdict is EqualityVerdict.EQUAL
    kept = parse_dsl(
        "count n\nv = Z(1 -> 1)\nrepeat j<n as V: v\ninputs v.in0[j]\noutputs v.out0[j]"
    )
    assert general_proof(kept, pair[1]) is None


def test_a_phase_outside_the_discarded_boxes_counts_without_a_copy() -> None:
    body = _LOST.replace("%s", "").replace("{0}", "j")[len("count n\n") :]
    text = "count n\nz = Z(0 -> 0, 2) phase{1: 1/3}\n" + body
    pair = parse_dsl(text), parse_dsl(text.replace("1/3", "-1/3"))
    _, bare = kernel.channel_pairs(*pair)
    assert bare is not None and general_proof(*bare) is None and general_proof(*pair) is None
    assert decide_equal(*pair).verdict is EqualityVerdict.UNEQUAL


def test_a_scalar_without_a_value_at_the_least_count_is_answered() -> None:
    left, right = (parse_dsl(f"{text}\nscalar 1/sqrt(d*n)") for text in EQUATIONS["ring"][:2])
    assert decide_equal(left, right).verdict is not EqualityVerdict.UNEQUAL


@pytest.mark.parametrize("scalar", ["sqrt(n-1)", "sqrt(d-2)", "sqrt(n-d)"])
def test_a_root_that_can_be_negative_has_no_export(scalar: str) -> None:
    left, right = (parse_dsl(f"{text}\nscalar {scalar}") for text in EQUATIONS["ring"][:2])
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
    with pytest.raises(kernel.KernelError, match="which can be negative"):
        kernel.lean(found.proof)


@pytest.mark.parametrize(
    "scalar",
    [
        *("2", "1/d", "2^n", "1/sqrt(d)", "I/d^n", "1/sqrt(n)", "n^(3/2)", "sqrt(d-1)"),
        *("sqrt(n+d-1)", "(n-2)^n"),
    ],
)
def test_a_common_scalar_is_stated_in_the_export(scalar: str) -> None:
    left, right = (parse_dsl(f"{text}\nscalar {scalar}") for text in EQUATIONS["ring"][:2])
    found = decide_equal(left, right)
    assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
    text = kernel.lean(found.proof)
    params = {"p_n": "n", "p_d": "d"}
    read_back(text, "main", (left, right), params)
    for other in (parse_dsl(EQUATIONS["ring"][0]), parse_dsl(EQUATIONS["ring"][0] + "\nscalar 3")):
        with pytest.raises(ReadBackError):
            read_back(text, "main", (other, right), params)
        assert decide_equal(other, right).verdict is not EqualityVerdict.EQUAL


def _stated(name: str) -> tuple[str, str, tuple[Diagram, Diagram], dict[str, str]]:
    """The export of an equation and what its read-back is given."""
    left, right = map(parse_dsl, EQUATIONS[name][:2])
    proof = general_proof(left, right)
    assert proof is not None
    out = RangeExport()
    out.state(proof, "main")
    text = lean_text(out)
    params = out.fam(proof.lhs).params
    return text, "main", (proof.lhs, proof.rhs), {lean: n for n, lean in params.items()}


@pytest.mark.parametrize(
    ("name", "field", "old", "new"),
    [
        ("ring", "S p", "(v0 + 1) ≤ p_n", "(v0 + 2) ≤ p_n"),
        ("ring", "K k", "(1, [v0], [])", "(0, [v0], [])"),
        ("ring", "K k", "(v0 + 1)]", "v0]"),
        ("ring", "N n", "0 ≤ v0", "1 ≤ v0"),
        ("ring", "dim p", "0 => p_d", "0 => 2"),
        ("ring", "own p", "=> (0, [v0], [])", "=> (0, [0], [])"),
        ("ring", "out p", "0 => false", "0 => true"),
        ("ring", "kind n", "NK.Z", "NK.X"),
        ("ring", "kind n", "(k : ℝ)", "(-(k : ℝ))"),
        ("tree", "S p", "GBelow p_b y1", "GBelow p_d y1"),
        ("tree", "S p", "y1.length = v0", "y1.length = p_n"),
        ("tree", "K k", "(y1 ++ [v2])", "(v2 :: y1)"),
        ("tree", "B b", "v0 = 0", "v0 = 1"),
        ("tree", "slot b", "=> (0, [v0], [y1])", "=> (0, [v0], [y1.reverse])"),
    ],
)
def test_a_changed_family_is_not_read_as_the_pair(
    name: str, field: str, old: str, new: str
) -> None:
    text, main, pair, named = _stated(name)
    read_back(text, main, pair, named)
    start = text.index(f"  {field} := ")
    end = text.index("\n", start)
    assert old in text[start:end]
    changed = text[:start] + text[start:end].replace(old, new, 1) + text[end:]
    with pytest.raises(ReadBackError):
        read_back(changed, main, pair, named)


_SITE_ONE = """count n
v = Z(1 -> 1) phase{k: 2*(PHASE)*k/d}
repeat j<n as V: v
inputs v.in0[j]
outputs v.out0[j]"""

_SITE_TWO = """count n
v = Z(1 -> 1) phase{k: (PHASE)*k/d}; w = Z(1 -> 1) phase{k: (PHASE)*k/d}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
inputs v.in0[j]
outputs w.out0[j]"""


@pytest.mark.parametrize("phase", ["j", "j+1", "j-n", "j*n", "j*a"])
def test_a_phase_that_reads_the_index_of_its_box_is_exported_with_it(phase: str) -> None:
    left, right = (parse_dsl(text.replace("PHASE", phase)) for text in (_SITE_ONE, _SITE_TWO))
    proof = general_proof(left, right)
    assert proof is not None
    text = export_general(proof)
    assert "r_j" not in text and "v0 : ℝ" in text
    shared = text.replace("(v0 : ℝ)", "r_j").replace("(p_n p_d : ℕ)", "(r_j : ℝ) (p_n p_d : ℕ)")
    shared = shared.replace("p_n p_d (by gd)", "r_j p_n p_d (by gd)")
    named = {"p_n": "n", "p_d": "d", "r_a": "a"}
    read_back(text, "main", (left, right), named)
    with pytest.raises(ReadBackError):
        read_back(shared, "main", (left, right), {**named, "r_j": "j"})


def test_the_statement_of_another_pair_is_refused() -> None:
    text, main, (left, right), named = _stated("ring")
    with pytest.raises(ReadBackError):
        read_back(text, main, (left, left), named)
    with pytest.raises(ReadBackError):
        read_back(text, main, (right, left), named)
    with pytest.raises(ReadBackError):
        read_back(
            text.replace("0 ≤ p_n ∧ 1 ≤ p_d)) (σ", "2 ≤ p_n ∧ 1 ≤ p_d)) (σ"),
            main,
            (left, right),
            named,
        )


def test_a_writer_that_drops_a_phase_exports_nothing(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = map(parse_dsl, EQUATIONS["ring"][:2])
    proof = general_proof(left, right)
    assert proof is not None
    assert "theorem main" in export_general(proof)
    written = RangeExport.kind
    monkeypatch.setattr(
        RangeExport, "kind", lambda self, fam, i: written(self, fam, i).replace("2 : ℝ", "3 : ℝ")
    )
    with pytest.raises(NetUnsupported, match="another phase"):
        export_general(proof)


_ROW_TWO = """count n
u = Z(1 -> 1)%s; v = Z(1 -> 1)%s
repeat j<n as U: u
repeat j<n as V: v
link u.out0[j] -> v.in0[n-1-j]
inputs u.in0[j]
outputs v.out0[j]"""


def test_a_phase_of_a_reversed_row_is_exported_with_its_own_index() -> None:
    left = parse_dsl(_ROW_TWO % (" phase{k: j*k/d}", ""))
    proof = general_proof(left, parse_dsl(_ROW_TWO % ("", " phase{k: (n-1-j)*k/d}")))
    assert proof is not None and "r_j" not in export_general(proof)
    assert general_proof(left, parse_dsl(_ROW_TWO % ("", " phase{k: (n-j)*k/d}"))) is None


@pytest.mark.parametrize(
    ("field", "old", "new"),
    [
        ("dim p", "0 => p_d", "0 => (p_d / 2 * 2)"),
        ("dim p", "0 => p_d", "0 => (p_d - 2 + 2)"),
        ("kind n", "NK.Z p_d", "NK.Z (p_d / 2 * 2)"),
        ("kind n", "(k : ℝ)", "((k / 2 : ℕ) : ℝ) * 2"),
    ],
)
def test_a_quotient_or_difference_of_whole_numbers_is_not_read(
    field: str, old: str, new: str
) -> None:
    text, main, pair, named = _stated("ring")
    start = text.index(f"  {field} := ")
    end = text.index("\n", start)
    assert old in text[start:end]
    changed = text[:start] + text[start:end].replace(old, new, 1) + text[end:]
    with pytest.raises(ReadBackError, match="between whole numbers"):
        read_back(changed, main, pair, named)


def test_boundaries_of_two_dimensions_with_the_value_zero_have_no_theorem() -> None:
    text = (
        "count n\ndim d, e\nv = Z(1 -> 1, %s)\nz = Z(0 -> 1, 2) phase{k: k/2}; o = Z(1 -> 0, 2)\n"
    )
    text += "repeat j<n as V: v\nlink z.out0 -> o.in0\ninputs v.in0[j]\noutputs v.out0[j]"
    left, right = parse_dsl(text % "d"), parse_dsl(text % "e")
    assert general_proof(left, right) is None
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(kernel.KernelError, match="different boundaries"):
        kernel.Theorem(kernel._TOKEN, left, right, kernel.Inference("relabel"))


@pytest.mark.parametrize(
    ("dim", "said"),
    [("d", "certificate lean says"), ("d^j", "no Lean export: a wire dimension that depends on")],
)
def test_decide_names_the_lean_export_where_there_is_one(dim: str, said: str) -> None:
    one = f"dim d\ncount n\nv = Z(1 -> 1, {dim}) phase{{k: 2*k/d}}\nrepeat j<n as V: v\n"
    one += "inputs v.in0[j]\noutputs v.out0[j]"
    spider = f"Z(1 -> 1, {dim}) phase{{k: k/d}}"
    two = f"dim d\ncount n\nv = {spider}; w = {spider}\n"
    two += "repeat j<n as V: v,w\nlink v.out0[j] -> w.in0[j]\ninputs v.in0[j]\noutputs w.out0[j]"
    pair = parse_dsl(one), parse_dsl(two)
    proof = general_proof(*pair)
    assert proof is not None
    held = SimpleNamespace(left=pair[0], right=pair[1])
    note = commands._lean_note(cast(Any, SimpleNamespace(compared=held, last_proof=proof)))
    assert said in note and "not the pair" not in note


_COPIES = """dim d
count n
v = Z(1 -> 1, d^{0})
repeat {0}<n as V: v
inputs v.in0[{0}]
outputs v.out0[{0}]"""


@pytest.mark.parametrize(
    ("pair", "head", "exported"),
    [
        ((RING_ONE, RING_TWO), "proof", True),
        ((_COPIES.format("j"), _COPIES.format("i")), "proof", False),
        ((RING_ONE.replace("2*k/d", "k/d"), RING_TWO), "disproof", True),
    ],
)
def test_the_answer_names_certificate_lean_only_with_an_export(
    pair: tuple[str, str], head: str, exported: bool
) -> None:
    session, text = compared(*pair)
    line = next(x for x in text.splitlines() if f"{head}: re-checkable" in x)
    verified = commands.format_outcome(commands.run(session, "certificate verify"))
    for said in (line, verified):
        assert ("certificate lean" in said) == exported, said
        assert ("no Lean export" in said) != exported, said


def _row(half: str, whole: str, legs: str = "1 -> 1", more: str = "") -> tuple[Diagram, Diagram]:
    """A row of spiders against the row of their halves; ``more`` is a node next to each."""
    box = ",z" if more else ""
    tail = "inputs v.in0[j]\noutputs %s.out0[j]"
    one = f"count n\nv = Z({legs}) {whole}{more}\nrepeat j<n as V: v{box}\n" + tail % "v"
    two = f"count n\nv = Z({legs}) {half}; w = Z({legs}) {half}{more}\nrepeat j<n as V: v,w{box}\n"
    two += "link v.out0[j] -> w.in0[j]\n" + tail % "w"
    return parse_dsl(one), parse_dsl(two)


_SPLIT = """dim d, e
count n
s = S(d, e); u = Z(1 -> 1, d) phase{k: P*k/d}; b = B(d, e)
repeat j<n as V: s,u,b
link s.out0[j] -> u.in0[j]
link u.out0[j] -> b.in0[j]
link s.out1[j] -> b.in1[j]
inputs s.in0[j]
outputs b.out0[j]"""
_SPLIT_TWO = (
    _SPLIT.replace("; b", "; w = Z(1 -> 1, d) phase{k: P*k/d}; b")
    .replace("s,u,b", "s,u,w,b")
    .replace("u.out0[j] -> b", "u.out0[j] -> w.in0[j]\nlink w.out0[j] -> b")
)


@pytest.mark.parametrize(
    ("pair", "old", "new"),
    [
        (_row("weight{1: sqrt(2)}", "weight{1: 2}", "1 -> 1, 2"), "then (2 : ℂ)", "then (3 : ℂ)"),
        (_row("weight{1: 1/2}", "weight{1: 1/4}"), "(1 : ℂ) / 4", "(1 : ℂ) / 5"),
        (
            _row("phase{k: k/d}", "phase{k: 2*k/d}", more="; z = Z(0 -> 0, 2) phase{1: 1/3}"),
            "(1 : ℝ) / 3",
            "(1 : ℝ) / 4",
        ),
        (_row("phase{1: 1/4}", "phase{1: 1/2}", "1 -> 1, 2"), "NK.Z p_d (", "NK.Z 2 ("),
        (
            (parse_dsl(_SPLIT.replace("P", "2")), parse_dsl(_SPLIT_TWO.replace("P", "1"))),
            "(v.getD 1 0) (v.getD 2 0)",
            "(v.getD 2 0) (v.getD 1 0)",
        ),
    ],
)
def test_weights_binders_and_spiders_without_legs_are_exported(
    pair: tuple[Diagram, Diagram], old: str, new: str
) -> None:
    proof = decide_equal(*pair).proof
    assert isinstance(proof, kernel.Theorem)
    pair = proof.lhs, proof.rhs
    text = export_general(proof)
    named = {"p_n": "n", "p_d": "d", "p_e": "e", "p_d1": "d1"}
    names = re.findall(r"p_\w+", text.split("theorem main ", 1)[1].split(":", 1)[0])
    given = {n: named[n] for n in names}
    read_back(text, "main", pair, given)
    assert old in text
    with pytest.raises(ReadBackError):
        read_back(text.replace(old, new), "main", pair, given)


def test_a_base_case_in_another_order_is_proved_again(monkeypatch: pytest.MonkeyPatch) -> None:
    proof = general_proof(parse_dsl(RING_ONE), parse_dsl(RING_TWO), ("induction",))
    assert proof is not None
    made = kernel.without_boxes
    refused: list[kernel.Theorem] = []

    def once(t: kernel.Theorem, a: Diagram, b: Diagram) -> kernel.Theorem:
        if not refused:
            refused.append(t)
            raise kernel.KernelError("another order")
        return made(t, a, b)

    monkeypatch.setattr(kernel, "without_boxes", once)
    assert "theorem main" in export_general(proof) and len(refused) == 1


@pytest.mark.parametrize("name", ["ring", "open chain"])
def test_a_refuted_pair_of_general_boxes_is_stated_for_every_count(name: str) -> None:
    left, right, old, new = EQUATIONS[name][:4]
    pair = parse_dsl(left.replace(old, new)), parse_dsl(right.replace(old, new))
    found = decide_equal(*pair)
    assert found.counterexample is not None
    text = kernel.lean(kernel.Refutation(*pair, dict(found.counterexample)))
    assert "¬ ∀ (p_n p_d : ℕ)" in text and "GFam.net_equal" in text and "sorry" not in text
    named = {"p_n": "n", "p_d": "d"}
    read_back(text, "main", pair, named, True)
    with pytest.raises(ReadBackError):
        read_back(text, "main", (parse_dsl(left), pair[1]), named, True)
    with pytest.raises(ReadBackError):
        read_back(text, "main", pair, named)
    session, _ = compared(left.replace(old, new), right.replace(old, new))
    assert "¬ ∀ (p_n p_d : ℕ)" in commands.format_outcome(commands.run(session, "certificate lean"))


def test_a_refutation_without_a_general_export_is_one_at_its_counts(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    left, right, old, new = EQUATIONS["tree"][:4]
    session, text = compared(left.replace(old, new), right.replace(old, new))
    said = commands.format_outcome(commands.run(session, "certificate lean"))
    assert "GFam.net_equal" in said and "[0, ()]" not in said

    def refused(*_: object) -> str:
        raise NetUnsupported("no general export")

    monkeypatch.setattr(lean_range_refute, "export_general_refutation", refused)
    session, text = compared(left.replace(old, new), right.replace(old, new))
    assert "disproof: re-checkable; certificate lean" in text
    said = commands.format_outcome(commands.run(session, "certificate lean"))
    assert "Equal (E d) 1 N0 1 N1" in said and "GFam" not in said


def _over(row: tuple[str, str], dim: str = "d") -> tuple[Diagram, Diagram]:
    """A row of fused halves against the row of whole spiders, of dimension ``dim``."""
    one = f"dim d\ncount n\nv = Z(1 -> 1, {dim}) {row[1]}\nrepeat j<n as V: v\n"
    two = f"dim d\ncount n\nv = Z(1 -> 1, {dim}) {row[0]}; w = Z(1 -> 1, {dim}) {row[0]}\n"
    two += "repeat j<n as V: v,w\nlink v.out0[j] -> w.in0[j]\n"
    tail = "inputs v.in0[j]\noutputs %s.out0[j]"
    return parse_dsl(one + tail % "v"), parse_dsl(two + tail % "w")


@pytest.mark.parametrize(
    ("pair", "turns"),
    [
        (_over(("phase{k: 7*k/d}", "phase{k: 5*k/d}")), "GFam.ex_turn (3)"),
        (_over(("weight{1: 1/d}", "weight{1: 1/d}")), None),
        (_over(("weight{1: d-3}", "weight{1: d-3}")), None),
    ],
)
def test_a_refutation_compares_phases_up_to_whole_turns(
    pair: tuple[Diagram, Diagram], turns: str | None
) -> None:
    found = decide_equal(*pair)
    assert found.verdict is EqualityVerdict.UNEQUAL and found.counterexample is not None
    ref = kernel.Refutation(*pair, dict(found.counterexample))
    if turns is None:
        with pytest.raises(kernel.KernelError, match="weighted spider written over names"):
            kernel.lean(ref)
    else:
        assert turns in kernel.lean(ref)


@pytest.mark.parametrize(
    "row",
    [
        ("phase{k: k/d} weight{1: 2}", "phase{k: 2*k/d} weight{1: 4}"),
        ("weight{1: 1/(d-1)}", "weight{1: 1/(d-1)^2}"),
    ],
)
def test_coefficients_without_a_lean_identity_are_not_exported(row: tuple[str, str]) -> None:
    proof = decide_equal(*_over(row)).proof
    assert isinstance(proof, kernel.Theorem)
    with pytest.raises(kernel.KernelError, match="no Lean export: a weighted spider of a symbolic"):
        kernel.lean(proof)


def test_an_operation_that_does_not_apply_is_no_export() -> None:
    whole, halves = _row("phase{1: 1/4} weight{1: 2}", "weight{1: 4}", "1 -> 1, 3")
    with pytest.raises(kernel.KernelError, match="no Lean export"):
        kernel.lean(kernel.Refutation(halves, whole, {"n": 1}))


@pytest.mark.parametrize(
    ("scalar", "changed"),
    [
        ("0^n", "0"),
        ("2 + d", "2 + (p_d : ℂ)"),
        ("1/d", "0"),
        ("1/sqrt(n)", "(Real.sqrt (p_n : ℝ) : ℂ)"),
        ("sqrt(d-1)", "(Real.sqrt (p_d : ℝ) : ℂ)"),
    ],
)
def test_a_changed_scalar_is_not_read_as_the_scalar(scalar: str, changed: str) -> None:
    pair = tuple(parse_dsl(f"{text}\nscalar {scalar}") for text in EQUATIONS["ring"][:2])
    proof = general_proof(pair[0], pair[1])
    assert proof is not None
    text = kernel.lean(proof)
    named = {"p_n": "n", "p_d": "d"}
    read_back(text, "main", (pair[0], pair[1]), named)
    found = re.search(r"^theorem main .*\n    (.*) \* \(F\d+ ", text, re.MULTILINE)
    assert found is not None and found.group(1) != changed
    with pytest.raises(ReadBackError):
        read_back(
            text[: found.start(1)] + changed + text[found.end(1) :],
            "main",
            (pair[0], pair[1]),
            named,
        )


def test_the_disproof_names_every_count_of_its_counterexample() -> None:
    left, right, old, new = EQUATIONS["ring"][:4]
    session, _ = compared(left.replace(old, new), right.replace(old, new))
    for word in ("lean", "kernel", "verify"):
        said = commands.format_outcome(commands.run(session, f"certificate {word}"))
        assert re.search(r" at .*\bn = \d", said) is not None, said[:300]
        assert "no evaluation" not in said
