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

"""Diagrams with general boxes: the guard, equality and keys, expansion, decide, certificates."""

from __future__ import annotations

import contextlib
import copy
import importlib
import inspect
import itertools
import math
import pickle
import pkgutil
from collections.abc import Callable, Sequence
from types import ModuleType

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

import archytaszx
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBoxDomainError, Mult
from archytaszx.diagram.compare import (
    canonical_form,
    canonical_key,
    compare_structure,
    isomorphic,
)
from archytaszx.diagram.general import GeneralBoxError, GeneralDiagram
from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.ranges import STEP_LIMIT
from archytaszx.diagram.validate import validate
from archytaszx.repl import zxdraw
from archytaszx.repl.blocktext import block_text, source_text
from archytaszx.repl.commands import Session, format_outcome, run
from archytaszx.repl.generaldsl import general_text
from archytaszx.repl.parser import ParseError, parse_dsl
from archytaszx.repl.printer import render_graph
from archytaszx.rewrite.cache import diagram_key
from archytaszx.semantics import family_proof, kernel
from archytaszx.semantics.certificate import CertificateError, certify
from archytaszx.semantics.decide import EqualityVerdict, decide_equal, refute_by_oracle
from archytaszx.semantics.decision_check import claim_check
from archytaszx.semantics.induction import InductionError, prove_by_induction
from archytaszx.semantics.prove import ProofStatus, prove, prove_exhaustive

End = tuple[object, str, int]


class Net:
    """A plain network over named spiders, written with loops."""

    def __init__(self) -> None:
        self.diagram = Diagram()
        self.ids: dict[object, NodeId] = {}

    def node(self, name: object, ins: int, outs: int, kind: str = "Z") -> None:
        """Add the spider ``name``."""
        d = Dim.symbol("d")
        self.ids[name] = self.diagram.add_node(
            X_SPIDER if kind == "X" else Z_SPIDER, [d] * ins, [d] * outs
        )

    def port(self, end: End) -> PortRef:
        """The port of ``(name, side, index)``."""
        name, side, i = end
        return PortRef(self.ids[name], Direction.OUTPUT if side == "o" else Direction.INPUT, i)

    def wire(self, a: End, b: End) -> None:
        """Join two ports."""
        self.diagram.add_wire(self.port(a), self.port(b))

    def close(self, ins: Sequence[End], outs: Sequence[End]) -> Diagram:
        """The diagram with these boundary lists."""
        self.diagram.set_boundary_inputs([self.port(e) for e in ins])
        self.diagram.set_boundary_outputs([self.port(e) for e in outs])
        return self.diagram


CHAIN = """count n
h = Z(0 -> 1); t = Z(1 -> 0); v = Z(1 -> 1)
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
link h.out0 -> v.in0[0] when n>=1
link v.out0[n-1] -> t.in0 when n>=1
link h.out0 -> t.in0 when n=0"""


RING = """count n
v = Z(1 -> 2)
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
link v.out0[n-1] -> v.in0[0] when n>=1
outputs v.out1[j]"""


def ring(n: int) -> Diagram:
    net = Net()
    for j in range(n):
        net.node(j, 1, 2)
    for j in range(n):
        net.wire((j, "o", 0), ((j + 1) % n, "i", 0))
    return net.close([], [(j, "o", 1) for j in range(n)])


TREE = """count n, b >= 1
v = Z(1 -> 1)
repeat l<n, w in b^l as V: v
repeat x<b in V: v.out0
link v.out0[l,w,x] -> v.in0[l+1, w++x] when l+1<n
inputs v.in0[l,w] when l=0
outputs v.out0[l,w,x] when l+1=n"""


def tree(n: int, b: int = 3) -> Diagram:
    net = Net()
    for level in range(n):
        for i in range(b**level):
            net.node((level, i), 1, b)
    for level in range(n - 1):
        for i in range(b ** (level + 1)):
            net.wire(((level, i // b), "o", i % b), ((level + 1, i), "i", 0))
    leaves = [((n - 1, i), "o", x) for i in range(b ** (n - 1)) for x in range(b)] if n else []
    return net.close([((0, 0), "i", 0)] if n else [], leaves)


CLUSTER = """count a, b, c
v = Z(3 -> 4)
repeat i<a, j<b, k<c as Q: v
link v.out0[i,j,k] -> v.in0[i+1,j,k] when i+1<a
link v.out1[i,j,k] -> v.in1[i,j+1,k] when j+1<b
link v.out2[i,j,k] -> v.in2[i,j,k+1] when k+1<c
inputs v.in0[0,j,k]
inputs v.in1[i,0,k]
inputs v.in2[i,j,0]
outputs v.out0[i,j,k] when i=a-1
outputs v.out1[i,j,k] when j=b-1
outputs v.out2[i,j,k] when k=c-1
outputs v.out3[i,j,k]"""


def cluster(a: int, b: int, c: int) -> Diagram:
    net, size = Net(), (a, b, c)
    sites = list(itertools.product(range(a), range(b), range(c)))
    for site in sites:
        net.node(site, 3, 4)
    ins: list[End] = []
    outs: list[End] = []
    for axis in range(3):
        for site in sites:
            after = tuple(x + (i == axis) for i, x in enumerate(site))
            if site[axis] == 0:
                ins.append((site, "i", axis))
            if after in net.ids:
                net.wire((site, "o", axis), (after, "i", axis))
            else:
                assert after[axis] == size[axis]
                outs.append((site, "o", axis))
    return net.close(ins, outs + [(site, "o", 3) for site in sites])


DOUBLE = """count n
v = Z(1 -> 1)
repeat 1<=j<=n as V: v
link v.out0[j] -> v.in0[2*j] when 2*j<=n
inputs v.in0[j] when j%2=1
outputs v.out0[j] when 2*j>n"""


def double(n: int) -> Diagram:
    net = Net()
    for j in range(1, n + 1):
        net.node(j, 1, 1)
    for even in range(2, n + 1, 2):
        net.wire((even // 2, "o", 0), (even, "i", 0))
    odd = [j for j in range(1, n + 1) if j & 1]
    return net.close([(j, "i", 0) for j in odd], [(j, "o", 0) for j in range(n // 2 + 1, n + 1)])


TRIPLE = """count n
v = Z(1 -> 4); g = X(3 -> 0)
repeat j<n as V: v
repeat j<k<m<n as T: g
repeat j<k<m<n in V: v.out1
repeat i<j<m<n in V: v.out2
repeat i<k<j<n in V: v.out3
link v.out1[j,k,m] -> g.in0[j,k,m]
link v.out2[j,i,m] -> g.in1[i,j,m]
link v.out3[j,i,k] -> g.in2[i,k,j]
inputs v.in0[j]
outputs v.out0[j]"""


def triple(n: int) -> Diagram:
    net = Net()
    gates = list(itertools.combinations(range(n), 3))
    for j in range(n):
        net.node(j, 1, 1 + sum(j in g for g in gates))
    for gate in gates:
        net.node(gate, 3, 0, "X")
    for j in range(n):
        legs = [(slot, g) for slot in range(3) for g in gates if g[slot] == j]
        for i, (slot, gate) in enumerate(legs, 1):
            net.wire((j, "o", i), (gate, "i", slot))
    return net.close([(j, "i", 0) for j in range(n)], [(j, "o", 0) for j in range(n)])


PAIRS = """count n
v = Z(1 -> 3); p = X(2 -> 0)
repeat j<n as V: v
repeat j<k<n as P: p
repeat j<k<n in V: v.out1
repeat i<j in V: v.out2
link v.out1[j,k] -> p.in0[j,k]
link v.out2[j,i] -> p.in1[i,j]
inputs v.in0[j]
outputs v.out0[j]"""


def pairs(n: int) -> Diagram:
    net = Net()
    for j in range(n):
        net.node(j, 1, n)
    for k in range(n):
        for j in range(k):
            net.node((j, k), 2, 0, "X")
            net.wire((j, "o", k - j), ((j, k), "i", 0))
            net.wire((k, "o", n - k + j), ((j, k), "i", 1))
    return net.close([(j, "i", 0) for j in range(n)], [(j, "o", 0) for j in range(n)])


LAYER = """count n >= 1
g = Z(2 -> 2)
repeat r in 2^(n-1) as B: g
inputs g.in0[r], g.in1[r]
outputs g.out0[r], g.out1[r]"""


def layer(n: int) -> Diagram:
    net = Net()
    for r in range(2 ** (n - 1)):
        net.node(r, 2, 2)
    ends = [(r, x) for x in range(2) for r in range(2 ** (n - 1))]
    return net.close([(r, "i", x) for r, x in ends], [(r, "o", x) for r, x in ends])


FFT = """count n >= 1
g = Z(2 -> 2)
repeat l<n, r in 2^(n-1) as B: g
link g.out0[l,r] -> g.in0[l+1, r[l:=0]] when l+1<n and r[l]=0
link g.out0[l,r] -> g.in1[l+1, r[l:=0]] when l+1<n and r[l]=1
link g.out1[l,r] -> g.in0[l+1, r[l:=1]] when l+1<n and r[l]=0
link g.out1[l,r] -> g.in1[l+1, r[l:=1]] when l+1<n and r[l]=1
inputs g.in0[l,r], g.in1[l,r] when l=0
outputs g.out0[l,r], g.out1[l,r] when l+1=n"""


def fft(n: int, reverse: bool = False) -> Diagram:
    """Butterflies on ``2^n`` wires named by position, layer ``l`` joining the positions that
    differ in digit ``l``."""
    net = Net()
    spots = list(itertools.product((0, 1), repeat=n))
    held: dict[tuple[int, ...], End] = {}
    ins: list[End] = []
    for level in range(n):
        for rest in itertools.product((0, 1), repeat=n - 1):
            net.node((level, rest), 2, 2)
        for p in spots:
            gate = (level, p[:level] + p[level + 1 :])
            if level:
                net.wire(held[p], (gate, "i", p[level]))
            else:
                ins.append((gate, "i", p[0]))
            held[p] = (gate, "o", p[level])
    by_last = sorted(spots, key=lambda p: (p[-1], p[-2::-1] if reverse else p[:-1]))
    return net.close(ins, [held[p] for p in by_last])


REVERSED = FFT.replace(
    "outputs g.out0[l,r], g.out1[l,r] when l+1=n",
    "u = Z(1 -> 1); w = Z(1 -> 1)\n"
    "repeat r in 2^(n-1) as U: u; repeat r in 2^(n-1) as W: w\n"
    "link g.out0[l,r] -> u.in0[rev(r)] when l+1=n\n"
    "link g.out1[l,r] -> w.in0[rev(r)] when l+1=n\n"
    "outputs u.out0[r], w.out0[r]",
)


def reversed_fft(n: int) -> Diagram:
    """:func:`fft` with its outputs in bit-reversed order, a spider on each."""
    plain = fft(n, reverse=True)
    net = Net()
    net.diagram = plain
    ends = plain.boundary_outputs
    for i, end in enumerate(ends):
        net.node(i, 1, 1)
        plain.add_wire(end, net.port((i, "i", 0)))
    return net.close([], [(i, "o", 0) for i in range(len(ends))])


MIRROR = """count n
u = Z(1 -> 1); v = Z(1 -> 1)
repeat j<n as U: u
repeat j<n as V: v
link u.out0[j] -> v.in0[n-1-j]
inputs u.in0[j]
outputs v.out0[j]"""


NETWORKS: list[tuple[str, Callable[[int], Diagram], tuple[int, ...]]] = [
    (RING, ring, (0, 1, 2, 3)),
    (DOUBLE, double, (0, 1, 2, 3, 6)),
    (TRIPLE, triple, (0, 1, 2, 3, 4)),
    (PAIRS, pairs, (0, 1, 2, 3, 4)),
    (LAYER, layer, (1, 2, 3)),
    (FFT, fft, (1, 2, 3)),
]


@pytest.mark.parametrize("case", range(len(NETWORKS)))
def test_expansion_is_the_network_written_with_loops(case: int) -> None:
    text, build, sizes = NETWORKS[case]
    family = parse_dsl(text)
    for n in sizes:
        got, want = family.substitute({"n": n}), build(n)
        assert got.family is None and not validate(got).issues
        assert isomorphic(got, want), n


def test_expansion_of_the_tree_with_three_children() -> None:
    family = parse_dsl(TREE)
    for n in range(4):
        assert isomorphic(family.substitute({"n": n, "b": 3}), tree(n)), n
        assert isomorphic(family.substitute({"b": 3}).substitute({"n": n}), tree(n)), n


def test_expansion_of_the_cluster_state() -> None:
    family = parse_dsl(CLUSTER)
    for size in [(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (1, 2, 3), (2, 0, 3)]:
        assert isomorphic(family.substitute(dict(zip("abc", size, strict=True))), cluster(*size))


def test_a_link_reads_its_names_off_either_end() -> None:
    back = parse_dsl(MIRROR.replace("u.out0[j] -> v.in0[n-1-j]", "u.out0[n-1-j] -> v.in0[j]"))
    there = parse_dsl(MIRROR)
    for n in range(4):
        assert isomorphic(back.substitute({"n": n}), there.substitute({"n": n}))
    assert block_text(parse_dsl(block_text(back))) == block_text(back)


def test_expansion_of_the_transform_with_reversed_digits() -> None:
    family = parse_dsl(REVERSED)
    for n in (1, 2, 3):
        got, want = family.substitute({"n": n}), reversed_fft(n)
        want.set_boundary_inputs(fft(n).boundary_inputs)
        assert isomorphic(got, want), n


def test_a_wrong_network_is_not_the_expansion() -> None:
    assert not isomorphic(parse_dsl(FFT).substitute({"n": 3}), fft(3, reverse=True))
    assert not isomorphic(parse_dsl(RING).substitute({"n": 3}), ring(2))


def test_numbers_the_program_excludes_are_refused() -> None:
    with pytest.raises(BangBoxDomainError):
        parse_dsl(LAYER).substitute({"n": 0})
    with pytest.raises(BangBoxDomainError):
        parse_dsl(RING).substitute({"n": -1})
    with pytest.raises(GeneralBoxError):
        parse_dsl(RING).substitute({"n": sp.Symbol("m")})


ACCESSORS: list[Callable[[Diagram], object]] = [
    lambda g: g.nodes,
    lambda g: g.wires,
    lambda g: g.bang_boxes,
    lambda g: g.boundary_inputs,
    lambda g: g.boundary_outputs,
    lambda g: g.discards(),
    lambda g: g.add_node(Z_SPIDER, [], []),
    lambda g: g.remove_node(NodeId(0)),
    lambda g: g.add_wire(
        PortRef(NodeId(0), Direction.INPUT, 0), PortRef(NodeId(0), Direction.INPUT, 1)
    ),
    lambda g: g.set_boundary_inputs([]),
    lambda g: g.set_boundary_outputs([]),
    lambda g: g.add_bang_box(Mult.symbol("n")),
]


@pytest.mark.parametrize("case", range(len(ACCESSORS)))
def test_reading_the_structure_of_a_general_box_raises(case: int) -> None:
    general = parse_dsl(RING)
    with pytest.raises(GeneralBoxError):
        ACCESSORS[case](general)
    assert canonical_key(general) == canonical_key(parse_dsl(RING))


SUPPORTED = {
    "as_written": {"joined", "readings", "written"},
    "bangbox": {"expand_concrete_boxes", "free_mult_symbols", "index_symbols"},
    "blocktext": {"block_text", "source_text"},
    "box_scalars": {"factors", "unmatched"},
    "boundary": {"general_boundary", "mismatch"},
    "cache": {"diagram_key"},
    "certify_decision": {"path_sum_proof"},
    "certificate": {"compare_structure"},
    "columns": {"generalise"},
    "compare": {"canonical_form", "canonical_key", "compare_structure"},
    "cuccaro_cell": {"cell_difference"},
    "constructed": {"shift_sizes"},
    "decide": {
        "decide_equal",
        "decide_general",
        "interface_reason",
        "refute_by_oracle",
        "sample_grid",
    },
    "decision_check": {"claim_check", "least_counts"},
    "defined": {
        "copy_conditions",
        "counts_where",
        "holds_where",
        "needed_conditions",
        "open_conditions",
    },
    "discard_sizes": {"discard_free", "size_restrictions"},
    "family_double": {"doubled"},
    "family_match": {"mirrors"},
    "family_fuse": {"one_spider"},
    "family_moves": {"blocks_of", "tidy"},
    "family_parts": {"as_family", "names_in"},
    "family_split": {"same_places", "unit_pockets"},
    "family_proof": {"general_proof", "plain_proof"},
    "family_steps": {"ends_of"},
    "induction": {"choose_index", "lemma_decision"},
    "kernel": {"as_families", "refl", "uncovered", "unscaled"},
    "lean_fraction": {"same_fraction", "unproved_scalars"},
    "lean_pathsum": {"cuccaro_cells", "export_cuccaro"},
    "match_hypothesis": {"embeddings", "port_embeddings"},
    "match_template": {"resolved_view"},
    "mixed": {"is_pure"},
    "normal_form": {"view_form", "view_key"},
    "printer": {"render_graph"},
    "prove": {"prove", "prove_exhaustive", "prove_exhaustive_general", "prove_general"},
    "radix_window": {"shift_of"},
    "residue_check": {"residue_check"},
    "validate": {"require_one_role", "undoubled", "validate", "validate_or_raise"},
}
"""Per module the functions of one or two diagrams that answer for a general box."""


def _of_diagrams(module: ModuleType) -> dict[str, tuple[Callable[..., object], list[str]]]:
    """The public functions of ``module`` whose required arguments are one or two diagrams."""
    out: dict[str, tuple[Callable[..., object], list[str]]] = {}
    for name, function in vars(module).items():
        if name.startswith("_") or not inspect.isfunction(function):
            continue
        if function.__module__ != module.__name__:
            continue
        needed = [
            p
            for p in inspect.signature(function).parameters.values()
            if p.default is p.empty and p.kind not in (p.VAR_POSITIONAL, p.VAR_KEYWORD)
        ]
        if len(needed) in (1, 2) and all(str(p.annotation) == "Diagram" for p in needed):
            out[name] = (function, [p.name for p in needed])
    return out


def test_every_other_function_of_diagrams_raises_on_a_general_box() -> None:
    answered: dict[str, set[str]] = {}
    called = 0
    for info in pkgutil.walk_packages(archytaszx.__path__, "archytaszx."):
        if ".lean" == info.name[10:15] or info.name.endswith("__main__"):
            continue
        module = importlib.import_module(info.name)
        for name, (function, needed) in _of_diagrams(module).items():
            for i in range(len(needed)):
                sides = [parse_dsl(CHAIN if k == i else CLOSED) for k in range(len(needed))]
                called += 1
                with contextlib.suppress(Exception):
                    function(**dict(zip(needed, sides, strict=True)))
                    answered.setdefault(info.name.rpartition(".")[2], set()).add(name)
    assert called > 100
    assert answered == SUPPORTED


@pytest.mark.parametrize("swap", [False, True])
def test_the_oracle_refutes_general_boxes_only_where_they_differ(swap: bool) -> None:
    for text, differs in ((CLOSED, False), (OTHER, True)):
        pair = [parse_dsl(CHAIN), parse_dsl(text)]
        found = refute_by_oracle(*(reversed(pair) if swap else pair))
        assert found.evaluated and (found.counterexample is not None) == differs


def test_the_value_check_of_a_claim_reads_general_boxes() -> None:
    for text, status in ((CLOSED, "pass"), (OTHER, "mismatch")):
        assert claim_check(parse_dsl(CHAIN), parse_dsl(text)).status == status


def _distinct(a: str, b: str) -> None:
    x, y = parse_dsl(a), parse_dsl(b)
    assert canonical_key(x) != canonical_key(y)
    assert canonical_form(x) != canonical_form(y)
    assert diagram_key(x) != diagram_key(y)
    assert not compare_structure(x, y).identical
    with pytest.raises(GeneralBoxError):
        isomorphic(x, y)
    assert isomorphic(x, parse_dsl(a)) and compare_structure(x, parse_dsl(a)).identical
    assert diagram_key(x) == diagram_key(parse_dsl(a))


def test_a_link_rule_alone_separates_two_diagrams() -> None:
    _distinct(MIRROR, MIRROR.replace("[n-1-j]", "[j]"))


def test_a_guard_alone_separates_two_diagrams() -> None:
    split = """count n
v = Z(1 -> 1)
repeat j<n as V: v
inputs v.in0[j]
outputs v.out0[j] when j<1
outputs v.out0[j] when j>=1"""
    _distinct(split, split.replace("j<1", "j<2").replace("j>=1", "j>=2"))
    _distinct(LAYER, LAYER.replace("n >= 1", "n >= 2"))


def test_a_phase_or_scalar_separates_two_diagrams() -> None:
    plain = MIRROR.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: j*k/d}")
    _distinct(plain, plain.replace("j*k", "2*j*k"))
    _distinct(MIRROR + "\nscalar 2", MIRROR + "\nscalar 3")


@pytest.mark.parametrize("text", [CHAIN, RING, TREE, CLUSTER, DOUBLE, TRIPLE, PAIRS, FFT, REVERSED])
def test_text_copy_and_pickle_keep_the_diagram(text: str) -> None:
    general = parse_dsl(text)
    assert isinstance(general, GeneralDiagram) and not validate(general).issues
    said = general_text(general)
    assert block_text(parse_dsl(said)) == said == block_text(general)
    assert source_text(general) == text
    for same in (parse_dsl(said), general.copy(), pickle.loads(pickle.dumps(general))):
        assert canonical_key(same) == canonical_key(general)
        assert compare_structure(same, general).identical
    assert canonical_key(copy.copy(general)) == canonical_key(general)
    assert said in render_graph(general)


def test_a_copy_does_not_share_its_scalar() -> None:
    general = parse_dsl(RING)
    other = general.copy()
    other.multiply_scalar(Scalar.rational(2))
    assert general.scalar == Scalar.one() and canonical_key(other) != canonical_key(general)


@pytest.mark.parametrize(
    ("text", "said"),
    [
        (CHAIN.replace("\nlink h.out0 -> t.in0 when n=0", ""), r"h\.out0: no partner at n = 0"),
        (RING.replace("v.out1[j]", "v.out1[j] when j>=1"), r"v\.out1\[0\]: no partner at n = 1"),
        (RING.replace("v.in0[0]", "v.in0[1]"), r"v\.in0\[1\]: an end outside its range at n = 1"),
        (MIRROR.replace("[n-1-j]", "[0]"), r"v\.in0\[0\]: .* at n = 2"),
        (PAIRS.replace("p.in1[i,j]", "p.in1[j,i]"), r"p\.in1"),
        (FFT.replace("g.in0[l+1, r[l:=1]]", "g.in0[l+1, r[l:=0]]"), r"g\.in"),
        (TREE.replace("l+1=n", "l=n"), r"v\.out0\[0, \[\], 0\]|v\.out0"),
        (DOUBLE.replace("j%2=1", "j%2=0"), r"v\.in0"),
    ],
)
def test_a_port_without_one_partner_is_named_with_the_smallest_count(text: str, said: str) -> None:
    with pytest.raises(ParseError, match=said):
        parse_dsl(text)


def test_the_step_limit_refuses_the_text() -> None:
    held = STEP_LIMIT.set(50)
    try:
        with pytest.raises(ParseError, match="not shown"):
            parse_dsl(FFT)
    finally:
        STEP_LIMIT.reset(held)
    assert parse_dsl(FFT).family is not None


def test_phases_read_the_index_a_digit_and_a_digit_sum() -> None:
    text = """count n
v = Z(1 -> 1) phase{{k: {phase}}}
repeat w in 2^n as V: v
inputs v.in0[w]
outputs v.out0[w]"""
    sums: list[tuple[str, Callable[[tuple[int, ...]], float]]] = [
        ("val(w)*k/8", lambda w: sum(b << (len(w) - 1 - i) for i, b in enumerate(w)) / 8),
        ("w[0]*k/3", lambda w: w[0] / 3 if w else 0),
    ]
    for phase, want in sums:
        got = parse_dsl(text.format(phase=phase)).substitute({"n": 2, "d": 2})
        words = itertools.product((0, 1), repeat=2)
        for (_, node), w in zip(sorted(got.nodes.items()), words, strict=True):
            assert node.phase is not None
            turns = float(node.phase.get(1).to_sympy_turns())
            assert math.isclose(turns % 1, want(w) % 1), (phase, w)
    ladder = MIRROR.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: j*k/5}")
    got = parse_dsl(ladder).substitute({"n": 3, "d": 2})
    phases = [node.phase for _, node in sorted(got.nodes.items())]
    ladder_turns = [0 if p is None else p.get(1).to_sympy_turns() for p in phases]
    assert ladder_turns[3:] == [0, sp.Rational(1, 5), sp.Rational(2, 5)]


def test_a_phase_undefined_at_a_copy_is_refused() -> None:
    text = MIRROR.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: k/j}")
    general = parse_dsl(text)
    assert not general.substitute({"n": 0}).nodes
    with pytest.raises(BangBoxDomainError, match="phase of v has no value at j = 0"):
        general.substitute({"n": 2})


CLOSED = "h = Z(0 -> 1); t = Z(1 -> 0); h -> t"
OTHER = CHAIN.replace("t = Z(1 -> 0)", "t = X(1 -> 0)")


def test_decide_proves_a_chain_of_any_length() -> None:
    chain, closed, other = (parse_dsl(t) for t in (CHAIN, CLOSED, OTHER))
    for a, b in ((chain, closed), (closed, chain)):
        found = decide_equal(a, b)
        assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
        assert "rintro b ()" not in kernel.lean(found.proof)
    assert decide_equal(other, closed).verdict is not EqualityVerdict.EQUAL


def test_decide_with_symbolic_counts_is_unknown(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(family_proof, "MATCHING", False)
    chain, closed = parse_dsl(CHAIN), parse_dsl(CLOSED)
    for a, b in ((chain, closed), (closed, chain)):
        for restrict in (None, "n >= 2", "d = 2"):
            found = decide_equal(a, b, restrict=restrict)
            assert found.verdict is EqualityVerdict.UNKNOWN
            assert found.proof is None and "symbolic n" in found.reason


def test_a_general_box_equals_itself_up_to_index_names() -> None:
    for text, old, new in [
        (MIRROR, "repeat j<n as U", "repeat i<n as U"),
        (TREE, "repeat l<n, w in b^l", "repeat m<n, r in b^m"),
        (FFT, "inputs g.in0[l,r], g.in1[l,r] when l=0", "inputs g.in0[m,s], g.in1[m,s] when m=0"),
    ]:
        a, b = parse_dsl(text), parse_dsl(text.replace(old, new))
        assert text != text.replace(old, new) and canonical_key(a) == canonical_key(b)
        found = decide_equal(a, b)
        assert found.verdict is EqualityVerdict.EQUAL and isinstance(found.proof, kernel.Theorem)
        kernel.check(found.proof)
        assert "theorem main " in kernel.lean(found.proof)
    with pytest.raises(kernel.KernelError):
        kernel.relabel(parse_dsl(MIRROR), parse_dsl(MIRROR.replace("[n-1-j]", "[j]")))


def test_a_small_count_refutes_a_general_box() -> None:
    chain, other = parse_dsl(CHAIN), parse_dsl(OTHER)
    found = decide_equal(chain, other)
    assert found.verdict is EqualityVerdict.UNEQUAL and found.counterexample is not None
    assert found.counterexample["n"] == 0
    found = decide_equal(chain, other, restrict="n >= 2")
    assert found.verdict is EqualityVerdict.UNEQUAL and found.counterexample is not None
    assert found.counterexample["n"] >= 2
    mirror = parse_dsl(MIRROR.replace("[n-1-j]", "[j]"))
    found = decide_equal(parse_dsl(MIRROR), mirror)
    assert found.verdict is EqualityVerdict.UNEQUAL and found.counterexample is not None
    assert found.counterexample["n"] == 2


def test_decide_at_numbers_uses_the_expansion() -> None:
    chain, closed, other = parse_dsl(CHAIN), parse_dsl(CLOSED), parse_dsl(OTHER)
    for n in (0, 1, 3):
        found = decide_equal(chain, closed, restrict=f"n = {n}")
        assert found.verdict is EqualityVerdict.EQUAL and found.proof is not None
        kernel.check(found.proof)
        at = chain.substitute({"n": n})
        assert decide_equal(at, closed).verdict is EqualityVerdict.EQUAL
        found = decide_equal(chain, other, restrict=f"n = {n}")
        assert found.verdict is EqualityVerdict.UNEQUAL
        assert found.counterexample_original is not None
        assert found.counterexample_original["n"] == n


def test_prove_at_numbers_and_not_for_symbols() -> None:
    chain, closed = parse_dsl(CHAIN), parse_dsl(CLOSED)
    for search in (prove, prove_exhaustive):
        found = search(chain, closed)
        assert found.status is ProofStatus.NOT_FOUND and "symbolic n" in found.reason
        assert found.certificate is None
        assert search(chain, closed, restrict="n = 1").status is ProofStatus.PROVED
    assert prove(chain, parse_dsl(OTHER), restrict="n = 1").status is ProofStatus.REFUTED


def test_certificates_and_induction_refuse_a_general_box() -> None:
    chain = parse_dsl(CHAIN)
    with pytest.raises(CertificateError, match="general boxes"):
        certify(chain, [])
    with pytest.raises(InductionError, match="general boxes"):
        prove_by_induction(chain, parse_dsl(CLOSED), index="n")


def _said(session: Session, line: str) -> str:
    return format_outcome(run(session, line))


REFUSED = [
    "normalize",
    "saturate",
    "match",
    "double",
    "purify",
    "translate",
    "certificate",
    "certificate kernel",
    "certificate lean",
]


@pytest.mark.parametrize("line", REFUSED)
def test_commands_refuse_a_general_box_in_words(line: str) -> None:
    session = Session()
    _said(session, f"define @closed = {CLOSED}")
    _said(session, "load " + CHAIN.replace("\n", "; "))
    said = _said(session, line)
    assert said.startswith("error") and "general boxes" in said


def test_certificate_of_an_unknown_decision_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(family_proof, "MATCHING", False)
    session = Session()
    _said(session, f"define @closed = {CLOSED}")
    _said(session, "load " + CHAIN.replace("\n", "; "))
    assert _said(session, "decide against @closed").startswith("decide: unknown")
    for line in ("certificate", "certificate kernel", "certificate lean"):
        said = _said(session, line)
        assert said.startswith("error") and "general boxes" in said


def test_induct_over_a_count_of_general_boxes() -> None:
    session = Session()
    phase, turned = "phase{k: a*k/d}", "phase{k: -a*k/d}"
    _said(session, f"define @closed = {CLOSED}")
    _said(session, "load " + CHAIN.replace("\n", "; "))
    assert "z is no count of a general box (n)" in _said(session, "induct on z against @closed")
    assert "takes no for clause" in _said(session, "induct on n against @closed for n = 2")
    assert _said(session, "induct on n against @closed").startswith("induct: proved over n")
    pair = "count n; s = Z(1 -> 1); t = Z(1 -> 1); q = Z(1 -> 1); v = Z(1 -> 1) " + phase
    pair += "; w = Z(1 -> 1) " + turned + "; repeat j<n as V: v; repeat j<n as W: w"
    for x, ends in (("v", ("s", "q")), ("w", ("q", "t"))):
        pair += f"; link {x}.out0[j] -> {x}.in0[j+1] when j+1<n"
        pair += f"; link {ends[0]}.out0 -> {x}.in0[0] when n>=1"
        pair += f"; link {x}.out0[n-1] -> {ends[1]}.in0 when n>=1"
        pair += f"; link {ends[0]}.out0 -> {ends[1]}.in0 when n=0"
    pair += "; inputs s.in0; outputs t.out0"
    wire = "s = Z(1 -> 1); inputs s.in0; outputs s.out0"
    _said(session, "load " + pair)
    assert _said(session, f"induct on n against {wire}").startswith("induct: proved over n")
    assert "every step proved" in _said(session, "certificate lean")
    _said(session, "load " + pair.replace("-a*k", "-2*a*k"))
    assert "unequal" in _said(session, f"induct on n against {wire}")


def test_commands_at_a_written_and_at_a_given_count() -> None:
    session = Session()
    _said(session, f"define @closed = {CLOSED}")
    _said(session, "load " + CHAIN.replace("\n", "; "))
    assert _said(session, "decide against @closed for n = 3").startswith("decide: equal for n = 3")
    assert "kernel: theorem" in _said(session, "certificate kernel")
    assert "every step proved" in _said(session, "certificate lean")
    assert "no mismatch" in _said(session, "check n=2 against @closed")
    _said(session, "load " + CHAIN.replace("count n", "count n = 2").replace("\n", "; "))
    assert _said(session, "decide against @closed").startswith("decide: equal as written (n = 2)")
    _said(session, "load " + OTHER.replace("\n", "; "))
    assert _said(session, "check n=2 against @closed").startswith("check: mismatch")
    assert "kernel: refutation" in _said(session, "certificate kernel")


def test_the_drawing_shows_each_node_once_with_its_range() -> None:
    drawn = zxdraw.draw(zxdraw.View(parse_dsl(TREE)), "ascii")
    assert "l<n, w in b^l" in drawn and "x<b" in drawn
    assert "link v.out0[l, w, x] -> v.in0[l+1, w++x]" in drawn


def test_a_word_index_takes_its_length_from_the_term_before_it() -> None:
    head = "count n, b >= 1\nv = Z(1 -> 1)\nrepeat l<n, w in b^l as V: v\nrepeat x<b in V: v.out0\n"
    head += "link v.out0[l,w,x] -> v.in0[l+1,w++x] when l+1<n\n%s\n%s"
    first, last = "inputs v.in0[l,w] when l=0", "outputs v.out0[l,w,x] when l=n-1"
    whole = parse_dsl(head % (first, last))
    for i in (first, "inputs v.in0[0,w]", 'inputs v.in0[0,""] when n>=1'):
        d = parse_dsl(head % (i, "outputs v.out0[n-1,w,x]"))
        for n, b in ((0, 2), (1, 2), (3, 2), (2, 1)):
            at = {"n": n, "b": b}
            assert diagram_key(d.substitute(at)) == diagram_key(whole.substitute(at))
    for i, said in (
        ("inputs v.in0[l+1,w] when l=0", "the range of w needs l"),
        ('inputs v.in0[0,""]', "an end outside its range at b = 1, n = 0"),
        ("inputs v.in0[w,w]", "the index w is a word"),
    ):
        with pytest.raises(ParseError, match=said):
            parse_dsl(head % (i, "outputs v.out0[n-1,w,x]"))


def test_plain_programs_stay_plain() -> None:
    old = "count n; v = Z(1 -> 1); repeat n as V: v; inputs v.in0; outputs v.out0"
    assert parse_dsl(old).family is None
    assert len(parse_dsl(old).bang_boxes) == 1


def test_a_name_of_the_program_is_never_taken_for_an_index_or_a_digit() -> None:
    layer = (
        "count n\nv = Z(1 -> 1) phase{k: %s}\nrepeat w in 2^n as V: v\n"
        "inputs v.in0[w]\noutputs v.out0[w]"
    )
    for name in ("digits_0", "digits__0", "digits_1"):
        same = parse_dsl(layer % f"{name}*val(w)*k/d")
        other = parse_dsl(layer % "val(w)*val(w)*k/d")
        renamed = parse_dsl(layer % "x*val(w)*k/d")
        assert isinstance(same, GeneralDiagram)
        assert canonical_key(parse_dsl(general_text(same))) == canonical_key(same)
        assert decide_equal(same, other, restrict="n = 2").verdict is not EqualityVerdict.EQUAL
        assert isomorphic(same.substitute({"n": 2, name: 3}), renamed.substitute({"n": 2, "x": 3}))
    sites = (
        "count n\nv = Z(1 -> 1) phase{k: %s*k/d}; u = Z(1 -> 1)\nrepeat n as V: v\n"
        "repeat i<n as U: u\nlink v.out0[a] -> u.in0[a]\ninputs v.in0[a]\noutputs u.out0[a]"
    )
    free, indexed = (sites % "j", (sites % "j").replace("repeat n", "repeat j<n"))
    a, b = parse_dsl(free), parse_dsl(indexed)
    assert decide_equal(a, b, restrict="n = 2").verdict is not EqualityVerdict.EQUAL
    assert isomorphic(
        a.substitute({"n": 2, "j": 1}), parse_dsl(sites % "x").substitute({"n": 2, "x": 1})
    )
    assert isinstance(b, GeneralDiagram)
    assert canonical_key(b.substitute({"j": 1})) == canonical_key(b)
    with pytest.raises(GeneralBoxError, match="name of an index"):
        parse_dsl(indexed.replace("j*k/d", "j*x*k/d")).substitute({"x": Mult.symbol("j")})


_TWO_READERS = """count n >= 2
v = Z(1 -> 1) phase{{k: {v}*k/d}}; w = Z(1 -> 1) phase{{k: {w}*k/d}}
repeat {a} in 2^n as V: v
repeat {b} in 3^n as W: w
inputs v.in0[{a}]
outputs v.out0[{a}]
inputs w.in0[{b}]
outputs w.out0[{b}]"""


def _two_readers(a: str, b: str, v: int = 0, w: int = 0) -> str:
    """Key of two boxes over words, the phase of each reading one digit of its own index."""
    text = _TWO_READERS.format(a=a, b=b, v=f"{a}[{v}]", w=f"{b}[{w}]")
    return canonical_key(parse_dsl(text))


@pytest.mark.parametrize(
    "names", [("i", "j"), ("j", "i"), ("index_1", "index_0"), ("read_1", "read_0"), ("w", "v")]
)
def test_key_of_two_boxes_ignores_index_names(names: tuple[str, str]) -> None:
    assert _two_readers(*names) == _two_readers("j", "j")


@pytest.mark.parametrize("digits", [(0, 1), (1, 0), (1, 1)])
def test_key_of_two_boxes_tells_digits_apart(digits: tuple[int, int]) -> None:
    assert _two_readers("j", "j", *digits) != _two_readers("j", "j")
    assert _two_readers("i", "j", *digits) == _two_readers("j", "j", *digits)


def _counted(count: str, index: str, start: str = "") -> str:
    """Key of a row of wires with one box, its count and its index named."""
    return canonical_key(
        parse_dsl(
            f"""count {count} >= 1
v = Z(1 -> 1) phase{{k: {index}*k/d}}
repeat {start}{index}<{count} as B: v
inputs v.in0[{index}]
outputs v.out0[{index}]"""
        )
    )


def test_key_keeps_counts_apart_from_made_index_names() -> None:
    assert _counted("index_0", "i") == _counted("index_0", "index_1")
    assert _counted("index_0", "i") != _counted("n", "i")
    assert _counted("index_0", "i") != _counted("index_0", "i", "1<=")


def test_a_size_and_a_discard_in_one_export() -> None:
    """The diagrams without a discard have no nodes, so no size."""
    row = """count n
v = Z(1 -> 2, 2); g = G(1 -> 0, 2)
repeat j<n as V: v,g
link v.out1[j] -> g.in0[j]
inputs v.in0[j]
outputs v.out0[j]"""
    pair = parse_dsl(row), parse_dsl(row.replace("[j]", "[i]").replace("j<n", "i<n"))
    proof = decide_equal(*pair).proof
    assert isinstance(proof, kernel.Theorem)
    source = kernel.lean(proof)
    first, second = (
        source.split("theorem main ")[1],
        source.split("theorem main_without_discard ")[1],
    )
    assert first.startswith("(p_n p_d : ℕ)")
    assert "p_d" not in second.split(":=")[0]


def test_the_order_of_the_boundary_lines_does_not_matter() -> None:
    row = "dim d\ncount n\nv = Z(1 -> 1, d) phase{k: %s}\nrepeat j<n as V: v\n"
    ends = ("inputs v.in0[j]", "outputs v.out0[j]")
    first = parse_dsl(row % "2*k/d" + "\n".join(ends))
    second = parse_dsl(row % "2*k/d" + "\n".join(reversed(ends)))
    assert decide_equal(first, second).verdict is EqualityVerdict.EQUAL
    assert decide_equal(first, parse_dsl(row % "2*k/d" + ends[1])).verdict is EqualityVerdict.EQUAL
    other = parse_dsl(row % "k/d" + "\n".join(reversed(ends)))
    assert decide_equal(first, other).verdict is EqualityVerdict.UNEQUAL


def test_listed_phases_that_add_up_to_a_turn_are_exported() -> None:
    row = """count n
v = Z(1 -> 1, 3) phase{1: %s}; w = Z(1 -> 1, 3) phase{1: %s}
repeat j<n as V: v,w
link v.out0[j] -> w.in0[j]
inputs v.in0[j]
outputs w.out0[j]"""
    one = """count n
v = Z(1 -> 1, 3) phase{1: %s}
repeat j<n as V: v
inputs v.in0[j]
outputs v.out0[j]"""
    for part, total, whole in (("2/3", "1/3", True), ("1/3", "2/3", False)):
        proof = decide_equal(parse_dsl(row % (part, part)), parse_dsl(one % total)).proof
        assert isinstance(proof, kernel.Theorem)
        assert ("NK.kind_mul_turns" in kernel.lean(proof)) is whole


def test_a_copy_scalar_without_a_value_at_some_index_names_it() -> None:
    row = "count n\nv = Z(1 -> 1)\nrepeat j<n as V: v\ninputs v.in0[j]\noutputs v.out0[j]\n"
    a, b = (parse_dsl(row + f"copy scalar V: {x}") for x in ("1/j", "2/j"))
    found = decide_equal(a, a.copy())
    assert found.claims_equal
    assert found.reason.endswith("holds where the scalars are defined: j != 0")
    assert not decide_equal(a, b).claims_equal
