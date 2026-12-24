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

"""The randomised residue check: its tensors against the dense contraction, its copy layout
against the engine's expansion, and wrong pairs with many legs."""

from __future__ import annotations

import cmath
import math
import random
from collections.abc import Callable
from fractions import Fraction
from itertools import pairwise
from typing import Any, cast

import numpy as np
import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult, free_mult_symbols, index_symbols
from archytaszx.diagram.generators import (
    DIM_BINDER,
    DIM_SPLITTER,
    DISCARD,
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
)
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.mixed import double
from archytaszx.repl import commands
from archytaszx.semantics import residue_check as module
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.residue_check import residue_check
from benchmarks import stages, subject


def _out(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.OUTPUT, index)


def _in(node: NodeId, index: int = 0) -> PortRef:
    return PortRef(node, Direction.INPUT, index)


def _weights(dim: int, values: Any) -> PhaseVector:
    return PhaseVector(Dim(dim), weights={k: Scalar(sp.sympify(v)) for k, v in values.items()})


def _turns(dim: int, values: Any) -> PhaseVector:
    return PhaseVector(Dim(dim), {k: Phase.turns(sp.Rational(v)) for k, v in values.items()})


def _dense(diagram: Diagram, values: Any = None) -> Any:
    """The tensor of ``diagram`` from the check's own factors, axes outputs then inputs."""
    return _net_dense(module._joined(module._Layout(diagram, values or {}, 1000).net))


def _net_dense(net: Any) -> Any:
    factors = module._Factors(net, module._Floats(), 1 << 16)
    legs = [net.find(v) for v in (*net.outs, *net.ins)]
    names = {v: i for i, v in enumerate(sorted(factors.live))}
    operands: list[Any] = [np.ones(()), []]
    out: list[int] = []
    for v in factors.live:
        operands += [np.ones(factors.dims[v]), [names[v]]]
    for variables, array in factors.items:
        operands += [array.astype(complex), [names[v] for v in variables]]
    for i, v in enumerate(legs):
        operands += [np.eye(factors.dims[v]), [names[v], len(names) + i]]
        out.append(len(names) + i)
    return np.einsum(*operands, out, optimize="greedy") * complex(cast(Any, factors.scalar))


def _random_diagram(rng: random.Random) -> Diagram:
    """Up to six random nodes on wires of dimensions 2, 3, 4 and 6, wired at random."""
    diagram = Diagram()
    for _ in range(rng.randint(2, 6)):
        d = rng.choice([2, 3, 4])
        kind = rng.randrange(8)
        if kind < 4:
            legs = [Dim(d)] * rng.randint(0, 2), [Dim(d)] * rng.randint(0, 2)
            phase = rng.choice(
                [
                    PhaseVector(Dim(d)),
                    _turns(d, {k: Fraction(rng.randrange(12), 12) for k in range(1, d)}),
                    _weights(d, {k: rng.choice(["1/2", "sqrt(2)", "I", "3"]) for k in range(1, d)}),
                ]
            )
            diagram.add_node(rng.choice([Z_SPIDER, X_SPIDER]), *legs, phase)
        elif kind == 4:
            diagram.add_node(W_NODE, [Dim(d)], [Dim(d)] * rng.randint(0, 3))
        elif kind == 5:
            diagram.add_node(DIM_BINDER, [Dim(2), Dim(2)], [Dim(4)])
        elif kind == 6:
            diagram.add_node(DIM_SPLITTER, [Dim(6)], [Dim(2), Dim(3)])
        else:
            box = rng.choice([FOURIER_BOX, TRIANGLE, TRIANGLE_INVERSE])
            diagram.add_node(box, [Dim(d)], [Dim(d)])
    outs = [_out(n, i) for n, x in diagram.nodes.items() for i in range(len(x.outputs))]
    ins = [_in(n, i) for n, x in diagram.nodes.items() for i in range(len(x.inputs))]
    rng.shuffle(outs)
    rng.shuffle(ins)
    for ref in list(outs):
        dim = diagram.nodes[ref.node_id].outputs[ref.index].dim
        partner = next(
            (r for r in ins if diagram.nodes[r.node_id].inputs[r.index].dim == dim), None
        )
        if partner is not None and rng.random() < 0.6:
            diagram.add_wire(ref, partner)
            outs.remove(ref)
            ins.remove(partner)
    diagram.set_boundary_outputs(outs)
    diagram.set_boundary_inputs(ins)
    diagram.set_scalar(Scalar(sp.sqrt(rng.choice([2, 3, 6])) / 5))
    return diagram


@pytest.mark.parametrize("seed", range(60))
def test_tensors_match_the_dense_contraction(seed: int) -> None:
    diagram = _random_diagram(random.Random(seed))
    if len(diagram.boundary_outputs) + len(diagram.boundary_inputs) > 9:
        return
    expected = contract(diagram).tensor
    assert np.allclose(_dense(diagram), expected)
    assert residue_check(diagram, diagram.copy(), seed=seed).status == "pass"


@pytest.mark.parametrize("q", [2, 3, 5, 7, 11, 13, 6, 45, 1001])
def test_square_root_is_the_positive_one(q: int) -> None:
    """sqrt(q) written as a cosine sum has the residue of sqrt(q)."""
    sizes = module._Sizes()
    module._number(sizes, sp.sqrt(q), {}, False)
    ring = module._Residues(sizes, random.Random(q))
    root = module._number(ring, sp.sqrt(q), {}, False)
    assert root * root % ring.p == q
    floats: Any = 1.0
    residue = 1
    for prime in (p for p, e in sp.factorint(q).items() if e % 2):
        terms = [Fraction(1, 8), Fraction(-1, 8)] if prime == 2 else []
        for a in range(prime):
            terms += [] if prime == 2 else [Fraction(a * a, prime)]
        factor = sum(cmath.exp(2j * math.pi * float(t)) for t in terms)
        value = sum(ring.turn({(): t}, False) for t in terms)
        if prime % 4 == 3:
            factor, value = factor / 1j, value * ring.turn({(): Fraction(-1, 4)}, False)
        floats, residue = floats * factor, residue * value % ring.p
    square = math.isqrt(q // math.prod(p for p, e in sp.factorint(q).items() if e % 2))
    assert abs(floats * square - math.sqrt(q)) < 1e-9
    assert residue * square % ring.p == root


@pytest.mark.parametrize(
    "text",
    [
        "sqrt(2 + sqrt(2))",
        "sqrt(2 - sqrt(2))/3",
        "sqrt(1/2 + sqrt(2)/4)",
        "sqrt(-1/2 + sqrt(2)/4)",
        "(3/2 + sqrt(5)/2)**(-1/2)",
        "sqrt(1/2 + sqrt(2)*cos(pi/4)/8)",
        "(-1)**(1/3)*sqrt(-6)",
        "sqrt(1/2 + 2**(-10/2 - 1)*cos(pi/4)*sqrt(2))",
        "sqrt(1000003)/7",
        "sqrt(1/2 + 2**(-129))",
    ],
)
def test_roots_of_real_numbers(text: str) -> None:
    """The square has the residue of the number under the root, and the float value agrees."""
    expr = sp.sympify(text)
    sizes = module._Sizes()
    module._number(sizes, expr, {}, False)
    module._number(sizes, sp.expand(expr**2), {}, False)
    ring = module._Residues(sizes, random.Random(1))
    root = module._number(ring, expr, {}, False)
    assert root * root % ring.p == module._number(ring, sp.expand(expr**2), {}, False)
    assert abs(complex(module._number(module._Floats(), expr, {}, False)) - complex(expr)) < 1e-9


def _identities(diagram: Diagram, first: PortRef, dim: int, count: int) -> Diagram:
    """``diagram`` beside ``count`` identity wires, output ``first`` in front."""
    wires = [diagram.add_node(Z_SPIDER, [Dim(dim)], [Dim(dim)]) for _ in range(count)]
    diagram.set_boundary_outputs([first, *(_out(w) for w in wires)])
    diagram.set_boundary_inputs([_in(w) for w in wires])
    return diagram


def _digit_marginal(count: int) -> Diagram:
    """The two digits of a dimension-4 state of weights 1, 2, 2, 1 multiplied together, beside
    ``count`` wires."""
    d = Diagram()
    state = d.add_node(Z_SPIDER, [], [Dim(4)], _weights(4, {1: 2, 2: 2}))
    split = d.add_node(DIM_SPLITTER, [Dim(4)], [Dim(2), Dim(2)])
    both = d.add_node(Z_SPIDER, [Dim(2)] * 2, [Dim(2)])
    d.add_wire(_out(state), _in(split))
    d.add_wire(_out(split, 0), _in(both, 0))
    d.add_wire(_out(split, 1), _in(both, 1))
    return _identities(d, _out(both), 2, count)


def _qubit_state(weight: Any, count: int) -> Diagram:
    d = Diagram()
    state = d.add_node(Z_SPIDER, [], [Dim(2)], _weights(2, {1: weight}))
    return _identities(d, _out(state), 2, count)


@pytest.mark.parametrize("count", [10, 25, 100, 200])
def test_wrong_digit_weights_with_many_legs(count: int) -> None:
    assert residue_check(_digit_marginal(count), _qubit_state(1, count)).status == "pass"
    wrong = residue_check(_digit_marginal(count), _qubit_state(2, count))
    assert wrong.status == "mismatch"
    assert wrong.legs == 2 * count + 1


def _fourier_digit(turn: Any, count: int) -> Diagram:
    """Three qubits read as one dimension-8 value, Fourier transformed, the lowest output digit
    under the phase ``turn``, beside ``count`` wires."""
    d = Diagram()
    low = d.add_node(DIM_BINDER, [Dim(2), Dim(2)], [Dim(4)])
    whole = d.add_node(DIM_BINDER, [Dim(4), Dim(2)], [Dim(8)])
    fourier = d.add_node(FOURIER_BOX, [Dim(8)], [Dim(8)])
    split = d.add_node(DIM_SPLITTER, [Dim(8)], [Dim(4), Dim(2)])
    summed = d.add_node(Z_SPIDER, [Dim(4)], [])
    digit = d.add_node(Z_SPIDER, [Dim(2)], [], _turns(2, {1: turn}))
    d.add_wire(_out(low), _in(whole, 0))
    d.add_wire(_out(whole), _in(fourier))
    d.add_wire(_out(fourier), _in(split))
    d.add_wire(_out(split, 0), _in(summed))
    d.add_wire(_out(split, 1), _in(digit))
    wires = [d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)]) for _ in range(count)]
    d.set_boundary_outputs([_out(w) for w in wires])
    d.set_boundary_inputs([_in(low, 0), _in(low, 1), _in(whole, 1), *(_in(w) for w in wires)])
    return d


@pytest.mark.parametrize("count", [9, 40, 100])
def test_wrong_digit_phase_with_many_legs(count: int) -> None:
    left = _fourier_digit("1/3", count)
    assert residue_check(left, _fourier_digit("1/3", count)).status == "pass"
    assert residue_check(left, _fourier_digit("1/4", count)).status == "mismatch"


def _all_ones_weight(count: int, weight: Any) -> Diagram:
    """``count`` qubit wires, the all-ones value multiplied by ``1 + weight``."""
    d = Diagram()
    hub = d.add_node(Z_SPIDER, [Dim(2)] * count, [], _weights(2, {1: weight}))
    wires = [d.add_node(Z_SPIDER, [Dim(2)], [Dim(2), Dim(2)]) for _ in range(count)]
    for i, w in enumerate(wires):
        step = d.add_node(TRIANGLE, [Dim(2)], [Dim(2)])
        d.add_wire(_out(w, 1), _in(step))
        d.add_wire(_out(step), _in(hub, i))
    d.set_boundary_outputs([_out(w, 0) for w in wires])
    d.set_boundary_inputs([_in(w) for w in wires])
    return d


def _wires(count: int) -> Diagram:
    d = Diagram()
    wires = [d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)]) for _ in range(count)]
    d.set_boundary_outputs([_out(w) for w in wires])
    d.set_boundary_inputs([_in(w) for w in wires])
    return d


@pytest.mark.parametrize("count", [3, 50, 100, 400])
def test_multi_controlled_z_is_not_the_identity(count: int) -> None:
    """A pair differing in one entry of 4 ** count."""
    sign = _all_ones_weight(count, -2)
    assert residue_check(sign, _wires(count)).status == "mismatch"
    assert residue_check(_all_ones_weight(count, 0), _wires(count)).status == "pass"


def test_free_phases() -> None:
    """A phase of a third of a free angle against its thirds added up, and against the angle."""
    third = Phase.symbol("alpha").to_sympy_turns() / 3

    def state(*phases: Any) -> Diagram:
        d = Diagram()
        nodes = [
            d.add_node(
                Z_SPIDER,
                [Dim(2)] if i else [],
                [Dim(2)],
                PhaseVector(Dim(2), {1: Phase(p)}),
            )
            for i, p in enumerate(phases)
        ]
        for a, b in pairwise(nodes):
            d.add_wire(_out(a), _in(b))
        d.set_boundary_outputs([_out(nodes[-1])])
        return d

    assert residue_check(state(third, third, third), state(3 * third)).status == "pass"
    assert residue_check(state(third, third), state(3 * third)).status == "mismatch"


def test_an_integer_symbol_needs_a_value() -> None:
    """A phase of an integer number of turns is trivial for integers only."""
    count = sp.Symbol("k", integer=True, nonnegative=True)

    def state(phase: Any) -> Diagram:
        d = Diagram()
        node = d.add_node(Z_SPIDER, [], [Dim(2)], PhaseVector(Dim(2), {1: phase}))
        d.set_boundary_outputs([_out(node)])
        return d

    left, right = state(Phase(count / 3)), state(Phase(4 * count / 3))
    assert residue_check(left, right).status == "not run"
    assert residue_check(left, right, {"k": 5}).status == "pass"
    assert residue_check(left, state(Phase(2 * count / 3)), {"k": 5}).status == "mismatch"


def test_discards_are_compared_doubled() -> None:
    """A phase before a discard is lost, a weight is not."""

    def traced(phase: Any) -> Diagram:
        d = Diagram()
        node = d.add_node(Z_SPIDER, [], [Dim(2), Dim(2)], phase)
        ground = d.add_node(DISCARD, [Dim(2)], [])
        d.add_wire(_out(node, 1), _in(ground))
        d.set_boundary_outputs([_out(node, 0)])
        return d

    plain = traced(PhaseVector(Dim(2)))
    assert residue_check(traced(_turns(2, {1: "1/5"})), plain).status == "pass"
    assert residue_check(traced(_weights(2, {1: 2})), plain).status == "mismatch"


def _boxed_chain() -> Diagram:
    """A chain of n indexed phases between two boundary slots, each copy with an own output and a
    leg box of m legs."""
    d = Diagram()
    index = sp.Symbol("i", integer=True, nonnegative=True)
    turns = Phase((index + 1) / 7)
    node = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2), Dim(2)], PhaseVector(Dim(2), {1: turns}))
    turn = d.add_node(FOURIER_BOX, [Dim(2)], [Dim(2)])
    d.add_wire(_out(node, 0), _in(turn))
    side = d.add_node(X_SPIDER, [Dim(2)], [Dim(2), Dim(2)])
    d.add_wire(_out(node, 1), _in(side))
    head = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)])
    tail = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)])
    d.add_wire(_out(head), _in(node))
    d.add_wire(_out(turn), _in(tail))
    box = d.add_bang_box(
        Mult.symbol("n"),
        node_scope=frozenset([node, turn, side]),
        links=((_out(turn), _in(node)),),
        index="i",
        copy_scalar=Scalar(sp.sqrt(2) * (index + 2)),
    )
    d.add_bang_box(Mult.symbol("m"), port_scope=frozenset([_out(side, 1)]), parent=box)
    d.set_boundary_outputs([_out(side, 0), _out(tail), _out(side, 1)])
    d.set_boundary_inputs([_in(head)])
    return d


@pytest.mark.parametrize("n", [0, 1, 2, 3])
@pytest.mark.parametrize("m", [0, 1, 2])
def test_layout_matches_the_expansion(n: int, m: int) -> None:
    boxed = _boxed_chain()
    values = {"n": n, "m": m}
    plain = instantiate(boxed, values)
    assert np.allclose(_dense(boxed, values), contract(plain).tensor)
    assert residue_check(boxed, plain, values).status == "pass"


def _ring() -> Diagram:
    """A cyclic chain of n indexed phases and Fourier boxes, each copy with an own output."""
    d = Diagram()
    index = sp.Symbol("i", integer=True, nonnegative=True)
    turns = Phase(index / 5)
    node = d.add_node(Z_SPIDER, [Dim(3)], [Dim(3), Dim(3)], PhaseVector(Dim(3), {1: turns}))
    turn = d.add_node(FOURIER_BOX, [Dim(3)], [Dim(3)])
    d.add_wire(_out(node, 0), _in(turn))
    d.add_wire(_out(turn), _in(node))
    d.add_bang_box(
        Mult.symbol("n"),
        node_scope=frozenset([node, turn]),
        links=((_out(turn), _in(node)),),
        cyclic=True,
        index="i",
    )
    d.set_boundary_outputs([_out(node, 1)])
    return d


def _fed_tree() -> Diagram:
    """A binary tree of depth n of splitting nodes, its leaves feeding 2 ** n indexed phases."""
    d = Diagram()
    index = sp.Symbol("i", integer=True, nonnegative=True)
    head = d.add_node(FOURIER_BOX, [Dim(2)], [Dim(2)])
    split = d.add_node(W_NODE, [Dim(2)], [Dim(2), Dim(2)])
    d.add_wire(_out(head), _in(split))
    end = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)], PhaseVector(Dim(2), {1: Phase(index / 9)}))
    n = Mult.symbol("n")
    tree = d.add_bang_box(
        n,
        node_scope=frozenset([split]),
        tree=(_out(split, 0), _out(split, 1)),
        tree_parent=_in(split),
    )
    d.add_bang_box(
        Mult._from_expr(2 ** n.to_sympy()),
        node_scope=frozenset([end]),
        index="i",
        feed=tree,
        feed_port=_in(end),
    )
    d.set_boundary_outputs([_out(end)])
    d.set_boundary_inputs([_in(head)])
    return d


@pytest.mark.parametrize("build", [_ring, _fed_tree])
@pytest.mark.parametrize("n", [0, 1, 2, 3])
def test_cyclic_and_fed_layouts_match_the_expansion(build: Callable[[], Diagram], n: int) -> None:
    boxed = build()
    plain = instantiate(boxed, {"n": n})
    assert np.allclose(_dense(boxed, {"n": n}), contract(plain).tensor)


@pytest.mark.parametrize("n", [0, 1, 2, 3])
def test_a_doubled_box_keeps_the_sheets_apart(n: int) -> None:
    """The engine's doubled family against the check's own doubling."""
    d = Diagram()
    node = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2), Dim(2)], _turns(2, {1: "1/8"}))
    turn = d.add_node(FOURIER_BOX, [Dim(2)], [Dim(2)])
    ground = d.add_node(DISCARD, [Dim(2)], [])
    d.add_wire(_out(node, 1), _in(turn))
    d.add_wire(_out(turn), _in(ground))
    d.add_bang_box(Mult.symbol("n"), node_scope=frozenset([node, turn, ground]))
    d.set_boundary_outputs([_out(node, 0)])
    d.set_boundary_inputs([_in(node)])
    values = {"n": n}
    twice = double(d)
    assert np.allclose(_dense(twice, values), contract(instantiate(twice, values)).tensor)
    net = module._joined(module._doubled(module._Layout(d, values, 100).net))
    assert np.allclose(_net_dense(net), _dense(twice, values))


CATALOGUE = [
    "cluster_state_2d/main",
    "coined_quantum_walk/main",
    "complete_graph_state/main",
    "ghz_log_depth/main",
    "qram/main",
    "w_state/main",
]
"""Equations whose diagrams hold nested and zipped chains, pair, tree and aligned boxes."""


@pytest.mark.parametrize("name", CATALOGUE)
def test_catalogue_layouts_match_the_expansion(name: str, monkeypatch: pytest.MonkeyPatch) -> None:
    instance = next(i for i in subject.instances(list(subject.catalogue())) if i.id == name)
    sides: list[Diagram] = []

    def keep(left: Diagram, right: Diagram, *args: Any, **kwargs: Any) -> Any:
        sides[:] = [left, right]
        raise KeyboardInterrupt

    monkeypatch.setattr(commands, "decide_general", keep)
    size = max(2, instance.subject.domain.n_min)
    dimension = 2 if instance.subject.general_d else int(instance.subject.dimension)
    script = subject.script(instance, size, dimension).text
    with pytest.raises(KeyboardInterrupt):
        stages.decide_stage(stages.new_run(), script)
    for n in (1, 2, 3):
        for side in sides:
            hidden = index_symbols(side)
            values = {m: n for m in free_mult_symbols(side) - hidden}
            plain = instantiate(side, values)
            assert residue_check(side, plain, values).status == "pass"


def test_reports_what_was_not_run() -> None:
    boxed = _boxed_chain()
    assert residue_check(boxed, boxed, {"m": 1}).status == "not run"
    assert "work" in residue_check(boxed, boxed, {"n": 3, "m": 1}, work=100).reason
    wide = residue_check(boxed, boxed, {"n": 3, "m": 1}, max_elements=2)
    assert wide.status == "not run" and "entries" in wide.reason


def test_a_seed_repeats_the_run() -> None:
    first = residue_check(_wires(4), _wires(4))
    again = residue_check(_wires(4), _wires(4), seed=first.seed)
    assert (first.primes, first.residues) == (again.primes, again.residues)
    assert first.bound is not None and first.bound < 1e-30
