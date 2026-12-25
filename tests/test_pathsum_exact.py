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

"""Reduced path sums against the plain sum over every assignment, and diagrams whose digits or
triangle legs are one variable against their entries."""

from __future__ import annotations

import cmath
import random
from fractions import Fraction
from itertools import product
from typing import Any

import numpy as np
import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra import pathsum as P
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.generators import (
    DIM_BINDER,
    DIM_SPLITTER,
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    X_SPIDER,
    Z_SPIDER,
    GeneratorType,
)
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.semantics import pathsum_diagram as PD
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

_ONE = P.Cyclo.rational(1)


def _poly(*monos: tuple[int, ...]) -> P.F2Poly:
    return frozenset(frozenset(m) for m in monos)


def _entry(ps: P.PathSum, values: dict[int, int]) -> complex:
    """The entry summed over every path assignment in floating point."""
    path = sorted(ps.path)
    index = np.arange(1 << len(path))
    at: dict[int, Any] = {**values, **{v: index >> k & 1 for k, v in enumerate(path)}}

    def product_of(m: P.Mono) -> Any:
        return np.prod([np.broadcast_to(at[v], index.shape) for v in m], axis=0, initial=1)

    def odd(f: P.F2Poly) -> Any:
        return sum((product_of(m) for m in f), np.zeros(index.shape, dtype=int)) % 2 == 1

    turns = sum(
        (float(c) * product_of(m) for m, c in ps.phase.terms.items()), np.zeros(index.shape)
    )
    term = np.exp(2j * np.pi * turns)
    for c in ps.constraints:
        term = np.where(odd(c), 0, term)
    for base, f in ps.amps:
        term = np.where(odd(f), term * base.to_complex(), term)
    return complex(term.sum() * ps.const.to_complex() * 2 ** (ps.sqrt2 / 2))


def _same_entries(raw: P.PathSum, red: P.PathSum) -> None:
    for bits in product((0, 1), repeat=len(raw.boundary)):
        at = dict(zip(raw.boundary, bits, strict=True))
        assert abs(_entry(raw, at) - _entry(red, at)) < 1e-6, (raw, red, at)


def _sum(
    boundary: int,
    path: int,
    terms: dict[tuple[int, ...], Fraction],
    amps: list[tuple[P.Cyclo, P.F2Poly]] | None = None,
    constraints: list[P.F2Poly] | None = None,
) -> P.PathSum:
    phase = P.PhasePoly()
    for m, c in terms.items():
        phase.add(m, c)
    return P.PathSum(
        tuple(range(boundary)),
        set(range(boundary, boundary + path)),
        phase,
        _ONE,
        constraints=constraints or [],
        amps=amps or [],
    )


_HALF, _QUARTER = Fraction(1, 2), Fraction(1, 4)


def test_a_variable_a_constraint_reads_is_kept() -> None:
    raw = _sum(
        1,
        3,
        {(0,): _HALF, (2,): _QUARTER, (0, 1, 2): _HALF},
        [(P.Cyclo.rational(0), _poly((3,), (0,)))],
    )
    _same_entries(raw, P.reduce(raw))
    held = _sum(1, 3, {(1, 2): _HALF}, constraints=[_poly((3, 1), (0,))])
    _same_entries(held, P.reduce(held))


def test_fresh_digits_avoid_the_variables_of_amplitudes() -> None:
    raw = _sum(
        0,
        5,
        {(0, 4): _HALF, (2, 3, 4): _HALF, (2,): _QUARTER},
        [(P.Cyclo.rational(3), _poly((1,))), (P.Cyclo.rational(3), _poly((4,)))],
    )
    _same_entries(raw, P.reduce(raw))


def test_a_digit_with_a_third_beside_an_eighth() -> None:
    raw = _sum(1, 1, {(1,): Fraction(1, 3), (0, 1): Fraction(1, 8)})
    _same_entries(raw, P.reduce(raw))
    _same_entries(raw, P._reduce(raw, True))


def test_no_residual_form_under_a_constraint_on_the_path() -> None:
    raw = _sum(1, 2, {(1, 2): Fraction(1, 3)}, constraints=[_poly((1,), (2,), (0,))])
    assert P.residual_form(raw) is None


def test_grover_rudolph_left_side_keeps_its_entries() -> None:
    halves = "2 12,3 13,2 10,10 11,7 14,11 14,14,4 15,3 15,7 15,4 5,5 6,8 16,6 16,7 16,8 9,1 9"
    terms = {tuple(map(int, m.split())): _HALF for m in f"{halves},0 17,7 17,17".split(",")}
    eighths = {2: 6, 10: 2, 11: 2, 4: 6, 5: 7, 6: 2, 8: 6, 9: 1, 1: 2}
    raw = _sum(2, 16, terms | {(v,): Fraction(k, 8) for v, k in eighths.items()})
    red = P.reduce(raw)
    held = red.path | set(red.boundary)
    assert red.amp_vars() | {v for c in red.constraints for m in c for v in m} <= held
    _same_entries(raw, red)


@pytest.mark.parametrize("indicators", [False, True])
@pytest.mark.parametrize("held", [False, True])
def test_random_sums_keep_their_entries(indicators: bool, held: bool) -> None:
    rng = random.Random(7)
    token = P._INDICATORS.set(indicators)
    try:
        for _ in range(500):
            nb, np = rng.choice((1, 2)), rng.choice((3, 4, 5))
            names = range(nb + np)
            terms: dict[tuple[int, ...], Fraction] = {}
            for _t in range(rng.randint(3, 7)):
                m = tuple(sorted(rng.sample(names, rng.choice((1, 2, 2, 3, 3)))))
                terms[m] = (
                    _HALF if len(m) > 1 else Fraction(rng.randint(1, 23), rng.choice((8, 8, 24)))
                )
            amps = [
                (
                    P.Cyclo.rational(rng.choice((0, 2, 3))),
                    _poly(*((v,) for v in rng.sample(names, rng.choice((1, 2))))),
                )
                for _a in range(rng.randint(0, 3))
            ]
            constraints = []
            if rng.random() < 0.3:
                constraints = [_poly(*(tuple(rng.sample(names, k)) for k in (1, 2)))]
            raw = _sum(nb, np, terms, amps, constraints)
            _same_entries(raw, P._reduce(raw, held))
    finally:
        P._INDICATORS.reset(token)


def _out(node: NodeId, k: int = 0) -> PortRef:
    return PortRef(node, Direction.OUTPUT, k)


def _in(node: NodeId, k: int = 0) -> PortRef:
    return PortRef(node, Direction.INPUT, k)


def _state(diagram: Diagram, weights: list[int]) -> NodeId:
    """A Z spider with one output leg and these weights."""
    dim = Dim(len(weights))
    table = {k: Scalar(w) for k, w in enumerate(weights) if w != 1}
    return diagram.add_node(Z_SPIDER, [], [dim], PhaseVector(dim, {}, weights=table))


def _wires(diagram: Diagram, out: PortRef, n: int) -> Diagram:
    """``out`` as the first output, beside ``n`` identity wires."""
    spiders = [diagram.add_node(Z_SPIDER, [Dim(2)], [Dim(2)]) for _ in range(n)]
    diagram.set_boundary_outputs([out, *(_out(z) for z in spiders)])
    diagram.set_boundary_inputs([_in(z) for z in spiders])
    return diagram


def _qubit(weights: list[int], n: int = 0) -> Diagram:
    diagram = Diagram()
    return _wires(diagram, _out(_state(diagram, weights)), n)


def _merged(weights: list[int], n: int = 0) -> Diagram:
    """The state of dimension 4 with these weights, both digits into one spider."""
    d = Diagram()
    a = _state(d, weights)
    s = d.add_node(DIM_SPLITTER, [Dim(4)], [Dim(2), Dim(2)])
    z = d.add_node(Z_SPIDER, [Dim(2), Dim(2)], [Dim(2)])
    d.add_wire(_out(a), _in(s))
    d.add_wire(_out(s, 0), _in(z, 0))
    d.add_wire(_out(s, 1), _in(z, 1))
    return _wires(d, _out(z), n)


def _loop(kind: GeneratorType) -> Diagram:
    """A triangle from one spider back into it."""
    d = Diagram()
    z = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2), Dim(2)])
    t = d.add_node(kind, [Dim(2)], [Dim(2)])
    d.add_wire(_out(z, 1), _in(t))
    d.add_wire(_out(t), _in(z))
    return _wires(d, _out(z), 0)


@pytest.mark.parametrize("weights", [[1, *w] for w in product((0, 1, 2), repeat=3) if w[2]])
def test_two_digits_of_one_variable(weights: list[int]) -> None:
    left = _merged(weights)
    assert PD.compare_path_sums(left, _qubit([1, weights[3]])).status == "equal"
    for other in {0, 1, 2, 4} - {weights[3]}:
        assert PD.compare_path_sums(left, _qubit([1, other])).status != "equal"


@pytest.mark.parametrize("kind", [TRIANGLE, TRIANGLE_INVERSE])
def test_a_triangle_on_one_variable(kind: GeneratorType) -> None:
    assert PD.compare_path_sums(_loop(kind), _qubit([1, 1])).status == "equal"
    assert PD.compare_path_sums(_loop(kind), _qubit([1, 0])).status == "unequal"


def test_decide_refutes_the_merged_digits() -> None:
    left = _merged([1, 2, 2, 1], 16)
    assert decide_equal(left, _qubit([1, 2], 16)).verdict is EqualityVerdict.UNEQUAL
    assert decide_equal(left, _qubit([1, 1], 16)).verdict is EqualityVerdict.EQUAL


def _tied(turns: dict[int, Fraction], weights: dict[int, int], out: int, tie: int) -> Diagram:
    """A phase table on three qubits, qubit ``out`` open and ``tie`` shared with the first qubit
    of a CZ state with these weights, the others summed, beside 16 identity wires."""
    d = Diagram()
    a = d.add_node(
        Z_SPIDER, [], [Dim(8)], PhaseVector(Dim(8), {k: Phase(t) for k, t in turns.items()})
    )
    b = d.add_node(
        Z_SPIDER,
        [],
        [Dim(4)],
        PhaseVector(Dim(4), {3: Phase(_HALF)}, weights={k: Scalar(w) for k, w in weights.items()}),
    )
    whole = d.add_node(DIM_SPLITTER, [Dim(8)], [Dim(4), Dim(2)])
    high = d.add_node(DIM_SPLITTER, [Dim(4)], [Dim(2), Dim(2)])
    pair = d.add_node(DIM_SPLITTER, [Dim(4)], [Dim(2), Dim(2)])
    digits = [_out(high, 0), _out(high, 1), _out(whole, 1)]
    held = d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)])
    joint = d.add_node(Z_SPIDER, [Dim(2), Dim(2)], [])
    free = [d.add_node(Z_SPIDER, [Dim(2)], []) for _ in range(2)]
    wires = [(_out(a), _in(whole)), (_out(whole, 0), _in(high)), (_out(b), _in(pair))]
    wires += [
        (digits[out], _in(held)),
        (digits[tie], _in(joint, 0)),
        (_out(pair, 0), _in(joint, 1)),
    ]
    wires += [(digits[3 - out - tie], _in(free[0])), (_out(pair, 1), _in(free[1]))]
    for x, y in wires:
        d.add_wire(x, y)
    return _wires(d, _out(held), 16)


def test_decide_separates_two_tied_phase_tables() -> None:
    quarter, three = Fraction(1, 4), Fraction(3, 4)
    left = _tied({2: quarter, 4: quarter, 5: three, 6: quarter}, {2: 0}, 1, 0)
    right = _tied({4: quarter, 7: three}, {}, 0, 2)
    assert decide_equal(left, right).verdict is EqualityVerdict.UNEQUAL


def _fourier(turns: Fraction) -> Diagram:
    """F on dimension 8 with its output digits summed, the lowest one under this phase, beside
    16 identity wires."""
    d = Diagram()
    high = d.add_node(DIM_BINDER, [Dim(2), Dim(2)], [Dim(4)])
    whole = d.add_node(DIM_BINDER, [Dim(4), Dim(2)], [Dim(8)])
    f = d.add_node(FOURIER_BOX, [Dim(8)], [Dim(8)])
    s = d.add_node(DIM_SPLITTER, [Dim(8)], [Dim(4), Dim(2)])
    top = d.add_node(Z_SPIDER, [Dim(4)], [])
    low = d.add_node(Z_SPIDER, [Dim(2)], [], PhaseVector(Dim(2), {1: Phase(turns)}))
    pairs = [(_out(high), _in(whole)), (_out(whole), _in(f)), (_out(f), _in(s))]
    for a, b in [*pairs, (_out(s, 0), _in(top)), (_out(s, 1), _in(low))]:
        d.add_wire(a, b)
    wires = [d.add_node(Z_SPIDER, [Dim(2)], [Dim(2)]) for _ in range(16)]
    d.set_boundary_outputs([_out(z) for z in wires])
    d.set_boundary_inputs([_in(high, 0), _in(high, 1), _in(whole, 1), *(_in(z) for z in wires)])
    return d


def test_decide_separates_a_third_from_a_quarter() -> None:
    third, quarter = _fourier(Fraction(1, 3)), _fourier(Fraction(1, 4))
    assert not decide_equal(third, quarter).claims_equal


def _weighted(dim: int) -> PhaseVector:
    weights = {k: Scalar(1 + k % 5) for k in range(1, dim) if k % 5}
    return PhaseVector(Dim(dim), weights=weights)


def _digit_fixed(which: int) -> Diagram:
    """A weighted Z on dimension 27 split into three digits, digit ``which`` closed by an X."""
    d = Diagram()
    z = d.add_node(Z_SPIDER, [], [Dim(27)], _weighted(27))
    s = d.add_node(DIM_SPLITTER, [Dim(27)], [Dim(9), Dim(3)])
    t = d.add_node(DIM_SPLITTER, [Dim(9)], [Dim(3), Dim(3)])
    x = d.add_node(X_SPIDER, [Dim(3)], [])
    d.add_wire(_out(z), _in(s))
    d.add_wire(_out(s, 0), _in(t))
    outs = [_out(t, 0), _out(t, 1), _out(s, 1)]
    d.add_wire(outs.pop(which), _in(x))
    d.set_boundary_outputs(outs)
    return d


@pytest.mark.parametrize("which", [0, 1, 2])
def test_a_table_with_one_digit_fixed(which: int) -> None:
    d = _digit_fixed(which)
    raw = PD.from_diagram(d)
    assert isinstance(raw, P.QuditPathSum)
    canon = P.canonical_qudit(P.reduce_qudit(raw))
    assert canon is not None
    tensor = contract(d).tensor
    for at in product(range(3), repeat=2):
        assert abs(canon.value(dict(enumerate(at))).to_complex() - complex(tensor[at])) < 1e-9


def test_decide_reads_a_table_with_one_digit_fixed() -> None:
    d = Diagram()
    z = d.add_node(Z_SPIDER, [], [Dim(9)], _weighted(9))
    s = d.add_node(DIM_SPLITTER, [Dim(9)], [Dim(3), Dim(3)])
    d.add_wire(_out(z), _in(s))
    d.set_boundary_outputs([_out(s, 0), _out(s, 1)])
    d.multiply_scalar(Scalar(sp.sqrt(3)))
    for symbolic in (True, False):
        assert decide_equal(_digit_fixed(0), d, use_symbolic=symbolic).claims_equal
        assert decide_equal(_digit_fixed(1), d, use_symbolic=symbolic).claims_unequal


def _qudit(
    phase: dict[Any, int],
    constraint: dict[Any, int],
    path: set[int],
    atoms: list[Any] | None = None,
) -> P.QuditPathSum:
    """A sum on Z_3 over ``path`` with one constraint, variable 0 the boundary."""
    poly = P.ModPoly
    return P.QuditPathSum(
        3, (0,), path, poly(3, phase), P.Cyclo.rational(1), [poly(3, constraint)], [], atoms or []
    )


@pytest.mark.parametrize(
    "raw",
    [
        _qudit({}, {((0, 1),): 2, ((1, 1),): 1}, {1}),
        _qudit({((1, 1), (2, 1)): 1}, {((0, 1),): 2, ((1, 1),): 1}, {1, 2}),
        _qudit({((1, 2),): 1}, {((0, 1),): 2, ((1, 1),): 1}, {1}),
        _qudit({((0, 1), (1, 1)): 1}, {((0, 1),): 2, ((1, 1),): 1}, {1}),
        _qudit({((1, 1), (2, 1), (3, 1)): 1}, {((0, 1),): 2, ((1, 1),): 1}, {1, 2, 3}),
    ],
    ids=["elim", "hh_pivot", "gauss", "hh_constraint", "hh_atom"],
)
def test_a_qudit_variable_read_by_a_constraint_is_kept(raw: P.QuditPathSum) -> None:
    red = P.reduce_qudit(raw)
    assert P.canonical_qudit(red) is None or not red.path
    for b in range(3):
        want = 0j
        for at in product(range(3), repeat=len(raw.path)):
            point = {0: b, **dict(zip(sorted(raw.path), at, strict=True))}
            if not any(c.value(point) for c in raw.constraints):
                want += cmath.exp(2j * cmath.pi * raw.phase.value(point) / 3)
        got = P.entry_enumerated_qudit(raw, {0: b}, 3)
        assert got is not None and abs(got.to_complex() - want) < 1e-9


def test_the_pivot_is_the_lowest_path_variable_alone_in_the_quotient() -> None:
    rng = random.Random(3)
    found = 0
    for _ in range(400):
        q = frozenset(
            frozenset(rng.sample(range(9), rng.choice((0, 1, 1, 1, 2))))
            for _ in range(rng.randrange(6))
        )
        path, y = {v for v in range(9) if rng.random() < 0.6}, rng.randrange(9)
        fit = [z for z in path if z != y and {z} in q and sum(z in m for m in q) == 1]
        assert P._pivot(q, path, y) == min(fit, default=None)
        found += bool(fit)
    assert 100 < found < 400


def test_rref_is_reduced_and_refuses_an_unsolvable_system() -> None:
    from archytaszx.algebra.pathsum import rref

    assert rref([({3, 5}, 1), ({3, 7}, 0), ({5, 7}, 1)]) == [(3, {7}, 0), (5, {7}, 1)]
    assert rref([({3, 5}, 1), ({3, 5}, 0)]) is None
    assert rref([]) == []
