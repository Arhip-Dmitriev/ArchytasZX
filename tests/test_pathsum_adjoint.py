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

"""pathsum_adjoint: a pair told apart by its products with the adjoint of the right side."""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

import pytest

from archytaszx.algebra import pathsum
from archytaszx.algebra.pathsum import (
    Canon,
    Cyclo,
    PathSum,
    PathSumUnsupported,
    canonical,
    difference_point,
    int_lift,
    reduce,
    term_limit,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import decide, pathsum_adjoint
from archytaszx.semantics.pathsum_adjoint import adjoint_difference, times_adjoint
from archytaszx.semantics.pathsum_diagram import PathSumComparison, from_diagram, port_bits
from benchmarks import breaks, subject
from benchmarks.breaks import _pair

INSTANCES = {i.id: i for i in subject.instances(list(subject.catalogue()))}
CIRCUITS = ("draper_adder/main", "fourier_constant_adder/main", "qft_roundtrip/main")


def _sides(name: str, n: int, edit: breaks.Edit | None = None) -> tuple[Diagram, Diagram]:
    i = INSTANCES[name]
    if edit is not None:
        i = subject.Instance(i.subject, i.equation, i.restriction, edit)
    left, right = _pair(i, n, 2)
    return left, right


@pytest.mark.parametrize("name", CIRCUITS)
@pytest.mark.parametrize("n", [3, 9])
def test_equal_sides_have_no_difference(name: str, n: int) -> None:
    assert adjoint_difference(*_sides(name, n)) is None


@pytest.mark.parametrize("name", CIRCUITS)
@pytest.mark.parametrize("n", [3, 17])
def test_a_global_phase_is_found(name: str, n: int) -> None:
    edit = breaks.Edit("global_phase", "phase 1/7", {"factor": "exp(2*pi*I/7)"})
    found = adjoint_difference(*_sides(name, n, edit))
    assert found is not None
    assert found.status == "unequal"
    assert found.left != found.right


@pytest.mark.parametrize("n", [3, 17, 33])
def test_an_added_x_gate_after_the_draper_adder_is_found(n: int) -> None:
    edit = breaks.Edit("extra_gate", "X on b0", {"wire": "b0", "role": "phase", "slot": 0})
    found = adjoint_difference(*_sides("draper_adder/main", n, edit))
    assert found is not None
    assert found.index is not None
    assert {found.left == found.right, found.left is None} == {False}


def _renumbered(ps: PathSum, seed: int) -> PathSum:
    """``ps`` with its path variables moved to shuffled numbers."""
    rng = random.Random(seed)
    new = list(range(1000, 1000 + 3 * len(ps.path)))
    rng.shuffle(new)
    to = dict(zip(sorted(ps.path), new, strict=False))
    out = ps.copy()

    def name(m: frozenset[int]) -> frozenset[int]:
        return frozenset(to.get(v, v) for v in m)

    terms = dict(ps.phase.terms)
    out.phase = type(ps.phase)()
    for m, c in terms.items():
        out.phase.add(name(m), c)
    out.path = set(to.values())
    out.constraints = [frozenset(name(m) for m in q) for q in ps.constraints]
    return out


@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("name", CIRCUITS)
def test_equal_sides_with_other_leg_numbers_have_no_difference(
    name: str, seed: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    left, right = _sides(name, 5)
    calls = iter(range(2))

    def renumbered(d: Diagram, triangles: bool = False) -> PathSum:
        ps = from_diagram(d, triangles=triangles)
        assert isinstance(ps, PathSum)
        return _renumbered(ps, 2 * seed + next(calls))

    monkeypatch.setattr(pathsum_adjoint, "from_diagram", renumbered)
    assert adjoint_difference(left, right) is None


def test_different_forms_with_equal_values_give_no_answer() -> None:
    left, right = _sides("draper_adder/main", 3)
    edit = breaks.Edit("extra_gate", "X on b0", {"wire": "b0", "role": "phase", "slot": 0})
    changed, _right = _sides("draper_adder/main", 3, edit)
    a, b, c = (from_diagram(d, triangles=True) for d in (left, right, changed))
    assert isinstance(a, PathSum) and isinstance(b, PathSum) and isinstance(c, PathSum)
    split = sum(port_bits(left)[: len(left.boundary_outputs)])
    forms = [canonical(reduce(times_adjoint(x, b, split, True, 10**6))) for x in (c, b)]
    assert forms[0] is not None and forms[1] is not None
    assert not forms[0].same(forms[1])
    assert pathsum_adjoint._entry(c, b, forms[0], forms[1], split, True) is not None
    assert pathsum_adjoint._entry(a, b, forms[0], forms[1], split, True) is None


@pytest.mark.parametrize("right", [Cyclo.root(Fraction(0)), None])
def test_an_unequal_without_two_values_gives_no_answer(
    right: Cyclo | None, monkeypatch: pytest.MonkeyPatch
) -> None:
    found = PathSumComparison("unequal", "forms differ", (0,), Cyclo.rational(1), right)
    monkeypatch.setattr("archytaszx.semantics.pathsum_diagram.compare_path_sums", lambda *_a: found)
    assert decide._path_sum_difference(*_sides("draper_adder/main", 3)) is None


def _form(
    rows: dict[int, list[tuple[int, ...]]],
    phase: dict[tuple[int, ...], int],
    support: tuple[tuple[int, ...], ...] = (),
) -> Canon:
    """A form over the variables 0 to 3, its phase in eighths of a turn."""
    turns = tuple((m, Fraction(c, 8)) for m, c in sorted(phase.items()))
    return Canon(
        False, tuple((p, tuple(r)) for p, r in rows.items()), turns, ONE, (0, 1, 2, 3), support
    )


ONE = Cyclo.rational(1)
FORMS = [
    _form({}, {}),
    _form({}, {(0, 1): 1}),
    _form({}, {(0, 1): 1, (2,): 4}),
    _form({0: [(1,), (2, 3)]}, {}),
    _form({0: [(1,), (2, 3)]}, {(1, 2): 3}),
    _form({0: [(1,)]}, {}),
    _form({0: [(1,), ()]}, {}),
    _form({0: [(1,)], 2: [(3,)]}, {(1, 3): 2}),
    _form({}, {}, ((), (0, 1))),
    _form({}, {(2,): 1}, ((), (0, 1))),
    _form({}, {(0,): 1, (2, 3): 2}, ((), (0, 1))),
    _form({0: [(1,)]}, {(1,): 1}, ((), (1, 2, 3))),
]


@pytest.mark.parametrize(("a", "b"), list(itertools.product(range(len(FORMS)), repeat=2)))
def test_the_built_point_tells_two_forms_apart(a: int, b: int) -> None:
    point = difference_point(FORMS[a], FORMS[b])
    if a == b:
        assert point is None
    else:
        assert point is not None
        assert FORMS[a].value(point) != FORMS[b].value(point)


def test_a_pair_is_compared_once(monkeypatch: pytest.MonkeyPatch) -> None:
    text = "a = Z(1 -> 1, literal 23) phase{1: 1/23}"
    left, right = parse_diagram(text), parse_diagram(text)
    calls: list[int] = []

    def compare(*_: object) -> str:
        calls.append(1)
        return "no answer"

    monkeypatch.setattr(decide, "_compare_sums", compare)
    for pair in ((left, right), (parse_diagram(text), parse_diagram(text))):
        source = decide._Source(pair, (left, right), None, [])
        token = decide._SOURCE.set(source)
        assert decide._path_sum_difference(*pair) is None
        decide._SOURCE.reset(token)
        token = decide._SOURCE.set(source._replace(pair=(left, right)))
        assert decide._path_sum_difference(left, right) is None
        decide._SOURCE.reset(token)
    assert len(calls) == 2


def test_a_lift_is_bounded_under_a_term_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    items = frozenset(frozenset({v}) for v in range(1, 9))
    assert len(int_lift(items, 1 << 10)) == 255
    monkeypatch.setattr(pathsum, "LIFT_GROWTH", 1)
    with term_limit(100), pytest.raises(PathSumUnsupported, match="lift"):
        int_lift(items, 1 << 10)
    monkeypatch.setattr(pathsum, "LIFT_ARRAY_ITEMS", 1)
    assert len(int_lift(items, 1 << 10)) == 255
    with term_limit(100), pytest.raises(PathSumUnsupported, match="lift"):
        int_lift(items, 1 << 10)
