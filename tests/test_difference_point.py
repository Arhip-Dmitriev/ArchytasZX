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
"""The boundary point built from the difference of two canonical forms over Z_p."""

from __future__ import annotations

import itertools
import random
from dataclasses import replace
from fractions import Fraction
from typing import TypeVar

import pytest

from archytaszx.algebra.pathsum import (
    Canon,
    Cyclo,
    ModPoly,
    PathSumUnsupported,
    QuditCanon,
    difference_point,
    difference_point_qudit,
    nonzero_point,
)

Form = TypeVar("Form", Canon, QuditCanon)


@pytest.mark.parametrize("p", [3, 5, 7])
def test_a_nonzero_polynomial_is_nonzero_at_its_point(p: int) -> None:
    rng = random.Random(p)
    for _ in range(300):
        size = rng.randint(1, 4)
        f = ModPoly(p, {})
        for _term in range(rng.randint(1, 5)):
            used = sorted(rng.sample(range(size), rng.randint(0, size)))
            f.add(tuple((v, rng.randint(1, p - 1)) for v in used), rng.randint(1, p - 1))
        if f.terms:
            assert f.value({**dict.fromkeys(range(size), 0), **nonzero_point(f)})


def _form(
    rows: dict[int, dict[tuple[tuple[int, int], ...], int]],
    phase: dict[tuple[tuple[int, int], ...], int],
    const: int = 1,
) -> QuditCanon:
    return QuditCanon(
        5,
        const == 0,
        tuple((q, ModPoly(5, r).key()) for q, r in rows.items()),
        ModPoly(5, phase).key(),
        Cyclo.rational(const),
        (0, 1, 2),
    )


FORMS = [
    _form({}, {}),
    _form({}, {}, 0),
    _form({}, {}, 2),
    _form({}, {((1, 4),): 1}),
    _form({}, {((1, 4),): 1, ((1, 1), (2, 1)): 3}),
    _form({0: {((1, 1),): 1}}, {}),
    _form({0: {((1, 1),): 1, (): 2}}, {}),
    _form({0: {((1, 2), (2, 1)): 1}}, {}),
    _form({0: {((1, 1),): 1}}, {((1, 1), (2, 2)): 4}),
    _form({0: {((1, 1),): 1}}, {((1, 1), (2, 2)): 4}, 3),
    _form({0: {(): 3}, 1: {((2, 1),): 2}}, {((2, 3),): 1}),
]


@pytest.mark.parametrize(("a", "b"), list(itertools.product(range(len(FORMS)), repeat=2)))
def test_the_built_point_tells_two_forms_apart(a: int, b: int) -> None:
    point = difference_point_qudit(FORMS[a], FORMS[b])
    if a == b:
        assert point is None
    else:
        assert point is not None
        assert FORMS[a].value(point) != FORMS[b].value(point)


def _table(size: int, rng: random.Random, zeros: bool) -> tuple[Cyclo, ...]:
    values = [Cyclo.rational(1), Cyclo.root(Fraction(1, 5)), Cyclo.rational(2)]
    return tuple(
        Cyclo.rational(0) if zeros and rng.random() < 0.2 else rng.choice(values)
        for _ in range(size)
    )


def _polynomial(rng: random.Random) -> tuple[tuple[tuple[tuple[int, int], ...], int], ...]:
    out = ModPoly(3, {})
    for _ in range(rng.randint(1, 2)):
        used = sorted(rng.sample((1, 2), rng.randint(0, 2)))
        out.add(tuple((v, rng.randint(1, 2)) for v in used), rng.randint(1, 2))
    return out.key()


def _with_tables(rng: random.Random, zeros: bool) -> QuditCanon:
    pair = (ModPoly(3, {((1, 1),): 1}).key(), ModPoly(3, {((2, 1),): 1}).key())
    return QuditCanon(
        3,
        False,
        ((0, _polynomial(rng)),),
        _polynomial(rng),
        Cyclo.rational(rng.randint(1, 2)),
        (0, 1, 2),
        tuple((_polynomial(rng), _table(3, rng, zeros)) for _ in range(rng.randint(0, 2))),
        ((pair, _table(9, rng, zeros)),) if rng.random() < 0.4 else (),
    )


def _changed(a: Form, b: Form, names: list[str], rng: random.Random) -> Form:
    return replace(a, **{n: getattr(b, n) for n in rng.sample(names, rng.randint(0, 2))})


@pytest.mark.parametrize("zeros", [False, True])
def test_the_built_point_of_forms_with_tables(zeros: bool) -> None:
    rng = random.Random(7)
    points = [dict(enumerate(t)) for t in itertools.product(range(3), repeat=3)]
    for _ in range(200):
        a, b = _with_tables(rng, zeros), _with_tables(rng, zeros)
        b = _changed(a, b, ["rows", "phase", "const", "atoms", "katoms"], rng)
        differ = any(a.value(q) != b.value(q) for q in points)
        try:
            point = difference_point_qudit(a, b)
        except PathSumUnsupported:
            assert not differ
            continue
        assert differ == (point is not None and a.value(point) != b.value(point))


def test_the_built_point_of_forms_with_amplitudes_and_parity() -> None:
    rng = random.Random(7)
    points = [dict(enumerate(t)) for t in itertools.product((0, 1), repeat=5)]
    bases = [Cyclo.rational(0), Cyclo.rational(2), Cyclo.rational(-1), Cyclo.root(Fraction(1, 3))]

    def poly(terms: int) -> tuple[tuple[int, ...], ...]:
        out = {
            tuple(sorted(rng.sample(range(1, 5), rng.randint(0, 3))))
            for _ in range(rng.randint(1, terms))
        }
        return tuple(sorted(out))

    def form() -> Canon:
        return Canon(
            False,
            ((0, poly(2)),),
            tuple((m, Fraction(rng.randint(1, 7), 8)) for m in poly(3)),
            Cyclo.rational(rng.randint(1, 2)),
            (0, 1, 2, 3, 4),
            poly(3) if rng.random() < 0.3 else (),
            tuple((poly(3), rng.choice(bases)) for _ in range(rng.randint(0, 2))),
            tuple((poly(3), Fraction(1, rng.choice([3, 4, 8]))) for _ in range(rng.randint(0, 2))),
        )

    for _ in range(600):
        a = form()
        b = _changed(a, form(), ["rows", "phase", "const", "support", "amps", "parity"], rng)
        point = difference_point(a, b)
        differ = any(a.value(q) != b.value(q) for q in points)
        assert differ == (point is not None)
        assert point is None or a.value(point) != b.value(point)


def test_a_long_parity_term_needs_no_full_lift() -> None:
    one, third = Cyclo.rational(1), Fraction(1, 3)
    legs = tuple(range(60))
    parity = ((tuple((v,) for v in legs), third),)
    a = Canon(False, (), (), one, legs, parity=parity)
    assert difference_point(a, replace(a, parity=())) == {v: int(v == 0) for v in legs}
