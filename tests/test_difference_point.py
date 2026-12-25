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

import pytest

from archytaszx.algebra.pathsum import (
    Cyclo,
    ModPoly,
    PathSumUnsupported,
    QuditCanon,
    difference_point_qudit,
    nonzero_point,
)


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


def test_a_form_with_an_atom_has_no_built_point() -> None:
    table = tuple(Cyclo.rational(t + 1) for t in range(5))
    atom = QuditCanon(5, False, (), (), Cyclo.rational(1), (0, 1, 2), ((((((0, 1),), 1),), table),))
    with pytest.raises(PathSumUnsupported, match="atom"):
        difference_point_qudit(atom, FORMS[0])
