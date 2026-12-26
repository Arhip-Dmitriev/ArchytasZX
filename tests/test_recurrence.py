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

"""Recurrences of T^n v over a Laurent ring."""

from __future__ import annotations

from fractions import Fraction

import pytest

from archytaszx.algebra.laurent import Laurent, LaurentRing
from archytaszx.semantics.recurrence import Vector, recurrence

RING = LaurentRing(8, ("a",))
X = RING.root(Fraction(0), {"a": Fraction(1)})
ONE = RING.one
HALF = RING.number(Fraction(1, 2)) * RING.root(Fraction(1, 8))


def step(matrix: list[list[Laurent]], v: Vector) -> Vector:
    """``matrix`` times ``v``."""
    out = {}
    for i, row in enumerate(matrix):
        total = RING.zero
        for j, x in v.items():
            total = total + row[j] * x
        if total.terms:
            out[i] = total
    return out


ZERO = RING.zero
CASES = {
    "a number twice": ([[HALF, ZERO], [ZERO, HALF]], [ONE, ONE], 1),
    "two numbers": ([[HALF, ONE], [ZERO, ONE]], [ZERO, ONE], 2),
    "a Jordan block of numbers": ([[HALF, ONE], [ZERO, HALF]], [ZERO, ONE], 2),
    "a variable": ([[X, ZERO], [ZERO, X]], [ONE, X], 1),
    "a Jordan block": ([[X, ONE], [ZERO, X]], [ZERO, ONE], 2),
    "an element beside": ([[X, ZERO], [ZERO, ONE]], [ONE, ZERO], 1),
    "a rotation": ([[ZERO, X], [ONE, ZERO]], [ONE, ZERO], 2),
    "nilpotent": ([[ZERO, ONE], [ZERO, ZERO]], [ZERO, ONE], 2),
    "zero": ([[X]], [ZERO], 0),
}


@pytest.mark.parametrize("name", CASES)
def test_the_recurrence_holds_and_is_the_shortest(name: str) -> None:
    matrix, start, order = CASES[name]
    v = {i: x for i, x in enumerate(start) if x.terms}
    c = recurrence(RING, lambda u: step(matrix, u), v, 4)
    assert c is not None and len(c) == order
    rows = [v]
    for _ in c:
        rows.append(step(matrix, rows[-1]))
    for i in range(len(matrix)):
        total = RING.zero
        for x, u in zip(c, rows, strict=False):
            total = total + x * u.get(i, RING.zero)
        assert total == rows[-1].get(i, RING.zero)


def test_no_recurrence_beyond_the_limit() -> None:
    v = {0: ONE}
    assert recurrence(RING, lambda u: step([[ZERO, X], [ONE, ZERO]], u), v, 1) is None
