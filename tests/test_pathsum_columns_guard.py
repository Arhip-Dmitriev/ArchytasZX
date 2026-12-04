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

"""Regression tests for F76: [Dyadic] as constraints adds no constraint reading a path
variable."""

from __future__ import annotations

from fractions import Fraction

import pytest

from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly, dyadic_columns, entry_at, reduce

K = 8
C = list(range(K))
B = K
Y = list(range(K + 1, 2 * K + 1))
Z = 2 * K + 1


def _group_over_a_path_product() -> PathSum:
    """``Sum_{Y in Z_256, z} exp(2 pi i Y (C + 2 z b) / 256)``, ``C = Sum_i 2^i c_i``."""
    s = {frozenset({c}): 1 << i for i, c in enumerate(C)}
    s[frozenset({Z, B})] = 2
    phase = PhasePoly()
    for a, y in enumerate(Y):
        for m, v in s.items():
            phase.add(m | {y}, Fraction((v << a) % (1 << K), 1 << K))
    return PathSum((*C, B), {*Y, Z}, phase, Cyclo.rational(1))


def test_columns_add_no_constraint_reading_a_path_variable() -> None:
    with dyadic_columns():
        out = reduce(_group_over_a_path_product())
    assert all(v in (*C, B) for c in out.constraints for m in c for v in m)


@pytest.mark.parametrize(("c", "b"), [(0, 0), (0, 1), (254, 1), (254, 0), (2, 1)])
def test_columns_keep_the_entries(c: int, b: int) -> None:
    with dyadic_columns():
        out = reduce(_group_over_a_path_product())
    values = {v: (c >> i) & 1 for i, v in enumerate(C)} | {B: b}
    assert entry_at(out, values) == entry_at(_group_over_a_path_product(), values)
