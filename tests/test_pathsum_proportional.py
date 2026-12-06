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

"""The squared-norm check _norm_nonzero behind proportional residual path sums."""

from __future__ import annotations

from collections.abc import Iterable
from fractions import Fraction

from archytaszx.algebra import pathsum as P
from archytaszx.semantics import pathsum_diagram as PD


def _sum(terms: Iterable[tuple[set[int], Fraction]], path: set[int]) -> P.PathSum:
    """exp(2 pi i Sum c m) summed over ``path``, on the boundary 0, 1."""
    phase = P.PhasePoly()
    for mono, c in terms:
        phase.add(mono, c)
    return P.PathSum((0, 1), path, phase, P.Cyclo.rational(1))


def test_nonzero_residual_sum() -> None:
    ps = _sum(
        [
            ({0, 2}, Fraction(1, 2)),
            ({2}, Fraction(1, 8)),
            ({3}, Fraction(1, 8)),
            ({2, 3}, Fraction(1, 4)),
            ({1, 3}, Fraction(1, 2)),
        ],
        {2, 3},
    )
    assert PD._norm_nonzero(ps)


def test_zero_sum_is_not_nonzero() -> None:
    assert not PD._norm_nonzero(_sum([({2}, Fraction(1, 2))], {2}))
