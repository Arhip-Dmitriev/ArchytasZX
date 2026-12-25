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
"""The reduction's lists of changed variables and the term limit of a pair."""

from __future__ import annotations

import random
from fractions import Fraction

import pytest

from archytaszx.algebra import pathsum as P


def _sum(rng: random.Random) -> P.PathSum:
    """A sum of 4 boundary and 12 path variables with random terms, most of them halves."""
    phase = P.PhasePoly()
    for _ in range(rng.randint(12, 30)):
        mono = frozenset(rng.sample(range(16), rng.randint(1, 3)))
        phase.add(mono, Fraction(1, rng.choice([2, 2, 2, 2, 4])))
    return P.PathSum((0, 1, 2, 3), set(range(4, 16)), phase, P.Cyclo.rational(1), 0, [])


@pytest.mark.parametrize("seed", range(60))
def test_the_lists_leave_every_step_as_it_is(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    ps = _sum(random.Random(seed))
    listed = P.reduce(ps)
    monkeypatch.setattr(P, "_listed", lambda *_: False)
    plain = P.reduce(ps)
    assert listed.trace == plain.trace
    assert list(listed.phase.terms.items()) == list(plain.phase.terms.items())
    assert (listed.path, listed.constraints) == (plain.path, plain.constraints)


def test_the_limit_of_a_pair_follows_its_larger_sum() -> None:
    rng = random.Random(0)
    small, large = _sum(rng), _sum(rng)
    while len(large.phase.terms) <= len(small.phase.terms):
        large = _sum(rng)
    with P.term_limit(1, 2):
        lifts = P._lift_limit()
        with P.pair_limit(small, large):
            bound = P._TERM_LIMIT.get()
            assert bound is not None and bound[0] == 2 * len(large.phase.terms)
            assert P._lift_limit() == lifts
    with P.pair_limit(small, large):
        assert P._TERM_LIMIT.get() is None
