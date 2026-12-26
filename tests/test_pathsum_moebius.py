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

"""The fast subset Moebius transforms of pathsum_diagram against the nested subset sums."""

from __future__ import annotations

import hashlib
import random
from fractions import Fraction
from itertools import combinations

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PhasePoly
from archytaszx.algebra.phase import INDEX, Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.mixed import conj_phase_vector
from archytaszx.semantics import pathsum_diagram as P


def _interpolate_nested(
    phase: PhasePoly, digits: list[int], table: list[Fraction], times: int | None = None
) -> None:
    k = len(digits)
    if not any(table):
        return
    extra = () if times is None else (times,)
    for size in range(k + 1):
        for subset in combinations(range(k), size):
            coeff = Fraction(0)
            for inner in range(size + 1):
                for sub in combinations(subset, inner):
                    coeff += (-1) ** (size - inner) * table[sum(1 << j for j in sub)]
            if coeff % 1:
                phase.add((*(digits[j] for j in subset), *extra), coeff)


def _f2_indicator_nested(digits: list[int], table: list[int]) -> frozenset[frozenset[int]]:
    k = len(digits)
    out: set[frozenset[int]] = set()
    for size in range(k + 1):
        for subset in combinations(range(k), size):
            coeff = 0
            for inner in range(size + 1):
                for sub in combinations(subset, inner):
                    coeff += table[sum(1 << j for j in sub)]
            if coeff % 2:
                out ^= {frozenset(digits[j] for j in subset)}
    return frozenset(out)


def _table(rng: random.Random, k: int) -> list[Fraction]:
    style = rng.randrange(4)
    dens = (1, 2, 4, 8, 3, 6, 1024, 7)
    out = []
    for _ in range(1 << k):
        if style == 0 or rng.random() < (0.1, 0.5, 0.9, 0.0)[style]:
            out.append(Fraction(rng.randint(-40, 40), rng.choice(dens)))
        else:
            out.append(Fraction(0))
    return out


def test_interpolate_is_the_nested_sum_in_value_and_order() -> None:
    rng = random.Random(5)
    for trial in range(200):
        k = rng.randint(0, 10) if trial % 4 else rng.randint(0, 4)
        table = _table(rng, k)
        if rng.random() < 0.3:
            digits = [rng.randrange(2 * k + 1) for _ in range(k)]
        else:
            digits = rng.sample(range(100), k)
        times = rng.choice((None, None, 200, digits[0] if digits else None))
        a = PhasePoly()
        for _t in range(rng.randint(0, 6)):
            mono = frozenset(rng.sample(range(100), rng.randint(0, 3)))
            a.add(mono, Fraction(rng.randint(1, 15), rng.choice((2, 4, 8, 3))))
        b = a.copy()
        P._interpolate(a, digits, table, times)
        _interpolate_nested(b, digits, table, times)
        assert list(a.terms.items()) == list(b.terms.items()), (k, table, digits, times)


def test_moebius_inverts_the_subset_sum() -> None:
    rng = random.Random(9)
    for _ in range(40):
        k = rng.randint(0, 8)
        table = _table(rng, k)
        coeffs, den = P._moebius(table)
        for s in range(1 << k):
            got = sum(Fraction(int(coeffs[t]), den) for t in range(1 << k) if t & s == t)
            assert got == table[s]


def test_f2_indicator_is_the_nested_sum() -> None:
    rng = random.Random(17)
    for _ in range(150):
        k = rng.randint(0, 10)
        p = rng.random()
        table = [int(rng.random() < p) for _ in range(1 << k)]
        if rng.random() < 0.3:
            digits = [rng.randrange(2 * k + 1) for _ in range(k)]
        else:
            digits = rng.sample(range(100), k)
        assert P._f2_indicator(digits, table) == _f2_indicator_nested(digits, table)


def test_newton_reads_a_table_as_its_polynomial() -> None:
    from archytaszx.semantics.pathsum_diagram import _newton

    p = 7
    values = [(3 * a * b * b + 2 * a + 5) % p for b in range(p) for a in range(p)]
    assert _newton(values, 2, p) == [((1, 2), 3), ((1, 0), 2), ((0, 0), 5)]
    values[10] = (values[10] + 1) % p
    found = _newton(values, 2, p)
    for v, want in enumerate(values):
        assert sum(c * pow(v % p, e[0], p) * pow(v // p, e[1], p) for e, c in found) % p == want


def test_equal_phases_of_a_conjugate_share_one_object() -> None:
    quarter, half = Phase.turns(sp.Rational(1, 4)), Phase.turns(sp.Rational(1, 2))
    vec = PhaseVector(Dim(5), {1: quarter, 2: quarter, 4: half})
    for reflected in (False, True):
        got = conj_phase_vector(vec, reflected=reflected).entries()
        want = {(5 - k) % 5 if reflected else k: -p for k, p in vec.entries().items()}
        assert dict(got) == want
        assert len({id(p) for p in got.values()}) == 2


def test_a_digest_is_the_hash_of_the_text() -> None:
    rule = Phase(INDEX * sp.Rational(1, 7))
    for vec in (
        PhaseVector(Dim(4)),
        PhaseVector(Dim(4), {1: Phase.turns(sp.Rational(1, 4)), 3: Phase.turns(sp.Rational(1, 3))}),
        PhaseVector(Dim(7), rule=rule, expand=False, weights={2: Scalar.rational(1, 2)}),
    ):
        assert vec.digest() == hashlib.blake2b(repr(vec).encode(), digest_size=16).hexdigest()
