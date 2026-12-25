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
"""F237: path sums reduced with [Turn] on one digit in place of [HHnl]."""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction
from itertools import product
from pathlib import Path

import pytest

from archytaszx.algebra import pathsum as P
from archytaszx.semantics import kernel
from benchmarks import stages, subject


def _values(ps: P.PathSum) -> list[complex]:
    """``ps`` at every boundary assignment, its path summed term by term."""
    out = []
    for ends in product((0, 1), repeat=len(ps.boundary)):
        total = 0j
        for bits in product((0, 1), repeat=len(ps.path)):
            on = {v for v, b in zip((*ps.boundary, *ps.path), (*ends, *bits), strict=True) if b}
            if any(sum(m <= on for m in c) % 2 for c in ps.constraints):
                continue
            turns = sum((c for m, c in ps.phase.terms.items() if m <= on), Fraction(0))
            term = cmath.exp(2j * math.pi * float(turns))
            for base, f in ps.amps:
                if sum(m <= on for m in f) % 2:
                    term *= base.to_complex()
            total += term
        scale = ps.const.to_complex() * 2 ** (ps.sqrt2 / 2)
        out.append(0j if ps.is_zero else total * scale)
    return out


def _random_sum(rng: random.Random) -> P.PathSum:
    path = list(range(2, 2 + rng.randint(3, 6)))
    ps = P.PathSum((0, 1), set(path), P.PhasePoly(), P.Cyclo.rational(1))
    for _ in range(rng.randint(3, 9)):
        turns = Fraction(1, 4) if rng.random() < 0.1 else Fraction(1, 2)
        ps.phase.add(tuple(rng.sample([0, 1, *path], rng.choice((1, 2, 2, 3, 3)))), turns)
    return ps


def test_the_gated_reduction_keeps_every_value() -> None:
    rng = random.Random(1)
    closed = 0
    for _ in range(400):
        ps = _random_sum(rng)
        want = _values(ps)
        gated = P._reduce(ps, False, True)
        closed += not gated.path and any(s.rule == "turn_held" for s in gated.trace)
        for red in (gated, P.reduce(ps)):
            assert all(abs(a - b) < 1e-6 for a, b in zip(_values(red), want, strict=True))
    assert closed > 50


def _controlled(n: int) -> P.PathSum:
    """``x a / 2 + x b / 2`` and ``p_k q_k (a + b) / 2 + q_k (a b + a) / 2`` for ``k < n``."""
    half = Fraction(1, 2)
    ps = P.PathSum((0,), set(range(1, 3 + 2 * n)), P.PhasePoly(), P.Cyclo.rational(1))
    a, b = 1, 2
    ps.phase.add((0, a), half)
    ps.phase.add((0, b), half)
    for k in range(n):
        p, q = 3 + 2 * k, 4 + 2 * k
        for mono in ((p, q, a), (p, q, b), (q, a, b), (q, a)):
            ps.phase.add(mono, half)
    return ps


def test_pairs_under_one_gate_reduce_to_two_atoms() -> None:
    small = _controlled(3)
    red = P.reduce(small)
    want = _values(small)
    assert all(abs(x - y) < 1e-6 for x, y in zip(_values(red), want, strict=True))
    red = P.reduce(_controlled(40))
    assert not red.path and not any(s.rule == "hh_nl" for s in red.trace)
    bases = {base for base, _f in red.amps}
    assert bases == {
        P.Cyclo.rational(Fraction(2**40 + 1, 2**41)),
        P.Cyclo.rational(Fraction(2**40 - 1, 2**41)),
    }


def test_exponents_above_the_limit_end_the_gated_reduction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ps = _controlled(3)
    assert not P._reduce(ps, False, True).path
    monkeypatch.setattr(P, "GATE_MONOS", 1)
    with pytest.raises(P._LongPair):
        P._reduce(ps, False, True)
    assert any(s.rule == "hh_nl" for s in P.reduce(ps).trace)


def test_a_root_with_a_long_gauss_sum_is_a_constant() -> None:
    c, k = P._sqrt_integer(2**22 - 1)
    assert k == 0 and c * c == P.Cyclo.rational(2**22 - 1)
    with pytest.raises(P.PathSumUnsupported):
        c + P.Cyclo.rational(1)
    with pytest.raises(P.PathSumUnsupported):
        P._sqrt_integer(2**31 - 1)


@pytest.mark.parametrize("n", [8, 11])
def test_wide_swap_test_exports_without_axioms(n: int, tmp_path: Path) -> None:
    items = subject.instances(list(subject.catalogue()))
    inst = next(i for i in items if i.id == "swap_test_register/main")
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, None).text)
    path = tmp_path / "x.lean"
    stages.lean_export_stage(run, path)
    source = path.read_text(encoding="utf-8")
    assert kernel._OPAQUE_AXIOM.search(source) is None
    assert kernel.diagram_level(source)
