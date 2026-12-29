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

"""F237: rational square roots of large order in path sums and their network exports."""

from __future__ import annotations

import copy
import math
import random
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra import pathsum as P
from archytaszx.semantics import kernel, lean_hub
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_scalar import Rt, _closed_root
from benchmarks import stages, subject

SURDS = [
    P.Surd.of(q, t, r)
    for q in (Fraction(1), Fraction(-2, 3))
    for t in (Fraction(0), Fraction(1, 4), Fraction(1, 3))
    for r in (2, 3, 5, 6, 15, 21)
]
PLAIN = [
    P.Cyclo.rational(2),
    P.Cyclo.rational(0),
    P.Cyclo.root(Fraction(1, 8)),
    P.SQRT2,
    P.SQRT2 + P.Cyclo.root(Fraction(1, 4)),
]


def _written(c: P.Cyclo) -> P.Cyclo:
    """``c`` as a plain sum of roots of unity."""
    return P.Cyclo(c.n, dict(c.c))


def _mathlib() -> bool:
    return (Path(L.lean_project()) / ".lake" / "packages" / "mathlib").is_dir()


def _export(name: str, n: int, path: Path) -> str:
    """The Lean export of the equation ``name`` at ``n``."""
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == name)
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, None).text)
    stages.lean_export_stage(run, path)
    return path.read_text(encoding="utf-8")


@pytest.fixture
def no_one_box_proof(monkeypatch: pytest.MonkeyPatch) -> None:
    """Switches the proof of one box for every count (lean_hub) off."""

    def refuse(*_: object) -> str:
        raise L.NetUnsupported("switched off")

    monkeypatch.setattr(lean_hub, "export_hub", refuse)


def test_surds_compute_as_their_sums_of_roots() -> None:
    for a in SURDS:
        x = _written(a)
        assert a == x and x == a and hash(a) == hash(x) and copy.deepcopy(a) == a
        assert a.conj() == x.conj() and -a == -x and not a.is_zero
        assert a * a.inverse() == P.Cyclo.rational(1)
        assert abs(a.to_complex() - x.to_complex()) < 1e-9
        for b in SURDS + PLAIN:
            y = _written(b)
            assert a * b == x * y and b * a == x * y
            assert a + b == x + y and b + a == x + y and a - b == x - y and b - a == y - x
            assert (a == b) == (x == y) and (b == a) == (x == y)


def test_integer_roots_are_positive() -> None:
    for n in range(1, 200):
        c, k = P._sqrt_integer(n)
        for x in (c, _written(c)):
            assert abs(x.to_complex() * 2 ** (k / 2) - math.sqrt(n)) < 1e-9


def test_a_product_of_long_roots_writes_no_sum(monkeypatch: pytest.MonkeyPatch) -> None:
    def refuse(self: P.Surd) -> P.Cyclo:
        raise AssertionError(repr(self))

    monkeypatch.setattr(P.Surd, "_written", refuse)
    c, k = P.constant(sp.sqrt(1023 * 1025))
    assert (k, c.n) == (0, 167772)
    assert c * c == P.Cyclo.rational(1023 * 1025) and c.inverse() * c == P.Cyclo.rational(1)
    assert c != P.SQRT2 and c != P.Cyclo.rational(1023)


NESTED = (
    sp.Rational(1, 2)
    + sp.sqrt(2) * (sp.exp(-3 * sp.I * sp.pi / 4) + sp.exp(3 * sp.I * sp.pi / 4)) / 32
)


@pytest.mark.parametrize(
    "expr",
    [
        sp.sqrt(NESTED, evaluate=False),
        1 / sp.sqrt(NESTED, evaluate=False),
        sp.conjugate(sp.sqrt(NESTED, evaluate=False)),
        sp.Mul(
            sp.sqrt(NESTED, evaluate=False),
            sp.conjugate(sp.sqrt(NESTED, evaluate=False)),
            evaluate=False,
        ),
        sp.Pow(1 + sp.sqrt(2), -2, evaluate=False),
    ],
)
def test_nested_roots_of_rational_value_are_constants(expr: sp.Expr) -> None:
    c, k = P.constant(expr)
    assert abs(c.to_complex() * 2 ** (k / 2) - complex(sp.N(expr, 30))) < 1e-9


def test_f2_disjoint_is_a_zero_product() -> None:
    rng = random.Random(1)
    seen = set()
    for _ in range(4000):
        a, b = (
            frozenset(
                frozenset(v for v in range(4) if rng.random() < 0.4)
                for _ in range(rng.randint(0, 5))
            )
            for _ in range(2)
        )
        zero = not P.f2_mul(a, b)
        assert P.f2_disjoint(a, b) == zero
        seen.add(zero)
    assert seen == {True, False}


def test_a_long_sum_is_not_inverted() -> None:
    with pytest.raises(P.PathSumUnsupported):
        P.constant(sp.Pow(1 + sp.sqrt(1023), -1, evaluate=False))


def test_a_closed_root_is_its_value() -> None:
    assert _closed_root(sp.sqrt(NESTED, evaluate=False)) == Rt(sp.Integer(112)) / 16
    assert _closed_root(sp.sqrt(1 + sp.sqrt(7), evaluate=False)) is None


@pytest.mark.parametrize(
    ("name", "n"),
    [("dqc1/main", 5), ("dqc1/main", 9), ("dqc1/main", 20), ("swap_test_register/main", 7)],
)
def test_long_weights_export_without_axioms(
    name: str, n: int, tmp_path: Path, no_one_box_proof: None
) -> None:
    source = _export(name, n, tmp_path / "x.lean")
    assert kernel._OPAQUE_AXIOM.search(source) is None
    assert kernel.diagram_level(source)
    assert "theorem liftL" in source and "pinsB_sound" in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("name", "n"), [("dqc1/main", 5), ("dqc1/main", 9), ("swap_test_register/main", 3)]
)
def test_lean_accepts_a_long_weight_export(name: str, n: int, tmp_path: Path) -> None:
    ok, output = L.check(_export(name, n, tmp_path / "x.lean"), f"{tmp_path}/checked.lean")
    assert ok, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("n", [5, 9])
def test_lean_accepts_the_long_weights_of_dqc1(
    n: int, tmp_path: Path, no_one_box_proof: None
) -> None:
    source = _export("dqc1/main", n, tmp_path / "x.lean")
    assert "theorem liftL" in source
    ok, output = L.check(source, f"{tmp_path}/checked.lean")
    assert ok, output
