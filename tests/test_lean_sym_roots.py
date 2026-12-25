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

"""F237: qft and adder exports proved by the normaliser, and the label map of long chains."""

from __future__ import annotations

import os
from fractions import Fraction
from pathlib import Path

import pytest

from archytaszx.semantics import kernel, lean_chain, lean_net, lean_sym
from benchmarks import stages, subject


def _export(eq: str, n: int, d: int, path: Path) -> str:
    """The Lean export of the benchmark point."""
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == eq)
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, d).text)
    stages.lean_export_stage(run, path)
    return path.read_text(encoding="utf-8")


def _term(roots: tuple[int, ...], phs: tuple[lean_sym.Fac, ...] = ()) -> lean_sym.STm:
    """A term over the sum 9 of range 10 with the square roots ``roots``."""
    return ((Fraction(1, 81), Fraction(0), (), roots, (), ()), ((9, (10, ())),), (), phs)


def test_a_square_root_gives_up_its_square_factor() -> None:
    got = lean_sym.rc_sq(_term((3**7,)), 0, 27)
    assert got is not None
    assert got[0][0] == Fraction(27, 81)
    assert got[0][3] == (3,)
    merged = lean_sym.rc_sq(_term((3, 3**7)), 1, 27)
    assert merged is not None
    assert merged[0][0] == 1
    assert merged[0][3] == ()
    assert lean_sym.rc_sq(_term((6,)), 0, 2) is None
    assert lean_sym.rc_sq(_term((6,)), 1, 1) is None
    assert lean_sym._c21((), _term((6,))) is None


def test_the_roots_of_one_sum_are_lifted_to_its_range() -> None:
    x, y = lean_sym.ip_v(9), lean_sym.ip_v(0)
    low = ((5, ()), lean_sym.ip_smul(4, x))
    top = ((10, ()), lean_sym.ip_mul(x, y))
    got = lean_sym.m_choice(((0, 10),), _term((), (low, top)))
    assert got is not None
    assert got[1] == (0, 19, 1)
    assert got[0][3][0] == ((10, ()), lean_sym.ip_smul(8, x))
    assert lean_sym._c19x((), _term((), (low, ((20, ()), top[1])))) is None


def test_a_carry_delta_of_labels_is_split_digit_by_digit() -> None:
    v = lean_sym.ip_v
    row = lean_sym.ip_add(lean_sym.ip_smul(6, v(0)), lean_sym.ip_sub(v(1), v(2)))
    t: lean_sym.STm = (lean_sym.of_q(1), (), (((36, ()), row),), ())
    ranges = ((0, 6), (1, 6), (2, 6))
    got = lean_sym.k_choice(ranges, t)
    assert got is not None
    assert got[1][1] == 12
    assert {f[0] for f in got[0][2]} == {(6, ())}
    bound = (t[0], ((3, (6, ())),), t[2], t[3])
    assert lean_sym._c_split0(ranges, bound) is None


def test_a_round_is_cut_into_pin_runs_and_small_chunks() -> None:
    pin, other = (0, 20, 0), (0, 19, 0)
    es = [other] * 3 + [pin] * 70 + [other, pin, other]
    assert lean_sym.chunk_ends(es, lambda _i: 10, lambda _i: 2) == [3, 67, 73, 76]
    assert lean_sym.chunk_ends([other] * 3, lambda _i: 5000, lambda _i: 2) == [1, 2, 3]
    assert lean_sym.chunk_ends([other] * 40, lambda _i: 10, lambda _i: 2) == [32, 40]
    assert lean_sym.chunk_ends([pin] * 5, lambda _i: 10, lambda _i: 700) == [2, 4, 5]
    assert lean_sym.chunk_ends([], lambda _i: 10, lambda _i: 2) == [0]


def test_the_folded_product_is_checked_in_blocks(tmp_path: Path) -> None:
    source = _export("qft/main", 7, 3, tmp_path / "x.lean")
    assert source.count("trNodesKM_step DT") >= 2
    assert "trNetK_of DT" in source
    assert "netChk_of FL" in source
    assert "elimAllFS_pins" in source


@pytest.mark.parametrize(
    ("eq", "n", "d"),
    [
        ("qft/main", 7, 3),
        ("fourier_constant_adder/main", 3, 10),
        ("phase_estimation/main", 5, 6),
    ],
)
def test_exports_without_axioms(eq: str, n: int, d: int, tmp_path: Path) -> None:
    source = _export(eq, n, d, tmp_path / "x.lean")
    assert kernel._OPAQUE_AXIOM.search(source) is None
    assert kernel.diagram_level(source)


def test_the_label_map_of_a_long_chain_starts_at_the_boundary() -> None:
    n = 400
    cut = n // 2
    chain: lean_chain.NetT = (
        [(".F", (i + 1,), (i,), 0, 0) for i in range(n)],
        list(range(1, n)),
        [0, n],
    )
    label = {0: 0, n: 1, **{i: i + 1 for i in range(1, n)}}
    wires = [(label[i + 1], label[i]) for i in range(n)]
    inst: list[tuple[str, tuple[int, ...], tuple[int, ...], int, str | None]] = [
        (".F", (a,), (b,), 0, None) for a, b in (*wires[cut:], *wires[:cut])
    ]
    calls = 0

    def body(ph: int) -> str | None:
        nonlocal calls
        calls += 1
        return None

    fwd, match = lean_chain._iso(chain, inst, body)
    assert fwd == label
    assert match == [*range(cut, n), *range(cut)]
    assert calls <= 4 * n


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(lean_net.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize(
    ("eq", "n", "d"),
    [
        ("qft/main", 7, 3),
        ("fourier_constant_adder/main", 3, 10),
        ("phase_estimation/main", 5, 6),
    ],
)
def test_lean_accepts_the_exports(eq: str, n: int, d: int, tmp_path: Path) -> None:
    source = _export(eq, n, d, tmp_path / "x.lean")
    passed, message = lean_net.check(source, str(tmp_path / "y.lean"))
    assert passed, message
