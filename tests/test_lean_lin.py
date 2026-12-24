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

"""Certificates of phaseless networks by linear forms (`archytaszx.semantics.lean_lin`)."""

import os
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.semantics import lean_lin, lean_net
from archytaszx.semantics.lean_lin import (
    _LONG_RE,
    LIN_RUN,
    LIN_WORK,
    _combine,
    _exponent,
    _mixed,
    _runs,
    _scaled,
    lin_certs,
)
from archytaszx.semantics.lean_net import BATCH_MIN, batched, check, lean_project
from archytaszx.semantics.lean_scalar import Rt
from benchmarks import stages, subject


def test_two_fourier_boxes_either_way() -> None:
    boxes = ([("F", (2,), (0,), 0, 0), ("F", (1,), (2,), 0, 0)], (2,), (0, 1))
    back = ([("F", (2,), (1,), 0, 0), ("F", (0,), (2,), 0, 0)], (2,), (0, 1))
    certs = lin_certs([boxes, back])
    assert certs is not None
    a, b = certs
    assert a.kd[2] == 1
    assert a.rows[2] == {0: 1, 1: 1}
    assert [a.ends[x] for x in (0, 1)] == [b.ends[x] for x in (0, 1)]


def test_different_boundary_equations_have_no_certificate() -> None:
    boxes = ([("F", (2,), (0,), 0, 0), ("F", (1,), (2,), 0, 0)], (2,), (0, 1))
    four = [("F", (y,), (x,), 0, 0) for x, y in ((0, 2), (2, 3), (3, 4), (4, 1))]
    assert lin_certs([boxes, (four, (2, 3, 4), (0, 1))]) is None


def test_equations_that_agree_modulo_the_dimension_only() -> None:
    boxes = ([("F", (2,), (0,), 0, 0), ("F", (1,), (2,), 0, 0)], (2,), (0, 1))
    four = [("F", (y,), (x,), 0, 0) for x, y in ((0, 2), (2, 3), (3, 4), (4, 1))]
    nets = [boxes, (four, (2, 3, 4), (0, 1))]
    certs = lin_certs(nets, 2)
    assert certs is not None
    assert [c.mod for c in certs] == [2, 2]
    assert all(c in (0, -1) for f in certs[0].rows.values() for c in f.values())
    assert lin_certs(nets, 3) is None


def test_labels_fixed_by_two_rows_together_modulo_three() -> None:
    rows = [[(2, 1), (3, 1), (0, -1)], [(2, 1), (3, -1), (1, -1)]]
    form, _, by, free, comb = _mixed(rows, [0, 1, 2, 3], 3)
    assert free == [0, 1]
    assert (form[2], form[3]) == ({0: -1, 1: -1}, {0: -1, 1: 1})
    assert by == {3: 0, 2: 1}
    assert (comb[2].own, comb[2].row, comb[2].mix) == (True, {2: -1}, {2: -1})
    assert (comb[3].own, comb[3].part) == (False, {2: -1})


def test_tied_boundary_labels_are_certified_behind_fourier_boxes() -> None:
    whole = ([("Z", (0, 1), (2,), 0, 0)], (), (0, 1, 2))
    split = ([("Z", (0, 5), (2,), 0, 0), ("Z", (1,), (5,), 0, 0)], (5,), (0, 1, 2))
    certs = lin_certs([whole, split])
    assert certs is not None
    a, b = certs
    assert a.core == (whole[0], 0) and b.core == (split[0], 1)
    assert (len(a.nodes), a.off, a.width) == (7, 3, 6)
    assert (len(b.nodes), b.off, b.width) == (8, 5, 7)
    assert b.nodes[:2] == [("F", (0,), (6,), 0, 0), ("F", (1,), (7,), 0, 0)]
    assert b.nodes[3] == ("F", (6,), (9,), 0, 0)
    assert b.nodes[6] == ("Z", (9, 5), (11,), 0, 0)
    assert len({tuple(a.ends[x].items()) for x in range(3)}) == 1


def test_different_ties_have_no_certificate() -> None:
    whole = ([("Z", (0, 1), (2,), 0, 0)], (), (0, 1, 2))
    other = ([("X", (0, 1), (2,), 0, 0)], (), (0, 1, 2))
    part = ([("Z", (0,), (2,), 0, 0), ("X", (1,), (), 0, 0)], (), (0, 1, 2))
    assert lin_certs([whole, other]) is None
    assert lin_certs([whole, part]) is None


def test_forms_are_reduced_to_least_absolute_values() -> None:
    parts = [(1, {0: 5, 1: 4, 2: -2}), (2, {0: 1, 1: 1})]
    assert _combine(parts) == {0: 7, 1: 6, 2: -2}
    assert _combine(parts, 4) == {0: -1, 1: -2, 2: -2}
    assert _combine(parts, 3) == {0: 1, 2: 1}


def _export(
    tmp_path: object, d: int, equation: str = "repetition_code/syndrome", n: int = 4
) -> str:
    insts = subject.instances([s for s in subject.catalogue() if s.id == equation.split("/")[0]])
    inst = next(i for i in insts if i.id == equation)
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, d).text)
    path = Path(f"{tmp_path}/syndrome.lean")
    stages.lean_export_stage(run, path)
    return path.read_text(encoding="utf-8")


def test_the_syndrome_instance_exports_behind_fourier_boxes(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    for d in (1, 2, 6):
        assert "equal_back" in _export(tmp_path, d), d


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_the_boxed_export_and_rejects_a_wrong_node(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    source = _export(tmp_path, 3)
    ok, output = check(source, f"{tmp_path}/good.lean")
    assert ok, output
    head, tail = source.split("def D1 ", 1)
    ok, _ = check(f"{head}def D1 {tail.replace('.Z,', '.X,', 1)}", f"{tmp_path}/bad.lean")
    assert not ok


def test_scalars_as_powers_of_the_root() -> None:
    d = sp.Symbol("d", integer=True, positive=True)
    assert [_exponent(m, d) for m in (1, d**3, Rt(d) ** 5, 2 * d)] == [0, 6, 5, None]
    assert [_exponent(m, sp.Integer(6)) for m in (36, 12)] == [4, None]
    literal = (Rt(6) * 216, Rt(6) / 36, sp.Rational(1, 6), sp.Rational(6, 5), Rt(5))
    assert [_exponent(m, sp.Integer(6)) for m in literal] == [7, -3, -2, None, None]
    assert [_exponent(m, sp.Integer(1)) for m in (1, Rt(1), 2)] == [0, 0, None]
    square = (2 * Rt(3), Rt(3) / 6, Rt(3), 12 * Rt(12), 2 * Rt(12) ** 2)
    assert [_exponent(m, sp.Integer(12)) for m in square] == [1, -1, None, 3, None]
    assert [_exponent(m, sp.Integer(4)) for m in (2, 16, Rt(4) * 2)] == [1, 4, None]


def test_a_scaled_scalar_is_an_even_or_odd_power() -> None:
    assert _scaled(-101, 51, "10").startswith("rt_pow_odd (10) 0 ")
    assert _scaled(98, 1, "10").startswith("rt_pow_two (10) 50 ")
    assert "rt_sq_mul (d := 12) (s := 2) 3" in _scaled(1, 0, "12", 2, 3)
    assert "rt_sq_one (d := 9) (s := 3)" in _scaled(1, 0, "9", 3)


def test_batched_wraps_long_sources_only() -> None:
    decl = "/-- A number. -/\ndef a : ℕ := 0"
    short = "\n\n".join(["import X", *[decl] * 3])
    assert batched(short) == short
    assert "seq_cmds" in batched(short, 1)
    long = batched("\n\n".join(["import X", *[decl] * BATCH_MIN, "end X"]))
    assert long.count("noncomputable def a") == BATCH_MIN
    assert long.count("seq_cmds") == long.count("end_seq") == -(-BATCH_MIN // 200)


def test_runs_are_cut_by_count_and_work() -> None:
    def leaves(count: int, work: int) -> int:
        decls, (total,) = _runs(
            "t", 5, count, "P {a} {k} {v}", "p", "c {p} {q}", (lambda _: 1,), lambda _: work
        )
        assert total == count
        assert decls[-1].startswith(f"theorem t : P 5 {count} {count} := ")
        return sum(x.startswith("theorem t_0_") for x in decls)

    assert leaves(2 * LIN_RUN + 1, 0) == 3
    assert leaves(5, LIN_WORK // 2) == 3
    assert leaves(3, LIN_WORK + 1) == 3


def test_only_list_chunks_of_diagrams_become_long_literals() -> None:
    def sub(x: str) -> str:
        return _LONG_RE.sub(r"\1lit_def ", x)

    assert sub("/-- A. -/\ndef D0n_3 : List DNode := []") == (
        "/-- A. -/\nlit_def D0n_3 : List DNode := []"
    )
    assert sub("def D0 : Diagram := x") == "def D0 : Diagram := x"


def test_a_proof_of_several_steps_goes_by_linear_forms_first(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_net, "STEPS_LIN_MIN", 32)
    assert "equal_lin" in _export(tmp_path, 2, "iceberg_family/encoding", 3)
    monkeypatch.setattr(lean_net, "STEPS_LIN_MIN", 33)
    assert "equal_lin" not in _export(tmp_path, 2, "iceberg_family/encoding", 3)


def test_a_code_over_two_levels_goes_by_forms_modulo_two(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert "equal_linM" not in _export(tmp_path, 2, "steane_code/encoding", 1)
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    assert "equal_linM" in _export(tmp_path, 2, "steane_code/encoding", 1)


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_forms_modulo_two_and_rejects_another_modulus(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    source = _export(tmp_path, 2, "steane_code/encoding", 1)
    ok, output = check(source, f"{tmp_path}/good.lean")
    assert ok, output
    for m in (0, 3):
        ok, _ = check(source.replace("mkCertM 2 ", f"mkCertM {m} "), f"{tmp_path}/bad.lean")
        assert not ok, m


def test_a_code_with_labels_fixed_by_several_spiders(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert "mkCertC" not in _export(tmp_path, 2, "quantum_hamming_family/encoding", 4)
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    assert "mkCertC 2 " in _export(tmp_path, 2, "quantum_hamming_family/encoding", 4)


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
def test_lean_checks_combined_labels_and_rejects_a_wrong_combination(
    tmp_path: object, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(lean_lin, "LIN_MIN", 0)
    source = _export(tmp_path, 2, "quantum_hamming_family/encoding", 4)
    ok, output = check(source, f"{tmp_path}/good.lean")
    assert ok, output
    wrong = (("mkCertC 2 ", "mkCertC 3 "), (" LX0 LY0", " .e LY0"), (" LX0 LY0", " LX0 .e"))
    for old, new in wrong:
        assert old in source
        ok, _ = check(source.replace(old, new), f"{tmp_path}/bad.lean")
        assert not ok, old
