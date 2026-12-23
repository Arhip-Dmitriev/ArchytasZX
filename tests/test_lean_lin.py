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

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.semantics.lean_lin import _LONG_RE, LIN_RUN, LIN_WORK, _exponent, _runs, lin_certs
from archytaszx.semantics.lean_net import BATCH_MIN, batched
from archytaszx.semantics.lean_scalar import Rt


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


def test_scalars_as_powers_of_the_root() -> None:
    d = sp.Symbol("d", integer=True, positive=True)
    assert [_exponent(m, d) for m in (1, d**3, Rt(d) ** 5, 2 * d)] == [0, 6, 5, None]
    assert [_exponent(m, sp.Integer(6)) for m in (36, 12)] == [4, None]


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
