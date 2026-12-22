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

"""Pair loops expanded by benchmarks.tools.common.expand against the engine's circuit."""

from __future__ import annotations

from typing import Any

import numpy as np
import pytest

from benchmarks import ir, stages, subject
from benchmarks.tools import common, dense
from benchmarks.translate import Unsupported


@pytest.mark.parametrize("key", ["draper_boxed", "fca_boxed"])
@pytest.mark.parametrize(("n", "d"), [(1, 2), (1, 3), (2, 2), (2, 3), (3, 2)])
def test_expanded_adder_is_the_engine_circuit(key: str, n: int, d: int) -> None:
    """The expanded circuit's tensor is the tensor of the engine's loaded circuit."""
    from archytaszx.semantics import check
    from archytaszx.semantics.contract_numeric import contract

    name = f"zz_adder_families/{key}"
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == name)
    left, _ = stages.diagrams(subject.script(inst, n, d).text)
    want = np.asarray(contract(check.instantiate(left, {})).tensor)
    got = dense.evaluate(common.concrete_circuit(inst, n, d), n, d)
    assert np.allclose(got.reshape(-1), want.reshape(-1), atol=1e-8)


def _expanded(*gates: ir.Gate) -> list[ir.Gate]:
    regs = {"a": "n", "b": "n"}
    return list(common.expand(ir.circuit(["a", "b"], gates, registers=regs), 2).gates)


def test_pairs_fields_order_the_gates() -> None:
    """The gate order of ``between``, ``left_first`` and ``right_over`` on two copies."""
    cz = (ir.CZ("left", "right"),)
    pair = ir.CZ("b_0", "b_1")
    f0, f1 = ir.F("b_0"), ir.F("b_1")
    between = (ir.F("b"),)
    assert _expanded(ir.Pairs("b", cz, between=between)) == [f0, pair, f1]
    assert _expanded(ir.Pairs("b", cz, between=between, left_first=True)) == [f1, pair, f0]
    assert _expanded(ir.Pairs("b", cz, right_over="a")) == [ir.CZ("b_0", "a_1")]


@pytest.mark.parametrize(
    "gate",
    [
        ir.Pairs("b", (ir.CX("left", "right"),)),
        ir.Pairs("b", (ir.CZ("left", "right"),), between=(ir.F("a"),)),
        ir.Pairs("b", (ir.CZ("left", "right"),), between=(ir.F("b"),), right_over="a"),
        ir.Pairs("b", (ir.PairPhase("left", "right", "x*y*q"),)),
        ir.ZPhase("b", rule="k/d^j"),
        ir.Chain("n", (ir.Pairs("b", (ir.CZ("left", "right"),)),)),
    ],
)
def test_unhandled_gates_are_refused(gate: Any) -> None:
    """Unsupported for a gate, field or index the expansion does not handle."""
    with pytest.raises(Unsupported):
        _expanded(gate)
