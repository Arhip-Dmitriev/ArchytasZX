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

"""Lower bounds of a benchmark claim's domain in the decided script and in the outcome."""

from __future__ import annotations

import functools
from typing import Any

import pytest


@functools.cache
def _insts() -> dict[str, Any]:
    from benchmarks import subject

    return {i.id: i for i in subject.instances(list(subject.catalogue()))}


def _clauses(eq: str, n: int | None, d: int | None) -> list[str]:
    """The clauses of the script the ArchytasZX adapter decides."""
    from benchmarks import subject
    from benchmarks.tools.archytaszx import bounded

    inst = _insts()[eq]
    last = bounded(subject.script(inst, n, d).text, inst, n, d).splitlines()[-1]
    return [c.strip() for c in last.partition(" for ")[2].split(",") if c.strip()]


def test_a_symbolic_size_carries_the_domain_start() -> None:
    assert _clauses("dqc1/main", None, None) == ["n >= 1"]
    assert _clauses("ring_cluster_state/main", None, 3) == ["d = 3", "n >= 1"]
    assert _clauses("zz_adder_families/draper_boxed", None, None) == ["n >= 1", "d >= 2"]
    assert _clauses("period_finding/main", None, None) == ["d >= 2"]
    assert "n >= 1" not in _clauses("ring_cluster_state/main", 2, 3)
    assert _clauses("dqc1/main", 2, None) == ["n = 2"]


def test_a_symbol_has_one_clause() -> None:
    for eq, inst in _insts().items():
        if inst.equation.form == "boxed":
            named = [c[0] for c in _clauses(eq, None, None)]
            assert len(named) == len(set(named)), eq


def _record(verdict: str = "unequal", **exp: Any) -> dict[str, Any]:
    """The run record of a symbolic claim with this Lean export."""
    return {
        "tool": "archytaszx",
        "verdict": verdict,
        "outcome": "ok",
        "certified": True,
        "n": None,
        "d": None,
        "stages": {"decide": {"status": "ok"}, "lean_export": {"status": "ok", **exp}},
    }


@pytest.mark.parametrize(
    ("exp", "outside"),
    [
        ({"lean_point": {"n": "0"}}, True),
        ({"lean_point": {"n": "1"}}, False),
        ({"lean_semantics": "refuted exactly at n = 0"}, True),
        ({"lean_semantics": "refuted exactly at n = 1"}, False),
        ({}, False),
    ],
)
def test_a_refutation_below_the_domain_is_off_point(exp: dict[str, Any], outside: bool) -> None:
    from benchmarks import outcomes

    inst = _insts()["dqc1/main"]
    rec = _record(**exp)
    assert outcomes.outside_domain(inst, rec) is outside
    assert not outcomes.outside_domain(inst, _record("equal", **exp))
    assert not outcomes.outside_domain(inst, {**rec, "n": 0})
    got = outcomes.classify(rec, outside=outside)
    assert (got["cause"] == "lean.off_point") is outside
    assert (got["outcome"] == "uncertified") is outside
