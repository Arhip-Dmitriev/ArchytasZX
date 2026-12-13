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

"""F pairs of benchmarks.breaks against benchmarks.differs.equal_at, by dense tensors of both
sides at small points."""

from __future__ import annotations

import functools
import math
from collections.abc import Sequence
from typing import Any

import numpy as np
import pytest

TOL = 1e-8


@functools.cache
def _insts() -> dict[str, Any]:
    from benchmarks import subject

    return {i.id: i for i in subject.instances(list(subject.catalogue()))}


def _record(eq: str, kind: str, label: str | None = None, **over: Any) -> dict[str, Any]:
    """The F record of today's first variant of ``kind`` on ``eq`` (with label ``label``), its
    params updated by ``over``, without a differs_at table."""
    from benchmarks import breaks

    inst = _insts()[eq]
    for v in breaks.variants(kind, inst, {"false_set": {}}):
        if label is None or v.label == label:
            return {
                "equation": eq,
                "kind": kind,
                "label": v.label,
                "params": {**v.params, **over},
                "witness": {},
                "equal_where": v.equal_where,
            }
    raise LookupError(f"no {kind} variant {label!r} on {eq}")


def _dense(rec: dict[str, Any], n: int | None, d: int) -> str:
    """equal, differ or interface for the F pair of ``rec`` at (n, d), both sides doubled when
    either is mixed."""
    from archytaszx.diagram.graph import Direction
    from archytaszx.diagram.mixed import double
    from archytaszx.semantics import check
    from archytaszx.semantics.contract_numeric import contract
    from benchmarks import breaks, stages, subject

    fi = breaks.false_instance(rec, _insts())
    left, right = stages.diagrams(subject.script(fi, n, d).text)
    mixed = not (left.is_pure() and right.is_pure())
    sides = []
    for raw in (left, right):
        x = check.instantiate(raw, {})
        x = double(x) if mixed else x
        dims = []
        for refs in (x.boundary_outputs, x.boundary_inputs):
            for ref in refs:
                nd = x.nodes[ref.node_id]
                legs = nd.outputs if ref.direction is Direction.OUTPUT else nd.inputs
                dims.append(int(x.resolve_dim(legs[ref.index].dim).to_int()))
        sides.append((x, dims))
    (lx, ld), (rx, rd) = sides
    if [v for v in ld if v != 1] != [v for v in rd if v != 1]:
        return "interface"
    assert math.prod(ld) <= 1 << 14
    a = np.asarray(contract(lx).tensor).reshape(-1)
    b = np.asarray(contract(rx).tensor).reshape(-1)
    return "differ" if float(np.max(np.abs(a - b), initial=0.0)) > TOL else "equal"


def _disagreements(
    rec: dict[str, Any], points: Sequence[tuple[int | None, int]]
) -> list[tuple[Any, ...]]:
    """The points where differs.equal_at and the dense check disagree."""
    from benchmarks import differs

    out = []
    for n, d in points:
        claim = differs.equal_at(rec, n, d)
        dense = _dense(rec, n, d)
        if (claim is True and dense != "equal") or (claim is False and dense == "equal"):
            out.append((n, d, claim, dense))
    return out


def test_untabled_record_refused() -> None:
    from benchmarks import differs

    rec = _record("bridge_gate/main", "swapped_control_target")
    with pytest.raises(ValueError, match="differs_at"):
        differs.equal_at(rec, None, 2)
    assert differs.equal_at(None, 3, 2) is False


def test_tabled_fills_tables() -> None:
    from benchmarks import breaks

    recs = [{"equation": "x", "kind": None}, {**_record("deutsch/f11", "leg_order")}]
    out = breaks.tabled(recs, 10.0, 1)
    assert out[0] == recs[0] and "differs_at" in out[1]
    assert breaks.tabled(out, 10.0, 1) is out


def test_annotated_at_d1_and_past_table() -> None:
    from benchmarks import breaks

    for eq, kind in (("bridge_gate/main", "swapped_control_target"), ("deutsch/f11", "leg_order")):
        rec = breaks.annotate(_record(eq, kind), _insts(), 10.0)
        assert _disagreements(rec, [(None, 1), (None, 2), (None, 5)]) == []


def test_off_by_one_boxed_chain_and_tree() -> None:
    for eq, pts in (
        ("bv_secret_pattern/main", [(1, 2), (2, 2), (1, 3)]),
        ("w_state/main", [(1, 2)]),
    ):
        rec = {**_record(eq, "off_by_one_n"), "differs_at": []}
        assert _disagreements(rec, pts) == []
        assert {_dense(rec, n, d) for n, d in pts} == {"interface"}


def test_false_gate_pure_doubled_shape_interface() -> None:
    from tests._bench_suite_script import _false_job

    sq = "semiclassical_qft/main"
    for eq, n, iface, ok in (
        ("bv_secret_pattern/main", 1, "left [2, 2]->[], right [2]->[]", True),
        ("ghz/main", 0, "left [2, 2]->[], right [2]->[]", True),
        (sq, 1, "left [2, 2, 2, 2]->[2, 2, 2, 2], right [2, 2]->[2, 2]", True),
        (sq, 1, "left [2, 2]->[2, 2], right [2]->[2]", False),
    ):
        w = {"n": n, "d": 2, "outs": [], "ins": [], "left": [], "right": [], "interface": iface}
        rec = {**_record(eq, "off_by_one_n"), "witness": {**w, "method": "entry"}}
        assert (_false_job(rec) == []) is ok


def test_beyond_n_unrolled_small_n() -> None:
    from benchmarks import breaks

    inst = _insts()["repetition_error_syndrome/main"]
    n0 = breaks._ns(inst, 0, 1)[0]
    assert n0 is not None
    for label in ("X on output -1 beyond N", "X on output -2 beyond N"):
        rec = {**_record(inst.id, "beyond_N", label, N=n0), "differs_at": []}
        pts = [(n, d) for d in (1, 2) for n in (n0, n0 + 1, n0 + 2)]
        assert _disagreements(rec, pts) == []


def test_stale_positional_leg_order_is_refused() -> None:
    from benchmarks import breaks, outcomes, subject

    inst = _insts()["qram/main"]
    rec = {
        "equation": "qram/main",
        "kind": "leg_order",
        "label": "swap last two outputs",
        "params": {"i": 2, "j": 3},
        "witness": {},
        "equal_where": {},
        "differs_at": [],
    }
    assert breaks.mismatch(rec, inst) is not None
    with pytest.raises(breaks.NotApplicable):
        subject.circuit_at(breaks.false_instance(rec, _insts()), 1, 2)
    run = {"tool": "qcec", "outcome": "ok", "verdict": "equal", "n": 3, "d": 2, "stages": {}}
    out = outcomes.classify(run, false=rec, stale=True)
    assert out["outcome"] == "invalid_point" and out["cause"] == "false_record_mismatch"


def test_every_wrong_outcome_sets_wrong() -> None:
    """An uncertified wrong verdict, archytaszx or rival, is classified with ``wrong`` True; a
    reclassified non-wrong outcome sets it False."""
    from benchmarks import outcomes
    from benchmarks.tools import common

    assert common.verdict_outcome(True, "ok", "unequal_uncertified") == "wrong (uncertified)"
    base = {"n": 4, "d": 30, "truth": True, "wrong": False}
    engine = {
        **base,
        "tool": "archytaszx",
        "outcome": "wrong (uncertified)",
        "verdict": "unequal_uncertified",
        "stages": {"decide": {"status": "ok", "method": "doubled"}},
    }
    rival = {
        **base,
        "tool": "qcec",
        "outcome": "wrong (uncertified)",
        "verdict": "unequal_uncertified",
        "stages": {"check": {"status": "ok"}},
    }
    for run in (engine, rival):
        out = outcomes.classify(run)
        assert out["outcome"] == "wrong (uncertified)" and out["wrong"] is True
    fixed = outcomes.classify({**engine, "outcome": "ok", "verdict": "equal", "wrong": True})
    assert fixed["wrong"] is False
    assert all(outcomes.is_wrong(o) for o in outcomes.WRONG_OUTCOMES)
    assert not any(
        outcomes.is_wrong(o) for o in outcomes.OUTCOMES if o not in outcomes.WRONG_OUTCOMES
    )


def test_stage_cpu_limits_are_timeouts() -> None:
    """A rival preparation over its CPU limit and an ArchytasZX generate stage over its CPU limit
    outside input.* are timeouts."""
    from benchmarks import outcomes, worker

    prep = outcomes.classify({**worker.PREPARE_TIMEOUT, "tool": "quizx", "n": 3, "d": 2})
    assert (prep["outcome"], prep["stage"], prep["cause"]) == (
        "timeout",
        "prepare",
        "limit.prepare_cpu",
    )
    gen = {"status": "timeout", "open_span": "generate.script"}
    run = {"tool": "archytaszx", "outcome": "timeout", "n": 99999, "d": 2, "stages": {}}
    out = outcomes.classify({**run, "stages": {"generate": gen}})
    assert (out["outcome"], out["cause"]) == ("timeout", "limit.generate_cpu")
    killed = {**run, "killed_in": "generate", "kill": "stage timer"}
    out = outcomes.classify({**killed, "open_span": "generate.script"})
    assert (out["outcome"], out["cause"]) == ("timeout", "limit.generate_cpu")


def test_generate_memory_failures_are_unsupported_input_size() -> None:
    """quantum_hamming n=18: a MemoryError in the generate stage, or a memory kill or MemoryError
    exit whose open span is generate.script, is unsupported.input_size; under input.* or
    without spans it stays oom."""
    from benchmarks import outcomes

    run = {"tool": "archytaszx", "equation": "quantum_hamming/main", "n": 18, "d": 2}
    gen = {"status": "oom", "detail": "MemoryError"}
    out = outcomes.classify({**run, "outcome": "oom", "stages": {"generate": gen}})
    assert (out["outcome"], out["stage"], out["cause"]) == (
        "unsupported",
        "generate",
        "unsupported.input_size",
    )
    assert out["raw_outcome"] == "oom" and outcomes.counted(out)
    span = {"open_span": "generate.script"}
    for kill in (
        {"outcome": "oom", "kill": "cgroup oom_kill", "exit": -15},
        {"outcome": "oom", "kill": "SIGKILL", "exit": -9},
        {"outcome": "error", "kill": None, "exit": 137},
        {"outcome": "error", "kill": None, "exit": 1, "detail": "MemoryError"},
    ):
        killed = {**run, **kill, "killed_in": "generate"}
        out = outcomes.classify({**killed, **span})
        assert (out["outcome"], out["cause"]) == ("unsupported", "unsupported.input_size")
        assert outcomes.classify(killed)["outcome"] == "oom"
        inner = outcomes.classify({**killed, "open_span": "input.parse"})
        assert inner["outcome"] == "oom"
    dec = {"status": "oom", "detail": "MemoryError"}
    out = outcomes.classify(
        {**run, "outcome": "oom", "stages": {"generate": {"status": "ok"}, "decide": dec}}
    )
    assert (out["outcome"], out["cause"]) == ("oom", "memory.error")


def test_gate_edit_amount_in_n_or_d_is_equal_where_trivial() -> None:
    """Off the table: a dropped X^n is equal where d divides n, a CZ sign flip is equal at
    d = 2, and an unrolled gate that changes with n is None."""
    from benchmarks import differs, ir

    rec: dict[str, Any] = {
        "equation": "e!",
        "kind": "missing_gate",
        "params": {"index": 0},
        "differs_at": [[1, 3, True]],
    }
    saved = differs._edited_gate
    try:
        vars(differs)["_edited_gate"] = lambda eq, key: (ir.X("q", "n"), ("d",))
        assert differs.equal_at(rec, 6, 3) is True
        assert differs.equal_at(rec, 7, 3) is False
        vars(differs)["_edited_gate"] = lambda eq, key: (ir.CZ("a", "b"), ("d", "d"))
        flip = {**rec, "kind": "wrong_phase"}
        assert differs.equal_at(flip, 7, 2) is True
        assert differs.equal_at(flip, 7, 5) is False
        vars(differs)["_edited_gate"] = lambda eq, key: None
        assert differs.equal_at(rec, 7, 3) is None
    finally:
        vars(differs)["_edited_gate"] = saved


def test_single_entry_table_above_the_loader_bound_is_counted() -> None:
    """quantum_hamming_family/encoding single_entry at n = 6 (63 outputs, 2^63) translates with
    a counter wire of dimension 64 and no numeral above the loader bound."""
    import re

    from archytaszx.repl.parser import _MAX_NUMERAL_DIGITS
    from benchmarks import breaks, subject

    recs = [
        {
            "equation": "quantum_hamming_family/encoding",
            "kind": "single_entry",
            "label": "phase where every output is 1",
            "params": {"d_min": 2},
            "witness": {},
            "equal_where": {"outputs_not_all": 1},
            "differs_at": [],
        }
    ]
    inst = breaks.false_instance(recs[0], _insts())
    assert subject.circuit_at(inst, 3, 2) is not None
    text = subject.script(inst, 6, 2).text
    assert "literal 64" in text
    assert max(len(t) for t in re.findall(r"[0-9]+", text)) <= _MAX_NUMERAL_DIGITS


def test_single_entry_at_a_symbolic_probe() -> None:
    """single_entry on amplitude_amplification/main at the probe n = None, d = 2 builds and has
    a witness."""
    import random

    from benchmarks import breaks, config

    cfg = config.load(None, [], "laptop")
    inst = _insts()["amplitude_amplification/main"]
    rec = breaks.try_kind("single_entry", inst, cfg, random.Random(1))
    assert rec is not None and rec.witness["n"] is None and rec.witness["d"] == 2


def test_scalar_only_tiny_phase_is_skipped() -> None:
    """tiny_phase on bernstein_vazirani_phase/main (x holds |1>, the phase is global) yields no
    variant; on cx_inverse/main the first variant stands, not proportional."""
    import random

    from benchmarks import breaks, config

    cfg = config.load(None, [], "laptop")
    insts = _insts()
    assert (
        breaks.try_kind("tiny_phase", insts["bernstein_vazirani_phase/main"], cfg, random.Random(1))
        is None
    )
    rec = breaks.try_kind("tiny_phase", insts["cx_inverse/main"], cfg, random.Random(1))
    assert rec is not None and rec.witness["proportional"] is False
