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

"""benchmarks.runner.UnitRun: a unit ends at points.harness_errors_limit harness_error points,
over a stub tool in place of the worker."""

from __future__ import annotations

import itertools
import types
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from benchmarks import aggregate, config, log, runner, subject, tools

FAIL = {"outcome": "harness_error", "detail": "RuntimeError: stub"}
OK = {"outcome": "ok", "stages": {"check": {"status": "ok", "cpu": 1.0}}, "verdict": "equal"}
TIMEOUT = {"outcome": "timeout", "stages": {"check": {"status": "timeout"}}}


def _cfg(*sets: str) -> dict[str, Any]:
    return config.load(sets=["trace.overhead_sample=0", *sets])


def _unit(
    monkeypatch: pytest.MonkeyPatch,
    results: Path,
    cfg: dict[str, Any],
    stub: Callable[[dict[str, Any]], dict[str, Any]],
) -> dict[str, Any] | None:
    """One run of the stub tool's unit of ghz/main from the logs of ``results``: its unit
    record, None when interrupted."""
    inst = next(
        i
        for i in subject.instances(list(subject.catalogue(cfg["subjects"]["catalogue"])))
        if i.id == "ghz/main"
    )
    adapter = types.SimpleNamespace(supports=lambda inst, point: None)
    monkeypatch.setattr(tools, "adapter", lambda name: adapter)
    monkeypatch.setattr(runner, "launch", lambda job, ctx: dict(stub(job)))
    digest = config.digest(cfg)
    ctx = runner.Context(cfg, digest, results, log.index(results, digest), {}, None, 0, False)
    unit = runner.UnitRun(runner.Unit(inst.id, "stub"), inst, ctx)
    try:
        unit.execute()
    except InterruptedError:
        return None
    return ctx.done[f"{digest}|{inst.id}@{unit.source}|unit|stub"]


def _points(results: Path) -> list[dict[str, Any]]:
    """The first runs of the logged points."""
    return [r for r in log.lines(results) if not r.get("unit") and r["repeat"] == 0]


@pytest.mark.parametrize("k", [16, 64])
def test_stops_at_limit(monkeypatch: pytest.MonkeyPatch, tmp_path: Path, k: int) -> None:
    rec = _unit(monkeypatch, tmp_path, _cfg(f"points.K={k}"), lambda job: FAIL)
    assert rec is not None
    assert (rec["stopped"], rec["harness_errors"]) == ("harness_errors", 32)
    assert (rec["successes"], rec["failures"], rec["region_exhausted"]) == (0, [], False)
    runs = _points(tmp_path)
    assert len(runs) == 32
    assert {r["cause"] for r in runs} == {"harness.prepare"}
    row = aggregate.units_table([rec], [])[0]
    assert (row["stopped"], row["harness_errors"], row["frontier"]) == ("harness_errors", 32, [])


def test_mixed(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    calls = itertools.count()

    def stub(job: dict[str, Any]) -> dict[str, Any]:
        if job["repeat"] or job["point"] is None:
            return OK
        i = next(calls)
        return OK if i < 4 or i % 7 == 0 else TIMEOUT if i % 11 == 0 else FAIL

    rec = _unit(monkeypatch, tmp_path, _cfg("points.K=40"), stub)
    assert rec is not None
    assert (rec["stopped"], rec["harness_errors"]) == ("harness_errors", 32)
    outcomes = [r["outcome"] for r in _points(tmp_path) if r["n"] is not None]
    assert outcomes.count("harness_error") == 32
    assert outcomes.count("timeout") == len(rec["failures"]) > 0
    assert outcomes.count("ok") == rec["successes"] > 0
    assert outcomes[-1] == "harness_error"


def test_resume_counts_disk(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    calls = itertools.count()

    def interrupted(job: dict[str, Any]) -> dict[str, Any]:
        if next(calls) == 20:
            raise InterruptedError
        return FAIL

    cfg = _cfg()
    assert _unit(monkeypatch, tmp_path, cfg, interrupted) is None
    assert len(_points(tmp_path)) == 20
    calls = itertools.count()

    def counting(job: dict[str, Any]) -> dict[str, Any]:
        next(calls)
        return FAIL

    rec = _unit(monkeypatch, tmp_path, cfg, counting)
    assert rec is not None and rec["harness_errors"] == 32
    assert next(calls) == 12 and len(_points(tmp_path)) == 32
    again = _unit(monkeypatch, tmp_path, cfg, counting)
    assert again is not None and again["key"] == rec["key"] and again["stopped"] == "harness_errors"
    assert len(_points(tmp_path)) == 32


def test_no_stop_below_limit(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    rec = _unit(monkeypatch, tmp_path, _cfg(), lambda job: OK)
    assert rec is not None and "stopped" not in rec and rec["successes"] == 16


def test_limit_is_unhashed() -> None:
    cfg = _cfg()
    bare = {**cfg, "points": dict(cfg["points"])}
    del bare["points"]["harness_errors_limit"]
    assert config.digest(cfg) == config.digest(bare)
