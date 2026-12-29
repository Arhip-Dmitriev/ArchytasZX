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

"""F236: the normaliser's bounded attempt on pairs whose path sums reduce to no canonical form."""

from __future__ import annotations

from pathlib import Path

import pytest

from archytaszx.semantics import kernel, lean_hub, lean_net, lean_sym
from benchmarks import stages, subject


@pytest.fixture
def no_one_box_proof(monkeypatch: pytest.MonkeyPatch) -> None:
    """Switches the proof of one box for every count (lean_hub) off."""

    def refuse(*_: object) -> str:
        raise lean_net.NetUnsupported("switched off")

    monkeypatch.setattr(lean_hub, "export_hub", refuse)


def _dqc1(n: int, path: Path) -> str:
    """The Lean export of dqc1 at ``n``."""
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == "dqc1/main")
    run = stages.new_run()
    stages.decide_stage(run, subject.script(inst, n, None).text)
    stages.lean_export_stage(run, path)
    return path.read_text(encoding="utf-8")


def test_work_limit_counts_monomials_and_ends() -> None:
    p, q = lean_sym.ip_v(0), lean_sym.ip_add(lean_sym.ip_v(1), lean_sym.ip_c(1))
    with lean_sym.work_limit(10) as left:
        lean_sym.ip_mul(p, q)
        lean_sym.ip_lin(0, p)
        lean_sym.ip_add(p, q)
    assert left == [4]
    with pytest.raises(lean_net.NetTooLarge), lean_sym.work_limit(1):
        lean_sym.ip_mul(p, q)
    assert lean_sym.ip_mul(p, q) == (((0,), 1), ((0, 1), 1))


def test_a_stuck_pair_gets_the_normaliser_proof(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, no_one_box_proof: None
) -> None:
    source = _dqc1(6, tmp_path / "full.lean")
    assert kernel._OPAQUE_AXIOM.search(source) is None
    assert kernel.diagram_level(source)
    monkeypatch.setattr(kernel, "STUCK_WORK", 1000)
    assert kernel._OPAQUE_AXIOM.search(_dqc1(6, tmp_path / "capped.lean")) is not None
