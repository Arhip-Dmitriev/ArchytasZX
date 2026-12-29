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

"""decide, certificate verify and certificate lean on texts that once ended in an exception or in
a reason that was not true."""

from __future__ import annotations

from pathlib import Path

import pytest

from archytaszx.repl.commands import ErrorDetail, Session, format_outcome, run

RING = (
    "count n; v = X(1 -> 2, {0}); repeat j<n as V: v; link v.out0[j] -> v.in0[j+1] when j+1<n; "
    "link v.out0[n-1] -> v.in0[0] when n>=1; outputs v.out1[j]"
)


def said(left: str, right: str, clause: str, path: Path) -> list[str]:
    """The outcomes of decide, certificate verify and certificate lean, none an error."""
    session = Session()
    out = []
    for line in (
        f"define @r = {right}",
        f"load {left}",
        f"decide against @r{clause}",
        "certificate verify",
        f"certificate lean {path / 'x.lean'}",
    ):
        outcome = run(session, line)
        assert not isinstance(outcome.detail, ErrorDetail), format_outcome(outcome)
        out.append(format_outcome(outcome))
    return out[2:]


@pytest.mark.parametrize("dim", ["2", "d", "literal 2", "2^n"])
def test_a_general_box_over_an_undeclared_dimension_has_an_export(dim: str, tmp_path: Path) -> None:
    ring = RING.format(dim)
    decided, verified, _ = said(ring, ring, "", tmp_path)
    assert decided.startswith("decide: equal by") and "no Lean export" not in decided
    assert "certificate lean exports it" in verified


def test_a_refutation_by_the_boundaries_is_verified(tmp_path: Path) -> None:
    decided, verified, lean = said("a = Z(1 -> 1, d) phase{1: t}", "a = Z(0 -> 1, d)", "", tmp_path)
    assert decided.startswith("decide: unequal by interface")
    assert "verify: verified: the boundaries of the diagrams differ" in verified
    assert "the boundaries differ in size" in lean


def test_a_refutation_at_a_fraction_of_a_restricted_parameter_is_verified(tmp_path: Path) -> None:
    decided, verified, _ = said(
        "a = Z(1 -> 1, d) phase{1: n}", "a = Z(1 -> 1, d)", " for n >= 2", tmp_path
    )
    assert decided.startswith("decide: unequal")
    assert "verify: verified: the diagrams differ at" in verified


def test_a_refutation_at_no_copies_is_verified(tmp_path: Path) -> None:
    boxes = "repeat j<n as V: v; inputs v.in0[j]; outputs v.out0[j]"
    left = f"count n; v = Z(1 -> 1, 2) phase{{1: j/4}}; {boxes}; scalar 1/(t-2)"
    right = f"count n; v = X(1 -> 1, 2) phase{{1: a}}; {boxes}"
    decided, verified, _ = said(left, right, "", tmp_path)
    assert decided.startswith("decide: unequal")
    assert "verify: verified: the diagrams differ at" in verified


PAIRS = (
    "count n, m; v = Z(1 -> 3, d); p = Zp(2 -> 0, d) phase{{x, y: x*y/d^({0}-j+1)}}; "
    "wire v.out1 -- p.in0, v.out2 -- p.in1; repeat n+m as V index j: v; "
    "pairs P of V index {0}: p; left P: v.out1; right P: v.out2"
)


def test_a_pair_index_with_the_name_of_a_count(tmp_path: Path) -> None:
    clash = PAIRS.format("m")
    assert said(clash, clash, "", tmp_path)[0].startswith("decide: equal")
