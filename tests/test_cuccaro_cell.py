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

"""cuccaro_cell: a cuccaro adder altered in one cell told apart from the two-register adder."""

from __future__ import annotations

import pytest

from archytaszx.algebra.pathsum import Cyclo
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import cuccaro_cell, decide
from archytaszx.semantics.cuccaro_cell import cell_difference
from archytaszx.semantics.pathsum_diagram import compare_path_sums
from benchmarks import breaks, subject
from benchmarks.breaks import _pair

INSTANCES = {i.id: i for i in subject.instances(list(subject.catalogue()))}
EDITS = [
    ("extra_gate", "", "b", 0),
    ("missing_gate", "CX", "ab", 1),
    ("swapped_control_target", "CX", "ab", 1),
    ("missing_gate", "F", "a", 4),
    ("wrong_phase", "ZPhase", "b", 4),
]


def _sides(
    n: int, edit: tuple[str, str, str, int] | None = None, at: int = 0
) -> tuple[Diagram, Diagram]:
    i = INSTANCES["cuccaro_adder/main"]
    if edit is not None:
        kind, gate, regs, of = edit
        wires = [f"{r}{at}" for r in regs]
        params = (
            {"gate": gate, "wires": wires, "occ": of - 1, "of": of} if gate else {"wire": wires[0]}
        )
        i = subject.Instance(i.subject, i.equation, i.restriction, breaks.Edit(kind, kind, params))
    left, right = _pair(i, n, 2)
    return left, right


@pytest.mark.parametrize("n", [3, 5, 17])
def test_the_adder_has_no_difference(n: int) -> None:
    assert cell_difference(*_sides(n)) is None


@pytest.mark.parametrize("edit", EDITS)
@pytest.mark.parametrize(("n", "at"), [(3, 0), (3, 1), (3, 2), (17, 0), (17, 8), (17, 16)])
def test_an_altered_cell_is_found(edit: tuple[str, str, str, int], n: int, at: int) -> None:
    found = cell_difference(*_sides(n, edit, at))
    assert found is not None
    assert found.status == "unequal"
    assert found.index is not None
    assert found.left is not None
    assert found.left != found.right
    assert found.reason.startswith(f"cell {at} of {n} ")


@pytest.mark.parametrize("edit", [("wrong_phase", "CX", "ab", 1), ("missing_gate", "CX", "ba", 4)])
def test_an_alteration_that_changes_nothing_has_no_difference(
    edit: tuple[str, str, str, int],
) -> None:
    params = {"gate": "CX", "wires": [f"{r}0" for r in edit[2]], "of": edit[3]}
    params["occ"] = 0 if edit[0] == "wrong_phase" else 2
    i = INSTANCES["cuccaro_adder/main"]
    i = subject.Instance(i.subject, i.equation, i.restriction, breaks.Edit(edit[0], "", params))
    left, right = _pair(i, 3, 2)
    assert compare_path_sums(left, right).status == "equal"
    assert cell_difference(left, right) is None


def test_different_cells_with_equal_values_give_no_answer(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right = _sides(3, EDITS[0], 1)
    assert cell_difference(left, right) is not None
    monkeypatch.setattr(cuccaro_cell, "entry_at", lambda _ps, _at: Cyclo.rational(1))
    assert cell_difference(left, right) is None


def test_a_recognised_adder_skips_the_early_comparison(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(decide, "EARLY_NODES", 0)
    equal, altered = _sides(3), _sides(3, EDITS[0], 1)
    assert decide._compare_early(*equal) is None
    found = decide._compare_early(*altered)
    assert not isinstance(found, str) and decide._entries_differ(found)
