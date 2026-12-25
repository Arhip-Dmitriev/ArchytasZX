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
"""The bilinear phase tables the rewrite finds."""

from __future__ import annotations

import pytest

from archytaszx.repl.parser import parse_diagram
from archytaszx.rewrite.phase_table import bilinear_coefficient


def _table(entries: str, size: int) -> object:
    diagram = parse_diagram(f"a = Z(1 -> 1, literal {size}) phase{{{entries}}}")
    (node,) = diagram.nodes.values()
    return node.phase


@pytest.mark.parametrize(
    ("entries", "s", "t", "found"),
    [
        ("5: 1/4, 6: 1/2, 7: 3/4, 9: 1/2, 11: 1/2, 13: 3/4, 14: 1/2, 15: 1/4", 4, 4, "1/4"),
        ("5: 1/4, 6: 1/2, 7: 3/4, 9: 1/2, 11: 1/2, 13: 3/4, 14: 1/2", 4, 4, None),
        ("24: 1/23", 23**11, 23, None),
    ],
)
def test_the_coefficient_of_a_table(entries: str, s: int, t: int, found: str | None) -> None:
    c = bilinear_coefficient(_table(entries, s * t), s, t)  # type: ignore[arg-type]
    assert (None if c is None else str(c)) == found
