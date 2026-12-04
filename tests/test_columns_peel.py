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

"""Regression tests for F75: the columns rung's peel to no positive constant term."""

from __future__ import annotations

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.columns import ColumnsError, _peeled_to


def _identities(constant: int) -> str:
    """An identity spider in a box of multiplicity ``m + constant``."""
    return f"""dim d
count m
u = Z(1 -> 1, d)
repeat m + {constant} as A: u
inputs u.in0
outputs u.out0"""


@pytest.mark.parametrize("constant", [0, 1, 3, 4])
def test_peeled_to_reaches_multiplicity_m(constant: int) -> None:
    out = _peeled_to(parse_dsl(_identities(constant)), "m")
    assert [str(box.multiplicity) for box in out.rhs.bang_boxes.values()] == ["m"]


def test_peeled_to_refuses_five_peels() -> None:
    with pytest.raises(ColumnsError, match="do not peel down"):
        _peeled_to(parse_dsl(_identities(5)), "m")
