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

"""``_boundary_bits`` on a box counted by ``2^n`` past the float range."""

from __future__ import annotations

import math

from archytaszx.diagram.graph import Diagram
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.decide import _boundary_bits

SRC = """
count n
z = Z(0 -> 1, literal 2)
repeat 2^n as R index j: z
outputs z.out0
"""


def _diagram() -> Diagram:
    """The 2^n-copy output diagram."""
    return parse_dsl(SRC)


def test_boundary_bits_is_exact_within_the_float_range() -> None:
    assert _boundary_bits(_diagram(), {"n": 10}) == 1024.0


def test_boundary_bits_is_infinite_past_the_float_range() -> None:
    assert _boundary_bits(_diagram(), {"n": 2183}) == math.inf
