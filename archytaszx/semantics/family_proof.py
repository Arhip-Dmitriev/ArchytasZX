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

"""Kernel proofs of equations between diagrams with general boxes, for every value of the counts."""

from __future__ import annotations

from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import kernel


def general_proof(left: Diagram, right: Diagram) -> kernel.Theorem | None:
    """A theorem ``left = right``, or None."""
    try:
        return kernel.relabel(left, right)
    except kernel.KernelError:
        return None
