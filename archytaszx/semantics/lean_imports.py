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

"""Import lines of a Lean export by the library names it uses."""

from __future__ import annotations

import re

from archytaszx.semantics.lean_literals import literal_defs

FULL = "\nimport ArchytasZX\n"
"""The header line of an export over the whole library."""

OUTSIDE_LIGHT: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("SymFourier", ("FzCert", "equal_symF", "symCheckF")),
    ("SymRange", ("RgCert", "equal_symR", "equal_symSR", "symCheckR")),
    ("SymCarry", ("elimStepC", "elimAllC", "elimAllCS")),
    ("SymFold", ("equal_symSK", "elimStepF", "elimAllF", "elimAllFS", "foldOK", "trNetK")),
    ("SymDig", ("DgCert", "equal_symD", "equal_symSD", "symCheckD")),
    ("PhaseReads", ("of_phases",)),
    ("McxEvery", ("McxEvery", "McxEng", "McxTof2")),
    ("FamDEqual", ("DEqual_of_chainNet", "DEqual_of_pairNet")),
    ("ChainOpen", ("DEqual_of_heldNet", "cyclic_every_diagrams")),
    ("ChainMeet", ("meet_diagrams", "regroup_diagrams")),
    ("ChainSplit", ("meet_split",)),
    ("ChainPeriod", ("period_diagrams",)),
    ("FamCells", ("cells_diagrams",)),
    ("FamCellsIndex", ("cells_indexed",)),
    ("FamCellsMove", ("move_diagrams",)),
    ("FamHub", ("cut_left", "cut_right")),
    ("FamOpen", ("cut_linked_left", "cut_linked_right")),
    ("AdderFamDraperEng", ("AdderFamDraperEng",)),
    ("AdderFamFcaEng", ("AdderFamFcaEng",)),
    ("FamDraperFam", ("FamDraperFam", "famDraper")),
    ("FamFcaFam", ("FamFcaFam", "famFca")),
    ("CopyBridge", ("evalL_eq_of_gad",)),
    ("NumField", ("netCoef", "root_unique", "pevC_root", "valCoefX", "valCoefZ")),
    ("Ball", ("NearR",)),
    ("Cyclo", ("om_sub", "I_sub", "ex_of")),
    ("GaussSign", ("gauss_rt",)),
    ("Collapse", ("equal_collapse",)),
    ("IdxHubClose", ("symR_by", "half_conj")),
)
"""The modules ArchytasZX.Light leaves out that exports use, each with names that show its use."""

_MODULE = {name: module for module, names in OUTSIDE_LIGHT for name in names}
_NAMES = re.compile(
    rf"(?<![\w'])(?:{'|'.join(sorted(_MODULE, key=len, reverse=True))})(?![\w'])"
    r"|^theorem scal[^\n]*?\bom \d",
    re.MULTILINE,
)
"""A name of :data:`OUTSIDE_LIGHT`, or a scalar theorem with a root of unity ``om m`` of literal
order, proved by ``om_eq_ex`` of ArchytasZX.Ball."""


def named_imports(source: str) -> str:
    """``source`` with a line ``import ArchytasZX.M`` above its line ``import ArchytasZX`` for
    each module ``M`` whose names (:data:`_NAMES`) occur after it, its long literals by
    `literal_defs`."""
    return _with_named(literal_defs(source))


def light_imports(source: str) -> str:
    """``source`` over ArchytasZX.Light and the modules whose names it uses instead of the whole
    library."""
    return _with_named(source).replace(FULL, "\nimport ArchytasZX.Light\n", 1)


def _with_named(source: str) -> str:
    """:func:`named_imports` with the literals as they are."""
    at = source.find(FULL, 0, source.find("\nnamespace ") + 1)
    if at < 0:
        return source
    head = source[: at + len(FULL)]
    used = {_MODULE.get(m.group(), "Ball") for m in _NAMES.finditer(source, at)}
    new = [f"\nimport ArchytasZX.{module}" for module, _ in OUTSIDE_LIGHT if module in used]
    new = [line for line in new if f"{line}\n" not in head]
    return "".join([source[:at], *new, source[at:]]) if new else source


__all__ = ["FULL", "OUTSIDE_LIGHT", "light_imports", "named_imports"]
