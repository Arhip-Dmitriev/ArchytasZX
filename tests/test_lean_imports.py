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

"""Import lines of Lean exports by the names they use (`archytaszx.semantics.lean_imports`)."""

import re
from pathlib import Path

from archytaszx.semantics import lean_net as L
from archytaszx.semantics.lean_imports import OUTSIDE_LIGHT, named_imports

HEAD = "/-\n  import ArchytasZX\n-/\n\nimport ArchytasZX\n\nnamespace ArchytasZX.Export\n\n"


def test_a_used_module_is_imported_by_name_once() -> None:
    source = HEAD + "theorem main : True := equal_symSR (RgCert.mk)\n"
    out = named_imports(source)
    assert out == source.replace(
        "\nimport ArchytasZX\n", "\nimport ArchytasZX.SymRange\nimport ArchytasZX\n", 1
    )
    assert named_imports(out) == out


def test_other_sources_keep_their_imports() -> None:
    plain = HEAD + "theorem main : True := equal_symSRx trivial\n"
    assert named_imports(plain) == plain
    named = HEAD.replace("\nimport ArchytasZX\n", "\nimport ArchytasZX.Light\n") + "RgCert\n"
    assert named_imports(named) == named


def test_a_scalar_root_of_literal_order_imports_ball() -> None:
    root = HEAD + "theorem scal0  : ((om 16) ^ 15) = exDen ρ (fun _ => 0) S0 := by simp\n"
    assert "\nimport ArchytasZX.Ball\nimport ArchytasZX\n" in named_imports(root)
    other = HEAD + "theorem scal0  : (rt 2) = exDen ρ (fun _ => 0) S0 := by simp [om_eq_ex]\n"
    assert named_imports(other) == other


def test_each_named_module_is_outside_light_and_holds_its_names() -> None:
    library = Path(L.lean_project()) / "ArchytasZX"
    text = {p.stem: p.read_text(encoding="utf-8") for p in library.glob("*.lean")}
    seen, todo = set(), ["Light"]
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            todo += re.findall(r"^import ArchytasZX\.(\w+)$", text[module], re.MULTILINE)
    for module, names in OUTSIDE_LIGHT:
        assert module not in seen
        for name in names:
            assert name in text or re.search(rf"\b{re.escape(name)}\b", text[module]), name
