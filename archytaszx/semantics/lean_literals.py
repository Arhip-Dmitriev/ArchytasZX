# Copyright 2026 Arkhip A. Dmitriev
#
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
"""The long data lists of an export written as ``lit_def`` definitions of ArchytasZX.Lit."""

from __future__ import annotations

import re

LIT_MIN = 1000
"""Definitions of literals with at least this many characters are written with ``lit_def``."""

_DEF = re.compile(
    r"^((?:@\[[^\n]*?\] )?(?:(?:private|protected) )*)(noncomputable )?"
    r"(def|abbrev|instance(?= ))(?: (?![:(\[{])([^\s:(\[{]+))?",
    re.MULTILINE,
)
"""The head of a definition: prefix, ``noncomputable``, keyword and name."""

_VALUE = re.compile(r"([^\n]*?) :=[ \n]\s*(?=\(*[\[⟨{])")
"""Binders and type on the head line, up to a value that opens with a bracket."""

_RUN = re.compile(r"^(?:#eval|run_chain|aruns_chain|qrun_chain)\b", re.MULTILINE)
"""A command that evaluates definitions by compiled code."""

_WORD = re.compile(r"[^\W\d][\w']*")


def literal_defs(source: str) -> str:
    """``source`` with every definition without parameters of a literal of `LIT_MIN` characters or
    more by ``lit_def``, and the definitions and instances that use one of these noncomputable."""
    start = source.find("\nnamespace ArchytasZX.Export\n")
    if start < 0 or _RUN.search(source, start):
        return source
    out: list[str] = []
    done = 0
    names: set[str] = set()
    for m in _DEF.finditer(source, start):
        if m.start() < done:
            continue
        head = _VALUE.match(source, m.end()) if m[3] == "def" and not m[1] else None
        end = source.find("\n\n", head.end() if head else m.end())
        end = len(source) if end < 0 else end
        if head and m[4] and head[1].startswith(" : ") and end - head.end() >= LIT_MIN:
            rest, value = head[1], source[head.end(1) + 3 : end]
            if rest == " : Diagram" and "boxes := " not in value:
                if not value.endswith(" }"):
                    continue
                value = value[:-2] + ",\n    boxes := [] }"
            out += [source[done : m.start()], f"lit_def {m[4]}{rest} :=", value]
            names.add(m[4])
            done = end
        elif names and not m[2] and not names.isdisjoint(_WORD.findall(source, m.end(), end)):
            out += [source[done : m.end(1)], "noncomputable "]
            done = m.end(1)
            if m[4]:
                names.add(m[4])
    if not out:
        return source
    out.append(source[done:])
    return "".join(out)


_TABLE = re.compile(r"^def (\S+ : (?!List A?Step\b)[^\n:]+ :=) (?=[\[(])", re.MULTILINE)
"""The head of a table without parameters on one line."""

_DIAGRAM = re.compile(r"^def (\S+ : Diagram :=\n  \{ nodes := .*?) \}$", re.MULTILINE | re.DOTALL)


def table_defs(source: str) -> str:
    """``source`` with its one-line tables and its diagrams by ``lit_def`` and every other
    definition but the step lists noncomputable."""
    out = _TABLE.sub(r"lit_def \1 ", source)
    out = _DIAGRAM.sub(r"lit_def \1,\n    boxes := [] }", out)
    return re.sub(r"^def (?!\S+ : List A?Step\b)", "noncomputable def ", out, flags=re.MULTILINE)


__all__ = ["LIT_MIN", "literal_defs", "table_defs"]
