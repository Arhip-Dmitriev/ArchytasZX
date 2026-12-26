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

"""The text as typed in the Lean export.

:func:`full_text` is Lean's ``Read.full`` (ArchytasZX/ReadTyped.lean): a text without its comments,
the first declared dimension, else ``d``, written at each generator that omits it.
:func:`with_typed` adds ``main_typed``, the statement of ``main_text`` over ``full U0`` and
``full U1``, ``U0`` and ``U1`` the texts as typed.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Sequence

_LEGS = frozenset("ZXWG")
_ALONE = frozenset({"F", "T", "Ti", "G"})
_TOKEN = re.compile(r"\w+|[^\w]", re.ASCII)


def bare_text(text: str) -> str:
    """``text`` without its comments, blanks at the ends of lines and empty lines at the end."""
    rows = [row.split("#", 1)[0].rstrip(" ") for row in text.split("\n")]
    return "\n".join(rows).rstrip("\n") + "\n"


def _lacks(word: str, rest: str) -> int:
    """What the brackets that ``rest`` begins with lack after ``word``: 1 a last argument, 2 their
    only one, 0 nothing."""
    inner = rest.split(")", 1)[0]
    if word in _LEGS and re.fullmatch(r" *\d+ *-> *\d+ *", inner, re.ASCII):
        return 1
    return 2 if word in _ALONE and not inner.strip(" ") else 0


def full_text(text: str) -> str:
    """``text`` without its comments and with the dimensions that it omits."""
    bare = bare_text(text)
    declared = re.search(r"(?:^|[\n;]) *dim +(\w+)", bare, re.ASCII)
    name = declared[1] if declared is not None else "d"
    out = []
    lack, word = 0, ""
    for m in _TOKEN.finditer(bare):
        token, rest = m[0], bare[m.start() :].lstrip(" ")
        if token[0].isalnum() or token[0] == "_":
            out.append(token)
            word = "" if m.start() and bare[m.start() - 1] == "." else token
            continue
        if token == "(":
            lack = _lacks(word, bare[m.end() :])
        elif token == ")":
            out.append({0: "", 1: f", {name}", 2: name}[lack])
            lack = 0
        elif word in _ALONE and rest[:1] not in ("=", ".", "("):
            out.append(f"({name})")
        out.append(token)
        word = ""
    full = "".join(out)
    return full if declared is not None or full == bare else f"dim {name}\n{full}"


def with_typed(source: str, typed: Sequence[str | None], quote: Callable[[str], str]) -> str:
    """``source``, which ends in ``main_text``, with ``main_typed`` over the texts ``typed``, None
    for a side that is stated as it is."""
    main = re.search(r"^theorem main_text((?: \([^()]*\))*) : (.*) T0 T1 :=", source, re.MULTILINE)
    if main is None or all(text is None for text in typed):
        return source
    out = []
    for i, text in enumerate(typed):
        if text is None:
            continue
        out.append(f"\n/-- The text of side {i} as typed. -/\ndef U{i} : String := {quote(text)}\n")
        pieces = re.search(rf"^def T{i} : String :=\n  String\.join (.*)$", source, re.MULTILINE)
        if pieces is None:
            how = f"full_eq (a := chars% U{i}) (b := chars% T{i}) krfl krfl krfl"
        else:
            parts = re.findall(rf"\bT{i}_\w+|\"[^\"]*\"", pieces[1])
            named = {x: x if x[0] == "T" else f"T{i}_wire" for x in parts}
            out += [f"\ndef {n} : String := {x}\n" for x, n in named.items() if n != x]
            chars = ", ".join(f"chars% {named[x]}" for x in parts)
            how = f"full_join (a := chars% U{i}) (cs := [{chars}]) krfl krfl krfl"
        out.append(f"\n/-- `T{i}` is the text as typed, read by `Read.full`. -/\n")
        out.append(f"theorem U{i}_full : full U{i} = T{i} :=\n  {how}\n")
    given = " ".join(x for g in re.findall(r"\(([^():]*):", main[1]) for x in g.split())
    sides = " ".join(f"T{i}" if t is None else f"(full U{i})" for i, t in enumerate(typed))
    steps = ", ".join(f"U{i}_full" for i, t in enumerate(typed) if t is not None)
    out.append(
        "\n/-- The statement of `main_text` over the texts as typed: `full` drops comments and "
        "writes the\nfirst declared dimension at each generator that omits it. -/\n"
        f"theorem main_typed{main[1]} : {main[2]} {sides} := by\n"
        f"  rw [{steps}]; exact main_text {given}".rstrip()
        + "\n"
    )
    stop = source.rindex("\nend ")
    return f"{source[:stop]}\n{''.join(out)}{source[stop:]}"


__all__ = ["bare_text", "full_text", "with_typed"]
