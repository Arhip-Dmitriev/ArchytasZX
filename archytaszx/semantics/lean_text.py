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

"""The theorem of a Lean export stated over the two diagram texts.

:func:`with_text` appends ``T0`` and ``T1``, the DSL block texts, and
``main_text : Same T0 T1`` to an export that ends in ``DEqual`` over its diagrams. The Lean reader
``ArchytasZX/Read.lean`` gives the texts their meaning. A side is matched with its diagram
character by character, or, for a long text of plain nodes and wires, in pieces that the kernel
writes out from the diagram (``ArchytasZX/ReadPage.lean``).
"""

from __future__ import annotations

import contextlib
import itertools
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

from archytaszx.diagram.graph import Diagram, Direction, Node, PortRef
from archytaszx.semantics.lean_net import (
    _KINDS,
    OWN_NAME,
    LNet,
    LNode,
    _bridge_decls,
    _net_def,
    _pkey,
    _split_list,
    parameter_name,
)
from archytaszx.semantics.lean_read import TOO_LARGE, unread, used_in
from archytaszx.semantics.lean_restrict import header
from archytaszx.semantics.lean_text_copy import (
    REDUCED,
    bare,
    closing_by,
    copied,
    indices,
    joined,
    with_index,
)
from archytaszx.semantics.lean_text_discard import Undoubled, traced
from archytaszx.semantics.lean_text_discard_chain import Chained, chained
from archytaszx.semantics.lean_text_form import form_tactic, weight_order
from archytaszx.semantics.lean_text_linked import (
    Linked,
    Unlinked,
    copies,
    held_definition,
    linked,
    list_field,
)
from archytaszx.semantics.lean_text_nested import (
    fits,
    nested,
    nested_closing,
    nested_side,
    phases_covered,
    plain_lines,
    sizes_covered,
    tower_tactic,
)
from archytaszx.semantics.lean_text_open import (
    MOST,
    SMALL,
    Open,
    bound,
    closing,
    closing_chain,
    closing_traced,
    opened,
    side,
    used_names,
)
from archytaszx.semantics.lean_text_scalar import Uncovered, closing_tactic
from archytaszx.semantics.lean_text_size import missing_size
from archytaszx.semantics.lean_text_words import (
    Unworded,
    as_links,
    open_names,
    term,
    term_space,
    without_trees,
)
from archytaszx.semantics.lean_text_words import closing as worded_closing
from archytaszx.semantics.lean_text_words import side as worded_side
from archytaszx.semantics.lean_typed import bare_text, full_text, with_typed

GENERAL_TEXT = (
    "a text has a link, a when or a repeat over a range, which the Lean reader does not read"
)
"""What the line says of a text with a general box."""

READ_MOST = 6_000
"""The most characters of a text read character by character when it can go in pieces."""

READ_LIMIT = 30_000
"""The most characters of a text read character by character."""

READ_LIMIT_UNLISTED = 20_000
"""The most characters of such a text whose open legs are not all in ``inputs`` and ``outputs``."""

PIECE = 2_048
"""The most characters of one piece."""

MOST_LEVELS = 64
"""The largest dimension of a node with weights."""

MOST_READ = 40_000
"""The most levels of all phases together, a rule counted once per operation."""

UNREAD = "the diagram texts were not read by Lean"

_NOTEXTS = "certificate lean notexts leaves this part out and needs less time and memory"


CHANNEL = (
    "a discard is the sum over the values of its wire, in every copy, of the entry times its "
    "conjugate (SameChannel of ArchytasZX/ReadDiscard.lean)"
)

CHAIN = CHANNEL.replace(
    "SameChannel of ArchytasZX/ReadDiscard", "SameChain of ArchytasZX/ReadDiscardFam"
)

_MAIN = re.compile(
    r"^theorem main_text(?P<given>(?: \([^()]*\))*) : "
    r"(?P<kind>Same|Differ)(?:(?:At|By|Tree|Words|Channel|Chain) \[(?P<at>[^\]]*)\])? T0 T1 :=",
    re.MULTILINE,
)


def _sizes_said(given: str, at: str) -> str | None:
    """The values ``at`` of ``SameAt`` or ``DifferAt`` in words, the variables of ``given`` for
    all their values; None for another form."""
    groups, rest = _split_binders(given)
    if rest:
        return None
    free = {x for names, kind in groups if kind == "ℕ" for x in names}
    least = {}
    for _, kind in groups:
        if kind != "ℕ":
            m = re.fullmatch(r"(?:0 < |1 ≤ )(\w+)", kind)
            if m is None or m[1] not in free:
                return None
            least[m[1]] = 1
    every, fixed = [], []
    for item in re.findall(r"\([^()]*\)", at):
        m = re.fullmatch(r"\(\"(\w+)\", (\w+)\)", item)
        if m is None or not (m[2].isdigit() or m[2] in free):
            return None
        if m[2].isdigit():
            fixed.append(f"{m[1]} = {m[2]}")
        else:
            every.append(f"every {m[1]} >= {least.get(m[2], 0)}")
            free.remove(m[2])
    if free:
        return None
    parts = [f"for {' and '.join(every)}"] * bool(every) + [f"at {', '.join(fixed)}"] * bool(fixed)
    return " and ".join(parts)


def stated(source: str) -> str | None:
    """What the ``main_text`` of ``source`` says and where its texts come from, or None when it
    has none of a known form."""
    main = _MAIN.search(source)
    if main is None:
        return None
    sizes = "at the sizes they give"
    if main["at"] is not None:
        said = _sizes_said(main["given"], main["at"])
        if not said:
            return None
        sizes = said
    elif main["given"]:
        return None
    origins = [
        re.search(rf"^/-- The text of side {i}, ([^.:]*)[.:]", source, re.MULTILINE) for i in (0, 1)
    ]
    texts = "; ".join(f"T{i} is {m[1]}" for i, m in enumerate(origins) if m is not None)
    typed = re.search(r"^theorem main_typed.* : (.*) := by$", source, re.MULTILINE)
    if typed is not None:
        read = " and ".join(re.findall(r"\bU[01]\b", typed[1]))
        texts += f"; main_typed states the same of the whole typed text, {read}"
    in_chain = " : SameChain [" in main[0]
    traced = in_chain or " : SameChannel [" in main[0]
    mixed = traced or re.search(r"\bcls% true T0 |\bsym% \w+ T0 true ", source) is not None
    texts += f"; {CHAIN if in_chain else CHANNEL}" if traced else ""
    what = "channel" if mixed else "tensor"
    same = f"different {what}s" if main["kind"] == "Differ" else f"the same {what}"
    return (
        f"main_text states that the diagram texts T0 and T1, {sizes}, are {same}; "
        f"{texts}; {_NOTEXTS}"
    )


APART = "ArchytasZX.Export.Unscaled"
"""The namespace of the diagrams of a proof that takes the scalars apart."""

_ENDINGS = ("main_at", "main_diagrams", "main_diagrams_at", "inst")

_HEAD = """
/-! ## The texts -/

open ArchytasZX.Read

set_option maxRecDepth 100000000
set_option exponentiation.threshold 1000000
set_option linter.all false
"""

_SAME = """
/-- {said}. -/
theorem main_text : {same} T0 T1 :=
  sameAt_of (c := 1) {used} {proof} rfl T0_side T1_side (by {left}) (by {right})

end {space}
"""

_DIFFER = """
/-- {said}. -/
theorem main_text : {differ} T0 T1 :=
  {how}

/-- The two texts are not the same tensor. -/
theorem main_not_same : ¬ {same} T0 T1 := not_sameAt main_text

end {space}
"""


_KINDS_OF = {False: "the same tensor", True: "different tensors"}

_BY_VALUE = (
    "differAt_of (c := 1) {} {} (by decide +kernel) rfl T0_side T1_side one_ne_zero (by {}) (by {})"
)

_BY_SIZE = "differAt_of_size {} rfl T0_side T1_side (by decide +kernel)"


class TextUnread(Exception):
    """An export or a text that :func:`with_text` does not cover."""


@dataclass(frozen=True, slots=True)
class _Ending:
    """The last theorem ``DEqual env s0 d0 s1 d1`` of an export or, for ``differ``, the negation
    of it; its proof term, its statement and the namespace it is in; ``apart``: whether the diagrams
    are in :data:`APART`."""

    proof: str
    stated: str
    env: str
    scalars: tuple[str, str]
    diagrams: tuple[str, str]
    space: str
    start: int
    differ: bool = False
    free: Open | None = None
    apart: bool = False

    @property
    def head(self) -> str:
        """The Lean text before the texts."""
        return _HEAD + (f"\nopen {APART}\n" if self.apart else "")


@dataclass(frozen=True, slots=True)
class _Raw:
    """A ``Diagram`` read from the export: nodes ``(id, kind, dim, ph, outs, ins)``, wires, outs,
    ins, and the number of boxes."""

    nodes: list[tuple[int, str, int, int, list[int], list[int]]]
    wires: list[tuple[_Port, _Port]]
    outs: list[_Port]
    ins: list[_Port]
    boxes: int

    def slot_dims(self) -> list[int]:
        """The dimension indices of the open legs and then of the wires."""
        legs = {n[0]: n[4:6] for n in reversed(self.nodes)}
        ports = [*self.outs, *self.ins, *(w[0] for w in self.wires)]
        return [legs[node][0 if out else 1][at] for node, out, at in ports]


_Port = tuple[int, bool, int]


def _args(term: str) -> list[str]:
    """The function and the arguments of an application, split at top-level blanks."""
    out: list[str] = []
    depth, cur = 0, ""
    for c in term:
        depth += (c in "([⟨{") - (c in ")]⟩}")
        if c.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += c
    return [*out, cur] if cur else out


def _bare(term: str) -> str:
    """``term`` without the parentheses around the whole of it."""
    term = term.strip()
    while term.startswith("(") and term.endswith(")") and len(_args(term)) == 1:
        inner = term[1:-1].strip()
        depth = 0
        for c in inner:
            depth += (c == "(") - (c == ")")
            if depth < 0:
                return term
        term = inner
    return term


def _quote(text: str) -> str:
    said = text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return '"' + re.sub(r"[\x00-\x1f\x7f]", lambda m: f"\\x{ord(m[0]):02x}", said) + '"'


def _listed(items: str) -> list[str]:
    """``items`` split at top-level commas."""
    out, depth = [""], 0
    for c in items:
        depth += (c in "([⟨{") - (c in ")]⟩}")
        if c == "," and depth == 0:
            out.append("")
        else:
            out[-1] += c
    return [x.strip() for x in out if x.strip()]


def _split_binders(text: str) -> tuple[list[tuple[list[str], str]], str]:
    """The leading groups ``(x y : T)`` of ``text`` as names and type, and what follows them."""
    groups: list[tuple[list[str], str]] = []
    text = text.strip()
    while text.startswith("("):
        depth = 0
        stop = 0
        for stop, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if depth == 0:
                break
        names, colon, kind = text[1:stop].partition(" : ")
        if not colon:
            break
        groups.append((names.split(), kind.strip()))
        text = text[stop + 1 :].strip()
    return groups, text


def _spelt(names: Iterable[str], rule: Callable[[str], str]) -> dict[str, str]:
    """The names of the texts by the Lean variables that the exporter with ``rule`` gives them,
    without those that it may use for a parameter of its own."""
    out: dict[str, str] = {}
    for name in names:
        if OWN_NAME.fullmatch(name):
            continue
        if out.setdefault(rule(name), name) != name:
            raise TextUnread(
                f"the names {out[rule(name)]} and {name} are one variable in the proof"
            )
    return out


def _own_sizes(stated: str) -> None:
    """TextUnread when ``stated``, an equality of diagrams or its negation, is over sizes made
    from its variables."""
    parts = _args(stated)
    env = parts[(parts[:1] == ["¬"]) + 1] if len(parts) > 2 else ""
    if re.search(r"[-+*/^]", env):
        env = re.sub(r"\((\d+) : ℕ\)", r"\1", env)
        made = [x for m in re.findall(r"\[([^][]*)\]", env) for x in _listed(m)]
        made = [x.strip("()") if x.count("(") == 1 else x for x in made if re.search(r"[-+*/^]", x)]
        raise TextUnread(f"the proof is over a number made from others, {', '.join(made) or env}")


def _substituted(text: str, values: Mapping[str, str]) -> str:
    """``text`` with its variables replaced, all at once."""
    if not values:
        return text
    names = "|".join(sorted(map(re.escape, values), key=len, reverse=True))
    return re.sub(rf"(?<![\w.'])(?:{names})(?![\w'])", lambda m: values[m[0]], text)


def _at_values(
    name: str,
    stated: str,
    values: Mapping[str, int],
    spelt: Mapping[str, str],
    held: Iterable[int],
) -> tuple[str, str, Open | None]:
    """``stated``, the text of theorem ``name`` after its name, at ``values``: the statement
    without binders, a real variable of a text's name being the number, the proof of it, and the
    names that ``values`` leaves open, None without any; the proof is at ``x + 1`` for an open name
    ``x`` that must be positive. ``spelt`` has the texts' names by variable, ``held`` the numbers
    written in the texts."""
    given, rest = _split_binders(re.sub(r"\s+", " ", stated))
    if not rest.startswith(":"):
        raise TextUnread("the export's last theorem has another form")
    rest = rest[1:].strip()
    if rest.startswith("∀"):
        more, rest = _split_binders(rest[1:])
        given, rest = given + more, rest.removeprefix(",").strip()
    kinds = {x: kind for names, kind in given for x in names}
    reals = [x for x, kind in kinds.items() if kind == "ℝ" and x in spelt]
    counts = [x for x, kind in kinds.items() if kind == "ℕ" or x in reals]
    if own := [x for x in counts if x not in spelt and OWN_NAME.fullmatch(x)]:
        raise TextUnread(f"the exporter keeps the name {', '.join(own)} for its own variables")
    if other := [x for x in counts if x not in spelt]:
        raise TextUnread(f"the proof is over {', '.join(other)}, which the texts do not declare")
    if numbers := [x for x, kind in kinds.items() if kind in ("ℝ", "ℂ") and x not in reals]:
        raise TextUnread(f"the proof is over the number {', '.join(numbers)}")
    if counts:
        _own_sizes(rest)
    names = [x for x in counts if spelt[x] not in values]
    put = {x: bound(spelt[x]) if x in names else f"({values[spelt[x]]} : ℕ)" for x in counts}
    rest = _substituted(rest, {**put, **{x: f"({put[x]} : ℝ)" for x in reals}})
    about = {
        x: _substituted(kind, put)
        for x, kind in kinds.items()
        if x not in counts and any(re.search(rf"\b{re.escape(y)}\b", kind) for y in names)
    }
    if len(names) > MOST:
        raise TextUnread(f"the proof leaves more than {MOST} names open")
    free = opened([spelt[x] for x in names], list(about.items()), held)
    if free is None:
        needs = ", ".join(_substituted(kinds[x], spelt) for x in about)
        raise TextUnread(f"the theorem assumes {needs}")
    shifted = dict(zip(free.names, free.shifted(), strict=True))
    used = []
    for x in kinds:
        if x in about:
            used.append(f"(Nat.succ_pos {bound(free.positive[list(about).index(x)])})")
        elif x not in counts:
            used.append("(by decide)")
        else:
            value = shifted[spelt[x]] if x in names else put[x]
            used.append(f"({value} : ℝ)" if x in reals else value)
    return rest, " ".join([name, *used]), free if names else None


def _by_size(source: str) -> bool:
    """Whether the export's diagrams differ in their boundary dimensions."""
    ends = ("exact not_DEqual_of_dims", "exact absurd (congrArg List.length h.1)")
    return any(x in source for x in ends)


_NEGATED = re.compile(r"\ntheorem (main|main_diagrams) :\s+¬ ∀ ([\s\S]*?) := by\n  intro h\n")


def at_point(source: str, spelt: Mapping[str, str]) -> tuple[str, dict[str, int]]:
    """``source`` with its refutation of a statement for all values also stated at the values
    where it fails, as ``main_diagrams_at``, and these values by the texts' names; ``source`` and
    no values without such a refutation. ``spelt`` has the texts' names by variable."""
    found = {m[1]: m for m in _NEGATED.finditer(source)}
    if "main_diagrams" not in found:
        return source, {}
    if "\ntheorem main_restricted " in source:
        raise TextUnread("the refutation is over the restricted sizes only")
    last = found["main_diagrams"]
    proof = source[last.end() : source.index("\n\n", last.end())]
    binders, rest = _split_binders(re.sub(r"\s+", " ", last[2]))
    names = [(x, kind) for xs, kind in binders for x in xs]
    rest = rest.removeprefix(",").strip()
    used = None
    if "main" in found:
        used = re.compile(r"  have he := h (.*)\n").match(source, found["main"].end())
    ending = re.search(r"\(h (.*)\)$", proof)
    given = used[1] if used else ending[1] if ending else ""
    args = _args(given)
    if len(args) != len(names):
        raise TextUnread("the refutation names no values")
    _own_sizes(rest)
    point = {}
    here = {}
    for (x, kind), arg in zip(names, args, strict=True):
        m = re.fullmatch(r"\(?(\d+)(?: : ℕ)?\)?", arg)
        if kind == "ℕ" and m is None:
            raise TextUnread("the refutation names no values")
        if kind == "ℕ" and m is not None:
            if x not in spelt:
                raise TextUnread(f"the refutation is over {x}, which the texts do not declare")
            point[spelt[x]] = int(m[1])
        here[x] = f"({m[1]} : ℕ)" if kind == "ℕ" and m else "(by decide)"

    def put(text: str) -> str:
        return _substituted(text, here)

    whole = " ".join(["(h", *(x for x, _ in names)]) + ")"
    if used:
        body = re.sub(r"^  intro .*\n", "", proof, flags=re.MULTILINE).replace(whole, "h")
        if "(h " in body or "have h := h" in body:
            body = re.sub(r"^  have h := h .*\n", "", body, flags=re.MULTILINE)
        body = put(re.sub(r"^  apply main$", "  apply main_at", body, flags=re.MULTILINE))
    else:
        body = proof.replace(f"(h {given})", "h")
    extra = (
        "\n\n/-- The refutation at its values. -/\ntheorem main_diagrams_at :\n"
        f"    ¬ {put(rest)} := by\n  intro h\n{body}"
    )
    stop = last.end() + len(proof)
    source = source[:stop] + extra + source[stop:]
    if used:
        main = found["main"]
        end = source.index("\n\n", main.end())
        stated = _split_binders(re.sub(r"\s+", " ", main[2]))[1].removeprefix(",").strip()
        head = f"\ntheorem main_at :\n    ¬ {put(stated)} := by\n  intro he\n"
        tail = f"\n\ntheorem main :\n    ¬ ∀ {main[2]} :=\n  fun h => main_at (h {given})"
        source = source[: main.start()] + head + source[used.end() : end] + tail + source[end:]
    return source, point


def _said(source: str, at: int) -> str:
    """The text from ``at`` to the first ``:=`` outside brackets."""
    depth = 0
    for i in range(at, len(source)):
        c = source[i]
        depth += (c in "([⟨{") - (c in ")]⟩}")
        if depth == 0 and source.startswith(":=", i):
            return source[at:i]
    raise TextUnread("the export's last theorem has another form")


def _meant(source: str, said: str) -> str:
    """``said`` with each number of the exporter as the scalar that ``source`` names for it."""
    names = dict(re.findall(r"^  (opaque_\d+) stands for the scalar (.*)$", source, re.MULTILINE))
    for x, value in names.items():
        said = re.sub(rf"\b{x}\b", value.replace("**", "^"), said)
    return said


def _ending(
    source: str, values: Mapping[str, int], spelt: Mapping[str, str], written: Iterable[int] = ()
) -> _Ending:
    """The export's last theorem over its diagrams, its variables at ``values``; TextUnread for
    another form. ``spelt`` has the texts' names by variable, ``written`` the numbers written in the
    texts."""
    small = source.find("\nnamespace ArchytasZX.Export.Size0\n")
    held = source if small < 0 else source[: source.rindex("\nend ", 0, small)]
    held = source[: source.index("\n", len(held) + 1) + 1] if small >= 0 else held
    at, name = max((held.rfind(f"\ntheorem {n} "), n) for n in _ENDINGS)
    if re.search(r"import ArchytasZX\.(OpenWidth|OpenPattern|Affine)\b", source):
        raise TextUnread("the theorem is over templates and their copies, at every dimension")
    if "\ndef idxL " in source:
        at, name = max((held.rfind(f"\ntheorem {n} "), n) for n in ("main", "main_at"))
    if "(treeD " in source:
        raise TextUnread("the theorem is over templates and their copies, at every count")
    if at < 0 and "\nnamespace General\n" in source:
        raise TextUnread(
            "the theorem is over ranges of indices that the program made from the boxes"
        )
    if at < 0 and re.search(r"\ndef (F[AL] : FamDiagram|LA : Diagram)", source):
        at, name = held.rfind("\ntheorem main "), "main"
    if at < 0 and "import ArchytasZX.BoundedWidth" in source:
        raise TextUnread("the theorem is over templates and their copies, at every count")
    if at < 0:
        raise TextUnread("the export does not end in a theorem over the diagrams")
    said = _said(source, at + len(f"\ntheorem {name} "))
    try:
        stated, proof, free = _at_values(name, said, values, spelt, written)
    except TextUnread as exc:
        raise TextUnread(_meant(source, str(exc))) from exc
    parts = _args(stated)
    differ = parts[:1] == ["¬"]
    parts = parts[differ:]
    if len(parts) != 6 or parts[0] != "DEqual":
        raise TextUnread("the export's last theorem is not an equality of diagrams")
    open_at: list[tuple[str, int]] = []
    for m in re.finditer(r"^(namespace|end) (\S+)$", source[:at], re.MULTILINE):
        if m[1] == "namespace":
            open_at.append((m[2], m.start()))
        elif open_at and open_at[-1][0] == m[2]:
            open_at.pop()
    if not open_at:
        raise TextUnread("an export outside a namespace")
    space, start = open_at[-1]
    closed = [f"end {x}" for x, _ in reversed(open_at)]
    if [x for x in held.splitlines() if x][-len(closed) :] != closed:
        raise TextUnread("the export goes on after its theorem over the diagrams")
    _, env, s0, d0, s1, d1 = parts
    apart = _bare(d0).startswith(f"{APART}.")
    if apart:
        env, d0, d1 = (x.replace(f"{APART}.", "") for x in (env, d0, d1))
        stated = stated.replace(f"{APART}.", "")
        start = source.index(f"\nnamespace {APART}\n")
    if any(_bare(d).startswith("ArchytasZX.Export.") for d in (d0, d1)):
        raise TextUnread("the proof is over diagrams of another namespace")
    return _Ending(proof, stated, env, (s0, s1), (d0, d1), space, start, differ, free, apart)


_PORT = re.compile(r"⟨(\d+), (true|false), (\d+)⟩")
_NODE = re.compile(r"⟨(\d+), \.(\w+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\]⟩")


def _raw(source: str, name: str) -> _Raw:
    """The definition ``name`` of the export."""
    at = source.find(f"def {name} : Diagram :=")
    if at < 0:
        raise TextUnread(f"no diagram {name}")
    stop = source.find("\n\n", at)
    body = source[at:stop]
    for part in set(re.findall(rf"\b{name}[nw]_\d+", body)):
        head = f"def {part} : "
        i = source.find(head)
        if i < 0:
            raise TextUnread(f"no part {part}")
        j = source.index(":=", i) + 2
        body = re.sub(rf"\b{part}\b", source[j : source.index("\n\n", j)], body)
    fields = re.split(r"\b(nodes|wires|outs|ins|boxes) := ", body)
    held = dict(zip(fields[1::2], fields[2::2], strict=False))

    def ints(text: str) -> list[int]:
        return [int(x) for x in text.split(",") if x.strip()]

    def ports(field: str) -> list[_Port]:
        found = _PORT.findall(held.get(field, ""))
        return [(int(a), b == "true", int(c)) for a, b, c in found]

    nodes = [
        (int(a), k, int(d), int(p), ints(o), ints(i))
        for a, k, d, p, o, i in _NODE.findall(held.get("nodes", ""))
    ]
    ends = ports("wires")
    boxes = held.get("boxes", "")
    count = len(re.findall(r"⟨\d+, \d+, (?:none|\(?some \d+\)?), \[", boxes))
    return _Raw(
        nodes, list(zip(ends[::2], ends[1::2], strict=True)), ports("outs"), ports("ins"), count
    )


def _port(ref: PortRef, rank: dict[int, int]) -> _Port:
    return rank[int(ref.node_id)], ref.direction is Direction.OUTPUT, ref.index


def _agree(read: Diagram, raw: _Raw) -> None:
    """TextUnread unless ``raw`` has the nodes, wires and boundary of ``read`` in the text's
    order of nodes."""
    if len(read.nodes) != len(raw.nodes):
        raise TextUnread("the proof is over another form of the diagram")
    if len(read.bang_boxes) != raw.boxes:
        raise TextUnread("the proof is over other boxes than the text's")
    rank = {int(n): i for i, n in enumerate(sorted(read.nodes))}
    for (i, node), (j, kind, _, _, outs, ins) in zip(
        ((rank[int(n)], read.nodes[n]) for n in sorted(read.nodes)), raw.nodes, strict=True
    ):
        if i != j or (len(node.outputs), len(node.inputs)) != (len(outs), len(ins)):
            raise TextUnread("the proof numbers the nodes in another order")
        if kind.replace("ZW", "Z") != _KINDS.get(node.generator_type.name):
            raise TextUnread("the proof is over other generators than the text's")
    wires = {frozenset((_port(w.a, rank), _port(w.b, rank))) for w in read.wires}
    if wires != {frozenset(w) for w in raw.wires}:
        raise TextUnread("the proof is over other wires than the text's")
    if [_port(p, rank) for p in read.boundary_outputs] != raw.outs or [
        _port(p, rank) for p in read.boundary_inputs
    ] != raw.ins:
        raise TextUnread("the proof orders the open legs otherwise")


def _phases(source: str, ending: _Ending) -> tuple[str, str, str]:
    """The phase table with rational values as ``ΦQ``, the parameters it takes, and the names that
    unfold the environment to it."""
    env = re.sub(r"^\{ (.*) with .* \}$", r"\1", _bare(ending.env))
    f = _args(_bare(env))
    while len(f) == 1 and _bare(f[0]) != f[0]:
        f = _args(_bare(f[0]))
    flat = re.search(
        rf"\ndef {f[0]} [^\n]*phase := fun _ _ => 0\b", source.replace("noncomputable ", "")
    )
    if flat:
        return "def ΦQ : ℕ → ℕ → ℚ := fun _ _ => 0", "", f"{f[0]}, ΦQ"
    at = source.find("\nnoncomputable def Φ ", ending.start)
    if at < 0:
        at = source.rfind("\nnoncomputable def Φ ", 0, ending.start)
    if at < 0:
        raise TextUnread("no phase table")
    body = source[at + len("\nnoncomputable def Φ ") : source.index("\n\n", at)]
    named = ""
    if other := re.search(r":= ([\w.]+)\.Φ$", body):
        named = f", {other[0][3:]}"
        at = source.find("\nnoncomputable def Φ ", source.find(f"\nnamespace {other[1]}\n"))
        if f"\nnamespace {other[1]}\n" not in source or at < 0:
            raise TextUnread("no phase table")
        body = source[at + len("\nnoncomputable def Φ ") : source.index("\n\n", at)]
    if f[0].endswith(".env"):
        given, unfold = _args(_bare(f[0][:-4]))[1:], "F, Fam.env, Φ, ΦQ"
    else:
        given, unfold = f[1:], "E, Φ, ΦQ"
    own = dict.fromkeys(re.findall(r"[^\W\d]\w*", body))
    mark = "noncomputable " * any(f"\nnoncomputable def {x} " in source for x in own if x != "Φ")
    return f"{mark}def ΦQ {body.replace('ℝ', 'ℚ')}", " ".join(given), unfold + named


def _chunked(items: Iterable[tuple[str, int, int]]) -> list[list[tuple[str, int, int]]]:
    """``(text, kind, key)`` in runs of one key and at most :data:`PIECE` characters."""
    out: list[list[tuple[str, int, int]]] = []
    size = 0
    for item in items:
        if out and out[-1][0][2] == item[2] and size + len(item[0]) <= PIECE:
            out[-1].append(item)
            size += len(item[0])
        else:
            out.append([item])
            size = len(item[0])
    return out


def _tree(values: Sequence[int], width: int) -> str:
    """``values`` packed at ``width`` bits, 64 a leaf, as a ``Tr``."""
    leaves = [
        sum(v << (width * i) for i, v in enumerate(values[a : a + 64]))
        for a in range(0, max(len(values), 1), 64)
    ]
    size = 1
    while size < len(leaves):
        size *= 2
    leaves += [0] * (size - len(leaves))

    def go(first: int, step: int) -> str:
        if step >= size:
            return f"(.l {hex(leaves[first])})"
        return f"(.n {go(first, 2 * step)} {go(first + step, 2 * step)})"

    return go(0, 1)


def _code(name: str) -> int:
    return int.from_bytes(name.encode(), "big")


def _table(names: Sequence[str], ends: Sequence[tuple[_Port, _Port]], raw: _Raw) -> str:
    """The ``Tab`` that matches the text's names and wires ``ends`` with ``raw``."""
    arity = max(max(len(n[4]), len(n[5])) for n in raw.nodes)
    width = 1 << max(0, (arity - 1).bit_length()) if arity > 1 else 1

    def key(p: _Port) -> int:
        return (2 * p[0] + (not p[1])) * width + p[2]

    bits = (2 * len(raw.nodes) * width).bit_length()
    where = {}
    for j, (a, b) in enumerate(raw.wires):
        where[a, b] = j, 0
        where[b, a] = j, 1
    at = [where[e] for e in ends]
    span = max(1, len(raw.wires)).bit_length()
    back = [0] * len(raw.wires)
    for j, (p, _) in enumerate(at):
        back[p] = j
    name_bits = 8 * max(map(len, names))
    turned = sum(s << j for j, (_, s) in enumerate(at))
    legs = sum(len(n[4]) + len(n[5]) for n in raw.nodes)
    packed = [key(a) + (key(b) << bits) for a, b in raw.wires]
    return (
        f"{{ nm := {_tree([_code(g) for g in names], name_bits)}, nw := {name_bits},\n"
        f"    wk := {_tree(packed, 2 * bits)},\n"
        f"    pi := {_tree([p for p, _ in at], span)},\n"
        f"    ro := {_tree(back, span)},\n"
        f"    sw := {hex(turned)}, P := {width}, K := {bits}, W := {len(raw.wires)}, "
        f"J := {span}, c := {legs} }}"
    )


_LINE = re.compile(r"    ([A-Za-z_]\w*)( = [A-Za-z]\w*\([^\n#]*\n)")
_WIRE = re.compile(r"([A-Za-z_]\w*)\.(out|in)(\d+) -- ([A-Za-z_]\w*)\.(out|in)(\d+)")


@dataclass(frozen=True, slots=True)
class _Lines:
    """A text cut into its lines before the nodes, node lines ``(name, rest)``, wires and lines
    after them."""

    before: str
    nodes: list[tuple[str, str]]
    wires: list[re.Match[str]]
    after: str
    values: list[tuple[str, int]]


def _lines(text: str) -> _Lines | None:
    """``text`` indented by four blanks with its wires on one line; None when it is not
    declarations, nodes of at most ``2 * PIECE`` characters, wires and then the boundary and
    scalar."""
    rows = [f"    {row.strip()}\n" for row in text.splitlines() if row.strip()]
    if any("#" in row or len(row) > 2 * PIECE for row in rows if not row.startswith("    wire ")):
        return None
    node = [_LINE.fullmatch(row) for row in rows]
    first = next((i for i, m in enumerate(node) if m), len(rows))
    last = first
    while last < len(rows) and node[last]:
        last += 1
    stop = last
    while stop < len(rows) and rows[stop].startswith("    wire "):
        stop += 1
    if first == last or last == stop:
        return None
    if any(m for m in node[stop:]) or any(r.startswith("    wire ") for r in rows[stop:]):
        return None
    wires: list[re.Match[str]] = []
    for row in rows[last:stop]:
        for item in row[9:-1].split(", "):
            m = _WIRE.fullmatch(item)
            if m is None:
                return None
            wires.append(m)
    values: list[tuple[str, int]] = []
    for row in rows[:first]:
        word, _, rest = row.strip().partition(" ")
        if word not in ("dim", "count"):
            return None
        for item in rest.split(","):
            v = re.fullmatch(r"\s*(\w+) = (\d+)\s*", item)
            if v is None:
                return None
            values.append((v[1], int(v[2])))
    if any(r.split()[0] not in ("inputs", "outputs", "scalar") for r in rows[stop:]):
        return None
    names = [m for m in node[first:last] if m]
    return _Lines(
        "".join(rows[:first]), [(m[1], m[2]) for m in names], wires, "".join(rows[stop:]), values
    )


def _legs_listed(text: str, raw: _Raw) -> bool:
    """Whether ``text`` has a line for each kind of open leg."""
    words = {row.split()[0] for row in text.splitlines() if row.strip()}
    return ("outputs" in words or not raw.outs) and ("inputs" in words or not raw.ins)


def _pageable(lines: _Lines, raw: _Raw) -> bool:
    """Whether the pieces cover ``lines``: no weights, and a line for each kind of open leg."""
    return all(n[1] != "ZW" for n in raw.nodes) and _legs_listed(lines.after, raw)


def _names_differ(names: Sequence[str]) -> str:
    """The proof of ``Legs``: by the names' order in the text when they increase as
    numbers, else by their sorted order."""
    codes = [_code(n) for n in names]
    if all(a < b for a, b in itertools.pairwise(codes)):
        return ".of_rise krfl"
    order = sorted(range(len(codes)), key=codes.__getitem__)
    back = [0] * len(order)
    for j, i in enumerate(order):
        back[i] = j
    width = len(order).bit_length()
    return f".of_rank {width}\n    {_tree(order, width)}\n    {_tree(back, width)}\n    krfl"


_Kind = tuple[str, int, int, tuple[int, ...], tuple[int, ...]]


def _paged(i: int, lines: _Lines, raw: _Raw, ending: _Ending, phase: str) -> str:
    """The Lean text of side ``i`` by pieces."""
    tag, page = f"T{i}", f"TP{i}"
    dia, env = ending.diagrams[i], ending.env
    name = _bare(dia)
    rank = {n: j for j, (n, _) in enumerate(lines.nodes)}
    kinds: dict[tuple[str, _Kind], int] = {}
    rows = []
    for (label, rest), node in zip(lines.nodes, raw.nodes, strict=True):
        form = (rest, (*node[1:4], tuple(node[4]), tuple(node[5])))
        rows.append((f"    {label}{rest}", kinds.setdefault(form, len(kinds)), len(label)))
    forms: dict[tuple[int, str, int, str], int] = {}
    ends = []
    cuts = []
    count = len(lines.wires)
    for j, w in enumerate(lines.wires):
        ends.append(
            ((rank[w[1]], w[2] == "out", int(w[3])), (rank[w[4]], w[5] == "out", int(w[6])))
        )
        close = ", " if j < count - 1 else "\n"
        shape = (len(w[1]), f".{w[2]}{w[3]} -- ", len(w[4]), f".{w[5]}{w[6]}{close}")
        if j < count - 1:
            cuts.append((w[0] + close, forms.setdefault(shape, len(forms)), 0))
        else:
            tail, last = w[0] + close, shape
    if not forms:
        raise TextUnread("one wire only")
    node_runs, wire_runs = _chunked(rows), _chunked(cuts)
    nn = [f"{tag}_n{j}" for j in range(len(node_runs))]
    wn = [f"{tag}_w{j}" for j in range(len(wire_runs))]
    out = [f"\n/-- The start of the text of side {i}. -/\ndef {tag}_a : String := "]
    out.append(_quote(lines.before) + "\n")
    for label, run in zip([*nn, *wn], [*node_runs, *wire_runs], strict=True):
        out.append(f"\ndef {label} : String := {_quote(''.join(x[0] for x in run))}\n")
    out.append(f"\ndef {tag}_z : String := {_quote(tail)}\n")
    out.append(f"\ndef {tag}_b : String := {_quote(lines.after)}\n")

    def listed(items: Iterable[object]) -> str:
        return "[" + ", ".join(map(str, items)) + "]"

    out.append(
        f"\n/-- The text of side {i}: its pieces in order. -/\ndef {tag} : String :=\n"
        f'  String.join ({tag}_a :: ({listed(nn)} ++ "    wire " :: '
        f"(({listed(wn)} ++ [{tag}_z]) ++ [{tag}_b])))\n"
    )
    ps = listed(f"({_code(a)}, {v})" for a, v in lines.values)
    tails = listed(_quote(rest) for rest, _ in kinds)
    nodes = listed(f"⟨0, .{k}, {d}, {p}, {list(o)}, {list(n)}⟩" for _, (k, d, p, o, n) in kinds)
    out.append(f"\ndef {page}_ps : List (ℕ × ℕ) := {ps}\n")
    out.append(f"\ndef {page}_tails : List String := {tails}\n")
    out.append(f"\ndef {page}_nodes : List DNode := {nodes}\n")
    names = [n for n, _ in lines.nodes]
    out.append(f"\ndef B{i} : Tab :=\n  {_table(names, ends, raw)}\n")
    for (_, held), j in kinds.items():
        kind, d, p = held[0], held[1], held[2]
        if kind in ("Z", "X"):
            out.append(f"""
def {page}_{j} : Tm := tm% {page}_ps {page}_tails {page}_nodes {j}

theorem {page}_{j}_p :
    ∀ p ∈ [((false, {page}_{j}.es.getD [], 0, {d}, {p}) : PhC)], PhC.OK {env} p := by
  {phase}
""")
            ph = f"TPh.zx (by decide) (by decide) ({page}_{j}_p _ List.mem_cons_self)"
        else:
            out.append(f"\ndef {page}_{j} : Tm := tm% {page}_ps {page}_tails {page}_nodes {j}\n")
            ph = "⟨rfl, rfl, by decide⟩" if kind in ("B", "S") else "trivial"
        out.append(f"""
theorem {page}_{j}_ok : TmOK {page}_ps {page}_{j} :=
  ⟨krfl, fun _ _ _ => param_nil krfl, krfl, rfl⟩

theorem {page}_{j}_e : TmE {env} {page}_{j} := ⟨rfl, rfl, rfl, rfl, by decide, {ph}⟩
""")

    def every(suffix: str) -> str:
        heads = "".join(f"(List.forall_mem_cons.2 ⟨{page}_{j}{suffix}, " for j in kinds.values())
        return heads + "by simp" + "⟩)" * len(kinds)

    def written(f: tuple[int, str, int, str]) -> str:
        return f"ws% {f[0]} {_quote(f[1])} {f[2]} {_quote(f[3])}"

    np = listed(
        f"⟨num% {t}, {r[0][2]}, {listed(x[1] for x in r)}⟩"
        for t, r in zip(nn, node_runs, strict=True)
    )
    wp = listed(
        f"⟨num% {t}, {listed(x[1] for x in r)}⟩" for t, r in zip(wn, wire_runs, strict=True)
    )
    first, *rest_forms = forms
    out.append(f"""
noncomputable def {page} : ℕ → Tm := sel {page}_0 {listed(f"{page}_{j}" for j in kinds.values())}

def {page}z : Ws := {written(last)}

def {page}w0 : Ws := {written(first)}

def {page}wl : List Ws := {page}w0 :: {listed(written(f) for f in rest_forms)}

noncomputable def {page}w : ℕ → Ws := sel {page}w0 {page}wl

def {page}np : List NP := {np}

def {page}wp : List WP := {wp}
""")
    for t in (*nn, *wn, f"{tag}_z"):
        out.append(f"\ntheorem {t}_pc : Pc {t} (num% {t}) := ⟨chars% {t}, krfl, krfl⟩\n")

    def each(labels: Sequence[str]) -> str:
        return "".join(f".cons {t}_pc (" for t in labels) + ".nil" + ")" * len(labels)

    start = "Pre.nil"
    if lines.before:
        start = f"{tag}_a_ok"
        out.append(
            f"\ntheorem {start} : Pre {page}_ps {tag}_a :=\n"
            f"  Pre.of (toks% {tag}_a) (l := chars% {tag}_a) krfl krfl\n"
        )
    fits = "w.a.lx [.p 45, .p 45] = true ∧ w.b.lx [.p 44] = true"
    out.append(f"""
theorem {tag}_L : Legs B{i} {name} := {_names_differ(names)}

theorem {tag}_N : goNP B{i}.ν {page} {page}np {name}.nodes = true := krfl

theorem {tag}_W : goWP B{i}.ν B{i}.pk B{i}.π B{i}.ρ B{i}.s B{i}.P B{i}.K B{i}.W {page}w {page}z
    (num% {tag}_z) {page}wp 0 = true := krfl

theorem {tag}_b_ok : Post {page}_ps B{i}.ν {name} (scz% {page}_ps {tag}_b) (ioz% {page}_ps {tag}_b)
    (usz% {tag}_b) {tag}_b := ⟨chars% {tag}_b, krfl, krfl⟩

theorem {page}w_all : ∀ w ∈ {page}wl, {fits} := by
  have : ({page}wl.all fun w => w.a.lx [.p 45, .p 45] && w.b.lx [.p 44]) = true := krfl
  simpa only [List.all_eq_true, Bool.and_eq_true] using this

theorem {page}w_ok : ∀ i, ({page}w i).a.lx [.p 45, .p 45] = true ∧
    ({page}w i).b.lx [.p 44] = true :=
  fun i => sel_all (p := fun w => {fits}) (d := {page}w0)
    ({page}w_all {page}w0 (List.mem_cons_self (a := {page}w0))) {page}wl {page}w_all i

theorem {tag}_side : Side false false {name}.outs.length {tag} {env}
    (totL (scz% {page}_ps {tag}_b) []) {name} :=
  side_page (ps := {page}_ps) (T := B{i}) (tb := {page}) (wb := {page}w) (z := {page}z) {name}_chk
    (sel_all (p := TmOK {page}_ps) {page}_0_ok _ {every("_ok")})
    (sel_all (p := TmE {env}) {page}_0_e _ {every("_e")})
    {page}w_ok ⟨krfl, krfl⟩ {tag}_L {tag}_N ({each(nn)}) {tag}_W ({each(wn)}) {tag}_z_pc
    {start} {tag}_b_ok krfl (by decide) (by decide) (by decide) rfl
""")
    return "".join(out)


def _read(
    i: int,
    text: str,
    source: str,
    ending: _Ending,
    doubled: tuple[bool, bool],
    phase: str,
    at: _At,
) -> str:
    """The Lean text of side ``i`` read character by character, its open names at ``at``;
    ``doubled``: whether the pair and this side hold a discard."""
    dia, env = ending.diagrams[i], ending.env
    parts = _args(_bare(dia))
    name, _, form = parts[0].partition(".")
    both, own = (str(x).lower() for x in doubled)
    classes = f"(cls% {both} T{i} {name})"
    lists = f"(scs% T{i}) (ecs% T{i})"
    given = f"{lists} {both} {own} {name}"
    total = f"totL {lists}"
    value = f"({total} * (starRingEnd ℂ) ({total}))" if doubled[0] else f"({total})"
    outs = f"(outs% {both} T{i})"
    target = f"({dia})" if parts[1:] else name
    keys = ""
    well = f"{name}_ok.1" if f"theorem {name}_ok " in source else "(by decide +kernel)"
    well = f"(Diagram.WF_of_WFb {well})"
    if form not in ("", "expand", "expandK", "expandKs", "expandOpen"):
        raise TextUnread(f"the proof expands a diagram by {form}")
    if form == "expandOpen":
        chain, copies = parts[1], parts[2]
        outs = f"(outc% {name} {chain} {copies})"
        check = f"chkO (legs% {name}) {outs} {copies} {env}"
        given += f" {chain}"
        side = f"sideO_ok {at.codes(i)} (by decide +kernel) (fun _ => rfl)"
    elif form == "" or not _raw(source[ending.start :], name).boxes:
        check = f"chkP (tab% {both} T{i} {name}) (Env.dimv {env})"
        side = (
            f"sideP_ok {at.codes(i)} {name}_chk"
            if form == ""
            else f"sideN_ok {at.codes(i)} {well} (by decide +kernel)"
        )
    else:
        check = f"chkB (legs% {name}) {outs} {env}"
        side = f"sideB_ok {at.codes(i)} {well}"
        if form == "expandKs":
            target = f"({name}.expandK {parts[2]})"
            keys = f"\ntheorem T{i}_keys : {_bare(parts[1])} = {name}.keySig := by decide +kernel\n"
        elif form == "expand":
            target = f"({name}.expandK {parts[1]})"
            copied = f"{{ {env} with mult := {parts[1]} }}"
            check = f"chkB (legs% {name}) {outs} {copied}"
            side = f"sideB_ok (E := {copied}) {at.codes(i)} {well}"
            keys = (
                f"\ntheorem T{i}_keys :\n    {_bare(dia)} = {name}.expandK {parts[1]} := by\n"
                "  decide +kernel\n"
            )
    direct = f"kdbl% T{i}" if doubled[0] and check.startswith("chkP ") else "krfl"
    return f"""
/-- The text of side {i}. -/
def T{i} : String := {_quote(text)}

{at.head(i)}theorem T{i}_chars : T{i} = String.ofList (chars% T{i}) := krfl

theorem T{i}_phases : ∀ p ∈ {classes}, PhC.OK {env} p := by
  {phase}

/-- What the text of side {i} says. -/
def T{i}_src : ArchytasZX.Read.Src := src% T{i}

theorem T{i}_read : {at.read} (chars% T{i}) = some T{i}_src :=
  kread% T{i}

theorem T{i}_src_chk : {check} {classes} {given}
    (some T{i}_src) = true := {direct}

theorem T{i}_chk : {check} {classes} {given}
    ({at.read} (chars% T{i})) = true :=
  chk_of (f := {check} {classes} {given}) T{i}_read T{i}_src_chk

theorem T{i}_side : {at.side} {both} {own} {outs} T{i} {env}
    {value} {target} :=
  {side} T{i}_phases rfl T{i}_chars T{i}_chk
{keys}"""


@dataclass(frozen=True, slots=True)
class _At:
    """The values at which texts with open names are read."""

    point: tuple[tuple[str, int], ...]

    @property
    def values(self) -> str:
        """The values as ``SameAt`` takes them; empty without any."""
        rows = ", ".join(f'("{x}", {v})' for x, v in self.point)
        return f"[{rows}]" if rows else ""

    @property
    def said(self) -> str:
        """The values in words."""
        return "".join(
            " at " * (not i) + ", " * (i > 0) + f"{x} = {v}" for i, (x, v) in enumerate(self.point)
        )

    @property
    def side(self) -> str:
        """The statement of a side without its arguments."""
        return f"SideAt {self.values}" if self.point else "Side"

    @property
    def read(self) -> str:
        """The reader on characters."""
        rows = ", ".join(f"({int.from_bytes(x.encode(), 'big')}, {v})" for x, v in self.point)
        return f"readC [{rows}]" if rows else "readL"

    @property
    def used(self) -> str:
        """The proof that one of the texts uses each name."""
        return used_names([x for x, _ in self.point]) if self.point else "rfl rfl"

    def codes(self, i: int) -> str:
        """The proof that the names have their codes."""
        return f"T{i}_codes" if self.point else "rfl"

    def head(self, i: int) -> str:
        """The values for the elaborators and the codes of the names."""
        if not self.point:
            return ""
        return (
            f"/-- The values at which side {i} is read. -/\n"
            f"def T{i}_at : List (String × ℕ) := {self.values}\n\n"
            f"theorem T{i}_codes :\n"
            f"    codes {self.values} = some {self.read.removeprefix('readC ')} := krfl\n\n"
        )


def _statements(text: str) -> list[str]:
    """The statements of ``text``, one line or several on a line."""
    return re.split(r"[\n;]", text)


def _declared(texts: Sequence[str]) -> list[str]:
    """The names in the ``dim`` and ``count`` statements of ``texts``."""
    rows = [
        m[1]
        for text in texts
        for row in _statements(text)
        if (m := re.fullmatch(r"\s*(?:dim|count)\s+(.*)", row))
    ]
    return list(
        dict.fromkeys(item.partition("=")[0].strip() for row in rows for item in row.split(","))
    )


def _open_values(
    texts: Sequence[str],
    point: Mapping[str, int],
    known: Mapping[str, int],
    given: Sequence[Mapping[str, int]],
    given_only: bool = False,
) -> tuple[tuple[str, int], ...]:
    """The names that ``texts`` leave open with their values in ``point``, else in ``known``;
    ``given`` has the sizes of each side, ``given_only`` whether the proof ends at numbers."""
    free = [
        name.strip()
        for text in texts
        for row in _statements(text)
        if (m := re.fullmatch(r"\s*(?:dim|count)\s+(.*)", row))
        for name in m[1].split(",")
        if "=" not in name
    ]
    fixed: dict[str, list[int]] = {}
    for sizes in given:
        for x, v in sizes.items():
            fixed.setdefault(x, []).append(v)
    if both := fixed.keys() & set(free):
        raise TextUnread(f"one text alone gives {', '.join(sorted(both))}")
    if other := [x for x, v in fixed.items() if x in point and point[x] not in v]:
        x = other[0]
        at = " and ".join(str(v) for v in dict.fromkeys(fixed[x]))
        raise TextUnread(f"the proof is at {x} = {point[x]}, the texts at {x} = {at}")
    point = {**{x: known[x] for x in free if x in known}, **point}
    if missing := [x for x in free if x not in point]:
        if not point:
            unsaid = ", ".join(sorted(set(missing)))
            if given_only:
                raise TextUnread(
                    f"the proof is only at given sizes, and a text leaves {unsaid} open"
                )
            raise TextUnread(f"the proof does not speak of {unsaid}, which a text leaves open")
        raise TextUnread(f"the proof gives no value of {', '.join(sorted(set(missing)))}")
    return tuple((x, point[x]) for x in dict.fromkeys(free))


def _copied(i: int, text: str, ending: _Ending, phase: str, point: _At, moved: bool) -> str:
    """The Lean text of side ``i`` against a diagram that has every box copied; ``moved``: whether
    that lists its nodes out of order."""
    name, env = _bare(ending.diagrams[i]), ending.env
    well = f"{name}_chk"
    side, held = "sideU_ok", name
    given = ""
    if moved:
        side, held = "sideV_ok", f"S{i}"
        given = f"/-- {name}, its nodes in order. -/\ndef S{i} : Diagram :=\n"
        given += f"  reord (sort% {name}) {name}\n\n"
        well = "(by decide +kernel) (Diagram.WF_of_WFb (by decide +kernel))"
    at = f"false T{i} {held} (Env.dimv {env})"
    lists = f"(scs% T{i}) (ecs% T{i})"
    check = f"chkCopy (tabU% {at}) (pick% {at}) (Env.dimv {env}) (clsU% {at}) {lists} false false"
    check = f"{check}\n    {held}"
    return f"""
/-- The text of side {i}. -/
def T{i} : String := {_quote(text)}

{point.head(i)}{given}theorem T{i}_chars : T{i} = String.ofList (chars% T{i}) := krfl

theorem T{i}_phases : ∀ p ∈ (clsU% {at}), PhC.OK {env} p := by
  {phase}

/-- What the text of side {i} says. -/
def T{i}_src : ArchytasZX.Read.Src := src% T{i}

theorem T{i}_read : {point.read} (chars% T{i}) = some T{i}_src := krfl

theorem T{i}_src_chk : {check} (some T{i}_src) = true := krfl

theorem T{i}_chk : {check} ({point.read} (chars% T{i})) = true :=
  chk_of (f := {check}) T{i}_read T{i}_src_chk

theorem T{i}_side : {point.side} false false {name}.outs.length T{i} {env}
    (totL {lists}) {name} :=
  {side} {point.codes(i)} {well} T{i}_phases rfl T{i}_chars T{i}_chk
"""


def _imported(source: str, module: str) -> str:
    """``source`` with ``import module`` as its first import."""
    at = re.search(r"^import ", source, re.MULTILINE)
    if at is None:
        raise TextUnread("an export without imports")
    return f"{source[: at.start()]}import {module}\n{source[at.start() :]}"


def with_text(
    source: str, left: Diagram, right: Diagram, where: Mapping[str, object] | None = None
) -> str:
    """``source`` ending in ``main_text`` over the block texts of ``left`` and ``right``;
    TextUnread when the export or a text is not covered."""
    from archytaszx.diagram.mixed import discards, double
    from archytaszx.repl.blocktext import BlockTextError, reads_as, source_text
    from archytaszx.repl.generaldsl import is_general
    from archytaszx.repl.parser import parse_dsl

    if "\naxiom " in source:
        raise TextUnread("the export rests on axioms")
    given_l, given_r = (
        {str(s): v for s, v in side.parameters.items() if isinstance(v, int)}
        for side in (left, right)
    )
    values = {s: v for s, v in {**given_l, **given_r}.items() if v == given_r.get(s, v)}
    texts, origins = [], []
    typed_as: list[str | None] = []
    for pair_side in (left, right):
        try:
            text = source_text(pair_side)
            typed = _plain(text)
            if is_general([row.strip() for row in _statements(typed) if row.strip()]):
                raise TextUnread(GENERAL_TEXT)
            origins.append(_origin(pair_side, text, typed))
            if full_text(_closed(typed)) != _closed(full_text(typed)):
                raise TextUnread("a generator without its dimension has a blank before its bracket")
            if (full := full_text(text)) != typed and reads_as(full, pair_side):
                typed = full
                origins[-1] += ", its omitted dimension filled in"
            texts.append(typed)
            whole_text = text == pair_side.source and full_text(text) == typed
            if whole_text and re.search(r"[^\n -~]", text) and not reads_as(typed, pair_side):
                raise TextUnread("a comment has characters that end a line")
            typed_as.append(text if whole_text and text.rstrip("\n") + "\n" != typed else None)
        except BlockTextError as exc:
            raise TextUnread(str(exc)) from exc
    declared = [*_declared(texts), *given_l, *given_r]
    spelt = _spelt(declared, parameter_name)
    source, point = at_point(source, spelt)
    source = _kept_names(source)
    worded = "\ndef idxL " in source
    if worded:
        try:
            spelt = open_names(texts)
        except Unworded as exc:
            raise TextUnread(str(exc)) from exc
    known = {x: v for x, v in (where or {}).items() if isinstance(v, int) and v >= 0}
    written = {int(x) for text in texts for x in re.findall(r"\d+", text)}
    ending = _ending(source, values, spelt, written)
    held = [bool(discards(pair_side)) for pair_side in (left, right)]
    if worded:
        return _with_typed(_worded(source, ending, texts, any(held), origins), typed_as)
    if ending.free is not None:
        return _with_typed(_open(source, ending, texts, (held[0], held[1]), origins), typed_as)
    only = "\ntheorem main_at" in source
    at = _At(_open_values(texts, point, known, (given_l, given_r), only))
    _named(texts, dict(at.point))
    phases, given, unfold = _phases(source, ending)
    phase = f"text_phases ({f'ΦQ {given}' if given else 'ΦQ'}) [{unfold}]"
    if any("weight" in text for text in texts):
        used = [x for x in ("Δ", "Ψ", "A") if f"def {x} " in source[ending.start :]]
        names = ", ".join([*unfold.split(", ")[:-1], *used])
        phase = f"{phase.replace('text_phases', 'text_weights_form {}')} [{names}]"
    out = [ending.head, f"\n/-- The phases, rational. -/\n{phases}\n"]
    keyed = []
    modules = ["ReadPage"]
    phase_of = phase
    levels = 0
    for i, text in enumerate(texts):
        _covered(text, dict(at.point))
        read = parse_dsl(text)
        levels += _phase_levels(text, read, at)
        if levels > MOST_READ:
            raise TextUnread(f"the phases are read at more than {MOST_READ} levels in all")
        name, _, form = _args(_bare(ending.diagrams[i]))[0].partition(".")
        raw = _raw(source[ending.start :], name)
        moved = [n[0] for n in raw.nodes] != sorted(n[0] for n in raw.nodes)
        phase = phase_of.replace("{}", str(_weights(text, read, source[ending.start :], raw, at)))
        if form == "" and f"theorem {name}_chk " not in "".join([source, *out]) and not moved:
            out.append(_wire_check(name, i, raw))
            modules.append("BridgeRuns")
        if form == "" and not raw.boxes and (read.bang_boxes or moved):
            if any(held):
                raise TextUnread("a repeat or chain in a text with discards")
            out.append(_copied(i, text, ending, phase, at, moved))
            modules.append("ReadPerm")
            continue
        if any(held) and any(not box.is_node_scope for box in read.bang_boxes.values()):
            raise TextUnread("a repeated leg in a text with discards")
        _agree(double(read) if any(held) else read, raw)
        plain = form == "" and not any(held) and not at.values
        lines = _lines(text) if plain and len(text) > READ_MOST else None
        if lines is not None and _pageable(lines, raw):
            out.append(_paged(i, lines, raw, ending, phase))
            continue
        listed = _legs_listed(text, raw)
        most = READ_LIMIT if listed else READ_LIMIT_UNLISTED
        if len(text) > most:
            unlisted = "" if listed else " without the lines inputs and outputs"
            size = f"side {i} has {len(text)} characters"
            raise TextUnread(f"{size}, more than the {most} read in one piece{unlisted}")
        out.append(_read(i, text, source, ending, (any(held), held[i]), phase, at))
        if form in ("expand", "expandKs"):
            keyed.append(f"T{i}_keys")
    _marked(out, origins)
    out.append("\n/-- The export at the texts' values. -/\ntheorem main_here :\n")
    out.append(f"    {ending.stated} :=\n  {ending.proof}\n")
    proof = "main_here"
    if keyed:
        proof = f"(by have h := {proof}; rw [{', '.join(keyed)}] at h; exact h)"
    last = _DIFFER if ending.differ else _SAME
    modules.append("ReadForm")
    named = [
        x
        for x in re.findall(r"\ndef (\w+) [^\n]*: ℂ :=", source.replace("noncomputable ", ""))
        if re.search(rf"\b{x}\b", " ".join(ending.scalars))
    ]
    opened = f"simp only [{', '.join(named)}]; " if named else ""
    scal = [
        (opened if any(x in s for x in named) else "")
        + _fixed_tactic(text, _written(source, s, named), dict(at.point), any(held))
        for text, s in zip(texts, ending.scalars, strict=True)
    ]
    out.append(
        last.format(
            proof=proof,
            space=ending.space,
            left=scal[0],
            right=scal[1],
            said=f"The two texts are read{at.said} and are {_KINDS_OF[ending.differ]}",
            same=f"SameAt {at.values}" if at.values else "Same",
            differ=f"DifferAt {at.values}" if at.values else "Differ",
            used=at.used,
            how=(_BY_SIZE if _by_size(source) else _BY_VALUE).format(at.used, proof, *scal),
        )
    )
    source = source.rstrip() + "\n"
    stop = source.rindex(f"\nend {ending.space}\n")
    whole = source[:stop] + "\n" + "".join(out) + source[stop + len(f"\nend {ending.space}\n") :]
    for module in dict.fromkeys(modules):
        whole = _imported(whole, f"ArchytasZX.{module}")
    return _with_typed(whole, typed_as)


def _closed(text: str) -> str:
    """``text`` without the blanks between a generator and its bracket."""
    return re.sub(r"\b(Z|X|W|G|F|T|Ti) +\(", r"\1(", text)


def _with_typed(source: str, typed: Sequence[str | None]) -> str:
    """:func:`~archytaszx.semantics.lean_typed.with_typed` with its import."""
    whole = with_typed(source, typed, _quote)
    return whole if whole == source else _imported(whole, "ArchytasZX.ReadTyped")


def _marked(out: list[str], origins: Sequence[str]) -> None:
    """Writes into the comments of ``out`` where the two texts come from."""
    for i, origin in enumerate(origins):
        mark = f"/-- The text of side {i}"
        k = next(k for k, part in enumerate(out) if mark in part)
        out[k] = out[k].replace(mark, f"{mark}, {origin}", 1)


def _open(
    source: str,
    ending: _Ending,
    texts: Sequence[str],
    held: tuple[bool, bool],
    origins: Sequence[str],
) -> str:
    """:func:`with_text` for texts that leave names open."""
    from archytaszx.diagram.mixed import double
    from archytaszx.repl.parser import parse_dsl

    free = ending.free
    assert free is not None
    if ending.differ:
        raise TextUnread("a refutation at open names")
    chained = any(re.search(_LINKED, x) for x in ending.diagrams)
    if any("scal cal " in x for x in ending.scalars):
        raise TextUnread("the scalars are read from a table by the residue of the count")
    by_copy = joined(ending.env)
    if by_copy is not None:
        if not chained:
            raise TextUnread("phases by copy without a repeated part")
        ending = replace(ending, env=by_copy.at("(0 : ℕ)"))
    if chained:
        unfold = _args(_bare(ending.env))[0]
        if unfold == "cal.env":
            unfold = "Cal.env, Cal.at_, cal"
    else:
        unfold = f"{_phases(source, ending)[2].removesuffix(', ΦQ')}, Δ"
    if "Fam.env" in unfold:
        unfold += ", Fam.dimv"
    if "\ndef bundL " in source:
        unfold += ", bundL, List.lookup, ksOf, List.getD"
    out = [ending.head]
    _unsaid(texts, free.names)
    _named(texts, free.names)
    free = _with_numbers(free, texts)
    proved = _linked_sizes(source, ending) if chained else _proof_sizes(source, ending)
    modules = ["ReadSym", "ReadCal"] if "cal.env []" in ending.env else ["ReadSym"]
    marked = []
    whole_free = free
    copied_mix = any(held) and any(re.search(r"\.expandKs?\b", x) for x in ending.diagrams)
    keyed = False
    open_chains: list[Chained] = []
    linked_mix = any(held) and all(re.search(_LINKED, x) for x in ending.diagrams)
    for i, typed in enumerate(texts):
        text, free, name_of = typed, whole_free, indices(typed) if by_copy is not None else []
        if name_of:
            if len(name_of) > 1:
                raise TextUnread("boxes with different index names")
            if name_of[0] in free.names:
                raise TextUnread("an index with the name of a size")
            held_numbers = {int(x) for x in re.findall(r"\d+", typed)}
            text, free = bare(typed), with_index(free, name_of[0], held_numbers)
        _sizes_covered(text)
        for values in (dict(zip(free.names, free.numbers, strict=True)), free.least):
            _covered(text, values, free.positive)
        _powers_covered(text)
        _sizes_proved(text, values, free, proved)
        if "weight" in text:
            raise TextUnread("weights in a text with open names")
        read = parse_dsl(typed)
        parts = _args(_bare(ending.diagrams[i]))
        name, _, form = parts[0].partition(".")
        chain = None
        if re.search(_LINKED, ending.diagrams[i]):
            if any(held) and not linked_mix:
                raise TextUnread("a chain against a side without one in a text with discards")
            if linked_mix and by_copy is not None:
                raise TextUnread("a phase by copy in a text with discards")
            rows = (by_copy.shared, by_copy.own) if by_copy is not None and name_of else None
            if linked_mix:
                open_chains.append(_open_chain(source, i, ending, read, free, unfold))
                said = _written(
                    source, ending.scalars[i], [used := _args(_bare(ending.scalars[i]))[0]]
                )
                opened = f"unfold {used}\n  " if said != ending.scalars[i] else ""
                out.append(
                    side(
                        i,
                        _quote(text),
                        free,
                        ending.env,
                        (open_chains[-1].base, "", ""),
                        True,
                        (True, held[i]),
                        unfold,
                        ending.scalars[i],
                        opened + _scalar_tactic(text, said, free, True),
                        open_chain=open_chains[-1],
                    )
                )
                continue
            chain = _chain(source, i, _bare(ending.diagrams[i]), read, rows)
            name, form = chain.base, ""
            modules += ["ReadSymFam", "ReadFitDim"]
        if form not in ("", "expandK") and not (copied_mix and form == "expandKs" and i == 1):
            raise TextUnread(f"the proof expands a diagram by {form} at open names")
        raw = _raw(chain.defined if chain and chain.defined else source[ending.start :], name)
        _agree(double(read) if any(held) else read, raw)
        if chained and (chain is None or chain.bare):
            if f"\ntheorem {name}_ok " in source:
                raise TextUnread("the proof has a side of another form")
            out.append(f"\ntheorem {name}_ok : {name}.WFb ∧ True := ⟨by decide +kernel, trivial⟩\n")
        opened_side = None
        if copied_mix:
            if by_copy is not None:
                raise TextUnread("a phase by copy in a text with discards")
            boxes = re.search(
                rf"^def {name} : Diagram :=\n.*?^    boxes := (.*?) \}}$",
                source[ending.start :],
                re.MULTILINE | re.DOTALL,
            )
            if boxes is None or "\n\n" in boxes[0] or not form:
                raise TextUnread("a side without copies in a text with discards")
            whole_raw = (raw.nodes, raw.wires, (raw.outs, raw.ins), boxes[1])
            vars_ = (" ".join(free.bound), free.binder)
            try:
                opened_side = traced(i, read, whole_raw, name, vars_, ending.env, unfold)
            except Undoubled as why:
                raise TextUnread(str(why)) from None
            modules.append("ReadDiscard")
            keyed = form == "expandKs"
        shape = (name, form, " ".join(parts[1:]))
        said = _written(source, ending.scalars[i], [used := _args(_bare(ending.scalars[i]))[0]])
        opened = f"unfold {used}\n  " if said != ending.scalars[i] else ""
        marked.append(bool(name_of))
        if by_copy is not None and name_of:
            if chain is None or not chain.family:
                raise TextUnread("an index that no phase reads")
            tactic = opened + _scalar_tactic(text, said, free, False)
            both = (_quote(typed), _quote(text))
            out.append(copied(i, both, free, by_copy, chain, unfold, ending.scalars[i], tactic))
            continue
        out.append(
            side(
                i,
                _quote(text),
                free,
                ending.env if by_copy is None else by_copy.whole,
                shape,
                raw.boxes > 0,
                (any(held), held[i]),
                unfold if by_copy is None else f"{REDUCED}, {unfold}",
                ending.scalars[i],
                opened + _scalar_tactic(text, said, free, any(held)),
                chain,
                chained,
                opened_side,
            )
        )
    _marked(out, origins)
    if open_chains:
        out.append(closing_chain(whole_free, ending.proof, open_chains, ending.env))
        modules += ["ReadDiscardFam", "ReadFitDim"]
    elif "ReadDiscard" in modules:
        two = [_args(_bare(x))[0].partition(".")[0] for x in ending.diagrams]
        out.append(closing_traced(whole_free, ending.proof, (two[0], two[1]), keyed))
    elif by_copy is None:
        out.append(closing(whole_free, ending.proof))
    else:
        out.append(closing_by(whole_free, ending.proof, (marked[0], marked[1])))
        modules.append("ReadCopy")
    body = source.rstrip()
    end = f"\nend {ending.space}"
    if body.endswith(end):
        body = body[: -len(end)]
    else:
        body += f"\n\nnamespace {ending.space}\n\nopen ArchytasZX\n"
    whole = f"{body}\n{''.join(out)}{end}\n"
    for module in dict.fromkeys(modules):
        whole = _imported(whole, f"ArchytasZX.{module}")
    if "ReadDiscard" in modules:
        whole = header(whole, f"main_text: {CHANNEL}")
    if open_chains:
        whole = header(whole, f"main_text: {CHAIN}")
    return whole


def _open_chain(
    source: str, i: int, ending: _Ending, read: Diagram, free: Open, unfold: str
) -> Chained:
    """Side ``i``, stated as linked copies, its discards open."""
    try:
        whole = copies(source, _bare(ending.diagrams[i]), _args)
        if whole.form != "famExpand" or whole.ring:
            raise TextUnread("discards in a ring or in a chain of another form")
        body = held_definition(source, whole.name, "FamDiagram")
        if re.search(r"^  (?:pairs|dim|legs|ph) := ", body, re.MULTILINE):
            raise TextUnread("discards in copies that differ or are linked in pairs")
        fields = {x: list_field(body, x) for x in ("nodes", "wires", "outs", "ins", "boxes")}
        fields["links"] = list_field(body, "links")
        over = (whole.name, whole.thin, whole.count)
        binder = (" ".join(free.bound), free.binder)
        return chained(i, read, fields, over, binder, ending.env, unfold)
    except (Unlinked, Undoubled) as why:
        raise TextUnread(str(why)) from None


def _worded(
    source: str, ending: _Ending, texts: Sequence[str], mixed: bool, origins: Sequence[str]
) -> str:
    """:func:`with_text` for an export over ``IDiagram`` terms."""
    from archytaszx.repl.parser import parse_dsl

    free = ending.free
    if free is None:
        raise TextUnread("the theorem is over templates and their copies, at given sizes")
    if mixed:
        raise TextUnread("a tree in a text with discards")
    _unsaid(texts, free.names)
    _named(texts, free.names)
    if any(map(nested, texts)):
        return _nested(source, ending, texts, free, origins)
    free = _with_numbers(free, [as_links(x) for x in texts])
    out = [ending.head]
    try:
        for i, typed in enumerate(texts):
            text = as_links(typed)
            if re.search(r"(?:^|[\n;])\s*tree\b", typed) and "copy scalar" in typed:
                raise TextUnread("a copy scalar in a text with a tree")
            if indices(typed) or "phase" in typed or "weight" in typed:
                raise TextUnread("phases in a text whose copies are named by index words")
            _sizes_covered(text)
            for values in (dict(zip(free.names, free.numbers, strict=True)), free.least):
                _covered(without_trees(typed), values, free.positive)
            goal = _bare(ending.diagrams[i])
            of = term(source, goal.partition(".")[0])
            tactic = _scalar_tactic(text, ending.scalars[i], free, False)
            quoted = _quote(typed), _quote(text)
            read = parse_dsl(typed)
            scalar = ending.scalars[i]
            out.append(worded_side(i, quoted, free, ending.env, goal, read, of, scalar, tactic))
    except Unworded as exc:
        raise TextUnread(str(exc)) from exc
    _marked(out, origins)
    out.append(worded_closing(free, ending.proof))
    return _ended(source, ending, out, "ReadTree")


def _ended(source: str, ending: _Ending, out: Sequence[str], module: str) -> str:
    """``source`` over ``IDiagram`` terms with ``out`` at its end."""
    end = f"\nend {ending.space}"
    body = source.rstrip()
    if not body.endswith(end):
        raise TextUnread("the export goes on after its theorem over the diagrams")
    body = _UNPROVED.sub(_PROVED, body[: -len(end)], count=1)
    return _imported(f"{body}\n{''.join(out)}{end}\n", f"ArchytasZX.{module}")


def _nested(
    source: str, ending: _Ending, texts: Sequence[str], free: Open, origins: Sequence[str]
) -> str:
    """:func:`_worded` for texts with pairs, boxes in boxes or a copy index."""
    from archytaszx.repl.parser import parse_dsl

    phases = re.fullmatch(r"\(?powE 2 \((\w+\.\w+) [^()]*\)\)?", ending.env.strip())
    if phases is None or len(free.names) != 1:
        raise TextUnread("the proof is not over one count at dimension 2")
    out, names = [ending.head], []
    try:
        for i, typed in enumerate(texts):
            said = plain_lines(typed)
            fits(parse_dsl(typed))
            sizes_covered(typed)
            phases_covered(typed)
            free_at = _with_numbers(free, [said.text])
            held = {int(x) for x in re.findall(r"\d+", typed)}
            whole = free_at
            for name in (*said.index, *said.inner):
                whole = with_index(whole, name, held)
            goal = _bare(ending.diagrams[i])
            names.append(goal.partition(".")[0])
            space = term_space(source, names[-1])
            if space is None:
                raise TextUnread("the proof is not over one of the fixed families of index words")
            spec = space, phases[1]
            scalars = " * ".join(x for x, _ in _said_scalars(typed, {}))
            tactic = tower_tactic(scalars, ending.scalars[i]) or _scalar_tactic(
                typed, ending.scalars[i], free, False
            )
            quoted, frees = (_quote(typed), _quote(said.text)), (free_at, whole)
            out.append(
                nested_side(
                    i, quoted, said, frees, ending.env, goal, spec, ending.scalars[i], tactic
                )
            )
    except Unworded as exc:
        raise TextUnread(str(exc)) from exc
    _marked(out, origins)
    out.append(nested_closing(free, ending.proof, (names[0], names[1])))
    return _ended(source, ending, out, "ReadWords")


_UNPROVED = re.compile(
    r"The step from the boxed diagrams to idxL and\n[^/]*?n = \d+, \.\.\., \d+\.\n"
)
_PROVED = "main_text at the end proves\n  them to be the copies of the diagram texts.\n"
"""The header's note on idxL and idxR without and with :func:`_worded`."""


_LINKED = r"\.(?:famExpand|expandOpen)\b|\bside[LR]\b"
"""The copies of a side with links."""


def _chain(
    source: str, i: int, term: str, read: Diagram, rows: tuple[int, int] | None = None
) -> Linked:
    """Side ``i``, stated as the linked copies ``term``, with the wires and legs of ``read``;
    ``rows`` as for :func:`linked`."""
    rank = {int(n): j for j, n in enumerate(sorted(read.nodes))}
    wires = [(_port(w.a, rank), _port(w.b, rank)) for w in read.wires]
    outs = [_port(p, rank) for p in read.boundary_outputs]
    ins = [_port(p, rank) for p in read.boundary_inputs]
    try:
        boxes = [read.bang_boxes[b] for b in sorted(read.bang_boxes)]
        links = [(_port(a, rank), _port(b, rank)) for box in boxes for a, b in box.links]
        ring = any(box.cyclic for box in read.bang_boxes.values())
        return linked(source, i, term, (wires, outs, ins, len(rank), links), _args, ring, rows)
    except Unlinked as exc:
        raise TextUnread(str(exc)) from exc


def _linked_sizes(source: str, ending: _Ending) -> list[str]:
    """The sizes of the environment of ``ending`` and its copy counts as Lean terms."""
    head = _args(_bare(ending.env))
    counts = []
    for x in ending.diagrams:
        with contextlib.suppress(Unlinked):
            counts.append(copies(source, _bare(x), _args).count)
    if head[0] == "cal.env":
        listed = re.search(r"\n  dims := \[([\d, ]*)\]\n", source)
        if listed is None:
            raise TextUnread("no table of sizes")
        sizes = [x.strip() for x in listed[1].split(",") if x.strip()]
        return [*sizes, *counts, *(f"({a}) ^ ({b})" for a in sizes for b in counts)]
    at = source.find(f"\nnoncomputable def {head[0]} ", ending.start)
    if at < 0:
        raise TextUnread("no table of sizes")
    body = source[at : source.index("\n\n", at + 1)]
    names = re.findall(r"\((\w+) : [ℕℝ]\)", body.partition(" : Env")[0])
    table = re.search(r"dimv := fun([\s\S]*?),\s+phase", body)
    if table is None:
        raise TextUnread("no table of sizes")
    values = dict(zip(names, head[1:], strict=False))
    rows = [x.strip() for x in re.findall(r"=>([^|]*)", table[1])]
    sizes = [re.sub(r"\b[A-Za-z_]\w*\b", lambda m: values.get(m[0], m[0]), x) for x in rows]
    sizes = [re.sub(r"^\((.*) : ℕ\)$", r"\1", x) for x in sizes]
    return [*sizes, *counts, *(f"({a}) ^ ({b})" for a in sizes for b in counts)]


_TREE = {"+": "add", "*": "mul", "^": "pow", "-": "sub", "var": "name", "/": "div"}


def _as_tree(e: Any) -> Any:
    return (
        tuple(_as_tree(x) for x in (_TREE.get(e[0], e[0]), *e[1:])) if isinstance(e, tuple) else e
    )


def _proof_sizes(source: str, ending: _Ending) -> list[str]:
    """The sizes and counts of the environment of ``ending`` as Lean terms over its variables."""
    head = _args(_bare(ending.env))
    counts: list[str] = []
    if head[0].endswith(".env"):
        listed = re.search(r"\[(.*)\]", _bare(head[1]))
        counts = _listed(listed[1]) if listed else []
        head = _args(_bare(head[0][: -len(".env")]))
    mark = "\ndef Δ "
    at = source.find(mark, ending.start)
    at = source.rfind(mark, 0, ending.start) if at < 0 else at
    if at < 0:
        raise TextUnread("no table of sizes")
    stop = source.index("\n\n", source.index("\n  | _ =>", at))
    first, _, rest = source[at:stop].partition("\n  |")
    names = re.findall(r"\((\w+) : [ℕℝ]\)", first)
    values = dict(zip(names, head[1:], strict=False))
    rows = [row.partition("=>")[2].strip() for row in rest.split("\n  |")]
    sizes = [re.sub(r"\b[A-Za-z_]\w*\b", lambda m: values.get(m[0], m[0]), row) for row in rows]
    return [*sizes, *counts, *(f"({a}) ^ ({b})" for a in sizes for b in counts)]


def _sizes_proved(text: str, values: Mapping[str, int], free: Open, proved: Sequence[str]) -> None:
    """TextUnread for a size of ``text`` that ``text_sizes`` does not find among ``proved``."""
    said: list[Any] = []
    unread(text, values, free.positive, said)
    names = dict(zip(free.bound, free.names, strict=True))
    try:
        missing = missing_size([_as_tree(e) for e in said], proved, names)
    except Uncovered as exc:
        raise TextUnread(f"a size of the text: {exc}") from exc
    if missing:
        raise TextUnread("a size of the text is not written as the proof writes it")


def _sizes_covered(text: str) -> None:
    """TextUnread for a size with a power in an exponent."""
    for row in _statements(text):
        if "scalar" not in row and re.search(r"\^\s*\([^()]*\^|\^\s*\w+\s*\^", row):
            raise TextUnread("a size has a power in an exponent")


def _own_values(text: str) -> dict[str, str]:
    """The numbers that ``text`` gives its names."""
    rows = [row for row in _statements(text) if re.match(r"\s*(dim|count|let)\b", row)]
    return dict(m for row in rows for m in re.findall(r"(\w+)\s*=\s*(\d+)", row))


def _with_numbers(free: Open, texts: Sequence[str]) -> Open:
    """``free`` with numbers at which the powers of ``texts`` can be computed."""
    written = {int(x) for text in texts for x in re.findall(r"\d+", text)}
    small = [n for n in SMALL if n not in written][: len(free.names)]
    for text in texts:
        why = unread(text, dict(zip(free.names, free.numbers, strict=True)), free.positive)
        if TOO_LARGE in (why or ""):
            return replace(free, numbers=tuple(small))
    return free


def _said_scalars(text: str, values: Mapping[str, str]) -> list[tuple[str, str]]:
    """The scalars of ``text`` with their counts, at ``values`` and at its own values."""
    own = {**values, **_own_values(text)}

    def put(value: str) -> str:
        return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: own.get(m[0], m[0]), value.strip())

    counts, scalars = {}, []
    for row in _statements(text):
        if m := re.match(r"\s*repeat\s+(?:literal\s+)?([^:]*?)\s+as\s+(\w+)", row):
            counts[m[2]] = put(m[1])
        elif m := re.match(r"\s*scalar\s+(.*)", row):
            scalars.append((put(m[1]), "1"))
        elif m := re.match(r"\s*copy\s+scalar\s+(\w+)\s*:\s*(.*)", row):
            if m[1] not in counts:
                raise TextUnread(f"no repeated part {m[1]} before its scalar")
            scalars.append((put(m[2]), counts[m[1]]))
    return scalars


def _written(source: str, scalar: str, names: Sequence[str]) -> str:
    """``scalar`` with the export's definitions ``names`` written out."""
    plain = source.replace("noncomputable ", "")
    for x in names:
        found = re.search(rf"\ndef {x} ([^\n]*?): ℂ :=\s*([\s\S]*?)\n\n", plain)
        said = _args(_bare(scalar))
        if found is None or said[0] != x:
            continue
        binders = _split_binders(found[1])[0] if found[1].strip() else []
        given = dict(zip([y for ys, _ in binders for y in ys], said[1:], strict=False))
        scalar = f"({_substituted(found[2], given)})"
    return scalar


def _fixed_tactic(text: str, scalar: str, point: Mapping[str, int], doubled: bool) -> str:
    """The tactic that proves ``text``'s scalar, its open names at ``point``, to be ``scalar``;
    TextUnread without one."""
    scalars = _said_scalars(text, {x: str(v) for x, v in point.items()})
    try:
        return form_tactic(scalars, scalar, doubled)
    except Uncovered as exc:
        said = " * ".join(x for x, _ in scalars) or "1"
        raise TextUnread(f"the scalar {said} is of a form that is not covered: {exc}") from exc


def _node_size(node: Node, read: Diagram, values: Mapping[str, int]) -> int | None:
    """The dimension of a leg of ``node`` at ``values`` and at the numbers ``read`` holds; None
    when it stays open."""
    size = (*node.inputs, *node.outputs)[0].dim.to_sympy()
    given = {**read.parameters, **values}
    size = size.subs({x: given.get(str(x), x) for x in size.free_symbols})
    return int(size) if size.is_Integer else None


def _phase_levels(text: str, read: Diagram, at: _At) -> int:
    """The levels at which Lean evaluates the phases of ``read``, once per operation of a rule."""
    values = {**dict(at.point), **{x: int(v) for x, v in _own_values(text).items()}}
    held = set()
    for node in read.nodes.values():
        if node.phase is not None and not node.phase.is_zero:
            size = _node_size(node, read, values)
            if size is not None:
                held.add((str(node.phase), size))
    listed = re.compile(r"\(\{\d")
    return sum(n * (1 if listed.search(x) else 1 + len(re.findall(r"[-+*/]", x))) for x, n in held)


def _table_weights(source: str) -> dict[str, str]:
    """The weights that ``source`` writes by a table of phases and one of factors, by level."""
    atoms = re.search(r"\nnoncomputable def A : ℕ → ℂ\n([\s\S]*?)\n\n", source)
    factors = dict(re.findall(r"  \| (\d+) => (.*)", atoms[1] if atoms else ""))
    phases = {
        i: ([int(x) for x in re.findall(r"\d+", entries)], m)
        for i, entries, m in re.findall(
            r"\n  \| (\d+) => fun v => \(*\[([\d, ]*)\] : List ℕ\)\.getD v 0 : ℕ\)"
            r"(?: : ℝ\))? / \(\((\d+) : ℕ\) : ℝ\)",
            source,
        )
    }
    row = re.compile(
        r"\n  \| (\d+) => fun v => (.*) \* ex \(Φ \1 v\)"
        r"(?: \* \(\(\((.*) : List \(List ℕ\)\)\.getD v \[\]\)\.map A\)\.prod)?(?=\n)"
    )
    out = {}
    for i, factor, table in row.findall(source):
        turns, m = phases.get(i, ([], "1"))
        lists = [re.findall(r"\d+", x) for x in re.findall(r"\[([\d, ]*)\]", table)]
        levels = []
        for k in range(max(len(turns), len(lists), 1)):
            turn = turns[k] if k < len(turns) else 0
            terms = [f"({factor})", f"Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ({turn} / {m}))"]
            terms += [f"({factors.get(j, '?')})" for j in (lists[k] if k < len(lists) else [])]
            levels.append(" * ".join(terms))
        said = f"({factor})"
        for k, value in reversed(list(enumerate(levels))):
            said = f"if k = {k} then {value} else {said}"
        out[i] = said
    return out


def _wire_check(name: str, i: int, raw: _Raw) -> str:
    """``{name}_chk``: every leg of ``raw`` is on one wire or open and the ends of a wire have one
    dimension, by the comparison of ``{name}`` with its network over packed wires."""
    tag, ends, dims = f"t{i}", [*raw.outs, *raw.ins], raw.slot_dims()
    off, wires = len(ends), len(raw.wires)
    label = {p: k for k, p in enumerate(ends)}
    label.update((p, off + j) for j, w in enumerate(raw.wires) for p in w)
    net = LNet(
        tuple(
            LNode(
                kind,
                tuple(label[node, True, k] for k in range(len(outs))),
                tuple(label[node, False, k] for k in range(len(ins))),
                dim,
                ph,
            )
            for node, kind, dim, ph, outs, ins in raw.nodes
        ),
        tuple(range(off, off + wires)),
        tuple(range(off)),
    )
    width = max([1, *(max(len(n[4]), len(n[5])) for n in raw.nodes)])
    bits = max([1, *(_pkey(width, p).bit_length() for p in label)])
    packed = "".join(
        f"{_pkey(width, w[1]) << bits | _pkey(width, w[0]):0{2 * bits}b}"
        for w in reversed(raw.wires)
    )
    held = max([1, *(d.bit_length() for d in dims)])
    table = "".join(f"{d:0{held}b}" for d in reversed(dims))
    plan = (width, bits, int(packed or "0", 2), held, int(table or "0", 2))
    args = f"{width} {bits} {held} {off} WB{tag} LT{tag} {name} N{tag} L{tag}"
    parts, slots = _split_list(f"L{tag}", "(ℕ × ℕ)", [f"({k}, {d})" for k, d in enumerate(dims)])
    decls = [
        *parts,
        *_net_def(f"The network of {name}.", f"N{tag}", net),
        f"/-- The wires of {name}, packed. -/\ndef WB{tag} : ℕ := 0x{plan[2]:x}",
        f"/-- The dimension index of each label, packed. -/\ndef LT{tag} : ℕ := 0x{plan[4]:x}",
        f"/-- The dimension index of each label. -/\ndef L{tag} : List (ℕ × ℕ) := {slots}",
        *_bridge_decls(tag, plan, name, off, f"L{tag}", len(raw.nodes), wires),
        (
            f"theorem {name}_chk : {name}.check L{tag} {off} = true :=\n"
            f"  (DBridge.bridgeD_ok {args} D{tag}_bd).1"
        ),
    ]
    return "\n" + "\n\n".join(decls) + "\n"


def _kept_names(source: str) -> str:
    """``source`` with its own definitions ``T0`` and ``T1``, the names of the texts, renamed."""
    if re.search(r"^[a-z_ ]*def T[01]\b", source, re.MULTILINE) is None:
        return source
    return re.sub(r"\bT([01])\b", r"T\1_own", source)


def _weights(text: str, read: Diagram, source: str, raw: _Raw, at: _At) -> int:
    """The order over which the weights of ``text`` have the forms of the export's; TextUnread
    without one."""
    said = [
        [(k.strip(), v) for k, _, v in (x.partition(":") for x in _listed(held))]
        for held in re.findall(r"\bweight[^{\n]*\{([^}]*)\}", text)
    ]
    if not said:
        return 1
    values = {**{x: str(v) for x, v in at.point}, **_own_values(text)}
    said = [
        [(k, re.sub(r"\b[A-Za-z_]\w*\b", lambda m: values.get(m[0], m[0]), v)) for k, v in entry]
        for entry in said
    ]
    table = re.search(r"\nnoncomputable def Ψ [^\n]*\n([\s\S]*?)\n\n", source)
    here = {x: int(v) for x, v in values.items()}
    sizes = {
        _node_size(node, read, here)
        for node in read.nodes.values()
        if node.phase is not None and node.phase.is_weighted
    }
    if None in sizes:
        raise TextUnread("a weight on a node whose dimension is no number")
    size = max((x for x in sizes if x is not None), default=2)
    if size > MOST_LEVELS:
        raise TextUnread(f"a weight has {size} levels, more than {MOST_LEVELS}")
    rows = dict(re.findall(r"  \| (\d+) => fun k => (.*)", table[1] if table else ""))
    rows.update(_table_weights(source))
    held = [rows.get(str(p), "1") for _, kind, _, p, _, _ in raw.nodes if kind == "ZW"] or ["1"]
    try:
        return weight_order(said, [(row, size) for row in dict.fromkeys(held)])
    except Uncovered as exc:
        raise TextUnread(f"a weight is of a form that is not covered: {exc}") from exc


def _scalar_tactic(text: str, scalar: str, free: Open, doubled: bool) -> str:
    """The tactic that proves ``text``'s scalar to be ``scalar``; TextUnread without one."""
    scalars = _said_scalars(text, {})
    names = dict(zip(free.bound, free.names, strict=True))
    try:
        return closing_tactic(scalars, scalar, names, free.positive, doubled)
    except Uncovered as exc:
        said = " * ".join(x for x, _ in scalars) or "1"
        raise TextUnread(f"the scalar {said} is of a form that is not covered: {exc}") from exc


def _unsaid(texts: Sequence[str], names: Iterable[str]) -> None:
    """TextUnread for a name without a value that the proof does not speak of."""
    for text in texts:
        own = _own_values(text)
        for name in _declared([text]):
            if name not in own and name not in names:
                raise TextUnread(f"the proof does not speak of {name}, which a text leaves open")


def _bracketed(text: str, start: int) -> str:
    """``text`` from ``start``, behind an opening bracket, to the bracket that closes it."""
    depth, stop = 1, start
    while depth and stop < len(text):
        depth += (text[stop] in "([{") - (text[stop] in ")]}")
        stop += 1
    return text[start : stop - (not depth)]


def _sums_of_roots(value: str) -> None:
    """TextUnread when the constant ``value`` holds a root of a root or of a phase, or a fractional
    power of a negative number."""
    if re.search(r"\(-\s*(?!1\))\d+\)\s*\^\s*\([^()]*/", value):
        raise TextUnread("a scalar has a fractional power of a negative number")
    for m in re.finditer(r"sqrt\(", value):
        if re.search(r"sqrt|\bI\b|\bpi\b", _bracketed(value, m.end())):
            raise TextUnread("a scalar has the root of a root or of a phase")


def _plain(text: str) -> str:
    """``text`` without its comments; TextUnread for other characters than printable ASCII."""
    bare = bare_text(text)
    if re.search(r"[^\n -~]", bare):
        raise TextUnread("the text has characters that Lean does not read")
    return bare


def _origin(side: Diagram, text: str, plain: str) -> str:
    """Where ``plain``, the stated form of ``side``'s ``text``, comes from."""
    if text != side.source:
        return "written by ArchytasZX"
    return "as typed" if text.rstrip("\n") + "\n" == plain else "as typed without its comments"


_UNREAD_WORDS = ("tree", "pairs", "align", "left", "right", "let")


def _powers_covered(text: str) -> None:
    """TextUnread for a phase of ``text`` with a power whose exponent is more than sums and products
    of numbers and sizes."""
    for row in _statements(text):
        for m in re.finditer(r"\bphase\s*[{(\[]", row):
            inner = _bracketed(row, m.end())
            level = re.match(r"\s*([A-Za-z_]\w*)\s*:", inner)
            for power in re.finditer(r"(?:\^|\*\*)\s*(\w+|\(|)", inner):
                exponent = power[1]
                stop = power.end()
                if exponent == "(":
                    exponent = _bracketed(inner, stop)
                    stop += len(exponent) + 1
                bare = re.fullmatch(r"[\w\s+*()]+", exponent) and "**" not in exponent
                if (
                    not bare
                    or re.match(r"\s*(?:\^|\*\*)", inner[stop:])
                    or (level and re.search(rf"\b{level[1]}\b", exponent))
                ):
                    raise TextUnread("a phase has a power whose exponent is not a sum of sizes")


def _named(texts: Sequence[str], names: Iterable[str]) -> None:
    """Raises TextUnread for a name that no text uses."""
    for name in names:
        if not any(used_in(text, name) for text in texts):
            raise TextUnread(f"no text uses the name {name}")


def _covered(text: str, values: Mapping[str, int], positive: Sequence[str] | None = None) -> None:
    """TextUnread when the Lean reader does not read ``text`` with its open names at ``values``, or
    the proofs do not cover it."""
    for row in _statements(text):
        word = row.split(None, 1)[0] if row.strip() else ""
        if word in _UNREAD_WORDS:
            raise TextUnread(f"the text has a {word} statement")
        if re.match(r"\s*repeat\b[^:]*\sin\s", row):
            raise TextUnread("the text has a repeated part in another one")
        if positive is not None and "scalar " in row:
            _sums_of_roots(row)
        for m in re.finditer(r"\bphase\s*[{(\[]", row):
            phase = _bracketed(row, m.end())
            powers = [_bracketed(phase, p.end()) for p in re.finditer(r"\^[\s+-]*\(", phase)]
            if re.search(r"\b(?:pi|sqrt|exp|I)\b", phase) or any("/" in x for x in powers):
                raise TextUnread("a phase has pi, a root or a fractional power")
    why = unread(text, values, positive)
    if why is not None:
        raise TextUnread(why)
