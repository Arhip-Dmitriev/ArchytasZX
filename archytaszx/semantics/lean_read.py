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

"""Which diagram texts the Lean reader reads.

:func:`unread` follows ``ArchytasZX/Read.lean`` step by step (words, expressions, statements, names,
boxes) and says why ``read`` gives no diagram for a text, or None when it gives one.
"""

from __future__ import annotations

import re
from collections.abc import Collection, Mapping, Sequence
from typing import Any

_TAKEN = frozenset(
    {"dim", "count", "let", "wire", "inputs", "outputs", "scalar", "box", "repeat", "literal"}
    | {"apply", "E", "I", "pi", "exp", "sqrt", "sin", "cos", "chain", "copy", "as", "index"}
)
_WORD = re.compile(r"[0-9A-Za-z_]+|[^ ]")
_GAP = re.compile(r"- +[->]| \.|\. ")
_NAME = re.compile(r"[A-Za-z_][0-9A-Za-z_]*")
_STRENGTH = {"+": 1, "-": 1, "*": 2, "/": 2, "^": 4}

MOST_BITS = 1 << 22
"""The binary digits of the largest number that a text may write or reach at the names' values."""
TOO_LARGE = "a power that is too large at the numbers for the names"

_Toks = list[str]
_Ex = tuple[Any, ...]
_Port = tuple[str, bool, int]
_Free = tuple[Collection[str], Collection[str]]


class _Refused(Exception):
    """A part of a text that the Lean reader does not read."""


def _is_name(word: str) -> bool:
    return _NAME.fullmatch(word) is not None and word not in _TAKEN


def _is_word(tok: str) -> bool:
    return tok[0].isalnum() or tok[0] == "_"


def _expr(toks: _Toks, at: int, least: int) -> tuple[_Ex, int]:
    """The expression at ``at`` with operators stronger than ``least``, and where it ends."""
    if at >= len(toks):
        raise _Refused("an expression that ends early")
    tok = toks[at]
    left: _Ex
    if tok == "-":
        inner, at = _expr(toks, at + 1, 2)
        left = ("neg", inner)
    elif tok == "(" or (_is_word(tok) and toks[at + 1 : at + 2] == ["("]):
        inner, stop = _expr(toks, at + 1 + (tok != "("), 0)
        if toks[stop : stop + 1] != [")"]:
            raise _Refused("an open bracket")
        left, at = (inner if tok == "(" else ("call", tok, inner)), stop + 1
    elif _is_word(tok):
        left, at = (("num", int(tok)) if tok.isdigit() else ("var", tok)), at + 1
    else:
        raise _Refused(f"{tok} in an expression")
    while at < len(toks) and _STRENGTH.get(toks[at], 0) > least:
        op = toks[at]
        right, at = _expr(toks, at + 1, 3 if op == "^" else _STRENGTH[op])
        left = (op, left, right)
    return left, at


def _nat(e: _Ex, ps: dict[str, int]) -> int | None:
    """The value of a whole number."""
    if e[0] == "num":
        return int(e[1])
    if e[0] == "var":
        return ps.get(e[1])
    if e[0] not in ("+", "-", "*", "^"):
        return None
    a, b = _nat(e[1], ps), _nat(e[2], ps)
    if a is None or b is None or (e[0] == "-" and a < b):
        return None
    if e[0] == "^":
        if b * (a.bit_length() - 1) > MOST_BITS:
            raise _Refused(TOO_LARGE)
        return int(a**b) if a else None
    return a + b if e[0] == "+" else a - b if e[0] == "-" else a * b


def _sums(e: _Ex) -> bool:
    return e[0] != "-" and (e[0] not in ("+", "*", "^") or (_sums(e[1]) and _sums(e[2])))


def _flat(e: _Ex) -> bool:
    if e[0] == "^":
        return _flat(e[1]) and _sums(e[2])
    return e[0] not in ("+", "-") and (e[0] != "*" or (_flat(e[1]) and _flat(e[2])))


def _count(e: _Ex) -> bool:
    """Whether ``e`` has the form of a count."""
    if e[0] in ("num", "var"):
        return True
    if e[0] == "+":
        return _count(e[1]) and _count(e[2])
    if e[0] == "-":
        return _count(e[1]) and e[2][0] == "num"
    if e[0] == "*":
        one = _nat(e[1], {}) is not None or _nat(e[2], {}) is not None
        return one and _count(e[1]) and _count(e[2])
    return bool(e[0] == "^" and e[1][0] == "num" and _count(e[2]))


def _put(e: _Ex, ps: dict[str, int], level: str | None, kept: Collection[str] = ()) -> _Ex:
    if e[0] == "num":
        return e
    if e[0] == "var":
        if e[1] in (level, "pi", "I", *kept):
            return e
        if e[1] not in ps:
            raise _Refused(f"the name {e[1]} without a value")
        return ("num", ps[e[1]])
    if e[0] == "call":
        if e[1] not in ("sqrt", "exp"):
            raise _Refused(f"the function {e[1]}")
        return ("call", e[1], _put(e[2], ps, level, kept))
    return (e[0], *(_put(x, ps, level, kept) for x in e[1:]))


def _nonzero(e: _Ex) -> bool:
    if e[0] == "var":
        return e[1] in ("pi", "I")
    if e[0] == "neg":
        return _nonzero(e[1])
    if e[0] == "call":
        return e[1] == "exp" or _nonzero(e[2])
    if e[0] in ("*", "/"):
        return _nonzero(e[1]) and _nonzero(e[2])
    if e[0] == "^":
        return _nonzero(e[1])
    return bool(_nat(e, {}))


def _safe(e: _Ex) -> bool:
    if e[0] in ("num", "var"):
        return True
    if not all(_safe(x) for x in e[1:] if isinstance(x, tuple)):
        return False
    if e[0] == "/":
        return _nonzero(e[2])
    return e[0] != "^" or _nonzero(e[1]) or _nat(e[2], {}) is not None


def _real(e: _Ex) -> bool:
    if e[0] == "num":
        return True
    if e[0] == "var":
        return bool(e[1] != "I")
    if e[0] == "call":
        return _real(e[2]) if e[1] == "exp" else _nat(e[2], {}) is not None
    if e[0] == "^":
        return (_real(e[1]) and _nat(e[2], {}) is not None) or (
            _nat(e[1], {}) is not None and _real(e[2])
        )
    return all(_real(x) for x in e[1:])


def _zero(e: _Ex, level: str) -> bool:
    """Whether ``e`` is surely zero at level 0."""
    if e[0] == "num":
        return bool(e[1] == 0)
    if e[0] == "var":
        return bool(e[1] == level)
    if e[0] in ("neg", "/"):
        return _zero(e[1], level)
    if e[0] in ("+", "-"):
        return _zero(e[1], level) and _zero(e[2], level)
    if e[0] == "*":
        return _zero(e[1], level) or _zero(e[2], level)
    return e[0] == "^" and _zero(e[1], level) and _nonzero(e[2])


def _low(e: _Ex, positive: Collection[str]) -> int:
    """A lower bound of ``e``, the names ``positive`` being at least 1."""
    if e[0] == "num":
        return int(e[1])
    if e[0] == "var":
        return int(e[1] in positive)
    if e[0] == "-":
        return max(_low(e[1], positive) - e[2][1], 0) if e[2][0] == "num" else 0
    if e[0] not in ("+", "*", "^"):
        return 0
    a, b = (_low(x, positive) for x in e[1:])
    return a + b if e[0] == "+" else a * b if e[0] == "*" else a**b if a else 0


def _whole_for_all(e: _Ex, positive: Collection[str], level: str | None) -> bool:
    """Whether ``e`` is a whole number for all values of its names."""
    if e[0] == "num":
        return True
    if e[0] == "var":
        return e[1] not in ("pi", "I", level)
    if e[0] == "-":
        return (
            _whole_for_all(e[1], positive, level)
            and e[2][0] == "num"
            and bool(e[2][1] <= _low(e[1], positive))
        )
    return (
        e[0] in ("+", "*", "^")
        and all(_whole_for_all(x, positive, level) for x in e[1:])
        and (e[0] != "^" or _low(e[1], positive) > 0)
    )


def _nonzero_for_all(e: _Ex, positive: Collection[str], level: str | None) -> bool:
    """`_nonzero` for all values of the names."""
    if e[0] == "var":
        return e[1] in ("pi", "I") or (e[1] != level and e[1] in positive)
    if e[0] == "neg":
        return _nonzero_for_all(e[1], positive, level)
    if e[0] == "call":
        return e[1] == "exp" or _nonzero_for_all(e[2], positive, level)
    if e[0] in ("*", "/"):
        return all(_nonzero_for_all(x, positive, level) for x in e[1:])
    if e[0] == "^":
        return _nonzero_for_all(e[1], positive, level)
    return _whole_for_all(e, positive, level) and _low(e, positive) > 0


def _safe_for_all(e: _Ex, positive: Collection[str], level: str | None) -> bool:
    """`_safe` for all values of the names."""
    if e[0] in ("num", "var"):
        return True
    if not all(_safe_for_all(x, positive, level) for x in e[1:] if isinstance(x, tuple)):
        return False
    if e[0] == "/":
        return _nonzero_for_all(e[2], positive, level)
    return (
        e[0] != "^"
        or _nonzero_for_all(e[1], positive, level)
        or _whole_for_all(e[2], positive, level)
    )


def _named(e: _Ex, names: Collection[str]) -> bool:
    if e[0] == "var":
        return e[1] in names
    return any(_named(x, names) for x in e[1:] if isinstance(x, tuple))


def _close(e: _Ex, ps: dict[str, int], level: str | None, free: _Free) -> _Ex:
    if _named(e, free[0]) and not _safe_for_all(e, free[1], level):
        raise _Refused("a divisor or a power of what may be zero")
    e = _put(e, ps, level)
    if not _safe(e):
        raise _Refused("a divisor or a power of what may be zero")
    return e


def _whole(toks: _Toks, ps: dict[str, int], sums: bool) -> tuple[int, _Toks]:
    """A count, or without ``sums`` a dimension, and what follows it."""
    if toks and toks[0] == "literal":
        toks = toks[1:]
        if not toks or not toks[0].isdigit():
            raise _Refused("literal before what is no number")
    e, at = _expr(toks, 0, 0)
    if not (_count(e) if sums else _flat(e)):
        raise _Refused("a count in this form" if sums else "a dimension in this form")
    value = _nat(e, ps)
    if value is None:
        zero = " with a power of 0" if _power_of_zero(e, ps) else " that is no whole number"
        raise _Refused(f"a dimension or a count{zero}")
    return value, toks[at:]


def _power_of_zero(e: _Ex, ps: dict[str, int]) -> bool:
    if e[0] == "^" and _nat(e[1], ps) == 0:
        return True
    return any(_power_of_zero(x, ps) for x in e[1:] if isinstance(x, tuple))


def _base_may_be_zero(e: _Ex, free: _Free) -> bool:
    if e[0] == "^" and _named(e[1], free[0]) and not _low(e[1], free[1]):
        return True
    return any(_base_may_be_zero(x, free) for x in e[1:] if isinstance(x, tuple))


def _parts(toks: _Toks, mark: str) -> list[_Toks]:
    """``toks`` cut at ``mark`` outside brackets."""
    out: list[_Toks] = [[]]
    depth = 0
    for tok in toks:
        if depth == 0 and tok == mark:
            out.append([])
            continue
        depth = depth + 1 if tok in "({" else max(depth - 1, 0) if tok in ")}" else depth
        out[-1].append(tok)
    return out


def _port(toks: _Toks) -> _Port:
    m = re.fullmatch(r"(out|in)(\d+)", toks[2]) if len(toks) == 3 and toks[1] == "." else None
    if m is None or not _is_word(toks[0]):
        raise _Refused("a leg that is not NAME.outI or NAME.inI")
    return toks[0], m[1] == "out", int(m[2])


def _wires(toks: _Toks, mark: _Toks) -> list[tuple[_Port, _Port]]:
    out = []
    for item in _parts(toks, ","):
        if item[3:5] != mark:
            raise _Refused("a wire between other things than two legs")
        out.append((_port(item[:3]), _port(item[5:])))
    return out


def _bracketed(toks: _Toks) -> list[tuple[int, str]]:
    """The names in brackets: 0 between braces, 1 in a dimension, 2 in the exponent of one."""
    out: list[tuple[int, str]] = []
    depth = since = 0
    brace = False
    for i, tok in enumerate(toks):
        power = i > 0 and toks[i - 1] == "^"
        if _is_word(tok):
            if depth and not tok.isdigit():
                out.append((0 if brace else 2 if since or power else 1, tok))
        elif tok in "({":
            depth += 1
            brace = brace or tok == "{"
            since = since or (depth if power and tok == "(" else 0)
        elif tok in ")}":
            since = 0 if tok == ")" and since == depth else since
            depth = max(depth - 1, 0)
            brace = brace and tok != "}"
    return out


def _names(toks: _Toks) -> list[tuple[int, str]]:
    """The names of a line with their uses: those of :func:`_bracketed`, 0 also in a scalar, 3 in a
    count, 4 given by ``dim`` or ``let``."""
    word, rest = toks[0], toks[1:]
    if rest[:1] == ["="]:
        return _bracketed(rest[1:])
    if word == "repeat":
        stop = next((i for i, t in enumerate(rest) if t in ("as", "index", ":")), len(rest))
        return [(3, t) for t in rest[:stop] if _NAME.search(t)] + _bracketed(rest[stop:])
    if word in ("scalar", "copy"):
        held = rest if word == "scalar" else rest[3:]
        return [(0, t) for t in held if _NAME.search(t)]
    if word in ("dim", "let"):
        return [(4, item[0]) for item in _parts(rest, ",") if item]
    if word in ("count", "wire", "inputs", "outputs", "chain"):
        return []
    return _bracketed(rest)


def _whole_text(lines: list[_Toks], ps: dict[str, int], given: Mapping[str, int]) -> None:
    """The refusals over all lines: nothing said, and names without a use or with two roles."""
    if all(toks[0] in ("dim", "count", "let") and toks[1:2] != ["="] for toks in lines):
        raise _Refused("a text that says nothing")
    uses = {u for toks in lines for u in _names(toks)}
    for name in ps:
        has = [(i, name) in uses for i in range(5)]
        if name not in given and not any(has[:4]):
            if any(toks[0] == "box" and toks[1:2] != ["="] for toks in lines):
                raise _Refused("a statement box")
            raise _Refused(f"the name {name} that has a value and no use")
        if has[1] and (has[2] or has[3]) or has[3] and has[4]:
            raise _Refused(f"the name {name} for a dimension and for a count or an exponent")


def _bare(lines: list[_Toks]) -> None:
    """Refuses the name alone of a node declared as a later part of a ``repeat`` line."""
    known, bare = set(), set()
    for toks in lines:
        parts = _parts(toks[toks.index(":") + 1 :], ",") if toks[0] == "repeat" else []
        known |= {
            part[0] for part in (toks, *parts[:1]) if part[1:2] == ["="] and part[3:4] == ["("]
        }
        steps = [part[:-1] if part[1:] == ["-"] else part for part in _parts(toks, ">")]
        bare |= {part[0] for part in (*steps, *parts) if len(part) == 1}
    if late := bare - known:
        raise _Refused(f"the name {min(late)} of a node declared as a later part of a repeat")


class _Text:
    """What a text says."""

    def __init__(self, ps: dict[str, int], free: _Free) -> None:
        self.ps, self.free = ps, free
        self.sizes: list[_Ex] = []
        self.nodes: list[tuple[str, str, list[int], list[int]]] = []
        self.wires: list[tuple[_Port, _Port]] = []
        self.sides: dict[str, list[_Port]] = {}
        self.scalars = 0
        self.boxes: list[tuple[str | None, list[str], list[_Port]]] = []
        self.counts: list[tuple[int, _Ex]] = []
        self.links: list[tuple[str, _Port, _Port]] = []
        self.each: list[str] = []
        self.loops: list[str] = []
        self.opens = False

    def entries(self, held: _Toks, kind: str, word: str, dim: int) -> None:
        """The entries of a phase or weight list."""
        last = 0
        items = _parts(held, ",")
        for item in items:
            if len(item) < 3 or item[1] != ":" or not _is_word(item[0]):
                raise _Refused("an entry that is not LEVEL: VALUE")
            level = item[0]
            e, at = _expr(item, 2, 0)
            if at != len(item):
                raise _Refused("an entry that goes on after its value")
            rule = not level.isdigit()
            if rule and (len(items) > 1 or not _is_name(level) or level in self.ps):
                raise _Refused(f"the level name {level} next to levels or as another name")
            if not rule:
                if not last < int(level) < dim:
                    raise _Refused("levels out of order, or outside 1 to the dimension")
                last = int(level)
            e = _close(e, self.ps, level, self.free)
            if word == "phase" and not (_real(e) and (not rule or _zero(e, level))):
                raise _Refused("a phase that may be not real, or not zero at level 0")
        if (word, kind) not in (("phase", "Z"), ("phase", "X"), ("weight", "Z")):
            raise _Refused(f"{word} on {kind}")

    def node(self, name: str, kind: str, toks: _Toks) -> None:
        """The generator ``kind`` with the arguments ``toks`` after its bracket."""
        if len(toks) > 5 and toks[1:3] == ["-", ">"] and toks[4] == ",":
            if not (toks[0].isdigit() and toks[3].isdigit()):
                raise _Refused("numbers of legs that are not written out")
            legs = int(toks[0]), int(toks[3])
            dim, rest = self.whole(toks[5:], False)
            fits = (
                kind in ("Z", "X") or (kind, legs[0]) == ("W", 1) or (kind, sum(legs)) == ("G", 1)
            )
            if rest[:1] != [")"] or not fits or dim == 0 or sum(legs) == 0:
                raise _Refused(f"the generator {kind} in this form")
            if rest[1:]:
                if len(rest) < 4 or rest[2] != "{" or rest[-1] != "}":
                    raise _Refused("text after a generator")
                self.entries(rest[3:-1], kind, rest[1], dim)
            self.nodes.append((name, kind, [dim] * legs[1], [dim] * legs[0]))
            return
        dim, rest = self.whole(toks, False)
        if rest == [")"] and kind in ("F", "T", "Ti") and dim:
            self.nodes.append((name, kind, [dim], [dim]))
            return
        if rest[:1] == [","] and kind in ("B", "S"):
            other, rest = self.whole(rest[1:], False)
            if rest == [")"] and dim * other:
                joined, split = [dim * other], [dim, other]
                outs, ins = (joined, split) if kind == "B" else (split, joined)
                self.nodes.append((name, kind, outs, ins))
                return
        raise _Refused(f"the generator {kind} in this form")

    def whole(self, toks: _Toks, sums: bool) -> tuple[int, _Toks]:
        """`_whole`, its expression kept in ``sizes``."""
        out = _whole(toks, self.ps, sums)
        e, _ = _expr(toks[1:] if toks[0] == "literal" else toks, 0, 0)
        if _base_may_be_zero(e, self.free):
            raise _Refused("a power of a size that may be zero")
        self.sizes.append(
            _put(e, {x: v for x, v in self.ps.items() if x not in self.free[0]}, None, self.free[0])
        )
        return out

    def repeat(self, toks: _Toks) -> None:
        """A ``repeat`` line after its first word."""
        copies, rest = self.whole(toks, True)
        count = copies, self.sizes[-1]
        head = rest[: rest.index(":")] if ":" in rest else []
        items = rest[len(head) + 1 :]
        name = None
        if head[:1] == ["as"] and len(head) in (2, 4):
            name, head = head[1], head[2:]
        index = head[:1] == ["index"] and len(head) == 2 and _is_name(head[1])
        if ":" not in rest or (head and not (index and head[1] not in self.ps)):
            raise _Refused("a repeat that is not `repeat COUNT as NAME index NAME:`")
        nodes: list[str] = []
        ports: list[_Port] = []
        for item in _parts(items, ","):
            if len(item) == 1 and _is_word(item[0]):
                nodes.append(item[0])
            elif len(item) > 1 and item[1] == ".":
                ports.append(_port(item))
            elif len(item) > 3 and item[1] == "=" and item[3] == "(" and _is_word(item[0]):
                self.node(item[0], item[2], item[4:])
                nodes.append(item[0])
            elif len(item) > 1 and item[1] == "(":
                own = f" {len(nodes)}"
                self.node(own, item[0], item[2:])
                nodes.append(own)
            else:
                raise _Refused("a repeated part in this form")
        if nodes and ports:
            raise _Refused("nodes and legs repeated together")
        if ports and index:
            raise _Refused("an index on repeated legs")
        self.boxes.append((name, nodes, ports))
        self.counts.append(count)

    def steps(self, toks: _Toks) -> None:
        """``a -> b -> ...``."""
        items = _parts(toks, ">")
        last = None
        for i, item in enumerate(items):
            if i < len(items) - 1:
                if item[-1:] != ["-"]:
                    raise _Refused(f"a statement {toks[0]}")
                item = item[:-1]
            if len(items) < 2 or not item or not _is_word(item[0]):
                raise _Refused(f"a statement {toks[0]}")
            name = item[0]
            if len(item) > 1:
                name = f" {i}"
                if item[1] != "(":
                    raise _Refused("a step that is no node")
                self.node(name, item[0], item[2:])
            if last is not None:
                self.wires.append(((last, True, 0), (name, False, 0)))
            last = name

    def value(self, toks: _Toks) -> None:
        """A scalar."""
        e, at = _expr(toks, 0, 0)
        if at != len(toks):
            raise _Refused("a scalar that goes on after its value")
        _close(e, self.ps, None, self.free)

    def known(self, box: str) -> None:
        """A box named by a line before."""
        if all(b[0] != box for b in self.boxes):
            raise _Refused(f"a chain or a copy scalar before its box {box}")

    def line(self, toks: _Toks) -> None:
        """One statement."""
        word, rest = toks[0], toks[1:]
        if not _is_word(word):
            raise _Refused(f"a line that begins with {word}")
        if len(rest) > 2 and rest[0] == "=" and rest[2] == "(":
            self.node(word, rest[1], rest[3:])
        elif word == "wire":
            self.wires += _wires(rest, ["-", "-"])
        elif word in ("inputs", "outputs"):
            if word in self.sides:
                raise _Refused(f"two lines {word}")
            self.sides[word] = [_port(item) for item in _parts(rest, ",")]
        elif word == "scalar":
            self.scalars += 1
            self.value(rest)
        elif word == "repeat":
            self.repeat(rest)
        elif word == "chain" and rest[1:2] == [":"]:
            self.known(rest[0])
            ring = rest[-1] == "cyclic"
            self.loops += [rest[0]] * ring
            self.links += [(rest[0], a, b) for a, b in _wires(rest[2 : -ring or None], ["-", ">"])]
        elif word == "copy" and rest[:1] == ["scalar"] and rest[2:3] == [":"]:
            self.known(rest[1])
            self.each.append(rest[1])
            self.value(rest[3:])
        elif word not in ("dim", "count", "let"):
            self.steps(toks)

    def meaning(self) -> None:
        """The names, the legs and the boxes."""
        names = [n[0] for n in self.nodes]
        boxes = [b[0] for b in self.boxes if b[0] is not None]
        for name in (*names, *boxes):
            if name[0] != " " and not _is_name(name):
                raise _Refused(f"the name {name}")
        if len(set(names)) < len(names) or len(set(boxes)) < len(boxes) or self.scalars > 1:
            raise _Refused("two nodes or two boxes of one name, or two scalars")
        kinds = {n[0]: n[1] for n in self.nodes}
        dims = {
            (n, o, i): d
            for n, _, outs, ins in self.nodes
            for o, legs in ((True, outs), (False, ins))
            for i, d in enumerate(legs)
        }
        ends = [p for w in self.wires for p in w]
        for side in self.sides.values():
            ends += side
        used = set(ends)
        if len(used) < len(ends) or any(p not in dims for p in ends):
            raise _Refused("a leg that is no leg of its node, or is used twice")
        if any(dims[a] != dims[b] for a, b in self.wires):
            raise _Refused("a wire between two dimensions")
        if any(kinds[a[0]] == kinds[b[0]] == "G" for a, b in self.wires):
            raise _Refused("a wire between two discards")
        for word, out in (("outputs", True), ("inputs", False)):
            if any(p[1] != out for p in self.sides.get(word, ())):
                raise _Refused(f"legs of the other side among the {word}")
            if word in self.sides and any(p[1] == out and p not in used for p in dims):
                raise _Refused(f"legs that the line {word} leaves out")
        if self.boxes or self.links or self.each:
            self.copies(kinds, dims, boxes)

    def copies(self, kinds: dict[str, str], dims: dict[_Port, int], boxes: list[str]) -> None:
        """The repeated parts."""

        def copied(p: _Port) -> bool:
            return kinds[p[0]] in ("Z", "X") or (kinds[p[0]] == "W" and p[1])

        if "G" in kinds.values() and not self.opens:
            raise _Refused("a repeated part together with a discard")
        nodes = [n for b in self.boxes for n in b[1]]
        ports = [p for b in self.boxes for p in b[2]]
        if len(set(nodes)) < len(nodes) or len(set(ports)) < len(ports):
            raise _Refused("a node or a leg in two repeated parts")
        linked = {p for x in self.links for p in x[1:]}
        if any(n not in kinds for n in nodes) or any(p not in dims for p in (*ports, *linked)):
            raise _Refused("a repeated part that is not declared")
        given = {*self.each, *(x[0] for x in self.links)}
        if len(set(self.each)) < len(self.each) or not given <= set(boxes):
            raise _Refused("a copy scalar given twice, or one or a chain of no box")
        if any(b[2] and b[0] in self.each for b in self.boxes):
            raise _Refused("a copy scalar on repeated legs")
        if len(linked) < 2 * len(self.links) or any(
            a[1] == b[1] or dims[a] != dims[b] for _, a, b in self.links
        ):
            raise _Refused("a chain link that is not an output and an input of one dimension")
        wired = {p for w in self.wires for p in w}
        held = {n: i for i, b in enumerate(self.boxes) for n in b[1]}
        if any(not copied(p) or p[0] in held or p in wired for p in ports):
            raise _Refused("a repeated leg on a wire, in a repeated part, or not of a spider")
        for a, b in self.wires:
            for p, q in ((a, b), (b, a)):
                leaves = p[0] in held and held.get(q[0]) != held[p[0]]
                if leaves and not copied(q) and p not in linked:
                    raise _Refused("a repeated part wired to a leg that has no copies")
        if self.links and any(c != self.counts[0] for c in self.counts):
            raise _Refused("a chain next to a repeated part of another count")
        if any(p[0] not in held for p in linked):
            raise _Refused("a chain link outside its box")
        if self.loops and any(x[0] not in self.loops for x in self.links):
            raise _Refused("a ring next to a chain with open ends")
        if self.loops and any({p, q} not in [set(w) for w in self.wires] for _, p, q in self.links):
            raise _Refused("a cyclic chain whose link is on no wire")
        inner = [w for w in self.wires if w[0][0] in held and held[w[0][0]] == held.get(w[1][0])]
        if not self.loops and any(p in linked for w in inner for p in w):
            raise _Refused("a chain link at a leg wired in its box")


def _values(lines: list[_Toks], given: Mapping[str, int]) -> dict[str, int]:
    """The values of the lines ``dim``, ``count`` and ``let``, and the ``given`` ones of names that
    the lines leave open."""
    ps = dict(given)
    for name in given:
        if not _is_name(name):
            raise _Refused(f"the name {name}")
    left = set()
    for toks in lines:
        if toks[1:2] == ["="] or toks[0] not in ("dim", "count", "let"):
            continue
        for item in _parts(toks[1:], ","):
            if len(item) == 1 and _is_name(item[0]) and toks[0] != "let":
                left.add(item[0])
                continue
            if len(item) != 3 or item[1] != "=" or not _is_name(item[0]) or not item[2].isdigit():
                raise _Refused(f"a {toks[0]} line that is not NAME = NUMBER")
            if item[0] in ps:
                raise _Refused(f"two values for {item[0]}")
            ps[item[0]] = int(item[2])
    if left - ps.keys():
        raise _Refused(f"the name {min(left - ps.keys())} without a value")
    return ps


def used_in(text: str, name: str) -> bool:
    """Whether a line of ``text`` uses ``name``."""
    lines = [toks for row in re.split(r"[\n;]", text) if (toks := _WORD.findall(row))]
    return any(u == (i, name) for toks in lines for u in _names(toks) for i in range(4))


def unread(
    text: str,
    given: Mapping[str, int] | None = None,
    positive: Sequence[str] | None = None,
    sizes: list[_Ex] | None = None,
) -> str | None:
    """Why the Lean reader does not read ``text`` with the names it leaves open at the values
    ``given``; None when it does. The sizes of ``text`` go to ``sizes``. With ``positive``, for
    all their values, those at least 1."""
    if re.search(r"[^\n -~]", text):
        return "the text has characters that Lean does not read"
    if _GAP.search(text):
        return "the Lean reader does not read a blank inside -- or -> or beside a dot"
    lines = [toks for row in re.split(r"[\n;]", text) if (toks := _WORD.findall(row))]
    try:
        values = _values(lines, given or {})
        _whole_text(lines, values, given or {})
        named = () if positive is None else tuple(given or ())
        sure = {*(positive or ()), *(x for x, v in values.items() if v > 0 and x not in named)}
        held = _Text(values, (named, sure))
        held.opens = positive is not None
        for toks in lines:
            held.line(toks)
        if held.boxes:
            _bare(lines)
        held.meaning()
        if sizes is not None:
            sizes.extend(held.sizes)
    except _Refused as exc:
        return f"the Lean reader does not read {exc}"
    return None
