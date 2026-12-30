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

"""What the Lean reader of texts with general boxes reads.

:func:`read_ranges` follows ``ArchytasZX/ReadRange.lean`` step by step: ranges, ``link``, ``when``
and ``[..]``. Its :class:`Source` is the Lean value ``GSrc`` of the text; :class:`RangeUnread` says
why Lean reads no diagram.
"""

from __future__ import annotations

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

from archytaszx.semantics import lean_read as R

Ex = tuple[Any, ...]
"""A number: ``num``, ``var``, ``neg``, ``call`` or an operator with its parts."""
Cd = tuple[Any, ...]
"""A condition: ``tt``, ``le``, ``lt``, ``eq``, ``no``, ``and``, ``or`` with its parts."""
Toks = list[str]
Port = tuple[str, bool, int]
"""The node, whether the leg is an output, and its number."""

RESERVED = frozenset({"and", "or", "not", "in", "when", "as", "rev", "init", "tail", "val"})
WORDS = (
    "copy indices that are words of digits are outside the Lean reader of texts; the theorem is "
    "about the two families that the program wrote out, and that they are the diagrams of the "
    "texts is not checked by Lean"
)
_RELATIONS: tuple[tuple[str, Callable[[Ex, Ex], Cd]], ...] = (
    ("<=", lambda a, b: ("le", a, b)),
    ("<", lambda a, b: ("lt", a, b)),
    (">=", lambda a, b: ("le", b, a)),
    (">", lambda a, b: ("lt", b, a)),
    ("!=", lambda a, b: ("no", ("eq", a, b))),
    ("==", lambda a, b: ("eq", a, b)),
    ("=", lambda a, b: ("eq", a, b)),
)
_CLOSES = {"(": ")", "[": "]", "{": "}"}


class RangeUnread(Exception):
    """A text with general boxes that the Lean reader does not read, and why."""


def names_in(e: Ex) -> list[str]:
    if e[0] == "var":
        return [e[1]]
    return [x for part in e[1:] if isinstance(part, tuple) for x in names_in(part)]


def _linear(e: Ex, known: Collection[str]) -> bool:
    if e[0] in ("num", "neg", "+", "-"):
        return all(_linear(x, known) for x in e[1:] if isinstance(x, tuple))
    if e[0] == "var":
        return e[1] in known
    if e[0] == "/":
        return e[2][0] == "num" and int(e[2][1]) > 0 and _linear(e[1], known)
    numbers = e[0] == "*" and not (names_in(e[1]) and names_in(e[2]))
    return numbers and _linear(e[1], known) and _linear(e[2], known)


def _positive(e: Ex, dims: Collection[str]) -> bool:
    if e[0] == "num":
        return int(e[1]) > 0
    if e[0] == "var":
        return e[1] in dims
    if e[0] in ("+", "*", "/"):
        return _positive(e[1], dims) and _positive(e[2], dims)
    return e[0] == "^" and _positive(e[1], dims)


def _fine(e: Ex, dims: Collection[str]) -> bool:
    """A real number whose divisors, and bases under a name, are surely positive."""
    if e[0] in ("num", "var"):
        return True
    if e[0] == "call":
        return False
    if e[0] == "^":
        whole = e[2][0] == "num" and int(e[2][1]) > 0
        based = _positive(e[1], dims) or whole
        return _fine(e[1], dims) and _linear(e[2], names_in(e[2])) and based
    return all(_fine(x, dims) for x in e[1:]) and (e[0] != "/" or _positive(e[2], dims))


def _size(e: Ex, dims: Collection[str]) -> bool:
    if e[0] == "num":
        return int(e[1]) > 0
    if e[0] == "var":
        return e[1] in dims
    if e[0] == "*":
        return _size(e[1], dims) and _size(e[2], dims)
    return e[0] == "^" and _size(e[1], dims) and e[2][0] == "num"


def _said(e: Ex, known: Collection[str]) -> bool:
    """Whether a scalar has only ``known`` names, ``pi`` and ``I``, and only sqrt and exp."""
    if e[0] == "var":
        return e[1] in ("pi", "I") or e[1] in known
    if e[0] == "call" and e[1] not in ("sqrt", "exp"):
        return False
    return all(_said(x, known) for x in e[1:] if isinstance(x, tuple))


def put(e: tuple[Any, ...], values: Mapping[str, Ex]) -> tuple[Any, ...]:
    """A number or a condition with names replaced."""
    if e[0] == "var":
        return values.get(e[1], e)
    return (e[0], *(put(x, values) if isinstance(x, tuple) else x for x in e[1:]))


def both(a: Cd, b: Cd) -> Cd:
    if a == ("tt",):
        return b
    return a if b == ("tt",) else ("and", a, b)


def _expr(toks: Toks) -> tuple[Ex, Toks]:
    try:
        e, at = R._expr(toks, 0, 0)
    except R._Refused as exc:
        raise RangeUnread(str(exc)) from exc
    return e, toks[at:]


def _number(toks: Toks, least: int = 0) -> tuple[Ex, Toks]:
    """A whole number with ``+ - *``, ``% NUMBER`` and ``// NUMBER``, whose operators are stronger
    than ``least``; a sign goes before a whole product."""
    left: Ex
    if toks[:1] == ["-"]:
        inner, toks = _number(toks[1:], 1)
        left = ("neg", inner)
    elif toks[:1] == ["("]:
        left, toks = _number(toks[1:])
        if toks[:1] != [")"]:
            raise RangeUnread("an open bracket")
        toks = toks[1:]
    elif toks and R._is_word(toks[0]):
        left, toks = ("num", int(toks[0])) if toks[0].isdigit() else ("var", toks[0]), toks[1:]
    else:
        raise RangeUnread(f"{toks[0] if toks else 'nothing'} where a number is expected")
    while toks:
        op = toks[0]
        mark = 2 if toks[:2] == ["/", "/"] else 1
        if (op == "%" or mark == 2) and least < 2:
            if not "".join(toks[mark : mark + 1]).isdigit():
                raise RangeUnread("a quotient or a remainder by something else than a number")
            by: Ex = ("num", int(toks[mark]))
            whole: Ex = ("/", left, by)
            left, toks = whole if mark == 2 else ("-", left, ("*", whole, by)), toks[mark + 1 :]
        elif op in ("+", "-", "*") and least < (strength := 2 if op == "*" else 1):
            right, toks = _number(toks[1:], strength)
            left = (op, left, right)
        else:
            break
    return left, toks


def _term(toks: Toks, known: Collection[str]) -> tuple[Ex, Toks]:
    e, rest = _number(toks)
    if not _linear(e, known):
        said = " ".join(toks[: len(toks) - len(rest)])
        raise RangeUnread(f"{said!r} is no sum of indices and counts that have a value")
    return e, rest


def _relation(toks: Toks) -> tuple[Callable[[Ex, Ex], Cd], Toks] | None:
    for mark, made in _RELATIONS:
        if toks[: len(mark)] == list(mark):
            return made, toks[len(mark) :]
    return None


def _chain(toks: Toks, known: Collection[str]) -> tuple[Cd, Toks]:
    left, toks = _term(toks, known)
    out: list[Cd] = []
    while (found := _relation(toks)) is not None:
        right, toks = _term(found[1], known)
        out.append(found[0](left, right))
        left = right
    if not out:
        raise RangeUnread("a comparison is expected")
    whole = out[-1]
    for c in reversed(out[:-1]):
        whole = ("and", c, whole)
    return whole, toks


def _cond(toks: Toks, known: Collection[str], level: int = 0) -> tuple[Cd, Toks]:
    """A condition: ``level`` 0 with ``or``, 1 with ``and``, 2 a single one."""
    if level < 2:
        word = ("or", "and")[level]
        a, toks = _cond(toks, known, level + 1)
        if toks[:1] != [word]:
            return a, toks
        b, toks = _cond(toks[1:], known, level)
        return (word, a, b), toks
    if toks[:1] == ["not"]:
        a, toks = _cond(toks[1:], known, 2)
        return ("no", a), toks
    if toks[:1] == ["("]:
        try:
            a, rest = _cond(toks[1:], known)
            if rest[:1] == [")"] and (len(rest) == 1 or rest[1] in ("or", "and", ")")):
                return a, rest[1:]
        except RangeUnread:
            pass
    return _chain(toks, known)


def _whole(toks: Toks, known: Collection[str]) -> Cd:
    c, rest = _cond(toks, known)
    if rest:
        raise RangeUnread(f"{' '.join(toks)!r} is no condition on sums of indices")
    return c


def _split(toks: Toks) -> list[Toks]:
    """``toks`` between the commas outside brackets."""
    out: list[Toks] = [[]]
    depth = 0
    for t in toks:
        if t == "," and not depth:
            out.append([])
            continue
        depth = max(depth + (t in _CLOSES) - (t in _CLOSES.values()), 0)
        out[-1].append(t)
    return out


def _cut(toks: Toks) -> tuple[Toks, Toks | None]:
    """``toks`` before and after the first ``when``."""
    if "when" not in toks:
        return toks, None
    at = toks.index("when")
    return toks[:at], toks[at + 1 :]


def _index_name(word: str) -> bool:
    return R._is_name(word) and word not in RESERVED


def _port(toks: Toks) -> Port:
    try:
        return R._port(toks)
    except R._Refused as exc:
        raise RangeUnread(str(exc)) from exc


# -- what a text says ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Rg:
    """The indices of a box, those of the boxes around it first, and the condition on them."""

    names: tuple[str, ...] = ()
    cond: Cd = ("tt",)


@dataclass(frozen=True, slots=True)
class Nd:
    """A node with its numbers of legs, its dimension and its phases by level."""

    name: str
    kind: str
    ins: int
    outs: int
    dim: Ex
    phases: tuple[tuple[str, Ex], ...] = ()


@dataclass(frozen=True, slots=True)
class Fam:
    """Port copies joined or on the boundary, for all values of ``names`` with ``cond``."""

    names: tuple[str, ...]
    cond: Cd
    ends: tuple[tuple[Port, tuple[Ex, ...]], ...]


@dataclass(frozen=True, slots=True)
class _Box:
    name: str
    rg: Rg
    up: str | None
    nodes: tuple[str, ...] = ()
    ports: tuple[Port, ...] = ()
    count: Ex | None = None
    """The number of copies where the text has one."""
    ruled: bool = False
    pair: bool = False
    """Whether it holds pairs of copies or their legs."""
    twin: str | None = None
    base: str | None = None
    """The pair box whose second partners the ports face."""


@dataclass(frozen=True, slots=True)
class Cop:
    """The scalar of each of ``count`` copies, or of each pair of them."""

    scalar: Ex
    count: Ex
    pair: bool


@dataclass
class Source:
    """A text read, as the Lean ``GSrc``."""

    nodes: list[Nd]
    home: list[Rg]
    legs: list[tuple[Port, Rg]]
    links: list[Fam]
    slots: list[Fam]
    given: list[Cd]
    values: list[tuple[str, int]]
    dims: list[str]
    scalars: list[Ex] = field(default_factory=list)
    copies: list[Cop] = field(default_factory=list)


@dataclass
class _Text:
    """The statements of a text so far; ``known`` names have values."""

    known: list[str]
    dims: list[str]
    nodes: list[Nd] = field(default_factory=list)
    wires: list[tuple[Port, Port]] = field(default_factory=list)
    boxes: list[_Box] = field(default_factory=list)
    links: list[Toks] = field(default_factory=list)
    items: dict[str, list[tuple[Toks, Toks | None]]] = field(default_factory=dict)
    given: list[Cd] = field(default_factory=list)
    values: list[tuple[str, int]] = field(default_factory=list)
    scalars: list[Ex] = field(default_factory=list)
    copied: dict[str, Ex] = field(default_factory=dict)

    # -- statements

    def node(self, name: str, kind: str, toks: Toks) -> None:
        """The node ``name = kind(toks``."""
        legs = 1, 1
        if self.dims and toks[:1] == [")"]:
            toks = [self.dims[0], *toks]
        elif self.dims and toks[1:3] == ["-", ">"] and toks[4:5] == [")"]:
            toks = [*toks[:4], ",", self.dims[0], *toks[4:]]
        rest = toks
        spider = toks[1:3] == ["-", ">"] and toks[4:5] == [","]
        if spider and toks[0].isdigit() and toks[3].isdigit():
            legs, rest = (int(toks[0]), int(toks[3])), toks[5:]
        elif kind not in ("F", "T", "Ti"):
            raise RangeUnread(f"node {name}: no 'inputs -> outputs, dimension'")
        dim, rest = _expr(rest)
        if not _size(dim, self.dims):
            raise RangeUnread(f"node {name}: a dimension that is no product of 'dim' names")
        if rest[:1] != [")"]:
            raise RangeUnread(f"node {name}: more than a dimension in its brackets")
        read = ("Z", "X", "W") if spider else ("F", "T", "Ti")
        if kind not in read or not sum(legs) or (kind == "W" and legs[0] != 1):
            raise RangeUnread(f"node {name}: the generator {kind} next to general boxes")
        phases: tuple[tuple[str, Ex], ...] = ()
        if rest[1:]:
            if rest[1:3] != ["phase", "{"] or kind not in ("Z", "X"):
                raise RangeUnread(f"node {name}: {rest[1]} next to general boxes")
            phases = self.entries(name, rest[3:])
        self.nodes.append(Nd(name, kind, legs[0], legs[1], dim, phases))

    def entries(self, node: str, toks: Toks) -> tuple[tuple[str, Ex], ...]:
        """The phases ``level: value, ..}``."""
        out: list[tuple[str, Ex]] = []
        while True:
            if len(toks) < 3 or toks[1] != ":" or not R._is_word(toks[0]):
                raise RangeUnread(f"node {node}: phases that are not 'level: value'")
            level = toks[0]
            e, toks = _expr(toks[2:])
            if not _fine(e, self.dims):
                raise RangeUnread(
                    f"node {node}: a phase with a function, with a divisor that is not surely "
                    "positive, or with an exponent that is no sum"
                )
            if not level.isdigit() and not (toks == ["}"] and not out and R._is_name(level)):
                raise RangeUnread(f"node {node}: a name for the level next to other phases")
            if out and int(level) <= int(out[-1][0]):
                raise RangeUnread(f"node {node}: levels that do not rise")
            out.append((level, e))
            if toks == ["}"]:
                return tuple(out)
            if toks[:1] != [","]:
                raise RangeUnread(f"node {node}: phases that end early")
            toks = toks[1:]

    def ranges(self, rg: Rg, items: Sequence[Toks]) -> Rg:
        """``rg`` with the indices of ``j<n, ..``."""
        for item in items:
            known = [*rg.names, *self.known]
            new = [t for t in dict.fromkeys(item) if _index_name(t) and t not in known]
            if "in" in item:
                raise RangeUnread(WORDS)
            c = _whole(item, [*known, *new])
            if item[1:2] == ["<"] and item[0] in new:
                c = ("and", ("le", ("num", 0), ("var", item[0])), c)
            rg = Rg((*rg.names, *new), both(rg.cond, c))
        return rg

    def head(self, toks: Toks) -> _Box:
        """A box without what it holds."""
        said: dict[str, str | None] = {}
        head = toks
        for word in ("in", "index", "as"):
            said[word] = None
            if word in head[:-1]:
                i = head.index(word)
                said[word], head = head[i + 1], head[:i] + head[i + 2 :]
        head, when = _cut(head)
        parent = next((b for b in self.boxes if b.name == said["in"]), None)
        if said["in"] is not None and parent is None:
            raise RangeUnread(WORDS)
        rg = Rg() if parent is None else parent.rg
        number = f"#{256 * (len(self.boxes) + 1)}"
        copies: Ex | None = None
        if "<" in head:
            if said["index"] is not None:
                raise RangeUnread("'index' next to ranges")
            rg = self.ranges(rg, _split(head))
        else:
            count, rest = _term(head, self.known)
            copies = count if when is None and parent is None else None
            j = said["index"] or number
            if rest or j in (*rg.names, *self.known):
                raise RangeUnread(f"{' '.join(toks)!r} is no count with an index")
            low, high = ("le", ("num", 0), ("var", j)), ("lt", ("var", j), count)
            rg = Rg((*rg.names, j), both(rg.cond, ("and", low, high)))
        if when is not None:
            rg = replace(rg, cond=both(rg.cond, _whole(when, [*rg.names, *self.known])))
        if set(rg.names) & RESERVED:
            raise RangeUnread("an index named by a word of conditions")
        name = said["as"] or number
        return _Box(name, rg, said["in"], count=copies, ruled="<" in head)

    def box(self, toks: Toks) -> None:
        if ":" not in toks:
            raise RangeUnread("a repeat without ':'")
        at = toks.index(":")
        self.hold(self.head(toks[:at]), toks[at + 1 :])

    def hold(self, box: _Box, toks: Toks) -> None:
        """``box`` with the nodes or legs ``toks``."""
        nodes: list[str] = []
        ports: list[Port] = []
        for item in _split(toks):
            if len(item) == 1 and R._is_word(item[0]):
                nodes.append(item[0])
            elif item[1:2] == ["="] and item[3:4] == ["("]:
                self.node(item[0], item[2], item[4:])
                nodes.append(item[0])
            elif len(item) == 3:
                ports.append(_port(item))
            else:
                raise RangeUnread(f"{' '.join(item)!r} in a repeat")
        if nodes and ports:
            raise RangeUnread("nodes and legs in one repeat")
        self.boxes.append(replace(box, nodes=tuple(nodes), ports=tuple(ports)))

    def named(self, name: str) -> _Box | None:
        return next((b for b in self.boxes if b.name == name), None)

    def pairs(self, toks: Toks) -> None:
        """``pairs NAME of NAME index NAME: ..``: a copy for the copies ``j < m`` of a box."""
        if toks[1:2] != ["of"] or toks[3:4] != ["index"] or toks[5:6] != [":"]:
            raise RangeUnread("a pair box in another form")
        name, m, of = toks[0], toks[4], self.named(toks[2])
        if of is None or of.count is None or len(of.rg.names) != 1 or not of.nodes:
            raise RangeUnread("pairs of a box that is not a number of copies of nodes")
        (j,) = of.rg.names
        if m in RESERVED or m in (j, *self.known):
            raise RangeUnread(f"the index {m} of a pair box has another meaning")
        rg = Rg((j, m), self.partners(of, m, ("lt", ("var", j), ("var", m))))
        self.hold(_Box(name, rg, None, count=of.count, pair=True), toks[6:])

    @staticmethod
    def partners(of: _Box, m: str, order: Cd) -> Cd:
        """The copies ``j`` and ``m`` of ``of`` in ``order``."""
        other = put(of.rg.cond, {of.rg.names[0]: ("var", m)})
        return both(both(of.rg.cond, other), order)

    def side(self, toks: Toks, right: bool) -> None:
        """``left NAME: PORTS``, ``right NAME: PORTS``: a leg for each later, or earlier, copy."""
        pair = self.named(toks[0]) if toks[1:2] == [":"] else None
        if pair is None or not pair.pair or len(pair.rg.names) != 2 or pair.up is not None:
            raise RangeUnread("legs of something else than a pair box")
        ports = tuple(_port(x) for x in _split(toks[2:]))
        (j, m), of = pair.rg.names, next((b for b in self.boxes if ports[0][0] in b.nodes), None)
        if of is None or of.rg.names != (j,):
            raise RangeUnread("legs of a pair box outside of its box")
        a, b = ("var", j), ("var", m)
        cond = self.partners(of, m, ("lt", b, a) if right else ("lt", a, b))
        name = f"#{256 * (len(self.boxes) + 1)}"
        twin = pair.name if right else None
        base = None if right else pair.name
        self.boxes.append(
            _Box(name, Rg((j, m), cond), of.name, ports=ports, pair=True, twin=twin, base=base)
        )

    def copy_scalar(self, toks: Toks) -> None:
        if toks[:1] != ["scalar"] or toks[2:3] != [":"] or toks[1] in self.copied:
            raise RangeUnread("a copy scalar in another form, or a second one")
        self.copied[toks[1]] = self.value(toks[3:])

    def bind(self, toks: Toks) -> None:
        """The items of a ``dim``, ``count`` or ``let`` line."""
        for item in _split(toks):
            if len(item) == 1 and item[0] in self.known:
                continue
            if len(item) == 3 and item[1] == "=" and item[2].isdigit() and R._is_name(item[0]):
                self.values.append((item[0], int(item[2])))
            else:
                self.given.append(_whole(item, self.known))

    def line(self, toks: Toks) -> None:
        if not toks:
            return
        word, rest = toks[0], toks[1:]
        if toks[1:2] == ["="] and toks[3:4] == ["("]:
            self.node(word, toks[2], toks[4:])
        elif word == "wire":
            try:
                self.wires += R._wires(rest, ["-", "-"])
            except R._Refused as exc:
                raise RangeUnread(str(exc)) from exc
        elif word == "link":
            self.links.append(rest)
        elif word in ("inputs", "outputs"):
            body, when = _cut(rest)
            self.items.setdefault(word, []).extend((x, when) for x in _split(body))
        elif word == "repeat":
            self.box(rest)
        elif word in ("dim", "count", "let"):
            self.bind(rest)
        elif word == "scalar":
            self.scalar(rest)
        elif word == "pairs":
            self.pairs(rest)
        elif word in ("left", "right") and rest:
            self.side(rest, word == "right")
        elif word == "copy":
            self.copy_scalar(rest)
        else:
            raise RangeUnread(f"a line that begins with {word}")

    def scalar(self, toks: Toks) -> None:
        if self.scalars:
            raise RangeUnread("more than one scalar")
        self.scalars.append(self.value(toks))

    def value(self, toks: Toks) -> Ex:
        """The scalar ``toks``."""
        e, rest = _expr(toks)
        if rest:
            raise RangeUnread("a scalar in this form")
        if {"pi", "I"} & {*self.known}:
            raise RangeUnread("a scalar next to a name pi or I")
        if not _said(e, self.known):
            raise RangeUnread("a scalar with another name or function")
        return e

    # -- places

    def end(
        self, toks: Toks, legs: Mapping[Port, Rg], names: list[str]
    ) -> tuple[list[str], Cd, tuple[Port, tuple[Ex, ...]]]:
        """One end ``P[..]`` after the names bound so far."""
        items: list[Toks] | None
        terms: list[Ex]
        port, said = _port(toks[:3]), "".join(toks)
        if port not in legs:
            raise RangeUnread(f"{said} is no leg")
        rg = legs[port]
        items = None
        if len(toks) > 3:
            if toks[3] != "[" or toks[-1] != "]":
                raise RangeUnread(f"{said} is no leg with indices")
            items = [] if len(toks) == 5 else _split(toks[4:-1])
        if items is None:
            single = dict.fromkeys(rg.names)
        else:
            single = dict.fromkeys(t[0] for t in items if len(t) == 1 and _index_name(t[0]))
        new = [x for x in single if x not in names and x not in self.known]
        names = [*names, *new]
        if items is not None and len(items) != len(rg.names):
            raise RangeUnread(f"{said} has another number of indices than its box")
        terms = [("var", x) for x in rg.names] if items is None else []
        for item in items or ():
            e, rest = _term(item, [*names, *self.known])
            if rest:
                raise RangeUnread(f"{' '.join(item)!r} is no sum of indices")
            terms.append(e)
        guard = put(rg.cond, dict(zip(rg.names, terms, strict=True))) if new else ("tt",)
        return names, guard, (port, tuple(terms))

    def family(self, ends: Sequence[Toks], when: Toks | None, legs: Mapping[Port, Rg]) -> Fam:
        names: list[str] = []
        cond: Cd = ("tt",)
        out = []
        for toks in ends:
            names, guard, end = self.end(toks, legs, names)
            cond = both(cond, guard)
            out.append(end)
        if when is not None:
            cond = both(cond, _whole(when, [*names, *self.known]))
        return Fam(tuple(names), cond, tuple(out))

    def link(self, toks: Toks, legs: Mapping[Port, Rg]) -> Fam:
        body, when = _cut(toks)
        at = next((i for i in range(len(body)) if body[i : i + 2] == ["-", ">"]), None)
        if at is None:
            raise RangeUnread(f"'link {' '.join(toks)}' is not 'P[..] -> Q[..]'")
        a, b = body[:at], body[at + 2 :]
        try:
            return self.family([a, b], when, legs)
        except RangeUnread as first:
            try:
                f = self.family([b, a], when, legs)
            except RangeUnread:
                raise first from None
            return replace(f, ends=f.ends[::-1])

    def places(self) -> Source:
        """Names to places, free legs to the boundary."""
        order = [n.name for n in self.nodes]
        titles = [b.name for b in self.boxes]
        if len({*order}) != len(order) or len({*titles}) != len(titles):
            raise RangeUnread("a name declared twice")
        if not all(map(R._is_name, order)):
            raise RangeUnread("a node named by a word of the language")
        homes: dict[str, _Box] = {}
        for b in self.boxes:
            for n in b.nodes:
                if n not in order:
                    raise RangeUnread(f"{n} is no node")
                if n in homes:
                    raise RangeUnread(f"node {n} is in two boxes")
                homes[n] = b
        ports = [
            (n.name, out, i)
            for n in self.nodes
            for out, k in ((False, n.ins), (True, n.outs))
            for i in range(k)
        ]
        legs = self.legs(ports, homes)
        self.check_names(homes)

        def every(p: Port) -> Fam:
            rg = legs[p]
            return Fam(rg.names, rg.cond, ((p, tuple(("var", x) for x in rg.names)),))

        links = []
        for p, q in self.wires:
            if p not in legs or q not in legs:
                raise RangeUnread("a wire between legs of other ranges")
            near, far = every(p), every(q)
            if legs[p] != legs[q] or not self.together(p, q, homes):
                if self.facing(p, q, homes):
                    far = replace(near, ends=((q, near.ends[0][1][::-1]),))
                elif self.facing(q, p, homes):
                    near = replace(far, ends=((p, far.ends[0][1][::-1]),))
                else:
                    raise RangeUnread("a wire between legs of other ranges")
            links.append(replace(near, ends=(*near.ends, *far.ends)))
        links += [self.link(t, legs) for t in self.links]
        slots = {
            side: [self.family([t], when, legs) for t, when in self.items.get(side, [])]
            for side in ("inputs", "outputs")
        }
        met = {p for f in (*links, *slots["inputs"], *slots["outputs"]) for p, _ in f.ends}
        for side, out in (("inputs", False), ("outputs", True)):
            if any(p[1] is not out for f in slots[side] for p, _ in f.ends):
                raise RangeUnread(f"a leg of the other side in {side}")
            if side not in self.items:
                slots[side] = [every(p) for p in ports if p[1] is out and p not in met]
            if self.plain():
                self.apart([p for f in slots[side] for p, _ in f.ends], legs)
        copies = []
        for b in self.boxes:
            if b.name in self.copied and b.count is not None:
                copies.append(Cop(self.copied[b.name], b.count, b.pair))
        if len(copies) != len(self.copied):
            raise RangeUnread("a copy scalar of something else than a number of copies")
        return Source(
            self.nodes,
            [homes[n].rg if n in homes else Rg() for n in order],
            [(p, legs[p]) for p in ports],
            links,
            [*slots["inputs"], *slots["outputs"]],
            self.given,
            self.values,
            self.dims,
            self.scalars,
            copies,
        )

    def together(self, p: Port, q: Port, homes: Mapping[str, _Box]) -> bool:
        """The copies of ``p`` and ``q`` are those of one box, one leg grows into the box of the
        other, or both are over written ranges."""
        a, b = (next((x for x in self.boxes if z in x.ports), homes.get(z[0])) for z in (p, q))
        if a is None or b is None or self.under(a, b) or self.under(b, a):
            return True
        return (a.base or a.name) == (b.base or b.name) or (a.ruled and b.ruled)

    def facing(self, p: Port, q: Port, homes: Mapping[str, _Box]) -> bool:
        """The leg ``q`` faces the second partners of the pair box of ``p``."""
        twin = next((b.twin for b in self.boxes if q in b.ports), None)
        return twin is not None and p[0] in homes and homes[p[0]].name == twin

    def plain(self) -> bool:
        """The text has no range, no link and no indexed boundary."""
        items = [x for side in self.items.values() for x in side]
        ruled = any(b.ruled for b in self.boxes)
        return not (self.links or ruled or any(w is not None or "[" in t for t, w in items))

    def apart(self, ports: Sequence[Port], legs: Mapping[Port, Rg]) -> None:
        """RangeUnread when copies of a box follow each other on the boundary with several legs."""
        ranges = [legs[p] for p in ports if legs[p].names]
        if len({*ranges}) != len(ranges):
            raise RangeUnread("two boundary legs of one box")
        if any(b.pair and (p in b.ports or p[0] in b.nodes) for b in self.boxes for p in ports):
            raise RangeUnread("a boundary leg of a pair box")

    def legs(self, ports: Sequence[Port], homes: Mapping[str, _Box]) -> dict[Port, Rg]:
        """The indices of every leg; a leg on a wire into a box from outside has one copy for
        each copy of the inner end."""
        own: dict[Port, _Box | None] = {p: homes.get(p[0]) for p in ports}
        seen: set[Port] = set()
        for b in self.boxes:
            for p in b.ports:
                home = homes.get(p[0])
                if p not in own or p in seen or (None if home is None else home.name) != b.up:
                    raise RangeUnread(f"a leg of {p[0]} repeated outside the box of its node")
                seen.add(p)
                own[p] = b
        out = {}
        for p in ports:
            far = [y for w in self.wires for x, y in (w, w[::-1]) if x == p]
            here, there = own[p], own.get(far[0]) if far else None
            if there is not None and there != here and self.under(here, there):
                here = there
            out[p] = Rg() if here is None else here.rg
        return out

    def under(self, a: _Box | None, b: _Box) -> bool:
        """The box ``b`` lies in ``a``, None for no box."""
        if a is None:
            return True
        up = next((x for x in self.boxes if x.name == b.up), None)
        return up is not None and (up == a or self.under(a, up))

    def check_names(self, homes: Mapping[str, _Box]) -> None:
        """The names in phases have values, and no level has the name of one."""
        for n in self.nodes:
            near = homes[n.name].rg.names if n.name in homes else ()
            for level, e in n.phases:
                if lost := sorted({*names_in(e)} - {*near, *self.known, level}):
                    raise RangeUnread(f"node {n.name}: the phase names {lost[0]}, not a count")
                if level in self.known:
                    raise RangeUnread(f"node {n.name}: a level named as a count")


def _lines(text: str) -> list[Toks]:
    return [R._WORD.findall(row) for row in text.replace(";", "\n").split("\n")]


def read_values(text: str) -> list[tuple[str, int]]:
    """The names that lines ``NAME = NUMBER`` give a value."""
    return [
        (item[0], int(item[2]))
        for row in _lines(text)
        if row[:1] and row[0] in ("dim", "count", "let")
        for item in _split(row[1:])
        if len(item) == 3 and item[1] == "=" and item[2].isdigit()
    ]


def read_ranges(text: str, names: Sequence[str]) -> Source:
    """``text`` read as Lean reads it, ``names`` having values from outside."""
    if R._GAP.search(text):
        raise RangeUnread("a blank inside a mark or beside a dot")
    lines = _lines(text)
    known = [*(x for x, _ in read_values(text)), *names]
    if len({*known}) != len(known) or not all(map(R._is_name, known)):
        raise RangeUnread("a name with two values")
    dims = [x[0] for row in lines if row[:1] == ["dim"] for x in _split(row[1:]) if x]
    out = _Text(known, dims)
    for row in lines:
        out.line(row)
    return out.places()


__all__ = [
    "Cd",
    "Cop",
    "Ex",
    "Fam",
    "Nd",
    "Port",
    "RangeUnread",
    "Rg",
    "Source",
    "names_in",
    "read_ranges",
    "read_values",
]
