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

"""Reader and writer of DSL programs with general boxes.

A program is general when a ``repeat`` gives ranges (``j<n``, ``w in 2^n``), a ``link``
statement joins ports by a rule, or an ``inputs`` / ``outputs`` item has ``[..]`` or ``when``.
Every other statement reads as in :mod:`~archytaszx.repl.parser`; ``repeat n as V index j`` is
``repeat j<n as V``. :func:`general_text` writes the statements that read back as a diagram.
"""

from __future__ import annotations

import contextlib
import re
from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Literal

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult
from archytaszx.diagram.general import (
    Box,
    DigitSum,
    Family,
    GeneralDiagram,
    Reading,
    port_text,
    reading_text,
)
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, range_text, wires_text
from archytaszx.diagram.ranges import (
    Cond,
    Lin,
    RangeError,
    Term,
    Word,
    both,
    names_of,
    num,
    show_cond,
    subst,
    var,
)
from archytaszx.repl.countrange import range_hint
from archytaszx.repl.parser import (
    _DSL_BINDING_RE,
    _DSL_COPY_SCALAR_RE,
    _DSL_REF_RE,
    _IDENTIFIER,
    ParseDomainError,
    ParseGrammarError,
    _box_mult,
    _carried,
    _check_bound_phases,
    _did_you_mean,
    _draft_dims,
    _Dsl,
    _dsl_prepass,
    _expand,
    _keyword,
    _name,
    _parse_expr,
    _phases,
    _place_nodes,
    _Prepass,
    _role_table,
    _scalar_of,
    _set_phases,
    _split_token,
)
from archytaszx.repl.rangetext import (
    RangeTextError,
    read_cond,
    read_range,
    read_term,
    split_top,
    split_when,
)

_PORT = rf"{_IDENTIFIER}\.(?:in|out)[0-9]+"
_LINK_RE = re.compile(rf"link\s+{_PORT}")
_WORD_RANGE_RE = re.compile(r"\bin\s+\w+\s*\^")
_FAMILY_END_RE = re.compile(rf"{_PORT}\s*\[|\bwhen\b|\(")
_HEAD_RE = re.compile(
    rf"repeat\s+(?P<range>.+?)(?:\s+as\s+(?P<name>{_IDENTIFIER}))?"
    rf"(?:\s+index\s+(?P<index>{_IDENTIFIER}))?(?:\s+in\s+(?P<parent>{_IDENTIFIER}))?"
)
_END_RE = re.compile(
    rf"(?:(?P<port>{_PORT})|\((?P<block>[^()\[\]]*)\))\s*(?:\[(?P<terms>.*)\])?", re.DOTALL
)
_STATED_RE = re.compile(rf"(?P<name>{_IDENTIFIER})\s*(?:<|>|!=|=\s*[^\s0-9-])")
_READING_RE = re.compile(rf"\bval\s*\(|(?P<word>{_IDENTIFIER})\s*\[")
_BARE_RE = re.compile(_IDENTIFIER)
_OLD_BOXES = ("box", "chain", "pairs", "tree", "align", "left", "right")


def _head_and_scope(text: str) -> tuple[str, str] | None:
    """A ``repeat`` statement before and after its colon."""
    match = re.search(r":(?!=)", text)
    return None if match is None else (text[: match.start()].strip(), text[match.end() :].strip())


def _has_ranges(text: str) -> bool:
    parts = _head_and_scope(text)
    return parts is not None and ("<" in parts[0] or _WORD_RANGE_RE.search(parts[0]) is not None)


def is_general(statements: Sequence[str]) -> bool:
    """Whether a program needs this reader."""
    for text in statements:
        keyword, rest = _keyword(text)
        if keyword == "repeat" and _has_ranges(text):
            return True
        if _LINK_RE.match(text):
            return True
        if keyword in ("inputs", "outputs") and _FAMILY_END_RE.search(rest):
            return True
    return False


def prepass(statements: Sequence[str]) -> _Prepass:
    """:func:`~archytaszx.repl.parser._dsl_prepass` of a general program."""
    plain = []
    for text in statements:
        parts = _head_and_scope(text) if text.startswith("repeat") else None
        if parts is not None and _has_ranges(text):
            text = f"repeat 1: {parts[1]}"
        if not _LINK_RE.match(text):
            plain.append(text)
    return _dsl_prepass(plain)


@dataclass(slots=True)
class _Repeat:
    """One ``repeat`` as written."""

    ranges: str
    counted: bool
    index: str | None
    parent: str | None
    nodes: list[str]
    ports: list[str]
    copy_scalar: str | None = None


@dataclass
class GeneralDsl(_Dsl):
    """One parse of the general program ``source``."""

    repeats: dict[str, _Repeat] = field(default_factory=dict)
    links: list[str] = field(default_factory=list)
    slots: list[tuple[str, str]] = field(default_factory=list)
    stated: list[str] = field(default_factory=list)
    readings: dict[str, Reading] = field(default_factory=dict)
    source: str = ""

    def statement(self, text: str) -> None:
        keyword, rest = _keyword(text)
        if keyword == "repeat":
            self.repeat(text)
        elif _LINK_RE.match(text):
            self.links.append(rest)
        elif keyword in ("inputs", "outputs") and not rest.startswith("="):
            self.slots.append((keyword, rest))
        elif keyword in _OLD_BOXES and not rest.startswith(("=", "-")):
            raise ParseGrammarError(
                f"{text!r}: a program with ranges or links takes no '{keyword}' statement; "
                "write 'repeat' ranges and 'link'"
            )
        else:
            super().statement(text)

    def binding(self, keyword: str, rest: str) -> None:
        """``count n >= 1, l < n`` besides the plain items."""
        plain = []
        for item in split_top(rest):
            match = _STATED_RE.match(item)
            if match is None or keyword == "let" or _DSL_BINDING_RE.fullmatch(item):
                plain.append(item)
            else:
                plain.append(match["name"])
                self.stated.append(item)
        super().binding(keyword, ", ".join(plain))

    def repeat(self, text: str) -> None:
        parts = _head_and_scope(text)
        head = None if parts is None else _HEAD_RE.fullmatch(parts[0])
        if parts is None or head is None:
            raise ParseGrammarError(
                f"{text!r} is not 'repeat RANGES [when COND] [as NAME] [in P]: nodes or ports'"
            )
        nodes: list[str] = []
        ports: list[str] = []
        for item in split_top(parts[1]):
            if len(_split_token(item, "->")) > 1:
                nodes.extend(self.link(item))
            elif _DSL_REF_RE.fullmatch(item):
                ports.append(item)
            else:
                nodes.extend(end for end, _ in self.chain_item(item))
        if nodes and ports:
            raise ParseGrammarError(f"{text!r} mixes nodes and ports")
        name = _name(head["name"], "box") if head["name"] else f"~{len(self.repeats)}"
        if name in self.repeats:
            raise ParseGrammarError(f"box {name!r} is declared twice")
        self.repeats[name] = _Repeat(
            head["range"], not _has_ranges(text), head["index"], head["parent"], nodes, ports
        )

    def copy_scalar(self, text: str) -> None:
        match = _DSL_COPY_SCALAR_RE.fullmatch(text)
        assert match is not None
        box = self.repeats.get(match["name"])
        if box is None or box.copy_scalar is not None or box.ports:
            raise ParseGrammarError(f"{text!r}: no box of nodes {match['name']!r}, or two scalars")
        box.copy_scalar = match["expr"]

    # -- ranges

    def counts(self) -> tuple[str, ...]:
        """The names a range may read as counts, by name."""
        return tuple(sorted({*self.declared_counts, *self.mults} - self.dims()))

    def dims(self) -> set[str]:
        """The names a range may read as dimensions."""
        used = (
            {self.default_dim} if self.used_default and self.default_dim.isidentifier() else set()
        )
        return {*self.declared_dims, *used}

    def boxes_built(self) -> list[Box]:
        """The boxes in declaration order, each parent before its children."""
        known = (*self.counts(), *sorted(self.dims()))
        places = {name: i for i, name in enumerate(self.repeats)}
        out: list[Box] = []
        for name, box in self.repeats.items():
            parent = None
            if box.parent is not None:
                parent = places.get(box.parent)
                if parent is None or parent >= len(out):
                    raise ParseGrammarError(
                        f"unknown box {box.parent!r}, or declared after its child"
                        + _did_you_mean(box.parent, places)
                    )
            above = Range() if parent is None else out[parent].range
            ranges = box.ranges
            if box.counted:
                index = box.index or self._fresh({*known, *above.names})
                ranges = f"{index} < {self._counted(ranges)}"
            elif box.index is not None:
                raise ParseGrammarError(f"'index {box.index}': the ranges name the indices")
            try:
                rng = read_range(ranges, above, known)
            except RangeError as exc:
                if box.counted and (named := range_hint(box.ranges)):
                    raise ParseGrammarError(
                        f"'repeat {box.ranges}': no bound of one index{named}"
                    ) from exc
                lost = re.search(r"index '(\w+)' needs", str(exc))
                hint = f"; a count is declared by 'count {lost[1]}'" if lost else ""
                raise ParseGrammarError(f"{exc}{hint}") from exc
            out.append(Box(name, rng, parent))
        return out

    def _fresh(self, taken: Collection[str]) -> str:
        """An index name that no word of the program is."""
        used = {*re.findall(r"\w+", self.source), *taken}
        return next(n for n in ("j", *(f"j{i}" for i in range(1, len(used) + 2))) if n not in used)

    @staticmethod
    def _counted(text: str) -> str:
        """An old multiplicity as an index term."""
        expr = _box_mult(text.removeprefix("literal")).to_sympy()
        return str(sp.expand(expr))

    # -- ports

    def port(self, text: str, ids: Mapping[str, NodeId]) -> PortRef:
        port = self.ref(text, ids)
        node = list(self.nodes.values())[int(port.node_id)]
        legs = node.inputs if port.direction is Direction.INPUT else node.outputs
        if port.index >= len(legs):
            raise ParseGrammarError(f"{text.strip()} is no port of its node")
        return port

    def family_of(
        self,
        kind: str,
        ends: Sequence[str],
        when: str | None,
        text: str,
        ids: Mapping[str, NodeId],
        ranges: Callable[[PortRef], Range],
    ) -> Wires[PortRef]:
        """One ``link``, or one ``inputs`` / ``outputs`` item; the names of a link are read off
        its first end, or off its second when the first uses names it does not bind."""
        try:
            return self._family_from(kind, ends, when, text, ids, ranges, False)
        except (ParseGrammarError, RangeTextError):
            if kind != "link":
                raise
            with contextlib.suppress(ParseGrammarError, RangeTextError):
                return self._family_from(kind, ends, when, text, ids, ranges, True)
            raise

    def _family_from(
        self,
        kind: str,
        ends: Sequence[str],
        when: str | None,
        text: str,
        ids: Mapping[str, NodeId],
        ranges: Callable[[PortRef], Range],
        backwards: bool,
    ) -> Wires[PortRef]:
        """The family with its ends read in order, or from the last."""
        known = (*self.counts(), *self.dims())
        scope: dict[str, Term] = {}
        guard: list[Cond] = []
        built: list[tuple[PortRef, tuple[Term, ...]]] = []
        for end in reversed(ends) if backwards else ends:
            match = _END_RE.fullmatch(end.strip())
            if match is None or (match["block"] is not None and kind == "link"):
                raise ParseGrammarError(f"{text!r}: {end.strip()!r} is not 'NAME.outI[TERMS]'")
            names = [match["port"]] if match["port"] else split_top(match["block"])
            for port in (self.port(name, ids) for name in names):
                rng = ranges(port)
                items = list(rng.names) if match["terms"] is None else split_top(match["terms"])
                items = [item for item in items if item]
                if len(items) != len(rng.vars):
                    raise ParseGrammarError(
                        f"{text!r}: {end.strip()!r} needs {len(rng.vars)} indices "
                        f"[{', '.join(rng.names)}], got {len(items)}"
                    )
                values: dict[str, Term] = {}
                bound = False
                for name, v, item in zip(rng.names, rng.vars, items, strict=True):
                    if _BARE_RE.fullmatch(item) and item not in scope and item not in known:
                        bound = True
                        if isinstance(v, Word):
                            late = names_of(v) & set(rng.names) - {name} - values.keys()
                            if late:
                                raise ParseGrammarError(
                                    f"{text!r}: the range of {item} needs {min(late)}, "
                                    "whose term uses a name not bound before it"
                                )
                            size, base = subst(v.size, values), subst(v.base, values)
                            scope[item] = Word(item, size, base)
                        else:
                            scope[item] = var(item)
                    if item in scope:
                        values[name] = scope[item]
                    else:
                        with contextlib.suppress(ParseGrammarError, RangeTextError):
                            values[name] = read_term(item, scope, known)
                terms = tuple(read_term(item, scope, known) for item in items)
                if bound:
                    guard.append(rng.at(terms))
                built.append((port, terms))
        if when is not None:
            guard.append(read_cond(when, scope, known))
        side: Literal["link", "inputs", "outputs"]
        side = "link" if kind == "link" else "inputs" if kind == "inputs" else "outputs"
        if backwards:
            built.reverse()
        return Wires(side, Range(tuple(scope.values()), both(*guard)), tuple(built), text)

    # -- phases

    def read_digits(self, text: str, rng: Range) -> str:
        """``text`` with ``val(w)``, ``val(w[a..b])`` and ``w[t]`` replaced by reading symbols."""
        known = (*self.counts(), *self.dims())
        scope: dict[str, Term] = dict(zip(rng.names, rng.vars, strict=True))
        words = {n for n, v in scope.items() if isinstance(v, Word)}
        out, pos = "", 0
        while (match := _READING_RE.search(text, pos)) is not None:
            if match["word"] is not None and match["word"] not in words:
                out, pos = out + text[pos : match.end()], match.end()
                continue
            stop = _closing(text, match.end() - 1)
            inner = text[match.end() : stop]
            reading: Reading
            if match["word"] is not None:
                term = read_term(text[match.start() : stop + 1], scope, known)
                assert isinstance(term, Lin)
                reading = term
            else:
                reading = _digit_sum(inner, scope, known)
            name = next((n for n, r in self.readings.items() if r == reading), None)
            if name is None:
                stem = "digits_"
                while stem in self.source:
                    stem += "_"
                name = f"{stem}{len(self.readings)}"
                self.readings[name] = reading
            out, pos = f"{out}{text[pos : match.start()]}{name}", stop + 1
        return out + text[pos:]

    def build(self) -> Diagram:
        try:
            return self._built()
        except RangeError as exc:
            raise ParseGrammarError(str(exc)) from exc

    def _built(self) -> Diagram:
        boxes = self.boxes_built()
        kept = list(self.wires)
        for text in self.links:
            left, _, right = text.partition("->")
            self.wires.append((left.split("[")[0].strip(), right.split("[")[0].strip()))
        self.boundary = {"outputs": [r for k, r in self.slots if k == "outputs"]}
        self.orient()
        self.wires, self.boundary = kept, {}
        drafts = dict(enumerate(self.nodes.values()))
        ids = {name: NodeId(i) for i, name in enumerate(self.nodes)}
        named = {name: ids[name] for name in self.nodes if "~" not in name}
        homes = self._homes(boxes, ids)
        legs = self._leg_boxes(boxes, homes, named)

        def ranges(port: PortRef) -> Range:
            box = legs.get(port, homes[int(port.node_id)])
            return Range() if box is None else boxes[box].range

        listed = [
            (kind, items, when)
            for kind, rest in self.slots
            for body, when in (split_when(rest),)
            for items in split_top(body)
        ]
        listed = [(k, item, when) for k, one, when in listed for item in _expand([one]) if item]
        fixed = {
            self.port(p, named)
            for text in (*self.links, *(item for _, item, _ in listed))
            for p in re.findall(_PORT, re.sub(r"\[[^\[\]]*\]", "", text))
        }
        pairs = self.wire_ports(drafts, ids, fixed)
        self._grow(pairs, boxes, homes, legs)
        wires = []
        for a, b in pairs:
            own = ranges(a)
            if ranges(b) != own:
                raise ParseGrammarError(
                    f"wire {self._shown(a)} -- {self._shown(b)} joins two ranges; write a 'link'"
                )
            text = f"wire {self._shown(a)} -- {self._shown(b)}"
            wires.append(Wires("link", own, ((a, own.vars), (b, own.vars)), text))
        for text in self.links:
            body, when = split_when(text)
            ends = _split_token(body, "->")
            if len(ends) != 2:
                raise ParseGrammarError(f"'link {text}' is not 'link PORT[..] -> PORT[..]'")
            wires.append(self.family_of("link", ends, when, f"link {text}", named, ranges))
        for kind, item, when in listed:
            shown = f"{kind} {item}" + (f" when {when}" if when else "")
            wires.append(self.family_of(kind, [item], when, shown, named, ranges))
            for port, _ in wires[-1].ends:
                if port.direction is not (
                    Direction.INPUT if kind == "inputs" else Direction.OUTPUT
                ):
                    raise ParseDomainError(f"{shown}: {self._shown(port)} is on the other side")
        met = {port for w in wires for port, _ in w.ends}
        for i, draft in drafts.items():
            for kind, direction, count in (
                ("inputs", Direction.INPUT, len(draft.inputs)),
                ("outputs", Direction.OUTPUT, len(draft.outputs)),
            ):
                for port in (PortRef(NodeId(i), direction, j) for j in range(count)):
                    if port not in met and all(k != kind for k, _ in self.slots):
                        shown = f"{kind} {self._shown(port)}"
                        own = ranges(port)
                        side = ((port, own.vars),)
                        wires.append(
                            Wires("inputs" if kind == "inputs" else "outputs", own, side, shown)
                        )
        wires.sort(key=lambda w: ("link", "inputs", "outputs").index(w.kind))
        return self._diagram(boxes, homes, legs, wires)

    def _shown(self, port: PortRef) -> str:
        name = list(self.nodes)[int(port.node_id)].split("~")[0]
        return port_text(name, port)

    def _homes(self, boxes: Sequence[Box], ids: Mapping[str, NodeId]) -> list[int | None]:
        """The innermost box of every node."""
        homes: list[int | None] = [None] * len(ids)
        for i, box in enumerate(self.repeats.values()):
            for name in _expand(box.nodes):
                if name not in ids:
                    raise ParseGrammarError(f"unknown node {name!r}" + _did_you_mean(name, ids))
                before = homes[int(ids[name])]
                if before is not None and before not in _above(boxes, i):
                    raise ParseGrammarError(
                        f"node {name!r} is in two boxes of which none is 'in' the other"
                    )
                homes[int(ids[name])] = i
        return homes

    def _leg_boxes(
        self, boxes: Sequence[Box], homes: Sequence[int | None], ids: Mapping[str, NodeId]
    ) -> dict[PortRef, int]:
        """The box of every port repeated on its own."""
        legs: dict[PortRef, int] = {}
        for i, box in enumerate(self.repeats.values()):
            if box.ports and box.copy_scalar is not None:
                raise ParseGrammarError("a copy scalar needs a box of nodes")
            for text in box.ports:
                port = self.port(text, ids)
                home = homes[int(port.node_id)]
                if port in legs:
                    raise ParseGrammarError(f"{text} is repeated twice")
                if boxes[i].parent != home:
                    inside = "outside boxes" if home is None else f"in {boxes[home].name}"
                    raise ParseGrammarError(
                        f"{text}: its node is {inside}; write 'repeat ... "
                        f"{'' if home is None else f'in {boxes[home].name}'}: {text}'"
                    )
                legs[port] = i
        return legs

    def _grow(
        self,
        pairs: Sequence[tuple[PortRef, PortRef]],
        boxes: Sequence[Box],
        homes: Sequence[int | None],
        legs: dict[PortRef, int],
    ) -> None:
        """Give the outer end of every wire into a box one leg per copy of the inner end."""
        for a, b in pairs:
            for outer, inner in ((a, b), (b, a)):
                box = legs.get(inner, homes[int(inner.node_id)])
                here = legs.get(outer, homes[int(outer.node_id)])
                if box is not None and box != here and here in _above(boxes, box):
                    legs[outer] = box

    def _diagram(
        self,
        boxes: list[Box],
        homes: list[int | None],
        legs: Mapping[PortRef, int],
        wires: Sequence[Wires[PortRef]],
    ) -> Diagram:
        """The diagram, its phases and scalars read over the indices."""
        drafts = dict(enumerate(self.nodes.values()))
        for i, draft in drafts.items():
            home = homes[i]
            rng = Range() if home is None else boxes[home].range
            drafts[i] = replace(
                draft,
                phase_entries=draft.phase_entries and self.read_digits(draft.phase_entries, rng),
                weight_entries=draft.weight_entries and self.read_digits(draft.weight_entries, rng),
            )
        scalars = {
            i: self.read_digits(r.copy_scalar, boxes[i].range)
            for i, r in enumerate(self.repeats.values())
            if r.copy_scalar is not None
        }
        held = Diagram()
        _place_nodes(held, drafts)
        names = {n for box in boxes for n in box.range.names} | set(self.readings)
        if clash := sorted(names & self.dims()):
            raise ParseGrammarError(f"{clash[0]!r} names both an index and a dimension")
        if clash := sorted(set(self.declared_counts) & self.dims()):
            raise ParseGrammarError(f"{clash[0]!r} names both a count and a dimension")
        dims = [*_draft_dims(drafts), *(Dim.symbol(n) for n in sorted(self.dims()))]
        mults = [Mult.symbol(n) for n in sorted({*self.counts(), *names})]
        _set_phases(held, drafts, _role_table(dims, mults), list(self.nodes))
        table = _role_table(dims, mults, _phases(held))
        for i, text in scalars.items():
            scalar = _scalar_of(_parse_expr(text, "scalar"), table)
            self._scoped(
                scalar.free_symbols & names, boxes[i].range, f"copy scalar {boxes[i].name}"
            )
            boxes[i] = replace(boxes[i], copy_scalar=scalar)
        for i, node in held.nodes.items():
            home = homes[int(i)]
            free = set(node.phase.free_symbols) if node.phase is not None else set()
            for leg in (*node.inputs, *node.outputs):
                free |= leg.dim.free_symbols
            rng = Range() if home is None else boxes[home].range
            self._scoped(free & names, rng, f"node {list(self.nodes)[int(i)]}")
        known = (*self.counts(), *sorted(self.dims()))
        powers = self._powers() - names - self.dims()
        family = Family(
            counts=tuple(sorted({*self.counts(), *powers})),
            dims=tuple(sorted(self.dims() | self._port_dims() - names - powers)),
            stated=tuple(read_cond(text, {}, known) for text in self.stated),
            nodes=tuple(zip(self.nodes, held.nodes.values(), strict=True)),
            boxes=tuple(boxes),
            homes=tuple(homes),
            legs=tuple(sorted(legs.items(), key=lambda p: p[0].sort_key())),
            wires=tuple(wires),
            readings=tuple(self.readings.items()),
        )
        scalar = Scalar.one()
        if self.scalar is not None:
            scalar = _scalar_of(_parse_expr(self.scalar, "scalar"), table)
            self._scoped(scalar.free_symbols & names, Range(), "the scalar")
        diagram = GeneralDiagram(family, scalar, {})
        uncarried = sorted(set(self.bindings) - _carried(diagram.carrier) - set(family.open))
        if uncarried:
            raise ParseDomainError(f"binding(s) {uncarried} name no symbol the diagram carries")
        diagram.set_parameters({**self.abstraction.bindings, **self.bindings})
        held.set_parameters(diagram.parameters)
        _check_bound_phases(held, list(self.nodes))
        return diagram

    def _port_dims(self) -> set[str]:
        """The names other than counts in the dimensions of the ports and phases."""
        used = {
            x for dim in _draft_dims(dict(enumerate(self.nodes.values()))) for x in dim.free_symbols
        }
        return used - set(self.counts())

    def _powers(self) -> set[str]:
        """The names that the dimensions of the ports and phases use only as exponents."""
        used = {
            s
            for dim in _draft_dims(dict(enumerate(self.nodes.values())))
            for s in dim.to_sympy().free_symbols
        }
        sizes = {str(s.name) for s in used if s.is_positive}
        return {str(s.name) for s in used} - sizes

    def _scoped(self, used: Collection[str], rng: Range, what: str) -> None:
        """Refuse an index read outside its box."""
        lost = sorted(set(used) - set(rng.names) - set(self.readings))
        if lost:
            raise ParseGrammarError(f"{what} reads the index {lost[0]!r} outside its box")


def _above(boxes: Sequence[Box], i: int) -> list[int | None]:
    """The boxes around box ``i``, then None."""
    out: list[int | None] = []
    parent = boxes[i].parent
    while parent is not None:
        out.append(parent)
        parent = boxes[parent].parent
    return [*out, None]


def _closing(text: str, at: int) -> int:
    """The place of the bracket that closes the one at ``at``."""
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] in "([") - (text[i] in ")]")
        if depth == 0:
            return i
    raise ParseGrammarError(f"unbalanced {text[at]!r} in {text!r}")


def _digit_sum(text: str, scope: Mapping[str, Term], counts: Collection[str]) -> DigitSum:
    """``w`` or ``w[a..b]`` inside ``val(..)``; an omitted end is the word's."""
    body, low, high = text.strip(), "", ""
    if ".." in body:
        if not body.endswith("]"):
            raise ParseGrammarError(f"val({text}) is not 'val(w)' or 'val(w[a..b])'")
        at = next(
            i for i in range(len(body)) if body[i] == "[" and _closing(body, i) == len(body) - 1
        )
        low, _, high = body[at + 1 : -1].partition("..")
        body = body[:at]
    word = read_term(body, scope, counts)
    if not isinstance(word, Word):
        raise ParseGrammarError(f"val({text}): {body} is no word")
    ends = [
        read_term(t, scope, counts) if t.strip() else end
        for t, end in ((low, num(0)), (high, word.length - 1))
    ]
    first, last = ends
    if isinstance(first, Word) or isinstance(last, Word):
        raise ParseGrammarError(f"val({text}): a position is a number")
    return DigitSum(word, first, last)


# -- text --------------------------------------------------------------------------------------


def general_text(diagram: GeneralDiagram) -> str:
    """The statements of ``diagram``; nodes and boxes keep their names."""
    from archytaszx.repl.blocktext import _declarations, _expr, _node, _symbols

    family = diagram.family
    names = [_stable(name, i, "g") for i, (name, _) in enumerate(family.nodes)]
    boxes = [_stable(box.name, i, "B") for i, box in enumerate(family.boxes)]
    readings = {name: reading_text(r) for name, r in family.readings}

    def shown(text: str) -> str:
        return re.sub(r"\b\w+\b", lambda m: readings.get(m[0], m[0]), text)

    roles = {n: r for n, r in _symbols(diagram.carrier).items() if n not in family.indices}
    roles |= dict.fromkeys(family.dims, "dimension") | dict.fromkeys(family.counts, "multiplicity")
    lines = _declarations(diagram.carrier, roles)
    for cond in family.stated:
        text = show_cond(cond)
        if not text[:1].isalpha():
            low, sign, high = re.split(r"(<=|<|=)", text, maxsplit=1)
            text = f"{high} {'>' + sign[1:] if sign != '=' else sign} {low}"
        lines.append(f"count {text}")
    for name, (_, node) in zip(names, family.nodes, strict=True):
        lines.append(f"{name} = {shown(_node(node))}")
    ports: dict[int, list[str]] = {}
    refs = {p: port_text(names[int(p.node_id)], p) for p in family.ports}
    for port, i in family.legs:
        ports.setdefault(i, []).append(refs[port])
    for i, box in enumerate(family.boxes):
        nodes = [names[k] for k, home in enumerate(family.homes) if home == i]
        parent = None if box.parent is None else family.boxes[box.parent].range
        head = range_text(box.range, parent)
        inside = "" if box.parent is None else f" in {boxes[box.parent]}"
        lines.append(f"repeat {head} as {boxes[i]}{inside}: {', '.join(nodes or ports.get(i, []))}")
        if box.copy_scalar is not None:
            lines.append(f"copy scalar {boxes[i]}: {shown(_expr(box.copy_scalar.to_sympy()))}")
    lines += [wires_text(w, refs, family.ports) for w in family.wires]
    if diagram.scalar != Scalar.one():
        lines.append(f"scalar {_expr(diagram.scalar.to_sympy())}")
    return "\n".join(lines)


def _stable(name: str, i: int, letter: str) -> str:
    """A name the text can declare: ``name`` itself, or a numbered one."""
    return f"{letter}{i}" if "~" in name else name


__all__ = ["GeneralDsl", "general_text", "is_general", "prepass"]
