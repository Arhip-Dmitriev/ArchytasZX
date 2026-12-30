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

"""Diagrams with general boxes: nodes, legs, wires and boundary slots numbered by index tuples.

A :class:`GeneralDiagram` holds a :class:`Family` in place of nodes, wires and bang boxes.
Reading or changing one of these on it raises :class:`GeneralBoxError`; code that supports
general boxes reads :attr:`~archytaszx.diagram.graph.Diagram.family` instead, None on every
other diagram. The scalar, the parameters and the source text stay readable.

:meth:`GeneralDiagram.at` puts numbers for counts and dimensions, and gives the plain diagram
once no range has a name left. Copies are placed node by node in declaration order, each by its
index tuple in lexicographic order; the legs of a leg range follow the same order.
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Collection, Iterable, Iterator, Mapping
from dataclasses import dataclass, replace
from functools import cached_property
from typing import Any, NoReturn, TypeAlias

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import powsimp, simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PhaseError, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBoxDomainError, Mult, _dim_at, _scalar_at
from archytaszx.diagram.graph import Diagram, Direction, GeneralBoxError, Node, NodeId, PortRef
from archytaszx.diagram.links import (
    LinkError,
    Range,
    Tuple,
    Wires,
    copies,
    fits,
    range_text,
    smallest_misfit,
    tuple_at,
    wires_text,
)
from archytaszx.diagram.ranges import (
    FALSE,
    MARK,
    TRUE,
    Cond,
    Lin,
    Point,
    RangeError,
    Term,
    Values,
    Word,
    at_most,
    below,
    both,
    conjuncts,
    hidden,
    names_of,
    num,
    satisfiable,
    show,
    show_cond,
    subst,
    subst_cond,
    subst_term,
    subst_word,
    value,
    var,
    word_value,
)

COPY_LIMIT = 1 << 16
"""The most copies of nodes, legs and wires one expansion makes."""


def port_text(node: str, port: PortRef) -> str:
    """``node.in0``."""
    return f"{node}.{'out' if port.direction is Direction.OUTPUT else 'in'}{port.index}"


@dataclass(frozen=True, slots=True)
class DigitSum:
    """``val(word[low..high])``: the digits of the word at these positions read as one number,
    most significant first; positions outside the word add no digit."""

    word: Word
    low: Lin
    high: Lin

    def given(self, values: Values) -> DigitSum:
        """This number with names replaced."""
        return DigitSum(
            subst_word(self.word, values), subst(self.low, values), subst(self.high, values)
        )

    def value(self, at: Point) -> int:
        """The number at numbers."""
        digits, base = word_value(self.word, at), value(self.word.base, at)
        out = 0
        for digit in digits[max(value(self.low, at), 0) : max(value(self.high, at) + 1, 0)]:
            out = out * base + digit
        return out

    def text(self) -> str:
        """``val(w)`` or ``val(w[a..b])``."""
        word = show(self.word)
        if (self.low, self.high) == (num(0), self.word.length - 1):
            return f"val({word})"
        return f"val({word}[{show(self.low)}..{show(self.high)}])"


Reading: TypeAlias = Lin | DigitSum

"""What a phase or scalar reads from a word."""


def _read_names(reading: Reading) -> frozenset[str]:
    """Every name a reading reads."""
    if isinstance(reading, Lin):
        return frozenset(names_of(reading))
    return frozenset().union(*(names_of(t) for t in (reading.word, reading.low, reading.high)))


def reading_text(reading: Reading) -> str:
    """``reading`` as the language writes it."""
    return reading.text() if isinstance(reading, DigitSum) else show(reading)


@dataclass(frozen=True, slots=True)
class Box:
    """A named range, the scalar of each of its copies, and the box its indices extend."""

    name: str
    range: Range
    parent: int | None = None
    copy_scalar: Scalar | None = None


@dataclass(frozen=True)
class Family:
    """The general form of a diagram.

    ``counts`` and ``dims`` are the names the ranges may read, ``stated`` the conditions the
    program puts on them. ``nodes`` holds each node once under its name, ``homes`` the box of a
    node, ``legs`` the box of a port with indices of its own. ``readings`` maps the symbols that
    phases and scalars use for digits to what they read.
    """

    counts: tuple[str, ...]
    dims: tuple[str, ...]
    stated: tuple[Cond, ...]
    nodes: tuple[tuple[str, Node], ...]
    boxes: tuple[Box, ...]
    homes: tuple[int | None, ...]
    legs: tuple[tuple[PortRef, int], ...]
    wires: tuple[Wires[PortRef], ...]
    readings: tuple[tuple[str, Reading], ...] = ()

    @cached_property
    def assumed(self) -> Cond:
        """Counts at least 0, dimensions at least 1, and the stated conditions."""
        least = [at_most(num(0), var(n)) for n in self.counts]
        least += [at_most(num(1), var(n)) for n in self.dims]
        return both(*least, *self.stated)

    @cached_property
    def ports(self) -> dict[PortRef, Range]:
        """The range of every port, in declaration order, inputs first."""
        legs = dict(self.legs)
        out: dict[PortRef, Range] = {}
        for i, (_, node) in enumerate(self.nodes):
            for direction in (Direction.INPUT, Direction.OUTPUT):
                for j in range(len(node.legs(direction))):
                    port = PortRef(NodeId(i), direction, j)
                    out[port] = self.range_of(legs.get(port, self.homes[i]))
        return out

    def range_of(self, box: int | None) -> Range:
        """The range of a box, no index outside boxes."""
        return Range() if box is None else self.boxes[box].range

    @cached_property
    def port_names(self) -> dict[PortRef, str]:
        """``v.out0`` per port."""
        return {p: port_text(self.nodes[int(p.node_id)][0], p) for p in self.ports}

    @cached_property
    def indices(self) -> frozenset[str]:
        """Every index name of a box and every symbol of a reading."""
        names = {n for box in self.boxes for n in box.range.names}
        return frozenset(names | {n for n, _ in self.readings})

    @cached_property
    def open(self) -> tuple[str, ...]:
        """The counts and dimensions the ranges, wires, readings and conditions still name."""
        used = set[str]()
        for cond in self.stated:
            used |= names_of(cond)
        for rng in (*(b.range for b in self.boxes), *(w.range for w in self.wires)):
            used |= names_of(rng.guard).union(*map(names_of, rng.vars))
        for wires in self.wires:
            used = used.union(*(names_of(t) for _, terms in wires.ends for t in terms))
        for _, reading in self.readings:
            used |= _read_names(reading)
        return tuple(n for n in (*self.counts, *self.dims) if n in used)

    @cached_property
    def misfit(self) -> str | None:
        """Why some port copy has not exactly one partner for some counts, or None."""
        try:
            found = fits(self.ports, self.wires, self.assumed)
            failed = ""
        except (LinkError, RangeError) as exc:
            found, failed = None, str(exc)
        if found is None and not failed:
            return None
        names = self.port_names
        named = (c for c in conjuncts(self.assumed) if names_of(c) <= set(self.open))
        small = smallest_misfit(self.ports, self.wires, self.open, both(*named))
        texts = found.texts if found is not None else ()
        by = f": {' and '.join(repr(t) for t in texts)}" if texts else ""
        if small is None:
            if found is None:
                return failed
            return f"{names[found.port]}: {found.what} at some counts{by}"
        port, copy, what, at = small
        text = names[port] + (f"[{', '.join(map(_shown, copy))}]" if copy else "")
        where = ", ".join(f"{k} = {v}" for k, v in at.items() if k in self.open)
        if found is not None and (port, what) != (found.port, found.what):
            by = ""
        return f"{text}: {what}{f' at {where}' if where else ''}{by}"

    def may(self, *conds: Cond) -> bool:
        """Whether some allowed counts satisfy ``conds``."""
        return satisfiable(self.assumed, *conds)

    @cached_property
    def normal(self) -> Family:
        """The family with its indices, and those of its wires, named by position."""
        taken = {*self.counts, *self.dims, *(n for n, _ in self.readings)}
        taken = taken.union(*map(names_of, self.stated))
        for _, node in self.nodes:
            taken |= set() if node.phase is None else node.phase.free_symbols
        for box in self.boxes:
            taken |= set() if box.copy_scalar is None else box.copy_scalar.free_symbols

        def fresh(stem: str) -> Iterator[str]:
            return (n for k in itertools.count() if (n := hidden(stem, k)) not in taken)

        names, symbols = fresh("index"), fresh("read")
        readings: dict[str, Reading] = {}

        def told(used: Iterable[str], values: Values) -> dict[str, Term]:
            """``values`` and a symbol for what each reading among ``used`` reads there."""
            here = [
                (n, subst(r, values) if isinstance(r, Lin) else r.given(values), r)
                for n, r in self.readings
                if n in used
            ]
            out = dict(values)
            for n, now, before in sorted(here, key=lambda x: str(x[1])):
                if now == before:
                    continue
                same = [m for m, r in readings.items() if r == now]
                new = same[0] if same else next(symbols)
                readings[new] = now
                out[n] = var(new)
            return out

        found: list[dict[str, Term]] = []
        boxes: list[Box] = []
        for box in self.boxes:
            values = dict(found[box.parent]) if box.parent is not None else {}
            rng = _range_named(box.range, values, names)
            found.append(values)
            scalar = box.copy_scalar
            if scalar is not None:
                scalar = _scalar_read(scalar, told(scalar.free_symbols, values))
            boxes.append(replace(box, range=rng, copy_scalar=scalar))
        wires = []
        for w in self.wires:
            values = {}
            rng = _range_named(w.range, values, fresh("wire"))
            ends = tuple((p, tuple(subst_term(t, values) for t in terms)) for p, terms in w.ends)
            wires.append(Wires(w.kind, rng, ends, w.text))
        indices = {n for values in found for n in values}
        nodes = []
        for (name, node), home in zip(self.nodes, self.homes, strict=True):
            if home is not None:
                used = set() if node.phase is None else node.phase.free_symbols
                node = node_read(node, told(used, found[home]))
            nodes.append((name, node))
        kept = [(n, r) for n, r in self.readings if not indices & _read_names(r)]
        return replace(
            self,
            boxes=tuple(boxes),
            wires=tuple(wires),
            nodes=tuple(nodes),
            readings=(*kept, *readings.items()),
        )

    @cached_property
    def key(self) -> tuple[object, ...]:
        """The content up to the names of nodes, boxes and indices."""
        return self.normal._content

    @property
    def _content(self) -> tuple[object, ...]:
        ports = {p: port_text(str(int(p.node_id)), p) for p in self.ports}
        return (
            self.counts,
            self.dims,
            tuple(map(show_cond, self.stated)),
            tuple(
                (
                    node.generator_type.name,
                    tuple(repr(p.dim) for p in node.inputs),
                    tuple(repr(p.dim) for p in node.outputs),
                    None if node.phase is None else node.phase.digest(),
                )
                for _, node in self.nodes
            ),
            tuple(
                (box.range, box.parent, None if box.copy_scalar is None else repr(box.copy_scalar))
                for box in self.boxes
            ),
            self.homes,
            tuple((ports[p], i) for p, i in self.legs),
            tuple((w.kind, w.range, tuple((ports[p], t) for p, t in w.ends)) for w in self.wires),
            self.readings,
        )

    def given(self, numbers: Mapping[str, int]) -> Family:
        """The family with numbers for some counts and dimensions; BangBoxDomainError when they
        break a condition of the program."""
        own = {n: v for n, v in numbers.items() if n in (*self.counts, *self.dims)}
        values: Values = {n: num(v) for n, v in own.items()}
        for cond in both(self.assumed).parts or (self.assumed,):
            if subst_cond(cond, values) == FALSE:
                shown = ", ".join(f"{n} = {v}" for n, v in own.items())
                raise BangBoxDomainError(f"{shown} breaks the condition {show_cond(cond)}")
        stated = (subst_cond(c, values) for c in self.stated)
        return replace(
            self,
            counts=tuple(n for n in self.counts if n not in own),
            dims=tuple(n for n in self.dims if n not in own),
            stated=tuple(c for c in stated if c != TRUE),
            boxes=tuple(replace(b, range=b.range.given(values)) for b in self.boxes),
            wires=tuple(w.given(values) for w in self.wires),
            readings=tuple(
                (n, subst(r, values) if isinstance(r, Lin) else r.given(values))
                for n, r in self.readings
            ),
        )

    def map(self, node: Callable[[Node], Node], scalar: Callable[[Scalar], Scalar]) -> Family:
        """The family with every node and copy scalar replaced."""
        return replace(
            self,
            nodes=tuple((name, node(n)) for name, n in self.nodes),
            boxes=tuple(
                b if b.copy_scalar is None else replace(b, copy_scalar=scalar(b.copy_scalar))
                for b in self.boxes
            ),
        )

    # -- copies

    def _numbers(self, names: frozenset[str], point: Point) -> dict[str, int]:
        """The integer value at ``point`` of each index and reading in ``names``."""
        out: dict[str, int] = {}
        readings = dict(self.readings)
        for name in sorted(names & self.indices):
            reading = readings.get(name)
            if reading is not None:
                out[name] = (
                    reading.value(point) if isinstance(reading, DigitSum) else value(reading, point)
                )
            elif isinstance(here := point.get(name), int):
                out[name] = here
        return out

    def _copy_of(self, node: Node, i: int, point: Point) -> tuple[Node, dict[PortRef, list[Tuple]]]:
        """Node ``i`` at ``point``, and the index tuples of each port with legs of its own."""
        legs = dict(self.legs)
        own = self.range_of(self.homes[i])
        dims: dict[Direction, list[Dim]] = {}
        tuples: dict[PortRef, list[Tuple]] = {}
        for direction in (Direction.INPUT, Direction.OUTPUT):
            dims[direction] = []
            for j, leg in enumerate(node.legs(direction)):
                port = PortRef(NodeId(i), direction, j)
                rng = self.range_of(legs[port]) if port in legs else own
                here = [point] if port not in legs else copies(rng, point, len(own.vars))
                tuples[port] = [tuple_at(rng.vars, p) for p in here]
                dim = leg.dim
                for name, v in self._numbers(dim.free_symbols, point).items():
                    dim = _dim_at(dim, name, v)
                dims[direction] += [dim] * len(tuples[port])
        phase = node.phase
        if phase is not None:
            numbers = self._numbers(phase.free_symbols | phase.dim.free_symbols, point)
            try:
                phase = _phase_at(phase, numbers)
            except PhaseError as exc:
                where = ", ".join(f"{n} = {v}" for n, v in numbers.items())
                name = self.nodes[i][0]
                raise BangBoxDomainError(f"the phase of {name} has no value at {where}") from exc
        built = Diagram()
        built.add_node(node.generator_type, dims[Direction.INPUT], dims[Direction.OUTPUT], phase)
        return built.nodes[NodeId(0)], tuples

    def expand(self, limit: int = COPY_LIMIT) -> tuple[Diagram, Scalar]:
        """The plain diagram and the product of the copy scalars, once :attr:`open` is empty;
        BangBoxDomainError above ``limit`` copies."""
        out, scalar, left = Diagram(), Scalar.one(), limit

        def spend(copies: int) -> None:
            nonlocal left
            left -= copies
            if left < 0:
                raise BangBoxDomainError(f"the general boxes have more than {limit} copies")

        placed: dict[tuple[PortRef, Tuple], PortRef] = {}
        for i, (_, node) in enumerate(self.nodes):
            for point in copies(self.range_of(self.homes[i]), {}):
                copy, tuples = self._copy_of(node, i, point)
                spend(1 + len(copy.inputs) + len(copy.outputs))
                new = out.add_node(copy.generator_type, *_dims(copy), copy.phase)
                at = {Direction.INPUT: 0, Direction.OUTPUT: 0}
                for port, found in tuples.items():
                    for index in found:
                        placed[port, index] = PortRef(new, port.direction, at[port.direction])
                        at[port.direction] += 1
        for box in self.boxes:
            if box.copy_scalar is None:
                continue
            for point in copies(box.range, {}):
                spend(1)
                factor = box.copy_scalar
                for name, v in self._numbers(factor.free_symbols, point).items():
                    factor = _scalar_at(factor, name, v)
                scalar = scalar * factor
        sides: dict[str, list[PortRef]] = {"inputs": [], "outputs": []}
        used: set[PortRef] = set()
        for wires in self.wires:
            for point in copies(wires.range, {}):
                spend(1)
                ends = [placed.get((p, tuple_at(terms, point))) for p, terms in wires.ends]
                refs = [end for end in ends if end is not None and end not in used]
                if len(refs) != len(ends) or len(set(refs)) != len(refs):
                    raise GeneralBoxError(f"{wires.text}: a copy without exactly one partner")
                used.update(refs)
                if wires.kind == "link":
                    out.add_wire(refs[0], refs[1])
                else:
                    sides[wires.kind] += refs
        if len(used) != len(placed):
            raise GeneralBoxError("a copy of a port has no partner")
        out.set_boundary_inputs(sides["inputs"])
        out.set_boundary_outputs(sides["outputs"])
        return out, scalar


def _node_names(node: Node) -> set[str]:
    """The free names of the dimensions and the phase of ``node``."""
    dims = (p.dim.free_symbols for p in (*node.inputs, *node.outputs))
    return set[str]().union(*dims, () if node.phase is None else node.phase.free_symbols)


def _dims(node: Node) -> tuple[list[Dim], list[Dim]]:
    return [p.dim for p in node.inputs], [p.dim for p in node.outputs]


def _shown(index: int | tuple[int, ...]) -> str:
    """An index value, a word as ``"0++1"``."""
    if isinstance(index, int):
        return str(index)
    return f'"{"++".join(map(str, index))}"'


class GeneralDiagram(Diagram):
    """A diagram whose nodes, wires and boundary are families; see the module docstring."""

    __slots__ = ("_carrier", "_family")

    def __init__(self, family: Family, scalar: Scalar, parameters: Mapping[str, int]) -> None:
        """The family with a scalar and the values given to some of its symbols."""
        self._family = family
        self._carrier: Diagram | None = None
        self._scalar = scalar
        self._parameters = {}
        self._source = None
        self._roles = frozenset()
        self._divisors = ()
        self.set_parameters(parameters)

    @property
    def family(self) -> Family:
        """The general form."""
        return self._family

    def __reduce__(self) -> tuple[object, ...]:
        return _remade, (
            self._family,
            self._scalar,
            dict(self._parameters),
            self.divisors,
            self.written_roles,
        )

    def _with(self, family: Family, scalar: Scalar, drop: Mapping[str, object]) -> GeneralDiagram:
        left = {n: v for n, v in self._parameters.items() if n not in drop}
        out = GeneralDiagram(family, scalar, left)
        out._divisors = self.divisors
        out._roles = self.roles_without(drop)
        return out

    def copy(self) -> GeneralDiagram:
        """An independent copy."""
        out = self._with(self._family, self._scalar, {})
        out._source = self.source
        return out

    def is_pure(self) -> bool:
        """True iff no node of the family is of a generator without pure denotation."""
        from archytaszx.diagram.generators import MIXED_ONLY

        return not any(n.generator_type.name in MIXED_ONLY for _, n in self._family.nodes)

    @property
    def carrier(self) -> Diagram:
        """A plain diagram with the same scalar, parameters and free symbols in the same roles,
        every index bound by a box of its own; its wires and boundary say nothing."""
        if self._carrier is None:
            self._carrier = _carrier_of(self._family)
        out = self._carrier.copy()
        out.set_scalar(self._scalar)
        out.set_parameters(self._parameters)
        return out

    def at(self, numbers: Mapping[str, int]) -> Diagram:
        """This diagram with numbers for some counts and dimensions, plain once no range names
        any other; BangBoxDomainError on a number the program excludes."""
        for name, v in numbers.items():
            if isinstance(v, bool) or not isinstance(v, int) or v < 0:
                raise BangBoxDomainError(f"{name} takes a nonnegative int, got {v!r}")
        family = self._family.given(numbers).map(
            lambda node: _node_at(node, numbers), lambda s: _named(s, numbers)
        )
        scalar = _named(self._scalar, numbers)
        if family.open:
            return self._with(family, scalar, numbers)
        out, factor = family.expand()
        out.set_scalar(scalar * factor)
        left = {*out.scalar.free_symbols}.union(*(_node_names(n) for n in out.nodes.values()))
        out.set_parameters({n: v for n, v in self._parameters.items() if n in left - {*numbers}})
        out._divisors = self.divisors
        out._roles = self.roles_without(numbers)
        return out

    def substitute(self, mapping: Mapping[str, object]) -> Diagram:
        """Values for free symbols: numbers for the names of the ranges, any value the plain
        substitution takes for the others."""
        named = (*self._family.counts, *self._family.dims)
        numbers = {n: v for n, v in mapping.items() if n in named and isinstance(v, int)}
        bound = self._family.indices
        rest = {n: v for n, v in mapping.items() if n not in numbers and n not in bound}
        caught = {str(s) for v in rest.values() for s in getattr(v, "free_symbols", ())} & bound
        if caught:
            raise GeneralBoxError(f"a value reads {sorted(caught)}, the name of an index here")
        wrong = sorted(n for n in rest if n in self._family.open)
        if wrong:
            raise GeneralBoxError(f"the ranges of a general box take numbers for {wrong}")
        out = self.at(numbers) if numbers else self
        if not rest:
            return out
        if out.family is None:
            return out.substitute(rest)
        plain = Diagram()
        plain.set_scalar(out.scalar)
        plain = plain.substitute(rest)
        family = out.family.map(
            lambda node: _node_with(node, rest), lambda s: _scalar_with(s, rest)
        )
        assert isinstance(out, GeneralDiagram)
        return out._with(family, plain.scalar, rest)


def _remade(
    family: Family,
    scalar: Scalar,
    parameters: Mapping[str, int],
    divisors: tuple[tuple[str, sp.Expr, tuple[tuple[sp.Symbol, sp.Expr], ...]], ...],
    roles: frozenset[tuple[str, str]] = frozenset(),
) -> GeneralDiagram:
    out = GeneralDiagram(family, scalar, parameters)
    out.set_divisors(divisors)
    out.set_written_roles(roles)
    return out


def _guard(name: str) -> property:
    """A property that refuses to be read or set."""

    def refuse(self: GeneralDiagram, value: object = None) -> NoReturn:
        raise GeneralBoxError(
            f"not supported for general boxes: this step reads the {name} of a diagram"
        )

    return property(refuse, refuse)


for _slot, _shown_name in (
    ("_nodes", "nodes"),
    ("_wires", "wires"),
    ("_wires_view", "wires"),
    ("_wires_order", "wires"),
    ("_boundary_inputs", "inputs"),
    ("_boundary_outputs", "outputs"),
    ("_bang_boxes", "bang boxes"),
    ("_next_id", "nodes"),
    ("_next_bang_box_id", "bang boxes"),
):
    setattr(GeneralDiagram, _slot, _guard(_shown_name))


def _phase_at(phase: PhaseVector, numbers: Mapping[str, int]) -> PhaseVector:
    for name, v in numbers.items():
        phase = phase.substitute({name: v})
    return phase


def _named(scalar: Scalar, numbers: Mapping[str, int]) -> Scalar:
    for name in sorted(numbers.keys() & scalar.free_symbols):
        scalar = _scalar_at(scalar, name, numbers[name])
    return scalar


def _node_at(node: Node, numbers: Mapping[str, int]) -> Node:
    """``node`` with numbers for names in its leg dimensions and phase."""

    def dim(d: Dim) -> Dim:
        for name in sorted(numbers.keys() & d.free_symbols):
            d = _dim_at(d, name, numbers[name])
        return d

    phase = node.phase
    if phase is not None:
        own = {n: v for n, v in numbers.items() if n in phase.free_symbols | phase.dim.free_symbols}
        phase = _phase_at(phase, own)
    held = Diagram()
    ins, outs = _dims(node)
    held.add_node(node.generator_type, [dim(d) for d in ins], [dim(d) for d in outs], phase)
    return replace(held.nodes[NodeId(0)], id=node.id)


def _range_named(rng: Range, values: dict[str, Term], names: Iterator[str]) -> Range:
    """``rng`` with each index not in ``values`` under the next of ``names``, added there."""
    out: list[Term] = []
    for name, v in zip(rng.names, rng.vars, strict=True):
        if name not in values:
            new = next(names)
            values[name] = (
                Word(new, subst(v.size, values), subst(v.base, values))
                if isinstance(v, Word)
                else var(new)
            )
        out.append(values[name])
    return Range(tuple(out), subst_cond(rng.guard, values))


def _expressions(names: Collection[str], values: Values) -> dict[str, sp.Expr]:
    """The values of the integer names among ``names`` as expressions; RangeError on one that
    reads a word or a quotient."""
    out: dict[str, sp.Expr] = {}
    for name in sorted(set(names) & values.keys()):
        term = values[name]
        expr = _sympy(term) if isinstance(term, Lin) else None
        if expr is None:
            raise RangeError(f"{name} := {show(term)} is no expression of a phase or a scalar")
        if expr != Mult.symbol(name).to_sympy():
            out[name] = expr
    return out


def node_read(node: Node, values: Values) -> Node:
    """``node`` with index names and counts replaced by terms, all at once."""
    legs = [*node.inputs, *node.outputs]
    names = {n for p in legs for n in p.dim.free_symbols}
    if node.phase is not None:
        names |= node.phase.free_symbols | node.phase.dim.free_symbols
    images = _expressions(names, values)
    if not images:
        return node
    held = Diagram()
    held.add_node(node.generator_type, *_dims(node), node.phase)
    apart = {n: n + MARK for n in images}
    steps = [(n, Mult.symbol(new).to_sympy()) for n, new in apart.items()]
    steps += [(apart[n], expr) for n, expr in images.items()]
    for name, expr in steps:
        (got,) = held.nodes.values()
        if got.phase is not None and name in got.phase.free_symbols:
            held.set_phase(NodeId(0), got.phase.substitute({name: expr}))
        if any(name in p.dim.free_symbols for p in (*got.inputs, *got.outputs)):
            ins, outs = _dims(got)
            ins, outs = [[_dim_at(d, name, expr) for d in side] for side in (ins, outs)]
            held.set_port_dims(NodeId(0), ins, outs)
    return replace(held.nodes[NodeId(0)], id=node.id)


def _scalar_read(scalar: Scalar | None, values: Values) -> Scalar | None:
    """:func:`node_read` for a scalar."""
    if scalar is None:
        return None
    images = _expressions(scalar.free_symbols, values)
    apart: dict[str | Scalar, Any] = {n: Scalar(Mult.symbol(n + MARK).to_sympy()) for n in images}
    scalar = scalar.substitute(apart) if apart else scalar
    back: dict[str | Scalar, Any] = {n + MARK: Scalar(e) for n, e in images.items()}
    return scalar.substitute(back) if back else scalar


def _node_with(node: Node, mapping: Mapping[str, object]) -> Node:
    held = Diagram()
    held.add_node(node.generator_type, *_dims(node), node.phase)
    return replace(held.substitute(mapping).nodes[NodeId(0)], id=node.id)


def _scalar_with(scalar: Scalar, mapping: Mapping[str, object]) -> Scalar:
    held = Diagram()
    held.set_scalar(scalar)
    return held.substitute(mapping).scalar


def _carrier_of(family: Family) -> Diagram:
    from archytaszx.diagram.generators import REGISTRY

    out = Diagram()
    for _, node in family.nodes:
        out.add_node(node.generator_type, *_dims(node), node.phase)
    held = out.add_node(REGISTRY.get("Z"), [], [Dim.symbol(n) for n in family.dims])
    scope = frozenset({held})
    for name in family.counts:
        if name in family.open:
            out.add_bang_box(Mult.symbol(name), node_scope=scope)
    for name in sorted(family.indices):
        out.add_bang_box(Mult(1), node_scope=scope, index=name)
    for box in family.boxes:
        if box.copy_scalar is not None:
            out.add_bang_box(Mult(1), node_scope=scope, copy_scalar=box.copy_scalar)
    return out


def _negative_index(family: Family) -> str | None:
    """The first index that some counts allow below 0, or None."""
    for box in family.boxes:
        for name, v in zip(box.range.names, box.range.vars, strict=True):
            if isinstance(v, Lin) and satisfiable(
                family.assumed, box.range.guard, below(var(name), num(0))
            ):
                return name
    return None


def _zero_dimension(family: Family) -> str | None:
    """The first leg dimension with an index that some counts allow below 1 as a base, or None."""
    for port, held in family.ports.items():
        name, node = family.nodes[int(port.node_id)]
        dim = node.legs(port.direction)[port.index].dim.to_sympy()
        bases = {str(s.name) for s in dim.free_symbols if s.is_positive}
        for index, v in zip(held.names, held.vars, strict=True):
            if (
                index in bases
                and isinstance(v, Lin)
                and satisfiable(family.assumed, held.guard, below(var(index), num(1)))
            ):
                return (
                    f"node {name}: its dimension {dim} is 0 in the copy {index} = 0; "
                    "a dimension is at least 1"
                )
    return None


def _sympy(term: Lin) -> sp.Expr | None:
    """``term`` over multiplicity symbols, None when it reads a word or a quotient."""
    out = sp.Integer(term.const)
    for atom, c in term.coeffs:
        if not isinstance(atom, str):
            return None
        out += c * Mult.symbol(atom).to_sympy()
    return out


def _dims_differ(diagram: GeneralDiagram, wires: Wires[PortRef]) -> str | None:
    """The leg dimensions at the two ends of a link where they are not shown equal, or None."""
    family = diagram.family
    found: list[sp.Expr] = []
    for port, terms in wires.ends:
        node = family.nodes[int(port.node_id)][1]
        expr = node.legs(port.direction)[port.index].dim.to_sympy()
        names = family.ports[port].bind(terms)
        images: dict[sp.Symbol, sp.Expr] = {}
        for symbol in expr.free_symbols:
            term = names.get(str(symbol))
            if term is not None:
                image = _sympy(term) if isinstance(term, Lin) else None
                if image is None:
                    return f"{expr} at {wires.text!r} is not shown equal"
                images[symbol] = image
            elif str(symbol) in diagram.parameters:
                images[symbol] = sp.Integer(diagram.parameters[str(symbol)])
        found.append(powsimp(sp.expand(expr.xreplace(images))))
    return None if simplify(found[0] - found[1]) == 0 else f"{found[0]} and {found[1]}"


def general_issues(diagram: GeneralDiagram) -> list[str]:
    """What is wrong with the ranges and links of ``diagram``, for any counts it allows."""
    family = diagram.family
    out: list[str] = []
    for port, _ in family.legs:
        gen = family.nodes[int(port.node_id)][1].generator_type.name
        if gen not in ("Z", "X") and (gen != "W" or port.direction is not Direction.OUTPUT):
            out.append(f"{family.port_names[port]}: a {gen} node takes no range of legs here")
    try:
        if (name := _negative_index(family)) is not None:
            out.append(f"the index {name} can be negative")
        elif (text := _zero_dimension(family)) is not None:
            out.append(text)
        numbers = {n: v for n, v in diagram.parameters.items() if n in family.open}
        family.given(numbers)
    except (RangeError, BangBoxDomainError) as exc:
        out.append(str(exc))
    if out:
        return out
    if family.misfit is not None:
        return [family.misfit]
    for wires in family.wires:
        if wires.kind == "link" and (differ := _dims_differ(diagram, wires)) is not None:
            out.append(f"{wires.text}: leg dimensions {differ}")
    return out


__all__ = [
    "COPY_LIMIT",
    "Box",
    "DigitSum",
    "Family",
    "GeneralBoxError",
    "GeneralDiagram",
    "Reading",
    "general_issues",
    "port_text",
    "range_text",
    "reading_text",
    "wires_text",
]
