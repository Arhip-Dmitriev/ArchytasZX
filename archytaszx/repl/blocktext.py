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

"""Diagrams as DSL block text.

:func:`block_text` writes a diagram as the statements :func:`~archytaszx.repl.parser.parse_dsl`
reads: node ``i`` is named ``g<i>``, box ``i`` ``b<i>``. :func:`source_text` prefers the text the
diagram was read from. Every returned text has been read back and compared with the diagram, ids
matched by rank.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import fields, replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBox
from archytaszx.diagram.compare import canonical_key
from archytaszx.diagram.general import GeneralDiagram
from archytaszx.diagram.generators import DimensionPolicy
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, Node, NodeId, PortRef
from archytaszx.repl.generaldsl import general_text
from archytaszx.repl.parser import _ONE_TO_ONE, ParseError, _carried, parse_dsl
from archytaszx.repl.printer import _listing_expr, _role_of, rule_name, rule_turns, rule_weight

_WIDTH = 96
"""Columns a line of wires is filled to."""

_NONE = "this diagram has no block text"


class BlockTextError(Exception):
    """A diagram that has no DSL block text."""


def _expr(value: object) -> str:
    return _listing_expr(sp.sstr(value) if isinstance(value, sp.Basic) else value)


def _numeral(value: object) -> str:
    """A dimension or multiplicity, a bare number marked ``literal``."""
    text = _expr(value)
    return f"literal {text}" if text.isdigit() else text


def _symbols(diagram: Diagram) -> dict[str, str]:
    """Role per symbol name of ``diagram``; BlockTextError for a name with two meanings."""
    found: set[sp.Symbol] = set(diagram.scalar.to_sympy().free_symbols)
    for node in diagram.nodes.values():
        for port in (*node.inputs, *node.outputs):
            found |= port.dim.to_sympy().free_symbols
        if node.phase is not None:
            found |= node.phase.dim.to_sympy().free_symbols | node.phase.sympy_symbols()
    for box in diagram.bang_boxes.values():
        found |= box.multiplicity.to_sympy().free_symbols
        if box.copy_scalar is not None:
            found |= box.copy_scalar.to_sympy().free_symbols
    roles: dict[str, str] = {}
    for symbol in sorted(found - {INDEX, INDEX2}, key=str):
        name, role = str(symbol.name), _role_of(symbol)
        if role is None:
            raise BlockTextError(f"symbol {name} is of no kind the text can declare")
        if roles.setdefault(name, role) != role:
            raise BlockTextError(f"{name} names both a {roles[name]} and a {role} symbol")
    return roles


def _stem(letter: str, taken: Iterable[str]) -> str:
    """``letter``, underscored until no name in ``taken`` is it and a number."""
    names = set(taken)
    while any(re.fullmatch(rf"{letter}[0-9]+", name) for name in names):
        letter = "_" + letter
    return letter


def _declarations(diagram: Diagram, roles: Mapping[str, str]) -> list[str]:
    """The ``dim``, ``count`` and ``let`` lines."""
    carried = _carried(diagram)
    values = {n: v for n, v in diagram.parameters.items() if n in carried}
    groups: dict[str, list[str]] = {"dim": [], "count": [], "let": []}
    for name in sorted({*roles, *values}):
        word = {"dimension": "dim", "multiplicity": "count"}.get(roles.get(name, ""), "let")
        if name in values:
            groups[word].append(f"{name} = {values[name]}")
        elif word != "let":
            groups[word].append(name)
    return [f"{word} {', '.join(items)}" for word, items in groups.items() if items]


def _phase(node: Node, shown: object) -> str:
    """The phase and weight suffix of ``node``, whose text already gives the dimension
    ``shown``."""
    phase = node.phase
    if phase is None:
        return ""
    if isinstance(phase, PairPhase):
        turns = phase.pair.to_sympy_turns()
        taken = {str(s) for s in turns.free_symbols}
        x, y = (next(n for n in (c, f"{c}1", f"{c}2", f"{c}3") if n not in taken) for c in "xy")
        named = turns.xreplace({INDEX: sp.Symbol(x), INDEX2: sp.Symbol(y)})
        return f" phase{{{x}, {y}: {_expr(named)}}}"
    at = "" if phase.dim == shown else f"[{_numeral(phase.dim)}]"
    parts = _phase_items(phase)
    weights = [f"{i}: {_expr(w.to_sympy())}" for i, w in sorted(phase.weights().items())]
    if phase.weight_rule is not None:
        weights.append(f"{rule_name(phase)}: {_expr(rule_weight(phase))}")
    text = ""
    if parts or not weights:
        text = f" phase{at}{{{', '.join(parts) or '0: 0'}}}"
    if weights:
        text += f" weight{at}{{{', '.join(weights)}}}"
    return text


def _phase_items(phase: PhaseVector) -> list[str]:
    """``i: turns`` per entry, then ``k: rule``; a rule without entries is kept as it is stored."""
    stored = phase.stored_rule
    if stored is not None and not phase._entries:
        name = rule_name(phase)
        turns = stored.to_sympy_turns().xreplace({INDEX: sp.Symbol(name, integer=True)})
        return [f"{name}: {_expr(turns)}"]
    parts = [f"{i}: {_expr(p.to_sympy_turns())}" for i, p in sorted(phase.entries().items())]
    if phase.rule is not None:
        parts.append(f"{rule_name(phase)}: {_expr(rule_turns(phase))}")
    return parts


def _node(node: Node) -> str:
    """``GEN(ARGS)`` with its phase."""
    gen = node.generator_type
    ins = [p.dim for p in node.inputs]
    outs = [p.dim for p in node.outputs]
    dims = [*ins, *outs]
    if not dims and node.phase is not None:
        dims = [node.phase.dim]
    if gen.name in ("B", "S"):
        pair, whole = (ins, outs) if gen.name == "B" else (outs, ins)
        if len(pair) == 2 and whole == [pair[0] * pair[1]]:
            return f"{gen.name}({_numeral(pair[0])}, {_numeral(pair[1])})" + _phase(node, None)
    elif gen.dimension_policy is DimensionPolicy.ALL_LEGS_EQUAL and len(set(dims)) == 1:
        args = _numeral(dims[0])
        if gen.name not in _ONE_TO_ONE or (len(ins), len(outs)) != (1, 1):
            args = f"{len(ins)} -> {len(outs)}, {args}"
        return f"{gen.name}({args})" + _phase(node, dims[0])
    elif not dims:
        return f"{gen.name}(0 -> 0, literal 1)"
    sides = [", ".join(_numeral(d) for d in side) for side in (ins, outs)]
    return f"{gen.name}(in: [{sides[0]}], out: [{sides[1]}])" + _phase(node, dims[0])


def _filled(word: str, items: Sequence[str]) -> list[str]:
    """``word a, b, ...`` over as many lines as :data:`_WIDTH` needs."""
    lines: list[str] = []
    for item in items:
        if lines and len(lines[-1]) + len(item) + 2 <= _WIDTH:
            lines[-1] += f", {item}"
        else:
            lines.append(f"{word} {item}")
    return lines


def _box_lines(
    box: BangBox,
    node: Callable[[NodeId], str],
    name: Callable[[BangBoxId], str],
    ref: Callable[[PortRef], str],
) -> tuple[str, list[str]]:
    """The statement that opens ``box`` and those that refer back to it."""
    for held, what in (
        (box.sheets, "doubled sheets"),
        (box.feed is not None, "a feed"),
        (box.groups, "groups"),
    ):
        if held:
            raise BlockTextError(f"box {int(box.id)} has {what}, which the text cannot say")
    me = name(box.id)
    if box.node_scope:
        scope = ", ".join(node(n) for n in sorted(box.node_scope))
    else:
        scope = ", ".join(ref(r) for r in sorted(box.port_scope, key=PortRef.sort_key))
    parent = "" if box.parent is None else f" in {name(box.parent)}"
    if box.pair_of is not None:
        if box.index is not None or box.multiplicity.to_sympy() != 1:
            raise BlockTextError(f"pair box {int(box.id)} has an index or a multiplicity")
        head = f"pairs {me} of {name(box.pair_of)} index {box.pair_index}{parent}: {scope}"
    else:
        index = "" if box.index is None else f" index {box.index}"
        head = f"repeat {_numeral(box.multiplicity)} as {me}{index}{parent}: {scope}"
    more = []
    if box.links:
        links = ", ".join(f"{ref(a)} -> {ref(b)}" for a, b in box.links)
        more.append(f"chain {me}: {links}{' cyclic' if box.cyclic else ''}")
    if box.tree_parent is not None:
        line = f"tree {me}: {ref(box.tree_parent)} <- {', '.join(ref(r) for r in box.tree)}"
        for word, value in (("level", box.level), ("position", box.position)):
            line += "" if value is None else f" {word} {value}"
        more.append(line)
    for word, ports in (("left", box.left_ports), ("right", box.right_ports)):
        if ports:
            refs = ", ".join(ref(r) for r in sorted(ports, key=PortRef.sort_key))
            more.append(f"{word} {me}: {refs}")
    if box.align is not None:
        more.append(f"align {me} with {name(box.align)}")
    if box.copy_scalar is not None:
        more.append(f"copy scalar {me}: {_expr(box.copy_scalar.to_sympy())}")
    return head, more


def _written(diagram: Diagram) -> str:
    """The statements of ``diagram``, not yet read back."""
    roles = _symbols(diagram)
    taken = {*roles, *diagram.parameters}
    for box in diagram.bang_boxes.values():
        taken |= {n for n in (box.index, box.pair_index, box.level, box.position) if n}
    node_stem = _stem("g", taken)
    box_stem = _stem("b", taken)

    def ref(port: PortRef) -> str:
        side = "out" if port.direction is Direction.OUTPUT else "in"
        return f"{node_stem}{int(port.node_id)}.{side}{port.index}"

    def ends(a: PortRef, b: PortRef) -> str:
        a, b = sorted((a, b), key=lambda r: (r.direction is Direction.INPUT, r.sort_key()))
        return f"{ref(a)} -- {ref(b)}"

    placed = {*diagram.boundary_inputs, *diagram.boundary_outputs}
    placed |= {end for w in diagram.wires for end in (w.a, w.b)}
    for i, node in diagram.nodes.items():
        for side, ports in ((Direction.INPUT, node.inputs), (Direction.OUTPUT, node.outputs)):
            for j in range(len(ports)):
                if PortRef(i, side, j) not in placed:
                    raise BlockTextError(f"leg {PortRef(i, side, j)} is on no wire or boundary")
    lines = _declarations(diagram, roles)
    for i, node in sorted(diagram.nodes.items()):
        lines.append(f"{node_stem}{int(i)} = {_node(node)}")
    lines += _filled("wire", [ends(w.a, w.b) for w in diagram.sorted_wires()])
    heads: list[str] = []
    tails: list[str] = []
    for _, box in sorted(diagram.bang_boxes.items()):
        head, more = _box_lines(
            box, lambda n: f"{node_stem}{int(n)}", lambda b: f"{box_stem}{int(b)}", ref
        )
        heads.append(head)
        tails += more
    lines += heads + tails
    for word, refs in (("inputs", diagram.boundary_inputs), ("outputs", diagram.boundary_outputs)):
        if refs:
            lines.append(f"{word} {', '.join(ref(r) for r in refs)}")
    if diagram.scalar != Scalar.one() or not lines:
        lines.append(f"scalar {_expr(diagram.scalar.to_sympy())}")
    return "\n".join(lines)


def _difference(diagram: Diagram, read: Diagram) -> str | None:
    """The first thing ``read`` has otherwise than ``diagram``, ids matched by rank, or None."""
    if diagram.family is not None or read.family is not None:
        same = canonical_key(diagram) == canonical_key(read)
        return None if same else "the general boxes"
    nodes = {n: NodeId(i) for i, n in enumerate(sorted(diagram.nodes))}
    boxes = {b: BangBoxId(i) for i, b in enumerate(sorted(diagram.bang_boxes))}
    if sorted(read.nodes) != list(nodes.values()):
        return "the number of nodes"
    if sorted(read.bang_boxes) != list(boxes.values()):
        return "the number of boxes"

    def ref(port: PortRef) -> PortRef:
        return PortRef(nodes[port.node_id], port.direction, port.index)

    def refs(ports: Iterable[PortRef]) -> list[PortRef]:
        return [ref(p) for p in ports]

    for old, new in nodes.items():
        a, b = diagram.nodes[old], read.nodes[new]
        if a.generator_type != b.generator_type:
            return f"the generator of node {int(old)}"
        if (a.inputs, a.outputs) != (b.inputs, b.outputs):
            return f"the legs of node {int(old)}"
        if type(a.phase) is not type(b.phase) or a.phase != b.phase:
            return f"the phase of node {int(old)}"
    if {frozenset(refs((w.a, w.b))) for w in diagram.wires} != {
        frozenset((w.a, w.b)) for w in read.wires
    }:
        return "the wires"
    if refs(diagram.boundary_inputs) != list(read.boundary_inputs):
        return "the inputs"
    if refs(diagram.boundary_outputs) != list(read.boundary_outputs):
        return "the outputs"
    if diagram.scalar != read.scalar:
        return "the scalar"
    carried = _carried(diagram)
    if {n: v for n, v in diagram.parameters.items() if n in carried} != {
        n: v for n, v in read.parameters.items() if n in carried
    }:
        return "the parameter values"
    for old_box, new_box in boxes.items():
        box = diagram.bang_boxes[old_box]
        moved = replace(
            box,
            id=new_box,
            node_scope=frozenset(nodes[n] for n in box.node_scope),
            port_scope=frozenset(refs(box.port_scope)),
            parent=None if box.parent is None else boxes[box.parent],
            links=tuple((ref(p), ref(q)) for p, q in box.links),
            pair_of=None if box.pair_of is None else boxes[box.pair_of],
            left_ports=frozenset(refs(box.left_ports)),
            right_ports=frozenset(refs(box.right_ports)),
            tree=tuple(refs(box.tree)),
            tree_parent=None if box.tree_parent is None else ref(box.tree_parent),
            align=None if box.align is None else boxes[box.align],
        )
        for field in fields(BangBox):
            if getattr(moved, field.name) != getattr(read.bang_boxes[new_box], field.name):
                return f"the {field.name.replace('_', ' ')} of box {int(old_box)}"
    return None


def reads_as(text: str, diagram: Diagram) -> bool:
    """Whether ``text`` is DSL that reads as ``diagram``, ids matched by rank."""
    try:
        return _difference(diagram, parse_dsl(text)) is None
    except (ParseError, KeyError):
        return False


def block_text(diagram: Diagram) -> str:
    """``diagram`` written as DSL block text, read back and compared; BlockTextError when no
    text says it."""
    if not isinstance(diagram, Diagram):
        raise TypeError(f"block_text takes a Diagram, got {type(diagram).__name__}")
    try:
        text = general_text(diagram) if isinstance(diagram, GeneralDiagram) else _written(diagram)
        found = _difference(diagram, parse_dsl(text))
    except (ParseError, BlockTextError) as exc:
        raise BlockTextError(f"{_NONE}: {exc}") from exc
    except KeyError as exc:
        raise BlockTextError(f"{_NONE}: it refers to id {exc.args[0]}, which it lacks") from exc
    if found is not None:
        raise BlockTextError(f"{_NONE}: {found} would read differently")
    return text


def source_text(diagram: Diagram) -> str:
    """The DSL text ``diagram`` was read from while it still says ``diagram``, else
    :func:`block_text`."""
    typed = diagram.source
    if typed is not None and reads_as(typed, diagram):
        return typed
    return block_text(diagram)
