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

"""Bang boxes: scoped subgraph multiplicities with instantiate, copy, kill, merge, and nesting.

Two scopes, never mixed in one box, since Phase 7's two worked examples need genuinely
different mechanics: a spider's own leg count growing (the GHZ family) is not the same
operation as a fused pair being replicated wholesale (fusion under a box).

* :attr:`BangBox.port_scope` -- ports on an otherwise-untouched node; instantiating at k
  grows each scoped port to k legs of the node it is on, in place. No node is replicated,
  so this is the mechanism that makes one spider denote the whole GHZ family.
* :attr:`BangBox.node_scope` -- whole nodes; instantiating at k builds k independent
  fresh copies of the scope and its internal wiring.

Exactly one is non-empty per box (:meth:`BangBox.__post_init__`). A scoped port must be a
diagram boundary slot. A node-scope box may also be wired to a node outside it: each such
outside port fans out to one leg per copy, so a hub spider wired to a boxed satellite
denotes the hub wired to k satellites.

Nesting. A child's ``parent`` names its enclosing box. Instantiating a node-scope box at
k >= 2 also replicates every child once per new copy, *keeping its multiplicity symbol
unrenamed* -- the copies still denote one shared, not-yet-supplied count.
:func:`instantiate_symbol`, not a single box id, is therefore Phase 7's unit of
instantiation: it acts on every live box currently carrying one bare symbol together, so
a nested two-index family instantiates correctly regardless of which index goes first.

Multiplicities: :class:`Mult`, not a :class:`~archytaszx.algebra.dimension.Dim`. ``Dim``'s
grammar deliberately rejects sums and floors at 1, while a multiplicity needs sums and
admits 0 (``kill``) -- reusing ``Dim`` would weaken it for every dimension in the system.
``Mult`` mirrors ``Dim``'s shape (concrete int, symbol, sum, product; canonical sympy
expression) but is never interchangeable with it. Its symbols carry an inert
``multiplicity=True`` marker so :mod:`archytaszx.diagram.validate` never confuses one with a
dimension's exponent, which shares the same two real assumptions.
"""

from __future__ import annotations

from collections.abc import Callable, Collection, Container, Iterable, Iterator, Mapping
from dataclasses import dataclass, fields, replace
from types import MappingProxyType

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import PairPhase, PhaseVector, undefined_text
from archytaszx.algebra.scalar import Scalar, ScalarUndefinedError
from archytaszx.diagram.generators import PhaseSchema
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, NodeId, PortRef, Wire


class BangBoxError(Exception):
    """Base class for all errors raised by this module."""


class BangBoxDomainError(BangBoxError):
    """A value is outside the mathematical domain this module accepts.

    Raised for a negative multiplicity, and for :func:`instantiate_symbol` or
    :func:`kill` being asked to resolve a non-concrete or negative count.
    """


class BangBoxGrammarError(BangBoxError):
    """A request is malformed: wrong type, an empty or mixed scope, an unknown box or
    symbol, boxes that are not siblings, or a crossing this phase does not support.
    """


class MalformedCopyError(BangBoxGrammarError):
    """The copies of a box at a given count are not a well-formed diagram."""


def _check_symbol_name(name: str) -> None:
    if not isinstance(name, str) or not name.isidentifier():
        raise BangBoxGrammarError(f"symbol name must be a bare identifier, got {name!r}")


def _mult_symbol(name: str) -> sp.Symbol:
    _check_symbol_name(name)
    return sp.Symbol(name, integer=True, nonnegative=True, multiplicity=True)


def _check_mult_domain(expr: sp.Expr) -> None:
    if expr.is_Integer:
        if int(expr) < 0:
            raise BangBoxDomainError(f"concrete multiplicity must be >= 0, got {expr}")
        return
    if expr.is_Symbol:
        assumptions = expr.assumptions0
        if not (assumptions.get("integer") and assumptions.get("nonnegative")):
            raise BangBoxGrammarError(
                f"symbol {expr} is not a valid multiplicity symbol "
                "(multiplicity symbols must be non-negative integers)"
            )
        _check_symbol_name(str(expr.name))
        return
    if expr.is_Add:
        for arg in expr.args:
            if not arg.is_Integer:
                _check_mult_domain(arg)
        return
    if expr.is_Mul:
        for arg in expr.args:
            _check_mult_domain(arg)
        return
    if expr.is_Pow and expr.base.is_Integer and int(expr.base) >= 1:
        _check_mult_domain(expr.exp)
        return
    raise BangBoxGrammarError(
        f"expression {expr} is outside the multiplicity grammar "
        "(only concrete non-negative integers, symbols, sums with integer offsets, products "
        "and powers of a positive integer are allowed)"
    )


MultSubstituteValue = int


class Mult:
    """An immutable, hashable multiplicity expression: a non-negative integer, possibly
    symbolic, built from concrete counts, symbols, sums, and products. See the module
    docstring for why this is not a :class:`~archytaszx.algebra.dimension.Dim`.
    """

    __slots__ = ("_expr",)
    _expr: sp.Expr

    def __init__(self, value: int | str | Mult) -> None:
        """Build a Mult from a concrete non-negative int, a symbol name, or a copy of
        another Mult."""
        if isinstance(value, bool):
            raise BangBoxGrammarError(f"Mult does not accept bool, got {value!r}")
        if isinstance(value, Mult):
            self._expr = value._expr
        elif isinstance(value, int):
            if value < 0:
                raise BangBoxDomainError(f"concrete multiplicity must be >= 0, got {value}")
            self._expr = sp.Integer(value)
        elif isinstance(value, str):
            self._expr = _mult_symbol(value)
        else:
            raise TypeError(f"Mult() accepts int, str, or Mult, got {type(value).__name__}")

    @classmethod
    def concrete(cls, value: int) -> Mult:
        """Build a Mult from a concrete non-negative integer. Alias for Mult(value)."""
        return cls(value)

    @classmethod
    def symbol(cls, name: str) -> Mult:
        """Build a Mult from a fresh non-negative-integer symbol name. Alias for Mult(name)."""
        return cls(name)

    @classmethod
    def _from_expr(cls, expr: sp.Expr) -> Mult:
        normalized = sp.sympify(expr)
        _check_mult_domain(normalized)
        obj = cls.__new__(cls)
        obj._expr = normalized
        return obj

    def to_sympy(self) -> sp.Expr:
        """Escape hatch returning the underlying canonical sympy expression."""
        return self._expr

    @property
    def is_concrete(self) -> bool:
        """True iff this expression has no free symbols."""
        return not self._expr.free_symbols

    @property
    def is_bare_symbol(self) -> bool:
        """True iff this expression is a single symbol, not a sum/product/concrete value.

        Distinguishes a box that *owns* a name (this) from one that merely *uses* it as
        a subterm of a compound expression.
        """
        return bool(self._expr.is_Symbol)

    def bare_symbol_name(self) -> str:
        """The name of this Mult's symbol. Raises BangBoxGrammarError if not a bare symbol."""
        if not self.is_bare_symbol:
            raise BangBoxGrammarError(f"{self} is not a bare symbol")
        return str(self._expr.name)

    @property
    def free_symbols(self) -> frozenset[str]:
        """The names of all symbols appearing in this expression."""
        return frozenset(str(s.name) for s in self._expr.free_symbols)

    def to_int(self) -> int:
        """Return the concrete int value of this multiplicity. Raises BangBoxDomainError
        if symbolic."""
        if not self.is_concrete:
            raise BangBoxDomainError(
                f"cannot convert symbolic multiplicity {self} to int; "
                f"free symbols: {sorted(self.free_symbols)}"
            )
        return int(self._expr)

    def substitute(self, mapping: Mapping[str, MultSubstituteValue]) -> Mult:
        """Return a new Mult with symbols replaced by concrete non-negative integers.

        The mapping need not be total: symbols not mentioned are left symbolic. This
        Mult is never mutated.
        """
        subs_dict: dict[sp.Symbol, sp.Integer] = {}
        for sym in sorted(self._expr.free_symbols, key=lambda s: str(s.name)):
            name = str(sym.name)
            if name not in mapping:
                continue
            value = mapping[name]
            if isinstance(value, bool) or not isinstance(value, int):
                raise TypeError(f"substitution value for {name!r} must be int, got {value!r}")
            if value < 0:
                raise BangBoxDomainError(
                    f"multiplicity symbol {name!r} requires a non-negative integer, got {value}"
                )
            subs_dict[sym] = sp.Integer(value)
        new_expr = self._expr.subs(subs_dict)
        return Mult._from_expr(new_expr)

    def renamed(self, name: str, new: str) -> Mult:
        """This expression with the symbol ``name`` called ``new``."""
        return Mult._from_expr(self._expr.xreplace({_mult_symbol(name): _mult_symbol(new)}))

    def abstract(
        self, *, avoid: Iterable[str] = (), stem: str = "n"
    ) -> tuple[Mult, Mapping[str, int]]:
        """Return a fresh symbol standing for this concrete multiplicity, and its binding.

        Mirrors :meth:`Dim.abstract` exactly. Raises BangBoxDomainError on a symbolic Mult.
        """
        if not self.is_concrete:
            raise BangBoxDomainError(f"cannot abstract symbolic multiplicity {self}")
        _check_symbol_name(stem)
        taken = set(avoid)
        name = stem
        suffix = 0
        while name in taken:
            suffix += 1
            name = f"{stem}{suffix}"
        return Mult.symbol(name), MappingProxyType({name: self.to_int()})

    def __add__(self, other: Mult | int) -> Mult:
        if isinstance(other, bool):
            return NotImplemented
        if isinstance(other, int):
            other = Mult(other)
        if not isinstance(other, Mult):
            return NotImplemented
        return Mult._from_expr(self._expr + other._expr)

    def __radd__(self, other: Mult | int) -> Mult:
        return self.__add__(other)

    def __mul__(self, other: Mult | int) -> Mult:
        if isinstance(other, bool):
            return NotImplemented
        if isinstance(other, int):
            other = Mult(other)
        if not isinstance(other, Mult):
            return NotImplemented
        return Mult._from_expr(self._expr * other._expr)

    def __rmul__(self, other: Mult | int) -> Mult:
        return self.__mul__(other)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Mult):
            return NotImplemented
        return bool(self._expr == other._expr)

    def __hash__(self) -> int:
        return hash(self._expr)

    def __repr__(self) -> str:
        return f"Mult({self._expr})"

    def __str__(self) -> str:
        return str(self._expr)


@dataclass(frozen=True, slots=True)
class BangBox:
    """One bang box: a scope (node-mode xor port-mode), a multiplicity, and a parent link.

    See the module docstring for the two scope modes and why they are not unified.
    """

    id: BangBoxId
    multiplicity: Mult
    node_scope: frozenset[NodeId] = frozenset()
    port_scope: frozenset[PortRef] = frozenset()
    parent: BangBoxId | None = None
    sheets: bool = False
    """A node-scope box of a doubled diagram: its boundary slots in the first half of each
    boundary list are the plain sheet's, those in the second half the conjugate sheet's."""
    links: tuple[tuple[PortRef, PortRef], ...] = ()
    """Chain links ``(p, q)``: copy m's ``p`` is wired to copy m + 1's ``q``."""
    cyclic: bool = False
    """A chain whose last copy's ``p`` ports are wired to the first copy's ``q`` ports."""
    index: str | None = None
    """The copy index symbol: ``m`` in copy m (m = 0 .. n - 1)."""
    copy_scalar: Scalar | None = None
    """A scalar ``c(index)`` multiplied in once per copy."""
    pair_of: BangBoxId | None = None
    """For a pair box: the indexed box whose ordered copy pairs ``(j, k)``, ``j < k``, it is
    instantiated over."""
    pair_index: str | None = None
    """For a pair box: the symbol read as ``k``; the parent's index reads ``j``."""
    left_ports: frozenset[PortRef] = frozenset()
    """For a pair box: ports of the parent's scope resolved in copy ``j``."""
    right_ports: frozenset[PortRef] = frozenset()
    """For a pair box: ports of the parent's scope resolved in copy ``k``."""
    tree: tuple[PortRef, ...] = ()
    """For a tree box: the child ports ``p_1 .. p_b`` of one copy (branching ``b``)."""
    tree_parent: PortRef | None = None
    """For a tree box: the copy's parent port ``q``."""
    level: str | None = None
    """For a tree box: the depth index ``L`` (1 .. k)."""
    position: str | None = None
    """For a tree box: the position index ``P`` (0 .. b^(L-1) - 1)."""
    feed: BangBoxId | None = None
    """For a node-scope box fed by a tree box: that tree box, whose j-th leaf slot (leaf-major)
    is wired to copy j's ``feed_port``; the tree's child ports are then no boundary slots."""
    feed_port: PortRef | None = None
    """For a fed box: the copy's port its leaf slot is wired to."""
    groups: tuple[frozenset[NodeId], ...] = ()
    """Disjoint node sets of the scope whose boundary slots are laid out as separate blocks,
    each at its first slot (the scope's other nodes forming one more block); empty for one
    block over the whole scope."""
    align: BangBoxId | None = None
    """A node-scope box of the same multiplicity whose copy j is wired to this box's copy j on
    every wire between the two scopes (copy-aligned wiring)."""

    def __post_init__(self) -> None:
        """Validate field types, that exactly one of the two scopes is non-empty, and the
        chain, index and copy-scalar fields."""
        if not isinstance(self.multiplicity, Mult):
            raise BangBoxGrammarError(
                f"BangBox multiplicity must be a Mult, got {self.multiplicity!r}"
            )
        if not isinstance(self.node_scope, frozenset) or not isinstance(self.port_scope, frozenset):
            raise BangBoxGrammarError("BangBox node_scope and port_scope must be frozensets")
        for node_id in self.node_scope:
            if not isinstance(node_id, int):
                raise BangBoxGrammarError(
                    f"BangBox node_scope entries must be NodeId, got {node_id!r}"
                )
        for ref in self.port_scope:
            if not isinstance(ref, PortRef):
                raise BangBoxGrammarError(
                    f"BangBox port_scope entries must be PortRef, got {ref!r}"
                )
        if bool(self.node_scope) == bool(self.port_scope):
            raise BangBoxGrammarError(
                "BangBox must have exactly one of node_scope or port_scope non-empty, got "
                f"node_scope={self.node_scope!r}, port_scope={self.port_scope!r}"
            )
        if not isinstance(self.links, tuple):
            raise BangBoxGrammarError("BangBox links must be a tuple of PortRef pairs")
        seen: set[PortRef] = set()
        for link in self.links:
            if (
                not isinstance(link, tuple)
                or len(link) != 2
                or not all(isinstance(r, PortRef) for r in link)
            ):
                raise BangBoxGrammarError(f"BangBox link must be a PortRef pair, got {link!r}")
            for ref in link:
                if ref in seen:
                    raise BangBoxGrammarError(f"BangBox port {ref!r} is in more than one link")
                seen.add(ref)
        if self.cyclic and not self.links:
            raise BangBoxGrammarError("a cyclic BangBox needs at least one link")
        if (self.links or self.index is not None or self.copy_scalar is not None) and not (
            self.node_scope
        ):
            raise BangBoxGrammarError("links, index and copy scalar need a node-scope BangBox")
        if self.index is not None:
            _check_symbol_name(self.index)
        if self.copy_scalar is not None and not isinstance(self.copy_scalar, Scalar):
            raise BangBoxGrammarError(
                f"BangBox copy_scalar must be a Scalar, got {self.copy_scalar!r}"
            )
        if self.pair_of is not None:
            if not self.node_scope or self.links or self.pair_index is None:
                raise BangBoxGrammarError(
                    "a pair box is a node-scope box without links and with a pair index"
                )
            _check_symbol_name(self.pair_index)
        elif self.pair_index is not None or self.left_ports or self.right_ports:
            raise BangBoxGrammarError("pair index, left and right ports need a pair box")
        if self.tree or self.tree_parent is not None:
            if not self.node_scope or self.links or self.pair_of is not None:
                raise BangBoxGrammarError("a tree box is a node-scope box without links or pairs")
            if self.tree_parent is None or not self.tree:
                raise BangBoxGrammarError("a tree box needs a parent port and child ports")
            ports = (self.tree_parent, *self.tree)
            if not all(isinstance(r, PortRef) for r in ports) or len(set(ports)) != len(ports):
                raise BangBoxGrammarError("tree box ports must be distinct PortRefs")
        elif self.level is not None or self.position is not None:
            raise BangBoxGrammarError("level and position indices need a tree box")
        for name in (self.level, self.position):
            if name is not None:
                _check_symbol_name(name)
        if (self.feed is None) != (self.feed_port is None):
            raise BangBoxGrammarError("a fed box needs both its tree box and its feed port")
        if self.feed is not None:
            if not self.node_scope or self.links or self.pair_of is not None or self.tree:
                raise BangBoxGrammarError(
                    "a fed box is a node-scope box without links, pairs or tree ports"
                )
            if not isinstance(self.feed_port, PortRef):
                raise BangBoxGrammarError(f"a feed port must be a PortRef, got {self.feed_port!r}")
        if self.groups:
            grouped = [n for group in self.groups for n in group]
            if len(set(grouped)) != len(grouped) or not set(grouped) <= self.node_scope:
                raise BangBoxGrammarError("box groups must be disjoint node sets of its scope")
        if self.align is not None and (
            not self.node_scope
            or self.align == self.id
            or self.pair_of is not None
            or self.tree
            or self.feed is not None
        ):
            raise BangBoxGrammarError(
                "an aligned box is a node-scope box, not a pair, tree or fed box, aligned to "
                "another box"
            )

    @property
    def is_fed(self) -> bool:
        """True iff a tree box's leaves feed this box's copies."""
        return self.feed is not None

    @property
    def is_pair(self) -> bool:
        """True iff this box is a pair box."""
        return self.pair_of is not None

    @property
    def is_tree(self) -> bool:
        """True iff this box is a tree box."""
        return bool(self.tree)

    @property
    def is_extended(self) -> bool:
        """True iff this box carries links, an index, a copy scalar or is a pair or tree box."""
        return (
            bool(self.links)
            or self.index is not None
            or self.copy_scalar is not None
            or self.pair_of is not None
            or bool(self.tree)
            or self.feed is not None
        )

    def beyond(self, plain: Container[str]) -> tuple[str, ...]:
        """The names of the fields that differ from their default, those in ``plain`` left out."""
        return tuple(
            f.name
            for f in fields(self)
            if f.name not in plain and getattr(self, f.name) != f.default
        )

    @property
    def is_node_scope(self) -> bool:
        """True iff this box replicates whole nodes (as opposed to growing scoped ports)."""
        return bool(self.node_scope)

    def with_node_scope(self, node_scope: frozenset[NodeId]) -> BangBox:
        """Return a copy of this (node-scope) box with its scope replaced."""
        return replace(self, node_scope=frozenset(node_scope))

    def with_port_scope(self, port_scope: frozenset[PortRef]) -> BangBox:
        """Return a copy of this (port-scope) box with its scope replaced."""
        return replace(self, port_scope=frozenset(port_scope))

    def with_multiplicity(self, multiplicity: Mult) -> BangBox:
        """A copy of this box carrying ``multiplicity``."""
        return replace(self, multiplicity=multiplicity)


# -- structural helpers, shared with archytaszx.diagram.validate ---------------------------


def crossing_wires(diagram: Diagram, node_scope: frozenset[NodeId]) -> frozenset[Wire]:
    """Every wire with exactly one endpoint's node inside ``node_scope``."""
    return frozenset(
        w for w in diagram.wires if (w.a.node_id in node_scope) != (w.b.node_id in node_scope)
    )


def internal_wires(diagram: Diagram, node_scope: frozenset[NodeId]) -> frozenset[Wire]:
    """Every wire with both endpoints' nodes inside ``node_scope``."""
    return frozenset(
        w for w in diagram.wires if w.a.node_id in node_scope and w.b.node_id in node_scope
    )


def boundary_refs_in_scope(diagram: Diagram, node_scope: frozenset[NodeId]) -> frozenset[PortRef]:
    """Every diagram boundary port (input or output) whose node lies inside ``node_scope``."""
    return frozenset(
        ref
        for ref in (*diagram.boundary_inputs, *diagram.boundary_outputs)
        if ref.node_id in node_scope
    )


def outside_crossings(
    diagram: Diagram, node_scope: frozenset[NodeId]
) -> tuple[tuple[PortRef, PortRef], ...]:
    """Every crossing wire as an ``(inside, outside)`` port pair, sorted by the outside port."""
    pairs = (
        (w.a, w.b) if w.a.node_id in node_scope else (w.b, w.a)
        for w in crossing_wires(diagram, node_scope)
    )
    return tuple(sorted(pairs, key=lambda pair: pair[1].sort_key()))


# -- abstraction ------------------------------------------------------------------------


def existing_names(diagram: Diagram) -> set[str]:
    """Every name in ``diagram``: of a dimension, phase, scalar, copy scalar, multiplicity, box
    index or parameter."""
    names: set[str] = set(diagram.parameters)
    for node in diagram.nodes.values():
        for port in (*node.inputs, *node.outputs):
            names |= port.dim.free_symbols
        if node.phase is not None:
            names |= node.phase.free_symbols
    names |= diagram.scalar.free_symbols
    for box in diagram.bang_boxes.values():
        names |= box.multiplicity.free_symbols
        names |= set() if box.copy_scalar is None else box.copy_scalar.free_symbols
    return names | index_symbols(diagram)


def abstract_port_count(
    diagram: Diagram, ref: PortRef, concrete_k: int, *, stem: str = "n"
) -> tuple[Diagram, BangBoxId, Mult]:
    """Abstract a concrete leg count at ``ref`` into a fresh port-scope bang box.

    Mirrors :meth:`~archytaszx.algebra.dimension.Dim.abstract`: mints a symbol absent from
    every symbol name (dimension, phase, scalar, or multiplicity) and every parameter-
    environment key already in ``diagram``, builds a port-scope box over ``{ref}`` bound
    to that symbol, binds the symbol to ``concrete_k`` in the parameter environment, and
    returns the mutated (copied) diagram, the new box's id, and the symbol as a ``Mult``.
    """
    working = diagram.copy()
    avoid = existing_names(working)
    symbol, binding = Mult(concrete_k).abstract(avoid=avoid, stem=stem)
    box_id = working.add_bang_box(symbol, port_scope=frozenset({ref}), parent=None)
    for name, value in binding.items():
        working.bind_parameter(name, value)
    return working, box_id, symbol


def abstract_subgraph_count(
    diagram: Diagram,
    node_scope: frozenset[NodeId],
    concrete_k: int,
    *,
    parent: BangBoxId | None = None,
    stem: str = "n",
) -> tuple[Diagram, BangBoxId, Mult]:
    """Abstract a concrete copy count over ``node_scope`` into a fresh node-scope bang box.

    See :func:`abstract_port_count`; identical contract, node-scope instead of port-scope.
    """
    working = diagram.copy()
    avoid = existing_names(working)
    symbol, binding = Mult(concrete_k).abstract(avoid=avoid, stem=stem)
    box_id = working.add_bang_box(symbol, node_scope=frozenset(node_scope), parent=parent)
    for name, value in binding.items():
        working.bind_parameter(name, value)
    return working, box_id, symbol


# -- queries -----------------------------------------------------------------------------


def free_mult_symbols(diagram: Diagram) -> frozenset[str]:
    """Every free symbol appearing in any live bang box's multiplicity expression, the boxes'
    copy, pair, level and position indices excepted."""
    diagram = diagram.carrier
    symbols: set[str] = set()
    for box in diagram.bang_boxes.values():
        symbols |= box.multiplicity.free_symbols
    return frozenset(symbols - index_symbols(diagram))


def port_multiplicity(diagram: Diagram, ref: PortRef) -> sp.Expr | None:
    """The product of the multiplicities of every box covering ``ref``, or None when those
    boxes are not one parent chain of covering boxes with no node scope under a port scope."""
    boxes = diagram.bang_boxes
    covering = {
        box_id
        for box_id, box in boxes.items()
        if ref.node_id in box.node_scope or ref in box.port_scope
    }
    if not covering:
        return sp.Integer(1)
    chains: dict[BangBoxId, list[BangBoxId]] = {}
    for box_id in covering:
        chain = [box_id]
        current = boxes[box_id].parent
        while current is not None:
            if current not in boxes or current in chain:
                return None
            chain.append(current)
            current = boxes[current].parent
        chains[box_id] = chain
    deepest = max(chains.values(), key=len)
    if set(deepest) != covering:
        return None
    seen_port_scope = False
    for box_id in reversed(deepest):
        if boxes[box_id].is_node_scope and seen_port_scope:
            return None
        seen_port_scope = seen_port_scope or not boxes[box_id].is_node_scope
    product = sp.Integer(1)
    for box_id in deepest:
        product = product * _slot_count(boxes[box_id], ref)
    return product


def _slot_count(box: BangBox, ref: PortRef) -> sp.Expr:
    """How many slots ``box`` makes of boundary slot ``ref``: one for a chain link port and a
    tree's parent port, b^k / b for a tree's child port, the copy count otherwise."""
    count = box.multiplicity.to_sympy()
    if any(ref in link for link in box.links) or ref == box.tree_parent:
        return sp.Integer(1)
    if not box.tree:
        return count
    b = len(box.tree)
    if ref in box.tree:
        return sp.Integer(b) ** count / b
    return count if b == 1 else (sp.Integer(b) ** count - 1) / (b - 1)


def boundary_arity(diagram: Diagram) -> tuple[sp.Expr, sp.Expr] | None:
    """The boundary input and output counts as expanded polynomials in the free
    multiplicities, or None when a boundary port's covering boxes are not one nesting chain."""
    counts: list[sp.Expr] = []
    for refs in (diagram.boundary_inputs, diagram.boundary_outputs):
        total = sp.Integer(0)
        for ref in refs:
            mult = port_multiplicity(diagram, ref)
            if mult is None:
                return None
            total = total + mult
        counts.append(sp.expand(total))
    return counts[0], counts[1]


def _purge_symbol_if_dead(diagram: Diagram, name: str | None) -> None:
    """Drop ``name`` from the parameter environment if no live box still carries it.

    A box's own instantiation always consumes its *own* target symbol's binding (see
    :func:`instantiate_symbol`), but killing a node-scope box also kills every child --
    each carrying its own, generally *different*, symbol -- as a side effect the caller
    never named. Without this, a killed child's leftover parameter binding is a pending
    substitution against nothing, which :mod:`archytaszx.semantics.contract_numeric` refuses
    outright even though :mod:`archytaszx.diagram.validate` only defers it.
    """
    if name is not None and name not in free_mult_symbols(diagram) and name in diagram.parameters:
        diagram.set_parameters({k: v for k, v in diagram.parameters.items() if k != name})


# -- port-scope instantiation (the GHZ-family mechanism) -------------------------------


def _remap_grown_port(
    old: PortRef, node_id: NodeId, new_node_id: NodeId, direction: Direction, index: int, k: int
) -> list[PortRef]:
    """Where one old port on ``node_id`` lands on ``new_node_id`` once the port at
    ``(direction, index)`` has grown from one leg to ``k`` legs (or shrunk to zero).

    Every other port on this node keeps its direction and shifts index only if it comes
    after the grown slot on the *same* direction; a port on the other direction, or
    before the grown slot, keeps its index unchanged. The grown slot itself expands to
    ``k`` consecutive new refs (an empty list when ``k == 0``).
    """
    if old.node_id != node_id:
        return [old]
    if old.direction is not direction:
        return [PortRef(new_node_id, old.direction, old.index)]
    if old.index < index:
        return [PortRef(new_node_id, old.direction, old.index)]
    if old.index == index:
        return [PortRef(new_node_id, old.direction, index + i) for i in range(k)]
    return [PortRef(new_node_id, old.direction, old.index + (k - 1))]


def _grow_port(
    diagram: Diagram, ref: PortRef, k: int, *, owner_box_id: BangBoxId | None = None
) -> NodeId:
    """Grow (or, at ``k == 0``, remove) the single boundary leg at ``ref`` to ``k`` legs, in place.

    A phaseless spider left with no legs takes the zero phase vector at the removed leg's
    dimension.

    ``owner_box_id``, when given, is excluded from the "repoint every other box that
    named this node/port" fixup below: it is the box currently being instantiated (the
    caller deletes it immediately afterwards regardless of what its scope says), and at
    ``k == 0`` remapping its own about-to-vanish scoped port would otherwise leave it
    with neither scope populated, tripping :class:`BangBox`'s own invariant before the
    caller gets a chance to delete it.
    """
    node = diagram.nodes.get(ref.node_id)
    if node is None:
        raise BangBoxGrammarError(f"port-scope bang box references unknown node {ref.node_id!r}")
    if ref.index >= len(node.legs(ref.direction)):
        raise BangBoxGrammarError(f"port-scope bang box port {ref!r} is out of range")
    if ref not in diagram.boundary_inputs and ref not in diagram.boundary_outputs:
        raise BangBoxGrammarError(
            f"port-scope instantiate only supports a scoped port that is a diagram "
            f"boundary slot; {ref!r} is wired internally"
        )
    return _regrow_port(diagram, ref, k, owner_box_id=owner_box_id)


def _refs_of(box: BangBox) -> list[PortRef]:
    """The link, tree and feed ports ``box`` names."""
    ends = [r for r in (box.tree_parent, box.feed_port) if r is not None]
    return [*(r for link in box.links for r in link), *box.tree, *ends]


def _regrow_port(
    diagram: Diagram, ref: PortRef, k: int, *, owner_box_id: BangBoxId | None = None
) -> NodeId:
    """Replace ``ref``'s node by one whose leg at ``ref`` is ``k`` legs; ``ref`` must be unwired."""
    node = diagram.nodes[ref.node_id]
    legs = node.legs(ref.direction)
    target_dim = legs[ref.index].dim
    old_input_dims = [p.dim for p in node.inputs]
    old_output_dims = [p.dim for p in node.outputs]
    if ref.direction is Direction.INPUT:
        new_input_dims = (
            old_input_dims[: ref.index] + [target_dim] * k + old_input_dims[ref.index + 1 :]
        )
        new_output_dims = old_output_dims
    else:
        new_input_dims = old_input_dims
        new_output_dims = (
            old_output_dims[: ref.index] + [target_dim] * k + old_output_dims[ref.index + 1 :]
        )

    old_wires = [
        w for w in diagram.wires if w.a.node_id == ref.node_id or w.b.node_id == ref.node_id
    ]
    old_boundary_inputs = list(diagram.boundary_inputs)
    old_boundary_outputs = list(diagram.boundary_outputs)

    phase = node.phase
    if (
        phase is None
        and not new_input_dims
        and not new_output_dims
        and node.generator_type.phase_schema is PhaseSchema.TIED_TO_LEG_DIM
    ):
        phase = PhaseVector(target_dim)
    new_node_id = diagram.add_node(
        node.generator_type, new_input_dims, new_output_dims, phase=phase
    )

    def remap(old_ref: PortRef) -> list[PortRef]:
        return _remap_grown_port(old_ref, ref.node_id, new_node_id, ref.direction, ref.index, k)

    for wire in old_wires:
        # Both ends are remapped, so a wire looping back onto this node survives.
        (end_a,) = remap(wire.a)
        (end_b,) = remap(wire.b)
        diagram.add_wire(end_a, end_b)

    new_boundary_inputs = [
        new_ref
        for old_ref in old_boundary_inputs
        for new_ref in (remap(old_ref) if old_ref.node_id == ref.node_id else [old_ref])
    ]
    new_boundary_outputs = [
        new_ref
        for old_ref in old_boundary_outputs
        for new_ref in (remap(old_ref) if old_ref.node_id == ref.node_id else [old_ref])
    ]

    # Any *other* bang box (an outer node-scope box that has not yet been told this leg
    # grew, or another port-scope box naming a different leg of this same node) must be
    # repointed at new_node_id too, or it goes stale the moment ref.node_id is removed
    # below -- this is exactly Phase 7's nested-family case: an outer node-scope box's
    # node_scope names this very node directly, not through a child-box declaration.
    for other_id, other in sorted(diagram.bang_boxes.items()):
        if other_id == owner_box_id or other_id not in diagram.bang_boxes:
            continue
        fields: dict[str, object] = {}
        if ref.node_id in other.node_scope:
            fields["node_scope"] = other.node_scope - {ref.node_id} | {new_node_id}
            fields["groups"] = tuple(
                g - {ref.node_id} | {new_node_id} if ref.node_id in g else g for g in other.groups
            )
        if any(r.node_id == ref.node_id for r in _refs_of(other)):

            def moved(r: PortRef, box_id: BangBoxId = other_id) -> PortRef:
                image = remap(r)
                if len(image) != 1:
                    raise BangBoxGrammarError(
                        f"box {box_id!r}: port {r!r} it names grew to {len(image)} legs"
                    )
                return image[0]

            fields["links"] = tuple((moved(p), moved(q)) for p, q in other.links)
            fields["tree"] = tuple(moved(r) for r in other.tree)
            fields["tree_parent"] = other.tree_parent and moved(other.tree_parent)
            fields["feed_port"] = other.feed_port and moved(other.feed_port)
        for side in ("left_ports", "right_ports"):
            ports: frozenset[PortRef] = getattr(other, side)
            if any(r.node_id == ref.node_id for r in ports):
                fields[side] = frozenset(new for old in ports for new in remap(old))
        if fields:
            diagram.set_bang_box_extension(other_id, **fields)
        if any(p.node_id == ref.node_id for p in other.port_scope):
            new_port_scope = frozenset(
                new_ref
                for p in other.port_scope
                for new_ref in (remap(p) if p.node_id == ref.node_id else [p])
            )
            if new_port_scope:
                diagram.set_bang_box_port_scope(other_id, new_port_scope)
            else:
                # A nested port-scope box whose every leg was removed at k == 0.
                _drop_box(diagram, other)

    diagram.remove_node(ref.node_id)
    diagram.set_boundary_inputs(new_boundary_inputs)
    diagram.set_boundary_outputs(new_boundary_outputs)
    return new_node_id


def _instantiate_port_scope(diagram: Diagram, box: BangBox, k: int) -> None:
    if k == 0:
        _gather_ancestors(diagram, box)
    pending = sorted(box.port_scope, key=lambda r: r.sort_key())
    while pending:
        ref = pending.pop(0)
        new_node_id = _grow_port(diagram, ref, k, owner_box_id=box.id)
        # Later refs on the same node follow it to its replacement id and shifted index.
        pending = [
            moved
            for old in pending
            for moved in _remap_grown_port(
                old, ref.node_id, new_node_id, ref.direction, ref.index, k
            )
        ]
    # Surviving nested boxes move up to this box's parent, under fresh ids.
    identity = {node_id: node_id for node_id in diagram.nodes}
    _copy_subtree(diagram, box.id, identity, box.parent)
    _remove_subtree(diagram, box.id)
    diagram.remove_bang_box(box.id)


def _drop_box(diagram: Diagram, box: BangBox) -> None:
    """Remove ``box`` and every box below it, purging their dead symbols."""
    doomed = (*_descendants_of(diagram, box.id), box)
    _remove_subtree(diagram, box.id)
    diagram.remove_bang_box(box.id)
    for name in sorted({name for gone in doomed for name in gone.multiplicity.free_symbols}):
        _purge_symbol_if_dead(diagram, name)


# -- node-scope instantiation (the repeated-subgraph mechanism) ------------------------


def _children_of(diagram: Diagram, box_id: BangBoxId) -> tuple[BangBox, ...]:
    return tuple(box for _, box in sorted(diagram.bang_boxes.items()) if box.parent == box_id)


def _descendants_of(diagram: Diagram, box_id: BangBoxId) -> tuple[BangBox, ...]:
    """Every box below ``box_id`` in the parent forest, parents before children."""
    found: list[BangBox] = []
    frontier = [box_id]
    while frontier:
        children = _children_of(diagram, frontier.pop(0))
        found.extend(children)
        frontier.extend(child.id for child in children)
    return tuple(found)


def _copy_subtree(
    diagram: Diagram, box_id: BangBoxId, id_map: Mapping[NodeId, NodeId], parent: BangBoxId | None
) -> None:
    """Add a remapped copy of every child of ``box_id`` (recursively) under ``parent``; a copied
    box aligned to, paired over or fed by a box of the copied subtree names that box's copy."""
    made: dict[BangBoxId, BangBoxId] = {}
    _copy_children(diagram, box_id, id_map, parent, made)
    for new_id in made.values():
        copied = diagram.bang_boxes[new_id]
        fields = {
            name: made[target]
            for name, target in (
                ("align", copied.align),
                ("pair_of", copied.pair_of),
                ("feed", copied.feed),
            )
            if target is not None and target in made
        }
        if fields:
            diagram.set_bang_box_extension(new_id, **fields)


def _copy_children(
    diagram: Diagram,
    box_id: BangBoxId,
    id_map: Mapping[NodeId, NodeId],
    parent: BangBoxId | None,
    made: dict[BangBoxId, BangBoxId],
) -> None:
    """:func:`_copy_subtree` without the alignment fix, each copy recorded in ``made``."""
    for child in _children_of(diagram, box_id):
        if child.is_node_scope:
            new_id = diagram.add_bang_box(
                child.multiplicity,
                node_scope=frozenset(id_map[n] for n in child.node_scope),
                parent=parent,
                sheets=child.sheets,
                links=tuple((_moved(a, id_map), _moved(b, id_map)) for a, b in child.links),
                cyclic=child.cyclic,
                index=child.index,
                copy_scalar=child.copy_scalar,
                pair_of=child.pair_of,
                pair_index=child.pair_index,
                left_ports=frozenset(_moved(r, id_map) for r in child.left_ports),
                right_ports=frozenset(_moved(r, id_map) for r in child.right_ports),
                tree=tuple(_moved(r, id_map) for r in child.tree),
                tree_parent=(
                    None if child.tree_parent is None else _moved(child.tree_parent, id_map)
                ),
                level=child.level,
                position=child.position,
                feed=child.feed,
                feed_port=None if child.feed_port is None else _moved(child.feed_port, id_map),
                groups=tuple(frozenset(id_map[n] for n in g) for g in child.groups),
                align=child.align,
            )
        else:
            new_id = diagram.add_bang_box(
                child.multiplicity,
                port_scope=frozenset(
                    PortRef(id_map[r.node_id], r.direction, r.index) for r in child.port_scope
                ),
                parent=parent,
            )
        made[child.id] = new_id
        _copy_children(diagram, child.id, id_map, new_id, made)


def index_symbols(diagram: Diagram) -> frozenset[str]:
    """The copy and pair index symbols of ``diagram``'s bang boxes."""
    names: set[str] = set()
    for box in diagram.carrier.bang_boxes.values():
        names |= {x for x in (box.index, box.pair_index, box.level, box.position) if x is not None}
    return frozenset(names)


def bound_names(box: BangBox) -> tuple[str, ...]:
    """The index names that ``box`` binds."""
    return tuple(n for n in (box.index, box.pair_index, box.level, box.position) if n is not None)


def with_indices(diagram: Diagram, name: Callable[[str, str, int], str]) -> Diagram:
    """``diagram`` with each box index read as ``name(role, index, boxes around)``, inner boxes
    first; ``diagram`` itself when no box has an index."""
    boxes = diagram.bang_boxes
    if not any(bound_names(b) for b in boxes.values()):
        return diagram
    out = diagram.copy()
    pairs: dict[BangBoxId, list[BangBoxId]] = {}
    for box_id, box in boxes.items():
        if box.pair_of is not None:
            pairs.setdefault(box.pair_of, []).append(box_id)

    def around(box: BangBox) -> int:
        seen = {box.id}
        while box.parent is not None and box.parent in boxes and box.parent not in seen:
            seen.add(box.parent)
            box = boxes[box.parent]
        return len(seen) - 1

    for box_id in sorted(boxes, key=lambda b: (-around(boxes[b]), boxes[b].pair_of is None, b)):
        box = boxes[box_id]
        inner = [
            d.id for b in (box_id, *pairs.get(box_id, ())) for d in _descendants_of(diagram, b)
        ]
        inner += pairs.get(box_id, ())
        nodes = frozenset(n for b in (box_id, *inner) for n in boxes[b].node_scope)
        for role in ("index", "pair_index", "level", "position"):
            old = getattr(box, role)
            if old is None or (new := name(role, old, around(box))) == old:
                continue
            _rename_bound(out, box_id, inner, nodes, old, new)
            out.set_bang_box_extension(box_id, **{role: new})
    return out


def indices_off(diagram: Diagram, names: Collection[str]) -> Diagram:
    """``diagram`` with each box index whose name is in ``names`` under a name read nowhere;
    ``diagram`` itself when there is none, and for a general form."""
    if diagram.family is not None or not index_symbols(diagram) & set(names):
        return diagram
    used = existing_names(diagram) | set(names)
    new: dict[str, str] = {}
    for old in sorted(index_symbols(diagram) & set(names)):
        new[old] = _fresh_name(old, used)
        used.add(new[old])
    out = with_indices(diagram, lambda _role, old, _depth: new.get(old, old))
    out.set_written_roles((new.get(n, n), role) for n, role in diagram.written_roles)
    return out


def _called(exprs: Iterable[sp.Expr], old: str, new: str) -> sp.Symbol:
    """The symbol ``new`` with the assumptions of the symbol ``old`` in ``exprs``."""
    found = next((s for e in exprs for s in e.free_symbols if str(s) == old), None)
    return _mult_symbol(new) if found is None else sp.Symbol(new, **found.assumptions0)


def _phase_expressions(phase: PhaseVector) -> Iterator[sp.Expr]:
    """The rules, the entries and the dimensions of ``phase``."""
    if isinstance(phase, PairPhase):
        yield phase.pair.to_sympy_turns()
        yield phase.dim2.to_sympy()
    else:
        if phase.stored_rule is not None:
            yield phase.stored_rule.to_sympy_turns()
        if phase.weight_rule is not None:
            yield phase.weight_rule.to_sympy()
        yield from (turns.to_sympy_turns() for turns in phase.entries().values())
        yield from (weight.to_sympy() for weight in phase.weights().values())
    yield phase.dim.to_sympy()


def _rename_bound(
    diagram: Diagram,
    box_id: BangBoxId,
    inner: list[BangBoxId],
    nodes: frozenset[NodeId],
    old: str,
    new: str,
) -> bool:
    """Read ``old`` as ``new`` in the phases and dimensions of ``nodes``, the copy scalars of
    ``box_id`` and ``inner`` and the multiplicities of ``inner``, in place; whether any
    of them had it."""
    read = False

    def renamed(dim: Dim) -> Dim:
        return _dim_at(dim, old, _called([dim.to_sympy()], old, new))

    for node_id in sorted(nodes):
        node = diagram.nodes[node_id]
        if any(old in p.dim.free_symbols for p in (*node.inputs, *node.outputs)):
            read = True
            diagram.set_port_dims(
                node_id,
                [renamed(p.dim) for p in node.inputs],
                [renamed(p.dim) for p in node.outputs],
            )
        if node.phase is not None and old in node.phase.free_symbols:
            read = True
            symbol = _called(_phase_expressions(node.phase), old, new)
            diagram.set_phase(node_id, node.phase.substitute({old: symbol}))
    for b in dict.fromkeys((box_id, *inner)):
        box = diagram.bang_boxes[b]
        if box.copy_scalar is not None and old in box.copy_scalar.free_symbols:
            read = True
            symbol = _called([box.copy_scalar.to_sympy()], old, new)
            scalar = _scalar_at(box.copy_scalar, old, symbol)
            diagram.set_bang_box_extension(b, copy_scalar=scalar)
        if b != box_id and old in box.multiplicity.free_symbols:
            read = True
            expr = box.multiplicity.to_sympy()
            at = {s: _mult_symbol(new) for s in expr.free_symbols if str(s) == old}
            diagram.set_bang_box_multiplicity(b, Mult._from_expr(expr.xreplace(at)))
    return read


def add_box_image(
    target: Diagram,
    box: BangBox,
    id_map: Mapping[NodeId, NodeId],
    parent: BangBoxId | None,
    pair_of: BangBoxId | None = None,
    feed: BangBoxId | None = None,
    align: BangBoxId | None = None,
) -> BangBoxId:
    """Add ``box`` to ``target`` over its nodes' images under ``id_map``, every field kept,
    ``parent``, ``pair_of``, ``feed`` and ``align`` naming boxes of ``target``."""
    if box.feed is not None and feed is None:
        raise BangBoxGrammarError(f"fed box {box.id!r} is copied without its tree box")
    if box.align is not None and align is None:
        raise BangBoxGrammarError(f"aligned box {box.id!r} is copied without its partner")
    return target.add_bang_box(
        box.multiplicity,
        node_scope=frozenset(id_map[n] for n in box.node_scope),
        port_scope=frozenset(_moved(r, id_map) for r in box.port_scope),
        parent=parent,
        sheets=box.sheets,
        links=tuple((_moved(a, id_map), _moved(b, id_map)) for a, b in box.links),
        cyclic=box.cyclic,
        index=box.index,
        copy_scalar=box.copy_scalar,
        pair_of=pair_of,
        pair_index=box.pair_index,
        left_ports=frozenset(_moved(r, id_map) for r in box.left_ports),
        right_ports=frozenset(_moved(r, id_map) for r in box.right_ports),
        tree=tuple(_moved(r, id_map) for r in box.tree),
        tree_parent=None if box.tree_parent is None else _moved(box.tree_parent, id_map),
        level=box.level,
        position=box.position,
        feed=None if box.feed is None else feed,
        feed_port=None if box.feed_port is None else _moved(box.feed_port, id_map),
        groups=tuple(frozenset(id_map[n] for n in g) for g in box.groups),
        align=None if box.align is None else align,
    )


def fed_box(diagram: Diagram, tree_id: BangBoxId) -> BangBox | None:
    """The box tree box ``tree_id``'s leaves feed, or None."""
    for box in diagram.bang_boxes.values():
        if box.feed == tree_id:
            return box
    return None


def _moved(ref: PortRef, id_map: Mapping[NodeId, NodeId]) -> PortRef:
    """``ref`` on its node's image under ``id_map``."""
    return PortRef(id_map[ref.node_id], ref.direction, ref.index)


def _remove_subtree(diagram: Diagram, box_id: BangBoxId) -> None:
    """Remove every box below ``box_id``, leaving ``box_id`` itself."""
    for box in reversed(_descendants_of(diagram, box_id)):
        diagram.remove_bang_box(box.id)


def _fan_out(
    diagram: Diagram,
    crossings: Iterable[tuple[PortRef, PortRef]],
    id_maps: list[dict[NodeId, NodeId]],
) -> None:
    """Rewire each ``(inside, outside)`` crossing as one outside leg per copy in ``id_maps``."""
    k = len(id_maps)
    pending = list(crossings)
    while pending:
        inside, outside = pending.pop(0)
        diagram.remove_wire(inside, outside)
        new_node_id = _regrow_port(diagram, outside, k)
        for j, id_map in enumerate(id_maps):
            diagram.add_wire(
                PortRef(id_map[inside.node_id], inside.direction, inside.index),
                PortRef(new_node_id, outside.direction, outside.index + j),
            )
        pending = [
            (other_inside, moved)
            for other_inside, other_outside in pending
            for moved in _remap_grown_port(
                other_outside, outside.node_id, new_node_id, outside.direction, outside.index, k
            )
        ]


def _rescope_others(
    diagram: Diagram,
    removed: frozenset[NodeId],
    added: frozenset[NodeId],
    id_maps: list[dict[NodeId, NodeId]] | None = None,
    parent: BangBoxId | None = None,
) -> None:
    """Replace ``removed`` by ``added`` in every live node scope and group; drop emptied boxes.
    A link of box ``parent`` with both ports in ``removed`` becomes one link per copy of
    ``id_maps`` (none when ``added`` is empty)."""
    for other_id, other in sorted(diagram.bang_boxes.items()):
        if other_id not in diagram.bang_boxes or not (other.node_scope & removed):
            continue
        links = other.links
        if any(r.node_id in removed for link in links for r in link):
            if (
                other_id != parent
                or any((p.node_id in removed) != (q.node_id in removed) for p, q in links)
                or (added and id_maps is None)
            ):
                raise BangBoxGrammarError(
                    f"chain box {other_id!r}: a link port lies in a replicated child box"
                )
            maps = id_maps if added and id_maps is not None else []
            links = tuple(
                new
                for p, q in links
                for new in (
                    [(_moved(p, m), _moved(q, m)) for m in maps]
                    if p.node_id in removed
                    else [(p, q)]
                )
            )
        groups = tuple(
            (g - removed)
            | (
                frozenset(m[n] for n in g & removed for m in id_maps)
                if id_maps is not None
                else (added if g & removed else frozenset())
            )
            for g in other.groups
        )
        new_scope = (other.node_scope - removed) | added
        if new_scope:
            diagram.set_bang_box_node_scope(other_id, new_scope)
            diagram.set_bang_box_extension(
                other_id,
                links=links,
                cyclic=other.cyclic and bool(links),
                groups=tuple(g for g in groups if g),
            )
        else:
            _remove_subtree(diagram, other_id)
            diagram.remove_bang_box(other_id)


def _splice_boundary_block(
    refs: list[PortRef],
    all_old_refs: list[PortRef],
    id_maps: list[dict[NodeId, NodeId]],
    sheets: bool = False,
) -> list[PortRef]:
    """With ``sheets``, one block per half of ``refs`` (plain, then conjugate), each at its
    half's first old ref; otherwise :func:`_splice_one_block`."""
    if not sheets:
        return _splice_one_block(refs, all_old_refs, id_maps)
    half = len(refs) // 2
    old = set(all_old_refs)
    first = [r for r in refs[:half] if r in old]
    second = [r for r in refs[half:] if r in old]
    out = _splice_one_block(refs, first, id_maps)
    return _splice_one_block(out, second, id_maps)


def _splice_box(
    refs: list[PortRef],
    crossings: list[PortRef],
    id_maps: list[dict[NodeId, NodeId]],
    box: BangBox,
) -> list[PortRef]:
    """:func:`_splice_boundary_block` once per group of ``box`` and once for its other nodes."""
    if not box.groups:
        return _splice_boundary_block(refs, crossings, id_maps, box.sheets)
    grouped = frozenset(n for g in box.groups for n in g)
    parts = [[r for r in crossings if r.node_id in g] for g in box.groups]
    parts.append([r for r in crossings if r.node_id not in grouped])
    for part in parts:
        refs = _splice_boundary_block(refs, part, id_maps, box.sheets)
    return refs


def _splice_one_block(
    refs: list[PortRef], all_old_refs: list[PortRef], id_maps: list[dict[NodeId, NodeId]]
) -> list[PortRef]:
    """Replace every ref in ``old_refs`` (in list order) with one contiguous, copy-major
    block at the position of ``old_refs[0]``: copy 0's remap of every old ref, then copy
    1's, and so on.

    Copy-major, not one independent per-ref splice, and done as a single batch: growing
    a node's boundary legs one ref at a time (each spliced into its own position
    independently) interleaves copies whenever the scope crosses the boundary at more
    than one ref, which silently depends on the order those refs happen to be visited in
    -- exactly the axis order Phase 7's order-independence test would otherwise see
    differ between "instantiate the inner index first" (which grows a single ref to many
    before any node-copying happens, and so is trivially copy-major already) and
    "instantiate the outer index first" (which, without this block-splice, would
    interleave several already-existing refs per copy). One batch call fixes both orders
    to the same canonical layout.
    """
    old_set = set(refs) & set(all_old_refs)
    if not old_set:
        return refs
    # Preserve the original list's relative order among the crossing refs that belong to
    # *this* list (inputs or outputs), not all_old_refs' own (arbitrary, sort_key) order.
    old_refs_here = [r for r in refs if r in old_set]
    insert_at = next(i for i, r in enumerate(refs) if r in old_set)
    block = [
        PortRef(id_map[old.node_id], old.direction, old.index)
        for id_map in id_maps
        for old in old_refs_here
    ]
    before = [r for r in refs[:insert_at] if r not in old_set]
    after = [r for r in refs[insert_at:] if r not in old_set]
    return before + block + after


def _gather_ancestors(diagram: Diagram, box: BangBox) -> None:
    """Splice the boundary refs of each node-scope ancestor of ``box`` into one block at
    its first ref, innermost ancestor first, as an expansion at one copy does."""
    ancestor = box.parent
    while ancestor is not None:
        outer = diagram.bang_boxes[ancestor]
        if outer.is_node_scope:
            identity = {node_id: node_id for node_id in outer.node_scope}
            crossings = sorted(
                boundary_refs_in_scope(diagram, outer.node_scope), key=lambda r: r.sort_key()
            )
            diagram.set_boundary_inputs(
                _splice_box(list(diagram.boundary_inputs), crossings, [identity], outer)
            )
            diagram.set_boundary_outputs(
                _splice_box(list(diagram.boundary_outputs), crossings, [identity], outer)
            )
        ancestor = outer.parent


def _instantiate_node_scope(diagram: Diagram, box: BangBox, k: int) -> list[dict[NodeId, NodeId]]:
    """Replace the box by ``k`` copies of its scope; the node map of each copy."""
    scope = box.node_scope
    children = _children_of(diagram, box.id)

    if k == 0:
        _gather_ancestors(diagram, box)
        nested_symbols = sorted(
            {
                name
                for child in _descendants_of(diagram, box.id)
                for name in child.multiplicity.free_symbols
            }
        )
        for child in _descendants_of(diagram, box.id):
            _unlink(diagram, child)
        for child in children:
            if child.id not in diagram.bang_boxes:
                continue
            _unalign_outside(diagram, child.id, box.id)
            _kill_one(diagram, diagram.bang_boxes[child.id])
        for name in nested_symbols:
            _purge_symbol_if_dead(diagram, name)
        if box.id not in diagram.bang_boxes:
            # Killing the children emptied this box, and _rescope_others already dropped it.
            return []
        # Re-read: killing a port-scope child regrows (replaces) the node it names, and
        # that node may be exactly one of this box's own scope nodes -- box.node_scope,
        # captured above as `scope`, would otherwise still name the now-removed old id.
        # _grow_port's fixup (triggered by _kill_one -> _instantiate_port_scope ->
        # _grow_port) already repointed diagram.bang_boxes[box.id] itself; only this
        # function's own local snapshot goes stale.
        scope = diagram.bang_boxes[box.id].node_scope
        _fan_out(diagram, outside_crossings(diagram, scope), [])
        for node_id in scope:
            diagram.remove_node(node_id)
        diagram.remove_bang_box(box.id)
        _rescope_others(diagram, scope, frozenset(), None, box.parent)
        return []

    if k == 1:
        # The one copy keeps the nodes it already has, but the boundary still goes through
        # the same block splice k >= 2 performs: without it a scope whose crossings are not
        # already contiguous would order its boundary differently at 1 than at 2.
        identity = {node_id: node_id for node_id in scope}
        sorted_crossings = sorted(
            boundary_refs_in_scope(diagram, scope), key=lambda r: r.sort_key()
        )
        diagram.set_boundary_inputs(
            _splice_box(list(diagram.boundary_inputs), sorted_crossings, [identity], box)
        )
        diagram.set_boundary_outputs(
            _splice_box(list(diagram.boundary_outputs), sorted_crossings, [identity], box)
        )
        _copy_subtree(diagram, box.id, identity, box.parent)
        _remove_subtree(diagram, box.id)
        diagram.remove_bang_box(box.id)
        return [identity]

    internal = internal_wires(diagram, scope)

    id_maps: list[dict[NodeId, NodeId]] = []
    for _ in range(k):
        id_map: dict[NodeId, NodeId] = {}
        for old_id in sorted(scope):
            node = diagram.nodes[old_id]
            new_id = diagram.add_node(
                node.generator_type,
                [p.dim for p in node.inputs],
                [p.dim for p in node.outputs],
                phase=node.phase,
            )
            id_map[old_id] = new_id
        id_maps.append(id_map)

    def remap_ref(ref: PortRef, id_map: dict[NodeId, NodeId]) -> PortRef:
        return PortRef(id_map[ref.node_id], ref.direction, ref.index)

    for id_map in id_maps:
        for wire in sorted(internal, key=lambda w: w.sort_key()):
            diagram.add_wire(remap_ref(wire.a, id_map), remap_ref(wire.b, id_map))
    _fan_out(diagram, outside_crossings(diagram, scope), id_maps)

    sorted_crossings = sorted(boundary_refs_in_scope(diagram, scope), key=lambda r: r.sort_key())
    new_boundary_inputs = _splice_box(list(diagram.boundary_inputs), sorted_crossings, id_maps, box)
    new_boundary_outputs = _splice_box(
        list(diagram.boundary_outputs), sorted_crossings, id_maps, box
    )

    for id_map in id_maps:
        _copy_subtree(diagram, box.id, id_map, box.parent)
    _remove_subtree(diagram, box.id)
    diagram.remove_bang_box(box.id)
    copies = frozenset(new_id for id_map in id_maps for new_id in id_map.values())
    _rescope_others(diagram, scope, copies, id_maps, box.parent)

    for node_id in scope:
        diagram.remove_node(node_id)
    diagram.set_boundary_inputs(new_boundary_inputs)
    diagram.set_boundary_outputs(new_boundary_outputs)
    return id_maps


def _tree_leaf_block(diagram: Diagram, box: BangBox) -> tuple[bool, list[PortRef], list[PortRef]]:
    """Whether a tree box's child ports are boundary outputs, and the boundary list before and
    after their contiguous run; raise when they are not one run in ``tree`` order."""
    for outputs, refs in (
        (True, list(diagram.boundary_outputs)),
        (False, list(diagram.boundary_inputs)),
    ):
        if box.tree[0] not in refs:
            continue
        first = refs.index(box.tree[0])
        if refs[first : first + len(box.tree)] != list(box.tree):
            break
        return outputs, refs[:first], refs[first + len(box.tree) :]
    raise BangBoxGrammarError(
        f"tree box {box.id!r}: its child ports are not one run of boundary slots in order"
    )


def _leaf_slot(
    diagram: Diagram, box: BangBox, outputs: bool, others: Iterable[PortRef]
) -> PortRef | None:
    """The leg of a new node that holds the place of the leaves of the tree ``box`` in the
    boundary, in every box around it; None when the copies leave the slots ``others`` as they
    are."""
    from archytaszx.diagram.generators import Z_SPIDER

    met = {out.node_id for _, out in outside_crossings(diagram, box.node_scope)}
    if not any(r.node_id in box.node_scope or r.node_id in met for r in others):
        return None
    dim = diagram.nodes[box.tree[0].node_id].legs(box.tree[0].direction)[box.tree[0].index].dim
    node = diagram.add_node(
        Z_SPIDER, [] if outputs else [dim], [dim] if outputs else [], phase=PhaseVector(dim)
    )
    _adopt(diagram, box, [node])
    return PortRef(node, Direction.OUTPUT if outputs else Direction.INPUT, 0)


def _tree_copy(
    diagram: Diagram,
    box: BangBox,
    id_map: Mapping[NodeId, NodeId],
    values: Mapping[str, int],
    new_boxes: Iterable[BangBoxId],
) -> None:
    """Copy ``id_map``'s nodes (phases and port dims) and child boxes (multiplicities and copy
    scalars) with each index of ``values`` set, and the copy scalar at those values multiplied
    in by :func:`_multiply_copy_factor`."""
    nodes = frozenset(id_map.values())
    for node_id in sorted(nodes):
        phase = diagram.nodes[node_id].phase
        hit = {k: v for k, v in values.items() if phase is not None and k in phase.free_symbols}
        if phase is not None and hit:
            diagram.set_phase(node_id, phase.substitute(hit))  # type: ignore[arg-type]
        node = diagram.nodes[node_id]
        legs = (*node.inputs, *node.outputs)
        if any(name in p.dim.free_symbols for name in values for p in legs):

            def at(dim: Dim) -> Dim:
                for name, value in values.items():
                    dim = _dim_at(dim, name, value)
                return dim

            diagram.set_port_dims(
                node_id, [at(p.dim) for p in node.inputs], [at(p.dim) for p in node.outputs]
            )
    for child_id in new_boxes:
        child = diagram.bang_boxes.get(child_id)
        if child is None:
            continue
        covered = child.node_scope or frozenset(r.node_id for r in child.port_scope)
        if not covered <= nodes:
            continue
        mult = child.multiplicity.to_sympy()
        for name, value in values.items():
            if name in child.multiplicity.free_symbols:
                mult = mult.subs(_mult_symbol(name), value)
        if mult != child.multiplicity.to_sympy():
            diagram.set_bang_box_multiplicity(child_id, Mult._from_expr(sp.expand(mult)))
        if child.copy_scalar is not None:
            scalar = child.copy_scalar
            for name, value in values.items():
                scalar = _scalar_at(scalar, name, value)
            if scalar != child.copy_scalar:
                diagram.set_bang_box_extension(child_id, copy_scalar=scalar)
    if box.copy_scalar is not None:
        factor = box.copy_scalar
        for name, value in values.items():
            factor = _scalar_at(factor, name, value)
        _multiply_copy_factor(diagram, box, factor)


def _instantiate_tree(diagram: Diagram, box: BangBox, k: int) -> None:
    """Instantiate a tree box at depth ``k``: copies c(L, P) for L = 1 .. k, P < b^(L-1), the
    head into c(1, 0)'s parent port, c(L, P)'s i-th child port into c(L + 1, b P + i)'s parent
    port, the leaves' child ports as the b^k slots of the stored child ports' run, leaf-major;
    at ``k == 0`` the head alone in that run. With a fed box, the leaves are wired to its
    b^k copies' feed ports instead."""
    assert box.tree_parent is not None
    b = len(box.tree)
    temps: list[NodeId] = []
    head = _detach(diagram, box.tree_parent, temps)
    fed = fed_box(diagram, box.id)
    if fed is None:
        outputs, before, after = _tree_leaf_block(diagram, box)
        setter = diagram.set_boundary_outputs if outputs else diagram.set_boundary_inputs
        slot = _leaf_slot(diagram, box, outputs, [*before, *after])
        setter([*before, *([] if slot is None else [slot]), *after])
    coords = [(level, pos) for level in range(1, k + 1) for pos in range(b ** (level - 1))]
    where = {coord: i for i, coord in enumerate(coords)}
    diagram.set_bang_box_extension(
        box.id, tree=(), tree_parent=None, level=None, position=None, index=None, copy_scalar=None
    )
    plain = diagram.bang_boxes[box.id]
    known = set(diagram.bang_boxes)
    if k == 0:
        _adopt(diagram, box, temps)
    id_maps = _instantiate_node_scope(diagram, plain, len(coords))
    new_boxes = sorted(set(diagram.bang_boxes) - known)
    if k == 0:
        leaves = [head]
    else:
        diagram.add_wire(head, _moved(box.tree_parent, id_maps[0]))
        for (level, pos), i in where.items():
            if level == k:
                continue
            for j, p_ref in enumerate(box.tree):
                child = id_maps[where[(level + 1, b * pos + j)]]
                diagram.add_wire(_moved(p_ref, id_maps[i]), _moved(box.tree_parent, child))
        leaves = [
            _moved(p_ref, id_maps[where[(k, pos)]])
            for pos in range(b ** (k - 1))
            for p_ref in box.tree
        ]
    if fed is None:
        if slot is not None:
            refs = list(diagram.boundary_outputs if outputs else diagram.boundary_inputs)
            before, after = refs[: refs.index(slot)], refs[refs.index(slot) + 1 :]
            _disown(diagram, box, slot.node_id)
            diagram.remove_node(slot.node_id)
        setter([*before, *leaves, *after])
    else:
        _feed_leaves(diagram, fed, leaves)
    for (level, pos), i in where.items():
        values = {
            name: value
            for name, value in ((box.level, level), (box.position, pos), (box.index, i))
            if name is not None
        }
        _tree_copy(diagram, box, id_maps[i], values, new_boxes)
    _drop_identities(diagram, temps, box if k == 0 else None)


def _feed_leaves(diagram: Diagram, fed: BangBox, leaves: list[PortRef]) -> None:
    """Instantiate ``fed`` at one copy per leaf, leaf j wired to copy j's feed port, copy j
    reading its index as j."""
    assert fed.feed_port is not None
    diagram.set_bang_box_extension(fed.id, feed=None, feed_port=None)
    before = set(diagram.bang_boxes)
    id_maps = _instantiate_node_scope(
        diagram, _plain(diagram, diagram.bang_boxes[fed.id]), len(leaves)
    )
    new_boxes = sorted(set(diagram.bang_boxes) - before)
    for leaf, id_map in zip(leaves, id_maps, strict=True):
        diagram.add_wire(leaf, _moved(fed.feed_port, id_map))
    for m, id_map in enumerate(id_maps):
        _index_copy(diagram, fed, id_map, m, new_boxes)


def aligned_members(diagram: Diagram, box_id: BangBoxId) -> list[BangBoxId]:
    """The alignment group of ``box_id``: the box it is aligned to (itself when none), then every
    live box aligned to that one, by id; one box when it takes part in no alignment."""
    box = diagram.bang_boxes[box_id]
    root = box.align if box.align is not None else box_id
    partners = sorted(b for b, other in diagram.bang_boxes.items() if other.align == root)
    return [root, *partners] if root in diagram.bang_boxes else [box_id]


def aligned_wires(diagram: Diagram) -> frozenset[Wire]:
    """Every wire between the scopes of two boxes of one alignment group."""
    found: set[Wire] = set()
    roots = {box.align for box in diagram.bang_boxes.values() if box.align is not None}
    for root in sorted(r for r in roots if r in diagram.bang_boxes):
        found |= {w for w, _, _ in _member_wires(diagram, aligned_members(diagram, root))}
    return frozenset(found)


def align_merged(diagram: Diagram, root: BangBoxId) -> Diagram:
    """``diagram`` with the alignment group of ``root`` as one box ``root`` over the union of
    their scopes, pair boxes of the members read over it, boundary blocks kept by ``groups``
    when two members hold slots of one boundary list."""
    members = aligned_members(diagram, root)
    if len(members) < 2 or members[0] != root:
        raise BangBoxGrammarError(f"box {root!r} roots no alignment group")
    boxes = [diagram.bang_boxes[m] for m in members]
    scalars = [b.copy_scalar for b in boxes if b.copy_scalar is not None]
    if len(scalars) > 1:
        raise BangBoxGrammarError("two aligned boxes carry copy scalars")
    union = frozenset().union(*(b.node_scope for b in boxes))
    holders: list[BangBoxId] = []
    split = False
    for refs in (diagram.boundary_inputs, diagram.boundary_outputs):
        held = [m for m, b in zip(members, boxes) if any(r.node_id in b.node_scope for r in refs)]
        split = split or len(held) > 1
        holders += [m for m in held if m not in holders]
    groups: tuple[frozenset[NodeId], ...] = (
        tuple(diagram.bang_boxes[m].node_scope for m in members if m in holders) if split else ()
    )
    if boxes[0].groups:
        rest = tuple(diagram.bang_boxes[m].node_scope for m in members[1:] if m in holders)
        groups = (*boxes[0].groups, *rest)
    out = diagram.copy()
    out.set_bang_box_extension(
        root,
        node_scope=union,
        align=None,
        copy_scalar=scalars[0] if scalars else None,
        groups=groups,
    )
    for member in members[1:]:
        out.remove_bang_box(member)
    for box_id, box in sorted(diagram.bang_boxes.items()):
        if box.pair_of in members[1:]:
            out.set_bang_box_extension(box_id, pair_of=root)
    return out


def chain_merged(diagram: Diagram, root: BangBoxId) -> Diagram:
    """:func:`align_merged` of the alignment group of ``root`` with the members' links
    concatenated in member order on the merged box."""
    members = aligned_members(diagram, root)
    links = tuple(link for m in members for link in diagram.bang_boxes[m].links)
    out = align_merged(diagram, root)
    out.set_bang_box_extension(root, links=links)
    return out


def chain_splitted(diagram: Diagram, box_id: BangBoxId, parts: list[frozenset[NodeId]]) -> Diagram:
    """``diagram`` with box ``box_id`` split into aligned boxes over ``parts`` (the first keeps
    ``box_id`` and its copy scalar), each taking the links whose ports lie in its part,
    ``groups`` dropped."""
    box = diagram.bang_boxes[box_id]
    out = diagram.copy()

    def own(part: frozenset[NodeId]) -> tuple[tuple[PortRef, PortRef], ...]:
        return tuple((p, q) for p, q in box.links if p.node_id in part and q.node_id in part)

    children = [c for c, child in sorted(diagram.bang_boxes.items()) if child.parent == box_id]
    out.set_bang_box_extension(box_id, node_scope=parts[0], links=own(parts[0]), groups=())
    for part in parts[1:]:
        new_id = out.add_bang_box(
            box.multiplicity,
            node_scope=part,
            parent=box.parent,
            sheets=box.sheets,
            links=own(part),
            index=box.index,
            align=box_id,
        )
        for child in children:
            held = diagram.bang_boxes[child]
            nodes = held.node_scope | {ref.node_id for ref in held.port_scope}
            if nodes <= part:
                out.set_bang_box_extension(child, parent=new_id)
    return out


def _member_wires(
    diagram: Diagram, members: list[BangBoxId]
) -> list[tuple[Wire, BangBoxId, BangBoxId]]:
    """Each wire between the scopes of two of ``members``, with the members of its two ends."""
    owner: dict[NodeId, BangBoxId] = {}
    for member in members:
        for node_id in diagram.bang_boxes[member].node_scope:
            owner[node_id] = member
    found = []
    for wire in sorted(diagram.wires, key=Wire.sort_key):
        a, b = owner.get(wire.a.node_id), owner.get(wire.b.node_id)
        if a is not None and b is not None and a != b:
            found.append((wire, a, b))
    return found


def _expand_aligned(diagram: Diagram, members: list[BangBoxId], k: int) -> None:
    """Instantiate the boxes ``members`` at ``k`` together, each wire between two of their
    scopes replaced by one wire per copy j between the two copies j."""
    if any(diagram.bang_boxes[m].multiplicity != Mult(k) for m in members):
        raise BangBoxGrammarError(f"aligned boxes {members!r} differ in count")
    wires = _member_wires(diagram, members)
    for wire, _, _ in wires:
        diagram.remove_wire(wire.a, wire.b)
    held: _HeldPairs = []
    maps: dict[BangBoxId, list[dict[NodeId, NodeId]]] = {}
    for member in members:
        diagram.set_bang_box_extension(member, align=None)
        box = diagram.bang_boxes[member]
        if _by_copy(diagram, box):
            maps[member] = _instantiate_extended(diagram, box, k, held)
        else:
            maps[member] = _instantiate_node_scope(diagram, box, k)
    for wire, a, b in wires:
        for j in range(k):
            diagram.add_wire(_moved(wire.a, maps[a][j]), _moved(wire.b, maps[b][j]))
    _put_pairs(diagram, held)


def _unalign_outside(diagram: Diagram, box_id: BangBoxId, ancestor: BangBoxId) -> None:
    """Drop the alignment between ``box_id`` and every box of its group outside ``ancestor``'s
    subtree, on both ends."""
    inside = {ancestor, *(b.id for b in _descendants_of(diagram, ancestor))}
    box = diagram.bang_boxes[box_id]
    if box.align is not None and box.align not in inside:
        diagram.set_bang_box_extension(box_id, align=None)
    for other_id, other in sorted(diagram.bang_boxes.items()):
        if other.align == box_id and other_id not in inside:
            diagram.set_bang_box_extension(other_id, align=None)


def _unlink(diagram: Diagram, box: BangBox) -> None:
    """Drop the chain links, tree ports and feed of ``box``."""
    if box.links or box.is_tree or box.is_fed:
        diagram.set_bang_box_extension(
            box.id,
            links=(),
            cyclic=False,
            tree=(),
            tree_parent=None,
            level=None,
            position=None,
            feed=None,
            feed_port=None,
        )


def _kill_one(diagram: Diagram, box: BangBox) -> None:
    if box.is_node_scope and len(aligned_members(diagram, box.id)) > 1:
        members = aligned_members(diagram, box.id)
        for member in members:
            diagram.set_bang_box_multiplicity(member, Mult(0))
        _expand_aligned(diagram, members, 0)
        return
    if box.is_fed:
        raise BangBoxGrammarError(f"fed box {box.id!r} is instantiated with its tree box only")
    if box.is_tree:
        _instantiate_tree(diagram, box, 0)
    elif _by_copy(diagram, box):
        _instantiate_extended(diagram, box, 0)
    elif box.is_node_scope:
        _instantiate_node_scope(diagram, box, 0)
    else:
        _instantiate_port_scope(diagram, box, 0)


def _instantiate_one(diagram: Diagram, box_id: BangBoxId, k: int) -> None:
    box = diagram.bang_boxes[box_id]
    if box.is_pair:
        raise BangBoxGrammarError(f"pair box {box_id!r} is instantiated with its parent only")
    if box.is_fed:
        raise BangBoxGrammarError(f"fed box {box_id!r} is instantiated with its tree box only")
    members = aligned_members(diagram, box_id) if box.is_node_scope else [box_id]
    chain = _zip_chain(diagram, box_id) if box.is_node_scope else None
    if len(members) > 1:
        chains = [c for m in members if (c := _zip_chain(diagram, m)) is not None]
        if chains:
            _expand_zipped(diagram, chains[0], k)
        else:
            _expand_aligned(diagram, members, k)
    elif chain is not None:
        _expand_zipped(diagram, chain, k)
    elif box.is_tree:
        _instantiate_tree(diagram, box, k)
    elif _by_copy(diagram, box):
        _instantiate_extended(diagram, box, k)
    elif box.is_node_scope:
        _instantiate_node_scope(diagram, box, k)
    else:
        _instantiate_port_scope(diagram, box, k)
    _check_ports_once(diagram)


def _check_ports_once(diagram: Diagram) -> None:
    """Raise when a wire or boundary slot names a port its node lacks or one already joined."""
    seen: set[PortRef] = set()
    ends = [r for w in diagram.wires for r in (w.a, w.b)]
    for ref in (*ends, *diagram.boundary_inputs, *diagram.boundary_outputs):
        node = diagram.nodes.get(ref.node_id)
        if node is None or ref.index >= len(node.legs(ref.direction)) or ref in seen:
            raise MalformedCopyError(f"the copies of a box are not wired one to one at {ref!r}")
        seen.add(ref)


# -- chain, index and copy-scalar boxes ---------------------------------------------------


def _identity_node(diagram: Diagram, ref: PortRef) -> NodeId:
    """A phaseless Z spider 1 -> 1 at ``ref``'s leg dimension."""
    from archytaszx.diagram.generators import Z_SPIDER

    dim = diagram.nodes[ref.node_id].legs(ref.direction)[ref.index].dim
    return diagram.add_node(Z_SPIDER, [dim], [dim], phase=PhaseVector(dim))


def _partner(diagram: Diagram, ref: PortRef) -> PortRef | None:
    """The port wired to ``ref``, or None."""
    for wire in diagram.wires:
        if wire.a == ref:
            return wire.b
        if wire.b == ref:
            return wire.a
    return None


def _detach(diagram: Diagram, ref: PortRef, temps: list[NodeId]) -> PortRef:
    """Put an identity node between ``ref`` and its wire or boundary slot, unwire ``ref`` from
    it, and return the identity's port that faced ``ref``."""
    node = _identity_node(diagram, ref)
    temps.append(node)
    facing_out = ref.direction is Direction.INPUT
    near = PortRef(node, Direction.OUTPUT if facing_out else Direction.INPUT, 0)
    far = PortRef(node, Direction.INPUT if facing_out else Direction.OUTPUT, 0)
    partner = _partner(diagram, ref)
    if partner is not None:
        diagram.remove_wire(ref, partner)
        diagram.add_wire(far, partner)
    elif ref in diagram.boundary_inputs:
        diagram.set_boundary_inputs([far if r == ref else r for r in diagram.boundary_inputs])
    elif ref in diagram.boundary_outputs:
        diagram.set_boundary_outputs([far if r == ref else r for r in diagram.boundary_outputs])
    else:
        raise BangBoxGrammarError(f"chain link port {ref!r} is neither wired nor a boundary slot")
    return near


def _node_ancestors(diagram: Diagram, box: BangBox) -> list[BangBox]:
    """The live node-scope boxes around ``box``, innermost first."""
    found = []
    outer = None if box.parent is None else diagram.bang_boxes.get(box.parent)
    while outer is not None:
        if outer.is_node_scope:
            found.append(outer)
        outer = None if outer.parent is None else diagram.bang_boxes.get(outer.parent)
    return found


def _adopt(diagram: Diagram, box: BangBox, temps: list[NodeId]) -> None:
    """Put ``temps`` in the scope and groups of ``box`` in every box around it."""
    added = frozenset(temps)
    for outer in _node_ancestors(diagram, box):
        diagram.set_bang_box_node_scope(outer.id, outer.node_scope | added)
        if outer.groups:
            groups = tuple(g | added if g & box.node_scope else g for g in outer.groups)
            diagram.set_bang_box_extension(outer.id, groups=groups)


def _disown(diagram: Diagram, box: BangBox, node_id: NodeId) -> None:
    """Take ``node_id`` out of the scope and groups of every box around ``box``."""
    for outer in _node_ancestors(diagram, box):
        diagram.set_bang_box_node_scope(outer.id, outer.node_scope - {node_id})
        if outer.groups:
            groups = tuple(g for g in (h - {node_id} for h in outer.groups) if g)
            diagram.set_bang_box_extension(outer.id, groups=groups)


def _drop_identities(diagram: Diagram, temps: list[NodeId], box: BangBox | None = None) -> None:
    """Remove each identity node of ``temps`` that is not wired boundary to boundary or to
    itself, joining what its two legs met; with ``box`` one stays when both ends lie outside the
    box around ``box``."""
    for node_id in temps:
        legs = [PortRef(node_id, Direction.INPUT, 0), PortRef(node_id, Direction.OUTPUT, 0)]
        ends = [_partner(diagram, leg) for leg in legs]
        if ends[0] == legs[1] or (ends[0] is None and ends[1] is None):
            continue
        around = [] if box is None else _node_ancestors(diagram, box)
        if around and not any(e and e.node_id in around[0].node_scope for e in ends):
            continue
        if box is not None:
            _disown(diagram, box, node_id)
        for leg, end in zip(legs, ends, strict=True):
            if end is not None:
                diagram.remove_wire(leg, end)
        if ends[0] is not None and ends[1] is not None:
            diagram.add_wire(ends[0], ends[1])
        else:
            slot, other = (legs[0], ends[1]) if ends[0] is None else (legs[1], ends[0])
            assert other is not None
            inputs = [other if r == slot else r for r in diagram.boundary_inputs]
            diagram.set_boundary_inputs(inputs)
            outputs = [other if r == slot else r for r in diagram.boundary_outputs]
            diagram.set_boundary_outputs(outputs)
        diagram.remove_node(node_id)


def _detach_links(
    diagram: Diagram, box: BangBox, temps: list[NodeId]
) -> list[tuple[PortRef | None, PortRef | None]]:
    """Unwire every link port of ``box``: a cyclic link's own wire is removed, an open link's
    ``q`` and ``p`` each get an identity in front; per link, the identity ports facing
    ``q`` and ``p`` (None for a cyclic link)."""
    ends: list[tuple[PortRef | None, PortRef | None]] = []
    for p_ref, q_ref in box.links:
        if box.cyclic:
            if _partner(diagram, p_ref) != q_ref:
                raise BangBoxGrammarError(
                    f"cyclic chain box {box.id!r}: link port {p_ref!r} is not wired to {q_ref!r}"
                )
            diagram.remove_wire(p_ref, q_ref)
            ends.append((None, None))
        else:
            ends.append((_detach(diagram, q_ref, temps), _detach(diagram, p_ref, temps)))
    return ends


def _index_copy(
    diagram: Diagram,
    box: BangBox,
    id_map: Mapping[NodeId, NodeId],
    value: int | sp.Expr,
    new_boxes: Iterable[BangBoxId],
) -> None:
    """Copy ``id_map``'s nodes and the child boxes over them with ``box.index`` := ``value``,
    and the copy scalar at that value multiplied in by :func:`_multiply_copy_factor`."""
    nodes = frozenset(id_map.values())
    if box.index is not None:
        sub = value if isinstance(value, int) else sp.sympify(value)
        for node_id in sorted(nodes):
            phase = diagram.nodes[node_id].phase
            if phase is not None and box.index in phase.free_symbols:
                diagram.set_phase(node_id, phase.substitute({box.index: sub}))
            node = diagram.nodes[node_id]
            if any(box.index in p.dim.free_symbols for p in (*node.inputs, *node.outputs)):
                diagram.set_port_dims(
                    node_id,
                    [_dim_at(p.dim, box.index, sub) for p in node.inputs],
                    [_dim_at(p.dim, box.index, sub) for p in node.outputs],
                )
        for child_id in new_boxes:
            child = diagram.bang_boxes.get(child_id)
            if child is None:
                continue
            covered = child.node_scope or frozenset(r.node_id for r in child.port_scope)
            if not covered <= nodes:
                continue
            if box.index in child.multiplicity.free_symbols:
                mult = child.multiplicity.to_sympy().subs(_mult_symbol(box.index), value)
                diagram.set_bang_box_multiplicity(child_id, Mult._from_expr(sp.expand(mult)))
            if child.copy_scalar is not None and box.index in child.copy_scalar.free_symbols:
                diagram.set_bang_box_extension(
                    child_id, copy_scalar=_scalar_at(child.copy_scalar, box.index, value)
                )
    if box.copy_scalar is not None:
        factor = box.copy_scalar
        if box.index is not None:
            factor = _scalar_at(factor, box.index, value)
        _multiply_copy_factor(diagram, box, factor)


def _multiply_copy_factor(diagram: Diagram, box: BangBox, factor: Scalar) -> None:
    """Multiply ``factor`` into the copy scalar of ``box``'s live node-scope parent, else into
    the diagram scalar."""
    parent = None if box.parent is None else diagram.bang_boxes.get(box.parent)
    if parent is None or not parent.is_node_scope:
        diagram.multiply_scalar(factor)
        return
    scalar = factor if parent.copy_scalar is None else parent.copy_scalar * factor
    diagram.set_bang_box_extension(parent.id, copy_scalar=scalar)


def _dim_at(dim: Dim, name: str, value: int | sp.Expr) -> Dim:
    """``dim`` with the symbol ``name`` replaced by ``value``."""
    symbols = [x for x in dim.to_sympy().free_symbols if str(x) == name]
    if not symbols:
        return dim
    return Dim.from_sympy(dim.to_sympy().xreplace({symbols[0]: value}))


def _scalar_at(scalar: Scalar, name: str, value: int | sp.Expr) -> Scalar:
    """``scalar`` with the symbol ``name`` replaced by ``value``."""
    symbols = [x for x in scalar.to_sympy().free_symbols if str(x) == name]
    if not symbols:
        return scalar
    at = {symbols[0]: sp.sympify(value)}
    out = scalar.to_sympy().xreplace(at)
    if out.has(sp.zoo, sp.nan):
        raise ScalarUndefinedError(undefined_text("scalar", scalar.to_sympy(), at))
    return Scalar(out)


@dataclass(frozen=True, slots=True)
class _PairTemplate:
    """A detached pair box: its nodes (copied out), internal wires, and its wires to the
    parent's left and right ports as ``(template port, parent port, side)``."""

    box: BangBox
    nodes: tuple[tuple[NodeId, object, tuple[object, ...], tuple[object, ...], object], ...]
    internal: tuple[tuple[PortRef, PortRef], ...]
    attached: tuple[tuple[PortRef, PortRef, str], ...]


def _pairs_of(diagram: Diagram, box_id: BangBoxId) -> list[BangBox]:
    """The pair boxes over ``box_id``, by id."""
    return [b for _, b in sorted(diagram.bang_boxes.items()) if b.pair_of == box_id]


def _by_copy(diagram: Diagram, box: BangBox) -> bool:
    """Whether ``box`` is expanded copy by copy: an extended box or one under a pair box."""
    return box.is_extended or bool(_pairs_of(diagram, box.id))


def _detach_pair(diagram: Diagram, pair: BangBox) -> _PairTemplate:
    """Remove ``pair``'s nodes and box, recording them; each left or right port it met is left
    unwired."""
    scope = pair.node_scope
    nodes = tuple(
        (
            nid,
            diagram.nodes[nid].generator_type,
            tuple(p.dim for p in diagram.nodes[nid].inputs),
            tuple(p.dim for p in diagram.nodes[nid].outputs),
            diagram.nodes[nid].phase,
        )
        for nid in sorted(scope)
    )
    internal = tuple((w.a, w.b) for w in sorted(internal_wires(diagram, scope), key=Wire.sort_key))
    attached: list[tuple[PortRef, PortRef, str]] = []
    for inside, outside in outside_crossings(diagram, scope):
        if outside in pair.left_ports:
            side = "left"
        elif outside in pair.right_ports:
            side = "right"
        else:
            raise BangBoxGrammarError(
                f"pair box {pair.id!r} is wired to {outside!r}, not a left or right port"
            )
        attached.append((inside, outside, side))
    if any(r.node_id in scope for r in (*diagram.boundary_inputs, *diagram.boundary_outputs)):
        raise BangBoxGrammarError(f"pair box {pair.id!r} holds a boundary slot")
    for nid in sorted(scope):
        diagram.remove_node(nid)
    diagram.remove_bang_box(pair.id)
    _rescope_ancestors(diagram, pair.parent, scope, frozenset())
    return _PairTemplate(pair, nodes, internal, tuple(attached))


def _rescope_ancestors(
    diagram: Diagram, holder: BangBoxId | None, removed: frozenset[NodeId], added: frozenset[NodeId]
) -> None:
    """Replace ``removed`` by ``added`` in the node scope of ``holder`` and of each ancestor."""
    while holder is not None:
        outer = diagram.bang_boxes[holder]
        diagram.set_bang_box_node_scope(holder, (outer.node_scope - removed) | added)
        holder = outer.parent


def _grow_pair_ports(
    diagram: Diagram, templates: list[_PairTemplate], id_maps: list[dict[NodeId, NodeId]]
) -> dict[tuple[int, PortRef, int], list[PortRef]]:
    """Grow every parent port of ``templates`` in each copy to one leg per pair it meets, ports
    of one node from the highest index down; the legs per (template, port, copy)."""
    if not templates:
        return {}
    k_total = len(id_maps)
    owners: dict[PortRef, list[tuple[int, str]]] = {}
    for t, template in enumerate(templates):
        for parent_port in dict.fromkeys(a[1] for a in template.attached):
            side = next(a[2] for a in template.attached if a[1] == parent_port)
            owners.setdefault(parent_port, []).append((t, side))
    legs: dict[tuple[int, PortRef, int], list[PortRef]] = {}
    for parent_port in sorted(owners, key=lambda r: (r.node_id, r.direction.value, -r.index)):
        for m, id_map in enumerate(id_maps):
            counts = [
                (t, k_total - 1 - m if side == "left" else m) for t, side in owners[parent_port]
            ]
            count = sum(c for _, c in counts)
            ref = _moved(parent_port, id_map)
            new_node = _regrow_port(diagram, ref, count)
            id_map[parent_port.node_id] = new_node
            for key, grown in list(legs.items()):
                if key[2] == m and grown and grown[0].node_id == ref.node_id:
                    legs[key] = [
                        moved
                        for old in grown
                        for moved in _remap_grown_port(
                            old, ref.node_id, new_node, ref.direction, ref.index, count
                        )
                    ]
            start = ref.index
            for t, c in counts:
                legs[(t, parent_port, m)] = [
                    PortRef(new_node, ref.direction, start + i) for i in range(c)
                ]
                start += c
    return legs


def _place_pairs(
    diagram: Diagram,
    parent: BangBox,
    template: _PairTemplate,
    id_maps: list[dict[NodeId, NodeId]],
    legs: dict[tuple[PortRef, int], list[PortRef]],
) -> None:
    """One copy of ``template`` per pair of copies ``j < k`` of ``parent`` (``index`` := j,
    ``pair_index`` := k), wired to the grown legs ``legs`` of copy j's left and copy k's
    right ports."""
    k_total = len(id_maps)
    pairs = [(j, k) for j in range(k_total) for k in range(j + 1, k_total)]
    used: dict[tuple[PortRef, int], int] = {}
    box = template.box
    for j, k in pairs:
        node_map: dict[NodeId, NodeId] = {}
        for nid, generator, ins, outs, phase in template.nodes:
            node_map[nid] = diagram.add_node(generator, list(ins), list(outs), phase=phase)  # type: ignore[arg-type]
        for a, b in template.internal:
            diagram.add_wire(_moved(a, node_map), _moved(b, node_map))
        for inside, parent_port, side in template.attached:
            key = (parent_port, j if side == "left" else k)
            slot = used.get(key, 0)
            used[key] = slot + 1
            diagram.add_wire(_moved(inside, node_map), legs[key][slot])
        for new_id in node_map.values():
            phase = diagram.nodes[new_id].phase
            if phase is None:
                continue
            subs: dict[str, int] = {}
            if parent.index is not None and parent.index in phase.free_symbols:
                subs[parent.index] = j
            if box.pair_index is not None and box.pair_index in phase.free_symbols:
                subs[box.pair_index] = k
            if subs:
                diagram.set_phase(new_id, phase.substitute(subs))  # type: ignore[arg-type]
        _rescope_ancestors(diagram, box.parent, frozenset(), frozenset(node_map.values()))
        if box.copy_scalar is not None:
            factor = box.copy_scalar
            if parent.index is not None:
                factor = _scalar_at(factor, parent.index, j)
            if box.pair_index is not None:
                factor = _scalar_at(factor, box.pair_index, k)
            _multiply_copy_factor(diagram, box, factor)


def _plain(diagram: Diagram, box: BangBox) -> BangBox:
    """``box`` stripped of its links, index and copy scalar in ``diagram``."""
    diagram.set_bang_box_extension(box.id, links=(), cyclic=False, index=None, copy_scalar=None)
    return diagram.bang_boxes[box.id]


def _innermost(diagram: Diagram, node_id: NodeId) -> BangBox | None:
    """The innermost node-scope box holding ``node_id``, or None."""
    holders = [b for b in diagram.bang_boxes.values() if node_id in b.node_scope]
    for box in holders:
        if not any(other.parent == box.id for other in holders):
            return box
    return None


def zip_child(diagram: Diagram, box: BangBox) -> BangBox | None:
    """The child box of chain ``box`` holding the link ports that lie in a child, or None;
    raise when such ports lie in two children, below a child, or at one end of a link only."""
    found: BangBox | None = None
    for p_ref, q_ref in box.links:
        holders = [_innermost(diagram, r.node_id) for r in (p_ref, q_ref)]
        inside = [h is not None and h.id != box.id for h in holders]
        if not any(inside):
            continue
        child = holders[0]
        if not all(inside) or child is None or holders[1] is None or child.id != holders[1].id:
            raise BangBoxGrammarError(
                f"chain box {box.id!r}: link {p_ref!r} -> {q_ref!r} does not lie in one box"
            )
        if child.parent != box.id or (found is not None and found.id != child.id):
            raise BangBoxGrammarError(
                f"chain box {box.id!r}: its links run through a box other than one child"
            )
        found = child
    return found


def _zip_ends(
    diagram: Diagram, box: BangBox, child: BangBox
) -> list[tuple[PortRef, PortRef, BangBoxId]]:
    """Per open link port of ``box`` in ``child`` that is not a boundary slot: the port, its
    partner outside ``box`` and the partner's box, which holds the copies the child's copies
    are wired to one to one."""
    if box.cyclic:
        return []
    found: list[tuple[PortRef, PortRef, BangBoxId]] = []
    for p_ref, q_ref in box.links:
        if p_ref.node_id not in child.node_scope:
            continue
        for ref in (q_ref, p_ref):
            partner = _partner(diagram, ref)
            if partner is None and _on_boundary(diagram, ref):
                continue
            holder = None if partner is None else _innermost(diagram, partner.node_id)
            if (
                partner is None
                or holder is None
                or holder.multiplicity != child.multiplicity
                or holder.parent != box.parent
                or holder.is_pair
                or holder.is_tree
                or holder.is_fed
                or _pairs_of(diagram, holder.id)
            ):
                raise BangBoxGrammarError(
                    f"chain box {box.id!r}: link port {ref!r} in child box {child.id!r} is not "
                    f"wired to a box of multiplicity {child.multiplicity} beside the chain"
                )
            found.append((ref, partner, holder.id))
    return found


def _on_boundary(diagram: Diagram, ref: PortRef) -> bool:
    """Whether ``ref`` is a boundary slot."""
    if ref.direction is Direction.INPUT:
        return ref in diagram.boundary_inputs
    return ref in diagram.boundary_outputs


def _box_boundary_ends(diagram: Diagram, box: BangBox, child: BangBox, last: int | sp.Expr) -> None:
    """Move each boundary slot at an open link port of ``box`` in ``child`` onto a fresh
    identity wired to that port, the identity alone in a new box of ``child``'s multiplicity
    beside ``box``; its dimension is the port's at chain index 0 (head) or ``last`` (tail)."""
    if box.cyclic:
        return
    for p_ref, q_ref in box.links:
        if p_ref.node_id not in child.node_scope:
            continue
        for ref, at in ((q_ref, 0), (p_ref, last)):
            if _partner(diagram, ref) is not None or not _on_boundary(diagram, ref):
                continue
            temps: list[NodeId] = []
            near = _detach(diagram, ref, temps)
            dim = diagram.nodes[temps[0]].inputs[0].dim
            if box.index is not None and box.index in dim.free_symbols:
                dim = _dim_at(dim, box.index, at)
                diagram.set_port_dims(temps[0], [dim], [dim])
                diagram.set_phase(temps[0], PhaseVector(dim))
            diagram.add_wire(ref, near)
            diagram.add_bang_box(
                child.multiplicity,
                node_scope=frozenset(temps),
                parent=box.parent,
                sheets=child.sheets,
            )
            ancestor = box.parent
            while ancestor is not None:
                outer = diagram.bang_boxes[ancestor]
                if outer.is_node_scope:
                    diagram.set_bang_box_node_scope(ancestor, outer.node_scope | frozenset(temps))
                ancestor = outer.parent


def _index_symbol(diagram: Diagram, box: BangBox, name: str) -> sp.Symbol:
    """The sympy symbol ``name`` as ``box``'s nodes or copy scalar read it."""
    found = _symbol_in(diagram, box.node_scope, box.copy_scalar, name)
    return sp.Symbol(name, integer=True, nonnegative=True) if found is None else found


def _rename_index(diagram: Diagram, box: BangBox, name: str) -> Scalar | None:
    """Read ``box``'s index as ``name`` in its nodes' phases and dimensions; its copy scalar so
    read."""
    assert box.index is not None
    old = box.index
    sym = _index_symbol(diagram, box, name)
    for child in _descendants_of(diagram, box.id):
        if old in child.multiplicity.free_symbols or (
            child.copy_scalar is not None and old in child.copy_scalar.free_symbols
        ):
            raise BangBoxGrammarError(f"box {child.id!r} reads index {old!r} of a merged box")
    for node_id in sorted(box.node_scope):
        node = diagram.nodes[node_id]
        if node.phase is not None and old in node.phase.free_symbols:
            diagram.set_phase(node_id, node.phase.substitute({old: sym}))
        node = diagram.nodes[node_id]
        if any(old in p.dim.free_symbols for p in (*node.inputs, *node.outputs)):
            diagram.set_port_dims(
                node_id,
                [_dim_at(p.dim, old, sym) for p in node.inputs],
                [_dim_at(p.dim, old, sym) for p in node.outputs],
            )
    if box.copy_scalar is None:
        return None
    return _scalar_at(box.copy_scalar, old, sym)


def _merge_zipped(diagram: Diagram, box_ids: list[BangBoxId]) -> None:
    """Merge the boxes ``box_ids`` (one multiplicity, one parent) into the first: one scope, each
    box's nodes a group of their own, links joined, indices read as one, copy scalars
    multiplied, children moved under it."""
    ids = list(dict.fromkeys(box_ids))
    if len(ids) < 2:
        return
    boxes = [diagram.bang_boxes[i] for i in ids]
    first = boxes[0]
    for other in boxes[1:]:
        if (
            other.multiplicity != first.multiplicity
            or other.parent != first.parent
            or other.sheets != first.sheets
        ):
            raise BangBoxGrammarError(
                f"boxes {ids!r} wired copy to copy differ in multiplicity, parent or sheets"
            )
    if any(
        b.is_pair or b.is_tree or b.is_fed or _pairs_of(diagram, b.id) or b.feed is not None
        for b in boxes
    ) or any(b.feed in ids for b in diagram.bang_boxes.values()):
        raise BangBoxGrammarError(f"boxes {ids!r} wired copy to copy hold pair or tree boxes")
    partners = [
        p for b in boxes for p in aligned_members(diagram, b.id) if p not in ids and p != b.id
    ]
    roots = {b.align for b in boxes if b.align is not None and b.align not in ids}
    if len(roots) > 1:
        raise BangBoxGrammarError(f"boxes {ids!r} wired copy to copy are aligned to two boxes")
    if len({b.cyclic for b in boxes if b.links}) > 1:
        raise BangBoxGrammarError(f"boxes {ids!r} mix cyclic and open chains")
    index = next((b.index for b in boxes if b.index is not None), None)
    scalar: Scalar | None = None
    groups: list[frozenset[NodeId]] = []
    for b in boxes:
        factor = b.copy_scalar
        if b.index is not None and index is not None and b.index != index:
            factor = _rename_index(diagram, b, index)
        if factor is not None:
            scalar = factor if scalar is None else scalar * factor
        grouped = frozenset(n for g in b.groups for n in g)
        groups += [*b.groups, *([b.node_scope - grouped] if b.node_scope - grouped else [])]
    scope = frozenset(n for b in boxes for n in b.node_scope)
    links = tuple(link for b in boxes for link in b.links)
    cyclic = any(b.cyclic for b in boxes)
    for b in boxes[1:]:
        identity = {n: n for n in b.node_scope}
        _copy_subtree(diagram, b.id, identity, first.id)
        _remove_subtree(diagram, b.id)
        diagram.remove_bang_box(b.id)
    diagram.set_bang_box_node_scope(first.id, scope)
    diagram.set_bang_box_extension(
        first.id,
        links=links,
        cyclic=cyclic,
        index=index,
        copy_scalar=scalar,
        groups=tuple(groups),
    )
    if partners:
        root = next(iter(roots)) if roots else first.id
        for box_id in dict.fromkeys([first.id, *partners]):
            if box_id in diagram.bang_boxes:
                diagram.set_bang_box_extension(box_id, align=None if box_id == root else root)


_HeldPairs = list[tuple[BangBox, list[_PairTemplate], list[dict[NodeId, NodeId]]]]
"""Boxes with their detached pair boxes and the node map of each copy, not yet placed."""


def _put_pairs(diagram: Diagram, held: _HeldPairs) -> None:
    """Grow the ports of the copies that the ``held`` pair boxes meet and place their copies."""
    for box, pairs, id_maps in held:
        grown = _grow_pair_ports(diagram, pairs, id_maps)
        for t, template in enumerate(pairs):
            legs = {(port, m): v for (u, port, m), v in grown.items() if u == t}
            _place_pairs(diagram, box, template, id_maps, legs)


def _instantiate_extended(
    diagram: Diagram, box: BangBox, k: int, held: _HeldPairs | None = None
) -> list[dict[NodeId, NodeId]]:
    """Instantiate a chain, indexed or copy-scalar box at ``k``: plain copies, each link wired
    copy to copy (head to the first copy and last copy to tail, or around for a cyclic chain;
    head to tail at ``k == 0``), the index set to the copy number, the copy scalars
    multiplied in; the node map of each copy. The pair boxes over it are placed last, or put
    into ``held`` for the caller's :func:`_put_pairs`. With links through a child box, the child's
    copies and the boxes the chain's ends are wired to are then merged into one box, one group
    per merged box."""
    child = zip_child(diagram, box)
    if child is not None:
        _box_boundary_ends(diagram, box, child, k - 1)
    zipped = [] if child is None else _zip_ends(diagram, box, child)
    temps: list[NodeId] = []
    ends = _detach_links(diagram, box, temps)
    pairs = [_detach_pair(diagram, pair) for pair in _pairs_of(diagram, box.id)]
    before = set(diagram.bang_boxes)
    if k == 0:
        _adopt(diagram, box, temps)
    id_maps = _instantiate_node_scope(diagram, _plain(diagram, box), k)
    new_boxes = sorted(set(diagram.bang_boxes) - before)
    for (p_ref, q_ref), (head, tail) in zip(box.links, ends, strict=True):
        if box.cyclic:
            for m in range(k):
                diagram.add_wire(_moved(p_ref, id_maps[m]), _moved(q_ref, id_maps[(m + 1) % k]))
            continue
        assert head is not None and tail is not None
        if k == 0:
            if box.index is not None:
                for end, at in ((head, 0), (tail, -1)):
                    dim = _dim_at(diagram.nodes[end.node_id].inputs[0].dim, box.index, at)
                    diagram.set_port_dims(end.node_id, [dim], [dim])
                    diagram.set_phase(end.node_id, PhaseVector(dim))
            diagram.add_wire(head, tail)
            continue
        diagram.add_wire(head, _moved(q_ref, id_maps[0]))
        for m in range(k - 1):
            diagram.add_wire(_moved(p_ref, id_maps[m]), _moved(q_ref, id_maps[m + 1]))
        diagram.add_wire(_moved(p_ref, id_maps[-1]), tail)
    for m, id_map in enumerate(id_maps):
        _index_copy(diagram, box, id_map, m, new_boxes)
    _drop_identities(diagram, temps, box if k == 0 else None)
    if child is not None:
        heads = [b for ref, _, b in zipped if any(ref == q for _, q in box.links)]
        tails = [b for ref, _, b in zipped if any(ref == p for p, _ in box.links)]
        copies: list[BangBoxId] = []
        for id_map in id_maps:
            image = frozenset(id_map[n] for n in child.node_scope)
            copies += [b for b in new_boxes if diagram.bang_boxes[b].node_scope == image]
        _merge_zipped(diagram, [*heads, *copies, *tails])
    if held is None:
        _put_pairs(diagram, [(box, pairs, id_maps)])
    else:
        held.append((box, pairs, id_maps))
    return id_maps


def zip_wires(diagram: Diagram) -> tuple[frozenset[Wire], tuple[str, ...]]:
    """The wires joining a chain's link child box to the boxes its open ends are wired to, and a
    message per chain whose links through a child box are malformed."""
    wires: set[Wire] = set()
    problems: list[str] = []
    for _, box in sorted(diagram.bang_boxes.items()):
        if not box.links or not box.node_scope <= diagram.nodes.keys():
            continue
        try:
            child = zip_child(diagram, box)
            if child is not None:
                wires |= {Wire(ref, partner) for ref, partner, _ in _zip_ends(diagram, box, child)}
        except BangBoxGrammarError as exc:
            problems.append(str(exc))
    return frozenset(wires), tuple(problems)


def _zip_members(diagram: Diagram, chain: BangBox) -> list[BangBoxId]:
    """``chain``'s link child box, then the boxes its open ends are wired to."""
    child = zip_child(diagram, chain)
    assert child is not None
    return list(dict.fromkeys([child.id, *(b for _, _, b in _zip_ends(diagram, chain, child))]))


def _expand_zipped(diagram: Diagram, chain: BangBox, k: int) -> None:
    """Instantiate ``chain``'s link child box, the boxes its open ends are wired to and every box
    aligned with one of them (closed under further such chains and alignments) at ``k``
    together, copy j of each wired to copy j of the others; boundary link ends first go to
    their own boxes (:func:`_box_boundary_ends`)."""
    members: list[BangBoxId] = []
    chains: list[BangBox] = []
    pending = [chain]
    while pending:
        current = pending.pop()
        if any(c.id == current.id for c in chains):
            continue
        chains.append(current)
        child = zip_child(diagram, current)
        assert child is not None
        _box_boundary_ends(diagram, current, child, current.multiplicity.to_sympy() - 1)
        for member in _zip_members(diagram, current):
            for box_id in aligned_members(diagram, member):
                if box_id not in members:
                    members.append(box_id)
                    other = _zip_chain(diagram, box_id)
                    if other is not None:
                        pending.append(other)
    wires: list[tuple[Wire, BangBoxId, BangBoxId]] = []
    for current in chains:
        child = zip_child(diagram, current)
        assert child is not None
        wires += [(Wire(r, p), child.id, h) for r, p, h in _zip_ends(diagram, current, child)]
    groups = {tuple(aligned_members(diagram, m)) for m in members}
    for group in sorted(groups):
        if len(group) > 1:
            wires += _member_wires(diagram, list(group))
    wires = list({w: (w, a, b) for w, a, b in wires}.values())
    if any(diagram.bang_boxes[m].multiplicity != Mult(k) for m in members):
        raise BangBoxGrammarError(f"boxes {members!r} wired copy to copy differ in count")
    for wire, _, _ in wires:
        diagram.remove_wire(wire.a, wire.b)
    held: _HeldPairs = []
    maps: dict[BangBoxId, list[dict[NodeId, NodeId]]] = {}
    for member in members:
        diagram.set_bang_box_extension(member, align=None)
        box = diagram.bang_boxes[member]
        if _by_copy(diagram, box):
            maps[member] = _instantiate_extended(diagram, box, k, held)
        else:
            maps[member] = _instantiate_node_scope(diagram, box, k)
    for wire, a, b in wires:
        for j in range(k):
            diagram.add_wire(_moved(wire.a, maps[a][j]), _moved(wire.b, maps[b][j]))
    _put_pairs(diagram, held)


def _zip_chain(diagram: Diagram, box_id: BangBoxId) -> BangBox | None:
    """The open chain box whose link child or end box is ``box_id``, or None."""
    for chain in diagram.bang_boxes.values():
        if not chain.links or chain.cyclic:
            continue
        child = zip_child(diagram, chain)
        if child is None:
            continue
        if box_id == child.id or any(b == box_id for _, _, b in _zip_ends(diagram, chain, child)):
            return chain
    return None


# -- public entry points -----------------------------------------------------------------


_MAX_INSTANTIATE_ROUNDS = 10_000


def substitute_index_phases(diagram: Diagram, name: str, value: int | Mult) -> Diagram:
    """``diagram`` with ``name`` replaced by ``value`` in every node phase vector."""

    sub: int | sp.Expr = value if isinstance(value, int) else value.to_sympy()
    working = diagram.copy()
    for node_id, node in sorted(diagram.nodes.items()):
        if node.phase is not None and name in node.phase.free_symbols:
            working.set_phase(node_id, node.phase.substitute({name: sub}))
    return working


def substitute_count(diagram: Diagram, name: str, value: int) -> Diagram:
    """``diagram`` with the count ``name`` replaced by ``value`` in its scalar, box copy
    scalars, node phase vectors and leg dimensions."""
    working = substitute_index_phases(diagram, name, value)
    if name in working.scalar.free_symbols:
        working.set_scalar(working.scalar.substitute({name: value}))
    for box_id, box in sorted(working.bang_boxes.items()):
        if box.copy_scalar is not None and name in box.copy_scalar.free_symbols:
            scalar = _scalar_at(box.copy_scalar, name, value)
            working.set_bang_box_extension(box_id, copy_scalar=scalar)
    for node_id, node in sorted(working.nodes.items()):
        if any(name in p.dim.free_symbols for p in (*node.inputs, *node.outputs)):
            working.set_port_dims(
                node_id,
                [_dim_at(p.dim, name, value) for p in node.inputs],
                [_dim_at(p.dim, name, value) for p in node.outputs],
            )
    return working


def instantiate_symbol(diagram: Diagram, name: str, value: int) -> Diagram:
    """Substitute ``value`` for ``name`` in every live bang box's multiplicity, expanding
    each box whose multiplicity thereby becomes concrete.

    This -- not a single box id -- is Phase 7's unit of instantiation: nesting can
    multiply how many boxes carry one shared, not-yet-supplied count (see the module
    docstring), and instantiating only one of them would leave the others still
    denoting the same free variable at a different value. A compound multiplicity
    (``2*k``, ``k + 1``, ``k1 + k2``) is substituted the same way; one still carrying
    another symbol afterwards keeps its box until that symbol is supplied too. Boxes are
    taken one at a time and the diagram rescanned, so copies a parent's expansion makes
    of a child that also carries ``name`` are reached in turn; then :func:`substitute_count`
    fills ``value`` into the scalar, copy scalars, phases and leg dimensions. Raises
    BangBoxGrammarError if no live box carries this symbol, and BangBoxDomainError if
    ``value`` is not a non-negative int. A general box goes through
    :meth:`~archytaszx.diagram.general.GeneralDiagram.at`.
    """
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise BangBoxDomainError(f"instantiate_symbol requires a non-negative int, got {value!r}")
    if diagram.family is not None:
        return diagram.substitute({name: value})
    working = diagram.copy()
    if not any(name in box.multiplicity.free_symbols for box in working.bang_boxes.values()):
        raise BangBoxGrammarError(f"no live bang box has multiplicity symbol {name!r}")
    for _round in range(_MAX_INSTANTIATE_ROUNDS):
        carrying = [
            box_id
            for box_id, box in sorted(working.bang_boxes.items())
            if name in box.multiplicity.free_symbols
        ]
        targets = [b for b in carrying if not working.bang_boxes[b].is_fed]
        if not targets:
            for box_id in carrying:
                substituted = working.bang_boxes[box_id].multiplicity.substitute({name: value})
                working.set_bang_box_multiplicity(box_id, substituted)
            break
        box_id = targets[0]
        substituted = working.bang_boxes[box_id].multiplicity.substitute({name: value})
        chain = _zip_chain(working, box_id) if substituted.is_concrete else None
        partners = (
            aligned_members(working, box_id)
            if substituted.is_concrete and working.bang_boxes[box_id].is_node_scope
            else []
        )
        for member in [*([] if chain is None else _zip_members(working, chain)), *partners]:
            mult = working.bang_boxes[member].multiplicity.substitute({name: value})
            working.set_bang_box_multiplicity(member, mult)
        working.set_bang_box_multiplicity(box_id, substituted)
        if substituted.is_concrete:
            _instantiate_one(working, box_id, substituted.to_int())
    else:
        raise BangBoxGrammarError(
            f"instantiating {name!r} did not settle within {_MAX_INSTANTIATE_ROUNDS} rounds"
        )
    working = substitute_count(working, name, value)
    if name in working.parameters:
        # Mirrors Diagram.substitute's "entries the mapping names are consumed from
        # parameters" contract: the symbol is now gone from every box, so a lingering
        # binding for it is a pending substitution against nothing.
        working.set_parameters({k: v for k, v in working.parameters.items() if k != name})
    return working


def _predecessor(multiplicity: Mult) -> Mult:
    """``multiplicity`` less one, for an expression whose constant term is at least one."""
    expr = sp.expand(multiplicity.to_sympy())
    constant = expr.as_coeff_Add()[0]
    if not (constant.is_Integer and constant >= 1):
        raise BangBoxDomainError(
            f"cannot peel a copy off multiplicity {multiplicity}: its constant term is not "
            "a positive integer, so it is not known to be at least one"
        )
    return Mult._from_expr(sp.expand(expr - 1))


def _peel_port_scope(diagram: Diagram, box: BangBox) -> None:
    """Split each scoped leg into the box's own leg plus one bare leg after it."""
    count = len(box.port_scope)
    pending = sorted(box.port_scope, key=lambda r: r.sort_key())
    while pending:
        ref = pending.pop(0)
        new_node_id = _grow_port(diagram, ref, 2)
        pending = [
            moved
            for old in pending
            for moved in _remap_grown_port(
                old, ref.node_id, new_node_id, ref.direction, ref.index, 2
            )
        ]
    grown = sorted(diagram.bang_boxes[box.id].port_scope, key=lambda r: r.sort_key())
    if len(grown) != 2 * count:
        raise BangBoxGrammarError(
            f"peeling port-scope box {box.id!r} grew its scope to {len(grown)} legs, "
            f"not {2 * count}"
        )
    diagram.set_bang_box_port_scope(box.id, frozenset(grown[0::2]))


def _peel_node_scope(diagram: Diagram, box: BangBox, first: bool = False) -> dict[NodeId, NodeId]:
    """Add one concrete copy of the scope, after the box's own boundary block (before it with
    ``first``); its node map."""
    scope = box.node_scope
    internal = internal_wires(diagram, scope)

    id_map: dict[NodeId, NodeId] = {}
    for old_id in sorted(scope):
        node = diagram.nodes[old_id]
        id_map[old_id] = diagram.add_node(
            node.generator_type,
            [p.dim for p in node.inputs],
            [p.dim for p in node.outputs],
            phase=node.phase,
        )

    for wire in sorted(internal, key=lambda w: w.sort_key()):
        diagram.add_wire(
            PortRef(id_map[wire.a.node_id], wire.a.direction, wire.a.index),
            PortRef(id_map[wire.b.node_id], wire.b.direction, wire.b.index),
        )

    identity = {old_id: old_id for old_id in scope}
    id_maps = [id_map, identity] if first else [identity, id_map]
    _fan_out(diagram, outside_crossings(diagram, scope), id_maps)
    sorted_crossings = sorted(boundary_refs_in_scope(diagram, scope), key=lambda r: r.sort_key())
    diagram.set_boundary_inputs(
        _splice_box(list(diagram.boundary_inputs), sorted_crossings, id_maps, box)
    )
    diagram.set_boundary_outputs(
        _splice_box(list(diagram.boundary_outputs), sorted_crossings, id_maps, box)
    )

    _copy_subtree(diagram, box.id, id_map, box.parent)
    ancestor = box.parent
    while ancestor is not None:
        outer = diagram.bang_boxes[ancestor]
        if outer.is_node_scope:
            diagram.set_bang_box_node_scope(ancestor, outer.node_scope | frozenset(id_map.values()))
        ancestor = outer.parent
    return id_map


def peels_first(box: BangBox) -> bool:
    """Whether :func:`peel_one` takes the first copy of ``box``: a chain whose every link runs
    from an input ``p`` to an output ``q``."""
    return bool(box.links) and all(
        p.direction is Direction.INPUT and q.direction is Direction.OUTPUT for p, q in box.links
    )


def _peel_zipped(diagram: Diagram, box: BangBox, last: sp.Expr) -> dict[NodeId, NodeId]:
    """:func:`_peel_extended` on an open chain whose links run through its child box: the
    peeled copy's child box is then merged with the boxes the chain's end it now meets was
    wired to (the tail's, or the head's when the chain :func:`peels_first`). Returns the
    copy's node map."""
    child = zip_child(diagram, box)
    assert child is not None
    if box.cyclic:
        raise BangBoxGrammarError(f"cyclic chain {box.id!r} has no peel_one")
    first = peels_first(box)
    _box_boundary_ends(diagram, box, child, last)
    ends = [p for p, _ in box.links] if not first else [q for _, q in box.links]
    holders = [b for ref, _, b in _zip_ends(diagram, box, child) if ref in ends]
    id_map = _peel_extended(diagram, box, last)
    image = frozenset(id_map[n] for n in child.node_scope)
    copy = next(b for b, other in diagram.bang_boxes.items() if other.node_scope == image)
    _merge_zipped(diagram, [*holders, copy] if first else [copy, *holders])
    return id_map


def _peel_extended(
    diagram: Diagram,
    box: BangBox,
    last: sp.Expr,
    force_last: bool = False,
    force_first: bool = False,
) -> dict[NodeId, NodeId]:
    """Peel the last copy (index ``last``) off a chain, indexed or copy-scalar box: the residual
    box's ``p`` ports wired to the copy's ``q`` ports and the copy's ``p`` ports to the tail.
    A chain that :func:`peels_first` loses its first copy instead, unless ``force_last`` (index
    0, the residual reading its index as ``index + 1``): the copy's ``q`` ports wired to the
    head and its ``p`` ports to the residual's ``q``; ``force_first`` peels the first copy of
    any box. Returns the copy's node map."""
    if box.cyclic or box.is_tree:
        raise BangBoxGrammarError(f"cyclic chain or tree box {box.id!r} has no peel_one")
    if box.is_pair:
        raise BangBoxGrammarError(f"pair box {box.id!r} has no peel_one")
    first = force_first or (peels_first(box) and not force_last)
    pairs = _pairs_of(diagram, box.id)
    if pairs and any(_children_of(diagram, p.id) for p in pairs):
        raise BangBoxGrammarError(f"box {box.id!r} with these pair boxes has no peel_one")
    templates = [_detach_pair(diagram, pair) for pair in pairs]
    temps: list[NodeId] = []
    ends = _detach_links(diagram, box, temps)
    before = set(diagram.bang_boxes)
    id_map = _peel_node_scope(diagram, _plain(diagram, box), first)
    new_boxes = sorted(set(diagram.bang_boxes) - before)
    for (p_ref, q_ref), (head, tail) in zip(box.links, ends, strict=True):
        assert head is not None and tail is not None
        if first:
            diagram.add_wire(head, _moved(q_ref, id_map))
            diagram.add_wire(_moved(p_ref, id_map), q_ref)
            diagram.add_wire(p_ref, tail)
        else:
            diagram.add_wire(head, q_ref)
            diagram.add_wire(p_ref, _moved(q_ref, id_map))
            diagram.add_wire(_moved(p_ref, id_map), tail)
    _index_copy(diagram, box, id_map, 0 if first else last, new_boxes)
    shifted = box.copy_scalar
    if first and box.index is not None:
        shifted = _shift_index(diagram, box)
    diagram.set_bang_box_extension(
        box.id,
        links=box.links,
        cyclic=box.cyclic,
        index=box.index,
        copy_scalar=shifted,
    )
    _drop_identities(diagram, temps)
    tracked = _track_ports(templates, id_map)
    for template in templates:
        if first:
            _peel_pairs_first(diagram, box, template, id_map, tracked)
        else:
            _peel_pairs(diagram, box.id, template, id_map, tracked, last)
    return id_map


_TrackedPorts = dict[tuple[str, PortRef], list[PortRef]]
"""Where each port a detached pair box meets, on the residual and on the peeled copy, now is."""


def _track_ports(
    templates: Iterable[_PairTemplate], id_map: Mapping[NodeId, NodeId]
) -> _TrackedPorts:
    """The ports of ``templates`` on the residual and on the copy ``id_map`` gives."""
    tracked: _TrackedPorts = {}
    for template in templates:
        for _, port, _ in template.attached:
            tracked[("residual", port)] = [port]
            tracked[("copy", port)] = [_moved(port, id_map)]
    return tracked


def _regrow_tracked(
    diagram: Diagram,
    tracked: _TrackedPorts,
    id_map: dict[NodeId, NodeId],
    key: tuple[str, PortRef],
    k: int,
) -> None:
    """:func:`_regrow_port` at the tracked port ``key``, ``tracked`` and the copies in
    ``id_map`` moved along."""
    (ref,) = tracked[key]
    new = _regrow_port(diagram, ref, k)
    for other, refs in tracked.items():
        tracked[other] = [
            moved
            for old in refs
            for moved in _remap_grown_port(old, ref.node_id, new, ref.direction, ref.index, k)
        ]
    for old_id, copy_id in id_map.items():
        if copy_id == ref.node_id:
            id_map[old_id] = new


def _peel_pairs(
    diagram: Diagram,
    box_id: BangBoxId,
    template: _PairTemplate,
    id_map: dict[NodeId, NodeId],
    tracked: _TrackedPorts,
    last: sp.Expr,
) -> None:
    """Put a detached pair box back over the residual box ``box_id`` and add, in that box's
    scope, one template copy per residual copy j for the pair (j, peeled copy), its pair index
    read as ``last``: its left ends on a new leg of the residual's left port, its right ends on
    the peeled copy's right port; the peeled copy's left port loses its leg."""
    ports = [a[1] for a in template.attached]
    if len(set(ports)) != len(ports) or any(
        diagram.nodes[tracked[("residual", r)][0].node_id].generator_type.name not in ("Z", "X")
        for r in ports
    ):
        raise BangBoxGrammarError(
            f"pair box {template.box.id!r} meets a port twice or a port of a node other than "
            "a spider; no peel_one"
        )
    for _, port, side in template.attached:
        if side == "left":
            _regrow_tracked(diagram, tracked, id_map, ("residual", port), 2)
            _regrow_tracked(diagram, tracked, id_map, ("copy", port), 0)

    def place(ends: Mapping[PortRef, PortRef]) -> dict[NodeId, NodeId]:
        node_map: dict[NodeId, NodeId] = {}
        for nid, generator, ins, outs, phase in template.nodes:
            node_map[nid] = diagram.add_node(generator, list(ins), list(outs), phase=phase)  # type: ignore[arg-type]
        for a, b in template.internal:
            diagram.add_wire(_moved(a, node_map), _moved(b, node_map))
        for inside, port, _ in template.attached:
            diagram.add_wire(_moved(inside, node_map), ends[port])
        return node_map

    pair_ends = {port: tracked[("residual", port)][0] for _, port, _ in template.attached}
    pair_map = place(pair_ends)
    pair = template.box
    diagram.add_bang_box(
        pair.multiplicity,
        node_scope=frozenset(pair_map.values()),
        parent=pair.parent,
        copy_scalar=pair.copy_scalar,
        pair_of=box_id,
        pair_index=pair.pair_index,
        left_ports=frozenset(pair_ends[p] for _, p, s in template.attached if s == "left"),
        right_ports=frozenset(pair_ends[p] for _, p, s in template.attached if s == "right"),
    )
    _rescope_ancestors(diagram, pair.parent, frozenset(), frozenset(pair_map.values()))
    copy_ends = {
        port: (tracked[("residual", port)][1] if side == "left" else tracked[("copy", port)][0])
        for _, port, side in template.attached
    }
    node_map = place(copy_ends)
    added = frozenset(node_map.values())
    for new_id in sorted(added):
        phase = diagram.nodes[new_id].phase
        if (
            phase is not None
            and pair.pair_index is not None
            and pair.pair_index in phase.free_symbols
        ):
            diagram.set_phase(new_id, phase.substitute({pair.pair_index: last}))
    holder: BangBoxId | None = box_id
    while holder is not None:
        outer = diagram.bang_boxes[holder]
        diagram.set_bang_box_node_scope(holder, outer.node_scope | added)
        holder = outer.parent
    if pair.copy_scalar is not None:
        factor = pair.copy_scalar
        if pair.pair_index is not None:
            factor = _scalar_at(factor, pair.pair_index, last)
        own = diagram.bang_boxes[box_id].copy_scalar
        diagram.set_bang_box_extension(box_id, copy_scalar=factor if own is None else own * factor)


def _peel_pairs_first(
    diagram: Diagram,
    box: BangBox,
    template: _PairTemplate,
    id_map: dict[NodeId, NodeId],
    tracked: _TrackedPorts,
) -> None:
    """Put a detached pair box back over the residual of a first-copy peel of ``box``, its
    index and pair index read one higher, and add, in the residual's scope, one template copy
    per residual copy r for the pair (peeled copy, r + 1) (index read 0, pair index read
    ``index + 1``): its left ends on the peeled copy's left port, its right ends on a new leg
    of the residual's right port; the peeled copy's right port loses its leg."""
    ports = [a[1] for a in template.attached]
    if len(set(ports)) != len(ports) or any(
        diagram.nodes[tracked[("residual", r)][0].node_id].generator_type.name not in ("Z", "X")
        for r in ports
    ):
        raise BangBoxGrammarError(
            f"pair box {template.box.id!r} meets a port twice or a port of a node other than "
            "a spider; no first-copy peel"
        )
    pair = template.box
    name, pname = box.index, pair.pair_index
    reads = [
        x
        for _, _, _, _, phase in template.nodes
        if phase is not None
        for x in (name, pname)
        if x is not None and x in phase.free_symbols  # type: ignore[attr-defined]
    ]
    if pair.copy_scalar is not None:
        reads += [x for x in (name, pname) if x is not None and x in pair.copy_scalar.free_symbols]
    if name is None and reads:
        raise BangBoxGrammarError(
            f"pair box {pair.id!r} reads an index over unindexed box {box.id!r}; no first-copy peel"
        )
    residual = diagram.bang_boxes[box.id]
    sym = None if name is None else _symbol_in(diagram, residual.node_scope, box.copy_scalar, name)
    if name is not None and sym is None:
        sym = sp.Symbol(name, integer=True, nonnegative=True)
    for _, port, side in template.attached:
        if side == "right":
            _regrow_tracked(diagram, tracked, id_map, ("residual", port), 2)
            _regrow_tracked(diagram, tracked, id_map, ("copy", port), 0)

    def place(ends: Mapping[PortRef, PortRef]) -> dict[NodeId, NodeId]:
        node_map: dict[NodeId, NodeId] = {}
        for nid, generator, ins, outs, phase in template.nodes:
            node_map[nid] = diagram.add_node(generator, list(ins), list(outs), phase=phase)  # type: ignore[arg-type]
        for a, b in template.internal:
            diagram.add_wire(_moved(a, node_map), _moved(b, node_map))
        for inside, port, _ in template.attached:
            diagram.add_wire(_moved(inside, node_map), ends[port])
        return node_map

    def symbol(nodes: Iterable[NodeId], key: str) -> sp.Symbol:
        found = _symbol_in(diagram, nodes, pair.copy_scalar, key)
        return found if found is not None else sp.Symbol(key, integer=True, nonnegative=True)

    def read(nodes: Iterable[NodeId], steps: list[tuple[str, sp.Expr | int]]) -> None:
        for node_id in sorted(nodes):
            for key, value in steps:
                phase = diagram.nodes[node_id].phase
                if phase is not None and key in phase.free_symbols:
                    diagram.set_phase(node_id, phase.substitute({key: value}))

    def scalar(steps: list[tuple[str, sp.Expr | int]]) -> Scalar | None:
        factor = pair.copy_scalar
        if factor is None:
            return None
        for key, value in steps:
            factor = _scalar_at(factor, key, value)
        return factor

    pair_ends = {port: tracked[("residual", port)][0] for _, port, _ in template.attached}
    pair_map = place(pair_ends)
    pair_nodes = frozenset(pair_map.values())
    steps: list[tuple[str, sp.Expr | int]] = []
    if pname is not None:
        psym = symbol(pair_nodes, pname)
        steps.append((pname, psym + 1))
    if name is not None:
        assert sym is not None
        steps.append((name, sym + 1))
    read(pair_nodes, steps)
    diagram.add_bang_box(
        pair.multiplicity,
        node_scope=pair_nodes,
        parent=pair.parent,
        copy_scalar=scalar(steps),
        pair_of=box.id,
        pair_index=pname,
        left_ports=frozenset(pair_ends[p] for _, p, s in template.attached if s == "left"),
        right_ports=frozenset(pair_ends[p] for _, p, s in template.attached if s == "right"),
    )
    _rescope_ancestors(diagram, pair.parent, frozenset(), pair_nodes)
    copy_ends = {
        port: (tracked[("copy", port)][0] if side == "left" else tracked[("residual", port)][1])
        for _, port, side in template.attached
    }
    node_map = place(copy_ends)
    added = frozenset(node_map.values())
    steps = []
    if name is not None:
        assert sym is not None
        steps.append((name, 0))
        if pname is not None:
            steps.append((pname, sym + 1))
    read(added, steps)
    holder: BangBoxId | None = box.id
    while holder is not None:
        outer = diagram.bang_boxes[holder]
        diagram.set_bang_box_node_scope(holder, outer.node_scope | added)
        holder = outer.parent
    factor = scalar(steps)
    if factor is not None:
        own = diagram.bang_boxes[box.id].copy_scalar
        diagram.set_bang_box_extension(box.id, copy_scalar=factor if own is None else own * factor)


def _shift_index(diagram: Diagram, box: BangBox, by: sp.Expr | None = None) -> Scalar | None:
    """Read ``box.index`` as ``index + by`` (``by`` one when None) in the scope's phases and in
    the multiplicities and copy scalars of the boxes inside it; ``box``'s copy scalar so read."""
    assert box.index is not None
    step = sp.Integer(1) if by is None else sp.sympify(by)
    name = box.index
    scope = box.node_scope
    sym = _symbol_in(diagram, scope, box.copy_scalar, name)
    if sym is None:
        sym = sp.Symbol(name, integer=True, nonnegative=True)
    for node_id in sorted(scope):
        phase = diagram.nodes[node_id].phase
        if phase is not None and name in phase.free_symbols:
            diagram.set_phase(node_id, phase.substitute({name: sym + step}))
        node = diagram.nodes[node_id]
        dims = [p.dim for p in (*node.inputs, *node.outputs)]
        found = [x for d in dims for x in d.to_sympy().free_symbols if str(x) == name]
        if found:
            shifted = found[0] + step
            diagram.set_port_dims(
                node_id,
                [_dim_at(p.dim, name, shifted) for p in node.inputs],
                [_dim_at(p.dim, name, shifted) for p in node.outputs],
            )
    for child_id, child in sorted(diagram.bang_boxes.items()):
        if child_id == box.id:
            continue
        covered = child.node_scope or frozenset(r.node_id for r in child.port_scope)
        if not covered <= scope:
            continue
        if name in child.multiplicity.free_symbols:
            if not step.is_Integer:
                raise BangBoxGrammarError(
                    f"box {child_id!r} reads index {name!r} in its multiplicity; no offset {step}"
                )
            mult = child.multiplicity.to_sympy().subs(_mult_symbol(name), _mult_symbol(name) + step)
            diagram.set_bang_box_multiplicity(child_id, Mult._from_expr(sp.expand(mult)))
        if child.copy_scalar is not None and name in child.copy_scalar.free_symbols:
            diagram.set_bang_box_extension(
                child_id, copy_scalar=_scalar_at(child.copy_scalar, name, sym + step)
            )
    if box.copy_scalar is None or name not in box.copy_scalar.free_symbols:
        return box.copy_scalar
    return _scalar_at(box.copy_scalar, name, sym + step)


def offset_index(diagram: Diagram, box_id: BangBoxId, by: sp.Expr) -> Diagram:
    """A copy of ``diagram`` whose box ``box_id`` reads its index as ``index + by``."""
    working = diagram.copy()
    box = working.bang_boxes.get(box_id)
    if box is None or box.index is None:
        raise BangBoxGrammarError(f"box {box_id!r} reads no copy index")
    shifted = _shift_index(working, box, by)
    working.set_bang_box_extension(
        box_id, links=box.links, cyclic=box.cyclic, index=box.index, copy_scalar=shifted
    )
    return working


def _symbol_in(
    diagram: Diagram, nodes: Iterable[NodeId], scalar: Scalar | None, name: str
) -> sp.Symbol | None:
    """The sympy symbol named ``name`` in the phases of ``nodes`` or in ``scalar``."""
    for node_id in sorted(nodes):
        phase = diagram.nodes[node_id].phase
        if phase is None or name not in phase.free_symbols:
            continue
        parts = [
            *phase.entries().values(),
            *([phase.stored_rule] if phase.stored_rule is not None else []),
        ]
        for part in parts:
            for sym in part.to_sympy_turns().free_symbols:
                if str(sym) == name:
                    return sym
    if scalar is not None:
        for sym in scalar.to_sympy().free_symbols:
            if str(sym) == name:
                return sym
    return None


def _peel_tree(diagram: Diagram, box: BangBox, last: Mult) -> dict[NodeId, NodeId]:
    """Peel the leaf level off a tree box of depth ``last + 1``: one copy of the scope in a new
    box of multiplicity b^last fed by the tree's b^last leaves, its child ports in the leaf
    run's place, the level read as ``last + 1`` and the position as the new box's index.
    Returns the copy's node map."""
    assert box.tree_parent is not None
    if box.parent is not None or _children_of(diagram, box.id):
        raise BangBoxGrammarError(f"tree box {box.id!r} with a parent or child box has no peel")
    if fed_box(diagram, box.id) is not None:
        raise BangBoxGrammarError(f"tree box {box.id!r} already feeds a box")
    scope = box.node_scope
    if box.index is not None and any(
        (p := diagram.nodes[n].phase) is not None and box.index in p.free_symbols for n in scope
    ):
        raise BangBoxGrammarError(f"tree box {box.id!r} reads its copy index; it has no peel")
    if (
        box.index is not None
        and box.copy_scalar is not None
        and box.index in box.copy_scalar.free_symbols
    ):
        raise BangBoxGrammarError(f"tree box {box.id!r} reads its copy index; it has no peel")
    for inside, _outside in outside_crossings(diagram, scope):
        if inside != box.tree_parent:
            raise BangBoxGrammarError(f"tree box {box.id!r} meets the rest past its parent port")
    if boundary_refs_in_scope(diagram, scope) - {*box.tree, box.tree_parent}:
        raise BangBoxGrammarError(f"tree box {box.id!r} holds boundary slots of its own")
    outputs, before, after = _tree_leaf_block(diagram, box)
    id_map: dict[NodeId, NodeId] = {}
    for old_id in sorted(scope):
        node = diagram.nodes[old_id]
        id_map[old_id] = diagram.add_node(
            node.generator_type,
            [p.dim for p in node.inputs],
            [p.dim for p in node.outputs],
            phase=node.phase,
        )
    for wire in sorted(internal_wires(diagram, scope), key=Wire.sort_key):
        diagram.add_wire(_moved(wire.a, id_map), _moved(wire.b, id_map))
    block = [_moved(p, id_map) for p in box.tree]
    (diagram.set_boundary_outputs if outputs else diagram.set_boundary_inputs)(
        [*before, *block, *after]
    )
    depth = (last + 1).to_sympy()
    fresh: str | None = None
    position_sym: sp.Symbol | None = None
    if box.position is not None:
        position_sym = _symbol_in(diagram, scope, box.copy_scalar, box.position)
        if position_sym is not None:
            taken = existing_names(diagram)
            fresh = _fresh_name(box.position, taken)
    new_sym = None if position_sym is None else sp.Symbol(fresh, **position_sym.assumptions0)
    for new_id in sorted(id_map.values()):
        phase = diagram.nodes[new_id].phase
        if phase is None:
            continue
        subs: dict[str, int | sp.Expr] = {}
        if box.level is not None and box.level in phase.free_symbols:
            subs[box.level] = depth
        if new_sym is not None and box.position is not None and box.position in phase.free_symbols:
            subs[box.position] = new_sym
        if subs:
            diagram.set_phase(new_id, phase.substitute(subs))  # type: ignore[arg-type]
    copy_scalar = box.copy_scalar
    if copy_scalar is not None:
        if box.level is not None:
            copy_scalar = _scalar_at(copy_scalar, box.level, depth)
        if new_sym is not None and box.position is not None:
            copy_scalar = _scalar_at(copy_scalar, box.position, new_sym)
    b = len(box.tree)
    diagram.add_bang_box(
        Mult._from_expr(sp.Integer(b) ** last.to_sympy()),
        node_scope=frozenset(id_map.values()),
        index=fresh,
        copy_scalar=copy_scalar,
        feed=box.id,
        feed_port=_moved(box.tree_parent, id_map),
    )
    return id_map


@dataclass(frozen=True, slots=True)
class PeelResult:
    """The outcome of :func:`peel_one`: the split diagram and the copy it split off.

    ``copy_node_ids`` is empty for a port-scope peel, where the peeled leg grows on the
    box's own node rather than onto a separate copy; ``separable`` records that distinction.
    """

    diagram: Diagram
    copy_node_ids: frozenset[NodeId]
    separable: bool


def peel_one(
    diagram: Diagram, box_id: BangBoxId, *, last: bool = False, first: bool = False
) -> PeelResult:
    """Split one copy off a bang box: multiplicity ``m`` becomes ``m - 1`` beside one bare copy.

    The peeled copy is laid out after the box's own boundary block, so instantiating the
    residual box at ``k`` reproduces exactly what instantiating the original at ``k + 1``
    would: :func:`instantiate_symbol` builds its copies copy-major from the same splice.
    Requires a multiplicity whose constant term is at least one. With ``last``, a chain that
    :func:`peels_first` loses its last copy instead; with ``first``, an indexed or chain box
    loses its first copy.
    """
    working = diagram.copy()
    box = working.bang_boxes.get(box_id)
    if box is None:
        raise BangBoxGrammarError(f"no such bang box: {box_id!r}")
    zipped = box.is_node_scope and bool(box.links) and zip_child(working, box) is not None
    if last and (zipped or box.is_tree or not _by_copy(working, box)):
        raise BangBoxGrammarError(f"box {box_id!r} has no last-copy peel")
    if first and (last or zipped or box.is_tree or not _by_copy(working, box)):
        raise BangBoxGrammarError(f"box {box_id!r} has no first-copy peel")
    if box.is_node_scope and (
        _zip_chain(working, box_id) is not None
        or (box.parent is not None and zip_child(working, working.bang_boxes[box.parent]))
        or (zipped and (box.parent is not None or _pairs_of(working, box_id)))
    ):
        raise BangBoxGrammarError(f"box {box_id!r} with links through a child box has no peel_one")
    if box.is_node_scope and len(aligned_members(working, box_id)) > 1:
        raise BangBoxGrammarError(f"aligned box {box_id!r} has no peel_one")
    predecessor = _predecessor(box.multiplicity)
    before = frozenset(working.nodes)
    made: frozenset[NodeId] | None = None
    if box.is_fed:
        raise BangBoxGrammarError(f"fed box {box_id!r} has no peel_one")
    if box.is_tree:
        made = frozenset(_peel_tree(working, box, predecessor).values())
    elif zipped:
        made = frozenset(_peel_zipped(working, box, predecessor.to_sympy()).values())
    elif _by_copy(working, box):
        made = frozenset(_peel_extended(working, box, predecessor.to_sympy(), last, first).values())
    elif box.is_node_scope:
        made = frozenset(_peel_node_scope(working, box).values())
    else:
        _peel_port_scope(working, box)
    working.set_bang_box_multiplicity(box_id, predecessor)
    separable = box.is_node_scope
    boxed = frozenset(
        n
        for b in working.bang_boxes.values()
        if b.id == box_id or b.pair_of == box_id
        for n in b.node_scope
    )
    copy_node_ids = frozenset(working.nodes) - before - boxed if separable else frozenset()
    if made is not None:
        copy_node_ids &= made
    return PeelResult(working, copy_node_ids, separable)


def peel_aligned(
    diagram: Diagram, box_id: BangBoxId, *, last: bool = False, first: bool = False
) -> PeelResult:
    """Peel copy j off every box of ``box_id``'s alignment group: j the first copy when
    ``first``, or when a chain member :func:`peels_first` and ``last`` is False, else the last;
    the wires between the residual boxes stay aligned and the peeled copies are wired copy to
    copy."""
    working = diagram.copy()
    members = aligned_members(working, box_id)
    if len(members) < 2:
        raise BangBoxGrammarError(f"box {box_id!r} is aligned to no other box")
    boxes = [working.bang_boxes[m] for m in members]
    for box in boxes:
        if box.cyclic or box.is_tree or box.is_pair or box.is_fed or _pairs_of(working, box.id):
            raise BangBoxGrammarError(f"aligned box {box.id!r} has no joint peel")
        if box.links and zip_child(working, box) is not None:
            raise BangBoxGrammarError(f"aligned box {box.id!r} has links through a child box")
        if box.multiplicity != boxes[0].multiplicity:
            raise BangBoxGrammarError(f"aligned boxes {members!r} differ in count")
    chains = [b for b in boxes if b.links]
    forced = first and not last
    first = forced or (not last and bool(chains) and all(peels_first(b) for b in chains))
    predecessor = _predecessor(boxes[0].multiplicity)
    root = members[0]
    wires = _member_wires(working, members)
    for wire, _, _ in wires:
        working.remove_wire(wire.a, wire.b)
    before = frozenset(working.nodes)
    maps: dict[BangBoxId, dict[NodeId, NodeId]] = {}
    for box in boxes:
        working.set_bang_box_extension(box.id, align=None)
        box = working.bang_boxes[box.id]
        if box.is_extended:
            maps[box.id] = _peel_extended(
                working,
                box,
                predecessor.to_sympy(),
                force_last=not first and peels_first(box),
                force_first=first,
            )
        else:
            maps[box.id] = _peel_node_scope(working, box, first)
        working.set_bang_box_multiplicity(box.id, predecessor)
    for wire, a, b in wires:
        working.add_wire(wire.a, wire.b)
        working.add_wire(_moved(wire.a, maps[a]), _moved(wire.b, maps[b]))
    for member in members[1:]:
        working.set_bang_box_extension(member, align=root)
    boxed = frozenset(n for m in members for n in working.bang_boxes[m].node_scope)
    copies = frozenset(working.nodes) - before - boxed
    return PeelResult(working, copies, True)


def split_power(diagram: Diagram, box_id: BangBoxId) -> tuple[Diagram, tuple[BangBoxId, ...]]:
    """A box of multiplicity ``b^(e + 1)`` with index ``v`` split into ``b`` boxes of
    multiplicity ``b^e``, box c reading ``v`` as ``v_c + c b^e`` (``v_0 = v``), each with a
    copy of the scope and the boxes below it; the boxes in order."""
    working = diagram.copy()
    box = working.bang_boxes.get(box_id)
    if box is None:
        raise BangBoxGrammarError(f"no such bang box: {box_id!r}")
    expr = sp.powsimp(sp.expand(box.multiplicity.to_sympy()), force=True)
    if not (expr.is_Pow and expr.base.is_Integer and int(expr.base) >= 2):
        raise BangBoxGrammarError(f"box {box_id!r} has no power multiplicity")
    constant = sp.expand(expr.exp).as_coeff_Add()[0]
    if not (constant.is_Integer and constant >= 1):
        raise BangBoxGrammarError(f"box {box_id!r}: the exponent is not known to be at least 1")
    if (
        not box.is_node_scope
        or box.links
        or box.copy_scalar is not None
        or box.align is not None
        or box.is_tree
        or box.is_fed
        or box.is_pair
        or _pairs_of(working, box_id)
        or any(b.align == box_id or b.feed == box_id for b in working.bang_boxes.values())
    ):
        raise BangBoxGrammarError(f"box {box_id!r} is not a plain node-scope box")
    below = _descendants_of(working, box_id)
    if box.index is not None and any(box.index in b.multiplicity.free_symbols for b in below):
        raise BangBoxGrammarError(f"a box below {box_id!r} reads its index in its multiplicity")
    base = int(expr.base)
    half = Mult._from_expr(sp.expand(expr.base ** (expr.exp - 1)))
    sym = None
    if box.index is not None:
        sym = _symbol_in(working, box.node_scope, None, box.index)
    taken = existing_names(working)
    made: list[BangBoxId] = []
    for c in range(base - 1, 0, -1):
        before = set(working.bang_boxes)
        plain = working.bang_boxes[box_id]
        id_map = _peel_node_scope(working, plain, False)
        copy = frozenset(id_map.values())
        fresh = None
        if box.index is not None:
            fresh = _fresh_name(box.index, taken)
            taken.add(fresh)
            if sym is not None:
                image = sp.Symbol(fresh, **sym.assumptions0) + c * half.to_sympy()
                for node_id in sorted(copy):
                    phase = working.nodes[node_id].phase
                    if phase is not None and box.index in phase.free_symbols:
                        working.set_phase(node_id, phase.substitute({box.index: image}))
        new_id = working.add_bang_box(half, node_scope=copy, parent=box.parent, index=fresh)
        for child in sorted(set(working.bang_boxes) - before - {new_id}):
            if working.bang_boxes[child].parent == box.parent:
                working.set_bang_box_extension(child, parent=new_id)
        made.append(new_id)
    working.set_bang_box_multiplicity(box_id, half)
    return working, (box_id, *reversed(made))


def index_owners(diagram: Diagram, name: str) -> tuple[BangBoxId, ...]:
    """The boxes whose multiplicity carries ``name``, by id; with more than one, the pair boxes
    of another such box are left out."""
    owners = [
        b for b, box in sorted(diagram.bang_boxes.items()) if name in box.multiplicity.free_symbols
    ]
    if len(owners) < 2:
        return tuple(owners)
    return tuple(b for b in owners if diagram.bang_boxes[b].pair_of not in owners)


def peel_owners(
    diagram: Diagram,
    name: str,
    *,
    last: frozenset[BangBoxId] = frozenset(),
    partial: bool = False,
    first: frozenset[BangBoxId] = frozenset(),
) -> PeelResult:
    """:func:`peel_one` on every box of :func:`index_owners` in id order, the copies joined,
    the boxes of ``last`` peeling their last copy and those of ``first`` their first copy
    (``peel_one(first=True)``); with ``partial``, only the boxes whose
    multiplicity has a positive constant term; raises when there is none or one of them lies
    inside another."""
    owners = index_owners(diagram, name)
    if partial:
        owners = tuple(
            b
            for b in owners
            if (
                c := sp.expand(diagram.bang_boxes[b].multiplicity.to_sympy()).as_coeff_Add()[0]
            ).is_Integer
            and c >= 1
        )
    if not owners:
        raise BangBoxGrammarError(f"no live bang box has multiplicity symbol {name!r}")
    if len(owners) == 1:
        return peel_one(diagram, owners[0], last=owners[0] in last, first=owners[0] in first)
    for box_id in owners:
        above = diagram.bang_boxes[box_id].parent
        while above is not None:
            if above in owners:
                raise BangBoxGrammarError(
                    f"box {box_id!r} lies inside box {above!r}; no joint peel"
                )
            above = diagram.bang_boxes[above].parent
    working, copies, separable = diagram, frozenset[NodeId](), True
    done: set[BangBoxId] = set()
    for box_id in owners:
        if box_id in done:
            continue
        group = aligned_members(working, box_id) if working.bang_boxes[box_id].is_node_scope else []
        if len(group) > 1 and set(group) <= set(owners):
            done |= set(group)
            if set(group) & first and not set(group) <= first:
                raise BangBoxGrammarError(f"aligned box {box_id!r} has no first-copy peel")
            result = peel_aligned(
                working, box_id, last=bool(set(group) & last), first=set(group) <= first
            )
            working, copies = result.diagram, _joined_copies(working, copies, result)
            continue
        result = peel_one(working, box_id, last=box_id in last, first=box_id in first)
        working, copies = result.diagram, _joined_copies(working, copies, result)
        separable = separable and result.separable
    return PeelResult(working, copies & frozenset(working.nodes), separable)


def _joined_copies(
    before: Diagram, copies: frozenset[NodeId], result: PeelResult
) -> frozenset[NodeId]:
    """The nodes of ``copies`` and of the copy ``result`` peeled off ``before``; the new nodes in
    no box stand for those of ``copies`` that the peel replaced."""
    after = result.diagram
    kept = copies & frozenset(after.nodes)
    if kept != copies:
        boxed = {n for box in after.bang_boxes.values() for n in box.node_scope}
        kept |= frozenset(after.nodes) - frozenset(before.nodes) - boxed
    return kept | result.copy_node_ids


def expand_concrete_boxes(diagram: Diagram) -> Diagram:
    """Expand every bang box whose multiplicity is already a concrete number.

    Boxes are taken one at a time and the diagram rescanned, so a box a parent's expansion
    copies is reached in turn. Returns a new Diagram; one with general boxes, whose counts are
    symbols, unchanged.
    """
    working = diagram.copy()
    if working.family is not None:
        return working
    for _round in range(_MAX_INSTANTIATE_ROUNDS):
        targets = [
            box_id
            for box_id, box in sorted(working.bang_boxes.items())
            if box.multiplicity.is_concrete and not box.is_pair and not box.is_fed
        ]
        if not targets:
            return working
        box_id = targets[0]
        _instantiate_one(working, box_id, working.bang_boxes[box_id].multiplicity.to_int())
    raise BangBoxGrammarError(
        f"expanding concrete bang boxes did not settle within {_MAX_INSTANTIATE_ROUNDS} rounds"
    )


def scope_is_closed(diagram: Diagram, node_scope: frozenset[NodeId]) -> bool:
    """Whether ``node_scope`` meets the rest of the diagram at no wire and no boundary slot."""
    for wire in diagram.wires:
        if (wire.a.node_id in node_scope) != (wire.b.node_id in node_scope):
            return False
    return not any(
        ref.node_id in node_scope for ref in (*diagram.boundary_inputs, *diagram.boundary_outputs)
    )


def kill(diagram: Diagram, box_id: BangBoxId) -> Diagram:
    """Instantiate one box at multiplicity 0: its scope (and, for a node-scope box, every
    nested child) vanishes entirely. Returns a new Diagram."""
    working = diagram.copy()
    box = working.bang_boxes.get(box_id)
    if box is None:
        raise BangBoxGrammarError(f"no such bang box: {box_id!r}")
    _kill_one(working, box)
    return working


def copy_box(diagram: Diagram, box_id: BangBoxId) -> tuple[Diagram, BangBoxId]:
    """Structurally duplicate a node-scope bang box: a fresh, independent copy of its
    scope and internal wiring, under a fresh multiplicity symbol never unified with the
    original's.

    Node-scope only -- a port-scope box has no subgraph to duplicate independently of
    the single node it grows (see the module docstring); calling this on a port-scope
    box raises BangBoxGrammarError. Boundary crossings of the duplicated scope are left
    dangling on fresh diagram boundary slots appended to the appropriate list; each wire
    to an outside node fans out to one outside leg per copy.
    """
    working = diagram.copy()
    box = working.bang_boxes.get(box_id)
    if box is None:
        raise BangBoxGrammarError(f"no such bang box: {box_id!r}")
    if not box.is_node_scope:
        raise BangBoxGrammarError("copy_box only supports a node-scope bang box")
    if _by_copy(working, box):
        raise BangBoxGrammarError(f"copy_box does not support chain or indexed box {box_id!r}")
    if len(aligned_members(working, box_id)) > 1:
        raise BangBoxGrammarError(f"copy_box does not support aligned box {box_id!r}")
    id_map: dict[NodeId, NodeId] = {}
    for old_id in sorted(box.node_scope):
        node = working.nodes[old_id]
        new_id = working.add_node(
            node.generator_type,
            [p.dim for p in node.inputs],
            [p.dim for p in node.outputs],
            phase=node.phase,
        )
        id_map[old_id] = new_id

    for wire in sorted(internal_wires(working, box.node_scope), key=lambda w: w.sort_key()):
        working.add_wire(
            PortRef(id_map[wire.a.node_id], wire.a.direction, wire.a.index),
            PortRef(id_map[wire.b.node_id], wire.b.direction, wire.b.index),
        )
    identity = {old_id: old_id for old_id in box.node_scope}
    _fan_out(working, outside_crossings(working, box.node_scope), [identity, id_map])

    scope_boundary_refs = boundary_refs_in_scope(working, box.node_scope)
    for old_ref in sorted(scope_boundary_refs, key=lambda r: r.sort_key()):
        new_ref = PortRef(id_map[old_ref.node_id], old_ref.direction, old_ref.index)
        if old_ref.direction is Direction.INPUT:
            working.set_boundary_inputs([*working.boundary_inputs, new_ref])
        else:
            working.set_boundary_outputs([*working.boundary_outputs, new_ref])

    avoid = existing_names(working)
    stem = box.multiplicity.bare_symbol_name() if box.multiplicity.is_bare_symbol else "n"
    fresh_symbol = Mult.symbol(_fresh_name(stem, avoid))
    new_box_id = working.add_bang_box(
        fresh_symbol, node_scope=frozenset(id_map.values()), parent=None
    )
    return working, new_box_id


def _fresh_name(stem: str, avoid: set[str]) -> str:
    name = stem
    suffix = 0
    while name in avoid:
        suffix += 1
        name = f"{stem}{suffix}"
    return name


def merge(
    diagram: Diagram, box_id_1: BangBoxId, box_id_2: BangBoxId, *, assume_equal: bool = False
) -> Diagram:
    """Merge two sibling, disjoint-scope node-scope bang boxes into one.

    Requires ``box_id_1`` and ``box_id_2`` to share a ``parent`` and have disjoint
    ``node_scope``\\ s (a non-disjoint, non-nested pair is already malformed --
    :mod:`archytaszx.diagram.validate`'s job to catch, never this function's to repair).
    Their multiplicities must be the identical symbol, or ``assume_equal=True`` must be
    passed to proceed anyway, asserting the two counts equal -- never inferred silently.
    The result's node_scope is the union; any wire that crossed from one into the
    other's scope is now interior and reclassified as an ordinary internal wire
    automatically, since crossing/internal status is derived from the current scope,
    never cached (see :func:`crossing_wires`/:func:`internal_wires`).
    """
    working = diagram.copy()
    box_1 = working.bang_boxes.get(box_id_1)
    box_2 = working.bang_boxes.get(box_id_2)
    if box_1 is None or box_2 is None:
        raise BangBoxGrammarError(f"no such bang box(es): {box_id_1!r}, {box_id_2!r}")
    if not box_1.is_node_scope or not box_2.is_node_scope:
        raise BangBoxGrammarError("merge only supports node-scope bang boxes")
    if _by_copy(working, box_1) or _by_copy(working, box_2):
        raise BangBoxGrammarError(
            f"merge does not support chain or indexed boxes ({box_id_1!r}, {box_id_2!r})"
        )
    if any(len(aligned_members(working, b)) > 1 for b in (box_id_1, box_id_2)):
        raise BangBoxGrammarError(
            f"merge does not support aligned boxes ({box_id_1!r}, {box_id_2!r})"
        )
    if box_1.parent != box_2.parent:
        raise BangBoxGrammarError(
            f"merge requires sibling boxes (same parent); {box_id_1!r} has parent "
            f"{box_1.parent!r}, {box_id_2!r} has parent {box_2.parent!r}"
        )
    if box_1.node_scope & box_2.node_scope:
        raise BangBoxGrammarError(
            f"merge requires disjoint scopes; {box_id_1!r} and {box_id_2!r} share node(s) "
            f"{sorted(box_1.node_scope & box_2.node_scope)!r}"
        )
    if box_1.multiplicity != box_2.multiplicity and not assume_equal:
        raise BangBoxGrammarError(
            f"merge requires identical multiplicities ({box_1.multiplicity!r} != "
            f"{box_2.multiplicity!r}); pass assume_equal=True to merge anyway, asserting "
            "the two counts equal"
        )
    children = [
        child_id
        for child_id, child in sorted(working.bang_boxes.items())
        if child.parent in (box_id_1, box_id_2)
    ]
    working.remove_bang_box(box_id_1)
    working.remove_bang_box(box_id_2)
    new_id = working.add_bang_box(
        box_1.multiplicity,
        node_scope=box_1.node_scope | box_2.node_scope,
        parent=box_1.parent,
        sheets=box_1.sheets and box_2.sheets,
    )
    for child_id in children:
        working.set_bang_box_extension(child_id, parent=new_id)
    return working
