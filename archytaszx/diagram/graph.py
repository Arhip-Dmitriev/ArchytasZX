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

"""Core graph data model: Port, Node, and Diagram, with deep copy and controlled mutation.

A :class:`Diagram` is an open graph: :class:`Node` objects joined by :class:`Wire`\\ s, two
ordered boundary lists of unwired ports, an exact
:class:`~archytaszx.algebra.scalar.Scalar` accumulator, and a parameter environment. Dimension
lives on each :class:`Port` individually -- there is no global or per-diagram dimension
field here, per the spec invariant that dimension is stored per port.

What this representation cannot express: a bare identity wire running from a boundary input
straight to a boundary output, every boundary entry being a :class:`PortRef` into some
node. Out of scope until an explicit identity generator is registered or the Phase 18
parser must round-trip a bare wire.

Validation ownership. Construction and mutation here are permissive: methods check only
properties of the data structure itself (an index is a non-negative int, a wire cannot join
a port to itself, you cannot mutate a node that does not exist). Cross-cutting
well-formedness -- dimension agreement, double-wired ports, boundary/wire conflicts,
out-of-range indices, generator policy, the parameter environment -- is entirely
:mod:`archytaszx.diagram.validate`'s responsibility, so its report carries every problem in one
pass.

Node removal. :meth:`Diagram.remove_node` cascades to every incident wire and boundary
entry, the one invariant enforced eagerly. Removal always succeeds and always leaves the
diagram referentially consistent, though not necessarily *valid*: the boundary may now have
a different arity than a caller expected.

Parameter environment. :attr:`Diagram.parameters` maps a symbol name to the concrete value
a user supplied for it, empty when the input was genuinely symbolic. It records pending
substitutions: several names with different values coexist, ports still carry their own
dimension expression, :meth:`Diagram.copy` carries it across, and :meth:`Diagram.substitute`
consumes exactly the entries its mapping names.

Symbol substitution. :meth:`Diagram.substitute` is node-id-preserving: identical
:class:`NodeId`\\ s, wire set, boundary lists, and ``_next_id``, with only each port's
``Dim``, each node's ``PhaseVector``, the diagram's ``Scalar`` and the environment changed.
Rebuilding through :meth:`add_node` could not express this -- that allocates fresh ids, and
every wire and boundary ref addresses a node by id. Like every method here it validates
nothing and never mutates the receiver.

Diagram equality. :class:`Diagram` defines no ``__eq__``. Diagram equality -- "do these
denote the same map, possibly after rewriting" -- is Phase 13's normal form, checked by
Phase 4's oracle. :class:`PortRef`, :class:`Port`, :class:`Wire`, and
:class:`~archytaszx.diagram.generators.GeneratorType` are value objects and stay value-equal and
hashable, being looked up and de-duplicated by value throughout.
"""

from __future__ import annotations

import enum
from collections.abc import Collection, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import TYPE_CHECKING, NewType, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim, DimensionError, DimSubstituteValue, DimSymbolKey
from archytaszx.algebra.phase import (
    Phase,
    PhaseRealError,
    PhaseSubstituteValue,
    PhaseSymbolKey,
    PhaseVector,
)
from archytaszx.algebra.scalar import Scalar, ScalarSubstituteValue, ScalarSymbolKey
from archytaszx.diagram.generators import GeneratorType

if TYPE_CHECKING:
    # Typing only, to break the import cycle: bangbox.py imports Diagram from here.
    from archytaszx.diagram.bangbox import BangBox
    from archytaszx.diagram.general import Family


class GraphError(Exception):
    """Base class for all errors raised by this module."""


class GraphDomainError(GraphError):
    """A value or operation is outside the mathematical domain this module accepts.

    Raised for a negative port index and for a wire that would connect a port to
    itself.
    """


class GraphGrammarError(GraphError):
    """A request is malformed: wrong type, or a reference to something absent.

    Raised for non-Port/non-PhaseVector arguments, and for operating on a node id or
    wire that the diagram does not currently hold.
    """


class GeneralBoxError(Exception):
    """A diagram with general boxes given to code that does not support them."""


class Direction(enum.Enum):
    """Which ordered leg list of a node a :class:`PortRef` or :class:`Port` belongs to."""

    INPUT = "input"
    OUTPUT = "output"


NodeId = NewType("NodeId", int)
"""An opaque node identifier, allocated by :meth:`Diagram.add_node`.

A distinct type over bare ``int`` so that a node id is never accidentally used where a
port index or a leg count is expected, and vice versa.
"""

BangBoxId = NewType("BangBoxId", int)
"""An opaque bang-box identifier, allocated by :meth:`Diagram.add_bang_box` (Phase 7),
from its own counter -- never compared against a :class:`NodeId`."""


@dataclass(frozen=True, slots=True)
class PortRef:
    """An address for one port: which node, which side, and which position in that side's list."""

    node_id: NodeId
    direction: Direction
    index: int
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        """Validate that ``direction`` is a Direction and ``index`` a non-negative int, then
        store the hash."""
        direction, index = self.direction, self.index
        if direction.__class__ is not Direction and not isinstance(direction, Direction):
            raise GraphGrammarError(f"PortRef direction must be a Direction, got {direction!r}")
        if index.__class__ is not int and (isinstance(index, bool) or not isinstance(index, int)):
            raise GraphGrammarError(f"PortRef index must be an int, got {index!r}")
        if index < 0:
            raise GraphDomainError(f"PortRef index must be >= 0, got {index}")
        object.__setattr__(
            self, "_hash", hash((self.node_id, direction is Direction.OUTPUT, index))
        )

    def __hash__(self) -> int:
        """The stored hash of ``(node_id, direction is OUTPUT, index)``, agreeing with the
        field equality."""
        return self._hash

    def __repr__(self) -> str:
        return (
            f"PortRef(node_id={self.node_id!r}, direction={self.direction.value}, "
            f"index={self.index})"
        )

    def sort_key(self) -> tuple[int, str, int]:
        """A canonical, hash-independent ordering key: ``(node_id, direction, index)``.

        :class:`PortRef`'s own ``__hash__`` folds in :class:`Direction`, an ``enum.Enum``
        hashed by member name and so ``PYTHONHASHSEED``-dependent. Any caller that iterates
        a set of ``PortRef`` (or of :class:`Wire`) and lets that order reach a returned
        value, a certificate field, or an exception message would produce a result varying
        by process. This key uses ``direction.value``, not the enum member, so it contains
        no seed-dependent hash anywhere in its comparison path. Pinned end to end by
        ``tests/test_engine.py::TestCrossProcessDeterminism``.
        """
        return (int(self.node_id), self.direction.value, self.index)


@dataclass(frozen=True, slots=True)
class Port:
    """A single port, carrying its own dimension. See the module docstring for why."""

    dim: Dim

    def __post_init__(self) -> None:
        """Validate that ``dim`` is a Dim."""
        if not isinstance(self.dim, Dim):
            raise GraphGrammarError(f"Port dim must be a Dim, got {self.dim!r}")


@dataclass(frozen=True, slots=True, eq=False)
class Wire:
    """An unordered pair of ports: ``Wire(a, b) == Wire(b, a)``.

    A self-loop through two *distinct* ports of the same node is legal ZX and is not
    rejected here; only a wire naming the exact same port twice is malformed, since it
    cannot be given any meaning as a connection between two things.
    """

    a: PortRef
    b: PortRef
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        """Reject a wire that names the same port at both ends, then store the hash."""
        if self.a == self.b:
            raise GraphDomainError(f"a wire cannot connect port {self.a} to itself")
        ha, hb = hash(self.a), hash(self.b)
        object.__setattr__(self, "_hash", hash((ha, hb) if ha <= hb else (hb, ha)))

    def endpoints(self) -> frozenset[PortRef]:
        """The two ports this wire joins, as an unordered pair."""
        return frozenset((self.a, self.b))

    def __eq__(self, other: object) -> bool:
        """Equal iff the same two ports, regardless of stored order."""
        if not isinstance(other, Wire):
            return NotImplemented
        a, b = self.a, self.b
        return (a == other.a and b == other.b) or (a == other.b and b == other.a)

    def __hash__(self) -> int:
        """The stored order-independent hash, agreeing with __eq__."""
        return self._hash

    def __getstate__(self) -> list[PortRef]:
        """The two endpoints."""
        return [self.a, self.b]

    def __setstate__(self, state: Sequence[PortRef]) -> None:
        """Restore the two endpoints from ``state`` and recompute the hash."""
        object.__setattr__(self, "a", state[0])
        object.__setattr__(self, "b", state[1])
        ha, hb = hash(self.a), hash(self.b)
        object.__setattr__(self, "_hash", hash((ha, hb) if ha <= hb else (hb, ha)))

    def __repr__(self) -> str:
        return f"Wire({self.a!r}, {self.b!r})"

    def sort_key(self) -> tuple[tuple[int, str, int], tuple[int, str, int]]:
        """A canonical, hash-independent ordering key: the sorted pair of endpoint keys.

        See :meth:`PortRef.sort_key` for why this is needed. ``Wire`` is unordered, so
        this key must not depend on which endpoint is stored as ``a`` versus ``b``: it is
        the smaller of ``(a, b)`` and ``(b, a)``, so two equal wires always produce the
        identical key.
        """
        a_key = self.a.sort_key()
        b_key = self.b.sort_key()
        return (a_key, b_key) if a_key <= b_key else (b_key, a_key)


WireKey = tuple[tuple[int, str, int], tuple[int, str, int]]


class _WireKeys(dict[Wire, WireKey]):
    """:meth:`Wire.sort_key` per wire, computed on a miss."""

    def __missing__(self, wire: Wire) -> WireKey:
        key = self[wire] = wire.sort_key()
        return key


WIRE_KEYS = _WireKeys()
""":meth:`Wire.sort_key` of every wire seen, by wire."""

_WIRE_KEYS_LIMIT = 1 << 18
"""The most entries :data:`WIRE_KEYS` holds before it is emptied."""


@dataclass(frozen=True, slots=True)
class Node:
    """One diagram node: a generator type, ordered input/output ports, and a phase slot.

    Immutable: :meth:`Diagram.set_phase` builds a replacement ``Node`` via
    :meth:`with_phase` rather than mutating one in place, so a ``Node`` handed out by a
    read-only view is never corrupted by a later mutation elsewhere.
    """

    id: NodeId
    generator_type: GeneratorType
    inputs: tuple[Port, ...]
    outputs: tuple[Port, ...]
    phase: PhaseVector | None = None

    def __post_init__(self) -> None:
        """Validate field types: GeneratorType, tuples of Port, and an optional PhaseVector."""
        if not isinstance(self.generator_type, GeneratorType):
            raise GraphGrammarError(
                f"Node generator_type must be a GeneratorType, got {self.generator_type!r}"
            )
        if not isinstance(self.inputs, tuple) or not isinstance(self.outputs, tuple):
            raise GraphGrammarError("Node inputs and outputs must be tuples of Port")
        for port in (*self.inputs, *self.outputs):
            if not isinstance(port, Port):
                raise GraphGrammarError(f"Node ports must be Port instances, got {port!r}")
        if self.phase is not None and not isinstance(self.phase, PhaseVector):
            raise GraphGrammarError(f"Node phase must be a PhaseVector or None, got {self.phase!r}")

    @property
    def num_inputs(self) -> int:
        """The number of input ports."""
        return len(self.inputs)

    @property
    def num_outputs(self) -> int:
        """The number of output ports."""
        return len(self.outputs)

    def legs(self, direction: Direction) -> tuple[Port, ...]:
        """The ordered port tuple for the given direction."""
        if not isinstance(direction, Direction):
            raise GraphGrammarError(f"legs() requires a Direction, got {direction!r}")
        return self.inputs if direction is Direction.INPUT else self.outputs

    def with_phase(self, phase: PhaseVector | None) -> Node:
        """Return a new Node identical to this one but with its phase slot replaced."""
        return Node(
            id=self.id,
            generator_type=self.generator_type,
            inputs=self.inputs,
            outputs=self.outputs,
            phase=phase,
        )


def _substituted(node: Node, mapping: Mapping[PhaseSymbolKey, PhaseSubstituteValue]) -> PhaseVector:
    """The node's phase after ``mapping``, a non-real error prefixed with the node."""
    assert node.phase is not None
    try:
        return node.phase.substitute(mapping)
    except PhaseRealError as exc:
        raise PhaseRealError(f"node n{node.id}: {exc}") from exc


class Numeral(int):
    """The value of a parameter the text writes as a number, not as the value of a name."""


class Diagram:
    """An open ZX diagram: nodes, wires, ordered boundaries, and an exact scalar factor.

    All state is private. Callers observe it only through read-only views (tuples,
    ``MappingProxyType``) exposed as properties, and mutate it only through the
    explicit methods below -- never by reaching into a container a getter returned.
    See the module docstring for what construction does and does not validate, for the
    node-removal cascade, and for why this class has no ``__eq__``.
    """

    __slots__ = (
        "_bang_boxes",
        "_boundary_inputs",
        "_boundary_outputs",
        "_divisors",
        "_next_bang_box_id",
        "_next_id",
        "_nodes",
        "_parameters",
        "_roles",
        "_scalar",
        "_source",
        "_wires",
        "_wires_order",
        "_wires_view",
    )

    def __init__(self) -> None:
        """Build an empty diagram: no nodes, no wires, empty boundaries, scalar 1, no
        parameters, no bang boxes."""
        self._nodes: dict[NodeId, Node] = {}
        self._wires: set[Wire] = set()
        self._wires_view: frozenset[Wire] | None = None
        self._wires_order: tuple[Wire, ...] | None = None
        self._boundary_inputs: list[PortRef] = []
        self._boundary_outputs: list[PortRef] = []
        self._scalar: Scalar = Scalar.one()
        self._parameters: dict[str, int] = {}
        self._next_id: int = 0
        self._bang_boxes: dict[BangBoxId, BangBox] = {}
        self._next_bang_box_id: int = 0
        self._source: str | None = None
        self._roles: frozenset[tuple[str, str]] = frozenset()
        self._divisors: tuple[tuple[str, sp.Expr, tuple[tuple[sp.Symbol, sp.Expr], ...]], ...] = ()

    # -- read-only views -----------------------------------------------------------

    @property
    def nodes(self) -> MappingProxyType[NodeId, Node]:
        """A read-only view of every node, keyed by id. Node values are themselves immutable."""
        return MappingProxyType(self._nodes)

    @property
    def wires(self) -> frozenset[Wire]:
        """A read-only snapshot of every wire, kept until the wire set next changes."""
        view = self._wires_view
        if view is None:
            view = self._wires_view = frozenset(self._wires)
        return view

    def sorted_wires(self) -> tuple[Wire, ...]:
        """Every wire in :meth:`Wire.sort_key` order, kept until the wire set next changes."""
        order = getattr(self, "_wires_order", None)
        if order is None:
            if len(WIRE_KEYS) > _WIRE_KEYS_LIMIT:
                WIRE_KEYS.clear()
            order = self._wires_order = tuple(sorted(self._wires, key=WIRE_KEYS.__getitem__))
        return order

    def __getstate__(self) -> tuple[None, dict[str, object]]:
        """The set slots without the sorted-wire cache, the source text and empty divisors."""
        return None, {
            name: getattr(self, name)
            for name in Diagram.__slots__
            if name not in ("_wires_order", "_source") and hasattr(self, name)
            if name != "_divisors" or self.divisors
            if name != "_roles" or self.written_roles
        }

    @property
    def boundary_inputs(self) -> tuple[PortRef, ...]:
        """A read-only, ordered snapshot of the boundary-input port references."""
        return tuple(self._boundary_inputs)

    @property
    def boundary_outputs(self) -> tuple[PortRef, ...]:
        """A read-only, ordered snapshot of the boundary-output port references."""
        return tuple(self._boundary_outputs)

    @property
    def scalar(self) -> Scalar:
        """The exact scalar accumulator (Scalar is itself immutable)."""
        return self._scalar

    @property
    def parameters(self) -> MappingProxyType[str, int]:
        """A read-only view of the parameter environment: symbol name -> supplied value.

        Empty when the input was genuinely symbolic. See the module docstring.
        """
        return MappingProxyType(self._parameters)

    @property
    def bang_boxes(self) -> MappingProxyType[BangBoxId, BangBox]:
        """A read-only view of every bang box, keyed by id (Phase 7). ``BangBox`` values
        are themselves immutable."""
        return MappingProxyType(self._bang_boxes)

    @property
    def family(self) -> Family | None:
        """The general form of a :class:`~archytaszx.diagram.general.GeneralDiagram`, whose
        nodes, wires and bang boxes cannot be read; None on every other diagram."""
        return None

    @property
    def carrier(self) -> Diagram:
        """A plain diagram with the free symbols of this one: itself, unless it has general
        boxes."""
        return self

    @property
    def source(self) -> str | None:
        """The DSL text this diagram, or the one it was copied from, was read from; a later
        change of the diagram leaves it as it was."""
        return getattr(self, "_source", None)

    def set_source(self, text: str | None) -> None:
        """Record the DSL text this diagram was read from."""
        self._source = text

    @property
    def divisors(self) -> tuple[tuple[str, sp.Expr, tuple[tuple[sp.Symbol, sp.Expr], ...]], ...]:
        """The divisors of the text this diagram was read from that it no longer shows, each as its
        place (scalar, phase or weight), the power and the sizes of its index symbols; a change of
        the diagram leaves them as they were."""
        return getattr(self, "_divisors", ())

    def set_divisors(
        self, found: Iterable[tuple[str, sp.Expr, tuple[tuple[sp.Symbol, sp.Expr], ...]]]
    ) -> None:
        """Record the cancelled divisors of the text this diagram was read from."""
        self._divisors = tuple(found)

    @property
    def written_roles(self) -> frozenset[tuple[str, str]]:
        """The names of the text this diagram was read from that it declares or reads in a value,
        each with its role; a substitution drops those of the names it replaces."""
        return getattr(self, "_roles", frozenset())

    def roles_without(self, names: Collection[str]) -> frozenset[tuple[str, str]]:
        """:attr:`written_roles` without those of ``names``."""
        return frozenset(r for r in self.written_roles if r[0] not in names)

    def set_written_roles(self, roles: Iterable[tuple[str, str]]) -> None:
        """Record the names of the text this diagram was read from."""
        self._roles = frozenset(roles)

    def is_pure(self) -> bool:
        """True iff no node is of a generator without pure denotation (the discard G)."""
        from archytaszx.diagram.generators import MIXED_ONLY

        return not any(n.generator_type.name in MIXED_ONLY for n in self._nodes.values())

    def discards(self) -> tuple[NodeId, ...]:
        """The discard (G) nodes, by ascending id."""
        return tuple(sorted(i for i, n in self._nodes.items() if n.generator_type.name == "G"))

    def __iter__(self) -> Iterator[NodeId]:
        """Iterate over node ids, mirroring dict-like iteration over the node keys."""
        return iter(self._nodes)

    # -- node mutation --------------------------------------------------------------

    def add_node(
        self,
        generator_type: GeneratorType,
        input_dims: Sequence[Dim],
        output_dims: Sequence[Dim],
        phase: PhaseVector | None = None,
    ) -> NodeId:
        """Allocate a fresh NodeId and add a node with the given ports and phase.

        Does not check the generator type's leg policy, dimension policy, or phase
        schema -- that conformance check is :mod:`archytaszx.diagram.validate`'s job, so
        that a caller assembling a diagram step by step is never blocked mid-
        construction (e.g. before a phase is attached).
        """
        node_id = NodeId(self._next_id)
        self._next_id += 1
        node = Node(
            id=node_id,
            generator_type=generator_type,
            inputs=tuple(Port(d) for d in input_dims),
            outputs=tuple(Port(d) for d in output_dims),
            phase=phase,
        )
        self._nodes[node_id] = node
        return node_id

    def advance_ids(self, *, node_id: int | None = None, bang_box_id: int | None = None) -> None:
        """Set the next fresh node id and/or bang-box id; GraphGrammarError if either would
        move backwards or is not an int."""
        for value, current in ((node_id, self._next_id), (bang_box_id, self._next_bang_box_id)):
            if value is None:
                continue
            if isinstance(value, bool) or not isinstance(value, int):
                raise GraphGrammarError(f"advance_ids takes an int, got {value!r}")
            if value < current:
                raise GraphGrammarError(f"advance_ids cannot move id {current} back to {value}")
        if node_id is not None:
            self._next_id = node_id
        if bang_box_id is not None:
            self._next_bang_box_id = bang_box_id

    def remove_node(self, node_id: NodeId) -> None:
        """Remove a node, cascading to drop every incident wire and boundary entry.

        Raises GraphGrammarError if ``node_id`` is not present. See the module
        docstring for why removal cascades rather than rejecting nodes with incident
        wires.
        """
        if node_id not in self._nodes:
            raise GraphGrammarError(f"no such node: {node_id!r}")
        del self._nodes[node_id]
        self._wires = {
            wire for wire in self._wires if wire.a.node_id != node_id and wire.b.node_id != node_id
        }
        self._wires_view = None
        self._wires_order = None
        self._boundary_inputs = [ref for ref in self._boundary_inputs if ref.node_id != node_id]
        self._boundary_outputs = [ref for ref in self._boundary_outputs if ref.node_id != node_id]

    def set_phase(self, node_id: NodeId, phase: PhaseVector | None) -> None:
        """Replace a node's phase slot. Raises GraphGrammarError if node_id is absent."""
        if node_id not in self._nodes:
            raise GraphGrammarError(f"no such node: {node_id!r}")
        self._nodes[node_id] = self._nodes[node_id].with_phase(phase)

    def set_port_dims(self, node_id: NodeId, inputs: Sequence[Dim], outputs: Sequence[Dim]) -> None:
        """Replace a node's port dimensions, port counts unchanged. Raises GraphGrammarError
        if node_id is absent or a count differs."""
        if node_id not in self._nodes:
            raise GraphGrammarError(f"no such node: {node_id!r}")
        node = self._nodes[node_id]
        if len(inputs) != node.num_inputs or len(outputs) != node.num_outputs:
            raise GraphGrammarError("set_port_dims keeps the port counts")
        self._nodes[node_id] = Node(
            id=node.id,
            generator_type=node.generator_type,
            inputs=tuple(Port(d) for d in inputs),
            outputs=tuple(Port(d) for d in outputs),
            phase=node.phase,
        )

    # -- bang box mutation (Phase 7) --------------------------------------------------

    def add_bang_box(
        self,
        multiplicity: object,
        *,
        node_scope: frozenset[NodeId] = frozenset(),
        port_scope: frozenset[PortRef] = frozenset(),
        parent: BangBoxId | None = None,
        sheets: bool = False,
        links: tuple[tuple[PortRef, PortRef], ...] = (),
        cyclic: bool = False,
        index: str | None = None,
        copy_scalar: Scalar | None = None,
        pair_of: BangBoxId | None = None,
        pair_index: str | None = None,
        left_ports: frozenset[PortRef] = frozenset(),
        right_ports: frozenset[PortRef] = frozenset(),
        tree: tuple[PortRef, ...] = (),
        tree_parent: PortRef | None = None,
        level: str | None = None,
        position: str | None = None,
        feed: BangBoxId | None = None,
        feed_port: PortRef | None = None,
        groups: tuple[frozenset[NodeId], ...] = (),
        align: BangBoxId | None = None,
    ) -> BangBoxId:
        """Allocate a fresh BangBoxId and add a bang box over exactly one of the two scopes.

        Mirrors :meth:`add_node`: no conformance checks, that being
        :mod:`archytaszx.diagram.validate`'s job. ``multiplicity`` is typed ``object`` to
        avoid a runtime import cycle (see the ``TYPE_CHECKING`` import above); it is
        always a :class:`~archytaszx.diagram.bangbox.Mult`.
        """
        from archytaszx.diagram.bangbox import BangBox, Mult  # local: see the class docstring

        if not isinstance(multiplicity, Mult):
            raise GraphGrammarError(
                f"add_bang_box multiplicity must be a Mult, got {multiplicity!r}"
            )
        box_id = BangBoxId(self._next_bang_box_id)
        self._next_bang_box_id += 1
        self._bang_boxes[box_id] = BangBox(
            id=box_id,
            multiplicity=multiplicity,
            node_scope=frozenset(node_scope),
            port_scope=frozenset(port_scope),
            parent=parent,
            sheets=sheets,
            links=tuple(links),
            cyclic=cyclic,
            index=index,
            copy_scalar=copy_scalar,
            pair_of=pair_of,
            pair_index=pair_index,
            left_ports=frozenset(left_ports),
            right_ports=frozenset(right_ports),
            tree=tuple(tree),
            tree_parent=tree_parent,
            level=level,
            position=position,
            feed=feed,
            feed_port=feed_port,
            groups=tuple(groups),
            align=align,
        )
        return box_id

    def set_bang_box_extension(self, box_id: BangBoxId, **fields: object) -> None:
        """Replace the named fields of a bang box (``node_scope``, ``links``, ``cyclic``,
        ``index``, ``copy_scalar``, ``groups``, ``parent``, ``align`` and the pair and tree
        fields) at once."""
        from dataclasses import replace

        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        allowed = {
            "node_scope",
            "links",
            "cyclic",
            "index",
            "copy_scalar",
            "pair_of",
            "pair_index",
            "left_ports",
            "right_ports",
            "tree",
            "tree_parent",
            "level",
            "position",
            "feed",
            "feed_port",
            "groups",
            "parent",
            "align",
        }
        unknown = set(fields) - allowed
        if unknown:
            raise GraphGrammarError(f"set_bang_box_extension: unknown fields {sorted(unknown)!r}")
        self._bang_boxes[box_id] = replace(self._bang_boxes[box_id], **fields)  # type: ignore[arg-type]

    def remove_bang_box(self, box_id: BangBoxId) -> None:
        """Remove a bang box. Raises GraphGrammarError if ``box_id`` is not present.

        Unlike :meth:`remove_node`, this does not cascade to child boxes -- see the
        module docstring's validation-ownership rule; a caller removing a family of
        boxes (Phase 7's ``kill``) does so explicitly, one box at a time.
        """
        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        del self._bang_boxes[box_id]

    def set_bang_box_node_scope(self, box_id: BangBoxId, node_scope: frozenset[NodeId]) -> None:
        """Replace a bang box's ``node_scope`` field, leaving every other field unchanged.

        Mirrors :meth:`set_phase`. Raises GraphGrammarError if ``box_id`` is absent.
        """
        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        self._bang_boxes[box_id] = self._bang_boxes[box_id].with_node_scope(frozenset(node_scope))

    def set_bang_box_sheets(self, box_id: BangBoxId, sheets: bool) -> None:
        """Replace a bang box's ``sheets`` flag, leaving every other field unchanged."""
        from dataclasses import replace

        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        self._bang_boxes[box_id] = replace(self._bang_boxes[box_id], sheets=bool(sheets))

    def set_bang_box_port_scope(self, box_id: BangBoxId, port_scope: frozenset[PortRef]) -> None:
        """Replace a bang box's ``port_scope`` field, leaving every other field unchanged.

        Mirrors :meth:`set_phase`. Raises GraphGrammarError if ``box_id`` is absent.
        """
        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        self._bang_boxes[box_id] = self._bang_boxes[box_id].with_port_scope(frozenset(port_scope))

    def set_bang_box_multiplicity(self, box_id: BangBoxId, multiplicity: object) -> None:
        """Replace a bang box's multiplicity, leaving every other field unchanged.

        Mirrors :meth:`set_phase`. Raises GraphGrammarError if ``box_id`` is absent.
        ``multiplicity`` is typed ``object`` to avoid a runtime import cycle (see
        :meth:`add_bang_box`); it is always a :class:`~archytaszx.diagram.bangbox.Mult`.
        """
        from archytaszx.diagram.bangbox import Mult  # local: see add_bang_box

        if box_id not in self._bang_boxes:
            raise GraphGrammarError(f"no such bang box: {box_id!r}")
        if not isinstance(multiplicity, Mult):
            raise GraphGrammarError(
                f"set_bang_box_multiplicity multiplicity must be a Mult, got {multiplicity!r}"
            )
        self._bang_boxes[box_id] = self._bang_boxes[box_id].with_multiplicity(multiplicity)

    # -- wire mutation ----------------------------------------------------------------

    def add_wire(self, a: PortRef, b: PortRef) -> None:
        """Add a wire between two ports. Order does not matter.

        Raises GraphDomainError if ``a == b``. Does not check that the referenced
        nodes or port indices exist, that dimensions agree, or that either port is
        already wired or on the boundary -- see the module docstring on validation
        ownership.
        """
        self._wires.add(Wire(a, b))
        self._wires_view = None
        self._wires_order = None

    def remove_wire(self, a: PortRef, b: PortRef) -> None:
        """Remove the wire between two ports. Raises GraphGrammarError if it is absent."""
        if a == b:
            raise GraphGrammarError(f"no such wire: a wire cannot connect port {a} to itself")
        wire = Wire(a, b)
        if wire not in self._wires:
            raise GraphGrammarError(f"no such wire: {wire!r}")
        self._wires.discard(wire)
        self._wires_view = None
        self._wires_order = None

    # -- boundary mutation ------------------------------------------------------------

    def set_boundary_inputs(self, refs: Sequence[PortRef]) -> None:
        """Replace the ordered boundary-input list wholesale.

        Does not check for duplicates, wire conflicts, or direction consistency --
        see :mod:`archytaszx.diagram.validate`.
        """
        self._boundary_inputs = list(refs)

    def set_boundary_outputs(self, refs: Sequence[PortRef]) -> None:
        """Replace the ordered boundary-output list wholesale. See :meth:`set_boundary_inputs`."""
        self._boundary_outputs = list(refs)

    # -- scalar mutation ----------------------------------------------------------------

    def multiply_scalar(self, factor: Scalar) -> None:
        """Multiply the scalar accumulator by ``factor`` in place (Scalar itself is immutable)."""
        if not isinstance(factor, Scalar):
            raise GraphGrammarError(f"multiply_scalar requires a Scalar, got {factor!r}")
        if factor.is_one:
            return
        self._scalar = self._scalar * factor

    def set_scalar(self, scalar: Scalar) -> None:
        """Replace the scalar accumulator with ``scalar``."""
        if not isinstance(scalar, Scalar):
            raise GraphGrammarError(f"set_scalar requires a Scalar, got {scalar!r}")
        self._scalar = scalar

    # -- parameter environment ----------------------------------------------------------

    def resolve_dim(self, dim: Dim) -> Dim:
        """Substitute this diagram's parameter environment into ``dim``, its own symbols only.

        Returns ``dim`` unchanged when the environment binds none of them, or when a bound
        value lies outside the symbol's domain (:mod:`archytaszx.diagram.validate` reports that).
        """
        mapping: dict[DimSymbolKey, DimSubstituteValue] = {
            name: self._parameters[name]
            for name in sorted(dim.free_symbols)
            if name in self._parameters
        }
        if not mapping:
            return dim
        try:
            return dim.substitute(mapping)
        except DimensionError:
            return dim

    def bind_parameter(self, name: str, value: int) -> None:
        """Record that symbol ``name`` stands for the supplied concrete ``value``.

        Replaces any existing entry for ``name``. Checks only that ``name`` is a bare
        identifier and ``value`` a non-bool int; that the name is a symbol the diagram
        carries, in one role, with a value in that role's domain, is
        :mod:`archytaszx.diagram.validate`'s job.
        """
        if not isinstance(name, str) or not name.isidentifier():
            raise GraphGrammarError(f"parameter name must be a bare identifier, got {name!r}")
        if isinstance(value, bool) or not isinstance(value, int):
            raise GraphGrammarError(f"parameter value for {name!r} must be an int, got {value!r}")
        self._parameters[name] = value

    def set_parameters(self, parameters: Mapping[str, int]) -> None:
        """Replace the whole parameter environment, entry-checking each through
        :meth:`bind_parameter`."""
        replacement: dict[str, int] = {}
        for name, value in parameters.items():
            self.bind_parameter(name, value)
            replacement[name] = self._parameters.pop(name)
        self._parameters = replacement

    # -- substitution -----------------------------------------------------------------

    def substitute(
        self,
        mapping: Mapping[str, DimSubstituteValue | PhaseSubstituteValue | ScalarSubstituteValue],
    ) -> Diagram:
        """Return a new Diagram with symbols substituted, preserving every NodeId.

        ``mapping`` is a single symbol-name -> value mapping shared across every port's
        ``Dim``, every node's ``PhaseVector``, and the diagram's ``Scalar``. It is first
        split by each value's *type* before dispatching -- ``int`` goes to all three,
        ``sp.Rational`` to the phase and scalar mappings, and a ``Dim``, ``Phase`` or
        ``Scalar`` value only to its own -- since each of those three ``substitute()``
        methods validates every entry it is handed up front, not only the entries naming
        one of its own free symbols. Entries the mapping names are consumed from
        :attr:`parameters`. This Diagram is never mutated.
        """
        dim_mapping: dict[str, DimSubstituteValue] = {}
        phase_mapping: dict[str, PhaseSubstituteValue] = {}
        scalar_mapping: dict[str, ScalarSubstituteValue] = {}
        for name, value in mapping.items():
            if isinstance(value, Dim):
                dim_mapping[name] = value
            elif isinstance(value, Phase):
                phase_mapping[name] = value
            elif isinstance(value, Scalar):
                scalar_mapping[name] = value
            elif isinstance(value, (int, sp.Rational)):
                # int is valid for all three targets; a non-integral sympy Rational is
                # valid only for phase/scalar targets (each downstream substitute()
                # still re-validates and raises its own typed error if inappropriate,
                # e.g. a non-integral Rational reaching a dimension symbol).
                if isinstance(value, int):
                    dim_mapping[name] = value
                phase_mapping[name] = value
                scalar_mapping[name] = value
            else:
                raise GraphGrammarError(
                    f"substitution value for {name!r} must be int, sympy Rational, Dim, "
                    f"Phase, or Scalar, got {type(value).__name__}"
                )

        # Each dict above has str-only keys, a subtype of the corresponding
        # str-or-value-object SymbolKey union every substitute() accepts; Mapping's key
        # type is invariant in the typing sense, so this narrowing needs an explicit
        # (and sound) cast rather than passing the dicts directly.
        typed_dim_mapping = cast(Mapping[DimSymbolKey, DimSubstituteValue], dim_mapping)
        typed_phase_mapping = cast(Mapping[PhaseSymbolKey, PhaseSubstituteValue], phase_mapping)
        typed_scalar_mapping = cast(Mapping[ScalarSymbolKey, ScalarSubstituteValue], scalar_mapping)

        clone = Diagram()
        clone._next_id = self._next_id
        clone._nodes = {
            node_id: Node(
                id=node.id,
                generator_type=node.generator_type,
                inputs=tuple(Port(port.dim.substitute(typed_dim_mapping)) for port in node.inputs),
                outputs=tuple(
                    Port(port.dim.substitute(typed_dim_mapping)) for port in node.outputs
                ),
                phase=(_substituted(node, typed_phase_mapping) if node.phase is not None else None),
            )
            for node_id, node in self._nodes.items()
        }
        clone._wires = set(self._wires)
        clone._boundary_inputs = list(self._boundary_inputs)
        clone._boundary_outputs = list(self._boundary_outputs)
        clone._scalar = self._scalar.substitute(typed_scalar_mapping)
        clone._parameters = {
            name: value for name, value in self._parameters.items() if name not in mapping
        }
        clone._bang_boxes = {
            box_id: _box_mult_substituted(_box_scalar_substituted(box, scalar_mapping), mapping)
            for box_id, box in self._bang_boxes.items()
        }
        clone._next_bang_box_id = self._next_bang_box_id
        clone._roles = self.roles_without(mapping)
        return clone

    # -- copying --------------------------------------------------------------------------

    def copy(self) -> Diagram:
        """Return a fully independent deep copy, preserving node ids.

        Every value stored (Node, Wire, PortRef, PhaseVector, Dim, Scalar) is itself
        immutable, so independence only requires that the *containers* -- the node
        dict, the wire set, and the two boundary lists -- are fresh objects, not that
        their elements be recursively cloned.
        """
        clone = Diagram()
        clone._nodes = dict(self._nodes)
        clone._wires = set(self._wires)
        clone._wires_view = self._wires_view
        clone._wires_order = getattr(self, "_wires_order", None)
        clone._boundary_inputs = list(self._boundary_inputs)
        clone._boundary_outputs = list(self._boundary_outputs)
        clone._scalar = self._scalar
        clone._parameters = dict(self._parameters)
        clone._next_id = self._next_id
        clone._bang_boxes = dict(self._bang_boxes)
        clone._next_bang_box_id = self._next_bang_box_id
        clone._source = self.source
        clone._roles = self.written_roles
        clone._divisors = self.divisors
        return clone


def _box_scalar_substituted(box: BangBox, mapping: Mapping[str, ScalarSubstituteValue]) -> BangBox:
    """``box`` with ``mapping`` substituted into its copy scalar, the box's own copy, level and
    position indices left free."""
    scalar = box.copy_scalar
    if scalar is None:
        return box
    own = {box.index, box.level, box.position}
    used = {k: v for k, v in mapping.items() if k in scalar.free_symbols and k not in own}
    if not used:
        return box
    from dataclasses import replace

    typed = cast(Mapping[ScalarSymbolKey, ScalarSubstituteValue], used)
    return replace(box, copy_scalar=scalar.substitute(typed))


def _box_mult_substituted(box: BangBox, mapping: Mapping[str, object]) -> BangBox:
    """``box`` with every non-negative int of ``mapping`` naming a multiplicity symbol
    substituted into its multiplicity."""
    used = {
        k: v
        for k, v in mapping.items()
        if k in box.multiplicity.free_symbols
        and isinstance(v, int)
        and not isinstance(v, bool)
        and v >= 0
    }
    if not used:
        return box
    from dataclasses import replace

    return replace(box, multiplicity=box.multiplicity.substitute(used))


IncidentIndex = dict[NodeId, tuple[Wire, ...]]


@dataclass(slots=True)
class _Incident:
    """One :func:`incident_wires` index with the index it was updated from."""

    order: tuple[Wire, ...]
    by_id: dict[int, Wire]
    index: IncidentIndex
    before: IncidentIndex | None
    """The index this one was updated from, None for a full build."""
    touched: frozenset[NodeId]
    """The node ids whose entry may differ from :attr:`before`."""


_INCIDENT: list[_Incident] = []
"""The last :func:`incident_wires` call."""


def incident_wires(diagram: Diagram) -> Mapping[NodeId, tuple[Wire, ...]]:
    """Per node id a wire end names, its wires in :meth:`Wire.sort_key` order; updated from the
    previous call's index over the wires added and removed since."""
    return incident_state(diagram).index


def incident_state(diagram: Diagram) -> _Incident:
    """The :func:`incident_wires` record of ``diagram``."""
    order = diagram.sorted_wires()
    last = _INCIDENT[0] if _INCIDENT else None
    if last is not None and last.order is order:
        return last
    by_id = dict(zip(map(id, order), order, strict=True))
    added: list[Wire] = []
    removed: set[int] = set()
    if last is not None:
        old = last.by_id
        added = [by_id[i] for i in by_id.keys() - old.keys()]
        removed = set(old.keys() - by_id.keys())
    if last is None or 4 * (len(added) + len(removed)) > len(order):
        lists: dict[NodeId, list[Wire]] = {}
        for wire in order:
            na, nb = wire.a.node_id, wire.b.node_id
            lists.setdefault(na, []).append(wire)
            if nb != na:
                lists.setdefault(nb, []).append(wire)
        state = _Incident(
            order, by_id, {n: tuple(ws) for n, ws in lists.items()}, None, frozenset()
        )
    else:
        index = dict(last.index)
        fresh: dict[NodeId, list[Wire]] = {}
        for i in removed:
            fresh.setdefault(old[i].a.node_id, [])
            fresh.setdefault(old[i].b.node_id, [])
        for wire in added:
            fresh.setdefault(wire.a.node_id, []).append(wire)
            if wire.b.node_id != wire.a.node_id:
                fresh.setdefault(wire.b.node_id, []).append(wire)
        for nid, new in fresh.items():
            ws = [w for w in index.get(nid, ()) if id(w) not in removed]
            ws.extend(new)
            if ws:
                ws.sort(key=WIRE_KEYS.__getitem__)
                index[nid] = tuple(ws)
            else:
                index.pop(nid, None)
        state = _Incident(order, by_id, index, last.index, frozenset(fresh))
    _INCIDENT[:] = [state]
    return state
