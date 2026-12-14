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

"""Folding: a 1-D run of k isomorphic blocks in a box-free diagram replaced by one node-scope
bang box of multiplicity k whose chain links carry the copy m -> m + 1 wires.

Blocks grow in tandem from k anchor nodes of one label, ordered along the circuit direction,
by following the same port from every copy; a fold is kept only when every copy's wires are
the representative's (internal), a link between neighbouring copies, or the chain's two ends,
and when :func:`expand_concrete_boxes` of the result, with its boundary lists permuted by the
fold's sigma, is :func:`isomorphic` to the input.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Hashable, Mapping, Sequence
from dataclasses import dataclass
from itertools import pairwise

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.diagram.bangbox import Mult, _existing_symbol_names, expand_concrete_boxes
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, NodeId, PortRef

__all__ = ["Fold", "FoldResult", "fold_repeats", "iso_map", "isomorphic"]

Slot = tuple[Direction, int]

MAX_STRIDE = 6
"""The most members of one label per copy tried: anchors are every ``s``-th member in
topological order, ``s`` = 1 .. MAX_STRIDE, at every offset."""


@dataclass(frozen=True)
class Fold:
    """One fold: its box; per copy the original node at each representative position; the
    boundary permutations ``s`` with ``original[i] = expanded[s[i]]``; the original slot order
    as copy runs whose ends are offsets from 0 or from k; and the checked node map from the
    expansion permuted by sigma onto the original."""

    box: BangBoxId
    blocks: tuple[tuple[NodeId, ...], ...]
    sigma_inputs: tuple[int, ...]
    sigma_outputs: tuple[int, ...]
    pattern_inputs: tuple[tuple[object, ...], ...]
    pattern_outputs: tuple[tuple[object, ...], ...]
    iso: Mapping[NodeId, NodeId]


@dataclass(frozen=True)
class FoldResult:
    """The folded diagram, its folds (at most one per call) and, for a fold found but
    rejected, the rejection message."""

    folded: Diagram
    folds: tuple[Fold, ...]
    reason: str | None = None


def _label(diagram: Diagram, node_id: NodeId, phase: bool = True) -> Hashable:
    node = diagram.nodes[node_id]
    return (
        node.generator_type,
        tuple(p.dim for p in node.inputs),
        tuple(p.dim for p in node.outputs),
        node.phase if phase else None,
    )


Fit = dict[int, tuple[sp.Rational, sp.Rational, sp.Rational]]


def _centered(x: sp.Rational) -> sp.Rational:
    r = sp.Rational(x.p % x.q, x.q)
    return r - 1 if r > sp.Rational(1, 2) else r


def _fit_seq(ts: Sequence[sp.Rational]) -> tuple[sp.Rational, sp.Rational, sp.Rational] | None:
    """``(a, b, c)`` with ``ts[m] = a + b c^m`` mod 1 (c = 1: ``a + b m``), from the centred
    differences of the first copies (c != 1 needs four copies), checked at every m; None when
    neither form holds."""
    ds = [_centered(y - x) for x, y in pairwise(ts)]
    if all(d == ds[0] for d in ds):
        a, b, c = ts[0], ds[0], sp.Integer(1)
    elif len(ds) > 2 and ds[0] != 0 and ds[1] != 0 and ds[1] != ds[0]:
        c = ds[1] / ds[0]
        b = ds[0] / (c - 1)
        a = ts[0] - b
    else:
        return None
    for m, t in enumerate(ts):
        v = a + b * m if c == 1 else a + b * c**m
        if (v - t).q != 1:
            return None
    return a, b, c


def _fit(phases: Sequence[PhaseVector | None]) -> Fit | None:
    """Per phase-vector index the :func:`_fit_seq` of the copies' entries; {} when all phases
    are equal; None when a copy's phase is not a concrete, unweighted, rule-free vector or an
    index fits neither form."""
    if all(p == phases[0] for p in phases):
        return {}
    vecs = [p for p in phases if p is not None]
    if (
        len(vecs) != len(phases)
        or len({v.dim for v in vecs}) != 1
        or any(not v.is_concrete or v.stored_rule is not None or v.is_weighted for v in vecs)
    ):
        return None
    fit: Fit = {}
    for j in sorted({j for v in vecs for j in v.entries()}):
        ts = [sp.Rational(v.get(j).to_sympy_turns()) for v in vecs]
        found = _fit_seq(ts)
        if found is None:
            return None
        fit[j] = found
    return fit


def _fitted(dim_of: PhaseVector, fit: Fit, index: str) -> PhaseVector:
    """The phase vector whose entry j is ``a + b c^index`` (``a + b index`` when c = 1)."""
    r = Phase.symbol(index).to_sympy_turns()
    entries = {j: Phase(a + b * r if c == 1 else a + b * c**r) for j, (a, b, c) in fit.items()}
    return PhaseVector(dim_of.dim, entries)


def _adjacency(diagram: Diagram) -> dict[PortRef, PortRef]:
    adj: dict[PortRef, PortRef] = {}
    for wire in diagram.wires:
        adj[wire.a] = wire.b
        adj[wire.b] = wire.a
    return adj


def _slots(diagram: Diagram, node_id: NodeId) -> list[Slot]:
    node = diagram.nodes[node_id]
    return [(Direction.INPUT, i) for i in range(len(node.inputs))] + [
        (Direction.OUTPUT, i) for i in range(len(node.outputs))
    ]


def _topo_rank(diagram: Diagram, adj: Mapping[PortRef, PortRef]) -> dict[NodeId, int]:
    """Each node's position in a topological order of output -> input wires, ties by id."""
    preds: dict[NodeId, set[NodeId]] = {n: set() for n in diagram.nodes}
    for a, b in adj.items():
        if (
            a.direction is Direction.OUTPUT
            and b.direction is Direction.INPUT
            and a.node_id != b.node_id
        ):
            preds[b.node_id].add(a.node_id)
    rank: dict[NodeId, int] = {}
    ready = sorted(n for n, p in preds.items() if not p)
    succs: dict[NodeId, list[NodeId]] = defaultdict(list)
    for n, ps in preds.items():
        for p in ps:
            succs[p].append(n)
    left = {n: len(p) for n, p in preds.items()}
    while ready:
        n = ready.pop(0)
        rank[n] = len(rank)
        for s in sorted(succs[n]):
            left[s] -= 1
            if left[s] == 0:
                ready.append(s)
        ready.sort()
    for n in sorted(diagram.nodes):
        rank.setdefault(n, len(rank))
    return rank


class _Growth:
    """Blocks grown in tandem from ``anchors``: ``rep[i]`` is copy 0's node at position ``i``,
    ``pos[m][i]`` copy m's."""

    def __init__(
        self,
        diagram: Diagram,
        adj: Mapping[PortRef, PortRef],
        anchors: Sequence[NodeId],
        taken: set[NodeId],
        phase: bool = True,
    ) -> None:
        self.diagram, self.adj = diagram, adj
        self.k = len(anchors)
        self.pos: list[list[NodeId]] = [[a] for a in anchors]
        self.owner: dict[NodeId, tuple[int, int]] = {a: (m, 0) for m, a in enumerate(anchors)}
        self.fits: dict[int, Fit] = {}
        anchor_fit = {} if phase else _fit([diagram.nodes[a].phase for a in anchors])
        self.ok = anchor_fit is not None
        queue = [0] if anchor_fit is not None else []
        if anchor_fit:
            self.fits[0] = anchor_fit
        while queue:
            i = queue.pop(0)
            for slot in _slots(diagram, self.pos[0][i]):
                far = [adj.get(PortRef(self.pos[m][i], *slot)) for m in range(self.k)]
                if any(f is None for f in far):
                    continue
                ends = [f for f in far if f is not None]
                nodes = [f.node_id for f in ends]
                if len(set(nodes)) != self.k or any(n in self.owner or n in taken for n in nodes):
                    continue
                if any((f.direction, f.index) != (ends[0].direction, ends[0].index) for f in ends):
                    continue
                lab = _label(diagram, nodes[0], phase)
                if any(_label(diagram, n, phase) != lab for n in nodes):
                    continue
                fit = {} if phase else _fit([diagram.nodes[n].phase for n in nodes])
                if fit is None:
                    continue
                j = len(self.pos[0])
                if fit:
                    self.fits[j] = fit
                for m, n in enumerate(nodes):
                    self.pos[m].append(n)
                    self.owner[n] = (m, j)
                queue.append(j)


def _classify(g: _Growth) -> tuple[list[tuple[PortRef, PortRef]], bool]:
    """The chain links ``(p, q)`` of a grown run and whether every copy's wires are internal,
    links or chain ends."""
    links: list[tuple[PortRef, PortRef]] = []
    k = g.k
    for i, rep in enumerate(g.pos[0]):
        for slot in _slots(g.diagram, rep):
            far = [g.adj.get(PortRef(g.pos[m][i], *slot)) for m in range(k)]
            where = [None if f is None else g.owner.get(f.node_id) for f in far]
            if all(w is not None and w[0] == m for m, w in enumerate(where)):
                if (
                    len(
                        {
                            (w[1], f.direction, f.index)
                            for w, f in zip(where, far, strict=True)
                            if w and f
                        }
                    )
                    != 1
                ):
                    return [], False
                continue
            fwd = all(w is not None and w[0] == m + 1 for m, w in enumerate(where[:-1])) and (
                where[-1] is None
            )
            back = all(w is not None and w[0] == m - 1 for m, w in enumerate(where) if m) and (
                where[0] is None
            )
            if fwd:
                tgt = {
                    (w[1], f.direction, f.index)
                    for w, f in zip(where[:-1], far[:-1], strict=True)
                    if w and f
                }
                if len(tgt) != 1:
                    return [], False
                (j, d, x) = next(iter(tgt))
                links.append((PortRef(rep, *slot), PortRef(g.pos[0][j], d, x)))
                continue
            if back or all(f is None for f in far):
                continue
            return [], False
    return links, True


def _run(
    diagram: Diagram,
    adj: Mapping[PortRef, PortRef],
    anchors: Sequence[NodeId],
    taken: set[NodeId],
    min_copies: int,
    phase: bool = True,
) -> tuple[_Growth, list[tuple[PortRef, PortRef]]] | None:
    """The longest consistent run of ``anchors`` (contiguous in order) and its links."""
    best: tuple[_Growth, list[tuple[PortRef, PortRef]]] | None = None
    n = len(anchors)
    for s in range(n - min_copies + 1):
        for e in range(n, s + min_copies - 1, -1):
            if best is not None and e - s <= best[0].k:
                break
            g = _Growth(diagram, adj, anchors[s:e], taken, phase)
            if not g.ok:
                continue
            links, ok = _classify(g)
            if ok and links:
                best = (g, links)
                break
    return best


def _apply(
    folded: Diagram, g: _Growth, links: Sequence[tuple[PortRef, PortRef]], index: str
) -> BangBoxId:
    """Replace copies 1 .. k-1 of ``g`` in ``folded`` by a box over copy 0."""
    k = g.k
    adj = _adjacency(folded)
    rep_pos = {n: i for i, n in enumerate(g.pos[0])}
    ends: list[tuple[PortRef, PortRef | None]] = []
    moved: dict[PortRef, PortRef] = {}
    for p, _q in links:
        last = PortRef(g.pos[k - 1][rep_pos[p.node_id]], p.direction, p.index)
        ends.append((p, adj.get(last)))
        moved[last] = p
    for p, _q in links:
        far = adj.get(p)
        if far is not None:
            folded.remove_wire(p, far)
    for i, fit in g.fits.items():
        rep = g.pos[0][i]
        vec = folded.nodes[rep].phase
        assert vec is not None
        folded.set_phase(rep, _fitted(vec, fit, index))
    gone = {n for m in range(1, k) for n in g.pos[m]}
    ins = [moved.get(r, r) for r in folded.boundary_inputs]
    outs = [moved.get(r, r) for r in folded.boundary_outputs]
    ins = [r for r in ins if r.node_id not in gone]
    outs = [r for r in outs if r.node_id not in gone]
    for n in sorted(gone):
        folded.remove_node(n)
    for p, far in ends:
        if far is not None:
            folded.add_wire(p, far)
    folded.set_boundary_inputs(ins)
    folded.set_boundary_outputs(outs)
    return folded.add_bang_box(
        Mult.concrete(k), node_scope=frozenset(g.pos[0]), links=tuple(links), index=index
    )


def fold_repeats(diagram: Diagram, min_copies: int = 3) -> FoldResult:
    """The largest 1-D repeat of ``diagram`` (box-free) folded into one node-scope bang box,
    kept only when its expansion permuted by the fold's sigma is isomorphic to ``diagram``."""
    none = FoldResult(diagram.copy(), ())
    if diagram.bang_boxes:
        return none
    adj = _adjacency(diagram)
    rank = _topo_rank(diagram, adj)
    best: tuple[_Growth, list[tuple[PortRef, PortRef]]] | None = None
    for phase in (True, False):
        classes: dict[Hashable, list[NodeId]] = defaultdict(list)
        for n in diagram.nodes:
            classes[_label(diagram, n, phase)].append(n)
        for members in sorted(classes.values(), key=lambda ms: (-len(ms), min(ms))):
            if len(members) < min_copies:
                break
            ordered = sorted(members, key=rank.__getitem__)
            for stride in range(1, MAX_STRIDE + 1):
                for offset in range(stride):
                    anchors = ordered[offset::stride]
                    if len(anchors) < min_copies:
                        continue
                    found = _run(diagram, adj, anchors, set(), min_copies, phase)
                    if found is not None and (
                        best is None
                        or found[0].k * len(found[0].pos[0]) > best[0].k * len(best[0].pos[0])
                    ):
                        best = found
    if best is None:
        return none
    names = _existing_symbol_names(diagram)
    index = next(f"r{i}" for i in range(len(names) + 1) if f"r{i}" not in names)
    folded = diagram.copy()
    g, links = best
    box = _apply(folded, g, links, index)
    sig_in = _sigma(diagram.boundary_inputs, folded.boundary_inputs, g, links)
    sig_out = _sigma(diagram.boundary_outputs, folded.boundary_outputs, g, links)
    if sig_in is None or sig_out is None:
        return FoldResult(diagram.copy(), (), "no sigma")
    expanded = expand_concrete_boxes(folded)
    expanded.set_boundary_inputs([expanded.boundary_inputs[j] for j in sig_in])
    expanded.set_boundary_outputs([expanded.boundary_outputs[j] for j in sig_out])
    iso, why = iso_map(expanded, diagram)
    if iso is None:
        return FoldResult(diagram.copy(), (), why)
    fold = Fold(
        box,
        tuple(tuple(p) for p in g.pos),
        sig_in,
        sig_out,
        _pattern(diagram.boundary_inputs, g),
        _pattern(diagram.boundary_outputs, g),
        iso,
    )
    return FoldResult(folded, (fold,))


Token = tuple[object, ...]


def _tokens(refs: Sequence[PortRef], g: _Growth) -> list[Token]:
    """Each original slot as ``("copy", position, direction, index, m)`` or ``("out", ref)``."""
    out: list[Token] = []
    for r in refs:
        own = g.owner.get(r.node_id)
        if own is None:
            out.append(("out", r))
        else:
            m, i = own
            out.append(("copy", i, r.direction, r.index, m))
    return out


def _sigma(
    before: Sequence[PortRef],
    after: Sequence[PortRef],
    g: _Growth,
    links: Sequence[tuple[PortRef, PortRef]],
) -> tuple[int, ...] | None:
    """The permutation ``s`` with ``original[i] = expanded[s[i]]``: the expansion lists the
    scope's slots copy-major in one block at the first one's place (:func:`_splice_one_block`),
    a link's q slot as copy 0 and a link's p slot as copy k - 1 in their own places."""
    k = g.k
    pos = {n: i for i, n in enumerate(g.pos[0])}
    qs = {q for _p, q in links}
    ps = {p for p, _q in links}
    scoped = [r for r in after if r.node_id in pos and r not in qs and r not in ps]
    predicted: list[Token] = []
    for r in after:
        if r.node_id not in pos:
            predicted.append(("out", r))
        elif r in qs:
            predicted.append(("copy", pos[r.node_id], r.direction, r.index, 0))
        elif r in ps:
            predicted.append(("copy", pos[r.node_id], r.direction, r.index, k - 1))
        elif r == scoped[0]:
            predicted.extend(
                ("copy", pos[s.node_id], s.direction, s.index, m) for m in range(k) for s in scoped
            )
    original = _tokens(before, g)
    if sorted(map(repr, predicted)) != sorted(map(repr, original)):
        return None
    where = {repr(t): j for j, t in enumerate(predicted)}
    return tuple(where[repr(t)] for t in original)


def _pattern(refs: Sequence[PortRef], g: _Growth) -> tuple[Token, ...]:
    """The original slot order as runs ``("copies", position, direction, index, first, last,
    step)`` (copies first, first + step, .. last; each end an offset from 0 or from k; step
    1, -1 or 0 for one copy) and ``("out", rank)``: the same tuple at every k for one family."""
    k = g.k
    runs: list[list[object]] = []
    rank = 0
    for t in _tokens(refs, g):
        if t[0] == "out":
            runs.append(["out", rank])
            rank += 1
            continue
        _c, i, d, x, m = t
        assert isinstance(m, int)
        last = runs[-1] if runs else None
        if last is not None and last[0] == "copies" and last[1:4] == [i, d, x]:
            step, prev = last[6], last[5]
            assert isinstance(prev, int)
            if m - prev in (1, -1) and step in (0, m - prev):
                last[5], last[6] = m, m - prev
                continue
        runs.append(["copies", i, d, x, m, m, 0])

    def end(v: object) -> tuple[str, int]:
        assert isinstance(v, int)
        return ("k", v - k) if 2 * v >= k else ("0", v)

    return tuple(
        (r[0], r[1]) if r[0] == "out" else ("copies", r[1], r[2], r[3], end(r[4]), end(r[5]), r[6])
        for r in runs
    )


def isomorphic(a: Diagram, b: Diagram) -> bool:
    """Whether :func:`iso_map` finds a node map from ``a`` onto ``b``."""
    return iso_map(a, b)[0] is not None


def iso_map(a: Diagram, b: Diagram) -> tuple[dict[NodeId, NodeId] | None, str | None]:
    """A node map from ``a`` onto ``b`` (box-free) preserving labels, wires, boundary order and
    scalar, by propagation from the boundary slots and then over the rest, or None and the
    first reason found."""
    if a.bang_boxes or b.bang_boxes:
        return None, "bang boxes"
    for what, x, y in (
        ("nodes", len(a.nodes), len(b.nodes)),
        ("wires", len(a.wires), len(b.wires)),
        ("boundary inputs", len(a.boundary_inputs), len(b.boundary_inputs)),
        ("boundary outputs", len(a.boundary_outputs), len(b.boundary_outputs)),
    ):
        if x != y:
            return None, f"{what} {x} vs {y}"
    if a.scalar != b.scalar:
        return None, f"scalar {a.scalar} vs {b.scalar}"
    adj_a, adj_b = _adjacency(a), _adjacency(b)
    fwd: dict[NodeId, NodeId] = {}
    back: dict[NodeId, NodeId] = {}

    def bind(x: NodeId, y: NodeId, todo: list[NodeId]) -> str | None:
        if x in fwd or y in back:
            if fwd.get(x) == y and back.get(y) == x:
                return None
            return f"node {x} met node {y} with another partner"
        if _label(a, x) != _label(b, y):
            return f"node {x} vs node {y}: label"
        fwd[x], back[y] = y, x
        todo.append(x)
        return None

    def spread(todo: list[NodeId]) -> str | None:
        while todo:
            x = todo.pop()
            y = fwd[x]
            for slot in _slots(a, x):
                fa, fb = adj_a.get(PortRef(x, *slot)), adj_b.get(PortRef(y, *slot))
                where = f"node {x} {slot[0].value} {slot[1]}"
                if (fa is None) != (fb is None):
                    return f"{where}: wired on one side only"
                if fa is None or fb is None:
                    continue
                if (fa.direction, fa.index) != (fb.direction, fb.index):
                    return f"{where}: far port differs"
                why = bind(fa.node_id, fb.node_id, todo)
                if why is not None:
                    return why
        return None

    todo: list[NodeId] = []
    for side, pairs in (
        ("input", zip(a.boundary_inputs, b.boundary_inputs, strict=True)),
        ("output", zip(a.boundary_outputs, b.boundary_outputs, strict=True)),
    ):
        for i, (ra, rb) in enumerate(pairs):
            if (ra.direction, ra.index) != (rb.direction, rb.index):
                return None, f"boundary {side} {i}: port differs"
            why = bind(ra.node_id, rb.node_id, todo)
            if why is not None:
                return None, f"boundary {side} {i}: {why}"
    why = spread(todo)
    if why is not None:
        return None, why
    rest_b = sorted(n for n in b.nodes if n not in back)
    for x in sorted(n for n in a.nodes if n not in fwd):
        if x in fwd:
            continue
        for y in rest_b:
            if y in back:
                continue
            saved = (dict(fwd), dict(back))
            todo = []
            if bind(x, y, todo) is None and spread(todo) is None:
                break
            fwd.clear()
            back.clear()
            fwd.update(saved[0])
            back.update(saved[1])
        else:
            return None, f"node {x}: no partner in the unmatched rest"
    return dict(fwd), None
