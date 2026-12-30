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

"""Induction steps over several peeled copies: copies that meet cancel, and ``a n + b`` copies
regroup.

:func:`exposures` peels every box carrying the step index down to its hypothesis multiplicity,
each chain at its first or its last copy (:func:`~archytaszx.semantics.kernel.repeel`,
:func:`~archytaszx.semantics.kernel.peel`). The hypothesis is then read through cut wires, or
after :func:`cancelled`: the peeled copies and the unboxed nodes wired to them equal a scalar
times what the hypothesis holds in their place (a :func:`~archytaszx.semantics.kernel.congr` of
a decided lemma), the wires of that place removed by identity removal. The kernel's induction
rule closes on the other side's successor, peeled as far.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Mapping, Sequence
from contextvars import ContextVar
from types import MappingProxyType

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBoxError, index_owners, peels_first
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, NodeId, PortRef
from archytaszx.rewrite.engine import apply
from archytaszx.rewrite.match import find_identity_matches
from archytaszx.rewrite.rules_library import IDENTITY_REMOVAL
from archytaszx.semantics import kernel
from archytaszx.semantics.induction import (
    CutRegion,
    _copy_side,
    _cut_extract,
    _cut_wires,
    _end_dim,
    _interface,
    _partner_of,
    chain_cores,
    find_cut_region,
    replace_cut_region,
    rest_cut,
    scalar_ratio,
)
from archytaszx.semantics.prove import (
    _INDUCTION_ERRORS,
    InductionSide,
    induction_base,
    induction_hypothesis,
    induction_renamed,
    induction_successor,
)

MAX_CHAINS = 4
"""The most chain boxes whose end choices :func:`exposures` runs through."""

MAX_COPIES = 6
"""The most copies one box peels in a step."""

CONTRACT_NODES = 12
"""The most nodes of both sides of a lemma given to symbolic contraction."""

_ACTIVE: ContextVar[bool] = ContextVar("meeting_active", default=False)


class MeetingError(Exception):
    """Why no step over several copies was found."""


_ERRORS: tuple[type[Exception], ...] = (MeetingError, kernel.KernelError, *_INDUCTION_ERRORS)


def _offsets(d: Diagram, k: str) -> dict[BangBoxId, int]:
    """Each box carrying ``k`` with the constant term of its multiplicity, linear in ``k``."""
    out: dict[BangBoxId, int] = {}
    sym = next(
        (
            s
            for b in index_owners(d, k)
            for s in d.bang_boxes[b].multiplicity.to_sympy().free_symbols
            if s.name == k
        ),
        None,
    )
    for b in index_owners(d, k):
        expr = sp.expand(d.bang_boxes[b].multiplicity.to_sympy())
        rest = expr.subs(sym, 0)
        if not rest.is_Integer or not expr.is_polynomial(sym) or sp.degree(expr, sym) != 1:
            raise MeetingError(f"the multiplicity {expr} is not linear in {k}")
        out[b] = int(rest)
    return out


def exposures(own: Diagram, index: str, k: str) -> Iterator[kernel.Theorem]:
    """``peeled = d`` for ``peeled`` the kernel's successor of ``own`` and ``d`` with every box
    carrying ``k`` at its multiplicity in the hypothesis, per choice of the end each chain is
    peeled at."""
    if not index_owners(own, index):
        raise MeetingError(f"no box carries {index}")
    source = induction_renamed(own, index, k)
    peeled = induction_successor(own, index, k)
    if peeled is None:
        raise MeetingError("a successor has no box to peel")
    want = _offsets(induction_hypothesis(own, index, k), k)
    have = _offsets(source, k)
    if set(want) != set(have):
        raise MeetingError("the boxes of the successor and the hypothesis differ")
    copies = {b: have[b] - want[b] for b in have}
    if any(not 0 < c <= MAX_COPIES for c in copies.values()):
        raise MeetingError(f"a box peels {max(copies.values())} copies")
    chains = [b for b in have if source.bang_boxes[b].links]
    if len(chains) > MAX_CHAINS:
        raise MeetingError(f"{len(chains)} chains carry the index")
    for ends in itertools.product((False, True), repeat=len(chains)):
        firsts = frozenset(b for b, f in zip(chains, ends, strict=True) if f)
        lasts = frozenset(chains) - firsts
        flips = frozenset(b for b in lasts if peels_first(source.bang_boxes[b]))
        try:
            t = kernel.refl(peeled)
            if firsts or flips:
                t = kernel.repeel(source, k, frozenset(), flips, frozenset(), firsts)
                if not kernel._same(t.lhs, peeled):
                    raise MeetingError("the re-peel does not start at the successor")
            for _ in range(max(copies.values()) - 1):
                t = kernel.trans(t, kernel.peel(t.rhs, k, last=flips, first=firsts))
            if _offsets(t.rhs, k) != want:
                raise MeetingError("the boxes peel different numbers of copies")
        except (kernel.KernelError, BangBoxError):
            continue
        yield t


def _boxed(d: Diagram) -> frozenset[NodeId]:
    """The nodes in a box or on a boxed port."""
    out: set[NodeId] = set()
    for box in d.bang_boxes.values():
        out |= box.node_scope | {r.node_id for r in box.port_scope}
    return frozenset(out)


def _meetings(d: Diagram, copies: frozenset[NodeId]) -> list[frozenset[NodeId]]:
    """The connected sets of unboxed nodes of ``d`` that hold a node of ``copies``."""
    free = frozenset(d.nodes) - _boxed(d)
    near: dict[NodeId, set[NodeId]] = {n: set() for n in free}
    for w in d.wires:
        a, b = w.a.node_id, w.b.node_id
        if a in free and b in free:
            near[a].add(b)
            near[b].add(a)
    out: list[frozenset[NodeId]] = []
    left = set(free)
    while left:
        todo, seen = [min(left)], set[NodeId]()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo += near[n] - seen
        left -= seen
        if seen & copies:
            out.append(frozenset(seen))
    return out


def _place(
    d: Diagram, hypothesis: Diagram, region: frozenset[NodeId]
) -> tuple[CutRegion, Diagram, frozenset[NodeId]]:
    """``region`` of ``d`` as a cut region, and what ``hypothesis`` holds between the same
    ends: its own nodes of ``region``, and a phaseless Z(1 -> 1) (the returned nodes) for each
    wire between two ends."""
    cuts = _cut_wires(d, region)
    lists = (d.boundary_inputs, d.boundary_outputs)
    held = (hypothesis.boundary_inputs, hypothesis.boundary_outputs)
    if [len(x) for x in lists] != [len(x) for x in held]:
        raise MeetingError("the peeled copies hold boundary slots of their own")
    ends: list[list[PortRef]] = []
    at: dict[PortRef, PortRef] = {}
    twin: dict[PortRef, PortRef] = {}
    for refs, hrefs, side in zip(lists, held, (Direction.INPUT, Direction.OUTPUT), strict=True):
        own = [r for r in refs if r.node_id in region]
        ends.append([*own, *sorted((r for r in cuts if r.direction is side), key=PortRef.sort_key)])
        for r, h in zip(refs, hrefs, strict=True):
            if r.node_id in region:
                at[r] = h
                if h.node_id not in region:
                    twin[h] = r
    far = {p: r for r, p in cuts.items()}
    place = Diagram()
    ids: dict[NodeId, NodeId] = {}
    kept = region & frozenset(hypothesis.nodes)
    for n in sorted(kept):
        node = hypothesis.nodes[n]
        ids[n] = place.add_node(
            node.generator_type,
            [p.dim for p in node.inputs],
            [p.dim for p in node.outputs],
            phase=node.phase,
        )
    for w in hypothesis.wires:
        if w.a.node_id in kept and w.b.node_id in kept:
            place.add_wire(
                PortRef(ids[w.a.node_id], w.a.direction, w.a.index),
                PortRef(ids[w.b.node_id], w.b.direction, w.b.index),
            )
    slot: dict[PortRef, PortRef] = {}
    wires: set[NodeId] = set()

    def join(a: PortRef, b: PortRef) -> None:
        if a.direction is b.direction:
            raise MeetingError("a wire of the hypothesis joins two ends of one direction")
        dim = _end_dim(d, a)
        n = place.add_node(Z_SPIDER, [dim], [dim])
        wires.add(n)
        for r in (a, b):
            slot[r] = PortRef(n, r.direction, 0)

    for r in (*ends[0], *ends[1]):
        if r in slot:
            continue
        if r in at:
            h = at[r]
            if h.node_id in kept:
                slot[r] = PortRef(ids[h.node_id], h.direction, h.index)
            elif h in far:
                join(r, far[h])
            else:
                raise MeetingError("a slot of the region sits elsewhere in the hypothesis")
            continue
        p = cuts[r]
        q = _partner_of(hypothesis, p)
        if q is None:
            if p not in twin:
                raise MeetingError("an end of the region is open in the hypothesis")
            join(r, twin[p])
        elif q.node_id in kept:
            slot[r] = PortRef(ids[q.node_id], q.direction, q.index)
        elif q in far:
            join(r, far[q])
        else:
            raise MeetingError("an end of the region meets another node in the hypothesis")
    if any(slot[r].direction is not r.direction for r in slot):
        raise MeetingError("an end of the region changes direction in the hypothesis")
    place.set_boundary_inputs([slot[r] for r in ends[0]])
    place.set_boundary_outputs([slot[r] for r in ends[1]])
    cut = CutRegion(region, tuple(ends[0]), tuple(ends[1]), MappingProxyType(cuts))
    return cut, place, frozenset(wires)


def decided(a: Diagram, b: Diagram, contract: bool = True) -> kernel.Theorem:
    """``a = b`` by isomorphism, path sums or the decision ladder without induction, and
    without symbolic contraction unless ``contract``; MeetingError at once when the path sums
    differ."""
    from archytaszx.algebra.pathsum import PathSumError
    from archytaszx.semantics.decide import DecideError, EqualityVerdict, decide_general
    from archytaszx.semantics.pathsum_diagram import compare_path_sums

    errors: tuple[type[Exception], ...] = (PathSumError, DecideError, *_INDUCTION_ERRORS)
    try:
        return kernel.iso(a, b)
    except kernel.KernelError:
        pass
    if not (a.bang_boxes or b.bang_boxes):
        try:
            sums = compare_path_sums(a, b)
        except errors:
            pass
        else:
            if sums.status == "equal":
                return kernel.path_sum(a, b)
            if sums.status == "unequal":
                raise MeetingError(f"a lemma does not hold: {sums.reason}")
    try:
        found = decide_general(
            a,
            b,
            samples=[],
            use_induction=False,
            use_symbolic=contract and len(a.nodes) + len(b.nodes) <= CONTRACT_NODES,
            value_check=False,
        )
    except errors as exc:
        raise MeetingError(f"a lemma was not decided: {exc}") from exc
    if found.verdict is not EqualityVerdict.EQUAL:
        raise MeetingError(f"a lemma does not hold: {found.reason}")
    try:
        return kernel.from_decision(found, a, b)
    except kernel.KernelError as exc:
        raise MeetingError(f"a lemma was not proved: {exc}") from exc


def _origins(exposed: Diagram, source: Diagram, hypothesis: Diagram, k: str) -> dict[NodeId, int]:
    """The box each peeled copy node of ``exposed`` comes from, by the order the peels make
    them; empty when their number does not fit."""
    have, want = _offsets(source, k), _offsets(hypothesis, k)
    rounds = range(max(have[b] - want[b] for b in have))
    order = [b for i in rounds for b in have if have[b] - want[b] > i]
    owners = [int(b) for b in order for _ in source.bang_boxes[b].node_scope]
    made = sorted(frozenset(exposed.nodes) - frozenset(hypothesis.nodes))
    return dict(zip(made, owners, strict=True)) if len(made) == len(owners) else {}


def cancelled(
    exposed: Diagram,
    hypothesis: Diagram,
    scalars: Sequence[Scalar],
    origins: Mapping[NodeId, int],
    contract: bool = True,
) -> tuple[kernel.Theorem, frozenset[NodeId]]:
    """``exposed = d`` with every meeting (:func:`_meetings`) of copies of two boxes, or of
    copies and nodes of ``hypothesis``, that equals one of ``scalars`` times its place in
    ``hypothesis`` put there, all at once or one by one; and the copy nodes left."""
    copies = frozenset(exposed.nodes) - frozenset(hypothesis.nodes)
    parts = [
        p
        for p in _meetings(exposed, copies)
        if not (p <= copies and origins and len({origins[n] for n in p}) == 1)
    ]
    if not parts:
        raise MeetingError("no copy meets another")
    groups = [[frozenset().union(*parts)], parts] if len(parts) > 1 else [parts]
    reasons: list[str] = []
    for group in groups:
        t, left, done = kernel.refl(exposed), copies, False
        for region in group:
            for c in scalars:
                try:
                    t = _put(t, hypothesis, region, c, contract)
                except _ERRORS as exc:
                    reasons.append(str(exc))
                    continue
                left, done = left - region, True
                break
        if done:
            return t, left
    raise MeetingError("; ".join(dict.fromkeys(reasons)))


def _put(
    t: kernel.Theorem, hypothesis: Diagram, region: frozenset[NodeId], c: Scalar, contract: bool
) -> kernel.Theorem:
    """``t`` continued with ``region`` equal to ``c`` times its place in ``hypothesis``."""
    d = t.rhs
    cut, place, wires = _place(d, hypothesis, region)
    place.set_scalar(c)
    lemma = decided(_cut_extract(d, cut), place, contract)
    t = kernel.trans(t, kernel.congr(lemma, d, cut))
    made = sorted(frozenset(t.rhs.nodes) - frozenset(d.nodes))
    names = dict(zip(sorted(place.nodes), made, strict=True))
    for n in sorted(names[w] for w in wires):
        cur = t.rhs
        match = next(
            (m for m in find_identity_matches(cur, anchors=frozenset({n})) if m.node_id == n),
            None,
        )
        if match is None:
            raise MeetingError("a wire of the hypothesis is no removable identity")
        t = kernel.trans(t, kernel.rule(cur, apply(cur, IDENTITY_REMOVAL, match).step))
    return t


def _ratio(d: Diagram, index: str, k: str) -> Scalar:
    """The scalar of ``d`` at ``k + 1`` over that at ``k``."""
    return induction_renamed(d, index, k).scalar * induction_hypothesis(d, index, k).scalar ** -1


def meeting_induction(left: Diagram, right: Diagram, index: str, k: str) -> kernel.Theorem:
    """``left = right`` by the kernel's induction over ``index`` with each step over the copies
    :func:`exposures` peels, the hypothesis read directly or after :func:`cancelled`."""
    if _ACTIVE.get():
        raise MeetingError("inside another such step")
    token = _ACTIVE.set(True)
    try:
        base = decided(induction_base(left, index), induction_base(right, index))
        reasons: list[str] = []
        for contract in (False, True):
            for side in (InductionSide.START, InductionSide.GOAL):
                try:
                    with _trace.span("meeting.side", side.value):
                        return _side(left, right, index, k, base, side, contract)
                except _ERRORS as exc:
                    reasons.append(f"{side.value}: {exc}")
        raise MeetingError("; ".join(reasons))
    finally:
        _ACTIVE.reset(token)


def _side(
    left: Diagram,
    right: Diagram,
    index: str,
    k: str,
    base: kernel.Theorem,
    side: InductionSide,
    contract: bool,
) -> kernel.Theorem:
    """:func:`meeting_induction` with the hypothesis exposed on ``side``, its lemmas
    :func:`decided` under ``contract``."""
    own, other = (left, right) if side is InductionSide.START else (right, left)
    own_k, other_k = (induction_hypothesis(d, index, k) for d in (own, other))
    target = induction_successor(other, index, k)
    if target is None:
        raise MeetingError("the other successor has no box to peel")
    ratio = _ratio(other, index, k) * _ratio(own, index, k) ** -1
    scalars = [ratio] if ratio == Scalar.one() else [ratio, Scalar.one()]
    reasons: list[str] = []
    source = induction_renamed(own, index, k)
    for start in exposures(own, index, k):
        origins = _origins(start.rhs, source, own_k, k)
        for direct in (True, False):
            expose, rest = start, frozenset(start.rhs.nodes) - frozenset(own_k.nodes)
            if not direct:
                try:
                    put, rest = cancelled(start.rhs, own_k, scalars, origins, contract)
                    expose = kernel.trans(start, put)
                except _ERRORS as exc:
                    reasons.append(f"the copies do not cancel: {exc}")
                    continue
            region = frozenset(expose.rhs.nodes) - rest
            cut = find_cut_region(expose.rhs, region, own_k)
            if cut is None:
                reasons.append("the rest is not the hypothesis through cut wires")
                continue
            try:
                replaced = replace_cut_region(expose.rhs, cut, own_k, other_k)
                step = _closing(replaced, target, other, index, k, contract)
                return kernel.induction(
                    left, right, index, k, base, side, expose, region, step, cut=cut
                )
            except _ERRORS as exc:
                reasons.append(f"step: {exc}")
    raise MeetingError("; ".join(dict.fromkeys(reasons)) or "no exposure")


def _closing(
    replaced: Diagram, target: Diagram, other: Diagram, index: str, k: str, contract: bool
) -> kernel.Theorem:
    """``replaced = target`` by isomorphism or, box-free, :func:`decided`; else with ``target``
    replaced by each exposure of ``other``'s successor, by isomorphism or the parts off the
    hypothesis, then off its chain boxes (:func:`_by_rest`)."""
    try:
        return kernel.iso(replaced, target)
    except kernel.KernelError:
        pass
    if not (replaced.bang_boxes or target.bang_boxes):
        return decided(replaced, target, contract)
    other_k = induction_hypothesis(other, index, k)
    held = frozenset(other_k.nodes)
    exposed = list(exposures(other, index, k))
    for t in exposed:
        try:
            return kernel.trans(kernel.iso(replaced, t.rhs), kernel.symm(t))
        except kernel.KernelError:
            continue
    reasons: list[str] = []
    grafted = frozenset(sorted(replaced.nodes)[-len(held) :])
    for t in exposed:
        regions = [(grafted, frozenset(t.rhs.nodes) & held, other_k)]
        found = chain_cores(other_k, replaced, t.rhs, k)
        if not isinstance(found, str):
            regions.append((found[1], found[2], found[0]))
        for mine, theirs, hypothesis in regions:
            try:
                closed = _by_rest(replaced, mine, t.rhs, theirs, hypothesis, contract)
                return kernel.trans(closed, kernel.symm(t))
            except _ERRORS as exc:
                reasons.append(str(exc))
    raise MeetingError("; ".join(dict.fromkeys(reasons)) or "the sides do not meet")


def _by_rest(
    a: Diagram,
    region_a: frozenset[NodeId],
    b: Diagram,
    region_b: frozenset[NodeId],
    hypothesis: Diagram,
    contract: bool,
) -> kernel.Theorem:
    """``a = b`` when the two regions read as ``hypothesis`` through cut wires and the parts
    off them, cut ends open, are :func:`decided` equal."""
    cuts = [find_cut_region(d, r, hypothesis) for d, r in ((a, region_a), (b, region_b))]
    if cuts[0] is None or cuts[1] is None:
        raise MeetingError("a region is not the hypothesis through cut wires")
    part_a, _ = _copy_side(a, cuts[0], scalar_ratio(a.scalar, hypothesis.scalar))
    part_b, _ = _copy_side(b, cuts[1], scalar_ratio(b.scalar, hypothesis.scalar))
    if _interface(part_a) != _interface(part_b):
        raise MeetingError("the parts off the hypothesis have different interfaces")
    plugged = kernel.congr(decided(part_a, part_b, contract), a, rest_cut(a, cuts[0]))
    return kernel.trans(plugged, kernel.iso(plugged.rhs, b))


__all__ = ["MeetingError", "cancelled", "exposures", "meeting_induction"]
