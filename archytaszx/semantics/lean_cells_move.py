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

"""Lean output for two sides whose copies are equal up to a diagram on the links
(ArchytasZX/FamCellsMove.lean): powers of F, a phase, a Z on two links.
``move_diagrams`` closes every count from three equations of the verified normaliser: the diagram
passes through a copy, and it splits off the part outside on one side and joins it on the other."""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Sequence
from dataclasses import replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.mixed import conj_phase_vector
from archytaszx.semantics.lean_cells import (
    Open,
    _Fam,
    _reads,
    expansion,
    family,
    orders,
    sides_note,
    uncut,
)
from archytaszx.semantics.lean_chainfam import LPort, _lnat
from archytaszx.semantics.lean_meet import (
    _BINDER,
    _bent,
    _diagram,
    _faces,
    _head,
    _Piece,
    _Pieces,
    _PNet,
)

FULL = 2
"""The most links that get different gates."""

PHASES = 6
"""The most phases tried on a single link."""

Word = tuple[PhaseVector | None, ...]
"""Gates on a link from its input on: a phase of a Z node, or F at None."""


def _gates(words: Sequence[Word], merge: int) -> Open:
    """The gates on each link, a phaseless Z(1 -> 1) for no gate, after a Z from ``merge`` links
    to all when that is not 0."""
    if merge:
        z = Open(
            [(0, "Z", len(words), merge)],
            {},
            [],
            [(0, True, i) for i in range(len(words))],
            [(0, False, i) for i in range(merge)],
        )
        gated = _gates(words, 0)
        return _seq(1, z, gated)
    phases: dict[int, PhaseVector] = {}
    out = Open([], phases, [], [], [])
    for word in words:
        first = len(out.nodes)
        ids = range(first, first + max(len(word), 1))
        out.nodes += [(x, "F" if word and q is None else "Z", 1, 1) for x, q in _named(ids, word)]
        phases |= {x: q for x, q in _named(ids, word) if q is not None}
        out.wires += [((x, True, 0), (x + 1, False, 0)) for x in ids[:-1]]
        out.ins.append((ids[0], False, 0))
        out.outs.append((ids[-1], True, 0))
    return out


def _named(ids: Sequence[int], word: Word) -> list[tuple[int, PhaseVector | None]]:
    return list(itertools.zip_longest(ids, word))


def _undone(word: Word) -> Word:
    """The inverse gates."""
    out: list[PhaseVector | None] = []
    for q in reversed(word):
        out += [None] * 3 if q is None else [conj_phase_vector(q, reflected=False)]
        if out[-4:] == [None] * 4:
            del out[-4:]
    return tuple(out)


def _seq(k: int, first: Open, second: Open) -> Open:
    """Lean's ``seq``: ``second`` after ``first``, its ids raised by ``k``."""

    def up(q: LPort) -> LPort:
        return (q[0] + k, *q[1:])

    phases = dict(first.phases) | {x + k: q for x, q in second.phases.items()}
    return Open(
        [*first.nodes, *((x + k, kind, no, ni) for x, kind, no, ni in second.nodes)],
        phases,
        [
            *zip(first.outs, map(up, second.ins), strict=True),
            *first.wires,
            *((up(a), up(b)) for a, b in second.wires),
        ],
        [up(q) for q in second.outs],
        list(first.ins),
    )


def _tie(d: Open, p: int) -> Open:
    """Lean's ``tie``: the first slot and the one after ``p`` more as outputs, those as inputs."""
    slots = [*d.outs, *d.ins]
    return replace(d, outs=[*slots[:1], *slots[1 + p :]], ins=slots[1 : 1 + p])


def _joint(outs: int) -> Open:
    """Lean's ``T21`` or ``T22``: a phaseless Z on two inputs."""
    slots = ([(0, out, i) for i in range(n)] for out, n in ((True, outs), (False, 2)))
    return Open([(0, "Z", outs, 2)], {}, [], *slots)


def _back(a: _Fam, words: Sequence[Word], merge: int, start: int) -> Open:
    """The part of ``a`` outside its boxes after the adjoint of ``_gates`` on the link starts."""
    starts, last = a.ends(False)
    rest = a.opened(False, starts, [*a.own(False), *last])
    nodes, wires, outs, phases = list(rest.nodes), list(rest.wires), [], dict(rest.phases)
    for at, word in zip(starts, map(_undone, words), strict=True):
        for gate in word:
            nodes.append((start, "F" if gate is None else "Z", 1, 1))
            if gate is not None:
                phases[start] = gate
            wires.append((at, (start, False, 0)))
            at = (start, True, 0)
            start += 1
        outs.append(at)
    if merge:
        nodes.append((start, "Z", merge, len(outs)))
        wires += [(at, (start, False, i)) for i, at in enumerate(outs)]
        outs = [(start, True, i) for i in range(merge)]
    return Open(nodes, phases, wires, outs, rest.ins)


def _choices(a: _Fam, b: _Fam) -> Iterator[tuple[tuple[Word, ...], int]]:
    """The gates tried on the links of ``a`` and the links of ``b`` a Z joins before them, 0 for
    none: powers of F, on a single link also a phase of the diagrams or its negative before or
    after them. Links in different numbers are always joined."""
    links = len(a.links)
    powers: list[Word] = [(None,) * t for t in range(4)]
    if links > FULL:
        joined = 0 if links == len(b.links) else len(b.links)
        yield from (((powers[t],) * links, joined) for t in ((0, 1, 3, 2) if joined else (1, 3, 2)))
        return
    ranked = sorted(
        itertools.product(powers, repeat=links),
        key=lambda t: (sum(map(bool, t)), [*map(len, t)]),
    )
    if links != len(b.links):
        yield from ((t, len(b.links)) for t in ranked)
        return
    yield from ((t, 0) for t in ranked[1:])
    if links > 1:
        yield from ((t, links) for t in ranked)
        return
    seen: list[PhaseVector] = []
    for side in (a, b):
        for x, kind, *_ in side.nodes:
            if kind == "Z" and x in side.phases:
                q = side.phases[x]
                for y in (q, conj_phase_vector(q, reflected=False)):
                    if y not in seen:
                        seen.append(y)
    for q in seen[:PHASES]:
        yield from ((((*p, q),), 0) for p in powers)
        yield from ((((q, *p),), 0) for p in powers[1:])


def _agree(dim: Dim, a: _PNet, sa: sp.Expr, b: _PNet, sb: sp.Expr) -> bool:
    """Whether the two networks are decided equal."""
    from archytaszx.semantics.decide import EqualityVerdict, decide_equal

    if _faces(a) != _faces(b):
        a, b = _bent(a), _bent(b)
    return decide_equal(_diagram(a, dim, sa), _diagram(b, dim, sb)).verdict is EqualityVerdict.EQUAL


def export_moved(a: _Fam, b: _Fam, dim: Dim, nv: str, times: str, name: str) -> str:
    """The export of two families whose cells are equal up to gates on the links."""
    if not a.links or not b.links:
        raise PathSumUnsupported("no links to move a diagram on")
    own = len(a.own(False))
    if own != len(b.own(False)) or len(a.own(True)) != len(b.own(True)):
        raise PathSumUnsupported("the copies differ in boundary legs")
    k = 1 + 4 * len(a.links) + max(x for s in (a, b) for x, *_ in s.nodes)
    for _ in orders(a, b):
        first, second = a.ends(True)
        cell_a = a.opened(True, [*first, *a.own(True)], second)
        starts, last = a.ends(False)
        rest_a = a.opened(False, starts, [*a.own(False), *last])
        first, second = b.ends(True)
        cell_b = b.opened(True, first, [*b.own(True), *second])
        starts, last = b.ends(False)
        rest_b = b.opened(False, starts, [*b.own(False), *last])
        for words, merge in _choices(a, b):
            x = _gates(words, merge)
            q = _back(a, words, merge, k - 4 * len(a.links))
            turned = Open(q.nodes, q.phases, q.wires, [*q.outs, *q.ins[:own]], q.ins[own:])
            pairs = (
                (_seq(k, x, cell_a).net(), _seq(k, cell_b, x).net()),
                (rest_a.net(), _seq(k, q, x).net()),
                (_seq(k, x, turned).net(), rest_b.net()),
            )
            if not _agree(dim, pairs[0][0], a.r, pairs[0][1], b.r):
                continue
            ways: list[tuple[tuple[_PNet, _PNet], ...]] = [pairs]
            if len(b.links) == 1:
                one = _tie(cell_b, len(b.own(True)))
                ways.append(
                    (
                        *pairs[:2],
                        (
                            _seq(2 * k, _tie(_seq(k, x, turned), own), _joint(1)).net(),
                            _seq(k, _tie(rest_b, own), _joint(1)).net(),
                        ),
                        (one.net(), _seq(k, one, _joint(2)).net()),
                    )
                )
            scalars = ((a.r, b.r), (sp.S.One, sp.S.One), (a.a, b.a), (sp.S.One, sp.S.One))
            for way, free in itertools.product(ways, (True, False)):
                pieces = _Pieces(dim, free)
                try:
                    proved = [
                        pieces.add(tag, m, u, n, v)
                        for tag, (m, n), (u, v) in zip(("PC", "PQ", "PR", "PK"), way, scalars)
                    ]
                except PathSumUnsupported:
                    continue
                return _written(a, b, x, q, k, pieces, proved, way, nv, times, name)
    raise PathSumUnsupported("no gates on the links pass through the copies")


def _written(
    a: _Fam,
    b: _Fam,
    x: Open,
    q: Open,
    k: int,
    pieces: _Pieces,
    proved: Sequence[_Piece],
    pairs: Sequence[tuple[_PNet, _PNet]],
    nv: str,
    times: str,
    name: str,
) -> str:
    """The Lean file."""
    if any(map(_reads, pieces.table.bodies)):
        raise PathSumUnsupported("a phase reads the copy index")
    notes = [
        *sides_note(a, b),
        "`main` gives their expansions equal at every index. `MX` is a diagram on the links. `PC`",
        "proves that `MX` passes through a copy of the boxes, `PQ` that the part of `FA` outside",
        "the boxes is `MQ` and then `MX`, `PR` that the part of `FB` outside is `MX` and then",
        "`MQ`, all by the normaliser; `move_diagrams` moves `MX` through the copies one by one.",
    ]
    tied = len(pairs) == 4
    if tied:
        notes[-2:] = [
            "the boxes is `MQ` and then `MX`, `PR` that the part of `FB` outside is `MX` and then",
            "`MQ` where the link of `FB` starts and ends at one value, `PK` that the link keeps",
            "its value through a copy, all by the normaliser; `move_diagrams_tied` moves `MX`",
            "through the copies one by one.",
        ]
    lines, bind, env, _ = _head("Boxes equal up to a diagram on the links", notes, pieces)
    hyp = "".join(f" {m[1]}" for m in _BINDER.finditer(bind))
    dk = "(by decide +kernel)"
    own = len(a.own(False))
    lines += [
        *family("A", a, pieces, len(pieces.table.bodies)),
        *family("B", b, pieces, len(pieces.table.bodies)),
        "/-- The diagram on the links, from those of `FB` to those of `FA`. -/",
        f"def MX : Diagram :=\n  {x.lean(pieces)}",
        "",
        "/-- The part of `FA` outside the boxes with `MX` taken off the link starts. -/",
        f"def MQ : Diagram :=\n  {q.lean(pieces)}",
        "",
    ]
    ks = [len(pair[0].net[2]) for pair in pairs]
    goals = [
        (
            f"(seq {k} MX (FA.cellO 0 0)).toNet {ks[0]}",
            f"(seq {k} (FB.cellI 0 0) MX).toNet {ks[0]}",
        ),
        (f"(FA.restI 0).toNet {ks[1]}", f"(seq {k} MQ MX).toNet {ks[1]}"),
        (f"(seq {k} MX (FamDiagram.turn MQ {own})).toNet {ks[2]}", f"(FB.restI 0).toNet {ks[2]}"),
    ]
    if tied:
        kept = f"(FamDiagram.tie (FB.cellI 0 0) {len(b.own(True))})"
        whole = f"(seq {k} MX (FamDiagram.turn MQ {own}))"
        goals[2:] = [
            (
                f"(seq {2 * k} (FamDiagram.tie {whole} {own}) FamDiagram.T21).toNet {ks[2]}",
                f"(seq {k} (FamDiagram.tie (FB.restI 0) {own}) FamDiagram.T21).toNet {ks[2]}",
            ),
            (f"{kept}.toNet {ks[3]}", f"(seq {k} {kept} FamDiagram.T22).toNet {ks[3]}"),
        ]
    for tag, piece, goal in zip(("cell", "split", "join", "keep"), proved, goals):
        lines += [
            (
                f"theorem {tag}{bind} :\n    Equal {env} {piece.left} ({goal[0]})\n"
                f"      {piece.right} ({goal[1]}) := by"
            ),
            piece.moved(goal, env),
        ]
    cell, _, join = proved[:3]
    da = _lnat([0] * len(a.links))
    if tied:
        proof = [
            f"  FamDiagram.move_diagrams_tied (da := {da})",
            f"    {' '.join([dk] * 8)}",
            f"    (k' := {2 * k}) {dk} (fun _ => rfl) (fun _ _ => rfl) {' '.join([dk] * 4)}",
            *["    (by unfold Diagram.portsOK; decide +kernel)"] * 8,
            f"    (cell{hyp}) (split{hyp}) (join{hyp}) (keep{hyp}) {times}",
        ]
    else:
        proof = [
            f"  FamDiagram.move_diagrams (da := {da}) (db := {_lnat([0] * len(b.links))})",
            f"    {' '.join([dk] * 9)}",
            f"    (fun _ _ => rfl) {' '.join([dk] * 3)}",
            *["    (by unfold Diagram.portsOK; decide +kernel)"] * 6,
            f"    (cell{hyp}) (split{hyp}) (join{hyp}) {times}",
        ]
    lines += [
        "/-- The two sides equal at every index. -/",
        f"theorem {name}{bind} ({nv} : ℕ) :",
        f"    DEqual {env} ({join.left} * ({cell.left}) ^ {times}) {expansion('A', a, times)}",
        f"      ({join.right} * ({cell.right}) ^ {times}) {expansion('B', b, times)} :=",
        *uncut(a, b, times, proof),
        "",
        "end ArchytasZX.Export",
        "",
    ]
    return "\n".join(lines)


__all__ = ["export_moved"]
