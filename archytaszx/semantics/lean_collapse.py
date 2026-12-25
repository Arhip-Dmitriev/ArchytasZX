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

"""Certificates of ``ArchytasZX.Collapse``: networks whose summed labels are all forced.

Every label gets the boundary label its Z spiders tie it to, or the value 0 of a one-legged
phaseless X spider, and its distance from there. Each network is then one product: a power of
``√d``, the Fourier entries of its edges and its other nodes on boundary labels. Two networks
are compared by the lists of those edges and nodes. The work is linear in the node count.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Sequence
from dataclasses import dataclass

CNode = tuple[str, Sequence[int], Sequence[int], int, int]
"""A node: kind, output labels, input labels, dimension index, phase index."""

CNet = tuple[Sequence[CNode], Sequence[int], Sequence[int]]
"""Nodes, summed labels and boundary labels."""

KEEPS = 256
"""The most nodes per side other than one-value spiders and Fourier edges."""


@dataclass(frozen=True)
class Reading:
    """One network's label codes (``r + 1``: boundary label ``r``, 0: the value 0), depths, edge
    keys, other nodes, and numbers of factors ``√d`` and ``1/√d``."""

    code: dict[int, int]
    depth: dict[int, int]
    edges: list[tuple[int, int]]
    keeps: list[CNode]
    up: int
    down: int


def _codes(net: CNet, z: int) -> tuple[dict[int, int], dict[int, int]] | None:
    """Each label's code and depth, found outwards from the boundary and the one-legged X
    spiders; None when a label is not reached."""
    nodes, summed, bnd = net
    code = {r: r + 1 for r in bnd}
    at: dict[int, list[int]] = defaultdict(list)
    for i, (kind, outs, ins, dim, ph) in enumerate(nodes):
        legs = [*outs, *ins]
        if kind == "Z":
            for x in legs:
                at[x].append(i)
        elif kind == "X" and len(legs) == 1 and dim == 0 and ph == z and legs[0] not in code:
            code[legs[0]] = 0
    depth = dict.fromkeys(code, 0)
    layer, seen = list(code), set[int]()
    while layer:
        reached = []
        for x in layer:
            for i in at[x]:
                if i in seen:
                    continue
                seen.add(i)
                for y in (*nodes[i][1], *nodes[i][2]):
                    if y not in code:
                        code[y], depth[y] = code[x], depth[x] + 1
                        reached.append(y)
        layer = reached
    return (code, depth) if all(x in code for x in summed) else None


def read(net: CNet, z: int) -> Reading | None:
    """``net``'s factors at the codes of its labels, in node order, with ``z`` the index of the
    zero phase; None when a summed label is free or a node has no factor."""
    nodes, _, bnd = net
    if list(bnd) != list(range(len(bnd))):
        return None
    found = _codes(net, z)
    if found is None:
        return None
    code, depth = found
    edges: list[tuple[int, int]] = []
    keeps: list[CNode] = []
    up = down = 0
    for kind, outs, ins, dim, ph in nodes:
        legs = [*outs, *ins]
        if any(x not in code for x in legs):
            return None
        cs = [code[x] for x in legs]
        if kind == "Z":
            if not cs or dim != 0 or any(c != cs[0] for c in cs):
                return None
            if ph == z:
                continue
            if cs[0] == 0:
                return None
            keeps.append(("Z", (cs[0] - 1,), (), 0, ph))
        elif kind == "X" and len(cs) == 1 and dim == 0 and ph == z and cs[0] == 0:
            up += 1
        elif kind == "F" and len(outs) == 1 and len(ins) == 1 and dim == 0:
            if 0 in cs:
                down += 1
            else:
                edges.append((min(cs) - 1, max(cs) - 1))
        else:
            if 0 in cs:
                return None
            keeps.append(
                (
                    kind,
                    tuple(code[x] - 1 for x in outs),
                    tuple(code[x] - 1 for x in ins),
                    dim,
                    ph,
                )
            )
        if len(keeps) > KEEPS:
            return None
    return Reading(code, depth, edges, keeps, up, down)


def matching(a: Reading, b: Reading) -> list[int] | None:
    """The position in ``a``'s edges of each of ``b``'s, a permutation; None when the edges or the
    other nodes differ."""
    if sorted(a.keeps, key=repr) != sorted(b.keeps, key=repr):
        return None
    if len(a.edges) != len(b.edges):
        return None
    at: dict[tuple[int, int], list[int]] = defaultdict(list)
    for i, e in enumerate(a.edges):
        at[e].append(i)
    out = []
    for e in b.edges:
        if not at[e]:
            return None
        out.append(at[e].pop())
    return out


def packed(bits: int, entries: dict[int, int]) -> int:
    """The number whose ``bits``-bit entry ``x`` is ``entries[x]``."""
    if not entries:
        return 0
    out = bytearray((bits * (max(entries) + 1) + 7) // 8 + 1)
    for x, e in entries.items():
        for i in range(bits):
            if e >> i & 1:
                p = bits * x + i
                out[p >> 3] |= 1 << (p & 7)
    return int.from_bytes(out, "little")


__all__ = ["CNet", "CNode", "Reading", "matching", "packed", "read"]
