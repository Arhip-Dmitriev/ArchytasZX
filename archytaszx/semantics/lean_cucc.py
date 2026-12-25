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

"""Lean proofs of cuccaro adder instances through the cell chain. proof_lines takes the two
networks of a pair, checks that the left one is the cuccaro circuit on n cells and the right one
the two-register adder spec, and writes ``Equal`` of them by ``CuccInst.inst_lin``
(ArchytasZX/CuccLin.lean): ``NL``'s nodes are, entry by entry, ``ordN m n`` relabelled through the
table ``rdT``, undone at each label by the table ``bkT``, ``NR`` is ``spec n``, the remaining side
conditions by ``decide +kernel``."""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from functools import lru_cache
from pathlib import Path
from typing import NamedTuple

from archytaszx.semantics.lean_scalar import raised_power

Node = tuple[str, tuple[int, ...], tuple[int, ...], int, int]

_NODE = re.compile(r"⟨\.([A-Za-z]+), \[([0-9, ]*)\], \[([0-9, ]*)\], (\d+), (\d+)⟩")
_PH = re.compile(
    r"^  \| (\d+) => fun v => \(\((\[[0-9, ]*\]) : List ℕ\)\.getD v 0 : ℕ\)"
    r" / \(\((\d+) : ℕ\) : ℝ\)",
    re.MULTILINE,
)
_W = 68
_BIG = 1 << 22
_BASE_L = 1 << 16
_BASE_R = 1 << 17
_KEY = 17
_CELL = 50


def _ints(s: str) -> tuple[int, ...]:
    return tuple(int(x) for x in s.split(", ") if x)


def _net(body: str) -> tuple[list[Node], list[int], list[int]]:
    nodes = [(k, _ints(o), _ints(i), int(d), int(p)) for k, o, i, d, p in _NODE.findall(body)]
    tail = re.search(r"\], \[([0-9, ]*)\], \[([0-9, ]*)\]⟩$", body)
    if tail is None:
        raise ValueError("no label lists")
    return nodes, list(_ints(tail.group(1))), list(_ints(tail.group(2)))


@lru_cache(maxsize=1)
def _cell_source() -> tuple[tuple[list[Node], list[int], list[int]], dict[int, tuple[int, ...]]]:
    """The cell network of CuccCell.lean and its phase tables."""
    src = (
        Path(__file__).resolve().parent.parent / "lean" / "ArchytasZX" / "CuccCell.lean"
    ).read_text()
    m = re.search(r"^def NL : Net := (.*)$", src, re.MULTILINE)
    if m is None:
        raise ValueError("no cell network")
    net, phases = _net(m.group(1)), _phases(src)
    if any(a[4] and a[4] not in phases for a in net[0]):
        raise ValueError("a cell phase is not a number of eighths")
    return net, phases


def _cell() -> tuple[list[Node], dict[int, tuple[int, ...]]]:
    net, phases = _cell_source()
    return net[0], phases


def _cell_summed() -> list[int]:
    return _cell_source()[0][1]


def _phases(src: str) -> dict[int, tuple[int, ...]]:
    """Phase tables by index in eighths of a turn; entries not a whole number of eighths are
    dropped."""
    out: dict[int, tuple[int, ...]] = {}
    for k, t, d in _PH.findall(src):
        den = int(d)
        vals = [int(x) for x in t.strip("[]").split(", ") if x]
        if den % 8 == 0 and all(v % (den // 8) == 0 for v in vals):
            out[int(k)] = tuple(v // (den // 8) for v in vals)
    return out


def _g(x: int) -> int:
    t = {3: 0, 7: 1, 4: 68, 0: 69, 6: 70, 2: 71, 5: 72, 1: 73}
    if x in t:
        return t[x]
    if 65536 <= x < 65598:
        return x - 65536 + 74
    return x + 200000


def _rr(x: int) -> int:
    return 0 if x == 1 else x


def _cb(n: int) -> list[Node]:
    """``(cb n).nodes``."""
    cell, _ = _cell()
    out: list[Node] = [("X", (n * _W,), (), 1, 0)]
    for k in range(n - 1, -1, -1):
        for kind, o, i, d, p in cell:
            out.append(
                (
                    kind,
                    tuple(_rr(_g(x) + k * _W) for x in o),
                    tuple(_rr(_g(x) + k * _W) for x in i),
                    d,
                    p,
                )
            )
    return out


def _reg(n: int, r: int, j: int) -> int:
    return 1 + n * r + j


def _spec(n: int) -> list[Node]:
    """``(spec n).nodes``."""
    base = 131072
    za, zc, so = base + 2 * (n - 1), base + 2 * (n - 1) + 1, base + 2 * (n - 1) + 2

    def pa(t: int) -> int:
        return _reg(n, 2, 0) if t == 0 else base + t - 1

    def pb(t: int) -> int:
        return _reg(n, 3, 0) if t == 0 else base + (n - 1) + t - 1

    def qa(t: int) -> int:
        if t == 0:
            return _reg(n, 0, 0)
        return za if t == n - 1 else base + 2 * (n - 1) + 3 + (n - 2 - t)

    def qb(t: int) -> int:
        if t == 0:
            return _reg(n, 1, 0)
        return so if t == n - 1 else base + 2 * (n - 1) + 3 + (n - 2) + (n - 2 - t)

    out: list[Node] = [("X", (0,), (), 1, 0)]
    for p, r in ((pa, 2), (pb, 3)):
        out += [("B", (p(t),), (p(t - 1), _reg(n, r, t)), t, 1) for t in range(1, n)]
    out += [("Z", (za, zc), (pa(n - 1),), n, 0), ("X", (so,), (pb(n - 1), zc), n, 0)]
    for q, r in ((qa, 0), (qb, 1)):
        out += [("S", (q(t - 1), _reg(n, r, t)), (q(t),), t, 1) for t in range(n - 1, 0, -1)]
    return out


def _align(
    inst: list[Node], n: int, iph: dict[int, tuple[int, ...]]
) -> tuple[int, dict[int, int]] | None:
    """The cut ``m`` with ``inst`` in the order ``ordN m n`` and the label table, or None."""
    cell, cph = _cell()
    cb = _cb(n)
    if len(inst) != 1 + _CELL * n or len(cb) != len(inst):
        return None
    for m in range(1, _CELL):
        order = [0]
        for i in range(n):
            order += [1 + i * _CELL + q for q in range(m)]
        for i in range(n - 1, -1, -1):
            order += [1 + i * _CELL + q for q in range(m, _CELL)]
        tbl: dict[int, int] = {}
        ok = True
        for a, ci in zip(inst, order, strict=True):
            b = cb[ci]
            q = (ci - 1) % _CELL if ci else -1
            if a[0] != b[0] or a[3] != b[3] or len(a[1]) != len(b[1]) or len(a[2]) != len(b[2]):
                ok = False
                break
            if iph.get(a[4], ()) != (cph.get(cell[q][4], ()) if q >= 0 else ()):
                ok = False
                break
            for x, y in zip(a[1] + a[2], b[1] + b[2], strict=True):
                if tbl.setdefault(y, x) != x:
                    ok = False
                    break
            if not ok:
                break
        if ok and len(set(tbl.values())) == len(tbl):
            return m, tbl
    return None


def _power_text(s: str, k: int) -> bool:
    """Whether ``s`` is the text of ``rt 2 ^ k``."""
    lit = s.replace(" ", "")
    while lit.startswith("((") and lit.endswith("))"):
        lit = lit[1:-1]
    v = 2 ** (k // 2)
    forms = {f"({v}:ℂ)*(rt2)"} if k % 2 else {f"({v}:ℂ)"}
    if k == 1:
        forms |= {"rt2", "(rt2)"}
    return lit in forms or lit in {f"({x})" for x in forms}


def _right_scalar(n: int) -> str:
    """The proof of the right scalar being ``rt (2 ^ (n - 1))``."""
    m, odd = divmod(n - 1, 2)
    lemma = f"rt_pow2o {m}" if odd else f"rt_pow2e {m}"
    shape = f"2 * {m} + 1" if odd else f"2 * {m}"
    pw = raised_power(n - 1)
    return (
        f"by rw [show (2 : ℕ) ^ ({n} - 1) = 2 ^ ({shape}) by {pw}norm_num, {lemma}]; {pw}norm_num"
    )


def copies(nodes: int, ports: int) -> int | None:
    """The cell count of a cuccaro circuit with that many nodes and ports, or None."""
    n, rest = divmod(nodes - 1, _CELL)
    return n if rest == 0 and n >= 2 and ports == 4 * n + 1 else None


class Match(NamedTuple):
    """A recognised instance: ``n`` cells in the order ``ordN cut n``, the label table from the
    chain to the left network and the phase tables by index."""

    n: int
    cut: int
    table: dict[int, int]
    phases: dict[int, tuple[int, ...]]


def _spec_dims(n: int) -> dict[int, int]:
    """The bit count of each summed label of ``spec n``."""
    base, k = 131072, n - 1
    out = {base + i * k + t: t + 2 for i in range(2) for t in range(k)}
    out |= {base + 2 * k + i: n for i in range(3)}
    out |= {
        base + 2 * k + 3 + i * (n - 2) + (n - 2 - t): t + 1 for i in range(2) for t in range(1, k)
    }
    return out


def _ends_agree(n: int, tbl: Mapping[int, int], summed: Sequence[int]) -> bool:
    """Whether ``tbl`` takes the chain's summed labels onto ``summed`` and its boundary labels
    to the registers' bits."""
    cell = [_g(x) for x in _cell_summed()]
    chain = [n * _W, *(x + k * _W for k in range(n) for x in cell)]
    chain += [x + k * _W for k in range(n) for x in (0, 1) if x + k * _W != 1]
    if any(x not in tbl for x in chain) or sorted(tbl[x] for x in chain) != sorted(summed):
        return False
    ends = {n * _W + 1: 0}
    for label, r in ((70, 2), (71, 0), (72, 3), (73, 1)):
        ends |= {j * _W + label: _reg(n, r, j) for j in range(n)}
    return all(tbl.get(x) == y for x, y in ends.items())


def match(
    left: tuple[Sequence[str], Sequence[int]],
    right: tuple[Sequence[str], Sequence[int]],
    ports: int,
    scalars: tuple[str, str],
    phases: Sequence[tuple[str, int]],
    labs: Mapping[int, int],
) -> Match | None:
    """The instance that the arguments of :func:`proof_lines` are when every side condition of
    ``CuccInst.inst_lin`` holds, else None."""
    n = copies(len(left[0]), ports)
    if n is None or _W * n + _W > 1 << _KEY:
        return None
    parsed = []
    for texts in (left[0], right[0]):
        found = [_NODE.fullmatch(t) for t in texts]
        if None in found:
            return None
        parsed.append([(m[1], _ints(m[2]), _ints(m[3]), int(m[4]), int(m[5])) for m in found if m])
    inst, spec = parsed
    if spec != _spec(n) or list(right[1]) != list(range(_BASE_R, _BASE_R + 4 * n - 3)):
        return None
    if not _power_text(scalars[0], 16 * n - 1) or not _power_text(scalars[1], n - 1):
        return None
    if list(left[1]) != list(range(_BASE_L, _BASE_L + 64 * n)):
        return None
    if any(labs.get(x) != k for x, k in _spec_dims(n).items()):
        return None
    small = [x for x in labs if x < _BASE_R]
    if any(labs[x] != 1 for x in small) or not {*left[1], *range(ports)} <= set(small):
        return None
    vecs = [
        _PH.fullmatch(f"  | {i} => fun v => {body} / (({m} : ℕ) : ℝ)")
        for i, (body, m) in enumerate(phases, 1)
    ]
    if any(v is None or v[3] != "8" for v in vecs):
        return None
    iph = {int(v[1]): _ints(v[2].strip("[]")) for v in vecs if v is not None}
    if any(a[4] and a[4] not in iph for a in inst):
        return None
    aligned = _align(inst, n, iph)
    if aligned is None or not _ends_agree(n, aligned[1], left[1]):
        return None
    keys = [0, *range(_W, _W * n + _W)]
    if max(aligned[1].values()) >= _BIG or sorted(aligned[1]) != keys:
        return None
    return Match(n, *aligned, iph)


def pages(values: Sequence[int], bits: int) -> str:
    """The Lean table of ``values`` that ``DBridge.rdP bits`` reads."""
    nums = [
        sum(v << (bits * i) for i, v in enumerate(values[a : a + 64]))
        for a in range(0, len(values), 64)
    ]
    rows = [", ".join(f"0x{x:x}" for x in nums[a : a + 16]) for a in range(0, len(nums), 16)]
    return "[" + ", ".join(f"[{row}]" for row in rows) + "]"


def _net_line(tag: str, nodes: Sequence[str], summed: Sequence[int], ports: int) -> list[str]:
    net = f"⟨[{', '.join(nodes)}], {list(summed)}, {list(range(ports))}⟩"
    return [f"def N{tag} : Net := {net}", ""]


def proof_lines(
    left: tuple[Sequence[str], Sequence[int]],
    right: tuple[Sequence[str], Sequence[int]],
    ports: int,
    scalars: tuple[str, str],
    phases: Sequence[tuple[str, int]],
    labs: Mapping[int, int],
    name: str = "main",
) -> list[str] | None:
    """The networks ``NL``, ``NR`` (each its nodes' texts and summed labels) over ``ports``
    boundary labels and the theorem ``name : Equal`` of them at ``scalars``, None when the pair is
    not a cuccaro instance; ``phases`` and ``labs`` are those of the environment ``E``."""
    found = match(left, right, ports, scalars, phases, labs)
    if found is None:
        return None
    n, m, tbl, iph = found
    s_l, s_r = scalars
    top = len(phases)
    tab = ", ".join(str(list(iph.get(i, ()))) for i in range(top + 1))
    below = sum(1 for x in labs if x < _BASE_R)
    bits = max(tbl.values()).bit_length()
    back = {y if y < ports else y - _BASE_L + ports: x for x, y in tbl.items()}
    rd = f"(DBridge.rdP {bits} rdT)"
    bk = f"(fun y => DBridge.rdP {_KEY} bkT (DBridge.slot {ports} {_BASE_L} y))"
    side = [
        ("hNR", f"NR = spec {n}"),
        ("hsp", f"specF {n} = true"),
        ("hpk", f"pinsOK {n} = true"),
        ("hl", f"pinsL {n} {below} labs = true"),
        (
            "hr",
            f"DBridge.allB (68 * {n} + 68) (labOK {n} {_BIG} {_BASE_L}\n    {rd}\n    {bk}) = true",
        ),
        ("hph", f"NL.nodes.all (fun a => decide (a.ph ≤ {top})) = true"),
        ("hpl", "NL.nodes.all Node.plainKind = true"),
        (
            "hnodes",
            (
                f"NL.nodes.map (nrm Δ instT) = (ordN {m} {n}).map\n"
                "    fun a => nrm CuccChain.E2.dimv CuccChain.cellT\n"
                f"      (a.rename (labF {n} {_BIG} {rd}))"
            ),
        ),
        ("hint", f"NL.int = (List.range (64 * {n})).map ({_BASE_L} + ·)"),
        ("hi2", f"onesF {_BASE_R} labs NL.int = true"),
        ("hbnd", f"NL.bnd = List.range (4 * {n} + 1)"),
        ("hb2", f"onesF {_BASE_R} labs NL.bnd = true"),
        ("hf", f"bndG {n} (labF {n} {_BIG} {rd}) = true"),
    ]
    out = [
        *_net_line("L", *left, ports),
        *_net_line("R", *right, ports),
        "/-- Phase tables by index. -/",
        f"def instT (p : ℕ) : List ℕ := ([{tab}] : List (List ℕ)).getD p []",
        "",
        f"theorem instT_phi (p : ℕ) (hp : p ≤ {top}) : Φ p = CuccChain.phF (instT p) := by",
        "  interval_cases p <;> refine CuccChain.phF_of 1 (by norm_num) _ _ ?_ <;> decide",
        "",
        f"/-- The network's label at each label of the chain, {bits} bits each. -/",
        f"def rdT : List (List ℕ) := {pages([tbl.get(x, 0) for x in range(_W * n + _W)], bits)}",
        "",
        f"/-- The chain's label at each label of the network, {_KEY} bits each. -/",
        f"def bkT : List (List ℕ) := {pages([back[i] for i in range(len(back))], _KEY)}",
        "",
    ]
    for nm, st in side:
        out += [f"theorem s_{nm} : {st} := by decide +kernel", ""]
    pw = raised_power(8 * n - 1)
    return [
        *out,
        "theorem s_hp0 : ∀ k, E.phase 0 k = 0 := fun _ => by simp [E, Φ]",
        "",
        "theorem s_hA : ∀ a ∈ NL.nodes, E.phase a.ph = CuccChain.phF (instT a.ph) := fun a ha =>",
        "  instT_phi a.ph (by have := List.all_eq_true.1 s_hph a ha; simpa using this)",
        "",
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        f"  have h := CuccInst.inst_lin {n} {m} {below} {_BASE_R} {_BIG} {_BASE_L} {rd}",
        f"    {bk} (by norm_num) E instT NL NR s_hNR s_hsp s_hpk (fun _ => rfl) s_hp0 s_hl s_hr",
        "    s_hA s_hpl s_hnodes s_hint s_hi2 s_hbnd s_hb2 s_hf",
        f"  rw [show (2 : ℂ) ^ (8 * {n} - 1) * rt 2 = ({s_l} : ℂ) by {pw}norm_num,",
        f"    ← show ({s_r} : ℂ) = rt (2 ^ ({n} - 1)) from {_right_scalar(n)}] at h",
        "  exact h",
        "",
    ]
