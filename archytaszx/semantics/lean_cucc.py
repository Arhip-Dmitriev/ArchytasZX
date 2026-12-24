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

"""Lean proofs of cuccaro adder instances through the cell chain. rewrite takes a path-sum
proof export and replaces the proof of every network pair ``NL``, ``NR`` that is the cuccaro
circuit on n cells and the two-register adder spec with ``CuccInst.inst_main``
(ArchytasZX/CuccInst.lean): ``NL``'s nodes are, entry by entry in the order ``idx``, the nodes of
``cb n`` relabelled by ``tabF tbl B``, ``NR`` is ``spec n``, the remaining side conditions
by ``decide``."""

from __future__ import annotations

import re
from functools import lru_cache
from pathlib import Path

from archytaszx.semantics.lean_scalar import raised_power

Node = tuple[str, tuple[int, ...], tuple[int, ...], int, int]

_NODE = re.compile(r"⟨\.([A-Za-z]+), \[([0-9, ]*)\], \[([0-9, ]*)\], (\d+), (\d+)⟩")
_NET = re.compile(r"^def (N[LR]) : Net := (.*)$", re.MULTILINE)
_PH = re.compile(
    r"^  \| (\d+) => fun v => \(\((\[[0-9, ]*\]) : List ℕ\)\.getD v 0 : ℕ\)"
    r" / \(\((\d+) : ℕ\) : ℝ\)",
    re.MULTILINE,
)
_W = 68
_BIG = 1 << 22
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
def _cell() -> tuple[list[Node], dict[int, tuple[int, ...]]]:
    src = (
        Path(__file__).resolve().parent.parent / "lean" / "ArchytasZX" / "CuccCell.lean"
    ).read_text()
    m = re.search(r"^def NL : Net := (.*)$", src, re.MULTILINE)
    if m is None:
        raise ValueError("no cell network")
    return _net(m.group(1))[0], _phases(src)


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


def _den(src: str) -> int | None:
    """The common phase denominator, a multiple of 8, or None."""
    ds = {int(d) for _, _, d in _PH.findall(src)}
    return ds.pop() if len(ds) == 1 and next(iter(ds)) % 8 == 0 else (8 if not ds else None)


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
) -> tuple[list[int], dict[int, int]] | None:
    """The order ``idx`` of ``cb n``'s nodes along ``inst`` and the label table, or None."""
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
            return order, tbl
    return None


def _scal_eq(s: str, n: int) -> str | None:
    """A proof of ``s = rt (2 ^ (n - 1))``, or None."""
    e = n - 1
    m = e // 2
    want = 2**m
    lit = s.replace(" ", "")
    forms = (
        {f"(({want}:ℂ)*(rt2))", f"({want}:ℂ)*(rt2)"} if e % 2 else {f"(({want}:ℂ))", f"({want}:ℂ)"}
    )
    if e % 2 and want == 1:
        forms |= {"(rt2)", "((rt2))"}
    if lit not in forms:
        return None
    lemma = f"rt_pow2o {m}" if e % 2 else f"rt_pow2e {m}"
    shape = f"2 * {m} + 1" if e % 2 else f"2 * {m}"
    pw = raised_power(e)
    return (
        f"by rw [show (2 : ℕ) ^ ({n} - 1) = 2 ^ ({shape}) by {pw}norm_num, {lemma}]; {pw}norm_num"
    )


def _block(
    src: str,
    n: int,
    nr: str,
    idx: list[int],
    tbl: dict[int, int],
    s_l: str,
    s_r: str,
    s_r_proof: str,
) -> str:
    phs = _phases(src)
    k = (_den(src) or 8) // 8
    top = max(phs) if phs else 0
    tab = ", ".join("[" + ", ".join(map(str, phs.get(i, ()))) + "]" for i in range(top + 1))
    pairs = ", ".join(f"({k}, {v})" for k, v in sorted(tbl.items()))
    big = _BIG
    pw = raised_power(8 * n - 1)
    m = f"(tabF tbl {big})"
    side = [
        ("hNR", f"NR = spec {n}"),
        ("hcb", f"cbOK {n} = true"),
        ("hsp", f"specOK {n} = true"),
        ("hpk", f"pinsOK {n} = true"),
        ("hl", f"∀ e ∈ pins {n}, labDim E e.1 = 2 ^ e.2.2"),
        ("hk", "(tbl.map Prod.fst).Nodup"),
        ("hv", "(tbl.map Prod.snd).Nodup"),
        ("hb", f"∀ p ∈ tbl, p.2 < {big}"),
        ("hidx", f"idx.Perm (List.range (cb {n}).nodes.length)"),
        ("hph", f"NL.nodes.all (fun a => decide (a.ph ≤ {top})) = true"),
        ("hpl", "NL.nodes.all Node.plainKind = true"),
        (
            "hnodes",
            (
                f"NL.nodes.map (nrm E.dimv instT) = (idx.map fun i => ((cb {n}).nodes.map "
                f"(Node.rename {m})).getD i ⟨.I, [], [], 0, 0⟩).map "
                "(nrm CuccChain.E2.dimv CuccChain.cellT)"
            ),
        ),
        ("hint", f"NL.int.Perm ((cb {n}).int.map {m})"),
        ("hd", f"∀ x ∈ (cb {n}).int, labDim E ({m} x) = 2"),
        ("hbnd", "NL.bnd.Perm NR.bnd"),
        ("hb2", "∀ x ∈ NL.bnd, labDim E x = 2"),
        ("hreg", f"∀ r < 4, ∀ j < {n}, reg {n} r j ∈ NL.bnd"),
        ("h0", "0 ∈ NL.bnd"),
        ("hf0", f"{m} ({n} * 68 + 1) = 0"),
        (
            "hf",
            (
                f"∀ j < {n}, {m} (CuccChain.ai j) = reg {n} 2 j ∧ "
                f"{m} (CuccChain.ao j) = reg {n} 0 j ∧ "
                f"{m} (CuccChain.bi j) = reg {n} 3 j ∧ {m} (CuccChain.bo j) = reg {n} 1 j"
            ),
        ),
    ]
    out = [
        f"def NR : Net := {nr}",
        "",
        "/-- Phase tables by index. -/",
        f"def instT (p : ℕ) : List ℕ := ([{tab}] : List (List ℕ)).getD p []",
        "",
        f"theorem instT_phi (p : ℕ) (hp : p ≤ {top}) : Φ p = CuccChain.phF (instT p) := by",
        f"  interval_cases p <;> refine CuccChain.phF_of {k} (by norm_num) _ _ ?_ <;> decide",
        "",
        "/-- The label table from the chain to the network. -/",
        f"def tbl : List (ℕ × ℕ) := [{pairs}]",
        "",
        "/-- The chain's node order along the network. -/",
        f"def idx : List ℕ := [{', '.join(map(str, idx))}]",
        "",
    ]
    for nm, st in side:
        out += [f"theorem s_{nm} : {st} := by decide +kernel", ""]
    out += [
        f"theorem s_hE : ∀ k, 1 ≤ k → k ≤ {n} → E.dimv k = 2 ^ k := fun _ _ _ => rfl",
        "",
        "theorem s_hp0 : ∀ k, E.phase 0 k = 0 := fun _ => by simp [E, Φ]",
        "",
        "theorem s_hA : ∀ a ∈ NL.nodes, E.phase a.ph = CuccChain.phF (instT a.ph) := fun a ha =>",
        "  instT_phi a.ph (by have := List.all_eq_true.1 s_hph a ha; simpa using this)",
        "",
        "/-- The two networks are equal. -/",
        f"theorem main : Equal E ({s_l}) NL ({s_r}) NR := by",
        f"  have h := CuccInst.inst_main {n} (by norm_num) E instT NL NR tbl {big} idx",
        "    s_hNR s_hcb s_hsp s_hpk s_hE s_hp0 s_hl s_hk s_hv s_hb s_hidx s_hA",
        "    s_hpl s_hnodes s_hint s_hd s_hbnd s_hb2 s_hreg s_h0 s_hf0 s_hf",
        f"  rw [show (2 : ℂ) ^ (8 * {n} - 1) * rt 2 = ({s_l} : ℂ) by {pw}norm_num,",
        f"    ← show ({s_r} : ℂ) = rt (2 ^ ({n} - 1)) from {s_r_proof}] at h",
        "  exact h",
        "",
    ]
    return "\n".join(out)


def rewrite(source: str) -> str | None:
    """``source`` with every cuccaro network pair's proof replaced (see the module docstring),
    None when no pair is one."""
    out, changed, pos = [], False, 0
    for m in re.finditer(
        r"^namespace (ArchytasZX\.PathSumNetProof(?:\.C\d+)?)$", source, re.MULTILINE
    ):
        ns = m.group(1)
        end = source.find(f"\nend {ns}\n", m.end())
        if end < 0:
            continue
        block = source[m.end() : end]
        nets = dict(_NET.findall(block))
        main = re.search(
            r"^theorem main : Equal E \((.*)\) NL \((.*)\) NR := by$", block, re.MULTILINE
        )
        if set(nets) != {"NL", "NR"} or main is None:
            continue
        try:
            inst, _, _ = _net(nets["NL"])
            spec_nodes, _, _ = _net(nets["NR"])
        except ValueError:
            continue
        if (len(inst) - 1) % _CELL:
            continue
        n = (len(inst) - 1) // _CELL
        if n < 2 or spec_nodes != _spec(n):
            continue
        if _den(block) is None or len(_phases(block)) != len(_PH.findall(block)):
            continue
        iph = _phases(block)
        found = _align(inst, n, iph)
        s_r_proof = _scal_eq(main.group(2), n)
        if found is None or s_r_proof is None:
            continue
        idx, tbl = found
        cut = block.find("\nnoncomputable def qL0")
        if cut < 0:
            continue
        head = block[:cut]
        out.append(source[pos : m.end()])
        out.append(
            head.replace(
                "open ArchytasZX ArchytasZX.PSem",
                "open ArchytasZX ArchytasZX.PSem ArchytasZX.CuccSpec ArchytasZX.CuccInst",
                1,
            )
        )
        tail = re.search(r"\n(?=[^\s])", block[main.end() :])
        out.append(
            "\n\n" + _block(block, n, nets["NR"], idx, tbl, main.group(1), main.group(2), s_r_proof)
        )
        if tail is not None:
            out.append(block[main.end() + tail.end() :])
        pos = end
        changed = True
    if not changed:
        return None
    out.append(source[pos:])
    text = "".join(out)
    return text.replace(
        "import ArchytasZX.PathSumNetW",
        "import ArchytasZX.PathSumNetW\nimport ArchytasZX.CuccInst",
        1,
    )
