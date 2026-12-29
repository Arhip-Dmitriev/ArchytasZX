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

"""Residue contraction by substitution and geometric sums, a mirror of `RefuteSym.lean`.

A plan sums out the labels a binder, splitter, Z spider or constraint fixes (delta steps) and
the labels shared by exactly two Fourier boxes (geometric steps), then contracts the remaining
labels with residue tables. With the refuter's ``sparse_all`` and no ``free_plan`` the plan
first replaces each X spider with zero phases by its divisibility constraint (X steps) and its
bindings read the boundary labels from the assignment. :func:`sym_plan` builds the plan at one
boundary assignment and :func:`sym_decls` writes its Lean declarations.
"""

from __future__ import annotations

import contextlib
import difflib
import itertools
import math
import re
from collections.abc import Callable, Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass, field, replace
from functools import partial
from typing import Any

from archytaszx.semantics.lean_net import LNet, LNode, NetUnsupported, WorkCap, _head

Ex = tuple[Any, ...]

FRESH_COUNTS: ContextVar[bool] = ContextVar("fresh_counts", default=False)
"""Whether :func:`sym_plan` counts its residue entries from 0 instead of after the caller's."""

MAX_SYM_STEPS = 4000
MAX_XSTEP = 4096
# Dense table size above which an X node with all labels of its dimension is a combination leaf.
X_COMBO_MIN = 50_000
# Dimension squared times the order `M` above which a phase-free X node takes an X step.
X_WORK_MAX = 1 << 33
# Most entries of a table over the labels of one linear form.
RESIDUES_MAX = 1 << 24
# Dimension squared above which a phase-free X node takes an X step.
SQ_TABLE = 1 << 16
# Table work of a plan above which one with X steps for every phase-free X node is compared.
TABLE_WORK_MIN = 1 << 18
# Leaf entries above which a plan is not written to compare its length.
TEXT_ENTRIES = 1 << 20
# Residue elimination entry sums above which a plan with shift steps on every shift X node is tried.
XA_WORK_MIN = 2_000_000
RUN_STEPS = 64
ERASE_CHAIN = 32
"""Erasures written against an earlier node or label list before a list is written in full."""
_GP = __import__("os").environ.get("AZX_GP") != "0"
_BSD = __import__("os").environ.get("AZX_BSD") == "1"
BSD_CHAIN = 32
"""Binding lists written as slices of the previous one before one is written in full."""
PACK_MIN = 64
"""Entries from which a state list is written packed (`unpkC`, `unpkB`)."""
PACK_CHUNK_BITS = 16384
"""Bits per chunk literal of a packed state list."""
BS_SET_STATES = 512
"""States of a plan from which delta steps are written by `sym_dstepE` with the state equation
by `rfl`, and state definitions as `noncomputable def`."""
BATCH_MIN = 16
"""Delta steps in a row written as one `sym_batch` in a plan of `BATCH_STATES` states."""
BATCH_STATES = 256
BATCH_CHUNK = 64
"""Steps of a batch per `chunkB` theorem."""
GROUP_CHUNK = 8
"""Controlled-phase groups per theorem of a geometric step in a plan with batches."""
BATCH_LAST = 128
"""Entries of a batch's last state per theorem."""
TREE_STEPS = 512
"""Leading delta, geometric and X-Fourier steps of a plan from which they are one `sym_prun` and
the last state is checked by `sym_finalT`."""
TREE_KINDS = ("D", "G", "XF", "X", "XA", "GN", "GA")
"""Step kinds of a tree run."""
SHIFT_KINDS = ("XA", "GN", "GA")
"""Step kinds whose plan runs its leading steps as one `sym_prunA`, however few."""
TREE_WORK = 120_000
"""Work per theorem of a tree run (:func:`_tree_works`); a run with more is cut into parts."""
TREE_STEP = 200
"""Work of one step of a tree run besides the expression terms it rewrites."""
LEAF_WALK_MIN = 1 << 18
# Entries from which a leaf's table is checked by several theorems, and most entries of one.
LEAF_SPLIT_MIN = 1 << 14
LEAF_CHUNK = 1 << 13
"""Child reads of a leaf check by `leafT` past which it reads its table in order (`leafW`)."""
LEAF_GEN_MIN = 1 << 10
"""Table entries from which a leaf is checked as a closed form (`leafV`, `leafSV`, `leafQV`)."""


def wide(m: int, name: str) -> str:
    """The lemma `name`, or its `W` form without `M ≤ 2 ^ 64` when ``m`` exceeds `2 ^ 64`."""
    return name + "W" if m > 1 << 64 else name


def bound(m: int) -> str:
    """The `M ≤ 2 ^ 64` argument of :func:`wide`'s lemma at ``m``, with a trailing space."""
    return "" if m > 1 << 64 else "(by norm_num) "


def prim_head(m: int) -> str:
    """`prim_of`, or `prim_ofB` at the bit length of ``m`` when ``m`` is at least `2 ^ 64`."""
    return "prim_of" if m < 1 << 64 else f"prim_ofB {m.bit_length()}"


def ev(e: Ex, t: Callable[[int], int]) -> int:
    """Mirror of `LX.eval`."""
    h = e[0]
    if h == "v":
        return t(e[1])
    if h == "c":
        return int(e[1])
    if h == "add":
        return ev(e[1], t) + ev(e[2], t)
    if h == "mul":
        return int(e[1]) * ev(e[2], t)
    if h == "div":
        return ev(e[1], t) // e[2] if e[2] else 0
    if h == "mod":
        return ev(e[1], t) % e[2] if e[2] else ev(e[1], t)
    n = e[2]
    return (n - ev(e[1], t) % n) % n if n else 0


def vars_(e: Ex) -> list[int]:
    """Mirror of `LX.vars`."""
    out: list[int] = []
    todo = [e]
    while todo:
        e = todo.pop()
        h = e[0]
        if h == "v":
            out.append(e[1])
        elif h == "add":
            todo += (e[2], e[1])
        elif h != "c":
            todo.append(e[2] if h == "mul" else e[1])
    return out


def subst(e: Ex, l: int, r: Ex) -> Ex:
    """Mirror of `LX.subst`."""
    h = e[0]
    if h == "v":
        return r if e[1] == l else e
    if h == "c":
        return e
    if h == "add":
        a, b = subst(e[1], l, r), subst(e[2], l, r)
        return e if a is e[1] and b is e[2] else ("add", a, b)
    if h == "mul":
        a = subst(e[2], l, r)
        return e if a is e[2] else ("mul", e[1], a)
    a = subst(e[1], l, r)
    return e if a is e[1] else (h, a, e[2])


def ub(e: Ex, d: Callable[[int], int]) -> int:
    """Mirror of `LX.ub`."""
    h = e[0]
    if h == "v":
        return max(d(e[1]) - 1, 0)
    if h == "c":
        return int(e[1])
    if h == "add":
        return ub(e[1], d) + ub(e[2], d)
    if h == "mul":
        return int(e[1]) * ub(e[2], d)
    if h == "div":
        return ub(e[1], d) // e[2] if e[2] else 0
    if h == "mod":
        return ub(e[1], d) if e[2] == 0 else int(e[2]) - 1
    return max(int(e[2]) - 1, 0)


def _sadd(a: Ex, b: Ex) -> Ex:
    if a[0] == "c" and b[0] == "c":
        return ("c", a[1] + b[1])
    if a == ("c", 0):
        return b
    if b == ("c", 0):
        return a
    return ("add", a, b)


def _smod0(a: Ex, k: int) -> Ex:
    if a[0] == "c":
        return ("c", a[1] % k if k else a[1])
    return ("mod", a, k)


def _smod(a: Ex, k: int) -> Ex:
    if a[0] == "c":
        return ("c", a[1] % k if k else a[1])
    if a[0] == "mod":
        return a if a[2] == k else ("mod", a, k)
    if a[0] == "add" and a[1][0] == "mul":
        return _smod0(a[2], k) if a[1][1] == k else ("mod", a, k)
    if a[0] == "add" and a[2][0] == "mul":
        return _smod0(a[1], k) if a[2][1] == k else ("mod", a, k)
    return ("mod", a, k)


def _sdiv0(a: Ex, k: int) -> Ex:
    if a[0] == "c":
        return ("c", a[1] // k if k else 0)
    if a[0] == "mod":
        return ("c", 0) if a[2] == k and k > 0 else ("div", a, k)
    return ("div", a, k)


def _sdiv(a: Ex, k: int) -> Ex:
    if a[0] in ("c", "mod"):
        return _sdiv0(a, k)
    if a[0] == "add" and a[1][0] == "mul":
        m, x, r = a[1][1], a[1][2], a[2]
        return _sadd(x, _sdiv0(r, k)) if m == k and k > 0 else ("div", a, k)
    if a[0] == "add" and a[2][0] == "mul":
        m, x, r = a[2][1], a[2][2], a[1]
        return _sadd(_sdiv0(r, k), x) if m == k and k > 0 else ("div", a, k)
    return ("div", a, k)


def _linear(e: Ex, m: int) -> tuple[dict[int, int], int] | None:
    """The coefficients and constant of ``e`` modulo ``m``, None for a quotient or a residue
    whose modulus is no multiple of ``m``."""
    h = e[0]
    if h == "v":
        return {e[1]: 1}, 0
    if h == "c":
        return {}, int(e[1]) % m
    if h == "add":
        a, b = _linear(e[1], m), _linear(e[2], m)
        if a is None or b is None:
            return None
        out = dict(a[0])
        for x, c in b[0].items():
            out[x] = (out.get(x, 0) + c) % m
        return out, (a[1] + b[1]) % m
    if h == "div":
        return None
    if h == "mul":
        k, inner = int(e[1]), _linear(e[2], m)
    elif e[2] % m:
        return None
    else:
        k, inner = 1 if h == "mod" or not e[2] else -1, _linear(e[1], m)
        if h != "mod" and not e[2]:
            return {}, 0
    if inner is None:
        return None
    return {x: k * c % m for x, c in inner[0].items()}, k * inner[1] % m


def residues(e: Ex, scope: Sequence[int], m: int) -> list[int]:
    """``e`` modulo ``m`` at every value below ``m`` of the labels ``scope``, the first label
    fastest; NetUnsupported above `RESIDUES_MAX` values."""
    if m ** len(scope) > RESIDUES_MAX:
        raise NetUnsupported(f"a table of {m}^{len(scope)} entries")
    form = _linear(e, m)
    if form is not None and form[0].keys() <= set(scope):
        vals = [form[1]]
        for x in scope:
            c = form[0].get(x, 0)
            vals = [(v + c * t) % m for t in range(m) for v in vals]
        return vals
    out = []
    for idx in range(m ** len(scope)):
        tau: dict[int, int] = {}
        rest = idx
        for x in scope:
            tau[x], rest = rest % m, rest // m
        out.append(ev(e, tau.__getitem__) % m)
    return out


def lnorm(e: Ex, u: Sequence[int] | set[int], sigma: Mapping[int, int]) -> Ex:
    """Mirror of `LX.norm`; shares every unchanged subterm of ``e``."""
    h = e[0]
    if h == "v":
        return ("c", sigma.get(e[1], 0)) if e[1] in u else e
    if h == "c":
        return e
    if h == "add":
        a, b = lnorm(e[1], u, sigma), lnorm(e[2], u, sigma)
        r = _sadd(a, b)
        return e if r[0] == "add" and r[1] is e[1] and r[2] is e[2] else r
    if h == "mul":
        a = lnorm(e[2], u, sigma)
        if a[0] == "c":
            return ("c", e[1] * a[1])
        return e if a is e[2] else ("mul", e[1], a)
    a = lnorm(e[1], u, sigma)
    if h == "div":
        r = _sdiv(a, e[2])
    elif h == "mod":
        r = _smod(a, e[2])
    else:
        n = e[2]
        r = ("c", (n - a[1] % n) % n if n else 0) if a[0] == "c" else ("neg", a, n)
    return e if r[0] == h and len(r) == 3 and r[1] is e[1] and r[2] == e[2] else r


def bt_text(bs: Sequence[tuple[int, Ex]]) -> str:
    """The `BT` term `toBT bs` reduces to, a trie on label bits, least significant first."""
    root: list[Any] = [None, None, None]
    for a, e in bs:
        node, x = root, a
        while x:
            i = 1 if x % 2 == 0 else 2
            if node[i] is None:
                node[i] = [None, None, None]
            node, x = node[i], x // 2
        if node[0] is None:
            node[0] = e

    def go(n: list[Any] | None) -> str:
        if n is None:
            return "BT.nil"
        v = "none" if n[0] is None else f"(some {text(n[0])})"
        return f"(BT.node {v} {go(n[1])} {go(n[2])})"

    return go(root if bs else None)


def text(e: Ex) -> str:
    """An expression as a Lean `LX` term."""
    h = e[0]
    if h == "v":
        return f"(LX.v {e[1]})"
    if h == "c":
        return f"(LX.c {e[1]})"
    if h == "add":
        return f"(LX.add {text(e[1])} {text(e[2])})"
    if h == "mul":
        return f"(LX.mul {e[1]} {text(e[2])})"
    return f"(LX.{h} {text(e[1])} {e[2]})"


def _pack_chunks(xs: Sequence[int]) -> tuple[int, int, str]:
    """Field width, fields per chunk and the chunk literals of ``xs``, lowest field first."""
    w = max(1, max(xs).bit_length())
    per = max(1, PACK_CHUNK_BITS // w)
    chunks = []
    for i in range(0, len(xs), per):
        n = 0
        for j, x in enumerate(xs[i : i + per]):
            n |= x << (w * j)
        chunks.append(hex(n))
    return w, per, "[" + ", ".join(chunks) + "]"


def pack_nats(name: str, xs: Sequence[int]) -> str:
    """The Lean command `pk_ns` defining ``name`` as the list ``xs``."""
    w, per, cs = _pack_chunks(xs)
    return f"pk_ns {name} {w} {per} {len(xs)} {cs}"


def _lx_tokens(e: Ex, out: list[int]) -> None:
    """Appends the postfix tokens of ``e`` read by `lxStk`."""
    h = e[0]
    if h in ("v", "c"):
        out += (0 if h == "v" else 1, e[1])
    elif h == "add":
        _lx_tokens(e[1], out)
        _lx_tokens(e[2], out)
        out += (2, 0)
    elif h == "mul":
        _lx_tokens(e[2], out)
        out += (3, e[1])
    else:
        _lx_tokens(e[1], out)
        out += ({"div": 4, "mod": 5, "neg": 6}[h], e[2])


def pack_bs(name: str, bs: Sequence[tuple[int, Ex]]) -> str:
    """The Lean command `pk_bs` defining ``name`` as the bindings ``bs``."""
    toks: list[int] = []
    for a, e in bs:
        _lx_tokens(e, toks)
        toks += (7, a)
    w, per, cs = _pack_chunks(toks)
    return f"pk_bs {name} {w} {per} {len(toks)} {cs}"


@dataclass
class State:
    """Mirror of `SSt`: bindings newest first, node indices, constraints and a constant."""

    bs: list[tuple[int, Ex]] = field(default_factory=list)
    ns: list[int] = field(default_factory=list)
    cs: list[tuple[int, Ex]] = field(default_factory=list)
    c: int = 1
    ix: dict[int, Ex] | None = field(default=None, repr=False, compare=False)

    def index(self) -> dict[int, Ex]:
        if self.ix is None:
            self.ix = {}
            for a, e in self.bs:
                self.ix.setdefault(a, e)
        return self.ix

    def texpr(self, x: int) -> Ex:
        return self.index().get(x, ("v", x))

    def bound(self, x: int) -> bool:
        return x in self.index()


@dataclass
class Plan:
    """The states and steps of a substitution contraction and its final residue tables."""

    states: list[State]
    frees: list[list[int]]
    steps: list[tuple[Any, ...]]
    leaves: list[Any]
    groups: list[list[int]]
    scopes: list[tuple[int, ...]]
    cscopes: list[tuple[int, ...]]
    final: Any
    value: int
    net: LNet | None = None
    combos: dict[int, tuple[Ex, int, list[int]]] = field(default_factory=dict)


def _legs(net: LNet, i: int) -> list[int]:
    n = net.nodes[i]
    return [*n.outs, *n.ins]


def _bun_z(kind: Any) -> bool:
    """Whether ``kind`` is `.Bun m .Z`."""
    return isinstance(kind, tuple) and kind[0] == "Bun" and kind[2] == "Z"


def _bun_x(kind: Any) -> bool:
    """Whether ``kind`` is `.Bun m .X`."""
    return isinstance(kind, tuple) and kind[0] == "Bun" and kind[2] == "X"


def _spair(
    st: State,
    net: LNet,
    dimv: Callable[[int], int],
    src: tuple[Any, ...],
    mult: Callable[[int], int] | None = None,
) -> Any:
    """Mirror of `spair`."""
    if src[0] == "zz":
        _, i, x, y = src
        n = net.nodes[i]
        if x not in _legs(net, i) or y not in _legs(net, i):
            return None
        if _head(n.kind) == "Z":
            return st.texpr(x), st.texpr(y)
        if _bun_z(n.kind) and mult is not None:
            big = dimv(n.dim) ** mult(n.kind[1])
            return ("mod", st.texpr(x), big), ("mod", st.texpr(y), big)
        return None
    _, i, pos = src
    n = net.nodes[i]
    h = _head(n.kind)
    t = dimv(n.ph)
    if h == "B" and len(n.outs) == 1 and len(n.ins) == 2:
        (k,), (a, b) = n.outs, n.ins
    elif h == "S" and len(n.outs) == 2 and len(n.ins) == 1:
        (a, b), (k,) = n.outs, n.ins
        pos = {2: 0, 0: 1, 1: 2}[pos] if pos in (0, 1, 2) else 3
    else:
        return None
    ek, ea, eb = st.texpr(k), st.texpr(a), st.texpr(b)
    if pos == 0:
        return ek, ("add", ("mul", t, ea), eb)
    if pos == 1:
        return ea, ("div", ek, t)
    if pos == 2:
        return eb, ("mod", ek, t)
    return None


def _solvep(pair: Any, l: int, d: Callable[[int], int]) -> Ex | None:
    """Mirror of `solveP`."""
    if pair is None:
        return None
    a, t = pair
    if a == ("v", l):
        return tuple(t)
    if a[0] == "mod" and a[1] == ("v", l) and a[2] == d(l):
        return tuple(t)
    if a[0] == "neg" and a[1] == ("v", l) and a[2] == d(l):
        return ("neg", t, a[2])
    return None


def _csolve(n: int, a: Ex, b: Ex, l: int, d: Callable[[int], int]) -> Ex | None:
    """Mirror of `csolve`."""
    if a == ("v", l) and n == d(l):
        return ("neg", b, n)
    if a[0] == "neg" and a[1] == ("v", l) and a[2] == n and n == d(l):
        return ("mod", b, n)
    return None


def _smul(k: int, a: Ex) -> Ex:
    return ("c", k * a[1]) if a[0] == "c" else ("mul", k, a)


def lin(e: Ex, l: int) -> tuple[int, Ex]:
    """Mirror of `LX.lin`."""
    h = e[0]
    if h == "v":
        return (1, ("c", 0)) if e[1] == l else (0, e)
    if h == "add":
        ca, ra = lin(e[1], l)
        cb, rb = lin(e[2], l)
        return ca + cb, _sadd(ra, rb)
    if h == "mul":
        ca, ra = lin(e[2], l)
        return int(e[1]) * ca, _smul(int(e[1]), ra)
    return 0, e


def coefficients(e: Ex) -> tuple[dict[int, int], set[int]]:
    """The first part of :func:`lin` for every label of ``e``, and the labels its second part
    still holds."""
    coeffs: dict[int, int] = {}
    held: set[int] = set()
    todo = [(1, e)]
    while todo:
        k, e = todo.pop()
        h = e[0]
        if h == "v":
            coeffs[e[1]] = coeffs.get(e[1], 0) + k
        elif h == "add":
            todo += ((k, e[2]), (k, e[1]))
        elif h == "mul":
            todo.append((k * int(e[1]), e[2]))
        elif h != "c":
            held.update(vars_(e))
    return coeffs, held


def ninv(n: int, c: int) -> int:
    """Mirror of `ninv`."""
    if n == 0:
        return 0
    r0, r1, s0, s1 = c % n, n, 1 % n, 0
    for _ in range(n + 1):
        if r1 == 0:
            break
        r0, r1, s0, s1 = r1, r0 % r1, s1, (s0 + r0 // r1 * (n - s1)) % n
    return (n - s0) % n


def _gsolve(n: int, e: Ex, l: int, d: Callable[[int], int]) -> Ex | None:
    """Mirror of `gsolve`."""
    c, r = lin(e, l)
    k = ninv(n, c)
    if n != d(l) or n == 0 or (c * k + 1) % n:
        return None
    return ("mod", r, n) if k == 1 else ("mod", ("mul", k, r), n)


def lin_m(e: Ex, n: int, l: int) -> tuple[int, Ex]:
    """Mirror of `LX.linM`."""
    h = e[0]
    if h == "v":
        return (1, ("c", 0)) if e[1] == l else (0, e)
    if h == "add":
        ca, ra = lin_m(e[1], n, l)
        cb, rb = lin_m(e[2], n, l)
        return ca + cb, ("add", ra, rb)
    if h == "mul":
        ca, ra = lin_m(e[2], n, l)
        return int(e[1]) * ca, ("mul", e[1], ra)
    if h == "mod" and n and e[2] % n == 0:
        return lin_m(e[1], n, l)
    if h == "neg" and n and e[2] % n == 0 and e[2] > 0:
        ca, ra = lin_m(e[1], n, l)
        return (e[2] - 1) * ca, ("mul", e[2] - 1, ra)
    return 0, e


def _gsolve_m(n: int, e: Ex, l: int, d: Callable[[int], int]) -> Ex | None:
    """Mirror of `gsolveM`."""
    c, r = lin_m(e, n, l)
    k = ninv(n, c)
    if n != d(l) or n == 0 or (c * k + 1) % n:
        return None
    return ("mod", r, n) if k == 1 else ("mod", ("mul", k, r), n)


def _solve(
    st: State,
    net: LNet,
    dimv: Any,
    d: Any,
    l: int,
    src: tuple[Any, ...],
    bare: bool = False,
    mult: Callable[[int], int] | None = None,
    wide: bool = False,
) -> Ex | None:
    """Mirror of `solve`; ``bare`` admits a constraint on one label, ``wide`` a Z spider's legs
    solved as a congruence (`solveZ`)."""
    if src[0] == "cn":
        n, e = src[1]
        if e[0] == "v" and bare:
            return _csolve(n, e, ("c", 0), l, d)
        if e[0] == "v":
            return None
        if e[0] != "add":
            return _gsolve(n, e, l, d)
        return _csolve(n, e[1], e[2], l, d) or _csolve(n, e[2], e[1], l, d) or _gsolve(n, e, l, d)
    pair = _spair(st, net, dimv, src, mult)
    out = _solvep(pair, l, d)
    if out is not None or not wide or src[0] != "zz" or pair is None:
        return out
    return _gsolve_m(d(l), ("add", pair[0], ("mul", d(l) - 1, pair[1])), l, d)


def _dmd(q: bool, e: Ex, k: int, d: Callable[[int], int]) -> Ex:
    """Mirror of `LX.dmd`."""
    if 0 < k and ub(e, d) < k:
        return ("c", 0) if q else e
    if e[0] == "add" and e[1][0] == "mul" and e[1][1] == k and 0 < k and ub(e[2], d) < k:
        return tuple(e[1][2]) if q else tuple(e[2])
    return ("div", e, k) if q else ("mod", e, k)


def _sdm(e: Ex, d: Callable[[int], int]) -> Ex:
    """Mirror of `LX.sdm`."""
    h = e[0]
    if h == "add":
        return ("add", _sdm(e[1], d), _sdm(e[2], d))
    if h == "mul":
        return ("mul", e[1], _sdm(e[2], d))
    if h in ("div", "mod"):
        return _dmd(h == "div", _sdm(e[1], d), int(e[2]), d)
    if h == "neg":
        return ("neg", _sdm(e[1], d), e[2])
    return e


def _fleg(st: State, net: LNet, i: int, l: int) -> Ex | None:
    """Mirror of `fleg`."""
    n = net.nodes[i]
    if _head(n.kind) != "F" or len(n.outs) != 1 or len(n.ins) != 1:
        return None
    eo, ei = st.texpr(n.outs[0]), st.texpr(n.ins[0])
    if eo == ("v", l) and l not in vars_(ei):
        return ei
    if ei == ("v", l) and l not in vars_(eo):
        return eo
    return None


def _lread(n: int, l: int, e: Ex) -> bool | None:
    """Mirror of `lread`."""
    if e[0] == "v":
        return False if e[1] == l else None
    if e[0] == "mod" and e[2] == n:
        return _lread(n, l, e[1])
    if e[0] == "neg" and e[2] == n:
        r = _lread(n, l, e[1])
        return None if r is None else not r
    return None


def _acoef(e: Ex, n: int, l: int) -> int | None:
    """Mirror of `LX.lcf`."""
    h = e[0]
    if h == "v":
        return 1 if e[1] == l else 0
    if h == "c":
        return 0
    if h == "add":
        a, b = _acoef(e[1], n, l), _acoef(e[2], n, l)
        return None if a is None or b is None else a + b
    if h == "mul":
        a = _acoef(e[2], n, l)
        return None if a is None else e[1] * a
    if h in ("mod", "neg") and e[2] > 0 and e[2] % n == 0:
        a = _acoef(e[1], n, l)
        return a if a is None or h == "mod" else (n - 1) * a
    return None


def _aleg(st: State, net: LNet, i: int, n: int, l: int) -> Ex | None:
    """Mirror of `aleg`."""
    nd = net.nodes[i]
    if nd.kind != "F" or len(nd.outs) != 1 or len(nd.ins) != 1:
        return None
    eo, ei = st.texpr(nd.outs[0]), st.texpr(nd.ins[0])
    for a, b in ((eo, ei), (ei, eo)):
        if l not in vars_(a):
            q = _acoef(b, n, l)
            return None if q is None else ("mul", q % n, a)
    return None


def _rebind(
    bs: Sequence[tuple[int, Ex]], l: int, r: Ex, u: set[int], sigma: Mapping[int, int]
) -> list[tuple[int, Ex]]:
    """The pairs of ``bs`` with ``l`` replaced by ``r`` and simplified, unchanged pairs shared."""
    out = []
    for b in bs:
        v = lnorm(subst(b[1], l, r), u, sigma)
        out.append(b if v is b[1] or v == b[1] else (b[0], v))
    return out


def _zinert(refuter: Any, st: State, net: LNet, i: int, n: int, l: int) -> bool:
    """Mirror of `zinB`."""
    nd = net.nodes[i]
    es = [st.texpr(x) for x in _legs(net, i)]
    if nd.kind != "Z" or not es or any(refuter.P(nd.ph, k)[0] for k in range(n)):
        return False
    if any(
        not (e == ("v", l) or (e[0] == "c" and e[1] < n) or (e[0] in ("mod", "neg") and e[2] == n))
        for e in es
    ):
        return False
    qs = [_acoef(e, n, l) for e in es]
    return all(q is not None and (q - (qs[0] or 0)) % n == 0 for q in qs)


def _ctaut(q: tuple[int, Ex]) -> bool:
    """Mirror of `ctaut`."""
    e = q[1]
    if e[0] != "add":
        return False
    a, b = (e[1], e[2]) if e[1][0] == "neg" else (e[2], e[1])
    return a[0] == "neg" and a[2] > 0 and q[0] > 0 and a[2] % q[0] == 0 and a[1] == b


def _fside(n: int, l: int, a: Ex, b: Ex) -> Ex | None:
    """Mirror of `fside`."""
    r = _lread(n, l, a)
    if r is None or l in vars_(b):
        return None
    return ("neg", b, n) if r else b


class EntryCap(Exception):
    """The leaves of a second plan hold more entries than allowed."""


def _leaf_chunks(
    name: str, head: str, args: str, trie: str, nodes: str, sc: list[int], ds: list[int], fac: str
) -> list[str]:
    """The theorem ``name`` that `leafS` holds by `leafS_chunks`: the shortest prefix of ``sc`` is
    fixed that leaves at most `LEAF_CHUNK` entries, one theorem per group of its value lists."""
    k = 1
    while k < len(sc) and math.prod(ds[k:]) > LEAF_CHUNK:
        k += 1

    def nats(xs: Sequence[int]) -> str:
        return "[" + ", ".join(map(str, xs)) + "]" if xs else "([] : List ℕ)"

    values: list[list[int]] = [[]]
    for d in reversed(ds[:k]):
        values = [[j, *vs] for vs in values for j in range(d)]
    step = max(1, LEAF_CHUNK // math.prod(ds[k:]))
    parts = [values[i : i + step] for i in range(0, len(values), step)]
    groups = [f"[{', '.join(map(nats, part))}]" for part in parts]
    pre, rest, opt = nats(sc[:k]), nats(sc[k:]), "set_option maxHeartbeats 0 in\n"
    out = [
        f"{opt}theorem {name}c{i} : ({part} : List (List ℕ)).all (leafC {args} {trie} {nodes} "
        f"{fac} {pre} {rest}) = true := by decide +kernel"
        for i, part in enumerate(groups)
    ]
    chunks = "".join(f"packs_cons {name}c{i} (" for i in range(len(groups)))
    out.append(
        f"{opt}theorem {name} : leafS {head} {nodes} {nats(sc)} {fac} = true :=\n"
        f"  leafS_chunks {head} {trie} {trie}E {nodes} {pre} {rest} {fac} (by decide +kernel)\n"
        f"    [{', '.join(groups)}] (by decide +kernel)\n    ({chunks}rfl{')' * len(groups)})"
    )
    return out


def _table_work(refuter: Any, plan: Plan) -> int:
    """The entries the kernel walks in ``plan``'s leaves: a table over several labels, before and
    after the labels it does not vary in are dropped, times its largest dimension; a leaf holding
    an X node times that node's dimension."""
    d, total = refuter.labdim, 0
    for scope in [*plan.scopes, *plan.cscopes, *(sc for sc, _tab in plan.final[0])]:
        if len(scope) > 1:
            total += math.prod(d(x) for x in scope) * max(d(x) for x in scope)
    for group, (scope, _tab) in zip(plan.groups, plan.final[0], strict=False):
        size = math.prod(d(x) for x in scope)
        nodes = [plan.net.nodes[i] for i in group] if plan.net is not None else []
        total += size * max((refuter.dimv(n.dim) for n in nodes if _head(n.kind) == "X"), default=0)
    return total


def _text_length(refuter: Any, net: LNet, sigma: Mapping[int, int], plan: Plan) -> float:
    """The length of ``plan``'s declarations, a packed elimination at the length of its chunks;
    infinite when its leaves hold more than `TEXT_ENTRIES` entries or it has none."""
    from archytaszx.semantics.lean_refute import _own_packs, _plain_length

    if sum(len(tab) for _scope, tab in plan.final[0]) > TEXT_ENTRIES:
        return math.inf
    before = dict(refuter.__dict__)
    for key in ("_res_dim", "_res_ms", "_res_idx"):
        refuter.__dict__.pop(key, None)
    refuter.sigma = sigma
    plan = replace(plan, states=list(plan.states), steps=list(plan.steps), frees=list(plan.frees))
    try:
        with _own_packs():
            return _plain_length("\n".join(sym_decls(refuter, "N0", net, plan, "E", "N0U")[0]))
    except NetUnsupported:
        return math.inf
    finally:
        refuter.__dict__.clear()
        refuter.__dict__.update(before)


def sym_plan(refuter: Any, net: LNet, sigma: Mapping[int, int]) -> Plan:
    """:func:`_capped_plan` with X steps from dimension squared `SQ_TABLE`; when it does not
    build or its :func:`_table_work` exceeds `TABLE_WORK_MIN`, the one with X steps for every
    phase-free X node instead if the first did not build or its work and its
    :func:`_text_length` are smaller; with ``refuter.value_only`` the first that builds. The
    second is given up once the leaves of its attempt with symbolic tables hold more than
    `RESIDUES_MAX` entries; when it is taken, ``refuter._other_entries`` and
    ``refuter._other_text`` are the first one's residue entries and length."""
    before = dict(refuter.__dict__)
    plan: Plan | None = None
    failure: NetUnsupported | None = None
    try:
        plan = _capped_plan(refuter, net, sigma)
    except NetUnsupported as exc:
        failure = exc
    if plan is not None and refuter.__dict__.get("value_only"):
        return plan
    work = math.inf if plan is None else _table_work(refuter, plan)
    size = math.inf
    dims = {refuter.dimv(n.dim) for n in net.nodes if _head(n.kind) == "X"}
    if work > TABLE_WORK_MIN and any(dn * dn <= SQ_TABLE for dn in dims):
        if plan is not None:
            size = _text_length(refuter, net, sigma, plan)
        after = dict(refuter.__dict__)
        refuter.__dict__.clear()
        refuter.__dict__.update(before)
        refuter.__dict__["_sq_cap"] = 0
        refuter.__dict__["_entry_cap"] = RESIDUES_MAX
        with contextlib.suppress(NetUnsupported, EntryCap):
            low = _capped_plan(refuter, net, sigma)
            if plan is None or (
                _table_work(refuter, low) < work and _text_length(refuter, net, sigma, low) < size
            ):
                refuter.__dict__.pop("_sq_cap", None)
                refuter.__dict__.pop("_entry_cap", None)
                if plan is not None:
                    most = max(
                        refuter.__dict__.get("_other_entries", 0), after.get("_res_entries", 0)
                    )
                    refuter.__dict__["_other_entries"] = most
                    most = max(refuter.__dict__.get("_other_text", 0), size)
                    refuter.__dict__["_other_text"] = most
                return low
        refuter.__dict__.clear()
        refuter.__dict__.update(after)
    if plan is None:
        assert failure is not None
        raise failure
    return plan


def _capped_plan(refuter: Any, net: LNet, sigma: Mapping[int, int]) -> Plan:
    """The substitution contraction of ``net`` at the boundary assignment ``sigma``, its residue
    entries counted from 0 under `FRESH_COUNTS`; when a residue table is too large, again with an
    X step for every phase-free X node whose dense table is above `MAX_TABLE`, else with an X
    step for every phase-free X node in the shift plan; when its residue
    eliminations take more than `XA_WORK_MIN` entry sums, the plan with a shift step on every
    shift X node instead if that takes fewer, built only when its dense residue leaf entries are
    at most the first plan's; the shift plan is compared without its states and built again
    with them when it wins. A first plan with over `XA_WORK_MIN` dense residue leaf entries
    stops before its tables, and a shift plan with a ``GA`` step and at most `XA_WORK_MIN` entry
    sums is taken there."""
    refuter.__dict__.pop("_xa_plan", None)
    refuter.__dict__.pop("_xa_same", None)
    if FRESH_COUNTS.get():
        refuter.__dict__["_res_entries"] = 0
    before = dict(refuter.__dict__)
    xbig = False
    try:
        refuter.__dict__["_dense_cap"] = XA_WORK_MIN
        try:
            plan = _sym_plan(refuter, net, sigma, False)
            refuter.__dict__.pop("_dense_cap", None)
        except WorkCap as exc:
            rest = exc.args[0]
            del exc
            refuter.__dict__.pop("_dense_cap", None)
            if not refuter.__dict__.get("_xa_same", False):
                after = dict(refuter.__dict__)
                refuter.__dict__.clear()
                refuter.__dict__.update(before)
                refuter.__dict__["_dense_cap"] = after["_dense"]
                try:
                    early = _sym_plan(refuter, net, sigma, False, True, False)
                except (NetUnsupported, WorkCap):
                    early = None
                take = (
                    early is not None
                    and any(q[0] == "GA" for q in early.steps)
                    and _work(refuter, early) <= XA_WORK_MIN
                )
                refuter.__dict__.clear()
                if take:
                    del rest
                    refuter.__dict__.update(before)
                    early = _sym_plan(refuter, net, sigma, False, True)
                    refuter.__dict__.pop("_dense", None)
                    refuter.__dict__["_xa_plan"] = True
                    return early
                refuter.__dict__.update(after)
            plan = rest()
    except NetUnsupported as exc:
        if "too large after substitution" not in str(exc):
            raise
        xbig = True
        refuter.__dict__.pop("_dense_cap", None)
        if FRESH_COUNTS.get():
            refuter.__dict__["_res_entries"] = 0
        after = dict(refuter.__dict__)
        try:
            plan = _sym_plan(refuter, net, sigma, True)
        except NetUnsupported:
            refuter.__dict__.clear()
            refuter.__dict__.update(after)
            plan = _sym_plan(refuter, net, sigma, False, True, xwide=True)
            refuter.__dict__.pop("_xa_same", None)
            refuter.__dict__.pop("_dense", None)
            refuter.__dict__["_xa_plan"] = True
            return plan
    same = refuter.__dict__.pop("_xa_same", False)
    dense = refuter.__dict__.pop("_dense", None)
    work = _work(refuter, plan)
    if work <= XA_WORK_MIN or same:
        return plan
    after = dict(refuter.__dict__)
    refuter.__dict__.clear()
    refuter.__dict__.update(before)
    refuter.__dict__["_dense_cap"] = dense
    try:
        alt = _sym_plan(refuter, net, sigma, xbig, True, False)
    except (NetUnsupported, WorkCap):
        alt = None
    if alt is not None and _work(refuter, alt) < work:
        del plan
        alt = None
        refuter.__dict__.clear()
        refuter.__dict__.update(before)
        refuter.__dict__["_dense_cap"] = dense
        alt = _sym_plan(refuter, net, sigma, xbig, True)
        refuter.__dict__.pop("_dense_cap", None)
        refuter.__dict__.pop("_dense", None)
        refuter.__dict__["_xa_plan"] = True
        return alt
    refuter.__dict__.pop("_dense_cap", None)
    refuter.__dict__.pop("_dense", None)
    refuter.__dict__.clear()
    refuter.__dict__.update(after)
    return plan


def _pinned(refuter: Any) -> bool:
    """Whether the refuter's plans read the boundary labels from the assignment."""
    return bool(getattr(refuter, "sparse_all", False) and not getattr(refuter, "free_plan", False))


def _work(refuter: Any, plan: Plan) -> int:
    """The entry sums of ``plan``'s residue eliminations: per step its new table's size times
    the summed label's dimension."""
    d = refuter.labdim
    return sum(math.prod(d(x) for x in new[0]) * d(l) for l, _ins, new in plan.final[1])


def _xshift(refuter: Any, n: Any, dn: int) -> int:
    """The ``a`` in ``1..dn-1`` with ``n``'s phase at ``k`` equal to ``M / dn * (a * k % dn)`` for
    every ``k < dn`` (mirror of `xOKa`), else 0."""
    u = refuter.M // dn
    a = refuter.P(n.ph, 1)[0] // u if dn > 1 else 0
    if not 0 < a < dn:
        return 0
    if all(refuter.P(n.ph, k)[0] == u * (a * k % dn) for k in range(dn)):
        return a
    return 0


def _silent(refuter: Any, ph: int, n: int) -> bool:
    """Whether ``refuter``'s phase ``ph`` is zero at every ``k < n``, kept per phase and order."""
    if not ph:
        return True
    seen = refuter.__dict__.setdefault("_silent", {})
    key = ph, n, refuter.M
    if key not in seen:
        seen[key] = not any(refuter.P(ph, k)[0] for k in range(n))
    return bool(seen[key])


class _Last(list):  # type: ignore[type-arg]
    """A list that keeps only its last appended element."""

    def append(self, x: Any) -> None:
        self[:] = [x]


def sum_plan(refuter: Any, net: LNet, sigma: Mapping[int, int]) -> Plan:
    """The ``xwide`` plan of :func:`_sym_plan`, every label summed by a step."""
    plan = _sym_plan(refuter, net, sigma, False, True, xwide=True)
    if plan.frees[-1]:
        raise NetUnsupported("a label is left after the geometric sums")
    refuter.__dict__.pop("_xa_same", None)
    refuter.__dict__.pop("_dense", None)
    refuter.__dict__["_xa_plan"] = True
    return plan


def _sym_plan(
    refuter: Any,
    net: LNet,
    sigma: Mapping[int, int],
    xbig: bool,
    xa: bool = False,
    keep: bool = True,
    xwide: bool = False,
) -> Plan:
    """:func:`sym_plan`, with ``xbig`` the X steps over the X nodes above `MAX_TABLE`, with
    ``xwide`` X steps over all X nodes in a plan that keeps its affine geometric steps; X steps
    on every phase-free X node whose dimension squared is above `MAX_TABLE`, or above `X_WORK_MAX`
    over the order `M`; shift steps on the shift X nodes of such a dimension, with ``xa`` on all
    of them; sets ``_xa_same`` on ``refuter`` when the ``xa`` plan would be the same plan;
    `WorkCap` when its
    dense residue leaf entries exceed ``refuter._dense_cap``, with the rest of the plan as a
    call; records them as ``refuter._dense``; with ``keep`` False its states and free lists hold
    only the last."""
    refuter.__dict__.pop("_xa_same", None)
    d = refuter.labdim
    dimv = refuter.dimv
    p, m = refuter.p, refuter.M
    bnd = list(net.bnd)
    st = State(ns=list(range(len(net.nodes))))
    free = list(dict.fromkeys(net.summed))
    fset, bset = set(free), set(bnd)
    states: list[State] = [st] if keep else _Last([st])
    frees: list[list[int]] = [list(free)] if keep else _Last([list(free)])
    steps: list[tuple[Any, ...]] = []
    pinned = _pinned(refuter)
    pu: set[int] = bset if pinned else set()
    psig: Mapping[int, int] = sigma if pinned else {}
    same = not xa
    for i in list(st.ns):
        n = net.nodes[i]
        dn = dimv(n.dim)
        if _head(n.kind) != "X" or dn <= 0 or m % dn:
            continue
        cap = refuter.__dict__.get("_sq_cap", SQ_TABLE)
        sq = dn * dn > min(refuter.MAX_TABLE, cap) or m * dn * dn > X_WORK_MAX
        big = xwide or (xbig and dn ** len(_legs(net, i)) > refuter.MAX_TABLE) or sq
        a = _xshift(refuter, n, dn) if (sq or xa) and n.ph else 0
        if not (xa or sq or a) and n.ph and _xshift(refuter, n, dn):
            same = False
        if a:
            rest = [j for j in st.ns if j != i]
            e = ("add", _xexpr(st, n, dn), ("c", a))
            st = State(list(st.bs), rest, [*st.cs, (dn, e)], st.c * dn % p)
            steps.append(("XA", i, rest, a))
            states.append(st)
            frees.append(list(free))
            continue
        if ((dn <= MAX_XSTEP) != pinned and not big) or (dn > MAX_XSTEP and n.ph):
            continue
        if not _silent(refuter, n.ph, dn):
            continue
        rest = [j for j in st.ns if j != i]
        e = _xexpr(st, n, dn)
        st = State(list(st.bs), rest, [*st.cs, (dn, e)], st.c * dn % p)
        steps.append(("X", i, rest))
        states.append(st)
        frees.append(list(free))
    for i in list(st.ns):
        n = net.nodes[i]
        dn = dimv(n.dim)
        if not _bun_x(n.kind) or len(n.outs) != 1 or n.ins:
            continue
        if not 0 < dn <= MAX_XSTEP or m % dn or not _silent(refuter, n.ph, dn):
            continue
        big = dn ** refuter.mult(n.kind[1])
        rest = [j for j in st.ns if j != i]
        st = State(list(st.bs), rest, [*st.cs, (big, _xexpr(st, n, dn))], st.c * big % p)
        steps.append(("XB", i, rest))
        states.append(st)
        frees.append(list(free))
    bare = pinned or xwide or any(s[0] == "XB" for s in steps)

    def opened(s: State, a: Ex) -> bool:
        if a[0] == "neg" and a[1][0] == "v":
            a = a[1]
        return a[0] == "v" and a[1] in fset and not s.bound(a[1])

    def ncands(s: State, i: int) -> Any:
        n = net.nodes[i]
        h = _head(n.kind)
        if h == "Z" or _bun_z(n.kind):
            L = list(dict.fromkeys(_legs(net, i)))
            for x in L:
                if not opened(s, s.texpr(x)):
                    continue
                for y in L:
                    if x != y:
                        yield ("zz", i, x, y)
        elif h in ("B", "S"):
            for pos in (0, 1, 2):
                yield ("bs", i, pos)

    def dok(s: State, l: int, src: tuple[Any, ...], wide: bool = False) -> Ex | None:
        if l not in fset or s.bound(l):
            return None
        e = _solve(s, net, dimv, d, l, src, bare, refuter.mult, wide)
        if e is None or l in vars_(e):
            return None
        if src[0] == "bs":
            if any(x not in fset and x not in bset for x in vars_(e)):
                return None
            e = _sdm(e, d)
        if any(x not in fset and x not in bset for x in vars_(e)):
            return None
        if ub(e, d) >= d(l):
            return None
        return e

    def top_label(e: Ex) -> int | None:
        if e[0] == "v":
            return int(e[1]) if bare and e[1] in fset else None
        if e[0] != "add":
            return None
        for a in (e[1], e[2]):
            if a[0] == "v" and a[1] in fset:
                return int(a[1])
            if a[0] == "neg" and a[1][0] == "v" and a[1][1] in fset:
                return int(a[1][1])
        return None

    def leg_labels(s: State, src: tuple[Any, ...]) -> list[int]:
        if src[0] == "cn":
            nq, e = src[1]
            top = top_label(e)
            out = [] if top is None else [top]
            if e[0] == "v":
                return out
            coeffs, held = coefficients(e)
            for x in dict.fromkeys(vars_(e)):
                if x == top or x not in fset or s.bound(x) or d(x) != nq:
                    continue
                if math.gcd(coeffs.get(x, 0), nq) == 1 and x not in held:
                    out.append(int(x))
            return out
        pr = _spair(s, net, dimv, src, refuter.mult)
        if pr is None:
            return []
        a = pr[0]
        if a[0] == "mod":
            a = a[1]
        if a[0] == "v":
            return [int(a[1])]
        if a[0] == "neg" and a[1][0] == "v":
            return [int(a[1][1])]
        return []

    def first(s: State, closed: bool, srcs: Any) -> tuple[Any, ...] | None:
        for src in srcs:
            for l in leg_labels(s, src):
                e = dok(s, l, src)
                if e is None:
                    continue
                if closed and any(x in fset for x in vars_(e)):
                    continue
                return ("D", l, src, e)
        return None

    memo: dict[Any, tuple[Any, ...] | None] = {}

    def delta(s: State, closed: bool, only_cn: bool = False) -> tuple[Any, ...] | None:
        for i in [] if only_cn else s.ns:
            key: Any = (closed, i, tuple(s.texpr(x) for x in _legs(net, i)))
            if key not in memo:
                memo[key] = first(s, closed, ncands(s, i))
            if memo[key] is not None:
                return memo[key]
        for q in s.cs:
            key = (closed, "cn", q)
            if key not in memo:
                memo[key] = first(s, closed, [("cn", q)])
            if memo[key] is not None:
                return memo[key]
        return None

    def geom(s: State) -> tuple[Any, ...] | None:
        mens: dict[int, list[int]] = {}
        for i in s.ns:
            for v in dict.fromkeys(v for x in _legs(net, i) for v in vars_(s.texpr(x))):
                mens.setdefault(v, []).append(i)
        cvars = {v for q in s.cs for v in vars_(q[1])}
        for l in free:
            if s.bound(l):
                continue
            ms = mens.get(l, [])
            if len(ms) != 2 or l in cvars:
                continue
            n = d(l)
            if n <= 0 or m % n:
                continue
            if any(dimv(net.nodes[i].dim) != n for i in ms):
                continue
            x, z = _fleg(s, net, ms[0], l), _fleg(s, net, ms[1], l)
            if x is None or z is None:
                continue
            return ("G", l, ms[0], ms[1], [i for i in s.ns if i not in ms], x, z)
        return None

    def xfold(s: State) -> tuple[Any, ...] | None:
        mens: dict[int, list[int]] = {}
        for i in s.ns:
            for v in dict.fromkeys(v for x in _legs(net, i) for v in vars_(s.texpr(x))):
                mens.setdefault(v, []).append(i)
        cvars = {v for q in s.cs for v in vars_(q[1])}
        for l in free:
            ms = mens.get(l, [])
            if s.bound(l) or len(ms) != 2 or l in cvars:
                continue
            n = d(l)
            if n <= 0 or m % n:
                continue
            for ix, i_f in ((ms[0], ms[1]), (ms[1], ms[0])):
                nx = net.nodes[ix]
                if nx.kind != "X" or nx.ins or len(nx.outs) != 1:
                    continue
                if s.texpr(nx.outs[0]) != ("v", l):
                    continue
                if dimv(nx.dim) != n or dimv(net.nodes[i_f].dim) != n:
                    continue
                x = _fleg(s, net, i_f, l)
                if x is None:
                    continue
                return ("XF", l, ix, i_f, [i for i in s.ns if i not in ms], x)
        return None

    def geomn(s: State) -> tuple[Any, ...] | None:
        mens: dict[int, list[int]] = {}
        for i in s.ns:
            for v in dict.fromkeys(v for x in _legs(net, i) for v in vars_(s.texpr(x))):
                mens.setdefault(v, []).append(i)
        cvars = {v for q in s.cs for v in vars_(q[1])}
        for l in free:
            ms = mens.get(l, [])
            if s.bound(l) or not ms or l in cvars:
                continue
            n = d(l)
            if n <= 0 or m % n:
                continue
            fs: list[int] = []
            xs: list[Ex] = []
            zs: list[int] = []
            for i in ms:
                node = net.nodes[i]
                if dimv(node.dim) != n:
                    break
                x = _fleg(s, net, i, l)
                if x is not None:
                    fs.append(i)
                    xs.append(x)
                    continue
                legs = _legs(net, i)
                if (
                    node.kind == "Z"
                    and legs
                    and all(s.texpr(y) == ("v", l) for y in legs)
                    and all(refuter.P(node.ph, k)[0] == 0 for k in range(n))
                ):
                    zs.append(i)
                    continue
                break
            else:
                if fs:
                    return ("GN", l, fs, zs, [i for i in s.ns if i not in ms], xs)
        return None

    def geoma(s: State) -> tuple[Any, ...] | None:
        mens: dict[int, list[int]] = {}
        for i in s.ns:
            for v in dict.fromkeys(v for x in _legs(net, i) for v in vars_(s.texpr(x))):
                mens.setdefault(v, []).append(i)
        cvars = {v for nq, e in s.cs for v in vars_(e) if (_acoef(e, nq, v) or 0) % nq}
        cvars |= {v for nq, e in s.cs for v in vars_(e) if _acoef(e, nq, v) is None}
        for l in free:
            ms = mens.get(l, [])
            n = d(l)
            if s.bound(l) or not ms or l in cvars or n <= 0 or m % n:
                continue
            if any(dimv(net.nodes[i].dim) != n for i in ms):
                continue
            zs = [i for i in ms if _zinert(refuter, s, net, i, n, l)]
            fs = [i for i in ms if i not in zs]
            xs = [_aleg(s, net, i, n, l) for i in fs]
            if all(x is not None for x in xs):
                return ("GA", l, fs, xs, zs)
        return None

    def congruent(s: State) -> tuple[Any, ...] | None:
        """A delta step from two legs of a Z spider, solved mod the label's dimension."""
        for i in s.ns:
            if net.nodes[i].kind != "Z":
                continue
            legs = list(dict.fromkeys(_legs(net, i)))
            for x, y in itertools.combinations(legs, 2):
                for l in dict.fromkeys((*vars_(s.texpr(x)), *vars_(s.texpr(y)))):
                    src = ("zz", i, x, y)
                    if (e := dok(s, l, src, True)) is not None:
                        return ("D", l, src, e)
        return None

    def gphase(s: State) -> tuple[Any, ...] | None:
        mens: dict[int, list[int]] = {}
        for i in s.ns:
            for v in dict.fromkeys(v for x in _legs(net, i) for v in vars_(s.texpr(x))):
                mens.setdefault(v, []).append(i)
        cvars = {v for q in s.cs if not _ctaut(q) for v in vars_(q[1])}
        fr = set(free)
        for l in free:
            ms = mens.get(l, [])
            if s.bound(l) or len(ms) < 3 or l in cvars:
                continue
            n = d(l)
            if n <= 0 or m % n:
                continue

            def inb(e: Ex, l: int = l) -> bool:
                return all(v != l and (v in bset or v in fr) for v in vars_(e))

            fs: list[int] = []
            fx: list[Ex] = []
            zs1: list[int] = []
            grp: dict[Ex, list[Any]] = {}
            ok = True
            for i in ms:
                node = net.nodes[i]
                h = _head(node.kind)
                legs = _legs(net, i)
                if h == "F" and len(node.outs) == 1 and len(node.ins) == 1:
                    eo, ei = s.texpr(node.outs[0]), s.texpr(node.ins[0])
                    x = _fside(n, l, eo, ei)
                    x = x if x is not None else _fside(n, l, ei, eo)
                    if x is None or dimv(node.dim) != n:
                        ok = False
                        break
                    fs.append(i)
                    fx.append(x)
                elif (
                    h == "Z"
                    and len(node.outs) == 1
                    and len(node.ins) == 1
                    and dimv(node.dim) == n
                    and _lread(n, l, s.texpr(node.outs[0])) is False
                    and _lread(n, l, s.texpr(node.ins[0])) is False
                ):
                    tz = [refuter.P(node.ph, k)[0] % m for k in range(n)]
                    a_ = next(
                        (
                            a
                            for a in range(n)
                            if all(t == m // n * (k * a) % m for k, t in enumerate(tz))
                        ),
                        None,
                    )
                    if a_ is None:
                        ok = False
                        break
                    fs.append(i)
                    fx.append(("c", a_))
                elif h == "Z" and len(legs) == 1:
                    e = s.texpr(legs[0])
                    dz = dimv(node.dim)
                    if not (
                        all(v in bset or v in fr for v in vars_(e))
                        and ub(e, d) < dz
                        and all(refuter.P(node.ph, k)[0] == 0 for k in range(dz))
                    ):
                        ok = False
                        break
                    zs1.append(i)
                elif h in ("B", "Z", "S") and len(legs) == 3 - (h == "Z"):
                    key = s.texpr(node.outs[0] if h != "S" else node.ins[0])
                    g = grp.setdefault(key, [None, None, None])
                    j = "BZS".index(h)
                    if g[j] is not None:
                        ok = False
                        break
                    g[j] = i
                else:
                    ok = False
                    break
            if not ok or not grp:
                continue
            gs: list[tuple[int, int, int, bool]] = []
            for key, (ib, iz, is_) in grp.items():
                if ib is None or iz is None or is_ is None:
                    ok = False
                    break
                nb, nz, ns_ = net.nodes[ib], net.nodes[iz], net.nodes[is_]
                if len(nb.outs) != 1 or len(nb.ins) != 2 or len(nz.outs) != 1:
                    ok = False
                    break
                if len(ns_.outs) != 2 or len(ns_.ins) != 1:
                    ok = False
                    break
                c, r = s.texpr(nb.ins[0]), s.texpr(nb.ins[1])
                o, r2 = s.texpr(ns_.outs[0]), s.texpr(ns_.outs[1])
                dz = dimv(nz.dim)
                tab = [refuter.P(nz.ph, k)[0] % m for k in range(dz)] if dz == 2 * n else []
                sg = next(
                    (
                        g
                        for g in (False, True)
                        if tab
                        and all(
                            t == m // n * (k % n * (k // n if g else (n - (k // n) % n) % n)) % m
                            for k, t in enumerate(tab)
                        )
                    ),
                    None,
                )
                if (
                    sg is None
                    or (dimv(nb.dim), dimv(nb.ph), dimv(ns_.dim), dimv(ns_.ph)) != (2, n, 2, n)
                    or key != ("add", ("mul", n, c), r)
                    or s.texpr(nz.ins[0]) != key
                    or _lread(n, l, r2) is not False
                    or _lread(n, l, r) is not False
                    or not (inb(c) and inb(o) and ub(c, d) <= 1 and ub(o, d) <= 1)
                ):
                    ok = False
                    break
                gs.append((ib, iz, is_, sg))
            if not ok:
                continue
            xs = fx + [
                s.texpr(net.nodes[ib].ins[0]) if sg else ("neg", s.texpr(net.nodes[ib].ins[0]), n)
                for ib, _, _, sg in gs
            ]
            tot: Ex = ("c", 0)
            for x in reversed(xs):
                tot = ("add", x, tot)
            cs_new = [
                (
                    2,
                    (
                        "add",
                        s.texpr(net.nodes[b].ins[0]),
                        ("neg", s.texpr(net.nodes[c].outs[0]), 2),
                    ),
                )
                for b, _, c, _ in gs
            ]
            cs_new.append((n, tot))
            return ("GP", l, ms, [i for i in s.ns if i not in ms], cs_new, fs, zs1, gs, fx)
        return None

    affine = not xbig and not pinned
    while free and len(steps) < MAX_SYM_STEPS:
        step = (
            delta(st, True) or delta(st, False, True) or geom(st) or xfold(st) or delta(st, False)
        ) or (gphase(st) if _GP and not any(q[0] == "GA" for q in steps) else None)
        if step is None and xa:
            step = geomn(st)
        if step is None and affine and all(q[0] in TREE_KINDS for q in steps):
            step = geoma(st) if xa else None
            if step is None and xwide:
                step = congruent(st)
            same = same and (xa or geoma(st) is None)
        if step is None:
            same = same and geomn(st) is None
            break
        l = step[1]
        if step[0] == "XF":
            _, _, ix, _, rest, x = step
            nx = net.nodes[ix]
            net = replace(net, nodes=(*net.nodes, LNode("Z", nx.outs, (), nx.dim, nx.ph)))
            k = len(net.nodes) - 1
            st = State(
                list(st.bs), [k, *rest], [*st.cs, (d(l), ("add", ("v", l), x))], st.c * d(l) % p
            )
            steps.append(step)
            states.append(st)
            frees.append(list(free))
            continue
        if step[0] == "D":
            e = step[3]
            st = State(
                [(l, lnorm(e, pu, psig)), *_rebind(st.bs, l, e, pu, psig)],
                list(st.ns),
                _rebind(st.cs, l, e, pu, psig),
                st.c,
            )
        elif step[0] == "GP":
            kept = [q for q in st.cs if l not in vars_(q[1])]
            st = State(list(st.bs), list(step[3]), [*kept, *step[4]], st.c * d(l) % p)
        elif step[0] == "GA":
            zero: Ex = ("c", 0)
            asum: Ex = zero
            for x in reversed(step[3]):
                asum = ("add", x, asum)
            st = State(
                [(l, zero), *_rebind(st.bs, l, zero, pu, psig)],
                list(st.ns),
                [*_rebind(st.cs, l, zero, pu, psig), (d(l), lnorm(asum, pu, psig))],
                st.c * d(l) % p,
            )
        elif step[0] == "GN":
            fsum: Ex = ("c", 0)
            for x in reversed(step[5]):
                fsum = ("add", x, fsum)
            if any(q[0] == "GA" for q in steps):
                fsum = lnorm(fsum, pu, psig)
            st = State(list(st.bs), list(step[4]), [*st.cs, (d(l), fsum)], st.c * d(l) % p)
        else:
            _, _, _, _, rest, x, z = step
            st = State(list(st.bs), list(rest), [*st.cs, (d(l), ("add", x, z))], st.c * d(l) % p)
        free.remove(l)
        fset.discard(l)
        steps.append(step)
        states.append(st)
        frees.append(list(free))
    if same:
        refuter.__dict__["_xa_same"] = True
    zsts = _zsteps(refuter, net, sigma, st, free, bset) if xbig else []
    if zsts:
        for zstep, zst in zsts:
            st = zst
            steps.append(zstep)
            states.append(st)
            frees.append(list(free))
        u0 = set(net.bnd)

        def worst(s: State) -> int:
            scs = [
                [v for x in _legs(net, i) for v in vars_(lnorm(s.texpr(x), u0, sigma))]
                for i in s.ns
            ]
            scs += [vars_(lnorm(e, u0, sigma)) for _, e in s.cs]
            return int(max([math.prod(d(x) for x in set(sc)) for sc in scs] + [1]))

        def dapply(s: State, l: int, e: Ex) -> State:
            return State(
                [
                    (l, lnorm(e, pu, psig)),
                    *((a, lnorm(subst(v, l, e), pu, psig)) for a, v in s.bs),
                ],
                list(s.ns),
                [(nq, lnorm(subst(v, l, e), pu, psig)) for nq, v in s.cs],
                s.c,
            )

        def dokm(s: State, l: int, q: tuple[int, Ex]) -> Ex | None:
            if l not in fset or s.bound(l):
                return None
            e = _gsolve_m(q[0], q[1], l, d)
            if e is None or l in vars_(e):
                return None
            if any(x not in fset and x not in bset for x in vars_(e)):
                return None
            return None if ub(e, d) >= d(l) else e

        while len(steps) < MAX_SYM_STEPS:
            best: tuple[int, int, tuple[Any, ...], State] | None = None
            for q in st.cs:
                for l in dict.fromkeys(vars_(q[1])):
                    for kind in ("D", "DM"):
                        ge = dok(st, l, ("cn", q)) if kind == "D" else dokm(st, l, q)
                        if ge is None:
                            continue
                        s2 = dapply(st, l, ge)
                        w = worst(s2)
                        if best is None or w < best[0]:
                            src = ("cn", q) if kind == "D" else q
                            best = (w, l, (kind, l, src, ge), s2)
            if best is None:
                break
            _, l, dstep, st = best
            free.remove(l)
            fset.discard(l)
            steps.append(dstep)
            states.append(st)
            frees.append(list(free))
    plan = _finish(refuter, net, sigma, st, states, frees, steps, free, xbig)
    if plan.combos and any(q[0] == "GA" for q in steps):
        raise NetUnsupported("an affine geometric step in a plan without a tree run")
    return plan


def _zsteps(
    refuter: Any,
    net: LNet,
    sigma: Mapping[int, int],
    st: State,
    free: list[int],
    bset: set[int],
) -> list[tuple[tuple[Any, ...], State]]:
    """Mirror of `zOK` and `zapply` on each Z node with zero phases whose residue table is
    above `MAX_TABLE`, in order."""
    d = refuter.labdim
    u = set(net.bnd)
    ok = set(free) | bset
    out = []
    for i in list(st.ns):
        n = net.nodes[i]
        dn = refuter.dimv(n.dim)
        legs = _legs(net, i)
        if n.kind != "Z" or dn <= 0 or not legs:
            continue
        if not _silent(refuter, n.ph, dn):
            continue
        es = [st.texpr(x) for x in legs]
        if any(x not in ok for e in es for x in vars_(e)) or any(ub(e, d) >= dn for e in es):
            continue
        sc = dict.fromkeys(x for e in es for x in vars_(lnorm(e, u, sigma)))
        if math.prod(d(x) for x in sc) <= refuter.MAX_TABLE:
            continue
        rest = [j for j in st.ns if j != i]
        new = [(dn, ("add", e, ("mul", dn - 1, es[0]))) for e in es[1:]]
        st = State(list(st.bs), rest, [*st.cs, *new], st.c)
        out.append((("Z", i, rest), st))
    return out


def _xexpr(st: State, n: Any, d: int) -> Ex:
    """Mirror of `xexpr`."""
    es = [st.texpr(x) for x in n.outs]
    es += [st.texpr(x) if d == 2 else ("mul", d - 1, st.texpr(x)) for x in n.ins]
    out: Ex = ("c", 0)
    for e in reversed(es):
        out = ("add", e, out)
    return out


def _finish(
    refuter: Any,
    net: LNet,
    sigma: Mapping[int, int],
    st: State,
    states: list[State],
    frees: list[list[int]],
    steps: list[tuple[Any, ...]],
    free: list[int],
    xbig: bool = False,
) -> Plan:
    """The residue tables of the last state over the labels left, a mirror of `leafS`,
    `leafQ` and `kleaf`, and their elimination; with ``xbig`` an X node above `MAX_TABLE`
    whose labels share its dimension a mirror of `leafL`."""
    d = refuter.labdim
    p = refuter.p
    u = set(net.bnd)

    def scope_of(es: Sequence[Ex]) -> tuple[int, ...]:
        return tuple(dict.fromkeys(x for e in es for x in vars_(lnorm(e, u, sigma))))

    def table(scope: Sequence[int], entry: Callable[[Callable[[int], int]], int]) -> list[int]:
        dims = [d(x) for x in scope]
        size = math.prod(dims)
        if size > refuter.MAX_TABLE:
            raise NetUnsupported("a residue table is too large after substitution")
        out = []
        for idx in range(size):
            tau, rest = {}, idx
            for x, dx in zip(scope, dims, strict=True):
                tau[x], rest = rest % dx, rest // dx

            def at(y: int, tau: dict[int, int] = tau) -> int:
                return sigma.get(y, 0) if y in u else tau.get(y, 0)

            out.append(entry(at))
        return out

    by_scope: dict[frozenset[int], tuple[tuple[int, ...], list[int]]] = {}
    for i in st.ns:
        sc = scope_of([st.texpr(x) for x in _legs(net, i)])
        by_scope[frozenset([i])] = (sc, [i])
    groups = [g for _, g in by_scope.values()]
    scopes = [sc for sc, _ in by_scope.values()]
    dense = sum(math.prod(d(x) for x in sc) for sc in scopes)
    dense += sum(math.prod(d(x) for x in scope_of([e])) for _nq, e in st.cs)
    cap = refuter.__dict__.get("_dense_cap")
    refuter.__dict__["_dense"] = dense
    if xbig and dense > refuter.__dict__.get("_entry_cap", math.inf):
        raise EntryCap
    if cap is not None and dense > cap:
        raise WorkCap(partial(_finish, refuter, net, sigma, st, states, frees, steps, free, xbig))
    cscopes: list[tuple[int, ...]] = []
    leaves = []
    combos: dict[int, tuple[Ex, int, list[int]]] = {}
    for gi, (sc, g) in enumerate(by_scope.values()):
        n0 = net.nodes[g[0]]
        dn = refuter.dimv(n0.dim)
        if (
            n0.kind == "X"
            and dn > 0
            and refuter.M % dn == 0
            and (
                math.prod(d(x) for x in sc) > refuter.MAX_TABLE
                if xbig
                else X_COMBO_MIN < math.prod(d(x) for x in sc) <= refuter.MAX_TABLE
            )
            and all(d(x) == dn for x in sc)
        ):
            ce = lnorm(_xexpr(st, n0, dn), u, sigma)
            tab = [refuter.tensor_res(n0.kind, dn, n0.ph, [s], []) for s in range(dn)]
            combos[gi] = (ce, dn, tab)
            dense = [tab[v] for v in residues(ce, sc, dn)]
            leaves.append((tuple(sc), dense))
            continue
        if (
            xbig
            and n0.kind == "F"
            and len(n0.outs) == 1
            and len(n0.ins) == 1
            and dn > 0
            and refuter.M % dn == 0
            and math.prod(d(x) for x in sc) > refuter.MAX_TABLE
            and all(d(x) == dn for x in sc)
        ):
            e1 = lnorm(st.texpr(n0.outs[0]), u, sigma)
            e2 = lnorm(st.texpr(n0.ins[0]), u, sigma)
            ftab = [
                refuter.tensor_res(n0.kind, dn, n0.ph, [a], [b])
                for a in range(dn)
                for b in range(dn)
            ]
            combos[gi] = (("pair", e1, e2), dn, ftab)
            fdense = [
                ftab[a * dn + b]
                for a, b in zip(residues(e1, sc, dn), residues(e2, sc, dn), strict=True)
            ]
            leaves.append((tuple(sc), fdense))
            continue
        legs_of = [(net.nodes[i], [(x, st.texpr(x)) for x in _legs(net, i)]) for i in reversed(g)]

        def group_entry(at: Callable[[int], int], legs_of: list[Any] = legs_of) -> int:
            acc = 1
            for n, exprs in legs_of:
                vals = {x: ev(e, at) for x, e in exprs}
                acc = refuter.node_res(n, vals) * acc % p
            return acc

        leaves.append(_reduce(sc, table(sc, group_entry), d))
    for nq, e in st.cs:

        def cons_entry(at: Callable[[int], int], nq: int = nq, e: Ex = e) -> int:
            return 1 if ev(e, at) % nq == 0 else 0

        sc = scope_of([e])
        cscopes.append(sc)
        if (
            xbig
            and nq > 0
            and math.prod(d(x) for x in sc) > refuter.MAX_TABLE
            and all(d(x) == nq for x in sc)
        ):
            ce = lnorm(e, u, sigma)
            tab = [1] + [0] * (nq - 1)
            combos[len(groups) + len(cscopes) - 1] = (ce, nq, tab)
            dense = [tab[v] for v in residues(ce, sc, nq)]
            leaves.append((tuple(sc), dense))
            continue
        leaves.append(_reduce(sc, table(sc, cons_entry), d))
    leaves.append(((), [st.c % p]))
    plan = refuter.res_sorted(*refuter.res_eliminate(leaves, free))
    if combos:
        refuter.__dict__["_combo_fac"] = {id(plan[0][gi]) for gi in combos}
        refuter.__dict__["_combo_lin"] = {
            id(plan[0][gi]): (tuple(plan[0][gi][0]), text(ce), ce, dn, tab)
            for gi, (ce, dn, tab) in combos.items()
            if ce[0] != "pair"
        }
    value = refuter.res_final(plan[2], sigma)
    return Plan(states, frees, steps, plan[0], groups, scopes, cscopes, plan, value, net, combos)


def _reduce(
    scope: Sequence[int], tab: list[int], d: Callable[[int], int]
) -> tuple[tuple[int, ...], list[int]]:
    """The table restricted to the labels of `scope` it varies in, first label least
    significant."""
    scope, dims = list(scope), [d(x) for x in scope]
    k = 0
    while k < len(scope):
        inner = math.prod(dims[:k])
        dk = dims[k]
        block = inner * dk
        if all(tab[i] == tab[i % inner + (i // block) * block] for i in range(len(tab))):
            tab = [tab[i] for i in range(len(tab)) if (i // inner) % dk == 0]
            del scope[k], dims[k]
        else:
            k += 1
    return tuple(scope), tab


ONE_SEG = ("G", "GN", "GP", "XF", "Z", "DM", "XA")
"""Step kinds that are a segment of their own."""


def _segments(steps: Sequence[tuple[Any, ...]], pinned: bool) -> list[tuple[int, int]]:
    """The steps as ranges ``(a, b)``: with ``pinned`` the runs of at most `RUN_STEPS` delta and
    X steps between geometric steps, else one step each."""
    out: list[tuple[int, int]] = []
    k = 0
    while k < len(steps):
        b = k + 1
        if pinned and steps[k][0] not in ONE_SEG:
            while b < len(steps) and steps[b][0] not in ONE_SEG and b - k < RUN_STEPS:
                b += 1
        out.append((k, b))
        k = b
    return out


def _read(e: Ex, f: Callable[[int], Ex]) -> Ex:
    """Mirror of `LX.bind`: ``e`` with each label ``x`` replaced by ``f(x)``."""
    h = e[0]
    if h == "v":
        return f(e[1])
    if h == "c":
        return e
    if h == "add":
        return ("add", _read(e[1], f), _read(e[2], f))
    if h == "mul":
        return ("mul", e[1], _read(e[2], f))
    return (h, _read(e[1], f), e[2])


def _batch_sources(net: LNet, plan: Plan, a: int, b: int) -> list[int] | None:
    """The sources of the delta steps ``a`` to ``b`` as `mkB` reads them, or None when
    `batchS` or `batchE` would not hold."""
    st, end = plan.states[a], plan.states[b]
    at = {plan.steps[k][1]: (k, plan.steps[k][3]) for k in range(a, b)}
    free, bnd = plan.frees[a], set(net.bnd)
    known = bnd | set(free)
    if (
        len(at) != b - a
        or len(set(free)) != len(free)
        or not known.issuperset(at)
        or bnd & set(at)
        or any(l in st.index() for l in at)
        or end.ns != st.ns
        or end.c != st.c
        or len(end.cs) != len(st.cs)
        or list(plan.frees[b]) != [x for x in free if x not in at]
    ):
        return None
    last = end.index()

    def done(x: int) -> Ex:
        return last.get(x, ("v", x)) if x in at else ("v", x)

    def final(e: Ex) -> Ex:
        return lnorm(_read(e, done), (), {})

    if any(x not in last for x in (*at, *st.index())) or any(
        final(at[x][1] if x in at else st.texpr(x)) != e for x, e in end.bs
    ):
        return None
    if any(n != m or final(q) != r for (n, q), (m, r) in zip(st.cs, end.cs, strict=True)):
        return None
    if any(x in at or x not in known for l in at for x in vars_(last[l])):
        return None
    node = {i: p for p, i in reversed(list(enumerate(st.ns)))}
    out: list[int] = []
    for k in range(a, b):
        _, l, src, e = plan.steps[k]
        now = plan.states[k]

        def upto(x: int, k: int = k) -> Ex:
            j, r = at.get(x, (k, None))
            return _read(r, upto) if r is not None and j < k else ("v", x)

        if any(y == l or y not in known or at.get(y, (k, None))[0] < k for y in vars_(e)):
            return None
        if src[0] == "cn":
            if src[1] not in now.cs:
                return None
            p = now.cs.index(src[1])
            if lnorm(_read(st.cs[p][1], upto), (), {}) != src[1][1]:
                return None
            out += (2, p, 0, 0)
            continue
        if src[1] not in node:
            return None
        for x in _legs(net, src[1]):
            if lnorm(_read(st.texpr(x), upto), (), {}) != now.texpr(x):
                return None
        out += (0, node[src[1]], src[2], src[3]) if src[0] == "zz" else (1, node[src[1]], src[2], 0)
    return out


def _chunked(out: list[str], name: str, lemma: str, check: str, size: int, by: int) -> str:
    """Appends the theorems ``{name}_{i}`` of ``check`` at ``i`` and ``by`` for each chunk of
    ``size`` entries, and gives the term joining them by ``lemma``."""
    term = "(by decide +kernel)"
    for i in reversed(range(0, size, by)):
        term = f"({lemma} {i} {by} {name}_{i} {term})"
    out += [
        f"set_option maxHeartbeats 0 in\ntheorem {name}_{i} : {check.format(i, by)} = true := "
        "by decide +kernel"
        for i in range(0, size, by)
    ]
    return term


class _ListChain:
    """Lean definitions ``{prefix}{k}`` of a list that loses elements step by step: a repeat of
    the last one, its `List.erase` by the lost elements, or written in full every
    `ERASE_CHAIN` erasures (by the command ``pack`` from `PACK_MIN` elements)."""

    def __init__(
        self,
        prefix: str,
        ty: str,
        item: Callable[[Any], str],
        full: Callable[[Any], str],
        erase: str | None = None,
        pack: Callable[[str, Sequence[Any]], str] | None = None,
    ) -> None:
        self.prefix, self.ty, self.item, self.full = prefix, ty, item, full
        self.erase, self.pack = erase, pack
        self.last: tuple[list[Any], str] | None = None
        self.depth = 0

    def ref(self, k: int, xs: Sequence[Any], out: list[str], named: bool = False) -> str:
        name = f"{self.prefix}{k}"
        xs = list(xs)
        if self.last is not None and xs == self.last[0]:
            if named:
                out.append(f"def {name} : {self.ty} := {self.last[1]}")
            return name if named else self.last[1]
        body = None
        if self.last is not None and len(set(self.last[0])) == len(self.last[0]):
            old, olds = self.last[0], set(self.last[0])
            new = 0
            while new < len(xs) and xs[new] not in olds:
                new += 1
            tail = xs[new:]
            keep = set(tail)
            lost = [x for x in old if x not in keep]
            if (
                self.depth + len(lost) <= ERASE_CHAIN
                and len(keep) == len(tail)
                and [x for x in old if x in keep] == tail
                and (lost or new)
            ):
                body = self.last[1]
                for x in lost:
                    body = (
                        f"({self.erase} {body} {self.item(x)})"
                        if self.erase
                        else f"({body}.erase {self.item(x)})"
                    )
                body = "".join(f"{self.item(x)} :: " for x in xs[:new]) + body
                self.depth += len(lost)
        if body is None:
            body, self.depth = self.full(xs), 0
            if self.pack is not None and len(xs) >= PACK_MIN:
                out.append(self.pack(name, xs))
                self.last = (xs, name)
                return name
        out.append(f"def {name} : {self.ty} := {body}")
        self.last = (xs, name)
        return name


def _erase(xs: Sequence[int], x: int) -> list[int]:
    """Mirror of `List.erase`."""
    out = list(xs)
    if x in out:
        out.remove(x)
    return out


def _sstep_text(tag: str, step: tuple[Any, ...]) -> str:
    """A delta or X step as a Lean `SStep`."""
    if step[0] == "X":
        return f"SStep.x {tag}k{step[1]}"
    if step[0] == "XB":
        return f"SStep.xb {tag}k{step[1]}"
    _, l, src, e = step
    return f"SStep.d {l} {_src_text(tag, src)} {text(e)}"


def _src_text(tag: str, src: tuple[Any, ...]) -> str:
    """A delta step's source as a Lean `Src`."""
    if src[0] == "zz":
        return f"(Src.zz {tag}k{src[1]} {src[2]} {src[3]})"
    if src[0] == "bs":
        return f"(Src.bs {tag}k{src[1]} {src[2]})"
    return f"(Src.cn ({src[1][0]}, {text(src[1][1])}))"


@dataclass
class TreeRun:
    """The steps from ``a`` to ``b`` as a tree run: their Lean `RSt` texts, the node slots and
    constraint keys of the last state, the first key, the tree depth and the phase tables of
    `shOK`."""

    a: int
    b: int
    steps: list[str]
    slots: list[int]
    keys: list[int]
    first: int
    depth: int
    tabs: list[tuple[int, int, int]]


def _terms(e: Ex) -> int:
    """The number of nodes of ``e``."""
    n, todo = 0, [e]
    while todo:
        e = todo.pop()
        n += 1
        if e[0] == "add":
            todo += (e[1], e[2])
        elif e[0] not in ("v", "c"):
            todo.append(e[2] if e[0] == "mul" else e[1])
    return n


def _tree_works(plan: Plan, stop: int) -> list[int]:
    """`TREE_STEP` plus the number of rewritten expression terms, for each of ``stop`` steps."""
    works = []
    for s, t in itertools.pairwise(plan.states[: stop + 1]):
        old = {id(q) for q in (*s.bs, *s.cs)}
        new = (q for q in (*t.bs, *t.cs) if id(q) not in old)
        works.append(TREE_STEP + sum(_terms(q[1]) for q in new))
    return works


def _spiders_first(refuter: Any, plan: Plan, stop: int) -> None:
    """The delta steps on Z spiders in the leading delta and X steps of ``plan`` taken before the
    others, when the state after them stays the same."""
    kinds = [s[0] if s[0] != "D" else s[2][0] for s in plan.steps[:stop]]
    end = next((k for k, h in enumerate(kinds) if h not in ("X", "XA", "zz", "cn")), stop)
    order = sorted(range(end), key=lambda k: kinds[k] != "zz")
    net, d = plan.net, refuter.labdim
    if net is None or order == list(range(end)):
        return
    st = plan.states[0]
    states, frees, steps = [st], [plan.frees[0]], []
    for k in order:
        step = plan.steps[k]
        if step[0] == "D":
            _, l, src, _ = step
            if src[0] == "cn":
                src = ("cn", st.cs[plan.states[k].cs.index(src[1])])
            e = _solve(st, net, refuter.dimv, d, l, src, True, refuter.mult)
            if e is None or l in vars_(e) or ub(e, d) >= d(l):
                return
            steps.append(("D", l, src, e))
            bs = [(l, lnorm(e, (), {})), *_rebind(st.bs, l, e, set(), {})]
            st = State(bs, list(st.ns), _rebind(st.cs, l, e, set(), {}), st.c)
            frees.append(_erase(frees[-1], l))
        else:
            n = net.nodes[step[1]]
            dn, a = refuter.dimv(n.dim), step[3] if step[0] == "XA" else 0
            x = ("add", _xexpr(st, n, dn), ("c", a)) if a else _xexpr(st, n, dn)
            ns = [i for i in st.ns if i != step[1]]
            st = State(list(st.bs), ns, [*st.cs, (dn, x)], st.c * dn % refuter.p)
            steps.append(step)
            frees.append(list(frees[-1]))
        states.append(st)
    old = plan.states[end]

    def same(xs: Sequence[tuple[int, Ex]], ys: Sequence[tuple[int, Ex]]) -> bool:
        return [(i, lnorm(e, (), {})) for i, e in xs] == [(i, lnorm(e, (), {})) for i, e in ys]

    if (
        dict(st.bs) == dict(old.bs)
        and same(st.cs, old.cs)
        and (st.ns, st.c) == (old.ns, old.c)
        and frees[-1] == plan.frees[end]
    ):
        plan.steps[:end] = steps
        plan.states[:end] = states[:-1]
        plan.frees[:end] = frees[:-1]


def _tree_cuts(refuter: Any, plan: Plan, stop: int) -> list[int]:
    """The ends of the parts of a tree run of ``stop`` steps, at most about `TREE_WORK` in each;
    a run in parts takes :func:`_spiders_first`, and the constraints of the states between its
    parts are simplified in place."""
    works = _tree_works(plan, stop)
    if sum(works) <= TREE_WORK:
        return [stop]
    _spiders_first(refuter, plan, stop)
    works = _tree_works(plan, stop)
    part = sum(works) / -(-sum(works) // TREE_WORK)
    cuts: list[int] = []
    done = 0
    raw = any(s[0] in ("G", "XF") for s in plan.steps[:stop])
    for k, w in enumerate(works[:-1]):
        done += w
        if done < part * (len(cuts) + 1):
            continue
        s = plan.states[k + 1]
        cs = [(n, lnorm(e, (), {})) for n, e in s.cs]
        if cs != s.cs:
            if raw:
                continue
            plan.states[k + 1] = replace(s, cs=cs, ix=None)
        cuts.append(k + 1)
    return [*cuts, stop]


def _tree_runs(refuter: Any, plan: Plan) -> list[TreeRun] | None:
    """The leading delta, geometric and X-Fourier steps of ``plan`` as tree runs of `sym_prun`,
    in a plan with a step of `SHIFT_KINDS` the leading steps of `TREE_KINDS` as runs of
    `sym_prunA`; the parts after the first are runs of `sym_prunS`."""
    s0 = plan.states[0]
    shift = any(s[0] in SHIFT_KINDS for s in plan.steps)
    kinds = TREE_KINDS if shift else ("D", "G", "XF")
    stop = next((k for k, s in enumerate(plan.steps) if s[0] not in kinds), None)
    stop = len(plan.steps) if stop is None else stop
    if plan.net is None or (stop < TREE_STEPS and not shift) or s0.bs or s0.cs or s0.c != 1:
        return None
    end = plan.states[stop]
    if stop == 0 or (shift and any(lnorm(e, (), {}) != e for _, e in end.cs)):
        return None
    ends = _tree_cuts(refuter, plan, stop)
    runs = []
    for a, b in zip([0, *ends], ends, strict=False):
        run = _tree_run(plan, a, b)
        if run is None:
            return None
        runs.append(run)
    return runs


def _tree_run(plan: Plan, a: int, b: int) -> TreeRun | None:
    """The steps of ``plan`` from ``a`` to ``b`` as one tree run."""
    s0, end, net = plan.states[a], plan.states[b], plan.net
    assert net is not None
    slot = {i: j for j, i in enumerate(s0.ns)}
    labels = {x for i in plan.states[0].ns for x in _legs(net, i)}
    labels |= {*plan.frees[0], *net.bnd}
    first = max(labels) + 1
    tabs: dict[tuple[int, int, int], None] = {}
    out: list[str] = []

    def slots(ns: Sequence[int]) -> str:
        return "[" + ", ".join(str(slot[i]) for i in reversed(ns)) + "]"

    for k in range(a, b):
        step, s, t = plan.steps[k], plan.states[k], plan.states[k + 1]
        if step[0] == "D":
            _, l, src, _ = step
            if src[0] == "zz":
                out.append(f".zz {l} {slot[src[1]]} {src[2]} {src[3]}")
            elif src[0] == "bs":
                out.append(f".bs {l} {slot[src[1]]} {src[2]}")
            else:
                q = src[1] if src[1] in s.cs else (src[1][0], lnorm(src[1][1], (), {}))
                out.append(f".cn {l} {first + s.cs.index(q)}")
            if len(t.cs) != len(s.cs):
                return None
            continue
        if len(t.cs) != len(s.cs) + 1:
            return None
        new_c = f"{t.cs[-1][0]} {first + len(s.cs)} {t.c}"
        if step[0] in ("X", "XA"):
            n, sh = net.nodes[step[1]], step[3] if step[0] == "XA" else 0
            tabs[(n.dim, n.ph, sh)] = None
            out.append(f".xa {slot[step[1]]} {sh} {first + len(s.cs)} {t.c}")
            continue
        if step[0] == "GN":
            _, l, fs, zs = step[:4]
            for i in zs:
                tabs[(net.nodes[i].dim, net.nodes[i].ph, 0)] = None
            out.append(f".gn {l} {slots(fs)} {slots(zs)} {new_c}")
            continue
        if step[0] == "GA":
            for i in step[4]:
                tabs[(net.nodes[i].dim, net.nodes[i].ph, 0)] = None
            out.append(f".ga {step[1]} {slots(step[2])} {slots(step[4])} {new_c}")
            continue
        l, i1, i2 = step[1:4]
        kind = "xf" if step[0] == "XF" else "g"
        out.append(f".{kind} {l} {slot[i1]} {slot[i2]} {new_c}")
        if kind == "xf":
            (new,) = set(t.ns) - set(s.ns)
            slot[new] = slot[i1]
    keys = [first + j for j in range(len(end.cs))]
    depth = max(first + len(keys), len(s0.ns)).bit_length()
    return TreeRun(a, b, out, [slot[i] for i in end.ns], keys, first, depth, list(tabs))


def _relabel(e: Ex, ix: Mapping[int, int]) -> Ex:
    """``e`` with its labels read through ``ix``, a mirror of `LX.ren`."""
    h = e[0]
    if h == "v":
        return ("v", ix[e[1]])
    if h == "c":
        return e
    if h == "add":
        return ("add", _relabel(e[1], ix), _relabel(e[2], ix))
    if h == "mul":
        return ("mul", e[1], _relabel(e[2], ix))
    return (h, _relabel(e[1], ix), e[2])


def _leaf_templates(
    refuter: Any, net: LNet, plan: Plan, names: Sequence[str]
) -> tuple[list[int], list[str], list[int], list[str]]:
    """The leaves of the last state up to labels: each node leaf's template index and the Lean
    `LTm` texts, then each constraint leaf's and the `QTm` texts."""
    st, fin = plan.states[-1], plan.final[0]
    u, sig = set(net.bnd), refuter.sigma
    nl = len(plan.groups)

    def nats(xs: Sequence[int]) -> str:
        return "[" + ", ".join(map(str, xs)) + "]" if xs else "([] : List ℕ)"

    def scope(i: int, sc: Sequence[int]) -> tuple[dict[int, int], str]:
        ix = {x: j for j, x in enumerate(sc)}
        ds = nats([refuter.labdim(x) for x in sc])
        return ix, f"{ds}, {nats([ix[x] for x in fin[i][0]])}"

    seen: tuple[dict[Any, int], dict[Any, int]] = ({}, {})
    texts: tuple[list[str], list[str]] = ([], [])
    index: tuple[list[int], list[int]] = ([], [])

    def add(part: int, i: int, head: str, dims: str) -> None:
        key = (head, dims, tuple(fin[i][1]))
        if key not in seen[part]:
            seen[part][key] = len(texts[part])
            texts[part].append(f"⟨{head}, {dims}, {names[i]}.table⟩")
        index[part].append(seen[part][key])

    for gi, (i,) in enumerate(plan.groups):
        ix, dims = scope(gi, plan.scopes[gi])
        n, legs = net.nodes[i], _legs(net, i)
        k = len(n.outs)
        node = replace(n, outs=tuple(range(k)), ins=tuple(range(k, len(legs))))
        es = ", ".join(text(_relabel(lnorm(st.texpr(x), u, sig), ix)) for x in legs)
        add(0, gi, f"{node.lean()}, [{es}]", dims)
    for qi, (nq, e) in enumerate(st.cs):
        ix, dims = scope(nl + qi, plan.cscopes[qi])
        add(1, nl + qi, f"{nq}, {text(_relabel(lnorm(e, u, sig), ix))}", dims)
    return index[0], texts[0], index[1], texts[1]


def sym_decls(
    refuter: Any, tag: str, net: LNet, plan: Plan, env: str, unbnd: str
) -> tuple[list[str], str]:
    """The declarations of ``plan`` and the term proving the network's formal entry mod `p`
    equal to its final residue."""
    M, p, w = refuter.M, refuter.p, refuter.w
    pinned = _pinned(refuter)
    net = plan.net or net
    shape = f"{env}.shape"
    dim = f"{shape}.dim"
    sv = f"sval {shape} {M} Pt Ct {p} {w}"
    out: list[str] = [f"def {tag}U : List ℕ := {unbnd}"]
    unbnd = f"{tag}U"
    for i, n in enumerate(net.nodes):
        out.append(f"def {tag}k{i} : Node := {n.lean()}")

    def ns_text(ns: Sequence[int]) -> str:
        return "[" + ", ".join(f"{tag}k{i}" for i in ns) + "]" if ns else "([] : List Node)"

    def bs_text(bs: Sequence[tuple[int, Ex]]) -> str:
        if not bs:
            return "([] : List (ℕ × LX))"
        return "[" + ", ".join(f"({a}, {text(e)})" for a, e in bs) + "]"

    cs_text = bs_text

    def nat_list(xs: Sequence[int]) -> str:
        return "[" + ", ".join(str(x) for x in xs) + "]" if xs else "([] : List ℕ)"

    big = len(plan.states) >= BS_SET_STATES
    segs = _segments(plan.steps, pinned)
    tree = None if pinned else _tree_runs(refuter, plan)
    last = len(plan.steps)
    if (
        plan.combos
        or any(len(g) != 1 for g in plan.groups)
        or (
            any(len(f[1]) >= LEAF_GEN_MIN for f in plan.final[0])
            and not any(s[0] == "GA" for s in plan.steps)
        )
    ):
        tree = None
    batches: dict[int, list[int]] = {}
    if (last >= BATCH_STATES or tree is not None) and not pinned:
        merged: list[tuple[int, int]] = [] if tree is None else [(r.a, r.b) for r in tree]
        i0 = 0 if tree is None else tree[-1].b
        while i0 < last:
            i1 = i0
            while i1 < last and plan.steps[i1][0] == "D":
                i1 += 1
            srcs = _batch_sources(net, plan, i0, i1) if i1 - i0 >= BATCH_MIN else None
            if srcs is not None:
                batches[i0] = srcs
                merged.append((i0, i1))
            else:
                i1 = max(i1, i0 + 1)
                merged += segs[i0:i1]
            i0 = i1
        segs = merged
    keep = {0, last} | {a for a, _ in segs} | {b for _, b in segs}
    ns_list = _ListChain(f"{tag}n", "List Node", lambda i: f"{tag}k{i}", ns_text, "eraseN")
    pk = big
    r_list = _ListChain(f"{tag}R", "List ℕ", str, nat_list, pack=pack_nats if pk else None)

    def bs_def(name: str, bs: Sequence[tuple[int, Ex]], body: str) -> None:
        if pk and len(bs) >= PACK_MIN and body == bs_text(bs):
            out.append(pack_bs(name, bs))
        else:
            out.append(f"def {name} : List (ℕ × LX) := {body}")

    r_defs: dict[int, str] = {}
    b_cons: dict[int, tuple[int, str]] = {}
    b_ref: dict[int, str] = {}
    bs_prev: tuple[list[tuple[int, Ex]], str] | None = None
    bs_depth = 0

    def bs_slices(old: list[tuple[int, Ex]], new: list[tuple[int, Ex]], ref: str) -> str | None:
        ops = difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes()
        if sum(j2 - j1 for t, _, _, j1, j2 in ops if t != "equal") > 8:
            return None
        parts = []
        for t, i1, i2, j1, j2 in ops:
            if t == "equal":
                body = ref if i1 == 0 else f"{ref}.drop {i1}"
                parts.append(f"({body})" if i2 == len(old) else f"(({body}).take {i2 - i1})")
            elif j2 > j1:
                parts.append(bs_text(new[j1:j2]))
        return " ++ ".join(parts) if parts else None

    cs_prev: tuple[list[tuple[int, Ex]], str, int] | None = None
    for k, (s, fr) in enumerate(zip(plan.states, plan.frees, strict=True)):
        if k not in keep:
            continue
        if k in (0, last):
            bt, ct = bs_text(s.bs), cs_text(s.cs)
            if pk and len(s.bs) >= PACK_MIN:
                bs_def(f"{tag}b{k}", s.bs, bt)
                bt = f"{tag}b{k}"
            body = f"⟨{bt}, {ns_text(s.ns)}, {ct}, {s.c}⟩"
        else:
            if bs_prev is None or s.bs != bs_prev[0]:
                bs_body = bs_text(s.bs)
                sl = None
                if _BSD and bs_prev is not None and bs_depth < BSD_CHAIN:
                    new_n = len(s.bs) - len(bs_prev[0])
                    if not (new_n > 0 and s.bs[new_n:] == bs_prev[0]):
                        sl = bs_slices(bs_prev[0], list(s.bs), bs_prev[1])
                if sl is not None:
                    bs_body, bs_depth = sl, bs_depth + 1
                elif bs_prev is not None and len(s.bs) > len(bs_prev[0]):
                    new = len(s.bs) - len(bs_prev[0])
                    if s.bs[new:] == bs_prev[0]:
                        bs_body = (
                            "".join(f"({a}, {text(e)}) :: " for a, e in s.bs[:new]) + bs_prev[1]
                        )
                        if new == 1:
                            b_cons[k] = (s.bs[0][0], bs_prev[1])
                    else:
                        bs_depth = 0
                else:
                    bs_depth = 0
                bs_def(f"{tag}b{k}", s.bs, bs_body)
                bs_prev = (list(s.bs), f"{tag}b{k}")
            if cs_prev is None or s.cs != cs_prev[0]:
                cs_body = cs_text(s.cs)
                cs_depth = 0
                if cs_prev is not None and cs_prev[2] < ERASE_CHAIN:
                    old = cs_prev[0]
                    pre = 0
                    while pre < min(len(old), len(s.cs)) and old[pre] == s.cs[pre]:
                        pre += 1
                    if pre > 0 and len(s.cs) - pre <= 4:
                        head_cs = cs_prev[1] if pre == len(old) else f"{cs_prev[1]}.take {pre}"
                        cs_body = (
                            f"{head_cs} ++ {cs_text(s.cs[pre:])}" if pre < len(s.cs) else head_cs
                        )
                        cs_depth = cs_prev[2] + 1
                if len(s.cs) > 1 or cs_prev is not None:
                    bs_def(f"{tag}c{k}", s.cs, cs_body)
                    cs_prev = (list(s.cs), f"{tag}c{k}", cs_depth)
            cs_ref = cs_prev[1] if cs_prev is not None else cs_text(s.cs)
            body = f"⟨{bs_prev[1]}, {ns_list.ref(k, s.ns, out)}, {cs_ref}, {s.c}⟩"
        out.append(f"def {tag}s{k} : SSt := {body}")
        r_list.ref(k, fr, out, named=True)
        r_defs[k] = out[-1]
        if bs_prev is not None:
            b_ref[k] = bs_prev[1]
    out.append(f"theorem {tag}hU : ∀ x ∈ ({unbnd} : List ℕ), σ0 x < {dim} x := by decide +kernel")
    links = [f"(sym_start {shape} {M} Pt Ct {p} {w} {tag} σ0)"]

    def rest_text(k: int, rest: Sequence[int]) -> str:
        if k + 1 in keep and list(rest) == list(plan.states[k + 1].ns):
            return f"{tag}s{k + 1}.ns"
        old = list(plan.states[k].ns)
        keep_r = set(rest)
        lost = [x for x in old if x not in keep_r]
        if (
            len(set(old)) == len(old)
            and len(lost) <= 4
            and [x for x in old if x in keep_r] == list(rest)
        ):
            body = f"{tag}s{k}.ns"
            for x in lost:
                body = f"(eraseN {body} {tag}k{x})"
            return body
        return ns_text(rest)

    for k, b in segs:
        step = plan.steps[k]
        head = (
            f"sumR {dim} {tag}R{k} ({sv} {tag}s{k}) σ0 = sumR {dim} {tag}R{b} ({sv} {tag}s{b}) σ0"
        )
        tr = next((r for r in tree or () if r.a == k), None)
        if tr is not None:
            name = f"{tag}run{k or ''}"
            lemma, ta, tb, start = "sym_prun", "", "", f"{tag}s{k}.ns"
            if k or any(s[0] in SHIFT_KINDS for s in plan.steps):
                tl = ", ".join(map(str, tr.tabs))
                lemma, tb = "sym_prunA", "(by decide +kernel) "
                ta = f"[{tl}] " if tr.tabs else "([] : List (ℕ × ℕ × ℕ)) "
            if k:
                ks = [tr.first + j for j in range(len(plan.states[k].cs))]
                lemma, start = "sym_prunS", f"{tag}s{k} {nat_list(ks)}"
            out.append(f"def {name} : List RSt := [{', '.join(tr.steps)}]")
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  {lemma} {shape} {M} Pt Ct {p} {w} hw (by norm_num) {tr.first} {tr.depth} "
                f"{unbnd} {tag}R{k} {start} {name} {tag}R{b} {tag}s{b} {nat_list(tr.slots)} "
                f"{nat_list(tr.keys)} {ta}σ0 {tb}{tag}hU (by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif k in batches:
            pairs = [(s[1], s[3]) for s in plan.steps[k:b]]
            out.append(pack_bs(f"{tag}de{k}", pairs))
            out.append(pack_nats(f"{tag}ds{k}", batches[k]))
            dl, sb = f"(mkB {tag}de{k} {tag}ds{k})", f"{tag}s{b}"
            args = f"{shape} {unbnd} {tag}R{k} {tag}s{k} {dl}"
            zipped = f"({tag}s{k}.cs.zip {sb}.cs)"
            hyps = [
                _chunked(
                    out,
                    f"{tag}h{k}",
                    f"restB_chunk {args}",
                    f"chunkB {args} {{}} {{}}",
                    b - k,
                    BATCH_CHUNK,
                )
            ]
            for c, size, pred, xs in (
                ("l", b - k, f"lastD {shape} {unbnd} {tag}R{k} {sb} {dl}", dl),
                ("f", len(plan.states[b].bs), f"bindD {tag}s{k} {sb} {dl}", f"{sb}.bs"),
                ("q", len(plan.states[b].cs), f"consD {sb} {dl}", zipped),
            ):
                check = f"((({xs}).drop {{}}).take {{}}).all ({pred})"
                lemma = f"all_chunk ({pred}) {xs}"
                hyps.append(_chunked(out, f"{tag}{c}{k}", lemma, check, size, BATCH_LAST))
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} : {head} :=\n"
                f"  sym_batch {shape} {M} Pt Ct {p} {w} {unbnd} {tag}R{k} {tag}R{b} "
                f"{tag}s{k} {tag}s{b} (mkB {tag}de{k} {tag}ds{k}) σ0 {tag}hU "
                f"(by decide +kernel) {hyps[0]} (by decide +kernel) {' '.join(hyps[1:])} rfl rfl"
            )
            links.append(f"{tag}t{k}")
        elif step[0] == "DM":
            _, l, q, e = step
            lemma, hur = ("sym_dstepMU", "(by decide +kernel) ") if pinned else ("sym_dstepM", "")
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} : {head} :=\n"
                f"  {lemma} {shape} {M} Pt Ct {p} {w} {unbnd} {tag}R{k} {tag}R{k + 1} "
                f"{tag}s{k} {tag}s{k + 1} {l} ({q[0]}, {text(q[1])}) {text(e)} σ0 {tag}hU "
                f"{hur}(by decide +kernel) (by decide +kernel) (by decide +kernel)"
            )
            links.append(f"{tag}t{k}")
        elif step[0] == "XA":
            _, i, rest, a = step
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_xstepA {shape} {M} Pt Ct {p} {w} hw (by norm_num) {tag}R{k} "
                f"{tag}s{k} {tag}s{k + 1} {tag}k{i} {rest_text(k, rest)} {a} σ0 "
                "(by decide +kernel) (by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif step[0] == "Z":
            _, i, rest = step
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} : {head} :=\n"
                f"  sym_zstep {shape} {M} Pt Ct {p} {w} {unbnd} {tag}R{k} {tag}s{k} {tag}s{k + 1} "
                f"{tag}k{i} {rest_text(k, rest)} σ0 {tag}hU (by decide +kernel) (by decide +kernel)"
            )
            links.append(f"{tag}t{k}")
        elif pinned and step[0] not in ("G", "GN", "GP", "XF"):
            run = ", ".join(_sstep_text(tag, st) for st in plan.steps[k:b])
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_run {shape} {M} Pt Ct {p} {w} hw (by norm_num) {unbnd} {tag}R{k} "
                f"{tag}R{b} {tag}s{k} {tag}s{b} [{run}] σ0 {tag}hU (by decide +kernel) "
                "(by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif step[0] == "D":
            _, l, src, e = step
            if src[0] == "zz":
                stext = f"(Src.zz {tag}k{src[1]} {src[2]} {src[3]})"
            elif src[0] == "bs":
                stext = f"(Src.bs {tag}k{src[1]} {src[2]})"
            else:
                stext = f"(Src.cn ({src[1][0]}, {text(src[1][1])}))"
            fr = list(plan.frees[k])
            erased = big and l in fr and list(plan.frees[k + 1]) == _erase(fr, l)
            rer, kd = f"def {tag}R{k + 1} : List ℕ := ({tag}R{k}.erase {l})", "(by decide +kernel)"
            fstep = (
                erased
                and k in b_ref
                and b_cons.get(k + 1) == (l, b_ref[k])
                and all(l not in vars_(x) for _, x in plan.states[k].bs)
            )
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} : {head} :=\n"
                f"  {'sym_dstepF' if fstep else 'sym_dstepE' if erased else 'sym_dstep'} "
                f"{shape} {M} Pt Ct {p} {w} "
                f"{unbnd} {tag}R{k} {tag}R{k + 1} "
                f"{tag}s{k} {tag}s{k + 1} {l} {stext} {text(e)} σ0 {tag}hU "
                f"{'rfl' if erased and r_defs.get(k + 1) == rer else kd} "
                f"(dOKN_dOK _ _ _ _ _ _ _ _ {kd}) {kd + ' rfl' if fstep else 'rfl' if big else kd}"
            )
            links.append(f"{tag}t{k}")
        elif step[0] in ("X", "XB"):
            _, i, rest = step
            lemma = "sym_xstep" if step[0] == "X" else "sym_xbstep"
            zero = ""
            if step[0] == "X" and refuter.dimv(net.nodes[i].dim) > MAX_XSTEP:
                lemma, zero = "sym_xstep0", "(fun _ => rfl) "
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  {lemma} {shape} {M} Pt Ct {p} {w} hw (by norm_num) {tag}R{k} "
                f"{tag}s{k} {tag}s{k + 1} {tag}k{i} {rest_text(k, rest)} σ0 (by decide +kernel) "
                f"{zero}(by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif step[0] == "GP":
            _, l, _, rest, _, fs, zs, gs, xs = step
            fl = "[" + ", ".join(f"{tag}k{i}" for i in fs) + "]" if fs else "([] : List Node)"
            zl = "[" + ", ".join(f"{tag}k{i}" for i in zs) + "]" if zs else "([] : List Node)"
            gl = ", ".join(
                f"⟨{tag}k{b}, {tag}k{z}, {tag}k{c}, {'true' if sg else 'false'}⟩"
                for b, z, c, sg in gs
            )
            xl = f"[{', '.join(text(x) for x in xs)}]" if xs else "([] : List LX)"
            kl = [l] + [a for a, e in plan.states[k].bs if l in vars_(e)]
            if batches and len(gs) > GROUP_CHUNK:
                out.append(f"def {tag}g{k} : List GPg := [{gl}]")
                pred = f"gpg {shape} {M} Pt {unbnd} {tag}R{k} {tag}s{k}.bs ({dim} {l}) {l}"
                hg = _chunked(
                    out,
                    f"{tag}gc{k}",
                    f"all_chunk ({pred}) {tag}g{k}",
                    f"(({tag}g{k}.drop {{}}).take {{}}).all ({pred})",
                    len(gs),
                    GROUP_CHUNK,
                )
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                    f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                    f"  sym_gsteppC {shape} {M} Pt Ct {p} {w} hw (by norm_num) {unbnd} {tag}R{k} "
                    f"{tag}R{k + 1} {tag}s{k} {tag}s{k + 1} {l} {nat_list(kl)} {fl} {zl} "
                    f"{tag}g{k} {rest_text(k, rest)} {xl} σ0 {tag}hU (by decide +kernel) "
                    f"(by decide +kernel) {hg} (by decide +kernel) (by decide +kernel)"
                )
                links.append(f"({tag}t{k} hw)")
                continue
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_gstepp {shape} {M} Pt Ct {p} {w} hw (by norm_num) {unbnd} {tag}R{k} "
                f"{tag}R{k + 1} {tag}s{k} {tag}s{k + 1} {l} {nat_list(kl)} {fl} {zl} [{gl}] "
                f"{rest_text(k, rest)} {xl} σ0 {tag}hU (by decide +kernel) (by decide +kernel) "
                "(by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif step[0] == "GN":
            _, l, fs, zs, rest, xs = step
            fl = "[" + ", ".join(f"{tag}k{i}" for i in fs) + "]"
            zl = "[" + ", ".join(f"{tag}k{i}" for i in zs) + "]" if zs else "([] : List Node)"
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_gstepn {shape} {M} Pt Ct {p} {w} hw (by norm_num) {tag}R{k} {tag}R{k + 1} "
                f"{tag}s{k} {tag}s{k + 1} {l} {fl} {zl} {rest_text(k, rest)} "
                f"[{', '.join(text(x) for x in xs)}] σ0 (by decide +kernel) (by decide +kernel) "
                "(by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        elif step[0] == "XF":
            _, l, ix, i_f, rest, x = step
            fr_k = plan.frees[k]
            rl = (
                f"({tag}R{k}.erase {l})"
                if l in fr_k and len(set(fr_k)) == len(fr_k)
                else nat_list([y for y in fr_k if y != l])
            )
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_xfstep{'E' if l in fr_k else ''} {shape} {M} Pt Ct {p} {w} hw "
                f"(by norm_num) {tag}R{k} {rl} "
                f"{tag}s{k} {tag}s{k + 1} {l} {tag}k{ix} {tag}k{i_f} {rest_text(k, rest)} "
                f"{text(x)} σ0 {'rfl ' if l in fr_k else ''}"
                "(by decide +kernel) (by decide +kernel) (by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
        else:
            _, l, i1, i2, rest, x, z = step
            fr_k = list(plan.frees[k])
            ge = l in fr_k and list(plan.frees[k + 1]) == _erase(fr_k, l)
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}t{k} [Fact (Nat.Prime {p})] "
                f"(hw : IsPrimitiveRoot (({w} : ℕ) : ZMod {p}) {M}) : {head} :=\n"
                f"  sym_gstep{'E' if ge else ''} {shape} {M} Pt Ct {p} {w} hw (by norm_num) "
                f"{tag}R{k} {tag}R{k + 1} "
                f"{tag}s{k} {tag}s{k + 1} {l} {tag}k{i1} {tag}k{i2} {rest_text(k, rest)} {text(x)} "
                f"{text(z)} σ0 {'rfl ' if ge else ''}(by decide +kernel) (by decide +kernel) "
                "(by decide +kernel)"
            )
            links.append(f"({tag}t{k} hw)")
    xt = f"{tag}x"
    last = len(plan.steps)
    nl = len(plan.groups)
    st_last = f"{tag}s{last}"
    fin = plan.final[0]
    css = plan.states[-1].cs
    gen: dict[int, str] = {}
    hss: dict[int, str] = {}
    ess: dict[int, str] = {}
    fss: dict[int, str] = {}
    u, sig = set(net.bnd), refuter.sigma

    def closed(i: int, sc: Sequence[int]) -> str | None:
        fs = list(fin[i][0])
        if len(fin[i][1]) < LEAF_GEN_MIN or len(set(fs)) != len(fs) or set(fs) != set(sc):
            return None
        fss[i] = nat_list(fs)
        return fss[i]

    for gi, (ce, dn, tab) in plan.combos.items():
        fss[gi] = nat_list(fin[gi][0])
        if ce[0] == "pair":
            gen[gi] = f"lin2RT {fss[gi]} {text(ce[1])} {text(ce[2])} {dn} {nat_list(tab)}"
            continue
        gen[gi] = f"linRT {fss[gi]} {text(ce)} {dn} {nat_list(tab)}"
        ess[gi] = text(ce)
    for gi, g in enumerate(plan.groups):
        if gi in plan.combos:
            continue
        fs = closed(gi, plan.scopes[gi])
        if fs is None:
            continue
        hss[gi] = "[" + ", ".join(refuter.nf_of(net.nodes[i]) for i in g) + "]"
        legs = dict.fromkeys(x for i in g for x in _legs(net, i))
        ess[gi] = (
            "["
            + ", ".join(f"({x}, {text(lnorm(plan.states[-1].texpr(x), u, sig))})" for x in legs)
            + "]"
        )
        gen[gi] = (
            f"vdesc {dim} (svGen {shape} {M} Pt Ct {p} {w} {ns_text(g)} {hss[gi]} {ess[gi]} "
            f"{fs}) {fs} []"
        )
    for qi, (nq, e) in enumerate(css):
        if nl + qi in plan.combos:
            continue
        fs = closed(nl + qi, plan.cscopes[qi])
        if fs is None:
            continue
        ess[nl + qi] = text(lnorm(e, u, sig))
        gen[nl + qi] = (
            f"vdesc {dim} (fun vs => if {nq} ∣ ({ess[nl + qi]}).eval "
            f"(fun y => vs.getD ({fs}.idxOf y) 0) then 1 else 0) {fs} []"
        )
    if tree is not None:
        uni = not any(refuter.out.labs.values())
        out += refuter.res_decls(xt, plan.final, dim, uniform=uni, indexed=True)
        chain = refuter.chain_decls(xt, tag, net.bnd)
        out += [d.replace(f"{tag}.bnd", unbnd) for d in chain]
    else:
        out += refuter.res_decls(xt, plan.final, dim, packed=True, gen=gen)
    names = [f"{xt}a{i}" for i in range(len(plan.final[0]))]
    gss = (
        "[" + ", ".join(ns_text(g) for g in plan.groups) + "]" if nl else "([] : List (List Node))"
    )
    scs = (
        "[" + ", ".join(nat_list(sc) for sc in plan.scopes) + "]" if nl else "([] : List (List ℕ))"
    )
    ln = "[" + ", ".join(names[:nl]) + "]" if nl else "([] : List RFac)"
    sqs = (
        "[" + ", ".join(nat_list(sc) for sc in plan.cscopes) + "]"
        if plan.cscopes
        else "([] : List (List ℕ))"
    )
    lq_names = names[nl:-1]
    lq = "[" + ", ".join(lq_names) + "]" if lq_names else "([] : List RFac)"
    if tree is not None:
        li, lt, qi_, qt = _leaf_templates(refuter, net, plan, names)
        out.append(f"noncomputable def {xt}Tl : List LTm := [{', '.join(lt)}]")
        out.append(f"noncomputable def {xt}Tq : List QTm := [{', '.join(qt)}]")
        f, n1, n2 = tree[-1].depth, nat_list(li), nat_list(qi_)
        leaves = f"σ0 {st_last} L{xt} {scs} {n1} {xt}Tl {sqs} {n2} {xt}Tq"
        for name, check in (
            ("T", f"finT {shape} {M} Pt Ct {p} {w} {xt}Tl {xt}Tq"),
            ("L", f"finL {f} {unbnd} {tag}R{last} {scs} {sqs} {xt}LB"),
            ("V", f"finV {shape} {p} {f} {unbnd} {leaves}"),
        ):
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {xt}F{name} : {check} = true := "
                "by decide +kernel"
            )
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {tag}fin "
            f"(hw1 : (({w} : ℕ) : ZMod {p}) ^ {M} = 1) :\n"
            f"    sumR {dim} {tag}R{last} ({sv} {st_last}) σ0 = "
            f"(rfold {p} FN{xt} σ0 : ZMod {p}) :=\n"
            f"  sym_finalT {shape} {M} Pt Ct {p} {w} (by norm_num) hw1 (by norm_num) {f} "
            f"{unbnd} {tag}R{last} {leaves} {xt}LB FN{xt} {xt}FT {xt}FL {xt}FV CV{xt} {tag}hU"
        )
        links.append(f"({tag}fin hw1)")
        if big:
            out = _noncomputable(out, tag)
        return out, " |>.trans ".join(links)
    lemmas = []
    if plan.groups:
        out.append(f"def {xt}bt : BT := {bt_text(plan.states[-1].bs)}")
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {xt}btE : toBT {st_last}.bs = {xt}bt := "
            "by decide +kernel"
        )
    for gi, g in enumerate(plan.groups):
        args = f"{shape} {M} Pt Ct {p} {w} {unbnd} σ0"
        rest = f"{ns_text(g)} {nat_list(plan.scopes[gi])} {names[gi]}"
        sc = list(plan.scopes[gi])
        ds = [refuter.labdim(x) for x in sc]
        walk = (
            list(plan.final[0][gi][0]) == sc
            and bool(sc)
            and math.prod(ds) * (max(ds) - 1) // 2 > LEAF_WALK_MIN
        )
        if gi in plan.combos:
            ce, dn, tab = plan.combos[gi]
            how = (
                f"leafF_leafS {args} {st_last}.bs {tag}k{g[0]} {nat_list(sc)} {fss[gi]} "
                f"{text(ce[1])} {text(ce[2])} {dn} {nat_list(tab)}"
                if ce[0] == "pair"
                else f"leafL_leafS {args} {st_last}.bs {tag}k{g[0]} {nat_list(sc)} {fss[gi]} "
                f"{text(ce)} {dn} {nat_list(tab)}"
            )
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {xt}L{gi} : leafS {args} {st_last}.bs "
                f"{rest} = true :=\n  {how} (by decide +kernel)"
            )
            lemmas.append(f"{xt}L{gi}")
            continue
        if gi not in hss and not walk and math.prod(ds) > LEAF_SPLIT_MIN:
            head = f"{args} {st_last}.bs"
            out += _leaf_chunks(f"{xt}L{gi}", head, args, f"{xt}bt", ns_text(g), sc, ds, names[gi])
            lemmas.append(f"{xt}L{gi}")
            continue
        how = (
            f"V {args} {st_last}.bs {xt}bt {xt}btE {rest} {hss[gi]} {ess[gi]} (by decide +kernel) "
            f"{fss.get(gi)} rfl"
            if gi in hss
            else f"{'W' if walk else 'T'} {args} {st_last}.bs {xt}bt {xt}btE {rest} "
            "(by decide +kernel)"
        )
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {xt}L{gi} : leafS {args} {st_last}.bs {rest} "
            f"= true :=\n  leafS_of{how}"
        )
        lemmas.append(f"{xt}L{gi}")
    for qi, (nq, e) in enumerate(css):
        q = f"{dim} {unbnd} σ0 ({nq}, {text(e)}) {nat_list(plan.cscopes[qi])} {names[nl + qi]}"
        pf = (
            f"\n  leafQ_ofV {p} {q} {ess[nl + qi]} (by decide +kernel) {fss.get(nl + qi)} rfl"
            if nl + qi in gen
            else " by decide +kernel"
        )
        if nl + qi in plan.combos:
            qtab = nat_list(plan.combos[nl + qi][2])
            pf = (
                f"\n  leafQL_leafQ {p} {dim} {unbnd} σ0 ({nq}, {text(e)}) "
                f"{nat_list(plan.cscopes[qi])} {fss[nl + qi]} {ess[nl + qi]} {qtab} "
                "(by decide +kernel)"
            )
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {xt}Q{qi} : leafQ {p} {q} = true :={pf}"
        )
        lemmas.append(f"{xt}Q{qi}")
    zs = (
        "by simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.all_cons, "
        "List.all_nil, Bool.and_true"
    )
    zs1 = zs + "".join(f", {x}" for x in lemmas[:nl]) + "]"
    zs2 = zs + f", {st_last}" + "".join(f", {x}" for x in lemmas[nl:]) + "]"
    out.append(
        f"set_option maxHeartbeats 0 in\ntheorem {tag}fin "
        f"(hw1 : (({w} : ℕ) : ZMod {p}) ^ {M} = 1) :\n"
        f"    sumR {dim} {tag}R{last} ({sv} {st_last}) σ0 = "
        f"(rfold {p} FN{xt} σ0 : ZMod {p}) :=\n"
        f"  {wide(M, 'sym_final')} {shape} {M} Pt Ct {p} {w} (by norm_num) hw1 (by norm_num) "
        f"{bound(M)}"
        f"{unbnd} {tag}R{last} σ0 {st_last} {gss} {scs} {ln} {lq} (by decide +kernel) "
        f"(by decide +kernel) (by decide +kernel) ({zs1}) {sqs} (by decide +kernel) "
        f"(by decide +kernel) ({zs2}) ST{xt} FN{xt} (by decide +kernel) CH{xt} "
        f"(scopesR_of_P _ _ _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) "
        f"{tag}hU"
    )
    links.append(f"({tag}fin hw1)")
    if big:
        out = _noncomputable(out, tag)
    return out, " |>.trans ".join(links)


def _noncomputable(out: Sequence[str], tag: str) -> list[str]:
    """``out`` with the state definitions of ``tag`` noncomputable."""
    state = re.compile(rf"^def {re.escape(tag)}[bcnsR]\d+ ")
    return [f"noncomputable {d}" if state.match(d) else d for d in out]


__all__ = ["Plan", "State", "sym_decls", "sym_plan"]
