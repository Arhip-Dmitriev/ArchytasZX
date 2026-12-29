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

"""Lean 4 export of kernel theorems over the tensor-network semantics of the bundled Lean
library ``ArchytasZX`` (``archytaszx/lean``).

Every diagram becomes a ``Net``: one ``Node`` per diagram node, legs labelled by wire, boundary
slot ``i`` labelled ``i`` (outputs first, then inputs), wires labelled from a counter shared by
the whole export. Dimensions, phase vectors and the label dimensions go into one ``Env``. The
exported theorem states ``Equal E s N s' N'``: the two scaled networks are the same tensor.

Proof pieces:

* ``iso`` -- relabelling, node reordering and spider leg order, by ``isoB`` (``isoOKB``
  decided);
* a rule step -- ``iso`` into ``C ++ L``, ``rewrite`` with the rule's lemma, ``wire_elim`` per
  bare wire the rule leaves, ``iso`` onto the next diagram's network;
* ``Equal.symm`` and ``Equal.trans``.

A rule without a lemma in ``ArchytasZX/Rules.lean``, or an isomorphism the exporter cannot
match, becomes an axiom stating that one step over the same semantics, named ``unproved_*``.
:class:`NetUnsupported` is raised for a theorem outside the semantics: a chain, indexed, pair
or copy-scalar bang box, a box multiplicity depending on an induction, shift or lift index,
pending parameters, dangling ports, disagreeing wire dimensions, or a scalar, dimension or
phase this module cannot write in Lean.
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from itertools import pairwise
from typing import Any, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx import trace as _trace
from archytaszx.algebra import numfield
from archytaszx.algebra.algebraic import NotAlgebraicError
from archytaszx.algebra.branch import simplify
from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.pathsum import exact
from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase, Phase, PhaseVector
from archytaszx.algebra.scalar import ModDelta, Scalar
from archytaszx.diagram.bangbox import _mult_symbol
from archytaszx.diagram.compare import isomorphism
from archytaszx.diagram.graph import BangBoxId, Diagram, Direction, Node, NodeId, PortRef, Wire
from archytaszx.rewrite.engine import RewriteStep
from archytaszx.semantics.defined import Defined, defined_conditions
from archytaszx.semantics.denote import DenoteDomainError, resolve_dim
from archytaszx.semantics.digit_poly import DigitPoly, digit_poly
from archytaszx.semantics.lean_coef import Coefs, linear_turns
from archytaszx.semantics.lean_scalar import (
    II,
    NC,
    Field,
    Given,
    Inv,
    Om,
    Rt,
    Scalars,
    ScalarUnsupported,
    signed_parts,
)
from archytaszx.semantics.lean_stated import Bound, Hypothesis, LeanText, bound, carry

__all__ = ["NetUnsupported", "check", "export", "lean_project"]


class NetUnsupported(Exception):
    """A theorem or diagram outside the tensor-network export."""


class NetTooLarge(NetUnsupported):
    """A proof over the caller's size limit."""


class WorkCap(Exception):
    """A substitution plan whose dense residue leaf entries reached its cap."""


ONE = sp.Integer(1)
H_OFFSET = 1 << 16
_POSITIVE = (
    "(by first | omega | norm_num | positivity | (apply Nat.mul_pos <;> omega) "
    "| exact Nat.pos_pow_of_pos _ (by omega))"
)


_KINDS = {"Z": "Z", "X": "X", "F": "F", "T": "T", "Ti": "Ti", "W": "W", "B": "B", "S": "S"}
_RESERVED = frozenset(
    {"E", "Φ", "Ψ", "Δ", "labs", "k", "at", "by", "do", "fun", "in", "let", "if", "then", "else"}
    | {"end", "from", "have", "show", "with", "match", "theorem", "def", "axiom", "open"}
    | {"ex", "om", "fou", "Net", "Node", "Env", "Equal", "I", "π", "pi", "exp", "sqrt"}
    | {"F", "FC", "SpC", "ksOf", "bundL", "sS", "sG", "Δpos", "j", "h"}
)


PHASE_TABLE_MIN = 64
TABLE_CHUNK = 256
IN_TURN_PARTS = 3
"""Theorems carrying on a tree run from which the file is elaborated one theorem at a time."""
LIST_SPLIT = 4096
"""List literals longer than this are definitions of `LIST_CHUNK` entries joined by `++`."""
LIST_CHUNK = 2048
SHORT_LABS = 512
"""Labels from which a file of steps lists only the ones its table needs."""
UNLISTED = "Labels not listed have dimension index 0."
_STEP_THEOREMS = re.compile(r"(step\d+|D\d+_\w+|T\d+_\w+|main\w*)$")
DOC_MAX = 65536
"""Doc comments are cut to this many characters."""
BRIDGE_MIN = 1024
"""Diagrams of at least this many nodes have their bridge checked in parts."""
BRIDGE_RUN = 2048
"""Nodes per theorem of a bridge checked in parts."""
STEPS_LIN_MIN = 32
"""Proofs of several steps between phase-free diagrams with at least this many nodes together are
tried by linear forms before their steps are exported."""

BATCH_MIN = 2048
"""Exports of at least this many declarations are written in runs."""
BATCH_RUN = 200
"""Declarations per run."""
_BATCHED_RE = re.compile(
    r"(?:/--(?:(?!-/).)*-/\s*)?(?:set_option maxHeartbeats 0 in\s+)?(?:/--(?:(?!-/).)*-/\s*)?"
    r"(?:def|theorem|noncomputable def|lit_def) ",
    re.DOTALL,
)


def batched(source: str, least: int | None = None) -> str:
    """``source`` with its definitions and theorems in runs of `BATCH_RUN`, each run one
    `seq_cmds` command and its definitions noncomputable, when it has ``least`` (`BATCH_MIN`) of
    them."""
    blocks = source.split("\n\n")
    fits = [_BATCHED_RE.match(b) is not None for b in blocks]
    if sum(fits) < (BATCH_MIN if least is None else least):
        return source
    out: list[str] = []
    run: list[str] = []
    for b, fit in zip([*blocks, ""], [*fits, False], strict=True):
        if run and (not fit or len(run) == BATCH_RUN):
            out += ["seq_cmds", *run, "end_seq"]
            run = []
        if fit:
            run.append(re.sub(r"^def ", "noncomputable def ", b, flags=re.MULTILINE))
        else:
            out.append(b)
    return carry("\n\n".join(out[:-1]), source)


_PHASE_TABLES: dict[PhaseVector, tuple[list[int], int] | None] = {}
_PHASE_TABLES_MAX = 4096


def _turns(phase: Phase) -> sp.Expr:
    """The turns of ``phase``, a positive base with powers above and below a fraction bar in one
    power where its exponent then has one sign."""
    turns = phase.to_sympy_turns()
    return sp.Add(*(_one_power(term) for term in sp.Add.make_args(turns)))


def _one_power(term: sp.Expr) -> sp.Expr:
    powers: dict[sp.Expr, list[tuple[sp.Expr, sp.Expr]]] = {}
    for factor in sp.Mul.make_args(term):
        base, exponent = factor.as_base_exp()
        powers.setdefault(base, []).append((factor, exponent))
    out = []
    for base, found in powers.items():
        below = [e for _, e in found if e.could_extract_minus_sign()]
        whole = sp.expand(sp.Add(*(e for _, e in found)))
        signs = {a.could_extract_minus_sign() for a in sp.Add.make_args(whole) if a != 0}
        if base.is_positive and 0 < len(below) < len(found) and len(signs) < 2:
            out.append(base**whole)
        else:
            out += [factor for factor, _ in found]
    return sp.Mul(*out)


def _phase_table(pv: PhaseVector) -> tuple[list[int], int] | None:
    """The numerators by index and the common denominator of ``pv``'s phases in turns, when it
    has more than ``PHASE_TABLE_MIN`` entries, all rational, and no rule; kept per phase vector
    in ``_PHASE_TABLES``."""
    if pv.rule is not None:
        return None
    if pv in _PHASE_TABLES:
        return _PHASE_TABLES[pv]
    entries = {i: ph.to_sympy_turns() for i, ph in pv.entries().items()}
    tab: tuple[list[int], int] | None = None
    if len(entries) > PHASE_TABLE_MIN and all(v.is_Rational for v in entries.values()):
        pq = {i: (int(v.p), int(v.q)) for i, v in entries.items()}
        den = math.lcm(*(q for _p, q in pq.values()))
        nums = [0] * (max(entries) + 1)
        for i, (p, q) in pq.items():
            nums[i] = p * (den // q)
        tab = (nums, den)
    if len(_PHASE_TABLES) >= _PHASE_TABLES_MAX:
        _PHASE_TABLES.clear()
    _PHASE_TABLES[pv] = tab
    return tab


@dataclass(frozen=True)
class LNode:
    """One network node: kind, output and input labels, dimension and phase index."""

    kind: Any
    outs: tuple[int, ...]
    ins: tuple[int, ...]
    dim: int
    ph: int

    def lean(self) -> str:
        """The Lean ``Node`` literal."""
        return (
            f"⟨{_klean(self.kind)}, {_list(self.outs)}, {_list(self.ins)}, {self.dim}, {self.ph}⟩"
        )

    def labels(self) -> tuple[int, ...]:
        """Outputs then inputs."""
        return self.outs + self.ins

    def rename(self, f: Callable[[int], int]) -> LNode:
        """Every label through ``f``."""
        return replace(self, outs=tuple(map(f, self.outs)), ins=tuple(map(f, self.ins)))


@dataclass(frozen=True)
class LNet:
    """Nodes, summed labels and boundary labels."""

    nodes: tuple[LNode, ...]
    summed: tuple[int, ...]
    bnd: tuple[int, ...]

    def lean(self) -> str:
        """The Lean ``Net`` literal."""
        return f"⟨{_nodes(self.nodes)}, {_list(self.summed)}, {_list(self.bnd)}⟩"


@dataclass
class Labelled:
    """A diagram's network, with the node order and every port's label."""

    net: LNet
    order: tuple[NodeId, ...]
    port: dict[PortRef, int]
    name: str
    scalar_note: str
    source: Diagram | None = None


@dataclass(frozen=True)
class _Named:
    """A scalar written as a Lean definition applied to arguments."""

    text: str
    model: sp.Expr
    nonzero: str | None = None


@dataclass(frozen=True)
class Proof:
    """A Lean term proving ``Equal E left lhs right rhs``."""

    term: str
    left: object
    right: object


def _list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _nodes(ns: Sequence[LNode]) -> str:
    return "([" + ", ".join(n.lean() for n in ns) + "] : List Node)"


def _stated(term: str) -> list[str]:
    """Tactic lines chaining ``term`` in front of the goal, its type elaborated without the
    goal."""
    return [f"have hR := {term}", "refine Equal.trans hR ?_"]


def _pairs(ps: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"


def _comment(text: str) -> str:
    if len(text) > DOC_MAX:
        text = text[:DOC_MAX] + " …"
    return text.replace("-/", "- /").replace("/-", "/ -")


def _split_list(name: str, ty: str, items: Sequence[str]) -> tuple[list[str], str]:
    """Chunk definitions `{name}_{c}` of ``items`` and the term joining them by `++`, or none and
    the literal when ``items`` has at most `LIST_SPLIT` entries."""
    if len(items) <= LIST_SPLIT:
        return [], "[" + ", ".join(items) + "]"
    defs = [
        f"/-- Chunk {c} of `{name}`. -/\ndef {name}_{c} : List {ty} := "
        f"[{', '.join(items[i : i + LIST_CHUNK])}]"
        for c, i in enumerate(range(0, len(items), LIST_CHUNK))
    ]
    return defs, " ++ ".join(f"{name}_{c}" for c in range(len(defs)))


def short_labs(labs: Mapping[int, int], keep: Collection[int]) -> dict[int, int]:
    """The entries of ``labs`` that are not 0 or whose label is in ``keep``."""
    return {a: b for a, b in labs.items() if b or a in keep}


def check_labs(labs: Mapping[int, int], listed: Mapping[int, int]) -> None:
    """Raises unless ``listed``, 0 at every other label, agrees with ``labs``."""
    for a, b in labs.items():
        if listed.get(a, 0) != b:
            raise NetUnsupported(f"label {a} of dimension index {b} is not in the label table")


def _bridge_decls(
    tag: str,
    plan: tuple[int, int, int, int, int],
    dexpr: str,
    off: int,
    lname: str,
    n: int,
    w: int,
) -> list[str]:
    """The theorem `D{tag}_bd` that `D{tag}` of ``n`` nodes and ``w`` wires passes
    `DBridge.bridgeD`, from `BRIDGE_MIN` nodes on by its parts, the nodes and the wires' packing by
    chunk definitions where there are, else the nodes in runs of `BRIDGE_RUN`."""
    width, bits, packed, b, _table = plan
    d, net, wb, lt = f"D{tag}", f"N{tag}", f"WB{tag}", f"LT{tag}"
    args = f"{width} {bits} {b} {off} {wb} {lt} {dexpr} {net} {lname}"
    if n < BRIDGE_MIN:
        return [f"theorem {d}_bd : DBridge.bridgeD {args} = true := by decide +kernel"]
    parts = {
        "h": f"DBridge.bridgeH {width} {off} {dexpr} {net}",
        "k": f"(DBridge.ends {dexpr}).all (fun p => decide (p.pos < {width}) && "
        f"decide (DBridge.pkey {width} p < 2 ^ {bits}))",
        "w": f"(DBridge.packW {width} {bits} {dexpr}.wires == {wb})",
        "c": f"(({dexpr}.nodes.map fun n => n.outs.length + n.ins.length).sum == "
        f"(DBridge.ends {dexpr}).length)",
        "l": f"DBridge.labsOK {b} {lt} {dexpr}.bnd.length {off} {dexpr}.wires.length {lname}",
        "i": f"({net}.int == (List.range {dexpr}.wires.length).map ({off} + ·))",
    }
    zipped = f"({dexpr}.nodes.zip {net}.nodes)"
    fn = f"(fun q => DBridge.nodeOKD {width} {bits} {b} {off} {wb} {lt} {dexpr} q.1 q.2)"
    out = [
        f"theorem {d}_b{k} : {s} = true := by decide +kernel"
        for k, s in parts.items()
        if k != "w" or w <= LIST_SPLIT or dexpr != d
    ]
    names = " ".join(f"{d}_b{k}" for k in parts)
    bd = f"theorem {d}_bd : DBridge.bridgeD {args} = true :=\n  DBridge.bridgeR_ok {args} {names} "
    if w > LIST_SPLIT and dexpr == d:
        for c, i in enumerate(range(0, w, LIST_CHUNK)):
            k = min(LIST_CHUNK, w - i)
            part = (packed >> (2 * bits * i)) % (1 << (2 * bits * k))
            out += [
                f"/-- Chunk {c} of {wb}. -/\ndef {wb}_{c} : ℕ := 0x{part:x}",
                (
                    f"theorem {d}_bw{c} : DBridge.PackOK {width} {bits} {k} {wb}_{c} {d}w_{c} :=\n"
                    "  ⟨by decide +kernel, by decide +kernel⟩"
                ),
            ]
        count = len(range(0, w, LIST_CHUNK))
        chain = f"{d}_bw0" + "".join(f").cat {d}_bw{c}" for c in range(1, count))
        out.append(
            f"theorem {d}_bw : {parts['w']} = true :=\n"
            f"  DBridge.PackOK.eq ({'(' * (count - 1)}{chain}) (by decide +kernel)"
        )
    if n > LIST_SPLIT and dexpr == d:
        count = len(range(0, n, LIST_CHUNK))
        out += [
            f"theorem {d}_bn{c} : DBridge.RunOK {fn} {d}n_{c} {net}n_{c} :=\n"
            "  ⟨by decide +kernel, by decide +kernel⟩"
            for c in range(count)
        ]
        chain = f"{d}_bn0" + "".join(f").cat {d}_bn{c}" for c in range(1, count))
        out.append(f"{bd}({'(' * (count - 1)}{chain}).2")
        return out
    starts = list(range(0, n, BRIDGE_RUN))
    out += [
        f"theorem {d}_bn{a} : (({zipped}.drop {a}).take {BRIDGE_RUN}).all {fn} = true := "
        "by decide +kernel"
        for a in starts
    ]
    end = starts[-1] + BRIDGE_RUN
    out.append(f"theorem {d}_br{end} : ({zipped}.drop {end}).all {fn} = true := by decide +kernel")
    out += [
        f"theorem {d}_br{a} : ({zipped}.drop {a}).all {fn} = true :=\n"
        f"  DBridge.all_run {fn} {zipped} {a} {BRIDGE_RUN} {a + BRIDGE_RUN} rfl {d}_bn{a} "
        f"{d}_br{a + BRIDGE_RUN}"
        for a in reversed(starts)
    ]
    out.append(f"{bd}(DBridge.all_drop {fn} {zipped} {d}_br0)")
    return out


def _wire_chunks(tag: str, width: int, bits: int, packed: int, m: int) -> tuple[int, list[str]]:
    """The chunk size of the ``m`` wires of `D{tag}`, packed as ``packed``, and the chunks'
    definitions, their list `WS{tag}` and the theorem `D{tag}_w` that they pack the wires
    (`DBridge.WC`)."""
    dn = f"D{tag}"
    size = LIST_CHUNK if m > LIST_SPLIT else max(m, 1)
    spans = [(i, min(size, m - i)) for i in range(0, m, size)]
    out: list[str] = []
    names: list[str] = []
    for c, (i, k) in enumerate(spans):
        part = (packed >> (2 * bits * i)) % (1 << (2 * bits * k))
        names.append(f"WB{tag}_{c}")
        ws = " ++ ".join(f"{dn}w_{x}" for x in range(c + 1)) if m > LIST_SPLIT else f"{dn}.wires"
        prev = f"{dn}_w{c - 1}" if c else f"(DBridge.WC.nil {width} {bits} {size})"
        out += [
            f"/-- Wires {i} to {i + k - 1} of {dn}, packed. -/\ndef WB{tag}_{c} : ℕ := 0x{part:x}",
            (
                f"theorem {dn}_w{c} : DBridge.WC {width} {bits} {size} [{', '.join(names)}] "
                f"{i + k} ({ws}) :=\n  DBridge.WC.snoc {prev} WB{tag}_{c} {k} {i + k} _ "
                "(by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)"
            ),
        ]
    out += [
        f"/-- {dn}'s wires by chunks of {size}. -/\ndef WS{tag} : List ℕ := [{', '.join(names)}]",
        (
            f"theorem {dn}_w : DBridge.WC {width} {bits} {size} WS{tag} {m} {dn}.wires := "
            + (f"{dn}_w{len(spans) - 1}" if spans else f"DBridge.WC.nil {width} {bits} {size}")
        ),
    ]
    return size, out


def _chunk_bridge(
    tag: str, plan: tuple[int, int, int, int, int], d: Diagram, off: int, nd: str, bound: int
) -> list[str]:
    """The theorem `D{tag}_bd` that `D{tag}`, of dimension index 0 throughout, passes
    `DBridge.bridgeD` against the network of the nodes ``nd``, by chunks of its nodes and wires
    (`DBridge.bridgeL`); the labels stay below ``bound``."""
    width, bits, packed, _b, _table = plan
    dn = f"D{tag}"
    n, m = len(d.nodes), len(d.wires)
    ports = [*d.boundary_outputs, *d.boundary_inputs]
    bk = 0
    for r in reversed(ports):
        key = _pkey(width, (int(r.node_id), r.direction is Direction.OUTPUT, r.index))
        bk = (bk << bits) + key
    size, by_chunk = _wire_chunks(tag, width, bits, packed, m)
    out = [f"/-- {dn}'s boundary, packed. -/\ndef BK{tag} : ℕ := 0x{bk:x}", *by_chunk]
    out += [
        (
            f"/-- Whether a label is at a key of {dn}. -/\ndef {dn}f : ℕ → ℕ → Bool :=\n"
            f"  DBridge.legL {bits} {off} {len(ports)} {m} {size} BK{tag} WS{tag}"
        ),
    ]
    ids = sorted(int(x) for x in d.nodes)
    legs = [len(d.nodes[x].outputs) + len(d.nodes[x].inputs) for x in sorted(d.nodes)]
    step = LIST_CHUNK if n > LIST_SPLIT else max(n, 1)
    leaves = []

    def stated(x: tuple[int, ...], xs: str = "") -> str:
        a, b, lo, hi, s = x
        cs = " ++ ".join(f"{dn}n_{c}" for c in range(a // step, -(-b // step)))
        xs = xs or (f"({cs})" if n > LIST_SPLIT else f"{dn}.nodes")
        return f"DBridge.NC {width} {dn}f {nd} {a} {b} {lo} {hi} {s} {xs}"

    for c, a in enumerate(range(0, n, step)):
        b = min(a + step, n)
        lo = ids[a] if a else 0
        hi = ids[b] if b < n else ids[-1] + 1
        x = (a, b, lo, hi, sum(legs[a:b]))
        leaves.append((f"{dn}_n0_{c}", x))
        out.append(
            f"theorem {dn}_n0_{c} : {stated(x)} :=\n"
            f"  DBridge.NC.mk' (k := {b - a}) rfl (by decide +kernel) (by decide +kernel)"
        )
    top, x = leaves[0]
    for c, (q, y) in enumerate(leaves[1:], 1):
        x = (x[0], y[1], x[2], y[3], x[4] + y[4])
        out.append(f"theorem {dn}_n1_{c} : {stated(x)} :=\n  DBridge.NC.cat {top} {q} rfl")
        top = f"{dn}_n1_{c}"
    out.append(f"theorem {dn}_n : {stated(x, dn + '.nodes')} := {top}")
    out.append(
        f"theorem {dn}_bd : DBridge.bridgeD {width} {bits} 1 {off} "
        f"(DBridge.packW {width} {bits} {dn}.wires) 0 {dn} N{tag} labs = true :=\n"
        f"  DBridge.bridgeL (nd := {nd}) (M := {bound}) (by decide +kernel : "
        f"DBridge.goB {width} {bits} {dn}.bnd BK{tag} = true) (by decide +kernel) "
        f"(by decide) (by decide) {dn}_w {dn}_n"
    )
    return out


def _diagram_def(
    doc: str,
    name: str,
    nodes: Sequence[str],
    wires: Sequence[str],
    outs: Sequence[str],
    ins: Sequence[str],
) -> list[str]:
    """The definition of a diagram literal `{name}`, its long node and wire lists as chunk
    definitions."""
    dn, ns = _split_list(f"{name}n", "DNode", nodes)
    dw, ws = _split_list(f"{name}w", "(Port × Port)", wires)
    return [
        *dn,
        *dw,
        (
            f"/-- {doc} -/\ndef {name} : Diagram :=\n  {{ nodes := {ns},\n"
            f"    wires := {ws},\n"
            f"    outs := [{', '.join(outs)}],\n"
            f"    ins := [{', '.join(ins)}] }}"
        ),
    ]


def _net_def(doc: str, name: str, net: LNet) -> list[str]:
    """The definition of ``net`` as `{name}`, its long lists as chunk definitions."""
    if max(len(net.nodes), len(net.summed), len(net.bnd)) <= LIST_SPLIT:
        return [f"/-- {doc} -/\ndef {name} : Net := {net.lean()}"]
    dn, nodes = _split_list(f"{name}n", "Node", [n.lean() for n in net.nodes])
    ds, summed = _split_list(f"{name}s", "ℕ", [str(x) for x in net.summed])
    db, bnd = _split_list(f"{name}b", "ℕ", [str(x) for x in net.bnd])
    if not dn:
        nodes = f"({nodes} : List Node)"
    return [*dn, *ds, *db, f"/-- {doc} -/\ndef {name} : Net := ⟨{nodes}, {summed}, {bnd}⟩"]


def _erase(xs: Sequence[int], x: int) -> tuple[int, ...]:
    out = list(xs)
    out.remove(x)
    return tuple(out)


def _ren(pairs: Sequence[tuple[int, int]]) -> Callable[[int], int]:
    table: dict[int, int] = {}
    for a, b in pairs:
        table.setdefault(a, b)
    return lambda x: table.get(x, x)


def _perm_to_bijection(mapping: dict[int, int]) -> list[tuple[int, int]]:
    """``mapping`` extended to a bijection of its keys and values, as pairs."""
    keys = list(mapping)
    values = set(mapping.values())
    if len(values) != len(keys):
        raise NetUnsupported("the label renaming is not injective")
    spare_from = [v for v in sorted(values) if v not in mapping]
    spare_to = [k for k in keys if k not in values]
    pairs = [(k, mapping[k]) for k in keys]
    pairs += list(zip(spare_from, spare_to, strict=True))
    return [(a, b) for a, b in pairs if a != b]


OWN_NAME = re.compile(r"alg_theta|opaque_\d+|k_(?:lean_index|chain|pair)?|(?:x|xi)_lean_\d+")
"""Parameters that the exporters make themselves; others have a raw name ``table.n``, ``lift.n``."""


GREEK = (
    "alpha|beta|gamma|delta|epsilon|zeta|eta|theta|iota|kappa|mu|nu|xi|rho|sigma|tau|phi|chi|psi"
)


def parameter_name(raw: str) -> str:
    """The Lean variable of the parameter ``raw``: ``p_`` before all but a small letter or Greek
    word with digits and the exporters' own parameters."""
    plain = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if raw.startswith(("table.", "lift.")) or OWN_NAME.fullmatch(plain):
        return plain
    kept = re.fullmatch(rf"(?:[a-z]|{GREEK})[0-9]*", plain) and plain not in _RESERVED
    return plain if kept else f"p_{plain}"


def _sides(t: object) -> tuple[Diagram, Diagram]:
    from archytaszx.semantics.kernel import Theorem

    assert isinstance(t, Theorem)
    return t.lhs, t.rhs


def pair_coefficient(node: Node) -> sp.Expr:
    """``c/M`` for a pair-phase node of phase ``c x y / M``; :class:`NetUnsupported` for any
    other pair phase."""
    phase = node.phase
    if len(node.outputs) + len(node.inputs) != 2 or not isinstance(phase, PairPhase):
        raise NetUnsupported("a Zp node without two legs and a pair phase")
    coef = sp.cancel(sp.sympify(phase.pair.to_sympy_turns()) / (INDEX * INDEX2))
    num = sp.fraction(sp.together(coef))[0]
    if coef.has(INDEX) or coef.has(INDEX2) or not num.is_Integer or num == 0:
        raise NetUnsupported(f"a pair phase {phase} that is not c x y / M")
    return coef


def has_network(diagram: Diagram) -> bool:
    """Whether every node of ``diagram`` but its discards has a Lean kind."""
    try:
        for node in diagram.nodes.values():
            name = node.generator_type.name
            if name == "Zp":
                pair_coefficient(node)
            elif name != "G" and name not in _KINDS:
                return False
    except NetUnsupported:
        return False
    return True


def has_phase_count(diagram: Diagram) -> bool:
    """Whether a phase of ``diagram`` holds an integer symbol that is no dimension."""
    from archytaszx.algebra.phase import INDEX

    sizes = {
        x
        for n in diagram.nodes.values()
        for leg in (*n.inputs, *n.outputs)
        for x in leg.dim.free_symbols
    }
    return any(
        x.is_integer and x != INDEX and str(x.name) not in sizes
        for n in diagram.nodes.values()
        if n.phase is not None
        for x in n.phase.sympy_symbols()
    )


def rule_polynomial(turns: sp.Expr) -> tuple[sp.Poly, sp.Expr] | None:
    """A phase rule as an integer polynomial in the index, zero at 0, and its denominator; None
    for another rule."""
    from archytaszx.algebra.phase import INDEX

    num, den = sp.fraction(sp.cancel(sp.together(sp.sympify(turns))))
    if num.free_symbols - {INDEX}:
        return None
    poly = sp.Poly(num, INDEX)
    if not all(c.is_Integer for c in poly.all_coeffs()) or poly.eval(0) != 0:
        return None
    return poly, den


def has_plain_phases(diagram: Diagram) -> bool:
    """Whether every phase rule at a symbolic dimension is a :func:`rule_polynomial`."""
    return all(
        n.phase is None or n.phase.rule is None or rule_polynomial(n.phase.rule.to_sympy_turns())
        for n in diagram.nodes.values()
    )


def has_conditions(*diagrams: Diagram) -> bool:
    """Whether the Lean export can state where every scalar of ``diagrams`` is defined."""
    out = _Export(lambda d: "")
    try:
        for c in defined_conditions(*diagrams):
            for e in (c.base, c.exponent, *(d for _, d in c.ranges)):
                for x in e.free_symbols - {k for k, _ in c.ranges} if e is not None else ():
                    if x.is_integer:
                        out.sc.nats.add(str(x))
                    out.sym.name(x, "ℕ" if x.is_integer else "ℂ")
            out.condition(c)
    except NetUnsupported:
        return False
    return True


def without_lemma(rules: Iterable[str]) -> list[str]:
    """The names in ``rules`` that the export has no lemma for."""
    return [r for r in rules if r not in _RULES and r.removesuffix("_converse") not in _RULES]


def scalar_counts(*diagrams: Diagram) -> set[str]:
    """The nonnegative integer symbols of the scalars of ``diagrams``."""
    found = {s for d in diagrams for s in d.scalar.to_sympy().free_symbols}
    return {str(s.name) for s in found if s.is_integer and s.is_nonnegative}


class _Sym:
    """Sympy expressions written as Lean terms over the export's parameters."""

    def __init__(self) -> None:
        self.params: dict[str, tuple[str, str]] = {}
        self.counts: set[str] = set()
        self.deltas = False

    def own_kind(self, sym: sp.Symbol, kind: str) -> str:
        """``kind``, ℕ for a count of a scalar where a real or complex type is asked for."""
        count = str(sym.name) in self.counts
        if kind == "ℂ":
            count = count or bool(sym.is_integer and sym.is_nonnegative)
        return "ℕ" if count and kind in ("ℝ", "ℂ") else kind

    def name(self, sym: sp.Symbol, kind: str) -> str:
        raw = str(sym.name)
        if raw in self.params:
            return self.params[raw][0]
        plain = parameter_name(raw)
        taken = {v[0] for v in self.params.values()}
        while plain in taken:
            plain += "'"
        self.params[raw] = (plain, self.own_kind(sym, kind))
        return plain

    def kind_of(self, sym: sp.Symbol, default: str) -> str:
        raw = str(sym.name)
        return self.params[raw][1] if raw in self.params else self.own_kind(sym, default)

    def render(self, expr: sp.Expr, ty: str, sym_kind: str) -> str:
        """``expr`` as a Lean term of type ``ty`` (ℕ, ℝ or ℂ)."""
        expr = sp.sympify(expr)
        if expr == 1:
            return "1"
        if expr.is_Integer:
            v = int(expr)
            return f"({v} : {ty})" if v >= 0 else f"(-{-v} : {ty})"
        if expr.is_Rational:
            if ty == "ℕ":
                raise NetUnsupported(f"a rational {expr} where a natural number is required")
            return f"(({expr.p} : {ty}) / {expr.q})"
        if expr is sp.I:
            if ty != "ℂ":
                raise NetUnsupported("the imaginary unit outside ℂ")
            return "Complex.I"
        if expr is sp.pi:
            if ty == "ℕ":
                raise NetUnsupported("π where a natural number is required")
            return "(Real.pi : ℂ)" if ty == "ℂ" else "Real.pi"
        if expr.is_Symbol:
            kind = self.kind_of(expr, sym_kind)
            name = self.name(expr, kind)
            if kind == ty:
                return name
            if (kind, ty) in {("ℕ", "ℝ"), ("ℕ", "ℂ"), ("ℝ", "ℂ"), ("ℤ", "ℝ"), ("ℤ", "ℂ")}:
                return f"({name} : {ty})"
            raise NetUnsupported(f"symbol {expr} of type {kind} used as {ty}")
        if expr.is_Add:
            return "(" + " + ".join(self.render(a, ty, sym_kind) for a in expr.args) + ")"
        if expr.is_Mul:
            return "(" + " * ".join(self.render(a, ty, sym_kind) for a in expr.args) + ")"
        if expr.is_Pow:
            base, exp = expr.args
            if exp.is_Integer and int(exp) >= 0:
                return f"({self.render(base, ty, sym_kind)} ^ {int(exp)})"
            if not exp.is_number:
                up, down = signed_parts(exp)
                if down != 0:
                    if ty == "ℕ" or base.is_zero is not False:
                        raise NetUnsupported(f"the power {expr}")
                    low = self.render(base, ty, sym_kind)
                    below = f"({low} ^ {self.render(down, 'ℕ', sym_kind)})⁻¹"
                    if up == 0:
                        return below
                    return f"({self.render(base**up, ty, sym_kind)} * {below})"
                try:
                    power = self.render(exp, "ℕ", sym_kind)
                except NetUnsupported:
                    power = None
                if power is not None:
                    return f"({self.render(base, ty, sym_kind)} ^ {power})"
            if ty == "ℕ":
                raise NetUnsupported(f"{expr} is not a natural number")
            if exp.is_Integer:
                return f"({self.render(base, ty, sym_kind)} ^ {-int(exp)})⁻¹"
            if exp.is_Rational and exp.q == 2:
                root = f"(Real.sqrt {self.render(base, 'ℝ', sym_kind)} : {ty})"
                if ty == "ℝ":
                    root = f"Real.sqrt {self.render(base, 'ℝ', sym_kind)}"
                pw = int(exp.p)
                if pw == 1:
                    return f"({root})"
                if pw > 0:
                    return f"(({root}) ^ {pw})"
                return f"(({root}) ^ {-pw})⁻¹"
            raise NetUnsupported(f"the power {expr}")
        if isinstance(expr, sp.exp):
            if ty != "ℂ":
                raise NetUnsupported("an exponential outside ℂ")
            return f"Complex.exp {self.render(expr.args[0], 'ℂ', sym_kind)}"
        if self.deltas and isinstance(expr, ModDelta):
            if any(t.as_coeff_Mul()[0] < 0 for t in sp.Add.make_args(expr.args[0])):
                raise NetUnsupported(f"a negative term in {expr}")
            j, m = (self.render(a, "ℕ", sym_kind) for a in expr.args)
            return f"(if {j} % {m} = 0 then (1 : {ty}) else 0)"
        raise NetUnsupported(f"cannot write {expr} ({type(expr).__name__}) in Lean")


def _inference_field(t: object, name: str) -> object:
    """A field of a theorem's inference, for span labels."""
    return getattr(getattr(t, "inference", None), name, None)


class _Export:
    """Accumulates the tables, networks and proofs of one export."""

    mixed_ok: bool
    mixed: set[tuple[int, int]]
    env: str
    binders: str
    args: str
    hyps: str
    hyp_args: str

    def __init__(self, describe: Callable[[Diagram], str]) -> None:
        self.describe = describe
        self.sym = _Sym()
        self.dims: list[str] = []
        self.dim_key: dict[str, int] = {}
        self.phases: list[str] = ["fun _ => 0"]
        self.phase_specs: list[tuple[dict[int, sp.Expr], sp.Expr | None]] = [({}, None)]
        self.phase_key: dict[str, int] = {"": 0}
        self.phase_tables: dict[int, tuple[list[int], int]] = {}
        self.poly_phases = False
        self.phase_polys: dict[int, DigitPoly] = {}
        self.coef_pvs: dict[int, PhaseVector] = {}
        """The phase vector of each phase index at a symbolic dimension."""
        self.poly_of: dict[PhaseVector, DigitPoly | None] = {}
        self.table_names: dict[tuple[int, ...], str] = {}
        self.table_defs: list[str] = []
        self.weight_tab: dict[int, str] = {}
        self.coef_models: dict[str, dict[int, sp.Expr]] = {}
        self.labs: dict[int, int] = {}
        self.nb: int | None = None
        self.next_label = 0
        self.nets: dict[object, Labelled] = {}
        self.boxed: dict[str, tuple[Diagram, tuple[NodeId, ...]]] = {}
        self.boxed_mirror: dict[str, _BoxedMirror] = {}
        self.zero_labs: int | None = None
        """The bound of the labels when each has dimension index 0 and `LC{t}.nd` are the nodes of
        `N{t}`, else None."""
        self.literal_info: dict[
            str, tuple[Diagram, list[tuple[NodeId, int, int, list[int], list[int]]]]
        ] = {}
        self.original: tuple[dict[str, int], list[tuple[Diagram, Diagram]]] | None = None
        self.wire_alias = False
        self.raw_ix: dict[str, int] = {}
        self.raw_pairs: dict[int, int] = {}
        self.decls: list[str] = []
        self.checked: set[str] = set()
        self.end_labels: set[int] = set()
        self.count = 0
        self.unproved: list[str] = []
        self.scalar_gap = ""
        self.dim_exprs: list[sp.Expr] = []
        self.bund: dict[tuple[int, int], int] = {}
        self.bund_of: dict[int, tuple[int, int]] = {}
        self.bundles: dict[int, int] = {}
        self.mult_ix: dict[str, int] = {}
        self.mult_names: list[str] = []
        self.mult_exprs: list[sp.Expr] = []
        self.mult_bare: list[bool] = []
        self.ks_vals: list[str] = []
        self.ks_syms: list[sp.Expr] = []
        self.slots: tuple[int, ...] | None = None
        self.alias: dict[str, sp.Expr] = {}
        self.shadow: dict[str, int] = {}
        self.shadow_pairs: list[tuple[int, int]] = []
        self.mults: set[str] = set()
        self.mults_bound: frozenset[str] = frozenset()
        self.split_nested = False
        self.from_zero: set[str] = set()
        self.nonzero_counts: set[str] = set()
        self.where: list[Defined] = []
        self.where_mults: list[Defined] = []
        self.assumed: list[Hypothesis] = []
        self.own_tables: set[str] = set()
        self.sp_binders = self.sp_args = ""
        self.sp_hyps = self.sp_hyp_args = ""
        self.scalar_defs: list[str] = []
        self.unfold = "E"
        self.family = False
        self.alg_cert: numfield.FieldCertificate | None = None
        self.alg_everything = False
        self.contracted: tuple[Labelled, Labelled, str, sp.Expr, sp.Expr] | None = None
        self.box_syms: set[str] = set()
        self.naturals: set[str] = set()
        self.linked: set[str] = set()
        self.linked_pending: list[tuple[str, object, Labelled, Labelled]] = []
        self.fpos_lemmas = ""
        self.in_table = False
        self.sc = Scalars(
            nat=self.natural_name,
            other=lambda sym: (
                self.sym.name(self.table_sym(sym), self.sym.kind_of(sym, "ℂ")),
                self.sym.kind_of(sym, "ℂ"),
            ),
            positive=lambda text: _POSITIVE,
        )

    def natural_name(self, sym: sp.Symbol) -> str:
        """The name of a symbol of a natural exponent; ScalarUnsupported when it is bound over
        another type."""
        x = self.table_sym(sym)
        if (kind := self.sym.kind_of(x, "ℕ")) != "ℕ":
            raise ScalarUnsupported(f"{sym} over {kind} in an exponent")
        return self.sym.name(x, "ℕ")

    # tables

    def canon(self, e: sp.Expr) -> sp.Expr:
        """The representative of ``e`` among the dimensions assumed equal."""
        while str(e) in self.alias:
            e = self.alias[str(e)]
        return e

    def raw_dim(self, d: Dim) -> int:
        """The index of ``d`` itself, apart from the dimensions assumed equal to it."""
        i = self.dim(d)
        e0 = d.to_sympy()
        if str(self.canon(e0)) == str(e0):
            return i
        key = str(e0)
        if key not in self.shadow:
            self.shadow[key] = len(self.dims)
            self.dims.append(self.sym.render(e0, "ℕ", "ℕ"))
            self.dim_exprs.append(e0)
            self.sc.nats |= {str(x) for x in e0.free_symbols}
            self.shadow_pairs.append((self.shadow[key], i))
        return self.shadow[key]

    def faithful(self, d: Diagram, lab: Labelled) -> tuple[LNet, dict[int, int]]:
        """``lab``'s network with each node and label at its own dimension's index."""
        labs: dict[int, int] = {}
        for ref, x in lab.port.items():
            j = self.raw_dim(_port_dim(d, ref))
            if labs.setdefault(x, j) != j:
                raise NetUnsupported("a wire joins dimensions assumed equal")
        nodes = []
        for nid, n in zip(lab.order, lab.net.nodes, strict=True):
            node = d.nodes[nid]
            legs = (*node.inputs, *node.outputs)
            if node.generator_type.name == "B":
                n = replace(
                    n, dim=self.raw_dim(node.inputs[0].dim), ph=self.raw_dim(node.inputs[1].dim)
                )
            elif node.generator_type.name == "S":
                n = replace(
                    n, dim=self.raw_dim(node.outputs[0].dim), ph=self.raw_dim(node.outputs[1].dim)
                )
            elif legs:
                n = replace(n, dim=self.raw_dim(legs[0].dim))
            nodes.append(n)
        return LNet(tuple(nodes), lab.net.summed, lab.net.bnd), labs

    def assume(self, a: sp.Expr, b: sp.Expr) -> None:
        """Identify the dimensions ``a`` and ``b``."""
        ra, rb = self.canon(a), self.canon(b)
        if ra != rb:
            lo, hi = sorted((ra, rb), key=str)
            self.alias[str(hi)] = lo

    def dim(self, d: Dim) -> int:
        return self.dim_expr(d.to_sympy())

    def dim_expr(self, raw: sp.Expr) -> int:
        """The dimension index of the expression ``raw``."""
        e = self.canon(raw)
        key = str(e)
        if key not in self.dim_key:
            self.dim_key[key] = len(self.dims)
            self.dims.append(self.sym.render(e, "ℕ", "ℕ"))
            self.dim_exprs.append(e)
            self.sc.nats |= {str(x) for x in e.free_symbols}
        return self.dim_key[key]

    def table_get(self, nums: Sequence[int]) -> str:
        """Entry `k` of ``nums`` read from the definitions `PT{j}`, a list of chunks of
        `TABLE_CHUNK` entries each its own definition `PT{j}_{c}`."""
        key = tuple(nums)
        if key not in self.table_names:
            name = f"PT{len(self.table_names)}"
            self.table_names[key] = name
            rows = [key[i : i + TABLE_CHUNK] for i in range(0, len(key), TABLE_CHUNK)]
            for c, r in enumerate(rows):
                self.table_defs.append(
                    f"/-- Chunk {c} of a phase table. -/\ndef {name}_{c} : List ℤ := "
                    f"[{', '.join(map(str, r))}]"
                )
            parts = ", ".join(f"{name}_{c}" for c in range(len(rows)))
            self.table_defs.append(
                f"/-- A phase table in chunks of {TABLE_CHUNK}. -/\n"
                f"def {name} : List (List ℤ) := [{parts}]"
            )
        name = self.table_names[key]
        return f"({name}.getD (k / {TABLE_CHUNK}) []).getD (k % {TABLE_CHUNK}) 0"

    def phase_poly(self, pv: PhaseVector) -> DigitPoly | None:
        """With ``poly_phases``, the digit polynomial of ``pv``'s table at its concrete
        dimension; kept in ``poly_of``."""
        if not self.poly_phases or not pv.dim.is_concrete:
            return None
        if pv not in self.poly_of:
            tab = _phase_table(pv)
            self.poly_of[pv] = None if tab is None else digit_poly(tab[0], tab[1], pv.dim.to_int())
        return self.poly_of[pv]

    def phase_body(self, pv: PhaseVector) -> str:
        """The phases of ``pv`` in turns, as the body of a Lean ``fun k``: a packed table of
        numerators over one denominator when it has more than ``PHASE_TABLE_MIN`` rational
        entries and no rule, else a chain of cases."""
        tab = _phase_table(pv)
        dp = self.phase_poly(pv)
        if dp is not None:
            return f"((({dp.lean()} : ℤ) : ℝ) / {dp.den})"
        if tab is not None:
            nums, den = tab
            if len(nums) > TABLE_CHUNK:
                return f"((({self.table_get(nums)} : ℤ) : ℝ) / {den})"
            return f"(((([{', '.join(map(str, nums))}] : List ℤ).getD k 0 : ℤ) : ℝ) / {den})"
        parts = []
        for index, ph in sorted(pv.entries().items()):
            parts.append((index, self.sym.render(self.table_expr(_turns(ph)), "ℝ", "ℝ")))
        body = "0"
        for index, text in reversed(parts):
            body = f"if k = {index} then {text} else {body}"
        if pv.rule is not None:
            k = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
            turns = _turns(pv.rule).xreplace({INDEX: k})
            self.sym.params.setdefault(str(k.name), ("k", "ℕ"))
            self.sc.nats.add(str(k.name))
            rule = self.sym.render(self.table_expr(turns), "ℝ", "ℝ")
            body = f"({body}) + (if k = 0 then 0 else {rule})"
        return body

    def table_sym(self, sym: sp.Symbol) -> sp.Symbol:
        """``sym``, or inside a node table the parameter standing for a box multiplicity."""
        if self.in_table and str(sym.name) in self.box_syms:
            new = sp.Symbol(f"table.{sym.name}", integer=True, nonnegative=True)
            self.own_tables.add(self.sym.name(new, "ℕ"))
            self.sc.nats.add(str(new.name))
            return new
        return sym

    def table_expr(self, expr: sp.Expr) -> sp.Expr:
        """``expr`` with its box multiplicities replaced by their table parameters."""
        return expr.xreplace({x: self.table_sym(x) for x in expr.free_symbols})

    def phase(self, pv: PhaseVector | None) -> int:
        if pv is None or pv.is_zero:
            return 0
        outer, self.in_table = self.in_table, True
        try:
            return self._phase(pv)
        finally:
            self.in_table = outer

    def _phase(self, pv: PhaseVector) -> int:
        body = self.phase_body(pv)
        weights = self.weights(pv) if pv.is_weighted else None
        key = body if weights is None else f"{body}|{weights}"
        if key not in self.phase_key:
            self.phase_key[key] = len(self.phases)
            if weights is not None:
                self.weight_tab[len(self.phases)] = weights
            if not pv.dim.is_concrete:
                self.coef_pvs[len(self.phases)] = pv
            self.phases.append(f"fun k => {body}")
            tab = _phase_table(pv)
            dp = self.phase_poly(pv)
            if dp is not None and weights is None:
                self.phase_polys[len(self.phases) - 1] = dp
            elif tab is not None and weights is None:
                self.phase_tables[len(self.phases) - 1] = tab
            self.phase_specs.append(
                (
                    {i: _turns(ph) for i, ph in pv.entries().items()},
                    None if pv.rule is None else _turns(pv.rule),
                )
            )
        return self.phase_key[key]

    def weights(self, pv: PhaseVector) -> str:
        """The coefficient vector of ``pv`` as the body of a Lean ``fun k``; its models kept in
        ``coef_models`` under the body."""
        if not pv.dim.is_concrete:
            return self.weights_rule(pv)
        models = {k: self.scalar(pv.coefficient(k)) for k in range(1, pv.dim.to_int())}
        body = "1"
        for index, model in sorted(models.items(), reverse=True):
            body = f"if k = {index} then {self.sc.text(model)} else {body}"
        self.coef_models[body] = models
        return body

    def weights_rule(self, pv: PhaseVector) -> str:
        """The coefficient vector of ``pv`` at a symbolic dimension: :meth:`weight_body` times
        e^{2πi} of its phases, as the body of a Lean ``fun k``."""
        body = self.weight_body(pv)
        if pv.entries() or pv.rule is not None:
            return f"({body}) * ex ({self.phase_body(pv)})"
        return body

    def weight_body(self, pv: PhaseVector) -> str:
        """The weights of ``pv`` at a symbolic dimension, its entries, then its rule, as the body
        of a Lean ``fun k``."""
        rule = pv.weight_rule
        if rule is not None and INDEX in rule.to_sympy().free_symbols:
            k = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
            self.sym.params.setdefault(str(k.name), ("k", "ℕ"))
            self.sc.nats.add(str(k.name))
            try:
                body = self.sc.text(self.sc._model(rule.to_sympy().xreplace({INDEX: k})))
            except ScalarUnsupported as exc:
                raise NetUnsupported(str(exc)) from exc
        else:
            body = "1" if rule is None else self.sc.text(self.scalar(rule))
        for index, weight in sorted(pv.weights().items(), reverse=True):
            body = f"if k = {index} then {self.sc.text(self.scalar(weight))} else {body}"
        return f"if k = 0 then 1 else {body}"

    def zp_kind(self, node: Node) -> tuple[Any, int]:
        """A pair-phase node's kind ``("ZP", dx, dy, c)`` and modulus index, its phase
        ``c x y / M``; :class:`NetUnsupported` for any other pair phase."""
        legs = (*node.outputs, *node.inputs)
        num, den = sp.fraction(sp.together(pair_coefficient(node)))
        dx, dy = self.dim(legs[0].dim), self.dim(legs[1].dim)
        return ("ZP", dx, dy, int(num)), self.dim_expr(den)

    def kind_ph(self, kind: str, pv: PhaseVector | None, aux: int) -> tuple[str, int]:
        """A node's Lean kind and phase index: a weighted Z or X spider is ``ZW`` or ``XW``."""
        if kind not in ("Z", "X"):
            return kind, aux
        ph = self.phase(pv)
        if pv is not None and pv.is_weighted:
            return ("ZW" if kind == "Z" else "XW"), ph
        return kind, ph

    def label(self, dim: int) -> int:
        lab = self.next_label
        self.next_label += 1
        self.labs[lab] = dim
        self.peel_reg(lab, H_OFFSET)
        return lab

    def peel_reg(self, lab: int, off: int) -> None:
        """Declare ``lab + off`` with the dimension ``lab``'s bundle bundles."""
        dim = self.labs.get(lab)
        if dim in self.bund_of:
            self.labs.setdefault(lab + off, self.bund_of[dim][0])

    def scalar(self, s: Scalar) -> sp.Expr:
        try:
            return self.sc.model(s.to_sympy())
        except ScalarUnsupported as exc:
            raise NetUnsupported(str(exc)) from exc

    def text(self, k: object) -> str:
        """A scalar model or product tree as Lean."""
        if isinstance(k, _Named):
            return k.text
        if isinstance(k, tuple):
            return f"({self.text(k[1])} * {self.text(k[2])})"
        return self.sc.text(k)

    def drop_ones(self, k: object) -> str:
        """A product tree as Lean without the factors ``simp only [one_mul, mul_one]`` removes."""
        if isinstance(k, _Named):
            return k.text
        if isinstance(k, tuple):
            left, right = self.drop_ones(k[1]), self.drop_ones(k[2])
            if left == "1":
                return right
            if right == "1":
                return left
            return f"({left} * {right})"
        return self.sc.text(k)

    def nonzero(self, k: object) -> str:
        """A Lean proof that a product tree is nonzero."""
        if isinstance(k, tuple):
            return f"(mul_ne_zero {self.nonzero(k[1])} {self.nonzero(k[2])})"
        if isinstance(k, _Named):
            return k.nonzero or f"(by (try simp only [{self.sdefs()}]); nzt)"
        try:
            return self.sc.nonzero_expr(k)
        except ScalarUnsupported as exc:
            raise NetUnsupported(str(exc)) from exc

    def flat(self, k: object) -> sp.Expr:
        """A product tree as one model."""
        if isinstance(k, _Named):
            return k.model
        if isinstance(k, tuple):
            return self.flat(k[1]) * self.flat(k[2])
        return k

    # networks

    def node_dims(self, d: Diagram, nid: NodeId) -> tuple[int, int]:
        node = d.nodes[nid]
        name = node.generator_type.name
        if name == "B":
            return self.dim(node.inputs[0].dim), self.dim(node.inputs[1].dim)
        if name == "S":
            return self.dim(node.outputs[0].dim), self.dim(node.outputs[1].dim)
        try:
            return self.dim(resolve_dim(node)), 0
        except DenoteDomainError:
            legs = {self.dim(p.dim) for p in (*node.inputs, *node.outputs)}
            if node.phase is not None:
                legs.add(self.dim(node.phase.dim))
            if len(legs) != 1:
                if not getattr(self, "mixed_ok", False):
                    raise NetUnsupported(f"node {nid} has legs of different dimensions") from None
                first = self.dim(next(iter((*node.inputs, *node.outputs))).dim)
                self.mixed |= {(i, first) for i in legs if i != first}
                return first, 0
            return legs.pop(), 0

    def mult_index(self, name: str) -> int:
        """The index of the multiplicity symbol ``name``."""
        return self.mult_of(_mult_symbol(name))

    def mult_of(self, expr: sp.Expr) -> int:
        """The index of the multiplicity ``expr``: a symbol, a number or a compound."""
        key = str(expr)
        if key not in self.mult_ix:
            if expr.is_Symbol:
                self.mults.add(key)
                self.sc.nats.add(key)
                text = self.sym.name(_mult_symbol(key), "ℕ")
            else:
                for x in sorted(expr.free_symbols, key=str):
                    self.mult_index(str(x))
                text = self.sym.render(expr, "ℕ", "ℕ")
            self.mult_ix[key] = len(self.mult_names)
            self.mult_names.append(text)
            self.mult_exprs.append(_mult_symbol(key) if expr.is_Symbol else expr)
            self.mult_bare.append(bool(expr.is_Symbol))
            self.family = True
            self.unfold = _FAMILY_UNFOLD
        return self.mult_ix[key]

    def box_mult(self, d: Diagram, bid: BangBoxId) -> int:
        """The multiplicity index of a box of ``d``; with :attr:`split_nested`, an index of its
        own, of the same value, inside a box of the same multiplicity."""
        box = d.bang_boxes[bid]
        expr = box.multiplicity.to_sympy()
        i = self.mult_of(expr)
        depth, up = 0, box.parent
        while self.split_nested and up is not None and up in d.bang_boxes:
            depth += d.bang_boxes[up].multiplicity.to_sympy() == expr
            up = d.bang_boxes[up].parent
        if not depth:
            return i
        key = f"{expr} inside" + f" {expr}" * depth
        if key not in self.mult_ix:
            self.mult_ix[key] = len(self.mult_names)
            self.mult_names.append(self.mult_names[i])
            self.mult_exprs.append(self.mult_exprs[i])
            self.mult_bare.append(False)
        return self.mult_ix[key]

    def node_chain(self, d: Diagram) -> dict[NodeId, tuple[tuple[int, ...], Chain]]:
        """Each boxed node's node boxes outermost first, with their multiplicity indices."""
        if any(box.is_extended for box in d.bang_boxes.values()):
            raise NetUnsupported("a chain, indexed, pair or copy-scalar bang box")
        boxes = {bid: box for bid, box in d.bang_boxes.items() if box.node_scope}

        def depth(bid: BangBoxId) -> int:
            n, b = 0, boxes[bid].parent
            while b is not None:
                n += 1
                b = d.bang_boxes[b].parent if b in d.bang_boxes else None
            return n

        out: dict[NodeId, tuple[tuple[int, ...], Chain]] = {}
        for nid in d.nodes:
            mine = sorted((bid for bid, box in boxes.items() if nid in box.node_scope), key=depth)
            if not mine:
                continue
            if boxes[mine[0]].parent is not None or any(
                boxes[b].parent != a for a, b in pairwise(mine)
            ):
                raise NetUnsupported("node boxes that do not nest")
            out[nid] = (
                tuple(mine),
                tuple(self.box_mult(d, b) for b in mine),
            )
        return out

    def bundle_dim(self, base: int, m: int) -> int:
        """The dimension index of a bundle along multiplicity ``m`` of the index ``base``."""
        if (base, m) not in self.bund:
            i = len(self.dims)
            self.bund[(base, m)] = i
            self.bund_of[i] = (base, m)
            self.dims.append(self.dims[base])
            self.dim_exprs.append(self.dim_exprs[base])
        return self.bund[(base, m)]

    def dim_for(self, base: int, chain: Chain) -> int:
        """The dimension index bundling ``base`` along ``chain``, outermost first."""
        idx = base
        for m in reversed(chain):
            idx = self.bundle_dim(idx, m)
        return idx

    def bundle_label(self, base: int, m: int) -> int:
        """A fresh bundle label along ``m`` of the index ``base``."""
        return self.label(self.bundle_dim(base, m))

    def chain(self, i: int) -> Chain:
        out: list[int] = []
        while i in self.bund_of:
            i, m = self.bund_of[i]
            out.append(m)
        return tuple(out)

    def root(self, i: int) -> int:
        while i in self.bund_of:
            i = self.bund_of[i][0]
        return i

    def label_chain(self, x: int) -> Chain:
        return self.chain(self.labs.get(x, 0))

    def isb(self, m: int) -> Callable[[int], bool]:
        """Whether a label is a bundle along ``m`` outermost."""
        return lambda x: self.label_chain(x)[:1] == (m,)

    def leg_tails(self, n: LNode, skip: int = 0) -> dict[tuple[str, int], Chain]:
        """``n``'s legs whose label bundles beyond its own ``skip`` copies, with the rest of
        their chain."""
        out: dict[tuple[str, int], Chain] = {}
        for side, legs in (("o", n.outs), ("i", n.ins)):
            for j, x in enumerate(legs):
                c = self.label_chain(x)[skip:]
                if c:
                    out[(side, j)] = c
        return out

    def env_text(self, vals: Sequence[str]) -> str:
        """The family's environment at the multiplicity values ``vals``."""
        fam = f"(F {self.sp_args})" if self.sp_args else "F"
        return f"({fam}.env (ksOf [{', '.join(vals)}]))"

    def fam_text(self) -> str:
        return f"(F {self.sp_args})" if self.sp_args else "F"

    def sdefs(self) -> str:
        """The scalar definitions to unfold in a scalar proof."""
        return ", ".join(self.scalar_defs)

    def fpos(self) -> str:
        """``Fpos`` applied to the family's parameters and their ``0 < n`` hypotheses."""
        hyps = [h for h in self.sp_hyp_args.split() if re.match(r"h_(?!def\d)", h)]
        return _join("Fpos", self.sp_args, *hyps)

    def bund_pos(self) -> str:
        """A proof that every bundle base is positive."""
        return f"(fun _ _ _ => Fam.dimv_pos _ _ _ ({self.fpos()} _))"

    def translate(
        self,
        d: Diagram,
        slots: Sequence[int] | None,
        alloc: Callable[[int, Chain], int],
        register: bool = True,
        dims_out: dict[int, int] | None = None,
    ) -> tuple[LNet, tuple[NodeId, ...], dict[PortRef, int]]:
        """``d`` as a network with boundary slot ``i`` labelled ``slots[i]``, internal labels
        from ``alloc(dim, chain)``."""
        nodes_of = self.node_chain(d)
        port_box: dict[PortRef, Chain] = {}
        holders: dict[PortRef, list[BangBoxId]] = {}
        for bid, box in sorted(d.bang_boxes.items()):
            for ref in box.port_scope:
                holders.setdefault(ref, []).append(bid)
        for ref, bids in holders.items():
            inner = nodes_of[ref.node_id][0][-1] if ref.node_id in nodes_of else None
            byid = {b: d.bang_boxes[b] for b in bids}
            top = [b for b in bids if byid[b].parent not in byid]
            if len(top) != 1 or byid[top[0]].parent != inner:
                raise NetUnsupported("a port box outside its node's innermost box")
            order = [top[0]]
            while len(order) < len(bids):
                nxt = [b for b in bids if byid[b].parent == order[-1]]
                if len(nxt) != 1:
                    raise NetUnsupported("port boxes that do not nest")
                order.append(nxt[0])
            port_box[ref] = tuple(self.box_mult(d, b) for b in order)
        outs, ins = d.boundary_outputs, d.boundary_inputs
        refs = (*outs, *ins)
        if slots is not None and len(slots) != len(refs):
            raise NetUnsupported("the boundary does not match")
        port: dict[PortRef, int] = {}
        tails: dict[PortRef, Chain] = {}
        for i, ref in enumerate(refs):
            base = self.dim(_port_dim(d, ref))
            own = nodes_of.get(ref.node_id, ((), ()))[1]
            extra = port_box.get(ref, ())
            want = self.dim_for(base, own + extra)
            if extra:
                tails[ref] = extra
            lab = slots[i] if slots is not None else i
            if register:
                if self.labs.setdefault(lab, want) != want:
                    raise NetUnsupported("a boundary slot changes dimension")
                self.peel_reg(lab, H_OFFSET)
            if dims_out is not None:
                dims_out[lab] = want
            port[ref] = lab
        internal = []
        for wire in sorted(d.wires, key=lambda w: w.sort_key()):
            da, db = _port_dim(d, wire.a), _port_dim(d, wire.b)
            if self.dim(da) != self.dim(db):
                raise NetUnsupported(f"a wire joins dimensions {da} and {db}")
            if wire.a in port_box or wire.b in port_box:
                raise NetUnsupported("a port box on a wire")
            ba = nodes_of.get(wire.a.node_id, ((), ()))
            bb = nodes_of.get(wire.b.node_id, ((), ()))
            if ba[0][: len(bb[0])] == bb[0]:
                chain, short, n_short = ba[1], wire.b, len(bb[1])
            elif bb[0][: len(ba[0])] == ba[0]:
                chain, short, n_short = bb[1], wire.a, len(ba[1])
            else:
                raise NetUnsupported("a wire between two node boxes")
            if len(chain) > n_short:
                tails[short] = chain[n_short:]
            lab = alloc(self.dim(da), chain)
            if dims_out is not None:
                dims_out[lab] = self.dim_for(self.dim(da), chain)
            port[wire.a] = port[wire.b] = lab
            internal.append(lab)
        node_order = tuple(sorted(d.nodes))
        nodes = []
        for nid in node_order:
            node = d.nodes[nid]
            zp = self.zp_kind(node) if node.generator_type.name == "Zp" else None
            kind = zp[0] if zp is not None else _KINDS.get(node.generator_type.name)
            if kind is None:
                raise NetUnsupported(f"generator {node.generator_type.name} has no Lean kind")
            legs = []
            pos: dict[tuple[str, int], Chain] = {}
            for direction, side in ((Direction.OUTPUT, "o"), (Direction.INPUT, "i")):
                row = []
                for i in range(len(node.legs(direction))):
                    ref = PortRef(nid, direction, i)
                    if ref not in port:
                        raise NetUnsupported(f"port {ref} is neither wired nor on the boundary")
                    row.append(port[ref])
                    if ref in tails:
                        pos[(side, i)] = tails[ref]
                legs.append(tuple(row))
            if zp is not None:
                dim, ph = zp[1], 0
            else:
                dim, aux = self.node_dims(d, nid)
                kind, ph = self.kind_ph(kind, node.phase, aux)
            o, i_ = legs
            bnode = _bundle_node(LNode(kind, o, i_, dim, ph), pos)
            k = bnode.kind
            if nid in nodes_of:
                if not _copyable(k):
                    raise NetUnsupported(f"a boxed {kind} node")
                for m in reversed(nodes_of[nid][1]):
                    k = ("Bun", m, k)
            nodes.append(LNode(k, bnode.outs, bnode.ins, dim, ph))
        bnd = tuple(slots) if slots is not None else tuple(range(len(refs)))
        return LNet(tuple(nodes), tuple(internal), bnd), node_order, port

    def labelled(self, d: Diagram, slots: Sequence[int] | None = None) -> Labelled:
        key = (self.structure_key(d), tuple(slots) if slots is not None else None)
        if key in self.nets:
            return self.nets[key]
        if slots is None and not d.bang_boxes:
            nb = len(d.boundary_outputs) + len(d.boundary_inputs)
            if self.nb is None:
                self.nb = nb
                self.next_label = max(self.next_label, nb)
            elif self.nb != nb:
                raise NetUnsupported("the diagrams have different boundaries")
        if slots is None:
            self.next_label = max(self.next_label, len(d.boundary_outputs) + len(d.boundary_inputs))

        def alloc(dim: int, chain: Chain) -> int:
            return self.label(self.dim_for(dim, chain))

        net, order, port = self.translate(d, slots, alloc)
        name = f"N{len(self.nets)}"
        source = d if slots is None and not d.bang_boxes else None
        labelled = Labelled(net, order, port, name, str(d.scalar.to_sympy()), source)
        self.nets[key] = labelled
        if slots is None and d.bang_boxes:
            self.boxed[name] = (d, order)
        self.decls += _net_def(_comment(self.describe(d)), name, net)
        return labelled

    def diagram_literal(
        self,
        d: Diagram,
        net: LNet,
        name: str,
        own: bool = False,
        labs: tuple[str, Mapping[int, int]] | None = None,
        bridge: bool = True,
    ) -> tuple[str, int] | None:
        """``d`` as a Lean ``Diagram`` named after ``name``, with the offset of ``net``'s wire
        labels and, with ``bridge``, its translation and check against ``labs`` (Lean name and
        table, the export's ``labs`` by default); ``None`` when the labels are not consecutive."""
        nb = len(d.boundary_outputs) + len(d.boundary_inputs)
        off = net.summed[0] if net.summed else nb
        if net.summed != tuple(range(off, off + len(net.summed))):
            return None
        self.end_labels |= {*range(nb), *net.summed}

        def port(ref: PortRef) -> str:
            out = "true" if ref.direction is Direction.OUTPUT else "false"
            return f"⟨{int(ref.node_id)}, {out}, {ref.index}⟩"

        nodes = []
        info: list[tuple[NodeId, int, int, list[int], list[int]]] = []
        for nid, n in zip(sorted(d.nodes), net.nodes, strict=True):
            node = d.nodes[nid]
            dimfn = self.raw_dim if own else self.raw_index
            outs = _list([dimfn(p.dim) for p in node.outputs])
            ins = _list([dimfn(p.dim) for p in node.inputs])
            legs = [*node.outputs, *node.inputs]
            ndim = n.dim
            if not own and legs and n.dim == self.dim(legs[0].dim) and n.kind not in ("B", "S"):
                ndim = self.raw_index(legs[0].dim)
            nodes.append(f"⟨{int(nid)}, {_klean(n.kind)}, {ndim}, {n.ph}, {outs}, {ins}⟩")
            info.append(
                (
                    nid,
                    ndim,
                    n.ph,
                    [dimfn(p.dim) for p in node.outputs],
                    [dimfn(p.dim) for p in node.inputs],
                )
            )
        wires = [f"({port(w.a)}, {port(w.b)})" for w in sorted(d.wires, key=lambda w: w.sort_key())]
        dname = f"D{name[1:]}"
        if not own:
            self.literal_info[dname] = (d, info)
        self.decls += _diagram_def(
            f"{_comment(self.describe(d))}, as the engine's diagram.",
            dname,
            nodes,
            wires,
            list(map(port, d.boundary_outputs)),
            list(map(port, d.boundary_inputs)),
        )
        dexpr = self.dim_ids(dname)
        if not bridge:
            return dexpr, off
        lname, ltab = labs or ("labs", self.labs)
        pairs = self.raw_pairs if self.raw_ix else {}
        leg_dims = [
            (
                [pairs.get(dimfn(p.dim), dimfn(p.dim)) for p in d.nodes[nid].outputs],
                [pairs.get(dimfn(p.dim), dimfn(p.dim)) for p in d.nodes[nid].inputs],
            )
            for nid in sorted(d.nodes)
        ]
        plan = _bridge_plan(d, net, off, leg_dims, ltab)
        if plan is not None and self.zero_labs is not None and dexpr == dname and not plan[4]:
            tag, (width, bits, *_) = name[1:], plan
            packed = f"(DBridge.packW {width} {bits} {dname}.wires)"
            args = f"{width} {bits} 1 {off} {packed} 0 {dname} {name} labs"
            self.decls += [
                *_chunk_bridge(tag, plan, d, off, f"LC{tag}.nd", self.zero_labs),
                (
                    f"theorem {dname}_net : {dname}.toNet {off} = {name} := "
                    f"(DBridge.bridgeD_ok {args} {dname}_bd).2"
                ),
                (
                    f"theorem {dname}_chk : {dname}.check labs {off} = true := "
                    f"(DBridge.bridgeD_ok {args} {dname}_bd).1"
                ),
            ]
            self.checked.add(dname)
            return dexpr, off
        if plan is None:
            self.decls.append(
                f"theorem {dname}_net : {dexpr}.toNet {off} = {name} := by decide +kernel"
            )
            return dexpr, off
        width, bits, wb, b, table = plan
        tag = name[1:]
        args = f"{width} {bits} {b} {off} WB{tag} LT{tag} {dexpr} {name} {lname}"
        self.decls += [
            f"/-- {dname}'s wires, packed. -/\ndef WB{tag} : ℕ := 0x{wb:x}",
            (
                f"/-- {dname}'s dimension index at each label, {b} bits each. -/\n"
                f"def LT{tag} : ℕ := 0x{table:x}"
            ),
            *_bridge_decls(tag, plan, dexpr, off, lname, len(net.nodes), len(wires)),
            (
                f"theorem {dname}_net : {dexpr}.toNet {off} = {name} := "
                f"(DBridge.bridgeD_ok {args} {dname}_bd).2"
            ),
            (
                f"theorem {dname}_chk : {dexpr}.check {lname} {off} = true := "
                f"(DBridge.bridgeD_ok {args} {dname}_bd).1"
            ),
        ]
        self.checked.add(dname)
        return dexpr, off

    def original_block(self) -> str:
        """The final ``_diagrams`` theorem restated over the original diagrams of
        :attr:`original`: their dimension, phase and weight tables with the substituted
        dimension symbols free (``Δo``, ``Φo``, ``Ψo``), those tables equal to the export's at
        the substituted values, and the theorem for every value of the symbols equal to them."""
        assert self.original is not None
        sigma, sources = self.original
        if self.raw_ix or self.alg_cert is not None:
            raise NetUnsupported("an original-diagram statement with identified dimensions")
        final = next(
            (
                x
                for x in reversed(self.decls)
                if re.search(r"^theorem \S+_diagrams :", x, re.MULTILINE)
            ),
            None,
        )
        if final is None:
            raise NetUnsupported("no diagram statement to restate over the original diagrams")
        head = re.search(r"^theorem (\S+) :\n    ", final, re.MULTILINE)
        assert head is not None
        fname = head.group(1)
        stmt = final[head.end() : final.index(" := by", head.end())]
        dim_over: dict[int, sp.Expr] = {}
        ph_over: dict[int, PhaseVector] = {}
        values = {sp.Symbol(k): v for k, v in sigma.items()}

        def at(e: sp.Expr) -> sp.Expr:
            return e.xreplace(
                {
                    x: values[sp.Symbol(x.name)]
                    for x in e.free_symbols
                    if sp.Symbol(x.name) in values
                }
            )

        def add_dim(i: int, dim: Dim) -> None:
            e = self.canon(dim.to_sympy())
            if sp.simplify(at(e) - self.dim_exprs[i]) != 0:
                raise NetUnsupported("an original dimension does not substitute to the export's")
            if i in dim_over and sp.simplify(dim_over[i] - e) != 0:
                raise NetUnsupported("two original dimensions share one index")
            dim_over[i] = e

        for dname in sorted(set(re.findall(r"\bD\d+\b", stmt))):
            rd, info = self.literal_info[dname]
            key = self.structure_key(rd)
            orig = next((o for m, o in sources if m is rd or self.structure_key(m) == key), None)
            if orig is None:
                raise NetUnsupported(f"no original diagram for {dname}")
            for nid, ndim, ph, outs, ins in info:
                on, rn = orig.nodes.get(nid), rd.nodes[nid]
                if (
                    on is None
                    or on.generator_type is not rn.generator_type
                    or len(on.outputs) != len(outs)
                    or len(on.inputs) != len(ins)
                ):
                    raise NetUnsupported("the original diagram differs from the restricted one")
                for idx, port in zip([*outs, *ins], [*on.outputs, *on.inputs], strict=True):
                    add_dim(idx, port.dim)
                if ndim not in (*outs, *ins):
                    if on.phase is None:
                        raise NetUnsupported("a node dimension without legs or phase")
                    add_dim(ndim, on.phase.dim)
                if ph != 0:
                    if on.phase is None:
                        raise NetUnsupported("a phase index without an original phase")
                    if ph in ph_over and ph_over[ph] != on.phase:
                        raise NetUnsupported("two original phases share one index")
                    ph_over[ph] = on.phase
        saved = (dict(self.sym.params), set(self.sc.nats))
        outer, self.in_table = self.in_table, True
        try:
            dtext = {i: self.sym.render(e, "ℕ", "ℕ") for i, e in dim_over.items()}
            ptext = {i: f"fun k => {self.phase_body(pv)}" for i, pv in ph_over.items()}
            wtext = {i: self.weights(pv) for i, pv in ph_over.items() if pv.is_weighted}
            names = {}
            for e in dim_over.values():
                for x in e.free_symbols:
                    if x.name in sigma:
                        names[x.name] = self.sym.name(x, "ℕ")
        finally:
            self.in_table = outer
            self.sym.params.clear()
            self.sym.params.update(saved[0])
            self.sc.nats.clear()
            self.sc.nats.update(saved[1])
        if set(self.weight_tab) != set(self.weight_tab) | set(wtext):
            raise NetUnsupported("an original weight vector at an unweighted index")
        params = [(n, ty) for _, n, ty in self.param_items()]
        eb = " ".join(f"({n} : {ty})" for n, ty in params)
        ea = " ".join(n for n, _ in params)
        syms = sorted(names)
        ob = _join(*(f"({names[x]} : ℕ)" for x in syms), eb)
        oa = _join(*(names[x] for x in syms), ea)
        va = _join(*(str(sigma[x]) for x in syms), ea)
        dims = "\n".join(f"  | {i} => {dtext.get(i, t)}" for i, t in enumerate(self.dims))
        phases = "\n".join(f"  | {i} => {ptext.get(i, t)}" for i, t in enumerate(self.phases))
        k = len(self.dims)
        kp = len(self.phases)
        pat = " | ".join(["_"] * k + ["i"])
        ppat = " | ".join(["_"] * kp + ["i"])
        names_text = ", ".join(names[x] for x in syms)
        out = [
            (
                f"/-- The original diagrams' dimension values, {names_text} free. -/\n"
                f"def Δo {ob} : ℕ → ℕ\n{dims}\n  | _ => 1"
            ),
            (
                f"/-- The original diagrams' phase vectors in turns. -/\n"
                f"noncomputable def Φo {ob} : ℕ → ℕ → ℝ\n{phases}\n  | _ => fun _ => 0"
            ),
            (
                f"theorem Δo_at {eb} : Δo {va} = Δ {ea} := by\n  funext i\n"
                f"  rcases i with {pat} <;> "
                "first | rfl | (simp [Δo, Δ]; done) | (norm_num [Δo, Δ]; done)"
            ),
            (
                f"theorem Φo_at {eb} : Φo {va} = Φ {ea} := by\n  funext i k\n"
                f"  rcases i with {ppat} <;> first | rfl | (simp [Φo, Φ]; done) | "
                "(simp only [Φo, Φ]; push_cast; ring_nf; done) | (norm_num [Φo, Φ]; done)"
            ),
        ]
        rw = ["Δo_at", "Φo_at"]
        coef_o = ""
        if self.weight_tab:
            weights = "\n".join(
                f"  | {i} => fun k => {wtext.get(i, t)}" for i, t in sorted(self.weight_tab.items())
            )
            out += [
                (
                    f"/-- The original diagrams' weight vectors. -/\n"
                    f"noncomputable def Ψo {ob} : ℕ → ℕ → ℂ\n{weights}\n  | _ => fun _ => 1"
                ),
                (
                    f"theorem Ψo_at {eb} : Ψo {va} = Ψ {ea} := by\n  funext i k\n"
                    f"  rcases i with {ppat} <;> (try simp only [Ψo, Ψ]) <;> (try split_ifs) <;> "
                    "first | rfl | omega | (norm_num; done) | (simp_all; done)"
                ),
            ]
            rw.append("Ψo_at")
            coef_o = f", coef := Ψo {oa}"
        env_name, env_o = ("F", "Fo") if self.family else ("E", "Eo")
        if self.family:
            out.append(
                f"/-- The original diagrams' family. -/\nnoncomputable def Fo {ob} : Fam := "
                f"{{ dims := Δo {oa}, bund := bundL, phase := Φo {oa}, labs := labs{coef_o} }}"
            )
            unf = "Fo, F"
        else:
            out.append(
                f"/-- The original diagrams' environment. -/\nnoncomputable def Eo {ob} : Env := "
                f"{{ dimv := Δo {oa}, phase := Φo {oa}, labs := labs{coef_o} }}"
            )
            unf = "Eo, E"
        out.append(
            f"theorem {env_o}_at {eb} : {env_o} {va} = {env_name} {ea} := by\n"
            f"  simp only [{unf}, {', '.join(rw)}]"
        )
        dv = " ".join(names[x] for x in syms)
        stmt_o = re.sub(rf"\({env_name} ", f"({env_o} {dv} ", stmt)
        stmt_o = re.sub(rf"(?<![\w.']){env_name}(?![\w'])", f"({env_o} {dv})", stmt_o)
        sig = " ".join(
            f"({names[x]} : ℕ) (h_{names[x]}_eq : {names[x]} = {sigma[x]})" for x in syms
        )
        subst = "\n".join(f"  subst h_{names[x]}_eq" for x in syms)
        out.append(
            "/-- The theorem on the original diagrams, their substituted dimension symbols "
            f"free and equal to the restriction's values. -/\ntheorem {fname}_original {sig} :\n"
            f"    {stmt_o} := by\n{subst}\n  simp only [{env_o}_at]\n  exact {fname}"
        )
        return "\n\n".join(out)

    def dim_ids(self, dname: str) -> str:
        """``dname``, read through the dimensions its wires identify (``dimIds``, emitted once)
        when there are any."""
        if not self.raw_ix:
            return dname
        pairs = ", ".join(f"({r}, {c})" for r, c in sorted(self.raw_pairs.items()))
        if not any("\ndef dimIds " in x for x in self.decls):
            names = {r: k for k, r in self.raw_ix.items()}
            note = "; ".join(
                f"{r} is {names[r]}, read as index {c} ({self.dims[c]})"
                for r, c in sorted(self.raw_pairs.items())
            )
            self.decls.append(
                "/-- Dimensions identified with another (by a wire of the diagrams or by an "
                f"equality the proof assumes), each with the index it is read as: "
                f"{_comment(note)}. -/\n"
                f"def dimIds : List (ℕ × ℕ) := [{pairs}]"
            )
        return f"({dname}.mapDim (dimMap dimIds))"

    def own_check(self, d: Diagram, labs: dict[int, int], net: LNet) -> bool:
        """Whether ``d`` at its own dimension indices passes ``Diagram.check`` against ``labs``:
        each boundary slot's dimension and each wire's two ends and label agree."""
        bnd = [*d.boundary_outputs, *d.boundary_inputs]
        if any(labs.get(i) != self.raw_dim(_port_dim(d, ref)) for i, ref in enumerate(bnd)):
            return False
        off = net.summed[0] if net.summed else len(bnd)
        for j, w in enumerate(sorted(d.wires, key=lambda w: w.sort_key())):
            da, db = self.raw_dim(_port_dim(d, w.a)), self.raw_dim(_port_dim(d, w.b))
            if da != db or labs.get(off + j, da) != da:
                return False
        return True

    def raw_index(self, dim: Dim) -> int:
        """The diagram's own dimension index of ``dim``: the network's index unless a wire
        identifies ``dim`` with another dimension, then an index of its own."""
        e0 = dim.to_sympy()
        if not self.wire_alias or self.canon(e0) == e0:
            return self.dim(dim)
        key = str(e0)
        if key not in self.raw_ix:
            self.raw_ix[key] = RAW_OFFSET + len(self.raw_ix)
            self.raw_pairs[self.raw_ix[key]] = self.dim(dim)
        return self.raw_ix[key]

    def boxed_literal(self, a: Labelled) -> tuple[str, int] | None:
        """The boxed diagram of ``a`` as a Lean ``Diagram`` with its bundled-network and check
        theorems, and the offset of ``a``'s wire labels; ``None`` when ``a`` is not a whole
        boxed diagram or its wire labels are not consecutive."""
        if a.name not in self.boxed:
            return None
        d, order = self.boxed[a.name]
        net = a.net
        nb = len(d.boundary_outputs) + len(d.boundary_inputs)
        off = net.summed[0] if net.summed else nb
        if net.summed != tuple(range(off, off + len(net.summed))):
            return None

        def port(ref: PortRef) -> str:
            out = "true" if ref.direction is Direction.OUTPUT else "false"
            return f"⟨{int(ref.node_id)}, {out}, {ref.index}⟩"

        def lport(ref: PortRef) -> LPort:
            return (int(ref.node_id), ref.direction is Direction.OUTPUT, ref.index)

        def base(kind: object) -> object:
            while _head(kind) == "Bun":
                kind = kind[2]  # type: ignore[index]
            return {"ZB": "Z", "XB": "X", "WB": "W"}.get(_head(kind), kind)

        nodes = []
        info: list[tuple[NodeId, int, int, list[int], list[int]]] = []
        for nid, n in zip(order, net.nodes, strict=True):
            node = d.nodes[nid]
            outs = _list([self.raw_index(p.dim) for p in node.outputs])
            ins = _list([self.raw_index(p.dim) for p in node.inputs])
            legs = [*node.outputs, *node.inputs]
            ndim = n.dim
            if legs and n.dim == self.dim(legs[0].dim) and base(n.kind) not in ("B", "S"):
                ndim = self.raw_index(legs[0].dim)
            nodes.append(f"⟨{int(nid)}, {_klean(base(n.kind))}, {ndim}, {n.ph}, {outs}, {ins}⟩")
            info.append(
                (
                    nid,
                    ndim,
                    n.ph,
                    [self.raw_index(p.dim) for p in node.outputs],
                    [self.raw_index(p.dim) for p in node.inputs],
                )
            )
        wires = [f"({port(w.a)}, {port(w.b)})" for w in sorted(d.wires, key=lambda w: w.sort_key())]
        boxes = []
        for bid, b in sorted(d.bang_boxes.items()):
            par = "none" if b.parent is None else f"some {int(b.parent)}"
            ns = ", ".join(str(int(x)) for x in sorted(b.node_scope))
            ps = ", ".join(port(r) for r in sorted(b.port_scope, key=lambda r: r.sort_key()))
            m = self.box_mult(d, bid)
            boxes.append(f"⟨{int(bid)}, {m}, {par}, [{ns}], [{ps}]⟩")
        dname = f"D{a.name[1:]}"
        self.literal_info[dname] = (d, info)
        sorted_wires = sorted(d.wires, key=lambda w: w.sort_key())
        self.boxed_mirror[dname] = _BoxedMirror(
            [(int(nid), outs_, ins_) for nid, _, _, outs_, ins_ in info],
            [(lport(w.a), lport(w.b)) for w in sorted_wires],
            [lport(r) for r in d.boundary_outputs],
            [lport(r) for r in d.boundary_inputs],
            [
                (
                    int(bid),
                    self.box_mult(d, bid),
                    None if b.parent is None else int(b.parent),
                    sorted(int(x) for x in b.node_scope),
                    [lport(r) for r in sorted(b.port_scope, key=lambda r: r.sort_key())],
                )
                for bid, b in sorted(d.bang_boxes.items())
            ],
        )
        self.decls.append(
            f"/-- {_comment(self.describe(d))}, as the engine's boxed diagram. -/\n"
            f"def {dname} : Diagram :=\n  {{ nodes := [{', '.join(nodes)}],\n"
            f"    wires := [{', '.join(wires)}],\n"
            f"    outs := [{', '.join(map(port, d.boundary_outputs))}],\n"
            f"    ins := [{', '.join(map(port, d.boundary_inputs))}],\n"
            f"    boxes := [{', '.join(boxes)}] }}"
        )
        dexpr = self.dim_ids(dname)
        kinds = [base(n.kind) for n in net.nodes]
        plan = self.boxed_plan(d, order, info, kinds, off)
        if plan is None:
            self.decls.append(
                f"theorem {dname}_net : {dexpr}.toNetB {off} = {a.name} := by decide +kernel"
            )
            self.decls.append(f"theorem {dname}_ok : {dexpr}.FamOK FC {off} := by decide +kernel")
            return dexpr, off
        plain, (width, bits, wb, eb, table), (bb, tb), masks, mn = plan
        tag = a.name[1:]
        ms = ", ".join(f"({i}, 0x{m:x})" for i, m in masks)
        args = (
            f"{width} {bits} {eb} {bb} {off} WB{tag} LT{tag} LB{tag} MN{tag} MS{tag} {dexpr} "
            f"{a.name} NP{tag} FC"
        )
        self.decls += [
            f"/-- {dname} as a plain network. -/\ndef NP{tag} : Net := {plain.lean()}",
            f"/-- {dname}'s wires, packed. -/\ndef WB{tag} : ℕ := 0x{wb:x}",
            (
                f"/-- {dname}'s dimension index at each label, {eb} bits each. -/\n"
                f"def LT{tag} : ℕ := 0x{table:x}"
            ),
            (
                f"/-- {dname}'s bundled dimension index at each label, {bb} bits each. -/\n"
                f"def LB{tag} : ℕ := 0x{tb:x}"
            ),
            f"/-- {dname}'s node ids as a mask. -/\ndef MN{tag} : ℕ := 0x{mn:x}",
            f"/-- {dname}'s boxes' node masks. -/\ndef MS{tag} : List (ℕ × ℕ) := [{ms}]",
            f"theorem {dname}_bb : BBridge.bridgeB {args} = true := by decide +kernel",
            (
                f"theorem {dname}_net : {dexpr}.toNetB {off} = {a.name} := "
                f"(BBridge.bridgeB_ok {args} {dname}_bb).1"
            ),
            (
                f"theorem {dname}_ok : {dexpr}.FamOK FC {off} := "
                f"(BBridge.bridgeB_ok {args} {dname}_bb).2"
            ),
        ]
        return dexpr, off

    def boxed_plan(
        self,
        d: Diagram,
        order: Sequence[NodeId],
        info: Sequence[tuple[NodeId, int, int, list[int], list[int]]],
        kinds: Sequence[object],
        off: int,
    ) -> (
        tuple[
            LNet,
            tuple[int, int, int, int, int],
            tuple[int, int],
            list[tuple[int, int]],
            int,
        ]
        | None
    ):
        """Python mirror of ``BBridge.bridgeB`` past the family checks the old decision also
        makes, on the boxed diagram ``d`` (nodes in ``order``, ``info`` and base ``kinds`` as
        emitted): the plain network, the ``bridgeD`` plan, the bundled table's entry bits and
        packing, the box masks and the node id mask; ``None`` when it fails."""
        pairs = self.raw_pairs if self.raw_ix else {}

        def f(x: int) -> int:
            return pairs.get(x, x)

        def key(r: PortRef) -> LPort:
            return (int(r.node_id), r.direction is Direction.OUTPUT, r.index)

        bnd = [key(r) for r in (*d.boundary_outputs, *d.boundary_inputs)]
        wires = [(key(w.a), key(w.b)) for w in sorted(d.wires, key=lambda w: w.sort_key())]
        nb, nw = len(bnd), len(wires)
        lab = {p: i for i, p in enumerate(bnd)}
        for j, (p, q) in enumerate(wires):
            lab.setdefault(p, off + j)
            lab.setdefault(q, off + j)
        nodes = []
        legs = []
        for (nid, ndim, ph, outs, ins), kind in zip(info, kinds, strict=True):
            ports = [(int(nid), True, k) for k in range(len(outs))]
            ports_in = [(int(nid), False, k) for k in range(len(ins))]
            if any(p not in lab for p in (*ports, *ports_in)):
                return None
            nodes.append(
                LNode(
                    kind,
                    tuple(lab[p] for p in ports),
                    tuple(lab[p] for p in ports_in),
                    f(ndim),
                    f(ph) if kind in ("B", "S") else ph,
                )
            )
            legs.append(([f(x) for x in outs], [f(x) for x in ins]))
        plain = LNet(tuple(nodes), tuple(range(off, off + nw)), tuple(range(nb)))
        ptab: dict[int, int] = {}
        for n, (dos, dis) in zip(nodes, legs, strict=True):
            for lb, dm in zip((*n.outs, *n.ins), (*dos, *dis), strict=True):
                ptab.setdefault(lb, dm)
        bplan = _bridge_plan(d, plain, off, legs, ptab, order)
        if bplan is None:
            return None
        labs = sorted(self.labs.items())
        inside = [(lb, v) for lb, v in labs if lb < nb or off <= lb < off + nw]
        if len(inside) != nb + nw:
            return None
        bb = max([1, *(v.bit_length() for _, v in inside)])
        tb = sum(v << (bb * lb) for lb, v in inside)
        masks = [
            (int(bid), sum(1 << int(x) for x in set(bx.node_scope)))
            for bid, bx in sorted(d.bang_boxes.items())
        ]
        mn = sum(1 << int(x) for x in set(order))
        return plain, bplan, (bb, tb), masks, mn

    def family_diagram_theorem(
        self,
        name: str,
        sl: str,
        a: Labelled,
        sr: str,
        b: Labelled,
        extra: tuple[str, str] = ("", ""),
        negated: bool = False,
    ) -> None:
        """The family theorem ``name`` restated on the expansions of the boxed diagrams ``a``
        and ``b``, their boundaries in key order, at every multiplicity; ``extra`` is a last
        binder of ``name`` and its argument."""
        self.family_diagrams(
            name,
            _join(self.binders, self.hyps, extra[0]),
            _join(self.args, self.hyp_args, extra[1]),
            f"(ksOf [{', '.join(self.ks_vals)}])",
            self.env,
            self.fam_text(),
            self.fpos(),
            sl,
            a,
            sr,
            b,
            negated,
        )

    def family_diagrams(
        self,
        name: str,
        binders: str,
        args: str,
        ks: str,
        env: str,
        fam: str,
        fpos: str,
        sl: str,
        a: Labelled,
        sr: str,
        b: Labelled,
        negated: bool = False,
    ) -> None:
        """The family theorem ``name``, applied to ``args`` at the multiplicities ``ks``, restated
        on the expansions of the boxed diagrams ``a`` and ``b``, boundaries in key order; for a
        refutation, its negation."""
        for side, other in ((a, b), (b, a)):
            src = side.source
            if side.name in self.boxed or src is None or src.bang_boxes:
                continue
            if other.name in self.boxed and _unboxed_boundary(self.boxed[other.name][0]):
                self.boxed[side.name] = (src, side.order)
        mark = len(self.decls)
        la = self.boxed_literal(a)
        lb = self.boxed_literal(b) if b.name != a.name else la
        if la is None or lb is None:
            return
        (da, _), (db, _) = la, lb
        na, nbt = _dname(da), _dname(db)
        ma, mb = self.boxed_mirror[na], self.boxed_mirror[nbt]

        def dmap(x: int) -> int:
            return self.raw_pairs.get(x, x) if self.raw_ix else x

        same = ma.key_sig() == mb.key_sig()
        if (not same and negated) or ma.bnd_data(dmap) != mb.bnd_data(dmap):
            del self.decls[mark:]
            return
        head = f"∀ {binders},\n      " if binders else ""
        if not same:
            intro = f"  intro {args}\n" if args else ""
            self.decls.append(
                "/-- The family theorem on the expansions of the engine's boxed diagrams, the "
                "first's boundary in key order and the second's in the first's key order, through "
                f"`DEqual_expandKs_of_checks`. -/\ntheorem {name}_diagrams :\n"
                f"    {head}DEqual {env} {_paren(sl)} ({da}.expandK {ks}) {_paren(sr)} "
                f"({db}.expandKs {da}.keySig {ks}) := by\n{intro}"
                f"  exact Diagram.DEqual_expandKs_of_checks {ks} _ _\n"
                f"    (Diagram.FamOK_congr (F := FC) (F' := {fam}) rfl rfl {na}_ok)\n"
                f"    (Diagram.FamOK_congr (F := FC) (F' := {fam}) rfl rfl {nbt}_ok)\n"
                f"    (by decide +kernel) ({fpos})\n"
                f"    ({na}_net ▸ {nbt}_net ▸ {_join(name, args)})"
            )
            return
        stmt = (
            f"{head}DEqual {env} {_paren(sl)} ({da}.expandK {ks}) {_paren(sr)} ({db}.expandK {ks})"
        )
        intro = f"  intro {args}\n" if args else ""
        checks = (
            f"    (Diagram.FamOK_congr (F := FC) (F' := {fam}) rfl rfl {na}_ok)\n"
            f"    (Diagram.FamOK_congr (F := FC) (F' := {fam}) rfl rfl {nbt}_ok)\n"
            f"    (by decide +kernel) (by decide +kernel) ({fpos})\n"
        )
        if negated:
            stmt = f"¬ {stmt}"
            body = (
                f"by\n  intro h\n  apply {name}\n{intro}"
                f"  rw [{', '.join(dict.fromkeys((f'← {na}_net', f'← {nbt}_net')))}]\n"
                f"  exact Diagram.Equal_of_DEqual_expandK {ks} _ _\n{checks}"
                f"    {'(h ' + args + ')' if args else 'h'}"
            )
        else:
            body = (
                f"by\n{intro}"
                f"  exact Diagram.DEqual_expandK_of_checks {ks} _ _\n{checks}"
                f"    ({na}_net ▸ {nbt}_net ▸ {_join(name, args)})"
            )
        self.decls.append(
            "/-- The family theorem on the expansions of the engine's boxed diagrams, boundaries "
            f"in key order, through `DEqual_expandK_of_checks`. -/\ntheorem {name}_diagrams :\n"
            f"    {stmt} := {body}"
        )

    def chk(self, dname: str) -> str:
        """The proof of ``dname``'s ``Diagram.check``: its ``_chk`` lemma, else by decide."""
        return f"{dname}_chk" if dname in self.checked else "(by decide +kernel)"

    def diagram_theorem(
        self,
        name: str,
        binders: str,
        args: str,
        sl: str,
        a: Labelled,
        sr: str,
        b: Labelled,
        negated: bool = False,
        env: str = "",
        label: str = "",
    ) -> None:
        """The theorem ``name`` restated on the diagrams ``a`` and ``b`` themselves, at the
        environment ``env`` or the export's own, named ``label`` or ``name_diagrams``."""
        if a.source is None or b.source is None or (self.alias and not self.wire_alias):
            return
        la = self.diagram_literal(a.source, a.net, a.name)
        lb = la if b.name == a.name else self.diagram_literal(b.source, b.net, b.name)
        if la is None or lb is None:
            return
        (da, oa), (db, ob) = la, lb
        na, nbt = _dname(da), _dname(db)
        stmt = f"DEqual {env or self.env} {_paren(sl)} {da} {_paren(sr)} {db}"
        rw = (
            f"rw [DEqual_iff (o₁ := {oa}) (o₂ := {ob}) (L := labs) rfl {self.chk(na)} "
            f"{self.chk(nbt)}, "
            f"{', '.join(dict.fromkeys((f'{na}_net', f'{nbt}_net')))}]"
        )
        intro = [f"  intro {args}"] if args else []
        if negated:
            head = f"¬ ∀ {binders}, {stmt}" if binders else f"¬ {stmt}"
            have = f"have h := h {args}" if args else ""
            lines = ["  intro h", f"  apply {name}", *intro, *([f"  {have}"] if have else [])]
            lines += [f"  {rw} at h", "  exact h"]
        else:
            head = f"∀ {binders}, {stmt}" if binders else stmt
            lines = [*intro, f"  {rw}", f"  exact {_join(name, args)}"]
        body = "by\n" + "\n".join(lines)
        self.decls.append(
            "/-- The theorem on the engine's diagrams, through the proved translation "
            f"`DEqual_iff`. -/\ntheorem {label or name + '_diagrams'} :\n    {head} := {body}"
        )

    @staticmethod
    def structure_key(d: Diagram) -> object:
        boxes = tuple(
            (
                tuple(sorted(map(int, b.node_scope))),
                tuple(sorted(r.sort_key() for r in b.port_scope)),
            )
            for _, b in sorted(d.bang_boxes.items())
        )
        nodes = tuple(
            (
                int(nid),
                n.generator_type.name,
                n.phase,
                tuple(str(p.dim) for p in n.inputs),
                tuple(str(p.dim) for p in n.outputs),
            )
            for nid, n in sorted(d.nodes.items())
        )
        wires = tuple(sorted(w.sort_key() for w in d.wires))
        return (nodes, wires, boxes, d.boundary_inputs, d.boundary_outputs)

    # proofs

    def fresh(self, stem: str) -> str:
        self.count += 1
        return f"{stem}{self.count}"

    def statement(self, sl: str, a: Labelled, sr: str, b: Labelled) -> str:
        return f"Equal {self.env} {_paren(sl)} {a.name} {_paren(sr)} {b.name}"

    def refuse_whole(self, *sides: Labelled) -> None:
        """Refuses a statement about ``sides`` over every real value of an integer symbol."""
        from archytaszx.semantics.decide import _symbol_table

        held = [side.source for side in sides if side.source is not None]
        for name, found in _symbol_table(*held).items():
            kind = self.sym.params.get(name, ("", ""))[1]
            if kind in ("ℝ", "ℂ") and any(s.is_integer for s in found):
                raise NetUnsupported(
                    f"an unproved step over every real value of the integer {name}"
                )

    def axiom(self, stem: str, note: str, a: Labelled, b: Labelled, k: sp.Expr) -> Proof:
        self.refuse_whole(a, b)
        name = self.fresh(f"unproved_{re.sub(r'[^A-Za-z0-9_]', '_', stem)}_")
        self.unproved.append(name)
        self.decls.append(
            f"/-- {_comment(note)} -/\naxiom {_join(name, self.binders, self.hyps)} : "
            f"{self.statement('1', a, self.text(k), b)}"
        )
        return Proof(f"({_join(name, self.args, self.hyp_args)})", ONE, k)

    def theorem(self, a: Labelled, b: Labelled, k: sp.Expr, tactic: list[str]) -> Proof:
        name = self.fresh("step")
        body = "\n".join("  " + line for line in tactic)
        self.decls.append(
            f"theorem {_join(name, self.binders, self.hyps)} :\n    "
            f"{self.statement('1', a, self.text(k), b)} := by\n{body}"
        )
        return Proof(f"({_join(name, self.args, self.hyp_args)})", ONE, k)

    def iso_term(
        self, s: str, a: LNet, b: LNet, pairs: Sequence[tuple[int, int]], name: str | None = None
    ) -> str:
        f = _ren(pairs)
        renamed = [n.rename(f) for n in a.nodes]
        used: set[int] = set()
        p = []
        for target in b.nodes:
            for j, n in enumerate(renamed):
                if j not in used and _equiv_b(n, target):
                    used.add(j)
                    p.append(j)
                    break
            else:
                raise NetUnsupported("the networks do not match node for node")
        net = name or b.lean()
        return f"isoB {self.env} {_paren(s)} _ {net} {_pairs(pairs)} {_list(p)} (by chk)"

    @_trace.traced("lean.export.step", lambda self, t: _inference_field(t, "kind"))
    def term(self, t: object) -> Proof:
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        inf = t.inference
        if inf.kind == "refl":
            lab = self.labelled(t.lhs, self.slots)
            return Proof(f"(Equal.refl {self.env} 1 {lab.name})", ONE, ONE)
        if inf.kind == "symm":
            p = self.term(inf.premises[0])
            return Proof(f"({p.term}).symm", p.right, p.left)
        if inf.kind == "trans":
            a, b = (self.term(p) for p in inf.premises)
            return Proof(
                f"(Equal.mul_trans {a.term} {b.term})",
                ("*", a.left, b.left),
                ("*", a.right, b.right),
            )
        if inf.kind == "iso":
            return self.iso(t.lhs, t.rhs)
        if inf.kind == "algebraic":
            return self.algebraic(t.lhs, t.rhs)
        if inf.kind in ("rule", "phase_table"):
            return self.rule(t)
        if inf.kind == "induction" and self.family and str(inf.data.get("index")) in self.linked:
            return self.linked_induction(t)
        if inf.kind == "induction" and self.family:
            return self.nested_induction(t)
        if inf.kind == "w_fusion":
            return self.w_fuse(t)
        if inf.kind == "contraction" and self.contracted is not None:
            la, lb, proved, left, right = self.contracted
            if self.labelled(t.lhs) is la and self.labelled(t.rhs) is lb:
                return Proof(proved, left, right)
        raise NetUnsupported(f"a {inf.kind} inference has no network proof")

    def w_fuse(self, t: object) -> Proof:
        """A ``w_fusion`` step on the bundled networks: the W node whose one output bundles
        along ``m`` into copies of a Z or weighted Z spider becomes the weighted Z spider of the
        goal before the W node, by ``wFuseZ`` in its context (``region_lines``)."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        a, b = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        if simplify(t.lhs.scalar.to_sympy() - t.rhs.scalar.to_sympy()) != 0:
            raise NetUnsupported("the fused copies carry a scalar")
        net = a.net
        found = None
        for i, wn in enumerate(net.nodes):
            if _head(wn.kind) != "WB" or len(wn.outs) != 1 or len(wn.ins) != 1:
                continue
            if len(wn.kind[1]) != 1 or len(wn.kind[1][0]) != 1:
                continue
            m, tl = wn.kind[1][0][0], wn.outs[0]
            users = [j for j, n in enumerate(net.nodes) if j != i and tl in n.labels()]
            if tl not in net.summed or len(users) != 1:
                continue
            c = net.nodes[users[0]]
            if (
                c.kind in (("Bun", m, "Z"), ("Bun", m, "ZW"))
                and c.ins == (tl,)
                and len(c.outs) == 1
                and c.dim == wn.dim
            ):
                found = (i, users[0], m)
                break
        if found is None:
            raise NetUnsupported("no W leg fans into copies of one Z spider")
        i, j, m = found
        wn, c = net.nodes[i], net.nodes[j]
        dz, tl, a_in, y = wn.dim, wn.outs[0], wn.ins[0], c.outs[0]
        bz = self.labs[tl]
        _need(self.labs[y] == bz and self.chain(bz) == (m,), "the copies' legs bundle elsewhere")
        _need(self.labs[a_in] == dz, "the W input is bundled")
        zs = [k for k, n in enumerate(b.net.nodes) if n.kind == "ZW" and n.ins and n.outs]
        ws = [
            k
            for k, n in enumerate(b.net.nodes)
            if n.kind == ("WB", ((m,),)) and n.outs == (y,) and len(n.ins) == 1
        ]
        _need(len(ws) == 1, "the goal has no W node on the copies' leg")
        bw = b.net.nodes[ws[0]]
        zk = [k for k in zs if b.net.nodes[k].outs == bw.ins]
        _need(len(zk) == 1 and b.net.nodes[zk[0]].dim == dz, "the goal has no weighted Z")
        z = b.net.nodes[zk[0]]
        ap = self.label(dz)
        r_nodes = (LNode("ZW", (ap,), (a_in,), dz, z.ph), LNode(bw.kind, (y,), (ap,), dz, bw.ph))
        ctx = _Ctx(self, t.lhs, t.rhs, cast(RewriteStep, None), a, {}, [])
        base = LNode(c.kind[2], (y,), (tl,), dz, c.ph)
        hc = _coef_hyp(ctx, base, [r_nodes[0]]).replace(
            f"simp only [{self.unfold}, Δ] at hk",
            f"replace hk : k < {self.fam_text()}.dims {dz} := hk\n"
            f"    simp only [{self.unfold}, Δ] at hk",
        )
        w0 = _coef_case(ctx, ONE, ONE, _coef_rewrites(ctx, [r_nodes[0]], [0]))
        lemma = (
            f"wFuseZ {self.env} {_klean(c.kind[2])} (by simp) {dz} {m} {bz} {wn.ph} {c.ph} "
            f"{z.ph} {bw.ph} {tl} {a_in} {ap} {y} (by pos) "
            f"(Fam.env_dimv_of _ _ _ _ _ rfl rfl ⟨rfl, rfl⟩) {_chks(3)} "
            f"(by decide) (by decide) (by decide) (by decide) {hc} (by simp only [zc]; {w0})"
        )
        lines = self.region_lines(
            a,
            b,
            [a.order[i], a.order[j]],
            (wn, c),
            r_nodes,
            [b.order[zk[0]], b.order[ws[0]]],
            (tl,),
            (ap,),
            ONE,
            lemma,
        )
        return self.theorem(a, b, ONE, lines)

    def linked_induction(self, t: object) -> Proof:
        """An induction whose goal's phases read its index: the lemma ``P`` of
        :class:`~archytaszx.semantics.lean_famlink.Linked`, written by :meth:`finish`, applied
        at the index's current value."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        mi = self.mult_ix[str(t.inference.data["index"])]
        start, goal = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        tag = self.fresh("Lnk")
        self.linked_pending.append((tag, t, start, goal))
        sub = {self.mult_exprs[mi]: self.ks_syms[mi]}
        left = self.scalar(t.lhs.scalar).xreplace(sub)
        right = self.scalar(t.rhs.scalar).xreplace(sub)
        return Proof(f"({tag}.P {_paren(self.ks_vals[mi])})", left, right)

    def linked_lemmas(self) -> None:
        """The pending :meth:`linked_induction` lemmas, each in its namespace."""
        from archytaszx.semantics.kernel import Theorem
        from archytaszx.semantics.lean_famlink import Linked

        for tag, t, start, goal in self.linked_pending:
            assert isinstance(t, Theorem)
            idx = str(t.inference.data["index"])
            block = Linked(self, start, goal, t.lhs, t.rhs, idx, tag).build()
            self.decls += block
        self.linked_pending = []

    def link_tables(self, proof: Proof) -> Proof:
        """The pending linked lemmas written; the phase parameter ``table_n`` of each linked
        index ``n`` dropped from the top theorem's binders and set to ``n`` in the family's
        arguments, the environment and ``proof``."""
        self.linked_lemmas()
        subs: dict[str, str] = {}
        for idx in sorted(self.linked):
            raw = f"table.{idx}"
            if raw in self.sym.params and idx in self.mult_ix:
                subs[self.sym.params[raw][0]] = self.mult_names[self.mult_ix[idx]]

        def at(text: str) -> str:
            for a, b in subs.items():
                text = re.sub(rf"(?<![\w'.]){re.escape(a)}(?![\w'])", b, text)
            return text

        def drop(text: str) -> str:
            for a in subs:
                text = text.replace(f"({a} : ℕ)", "")
                text = re.sub(rf"(?<![\w'.]){re.escape(a)}(?![\w'])", "", text)
            return " ".join(text.split())

        self.fpos_lemmas = self.fpos()
        self.binders, self.args = drop(self.binders), drop(self.args)
        self.sp_args, self.env = at(self.sp_args), at(self.env)
        return Proof(at(proof.term), proof.left, proof.right)

    def nested_induction(self, t: object) -> Proof:
        """An induction inside a proof, as its own theorem applied at the current values."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        saved = (
            self.env,
            list(self.ks_vals),
            list(self.ks_syms),
            self.slots,
            self.binders,
            self.args,
            self.hyps,
            self.hyp_args,
        )
        idx = str(t.inference.data["index"])
        ks = str(t.inference.data["step"])
        if idx in self.mults_bound:
            raise NetUnsupported("an induction over a multiplicity that a dimension or phase holds")
        alias = self.mult_ix.get(ks)
        self.prepare_induction(t, top=False)
        self.collect(t)
        name = self.fresh("ind")
        try:
            self.induction_lemma(t, name, f"{name}_")
        finally:
            (
                self.env,
                self.ks_vals,
                self.ks_syms,
                self.slots,
                self.binders,
                self.args,
                self.hyps,
                self.hyp_args,
            ) = saved
            if alias is None:
                self.mult_ix.pop(ks, None)
            else:
                self.mult_ix[ks] = alias
        mi = self.mult_ix[idx]
        oth = self.other_mults([mi])
        lead = _join(self.sp_args, *(_paren(self.ks_vals[j]) for j in oth))
        cur = _paren(self.ks_vals[mi])
        sub = {
            sym: self.ks_syms[j]
            for j in range(len(self.mult_names))
            for sym in [self.mult_exprs[j]]
            if self.mult_bare[j]
        }

        def leaf(stem: str, model: sp.Expr) -> _Named:
            return _Named(f"({_join(f'{name}_{stem}', lead, cur)})", model.xreplace(sub))

        left = leaf("sS", self.scalar(t.lhs.scalar))
        right = leaf("sG", self.scalar(t.rhs.scalar))
        return Proof(f"({_join(name, lead, self.sp_hyp_args, cur)})", left, right)

    def iso(self, x: Diagram, y: Diagram) -> Proof:
        a, b = self.labelled(x, self.slots), self.labelled(y, self.slots)
        if a.name == b.name:
            return Proof(f"(Equal.refl {self.env} 1 {a.name})", ONE, ONE)
        try:
            pairs = _iso_pairs(x, y, a, b)
            tactic = self.iso_term("1", a.net, b.net, pairs, b.name)
        except NetUnsupported as exc:
            return self.axiom("iso", f"isomorphic comparison views ({exc})", a, b, ONE)
        return self.theorem(a, b, ONE, [f"exact {tactic}"])

    def algebraic(self, x: Diagram, y: Diagram) -> Proof:
        """``x = y`` for diagrams of one structure whose spider coefficients are equal: each
        changed node by ``valCoefZ`` or ``valCoefX`` into ``x``'s network with ``y``'s
        coefficient tables, then ``isoB``."""
        a, b = self.labelled(x, self.slots), self.labelled(y, self.slots)
        if a.name == b.name:
            return Proof(f"(Equal.refl {self.env} 1 {a.name})", ONE, ONE)
        try:
            if a.order != b.order:
                raise NetUnsupported("the diagrams have different nodes")
            ctx = _Ctx(self, x, y, cast(RewriteStep, None), a, {}, [])
            nodes: list[LNode] = []
            links: list[str] = []
            for n, m in zip(a.net.nodes, b.net.nodes, strict=True):
                if (n.kind, n.ph, n.dim) == (m.kind, m.ph, m.dim):
                    nodes.append(n)
                    links.append("(fun _ => rfl)")
                    continue
                r = replace(n, kind=m.kind, ph=m.ph)
                if n.kind in _ZC and m.kind in _ZC:
                    lemma, fn = "valCoefZ", "zc"
                elif n.kind in ("X", "XW") and m.kind in ("X", "XW"):
                    lemma, fn = "valCoefX", "xc"
                else:
                    raise NetUnsupported("a changed node that is not a spider")
                hc = _coef_hyp(ctx, n, [r], fn)
                links.append(
                    f"({lemma} {self.env} {_zc(n)} {_zc(r)} (by decide) (by decide) rfl rfl rfl "
                    f"{hc})"
                )
                nodes.append(r)
            mid = LNet(tuple(nodes), a.net.summed, a.net.bnd)
            chain = "List.Forall₂.nil"
            for link in reversed(links):
                chain = f"(List.Forall₂.cons {link} {chain})"
            mapping = {a.port[w.a]: b.port[w.a] for w in x.wires}
            if sorted(mapping) != sorted(a.net.summed):
                raise NetUnsupported("the summed labels do not correspond")
            tactic = self.iso_term("1", mid, b.net, _perm_to_bijection(mapping), b.name)
        except NetUnsupported as exc:
            return self.axiom("algebraic", f"equal algebraic values ({exc})", a, b, ONE)
        return self.theorem(
            a,
            b,
            ONE,
            [
                f"refine Equal.trans (netCoef {self.env} {a.name} {mid.lean()} rfl rfl {chain}) ?_",
                f"exact {tactic}",
            ],
        )

    @_trace.traced("lean.export.rule", lambda self, t: _inference_field(t, "rule"))
    def rule(self, t: object) -> Proof:
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        step = cast(RewriteStep | None, t.inference.data.get("step"))
        a, b = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        builder = _RULES.get(t.inference.rule)
        engine_k = self.scalar(step.scalar_introduced) if step is not None else ONE
        if step is not None and builder is None:
            reverse = _through_forward(t)
            if reverse is not None:
                return self.term(reverse)
        if step is None or builder is None:
            return self.axiom(t.inference.rule, f"rule {t.inference.rule}", a, b, engine_k)
        try:
            k, tactic = self.rule_tactic(t.lhs, t.rhs, step, a, b, builder)
        except NetUnsupported as exc:
            note = f"rule {t.inference.rule} ({exc})"
            return self.axiom(t.inference.rule, note, a, b, engine_k)
        return self.theorem(a, b, k, tactic)

    def rule_tactic(
        self,
        before: Diagram,
        after: Diagram,
        step: RewriteStep,
        a: Labelled,
        b: Labelled,
        builder: _RuleBuilder,
    ) -> tuple[object, list[str]]:
        new_ids = tuple(step.new_node_ids)
        removed = [nid for nid in before.nodes if nid not in after.nodes]
        nb_after, nb_before = self.node_chain(after), self.node_chain(before)
        boxed = {nb_after[nid] for nid in new_ids if nid in nb_after}
        boxed |= {nb_before[nid] for nid in removed if nid in nb_before}
        if boxed:
            return self.bundled_tactic(before, after, step, a, b, builder, boxed)
        mapping: dict[PortRef, PortRef] = dict(step.port_mapping)
        consumed_wires: tuple[Wire, ...] = tuple(step.consumed_wires)
        net = a.net
        index = {nid: i for i, nid in enumerate(a.order)}
        inverse = {new: old for old, new in mapping.items()}
        fresh: dict[Wire, int] = {}
        new_nodes: dict[NodeId, LNode] = {}
        for nid in new_ids:
            node = after.nodes[nid]
            legs = []
            for direction in (Direction.OUTPUT, Direction.INPUT):
                row = []
                for i in range(len(node.legs(direction))):
                    ref = PortRef(nid, direction, i)
                    if ref in inverse:
                        row.append(a.port[inverse[ref]])
                        continue
                    wire = _wire_at(after, ref)
                    if wire is None:
                        raise NetUnsupported(f"new port {ref} has no wire")
                    if wire not in fresh:
                        fresh[wire] = self.label(self.dim(_port_dim(after, ref)))
                    row.append(fresh[wire])
                legs.append(tuple(row))
            if node.generator_type.name == "Zp":
                zp_kind, dim = self.zp_kind(node)
                plain = LNode(zp_kind, legs[0], legs[1], dim, 0)
            else:
                dim, aux = self.node_dims(after, nid)
                kind, ph = self.kind_ph(_KINDS[node.generator_type.name], node.phase, aux)
                plain = LNode(kind, legs[0], legs[1], dim, ph)
            new_nodes[nid] = _bundle_node(plain, self.leg_tails(plain))
        deltas = [
            LNode("I", (a.port[old],), (a.port[new],), self.labs[a.port[new]], 0)
            for old, new in mapping.items()
            if new.node_id not in new_nodes
        ]
        spec = builder(_Ctx(self, before, after, step, a, new_nodes, deltas))
        inner = set(spec.l_ids)
        if spec.i_l is not None:
            i_l = tuple(spec.i_l)
        else:
            i_l = tuple(
                a.port[w.a] for w in consumed_wires if w.a.node_id in inner and w.b.node_id in inner
            )
        i_r = tuple(spec.i_r) if spec.i_r is not None else tuple(sorted(set(fresh.values())))
        l_nodes = (
            spec.l if spec.l is not None else tuple(net.nodes[index[nid]] for nid in spec.l_ids)
        )
        r_nodes = tuple(n for _, n in spec.r)
        lemma = spec.lemma
        if "IFACE" in lemma:
            lemma = lemma.replace("IFACE", _list(_iface(l_nodes, i_l)))
        return spec.k, self.region_lines(
            a, b, spec.l_ids, l_nodes, r_nodes, [nid for nid, _ in spec.r], i_l, i_r, spec.k, lemma
        )

    def region_lines(
        self,
        a: Labelled,
        b: Labelled,
        l_ids: Sequence[NodeId],
        l_nodes: tuple[LNode, ...],
        r_nodes: tuple[LNode, ...],
        r_ids: Sequence[NodeId | None],
        i_l: tuple[int, ...],
        i_r: tuple[int, ...],
        k_model: sp.Expr,
        lemma: str,
    ) -> list[str]:
        """The step's tactic: reorder, rewrite the region with ``lemma``, drop bare wires,
        reorder onto ``b``."""
        net = a.net
        index = {nid: i for i, nid in enumerate(a.order)}
        inner = set(l_ids)
        c_ids = [nid for nid in a.order if nid not in inner]
        c_nodes = tuple(net.nodes[index[nid]] for nid in c_ids)
        i_c = tuple(x for x in net.summed if x not in i_l)
        if len(i_c) + len(i_l) != len(net.summed) or len(set(i_l)) != len(i_l):
            raise NetUnsupported("a consumed wire label is not summed")
        bnd = net.bnd
        iface = _iface(l_nodes, i_l)
        k = self.text(k_model)
        a1 = LNet(c_nodes + l_nodes, i_c + i_l, bnd)
        lines = [f"refine Equal.trans ({self.iso_term('1', net, a1, [])}) ?_"]
        lines += _stated(
            f"rewrite {self.env} {_nodes(c_nodes)} {_nodes(l_nodes)} "
            f"{_nodes(r_nodes)} {_list(i_c)} {_list(i_l)} {_list(i_r)} {_list(bnd)} "
            f"{_list(iface)} 1 {_paren(k)} {_paren(k)} ({lemma}) (by chk) (by chk) (by chk) "
            f"(one_mul _).symm"
        )
        current = LNet(c_nodes + r_nodes, i_c + i_r, bnd)
        ids: list[NodeId | None] = [*c_ids, *r_ids]
        while any(_tower_ms(n.kind) for n in current.nodes):
            pos = next(j for j, n in enumerate(current.nodes) if _tower_ms(n.kind))
            n = current.nodes[pos]
            ms = _tower_ms(n.kind)
            assert ms is not None
            x, w = n.outs[0], n.ins[0]
            rest = current.nodes[:pos] + current.nodes[pos + 1 :]
            bz = self.labs[x]
            plain = LNode("I", (x,), (w,), bz, 0)
            target = LNet(rest + (n,), current.summed, bnd)
            lines.append(f"refine Equal.trans ({self.iso_term(k, current, target, [])}) ?_")
            lemma = (
                f"bunI {self.env} {_list(ms)} {n.dim} {bz} {x} {w} {_list([x, w])} "
                f"(Fam.env_dimv_of _ _ _ _ _ rfl rfl ⟨rfl, rfl⟩) (by pos) {_chks(4)}"
            )
            lines += _stated(
                f"rewrite {self.env} {_nodes(rest)} {_nodes((n,))} "
                f"{_nodes((plain,))} {_list(current.summed)} [] [] {_list(bnd)} {_list([x, w])} "
                f"{_paren(k)} 1 {_paren(k)} ({lemma}) {_chks(3)} (mul_one _).symm"
            )
            current = LNet(rest + (plain,), current.summed, bnd)
            ids = ids[:pos] + ids[pos + 1 :] + [ids[pos]]
        while any(n.kind == "I" for n in current.nodes):
            pos = next(i for i, n in enumerate(current.nodes) if n.kind == "I")
            bare = current.nodes[pos]
            x, w = bare.outs[0], bare.ins[0]
            if w not in current.summed or x == w:
                raise NetUnsupported("a bare wire joins two boundary slots")
            pre, post = current.nodes[:pos], current.nodes[pos + 1 :]
            target = LNet(pre + (bare,) + post, current.summed, bnd)
            lines.append(f"refine Equal.trans ({self.iso_term(k, current, target, [])}) ?_")
            lines += _stated(
                f"wire_elim {self.env} {_paren(k)} {_nodes(pre)} "
                f"{_nodes(post)} "
                f"{_list(current.summed)} {_list(bnd)} {x} {w} {bare.dim} (by chk) (by chk) "
                f"(by chk) (by chk) (by chk)"
            )
            f = _ren([(w, x)])
            current = LNet(tuple(n.rename(f) for n in pre + post), _erase(current.summed, w), bnd)
            del ids[pos]
        try:
            pairs = _match_labels(current, ids, b)
            final = self.iso_term(k, current, b.net, pairs, b.name)
        except NetUnsupported:
            m = _match(current, b.net, self.dims_of, self.dims_of, fix_bnd=True)  # type: ignore[arg-type]
            if m is None:
                raise
            pairs = _perm_to_bijection({x: y for x, y in m.items() if x in set(current.summed)})
            final = self.iso_term(k, current, b.net, pairs, b.name)
        head = final.removesuffix(" (by chk)")
        lines += [f"refine {head} ?_", "chk"] if head != final else [f"exact {final}"]
        return lines

    # whole export

    @_trace.traced("lean.export.finish")
    def finish(self, theorem: object, name: str) -> str:
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(theorem, Theorem)
        self.env = "E"
        self.binders = self.args = self.hyps = self.hyp_args = ""
        self.split_nested = True
        self.sym.counts = scalar_counts(theorem.lhs, theorem.rhs) | self.naturals
        if theorem.inference.kind == "induction":
            return self.finish_induction(theorem, name)
        if theorem.inference.kind == "shift":
            return self.finish_shift(theorem, name)
        for v in theorem.variables:
            self.mult_index(str(v))
        self.setup_field(theorem, self.alg_everything)
        start, goal = self.labelled(theorem.lhs), self.labelled(theorem.rhs)
        merged = bool(self.alias) and not self.wire_alias and not theorem.variables
        if merged:
            self.faithful(theorem.lhs, start)
            self.faithful(theorem.rhs, goal)
        self.collect(theorem)
        try:
            self.engine_scalars: tuple[sp.Expr, sp.Expr] | None = (
                self.scalar(theorem.lhs.scalar),
                self.scalar(theorem.rhs.scalar),
            )
        except NetUnsupported:
            self.engine_scalars = None
        opaque = {sym for sym, _ in self.sc.opaques.values()}
        for value in self.engine_scalars or ():
            for sym in sorted(value.free_symbols & opaque, key=str):
                self.sym.name(sym, "ℂ")
        self.bind_table_mults()
        self.set_params(theorem.lhs, theorem.rhs)
        if self.family:
            self.sp_binders, self.sp_args = self.binders, self.args
            self.sp_hyps, self.sp_hyp_args = self.hyps, self.hyp_args
            bare = [n for _, n in self.free_mults()]
            self.ks_vals = list(self.mult_names)
            self.ks_syms = list(self.mult_exprs)
            self.binders = _join(self.binders, *(f"({n} : ℕ)" for n in bare))
            self.args = _join(self.args, *bare)
            self.range_mults()
            self.env = self.env_text(self.ks_vals)
        if self.alias and self.family and not self.wire_alias:
            self.wire_alias = True
            merged = False
        outer = name
        if merged:
            name = f"{name}M"
        proof = self.term(theorem)
        if self.linked_pending:
            proof = self.link_tables(proof)
        head = f"theorem {_join(name, self.binders, self.hyps)} :\n    "
        try:
            if self.engine_scalars is None:
                raise NetUnsupported("a diagram scalar has no Lean form")
            s_start, s_goal = self.engine_scalars
            hst = self.sc.prove(s_start * self.flat(proof.right), s_goal * self.flat(proof.left))
            stated = (self.text(s_start), self.text(s_goal))
            self.decls.append(
                f"/-- The start and goal diagrams with their own scalars. -/\n{head}"
                f"{self.statement(self.text(s_start), start, self.text(s_goal), goal)} :=\n"
                f"  Equal.rescale {proof.term}\n    "
                + (
                    f"(by (try simp only [{self.sdefs()}]); nzt)\n    "
                    f"(by simp only [{self.sdefs()}]; all_goals ({hst[3:]}))"
                    if self.scalar_defs
                    else f"{self.nonzero(proof.left)}\n    ({hst})"
                )
            )
        except (ScalarUnsupported, NetUnsupported) as exc:
            self.scalar_gap = str(exc)
            left, right = self.drop_ones(proof.left), self.drop_ones(proof.right)
            stated = (left, right)
            self.decls.append(
                f"/-- {_comment(f'start = {start.scalar_note}, goal = {goal.scalar_note}')} -/\n"
                f"{head}{self.statement(left, start, right, goal)} := by\n"
                f"  simpa only [one_mul, mul_one] using {proof.term}"
            )
        if merged:
            self.unmerge(theorem, outer, name, start, goal)
        elif self.family:
            self.family_diagram_theorem(name, stated[0], start, stated[1], goal)
        elif not self.family:
            self.diagram_theorem(
                name,
                _join(self.binders, self.hyps),
                _join(self.args, self.hyp_args),
                stated[0],
                start,
                stated[1],
                goal,
            )
        return self.render(theorem)

    def unmerge(
        self, theorem: object, outer: str, inner: str, start: Labelled, goal: Labelled
    ) -> None:
        """The theorem ``outer`` over the networks at their own dimensions, the assumed
        equalities as hypotheses, from ``inner`` over the merged networks."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(theorem, Theorem)
        fa, la = self.faithful(theorem.lhs, start)
        fb, lb = self.faithful(theorem.rhs, goal)
        for x, j in lb.items():
            la.setdefault(x, j)
        if not self.shadow_pairs:
            raise NetUnsupported("no dimension of the start or goal is assumed equal to another")
        labs_f = dict(self.labs)
        labs_f.update(la)
        pairs = self.shadow_pairs
        self.constraints = [f"{_paren(self.dims[i])} = {_paren(self.dims[j])}" for j, i in pairs]
        hyps = " ".join(f"(hc{k} : {c})" for k, c in enumerate(self.constraints))
        hcs = ", ".join(f"hc{k}" for k in range(len(pairs)))
        envf = f"(EF {self.args})" if self.args else "EF"
        envm = f"(E {self.args})" if self.args else "E"
        ps = _pairs(pairs)
        alts = " | ".join(["rfl"] * len(pairs))
        sl = self.sc.text(self.engine_scalars[0]) if self.engine_scalars else "1"
        sr = self.sc.text(self.engine_scalars[1]) if self.engine_scalars else "1"
        if self.scalar_gap:
            raise NetUnsupported("the diagrams' scalars are not compared")
        self.decls += [
            (
                f"/-- Each label's own dimension index. -/\ndef labsF : List (ℕ × ℕ) := "
                f"{_pairs(sorted(labs_f.items()))}"
            ),
            (
                f"/-- The environment at the diagrams' own dimensions. -/\nnoncomputable def EF "
                f"{self.binders} : Env := {{ dimv := Δ {self.args}, phase := Φ {self.args}, "
                f"labs := labsF"
                f"{f', coef := Ψ {self.args}'.rstrip() if self.weight_tab else ''} }}"
            ).replace("  ", " "),
            *([f"/-- The start at its own dimensions. -/\ndef {start.name}F : Net := {fa.lean()}"]),
            *(
                [f"/-- The goal at its own dimensions. -/\ndef {goal.name}F : Net := {fb.lean()}"]
                if goal.name != start.name
                else []
            ),
            (
                f"/-- The diagrams are equal wherever the assumed dimension equalities hold. -/\n"
                f"theorem {_join(outer, self.binders, self.hyps, hyps)} :\n"
                f"    Equal {envf} {_paren(sl)} {start.name}F {_paren(sr)} {goal.name}F :=\n"
                f"  Equal.of_mapDim' {envf} {envm} {ps} (by\n"
                f"    intro p hp\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
                f"    rcases hp with {alts} <;> simp [EF, Δ, {hcs}])\n"
                f"    {start.name}F {goal.name}F {start.name} {goal.name} (by decide) (by decide)\n"
                f"    (by simp only [EF, E]; congr 1)\n"
                f"    {_paren(_join(inner, self.args, self.hyp_args))}"
            ),
        ]
        pairs_ab = ((theorem.lhs, fa), (theorem.rhs, fb))
        if self.family:
            return
        if not all(self.own_check(dg, labs_f, net) for dg, net in pairs_ab):
            self.wire_alias = True
            try:
                self.diagram_theorem(
                    inner,
                    _join(self.binders, self.hyps),
                    _join(self.args, self.hyp_args),
                    sl,
                    start,
                    sr,
                    goal,
                    label=f"{outer}_diagrams",
                )
            finally:
                self.wire_alias = False
            return
        own_labs = ("labsF", labs_f)
        lit_a = self.diagram_literal(theorem.lhs, fa, f"{start.name}F", True, own_labs)
        lit_b = (
            lit_a
            if goal.name == start.name
            else self.diagram_literal(theorem.rhs, fb, f"{goal.name}F", True, own_labs)
        )
        if lit_a is None or lit_b is None:
            return
        (da, oa), (db, ob) = lit_a, lit_b
        binders = _join(self.binders, self.hyps, hyps)
        args = _join(self.args, self.hyp_args, " ".join(f"hc{k}" for k in range(len(pairs))))
        head = f"∀ {binders}, " if binders else ""
        rw = (
            f"rw [DEqual_iff (o₁ := {oa}) (o₂ := {ob}) (L := labsF) rfl {self.chk(_dname(da))} "
            f"{self.chk(_dname(db))}, "
            f"{', '.join(dict.fromkeys((f'{_dname(da)}_net', f'{_dname(db)}_net')))}]"
        )
        intro = f"  intro {args}\n" if args else ""
        self.decls.append(
            "/-- The theorem on the engine's diagrams at their own dimensions, through the proved "
            f"translation `DEqual_iff`. -/\ntheorem {outer}_diagrams :\n    {head}DEqual {envf} "
            f"{_paren(sl)} {da} {_paren(sr)} {db} := by\n{intro}  {rw}\n"
            f"  exact {_join(outer, args)}"
        )

    # families

    def dims_of(self, x: int) -> int | None:
        return self.labs.get(x)

    def slots_for(self, d: Diagram, target: LNet) -> tuple[int, ...]:
        """Boundary labels for ``d`` matching it onto ``target`` node for node."""
        prov: dict[int, int] = {}
        counter = [10**9]

        def alloc(dim: int, chain: Chain) -> int:
            counter[0] += 1
            return counter[0]

        nb = len(d.boundary_outputs) + len(d.boundary_inputs)
        slots = tuple(2 * 10**9 + i for i in range(nb))
        net, _, _ = self.translate(d, slots, alloc, register=False, dims_out=prov)
        m = _match(net, target, prov.get, self.dims_of, fix_bnd=False)  # type: ignore[arg-type]
        if m is None:
            raise NetUnsupported("a diagram does not match its family form")
        return tuple(m[x] for x in slots)

    def iso_b(self, env: str, a_text: str, a: LNet, b_text: str, b: LNet) -> str:
        """``isoB`` from ``a`` to ``b`` relabelling their summed labels."""
        m = _match(a, b, self.dims_of, self.dims_of, fix_bnd=True)  # type: ignore[arg-type]
        if m is None:
            raise NetUnsupported("two networks of the proof do not match")
        pairs = _perm_to_bijection({x: y for x, y in m.items() if x in set(a.summed)})
        f = _ren(pairs)
        renamed = [n.rename(f) for n in a.nodes]
        used: set[int] = set()
        p = []
        for target in b.nodes:
            for j, n in enumerate(renamed):
                if j not in used and _equiv_b(n, target):
                    used.add(j)
                    p.append(j)
                    break
            else:
                raise NetUnsupported("the networks do not match node for node")
        return f"(isoB {env} 1 {a_text} {b_text} {_pairs(pairs)} {_list(p)} (by chk))"

    def fresh_like(self, x: int) -> int:
        """A fresh label of ``x``'s dimension, a bundle when ``x`` is one."""
        return self.label(self.labs[x])

    def finish_induction(self, t: object, name: str) -> str:
        if self.alias:
            self.wire_alias = True
        self.prepare_induction(t, top=True)
        self.collect(t)
        self.bind_table_mults()
        if self.mults_bound & {str(t.inference.data[x]) for x in ("index", "step")}:  # type: ignore[attr-defined]
            raise NetUnsupported("an induction over a multiplicity that a dimension or phase holds")
        self.set_params(*_sides(t))
        self.no_range_mults()
        self.sp_binders, self.sp_args = self.binders, self.args
        self.sp_hyps, self.sp_hyp_args = self.hyps, self.hyp_args
        self.induction_lemma(t, name, "")
        return self.render(t)

    def finish_shift(self, t: object, name: str) -> str:
        """A shift theorem: the family at ``a*k + c`` from its peeled successors at ``a*k``, or
        under several multiplicity clauses from the lifted pair (scale 0)."""
        if self.alias:
            self.wire_alias = True
        data = t.inference.data  # type: ignore[attr-defined]
        a = int(data.get("scale", 1))
        if a == 0:
            live = set(map(str, t.variables))  # type: ignore[attr-defined]
            for idx, *_ in data["lift"]:
                if str(idx) not in live:
                    raise NetUnsupported("an instance at a fixed multiplicity")
            for v in t.variables:  # type: ignore[attr-defined]
                self.mult_index(str(v))
            for idx, sa, _, ks in data["lift"]:
                if ks is None:
                    continue
                mi = self.mult_ix[str(idx)]
                taken = set(self.mult_names) | {n for n, _ in self.sym.params.values()}
                kk = f"{self.mult_names[mi]}k"
                while kk in taken:
                    kk += "'"
                self.sym.params[str(ks)] = (kk, "ℕ")
                self.mult_ix[str(ks)] = mi
                self.mults.add(str(ks))
                self.sc.nats.add(str(ks))
                if sa != 1:
                    self.mult_ix[str(sa * _mult_symbol(str(ks)))] = mi
        else:
            self.prepare_induction(t, top=True)
        if a not in (0, 1):
            idx, ks = str(data["index"]), str(data["step"])
            self.mult_ix[str(a * _mult_symbol(ks))] = self.mult_ix[idx]
        self.collect(t)
        self.set_params(*_sides(t))
        self.no_range_mults()
        self.sp_binders, self.sp_args = self.binders, self.args
        self.sp_hyps, self.sp_hyp_args = self.hyps, self.hyp_args
        if a == 0:
            self.lift_lemma(t, name)
        else:
            self.shift_lemma(t, name)
        return self.render(t)

    def lift_lemma(self, t: object, name: str) -> None:
        """``t`` as the Lean theorem ``name`` under the multiplicity clauses of its data: along
        each in turn, both families split ``c`` times, and zeroed at ``n = c``, by
        ``Equal.of_split_at`` and ``Equal.of_zero_at`` from the lifted pair, a box at ``n = c``
        before the boxes nested in it; a step binder per clause ``n = a*k + c``, last, in clause
        order."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        data = t.inference.data
        (body_t,) = t.inference.premises
        lifts = [
            (str(i), int(sa), int(c), None if ks is None else str(ks))
            for i, sa, c, ks in cast("tuple[tuple[str, int, int, str | None], ...]", data["lift"])
        ]
        mis = [self.mult_ix[i] for i, *_ in lifts]
        start, goal = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        names = list(self.mult_names)
        syms = list(self.mult_exprs)
        idxs = {i for i, *_ in lifts}
        if any(
            not self.mult_bare[j] and idxs & set(map(str, syms[j].free_symbols))
            for j in range(len(names))
        ):
            raise NetUnsupported("a box whose multiplicity depends on a lifted multiplicity")
        depth = dict.fromkeys(mis, 0)
        nested = False
        for lab in self.labs:
            lchain = self.label_chain(lab)
            inner = [m for m in lchain if m in depth]
            for pos, m in enumerate(inner):
                depth[m] = max(depth[m], pos)
            if len(inner) > 1:
                nested = True
                if any(lifts[mis.index(m)][3] is not None for m in inner[:-1]):
                    raise NetUnsupported("a lifted box inside a box at n >= c")
        kks = {m: self.sym.params[ks][0] for m, (_, _, _, ks) in zip(mis, lifts) if ks is not None}
        scale = {m: sa for m, (_, sa, _, _) in zip(mis, lifts)}
        oth = self.other_mults(mis)
        binders = _join(self.sp_binders, *(f"({names[j]} : ℕ)" for j in oth))
        args = _join(self.sp_args, *(names[j] for j in oth))
        kbind = _join(*(f"({kk} : ℕ)" for kk in kks.values()))
        kargs = _join(*kks.values())
        self.hyps, self.hyp_args = self.sp_hyps, self.sp_hyp_args
        hyps_args = _join(args, self.hyp_args)
        fam = self.fam_text()

        def text(m: int, c: int) -> str:
            if m not in kks:
                return str(c)
            base = kks[m] if scale[m] == 1 else f"({scale[m]} * {kks[m]})"
            return base if c == 0 else f"({base} + {c})"

        def value(m: int, c: int) -> sp.Expr:
            if m not in kks:
                return sp.Integer(c)
            ks = next(k for i, (_, _, _, k) in zip(mis, lifts) if i == m)
            return scale[m] * _mult_symbol(str(ks)) + c

        def vals(cur: dict[int, int]) -> list[str]:
            return [text(j, cur[j]) if j in cur else names[j] for j in range(len(names))]

        def lst(cur: dict[int, int]) -> str:
            return "[" + ", ".join(vals(cur)) + "]"

        final = {m: c for m, (_, _, c, _) in zip(mis, lifts)}

        def ret(x: str) -> str:
            return "(" + _join(x, args, *(text(m, final[m]) for m in mis)) + ")"

        def enter(cur: dict[int, int]) -> None:
            self.ks_vals = vals(cur)
            self.ks_syms = [value(j, cur[j]) if j in cur else syms[j] for j in range(len(names))]
            self.env = self.env_text(self.ks_vals)

        s_s, s_g = self.scalar(t.lhs.scalar), self.scalar(t.rhs.scalar)
        sub = {sp.Symbol(i): value(m, final[m]) for m, (i, *_) in zip(mis, lifts)}

        def at(model: sp.Expr) -> sp.Expr:
            return model.xreplace(
                {x: sub[sp.Symbol(x.name)] for x in model.free_symbols if sp.Symbol(x.name) in sub}
            )

        sS, sG, sc_ = f"{name}_sS", f"{name}_sG", f"{name}_scase"
        bind = _join(binders, *(f"({names[m]} : ℕ)" for m in mis))
        self.scalar_defs += [sS, sG]
        self.decls.append(
            f"/-- The start's scalar. -/\nnoncomputable def {sS} {bind} : ℂ := {self.sc.text(s_s)}"
        )
        self.decls.append(
            f"/-- The goal's scalar. -/\nnoncomputable def {sG} {bind} : ℂ := {self.sc.text(s_g)}"
        )
        ns, ng = start.name, goal.name
        cur = dict(final)
        text_s, text_g, net_s, net_g = ns, ng, start.net, goal.net
        steps: list[tuple[str, int, int, dict[int, int], str, str]] = []
        t_off = 0
        if nested:
            labels = [*self.labs, *start.net.summed, *goal.net.summed]
            t_off = max(0, max(labels, default=0).bit_length() - H_OFFSET.bit_length() + 1)
        order = sorted(range(len(mis)), key=lambda q: depth[mis[q]])
        for m, (_, sa, c, ks) in ((mis[q], lifts[q]) for q in order):
            isb = self.isb(m)
            spc = f"(SpC {m})"
            for _ in range(c):
                off = H_OFFSET << t_off
                t_off += 1
                for lab in [x for x in self.labs if nested or x < H_OFFSET]:
                    self.peel_reg(lab, off)
                cur[m] -= 1
                steps.append(("split", m, off, dict(cur), text_s, text_g))
                net_s, net_g = _split_net(net_s, m, isb, off), _split_net(net_g, m, isb, off)
                text_s = f"(Net.split {spc} {off} {text_s})"
                text_g = f"(Net.split {spc} {off} {text_g})"
            if ks is not None:
                continue
            off = H_OFFSET << t_off
            t_off += 1
            if nested:
                for lab in list(self.labs):
                    self.peel_reg(lab, off)
            steps.append(("zero", m, off, dict(cur), text_s, text_g))
            net_s, net_g = _zero_net(net_s, m, isb), _zero_net(net_g, m, isb)
            text_s, text_g = f"(Net.zero {spc} {text_s})", f"(Net.zero {spc} {text_g})"
        peeled = cast(Diagram, data["peeled"])
        self.slots = self.slots_for(peeled, net_s)
        enter(cur)
        self.binders, self.args = _join(binders, kbind), _join(args, kargs)
        lp = self.labelled(peeled, self.slots)
        ia = self.iso_b(self.env, text_s, net_s, lp.name, lp.net)
        pb = self.term(body_t)
        lo = self.labelled(cast(Diagram, data["other_peeled"]), self.slots)
        idd = self.iso_b(self.env, lo.name, lo.net, text_g, net_g)
        chain = f"(Equal.mul_trans {ia} (Equal.mul_trans {pb.term} {idd}))"
        left = ("*", ONE, ("*", pb.left, ONE))
        right = ("*", ONE, ("*", pb.right, ONE))
        hst = self.sc.prove(at(s_s) * self.flat(right), at(s_g) * self.flat(left))
        env_0 = self.env
        self.binders, self.args = binders, args
        self.decls.append(
            f"theorem {sc_} {_join(binders, self.hyps, kbind)} :\n"
            f"    Equal {env_0} {ret(sS)} {text_s} {ret(sG)} {text_g} :=\n"
            f"  Equal.rescale {chain}\n"
            f"    (by (try simp only [{self.sdefs()}]); nzt)\n"
            f"    (by simp only [{self.sdefs()}]; all_goals (first | "
            "(simp [pow_mul']; done) | (ring_nf; simp [pow_mul']; done) | "
            f"({hst[3:]})))"
        )
        proof = f"({_join(sc_, hyps_args, kargs)})" if _join(hyps_args, kargs) else sc_
        for kind, m, off, at_cur, xs, xg in reversed(steps):
            spc = f"(SpC {m})"
            ok_s = f"(by decide : Spec.splitOK {spc} {off} {xs} = true)"
            ok_g = f"(by decide : Spec.splitOK {spc} {off} {xg} = true)"
            if kind == "zero":
                proof = (
                    f"(Equal.of_zero_at {fam} {m} {off} {lst(at_cur)} (by simp) {xs} {xg} "
                    f"{ok_s} {ok_g} (by decide) {proof})"
                )
            else:
                proof = (
                    f"(Equal.of_split_at {fam} {m} {off} {text(m, at_cur[m])} {lst(at_cur)} "
                    f"(by simp) {xs} {xg} {ok_s} {ok_g} {self.bund_pos()} {proof})"
                )
        enter(final)
        shown = ", ".join(f"{names[m]} = {text(m, final[m])}" for m in mis)
        self.decls.append(
            f"/-- The start and goal families with their own scalars, at `{shown}`. -/\n"
            f"theorem {name} {_join(binders, self.hyps, kbind)} :\n"
            f"    Equal {self.env} {ret(sS)} {ns} {ret(sG)} {ng} :=\n"
            f"  {proof}"
        )
        self.family_diagram_theorem(name, ret(sS), start, ret(sG), goal, (kbind, kargs))

    def shift_lemma(self, t: object, name: str) -> None:
        """``t`` as the Lean theorem ``name``: for every ``k``, Equal of the start and goal
        families at ``k + 1``, by ``Equal.of_split_at`` from the peeled successors at ``k``."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        data = t.inference.data
        (body_t,) = t.inference.premises
        idx, ks = str(data["index"]), str(data["step"])
        kk = self.sym.params[ks][0]
        mi = self.mult_ix[idx]
        start, goal = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        names = list(self.mult_names)
        syms = list(self.mult_exprs)
        if any(
            not self.mult_bare[j] and idx in map(str, syms[j].free_symbols)
            for j in range(len(names))
        ):
            raise NetUnsupported("a box whose multiplicity depends on the shifted index")
        oth = self.other_mults([mi])
        binders = _join(self.sp_binders, *(f"({names[j]} : ℕ)" for j in oth))
        args = _join(self.sp_args, *(names[j] for j in oth))
        self.binders, self.args = binders, args
        self.hyps, self.hyp_args = self.sp_hyps, self.sp_hyp_args
        hyps_args = _join(args, self.hyp_args)
        fam = self.fam_text()
        nn = self.mult_names[mi]

        def vals(v: str) -> list[str]:
            return [v if j == mi else names[j] for j in range(len(names))]

        def lst(v: str) -> str:
            return "[" + ", ".join(vals(v)) + "]"

        def ret(x: str, *more: str) -> str:
            return "(" + _join(x, args, *more) + ")"

        def enter(v: str, sym: sp.Expr) -> None:
            self.ks_vals = vals(v)
            self.ks_syms = [sym if j == mi else syms[j] for j in range(len(names))]
            self.env = self.env_text(self.ks_vals)

        k_sym = _mult_symbol(ks)
        s_s, s_g = self.scalar(t.lhs.scalar), self.scalar(t.rhs.scalar)

        def at(model: sp.Expr, value: object) -> sp.Expr:
            return model.xreplace({sym: value for sym in model.free_symbols if str(sym) == idx})

        sS, sG, sc_ = f"{name}_sS", f"{name}_sG", f"{name}_scase"
        bind = _join(binders, f"({nn} : ℕ)")
        self.scalar_defs += [sS, sG]
        self.decls.append(
            f"/-- The start's scalar. -/\nnoncomputable def {sS} {bind} : ℂ := {self.sc.text(s_s)}"
        )
        self.decls.append(
            f"/-- The goal's scalar. -/\nnoncomputable def {sG} {bind} : ℂ := {self.sc.text(s_g)}"
        )
        isb = self.isb(mi)
        ns, ng = start.name, goal.name
        spc = f"(SpC {mi})"
        c = int(cast(int, data.get("count", 1)))
        a = int(cast(int, data.get("scale", 1)))
        base = kk if a == 1 else f"({a} * {kk})"
        k_base = a * k_sym
        offs = [H_OFFSET << j for j in range(c)]
        for off in offs[1:]:
            for lab in [x for x in self.labs if x < H_OFFSET]:
                self.peel_reg(lab, off)
        nets_s, nets_g = [start.net], [goal.net]
        text_s, text_g = [ns], [ng]
        for off in offs:
            nets_s.append(_split_net(nets_s[-1], mi, isb, off))
            nets_g.append(_split_net(nets_g[-1], mi, isb, off))
            text_s.append(f"(Net.split {spc} {off} {text_s[-1]})")
            text_g.append(f"(Net.split {spc} {off} {text_g[-1]})")

        def plus(j: int) -> str:
            return base if j == 0 else f"({base} + {j})"

        peeled = cast(Diagram, data["peeled"])
        self.slots = self.slots_for(peeled, nets_s[-1])
        enter(base, k_base)
        self.binders = _join(binders, f"({kk} : ℕ)")
        self.args = _join(args, kk)
        lp = self.labelled(peeled, self.slots)
        ia = self.iso_b(self.env, text_s[-1], nets_s[-1], lp.name, lp.net)
        pb = self.term(body_t)
        lo = self.labelled(cast(Diagram, data["other_peeled"]), self.slots)
        idd = self.iso_b(self.env, lo.name, lo.net, text_g[-1], nets_g[-1])
        chain = f"(Equal.mul_trans {ia} (Equal.mul_trans {pb.term} {idd}))"
        left = ("*", ONE, ("*", pb.left, ONE))
        right = ("*", ONE, ("*", pb.right, ONE))
        kc = k_base + c
        hst = self.sc.prove(at(s_s, kc) * self.flat(right), at(s_g, kc) * self.flat(left))
        env_k = self.env
        self.binders, self.args = binders, args
        self.decls.append(
            f"theorem {sc_} {_join(binders, self.hyps)} ({kk} : ℕ) :\n"
            f"    Equal {env_k} {ret(sS, plus(c))} {text_s[-1]} "
            f"{ret(sG, plus(c))} {text_g[-1]} :=\n"
            f"  Equal.rescale {chain}\n"
            f"    (by (try simp only [{self.sdefs()}]); nzt)\n"
            f"    (by simp only [{self.sdefs()}]; all_goals (first | "
            "(simp [pow_mul']; done) | (ring_nf; simp [pow_mul']; done) | "
            f"({hst[3:]})))"
        )
        proof = f"({sc_} {_join(hyps_args, kk)})"
        for level in range(c - 1, -1, -1):
            j = c - 1 - level
            off = offs[level]
            ok_s = f"(by decide : Spec.splitOK {spc} {off} {text_s[level]} = true)"
            ok_g = f"(by decide : Spec.splitOK {spc} {off} {text_g[level]} = true)"
            proof = (
                f"(Equal.of_split_at {fam} {mi} {off} {plus(j)} {lst(plus(j))} (by simp) "
                f"{text_s[level]} {text_g[level]} {ok_s} {ok_g} {self.bund_pos()} "
                f"{proof})"
            )
        enter(plus(c), kc)
        self.decls.append(
            f"/-- The start and goal families with their own scalars, at `{nn} = {plus(c)}`. -/\n"
            f"theorem {name} {_join(binders, self.hyps)} ({kk} : ℕ) :\n"
            f"    Equal {self.env} {ret(sS, plus(c))} {ns} {ret(sG, plus(c))} {ng} :=\n"
            f"  {proof}"
        )
        self.family_diagram_theorem(
            name,
            ret(sS, plus(c)),
            start,
            ret(sG, plus(c)),
            goal,
            (f"({kk} : ℕ)", kk),
        )

    def prepare_induction(self, t: object, top: bool) -> tuple[str, str]:
        """Register an induction's index and step symbols; their Lean names."""
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        data = t.inference.data
        idx, ks = str(data["index"]), str(data["step"])
        if idx not in map(str, t.variables):
            raise NetUnsupported("an induction over a fixed multiplicity")
        if top:
            self.sym.params[idx] = ("n", "ℕ")
            self.sym.params[ks] = ("k", "ℕ")
        else:
            mi0 = self.mult_ix.get(idx)
            nn = self.mult_names[mi0] if mi0 is not None else self.sym.name(_mult_symbol(idx), "ℕ")
            taken = set(self.mult_names) | {n for n, _ in self.sym.params.values()}
            kk = f"{nn}k"
            while kk in taken:
                kk += "'"
            self.sym.params.setdefault(ks, (kk, "ℕ"))
        mi = self.mult_index(idx)
        self.mult_ix[ks] = mi
        self.mults.add(ks)
        self.sc.nats.add(ks)
        for v in t.variables:
            self.mult_index(str(v))
        return self.mult_names[mi], self.sym.params[ks][0]

    def induction_lemma(self, t: object, name: str, pre: str) -> None:
        """``t`` as the Lean theorem ``name`` by induction, its helpers prefixed ``pre``."""
        from archytaszx.semantics.kernel import Theorem
        from archytaszx.semantics.prove import InductionSide

        assert isinstance(t, Theorem)
        data = t.inference.data
        base_t, expose_t, step_t = t.inference.premises
        idx, ks = str(data["index"]), str(data["step"])
        nn = self.mult_names[self.mult_ix[idx]]
        kk = self.sym.params[ks][0]
        sS, sG, zc, sc_ = f"{pre}sS", f"{pre}sG", f"{pre}zcase", f"{pre}scase"
        mi = self.mult_ix[idx]
        start, goal = self.labelled(t.lhs, self.slots), self.labelled(t.rhs, self.slots)
        names = list(self.mult_names)
        syms = list(self.mult_exprs)
        if any(
            not self.mult_bare[j] and idx in map(str, syms[j].free_symbols)
            for j in range(len(names))
        ):
            raise NetUnsupported("a box whose multiplicity depends on the induction index")
        oth = self.other_mults([mi])
        binders = _join(self.sp_binders, *(f"({names[j]} : ℕ)" for j in oth))
        args = _join(self.sp_args, *(names[j] for j in oth))
        self.binders, self.args = binders, args
        self.hyps, self.hyp_args = self.sp_hyps, self.sp_hyp_args
        hyps_args = _join(args, self.hyp_args)
        fam = self.fam_text()

        def vals(v: str) -> list[str]:
            return [v if j == mi else names[j] for j in range(len(names))]

        def lst(v: str) -> str:
            return "[" + ", ".join(vals(v)) + "]"

        def ret(x: str, *more: str) -> str:
            return "(" + _join(x, args, *more) + ")"

        def enter(v: str, sym: sp.Expr) -> None:
            self.ks_vals = vals(v)
            self.ks_syms = [sym if j == mi else syms[j] for j in range(len(names))]
            self.env = self.env_text(self.ks_vals)

        n_sym = syms[mi]
        k_sym = _mult_symbol(ks)
        s_s, s_g = self.scalar(t.lhs.scalar), self.scalar(t.rhs.scalar)

        def at(model: sp.Expr, value: object) -> sp.Expr:
            return model.xreplace({sym: value for sym in model.free_symbols if str(sym) == idx})

        bind = _join(binders, f"({nn} : ℕ)")
        self.scalar_defs += [sS, sG]
        self.decls.append(
            f"/-- The start's scalar. -/\nnoncomputable def {sS} {bind} : ℂ := {self.sc.text(s_s)}"
        )
        self.decls.append(
            f"/-- The goal's scalar. -/\nnoncomputable def {sG} {bind} : ℂ := {self.sc.text(s_g)}"
        )
        isb = self.isb(mi)
        ns, ng = start.name, goal.name
        H = H_OFFSET
        spc = f"(SpC {mi})"

        # n = 0
        z0, g0 = _zero_net(start.net, mi, isb), _zero_net(goal.net, mi, isb)
        self.slots = self.slots_for(base_t.lhs, z0)
        enter("0", sp.Integer(0))
        p0 = self.term(base_t)
        lb, rb = self.labelled(base_t.lhs, self.slots), self.labelled(base_t.rhs, self.slots)
        i1 = self.iso_b(self.env, f"(Net.zero {spc} {ns})", z0, lb.name, lb.net)
        i2 = self.iso_b(self.env, rb.name, rb.net, f"(Net.zero {spc} {ng})", g0)
        left = ("*", ONE, ("*", p0.left, ONE))
        right = ("*", ONE, ("*", p0.right, ONE))
        hst = self.sc.prove(at(s_s, 0) * self.flat(right), at(s_g, 0) * self.flat(left))
        self.decls.append(
            f"theorem {zc} {_join(binders, self.hyps)} :\n    Equal {self.env} "
            f"{ret(sS, '0')} (Net.zero {spc} {ns}) {ret(sG, '0')} (Net.zero {spc} {ng}) :=\n"
            f"  Equal.rescale (Equal.mul_trans {i1} (Equal.mul_trans {p0.term} {i2}))\n"
            f"    (by (try simp only [{self.sdefs()}]); nzt)\n"
            f"    (by simp only [{self.sdefs()}]; all_goals ({hst[3:]}))"
        )

        # k + 1
        start_side = data["side"] is InductionSide.START
        own, other = (start, goal) if start_side else (goal, start)
        s_own, s_oth = (sS, sG) if start_side else (sG, sS)
        split_own = _split_net(own.net, mi, isb)
        split_oth = _split_net(other.net, mi, isb)
        peeled = cast(Diagram, data["peeled"])
        self.slots = self.slots_for(peeled, split_own)
        enter(kk, k_sym)
        self.binders = _join(binders, f"({kk} : ℕ)")
        self.args = _join(args, kk)
        lp = self.labelled(peeled, self.slots)
        ia = self.iso_b(self.env, f"(Net.split {spc} {H} {own.name})", split_own, lp.name, lp.net)
        pe = self.term(expose_t)
        lx = self.labelled(cast(Diagram, data["exposed"]), self.slots)
        region = set(cast("frozenset[NodeId]", data["region"]))
        ctx = tuple(n for nid, n in zip(lx.order, lx.net.nodes, strict=True) if nid not in region)
        reg = tuple(n for nid, n in zip(lx.order, lx.net.nodes, strict=True) if nid in region)
        ctx_labels = {x for n in ctx for x in n.labels()}
        reg_labels = [x for n in reg for x in n.labels()]
        inner = [x for x in lx.net.summed if x in set(reg_labels) and x not in ctx_labels]
        iface = tuple(dict.fromkeys(x for x in reg_labels if x not in set(inner)))
        sub = LNet(reg, tuple(inner), iface)
        m = _match(own.net, sub, self.dims_of, self.dims_of, fix_bnd=False)  # type: ignore[arg-type]
        if m is None:
            raise NetUnsupported("the hypothesis region does not match")
        for x in other.net.summed:
            m.setdefault(x, self.fresh_like(x))
        pairs = _perm_to_bijection(m)
        pt = _pairs(pairs)
        ro, rx = _rename_net(own.net, pairs), _rename_net(other.net, pairs)
        i_c = tuple(x for x in lx.net.summed if x not in set(inner))
        bnd = lx.net.bnd
        plug_a = LNet(ctx + ro.nodes, i_c + ro.summed, bnd)
        plug_b = LNet(ctx + rx.nodes, i_c + rx.summed, bnd)

        def plug_text(o: str) -> str:
            return (
                f"⟨{_nodes(ctx)} ++ (Net.rename {pt} {o}).nodes, "
                f"{_list(i_c)} ++ (Net.rename {pt} {o}).int, {_list(bnd)}⟩"
            )

        ib = self.iso_b(self.env, lx.name, lx.net, plug_text(own.name), plug_a)
        ih = "ih" if start_side else "ih.symm"
        hr = f"(Equal.rename {self.env} {pt} {own.name} {other.name} (by chk) (by chk) {ih})"
        plug = (
            f"(plug {self.env} {_nodes(ctx)} (Net.rename {pt} {own.name}).nodes "
            f"(Net.rename {pt} {other.name}).nodes {_list(i_c)} "
            f"(Net.rename {pt} {own.name}).int (Net.rename {pt} {other.name}).int {_list(bnd)} "
            f"(Net.rename {pt} {own.name}).bnd {ret(s_own, kk)} {ret(s_oth, kk)} "
            f"(Equal.toLocal _ _ _ {hr}) (by chk) (by chk) (by chk))"
        )
        lr = self.labelled(cast(Diagram, data["replaced"]), self.slots)
        ic = self.iso_b(self.env, plug_text(other.name), plug_b, lr.name, lr.net)
        ps = self.term(step_t)
        lo = self.labelled(cast(Diagram, data["other_peeled"]), self.slots)
        idd = self.iso_b(
            self.env, lo.name, lo.net, f"(Net.split {spc} {H} {other.name})", split_oth
        )
        own_k = at(s_s if start_side else s_g, k_sym)
        oth_k = at(s_g if start_side else s_s, k_sym)
        own_leaf = _Named(ret(s_own, kk), own_k)
        oth_leaf = _Named(ret(s_oth, kk), oth_k)
        chain = (
            f"(Equal.mul_trans {ia} (Equal.mul_trans {pe.term} (Equal.mul_trans {ib} "
            f"(Equal.mul_trans {plug} (Equal.mul_trans {ic} (Equal.mul_trans {ps.term} "
            f"{idd}))))))"
        )
        left = (
            "*",
            ONE,
            ("*", pe.left, ("*", ONE, ("*", own_leaf, ("*", ONE, ("*", ps.left, ONE))))),
        )
        right = (
            "*",
            ONE,
            ("*", pe.right, ("*", ONE, ("*", oth_leaf, ("*", ONE, ("*", ps.right, ONE))))),
        )
        if not start_side:
            chain = f"({chain}).symm"
            left, right = right, left
        k1 = k_sym + 1
        hst = self.sc.prove(at(s_s, k1) * self.flat(right), at(s_g, k1) * self.flat(left))
        env_k = self.env
        self.binders, self.args = binders, args
        self.decls.append(
            f"theorem {sc_} {_join(binders, self.hyps)} ({kk} : ℕ)\n"
            f"    (ih : Equal {env_k} {ret(sS, kk)} {ns} {ret(sG, kk)} {ng}) :\n"
            f"    Equal {env_k} {ret(sS, f'({kk} + 1)')} (Net.split {spc} {H} {ns}) "
            f"{ret(sG, f'({kk} + 1)')} (Net.split {spc} {H} {ng}) :=\n"
            f"  Equal.rescale {chain}\n"
            f"    (by (try simp only [{self.sdefs()}]); nzt)\n"
            f"    (by simp only [{self.sdefs()}]; all_goals ({hst[3:]}))"
        )

        # the theorem
        ok_s = f"(by decide : Spec.splitOK {spc} {H} {ns} = true)"
        ok_g = f"(by decide : Spec.splitOK {spc} {H} {ng} = true)"
        enter(nn, n_sym)
        self.decls.append(
            f"/-- The start and goal families with their own scalars, for every `{nn}`. -/\n"
            f"theorem {name} {_join(binders, self.hyps)} :\n"
            f"    ∀ {nn} : ℕ, Equal {self.env} {ret(sS, nn)} {ns} {ret(sG, nn)} {ng} := by\n"
            f"  intro {nn}\n  induction {nn} with\n"
            f"  | zero => exact Equal.of_zero_at {fam} {mi} {H} {lst('0')} (by simp) {ns} {ng} "
            f"{ok_s} {ok_g} (by decide) ({zc} {hyps_args})\n"
            f"  | succ {kk} ih => exact Equal.of_split_at {fam} {mi} {H} {kk} {lst(kk)} (by simp) "
            f"{ns} {ng} {ok_s} {ok_g} {self.bund_pos()} "
            f"({sc_} {_join(hyps_args, kk, 'ih')})"
        )
        if not pre:
            self.family_diagram_theorem(
                name, ret(sS, nn), start, ret(sG, nn), goal, (f"({nn} : ℕ)", nn)
            )

    def bundled_tactic(
        self,
        before: Diagram,
        after: Diagram,
        step: RewriteStep,
        a: Labelled,
        b: Labelled,
        builder: _RuleBuilder,
        boxed: set[tuple[tuple[int, ...], Chain]],
    ) -> tuple[object, list[str]]:
        """A rule inside node boxes: the base rule on the peeled copies, lifted to every
        multiplicity of each box by induction."""
        if not self.family or not self.ks_vals or len(boxed) != 1:
            raise NetUnsupported("a boxed rewrite across boxes")
        ((boxes, chain),) = boxed
        nb_after = self.node_chain(after)
        mapping: dict[PortRef, PortRef] = dict(step.port_mapping)
        inverse = {new: old for old, new in mapping.items()}
        fresh: dict[Wire, int] = {}
        new_top: dict[NodeId, LNode] = {}
        for nid in step.new_node_ids:
            if nb_after.get(nid) != (boxes, chain):
                raise NetUnsupported("a boxed rewrite reaching outside its box")
            node = after.nodes[nid]
            kind = _KINDS[node.generator_type.name]
            legs = []
            for direction in (Direction.OUTPUT, Direction.INPUT):
                row = []
                for i in range(len(node.legs(direction))):
                    ref = PortRef(nid, direction, i)
                    if ref in inverse:
                        row.append(a.port[inverse[ref]])
                        continue
                    wire = _wire_at(after, ref)
                    if wire is None:
                        raise NetUnsupported(f"new port {ref} has no wire")
                    if wire not in fresh:
                        fresh[wire] = self.label(
                            self.dim_for(self.dim(_port_dim(after, ref)), chain)
                        )
                    row.append(fresh[wire])
                legs.append(tuple(row))
            dim, aux = self.node_dims(after, nid)
            kind, ph = self.kind_ph(kind, node.phase, aux)
            plain = LNode(kind, legs[0], legs[1], dim, ph)
            base = _bundle_node(plain, self.leg_tails(plain, len(chain)))
            k: Any = base.kind
            for m in reversed(chain):
                k = ("Bun", m, k)
            new_top[nid] = LNode(k, base.outs, base.ins, dim, ph)
        deltas: list[LNode] = []
        for old, new in mapping.items():
            if new.node_id in new_top:
                continue
            x, w = a.port[old], a.port[new]
            if self.label_chain(w) != chain:
                raise NetUnsupported("a boxed rewrite rewiring a bundled leg")
            deltas.append(LNode(_tower(chain), (x,), (w,), self.root(self.labs[w]), 0))
        removed = [nid for nid in before.nodes if nid not in after.nodes]
        spec = self.lift(
            chain,
            0,
            a,
            new_top,
            deltas,
            sorted(fresh.values()),
            removed,
            before,
            after,
            step,
            builder,
            list(self.ks_vals),
            list(self.ks_syms),
        )
        l_nodes = (
            spec.l
            if spec.l is not None
            else tuple(a.net.nodes[a.order.index(nid)] for nid in spec.l_ids)
        )
        r_nodes = tuple(n for _, n in spec.r)
        assert spec.i_l is not None and spec.i_r is not None
        return spec.k, self.region_lines(
            a,
            b,
            spec.l_ids,
            l_nodes,
            r_nodes,
            [nid for nid, _ in spec.r],
            spec.i_l,
            spec.i_r,
            spec.k,
            spec.lemma,
        )

    def lift(
        self,
        chain: Chain,
        depth: int,
        view: Labelled,
        new_view: dict[NodeId, LNode],
        deltas: list[LNode],
        fresh: list[int],
        removed: list[NodeId],
        before: Diagram,
        after: Diagram,
        step: RewriteStep,
        builder: _RuleBuilder,
        vals: list[str],
        syms: list[Any],
    ) -> _Spec:
        """The rule's local equation in ``view``, whose region copies along ``chain``."""
        if not chain:
            spec = builder(_Ctx(self, before, after, step, view, new_view, deltas))
            inner_ids = set(spec.l_ids)
            i_l = (
                tuple(spec.i_l)
                if spec.i_l is not None
                else tuple(
                    view.port[w.a]
                    for w in step.consumed_wires
                    if w.a.node_id in inner_ids and w.b.node_id in inner_ids
                )
            )
            i_r = tuple(spec.i_r) if spec.i_r is not None else tuple(sorted(set(fresh)))
            lemma = spec.lemma
            if "IFACE" in lemma:
                index = {nid: i for i, nid in enumerate(view.order)}
                l_nodes = (
                    spec.l
                    if spec.l is not None
                    else tuple(view.net.nodes[index[nid]] for nid in spec.l_ids)
                )
                lemma = lemma.replace("IFACE", _list(_iface(l_nodes, i_l)))
            return replace(spec, i_l=i_l, i_r=i_r, lemma=lemma)
        mb = chain[0]
        off = H_OFFSET << depth
        isb = self.isb(mb)

        def up(x: int) -> int:
            if isb(x):
                self.peel_reg(x, off)
                return x + off
            return x

        def base_of(n: LNode) -> LNode:
            if _head(n.kind) != "Bun" or n.kind[1] != mb:
                return n
            return LNode(n.kind[2], tuple(map(up, n.outs)), tuple(map(up, n.ins)), n.dim, n.ph)

        vb = Labelled(
            LNet(tuple(map(base_of, view.net.nodes)), view.net.summed, view.net.bnd),
            view.order,
            {r: up(x) for r, x in view.port.items()},
            view.name,
            view.scalar_note,
        )
        taken = set(self.mult_names) | {n for n, _ in self.sym.params.values()}
        names = list(self.mult_names)
        for k in range(len(names)):
            if not self.mult_bare[k] or str(self.mult_exprs[k]) in self.mults_bound:
                c = f"c{k}"
                while c in taken:
                    c += "'"
                names[k] = c
                taken.add(c)
        oth = [k for k in range(len(names)) if k != mb]
        jv = "j"
        while jv in taken:
            jv += "'"
        jsym = sp.Symbol(f"lift.{jv}", integer=True, nonnegative=True)
        vals_j = [jv if k == mb else names[k] for k in range(len(names))]
        syms_j = [jsym if k == mb else self.mult_exprs[k] for k in range(len(names))]
        env_j = self.env_text(vals_j)
        saved_env = self.env
        self.env = env_j
        try:
            inner = self.lift(
                chain[1:],
                depth + 1,
                vb,
                {n: base_of(x) for n, x in new_view.items()},
                [base_of(x) for x in deltas],
                [up(x) for x in fresh],
                removed,
                before,
                after,
                step,
                builder,
                vals_j,
                syms_j,
            )
        finally:
            self.env = saved_env
        index = {nid: i for i, nid in enumerate(view.order)}
        lb = (
            inner.l
            if inner.l is not None
            else tuple(vb.net.nodes[index[nid]] for nid in inner.l_ids)
        )
        rb = tuple(n for _, n in inner.r)
        assert inner.i_l is not None and inner.i_r is not None
        i_lb, i_rb = inner.i_l, inner.i_r
        if_b = list(_iface(lb, i_lb))
        labels_b = {x for n in lb + rb for x in n.labels()} | set(i_lb) | set(i_rb)
        if any(x < off for x in labels_b):
            raise NetUnsupported("a boxed rewrite on unbundled legs")
        if any(not _copyable(n.kind) for n in rb):
            raise NetUnsupported("a boxed rule producing an uncopyable node")

        def down_l(n: LNode) -> LNode:
            return LNode(
                ("Bun", mb, n.kind),
                tuple(x - off for x in n.outs),
                tuple(x - off for x in n.ins),
                n.dim,
                n.ph,
            )

        l_nodes = tuple(down_l(n) for n in lb)
        r_nodes = tuple(map(down_l, rb))
        i_l = tuple(x - off for x in i_lb)
        i_r = tuple(x - off for x in i_rb)
        iface = tuple(x - off for x in if_b)
        ln, rn = LNet(l_nodes, i_l, iface), LNet(r_nodes, i_r, iface)
        name = self.fresh("bun")
        lname, rname = f"{name}L", f"{name}R"
        self.decls.append(
            f"/-- The boxed region before `{name}`. -/\ndef {lname} : Net := {ln.lean()}"
        )
        self.decls.append(
            f"/-- The boxed region after `{name}`. -/\ndef {rname} : Net := {rn.lean()}"
        )
        k1 = self.text(inner.k)
        kj = f"({k1}) ^ {jv}"
        lemma = inner.lemma
        both = tuple(y for x in iface for y in (x, x + off))
        p1 = LNet(lb + l_nodes, i_lb + i_l, both)
        p2 = LNet(lb + r_nodes, i_lb + i_r, both)
        p3 = LNet(r_nodes + lb, i_r + i_lb, both)
        p4 = LNet(r_nodes + rb, i_r + i_rb, both)
        t1 = f"⟨{_nodes(lb)} ++ {lname}.nodes, {_list(i_lb)} ++ {lname}.int, {_list(both)}⟩"
        t2 = f"⟨{_nodes(lb)} ++ {rname}.nodes, {_list(i_lb)} ++ {rname}.int, {_list(both)}⟩"
        t3 = f"⟨{rname}.nodes ++ {_nodes(lb)}, {rname}.int ++ {_list(i_lb)}, {_list(both)}⟩"
        t4 = f"⟨{rname}.nodes ++ {_nodes(rb)}, {rname}.int ++ {_list(i_rb)}, {_list(both)}⟩"
        sl, sr = _split_net(ln, mb, isb, off), _split_net(rn, mb, isb, off)
        spc = f"(SpC {mb})"
        self.env = env_j
        try:
            i1 = self.iso_b(env_j, f"(Net.split {spc} {off} {lname})", sl, t1, p1)
            i2 = self.iso_b(env_j, t2, p2, t3, p3)
            i3 = self.iso_b(env_j, t4, p4, f"(Net.split {spc} {off} {rname})", sr)
        finally:
            self.env = saved_env
        plug1 = (
            f"(plug {env_j} {_nodes(lb)} {lname}.nodes {rname}.nodes {_list(i_lb)} "
            f"{lname}.int {rname}.int {_list(both)} {lname}.bnd 1 ({kj}) "
            f"(Equal.toLocal _ _ _ ih) {_chks(3)})"
        )
        plug2 = (
            f"(plug {env_j} {rname}.nodes {_nodes(lb)} {_nodes(rb)} {rname}.int "
            f"{_list(i_lb)} {_list(i_rb)} {_list(both)} {_list(if_b)} 1 ({k1}) "
            f"({lemma}) {_chks(3)})"
        )
        chain_t = (
            f"(Equal.mul_trans {i1} (Equal.mul_trans {plug1} (Equal.mul_trans {i2} "
            f"(Equal.mul_trans {plug2} {i3}))))"
        )
        ok_l = f"(by decide : Spec.splitOK {spc} {off} {lname} = true)"
        ok_r = f"(by decide : Spec.splitOK {spc} {off} {rname} = true)"
        fam = self.fam_text()

        def lst(v: str) -> str:
            return "[" + ", ".join(v if k == mb else names[k] for k in range(len(names))) + "]"

        env_0 = self.env_text([("0" if k == mb else names[k]) for k in range(len(names))])
        z = (
            f"(Equal.rescale (isoB {env_0} 1 (Net.zero {spc} {lname}) "
            f"(Net.zero {spc} {rname}) [] [] (by chk)) one_ne_zero (by simp))"
        )
        binders = _join(
            self.sp_binders, *(f"({names[k]} : ℕ)" for k in oth), f"({jv} : ℕ)", self.sp_hyps
        )
        self.decls.append(
            f"/-- The boxed rewrite at every multiplicity. -/\n"
            f"theorem {_join(name, binders)} :\n"
            f"    Equal {env_j} 1 {lname} ({kj}) {rname} := by\n"
            f"  induction {jv} with\n"
            f"  | zero => exact Equal.of_zero_at {fam} {mb} {off} {lst('0')} (by simp) {lname} "
            f"{rname} {ok_l} {ok_r} (by decide) {z}\n"
            f"  | succ {jv} ih => exact Equal.of_split_at {fam} {mb} {off} {jv} {lst(jv)} "
            f"(by simp) "
            f"{lname} {rname} {ok_l} {ok_r} {self.bund_pos()} "
            f"(Equal.rescale {chain_t} (by norm_num) (by ring))"
        )
        cur = vals[mb]

        def here(text: str) -> str:
            for k, own in enumerate(self.mult_names):
                if names[k] != own:
                    text = re.sub(rf"(?<![\w.']){re.escape(names[k])}(?![\w'])", vals[k], text)
            return text

        k_model = _Named(
            f"({here(k1)}) ^ {_paren(cur)}",
            self.flat(inner.k) ** syms[mb],
            f"(pow_ne_zero _ {here(self.nonzero(inner.k))})",
        )
        applied = _join(
            name, self.sp_args, *(_paren(vals[k]) for k in oth), _paren(cur), self.sp_hyp_args
        )
        return _Spec(
            tuple(inner.l_ids),
            [(nid, down_l(n)) for nid, n in inner.r],
            f"Equal.toLocal _ _ _ ({applied})",
            k_model,
            i_l,
            i_r,
            l_nodes,
        )

    def setup_field(self, theorem: object, everything: bool = False) -> None:
        """Write the algebraic values the scalar model has no atom for (every closed algebraic
        atom with ``everything``) over a real root ``θ``: a checked number-field certificate,
        ``θ``'s binder, and the forms in the scalar model."""
        values = _field_values(theorem)
        scratch = Scalars(
            nat=lambda sym: str(sym), other=lambda sym: (str(sym), "ℂ"), positive=lambda x: ""
        )
        for v in values:
            scratch.model(v)
        wanted = [e for _, e in scratch.opaques.values()]
        if everything:
            for v in values:
                if not v.free_symbols:
                    wanted += [a for a in numfield.atoms(v) if a not in wanted]
        found = [e for e in wanted if _algebraic_atom(e)]
        if not found:
            return
        try:
            cert = numfield.certificate(found)
        except (numfield.NumberFieldError, NotAlgebraicError):
            return
        theta = sp.Symbol("alg_theta")
        self.sym.params[str(theta)] = ("θ", "ℝ")

        def form(re: numfield.Coeffs, im: numfield.Coeffs) -> sp.Expr:
            return sp.Add(*(c * theta**k for k, c in enumerate(re))) + II * sp.Add(
                *(c * theta**k for k, c in enumerate(im))
            )

        forms = {a: form(re, im) for a, re, im, _ in cert.atoms}
        p = sp.Add(*(c * theta**k for k, c in enumerate(cert.poly)))
        relation = (
            f"({self.sc.text(p)} = 0 := (by have h := pevC_root θp θ hθ; "
            "simp only [pevC, θp] at h; push_cast at h; linear_combination h))"
        )

        def inverse(e: sp.Expr) -> sp.Expr:
            inv = numfield.inverse(cert, e.xreplace({theta: numfield.T, II: sp.I}))
            return sp.expand(inv.xreplace({numfield.T: theta, sp.I: II}))

        self.sc.alg = Field(theta, p, relation, forms, inverse)
        self.alg_cert = cert

    def field_tables(self) -> list[str]:
        """θ's polynomial, interval and the proof that the interval holds exactly one root."""
        cert = self.alg_cert
        assert cert is not None
        poly = ", ".join(str(c) for c in cert.poly)
        lo, hi = (self.sc.real_text(v) for v in (cert.lo, cert.hi))
        der = numfield.derivative(cert.poly)
        n = len(der) - 1
        width = cert.hi - cert.lo
        bern = numfield.bernstein_derivative(cert)
        weights = [b * sp.binomial(n, j) / width**n for j, b in enumerate(bern)]
        terms = [
            f"{self.sc.real_text(w)} * (x - {lo}) ^ {j} * ({hi} - x) ^ {n - j}"
            for j, w in enumerate(weights)
        ]
        proofs = [
            f"(mul_pos (mul_pos (by norm_num) (pow_pos ha {j})) (pow_pos hb {n - j}))"
            for j in range(n + 1)
        ]
        total = proofs[0]
        for pr in proofs[1:]:
            total = f"(add_pos {total} {pr})"
        return [
            f"/-- θ's polynomial, constant term first. -/\ndef θp : List ℤ := [{poly}]",
            f"/-- The interval holding θ. -/\nnoncomputable def θlo : ℝ := {lo}",
            f"/-- The interval holding θ. -/\nnoncomputable def θhi : ℝ := {hi}",
            (
                "/-- The interval holds exactly one root of θp. -/\n"
                "theorem θ_isolated : ∃! x : ℝ, θlo < x ∧ x < θhi ∧ pev θp x = 0 :=\n"
                "  root_unique θp _ _ (by norm_num [θlo, θhi]) (by norm_num [pev, θp, θlo])\n"
                "    (by norm_num [pev, θp, θhi]) (fun x h1 h2 => by\n"
                "      simp only [θlo, θhi] at h1 h2\n"
                f"      have ha : 0 < x - {lo} := by linarith\n"
                f"      have hb : 0 < {hi} - x := by linarith\n"
                f"      have key : pdv θp x = {' + '.join(terms)} := by\n"
                "        simp only [pdv, pev, θp]; push_cast; ring\n"
                f"      rw [key]\n      exact {total})"
            ),
        ]

    def register(self, d: Diagram) -> None:
        """Every dimension, phase and scalar symbol of ``d``."""
        for node in d.nodes.values():
            for port in (*node.inputs, *node.outputs):
                self.dim(port.dim)
            if node.phase is not None:
                self.phase(node.phase)
        self.scalar(d.scalar)

    def collect(self, t: object) -> None:
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(t, Theorem)
        self.register(t.lhs)
        self.register(t.rhs)
        if t.inference.kind == "induction" and str(t.inference.data.get("index")) in self.linked:
            return
        for p in t.inference.premises:
            self.collect(p)
        for key in ("peeled", "other_peeled", "own_k", "other_k", "replaced", "exposed"):
            d = t.inference.data.get(key)
            if isinstance(d, Diagram):
                self.register(d)
        step = t.inference.data.get("step")
        if isinstance(step, RewriteStep):
            self.scalar(step.scalar_introduced)

    def positive(self, params: Sequence[tuple[str, str]]) -> list[str]:
        """The ``(name, type)`` that the theorems assume positive, all but `from_zero`."""
        free = {self.sym.params[raw][0] for raw in self.from_zero & self.sym.params.keys()}
        return [n for n, ty in params if ty == "ℕ" and n not in self.own_tables | free]

    def set_range(self, *sides: Diagram) -> None:
        """Sets `from_zero`, `where` and `where_mults` for the pair ``sides``."""
        from archytaszx.semantics.check import _diagram_free_symbols
        from archytaszx.semantics.decide import counts_from_zero

        if not sides:
            return
        self.from_zero |= counts_from_zero(*sides)
        conditions = defined_conditions(*sides)
        seen = frozenset[str]().union(*map(_diagram_free_symbols, sides))
        read = {x for c in conditions for e in (c.base, c.exponent) if e for x in e.free_symbols}
        for x in sorted(read, key=str):
            raw = str(x.name)
            if raw in seen | self.sym.params.keys() | self.mults or x in (INDEX, INDEX2):
                continue
            if x.is_integer and x.is_nonnegative:
                self.from_zero.add(raw)
            if not x.is_integer or x.is_nonnegative:
                self.sym.name(x, "ℕ" if x.is_integer else "ℝ" if x.is_real else "ℂ")
        for c in conditions:
            if not c.free_symbols <= self.sym.params.keys() | self.mults:
                continue
            point = c.excluded
            if (
                point is not None
                and point[1] == 0
                and str(point[0]) not in self.mults
                and self.sym.kind_of(point[0], "ℕ") == "ℕ"
            ):
                self.nonzero_counts.add(str(point[0]))
                continue
            (self.where_mults if c.free_symbols & self.mults else self.where).append(c)
        self.from_zero -= self.nonzero_counts

    def condition(self, c: Defined) -> str:
        """The condition ``c`` as a Lean proposition."""
        before = len(self.sc.opaques)
        point = c.excluded
        if point is not None and self.sym.kind_of(point[0], "ℕ") in ("ℕ", "ℤ"):
            return Bound(str(point[0]), "≠", int(point[1])).text(self.sym.name(point[0], "ℕ"))
        try:
            rename = {}
            for x, _ in c.ranges:
                k = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
                self.sym.params.setdefault(str(k.name), ("k", "ℕ"))
                self.sc.nats.add(str(k.name))
                rename[x] = k
            if len(rename) > 1:
                raise NetUnsupported("a scalar undefined at pairs of indices")
            parts = []
            if c.base != 0:
                parts.append(f"{self.sc.text(self.sc.model(c.base.xreplace(rename)))} ≠ 0")
            if c.exponent is not None:
                up, down = (self.sc.nat_text(e) for e in signed_parts(c.exponent))
                parts.append(f"{down} ≤ {up}")
            out = " ∨ ".join(parts)
            for _, d in c.ranges:
                out = f"∀ k, 1 ≤ k → k < {self.sc.nat_text(d)} → {out}"
        except ScalarUnsupported as exc:
            raise NetUnsupported(str(exc)) from exc
        if len(self.sc.opaques) > before:
            raise NetUnsupported(f"the condition {c.text()} is outside the exact model")
        return out

    def given(self, name: str, c: Defined) -> Given | None:
        """The condition ``c`` as a hypothesis on a value, None beside an exponent."""
        k = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
        point = c.excluded
        if point is not None and self.sym.kind_of(point[0], "ℕ") in ("ℕ", "ℤ"):
            return Given(name, point[0] - point[1], point=point)
        if c.exponent is not None or len(c.ranges) > 1:
            return None
        base = self.sc.model(c.base.xreplace({x: k for x, _ in c.ranges}))
        return Given(name, base, c.ranges[0][1] if c.ranges else None)

    def where_hyps(self, conditions: Sequence[Defined], start: int = 0) -> tuple[str, str]:
        """The hypotheses ``h_def`` of ``conditions`` numbered from ``start``, and their names."""
        named = [
            Hypothesis(f"h_def{i}", self.condition(c), (c,))
            for i, c in enumerate(conditions, start)
        ]
        self.sc.given += [
            g for h, c in zip(named, conditions, strict=True) if (g := self.given(h.name, c))
        ]
        self.assumed += named
        return " ".join(h.printed() for h in named), " ".join(h.name for h in named)

    def range_mults(self) -> None:
        """The conditions on multiplicities as hypotheses, once these are bound."""
        hyps, names = self.where_hyps(self.where_mults, len(self.where))
        self.hyps, self.hyp_args = _join(self.hyps, hyps), _join(self.hyp_args, names)

    def no_range_mults(self) -> None:
        """Refuses a condition on a multiplicity."""
        if self.where_mults:
            raise NetUnsupported(f"the scalars are defined only where {self.where_mults[0].text()}")

    def table_mults(self) -> frozenset[str]:
        """The multiplicities that a dimension, phase or weight table names."""
        texts = [*self.table_defs, *self.dims, *self.phases, *self.weight_tab.values()]
        words = {w for t in texts for w in re.findall(r"[^\W\d][\w']*", t)}
        return frozenset(
            raw for raw in self.mults if raw in self.sym.params and self.sym.params[raw][0] in words
        )

    def param_items(self) -> list[tuple[str, str, str]]:
        """The ``(raw, name, type)`` of every parameter of the tables."""
        return [
            (raw, n, ty)
            for raw, (n, ty) in self.sym.params.items()
            if raw != "k_lean_index" and (raw not in self.mults or raw in self.mults_bound)
        ]

    def free_mults(self) -> list[tuple[str, str]]:
        """The ``(raw, name)`` of every multiplicity symbol that is no parameter of the tables."""
        return [
            (str(e), n)
            for n, e, b in zip(self.mult_names, self.mult_exprs, self.mult_bare, strict=True)
            if b and str(e) not in self.mults_bound
        ]

    def other_mults(self, own: Sequence[int]) -> list[int]:
        """The indices of :meth:`free_mults` outside ``own``."""
        free = {raw for raw, _ in self.free_mults()}
        return [j for j, e in enumerate(self.mult_exprs) if j not in own and str(e) in free]

    def bind_table_mults(self) -> None:
        """Makes each of :meth:`table_mults` a parameter of the tables, from 0 where every
        dimension stays nonzero there."""
        self.mults_bound = self.table_mults()
        for raw in self.mults_bound:
            at0 = [
                e.xreplace({x: sp.Integer(0) for x in e.free_symbols if str(x) == raw})
                for e in map(sp.sympify, self.dim_exprs)
            ]
            if all(e != 0 for e in at0):
                self.from_zero.add(raw)

    def set_params(self, *sides: Diagram) -> None:
        """The binders and hypotheses of every parameter: the counts of ``sides`` start at 0,
        and every scalar of ``sides`` is defined."""
        self.set_range(*sides)
        self.assumed = []
        where, where_args = self.where_hyps(self.where)
        params = [(n, ty) for _, n, ty in self.param_items()]
        nats = self.positive(params)
        low = [bound(f"h_{n}", n, raw, "<", 0) for raw, n, _ in self.param_items() if n in nats]
        self.assumed += low
        self.binders = " ".join(f"({n} : {ty})" for n, ty in params)
        self.args = " ".join(n for n, _ in params)
        self.hyps = " ".join(h.printed() for h in low)
        self.hyp_args = " ".join(h.name for h in low)
        self.hyps, self.hyp_args = _join(self.hyps, where), _join(self.hyp_args, where_args)
        if self.alg_cert is not None:
            self.hyps = _join(self.hyps, _THETA_HYPS)
            self.hyp_args = _join(self.hyp_args, "hθ hθlo hθhi")
        self.env = f"(E {self.args})" if params else "E"

    def render(self, theorem: object) -> str:
        from archytaszx.semantics.kernel import Theorem

        assert isinstance(theorem, Theorem)
        return self.source(theorem.assumptions)

    def parts(self) -> int:
        """The number of theorems that carry on a tree run."""
        return sum("sym_prunS " in d for d in self.decls)

    def listed_labs(self) -> dict[int, int]:
        """The label table's entries: in a long file of steps the needed ones, else all."""
        names = [
            x
            for t in (self.decls if len(self.labs) >= SHORT_LABS else ())
            for x in re.findall(r"^theorem (\S+)", t, re.MULTILINE)
        ]
        if (
            self.family
            or self.shadow_pairs
            or not any(x.startswith("step") for x in names)
            or not all(_STEP_THEOREMS.match(x) for x in names)
        ):
            return self.labs
        listed = short_labs(self.labs, self.end_labels)
        check_labs(self.labs, listed)
        return listed

    def source(
        self,
        assumptions: Sequence[object] = (),
        lead: str = "",
        imports: str = "import ArchytasZX",
        drain: bool = False,
    ) -> str:
        """The file: header with ``lead``, notes and ``imports``, tables and declarations;
        ``drain`` writes the declarations through a temporary file, emptying :attr:`decls`."""
        if self.table_mults() != self.mults_bound:
            raise NetUnsupported("a dimension, phase or weight holds the multiplicity of a box")
        if self.original is not None:
            self.decls.append(self.original_block())
            self.original = None
        params = [(n, ty) for _, n, ty in self.param_items()]
        binders = " ".join(f"({n} : {ty})" for n, ty in params)
        args = " ".join(n for n, _ in params)
        dims = "\n".join(f"  | {i} => {text}" for i, text in enumerate(self.dims))
        phases = "\n".join(f"  | {i} => {text}" for i, text in enumerate(self.phases))
        listed = self.listed_labs()
        lab_defs, labs = _split_list(
            "labs", "(ℕ × ℕ)", [f"({a}, {b})" for a, b in sorted(listed.items())]
        )
        rest = "" if len(listed) == len(self.labs) else f" {UNLISTED}"
        if self.zero_labs is not None:
            lab_defs, labs = [], f"DBridge.labs0 {self.zero_labs}"
        coef = f", coef := Ψ {args}".rstrip() if self.weight_tab else ""
        tables = [
            *self.table_defs,
            f"/-- Dimension values. -/\ndef Δ {binders} : ℕ → ℕ\n{dims}\n  | _ => 1",
            (
                f"/-- Phase vectors in turns. -/\nnoncomputable def Φ {binders} : ℕ → ℕ → ℝ\n"
                f"{phases}\n  | _ => fun _ => 0"
            ),
            *lab_defs,
            f"/-- Each label's dimension index.{rest} -/\ndef labs : List (ℕ × ℕ) := {labs}",
            f"/-- The environment. -/\nnoncomputable def E {binders} : Env := "
            f"{{ dimv := Δ {args}, phase := Φ {args}, labs := labs{coef} }}".replace("  ", " "),
        ]
        if self.weight_tab:
            weights = "\n".join(
                f"  | {i} => fun k => {t}" for i, t in sorted(self.weight_tab.items())
            )
            tables.insert(
                2,
                f"/-- Weight vectors. -/\nnoncomputable def Ψ {binders} : ℕ → ℕ → ℂ\n"
                f"{weights}\n  | _ => fun _ => 1",
            )
        delta = tables[0]
        if self.alg_cert is not None:
            tables = self.field_tables() + tables
        if self.family:
            nats = self.positive(params)
            hyps = " ".join(f"(h_{n} : 0 < {n})" for n in nats)
            tables.insert(
                tables.index(delta) + 1,
                (
                    f"/-- Every dimension value is positive. -/\n"
                    f"theorem Δpos {_join(binders, hyps)} :"
                    f" ∀ i, 0 < Δ {args} i := by\n  intro i\n  unfold Δ\n  split <;> "
                    f"first | omega | "
                    "positivity | (apply pow_pos; omega) | norm_num"
                ),
            )
            bund = ", ".join(f"({i}, {b}, {m})" for i, (b, m) in sorted(self.bund_of.items()))
            names = ", ".join(
                f"{k} = {self.mult_names[i]}"
                for k, i in sorted(self.mult_ix.items(), key=lambda kv: kv[1])
            )
            tables += [
                (
                    f"/-- Each bundle dimension index with its base index and multiplicity. -/\n"
                    f"def bundL : List (ℕ × ℕ × ℕ) := [{bund}]"
                ),
                (
                    f"/-- The family, its multiplicities in order: {names}. -/\n"
                    f"noncomputable def F {binders} : Fam := "
                    f"{{ dims := Δ {args}, bund := bundL, phase := Φ {args}, "
                    f"labs := labs{coef} }}"
                ).replace("  ", " "),
                f"/-- Every dimension value of the family is positive. -/\ntheorem Fpos "
                f"{_join(binders, hyps)} : ∀ i, 0 < (F {args}).dims i := fun i => Δpos "
                f"{_join(args, ' '.join('h_' + n for n in nats))} i".replace("(F )", "F"),
                (
                    "/-- The family's structure alone. -/\nnoncomputable def FC : Fam := "
                    "{ dims := fun _ => 1, bund := bundL, phase := fun _ _ => 0, labs := labs }"
                ),
                (
                    "/-- The family's structure along multiplicity `m`. -/\n"
                    "noncomputable def SpC (m : ℕ) : Spec := ⟨FC, m, ksOf []⟩"
                ),
            ]
        notes = [f"  assumes {a}" for a in assumptions]
        if self.alias:
            notes.append(
                "  dimensions assumed equal are one dimension here: "
                + ", ".join(f"{k} = {self.canon(v)}" for k, v in sorted(self.alias.items()))
            )
        if getattr(self, "constraints", None):
            notes.append(
                "  assumes the dimension constraints "
                + ", ".join(self.constraints)
                + " (hypotheses of the theorem)"
            )
        if self.alg_cert is not None and self.sc.alg is not None:
            notes.append(
                "  θ is the real root of θp between θlo and θhi (theorem θ_isolated); the "
                "hypotheses hθ, hθlo, hθhi state it"
            )
            for atom, form in self.sc.alg.forms.items():
                notes.append(f"  {self.sc.text(form)} stands for {atom}")
        for sym, expr in self.sc.opaques.values():
            notes.append(f"  {self.sym.name(sym, 'ℂ')} stands for the scalar {expr}")
        if self.unproved:
            notes.append("  unproved steps: " + ", ".join(self.unproved))
            if len(self.unproved) == 1 and not any("theorem step" in d for d in self.decls):
                notes.append("  Lean proves nothing here: the claim rests on that one step")
        if self.scalar_gap:
            notes.append(f"  the diagrams' own scalars are not compared: {self.scalar_gap}")
        header = [
            "/-",
            "  ArchytasZX proof export over the tensor-network semantics of the ArchytasZX Lean",
            "  library: every diagram is a Net, every rule step an instance of a lemma proved",
            "  there. `#print axioms` lists any step stated without proof.",
            *([lead] if lead else []),
            *notes,
            "-/",
            "",
            imports,
            "",
            "namespace ArchytasZX.Export",
            "",
            "open ArchytasZX",
            "",
            "set_option linter.unusedVariables false",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 2000000",
            "set_option linter.unusedTactic false",
            "set_option linter.unreachableTactic false",
            *(["set_option Elab.async false"] if self.parts() >= IN_TURN_PARTS else []),
            "",
            *_macros(
                self.unfold,
                f"exact Fam.env_dimv_pos _ _ _ ({self.fpos_lemmas or self.fpos()} _)"
                if self.family
                else "",
            ),
        ]
        if not drain:
            text = "\n\n".join([*tables, *self.decls])
            return self.handed("\n".join([*header, "", text, "", "end ArchytasZX.Export", ""]))
        decls, self.decls = self.decls, []
        decls.reverse()
        with tempfile.TemporaryFile("w+", encoding="utf-8", newline="") as fh:
            fh.write("\n".join([*header, "", "\n\n".join(tables)]))
            sep = "\n\n" if tables else ""
            while decls:
                fh.write(sep)
                fh.write(decls.pop())
                sep = "\n\n"
            fh.write("\n\nend ArchytasZX.Export\n")
            fh.seek(0)
            text = ""
            while chunk := fh.read(READ_CHUNK):
                text += chunk
            return self.handed(text)

    def handed(self, text: str) -> str:
        """``text`` with the hypotheses of the theorems when a scalar is undefined somewhere."""
        return (
            LeanText(text, self.assumed)
            if self.where or self.where_mults or self.nonzero_counts
            else text
        )


READ_CHUNK = 1 << 22
"""The characters read at a time from a drained source, appended in place."""
_THETA_HYPS = "(hθ : pev θp θ = 0) (hθlo : θlo < θ) (hθhi : θ < θhi)"
"""The hypotheses fixing θ."""


def _algebraic_atom(e: sp.Expr) -> bool:
    """Whether ``e`` is a closed algebraic number with a minimal polynomial."""
    if e.free_symbols:
        return False
    try:
        return all(numfield.algebraic(a) for a in numfield.atoms(e))
    except (NotAlgebraicError, numfield.NumberFieldError):
        return False


def _field_values(t: object) -> list[sp.Expr]:
    """Every scalar and spider coefficient of the diagrams of ``t`` and its premises, and every
    step's scalar."""
    out: list[sp.Expr] = []
    stack = [t]
    while stack:
        u = stack.pop()
        inf = u.inference  # type: ignore[attr-defined]
        stack.extend(inf.premises)
        ds = [u.lhs, u.rhs]  # type: ignore[attr-defined]
        ds += [d for d in inf.data.values() if isinstance(d, Diagram)]
        step = inf.data.get("step")
        if isinstance(step, RewriteStep):
            out.append(step.scalar_introduced.to_sympy())
        for d in ds:
            out.append(d.scalar.to_sympy())
            for node in d.nodes.values():
                pv = node.phase
                if pv is None or not pv.is_weighted:
                    continue
                if pv.dim.is_concrete:
                    out += [pv.coefficient(k).to_sympy() for k in range(1, pv.dim.to_int())]
                else:
                    out += [w.to_sympy() for w in pv.weights().values()]
    return out


def _norm_tail(ls: Sequence[int], cs: Sequence[Chain]) -> tuple[tuple[int, ...], list[Chain]]:
    """Python mirror of ``normTail``."""
    ps = list(zip(_tail(ls, cs), cs, strict=False))
    head = tuple(ls[: len(ls) - len(cs)])
    return (
        head + tuple(x for x, c in ps if not c) + tuple(x for x, c in ps if c),
        [c for _, c in ps if c],
    )


def _norm(n: LNode) -> LNode:
    """Python mirror of ``Node.norm``."""
    h = _head(n.kind)
    if h == "ZB":
        ins, cs = _norm_tail(n.ins, n.kind[1])
        return replace(n, kind=_zk(cs), ins=ins)
    if h == "XB":
        outs, co = _norm_tail(n.outs, n.kind[1])
        ins, ci = _norm_tail(n.ins, n.kind[2])
        return replace(n, kind=_xk(co, ci), outs=outs, ins=ins)
    if h == "WB":
        outs, cs = _norm_tail(n.outs, n.kind[1])
        return replace(n, kind=_wk(cs), outs=outs)
    return n


def _segments(n: LNode) -> list[tuple[tuple[int, ...], bool]]:
    """``n``'s legs in the groups the Lean ``nodeEquivB`` lets reorder (True) or not."""
    n = _norm(n)
    o, i = n.outs, n.ins
    k = n.kind
    h = _head(k)

    def groups(ls: Sequence[int], cs: Sequence[Chain]) -> list[tuple[tuple[int, ...], bool]]:
        tl = _tail(ls, cs)
        return [
            (tuple(x for x, c2 in zip(tl, cs, strict=True) if c2 == c), True)
            for c in sorted(set(cs))
        ]

    if h == "Bun":
        if k[2] == "Z":
            return [(o + i, True)]
        if k[2] == "X":
            return [(o, True), (i, True)]
        return [(o, False), (i, False)]
    if h in ("Z", "ZW"):
        return [(o + i, True)]
    if h in ("X", "XW"):
        return [(o, True), (i, True)]
    if h == "W":
        return [(o, True), (i, False)]
    if h == "ZB":
        cs = k[1]
        return [(o + i[: len(i) - len(cs)], True), *groups(i, cs)]
    if h == "XB":
        co, ci = k[1], k[2]
        return [
            (o[: len(o) - len(co)], True),
            *groups(o, co),
            (i[: len(i) - len(ci)], True),
            *groups(i, ci),
        ]
    if h == "WB":
        cs = k[1]
        return [(o[: len(o) - len(cs)], True), *groups(o, cs), (i, False)]
    return [(o, False), (i, False)]


MATCH_STEPS = 2000
"""The node pairs :func:`_match` aligns before it compares only nodes of one colour."""


def _colours(
    nets: Sequence[tuple[LNet, Callable[[int], int]]],
    signature: Callable[[LNode], tuple[object, ...]],
    fix_bnd: bool,
) -> list[list[int]]:
    """Per net a colour of each node, equal for nodes that a bijection of :func:`_match` can
    pair: signatures refined by the colours met along each leg until no class splits."""
    ids: dict[object, int] = {}

    def number(key: object) -> int:
        return ids.setdefault(key, len(ids))

    legs = [
        [
            [
                (x, (t, 0 if sym else k))
                for t, (seg, sym) in enumerate(_segments(n))
                for k, x in enumerate(seg)
            ]
            for n in net.nodes
        ]
        for net, _ in nets
    ]
    colours = [[number(signature(n)) for n in net.nodes] for net, _ in nets]
    classes = 0
    while classes != (classes := len({c for row in colours for c in row})):
        refined = []
        for (net, dims), row, ends in zip(nets, colours, legs, strict=True):
            bnd = set(net.bnd)
            met: dict[int, list[tuple[int, tuple[int, int]]]] = {}
            for c, node in zip(row, ends, strict=True):
                for x, place in node:
                    met.setdefault(x, []).append((c, place))
            seen = {
                x: number((x if fix_bnd and x in bnd else x in bnd, dims(x), tuple(sorted(at))))
                for x, at in met.items()
            }
            refined.append(
                [
                    number((c, tuple(sorted((place, seen[x]) for x, place in node))))
                    for c, node in zip(row, ends, strict=True)
                ]
            )
        colours = refined
    return colours


class _Steps(Exception):
    """:func:`_match` aligned :data:`MATCH_STEPS` pairs."""


def _match(
    a: LNet, b: LNet, dims_a: Callable[[int], int], dims_b: Callable[[int], int], fix_bnd: bool
) -> dict[int, int] | None:
    """A label bijection carrying ``a`` onto ``b`` node for node, boundary to boundary (each
    boundary label to itself when ``fix_bnd``), or None."""
    if len(a.nodes) != len(b.nodes) or len(a.bnd) != len(b.bnd) or len(a.summed) != len(b.summed):
        return None
    bnd_a, bnd_b = set(a.bnd), set(b.bnd)

    def sig(n: LNode) -> tuple[object, ...]:
        return (
            _canon(_norm(n).kind),
            n.dim,
            n.ph,
            tuple((len(seg), sym) for seg, sym in _segments(n)),
        )

    order = sorted(
        range(len(a.nodes)), key=lambda j: sum(1 for m in b.nodes if sig(m) == sig(a.nodes[j]))
    )
    used: set[int] = set()
    fwd: dict[int, int] = {}
    back: dict[int, int] = {}
    if fix_bnd:
        for x in a.bnd:
            fwd[x] = x
            back[x] = x

    def ok(x: int, y: int) -> bool:
        if x in fwd:
            return fwd[x] == y
        if y in back:
            return False
        return (x in bnd_a) == (y in bnd_b) and dims_a(x) == dims_b(y)

    def bind(pairs: list[tuple[int, int]]) -> list[int] | None:
        added: list[int] = []
        for x, y in pairs:
            if not ok(x, y):
                for z in added:
                    del back[fwd.pop(z)]
                return None
            if x not in fwd:
                fwd[x], back[y] = y, x
                added.append(x)
        return added

    def unbind(added: list[int]) -> None:
        for z in added:
            del back[fwd.pop(z)]

    def legs(xs: tuple[int, ...], ys: tuple[int, ...], sym: bool):  # type: ignore[no-untyped-def]
        if len(xs) != len(ys):
            return
        if not sym:
            added = bind(list(zip(xs, ys, strict=True)))
            if added is not None:
                yield
                unbind(added)
            return
        if not xs:
            yield
            return
        x, rest = xs[0], xs[1:]
        tried: set[int] = set()
        for j, y in enumerate(ys):
            if y in tried:
                continue
            tried.add(y)
            added = bind([(x, y)])
            if added is None:
                continue
            yield from legs(rest, ys[:j] + ys[j + 1 :], True)
            unbind(added)

    def node_align(n: LNode, m: LNode):  # type: ignore[no-untyped-def]
        segs_n, segs_m = _segments(n), _segments(m)
        if len(segs_n) != len(segs_m):
            return

        def go(t: int):  # type: ignore[no-untyped-def]
            if t == len(segs_n):
                yield
                return
            (xs, sym), (ys, _) = segs_n[t], segs_m[t]
            for _ in legs(xs, ys, sym):
                yield from go(t + 1)

        yield from go(0)

    steps = 0
    colours: list[list[int]] | None = None

    def search(t: int) -> bool:
        nonlocal steps
        if t == len(order):
            return True
        n = a.nodes[order[t]]
        for j, m in enumerate(b.nodes):
            if j in used or sig(m) != sig(n):
                continue
            if colours is not None and colours[0][order[t]] != colours[1][j]:
                continue
            steps += 1
            if colours is None and steps > MATCH_STEPS:
                raise _Steps
            used.add(j)
            for _added in node_align(n, m):
                if search(t + 1):
                    return True
            used.discard(j)
        return False

    try:
        found = search(0)
    except _Steps:
        colours = _colours(((a, dims_a), (b, dims_b)), sig, fix_bnd)
        if sorted(colours[0]) != sorted(colours[1]):
            return None
        used.clear()
        fwd.clear()
        back.clear()
        if fix_bnd:
            fwd.update((x, x) for x in a.bnd)
            back.update((x, x) for x in a.bnd)
        found = search(0)
    return dict(fwd) if found else None


def _iface(l_nodes: Sequence[LNode], i_l: Sequence[int]) -> tuple[int, ...]:
    """The region's labels that are not summed inside it, in order of appearance."""
    out: list[int] = []
    for n in l_nodes:
        for x in n.labels():
            if x not in i_l and x not in out:
                out.append(x)
    return tuple(out)


Chain = tuple[int, ...]


def _head(kind: Any) -> str:
    """A kind's constructor."""
    return kind if isinstance(kind, str) else kind[0]


def _klean(kind: Any) -> str:
    """A kind as a Lean term."""
    if isinstance(kind, str):
        return f".{kind}"

    def cs(x: Sequence[Chain]) -> str:
        return "[" + ", ".join(_list(c) for c in x) + "]"

    h = kind[0]
    if h == "ZP":
        return f".ZP {kind[1]} {kind[2]} ({kind[3]})"
    if h in ("ZB", "WB"):
        return f".{h} {cs(kind[1])}"
    if h == "XB":
        return f".XB {cs(kind[1])} {cs(kind[2])}"
    base = _klean(kind[2])
    return f".Bun {kind[1]} {base if isinstance(kind[2], str) else '(' + base + ')'}"


def _canon(kind: Any) -> Any:
    """A kind with its bundled chains in a fixed order."""
    if isinstance(kind, str):
        return kind
    h = kind[0]
    if h == "ZP":
        return kind
    if h in ("ZB", "WB"):
        return (h, tuple(sorted(kind[1])))
    if h == "XB":
        return (h, tuple(sorted(kind[1])), tuple(sorted(kind[2])))
    return (h, kind[1], _canon(kind[2]))


def _outcs(kind: Any, n: int) -> list[Chain]:
    """Python mirror of ``Kind.outCs``."""
    h = _head(kind)
    if h == "XB":
        return [()] * (n - len(kind[1])) + list(kind[1])
    if h == "WB":
        return [()] * (n - len(kind[1])) + list(kind[1])
    if h == "Bun":
        return [(kind[1],) + c for c in _outcs(kind[2], n)]
    return [()] * n


def _incs(kind: Any, n: int) -> list[Chain]:
    """Python mirror of ``Kind.inCs``."""
    h = _head(kind)
    if h == "ZB":
        return [()] * (n - len(kind[1])) + list(kind[1])
    if h == "XB":
        return [()] * (n - len(kind[2])) + list(kind[2])
    if h == "Bun":
        return [(kind[1],) + c for c in _incs(kind[2], n)]
    return [()] * n


def _kms(kind: Any) -> set[int]:
    """Python mirror of ``Kind.ms``."""
    h = _head(kind)
    if h in ("ZB", "WB"):
        return {x for c in kind[1] for x in c}
    if h == "XB":
        return {x for c in (*kind[1], *kind[2]) for x in c}
    if h == "Bun":
        return {kind[1]} | _kms(kind[2])
    return set()


def _copyable(kind: Any) -> bool:
    """Python mirror of ``copyKind``."""
    h = _head(kind)
    if h in ("B", "S", "ZP"):
        return False
    return _copyable(kind[2]) if h == "Bun" else True


def _zk(cs: Sequence[Chain]) -> Any:
    return ("ZB", tuple(cs)) if cs else "Z"


def _xk(co: Sequence[Chain], ci: Sequence[Chain]) -> Any:
    return ("XB", tuple(co), tuple(ci)) if co or ci else "X"


def _wk(cs: Sequence[Chain]) -> Any:
    return ("WB", tuple(cs)) if cs else "W"


def _tower(ms: Sequence[int]) -> Any:
    """Python mirror of ``Kind.tower``."""
    return "I" if not ms else ("Bun", ms[0], _tower(ms[1:]))


def _tower_ms(kind: Any) -> tuple[int, ...] | None:
    """The multiplicities of a tower of copied bare wires."""
    if kind == "I":
        return ()
    if _head(kind) == "Bun":
        rest = _tower_ms(kind[2])
        return None if rest is None else (kind[1],) + rest
    return None


def _peel(
    m: int, off: int, tl: Sequence[int], cs: Sequence[Chain]
) -> tuple[list[int], list[Chain]]:
    ps = [(b, c) for b, c in zip(tl, cs, strict=False) if c[:1] == (m,)]
    return [b + off for b, _ in ps], [c[1:] for _, c in ps]


def _tail(ls: Sequence[int], cs: Sequence[Chain]) -> tuple[int, ...]:
    return tuple(ls[len(ls) - len(cs) :])


def _split_node(n: LNode, m: int, off: int) -> list[LNode]:
    """Python mirror of ``Node.split``."""
    h = _head(n.kind)
    if h == "ZB":
        cs = n.kind[1]
        pl, pc = _peel(m, off, _tail(n.ins, cs), cs)
        return [replace(n, kind=("ZB", tuple(cs) + tuple(pc)), ins=n.ins + tuple(pl))]
    if h == "XB":
        co, ci = n.kind[1], n.kind[2]
        ol, oc = _peel(m, off, _tail(n.outs, co), co)
        il, ic = _peel(m, off, _tail(n.ins, ci), ci)
        return [
            replace(
                n,
                kind=("XB", tuple(co) + tuple(oc), tuple(ci) + tuple(ic)),
                outs=n.outs + tuple(ol),
                ins=n.ins + tuple(il),
            )
        ]
    if h == "WB":
        cs = n.kind[1]
        pl, pc = _peel(m, off, _tail(n.outs, cs), cs)
        return [replace(n, kind=("WB", tuple(cs) + tuple(pc)), outs=n.outs + tuple(pl))]
    if h == "Bun" and n.kind[1] == m:
        return [
            n,
            LNode(
                n.kind[2],
                tuple(x + off for x in n.outs),
                tuple(x + off for x in n.ins),
                n.dim,
                n.ph,
            ),
        ]
    return [n]


def _split_net(net: LNet, m: int, isb: Callable[[int], bool], off: int = H_OFFSET) -> LNet:
    """Python mirror of ``Net.split`` along ``m``."""
    nodes = [x for n in net.nodes for x in _split_node(n, m, off)]

    def expand(ls: Sequence[int]) -> tuple[int, ...]:
        return tuple(y for x in ls for y in ((x, x + off) if isb(x) else (x,)))

    return LNet(tuple(nodes), expand(net.summed), expand(net.bnd))


def _drop(m: int, ls: Sequence[int], cs: Sequence[Chain]) -> tuple[tuple[int, ...], list[Chain]]:
    ps = [(b, c) for b, c in zip(_tail(ls, cs), cs, strict=False) if c[:1] != (m,)]
    return tuple(ls[: len(ls) - len(cs)]) + tuple(b for b, _ in ps), [c for _, c in ps]


def _zero_net(net: LNet, m: int, isb: Callable[[int], bool]) -> LNet:
    """Python mirror of ``Net.zero`` along ``m``."""
    nodes: list[LNode] = []
    for n in net.nodes:
        h = _head(n.kind)
        if h == "ZB":
            ins, cs = _drop(m, n.ins, n.kind[1])
            nodes.append(replace(n, kind=_zk(cs), ins=ins))
        elif h == "XB":
            outs, co = _drop(m, n.outs, n.kind[1])
            ins, ci = _drop(m, n.ins, n.kind[2])
            nodes.append(replace(n, kind=_xk(co, ci), outs=outs, ins=ins))
        elif h == "WB":
            outs, cs = _drop(m, n.outs, n.kind[1])
            nodes.append(replace(n, kind=_wk(cs), outs=outs))
        elif not (h == "Bun" and n.kind[1] == m):
            nodes.append(n)
    return LNet(
        tuple(nodes),
        tuple(x for x in net.summed if not isb(x)),
        tuple(x for x in net.bnd if not isb(x)),
    )


def _rename_net(net: LNet, pairs: Sequence[tuple[int, int]]) -> LNet:
    """Python mirror of ``Net.rename``."""
    f = _ren(pairs)
    return LNet(
        tuple(n.rename(f) for n in net.nodes), tuple(map(f, net.summed)), tuple(map(f, net.bnd))
    )


def _bundle_node(n: LNode, tails: dict[tuple[str, int], Chain]) -> LNode:
    """``n`` with its bundled legs (side and index to chain) moved last in a fixed order."""
    if not tails:
        return n
    if n.kind in ("ZW", "XW"):
        raise NetUnsupported("a weighted spider with bundled legs")
    outs = [x for j, x in enumerate(n.outs) if ("o", j) not in tails]
    ins = [x for j, x in enumerate(n.ins) if ("i", j) not in tails]
    to = sorted(((c, j) for (side, j), c in tails.items() if side == "o"))
    ti = sorted(((c, j) for (side, j), c in tails.items() if side == "i"))
    if n.kind == "Z":
        both = sorted([(c, 0, j) for c, j in to] + [(c, 1, j) for c, j in ti])
        tl = [n.outs[j] if s == 0 else n.ins[j] for c, s, j in both]
        return replace(
            n,
            kind=("ZB", tuple(c for c, _, _ in both)),
            outs=tuple(outs),
            ins=tuple(ins) + tuple(tl),
        )
    if n.kind == "X":
        return replace(
            n,
            kind=("XB", tuple(c for c, _ in to), tuple(c for c, _ in ti)),
            outs=tuple(outs) + tuple(n.outs[j] for _, j in to),
            ins=tuple(ins) + tuple(n.ins[j] for _, j in ti),
        )
    if n.kind == "W" and not ti:
        return replace(
            n,
            kind=("WB", tuple(c for c, _ in to)),
            outs=tuple(outs) + tuple(n.outs[j] for _, j in to),
        )
    raise NetUnsupported(f"a bundled leg on a {n.kind} node")


def _equiv_b(n: LNode, m: LNode) -> bool:
    """Python mirror of the Lean ``nodeEquivB``."""
    if (_canon(_norm(n).kind), n.dim, n.ph) != (_canon(_norm(m).kind), m.dim, m.ph):
        return False
    sn, sm = _segments(n), _segments(m)
    if [len(x) for x, _ in sn] != [len(x) for x, _ in sm]:
        return False
    return all(
        sorted(x) == sorted(y) if sym else x == y for (x, sym), (y, _) in zip(sn, sm, strict=True)
    )


_FAMILY_UNFOLD = "F, Fam.env, bundL, List.lookup, ksOf, List.getD"


def _macros(unfold: str, pos_first: str = "") -> list[str]:
    """The export's tactics, unfolding the environment through ``unfold``."""
    pre = f"first | {pos_first} | " if pos_first else ""
    defs = [
        (
            "chk",
            "Decides a structural side condition.",
            f"first | decide +kernel | decide | (simp only [{unfold}]; decide)",
        ),
        (
            "pos",
            "A dimension is positive.",
            (
                f"{pre}(simp [{unfold}, Δ] <;> first | decide | omega | positivity | "
                "(apply Nat.mul_pos <;> omega) | (apply pow_pos; omega))"
            ),
        ),
        ("phz", "A phase vector is zero.", f"(intro k _; simp [{unfold}, Φ, ex_zero])"),
        (
            "nzt",
            "A product of nonzero scalars is nonzero.",
            (
                "repeat (first | exact one_ne_zero | apply mul_ne_zero | apply pow_ne_zero | "
                "apply inv_ne_zero | exact Complex.I_ne_zero | exact Complex.exp_ne_zero _ | "
                "(apply rt_ne; first | omega | norm_num | positivity | (apply pow_pos; omega)) | "
                "(apply om_ne_zero; first | omega | norm_num) | "
                "(apply Nat.cast_ne_zero.2; first | omega | positivity | norm_num) | norm_num)"
            ),
        ),
        (
            "phs",
            "A phase vector is the sum of two.",
            f"(intro k _; simp only [{unfold}, Φ]; rw [← ex_add]; apply ex_congr_int; "
            "(try split_ifs) <;> first "
            + " ".join(f"| (refine ⟨{z}, ?_⟩; push_cast; linarith)" for z in (0, -1, 1, -2, 2))
            + ")",
        ),
        (
            "zcz",
            "A coefficient vector is `[k = 0]`.",
            (
                f"(intro k hk; simp only [{unfold}, Δ] at hk; simp only [zc, {unfold}, Φ]; "
                "all_goals (try simp only [Ψ]); all_goals ((try split_ifs) <;> first | "
                "(exfalso; omega) | simp [ex_zero]))"
            ),
        ),
    ]
    out: list[str] = []
    for name, doc, body in defs:
        out += [
            "",
            "set_option hygiene false in",
            f"/-- {doc} -/",
            f'macro "{name}" : tactic => `(tactic| {body})',
        ]
    return out


def _port_dim(d: Diagram, ref: PortRef) -> Dim:
    node = d.nodes[ref.node_id]
    return node.legs(ref.direction)[ref.index].dim


def _wire_at(d: Diagram, ref: PortRef) -> Wire | None:
    for wire in d.wires:
        if ref in (wire.a, wire.b):
            return wire
    return None


def _match_labels(
    current: LNet, ids: Sequence[NodeId | None], b: Labelled
) -> list[tuple[int, int]]:
    """The renaming carrying ``current``'s summed labels onto ``b``'s, node by node."""
    mapping: dict[int, int] = {}
    target_index = {nid: i for i, nid in enumerate(b.order)}
    if len(ids) != len(b.order) or None in ids:
        raise NetUnsupported("the rewritten network has the wrong nodes")
    for nid, node in zip(ids, current.nodes, strict=True):
        if nid not in target_index:
            raise NetUnsupported(f"node {nid} is missing after the rewrite")
        target = b.net.nodes[target_index[nid]]
        if len(node.labels()) != len(target.labels()):
            raise NetUnsupported(f"node {nid} changed arity")
        for x, y in zip(node.labels(), target.labels(), strict=True):
            if mapping.setdefault(x, y) != y:
                raise NetUnsupported("inconsistent labels after the rewrite")
    bnd = set(current.bnd)
    for x, y in mapping.items():
        if (x in bnd or y in bnd) and x != y:
            raise NetUnsupported("a boundary label moves")
    inner_map = {x: y for x, y in mapping.items() if x not in bnd}
    if sorted(inner_map) != sorted(current.summed) or sorted(inner_map.values()) != sorted(
        b.net.summed
    ):
        raise NetUnsupported("the summed labels do not correspond")
    return _perm_to_bijection(inner_map)


def _iso_pairs(x: Diagram, y: Diagram, a: Labelled, b: Labelled) -> list[tuple[int, int]]:
    """The summed-label renaming from ``x``'s network to ``y``'s, through a graph isomorphism."""
    gx, gy = x.copy(), y.copy()
    gx.set_scalar(Scalar.one())
    gy.set_scalar(Scalar.one())
    gx.set_parameters({})
    gy.set_parameters({})
    nodes = isomorphism(gx, gy, symmetric_legs=True)
    if nodes is None:
        raise NetUnsupported("no node isomorphism")
    used: set[Wire] = set()
    mapping: dict[int, int] = {}
    symmetric = {"Z", "X"}

    def fits(ref: PortRef, target: PortRef) -> bool:
        if nodes[ref.node_id] != target.node_id:
            return False
        kind = x.nodes[ref.node_id].generator_type.name
        if ref.direction != target.direction and kind != "Z":
            return False
        return kind in symmetric or ref.index == target.index

    for wire in sorted(x.wires, key=lambda w: w.sort_key()):
        for other in sorted(y.wires, key=lambda w: w.sort_key()):
            if other in used:
                continue
            if (fits(wire.a, other.a) and fits(wire.b, other.b)) or (
                fits(wire.a, other.b) and fits(wire.b, other.a)
            ):
                used.add(other)
                mapping[a.port[wire.a]] = b.port[other.a]
                break
        else:
            raise NetUnsupported("no wire correspondence")
    if sorted(mapping) != sorted(a.net.summed):
        raise NetUnsupported("the summed labels do not correspond")
    return _perm_to_bijection(mapping)


@dataclass
class _Ctx:
    """What a rule hook sees of one step."""

    ex: _Export
    before: Diagram
    after: Diagram
    step: RewriteStep
    a: Labelled
    new_nodes: dict[NodeId, LNode]
    deltas: list[LNode]

    @property
    def match(self) -> Any:
        return self.step.match

    def node(self, nid: NodeId) -> LNode:
        return self.a.net.nodes[self.a.order.index(nid)]

    def wire(self, w: Wire) -> int:
        return self.a.port[w.a]

    @property
    def env(self) -> str:
        return self.ex.env

    def rt(self, dz: int) -> sp.Expr:
        """``√d`` for the dimension index ``dz``."""
        return Rt(self.ex.dim_exprs[dz])

    def copy_scalar(self, dz: int, n: int) -> tuple[sp.Expr, str, str]:
        """The copy scalar ``√d^{1-n}``, its Lean text, and the proof of ``k √d^n = √d``."""
        r = self.rt(dz)
        k = r if n == 0 else ONE if n == 1 else Inv(r) ** (n - 1)
        sc = self.ex.sc
        try:
            body = sc.prove(k * r**n, r)
        except ScalarUnsupported as exc:
            raise NetUnsupported(str(exc)) from exc
        proof = f"(show {sc.text(k)} * {sc.text(r)} ^ {n} = {sc.text(r)} from ({body}))"
        return k, _paren(sc.text(k)), proof


@dataclass
class _Spec:
    """A rule step's local equation: L's node ids, R's nodes, the lemma and its scalar."""

    l_ids: tuple[NodeId, ...]
    r: Sequence[tuple[NodeId | None, LNode]]
    lemma: str
    k: Any = field(default_factory=lambda: sp.Integer(1))
    i_l: tuple[int, ...] | None = None
    i_r: tuple[int, ...] | None = None
    l: tuple[LNode, ...] | None = None


_RuleBuilder = Callable[[_Ctx], _Spec]

_CHK = "(by chk)"


def _phaseless(c: _Ctx, n: LNode) -> str:
    if n.ph != 0:
        raise NetUnsupported("a phase where the rule needs none")
    return "(by phz)"


def _phase_sum(c: _Ctx, *nodes: LNode) -> str:
    """A proof of ``∀ k < E.dimv dz, ex (E.phase r k) = ex (E.phase a k) * ex (E.phase b k)`` for
    the nodes ``r``, ``a``, ``b``."""
    pvs = c.ex.coef_pvs
    known = all(n.ph == 0 or n.ph in pvs for n in nodes)
    if known and not linear_turns([pvs.get(n.ph) for n in nodes]):
        return _coefs(c, nodes, lambda q: q.product(""))
    return "(by phs)"


def _coefs(c: _Ctx, nodes: Sequence[LNode], proof: Callable[[Coefs], str]) -> str:
    """``proof`` of the coefficients of ``nodes`` at their symbolic dimension."""
    try:
        return proof(Coefs(c.ex, nodes[0].dim, nodes))
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc


def _positive() -> str:
    return "(by pos)"


def _chks(n: int) -> str:
    return " ".join([_CHK] * n)


def _need(cond: bool, what: str) -> None:
    if not cond:
        raise NetUnsupported(what)


def _fusion(c: _Ctx) -> _Spec:
    m = c.match
    _need(not c.deltas and len(c.new_nodes) == 1, "fusion leaves one merged node")
    na, nb = c.node(m.a_id), c.node(m.b_id)
    ((rid, r),) = c.new_nodes.items()
    w = c.wire(m.wire)
    _need(na.dim == nb.dim == r.dim, "fusion across dims")
    if any(_head(x.kind) in ("ZB", "XB") for x in (na, nb, r)):
        return _fusion_bundled(c, na, nb, rid, r, w)
    if "ZW" in (na.kind, nb.kind, r.kind):
        _need(all(x.kind in _ZC for x in (na, nb, r)), "fusion across kinds")
        lemma = (
            f"zcFusion {c.env} {_zc(na)} {_zc(nb)} {_zc(r)} {r.dim} {w} IFACE "
            f"(by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) "
            f"(by decide) {_CHK} {_coef_hyp(c, r, [na, nb])}"
        )
        return _Spec((m.a_id, m.b_id), [(rid, r)], lemma)
    if "XW" in (na.kind, nb.kind, r.kind):
        _need(all(x.kind in ("X", "XW") for x in (na, nb, r)), "fusion across kinds")
        first, second, order = (
            (na, nb, (m.a_id, m.b_id)) if w in na.outs else (nb, na, (m.b_id, m.a_id))
        )
        lemma = (
            f"xcFusion {c.env} {_zc(first)} {_zc(second)} {_zc(r)} {r.dim} {w} IFACE "
            f"(by decide) (by decide) (by decide) rfl rfl rfl {_positive()} {_chks(8)} "
            f"{_CHK} {_coef_hyp(c, r, [first, second], 'xc')}"
        )
        return _Spec(order, [(rid, r)], lemma)
    _need(na.kind == nb.kind == r.kind, "fusion across kinds")
    order = (m.a_id, m.b_id)
    if na.kind == "X":
        first, second = na, nb
        if w not in na.outs:
            order = (m.b_id, m.a_id)
            first, second = nb, na
        lemma = (
            f"fusionX {c.env} {first.ph} {second.ph} {r.ph} {r.dim} {w} {_list(first.outs)} "
            f"{_list(first.ins)} {_list(second.outs)} {_list(second.ins)} {_list(r.outs)} "
            f"{_list(r.ins)} IFACE {_positive()} {_chks(9)} {_phase_sum(c, r, first, second)}"
        )
    elif na.kind == "Z":
        lemma = (
            f"fusionZ {c.env} {na.ph} {nb.ph} {r.ph} {r.dim} {w} {_list(na.outs)} "
            f"{_list(na.ins)} {_list(nb.outs)} {_list(nb.ins)} {_list(r.outs)} {_list(r.ins)} "
            f"IFACE {_chks(4)} {_phase_sum(c, r, na, nb)}"
        )
    else:
        raise NetUnsupported(f"fusion of {na.kind}")
    return _Spec(order, [(rid, r)], lemma)


def _fusion_bundled(c: _Ctx, na: LNode, nb: LNode, rid: NodeId, r: LNode, w: int) -> _Spec:
    """Fusion of spiders some of whose legs bundle."""
    m = c.match
    ids = {id(na): m.a_id, id(nb): m.b_id}
    hr = _head(r.kind)

    def zparts(n: LNode) -> tuple[Sequence[Chain], tuple[int, ...], tuple[int, ...]]:
        cs = n.kind[1] if _head(n.kind) == "ZB" else ()
        return cs, n.ins[: len(n.ins) - len(cs)], _tail(n.ins, cs)

    if hr in ("Z", "ZB"):
        _need(
            _head(na.kind) in ("Z", "ZB") and _head(nb.kind) in ("Z", "ZB"), "fusion across kinds"
        )
        c1, i1, t1 = zparts(na)
        c2, i2, t2 = zparts(nb)
        _, i3, _ = zparts(r)
        rn = LNode(_zk(tuple(c1) + tuple(c2)), r.outs, i3 + t1 + t2, r.dim, r.ph)

        def fmtz(x: Any) -> str:
            return "[" + ", ".join(_list(y) for y in x) + "]"

        lemma = (
            f"fusionZG {c.env} {fmtz(c1)} {fmtz(c2)} {na.ph} {nb.ph} {r.ph} {r.dim} {w} "
            f"{_list(na.outs)} {_list(i1)} {_list(t1)} {_list(nb.outs)} {_list(i2)} {_list(t2)} "
            f"{_list(r.outs)} {_list(i3)} IFACE {_chks(9)} {_phase_sum(c, r, na, nb)}"
        )
        return _Spec((m.a_id, m.b_id), [(rid, r)], _as_r(lemma, [rn], [r]))
    _need(_head(na.kind) in ("X", "XB") and _head(nb.kind) in ("X", "XB"), "fusion across kinds")

    def xparts(
        n: LNode,
    ) -> tuple[
        Sequence[Chain],
        Sequence[Chain],
        tuple[int, ...],
        tuple[int, ...],
        tuple[int, ...],
        tuple[int, ...],
    ]:
        co, ci = (n.kind[1], n.kind[2]) if _head(n.kind) == "XB" else ((), ())
        return (
            co,
            ci,
            n.outs[: len(n.outs) - len(co)],
            _tail(n.outs, co),
            n.ins[: len(n.ins) - len(ci)],
            _tail(n.ins, ci),
        )

    pa, pb = xparts(na), xparts(nb)
    if w in pa[2]:
        first, second, f, g = na, nb, pa, pb
    else:
        first, second, f, g = nb, na, pb, pa
    _need(w in f[2] and w in g[4], "an X fusion along one output")
    pr = xparts(r)
    rn = LNode(
        _xk(tuple(f[0]) + tuple(g[0]), tuple(f[1]) + tuple(g[1])),
        pr[2] + f[3] + g[3],
        pr[4] + f[5] + g[5],
        r.dim,
        r.ph,
    )

    def fmtx(x: Any) -> str:
        return "[" + ", ".join(_list(y) for y in x) + "]"

    lemma = (
        f"fusionXG {c.env} {fmtx(f[0])} {fmtx(f[1])} {fmtx(g[0])} {fmtx(g[1])} "
        f"{first.ph} {second.ph} "
        f"{r.ph} {r.dim} {w} {_list(f[2])} {_list(f[3])} {_list(f[4])} {_list(f[5])} "
        f"{_list(g[2])} {_list(g[3])} {_list(g[4])} {_list(g[5])} {_list(pr[2])} {_list(pr[4])} "
        f"IFACE {_chks(4)} {_positive()} {_chks(10)} {_phase_sum(c, r, first, second)}"
    )
    return _Spec((ids[id(first)], ids[id(second)]), [(rid, r)], _as_r(lemma, [rn], [r]))


def _as_r(lemma: str, made: Sequence[LNode], want: Sequence[LNode]) -> str:
    """``lemma`` with its right side ``made`` restated as the equivalent nodes ``want``."""
    if list(made) == list(want):
        return lemma
    _need(all(_equiv_b(x, y) for x, y in zip(made, want, strict=True)), "rewritten nodes differ")
    return f"LocalEq.equivR ({lemma}) rfl (by decide)"


def _as_l(lemma: str, made: Sequence[LNode], want: Sequence[LNode]) -> str:
    """``lemma`` with its left side ``made`` restated as the equivalent nodes ``want``."""
    if list(made) == list(want):
        return lemma
    _need(all(_equiv_b(x, y) for x, y in zip(made, want, strict=True)), "matched nodes differ")
    return f"LocalEq.equivL ({lemma}) rfl (by decide)"


def _identity(c: _Ctx) -> _Spec:
    m = c.match
    _need(not c.new_nodes and len(c.deltas) == 1, "identity removal leaves one bare wire")
    n = c.node(m.node_id)
    delta = c.deltas[0]
    x, w = delta.outs[0], delta.ins[0]
    p, q = n.outs[0], n.ins[0]
    wire = replace(delta, dim=n.dim)
    if n.kind == "Z":
        lemma = f"identityZ {c.env} {n.ph} {n.dim} {p} {q} {w} {x} IFACE {_CHK} {_phaseless(c, n)}"
    elif n.kind == "X":
        lemma = (
            f"identityX {c.env} {n.ph} {n.dim} {p} {q} {w} {x} IFACE {_positive()} "
            f"{_chks(4)} {_phaseless(c, n)}"
        )
    else:
        raise NetUnsupported(f"identity removal of {n.kind}")
    return _Spec((m.node_id,), [(None, wire)], lemma)


def _s2(builder: _RuleBuilder) -> _RuleBuilder:
    """``builder``, or zPerm when the step leaves the phaseless Z spider standing for a bare
    boundary wire."""

    def hook(c: _Ctx) -> _Spec:
        if not c.new_nodes:
            return builder(c)
        nodes = dict(c.match.nodes)
        if "z" in nodes:
            _need(c.node(nodes["z"]).ph == 0, "a phase where the rule needs none")
            return _z_perm(c)
        n = c.node(nodes["p"])
        ((rid, r),) = c.new_nodes.items()
        _need(n.kind == "X" and r.kind == "Z" and len(n.outs) == len(n.ins) == 1, "S2 shape")
        _need(len(r.outs) == len(r.ins) == 1, "S2 shape")
        lemma = (
            f"identityXZ {c.env} {n.ph} {r.ph} {n.dim} {n.outs[0]} {n.ins[0]} {r.ins[0]} "
            f"{r.outs[0]} IFACE {_positive()} (by decide) (by decide) {_chks(2)} "
            f"{_phaseless(c, n)} {_phaseless(c, r)}"
        )
        return _Spec((nodes["p"],), [(rid, r)], lemma)

    return hook


def _cap(c: _Ctx) -> _Spec:
    m = c.match
    st, ef = c.node(m.state_id), c.node(m.effect_id)
    w = c.wire(m.wire)
    _need(st.outs == (w,) and not st.ins and ef.ins == (w,) and not ef.outs, "cap shape")
    name = "capSwapped" if m.swapped else "cap"
    _need((st.kind, ef.kind) == (("X", "Z") if m.swapped else ("Z", "X")), "cap colours")
    dz = st.dim
    lemma = (
        f"{name} {c.env} {st.ph} {ef.ph} {dz} {w} IFACE {_positive()} {_CHK} "
        f"{_phaseless(c, st)} {_phaseless(c, ef)}"
    )
    return _Spec((m.state_id, m.effect_id), [], lemma, c.rt(dz))


def _color(c: _Ctx) -> _Spec:
    m = c.match
    sp_, fo = c.node(m.spider_id), c.node(m.fourier_id)
    ((rid, r),) = c.new_nodes.items()
    w = c.wire(m.wire)
    dz = sp_.dim
    if m.is_state:
        _need(sp_.outs == (w,) and not sp_.ins and fo.ins == (w,), "colour change shape")
        x = fo.outs[0]
        name = "colorStateX" if m.swapped else "colorState"
    else:
        _need(sp_.ins == (w,) and not sp_.outs and fo.outs == (w,), "colour change shape")
        x = fo.ins[0]
        name = "colorEffectX" if m.swapped else "colorEffect"
    extra = f"{_chks(2)} " if m.swapped else ""
    lemma = (
        f"{name} {c.env} {sp_.ph} {r.ph} {dz} {w} {x} IFACE {_positive()} {_chks(2)} "
        f"{extra}{_phaseless(c, sp_)} {_phaseless(c, r)}"
    )
    return _Spec((m.spider_id, m.fourier_id), [(rid, r)], lemma)


def _state_copy(c: _Ctx) -> _Spec:
    m = c.match
    st, sp_ = c.node(m.state_id), c.node(m.spider_id)
    w = c.wire(m.wire)
    _need(st.outs == (w,) and not st.ins and sp_.ins == (w,), "state copy shape")
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    phs = {n.ph for _, n in rs}
    _need(len(phs) <= 1, "new states differ")
    cph = phs.pop() if phs else 0
    dz, n = st.dim, len(sp_.outs)
    k, kt, hk = c.copy_scalar(dz, n)
    name = "stateCopySwapped" if m.swapped else "stateCopy"
    lemma = (
        f"{name} {c.env} {st.ph} {sp_.ph} {cph} {dz} {w} {_list(sp_.outs)} IFACE {kt} "
        f"{_positive()} {_chks(3)} {_phaseless(c, st)} {_phaseless(c, sp_)} "
        f"(by phz) {hk}"
    )
    return _Spec((m.state_id, m.spider_id), rs, lemma, k)


def _triangle(c: _Ctx) -> _Spec:
    m = c.match
    first, second = c.node(m.first_id), c.node(m.second_id)
    _need(len(c.deltas) == 1 and not c.new_nodes, "triangle cancellation leaves one wire")
    w = c.wire(m.wire)
    _need(first.outs == (w,) and second.ins == (w,), "triangle shape")
    o, i = second.outs[0], first.ins[0]
    delta = replace(c.deltas[0], dim=first.dim)
    x, y = delta.outs[0], delta.ins[0]
    if (first.kind, second.kind) == ("T", "Ti"):
        name = "triangle"
    elif (first.kind, second.kind) == ("Ti", "T"):
        name = "triangle'"
    else:
        raise NetUnsupported("triangle pair kinds")
    lemma = f"{name} {c.env} {first.dim} {w} {o} {i} {x} {y} IFACE {_chks(6)}"
    return _Spec((m.first_id, m.second_id), [(None, delta)], lemma)


def _fourier4(c: _Ctx) -> _Spec:
    m = c.match
    ids = tuple(m.node_ids)
    fs = [c.node(nid) for nid in ids]
    ((rid, r),) = c.new_nodes.items()
    w1, w2, w3 = fs[0].outs[0], fs[1].outs[0], fs[2].outs[0]
    a_, b_ = fs[0].ins[0], fs[3].outs[0]
    _need(fs[1].ins == (w1,) and fs[2].ins == (w2,) and fs[3].ins == (w3,), "F chain shape")
    _need(r.outs == (b_,) and r.ins == (a_,), "F chain replacement")
    dz = fs[0].dim
    lemma = (
        f"fourier4 {c.env} {a_} {b_} {r.ph} {dz} {w1} {w2} {w3} IFACE {_positive()} "
        f"{_chks(14)} {_phaseless(c, r)}"
    )
    return _Spec(ids, [(rid, r)], lemma, ONE, (w1, w2, w3))


def _bialgebra(c: _Ctx) -> _Spec:
    m = c.match
    x, z = c.node(m.x_id), c.node(m.z_id)
    w = c.wire(m.wire)
    _need(x.outs == (w,) and len(x.ins) == 2 and z.ins == (w,) and len(z.outs) == 2, "shape")
    a_, b_ = x.ins
    cc, e = z.outs
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    z1, z2, x1, x2 = (n for _, n in rs)
    n00, n01 = z1.outs
    n10, n11 = z2.outs
    _need(z1.ins == (a_,) and z2.ins == (b_,), "bialgebra fan-out")
    _need(x1.outs == (cc,) and x1.ins == (n00, n10), "bialgebra fan-in")
    _need(x2.outs == (e,) and x2.ins == (n01, n11), "bialgebra fan-in")
    name = "bialgebraSwapped" if m.swapped else "bialgebra"
    dz = x.dim
    lemma = (
        f"{name} {c.env} {x.ph} {z.ph} {z1.ph} {z2.ph} {x1.ph} {x2.ph} {dz} {w} {a_} {b_} {cc} "
        f"{e} {n00} {n01} {n10} {n11} IFACE {_positive()} {_chks(5)} "
        + " ".join(_phaseless(c, n) for n in (x, z, z1, z2, x1, x2))
    )
    return _Spec(
        (m.x_id, m.z_id),
        rs,
        lemma,
        c.rt(dz),
        None,
        (n00, n01, n10, n11),
    )


def _hopf(c: _Ctx) -> _Spec:
    m = c.match
    up, lo = c.node(m.z_id), c.node(m.x_id)
    f1, f2 = (c.node(nid) for nid in m.fourier_ids)
    u, v1, v2, v3 = (c.wire(w) for w in m.wires)
    _need(f1.outs == (v2,) and f1.ins == (v1,) and f2.outs == (v3,) and f2.ins == (v2,), "F path")
    zn, xn = (lo, up) if m.swapped else (up, lo)
    _need(zn.kind in ("Z", "ZW") and xn.kind in ("X", "XW"), "Hopf pair shape")
    w = ("W" if zn.kind == "ZW" else "") + ("XW" if xn.kind == "XW" else "")
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    nu, nl = (n for _, n in rs)
    _need({n.kind for _, n in rs} == {up.kind, lo.kind}, "the Hopf pair's kinds")
    dz = up.dim
    x = NC(c.ex.dim_exprs[dz])
    k = Inv(x)
    sc = c.ex.sc
    try:
        body = sc.prove(k * x, ONE)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    hk = f"(show {sc.text(k)} * {sc.text(x)} = 1 from ({body}))"
    kt = _paren(sc.text(k))
    tail = f"{_positive()} {_chks(6)} {hk}"
    if not m.swapped:
        lemma = (
            f"hopf{w} {c.env} {up.ph} {lo.ph} {dz} {u} {v1} {v2} {v3} {_list(up.outs)} "
            f"{_list(up.ins)} {_list(lo.outs)} {_list(lo.ins)} {_list(nu.outs)} {_list(nu.ins)} "
            f"{_list(nl.outs)} {_list(nl.ins)} IFACE {kt} {tail}"
        )
    else:
        lemma = (
            f"hopfSwapped{w} {c.env} {up.ph} {lo.ph} {dz} {u} {v1} {v2} {v3} {_list(up.outs)} "
            f"{_list(up.ins)} {_list(lo.outs)} {_list(lo.ins)} {_list(nu.outs)} "
            f"{_list(nu.ins)} {_list(nl.outs)} {_list(nl.ins)} IFACE {kt} {tail}"
        )
    ids = (m.z_id, m.x_id, *m.fourier_ids)
    return _Spec(ids, rs, lemma, k, (u, v1, v2, v3))


def _dims_mul(c: _Ctx) -> str:
    return f"(by simp only [{c.ex.unfold}, Δ] <;> first | rfl | norm_num | ring)"


def _w_fusion(c: _Ctx) -> _Spec:
    m = c.match
    first, second = c.node(m.first_id), c.node(m.second_id)
    ((rid, r),) = c.new_nodes.items()
    w = c.wire(m.wire)
    _need(len(first.ins) == 1 and second.ins == (w,) and r.ins == first.ins, "W fusion shape")
    dz = first.dim
    lemma = (
        f"wFusion {c.env} {dz} {w} {first.ins[0]} {_list(first.outs)} {_list(second.outs)} "
        f"{_list(r.outs)} IFACE {_chks(6)} {_positive()} {_CHK}"
    )
    return _Spec((m.first_id, m.second_id), [(rid, r)], lemma)


def _w_identity(c: _Ctx) -> _Spec:
    m = c.match
    n = c.node(m.node_id)
    _need(n.kind == "W" and len(c.deltas) == 1 and not c.new_nodes, "W identity shape")
    delta = replace(c.deltas[0], dim=n.dim)
    x, w = delta.outs[0], delta.ins[0]
    lemma = f"wIdentity {c.env} {n.dim} {n.outs[0]} {n.ins[0]} {w} {x} IFACE {_chks(4)}"
    return _Spec((m.node_id,), [(None, delta)], lemma)


def _fed_state(c: _Ctx) -> _Spec:
    m = c.match
    st, tg = c.node(m.state_id), c.node(m.target_id)
    w = c.wire(m.wire)
    _need(st.kind == "X" and st.outs == (w,) and not st.ins and tg.ins == (w,), "fed state shape")
    dz = st.dim
    if tg.kind == "W":
        rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
        phs = {n.ph for _, n in rs}
        _need(len(phs) <= 1, "new states differ")
        cph = phs.pop() if phs else 0
        n = len(tg.outs)
        k, kt, hk = c.copy_scalar(dz, n)
        lemma = (
            f"wZeroCopy {c.env} {st.ph} {cph} {dz} {w} {_list(tg.outs)} IFACE {kt} "
            f"{_positive()} {_chks(3)} {_phaseless(c, st)} "
            f"(by phz) {hk}"
        )
        return _Spec((m.state_id, m.target_id), rs, lemma, k)
    _need(tg.kind in ("T", "Ti") and len(tg.outs) == 1, "fed triangle shape")
    o = tg.outs[0]
    name = "triZeroState" if tg.kind == "T" else "triInvZeroState"
    r = LNode("X", (o,), (), dz, st.ph)
    lemma = (
        f"{name} {c.env} {st.ph} {dz} {w} {o} IFACE {_positive()} {_chks(3)} {_phaseless(c, st)}"
    )
    return _Spec((m.state_id, m.target_id), [(m.state_id, r)], lemma)


def _tri_effect(c: _Ctx) -> _Spec:
    m = c.match
    tr, ef = c.node(m.triangle_id), c.node(m.effect_id)
    ((rid, r),) = c.new_nodes.items()
    w = c.wire(m.wire)
    _need(tr.kind == "T" and tr.outs == (w,) and ef.ins == (w,) and not ef.outs, "shape")
    dz = tr.dim
    lemma = (
        f"triZeroEffect {c.env} {ef.ph} {r.ph} {dz} {w} {tr.ins[0]} IFACE {_positive()} "
        f"{_chks(3)} {_phaseless(c, ef)} {_phaseless(c, r)}"
    )
    return _Spec((m.triangle_id, m.effect_id), [(rid, r)], lemma, c.rt(dz))


def _w_effect(c: _Ctx) -> _Spec:
    m = c.match
    wn, ef = c.node(m.w_id), c.node(m.effect_id)
    w = c.wire(m.wire)
    _need(wn.kind == "W" and len(wn.ins) == 1 and ef.ins == (w,) and not ef.outs, "shape")
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    dz, i = wn.dim, wn.ins[0]
    if m.zero:
        ((_, r),) = rs
        lemma = (
            f"wZeroEffect {c.env} {ef.ph} {dz} {w} {i} {_list(wn.outs)} {_list(r.outs)} IFACE "
            f"{_positive()} {_chks(6)} {_phaseless(c, ef)}"
        )
        return _Spec((m.w_id, m.effect_id), rs, lemma, c.rt(dz))
    (_, tri), (_, rest) = rs
    v = tri.outs[0]
    _need(tri.ins == (i,) and rest.ins == (v,), "W into Z effect replacement")
    lemma = (
        f"wZEffect {c.env} {ef.ph} {dz} {w} {i} {v} {_list(wn.outs)} {_list(rest.outs)} IFACE "
        f"{_positive()} {_chks(10)} {_phaseless(c, ef)}"
    )
    return _Spec((m.w_id, m.effect_id), rs, lemma, ONE, None, (v,))


def _w_effect_converse(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    tri, w2 = c.node(nodes["t"]), c.node(nodes["w"])
    _need(tri.kind == "T" and w2.kind == "W" and w2.ins == tri.outs, "converse shape")
    (i,), (v,) = tri.ins, tri.outs
    ws = [(nid, n) for nid, n in c.new_nodes.items() if n.kind == "W"]
    es = [(nid, n) for nid, n in c.new_nodes.items() if n.kind == "Z"]
    _need(len(ws) == len(es) == 1 and len(c.new_nodes) == 2, "converse right nodes")
    ((wid, wn),), ((eid, ef),) = ws, es
    _need(wn.ins == (i,) and not ef.outs and len(ef.ins) == 1, "converse right shape")
    (w,) = ef.ins
    lemma = (
        f"LocalEq.symm' (wZEffect {c.env} {ef.ph} {wn.dim} {w} {i} {v} {_list(wn.outs)} "
        f"{_list(w2.outs)} IFACE {_positive()} {_chks(10)} {_phaseless(c, ef)})"
    )
    return _Spec((nodes["t"], nodes["w"]), [(wid, wn), (eid, ef)], lemma, ONE, (v,), (w,))


def _conn_states(c: _Ctx) -> _Spec:
    m = c.match
    cn = c.node(m.connective_id)
    ends = [c.node(nid) for nid in m.end_ids]
    ((rid, r),) = c.new_nodes.items()
    if m.effects:
        _need(cn.kind == "S" and len(cn.outs) == 2, "connective effects shape")
        a_, b_ = cn.outs
        k = cn.ins[0]
        side = "ins"
    else:
        _need(cn.kind == "B" and len(cn.ins) == 2, "connective states shape")
        a_, b_ = cn.ins
        k = cn.outs[0]
        side = "outs"
    pairs = {getattr(n, side)[0]: (nid, n) for nid, n in zip(m.end_ids, ends, strict=True)}
    _need(set(pairs) == {a_, b_}, "connective ends")
    (ia, na), (ib, nb) = pairs[a_], pairs[b_]
    name = {
        (False, False): "connStates",
        (True, False): "connEffects",
        (False, True): "connStatesX",
        (True, True): "connEffectsX",
    }[(m.effects, m.swapped)]
    ds, dt = cn.dim, cn.ph
    dk = r.dim
    lemma = (
        f"{name} {c.env} {ds} {dt} {dk} {na.ph} {nb.ph} {r.ph} {a_} {b_} {k} IFACE "
        f"{_positive()} {_positive()} {_dims_mul(c)} {_chks(6)} "
        f"{_phaseless(c, na)} {_phaseless(c, nb)} {_phaseless(c, r)}"
    )
    return _Spec((m.connective_id, ia, ib), [(rid, r)], lemma, ONE, (a_, b_))


def _conn_inverse(c: _Ctx) -> _Spec:
    m = c.match
    first, second = c.node(m.first_id), c.node(m.second_id)
    ds, dt = first.dim, first.ph
    if not m.bind_first:
        _need(first.kind == "S" and second.kind == "B" and first.outs == second.ins, "shape")
        _need(len(c.deltas) == 1, "one identity wire")
        a_, b_ = first.outs
        k1, k2 = first.ins[0], second.outs[0]
        delta = c.deltas[0]
        dk = c.ex.labs[k1]
        delta = replace(delta, dim=dk)
        lemma = (
            f"connInverse {c.env} {ds} {dt} {dk} {a_} {b_} {k1} {k2} {delta.outs[0]} "
            f"{delta.ins[0]} IFACE {_positive()} {_dims_mul(c)} {_chks(6)}"
        )
        return _Spec((m.first_id, m.second_id), [(None, delta)], lemma, ONE, (a_, b_))
    _need(first.kind == "B" and second.kind == "S" and first.outs == second.ins, "shape")
    _need(len(c.deltas) == 2, "two identity wires")
    k = first.outs[0]
    a1, b1 = first.ins
    a2, b2 = second.outs
    da = [d for d in c.deltas if {d.outs[0], d.ins[0]} == {a1, a2}]
    db = [d for d in c.deltas if {d.outs[0], d.ins[0]} == {b1, b2}]
    _need(len(da) == 1 and len(db) == 1, "identity wires")
    d1, d2 = replace(da[0], dim=ds), replace(db[0], dim=dt)
    dk = c.ex.labs[k]
    lemma = (
        f"connInverseBind {c.env} {ds} {dt} {dk} {k} {a1} {b1} {a2} {b2} {d1.outs[0]} "
        f"{d1.ins[0]} {d2.outs[0]} {d2.ins[0]} IFACE {_dims_mul(c)} {_chks(8)}"
    )
    return _Spec((m.first_id, m.second_id), [(None, d1), (None, d2)], lemma, ONE, (k,))


def _wz(c: _Ctx) -> _Spec:
    m = c.match
    z, wn = c.node(m.z_id), c.node(m.w_id)
    w = c.wire(m.wire)
    _need(z.kind == "Z" and z.outs == (w,) and wn.kind == "W" and wn.ins == (w,), "shape")
    zi, wo = z.ins, wn.outs
    _need(len(zi) >= 1, "a Z with no inputs")
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    ws, zs = [n for _, n in rs[: len(zi)]], [n for _, n in rs[len(zi) :]]
    _need(len(zs) == len(wo), "one Z per W output")
    rows = [n.outs for n in ws]
    cols = [n.ins for n in zs]
    _need(all(n.ins == (i,) for n, i in zip(ws, zi, strict=True)), "W inputs")
    _need(all(n.outs == (o,) for n, o in zip(zs, wo, strict=True)), "Z outputs")
    qs = {n.ph for n in zs}
    _need(len(qs) == 1, "Z phases differ")
    q = qs.pop()
    pin = [(e, wo[b]) for row in rows for b, e in enumerate(row)]
    flat = [e for row in rows for e in row]
    dz = z.dim

    def lists(xs: Sequence[Sequence[int]]) -> str:
        return "[" + ", ".join(_list(x) for x in xs) + "]"

    lemma = (
        f"wzBialgebra {c.env} {z.ph} {q} {dz} {w} {_list(zi)} {_list(wo)} IFACE {lists(rows)} "
        f"{lists(cols)} {_pairs(pin)} {_positive()} {_chks(14)} {_phaseless(c, z)} "
        f"{_phaseless(c, zs[0])}"
    )
    return _Spec((m.z_id, m.w_id), rs, lemma, ONE, None, tuple(flat))


def _wz_converse(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    wkeys = sorted((k for k in nodes if k.startswith("w")), key=lambda k: int(k[1:]))
    zkeys = sorted((k for k in nodes if k.startswith("z")), key=lambda k: int(k[1:]))
    ws, zs = [c.node(nodes[k]) for k in wkeys], [c.node(nodes[k]) for k in zkeys]
    _need(all(n.kind == "W" and len(n.ins) == 1 for n in ws), "converse W nodes")
    _need(all(n.kind == "Z" and len(n.outs) == 1 for n in zs), "converse Z nodes")
    zi = [n.ins[0] for n in ws]
    wo = [n.outs[0] for n in zs]
    rows = [n.outs for n in ws]
    cols = [n.ins for n in zs]
    nz = [(nid, n) for nid, n in c.new_nodes.items() if n.kind == "Z"]
    nw = [(nid, n) for nid, n in c.new_nodes.items() if n.kind == "W"]
    _need(len(nz) == len(nw) == 1 and len(c.new_nodes) == 2, "converse right nodes")
    ((zid, z),), ((wid, wn),) = nz, nw
    _need(z.ins == tuple(zi) and len(z.outs) == 1 and wn.ins == z.outs, "converse Z wiring")
    _need(wn.outs == tuple(wo), "converse W wiring")
    (w,) = z.outs
    qs = {n.ph for n in zs}
    _need(len(qs) <= 1, "Z phases differ")
    q = qs.pop() if qs else z.ph
    pin = [(e, wo[b]) for row in rows for b, e in enumerate(row)]
    flat = [e for row in rows for e in row]

    def lists(xs: Sequence[Sequence[int]]) -> str:
        return "[" + ", ".join(_list(x) for x in xs) + "]"

    lemma = (
        f"LocalEq.symm' (wzBialgebra {c.env} {z.ph} {q} {z.dim} {w} {_list(zi)} {_list(wo)} "
        f"IFACE {lists(rows)} {lists(cols)} {_pairs(pin)} {_positive()} {_chks(14)} "
        f"{_phaseless(c, z)} {_phaseless(c, zs[0] if zs else z)})"
    )
    return _Spec(
        tuple(nodes[k] for k in (*wkeys, *zkeys)),
        [(zid, z), (wid, wn)],
        lemma,
        ONE,
        tuple(flat),
        (w,),
    )


def _unfuse(c: _Ctx) -> _Spec:
    m = c.match
    n = c.node(m.node_id)
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    (main_id, main), (side_id, side) = rs
    b = c.a.port[m.boxed]
    dz = n.dim
    h = _head(n.kind)

    def cs(x: Any) -> str:
        return "[" + ", ".join(_list(y) for y in x) + "]"

    def move_last(
        ls: tuple[int, ...], chains: Sequence[Chain]
    ) -> tuple[tuple[int, ...], tuple[int, ...], list[Chain], Chain]:
        hd = ls[: len(ls) - len(chains)]
        tl = list(zip(_tail(ls, chains), chains, strict=True))
        j = next(j for j, (x, _) in enumerate(tl) if x == b)
        (_bb, cb) = tl.pop(j)
        return hd, tuple(x for x, _ in tl), [c2 for _, c2 in tl], cb

    if h == "ZB":
        _need(b in _tail(n.ins, n.kind[1]), "unfusion of an unbundled leg")
        hd, tl, rest, cb = move_last(n.ins, n.kind[1])
        legs = side.outs + side.ins
        _need(
            _head(side.kind) == "ZB" and len(legs) == 2 and b in _tail(side.ins, side.kind[1]),
            "unfusion side spider",
        )
        y = next(x for x in legs if x != b)
        lhs = LNode(("ZB", tuple(rest) + (cb,)), n.outs, hd + tl + (b,), dz, n.ph)
        mh = main.ins[: len(main.ins) - len(rest)] if _head(main.kind) == "ZB" else main.ins
        rmain = LNode(_zk(rest), main.outs, tuple(mh) + tl, dz, main.ph)
        rside = LNode(("ZB", (cb,)), (), (y, b), dz, side.ph)
        lemma = (
            f"unfuseZB {c.env} {cs(rest)} {_list(cb)} {n.ph} {side.ph} {dz} {y} {b} "
            f"{_list(n.outs)} {_list(hd)} {_list(tl)} {_list(main.outs)} {_list(mh)} IFACE "
            f"{_chks(4)} {_phaseless(c, side)}"
        )
    elif h == "XB" and b in _tail(n.outs, n.kind[1]):
        hd, tl, rest, cb = move_last(n.outs, n.kind[1])
        ci = n.kind[2]
        _need(side.outs == (b,) and len(side.ins) == 1, "unfusion side")
        y = side.ins[0]
        lhs = LNode(("XB", tuple(rest) + (cb,), ci), hd + tl + (b,), n.ins, dz, n.ph)
        mo = main.outs[: len(main.outs) - len(rest)] if _head(main.kind) == "XB" else main.outs
        rmain = LNode(_xk(rest, ci), tuple(mo) + tl, n.ins, dz, main.ph)
        rside = LNode(("XB", (cb,), ()), (b,), (y,), dz, side.ph)
        lemma = (
            f"unfuseXB {c.env} {cs(rest)} {cs(ci)} {_list(cb)} {n.ph} {side.ph} {dz} {y} {b} "
            f"{_list(hd)} {_list(tl)} {_list(n.ins)} {_list(mo)} IFACE {_chks(1)} "
            f"{_positive()} {_chks(3)} {_phaseless(c, side)}"
        )
    elif h == "XB" and b in _tail(n.ins, n.kind[2]):
        co = n.kind[1]
        hd, tl, rest, cb = move_last(n.ins, n.kind[2])
        _need(side.ins == (b,) and len(side.outs) == 1, "unfusion side")
        y = side.outs[0]
        lhs = LNode(("XB", co, tuple(rest) + (cb,)), n.outs, hd + tl + (b,), dz, n.ph)
        mi = main.ins[: len(main.ins) - len(rest)] if _head(main.kind) == "XB" else main.ins
        rmain = LNode(_xk(co, rest), n.outs, tuple(mi) + tl, dz, main.ph)
        rside = LNode(("XB", (), (cb,)), (y,), (b,), dz, side.ph)
        lemma = (
            f"unfuseXBi {c.env} {cs(co)} {cs(rest)} {_list(cb)} {n.ph} {side.ph} {dz} {y} {b} "
            f"{_list(n.outs)} {_list(hd)} {_list(tl)} {_list(mi)} IFACE {_chks(1)} "
            f"{_positive()} {_chks(3)} {_phaseless(c, side)}"
        )
    else:
        raise NetUnsupported(f"unfusion of a {h} node")
    _need(main.ph == n.ph and _head(main.kind) in ("Z", "X", "ZB", "XB"), "unfusion main spider")
    lemma = _as_l(_as_r(lemma, [rmain, rside], [main, side]), [lhs], [n])
    return _Spec((m.node_id,), [(main_id, main), (side_id, side)], lemma, ONE, (), (y,))


def _w_perm(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    n = c.node(nodes["w"])
    ((rid, r),) = c.new_nodes.items()
    _need(n.kind == "W" and r.kind == "W" and r.ins == n.ins and len(n.ins) == 1, "W shape")
    _need(sorted(n.outs) == sorted(r.outs), "W outputs permuted")
    lemma = (
        f"wPerm {c.env} {n.ph} {r.ph} {n.dim} {n.ins[0]} {_list(n.outs)} {_list(r.outs)} IFACE "
        "(by decide)"
    )
    return _Spec((nodes["w"],), [(rid, r)], lemma)


_ZC = ("Z", "ZW")


def _zc(n: LNode) -> str:
    """A node literal as one Lean argument."""
    return f"({n.lean()} : Node)"


def _zc_terms(c: _Ctx, n: LNode, k: int) -> tuple[sp.Expr, str]:
    """The model of ``n``'s coefficient at ``k`` and the rewrite of its phase to that model."""
    if n.kind in ("ZW", "XW"):
        body = c.ex.weight_tab[n.ph]
        return (ONE if k == 0 else c.ex.coef_models[body][k]), ""
    entries, rule = c.ex.phase_specs[n.ph]
    _need(rule is None, "phases written entry by entry")
    turns = exact(entries.get(k, sp.Integer(0))) if k else sp.Integer(0)
    _need(bool(turns.is_Rational), "a rational phase")
    m, z = int(turns.q), int(sp.floor(turns))
    p = int(turns.p) - z * m
    rw = (
        f"rw [show ex ({c.env}.phase {n.ph} {k}) = om {m} ^ {p} from ex_of {m} {p} ({z}) "
        f"(by norm_num) (by norm_num [{c.ex.unfold}, Φ])]"
    )
    return Om(m) ** p, rw


def _coef_rewrites(c: _Ctx, nodes: Sequence[LNode], ks: Sequence[int]) -> list[str]:
    """The phase rewrites of ``nodes`` at the indices ``ks``, each once."""
    return _pair_rewrites(c, [(n, k) for k in ks for n in nodes])


def _pair_rewrites(c: _Ctx, pairs: Sequence[tuple[LNode, int]]) -> list[str]:
    """The phase rewrites of each node at its index, each once."""
    out: list[str] = []
    for n, k in pairs:
        rw = _zc_terms(c, n, k)[1]
        if rw and rw not in out:
            out.append(rw)
    if any(n.kind == "ZW" for n, _ in pairs):
        out.append(f"norm_num only [{c.ex.unfold}, Ψ, ite_true, ite_false]")
    return out


def _coef_case(c: _Ctx, lhs: sp.Expr, rhs: sp.Expr, rewrites: Sequence[str]) -> str:
    """Tactics proving one coefficient identity once ``zc`` is unfolded: ``rewrites``, every
    root of unity as a power of one, then ``linear_combination``."""
    steps = list(rewrites)
    orders = {int(a.args[0]) for a in (lhs - rhs).atoms(Om)}
    if orders:
        big = (
            int(sp.ilcm(*orders, 4))
            if (lhs - rhs).has(sp.Symbol("ii"))
            else int(sp.ilcm(*orders, 1))
        )
        subs: dict[sp.Expr, sp.Expr] = {}
        rws = []
        for m in sorted(orders):
            if m != big:
                subs[Om(m)] = Om(big) ** (big // m)
                rws.append(
                    f"show om {m} = om {big} ^ {big // m} from "
                    f"om_sub {big} {m} {big // m} (by norm_num) (by norm_num)"
                )
        if (lhs - rhs).has(sp.Symbol("ii")):
            subs[sp.Symbol("ii")] = Om(big) ** (big // 4)
            rws.append(
                f"show Complex.I = om {big} ^ {big // 4} from "
                f"I_sub {big} {big // 4} (by norm_num) (by norm_num)"
            )
        if rws:
            steps.append(f"simp only [{', '.join(rws)}]")
        lhs, rhs = lhs.xreplace(subs), rhs.xreplace(subs)
    try:
        proof = c.ex.sc.prove(lhs, rhs)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    steps.append(f"exact ({proof})")
    return "; ".join(f"all_goals {step}" for step in steps)


def _coef_hyp(c: _Ctx, left: LNode, right: Sequence[LNode], fn: str = "zc") -> str:
    """A proof of ``∀ k < E.dimv dz, fn E left k = ∏ fn E right k``."""
    d_expr = c.ex.dim_exprs[left.dim]
    if not d_expr.is_Integer:
        return _coefs(c, [left, *right], lambda q: q.product(fn))
    cases = []
    for k in range(int(d_expr)):
        lhs = _zc_terms(c, left, k)[0]
        rhs = sp.Mul(*(_zc_terms(c, r, k)[0] for r in right))
        rewrites = _coef_rewrites(c, [left, *right], [k])
        body = _coef_case(c, lhs, rhs, rewrites).replace("\n", "\n      ")
        cases.append(f"· simp only [{fn}]; {body}")
    lines = "\n    ".join(cases)
    return (
        f"(by\n    intro k hk\n    simp only [{c.ex.unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {lines})"
    )


def _coef_at(c: _Ctx, k: int, lhs: sp.Expr, rhs: sp.Expr, nodes: Sequence[LNode]) -> str:
    """Tactics proving one coefficient identity at the literal index ``k``."""
    body = _coef_case(c, lhs, rhs, _coef_rewrites(c, nodes, [k]))
    return f"simp only [zc]; {body}"


def _coef_zero(c: _Ctx, n: LNode) -> str:
    """A proof of ``zc E n 0 = 1``."""
    if n.kind == "Z":
        return f"(by simp [zc, {c.ex.unfold}, Φ, ex_zero])"
    if not c.ex.dim_exprs[n.dim].is_Integer:
        return f"(by simp [zc, {c.ex.unfold}, Φ, Ψ, ex_zero])"
    return f"(by {_coef_at(c, 0, _zc_terms(c, n, 0)[0], ONE, [n])})"


def _coef_eq(
    c: _Ctx, nodes: Sequence[LNode], right: Callable[[Callable[[int], sp.Expr]], sp.Expr]
) -> tuple[str, str]:
    """At a symbolic dimension, tactics for the coefficient of ``nodes[0]`` at 0 and a proof of
    ``∀ k < E.dimv dz, k ≠ 0 → c₀ k = right`` of the other nodes' models."""
    body = _coefs(c, nodes, lambda q: q.equation(right))
    psi = ", Ψ" if c.ex.weight_tab else ""
    return (
        f"simp [zc, {c.ex.unfold}, Φ{psi}, ex_zero]",
        f"(by\n    intro k hk hk0\n    {body})",
    )


def _zc_ad(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    w, na, nb = c.node(nodes["w"]), c.node(nodes["za"]), c.node(nodes["zb"])
    ((rid, r),) = c.new_nodes.items()
    _need(w.kind == "W" and len(w.outs) == 2 and len(w.ins) == 1, "W shape")
    x, y = w.outs
    (i,) = w.ins
    _need(na.labels() == (x,) and nb.labels() == (y,) and r.labels() == (i,), "effect shape")
    _need(all(n.kind in _ZC for n in (na, nb, r)), "spider effects")
    d_expr = c.ex.dim_exprs[w.dim]
    if not d_expr.is_Integer:
        h0, hc = _coef_eq(c, [r, na, nb], lambda v: v(1) + v(2))
        lemma = (
            f"zcAd {c.env} {w.dim} {x} {y} {i} {_zc(na)} {_zc(nb)} {_zc(r)} IFACE (by decide) "
            f"(by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) "
            f"{_CHK} {_CHK} {_CHK} (by {h0}) {hc}"
        )
        return _Spec((nodes["w"], nodes["za"], nodes["zb"]), [(rid, r)], lemma)
    nodes3 = [r, na, nb]

    def model(n: LNode, k: int) -> sp.Expr:
        return _zc_terms(c, n, k)[0]

    h0 = _coef_at(c, 0, model(r, 0), model(na, 0) * model(nb, 0), nodes3)
    cases = ["· exact absurd rfl hk0"]
    for k in range(1, int(d_expr)):
        rhs = model(na, k) * model(nb, 0) + model(na, 0) * model(nb, k)
        pairs = [(r, k), (na, k), (nb, k), (na, 0), (nb, 0)]
        body = _coef_case(c, model(r, k), rhs, _pair_rewrites(c, pairs))
        cases.append(f"· simp only [zc]; {body}")
    body = "\n    ".join(cases)
    hc = (
        f"(by\n    intro k hk hk0\n    simp only [{c.ex.unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {body})"
    )
    lemma = (
        f"zcAd {c.env} {w.dim} {x} {y} {i} {_zc(na)} {_zc(nb)} {_zc(r)} IFACE (by decide) "
        f"(by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) "
        f"{_CHK} {_CHK} {_CHK} (by {h0}) {hc}"
    )
    return _Spec((nodes["w"], nodes["za"], nodes["zb"]), [(rid, r)], lemma)


def _zc_k2(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    px, za = c.node(nodes["p"]), c.node(nodes["z"])
    _need(px.kind == "X" and za.kind in _ZC and len(c.new_nodes) == 2, "K2 shape")
    ((w,), (i,)) = px.outs, px.ins
    _need(za.ins == (w,) and len(za.outs) == 1, "K2 spider shape")
    (o,) = za.outs
    zs = [kv for kv in c.new_nodes.items() if kv[1].kind in _ZC]
    xs = [kv for kv in c.new_nodes.items() if kv[1].kind == "X"]
    _need(len(zs) == 1 and len(xs) == 1, "K2 right nodes")
    ((zid, nb),), ((pid, py),) = zs, xs
    _need(py.ph == px.ph, "K2 right shape")
    _need(nb.ins == (i,) and py.outs == (o,) and nb.outs == py.ins, "K2 right wiring")
    (w2,) = nb.outs
    d_expr = c.ex.dim_exprs[px.dim]
    _need(d_expr.is_Integer, "coefficients at a concrete dimension")
    d = int(d_expr)
    j = int(sp.Integer(dict(m.bindings)["j"])) % d
    k = c.ex.scalar(c.step.scalar_introduced)
    cases = []
    for q in range(d):
        r = (q + j) % d
        lhs = _zc_terms(c, za, q)[0]
        rhs = k * _zc_terms(c, nb, r)[0]
        body = _coef_case(c, lhs, rhs, _pair_rewrites(c, [(za, q), (nb, r)]))
        cases.append(
            f"· simp only [show {c.env}.dimv {px.dim} = {d} from rfl, Nat.reduceAdd, "
            f"Nat.reduceMod, zc]; {body}"
        )
    lines = "\n    ".join(cases)
    hc = (
        f"(by\n    intro k hk\n    simp only [{c.ex.unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {lines})"
    )
    lemma = (
        f"zcK2 {c.env} {px.dim} {px.ph} {j} {w} {w2} {o} {i} {_zc(za)} {_zc(nb)} _ IFACE "
        f"(by decide) (by decide) rfl rfl rfl rfl {_CHK} {_CHK} (by decide) (by decide) "
        f"(by decide) (by decide) (by decide) (by decide) {_positive()} "
        f"{_kj_proof(c, px.ph, px.dim, j)} {hc}"
    )
    return _Spec((nodes["p"], nodes["z"]), [(zid, nb), (pid, py)], lemma, k)


def _zc_ti(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    w, ef = c.node(nodes["w"]), c.node(nodes["e"])
    ((rid, r),) = c.new_nodes.items()
    _need(w.kind == "W" and len(w.outs) == 2 and len(w.ins) == 1, "W shape")
    (e, o), (i,) = w.outs, w.ins
    _need(ef.kind in _ZC and ef.labels() == (e,), "effect shape")
    _need(r.kind == "Ti" and r.outs == (o,) and r.ins == (i,), "inverse triangle shape")
    d_expr = c.ex.dim_exprs[w.dim]
    if d_expr.is_Integer:
        h0 = _coef_at(c, 0, _zc_terms(c, ef, 0)[0], ONE, [ef])
        cases = ["· exact absurd rfl hk0"]
        for k in range(1, int(d_expr)):
            cases.append(f"· {_coef_at(c, k, _zc_terms(c, ef, k)[0], -ONE, [ef])}")
        body = "\n    ".join(cases)
        hc = (
            f"(by\n    intro k hk hk0\n    simp only [{c.ex.unfold}, Δ] at hk\n"
            f"    interval_cases k\n    {body})"
        )
    else:
        h0, hc = _coef_eq(c, [ef], lambda _: -ONE)
    lemma = (
        f"zcTi {c.env} {w.dim} {e} {o} {i} {_zc(ef)} IFACE (by decide) rfl rfl {_CHK} "
        f"{_chks(2)} (by decide) (by decide) (by {h0}) {hc}"
    )
    return _Spec((nodes["w"], nodes["e"]), [(rid, r)], lemma)


def _zc_t(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    w, ef = c.node(nodes["w"]), c.node(nodes["e"])
    ((rid, r),) = c.new_nodes.items()
    _need(w.kind == "W" and len(w.outs) == 2 and len(w.ins) == 1, "W shape")
    (e, o), (i,) = w.outs, w.ins
    _need(ef.kind in _ZC and ef.labels() == (e,), "effect shape")
    _need(r.kind == "T" and r.outs == (o,) and r.ins == (i,), "triangle shape")
    if ef.kind == "Z" and ef.ph == 0:
        plain = f"simp [zc, {c.ex.unfold}, Φ, ex_zero]"
        h0, hc = plain, f"(by intro k _ _; {plain})"
    else:
        d_expr = c.ex.dim_exprs[w.dim]
        if d_expr.is_Integer:
            h0 = _coef_at(c, 0, _zc_terms(c, ef, 0)[0], ONE, [ef])
            cases = ["· exact absurd rfl hk0"]
            for k in range(1, int(d_expr)):
                cases.append(f"· {_coef_at(c, k, _zc_terms(c, ef, k)[0], ONE, [ef])}")
            body = "\n    ".join(cases)
            hc = (
                f"(by\n    intro k hk hk0\n    simp only [{c.ex.unfold}, Δ] at hk\n"
                f"    interval_cases k\n    {body})"
            )
        else:
            h0, hc = _coef_eq(c, [ef], lambda _: ONE)
    lemma = (
        f"zcT {c.env} {w.dim} {e} {o} {i} {_zc(ef)} IFACE (by decide) rfl rfl {_chks(3)} "
        f"(by decide) (by decide) (by {h0}) {hc}"
    )
    return _Spec((nodes["w"], nodes["e"]), [(rid, r)], lemma)


def _zc_pcy(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    n, w = c.node(nodes["z"]), c.node(nodes["w"])
    _need(n.kind in _ZC and len(n.outs) == 1 and len(n.ins) == 1, "spider shape")
    _need(w.kind == "W" and len(w.outs) == 2 and w.ins == n.outs, "W shape")
    (u,), (i,), (x, y) = n.outs, n.ins, w.outs
    ws = [kv for kv in c.new_nodes.items() if kv[1].kind == "W"]
    _need(len(ws) == 1 and len(c.new_nodes) == 3, "Pcy right nodes")
    ((wid, w2),) = ws
    _need(w2.ins == (i,) and len(w2.outs) == 2, "Pcy right W")
    p, q = w2.outs
    by_in = {r.ins: (rid, r) for rid, r in c.new_nodes.items() if r.kind in _ZC}
    _need((p,) in by_in and (q,) in by_in, "Pcy right spiders")
    (id1, m1), (id2, m2) = by_in[(p,)], by_in[(q,)]
    _need(m1.outs == (x,) and m2.outs == (y,), "Pcy right wiring")

    def same(m: LNode) -> str:
        if m.ph == n.ph and m.kind == n.kind:
            return "(fun _ _ => rfl)"
        return _coef_hyp(c, m, [n])

    h0 = _coef_zero(c, n)
    lemma = (
        f"zcPcy {c.env} {w.dim} {u} {x} {y} {i} {p} {q} {_zc(n)} {_zc(m1)} {_zc(m2)} IFACE "
        f"(by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl {_chks(6)} (by decide) "
        f"{h0} {same(m1)} {same(m2)}"
    )
    return _Spec((nodes["z"], nodes["w"]), [(wid, w2), (id1, m1), (id2, m2)], lemma)


def _hh(c: _Ctx) -> _Spec:
    fs = [(nid, c.node(nid)) for nid in dict(c.match.nodes).values()]
    _need(len(fs) == 2 and all(n.kind == "F" for _, n in fs), "two Fourier boxes")
    if fs[0][1].outs != fs[1][1].ins:
        fs.reverse()
    (id1, f1), (id2, f2) = fs
    _need(f1.outs == f2.ins, "F ; F shape")
    (w,), (a,), (b,) = f1.outs, f1.ins, f2.outs
    xs = [kv for kv in c.new_nodes.items() if kv[1].kind == "X"]
    zs = [kv for kv in c.new_nodes.items() if kv[1].kind == "Z"]
    if len(xs) == 1 and len(c.new_nodes) == 1:
        ((xid, x),) = xs
        _need(x.outs == (a, b) and not x.ins, "pink dot shape")
        lemma = (
            f"fourierSq' {c.env} {x.ph} {f1.dim} {a} {b} {w} IFACE {_positive()} "
            f"{_CHK} (by decide) (by decide) {_phaseless(c, x)}"
        )
        return _Spec((id1, id2), [(xid, x)], lemma)
    _need(len(xs) == 1 and len(zs) == 1 and len(c.new_nodes) == 2, "bent pink dot nodes")
    ((xid, x),), ((zid, z),) = xs, zs
    _need(len(x.outs) == 2 and not x.ins and x.outs[1] == b, "pink dot shape")
    (v,) = z.outs
    _need(x.outs[0] == v and z.ins == (a,), "bending spider shape")
    lemma = (
        f"fourierSq {c.env} {x.ph} {z.ph} {f1.dim} {a} {b} {w} {v} IFACE "
        f"{_positive()} {_chks(2)} (by decide) (by decide) (by decide) (by decide) "
        f"{_chks(2)} {_phaseless(c, x)} {_phaseless(c, z)}"
    )
    return _Spec((id1, id2), [(xid, x), (zid, z)], lemma)


def _ta(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    w, p = c.node(nodes["w"]), c.node(nodes["p"])
    g1, g2 = c.node(nodes["g1"]), c.node(nodes["g2"])
    _need(w.kind == "W" and p.kind == "X" and g1.kind == g2.kind == "Z", "TA kinds")
    (x1, x2), (a,), (y1, y2), (b,) = w.outs, w.ins, p.outs, p.ins
    _need(g1.ins == (x1, y1) and g2.ins == (x2, y2), "TA wiring")
    (cc,), (e,) = g1.outs, g2.outs
    new = list(c.new_nodes.items())
    by = {(n.kind, n.ins if n.kind == "W" else n.outs): (nid, n) for nid, n in new}
    keys = [("W", (a,)), ("W", (b,)), ("Z", (cc,)), ("Z", (e,))]
    _need(len(new) == 4 and all(k in by for k in keys), "TA right nodes")
    (i1, w1), (i2, w2), (i3, h1), (i4, h2) = (by[k] for k in keys)
    (u1, u2), (v1, v2) = w1.outs, w2.outs
    _need(h1.ins == (u1, v1) and h2.ins == (u2, v2), "TA right wiring")
    labels = [x1, x2, y1, y2, u1, u2, v1, v2]
    lemma = (
        f"zxwTA {c.env} {w.dim} {a} {b} {cc} {e} {' '.join(map(str, labels))} {p.ph} {g1.ph} "
        f"{g2.ph} {h1.ph} {h2.ph} IFACE {_positive()} (by decide) (by decide) "
        f"(by decide) {_chks_all(len(labels))} {_chks(4)} "
        + " ".join(_phaseless(c, n) for n in (p, g1, g2, h1, h2))
    )
    return _Spec(
        (nodes["w"], nodes["p"], nodes["g1"], nodes["g2"]),
        [(i1, w1), (i2, w2), (i3, h1), (i4, h2)],
        lemma,
        Inv(c.rt(w.dim)),
    )


def _bsj(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    px, w, ef = c.node(nodes["p"]), c.node(nodes["w"]), c.node(nodes["e"])
    _need(px.kind == "X" and w.kind == "W" and ef.kind == "Z", "Bsj kinds")
    ((wl,), (e, o)) = px.outs, w.outs
    _need(not px.ins and w.ins == (wl,) and ef.ins == (e,) and not ef.outs, "Bsj wiring")
    ((rid, r),) = c.new_nodes.items()
    _need(r.kind in _ZC and r.labels() == (o,), "Bsj right node")
    d_expr = c.ex.dim_exprs[w.dim]
    _need(d_expr.is_Integer, "coefficients at a concrete dimension")
    d = int(d_expr)
    j = int(sp.Integer(dict(m.bindings)["j"])) % d
    unfold = c.ex.unfold
    dec = (
        f"(by first | decide | (simp only [{unfold}, Δ]; decide) | "
        f"(simp only [{unfold}, Δ]; omega))"
    )
    cases = []
    for k in range(d):
        t = ONE if k == 0 or k == (d - j) % d else sp.Integer(0)
        branch = "pos" if t == ONE else "neg"
        cases.append(f"· rw [if_{branch} {dec}]; {_coef_at(c, k, _zc_terms(c, r, k)[0], t, [r])}")
    lines = "\n    ".join(cases)
    hc = (
        f"(by\n    intro k hk\n    simp only [{unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {lines})"
    )
    lemma = (
        f"zxwBsj {c.env} {px.ph} {ef.ph} {w.dim} {j} {wl} {e} {o} {_zc(r)} IFACE "
        f"{_positive()} {dec} (by decide) rfl rfl {_chks(3)} (by decide) (by decide) "
        f"(by decide) {_kj_proof(c, px.ph, w.dim, j)} {_phaseless(c, ef)} {hc}"
    )
    return _Spec((nodes["p"], nodes["w"], nodes["e"]), [(rid, r)], lemma, c.rt(w.dim))


def _k1(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    px, g = c.node(nodes["p"]), c.node(nodes["g"])
    _need(px.kind == "X" and g.kind == "Z" and len(px.ins) == len(px.outs) == 1, "K1 shape")
    ((wl,), (i,)) = px.outs, px.ins
    _need(g.ins == (wl,), "K1 wiring")
    os_ = list(g.outs)
    zs = [kv for kv in c.new_nodes.items() if kv[1].kind == "Z"]
    xs = {n.outs: (nid, n) for nid, n in c.new_nodes.items() if n.kind == "X"}
    _need(len(zs) == 1 and len(xs) == len(os_) == len(c.new_nodes) - 1, "K1 right nodes")
    ((zid, z),) = zs
    _need(z.ins == (i,) and all((o,) in xs for o in os_), "K1 right wiring")
    pairs = [xs[(o,)] for o in os_]
    us = [n.ins[0] for _, n in pairs]
    _need(list(z.outs) == us and all(len(n.ins) == 1 for _, n in pairs), "K1 right order")
    _need(len({n.ph for _, n in pairs}) <= 1, "K1 phases differ")
    cph = pairs[0][1].ph if pairs else px.ph
    _need(c.ex.scalar(c.step.scalar_introduced) == ONE, "K1 scalar")
    j = int(sp.Integer(dict(m.bindings)["j"]))
    lemma = (
        f"kOne {c.env} {px.ph} {g.ph} {z.ph} {cph} {px.dim} {wl} {i} {j} {_list(os_)} "
        f"{_list(us)} IFACE {_positive()} {_chks(10)} "
        f"{_kj_proof(c, px.ph, px.dim, j)} {_kj_proof(c, cph, px.dim, j)} "
        f"{_phaseless(c, g)} {_phaseless(c, z)}"
    )
    return _Spec((nodes["p"], nodes["g"]), [(zid, z), *pairs], lemma)


def _x_def(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    x = c.node(nodes["x"])
    _need(x.kind in ("X", "XW"), "X spider shape")
    zk = "ZW" if x.kind == "XW" else "Z"
    zs_ = [kv for kv in c.new_nodes.items() if kv[1].kind == zk]
    fs = [kv for kv in c.new_nodes.items() if kv[1].kind == "F"]
    _need(len(zs_) == 1 and len(fs) == len(c.new_nodes) - 1, "X definition nodes")
    ((zid, z),) = zs_
    by_in = {n.ins: (nid, n) for nid, n in fs if len(n.ins) == len(n.outs) == 1}
    po = []
    outs_f = []
    for zl in z.outs:
        _need((zl,) in by_in, "X definition output")
        fid, f = by_in[(zl,)]
        po.append((zl, f.outs[0]))
        outs_f.append((fid, f))
    _need([o for _, o in po] == list(x.outs), "X definition output order")
    cs = []
    chains = []
    for i in x.ins:
        _need((i,) in by_in, "X definition input")
        f1 = by_in[(i,)]
        (a,) = f1[1].outs
        _need((a,) in by_in, "X definition chain")
        f2 = by_in[(a,)]
        (b,) = f2[1].outs
        _need((b,) in by_in, "X definition chain")
        f3 = by_in[(b,)]
        cs.append((i, (a, b), f3[1].outs[0]))
        chains += [f1, f2, f3]
    _need([zl for _, _, zl in cs] == list(z.ins), "X definition input order")
    po_t = "[" + ", ".join(f"({p}, {q})" for p, q in po) + "]"
    cs_t = "[" + ", ".join(f"({i}, ({a}, {b}), {zl})" for i, (a, b), zl in cs) + "]"
    if z.ph == x.ph:
        hb = "(fun _ _ => rfl)"
    elif x.kind == "XW":
        hb = f"(by intro k _; simp only [{c.ex.unfold}, Ψ])"
    else:
        hb = f"(by intro k _; simp only [{c.ex.unfold}, Φ])"
    w = "W" if x.kind == "XW" else ""
    lemma = (
        f"xDef{w} {c.env} {x.ph} {z.ph} {x.dim} {po_t} {cs_t} IFACE {_positive()} "
        f"(by decide) (by decide) {_chks(2)} {hb}"
    )
    i_r = [p for p, _ in po] + [zl for _, _, zl in cs] + [v for _, (a, b), _ in cs for v in (a, b)]
    return _Spec((nodes["x"],), [(zid, z), *outs_f, *chains], lemma, i_r=tuple(i_r))


def _h1(c: _Ctx) -> _Spec:
    m = c.match
    ids = list(dict(m.nodes).values())
    lnodes = {nid: c.node(nid) for nid in ids}
    pid = dict(m.nodes)["p"]
    p = lnodes[pid]
    _need(p.kind == "Z", "H1 shape")
    lf = {nid: n for nid, n in lnodes.items() if n.kind == "F"}
    _need(len(lf) == len(lnodes) - 1, "H1 left nodes")
    l_by_in = {n.ins: nid for nid, n in lf.items()}
    l_by_out = {n.outs: nid for nid, n in lf.items()}
    po, out_ids = [], []
    for z in p.outs:
        _need((z,) in l_by_in, "H1 left output")
        fid = l_by_in[(z,)]
        po.append((z, lf[fid].outs[0]))
        out_ids.append(fid)
    cs, chain_ids = [], []
    for z in p.ins:
        _need((z,) in l_by_out, "H1 left input")
        f3 = l_by_out[(z,)]
        _need(lf[f3].ins in l_by_out, "H1 left chain")
        f2 = l_by_out[lf[f3].ins]
        _need(lf[f2].ins in l_by_out, "H1 left chain")
        f1 = l_by_out[lf[f2].ins]
        cs.append((lf[f1].ins[0], (lf[f1].outs[0], lf[f2].outs[0]), z))
        chain_ids += [f1, f2, f3]
    gs = [kv for kv in c.new_nodes.items() if kv[1].kind == "Z"]
    rf = {nid: n for nid, n in c.new_nodes.items() if n.kind == "F"}
    _need(len(gs) == 1 and len(rf) == len(c.new_nodes) - 1, "H1 right nodes")
    ((gid, g),) = gs
    r_by_in = {n.ins: nid for nid, n in rf.items()}
    r_by_out = {n.outs: nid for nid, n in rf.items()}
    pi, in_ids = [], []
    for z in g.ins:
        _need((z,) in r_by_out, "H1 right input")
        fid = r_by_out[(z,)]
        pi.append((rf[fid].ins[0], z))
        in_ids.append(fid)
    cs2, chain2 = [], []
    for z in g.outs:
        _need((z,) in r_by_in, "H1 right output")
        f1 = r_by_in[(z,)]
        _need(rf[f1].outs in r_by_in, "H1 right chain")
        f2 = r_by_in[rf[f1].outs]
        _need(rf[f2].outs in r_by_in, "H1 right chain")
        f3 = r_by_in[rf[f2].outs]
        cs2.append((z, (rf[f1].outs[0], rf[f2].outs[0]), rf[f3].outs[0]))
        chain2 += [f1, f2, f3]
    _need([o for _, o in po] == [o for _, _, o in cs2], "H1 output order")
    _need([i for i, _, _ in cs] == [i for i, _ in pi], "H1 input order")
    _need(c.ex.scalar(c.step.scalar_introduced) == ONE, "H1 scalar")
    d_expr = c.ex.dim_exprs[p.dim]
    if d_expr.is_Integer:
        d = int(d_expr)
        j = int(sp.Integer(dict(m.bindings)["j"])) % d
        j2 = (d - j) % d
        hb = (
            f"(kjNeg _ {j} {j2} {_positive()} {_CHK} _ _ {_kj_proof(c, p.ph, p.dim, j)} "
            f"{_kj_proof(c, g.ph, p.dim, j2)})"
        )
    else:
        hb = _kj_antipode(c, p.ph, g.ph, d_expr, int(sp.Integer(dict(m.bindings)["j"])))

    def pairs(xs: Sequence[tuple[int, int]]) -> str:
        return "[" + ", ".join(f"({a}, {b})" for a, b in xs) + "]"

    def chains(xs: Sequence[tuple[int, tuple[int, int], int]]) -> str:
        return "[" + ", ".join(f"({a}, ({b}, {e}), {f})" for a, (b, e), f in xs) + "]"

    left = (
        f"(LocalEq.symm' (xDef {c.env} {p.ph} {p.ph} {p.dim} {pairs(po)} {chains(cs)} IFACE "
        f"{_positive()} (by decide) (by decide) {_chks(2)} (fun _ _ => rfl)))"
    )
    right = (
        f"(xDefT {c.env} {p.ph} {g.ph} {p.dim} {pairs(pi)} {chains(cs2)} IFACE "
        f"{_positive()} (by decide) (by decide) {_chks(2)} {hb})"
    )
    i_l = [z for z, _ in po] + [z for _, _, z in cs] + [v for _, (a, b), _ in cs for v in (a, b)]
    i_r = [z for z, _, _ in cs2] + [z for _, z in pi] + [v for _, (a, b), _ in cs2 for v in (a, b)]
    return _Spec(
        (pid, *out_ids, *chain_ids),
        [(gid, g), *((nid, rf[nid]) for nid in in_ids + chain2)],
        f"LocalEq.trans' {left} {right}",
        i_l=tuple(i_l),
        i_r=tuple(i_r),
    )


def _kj_antipode(c: _Ctx, a: int, b: int, d_expr: sp.Expr, j: int) -> str:
    """A proof of ``∀ k < E.dimv dz, ex (E.phase b k) = ex (E.phase a ((E.dimv dz - k) %
    E.dimv dz))`` for ``a`` the phase K_j and ``b`` the phase K_{-j} at a symbolic dimension:
    both unfolded, ``ex_congr_int`` with ``-j``; ``simp`` when both are zero."""
    if a == 0 and b == 0 and j == 0:
        return f"(by intro k _; simp [{c.ex.unfold}, Φ])"
    for ph, sign in ((a, 1), (b, -1)):
        _need(ph != 0, "K_j phases written entry by entry")
        entries, rule = c.ex.phase_specs[ph]
        _need(
            not entries and rule is not None and simplify(rule - sign * j * INDEX / d_expr) == 0,
            f"phase is not K_{sign * j}",
        )
    return (
        f"(by\n    intro k hk\n    simp only [{c.ex.unfold}, Φ, Δ] at hk ⊢\n"
        "    apply ex_congr_int\n"
        "    rcases Nat.eq_zero_or_pos k with h0 | h0\n"
        "    · subst h0; refine ⟨0, ?_⟩; simp\n"
        "    · rw [Nat.mod_eq_of_lt (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hk) h0)]\n"
        f"      refine ⟨-({j}), ?_⟩\n"
        "      split_ifs <;> first | (exfalso; omega) | "
        "(push_cast [Nat.cast_sub hk.le]; field_simp; ring))"
    )


def _hh_mult(c: _Ctx) -> _Spec:
    fs = [(nid, c.node(nid)) for nid in dict(c.match.nodes).values()]
    _need(len(fs) == 2 and all(n.kind == "F" for _, n in fs), "two Fourier boxes")
    if fs[0][1].outs != fs[1][1].ins:
        fs.reverse()
    (id1, f1), (id2, f2) = fs
    _need(f1.outs == f2.ins, "F ; F shape")
    (w,), (a,), (b,) = f1.outs, f1.ins, f2.outs
    zs = [kv for kv in c.new_nodes.items() if kv[1].kind == "Z"]
    xs = [kv for kv in c.new_nodes.items() if kv[1].kind == "X"]
    _need(len(zs) == len(xs) == 1 and len(c.new_nodes) == 2, "multiplier nodes")
    ((zid, z),), ((xid, x),) = zs, xs
    ws = list(z.outs)
    _need(z.ins == (a,) and x.outs == (b,) and list(x.ins) == ws and bool(ws), "multiplier shape")
    lemma = (
        f"fourierMult {c.env} {z.ph} {x.ph} {f1.dim} {a} {b} {w} {_list(ws)} IFACE "
        f"{_positive()} (by decide) (by decide) (by decide) (by decide) {_chks(4)} "
        f"(by simp) {_CHK} {_phaseless(c, z)} {_phaseless(c, x)} _ "
        f"(by simp only [{c.ex.unfold}, Δ]; norm_num)"
    )
    return _Spec((id1, id2), [(zid, z), (xid, x)], lemma, c.rt(f1.dim) ** (len(ws) - 1))


def _mult_pair(c: _Ctx, nodes: Mapping[NodeId, LNode], a: int) -> tuple[Any, Any, int]:
    """The multiplier (plain green dot, phaseless X spider) whose input is ``a``."""
    zs = [(nid, n) for nid, n in nodes.items() if n.kind == "Z" and n.ins == (a,)]
    _need(len(zs) == 1, "multiplier input")
    (zid, z) = zs[0]
    xs = [(nid, n) for nid, n in nodes.items() if n.kind == "X" and n.ins == z.outs]
    _need(len(xs) == 1 and len(xs[0][1].outs) == 1, "multiplier output")
    return (zid, z), xs[0], xs[0][1].outs[0]


def _qf_mw(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    box, w = c.node(nodes["box"]), c.node(nodes["w"])
    left = {nid: c.node(nid) for nid in nodes.values()}
    _need(box.kind in _ZC and len(box.outs) == len(box.ins) == 1, "box shape")
    (u,), (i,) = box.outs, box.ins
    (zid, z), (xid, x), v = _mult_pair(c, left, u)
    _need(w.kind == "W" and w.ins == (v,) and len(w.outs) == 2, "MW W node")
    xo, yo = w.outs
    ws = list(z.outs)
    new = dict(c.new_nodes)
    boxes = [(nid, n) for nid, n in new.items() if n.kind in _ZC and n.ins == (i,)]
    _need(len(boxes) == 1, "MW right box")
    ((bid, box2),) = boxes
    (u2,) = box2.outs
    ws_ = [(nid, n) for nid, n in new.items() if n.kind == "W" and n.ins == (u2,)]
    _need(len(ws_) == 1 and len(ws_[0][1].outs) == 2, "MW right W node")
    ((wid, w2),) = ws_
    pp, qq = w2.outs
    (z1id, z1), (x1id, x1), o1 = _mult_pair(c, new, pp)
    (z2id, z2), (x2id, x2), o2 = _mult_pair(c, new, qq)
    _need((o1, o2) == (xo, yo) and len(new) == 6, "MW right wiring")
    ws1, ws2 = list(z1.outs), list(z2.outs)
    d_expr = c.ex.dim_exprs[w.dim]
    _need(d_expr.is_Integer, "MW at a concrete dimension")
    d = int(d_expr)
    for n in (z, x, z1, x1, z2, x2):
        _phaseless(c, n)
    unfold = c.ex.unfold
    hl = (
        "(by intro l hl; simp only [List.cons_append, List.nil_append] at hl; fin_cases hl <;> chk)"
    )
    cases = []
    for k in range(d):
        if k in (0, d - 1):
            cases.append("· first | exact absurd rfl h0 | (exfalso; omega)")
        else:
            cases.append(f"· {_coef_at(c, k, _zc_terms(c, box, k)[0], sp.Integer(0), [box])}")
    lines = "\n    ".join(cases)
    hbox = (
        f"(by\n    intro k hk h0 h1\n    simp only [{unfold}, Δ] at hk h1\n    interval_cases k\n"
        f"    {lines})"
    )
    hc = (
        "(fun _ _ => rfl)"
        if box2.ph == box.ph and box2.kind == box.kind
        else _coef_hyp(c, box2, [box])
    )
    hph = "(by intro ph hph; fin_cases hph <;> phz)"
    lemma = (
        f"qfMW {c.env} {w.dim} {i} {u} {v} {xo} {yo} {u2} {pp} {qq} {z.ph} {x.ph} {z1.ph} "
        f"{x1.ph} {z2.ph} {x2.ph} {_zc(box)} {_zc(box2)} {_list(ws)} {_list(ws1)} {_list(ws2)} "
        f"IFACE {_positive()} (by decide) (by decide) rfl rfl rfl rfl (by decide) "
        f"(by decide) (by decide) (by decide) (by decide) {hl} {_chks(3)} rfl rfl {_CHK} "
        f"{hbox} {hc} {hph} _ (by simp only [{unfold}, Δ]; norm_num)"
    )
    return _Spec(
        (nodes["box"], zid, xid, nodes["w"]),
        [(bid, box2), (wid, w2), (z1id, z1), (x1id, x1), (z2id, z2), (x2id, x2)],
        lemma,
        c.rt(w.dim) ** (len(ws) - 1),
        i_l=(u, v, *ws),
        i_r=(u2, pp, qq, *ws1, *ws2),
    )


_PACKED = re.compile(r"^fun k => \(\(\((.*) : ℤ\) : ℝ\) / (\d+)\)$")


def _phase_table_pair(c: _Ctx) -> _Spec:
    """A bilinear phase table between a binder and a splitter as a copy, a pair phase and a
    merge, by ``phaseTablePair``."""
    m = c.match
    bn, zn, sn = c.node(m.binder), c.node(m.table), c.node(m.splitter)
    _need(bn.kind == "B" and zn.kind == "Z" and sn.kind == "S", "phase table kinds")
    _need(len(bn.outs) == 1 and len(bn.ins) == 2 and zn.ins == bn.outs, "binder wiring")
    _need(len(zn.outs) == 1 and sn.ins == zn.outs and len(sn.outs) == 2, "splitter wiring")
    copy_id, merge_id, pair_id = c.step.new_node_ids
    cp, mg, pr = c.new_nodes[copy_id], c.new_nodes[merge_id], c.new_nodes[pair_id]
    _need(cp.kind == "Z" and mg.kind == "Z", "gadget spiders")
    _need(isinstance(pr.kind, tuple) and pr.kind[0] == "ZP", "gadget pair phase")
    k, k2 = bn.outs[0], zn.outs[0]
    a1, b1 = bn.ins
    a2, b2 = sn.outs
    _need(len(cp.outs) == 2 and cp.outs[0] == a2 and cp.ins == (a1,), "copy wiring")
    u = cp.outs[1]
    _need(pr.ins == (u,) and len(pr.outs) == 1, "pair wiring")
    v = pr.outs[0]
    _need(mg.outs == (b2,) and mg.ins == (b1, v), "merge wiring")
    _need(len({k, k2, a1, b1, a2, b2}) == 6 and len({u, v, a1, b1, a2, b2}) == 6, "labels")
    ds, dt, dk, dm = bn.dim, bn.ph, zn.dim, pr.dim
    _need(sn.dim == ds and sn.ph == dt and cp.dim == ds and mg.dim == dt, "digit dimensions")
    values = [c.ex.dim_exprs[i] for i in (ds, dt, dm)]
    _need(all(sp.sympify(x).is_Integer for x in values), "concrete dimensions")
    sv, tv, mv = (int(x) for x in values)
    coef = pr.kind[3]
    poly = c.ex.phase_polys.get(zn.ph)
    if poly is not None and poly.bases == (sv, tv) and [t[1] for t in poly.terms] == [(1, 1)]:
        lemma = (
            f"phaseTablePair_digits {c.env} {ds} {dt} {dk} {dm} {zn.ph} {cp.ph} {mg.ph} ({coef}) "
            f"({poly.terms[0][0]}) {sv} {tv} {mv} {poly.den} {k} {k2} {a1} {b1} {a2} {b2} {u} {v} "
            f"IFACE {_chks(4)} (by norm_num) (by norm_num) (by intro j _; rfl) (by norm_num) "
            f"{_phaseless(c, cp)} {_phaseless(c, mg)} {_chks(10)}"
        )
        r = [(copy_id, cp), (pair_id, pr), (merge_id, mg)]
        return _Spec((m.binder, m.table, m.splitter), r, lemma, ONE, (k, k2), (u, v))
    found = _PACKED.match(c.ex.phases[zn.ph])
    if found is not None:
        body, den = found.group(1), int(found.group(2))
        phi = "(by intro j _; rfl)"
    else:
        pv = c.before.nodes[m.table].phase
        assert pv is not None
        turns = [sp.Rational(pv.get(j).to_sympy_turns()) for j in range(sv * tv)]
        den = int(sp.ilcm(*[x.q for x in turns])) if turns else 1
        nums = [int(x * den) for x in turns]
        body = f"([{', '.join(map(str, nums))}] : List ℤ).getD k 0"
        phi = f"(by intro j hj; interval_cases j <;> norm_num [{c.ex.unfold}, Φ])"
    lemma = (
        f"phaseTablePair {c.env} {ds} {dt} {dk} {dm} {zn.ph} {cp.ph} {mg.ph} ({coef}) {sv} {tv} "
        f"{mv} {den} (fun k => {body}) {k} {k2} {a1} {b1} {a2} {b2} {u} {v} IFACE "
        f"{_chks(4)} (by norm_num) (by norm_num) {phi} (by decide +kernel) "
        f"{_phaseless(c, cp)} {_phaseless(c, mg)} {_chks(10)}"
    )
    r = [(copy_id, cp), (pair_id, pr), (merge_id, mg)]
    return _Spec((m.binder, m.table, m.splitter), r, lemma, ONE, (k, k2), (u, v))


def _bind_def(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    bn = c.node(nodes["b"])
    _need(bn.kind == "B" and len(bn.ins) == 2 and len(bn.outs) == 1, "binder shape")
    (cc,), (a, b) = bn.outs, bn.ins
    ss = [kv for kv in c.new_nodes.items() if kv[1].kind == "S"]
    zs = [kv for kv in c.new_nodes.items() if kv[1].kind == "Z"]
    if len(ss) == 1 and len(c.new_nodes) == 1:
        ((sid, sn),) = ss
        _need(sn.outs == (a, b) and sn.ins == (cc,), "splitter legs")
        lemma = f"bindDef0 {c.env} {bn.dim} {bn.ph} {a} {b} {cc} IFACE"
        return _Spec((nodes["b"],), [(sid, sn)], lemma)
    _need(len(ss) == 1 and len(zs) + 1 == len(c.new_nodes), "bent splitter nodes")
    ((sid, sn),) = ss
    (x, y), (z,) = sn.outs, sn.ins
    by = {(n.outs, n.ins): (nid, n) for nid, n in zs}
    keys = [((x,), (a,)), ((y,), (b,)), ((cc,), (z,))]
    bent = [k in by for k in keys]
    _need(
        [x, y, z]
        == [
            lab if not f else lab2 for f, lab, lab2 in zip(bent, (a, b, cc), (x, y, z), strict=True)
        ],
        "bent splitter wiring",
    )
    _need(len(by) == sum(bent), "bent splitter adapters")
    if all(bent):
        z1, z2, z3 = (by[k] for k in keys)
        lemma = (
            f"bindDef {c.env} {bn.dim} {bn.ph} {z3[1].dim} {a} {b} {cc} {x} {y} {z} {z1[1].ph} "
            f"{z2[1].ph} {z3[1].ph} IFACE {_CHK} (by decide) {_chks(6)} "
            f"{_phaseless(c, z1[1])} {_phaseless(c, z2[1])} {_phaseless(c, z3[1])}"
        )
        return _Spec((nodes["b"],), [(sid, sn), z1, z2, z3], lemma, i_r=(x, y, z))
    top = (
        max(
            [
                *(x for n in c.a.net.nodes for x in n.labels()),
                *(x for n in c.new_nodes.values() for x in n.labels()),
            ],
            default=0,
        )
        + 1
    )
    lx, ly, lz = (
        lab if f else top + k for k, (f, lab) in enumerate(zip(bent, (x, y, z), strict=True))
    )
    adapters = [by[k] for k, f in zip(keys, bent, strict=True) if f]
    phs = [by[k][1].ph if f else 0 for k, f in zip(keys, bent, strict=True)]
    dk = by[keys[2]][1].dim if bent[2] else c.ex.labs[cc]
    flags = " ".join("true" if f else "false" for f in bent)
    hyps = " ".join(f"(fun _ => {_CHK})" if f else "(by intro h; cases h)" for f in bent)
    phless = " ".join(
        f"(fun _ => {_phaseless(c, by[k][1])})" if f else "(by intro h; cases h)"
        for k, f in zip(keys, bent, strict=True)
    )
    lemma = (
        f"bindDefP {c.env} {bn.dim} {bn.ph} {dk} {a} {b} {cc} {lx} {ly} {lz} {phs[0]} {phs[1]} "
        f"{phs[2]} {flags} IFACE {_CHK} (by decide) {hyps} {_chks(3)} {phless}"
    )
    i_r = tuple(lab for f, lab in zip(bent, (x, y, z), strict=True) if f)
    return _Spec((nodes["b"],), [(sid, sn), *adapters], lemma, i_r=i_r)


def _qf_e(c: _Ctx) -> _Spec:
    ids = list(dict(c.match.nodes).values())
    ns = {nid: c.node(nid) for nid in ids}

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in ns.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    bid, bn = one(lambda n: n.kind == "B", "E binder")
    sid, sn = one(lambda n: n.kind == "S", "E splitter")
    _need(len(bn.outs) == 1 and len(bn.ins) == 2 and len(sn.outs) == 2, "E connective legs")
    (k,), (g, b), (h, o), (l,) = bn.outs, bn.ins, sn.outs, sn.ins
    gid, gn = one(lambda n: n.kind == "X" and n.outs == (g,) and not n.ins, "E pink state")
    hid, hn = one(lambda n: n.kind == "X" and n.ins == (h,) and not n.outs, "E pink effect")
    mid, mn = one(lambda n: n.kind in _ZC and n.outs == (l,) and n.ins == (k,), "E Z box")
    xid, xn = one(lambda n: n.kind == "X" and n.outs == (b,), "E multiplier")
    ws = xn.ins
    zid, zn = one(lambda n: n.kind == "Z" and n.outs == ws and len(n.ins) == 1, "E multiplier")
    (a,) = zn.ins
    pid, pn = one(lambda n: n.kind == "X" and n.outs == (a,) and not n.ins, "E input state")
    _need(len(ns) == 8, "E left side")
    ((rid, rn),) = c.new_nodes.items()
    _need(rn.kind == "X" and rn.outs == (o,) and not rn.ins, "E right state")
    dn, d2 = pn.dim, gn.dim
    _need(all(n.dim == dn for n in (zn, xn, hn)) and rn.dim == d2, "E dimensions")
    _need((bn.dim, bn.ph, sn.dim, sn.ph) == (d2, dn, dn, d2), "E connective dimensions")
    for n in (pn, zn, xn, gn, hn, rn):
        _phaseless(c, n)
    h0 = _coef_zero(c, mn)
    e = len(ws)
    r = c.rt(dn)
    k_model = r ** (3 - e)
    sc = c.ex.sc
    try:
        body = sc.prove(k_model * r**e, r**3)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    hs = f"(show {sc.text(k_model)} * {sc.text(r)} ^ {e} = {sc.text(r)} ^ 3 from ({body}))"
    hla = "(by intro x hx; fin_cases hx <;> chk)"
    lemma = (
        f"qfE {c.env} {dn} {d2} {mn.dim} {a} {b} {g} {k} {l} {h} {o} {pn.ph} {zn.ph} {xn.ph} "
        f"{gn.ph} {hn.ph} {rn.ph} {_zc(mn)} {_list(ws)} IFACE (by pos) (by pos) {_CHK} rfl rfl rfl "
        f"(by decide) {hla} {_chks(4)} (by intro ph hph; fin_cases hph <;> phz) "
        f"(by intro ph hph; fin_cases hph <;> phz) {h0} _ {hs}"
    )
    return _Spec(
        (pid, zid, xid, bid, gid, mid, sid, hid),
        [(rid, rn)],
        lemma,
        k_model,
        i_l=(a, b, g, k, l, h, *ws),
        i_r=(),
    )


def _qf_dd(c: _Ctx) -> _Spec:
    ((sid, sn),) = ((nid, c.node(nid)) for nid in dict(c.match.nodes).values())
    _need(sn.kind == "S" and len(sn.outs) == 2 and len(sn.ins) == 1, "DD splitter")
    (a, b), (k,) = sn.outs, sn.ins
    new = dict(c.new_nodes)

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in new.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    pid, pn = one(lambda n: n.kind == "X" and n.ins == (k,) and len(n.outs) == 2, "DD pink dot")
    x, y = pn.outs
    xid, xn = one(lambda n: n.kind == "X" and n.ins == (x,), "DD multiplier")
    ws = xn.outs
    zid, zn = one(lambda n: n.kind == "Z" and n.ins == ws and len(n.outs) == 1, "DD multiplier")
    (z,) = zn.outs

    def gadget(vin: int, vout: int) -> tuple[list[NodeId], str, str, LNode]:
        bid, bn = one(lambda n: n.kind == "B" and len(n.ins) == 2 and n.ins[1] == vin, "DD binder")
        (kin,), (ain, _) = bn.outs, bn.ins
        gid, gn = one(lambda n: n.kind == "X" and n.outs == (ain,) and not n.ins, "DD pink state")
        wid, wn = one(lambda n: n.kind in _ZC and n.ins == (kin,) and len(n.outs) == 1, "DD Z box")
        (kout,) = wn.outs
        tid, tn = one(lambda n: n.kind == "S" and n.ins == (kout,), "DD splitter")
        _need(len(tn.outs) == 2 and tn.outs[1] == vout, "DD splitter legs")
        aout = tn.outs[0]
        eid, en = one(lambda n: n.kind == "X" and n.ins == (aout,) and not n.outs, "DD pink effect")
        _need(gn.dim == bn.dim and en.dim == tn.dim, "DD pink dimensions")
        li = f"⟨{ain}, {kin}, {vin}, {bn.dim}, {gn.ph}, {bn.ph}, false⟩"
        lo = f"⟨{aout}, {kout}, {vout}, {tn.dim}, {en.ph}, {tn.ph}, true⟩"
        for n in (gn, en):
            _phaseless(c, n)
        return [gid, bid, eid, tid, wid], li, lo, wn

    ids_a, ai, ao, wa = gadget(z, a)
    ids_b, bi, bo, wb = gadget(y, b)
    _need(len(new) == 13, "DD right side")
    dd = pn.dim
    _need(all(n.dim == dd for n in (xn, zn)), "DD dimensions")
    for n in (pn, xn, zn):
        _phaseless(c, n)
    d_expr = c.ex.dim_exprs[dd]
    _need(d_expr.is_Integer, "DD at a concrete dimension")
    r = c.rt(dd)
    n_ws = len(ws)
    k_model = r ** (n_ws - 3) if n_ws >= 3 else Inv(r) ** (3 - n_ws)
    sc = c.ex.sc
    try:
        body = sc.prove(k_model * r**3, r**n_ws)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    hs = f"(show {sc.text(k_model)} * {sc.text(r)} ^ 3 = {sc.text(r)} ^ {n_ws} from ({body}))"
    psi = " <;> (try simp only [Ψ])" if c.ex.weight_tab else ""
    coef = (
        f"(by intro j hj; simp only [{c.ex.unfold}, Δ] at hj ⊢; interval_cases j <;> "
        f"simp only [zc]{psi} <;> simp [Φ, ex_zero])"
    )
    lemma = (
        f"qfDD {c.env} {dd} {sn.dim} {sn.ph} {pn.ph} {xn.ph} {zn.ph} {k} {x} {_list(ws)} "
        f"{_zc(wa)} {_zc(wb)} {ai} {ao} {bi} {bo} IFACE _ {_positive()} "
        f"{_positive()} {_chks(15)} ⟨rfl, rfl, rfl, rfl⟩ {_CHK} ⟨rfl, rfl, rfl⟩ "
        f"⟨rfl, rfl, rfl⟩ {_chks(4)} {coef} {coef} "
        "(by intro ph hph; fin_cases hph <;> phz) (by intro l hl; fin_cases hl <;> phz) "
        f"{_CHK} {hs}"
    )

    def mlabs(li: str, lo: str) -> list[int]:
        out = []
        for t in (li, lo):
            parts = [p.strip("⟨⟩ ") for p in t.split(",")]
            out += [int(parts[0]), int(parts[1])]
        return out

    r_ids = [pid, xid, zid, *ids_a, *ids_b]
    i_r = (x, y, z, *ws, *mlabs(ai, ao), *mlabs(bi, bo))
    return _Spec((sid,), [(nid, new[nid]) for nid in r_ids], lemma, k_model, i_l=(), i_r=i_r)


@dataclass(frozen=True)
class _MixLeg:
    """A leg of a mixed Z box: its pink dot and connector ids, MixL literal, summed labels and
    leg label."""

    ids: tuple[NodeId, NodeId]
    lit: str
    labs: tuple[int, int]
    v: int


def _mix_legs(nodes: Mapping[NodeId, LNode], box: LNode) -> tuple[list[_MixLeg], list[_MixLeg]]:
    """The input and output legs of a mixed Z box ``box`` among ``nodes``, in the box's order."""

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in nodes.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    def binder(k: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "B" and n.outs == (k,) and len(n.ins) == 2

    def splitter(k: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "S" and n.ins == (k,) and len(n.outs) == 2

    def state(a: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.outs == (a,) and not n.ins

    def effect(a: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.ins == (a,) and not n.outs

    ins: list[_MixLeg] = []
    outs: list[_MixLeg] = []
    for kin in box.ins:
        bid, bn = one(binder(kin), "binder")
        ain, vin = bn.ins
        gid, gn = one(state(ain), "pink state")
        _need(gn.dim == bn.dim, "pink dimension")
        lit = f"⟨{ain}, {kin}, {vin}, {bn.dim}, {gn.ph}, {bn.ph}, false⟩"
        ins.append(_MixLeg((gid, bid), lit, (ain, kin), vin))
    for kout in box.outs:
        tid, tn = one(splitter(kout), "splitter")
        aout, vout = tn.outs
        eid, en = one(effect(aout), "pink effect")
        _need(en.dim == tn.dim, "pink dimension")
        lit = f"⟨{aout}, {kout}, {vout}, {tn.dim}, {en.ph}, {tn.ph}, true⟩"
        outs.append(_MixLeg((eid, tid), lit, (aout, kout), vout))
    return ins, outs


def _qf_bzw(c: _Ctx) -> _Spec:
    _need(not c.step.rule_name.endswith("_converse"), "BZW forward")
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    for n in (*left.values(), *new.values()):
        if n.kind == "X":
            _phaseless(c, n)

    def boxes_of(nodes: Mapping[NodeId, LNode]) -> list[tuple[NodeId, LNode]]:
        return [
            (nid, n)
            for nid, n in nodes.items()
            if n.kind in _ZC and len(n.ins) == 2 and len(n.outs) == 1
        ]

    ws = {nid: n for nid, n in left.items() if n.kind == "W"}
    _need(len(ws) == 2 and all(len(n.outs) == 2 and len(n.ins) == 1 for n in ws.values()), "BZW W")
    lboxes = boxes_of(left)
    _need(len(lboxes) == 2 and len(left) == 16, "BZW left side")
    gads = []
    for bid, bx in lboxes:
        ins, outs = _mix_legs(left, bx)
        _need(len(ins) == 2 and len(outs) == 1, "BZW box legs")
        gads.append((bid, bx, ins, outs[0]))
    wm_id = next(nid for nid, n in ws.items() if gads[0][2][0].v in n.outs)
    wn_id = next(nid for nid in ws if nid != wm_id)
    wm, wn = ws[wm_id], ws[wn_id]
    ordered = []
    for bid, bx, ins, out in gads:
        if ins[0].v not in wm.outs:
            ins = [ins[1], ins[0]]
        _need(ins[0].v in wm.outs and ins[1].v in wn.outs, "BZW crossing")
        ordered.append((bid, bx, ins, out))
    ordered.sort(key=lambda g: wm.outs.index(g[2][0].v))
    for i, (_bid, _bx, ins, _out) in enumerate(ordered):
        _need(ins[0].v == wm.outs[i] and ins[1].v == wn.outs[i], "BZW crossing")
    rboxes = boxes_of(new)
    _need(len(rboxes) == 1 and len(new) == 8, "BZW right side")
    ((hid, hb),) = rboxes
    hins, houts = _mix_legs(new, hb)
    _need(len(hins) == 2 and len(houts) == 1, "BZW right legs")
    if hins[0].v != wm.ins[0]:
        hins = [hins[1], hins[0]]
    _need(hins[0].v == wm.ins[0] and hins[1].v == wn.ins[0], "BZW right inputs")
    hout = houts[0]
    wks = [(nid, n) for nid, n in new.items() if n.kind == "W" and n.ins == (hout.v,)]
    _need(len(wks) == 1, "BZW right W")
    ((wkid, wk),) = wks
    _need(wk.outs == (ordered[0][3].v, ordered[1][3].v), "BZW right outputs")
    _need(all((g[1].kind, g[1].ph) == (hb.kind, hb.ph) for g in ordered), "BZW coefficients")
    hlegs = [*hins, hout]
    drs = [int(leg.lit.split(",")[3]) for leg in hlegs]
    k_model = c.rt(drs[0]) * c.rt(drs[1]) * c.rt(drs[2])
    unfold = c.ex.unfold
    ok = (
        f"⟨rfl, {_CHK}, {_CHK}, {_CHK}, (by intro l hl; fin_cases hl <;> "
        f"exact ⟨by pos, by phz, by chk, by chk⟩), rfl, rfl, rfl, {_CHK}⟩"
    )
    psi = "; (try simp [Ψ])" if c.ex.weight_tab else ""
    g0, g1 = ordered
    lits = [leg.lit for g in ordered for leg in (*g[2], g[3])]
    lemma = (
        f"qfBZW {c.env} {wm.dim} {wn.dim} {wk.dim} {' '.join(lits)} "
        f"{' '.join(leg.lit for leg in hlegs)} {_zc(g0[1])} {_zc(g1[1])} {_zc(hb)} IFACE _ "
        f"{_positive()} {_positive()} {_positive()} "
        f"{_chks(11)} {ok} {ok} {ok} (fun _ _ => ⟨rfl, rfl⟩) "
        f"(by simp [zc, {unfold}, Φ, ex_zero]{psi}) "
        f"(by simp only [{unfold}, Δ]; ring)"
    )

    def gad_ids(bid: NodeId, legs: list[_MixLeg]) -> list[NodeId]:
        return [*(i for leg in legs for i in leg.ids), bid]

    def gad_labs(legs: list[_MixLeg]) -> list[int]:
        return [lab for leg in legs for lab in leg.labs]

    l_ids = (
        wm_id,
        wn_id,
        *gad_ids(g0[0], [*g0[2], g0[3]]),
        *gad_ids(g1[0], [*g1[2], g1[3]]),
    )
    i_l = (
        wm.outs[0],
        wm.outs[1],
        wn.outs[0],
        wn.outs[1],
        *gad_labs([*g0[2], g0[3]]),
        *gad_labs([*g1[2], g1[3]]),
    )
    r_ids = (*gad_ids(hid, hlegs), wkid)
    i_r = (hout.v, *gad_labs(hlegs))
    return _Spec(l_ids, [(nid, new[nid]) for nid in r_ids], lemma, k_model, i_l=i_l, i_r=i_r)


def _qf_dzx(c: _Ctx) -> _Spec:
    _need(not c.step.rule_name.endswith("_converse"), "DZX forward")
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    ((rid, rn),) = c.new_nodes.items()
    _need(rn.kind == "X", "DZX right pink dot")
    _phaseless(c, rn)

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in left.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    def z_from(w: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and n.ins == (w,)

    def z_to(w: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and n.outs == (w,)

    def x_in(ws: tuple[int, ...]) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.ins == ws and len(n.outs) == 1

    def x_out(ws: tuple[int, ...]) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.outs == ws and len(n.ins) == 1

    chains: dict[int, tuple[bool, str, list[NodeId], list[int], int, int]] = {}
    for bid, bx in left.items():
        if not (bx.kind in _ZC and len(bx.ins) == 1 and len(bx.outs) == 1):
            continue
        (li,), (lo,) = _mix_legs(left, bx)
        if li.v in rn.ins:
            zid, zn = one(z_from(lo.v), "DZX multiplier")
            ws = zn.outs
            xid, xn = one(x_in(ws), "DZX multiplier")
            (u,) = xn.outs
            ids = [*li.ids, *lo.ids, bid, zid, xid]
            labs = [lo.v, *ws, *li.labs, *lo.labs]
            out, key = False, li.v
        elif lo.v in rn.outs:
            zid, zn = one(z_to(li.v), "DZX multiplier")
            ws = zn.ins
            xid, xn = one(x_out(ws), "DZX multiplier")
            (u,) = xn.ins
            ids = [xid, zid, *li.ids, *lo.ids, bid]
            labs = [li.v, *ws, *li.labs, *lo.labs]
            out, key = True, lo.v
        else:
            raise NetUnsupported("DZX chain")
        _phaseless(c, zn)
        _phaseless(c, xn)
        lit = f"⟨{li.lit}, {lo.lit}, {_zc(bx)}, {_list(ws)}, {u}, {zn.ph}, {xn.ph}⟩"
        chains[key] = (out, lit, ids, labs, u, len(ws))
    _need(set(chains) == set(rn.ins) | set(rn.outs), "DZX chains")
    order = [*rn.ins, *rn.outs]
    cs = [chains[key] for key in order]
    us_out = tuple(chains[key][4] for key in rn.outs)
    us_in = tuple(chains[key][4] for key in rn.ins)
    cid, cn = one(lambda n: n.kind == "X" and n.outs == us_out and n.ins == us_in, "DZX pink dot")
    _phaseless(c, cn)
    _need(len(left) == 1 + 7 * len(cs), "DZX left side")
    ns = {ch[5] for ch in cs}
    _need(len(ns) == 1, "DZX multipliers")
    n_val = ns.pop()
    d_expr, m_expr = c.ex.dim_exprs[cn.dim], c.ex.dim_exprs[rn.dim]
    _need(d_expr.is_Integer and m_expr.is_Integer, "DZX at concrete dimensions")
    big, small, count = int(d_expr), int(m_expr), len(cs)
    r_d, r_m = c.rt(cn.dim), c.rt(rn.dim)
    k_l = (r_d * r_m * (Inv(r_d) ** (n_val + 1) * big)) ** count * (Inv(r_d) ** count * big)
    k_r = Inv(r_m) ** count * small
    e = count * (1 - n_val) + 2
    k_model = (r_d**e if e >= 0 else Inv(r_d) ** (-e)) * sp.Integer(small) ** (count - 1)
    sc = c.ex.sc
    try:
        body = sc.prove(k_model * k_r, k_l)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    hs = (
        f"(by have h := (show {sc.text(k_model)} * {sc.text(k_r)} = {sc.text(k_l)} from ({body})); "
        f"simp only [{c.ex.unfold}, Δ, List.length_cons, List.length_nil]; push_cast; "
        "linear_combination h)"
    )
    psi = " <;> (try simp only [Ψ])" if c.ex.weight_tab else ""
    unfold = c.ex.unfold
    coef = (
        f"(by intro j hj; simp only [{unfold}, Δ] at hj ⊢; interval_cases j <;> "
        f"simp only [zc]{psi} <;> simp [Φ, ex_zero])"
    )
    ok = (
        "(by intro b hb; fin_cases hb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> "
        f"exact ⟨rfl, rfl, rfl, {coef}, {_CHK}, {_CHK}, (by intro l hl; fin_cases hl <;> "
        f"exact ⟨by pos, by phz, by chk, by chk⟩), ⟨rfl, rfl⟩, {_CHK}, {_CHK}, {_CHK}, {_CHK}, "
        f"{_CHK}, {_CHK}, {_CHK}, by phz, by phz⟩)"
    )
    cs_text = "[" + ", ".join(f"({'true' if ch[0] else 'false'}, {ch[1]})" for ch in cs) + "]"
    lemma = (
        f"qfDZX {c.env} {cn.dim} {rn.dim} {n_val} {cn.ph} {rn.ph} {cs_text} IFACE _ "
        f"{_positive()} (by norm_num) {_CHK} {ok} "
        f"(by intro b hb; fin_cases hb <;> rfl) {_chks(8)} (by phz) (by phz) {hs}"
    )
    l_ids = (cid, *(i for ch in cs for i in ch[2]))
    i_l = (*(ch[4] for ch in cs), *(lab for ch in cs for lab in ch[3]))
    return _Spec(l_ids, [(rid, rn)], lemma, k_model, i_l=i_l, i_r=())


def _ta_side(
    nodes: Mapping[NodeId, LNode], pink: bool, u: int | None = None
) -> tuple[NodeId, LNode, NodeId, LNode, list[tuple[str, list[NodeId], list[int], LNode]]]:
    """A side of qf_ta: its W node on the outputs' first legs, its pink dot (``pink``) or W node
    on the multipliers, and per leg the TaC literal, node ids, summed labels and box."""

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in nodes.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    def mult_x(p: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.ins == (p,) and len(n.outs) >= 1

    def mult_z(ws: tuple[int, ...]) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and n.ins == ws and len(n.outs) == 1

    bound = {n.outs[0] for n in nodes.values() if n.kind == "B" and len(n.outs) == 1}
    boxes = {
        nid: n
        for nid, n in nodes.items()
        if n.kind in _ZC and len(n.ins) == 2 and len(n.outs) == 1 and set(n.ins) <= bound
    }
    legs_of = {bid: _mix_legs(nodes, bx) for bid, bx in boxes.items()}
    ws_nodes = [(nid, n) for nid, n in nodes.items() if n.kind == "W" and len(n.ins) == 1]
    if pink:
        _need(len(ws_nodes) == 1, "TA W node")
        (wid, wn) = ws_nodes[0]
        multiplier_ins = {
            n.ins[0] for n in nodes.values() if n.kind == "X" and len(n.ins) == 1 and n.outs
        }
        pid, pn = one(
            lambda n: (
                n.kind == "X"
                and len(n.ins) == 1
                and set(n.outs) <= multiplier_ins
                and len(n.outs) == len(boxes)
            ),
            "TA pink dot",
        )
    else:
        _need(len(ws_nodes) == 2, "TA W nodes")
        _need(u is not None, "TA W node input")
        found_w = [(nid, n) for nid, n in ws_nodes if n.ins == (u,)]
        _need(len(found_w) == 1, "TA W node")
        (wid, wn) = found_w[0]
        (pid, pn) = next((nid, n) for nid, n in ws_nodes if nid != wid)
    legs = []
    for i, p in enumerate(pn.outs):
        xid, xn = one(mult_x(p), "TA multiplier")
        ws = xn.outs
        zid, zn = one(mult_z(ws), "TA multiplier")
        (z,) = zn.outs
        found = [bid for bid, (ins, _) in legs_of.items() if any(leg.v == z for leg in ins)]
        _need(len(found) == 1, "TA box")
        bid = found[0]
        ins, outs = legs_of[bid]
        _need(len(ins) == 2 and len(outs) == 1, "TA box legs")
        lb = next(leg for leg in ins if leg.v == z)
        la = next(leg for leg in ins if leg.v != z)
        _need(la.v == wn.outs[i], "TA W crossing")
        lo = outs[0]
        lit = (
            f"⟨{p}, {_list(ws)}, {xn.ph}, {zn.ph}, {la.lit}, {lb.lit}, {lo.lit}, {_zc(boxes[bid])}⟩"
        )
        ids = [xid, zid, *la.ids, *lb.ids, *lo.ids, bid]
        labs = [z, *ws, *la.labs, *lb.labs, *lo.labs]
        legs.append((lit, ids, labs, boxes[bid]))
    return wid, wn, pid, pn, legs


def _qf_ta(c: _Ctx) -> _Spec:
    _need(not c.step.rule_name.endswith("_converse"), "TA forward")
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    for n in (*left.values(), *new.values()):
        if n.kind in ("X", "Z"):
            _phaseless(c, n)
    lw, lwn, lp, lpn, lleg = _ta_side(left, True)
    rw_, rwn, rp, rpn, rleg = _ta_side(new, False, lwn.ins[0])
    _need(lwn.ins == rwn.ins and lpn.ins == rpn.ins and len(lleg) == len(rleg), "TA sides")
    _need(len(left) == 2 + 9 * len(lleg) and len(new) == 2 + 9 * len(rleg), "TA side sizes")
    mb0 = lleg[0][3] if lleg else LNode("Z", (), (), lwn.dim, 0)
    _need(
        all((leg[3].kind, leg[3].ph) == (mb0.kind, mb0.ph) for leg in (*lleg, *rleg)),
        "TA box coefficients",
    )
    drs = {tuple(int(x.split(",")[3]) for x in _ta_mixlits(leg[0])) for leg in (*lleg, *rleg)}
    _need(len(drs) <= 1, "TA pink dimensions")
    vals = [1, 1, 1]
    if drs:
        vals = []
        for idx in drs.pop():
            e = c.ex.dim_exprs[idx]
            _need(e.is_Integer, "TA at concrete dimensions")
            vals.append(int(e))
    count = len(lleg)
    r_n = c.rt(lpn.dim)
    n_expr = c.ex.dim_exprs[lpn.dim]
    _need(n_expr.is_Integer, "TA at concrete dimensions")
    k_model = Inv(r_n) ** (count + 1) * int(n_expr)
    dk = int(_ta_mixlits(lleg[0][0])[2].split(",")[5]) if lleg else lwn.dim
    unfold = c.ex.unfold
    mix_ok = (
        f"⟨rfl, {_CHK}, {_CHK}, {_CHK}, (by intro l hl; fin_cases hl <;> "
        f"exact ⟨by pos, by phz, by chk, by chk⟩), rfl, rfl, rfl, {_CHK}⟩"
    )
    ta_ok = (
        f"(by intro c hc; fin_cases hc <;> exact ⟨{mix_ok}, {_CHK}, {_CHK}, {_CHK}, {_CHK}, "
        f"{_CHK}, by phz, by phz⟩)"
    )
    cl = "[" + ", ".join(leg[0] for leg in lleg) + "]"
    cr = "[" + ", ".join(leg[0] for leg in rleg) + "]"
    lemma = (
        f"qfTA {c.env} {lwn.dim} {lpn.dim} {dk} {lwn.ins[0]} {lpn.ins[0]} {lpn.ph} "
        f"{vals[0]} {vals[1]} {vals[2]} {_zc(mb0)} {cl} {cr} IFACE _ {_positive()} "
        f"{_CHK} {ta_ok} {ta_ok} {_chks(10)} {_CHK} {_CHK} "
        "(by intro c hc; simp only [List.cons_append, List.nil_append] at hc; "
        "fin_cases hc <;> rfl) (by phz) "
        f"(by simp only [{unfold}, Δ, List.length_cons, List.length_nil]; push_cast; ring)"
    )
    l_ids = (lw, lp, *(i for leg in lleg for i in leg[1]))
    i_l = (*lwn.outs, *lpn.outs, *(lab for leg in lleg for lab in leg[2]))
    r_ids = (rw_, rp, *(i for leg in rleg for i in leg[1]))
    i_r = (*rwn.outs, *rpn.outs, *(lab for leg in rleg for lab in leg[2]))
    return _Spec(l_ids, [(nid, new[nid]) for nid in r_ids], lemma, k_model, i_l=i_l, i_r=i_r)


def _ta_mixlits(lit: str) -> list[str]:
    """The three MixL literals inside a TaC literal."""
    return re.findall(r"⟨[0-9]+, [0-9]+, [0-9]+, [0-9]+, [0-9]+, [0-9]+, (?:true|false)⟩", lit)


def _qf_s1(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    for n in (*left.values(), *new.values()):
        if n.kind == "X":
            _phaseless(c, n)

    def boxes_of(nodes: Mapping[NodeId, LNode]) -> list[tuple[NodeId, LNode]]:
        bound = {n.outs[0] for n in nodes.values() if n.kind == "B" and len(n.outs) == 1}
        split = {n.ins[0] for n in nodes.values() if n.kind == "S" and len(n.ins) == 1}
        return [
            (nid, n)
            for nid, n in nodes.items()
            if n.kind in _ZC and set(n.ins) <= bound and set(n.outs) <= split
        ]

    lboxes = boxes_of(left)
    _need(len(lboxes) == 2, "S1 boxes")
    (aid, ma), (bid, mb) = lboxes
    a_in, a_out = _mix_legs(left, ma)
    b_in, b_out = _mix_legs(left, mb)
    la, lb = [*a_in, *a_out], [*b_in, *b_out]
    _need(len(left) == 2 + 2 * (len(la) + len(lb)), "S1 left side")
    joined = [leg.v for leg in la if leg.v in {x.v for x in lb}]
    _need(bool(joined), "S1 joined legs")
    if not new:
        return _qf_s1_closed(c, aid, ma, la, bid, mb, lb, joined)
    rboxes = boxes_of(new)
    _need(len(rboxes) == 1, "S1 fused box")
    ((fid, mf),) = rboxes
    f_in, f_out = _mix_legs(new, mf)
    lf = [*f_in, *f_out]
    _need(bool(lf) and len(new) == 1 + 2 * len(lf), "S1 right side")

    def lits(legs: list[_MixLeg]) -> str:
        return "[" + ", ".join(leg.lit for leg in legs) + "]"

    def rts(legs: list[_MixLeg]) -> sp.Expr:
        out = sp.Integer(1)
        for leg in legs:
            out = out * c.rt(int(leg.lit.split(",")[3]))
        return out

    def inv_rts(legs: list[_MixLeg]) -> sp.Expr:
        out = sp.Integer(1)
        for leg in legs:
            out = out * Inv(c.rt(int(leg.lit.split(",")[3])))
        return out

    for idx in {int(leg.lit.split(",")[3]) for leg in (*la, *lb, *lf)}:
        _need(c.ex.dim_exprs[idx].is_Integer, "S1 at concrete dimensions")
    k_model = rts(la) * rts(lb) * inv_rts(lf)
    sc = c.ex.sc
    try:
        body = sc.prove(k_model * rts(lf), rts(la) * rts(lb))
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    unfold = c.ex.unfold
    prods = "List.map_cons, List.map_nil, List.prod_cons, List.prod_nil"
    hs = (
        f"(by have h := (show {sc.text(k_model)} * {sc.text(rts(lf))} = "
        f"{sc.text(rts(la) * rts(lb))} from ({body})); simp only [{unfold}, Δ, {prods}]; "
        "push_cast; linear_combination h)"
    )

    def dts(legs: list[_MixLeg]) -> list[int]:
        out = []
        for leg in legs:
            e = c.ex.dim_exprs[int(leg.lit.split(",")[5])]
            _need(e.is_Integer, "S1 at concrete dimensions")
            out.append(int(e))
        return out

    def size(n: LNode) -> int:
        e = c.ex.dim_exprs[n.dim]
        _need(e.is_Integer, "S1 at concrete dimensions")
        return int(e)

    def model(n: LNode, k: int) -> sp.Expr:
        return _zc_terms(c, n, k)[0]

    def cases(n: LNode, body: Callable[[int], str | None]) -> str:
        lines = []
        for k in range(size(n)):
            tac = body(k)
            lines.append(f"· simp [{unfold}, Δ] at hpre" if tac is None else f"· {tac}")
        text = "\n    ".join(lines)
        return (
            f"(by\n    intro j hj hpre\n    simp only [{unfold}, Δ] at hj\n    interval_cases j\n"
            f"    {text})"
        )

    def zero_case(n: LNode, legs: list[_MixLeg]) -> Callable[[int], str | None]:
        def body(k: int) -> str | None:
            if all(k < d for d in dts(legs)):
                return None
            rws = _coef_rewrites(c, [n], [k])
            return f"simp only [zc]; {_coef_case(c, model(n, k), sp.Integer(0), rws)}"

        return body

    def fused_case(k: int) -> str | None:
        if not all(k < d for d in dts(lf)):
            return None
        both = all(k < d for d in dts([*la, *lb]))
        rhs = model(ma, k) * model(mb, k) if both else sp.Integer(0)
        rws = _coef_rewrites(c, [mf, ma, mb], [k])
        pick = "if_pos" if both else "if_neg"
        return f"rw [{pick} (by chk)]; simp only [zc]; {_coef_case(c, model(mf, k), rhs, rws)}"

    hca = cases(ma, zero_case(ma, la))
    hcb = cases(mb, zero_case(mb, lb))
    hcf = cases(mf, fused_case)
    ok = (
        f"⟨rfl, {_CHK}, {_CHK}, {_CHK}, (by intro l hl; fin_cases hl <;> "
        f"exact ⟨by pos, by phz, by chk, by chk, by chk⟩)⟩"
    )
    lemma = (
        f"qfS1 {c.env} {lits(la)} {lits(lb)} {lits(lf)} {_zc(ma)} {_zc(mb)} {_zc(mf)} "
        f"{_list(joined)} IFACE _ {ok} {ok} {ok} (by simp) {_chks(7)} (by simp) {_chks(2)} "
        f"{hca} {hcb} {hcf} {hs}"
    )

    def ids(bx: NodeId, legs: list[_MixLeg]) -> list[NodeId]:
        return [*(i for leg in legs for i in leg.ids), bx]

    def labs(legs: list[_MixLeg]) -> list[int]:
        return [x for leg in legs for x in leg.labs]

    return _Spec(
        (*ids(aid, la), *ids(bid, lb)),
        [(nid, new[nid]) for nid in ids(fid, lf)],
        lemma,
        k_model,
        i_l=(*joined, *labs(la), *labs(lb)),
        i_r=tuple(labs(lf)),
    )


def _qf_s1_closed(
    c: _Ctx,
    aid: NodeId,
    ma: LNode,
    la: list[_MixLeg],
    bid: NodeId,
    mb: LNode,
    lb: list[_MixLeg],
    joined: list[int],
) -> _Spec:
    """qf_s1 with every leg joined: the boxes as the scalar of their entries' products."""
    _need(all(leg.v in joined for leg in (*la, *lb)), "S1 closed legs")

    def num(idx: int) -> int:
        e = c.ex.dim_exprs[idx]
        _need(e.is_Integer, "S1 at concrete dimensions")
        return int(e)

    rt_a = sp.Mul(*(c.rt(int(leg.lit.split(",")[3])) for leg in la))
    rt_b = sp.Mul(*(c.rt(int(leg.lit.split(",")[3])) for leg in lb))
    low = min(num(int(leg.lit.split(",")[5])) for leg in (*la, *lb))
    total = sp.Add(
        *(
            _zc_terms(c, ma, j)[0] * _zc_terms(c, mb, j)[0]
            for j in range(min(low, num(ma.dim), num(mb.dim)))
        )
    )
    k_model = rt_a * rt_b * total
    unfold = c.ex.unfold
    lits_a = "[" + ", ".join(leg.lit for leg in la) + "]"
    lits_b = "[" + ", ".join(leg.lit for leg in lb) + "]"
    ok = (
        f"⟨rfl, {_CHK}, {_CHK}, {_CHK}, (by intro l hl; fin_cases hl <;> "
        f"exact ⟨by pos, by phz, by chk, by chk, by chk⟩)⟩"
    )
    head = (
        f"simp only [{unfold}, Δ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, "
        "mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]"
    )
    if ma.kind == mb.kind == "ZW":
        hs = f"(by {head}; (conv_rhs => simp [labDim, labs, List.lookup, Δ, zc, Ψ, ex_zero]); ring)"
    else:
        low_all = min(low, num(ma.dim), num(mb.dim))
        rws = "; ".join(f"all_goals {r}" for r in _coef_rewrites(c, [ma, mb], range(low_all)))
        body = _coef_case(c, k_model, rt_a * rt_b * total, [])
        hs = (
            f"(by simp only [zc, show {c.env}.dimv {ma.dim} = {num(ma.dim)} from rfl, "
            f"Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; {rws}; {head}; "
            f"(conv_rhs => simp [labDim, labs, List.lookup, Δ]); {body})"
        )
    lemma = (
        f"qfS1c {c.env} {lits_a} {lits_b} {_zc(ma)} {_zc(mb)} {_list(joined)} IFACE _ {ok} {ok} "
        f"(by simp) {_chks(5)} {_chks(2)} {hs}"
    )
    l_ids = (
        *(i for leg in la for i in leg.ids),
        aid,
        *(i for leg in lb for i in leg.ids),
        bid,
    )
    i_l = (*joined, *(x for leg in la for x in leg.labs), *(x for leg in lb for x in leg.labs))
    return _Spec(l_ids, [], lemma, k_model, i_l=i_l, i_r=())


def _qf_k0(c: _Ctx) -> _Spec:
    ns = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    _need(len(ns) == 8 and len(c.new_nodes) == 2, "K0 sides")

    def one(pred: Callable[[LNode], bool], what: str) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in ns.items() if pred(n)]
        _need(len(found) == 1, what)
        return found[0]

    bid, bn = one(lambda n: n.kind == "B", "K0 binder")
    _need(len(bn.outs) == 1 and len(bn.ins) == 2, "K0 binder legs")
    (k,), (g, x) = bn.outs, bn.ins
    mid, mn = one(lambda n: n.kind in _ZC and n.ins == (k,) and len(n.outs) == 2, "K0 Z box")
    l1, l2 = mn.outs
    s1id, s1 = one(lambda n: n.kind == "S" and n.ins == (l1,) and len(n.outs) == 2, "K0 split")
    s2id, s2 = one(lambda n: n.kind == "S" and n.ins == (l2,) and len(n.outs) == 2, "K0 split")
    (h1, a), (h2, b) = s1.outs, s2.outs
    pid, pn = one(lambda n: n.kind == "X" and n.outs == (x,) and not n.ins, "K0 state")
    gid, gn = one(lambda n: n.kind == "X" and n.outs == (g,) and not n.ins, "K0 pink state")
    e1id, e1 = one(lambda n: n.kind == "X" and n.ins == (h1,) and not n.outs, "K0 effect")
    e2id, e2 = one(lambda n: n.kind == "X" and n.ins == (h2,) and not n.outs, "K0 effect")
    by_out = {n.outs: (nid, n) for nid, n in c.new_nodes.items() if n.kind == "X" and not n.ins}
    _need((a,) in by_out and (b,) in by_out, "K0 right states")
    r1, r2 = by_out[(a,)], by_out[(b,)]
    dm, dg, dk, dh1, dh2 = pn.dim, gn.dim, mn.dim, e1.dim, e2.dim
    dn1, dn2 = r1[1].dim, r2[1].dim
    _need(
        (bn.dim, bn.ph, s1.dim, s1.ph, s2.dim, s2.ph) == (dg, dm, dh1, dn1, dh2, dn2),
        "K0 connective dimensions",
    )
    for n in (gn, e1, e2):
        _phaseless(c, n)
    dims = {}
    for dz in (dm, dn1, dn2):
        d_expr = c.ex.dim_exprs[dz]
        _need(d_expr.is_Integer, "K0 at concrete dimensions")
        dims[dz] = int(d_expr)
    j = int(sp.Integer(dict(c.match.bindings)["j"]))
    big = dims[dm]
    jj = j % big
    cval = _zc_terms(c, mn, jj)[0]
    _need(cval in (sp.Integer(0), sp.Integer(1)), "K0 coefficient 0 or 1")
    unfold = c.ex.unfold
    hc = f"(by {_coef_at(c, jj, cval, cval, [mn])})"
    low = jj < min(dims[dn1], dims[dn2])
    _need(low or cval == 0, "K0 coefficient below the smallest dimension")
    hlow = f"(Or.inl (by norm_num [{unfold}, Δ]))" if low else "(Or.inr rfl)"
    rts = c.rt(dm) * c.rt(dg) * c.rt(dh1) * c.rt(dh2)
    k_model = sp.Integer(0) if cval == 0 else rts * Inv(c.rt(dn1)) * Inv(c.rt(dn2))
    sc = c.ex.sc
    left, right = k_model * (c.rt(dn1) * c.rt(dn2)), rts * cval
    try:
        body = sc.prove(left, right)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    hs = (
        f"(show {sc.text(k_model)} * ({sc.text(c.rt(dn1))} * {sc.text(c.rt(dn2))}) = "
        f"{sc.text(c.rt(dm))} * {sc.text(c.rt(dg))} * {sc.text(c.rt(dh1))} * "
        f"{sc.text(c.rt(dh2))} * {sc.text(cval)} from ({body}))"
    )
    js = [(-j) % dims[dz] for dz in (dm, dn1, dn2)]
    lemma = (
        f"qfK0 {c.env} {dm} {dg} {dk} {dh1} {dh2} {dn1} {dn2} {x} {g} {k} {l1} {l2} {h1} {h2} "
        f"{a} {b} {pn.ph} {gn.ph} {e1.ph} {e2.ph} {r1[1].ph} {r2[1].ph} {js[0]} {js[1]} {js[2]} "
        f"{jj} {_zc(mn)} IFACE {' '.join(['(by pos)'] * 6)} {_CHK} rfl rfl rfl (by decide) "
        f"{_chks(9)} {_kj_proof(c, pn.ph, dm, js[0])} {_kj_proof(c, r1[1].ph, dn1, js[1])} "
        f"{_kj_proof(c, r2[1].ph, dn2, js[2])} (by phz) (by phz) (by phz) "
        f"(by norm_num [{unfold}, Δ]) (by norm_num [{unfold}, Δ]) (by norm_num [{unfold}, Δ]) "
        f"(by norm_num [{unfold}, Δ]) {sc.text(cval)} {hc} {hlow} _ {hs}"
    )
    return _Spec(
        (pid, bid, gid, mid, s1id, e1id, s2id, e2id),
        [r1, r2],
        lemma,
        k_model,
        i_l=(x, g, k, l1, l2, h1, h2),
        i_r=(),
    )


def _d1(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    zid = nodes["z"]
    m = c.node(zid)
    _need(m.kind in _ZC and len(m.outs) == len(m.ins) == 1, "D1 spider shape")
    (w,), (i,) = m.outs, m.ins
    fs = {c.node(nid).ins: (nid, c.node(nid)) for key, nid in nodes.items() if key != "z"}
    _need((w,) in fs, "D1 left chain")
    f1 = fs[(w,)]
    (v,) = f1[1].outs
    _need((v,) in fs, "D1 left chain")
    f2 = fs[(v,)]
    (o,) = f2[1].outs
    new = {n.ins: (nid, n) for nid, n in c.new_nodes.items()}
    _need((i,) in new and len(c.new_nodes) == 3, "D1 right chain")
    g1 = new[(i,)]
    (v2,) = g1[1].outs
    _need((v2,) in new, "D1 right chain")
    g2 = new[(v2,)]
    (w2,) = g2[1].outs
    _need((w2,) in new, "D1 right spider")
    mid, m2 = new[(w2,)]
    _need(m2.kind in _ZC and m2.outs == (o,), "D1 right spider")
    _need(all(n.kind == "F" for n in (f1[1], f2[1], g1[1], g2[1])), "D1 Fourier boxes")
    if m.kind == m2.kind == "Z" and m.ph == m2.ph == 0:
        hc = f"(by intro k _; simp [zc, {c.ex.unfold}, Φ, ex_zero])"
    else:
        d_expr = c.ex.dim_exprs[m.dim]
        _need(d_expr.is_Integer, "coefficients at a concrete dimension")
        d = int(d_expr)
        cases = []
        for k in range(d):
            r = (d - k) % d
            body = _coef_case(
                c,
                _zc_terms(c, m2, k)[0],
                _zc_terms(c, m, r)[0],
                _pair_rewrites(c, [(m2, k), (m, r)]),
            )
            cases.append(
                f"· simp only [show {c.env}.dimv {m.dim} = {d} from rfl, Nat.reduceSub, "
                f"Nat.reduceMod, zc]; {body}"
            )
        lines = "\n    ".join(cases)
        hc = (
            f"(by\n    intro k hk\n    simp only [{c.ex.unfold}, Δ] at hk\n    interval_cases k\n"
            f"    {lines})"
        )
    lemma = (
        f"zxwD1 {c.env} {m.dim} {i} {o} {w} {v} {v2} {w2} {_zc(m)} {_zc(m2)} IFACE "
        f"{_positive()} (by decide) (by decide) rfl rfl rfl rfl (by decide) "
        f"{_chks_all(4)} {_chks(2)} {hc}"
    )
    return _Spec((zid, f1[0], f2[0]), [g1, g2, (mid, m2)], lemma, i_l=(w, v), i_r=(v2, w2))


def _rev_coef_hyp(c: _Ctx, m2: LNode, m: LNode) -> str:
    """A proof of ``∀ k < E.dimv dz, zc E m2 k = zc E m ((E.dimv dz - k) % E.dimv dz)``."""
    if m.kind == m2.kind == "Z" and m.ph == m2.ph == 0:
        return f"(by intro k _; simp [zc, {c.ex.unfold}, Φ, ex_zero])"
    d_expr = c.ex.dim_exprs[m.dim]
    _need(d_expr.is_Integer, "coefficients at a concrete dimension")
    d = int(d_expr)
    cases = []
    for k in range(d):
        r = (d - k) % d
        body = _coef_case(
            c,
            _zc_terms(c, m2, k)[0],
            _zc_terms(c, m, r)[0],
            _pair_rewrites(c, [(m2, k), (m, r)]),
        )
        cases.append(
            f"· simp only [show {c.env}.dimv {m.dim} = {d} from rfl, Nat.reduceSub, "
            f"Nat.reduceMod, zc]; {body}"
        )
    lines = "\n    ".join(cases)
    return (
        f"(by\n    intro k hk\n    simp only [{c.ex.unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {lines})"
    )


def _f2_chains(
    spider: LNode, fs: Mapping[NodeId, LNode], into: bool
) -> tuple[list[tuple[int, int, int]], list[tuple[NodeId, LNode]]]:
    """The chains F ; F on ``spider``'s legs among ``fs``: into the spider as (start, inner, leg),
    out of it as (leg, inner, end); and their nodes in chain order."""
    by_out = {n.outs: (nid, n) for nid, n in fs.items() if n.kind == "F"}
    by_in = {n.ins: (nid, n) for nid, n in fs.items() if n.kind == "F"}
    chains, chain_nodes = [], []
    for leg in spider.labels():
        if into and (leg,) in by_out:
            f2 = by_out[(leg,)]
            (a,) = f2[1].ins
            _need((a,) in by_out, "F ; F chain")
            f1 = by_out[(a,)]
            chains.append((f1[1].ins[0], a, leg))
            chain_nodes += [f1, f2]
        elif not into and (leg,) in by_in:
            f1 = by_in[(leg,)]
            (a,) = f1[1].outs
            _need((a,) in by_in, "F ; F chain")
            f2 = by_in[(a,)]
            chains.append((leg, a, f2[1].outs[0]))
            chain_nodes += [f1, f2]
    _need(2 * len(chains) == len([n for n in fs.values() if n.kind == "F"]), "F ; F chains")
    return chains, chain_nodes


def _qf_d1_lemma(c: _Ctx, m: LNode, m2: LNode, cl: Sequence[Any], cr: Sequence[Any]) -> str:
    """qfD1 for ``m`` with input chains ``cl`` and ``m2`` with output chains ``cr``."""

    def trip(xs: Sequence[tuple[int, int, int]]) -> str:
        return "[" + ", ".join(f"({a}, {b}, {e})" for a, b, e in xs) + "]"

    os_ = [o for _, _, o in cr]
    is_ = [i for i, _, _ in cl]
    return (
        f"qfD1 {c.env} {m.dim} {_zc(m)} {_zc(m2)} {_list(os_)} {_list(is_)} {trip(cl)} "
        f"{trip(cr)} IFACE {_positive()} (by decide) (by decide) rfl rfl (by decide) "
        f"rfl (by decide) rfl (by decide) (by decide) (by decide) {_chks(1)} (by decide) "
        f"(by decide) (by decide) {_chks(1)} {_CHK} {_rev_coef_hyp(c, m2, m)}"
    )


def _qf_d1(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    zid = nodes["z"]
    m = c.node(zid)
    _need(m.kind in _ZC, "D1 spider shape")
    left = {nid: c.node(nid) for key, nid in nodes.items() if key != "z"}
    _need(len(left) == len(nodes) - 1, "D1 left nodes")
    zs = [(nid, n) for nid, n in c.new_nodes.items() if n.kind in _ZC]
    _need(len(zs) == 1, "D1 right spider")
    ((mid, m2),) = zs
    rest = {nid: n for nid, n in c.new_nodes.items() if nid != mid}
    if c.step.rule_name.endswith("_converse"):
        cr, l_nodes = _f2_chains(m, left, into=False)
        cl, r_nodes = _f2_chains(m2, rest, into=True)
        lemma = f"LocalEq.symm' ({_qf_d1_lemma(c, m2, m, cl, cr)})"
        i_l = [s_ for s_, _, _ in cr] + [a for _, a, _ in cr]
        i_r = [e for _, _, e in cl] + [a for _, a, _ in cl]
    else:
        cl, l_nodes = _f2_chains(m, left, into=True)
        cr, r_nodes = _f2_chains(m2, rest, into=False)
        lemma = _qf_d1_lemma(c, m, m2, cl, cr)
        i_l = [e for _, _, e in cl] + [a for _, a, _ in cl]
        i_r = [s_ for s_, _, _ in cr] + [a for _, a, _ in cr]
    return _Spec(
        (zid, *(nid for nid, _ in l_nodes)),
        [(mid, m2), *r_nodes],
        lemma,
        i_l=tuple(i_l),
        i_r=tuple(i_r),
    )


def _parse_v(nodes: Mapping[NodeId, LNode], o: int) -> dict[str, Any]:
    """The V box among ``nodes`` whose pink dot has output ``o``: box, W node, pink dot,
    multipliers (W output, wires, pink input) and node ids in the order of ``vNodes``."""
    pinks = [(nid, n) for nid, n in nodes.items() if n.kind == "X" and n.outs == (o,)]
    _need(len(pinks) == 1, "V box pink dot")
    ((qid, q),) = pinks
    ms, mult_ids, pzs, pxs = [], [], set(), set()
    for v in q.ins:
        xs = [(nid, n) for nid, n in nodes.items() if n.kind == "X" and n.outs == (v,)]
        _need(len(xs) == 1, "V box multiplier")
        ((xid, x),) = xs
        zs = [(nid, n) for nid, n in nodes.items() if n.kind == "Z" and n.outs == x.ins]
        _need(len(zs) == 1 and len(zs[0][1].ins) == 1, "V box multiplier")
        ((zid, z),) = zs
        ms.append((z.ins[0], list(x.ins), v))
        mult_ids += [zid, xid]
        pzs.add(z.ph)
        pxs.add(x.ph)
    _need(len(pzs) <= 1 and len(pxs) <= 1, "V box multiplier phases")
    ws_ = tuple(w for w, _, _ in ms)
    wn = [(nid, n) for nid, n in nodes.items() if n.kind == "W" and n.outs == ws_]
    _need(len(wn) == 1 and len(wn[0][1].ins) == 1, "V box W node")
    ((wid, w),) = wn
    (u,) = w.ins
    boxes = [(nid, n) for nid, n in nodes.items() if n.kind in _ZC and n.outs == (u,)]
    _need(len(boxes) == 1 and len(boxes[0][1].ins) == 1, "V box front")
    ((bid, box),) = boxes
    return {
        "box": box,
        "u": u,
        "i": box.ins[0],
        "pq": q.ph,
        "pz": pzs.pop() if pzs else 0,
        "px": pxs.pop() if pxs else 0,
        "ms": ms,
        "ids": [bid, wid, qid, *mult_ids],
        "nodes": [box, w, q] + [nodes[nid] for nid in mult_ids],
        "labs": [u, *ws_, *(v for _, _, v in ms), *(x for _, wr, _ in ms for x in wr)],
    }


def _ms_text(ms: Sequence[tuple[int, Sequence[int], int]]) -> str:
    return "[" + ", ".join(f"({w}, {_list(wr)}, {v})" for w, wr, v in ms) + "]"


def _box1_hyps(c: _Ctx, box: LNode) -> tuple[str, str]:
    """Proofs that ``box`` has coefficient 1 at 0 and 0 away from 0 and d - 1."""
    d_expr = c.ex.dim_exprs[box.dim]
    _need(d_expr.is_Integer, "a V box at a concrete dimension")
    d = int(d_expr)
    unfold = c.ex.unfold
    cases = []
    for k in range(d):
        if k in (0, d - 1):
            cases.append("· first | exact absurd rfl h0 | (exfalso; omega)")
        else:
            cases.append(f"· {_coef_at(c, k, _zc_terms(c, box, k)[0], sp.Integer(0), [box])}")
    lines = "\n    ".join(cases)
    hbox = (
        f"(by\n    intro k hk h0 h1\n    simp only [{unfold}, Δ] at hk h1\n    interval_cases k\n"
        f"    {lines})"
    )
    h0 = f"(by {_coef_at(c, 0, _zc_terms(c, box, 0)[0], ONE, [box])})"
    return hbox, h0


def _kdec(n: int) -> str:
    return " ".join(["(by decide +kernel)"] * n)


def _vw(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    w2 = c.node(nodes["w"])
    _need(w2.kind == "W" and len(w2.outs) == 2 and len(w2.ins) == 1, "VW W node")
    (mo,), (a, b) = w2.ins, w2.outs
    left = {nid: c.node(nid) for nid in nodes.values() if nid != nodes["w"]}
    v1 = _parse_v(left, mo)
    new = dict(c.new_nodes)
    w1s = [(nid, n) for nid, n in new.items() if n.kind == "W" and n.ins == (v1["i"],)]
    _need(len(w1s) == 1 and len(w1s[0][1].outs) == 2, "VW right W node")
    ((w1id, w1),) = w1s
    p, q = w1.outs
    rest = {nid: n for nid, n in new.items() if nid != w1id}
    v2, v3 = _parse_v(rest, a), _parse_v(rest, b)
    _need(v2["i"] == p and v3["i"] == q, "VW right V boxes")
    lens = [len(wr) for _, wr, _ in v1["ms"]]
    total = sum(lens)
    for v in (v1, v2, v3):
        _phaseless(c, v["nodes"][2])
        for n in v["nodes"][3:]:
            _phaseless(c, n)
    hbox, h0 = _box1_hyps(c, v1["box"])

    def same(m: LNode) -> str:
        if m.ph == v1["box"].ph and m.kind == v1["box"].kind:
            return "(fun _ _ => rfl)"
        return _coef_hyp(c, m, [v1["box"]])

    unfold = c.ex.unfold
    lemma = (
        f"zxwVW {c.env} {w2.dim} {v1['i']} {a} {b} {mo} {v1['u']} {v1['pq']} {v1['pz']} "
        f"{v1['px']} {p} {q} {v2['u']} {v2['pq']} {v2['pz']} {v2['px']} {v3['u']} {v3['pq']} "
        f"{v3['pz']} {v3['px']} {_zc(v1['box'])} {_zc(v2['box'])} {_zc(v3['box'])} "
        f"{_ms_text(v1['ms'])} {_ms_text(v2['ms'])} {_ms_text(v3['ms'])} IFACE "
        f"{_positive()} {_kdec(3)} rfl rfl rfl rfl rfl rfl {_kdec(8)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {hbox} {h0} {same(v2['box'])} "
        f"{same(v3['box'])} {_kdec(4)} _ "
        f"(by simp only [{unfold}, Δ]; norm_num)"
    )
    return _Spec(
        (*v1["ids"], nodes["w"]),
        [
            (w1id, w1),
            *zip(v2["ids"], v2["nodes"], strict=True),
            *zip(v3["ids"], v3["nodes"], strict=True),
        ],
        lemma,
        c.rt(w2.dim) ** (total - 1),
        i_l=(mo, *v1["labs"]),
        i_r=(p, q, *v2["labs"], *v3["labs"]),
    )


def _zv(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    mz = c.node(nodes["z"])
    _need(mz.kind in _ZC and len(mz.outs) == 1 and not mz.ins, "ZV state")
    ((rid, mr),) = c.new_nodes.items()
    _need(mr.kind in _ZC and len(mr.outs) == 1 and not mr.ins, "ZV right state")
    (o,) = mr.outs
    left = {nid: c.node(nid) for nid in nodes.values() if nid != nodes["z"]}
    v = _parse_v(left, o)
    _need(v["i"] == mz.outs[0], "ZV wiring")
    _phaseless(c, v["nodes"][2])
    for n in v["nodes"][3:]:
        _phaseless(c, n)
    box = v["box"]
    d_expr = c.ex.dim_exprs[box.dim]
    _need(d_expr.is_Integer, "a V box at a concrete dimension")
    d = int(d_expr)
    hbox, h0 = _box1_hyps(c, box)
    hd1 = (
        f"(by rw [show {c.env}.dimv {box.dim} - 1 = {d - 1} from rfl]; "
        f"{_coef_at(c, d - 1, _zc_terms(c, box, d - 1)[0], ONE, [box])})"
    )
    hz0 = f"(by {_coef_at(c, 0, _zc_terms(c, mz, 0)[0], ONE, [mz])})"
    unfold = c.ex.unfold
    cases = []
    for k in range(d):
        rhs = ONE if k == 0 else _zc_terms(c, mz, d - 1)[0]
        pairs = [(mr, k)] if k == 0 else [(mr, k), (mz, d - 1)]
        body = _coef_case(c, _zc_terms(c, mr, k)[0], rhs, _pair_rewrites(c, pairs))
        cases.append(
            f"· simp only [show {c.env}.dimv {box.dim} = {d} from rfl, Nat.reduceSub, "
            f"if_true, if_false, OfNat.ofNat_ne_zero, one_ne_zero, zc]; {body}"
        )
    lines = "\n    ".join(cases)
    hr = (
        f"(by\n    intro k hk\n    simp only [{unfold}, Δ] at hk\n    interval_cases k\n"
        f"    {lines})"
    )
    total = sum(len(wr) for _, wr, _ in v["ms"])
    lemma = (
        f"zxwZV {c.env} {box.dim} {mz.outs[0]} {v['u']} {o} {v['pq']} {v['pz']} {v['px']} "
        f"{_zc(mz)} {_zc(box)} {_zc(mr)} {_ms_text(v['ms'])} IFACE {_kdec(4)} "
        f"rfl rfl rfl rfl rfl rfl {_kdec(4)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {hbox} {h0} {hz0} {_kdec(1)} {hr} {hd1} "
        f"{_kdec(1)} _ (by simp only [{unfold}, Δ]; norm_num)"
    )
    return _Spec(
        (nodes["z"], *v["ids"]),
        [(rid, mr)],
        lemma,
        Inv(c.rt(box.dim)) ** (total - 1),
        i_l=(mz.outs[0], *v["labs"]),
        i_r=(),
    )


def _parse_va(c: _Ctx, nodes: Mapping[NodeId, LNode]) -> dict[str, Any]:
    """The VA chains among ``nodes``: W node, pink dot, and per chain (W output, box,
    multiplier) with node ids in the order of the ``zxwVA`` left side."""
    ws = [(nid, n) for nid, n in nodes.items() if n.kind == "W"]
    _need(len(ws) == 1 and len(ws[0][1].ins) == 1, "VA W node")
    ((wid, w),) = ws
    fed = {x for n in nodes.values() for x in n.ins}
    pinks = [
        (nid, n)
        for nid, n in nodes.items()
        if n.kind == "X" and len(n.outs) == 1 and n.outs[0] not in fed
    ]
    _need(len(pinks) == 1, "VA pink dot")
    ((qid, q),) = pinks
    cs, ids, pzs, pxs = [], [wid, qid], set(), set()
    for v in q.ins:
        xs = [(nid, n) for nid, n in nodes.items() if n.kind == "X" and n.outs == (v,)]
        _need(len(xs) == 1, "VA multiplier")
        ((xid, x),) = xs
        zs = [(nid, n) for nid, n in nodes.items() if n.kind == "Z" and n.outs == x.ins]
        _need(len(zs) == 1 and len(zs[0][1].ins) == 1, "VA multiplier")
        ((zid, z),) = zs
        (t,) = z.ins
        bs = [(nid, n) for nid, n in nodes.items() if n.kind in _ZC and n.outs == (t,)]
        _need(len(bs) == 1 and len(bs[0][1].ins) == 1, "VA chain box")
        ((bid, b),) = bs
        cs.append((b.ins[0], b, (t, list(x.ins), v)))
        ids += [bid, zid, xid]
        pzs.add(z.ph)
        pxs.add(x.ph)
        _phaseless(c, z)
        _phaseless(c, x)
    _need(tuple(cw for cw, _, _ in cs) == w.outs, "VA chain order")
    _need(len(pzs) == 1 and len(pxs) == 1, "VA multiplier phases")
    _phaseless(c, q)
    return {
        "w": w,
        "q": q,
        "cs": cs,
        "pz": pzs.pop(),
        "px": pxs.pop(),
        "ids": ids,
        "labs": [
            *(cw for cw, _, _ in cs),
            *(m[2] for _, _, m in cs),
            *(m[0] for _, _, m in cs),
            *(x for _, _, m in cs for x in m[1]),
        ],
    }


def _each(proofs: Sequence[str]) -> str:
    """A proof of ``∀ c ∈ cs, P c`` for a literal ``cs`` from one proof per element."""
    out = "(List.forall_mem_nil _)"
    for pr in reversed(proofs):
        out = f"(List.forall_mem_cons.2 ⟨{pr}, {out}⟩)"
    return out


def _va_hyps(c: _Ctx, cs: Sequence[tuple[int, LNode, Any]], box: LNode, a: LNode) -> str:
    """Proofs of the box, chain and ``A`` coefficient hypotheses of ``zxwVA`` and ``qfVA``."""
    d_expr = c.ex.dim_exprs[box.dim]
    _need(d_expr.is_Integer, "a V box at a concrete dimension")
    d = int(d_expr)
    hbox, h0 = _box1_hyps(c, box)
    env, dz = c.env, box.dim
    h1 = (
        f"(by rw [show {env}.dimv {dz} - 1 = {d - 1} from rfl]; "
        f"{_coef_at(c, d - 1, _zc_terms(c, box, d - 1)[0], ONE, [box])})"
    )
    hb0 = _each([f"(by {_coef_at(c, 0, _zc_terms(c, b, 0)[0], ONE, [b])})" for _, b, _ in cs])
    hbc = _each([_box1_hyps(c, b)[0] for _, b, _ in cs])
    ha0 = f"(by {_coef_at(c, 0, _zc_terms(c, a, 0)[0], ONE, [a])})"
    hac = []
    for _, b, m in cs:
        k = (len(m[1]) * (d - 1)) % d
        body = _coef_case(
            c,
            _zc_terms(c, b, d - 1)[0],
            _zc_terms(c, a, k)[0],
            _pair_rewrites(c, [(b, d - 1), (a, k)]),
        )
        hac.append(
            f"(by simp only [show {env}.dimv {dz} = {d} from rfl, List.length_cons, "
            f"List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, zc]; "
            f"{body})"
        )
    return f"{hbox} {h0} {h1} {hb0} {hbc} {ha0} {_each(hac)}"


def _cs_text(cs: Sequence[tuple[int, LNode, Any]]) -> str:
    return (
        "["
        + ", ".join(f"({cw}, {_zc(b)}, ({m[0]}, {_list(m[1])}, {m[2]}))" for cw, b, m in cs)
        + "]"
    )


def _va_lemma(c: _Ctx, va: dict[str, Any], v: dict[str, Any], a: LNode) -> str:
    w, q, cs = va["w"], va["q"], va["cs"]
    _phaseless(c, v["nodes"][2])
    for n in v["nodes"][3:]:
        _phaseless(c, n)
    return (
        f"zxwVA {c.env} {w.dim} {w.ins[0]} {q.outs[0]} {q.ph} {va['pz']} {va['px']} {v['u']} "
        f"{v['nodes'][2].outs[0]} {v['pq']} {v['pz']} {v['px']} {_cs_text(cs)} {_zc(v['box'])} "
        f"{_zc(a)} {_ms_text(v['ms'])} IFACE {_kdec(6)} {_kdec(2)} {_kdec(1)} rfl rfl "
        f"{_kdec(1)} rfl rfl {_kdec(4)} (by intro ph hph; fin_cases hph <;> phz) "
        f"{_va_hyps(c, cs, v['box'], a)} {_kdec(1)}"
    )


def _va(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    chains, vside = (new, left) if conv else (left, new)
    va = _parse_va(c, chains)
    (o,) = va["q"].outs
    az = [(nid, n) for nid, n in vside.items() if n.kind in _ZC and n.outs == (o,)]
    _need(len(az) == 1 and len(az[0][1].ins) == 1, "VA right box")
    ((aid, a),) = az
    rest = {nid: n for nid, n in vside.items() if nid != aid}
    v = _parse_v(rest, a.ins[0])
    _need(v["i"] == va["w"].ins[0], "VA wiring")
    lemma = _va_lemma(c, va, v, a)
    v_ids, v_labs = (*v["ids"], aid), (a.ins[0], *v["labs"])
    if conv:
        return _Spec(
            v_ids,
            [(nid, new[nid]) for nid in va["ids"]],
            f"LocalEq.symm' ({lemma})",
            i_l=v_labs,
            i_r=tuple(va["labs"]),
        )
    return _Spec(
        tuple(va["ids"]),
        [*zip(v["ids"], v["nodes"], strict=True), (aid, a)],
        lemma,
        i_l=tuple(va["labs"]),
        i_r=v_labs,
    )


def _qf_va(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    chains, rside = (new, left) if conv else (left, new)
    va = _parse_va(c, chains)
    w, cs = va["w"], va["cs"]
    ((u,), (o,)) = w.ins, va["q"].outs

    def one(what: str, ok: Callable[[LNode], bool]) -> tuple[NodeId, LNode]:
        found = [(nid, n) for nid, n in rside.items() if ok(n)]
        _need(len(found) == 1, f"qf_va right {what}")
        return found[0]

    bid, b = one("box", lambda n: n.kind in _ZC and n.ins == (u,) and len(n.outs) == 1)
    (x1,) = b.outs
    mid, km = one("K_-1", lambda n: n.kind == "X" and n.ins == (x1,) and len(n.outs) == 1)
    (x2,) = km.outs
    wid, wt = one(
        "W", lambda n: n.kind == "W" and len(n.outs) == 2 and n.outs[0] == x2 and len(n.ins) == 1
    )
    g, (x3,) = wt.outs[1], wt.ins
    gid, gr = one("green", lambda n: n.kind == "Z" and n.outs == (g,) and not n.ins)
    pid, kp = one("K_1", lambda n: n.kind == "X" and n.ins == (x3,) and len(n.outs) == 1)
    (x4,) = kp.outs
    aid, a = one("box A", lambda n: n.kind in _ZC and n.ins == (x4,) and n.outs == (o,))
    _need(len(rside) == 6, "qf_va right nodes")
    d_expr = c.ex.dim_exprs[w.dim]
    _need(d_expr.is_Integer, "qf_va at a concrete dimension")
    d = int(d_expr)
    total = sum(len(m[1]) for _, _, m in cs)
    unfold = c.ex.unfold
    lemma = (
        f"qfVA {c.env} {w.dim} {u} {o} {va['q'].ph} {va['pz']} {va['px']} {x1} {x2} {x3} {x4} "
        f"{g} {km.ph} {gr.ph} {kp.ph} {d - 1} {_cs_text(cs)} {_zc(b)} {_zc(a)} IFACE "
        f"{_kdec(6)} {_kdec(2)} {_kdec(1)} rfl rfl {_kdec(1)} rfl rfl {_kdec(4)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {_kj_proof(c, km.ph, w.dim, d - 1)} "
        f"{_kdec(1)} {_kj_proof(c, kp.ph, w.dim, 1)} {_va_hyps(c, cs, b, a)} {_kdec(2)} _ "
        f"(by simp only [{unfold}, Δ]; norm_num)"
    )
    r_ids = (bid, mid, wid, gid, pid, aid)
    r_labs = (x1, x2, x3, x4, g)
    if conv:
        s_text = f"((rt ({c.env}.dimv {w.dim}))⁻¹ ^ {total - 1})"
        lemma = lemma.replace(" _ (by simp only", f" {s_text} (by simp only", 1)
        return _Spec(
            r_ids,
            [(nid, new[nid]) for nid in va["ids"]],
            f"LocalEq.flip' ({lemma}) (pow_ne_zero _ (inv_ne_zero (rt_ne _ (by decide +kernel)))) "
            f"_ (by simp only [{unfold}, Δ]; norm_num)",
            c.rt(w.dim) ** (total - 1),
            i_l=r_labs,
            i_r=tuple(va["labs"]),
        )
    return _Spec(
        tuple(va["ids"]),
        [(nid, new[nid]) for nid in r_ids],
        lemma,
        Inv(c.rt(w.dim)) ** (total - 1),
        i_l=tuple(va["labs"]),
        i_r=r_labs,
    )


def _kz(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    lside, rside = (new, left) if conv else (left, new)
    ws_ = [(nid, n) for nid, n in lside.items() if n.kind == "W" and len(n.ins) == 1]
    _need(len(ws_) == 1, "KZ W node")
    ((wid, w),) = ws_
    (x0,) = w.ins
    o0, wouts = w.outs[0], w.outs[1:]

    def one(nodes: Mapping[NodeId, LNode], what: str, ok: Callable[[LNode], bool]) -> NodeId:
        found = [nid for nid, n in nodes.items() if ok(n)]
        _need(len(found) == 1, f"KZ {what}")
        return found[0]

    kid = one(lside, "K_1 state", lambda n: n.kind == "X" and n.outs == (x0,) and not n.ins)

    def green(wl: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and len(n.ins) == 2 and n.ins[0] == wl

    def mult_z(m: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and n.outs == (m,)

    def mult_x(ws: tuple[int, ...]) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.outs == ws and len(n.ins) == 1

    cs: list[tuple[int, int, list[int], int, int, tuple[NodeId, ...], tuple[LNode, ...]]] = []
    for wl in wouts:
        gid = one(lside, "green dot", green(wl))
        g = lside[gid]
        m = g.ins[1]
        zid = one(lside, "multiplier", mult_z(m))
        z = lside[zid]
        xid = one(lside, "multiplier", mult_x(z.ins))
        x = lside[xid]
        _need(len(g.outs) == 1, "KZ green dot")
        cs.append((wl, x.ins[0], list(z.ins), m, g.outs[0], (xid, zid, gid), (x, z, g)))
    qs = tuple(q for _, q, _, _, _, _, _ in cs)
    qid = one(lside, "pink dot", lambda n: n.kind == "X" and n.outs == qs and not n.ins)
    q = lside[qid]
    _need(len(lside) == 3 + 3 * len(cs), "KZ left nodes")
    pxs = {n[0].ph for *_, n in cs}
    pzs = {n[1].ph for *_, n in cs}
    pgs = {n[2].ph for *_, n in cs}
    _need(len(pxs) == len(pzs) == len(pgs) == 1, "KZ chain phases")
    px, pz, pg = pxs.pop(), pzs.pop(), pgs.pop()

    def state(o: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and n.outs == (o,) and not n.ins

    k2id = one(rside, "right K_1 state", state(o0))
    sids = [one(rside, "right pink state", state(t[4])) for t in cs]
    _need(len(rside) == 1 + len(cs), "KZ right nodes")
    pq2s = {rside[sid].ph for sid in sids}
    _need(len(pq2s) <= 1, "KZ right phases")
    k1, k2 = lside[kid], rside[k2id]
    pq2 = pq2s.pop() if pq2s else q.ph
    for n in (q, *(t for *_, ns in cs for t in ns), *(rside[sid] for sid in sids)):
        _phaseless(c, n)
    total = len(cs) + sum(len(t[2]) for t in cs)
    _need(total >= 2, "KZ size")
    cs_text = "[" + ", ".join(f"({t[0]}, {t[1]}, {_list(t[2])}, {t[3]}, {t[4]})" for t in cs) + "]"
    unfold = c.ex.unfold
    s_arg = "_"
    if conv:
        s_arg = f"((rt ({c.env}.dimv {w.dim}))⁻¹ ^ {total - 2})"
    lemma = (
        f"zxwKZ {c.env} {w.dim} {x0} {o0} {k1.ph} {q.ph} {px} {pz} {pg} {k2.ph} {pq2} {cs_text} "
        f"IFACE {_kdec(8)} {_kj_proof(c, k1.ph, w.dim, 1)} {_kj_proof(c, k2.ph, w.dim, 1)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {_kdec(2)} {s_arg} "
        f"(by simp only [{unfold}, Δ]; norm_num)"
    )
    l_ids = (kid, wid, qid, *(i for t in cs for i in t[5]))
    l_labs = (x0, *(v for t in cs for v in (t[0], t[1])), *(v for t in cs for v in (t[3], *t[2])))
    r_ids = (k2id, *sids)
    if conv:
        return _Spec(
            r_ids,
            [(nid, new[nid]) for nid in l_ids],
            f"LocalEq.flip' ({lemma}) (pow_ne_zero _ (inv_ne_zero (rt_ne _ (by decide +kernel)))) "
            f"_ (by simp only [{unfold}, Δ]; norm_num)",
            c.rt(w.dim) ** (total - 2),
            i_l=(),
            i_r=l_labs,
        )
    return _Spec(
        l_ids,
        [(nid, new[nid]) for nid in r_ids],
        lemma,
        Inv(c.rt(w.dim)) ** (total - 2),
        i_l=l_labs,
        i_r=(),
    )


def _ww_core(
    nodes: Mapping[NodeId, LNode],
) -> tuple[dict[NodeId, LNode], list[tuple[NodeId, LNode]]]:
    """The nodes of one WW side without its identity Z spiders, and those spiders."""
    ids = [(nid, n) for nid, n in nodes.items() if n.kind == "Z" and len(n.ins) == len(n.outs) == 1]
    return {nid: n for nid, n in nodes.items() if (nid, n) not in ids}, ids


def _ww_idents(
    ids: list[tuple[NodeId, LNode]], core: Mapping[NodeId, LNode]
) -> dict[int, tuple[int, NodeId, LNode]]:
    """Each identity Z spider of a WW side by its core label: the boundary label, id, node."""
    used = {lab for m in core.values() for lab in m.labels()}
    ident: dict[int, tuple[int, NodeId, LNode]] = {}
    for nid, n in ids:
        if n.ins[0] in used and n.outs[0] not in used:
            ident[n.ins[0]] = (n.outs[0], nid, n)
        elif n.outs[0] in used and n.ins[0] not in used:
            ident[n.outs[0]] = (n.ins[0], nid, n)
        else:
            raise NetUnsupported("WW identity")
    return ident


def _ww_wrap(
    lemma: str, ident: Mapping[int, tuple[int, NodeId, LNode]], side: list[LNode], how: str, dz: int
) -> tuple[str, list[LNode], list[int]]:
    """``lemma`` with every identity of ``ident`` inserted on one side by ``LocalEq.{how}``."""
    added = []
    for a, (x, _nid, n) in ident.items():
        f = _ren([(x, a)])
        side = [m.rename(f) for m in side]
        hpq = "(Or.inl ⟨rfl, rfl⟩)" if n.outs[0] == x else "(Or.inr ⟨rfl, rfl⟩)"
        lemma = (
            f"LocalEq.{how} ({lemma}) {dz} {n.outs[0]} {n.ins[0]} {x} {a} {n.ph} {hpq} "
            f"{_chks(7)} (by phz) {_nodes(side)} rfl"
        )
        side = [*side, n]
        added.append(a)
    return lemma, side, added


def _ww(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    lraw, rraw = (new, left) if conv else (left, new)
    lside, l_ids_ = _ww_core(lraw)
    rside, r_ids_ = _ww_core(rraw)
    _need(not (l_ids_ if not conv else r_ids_), "WW identity on the matched side")
    for n in (*lraw.values(), *rraw.values()):
        _need(n.kind in ("W", "Z"), "WW node kinds")
        if n.kind == "W":
            _need(n.ph == 0 and len(n.ins) == 1, "WW W node")
        else:
            _phaseless(c, n)
    dims = {n.dim for n in (*lraw.values(), *rraw.values())}
    _need(len(dims) == 1, "WW dimensions")
    (dz,) = dims
    lw = {nid: n for nid, n in lside.items() if n.kind == "W"}
    lg = {nid: n for nid, n in lside.items() if n.kind == "Z"}
    _need(
        len(lw) == 3 and all(len(g.ins) == 2 and len(g.outs) == 1 for g in lg.values()), "WW left"
    )
    ins = [n.ins[0] for n in lw.values()]
    pid = next((nid for nid, n in lw.items() if ins.count(n.ins[0]) == 1), None)
    _need(pid is not None, "WW pair")
    assert pid is not None
    p = lw[pid]
    (u,) = p.ins
    pair = [nid for nid in lw if nid != pid]
    _need(lw[pair[0]].ins == lw[pair[1]].ins, "WW pair")
    g_by1 = {g.ins[1]: gid for gid, g in lg.items()}
    ws = [nid for nid in pair if all(o in g_by1 for o in lw[nid].outs)]
    ws = [nid for nid in ws if len(lw[nid].outs) == len(lg)]
    _need(bool(ws), "WW W node into the green dots")
    wid = ws[-1]
    tid = next(nid for nid in pair if nid != wid)
    w, t = lw[wid], lw[tid]
    (z,) = w.ins
    gids = [g_by1[o] for o in w.outs]
    _need(len(set(gids)) == len(gids) == len(lg), "WW green dots")
    gs = [lg[g] for g in gids]
    _need(p.outs == tuple(g.ins[0] for g in gs), "WW projecting W node")
    ident = _ww_idents(l_ids_ or r_ids_, lside if conv else rside)
    xs = [ident[a][0] if conv and a in ident else a for a in t.outs]
    rw_ = {nid: n for nid, n in rside.items() if n.kind == "W"}
    rg = {nid: n for nid, n in rside.items() if n.kind == "Z"}
    by_y = {g.outs[0]: gid for gid, g in rg.items() if len(g.ins) == 2 and len(g.outs) == 1}
    _need(len(by_y) == len(rg) == len(gs) and all(g.outs[0] in by_y for g in gs), "WW right greens")
    hids = [by_y[g.outs[0]] for g in gs]
    hs = [rg[h] for h in hids]
    pps = [nid for nid, n in rw_.items() if n.ins == (u,)]
    _need(len(pps) == 1, "WW right projecting W node")
    ppid = pps[0]
    _need(rw_[ppid].outs == tuple(h.ins[0] for h in hs), "WW right projecting W node outputs")
    colids = []
    for h in hs:
        found = [nid for nid, n in rw_.items() if nid != ppid and n.ins == (h.ins[1],)]
        _need(len(found) == 1, "WW column")
        colids.append(found[0])
    rest = [nid for nid in rw_ if nid != ppid and nid not in colids]
    row_in = {}
    for nid in rest:
        (lab,) = rw_[nid].ins
        x = ident[lab][0] if not conv and lab in ident else lab
        _need(x not in row_in, "WW rows")
        row_in[x] = nid
    _need(sorted(row_in) == sorted(xs) and len(rest) == len(xs), "WW rows")
    rowids = [row_in[x] for x in xs]
    cols = [rw_[nid].outs for nid in colids]
    for k, rid in enumerate(rowids):
        _need(all(len(col) == len(xs) for col in cols), "WW column lengths")
        _need(rw_[rid].outs == tuple(col[k] for col in cols), "WW crossing")
    gs_text = "[" + ", ".join(f"⟨{g.ins[0]}, {g.ins[1]}, {g.outs[0]}, {g.ph}⟩" for g in gs) + "]"
    cs_text = (
        "["
        + ", ".join(
            f"⟨{h.ins[0]}, {h.ins[1]}, {h.outs[0]}, {h.ph}, {_list(col)}⟩"
            for h, col in zip(hs, cols)
        )
        + "]"
    )
    env = c.env
    lemma = (
        f"zxwWW {env} {dz} {z} {u} {_list(xs)} {gs_text} {cs_text} IFACE {_positive()} "
        f"{_chks(8)} (by intro g hg; fin_cases hg <;> phz) (by intro g hg; fin_cases hg <;> phz) "
        f"{_chks(1)}"
    )
    core_l = [t.rename(_ren([(a, ident[a][0]) for a in ident])) if conv else t, w, p, *gs]
    core_r_rows = [
        rw_[rid].rename(_ren([(lab, ident[lab][0]) for lab in ident])) if not conv else rw_[rid]
        for rid in rowids
    ]
    core_r = [rw_[ppid], *core_r_rows, *(rw_[nid] for nid in colids), *hs]
    i_l = [z, *(v for g in gs for v in g.ins)]
    i_r = [*(v for col in cols for v in col), *(v for h in hs for v in h.ins)]
    lemma, _side, added = _ww_wrap(
        lemma, ident, list(core_l if conv else core_r), "idL" if conv else "idR", dz
    )
    i_side = [*(i_l if conv else i_r), *added]
    if conv:
        order = [tid, wid, pid, *gids, *(nid for _, (_, nid, _) in ident.items())]
        return _Spec(
            (ppid, *rowids, *colids, *hids),
            [(nid, new[nid]) for nid in order],
            f"LocalEq.symm' ({lemma})",
            i_l=tuple(i_r),
            i_r=tuple(i_side),
        )
    order = [ppid, *rowids, *colids, *hids, *(nid for _, (_, nid, _) in ident.items())]
    return _Spec(
        (tid, wid, pid, *gids),
        [(nid, new[nid]) for nid in order],
        lemma,
        i_l=tuple(i_l),
        i_r=tuple(i_side),
    )


def _qf_ww(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    lraw, rraw = (new, left) if conv else (left, new)
    lside, l_ids_ = _ww_core(lraw)
    rside, r_ids_ = _ww_core(rraw)
    _need(not (l_ids_ if not conv else r_ids_), "qf_ww identity on the matched side")
    for n in (*lraw.values(), *rraw.values()):
        _need(n.kind in ("W", "Z"), "qf_ww node kinds")
        if n.kind == "W":
            _need(n.ph == 0 and len(n.ins) == 1, "qf_ww W node")
        else:
            _phaseless(c, n)
    dims = {n.dim for n in (*lraw.values(), *rraw.values())}
    _need(len(dims) == 1, "qf_ww dimensions")
    (dz,) = dims
    _need(len(lside) == 2 and all(n.kind == "W" for n in lside.values()), "qf_ww left")
    rg = {nid: n for nid, n in rside.items() if n.kind == "Z" and len(n.outs) == 2}
    effs = [nid for nid, n in rside.items() if n.kind == "Z" and not n.outs and len(n.ins) == 1]
    _need(len(effs) == 1, "qf_ww green effect")
    eid = effs[0]
    eff = rside[eid]
    by_y = {g.outs[0]: gid for gid, g in rg.items() if len(g.ins) == 1}
    _need(len(by_y) == len(rg), "qf_ww green dots")
    pair = list(lside)
    _need(lside[pair[0]].ins == lside[pair[1]].ins, "qf_ww pair")
    ws = [nid for nid in pair if sorted(lside[nid].outs) == sorted(by_y)]
    _need(bool(ws), "qf_ww W node")
    wid = ws[-1]
    tid = next(nid for nid in pair if nid != wid)
    w, t = lside[wid], lside[tid]
    (z,) = w.ins
    hids = [by_y[y] for y in w.outs]
    hs = [rg[h] for h in hids]
    rw_ = {nid: n for nid, n in rside.items() if n.kind == "W"}
    sids = [nid for nid, n in rw_.items() if n.ins == eff.ins]
    _need(len(sids) == 1, "qf_ww W node on the effect")
    sid = sids[0]
    _need(rw_[sid].outs == tuple(h.outs[1] for h in hs), "qf_ww W node outputs")
    colids = []
    for h in hs:
        found = [nid for nid, n in rw_.items() if nid != sid and n.ins == (h.ins[0],)]
        _need(len(found) == 1, "qf_ww column")
        colids.append(found[0])
    ident = _ww_idents(l_ids_ or r_ids_, lside if conv else rside)
    xs = [ident[a][0] if conv and a in ident else a for a in t.outs]
    rest = [nid for nid in rw_ if nid != sid and nid not in colids]
    row_in = {}
    for nid in rest:
        (lab,) = rw_[nid].ins
        x = ident[lab][0] if not conv and lab in ident else lab
        _need(x not in row_in, "qf_ww rows")
        row_in[x] = nid
    _need(sorted(row_in) == sorted(xs) and len(rest) == len(xs), "qf_ww rows")
    rowids = [row_in[x] for x in xs]
    cols = [rw_[nid].outs for nid in colids]
    _need(all(len(col) == len(xs) for col in cols), "qf_ww column lengths")
    for k, rid in enumerate(rowids):
        _need(rw_[rid].outs == tuple(col[k] for col in cols), "qf_ww crossing")
    cs_text = (
        "["
        + ", ".join(
            f"⟨{h.outs[0]}, {h.outs[1]}, {h.ins[0]}, {h.ph}, {_list(col)}⟩"
            for h, col in zip(hs, cols)
        )
        + "]"
    )
    (e,) = eff.ins
    lemma = (
        f"qfWW {c.env} {dz} {z} {e} {eff.ph} {_list(xs)} {cs_text} IFACE {_positive()} "
        f"{_chks(6)} (by intro g hg; fin_cases hg <;> phz) (by phz) {_chks(1)}"
    )
    back = _ren([(a, x) for a, (x, _, _) in ident.items()])
    core_l = [t.rename(back) if conv else t, w]
    rows = [rw_[rid] if conv else rw_[rid].rename(back) for rid in rowids]
    core_r = [*rows, rw_[sid], eff, *(rw_[nid] for nid in colids), *hs]
    i_l = [z]
    i_r = [*(v for col in cols for v in col), e, *(v for h in hs for v in (h.outs[1], h.ins[0]))]
    lemma, _side, added = _ww_wrap(
        lemma, ident, list(core_l if conv else core_r), "idL" if conv else "idR", dz
    )
    extra = [nid for _, (_, nid, _) in ident.items()]
    if conv:
        return _Spec(
            (*rowids, sid, eid, *colids, *hids),
            [(nid, new[nid]) for nid in (tid, wid, *extra)],
            f"LocalEq.symm' ({lemma})",
            i_l=tuple(i_r),
            i_r=(*i_l, *added),
        )
    return _Spec(
        (tid, wid),
        [(nid, new[nid]) for nid in (*rowids, sid, eid, *colids, *hids, *extra)],
        lemma,
        i_l=tuple(i_l),
        i_r=(*i_r, *added),
    )


def _qf_hd(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    ns, fside = (new, left) if conv else (left, new)

    def one(what: str, ok: Callable[[LNode], bool]) -> NodeId:
        found = [nid for nid, n in ns.items() if ok(n)]
        _need(len(found) == 1, f"qf_hd {what}")
        return found[0]

    def k1_ok(n: LNode) -> bool:
        return (
            n.kind == "X"
            and not n.ins
            and len(n.outs) == 1
            and any(m.kind == "W" and m.ins == n.outs for m in ns.values())
        )

    kid = one("K_1 state", k1_ok)
    (x0,) = ns[kid].outs
    wid = one("W node", lambda n: n.kind == "W" and n.ins == (x0,))
    w = ns[wid]

    def green(wl: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and len(n.ins) == 2 and n.ins[1] == wl

    def outs_is(kind: str, outs: tuple[int, ...], n_ins: int | None) -> Callable[[LNode], bool]:
        return lambda n: (
            n.kind == kind and n.outs == outs and (n_ins is None or len(n.ins) == n_ins)
        )

    def ins_is(kind: str, ins: tuple[int, ...]) -> Callable[[LNode], bool]:
        return lambda n: n.kind == kind and n.ins == ins and len(n.outs) == 1

    def wt_ok(z: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "W" and len(n.outs) == 2 and n.outs[1] == z and len(n.ins) == 1

    chains: list[tuple[tuple[int, ...], tuple[NodeId, ...], tuple[LNode, ...]]] = []
    for wl in w.outs:
        gid = one("green dot", green(wl))
        m, y = ns[gid].ins[0], ns[gid].outs[0]
        zid = one("multiplier", outs_is("Z", (m,), None))
        ws = ns[zid].ins
        xid = one("multiplier", outs_is("X", ws, 1))
        (t,) = ns[xid].ins
        mid = one("K_-1", ins_is("X", (y,)))
        (z,) = ns[mid].outs
        tid = one("W transpose", wt_ok(z))
        s_, x = ns[tid].outs[0], ns[tid].ins[0]
        rid = one("green state", outs_is("Z", (s_,), 0))
        kcid = one("K_c", ins_is("Z", (x,)))
        (v,) = ns[kcid].outs
        ids = (xid, zid, gid, mid, tid, rid, kcid)
        chains.append(((t, m, wl, y, z, s_, x, v, len(ws), *ws), ids, tuple(ns[i] for i in ids)))
    ts = tuple(ch[0][0] for ch in chains)
    vs = tuple(ch[0][7] for ch in chains)
    topid = one("top pink dot", outs_is("X", ts, 1))
    botid = one("bottom pink dot", ins_is("X", vs))
    top, bot = ns[topid], ns[botid]
    (i,), (o,) = top.ins, bot.outs
    _need(len(ns) == 4 + 7 * len(chains), "qf_hd nodes")
    fs = [(nid, n) for nid, n in fside.items() if n.kind == "F"]
    _need(len(fs) == 1 and len(fside) == 1, "qf_hd Fourier box")
    ((fid, f),) = fs
    _need(f.ins == (i,) and f.outs == (o,), "qf_hd Fourier wiring")
    d_expr = c.ex.dim_exprs[w.dim]
    _need(d_expr.is_Integer, "qf_hd at a concrete dimension")
    d = int(d_expr)
    phases = [{ch[2][k].ph for ch in chains} for k in range(6)]
    _need(all(len(p) == 1 for p in phases), "qf_hd chain phases")
    px, pz, pg, pm, _, pr = (p.pop() for p in phases)
    for n in (top, bot, *(ch[2][k] for ch in chains for k in (0, 1, 2, 5))):
        _phaseless(c, n)
    cs_text = (
        "["
        + ", ".join(
            f"⟨{ch[0][0]}, {_list(ch[0][9:])}, {ch[0][1]}, {ch[0][2]}, {ch[0][3]}, {ch[0][4]}, "
            f"{ch[0][5]}, {ch[0][6]}, {ch[0][7]}, {ch[2][6].ph}⟩"
            for ch in chains
        )
        + "]"
    )
    total = sum(ch[0][8] for ch in chains)
    ex_ = 4 - d - total
    sign = sp.Integer(-1) ** (d + 1)
    base = c.rt(w.dim)
    k = sign * (base**ex_ if ex_ >= 0 else Inv(base) ** (-ex_))
    k_inv = sign * (Inv(base) ** ex_ if ex_ >= 0 else base ** (-ex_))
    hk = _each([_kj_proof(c, ch[2][6].ph, w.dim, (ch[0][8] * (d - 1)) % d) for ch in chains])
    unfold = c.ex.unfold
    sums = (
        "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, "
        "List.length_nil"
    )
    hs = (
        f"(by simp only [{unfold}, Δ, {sums}]; have hr := rt_ne {d} (by norm_num); "
        f"field_simp; ring)"
    )
    s_arg = "_"
    if conv:
        neg = "-" if d % 2 == 0 else ""
        mag = (
            f"rt ({c.env}.dimv {w.dim}) ^ {ex_}"
            if ex_ >= 0
            else (f"(rt ({c.env}.dimv {w.dim}))⁻¹ ^ {-ex_}")
        )
        s_arg = f"({neg}{mag})"
    lemma = (
        f"qfHD {c.env} {w.dim} {x0} {i} {o} {ns[kid].ph} {top.ph} {bot.ph} {px} {pz} {pg} {pm} "
        f"{pr} {d - 1} {cs_text} IFACE {_kdec(8)} {_kj_proof(c, ns[kid].ph, w.dim, 1)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {_kj_proof(c, pm, w.dim, d - 1)} {_kdec(1)} "
        f"{hk} {_kdec(3)} {s_arg} {hs}"
    )
    l_ids = (kid, wid, botid, topid, *(i_ for ch in chains for i_ in ch[1]))
    l_labs = (
        x0,
        *(ch[0][2] for ch in chains),
        *(ch[0][7] for ch in chains),
        *(
            lab
            for ch in chains
            for lab in (ch[0][0], ch[0][1], ch[0][3], ch[0][4], ch[0][5], ch[0][6], *ch[0][9:])
        ),
    )
    if conv:
        return _Spec(
            (fid,),
            [(nid, new[nid]) for nid in l_ids],
            f"LocalEq.flip' ({lemma}) (by have hr := rt_ne ({c.env}.dimv {w.dim}) "
            f"(by decide +kernel); simp [hr]) _ (by simp only [{unfold}, Δ]; norm_num)",
            k_inv,
            i_l=(),
            i_r=l_labs,
        )
    return _Spec(l_ids, [(fid, f)], lemma, k, i_l=l_labs, i_r=())


def _zxw_hd(c: _Ctx) -> _Spec:
    left = {nid: c.node(nid) for nid in dict(c.match.nodes).values()}
    new = dict(c.new_nodes)
    conv = c.step.rule_name.endswith("_converse")
    ns, fside = (new, left) if conv else (left, new)

    def one(what: str, ok: Callable[[LNode], bool]) -> NodeId:
        found = [nid for nid, n in ns.items() if ok(n)]
        _need(len(found) == 1, f"zxw_hd {what}")
        return found[0]

    def is_(
        kind: str,
        ins: tuple[int, ...] | None = None,
        outs: tuple[int, ...] | None = None,
        n_ins: int | None = None,
        n_outs: int | None = None,
    ) -> Callable[[LNode], bool]:
        return lambda n: (
            (n.kind == kind or (kind == "ZC" and n.kind in _ZC))
            and (ins is None or n.ins == ins)
            and (outs is None or n.outs == outs)
            and (n_ins is None or len(n.ins) == n_ins)
            and (n_outs is None or len(n.outs) == n_outs)
        )

    def k1_ok(n: LNode) -> bool:
        return (
            n.kind == "X"
            and not n.ins
            and len(n.outs) == 1
            and any(m.kind == "W" and m.ins == n.outs for m in ns.values())
        )

    kid = one("K_1 state", k1_ok)
    (x0,) = ns[kid].outs
    wid = one("W node", is_("W", ins=(x0,)))
    w = ns[wid]

    def green3(wl: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "Z" and not n.outs and len(n.ins) == 3 and n.ins[1] == wl

    def pink_of(q0: int) -> Callable[[LNode], bool]:
        return lambda n: n.kind == "X" and q0 in n.ins and len(n.outs) == 1

    chains: list[dict[str, Any]] = []
    for wl in w.outs:
        gid = one("green dot", green3(wl))
        m, a = ns[gid].ins[0], ns[gid].ins[2]
        zid = one("multiplier", is_("Z", outs=(m,)))
        ws = ns[zid].ins
        xid = one("multiplier", is_("X", outs=ws, n_ins=1))
        (t,) = ns[xid].ins
        bid = one("M box front", is_("ZC", ins=(a,), n_outs=1))
        (b,) = ns[bid].outs
        mwid = one("M box W node", is_("W", ins=(b,)))
        mw = ns[mwid]
        z0 = one("M box multiplier", is_("Z", ins=(mw.outs[0],)))
        x0id = one("M box multiplier", is_("X", ins=ns[z0].outs, n_outs=1))
        q0 = ns[x0id].outs[0]
        pid = one("M box pink dot", pink_of(q0))
        pm = ns[pid]
        _need(len(pm.ins) == len(mw.outs), "M box size")
        ms, mids = [], []
        for wp, qp in zip(mw.outs, pm.ins, strict=True):
            xp = one("M box multiplier", is_("X", outs=(qp,)))
            zp = one("M box multiplier", is_("Z", ins=(wp,), outs=ns[xp].ins))
            ms.append((wp, list(ns[zp].outs), qp))
            mids += [zp, xp]
        (x,) = pm.outs
        kcid = one("K_c", is_("Z", ins=(x,), n_outs=1))
        (v,) = ns[kcid].outs
        chains.append(
            {
                "t": t,
                "ws": list(ws),
                "m": m,
                "w": wl,
                "a": a,
                "box": ns[bid],
                "b": b,
                "ms": ms,
                "x": x,
                "v": v,
                "pk": ns[kcid].ph,
                "ids": [xid, zid, gid, bid, mwid, pid, *mids, kcid],
                "phases": (
                    ns[xid].ph,
                    ns[zid].ph,
                    ns[gid].ph,
                    pm.ph,
                    {ns[i].ph for i in mids[0::2]},
                    {ns[i].ph for i in mids[1::2]},
                ),
            }
        )
    ts = tuple(ch["t"] for ch in chains)
    vs = tuple(ch["v"] for ch in chains)
    topid = one("top pink dot", is_("X", outs=ts, n_ins=1))
    botid = one("bottom pink dot", is_("X", ins=vs, n_outs=1))
    top, bot = ns[topid], ns[botid]
    (i,), (o,) = top.ins, bot.outs
    _need(len(ns) == 4 + sum(len(ch["ids"]) for ch in chains), "zxw_hd nodes")
    fs = [(nid, n) for nid, n in fside.items() if n.kind == "F"]
    _need(len(fs) == 1 and len(fside) == 1, "zxw_hd Fourier box")
    ((fid, f),) = fs
    _need(f.ins == (i,) and f.outs == (o,), "zxw_hd Fourier wiring")
    d_expr = c.ex.dim_exprs[w.dim]
    _need(d_expr.is_Integer, "zxw_hd at a concrete dimension")
    d = int(d_expr)
    ph: list[set[int]] = [set() for _ in range(6)]
    for ch in chains:
        for k in range(4):
            ph[k].add(ch["phases"][k])
        ph[4] |= ch["phases"][4]
        ph[5] |= ch["phases"][5]
    _need(all(len(p) == 1 for p in ph), "zxw_hd chain phases")
    px, pz, pg, pq2, pz2, px2 = (p.pop() for p in ph)
    for n in (top, bot):
        _phaseless(c, n)
    for ch in chains:
        for nid in ch["ids"][:3] + ch["ids"][5:-1]:
            _phaseless(c, ns[nid])
    cs_text = (
        "["
        + ", ".join(
            f"⟨{ch['t']}, {_list(ch['ws'])}, {ch['m']}, {ch['w']}, {ch['a']}, {_zc(ch['box'])}, "
            f"{ch['b']}, {_ms_text(ch['ms'])}, {ch['x']}, {ch['v']}, {ch['pk']}⟩"
            for ch in chains
        )
        + "]"
    )
    env, dz, unfold = c.env, w.dim, c.ex.unfold
    total = sum(len(ch["ws"]) for ch in chains) + sum(
        len(wr) for ch in chains for _, wr, _ in ch["ms"]
    )
    ex_ = 4 - total
    base = c.rt(dz)
    k = base**ex_ if ex_ >= 0 else Inv(base) ** (-ex_)
    k_inv = Inv(base) ** ex_ if ex_ >= 0 else base ** (-ex_)
    hb0 = _each(
        [f"(by {_coef_at(c, 0, _zc_terms(c, ch['box'], 0)[0], ONE, [ch['box']])})" for ch in chains]
    )
    hb1 = _each(
        [
            f"(by rw [show {env}.dimv {dz} - 1 = {d - 1} from rfl]; "
            f"{_coef_at(c, d - 1, _zc_terms(c, ch['box'], d - 1)[0], ONE, [ch['box']])})"
            for ch in chains
        ]
    )
    hk = _each([_kj_proof(c, ch["pk"], dz, (len(ch["ws"]) * (d - 1)) % d) for ch in chains])
    sums = (
        "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, "
        "List.length_nil"
    )
    hs = (
        f"(by simp only [{unfold}, Δ, {sums}]; have hr := rt_ne {d} (by norm_num); "
        f"field_simp; ring)"
    )
    s_arg = "_"
    if conv:
        s_arg = (
            f"(rt ({env}.dimv {dz}) ^ {ex_})"
            if ex_ >= 0
            else f"((rt ({env}.dimv {dz}))⁻¹ ^ {-ex_})"
        )
    lemma = (
        f"zxwHD {env} {dz} {x0} {i} {o} {ns[kid].ph} {top.ph} {bot.ph} {px} {pz} {pg} {pq2} {pz2} "
        f"{px2} {cs_text} IFACE {_kdec(8)} {_kj_proof(c, ns[kid].ph, dz, 1)} "
        f"(by intro ph hph; fin_cases hph <;> phz) {_kdec(1)} {hb0} {hb1} {_kdec(1)} {hk} "
        f"{_kdec(1)} {s_arg} {hs}"
    )
    l_ids = (kid, wid, botid, topid, *(i_ for ch in chains for i_ in ch["ids"]))
    l_labs = (
        x0,
        *(ch["w"] for ch in chains),
        *(ch["v"] for ch in chains),
        *(
            lab
            for ch in chains
            for lab in (
                ch["t"],
                ch["m"],
                ch["a"],
                ch["x"],
                *ch["ws"],
                ch["b"],
                *(p[0] for p in ch["ms"]),
                *(p[2] for p in ch["ms"]),
                *(e for p in ch["ms"] for e in p[1]),
            )
        ),
    )
    if conv:
        return _Spec(
            (fid,),
            [(nid, new[nid]) for nid in l_ids],
            f"LocalEq.flip' ({lemma}) (by have hr := rt_ne ({env}.dimv {dz}) "
            f"(by decide +kernel); simp [hr]) _ (by simp only [{unfold}, Δ]; norm_num)",
            k_inv,
            i_l=(),
            i_r=l_labs,
        )
    return _Spec(l_ids, [(fid, f)], lemma, k, i_l=l_labs, i_r=())


def _zc_congr(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    n = c.node(nodes["z"])
    ((rid, r),) = c.new_nodes.items()
    _need(n.kind in _ZC and r.kind in _ZC and n.dim == r.dim, "spider shape")
    lemma = (
        f"zcCongr {c.env} {_zc(n)} {_zc(r)} IFACE (by decide) (by decide) rfl (by decide) "
        f"{_coef_hyp(c, r, [n])}"
    )
    return _Spec((nodes["z"],), [(rid, r)], lemma)


def _zc_scalar(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    n = c.node(nodes["z"])
    _need(n.kind in _ZC and not n.outs and not n.ins and not c.new_nodes, "scalar box shape")
    k = c.ex.scalar(c.step.scalar_introduced)
    d_expr = c.ex.dim_exprs[n.dim]
    if not d_expr.is_Integer:
        _need(n.kind == "Z", "a weighted scalar box at a symbolic dimension")
        env = c.env
        if n.ph != 0:
            hs = (
                f"(by simp only [zc, one_mul, {c.ex.unfold}, Δ, Φ]; "
                "refine Finset.sum_congr rfl fun k _ => ?_; "
                "by_cases hk : k = 0 <;> simp [hk] <;> ring_nf)"
            )
            lemma = f"zcScalar {env} {_zc(n)} IFACE _ (by decide) rfl rfl {hs}"
            return _Spec((nodes["z"],), [], lemma, k)
        fam_dimv = " try simp [Fam.dimv, Δ];" if c.ex.family else ""
        fam_rfl = "; try rfl" if c.ex.family else ""
        hs = (
            f"(by have hz : ∀ k < {env}.dimv {n.dim}, ex ({env}.phase {n.ph} k) = 1 := "
            f"{_phaseless(c, n)}; rw [Finset.sum_congr rfl fun k hk => (show zc {env} {_zc(n)} k "
            f"= 1 by simp only [zc, one_mul]; exact hz k (Finset.mem_range.1 hk))]; "
            f"simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; "
            f"try simp only [{c.ex.unfold}, Δ];{fam_dimv} try push_cast; try ring{fam_rfl})"
        )
        lemma = f"zcScalar {env} {_zc(n)} IFACE _ (by decide) rfl rfl {hs}"
        return _Spec((nodes["z"],), [], lemma, k)
    d = int(d_expr)
    total = sp.Add(*(_zc_terms(c, n, j)[0] for j in range(d)))
    body = _coef_case(c, k, total, _coef_rewrites(c, [n], range(d)))
    hs = (
        f"(by dsimp only; rw [show {c.env}.dimv {n.dim} = {d} from rfl]; simp only "
        f"[Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zc]; {body})"
    )
    lemma = f"zcScalar {c.env} {_zc(n)} IFACE _ (by decide) rfl rfl {hs}"
    return _Spec((nodes["z"],), [], lemma, k)


def _zc_ept(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    st, ef = c.node(nodes["p"]), c.node(nodes["z"])
    w = c.wire(c.match.wires[0])
    _need(st.kind == "X" and st.outs == (w,) and not st.ins, "pink state shape")
    _need(ef.kind in _ZC and ef.labels() == (w,), "spider effect shape")
    lemma = (
        f"zcEpt {c.env} {st.ph} {st.dim} {w} {_zc(ef)} IFACE (by decide) rfl (by decide) {_CHK} "
        f"{_positive()} (by phz) (by simp only [zc, {c.ex.unfold}, Φ]; "
        "(try simp only [Ψ]); simp [ex_zero])"
    )
    return _Spec((nodes["p"], nodes["z"]), [], lemma, c.rt(st.dim))


def _zc_zer(c: _Ctx) -> _Spec:
    nodes = dict(c.match.nodes)
    n = c.node(nodes["z"])
    ((rid, r),) = c.new_nodes.items()
    _need(n.kind in _ZC and len(n.labels()) == 1 and r.kind == "X", "zero state shape")
    (o,) = n.labels()
    _need(r.outs == (o,) and not r.ins, "pink state shape")
    lemma = (
        f"zcZer {c.env} {r.ph} {r.dim} {o} {_zc(n)} IFACE (by decide) rfl (by decide) (by decide) "
        f"{_CHK} {_positive()} (by phz) (by zcz)"
    )
    return _Spec((nodes["z"],), [(rid, r)], lemma, Inv(c.rt(r.dim)))


def _z_perm(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    n = c.node(nodes["z"])
    ((rid, r),) = c.new_nodes.items()
    if "ZW" in (n.kind, r.kind):
        return _zc_congr(c)
    _need(n.kind == "Z" and r.kind == "Z" and n.ph == r.ph, "Z shape")
    _need(sorted(n.outs + n.ins) == sorted(r.outs + r.ins), "Z legs permuted")
    lemma = (
        f"zPerm {c.env} {n.ph} {n.dim} {_list(n.outs)} {_list(n.ins)} {_list(r.outs)} "
        f"{_list(r.ins)} IFACE (by decide)"
    )
    return _Spec((nodes["z"],), [(rid, r)], lemma)


def _template_fusion(c: _Ctx) -> _Spec:
    if len(c.match.wires) == 1:
        return _template(_fusion, a_id="a", b_id="b")(c)
    nodes = dict(c.match.nodes)
    na, nb = c.node(nodes["a"]), c.node(nodes["b"])
    _need(not c.deltas and len(c.new_nodes) == 1, "fusion leaves one merged node")
    ((rid, r),) = c.new_nodes.items()
    _need(all(x.kind in _ZC for x in (na, nb, r)), "fusion across kinds")
    _need(na.dim == nb.dim == r.dim, "fusion across dims")
    ws = [c.wire(w) for w in c.match.wires]
    if na.kind == nb.kind == r.kind == "Z":
        hc = _phase_sum(c, r, na, nb)
        last = "revert k hk; phs" if hc == "(by phs)" else f"exact {hc} k hk"
        hc = f"(by intro k hk; simp only [zc, one_mul]; {last})"
    else:
        hc = _coef_hyp(c, r, [na, nb])
    lemma = (
        f"zcFusionN {c.env} {_zc(na)} {_zc(nb)} {_zc(r)} {r.dim} {_list(ws)} IFACE "
        f"(by decide) (by decide) (by decide) rfl rfl rfl (by decide) {ws[0]} (by decide) "
        f"(by decide) (by decide) (by decide) {_chks_all(len(ws))} {hc}"
    )
    return _Spec((nodes["a"], nodes["b"]), [(rid, r)], lemma)


def _chks_all(n: int) -> str:
    """A proof that every wire of a list has the step's dimension."""
    return (
        "(by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; "
        "rcases hw with " + " | ".join(["rfl"] * n) + " <;> chk)"
    )


def _w_aso(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    first, second = c.node(nodes["w1"]), c.node(nodes["w2"])
    w = c.wire(m.wires[0])
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    _need(len(rs) == 2 and len(first.ins) == 1 and second.ins == (w,), "Aso shape")
    i = first.ins[0]
    outer = [x for x in rs if x[1].ins == (i,)]
    inner = [x for x in rs if x[1].ins != (i,)]
    _need(len(outer) == 1 and len(inner) == 1, "Aso right side")
    p1, p2 = outer[0][1], inner[0][1]
    w2 = p2.ins[0]
    o3 = [x for x in first.outs if x != w] + list(second.outs)
    dz = first.dim
    lemma = (
        f"wAso {c.env} {dz} {w} {w2} {i} {_list(first.outs)} {_list(second.outs)} "
        f"{_list(p1.outs)} {_list(p2.outs)} {_list(o3)} IFACE {_chks(6)} {_positive()} "
        f"{_chks(7)}"
    )
    return _Spec((nodes["w1"], nodes["w2"]), [outer[0], inner[0]], lemma)


def _kj_proof(c: _Ctx, ph: int, dz: int, j: int) -> str:
    """A proof of ``∀ q < E.dimv dz, ex (E.phase ph q) = om (E.dimv dz) ^ (q * j)`` at a
    concrete dimension: one ``ex_of`` per index; ``simp`` for the zero phase at ``j = 0``."""
    if ph == 0 and j == 0:
        return f"(by intro q _; simp [{c.ex.unfold}, Φ, ex_zero])"
    d_expr = c.ex.dim_exprs[dz]
    if not d_expr.is_Integer:
        _need(ph != 0, "K_j phases written entry by entry")
        entries, rule = c.ex.phase_specs[ph]
        _need(
            not entries and rule is not None and simplify(rule - j * INDEX / d_expr) == 0,
            f"phase is not K_{j}",
        )
        return (
            f"(by\n    intro q hq\n    rw [om_eq_ex]\n    simp only [{c.ex.unfold}, Φ, Δ]\n"
            "    split_ifs with h\n    · subst h; simp\n    · push_cast; ring_nf)"
        )
    _need(d_expr.is_Integer, "K_j phases at a concrete dimension")
    d = int(d_expr)
    entries, rule = c.ex.phase_specs[ph]
    _need(rule is None, "K_j phases written entry by entry")
    cases = [f"· simp [{c.ex.unfold}, Φ, ex_zero]"]
    for q in range(1, d):
        turns = exact(entries.get(q, sp.Integer(0)))
        z = turns - sp.Rational(q * j, d)
        _need(bool(z.is_Integer), f"phase at {q} is not {q * j}/{d} turns")
        cases.append(
            f"· exact ex_of {d} {q * j} ({int(z)}) (by norm_num) (by norm_num [{c.ex.unfold}, Φ])"
        )
    body = "\n    ".join(cases)
    return (
        f"(by\n    intro q hq\n    simp only [{c.ex.unfold}, Δ] at hq\n"
        f"    interval_cases q\n    {body})"
    )


def _k_copy(c: _Ctx) -> _Spec:
    m = c.match
    nodes = dict(m.nodes)
    st, sp_ = c.node(nodes["p"]), c.node(nodes["g"])
    w = c.wire(m.wires[0])
    _need(st.kind == "X" and st.outs == (w,) and not st.ins and sp_.ins == (w,), "K0 shape")
    rs = [(nid, c.new_nodes[nid]) for nid in c.step.new_node_ids]
    phs = {n.ph for _, n in rs}
    _need(len(phs) == 1, "new states differ")
    cph = phs.pop()
    j = int(sp.Integer(dict(m.bindings)["j"]))
    dz, n = st.dim, len(sp_.outs)
    k, kt, hk = c.copy_scalar(dz, n)
    lemma = (
        f"kCopy {c.env} {st.ph} {sp_.ph} {cph} {dz} {w} {j} {_list(sp_.outs)} IFACE {kt} "
        f"{_positive()} {_chks(3)} {_kj_proof(c, st.ph, dz, j)} {_phaseless(c, sp_)} "
        f"{_kj_proof(c, cph, dz, j)} {hk}"
    )
    return _Spec((nodes["p"], nodes["g"]), rs, lemma, k)


_FORWARD: dict[str, str] = {
    "x_fusion_converse": "spider_fusion",
    "triangle_inverse_cancellation_ti_t_converse": "triangle_inverse_cancellation",
    "fourier_effect_color_change_converse": "fourier_state_color_change_swapped",
    "fourier_effect_color_change_swapped_converse": "fourier_state_color_change",
    "triangle_zero_state_t_converse": "triangle_zero_state",
    "triangle_zero_state_ti_converse": "triangle_zero_state",
    "connective_states_states_converse": "connective_states",
    "connective_states_effects_converse": "connective_states",
    "connective_states_swapped_states_converse": "connective_states_swapped",
    "connective_states_swapped_effects_converse": "connective_states_swapped",
}
"""Converse rules whose forward rule has another name."""


def _through_forward(t: object) -> object | None:
    """A step's theorem rebuilt as the symmetric of a step of its reverse rule (the forward
    rule of a converse, the converse of a rule) applied to the step's result, then
    :func:`_tidy` steps, closed by an isomorphism; None when no such step exists."""
    from archytaszx.rewrite.engine import apply as apply_rule
    from archytaszx.rewrite.rule import RewriteError
    from archytaszx.rewrite.rules_library import RULES
    from archytaszx.semantics import kernel

    assert isinstance(t, kernel.Theorem)
    only = _tidy(t, t.rhs, [])
    if only is not None:
        return only
    name = t.inference.rule
    if name.endswith("_converse"):
        forward = _FORWARD.get(name, name.removesuffix("_converse"))
    else:
        forward = f"{name}_converse"
    if forward == name or forward not in RULES or forward not in _RULES:
        return None
    rule = RULES[forward]
    try:
        matches = rule.pattern.find_matches(t.rhs)
    except RewriteError:
        return None
    for match in matches:
        try:
            result = apply_rule(t.rhs, rule, match)
        except RewriteError:
            continue
        closed = _tidy(t, result.diagram, [(t.rhs, result.step)])
        if closed is not None:
            return closed
    return None


def _tidy(t: object, current: Diagram, steps: list[tuple[Diagram, RewriteStep]]) -> object | None:
    """``t`` as the symmetric of ``steps`` from ``t``'s result to ``current``, then identity
    removals and spider fusions consuming only nodes absent from ``t``'s start, found by
    depth-first search, closed by an isomorphism or an algebraic meet onto that start; None when
    none reaches it or there are no steps."""
    from archytaszx.diagram.compare import isomorphic
    from archytaszx.rewrite.engine import apply as apply_rule
    from archytaszx.rewrite.normal_form import (
        algebraic_view,
        comparison_view,
        view_key,
        views_isomorphic,
    )
    from archytaszx.rewrite.rule import RewriteError
    from archytaszx.rewrite.rules_library import RULES
    from archytaszx.semantics import kernel

    assert isinstance(t, kernel.Theorem)
    target = comparison_view(t.lhs)
    old = set(t.lhs.nodes)
    tidiers = (RULES["identity_removal"], RULES["spider_fusion"])
    steps = list(steps)

    def reached(d: Diagram) -> bool:
        if isomorphic(d, t.lhs) or views_isomorphic(comparison_view(d), target):
            return True
        try:
            return views_isomorphic(algebraic_view(d), algebraic_view(t.lhs))
        except (ArithmeticError, TypeError, ValueError, NotImplementedError):
            return False

    seen: set[str] = set()

    def search(d: Diagram) -> tuple[list[tuple[Diagram, RewriteStep]], Diagram] | None:
        if reached(d):
            return [], d
        key = view_key(comparison_view(d))
        if len(d.nodes) <= len(t.lhs.nodes) or key in seen:
            return None
        seen.add(key)
        for tidier in tidiers:
            for m in tidier.pattern.find_matches(d):
                try:
                    result = apply_rule(d, tidier, m)
                except RewriteError:
                    continue
                if not old.isdisjoint(result.step.consumed_node_ids):
                    continue
                found = search(result.diagram)
                if found is not None:
                    return [(d, result.step), *found[0]], found[1]
        return None

    found = search(current)
    if found is None:
        return None
    steps += found[0]
    current = found[1]
    if not steps:
        return None
    try:
        closed = kernel.rule(steps[0][0], steps[0][1])
        for before, step in steps[1:]:
            closed = kernel.trans(closed, kernel.rule(before, step))
        try:
            close = kernel.iso(current, t.lhs)
        except kernel.KernelError:
            close = kernel.algebraic(current, t.lhs)
        closed = kernel.trans(closed, close)
    except kernel.KernelError:
        return None
    return kernel.symm(closed)


@dataclass(frozen=True)
class _Shim:
    """A template match read through the fields an existing rule's hook expects."""

    fields: dict[str, Any]

    def __getattr__(self, name: str) -> Any:
        try:
            return self.fields[name]
        except KeyError:
            raise AttributeError(name) from None


def _template(builder: _RuleBuilder, **keys: str | bool) -> _RuleBuilder:
    """``builder`` applied to a template match: each field a template node key, ``wire`` the
    match's internal wire, a bool field given as is."""

    def hook(c: _Ctx) -> _Spec:
        m = c.match
        nodes = dict(m.nodes)
        fields: dict[str, Any] = {}
        for field_name, key in keys.items():
            fields[field_name] = key if isinstance(key, bool) else nodes[key]
        if m.wires:
            fields["wire"] = m.wires[0]
        return builder(replace(c, step=replace(c.step, match=_Shim(fields))))

    return hook


def _shape(builder: _RuleBuilder) -> _RuleBuilder:
    """``builder`` with a step of another shape reported as NetUnsupported."""

    def hook(c: _Ctx) -> _Spec:
        try:
            return builder(c)
        except (ValueError, StopIteration, IndexError, KeyError) as exc:
            raise NetUnsupported(f"{c.step.rule_name} step shape") from exc

    return hook


_RULES: dict[str, _RuleBuilder] = {
    "spider_fusion": _fusion,
    "z_fusion_prime_d": _fusion,
    "identity_removal": _identity,
    "zx_cap": _cap,
    "zx_cap_swapped": _cap,
    "fourier_state_color_change": _color,
    "fourier_state_color_change_swapped": _color,
    "state_copy": _state_copy,
    "state_copy_swapped": _state_copy,
    "triangle_inverse_cancellation": _triangle,
    "fourier_cancellation": _fourier4,
    "bialgebra": _bialgebra,
    "bialgebra_swapped": _bialgebra,
    "hopf": _hopf,
    "hopf_swapped": _hopf,
    "w_fusion": _w_fusion,
    "w_identity": _w_identity,
    "w_zero_copy": _fed_state,
    "triangle_zero_state": _fed_state,
    "triangle_zero_effect": _tri_effect,
    "w_z_effect": _w_effect,
    "w_z_effect_converse": _w_effect_converse,
    "w_zero_effect": _w_effect,
    "connective_states": _conn_states,
    "connective_states_swapped": _conn_states,
    "connective_inverse": _conn_inverse,
    "connective_inverse_bind_first": _conn_inverse,
    "wz_bialgebra": _wz,
    "wz_bialgebra_converse": _wz_converse,
    "port_box_unfusion": _unfuse,
    "zxw_s2": _s2(_template(_identity, node_id="z")),
    "zxw_s2_pink": _s2(_template(_identity, node_id="p")),
    "zxw_ept": _zc_ept,
    "zxw_zer": _zc_zer,
    "zxw_ad": _zc_ad,
    "zxw_pcy": _zc_pcy,
    "zxw_p1": _hh,
    "zxw_ta": _ta,
    "zxw_bsj": _bsj,
    "zxw_k1": _k1,
    "x_spider_definition": _x_def,
    "zxw_h1": _h1,
    "zxw_p1_multiplier": _hh_mult,
    "qf_mw": _qf_mw,
    "binder_definition": _bind_def,
    "phase_table_pair": _phase_table_pair,
    "qf_e": _shape(_qf_e),
    "qf_k0": _shape(_qf_k0),
    "qf_dd": _shape(_qf_dd),
    "qf_bzw": _shape(_qf_bzw),
    "qf_dzx": _shape(_qf_dzx),
    "qf_ta": _shape(_qf_ta),
    "qf_s1": _shape(_qf_s1),
    "zxw_d1": _d1,
    "qf_d1": _qf_d1,
    "qf_d1_converse": _qf_d1,
    "zxw_vw": _vw,
    "zxw_zv": _zv,
    "zxw_va": _va,
    "zxw_va_converse": _va,
    "qf_va": _qf_va,
    "qf_va_converse": _qf_va,
    "zxw_kz": _kz,
    "zxw_ww": _shape(_ww),
    "zxw_ww_converse": _shape(_ww),
    "qf_ww": _shape(_qf_ww),
    "qf_ww_converse": _shape(_qf_ww),
    "zxw_kz_converse": _kz,
    "qf_hd": _qf_hd,
    "qf_hd_converse": _qf_hd,
    "zxw_hd": _zxw_hd,
    "zxw_hd_converse": _zxw_hd,
    "zxw_k2": _zc_k2,
    "triangle_inverse_definition_converse": _zc_ti,
    "triangle_definition_converse": _zc_t,
    "phase_to_weight": _zc_congr,
    "weight_to_phase": _zc_congr,
    "scalar_box": _zc_scalar,
    "zxw_k0": _k_copy,
    "zxw_bs0": _template(_fed_state, state_id="p", target_id="w"),
    "zxw_b2_converse": _template(_bialgebra, x_id="p", z_id="g", swapped=False),
    "zxw_bzw_converse": _template(_wz, z_id="g", w_id="w"),
    "qf_wf": _template(_w_fusion, first_id="w1", second_id="w2"),
    "zxw_sym": _w_perm,
    "zxw_sym_converse": _w_perm,
    "qf_w_sym": _w_perm,
    "qf_w_sym_converse": _w_perm,
    "zxw_s1": _template_fusion,
    "zxw_aso": _w_aso,
    "zxw_aso_converse": _w_aso,
    "qf_z_flex": _z_perm,
    "qf_z_flex_converse": _z_perm,
}


def _unboxed_boundary(d: Diagram) -> bool:
    """Whether no boundary port of ``d`` lies on a node in a node-scoped box or in a port
    scope."""
    for ref in (*d.boundary_outputs, *d.boundary_inputs):
        for box in d.bang_boxes.values():
            if ref.node_id in box.node_scope or ref in box.port_scope:
                return False
    return True


def _join(*parts: str) -> str:
    """The non-empty parts, space-separated."""
    return " ".join(p for p in parts if p)


def _paren(text: str) -> str:
    """``text`` as one Lean argument."""
    if re.fullmatch(r"[A-Za-z0-9_.']+", text) or (text.startswith("(") and _closes_at_end(text)):
        return text
    return f"({text})"


def _closes_at_end(text: str) -> bool:
    depth = 0
    for i, ch in enumerate(text):
        depth += ch == "("
        depth -= ch == ")"
        if depth == 0 and i < len(text) - 1:
            return False
    return depth == 0


@_trace.traced("lean.export")
def export(
    theorem: object,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    original: tuple[dict[str, int], list[tuple[Diagram, Diagram]]] | None = None,
) -> str:
    """Lean 4 source proving ``theorem`` over the tensor-network semantics; with ``original``
    (the substituted dimension values and each side paired with its original diagram), the
    final theorem restated over the original diagrams too."""
    from archytaszx.semantics.kernel import Theorem

    if not isinstance(theorem, Theorem):
        raise NetUnsupported(f"export takes a Theorem, got {type(theorem).__name__}")
    if (
        theorem.inference.kind == "contraction"
        and original is None
        and not theorem.assumptions
        and not theorem.domain
        and not theorem.variables
    ):
        from archytaszx.algebra.pathsum import PathSumError
        from archytaszx.semantics.kernel import diagram_level
        from archytaszx.semantics.lean_qdigits import export_qudit_digits_net
        from archytaszx.semantics.lean_sym import export_symbolic

        try:
            digits = export_qudit_digits_net(theorem.lhs, theorem.rhs, name)
        except (PathSumError, ScalarUnsupported):
            digits = None
        if digits is not None:
            try:
                sym = export_symbolic(theorem.lhs, theorem.rhs, name, describe)
            except (NetUnsupported, ScalarUnsupported):
                return digits
            return sym if diagram_level(sym) else digits
    elif (
        original is None
        and not theorem.assumptions
        and not theorem.domain
        and not theorem.variables
    ):
        from archytaszx.semantics.lean_sym import export_linear

        linear = export_linear(theorem.lhs, theorem.rhs, name, describe, STEPS_LIN_MIN)
        if linear is not None:
            return linear

    def run(everything: bool, linked: set[str] | None = None) -> tuple[str, _Export]:
        out = _Export(describe or (lambda d: f"a diagram of {len(d.nodes)} nodes"))
        out.alg_everything = everything
        out.original = original
        out.box_syms = _box_syms(theorem)
        out.linked = set(linked or ())
        deferred = _deferred(theorem)
        for a, b in deferred:
            out.assume(a, b)
        if not deferred:
            for a, b in _wire_constraints(theorem):
                out.assume(a, b)
                out.wire_alias = True
        try:
            return out.finish(theorem, name), out
        except ScalarUnsupported as exc:
            raise NetUnsupported(str(exc)) from exc

    try:
        source, first = run(False)
    except NetUnsupported:
        from archytaszx.semantics.kernel import _var
        from archytaszx.semantics.lean_chainnode import export_chain_node
        from archytaszx.semantics.lean_famlink import linked_indices

        if theorem.variables and original is None and not theorem.assumptions:
            chained = export_chain_node(theorem.lhs, theorem.rhs, name, _var)
            if chained is not None:
                return chained
        linked = linked_indices(theorem) if theorem.variables else set()
        if not linked:
            raise
        source, first = run(False, linked)
    if first.alg_cert is not None and first.unproved:
        try:
            again, second = run(True, first.linked)
        except NetUnsupported:
            return source
        if len(second.unproved) < len(first.unproved):
            return again
    return source


def _box_syms(t: object) -> set[str]:
    """The symbols of every box multiplicity in the diagrams of ``t`` and its premises."""
    from archytaszx.semantics.kernel import Theorem

    assert isinstance(t, Theorem)
    out: set[str] = set()
    diagrams = [t.lhs, t.rhs, *(v for v in t.inference.data.values() if isinstance(v, Diagram))]
    for d in diagrams:
        for box in d.bang_boxes.values():
            out |= {str(x) for x in box.multiplicity.to_sympy().free_symbols}
    for p in t.inference.premises:
        out |= _box_syms(p)
    return out


RAW_OFFSET = 1000000
"""The first dimension index of a dimension a wire identifies with another."""


def _pkey(width: int, port: tuple[int, bool, int]) -> int:
    """``DBridge.pkey``."""
    node, out, pos = port
    return (2 * node + (0 if out else 1)) * width + pos


def _bridge_plan(
    d: Diagram,
    net: LNet,
    off: int,
    legs: Sequence[tuple[Sequence[int], Sequence[int]]],
    labs: Mapping[int, int],
    order: Sequence[NodeId] | None = None,
) -> tuple[int, int, int, int, int] | None:
    """Python mirror of ``DBridge.bridgeD`` on ``d`` (its nodes in ``order``, id order by
    default, with the leg dimension indices ``legs``) and ``net`` against the label table
    ``labs``: the port width, key bits, packed wires, table entry bits and packed table, or
    ``None`` when it fails."""

    def key(r: PortRef) -> tuple[int, bool, int]:
        return (int(r.node_id), r.direction is Direction.OUTPUT, r.index)

    bnd = [key(r) for r in (*d.boundary_outputs, *d.boundary_inputs)]
    wires = [(key(w.a), key(w.b)) for w in sorted(d.wires, key=lambda w: w.sort_key())]
    nb, nw = len(bnd), len(wires)
    ids = [int(n) for n in (sorted(d.nodes) if order is None else order)]
    if (
        nb > off
        or len(set(ids)) != len(ids)
        or net.summed != tuple(range(off, off + nw))
        or net.bnd != tuple(range(nb))
        or len(net.nodes) != len(ids)
    ):
        return None
    ends = [*bnd, *(p for w in wires for p in w)]
    if len(set(ends)) != len(ends):
        return None
    slot = {p: i for i, p in enumerate(bnd)}
    wire_of = {p: j for j, w in enumerate(wires) for p in w}
    table: dict[int, int] = {}
    count = 0
    for nid, n, (dos, dis) in zip(ids, net.nodes, legs, strict=True):
        for out, dl, labels in ((True, dos, n.outs), (False, dis, n.ins)):
            if len(dl) != len(labels):
                return None
            for k, (dim, lab) in enumerate(zip(dl, labels, strict=True)):
                p = (nid, out, k)
                count += 1
                at = slot.get(p) if lab < off else wire_of.get(p)
                if at != (lab if lab < off else lab - off) or table.setdefault(lab, dim) != dim:
                    return None
    if count != len(ends):
        return None

    def inq(lab: int) -> bool:
        return lab < nb or off <= lab < off + nw

    inside = [lab for lab in labs if inq(lab)]
    if len(inside) != nb + nw or any(labs[lab] != table.get(lab, 0) for lab in inside):
        return None
    width = max([1, *(max(len(a), len(b)) for a, b in legs)])
    bits = max([1, *(_pkey(width, p).bit_length() for p in ends)])
    packed = 0
    for a, b in reversed(wires):
        packed = _pkey(width, a) + (_pkey(width, b) << bits) + (packed << (2 * bits))
    eb = max([1, *(v.bit_length() for v in table.values())])
    tab = sum(v << (eb * lab) for lab, v in table.items())
    return width, bits, packed, eb, tab


LPort = tuple[int, bool, int]
"""A Lean ``Port``: node id, output side, position."""


@dataclass
class _BoxedMirror:
    """Python mirror of a Lean boxed ``Diagram`` and its ``nodeBoxes``, ``portBoxes``,
    ``tail``, ``legChain``, ``portDim``, ``bndData`` and ``keySig``."""

    nodes: list[tuple[int, list[int], list[int]]]
    wires: list[tuple[LPort, LPort]]
    outs: list[LPort]
    ins: list[LPort]
    boxes: list[tuple[int, int, int | None, list[int], list[LPort]]]

    @property
    def bnd(self) -> list[LPort]:
        """``Diagram.bnd``."""
        return [*self.outs, *self.ins]

    def walk(self, pred: Callable[[int], bool], start: int | None) -> list[int]:
        """``Diagram.walk`` with fuel the box count: box positions, outermost first."""
        out: list[int] = []
        for _ in range(len(self.boxes)):
            nxt = next(
                (i for i, b in enumerate(self.boxes) if pred(i) and b[2] == start),
                None,
            )
            if nxt is None:
                break
            out.append(nxt)
            start = self.boxes[nxt][0]
        return out

    def node_boxes(self, x: int) -> list[int]:
        """``Diagram.nodeBoxes``."""
        return self.walk(lambda i: x in self.boxes[i][3], None)

    def port_boxes(self, q: LPort) -> list[int]:
        """``Diagram.portBoxes``."""
        nb = self.node_boxes(q[0])
        return self.walk(lambda i: q in self.boxes[i][4], self.boxes[nb[-1]][0] if nb else None)

    def node_chain(self, x: int) -> list[int]:
        """``Diagram.nodeChain``."""
        return [self.boxes[i][1] for i in self.node_boxes(x)]

    def tail(self, q: LPort) -> list[int]:
        """``Diagram.tail``."""
        w = next((w for w in self.wires if q in w), None)
        if w is None:
            return [self.boxes[i][1] for i in self.port_boxes(q)]
        r = w[1] if w[0] == q else w[0]
        a, b = self.node_chain(q[0]), self.node_chain(r[0])
        return b[len(a) :] if len(a) < len(b) else []

    def leg_chain(self, q: LPort) -> list[int]:
        """``Diagram.legChain``."""
        return self.node_chain(q[0]) + self.tail(q)

    def port_dim(self, q: LPort, f: Callable[[int], int]) -> int:
        """``Diagram.portDim`` of the diagram with its dimensions read through ``f``."""
        n = next((n for n in self.nodes if n[0] == q[0]), None)
        if n is None:
            return 0
        side = n[1] if q[1] else n[2]
        return f(side[q[2]]) if q[2] < len(side) else 0

    def bnd_data(self, f: Callable[[int], int]) -> list[tuple[int, list[int]]]:
        """``Diagram.bndData``."""
        return [(self.port_dim(q, f), self.leg_chain(q)) for q in self.bnd]

    def key_sig(self) -> list[tuple[list[int], list[int]]]:
        """``Diagram.keySig``."""
        bnd, no = self.bnd, len(self.outs)

        def held(b: int, o: bool) -> list[int]:
            return [s for s, q in enumerate(bnd) if (s < no) == o and q[0] in self.boxes[b][3]]

        out = []
        for i, q in enumerate(bnd):
            bs = self.node_boxes(q[0])
            slots = [held(b, i < no) for b in bs]
            nb, npb = len(bs), len(self.port_boxes(q))
            r = next(
                (
                    j
                    for j, h in enumerate(slots)
                    if h == [i] or (h[0] == i and j + 1 == nb and not npb)
                ),
                nb,
            )
            out.append(([h[0] for h in slots[:r]], [*range(r, nb), *reversed(range(nb, nb + npb))]))
        return out


def _dname(expr: str) -> str:
    """The diagram name in a diagram literal expression."""
    return expr.lstrip("(").split(".")[0].split(" ")[0]


def _wire_constraints(t: object) -> list[tuple[sp.Expr, sp.Expr]]:
    """Every dimension equality a wire of the start or goal asserts between its two ends."""
    found: list[tuple[sp.Expr, sp.Expr]] = []
    for d in (t.lhs, t.rhs):  # type: ignore[attr-defined]
        for w in d.wires:
            da, db = _port_dim(d, w.a), _port_dim(d, w.b)
            if da != db:
                found.append((da.to_sympy(), db.to_sympy()))
    return found


def _deferred(t: object) -> list[tuple[sp.Expr, sp.Expr]]:
    """Every dimension equation a step of ``t`` assumed, by :func:`assumed`."""
    from archytaszx.rewrite.rule import DimensionConstraint, assumed

    found: list[DimensionConstraint] = []
    stack = [t]
    while stack:
        u = stack.pop()
        stack.extend(u.inference.premises)  # type: ignore[attr-defined]
        step = u.inference.data.get("step")  # type: ignore[attr-defined]
        if isinstance(step, RewriteStep):
            found.extend(step.dimension_constraints)
    return [(c.assumed.to_sympy(), c.equal_to.to_sympy()) for c in assumed(found)]


def lean_project() -> str:
    """The bundled Lean project's directory."""
    return os.path.join(os.path.dirname(os.path.dirname(__file__)), "lean")


def _lake() -> str | None:
    found = shutil.which("lake")
    home = os.path.expanduser("~/.elan/bin/lake")
    return found or (home if os.path.exists(home) else None)


def check(source: str, path: str, timeout: int = 1800) -> tuple[bool, str]:
    """Write ``source`` to ``path`` and check it with Lean in the bundled project, fetching
    Mathlib and building the library first; ``(accepted, output)``."""
    lake = _lake()
    if lake is None:
        raise NetUnsupported("Lean (lake) is not installed")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(source)
    project = lean_project()
    if not os.path.isdir(os.path.join(project, ".lake", "packages", "mathlib")):
        fetch = subprocess.run(
            [lake, "exe", "cache", "get"],
            cwd=project,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        if fetch.returncode != 0:
            return False, fetch.stdout + fetch.stderr
    build = subprocess.run(
        [lake, "build"], cwd=project, capture_output=True, text=True, timeout=timeout, check=False
    )
    if build.returncode != 0:
        return False, build.stdout + build.stderr
    done = subprocess.run(
        [lake, "env", "lean", os.path.abspath(path)],
        cwd=project,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    return done.returncode == 0, done.stdout + done.stderr
