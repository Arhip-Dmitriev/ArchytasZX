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

"""Lean 4 refutations over the tensor-network semantics.

:func:`export_refutation` states that two diagrams are not equal for every value of their
parameters and proves it at one point. There each network's entry is, by ``eval_W``, a
product of ``(√d)⁻¹`` and coefficient denominators times a formal sum in ``ζ = om M``.
``eval_res`` gives that sum mod a prime ``p = 1 mod M`` at an element ``w`` of order ``M``
by a checked contraction of residue tables; ``refute_res`` derives that the scaled entries
differ from their differing images in ``ZMod p``. With a coefficient ``A + B √r`` outside
the field, ``√r`` is a formal atom read as ``u`` and as ``p - u`` with ``u² = r`` mod ``p``
(``eval_WA``, ``eval_resA``, ``refute_resA``).
"""

from __future__ import annotations

import contextlib
import heapq
import itertools
import math
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from contextvars import ContextVar
from fractions import Fraction
from typing import Any, cast

import numpy as np
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import agrees, radsimp, simplify
from archytaszx.algebra.pathsum import exact, point_value
from archytaszx.algebra.phase import INDEX
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.digit_poly import DigitPoly
from archytaszx.semantics.lean_net import (
    TABLE_CHUNK,
    LNet,
    LNode,
    NetUnsupported,
    _diagram_def,
    _Export,
    _head,
    _incs,
    _join,
    _klean,
    _outcs,
    _paren,
    parameter_name,
    scalar_counts,
)
from archytaszx.semantics.lean_scalar import II, NC, Ex, Inv, Om, Rt, ScalarUnsupported
from archytaszx.semantics.lean_subst import (
    LEAF_GEN_MIN,
    bound,
    prim_head,
    sum_plan,
    sym_decls,
    sym_plan,
    wide,
)

K = "(by decide +kernel)"
PERM = f"(perm_of_permB _ _ {K})"
MAX_ASSIGNMENTS = 4096
ONLY_POINT: ContextVar[bool] = ContextVar("only_point", default=False)
"""Whether a refutation is built at the given point alone."""

MAX_POINTS = 16
BRUTE_LIMIT = 256
MAX_TERMS = 200_000
MAX_CYCLOTOMIC_DEGREE = 512
ROOT_DEGREE = 128
"""Cyclotomic degree above which a pair with square roots in its coefficients takes
:func:`_rooted` first."""
EXP_THRESHOLD = 256
"""Lean's default `exponentiation.threshold`."""
MAX_SPARSE = 64
SPARSE_DIM = 64
"""Least dimension of a sparse phase vector outside a `sparse_all` run."""
LUCAS_MIN = 1 << 24
"""Least residue prime proved by Lucas's test in every run."""
MAX_PRIMES = 4
MAX_PINNED = 16
SYM_FIRST = 10_000
ELIM_CHUNK = 2_000
# Most `elimC` chunks at `ELIM_CHUNK`; past it chunks of at most `ELIM_CHUNK_BIG` entry sums.
ELIM_MANY = 1_000
ELIM_CHUNK_BIG = 200_000
# `elimR_packs`: most fields of one theorem's packed numbers, and fewest per packed number.
ELIM_PACK = 32_768
ELIM_PACK_MIN = 16
# `elimR_packs`: most table moves of one theorem, the summed values times the factors per packed
# number.
ELIM_MOVES = 4096
# The characters a refutation is shorter by, per statement proved by `elimR_packs` in place of
# chunks, for the choice between refutations.
PACK_SHORTER: ContextVar[dict[str, int]] = ContextVar("PACK_SHORTER", default={})  # noqa: B039
# Entry sums above which an elimination of a fallback (shift step) plan is chunked, not a descent.
XA_DESC_MAX = 10_000
# Most entries of an `elimDC` chunk.
ELIM_DCHUNK = 4_096
MAX_RES_ENTRIES = 2_000_000
MAX_FRESH_ENTRIES = 4_000_000
RES_PRIME_FLOOR = 1 << 20
LEAF_X_MIN = 1 << 14
WIDE_ORDER = 1 << 24
"""Order `M` from which every leaf table is written in closed form, its exponents read from the
packed residues."""
SHARE_ROWS = True
"""Residue factor tables as `noncomputable def`s, each `RT.node` subtree met at least twice in a
residue one shared `RT` definition."""
CHUNK_DESCENT = True
"""Each `elimC` chunk through `elimCD_ok`, its entry sums read by descent, when every factor's
scope is read off by the chunk's labels then the eliminated one."""
ELIM_DESCENT = True
RT_PACK_MIN = 20_000
"""Entries from which a packed residue factor is written as `RT.unpk`, unless `_sparse_tree`."""
SPARSE_TREE = 8
"""Entries per leaf of its packed tree from which a residue factor is written as that tree."""
UNPK_CHUNK_BITS = 16384
"""Bits per chunk of the packed number of an `RT.unpk` table."""
ROW_CHUNK = 16
"""Rows per theorem of a generated table's equality with its literal."""
GEN_LITERAL = True
"""Generated leaf tables also as `RT.unpk` literals, the eliminations run on the literals."""
GEN_LIT_MIN = 4096
"""Entries from which a generated leaf table gets a literal."""
DESC_MAX = 60_000
# Steps per `schedR` check between written factor lists of a residue chain.
SCHED_CHUNK = 16
# Leaves per `decide +kernel` theorem of a leaf check.
LEAF_CHUNK = 16
# Leaves or steps per chunk of an indexed residue chain.
IDX_CHUNK = 32
RENAME_LEAVES = True
"""`leafRM` leaf chunks by `leafRM_renL` against templates checked once."""
RENAME_ELIMS = True
"""Elimination step chunks by `elimR_renL` against templates checked once."""
REN_RUN = 64
"""Most leaves per `leafRM_renL` theorem."""
PT_DENSE_MIN = 16

REFUTE_IMPORTS = (
    "import ArchytasZX.Light\n"
    "import ArchytasZX.RefuteSym\n"
    "import ArchytasZX.Ball\n"
    "import ArchytasZX.GaussSign"
)
"""The imports of a residue, ball or interface refutation: the light library and the
refutation, ball and Gauss sum modules."""
ROOT_IMPORT = "import ArchytasZX.RefuteRoot\n"
"""The extra import of a refutation with an adjoined square root."""

_Z = sp.Symbol("zeta_lean")
_Y = sp.Symbol("zeta_sub_lean")


BATCH_IMPORT = "import ArchytasZX.RefuteBatch\n"
"""The extra import of a refutation with `sym_batch` steps."""


def refutation_imports(source: str) -> str:
    """``source`` with its header line ``import ArchytasZX`` replaced by `REFUTE_IMPORTS`, and
    `BATCH_IMPORT` when it uses `sym_batch`."""
    source = source.replace("\nimport ArchytasZX\n", "\n" + REFUTE_IMPORTS + "\n", 1)
    if "sym_batch" not in source:
        return source
    last = "\nimport ArchytasZX.GaussSign\n"
    return source.replace(last, last + BATCH_IMPORT, 1)


def _cyclic_mul(
    a: Mapping[int, Fraction], b: Mapping[int, Fraction], m: int
) -> dict[int, Fraction]:
    """The product of two sparse polynomials (exponent to coefficient) modulo ``z^m - 1``."""
    out: dict[int, Fraction] = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = (ea + eb) % m
            c = out.get(e, Fraction(0)) + ca * cb
            if c:
                out[e] = c
            else:
                out.pop(e, None)
    return out


def _poly_of(a: Mapping[int, Fraction]) -> sp.Poly:
    """The sparse polynomial ``a`` as a polynomial in ζ."""
    terms = {(k,): sp.Rational(c.numerator, c.denominator) for k, c in a.items()}
    return sp.Poly.from_dict(terms or {(0,): 0}, _Z, domain="QQ")


def _sparse_of(f: sp.Poly) -> dict[int, Fraction]:
    """The nonzero terms of ``f`` as exponent to coefficient."""
    return {int(e): Fraction(int(c.numerator), int(c.denominator)) for (e,), c in f.terms() if c}


def _div_cyclic(e: sp.Expr, m: int) -> tuple[sp.Expr, sp.Expr]:
    """Quotient and remainder of ``e`` (expanded, polynomial in ζ) by ``ζ^m - 1``: a term
    ``c ζ^(a m + b)`` with ``0 <= b < m`` gives ``c ζ^b (1 + ζ^m + ... + ζ^((a-1) m))`` and
    ``c ζ^b``; sympy's division when an exponent of ζ is not a nonnegative integer."""
    quot: list[sp.Expr] = []
    rem: list[sp.Expr] = []
    for term in sp.Add.make_args(e):
        c, k = term.as_coeff_exponent(_Z)
        if not (k.is_Integer and k >= 0) or c.has(_Z):
            q, r = sp.div(e, _Z**m - 1, _Z)
            return q, r
        a, b = divmod(int(k), m)
        rem.append(c * _Z**b)
        quot.extend(c * _Z ** (b + j * m) for j in range(a))
    return sp.Add(*quot), sp.Add(*rem)


Key = tuple[tuple[int, ...], int]
Vec = dict[Key, int]


def _plain_length(src: str) -> int:
    """The length of ``src`` with chunks in place of its packed eliminations."""
    return len(src) + sum(n for text, n in PACK_SHORTER.get().items() if text in src)


@contextlib.contextmanager
def _own_packs() -> Iterator[None]:
    """An empty :data:`PACK_SHORTER` while open."""
    token = PACK_SHORTER.set({})
    try:
        yield
    finally:
        PACK_SHORTER.reset(token)


@_own_packs()
def export_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    index: Sequence[int] | None = None,
    pinned: bool = False,
) -> str:
    """Lean 4 source proving that ``left`` and ``right`` are not equal for every value of
    their parameters, at ``point`` or else at the first default sample point that works;
    ``pinned`` refutes the two diagrams with ``point`` substituted (:func:`_pinned_refutation`);
    ``index``, a boundary value per slot, is the first assignment tried at ``point``. A pair of
    more than :data:`SUM_NODES` nodes takes
    :func:`~archytaszx.semantics.lean_sumrefute.export_sum_refutation` first. The candidate
    points whose :func:`_lean_cost` is at most :data:`RESIDUE_BUDGET` take the first
    refuter in turn, :func:`_rooted` before it above :data:`ROOT_DEGREE`, a source above
    :func:`_gated_min` characters, or whose first substitution plan is, replaced by a shorter one of
    :func:`~archytaszx.semantics.lean_gated.export_gated_refutation` without its search, one of
    more than :data:`SUM_MIN` table entries and :data:`OTHER_TEXT` characters by
    :func:`~archytaszx.semantics.lean_sumrefute.export_sum_refutation`; then a concrete pair takes
    the latter above :data:`SUM_TEXT` characters, a shorter one only when the steps below give
    none up to :data:`OTHER_TEXT` characters; then it takes the former with its search; then each
    wide one (:meth:`_Refuter.wide`) takes the :attr:`_Refuter.sparse_all` refuter and
    :func:`_rooted`; then each, costs above the budget last by cost, takes the numeric refuter;
    then the points above the budget take the first refuter and the wide ones; then a concrete
    pair takes
    :func:`~archytaszx.semantics.lean_scaled.export_scaled_refutation`; last, every point takes
    the first refuter with substitution plans counted from 0
    (:data:`~archytaszx.semantics.lean_subst.FRESH_COUNTS`). A MemoryError ends
    only the attempt that raised it."""
    from archytaszx.semantics.decide import sample_grid

    if pinned and point:
        return _pinned_refutation(left, right, point, name, describe, index)
    if any(
        box.is_extended or box.align is not None
        for d in (left, right)
        for box in d.bang_boxes.values()
    ):
        return _instantiated_refutation(left, right, point, name, describe, index)
    if _mult_phases(left) or _mult_phases(right):
        return _instantiated_refutation(left, right, point, name, describe, index)
    if _interfaces_differ(left, right) and (
        left.bang_boxes
        or right.bang_boxes
        or any(a != b for (a, _), (b, _) in zip(_legs(left), _legs(right), strict=False))
    ):
        try:
            return export_interface_refutation(left, right, point, name)
        except NetUnsupported:
            if not (left.bang_boxes or right.bang_boxes):
                raise
        return _instantiated_refutation(left, right, point, name, describe, index)
    from archytaszx.semantics.refute_check import RecheckFailed, checked_residue

    first: NetUnsupported | None = None
    failed: NetUnsupported | None = None
    candidates = [dict(point)]
    if not ONLY_POINT.get():
        with contextlib.suppress(Exception):
            candidates += _by_size(sample_grid(left, right))[:MAX_POINTS]
    seen: list[dict[str, object]] = []
    for candidate in candidates:
        if candidate not in seen:
            seen.append(candidate)
    costs = [_lean_cost(left, right, c, describe) for c in seen]
    wide: list[tuple[dict[str, object], _Refuter]] = []
    entries = 0
    other_text = 0

    def summed(src: str, refuter: _Refuter, at: dict[str, object]) -> tuple[str, _Refuter]:
        """``src`` and ``refuter``, or those of :func:`sum_plan` at the same boundary values when
        the tables take over :data:`SUMMED_ENTRIES` entries and it is :data:`SUMMED_RATIO` times
        shorter, or shorter at all than a second plan of :func:`sym_plan`."""
        second = refuter.__dict__.get("_other_entries", 0)
        if max(refuter.__dict__.get("_res_entries", 0), second) <= SUMMED_ENTRIES:
            return src, refuter
        other = _Refuter(left, right, at, describe)
        other.summed_at = refuter.sigma
        try:
            out = other.run(name)
        except (ScalarUnsupported, NetUnsupported, MemoryError):
            return src, refuter
        ratio = 1 if second else SUMMED_RATIO
        shorter = _plain_length(out) * ratio <= _plain_length(src)
        return (out, other) if shorter else (src, refuter)

    def residue(i: int) -> str | None:
        nonlocal first, failed, entries, other_text
        candidate = seen[i]
        refuter: _Refuter | None = None
        try:
            refuter = _Refuter(left, right, candidate, describe)
            if index is not None and i == 0:
                refuter.hint = tuple(index)
            refuter.root_first = True
            try:
                src = refuter.run(name)
            except RootFirst:
                rooted = _rooted(left, right, candidate, describe, name, refuter)
                if rooted is not None:
                    return rooted
                hint, refuter = refuter.hint, _Refuter(left, right, candidate, describe)
                refuter.hint = hint
                src = refuter.run(name)
            other_text = refuter.__dict__.get("_other_text", 0)
            run = refuter
            src, refuter = summed(src, refuter, candidate)
            if refuter is not run and _plain_length(src) * SUMMED_RATIO <= other_text:
                other_text = 0
            entries = getattr(refuter, "entries", 0)
            return refutation_imports(
                checked_residue(src, left, right, candidate, describe, refuter)
            )
        except MemoryError as exc:
            first = first or NetUnsupported(f"MemoryError: {exc}")
        except (ScalarUnsupported, NetUnsupported) as exc:
            first = first or (exc if isinstance(exc, NetUnsupported) else NetUnsupported(str(exc)))
            if isinstance(exc, RecheckFailed):
                failed = failed or exc
            if refuter is not None and refuter.wide():
                wide.append((candidate, refuter))
        return None

    from archytaszx.semantics.lean_gated import export_gated_refutation
    from archytaszx.semantics.lean_sumrefute import export_sum_refutation

    def through_gates(search: bool) -> str | None:
        try:
            flips = _gated_min(right) == GATED_MIN_WIDE
            return export_gated_refutation(left, right, name, describe, index, search, flips)
        except (NetUnsupported, ScalarUnsupported, MemoryError):
            return None

    def through_sums() -> str | None:
        try:
            return export_sum_refutation(left, right, name, index)
        except (NetUnsupported, MemoryError):
            return None

    large = len(left.nodes) + len(right.nodes) > SUM_NODES
    if large and (sums := through_sums()) is not None:
        return sums
    deferred = [i for i, c in enumerate(costs) if c > RESIDUE_BUDGET]
    for i in range(len(seen)):
        if i not in deferred and (src := residue(i)) is not None:
            size = _plain_length(src)
            if entries > SUM_MIN and size > OTHER_TEXT and (sums := through_sums()) is not None:
                return sums
            tried = max(size, other_text) > _gated_min(right)
            short = through_gates(False) if tried else None
            return short if short is not None and len(short) < size else src

    def without_sums() -> str:
        nonlocal failed
        if (src := through_gates(True)) is not None:
            return src
        out = _wide_attempts(left, right, wide, describe, name)
        if isinstance(out, str):
            return out
        failed = failed or out
        from archytaszx.semantics.lean_numeric import export_numeric_refutation

        by_cost = sorted(
            range(len(seen)), key=lambda i: costs[i] if costs[i] > RESIDUE_BUDGET else 0
        )
        points = [seen[i] for i in by_cost]
        for at in [*points, *(p for p in map(_halved, points) if p not in points)]:
            try:
                return export_numeric_refutation(left, right, at, name, describe)
            except RecheckFailed as exc:
                failed = failed or exc
            except (NetUnsupported, MemoryError):
                pass
        wide.clear()
        for i in deferred:
            if (src := residue(i)) is not None:
                return src
        out = _wide_attempts(left, right, wide, describe, name)
        if isinstance(out, str):
            return out
        failed = failed or out
        from archytaszx.semantics.lean_scaled import export_scaled_refutation

        try:
            return export_scaled_refutation(left, right, name, describe)
        except (NetUnsupported, ScalarUnsupported, MemoryError):
            pass
        from archytaszx.semantics.lean_subst import FRESH_COUNTS

        token = FRESH_COUNTS.set(True)
        try:
            for i in range(len(seen)):
                if (src := residue(i)) is not None:
                    return src
        finally:
            FRESH_COUNTS.reset(token)
        assert first is not None
        raise failed or first

    by_sums = None if large else through_sums()
    if by_sums is None:
        return without_sums()
    if len(by_sums) > SUM_TEXT:
        return by_sums
    try:
        src = without_sums()
    except (NetUnsupported, ScalarUnsupported, MemoryError):
        return by_sums
    return src if _plain_length(src) <= OTHER_TEXT else by_sums


def differ_at(left: Diagram, right: Diagram, index: Sequence[int]) -> tuple[int, ...] | None:
    """The boundary values, ``index`` tried first, at which the entries of two concrete diagrams
    have different residues by :func:`sum_plan`, rechecked by a fresh refuter; else None."""
    from archytaszx.semantics.refute_check import recheck_residue

    try:
        refuter = _Refuter(left, right, {}, None)
        refuter.hint, refuter.summed_at = tuple(index), {}
        refuter.run("main")
    except (NetUnsupported, ScalarUnsupported, MemoryError):
        return None
    if refuter.sigma is None or recheck_residue(left, right, {}, None, refuter) is not None:
        return None
    return refuter.slot_values(refuter.sigma)


class RootFirst(NetUnsupported):
    """A pair whose coefficients hold square roots in a cyclotomic field above `ROOT_DEGREE`."""


ZERO_TRIES = 8
"""Most values tried per parameter of an interface refutation."""

INTERFACE_LEGS = 4_000_000
"""Most boundary legs times nodes of a diagram whose leg dimensions a refutation evaluates."""

SEGMENTS_MAX = 16
"""Most boundary legs written as one ``List.replicate`` each; above it single legs are entries of
list literals."""

RESIDUE_BUDGET = 20_000

SUMMED_ENTRIES = 5_000
"""Most residue table entries of a refutation kept without trying :func:`sum_plan`."""

SUMMED_RATIO = 2
"""How many times shorter a refutation by :func:`sum_plan` is than the one it replaces."""

SUM_MIN = 100_000
"""Most table entries of a residue refutation kept without trying the pair's path sums."""

SUM_TEXT = 400_000
"""Longest refutation through path sums that is compared with one without them."""

OTHER_TEXT = 300_000
"""Longest refutation without path sums kept when the pair has one through them."""

SUM_NODES = 400
"""Most nodes of a pair whose path sums are not tried before its residue refutations."""

GATED_MIN = 2_300_000
"""Longest residue refutation kept without trying gates on the right side's legs."""

GATED_MIN_WIDE = 200_000
""":data:`GATED_MIN` for a diagram with a leg of dimension :data:`GATED_DIM` or more."""

GATED_DIM = 32
"""Least leg dimension that takes :data:`GATED_MIN_WIDE`."""


def _gated_min(diagram: Diagram) -> int:
    """:data:`GATED_MIN_WIDE` or :data:`GATED_MIN` by the largest concrete leg dimension."""
    legs = [leg.dim for node in diagram.nodes.values() for leg in (*node.inputs, *node.outputs)]
    wide = any(dim.is_concrete and dim.to_int() >= GATED_DIM for dim in legs)
    return GATED_MIN_WIDE if wide else GATED_MIN


VECTOR_MAX = 200
"""Longest coefficient vector of a scaled entry written entry by entry in a refutation; a longer
one is a formal sum of its nonzero terms (``refute_resT``)."""


def _lean_cost(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    describe: Callable[[Diagram], str] | None,
) -> int:
    """Estimated Lean cost of a residue refutation at ``point``: the sum over both networks'
    non-boundary nodes of their dimension there; 0 when the networks cannot be built."""
    try:
        r = _Refuter(left, right, point, describe)
        if r.arity:
            return 0
        r.setup_env()
        return sum(
            r.dimv(n.dim)
            for net in (r.a.net, r.b.net)
            for n in net.nodes
            if _head(n.kind) not in ("B", "S")
        )
    except (ScalarUnsupported, NetUnsupported, MemoryError, ValueError, TypeError):
        return 0


def _wide_attempts(
    left: Diagram,
    right: Diagram,
    wide: Sequence[tuple[dict[str, object], _Refuter]],
    describe: Callable[[Diagram], str] | None,
    name: str,
) -> str | NetUnsupported | None:
    """The first wide refutation of ``wide`` (:attr:`_Refuter.sparse_all`, then
    :func:`_rooted`, then :attr:`_Refuter.sparse_all` with :attr:`_Refuter.free_plan`), else
    the first failed recheck, else None."""
    from archytaszx.semantics.refute_check import RecheckFailed, checked_residue

    failed: NetUnsupported | None = None
    for candidate, refuter in wide:
        big = _Refuter(left, right, candidate, describe)
        big.hint, big.sparse_all = refuter.hint, True
        try:
            src = big.run(name)
            return refutation_imports(checked_residue(src, left, right, candidate, describe, big))
        except RecheckFailed as exc:
            failed = failed or exc
        except (ScalarUnsupported, NetUnsupported, MemoryError):
            pass
        try:
            src_root = _rooted(left, right, candidate, describe, name, refuter)
        except RecheckFailed as exc:
            failed = failed or exc
            continue
        except (ScalarUnsupported, NetUnsupported, MemoryError):
            src_root = None
        if src_root is not None:
            return src_root
        big = _Refuter(left, right, candidate, describe)
        big.hint, big.sparse_all, big.free_plan = refuter.hint, True, True
        try:
            src = big.run(name)
            return refutation_imports(checked_residue(src, left, right, candidate, describe, big))
        except RecheckFailed as exc:
            failed = failed or exc
        except (ScalarUnsupported, NetUnsupported, MemoryError):
            pass
    return failed


def _by_size(points: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """``points`` ordered by the sum of their absolute values, smallest first, ties in order."""

    def size(p: Mapping[str, Any]) -> float:
        total = 0.0
        for v in p.values():
            try:
                total += abs(float(sp.sympify(v)))
            except (TypeError, ValueError, sp.SympifyError):
                total += 1.0
        return total

    return sorted((dict(p) for p in points), key=size)


def _legs(d: Diagram) -> list[tuple[sp.Expr, sp.Expr]]:
    """Each boundary slot's dimension and number of legs, outputs then inputs."""
    from archytaszx.semantics.lean_net import _port_dim

    out = []
    for ref in (*d.boundary_outputs, *d.boundary_inputs):
        count = sp.Integer(1)
        for box in d.bang_boxes.values():
            if ref.node_id in box.node_scope or ref in box.port_scope:
                count *= box.multiplicity.to_sympy()
        out.append((_port_dim(d, ref).to_sympy(), count))
    return out


def export_interface_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    name: str = "main",
) -> str:
    """Lean 4 source proving that the leg dimensions of ``left`` and ``right`` differ for some
    parameter values, at ``point`` or a default sample point, then that the engine's diagrams
    are not equal there, a family's boxes expanded at that point; the first theorem alone when
    a diagram has no literal, or above :data:`INTERFACE_LEGS` for a family or a scalar without
    an exact Lean form."""
    from archytaszx.semantics.boundary import conflict_at
    from archytaszx.semantics.decide import sample_grid

    ll, lr = _legs(left), _legs(right)
    syms = sorted({s for dim, n in (*ll, *lr) for e in (dim, n) for s in e.free_symbols}, key=str)
    grid = [] if ONLY_POINT.get() else sample_grid(left, right)[:MAX_POINTS]
    grid = sorted(
        grid,
        key=lambda p: (any(conflict_at(d, p) for d in (left, right)), 0 in p.values()),
    )
    candidates = [dict(point)] + [dict(p) for p in grid]
    for cand in candidates:
        vals = {s: point_value(cand[str(s)]) for s in syms if str(s) in cand}
        if len(vals) != len(syms):
            continue

        def flat(
            legs: list[tuple[sp.Expr, sp.Expr]], vals: dict[sp.Symbol, sp.Expr] = vals
        ) -> list[int] | None:
            out = []
            for dim, n in legs:
                dv, nv = dim.xreplace(vals), n.xreplace(vals)
                if not (dv.is_Integer and nv.is_Integer) or int(dv) <= 0 or int(nv) < 0:
                    return None
                out += [int(dv)] * int(nv)
            return out

        fl, fr = flat(ll), flat(lr)
        if fl is None or fr is None or fl == fr:
            continue
        names = {s: parameter_name(str(s)) for s in syms}

        def text(legs: list[tuple[sp.Expr, sp.Expr]], names: dict[sp.Symbol, str] = names) -> str:
            if len(legs) > SEGMENTS_MAX:
                parts = []
                for one, run in itertools.groupby(legs, key=lambda leg: leg[1] == 1):
                    if one:
                        parts.append(
                            f"([{', '.join(_nat(dim, names) for dim, _ in run)}] : List ℕ)"
                        )
                    else:
                        parts += [
                            f"List.replicate {_nat(n, names)} {_nat(d, names)}" for d, n in run
                        ]
                return " ++ ".join(parts)
            parts = [f"List.replicate {_nat(n, names)} {_nat(dim, names)}" for dim, n in legs]
            return " ++ ".join(parts) if parts else "([] : List ℕ)"

        dims = sorted({s for dim, _ in (*ll, *lr) for s in dim.free_symbols}, key=str)
        binders = " ".join(f"({names[s]} : ℕ)" for s in syms)
        hyps = " ".join(f"(h_{names[s]} : 0 < {names[s]})" for s in dims)
        args = " ".join(str(int(vals[s])) for s in syms)
        args += " " + " ".join("(by norm_num)" for _ in dims) if dims else ""
        quant = f"∀ {binders} {hyps}, " if syms else ""
        lead = ", ".join(f"{s} = {vals[s]}" for s in syms) or "no parameters"
        theorem = "\n".join(
            [
                f"/-- The diagrams' leg dimensions differ at {lead}. -/",
                f"theorem {name} :",
                f"    ¬ {quant}({text(ll)}) = ({text(lr)}) := by",
                f"  intro h; exact absurd (h {args}) (by decide +kernel)"
                if syms
                else "  decide +kernel",
            ]
        )
        with contextlib.suppress(NetUnsupported, ScalarUnsupported):
            at = {**dict(point), **{str(s): v for s, v in vals.items()}}
            mults = _box_symbols(left) | _box_symbols(right)
            pair = [_expanded(d, at, mults) for d in (left, right)]
            refuter, lines = _Refuter(pair[0], pair[1], at, None, interface=True), ""
            shared = scalar_point([e for _, e in refuter.out.sc.opaques.values()], at)
            if fixed := {k: v for k, v in shared.items() if k in refuter.out.sym.params}:
                pair, rest, where = put_in(pair[0], pair[1], at, fixed)
                refuter = _Refuter(pair[0], pair[1], rest, None, interface=True)
                lines = f"\n{PUT_IN_HEAD}{where}"
            size = max(len(f) * len(d.nodes) for f, d in zip((fl, fr), pair, strict=True))
            if size > INTERFACE_LEGS and (refuter.loose or left.bang_boxes or right.bang_boxes):
                raise NetUnsupported("the boundaries are too large to evaluate")
            return refutation_imports(
                refuter.interface_source(
                    name,
                    theorem,
                    "  ArchytasZX interface refutation: the boundary leg dimensions of the "
                    f"two\n  diagrams, outputs then inputs, differ at {lead}{lines}",
                )
            )
        return "\n".join(
            [
                "/-",
                "  ArchytasZX interface refutation: the boundary leg dimensions of the two",
                f"  diagrams, outputs then inputs, differ at {lead}.",
                "-/",
                "",
                "import ArchytasZX",
                "",
                "namespace ArchytasZX.Export",
                "",
                f"/-- The diagrams' leg dimensions differ at {lead}. -/",
                f"theorem {name} :",
                f"    ¬ {quant}({text(ll)}) = ({text(lr)}) := by",
                f"  intro h; exact absurd (h {args}) (by decide +kernel)"
                if syms
                else "  decide +kernel",
                "",
                "end ArchytasZX.Export",
                "",
            ]
        )
    raise NetUnsupported("the leg dimensions agree at every sample point")


def _instantiated_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    name: str,
    describe: Callable[[Diagram], str] | None,
    index: Sequence[int] | None = None,
) -> str:
    """The refutation of the two families instantiated at a point's multiplicities, ``index``
    the first boundary assignment tried at ``point``; instantiations whose :func:`_lean_cost`
    is above :data:`RESIDUE_BUDGET` go last, by cost."""
    from archytaszx.diagram.bangbox import (
        expand_concrete_boxes,
        free_mult_symbols,
        instantiate_symbol,
    )
    from archytaszx.semantics.boundary import DOMAIN_ERRORS
    from archytaszx.semantics.decide import sample_grid

    mults = sorted(free_mult_symbols(left) | free_mult_symbols(right))
    first: NetUnsupported | None = None
    ready: list[tuple[dict[str, object], list[Diagram], dict[str, object]]] = []
    grid = [] if ONLY_POINT.get() else _by_size(sample_grid(left, right))[:MAX_POINTS]
    cands: list[dict[str, Any]] = [dict(point), *grid]
    for cand in cands:
        if any(m not in cand for m in mults) or any(cand == c for c, _p, _r in ready):
            continue
        pair = []
        try:
            for d in (left, right):
                for m in mults:
                    if any(
                        m in {str(x) for x in b.multiplicity.free_symbols}
                        for b in d.bang_boxes.values()
                    ):
                        d = instantiate_symbol(d, m, int(cand[m]))
                left_over = {m: int(cand[m]) for m in mults if m in _carried_names(d)}
                if left_over:
                    d = d.substitute(left_over)
                d = expand_concrete_boxes(d)
                _close_scalar(d)
                pair.append(d)
        except DOMAIN_ERRORS:
            continue
        if pair[0].bang_boxes or pair[1].bang_boxes:
            continue
        ready.append((cand, pair, {k: v for k, v in cand.items() if k not in mults}))
    costs = [_lean_cost(p[0], p[1], r, describe) for _c, p, r in ready]
    order = sorted(range(len(ready)), key=lambda i: costs[i] if costs[i] > RESIDUE_BUDGET else 0)
    for i in order:
        cand, pair, rest = ready[i]
        try:
            hint = index if cand == dict(point) else None
            src = export_refutation(pair[0], pair[1], rest, name, describe, hint)
        except NetUnsupported as exc:
            first = first or exc
            continue
        at = ", ".join(f"{m} = {cand[m]}" for m in mults)
        return src.replace("/-\n", f"/-\n  the families instantiated at {at}\n", 1)
    raise first or NetUnsupported("no sample point instantiates both families")


PINNED_HEAD = "  the claim pinned at "
"""The header line of a :func:`_pinned_refutation`, before its point."""


def _box_symbols(diagram: Diagram) -> set[str]:
    """The multiplicity symbols of ``diagram``."""
    from archytaszx.diagram.bangbox import free_mult_symbols

    return set(free_mult_symbols(diagram)) if diagram.bang_boxes else set()


def _expanded(diagram: Diagram, point: Mapping[str, object], mults: set[str]) -> Diagram:
    """``diagram`` with the multiplicity symbols ``mults`` at ``point`` and its concrete boxes
    expanded."""
    from archytaszx.diagram.bangbox import (
        expand_concrete_boxes,
        free_mult_symbols,
        instantiate_symbol,
    )
    from archytaszx.semantics.boundary import DOMAIN_ERRORS

    try:
        if diagram.bang_boxes:
            for m in sorted(free_mult_symbols(diagram)):
                diagram = instantiate_symbol(diagram, m, int(point_value(point[m])))
            diagram = expand_concrete_boxes(diagram)
        if rest := {m: int(point_value(point[m])) for m in mults & _carried_names(diagram)}:
            diagram = diagram.substitute(rest)
        return diagram
    except (KeyError, *DOMAIN_ERRORS) as exc:  # type: ignore[misc]
        raise NetUnsupported(f"the family has no member at the point: {exc}") from exc


def _pin(diagram: Diagram, point: Mapping[str, object]) -> Diagram:
    """``diagram`` with each multiplicity, dimension, phase and scalar symbol ``point`` names
    replaced by its value there, concrete boxes expanded."""
    from archytaszx.diagram.bangbox import (
        expand_concrete_boxes,
        free_mult_symbols,
        instantiate_symbol,
    )

    def value(v: object) -> Any:
        r = sp.Rational(point_value(v))
        return int(r) if r.q == 1 else r

    for m in sorted(free_mult_symbols(diagram)):
        if m in point and m in free_mult_symbols(diagram):
            diagram = instantiate_symbol(diagram, m, int(value(point[m])))
    rest = {k: value(v) for k, v in point.items() if k in _carried_names(diagram)}
    if rest:
        diagram = diagram.substitute(rest)
    diagram = expand_concrete_boxes(diagram)
    _close_scalar(diagram)
    _close_weights(diagram)
    return diagram


def _halved(point: Mapping[str, object]) -> dict[str, object]:
    """``point`` with 1/2 for each value that is a fraction."""
    values = {k: sp.sympify(point_value(v)) for k, v in point.items()}
    return {
        k: sp.Rational(1, 2) if values[k].is_Rational and not values[k].is_Integer else v
        for k, v in point.items()
    }


PUT_IN_HEAD = "  the theorem is at "
"""The header line of a refutation whose diagrams hold some symbols at their values."""


def scalar_point(scalars: Iterable[sp.Expr], point: Mapping[str, object]) -> dict[str, object]:
    """``point`` on the symbols of ``scalars``."""
    names = {str(s) for e in scalars for s in sp.sympify(e).free_symbols}
    return {k: v for k, v in point.items() if str(k) in names}


def put_in(
    left: Diagram, right: Diagram, point: Mapping[str, object], fixed: Mapping[str, object]
) -> tuple[list[Diagram], dict[str, object], str]:
    """The two diagrams with ``fixed`` substituted, the rest of ``point`` and the text of
    ``fixed``."""
    from archytaszx.algebra.dimension import DimensionError
    from archytaszx.algebra.phase import PhaseError
    from archytaszx.algebra.scalar import ScalarError
    from archytaszx.diagram.bangbox import BangBoxError
    from archytaszx.diagram.graph import GraphError

    failures = (BangBoxError, DimensionError, GraphError, PhaseError, ScalarError)
    try:
        pair = [_pin(d, fixed) for d in (left, right)]
    except (*failures, TypeError, ValueError) as exc:
        raise NetUnsupported(f"no diagrams at the point: {exc}") from exc
    if any(set(fixed) & _carried_names(d) for d in pair):
        raise NetUnsupported("a symbol of the scalar stays open in the diagrams")
    rest = {k: v for k, v in point.items() if k not in fixed}
    return pair, rest, ", ".join(f"{k} = {v}" for k, v in sorted(fixed.items()))


def _pinned_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    name: str,
    describe: Callable[[Diagram], str] | None,
    index: Sequence[int] | None,
) -> str:
    """The refutation of ``left`` and ``right`` with ``point`` substituted, its header naming
    the point (:data:`PINNED_HEAD`), by :func:`_cluster_refutation` when it applies."""
    pair = [_pin(d, point) for d in (left, right)]
    src = _cluster_refutation(pair[0], pair[1], point, name, describe)
    if src is None:
        src = export_refutation(pair[0], pair[1], {}, name, describe, index)
    at = ", ".join(f"{k} = {v}" for k, v in sorted(point.items()))
    return src.replace("/-\n", f"/-\n{PINNED_HEAD}{at}\n", 1)


def _cluster_nets(n: int) -> tuple[LNet, LNet]:
    """``ClusterRef.cfalse n`` and ``ClusterRef.cspec n`` as networks."""

    def nd(k: str, o: Sequence[int], i: Sequence[int], ph: int = 0) -> LNode:
        return LNode(k, tuple(o), tuple(i), 0, ph)

    b = n + 2
    ns = [
        nd("X", [b], []),
        nd("F", [b + 1], [b]),
        nd("X", [b + 2], []),
        nd("F", [b + 3], [b + 2]),
        nd("Z", [b + 4, b + 5], [b + 3]),
        nd("Z", [b + 8], [b + 6, b + 7]),
        nd("F", [b + 7], [b + 5]),
        nd("X", [0], [b + 4], 1),
        nd("Z", [b + 9], [b + 8], 2),
        nd("F", [b + 10], [b + 9]),
        nd("F", [1], [b + 10]),
    ]
    for j in range(n):
        c = b + 11 + 5 * j
        o = b + 6 if j == 0 else c - 2
        last = j == n - 1
        ns += [
            nd("X", [c], []),
            nd("F", [c + 1], [c]),
            nd("Z", [o, c + 2], [c + 1]),
            nd("Z", [2 + j], [b + 1 if last else c + 3, c + 3 if last else c + 4]),
            nd("F", [c + 3 if last else c + 4], [c + 2]),
        ]
    top = b + 11 + 5 * n - 1
    false = LNet(tuple(ns), tuple(range(b, top)), tuple(range(b)))
    s = 6 * n + 12
    ms = [nd("Z", [s], []), nd("Z", [1, s + 2], [s + 1]), nd("F", [s + 3], [s + 2])]
    ms.append(nd("Z", [0, s + 3], []))
    for j in range(n):
        c = s + 4 + 3 * j
        pin = s + 1 if j == 0 else c - 3
        if j < n - 1:
            ms += [nd("Z", [2 + j, c + 1], [c]), nd("F", [c + 2], [c + 1]), nd("Z", [pin], [c + 2])]
        else:
            ms += [nd("Z", [2 + j, c], [s]), nd("F", [c + 1], [c]), nd("Z", [pin], [c + 1])]
    spec = LNet(tuple(ms), tuple(range(s, s + 3 * n + 3)), tuple(range(n + 2)))
    return false, spec


def _leg_orders(n: LNode, k: int) -> list[tuple[tuple[int, ...], ...]]:
    """Each leg order ``nodeEquiv`` accepts for ``n``, as outputs and inputs, ``k`` outputs for a
    Z spider."""
    if n.kind == "Z":
        return [(p[:k], p[k:]) for p in dict.fromkeys(itertools.permutations(n.outs + n.ins))]
    if n.kind == "X":
        return [
            (o, i)
            for o in dict.fromkeys(itertools.permutations(n.outs))
            for i in dict.fromkeys(itertools.permutations(n.ins))
        ]
    return [(n.outs, n.ins)]


def _iso(a: LNet, b: LNet) -> tuple[dict[int, int], list[int]] | None:
    """A renaming of ``a``'s summed labels and a node order taking ``a`` to ``b`` up to
    ``nodeEquiv``, None when there is none."""
    if a.bnd != b.bnd or len(a.nodes) != len(b.nodes) or sorted(a.summed) != sorted(b.summed):
        return None
    f = {x: x for x in a.bnd}
    used: set[int] = set()
    order: list[int] = []

    def go(j: int) -> bool:
        if j == len(b.nodes):
            return True
        m = b.nodes[j]
        for i, x in enumerate(a.nodes):
            if i in used or (x.kind, x.ph, x.dim) != (m.kind, m.ph, m.dim):
                continue
            if (len(x.outs), len(x.ins)) != (len(m.outs), len(m.ins)) and x.kind != "Z":
                continue
            for o, ins in _leg_orders(x, len(m.outs)):
                if len(o) != len(m.outs) or len(ins) != len(m.ins):
                    continue
                pairs = list(zip(o + ins, m.outs + m.ins, strict=True))
                new: list[int] = []
                ok = True
                inv = {v: k for k, v in f.items()}
                for s, t in pairs:
                    if f.get(s, t) != t or inv.get(t, s) != s:
                        ok = False
                        break
                    if s not in f:
                        f[s] = t
                        inv[t] = s
                        new.append(s)
                if ok:
                    used.add(i)
                    order.append(i)
                    if go(j + 1):
                        return True
                    used.discard(i)
                    order.pop()
                for s in new:
                    del f[s]
        return False

    if not go(0):
        return None
    return {x: f[x] for x in a.summed}, order


def _cluster_refutation(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    name: str,
    describe: Callable[[Diagram], str] | None,
) -> str | None:
    """The refutation by ``ClusterRef.refute_cluster`` when the pinned pair is the cluster
    stabilizer with an antipode on ``q`` (``cfalse n``, ``cspec n``) at ``d ≥ 3``, else
    None."""
    keys = {str(k) for k in point}
    if keys != {"n", "d"}:
        return None
    try:
        n, d = (int(sp.Rational(point_value(point[k]))) for k in ("n", "d"))
    except (TypeError, ValueError):
        return None
    if n < 1 or d < 3 or len(left.nodes) != 11 + 5 * n or len(right.nodes) != 4 + 3 * n:
        return None
    try:
        r = _Refuter(left, right, {}, describe)
    except (NetUnsupported, ScalarUnsupported):
        return None
    out = r.out
    false, spec = _cluster_nets(n)
    if r.arity or out.family or out.weight_tab or len(out.phases) != 3:
        return None
    if len(out.dim_exprs) != 1 or sp.sympify(out.dim_exprs[0]) != d:
        return None
    if any(out.labs.values()) or r.s0 != r.s1 or r.s0 == 0:
        return None
    if r.a.net.bnd != false.bnd or r.b.net.bnd != spec.bnd:
        return None
    for ph, sign in ((1, -1), (2, 1)):
        for k in range(d):
            got = sp.Rational(r.phase_model(ph, k))
            if (got - sp.Rational(sign * k, d)) % 1 != 0:
                return None
    isos: list[tuple[dict[int, int], list[int]] | None] = []
    for got, want in ((r.a.net, false), (r.b.net, spec)):
        if got == want:
            isos.append(None)
            continue
        m = _iso(want, got)
        if m is None:
            return None
        isos.append(m)
    out.phases[1] = f"fun k => ClusterRef.cph1 {d} k"
    out.phases[2] = f"fun k => ClusterRef.cph2 {d} k"
    s = r.scalar_text(r.s0)
    decls = [
        (
            f"/-- The environment meets `ClusterRef.CEnv` at `d = {d}`. -/\n"
            f"theorem clEnv : ClusterRef.CEnv E {d} :=\n"
            "  ⟨by norm_num, fun l => (ClusterRef.labDim_zero E (by decide +kernel) l).trans rfl,\n"
            "    rfl, fun k _ => by simp [E, Φ, ex_zero],\n"
            f"    fun k hk => ClusterRef.ex_cph1 {d} (by norm_num) k hk,\n"
            f"    fun k _ => ClusterRef.ex_cph2 {d} (by norm_num) k⟩"
        )
    ]
    sides = []
    for lab, ref, m in ((r.a, "cfalse", isos[0]), (r.b, "cspec", isos[1])):
        tag = lab.name
        if m is None:
            decls.append(
                f"/-- `{tag}` is `ClusterRef.{ref} {n}`. -/\n"
                f"theorem cl{tag} : {tag} = ClusterRef.{ref} {n} := by decide +kernel"
            )
            sides.append(f"(by rw [cl{tag}]; exact Equal.refl _ _ _)")
        else:
            pi, order = m
            pis = ", ".join(f"({a}, {b})" for a, b in sorted(pi.items()))
            ps = ", ".join(map(str, order))
            decls.append(
                f"/-- `{tag}` is `ClusterRef.{ref} {n}` relabelled and reordered. -/\n"
                f"theorem cl{tag} : isoOK labs (ClusterRef.{ref} {n}) {tag} [{pis}] "
                f"[{ps}] = true := by decide +kernel"
            )
            sides.append(f"(iso E ({s}) (ClusterRef.{ref} {n}) {tag} [{pis}] [{ps}] cl{tag})")
    if all(m is None for m in isos):
        body = (
            f"ClusterRef.refute_cluster clEnv (by norm_num) {n} (by norm_num) (by nzt) rfl "
            f"cl{r.a.name} cl{r.b.name}"
        )
    else:
        body = (
            f"fun h => ClusterRef.refute_cluster clEnv (by norm_num) {n} (by norm_num) "
            f"(s₁ := {s}) (by nzt) rfl rfl rfl ({sides[0]}.trans (h.trans {sides[1]}.symm))"
        )
    decls.append(
        f"/-- The diagrams are not equal (`ClusterRef.refute_cluster`). -/\n"
        f"theorem {name} :\n    {r.statement()} :=\n  {body}"
    )
    out.decls += decls
    r.diagram_negation(name)
    src = out.source(lead="  refutation by ClusterRef.refute_cluster")
    return refutation_imports(src).replace(
        "\nimport ArchytasZX.GaussSign\n",
        "\nimport ArchytasZX.GaussSign\nimport ArchytasZX.ClusterRef\n",
        1,
    )


def pinned_point(source: str) -> dict[str, str] | None:
    """The point a :func:`_pinned_refutation` names in its header, None for any other source."""
    head = source.split("-/")[0]
    for line in head.splitlines():
        if line.startswith(PINNED_HEAD):
            at = line.removeprefix(PINNED_HEAD)
            return dict(re.findall(r"(\w+) = ([^,]+)", at))
    return None


def _carried_names(diagram: Diagram) -> set[str]:
    """The symbol names in ``diagram``'s scalar, phases and port dimensions."""
    names = set(diagram.scalar.free_symbols)
    for node in diagram.nodes.values():
        for port in (*node.inputs, *node.outputs):
            names |= port.dim.free_symbols
        if node.phase is not None:
            names |= node.phase.free_symbols
    return names


def _close_scalar(diagram: Diagram) -> None:
    """Replaces a closed scalar holding ``exp`` by its form over cosines, expanded and then
    simplified when that holds no ``exp`` or ``cos``, else simplified whole and checked equal."""
    from archytaszx.algebra.scalar import Scalar

    e = diagram.scalar.to_sympy()
    if e.free_symbols or not e.has(sp.exp):
        return
    with contextlib.suppress(Exception):
        c = sp.expand(e.rewrite(sp.cos))
        if not c.has(sp.exp) and not c.has(sp.cos):
            diagram.set_scalar(Scalar(simplify(c)))
            return
        c = simplify(e.rewrite(sp.cos))
        if not c.has(sp.exp) and not c.has(sp.cos) and agrees(c, e) and (c - e).equals(0) is True:
            diagram.set_scalar(Scalar(c))


def _closed(e: sp.Expr) -> sp.Expr:
    """The closed expression ``e`` with each ``exp`` of a rational number of turns written in
    radicals and each sum, product and integer power holding one brought to a denominator free
    of radicals, bottom up."""
    if not e.has(sp.exp):
        return e
    if isinstance(e, sp.exp):
        return e.rewrite(sp.cos)
    out = e.func(*(_closed(a) for a in e.args))
    if out.has(sp.exp, sp.cos) or not (
        out.is_Add or out.is_Mul or (out.is_Pow and out.exp.is_Integer)
    ):
        return out
    num, den = (sp.expand(p) for p in sp.fraction(sp.together(out)))
    bar = sp.expand(sp.conjugate(den))
    return sp.expand(radsimp(sp.expand(num * bar) / sp.expand(den * bar)))


def _close_weights(diagram: Diagram) -> None:
    """Replaces each closed spider weight holding ``exp`` by its form in radicals
    (:func:`_closed`) when that holds no ``exp`` or ``cos``."""
    from archytaszx.algebra.phase import PhaseVector
    from archytaszx.algebra.scalar import Scalar

    for key, node in list(diagram.nodes.items()):
        phase = node.phase
        if phase is None or not phase.is_weighted or not phase.dim.is_concrete:
            continue
        found: dict[int, Scalar] = {}
        for i, w in phase.weights().items():
            e = w.to_sympy()
            if e.free_symbols or not e.has(sp.exp):
                continue
            c = _closed(e)
            if not c.has(sp.exp, sp.cos):
                found[i] = Scalar(c)
        if found:
            weights = {**phase.weights(), **found}
            diagram.set_phase(
                key, PhaseVector(phase.dim, phase.entries(), phase.stored_rule, weights=weights)
            )


def _weighted(kind: Any) -> bool:
    """Mirror of `!Kind.noZW`."""
    h = _head(kind)
    return h in ("ZW", "XW") or (h == "Bun" and _weighted(kind[2]))


def _phased(kind: Any) -> bool:
    """Mirror of `Kind.phased`: the kind reads a phase or coefficient vector."""
    h = _head(kind)
    if h == "Bun":
        return _phased(kind[2])
    return h in ("Z", "X", "ZB", "XB", "ZW", "XW")


def _mult_phases(diagram: Diagram) -> bool:
    """True when some node phase of ``diagram`` holds one of its bang-box multiplicities."""
    from archytaszx.diagram.bangbox import free_mult_symbols

    mults = free_mult_symbols(diagram)
    return bool(mults) and any(
        node.phase is not None and node.phase.free_symbols & mults
        for node in diagram.nodes.values()
    )


def _nat(e: sp.Expr, names: Mapping[sp.Symbol, str]) -> str:
    e = sp.sympify(e)
    if e.is_Integer:
        return str(int(e))
    if e.is_Symbol:
        return names[e]
    if e.is_Add:
        return "(" + " + ".join(_nat(a, names) for a in e.args) + ")"
    if e.is_Mul:
        return "(" + " * ".join(_nat(a, names) for a in e.args) + ")"
    if e.is_Pow and e.args[1].is_Integer and int(e.args[1]) >= 0:
        return f"({_nat(e.args[0], names)} ^ {int(e.args[1])})"
    if e.is_Pow:
        return f"({_nat(e.args[0], names)} ^ {_nat(e.args[1], names)})"
    raise NetUnsupported(f"{e} is not a natural number expression")


def _interfaces_differ(left: Diagram, right: Diagram) -> bool:
    ll, lr = _legs(left), _legs(right)
    return len(ll) != len(lr) or any(
        sp.expand(a - b) != 0 or sp.expand(m - n) != 0
        for (a, m), (b, n) in zip(ll, lr, strict=False)
    )


class _Refuter:
    """Evaluates both networks at one point and writes the refutation."""

    closed = False
    summed_at: Mapping[int, int] | None = None
    order: Sequence[int] | None = None

    def __init__(
        self,
        left: Diagram,
        right: Diagram,
        point: Mapping[str, object],
        describe: Callable[[Diagram], str] | None,
        opaque: bool = False,
        interface: bool = False,
    ) -> None:
        self.out = _Export(describe or (lambda d: f"a diagram of {len(d.nodes)} nodes"))
        self.out.poly_phases = True
        self.out.sym.deltas = True
        self.out.sc.closed = self.closed
        self.hint: tuple[int, ...] | None = None
        self.point = {str(k): point_value(v) for k, v in point.items()}
        self.out.sym.counts = scalar_counts(left, right)
        for d in (left, right):
            for box in d.bang_boxes.values():
                for s in sorted(box.multiplicity.to_sympy().free_symbols, key=str):
                    self.out.mult_index(str(s))
        self.a = self.out.labelled(left)
        n_l = len(left.boundary_outputs) + len(left.boundary_inputs)
        n_r = len(right.boundary_outputs) + len(right.boundary_inputs)
        self.arity = n_l != n_r
        if self.arity and (left.bang_boxes or right.bang_boxes):
            raise NetUnsupported("the boundaries differ in size within a family")
        self.b_diagram = right
        self.sides = (left, right)
        if self.arity or interface:
            base = self.out.next_label
            self.b = self.out.labelled(right, list(range(base, base + n_r)))
        else:
            self.b = self.out.labelled(right)
        self.out.register(left)
        self.out.register(right)
        self.s0 = self.out.scalar(left.scalar)
        self.s1 = self.out.scalar(right.scalar)
        self.loose: list[str] = []
        if self.out.sc.opaques and (interface or self.arity):
            self.loose = self.take_opaques()
        elif self.out.sc.opaques and not opaque:
            raise NetUnsupported("a diagram scalar has no exact Lean form")
        self.set_params()

    def set_params(self) -> None:
        """The export's binders, without ``0 < n`` for a count or a parameter that is 0 at the
        point."""
        self.out.from_zero = {raw for raw, v in self.point.items() if v == 0}
        self.out.bind_table_mults()
        self.out.set_params(*self.sides)

    def positive_args(self, params: Sequence[tuple[str, str, str]]) -> list[str]:
        """Proofs that the ``(raw, name, type)`` assumed positive are, and that every scalar is
        defined."""
        proofs = ["(by norm_num)"] * len(self.out.positive([(n, ty) for _, n, ty in params]))
        for c in (*self.out.where, *self.out.where_mults):
            proofs.append(
                "(by intro k h1 h2; interval_cases k <;> norm_num)" if c.ranges else "(by norm_num)"
            )
        return proofs

    # values at the point

    def val(self, expr: object) -> sp.Expr:
        e = sp.sympify(expr)
        subs = {}
        for s in e.free_symbols:
            if str(s) not in self.point:
                raise NetUnsupported(f"the counterexample gives no value for {s}")
            subs[s] = self.point[str(s)]
        value = e.xreplace(subs)
        return value if value.is_Rational else exact(value)

    def nat(self, expr: object) -> int:
        v = self.val(expr)
        if not v.is_Integer or int(v) < 0:
            raise NetUnsupported(f"{expr} = {v} is not a natural number")
        return int(v)

    weights_ok = True
    sparse_all = False
    free_plan = False
    root_first = False
    lmul: sp.Expr = sp.Integer(1)
    root = 0
    u = 0
    ui = 0

    def setup_env(self) -> None:
        if any(_weighted(n.kind) for lab in (self.a, self.b) for n in lab.net.nodes):
            if not self.weights_ok:
                raise NetUnsupported("a coefficient spider has no cyclotomic entry")
            if self.out.family:
                raise NetUnsupported("a coefficient spider in a family")
        out = self.out
        self.ks = [self.nat(e) for e in out.mult_exprs] if out.family else []
        base = [self.nat(e) for e in out.dim_exprs]
        self.dimv_tab: dict[int, int] = {}
        for i in range(len(out.dims)):
            if out.family and i in out.bund_of:
                self.dimv_tab[i] = base[out.root(i)] ** math.prod(
                    self.mult(m) for m in out.chain(i)
                )
            else:
                self.dimv_tab[i] = base[i]

    def dimv(self, i: int) -> int:
        return self.dimv_tab.get(i, 1)

    def mult(self, m: int) -> int:
        return self.ks[m] if m < len(self.ks) else 0

    def labdim(self, lab: int) -> int:
        return self.dimv(self.out.labs.get(lab, 0))

    def phase_model(self, ph: int, k: int) -> sp.Expr:
        """Entry ``k`` of phase vector ``ph`` in the parameters."""
        specs = self.out.phase_specs
        entries, rule = specs[ph] if ph < len(specs) else ({}, None)
        v = entries.get(k, sp.Integer(0))
        if rule is not None and k != 0:
            v = v + rule.xreplace({INDEX: k})
        return sp.sympify(v)

    def phase(self, ph: int, k: int) -> sp.Rational:
        out = self.val(self.phase_model(ph, k))
        if not out.is_Rational:
            raise NetUnsupported(f"the phase {out} is not a rational number of turns")
        return sp.Rational(out)

    # the exact evaluator, a mirror of `evalT` and `sqL`

    def bundled(self, d: int, vs: Sequence[int], cs: Sequence[tuple[int, ...]]) -> list[int]:
        n = max(len(vs) - len(cs), 0)
        return list(vs[:n]) + [
            y for v, c in zip(vs[n:], cs, strict=False) for y in self.digs_c(d, c, v)
        ]

    def digs_c(self, d: int, c: tuple[int, ...], v: int) -> list[int]:
        if not c:
            return [v]
        b = d ** math.prod(self.mult(x) for x in c[1:])
        return [y for i in range(self.mult(c[0])) for y in self.digs_c(d, c[1:], v // b**i % b)]

    def copy_legs(
        self, d: int, i: int, cs: Sequence[tuple[int, ...]], vs: Sequence[int]
    ) -> list[int]:
        out = []
        for c, v in zip(cs, vs, strict=False):
            b = d ** math.prod(self.mult(x) for x in c)
            out.append(v // b**i % b)
        return out

    def tz(self, ph: int, d: int, vs: Sequence[int]) -> Vec:
        out: Vec = {}
        ks_ = range(d) if not vs else [vs[0]] if vs[0] < d else []
        for k in ks_:
            if all(v == k for v in vs):
                e, ks = self.P(ph, k)
                _add(out, (ks, e), 1, self.M)
        return out

    def tx(self, ph: int, d: int, os: Sequence[int], is_: Sequence[int]) -> Vec:
        """Kept per (phase, dimension, q·Σos + q(d-1)·Σis mod M)."""
        q = self.M // d
        c = (q * sum(os) + q * (d - 1) * sum(is_)) % self.M
        memo: dict[Any, Vec] = self.__dict__.setdefault("_tx", {})
        key = (self.M, ph, d, c)
        out = memo.get(key)
        if out is None:
            out = {}
            for k in range(d):
                e, ks = self.P(ph, k)
                _add(out, (ks, e + k * c), 1, self.M)
            memo[key] = out
        return dict(out)

    @staticmethod
    def twz(d: int, os: Sequence[int], i: int) -> int:
        if i == 0:
            return 1 if all(o == 0 for o in os) else 0
        return 1 if i < d and [o for o in os if o != 0] == [i] else 0

    def tensor(self, kind: Any, d: int, ph: int, os: Sequence[int], is_: Sequence[int]) -> Vec:
        h = _head(kind)
        one = len(os) == 1 and len(is_) == 1
        if h == "Z":
            return self.tz(ph, d, [*os, *is_])
        if h == "X":
            return self.tx(ph, d, os, is_)
        if h == "F":
            return {((), (self.M // d * (os[0] * is_[0])) % self.M): 1} if one else {}
        if h == "T":
            return _const(1 if os[0] == 0 or os[0] == is_[0] else 0) if one else {}
        if h == "Ti":
            if not one:
                return {}
            o, i = os[0], is_[0]
            return _const(1 if o == i else -1 if o == 0 and i >= 1 else 0)
        if h == "W":
            return _const(self.twz(d, os, is_[0])) if len(is_) == 1 else {}
        if h == "I":
            return _const(1 if one and os[0] == is_[0] and os[0] < d else 0) if one else {}
        if h == "ZP":
            vs = [*os, *is_]
            if len(vs) != 2:
                return {}
            return {((), self.M // d * (kind[3] * vs[0] * vs[1] % d)): 1}
        if h == "ZW":
            out: Vec = {}
            vs = [*os, *is_]
            for k in range(d):
                if all(v == k for v in vs):
                    for key, c in self.ctab[(ph, k)].items():
                        _add(out, key, c, self.M)
            return out
        if h == "XW":
            q = self.M // d
            out = {}
            for k in range(d):
                shift = q * (k * sum(os)) + q * ((d - 1) * (k * sum(is_)))
                for (ks, e), c in self.ctab[(ph, k)].items():
                    _add(out, (ks, e + shift), c, self.M)
            return out
        if h == "ZB":
            return self.tz(ph, d, [*os, *self.bundled(d, is_, kind[1])])
        if h == "XB":
            return self.tx(ph, d, self.bundled(d, os, kind[1]), self.bundled(d, is_, kind[2]))
        if h == "WB":
            if len(is_) != 1:
                return {}
            return _const(self.twz(d, self.bundled(d, os, kind[1]), is_[0]))
        if h == "Bun":
            b = kind[2]
            acc: Vec = {((), 0): 1}
            for i in range(self.mult(kind[1])):
                acc = _mul(
                    acc,
                    self.tensor(
                        b,
                        d,
                        ph,
                        self.copy_legs(d, i, _outcs(b, len(os)), os),
                        self.copy_legs(d, i, _incs(b, len(is_)), is_),
                    ),
                    self.M,
                )
                if not acc:
                    break
            return acc
        return {}

    def node(self, n: LNode, sigma: Mapping[int, int]) -> Vec:
        os = [sigma.get(x, 0) for x in n.outs]
        is_ = [sigma.get(x, 0) for x in n.ins]
        h = _head(n.kind)
        if h in ("B", "S"):
            s, t = self.dimv(n.dim), self.dimv(n.ph)
            if h == "B" and len(os) == 1 and len(is_) == 2:
                k, (a, b) = os[0], is_
            elif h == "S" and len(os) == 2 and len(is_) == 1:
                (a, b), k = os, is_[0]
            else:
                return {}
            return _const(1 if a < s and b < t and k == a * t + b else 0)
        return self.tensor(n.kind, self.dimv(n.dim), n.ph, os, is_)

    def qc(self, kind: Any) -> int:
        """Mirror of `qcW`."""
        h = _head(kind)
        if h in ("ZW", "XW"):
            return 1
        if h == "Bun":
            return self.mult(kind[1]) * self.qc(kind[2])
        return 0

    def sqw_list(self, net: LNet) -> list[tuple[int, int, int, int]]:
        """Mirror of `sqLW`."""
        out = []
        for n, (d, c) in zip(net.nodes, self.sq_list(net), strict=True):
            bs = _head(n.kind) in ("B", "S")
            out.append((d, c, self.qtab.get(n.ph, 1), 0 if bs else self.qc(n.kind)))
        return out

    def sqc(self, kind: Any, d: int, no: int, ni: int) -> int:
        h = _head(kind)
        if h in ("X", "XW"):
            return no + ni
        if h == "F":
            return 1
        if h == "XB":
            return len(self.bundled(d, [0] * no, kind[1])) + len(self.bundled(d, [0] * ni, kind[2]))
        if h == "Bun":
            return self.mult(kind[1]) * self.sqc(kind[2], d, no, ni)
        return 0

    def sq_list(self, net: LNet) -> list[tuple[int, int]]:
        return [
            (
                self.dimv(n.dim),
                0
                if _head(n.kind) in ("B", "S")
                else self.sqc(n.kind, self.dimv(n.dim), len(n.outs), len(n.ins)),
            )
            for n in net.nodes
        ]

    def groups(self, net: LNet, sigma: Mapping[int, int]) -> dict[tuple[int, ...], list[int]]:
        """The entry as groups, by contraction for a large network."""
        if self.use_plan(net):
            return self.final_groups(self.plan_of(net)[2], sigma)
        return self.groups_brute(net, sigma)

    def plan_of(self, net: LNet) -> tuple[list[Any], list[tuple[int, list[Any]]], list[Any]]:
        cache: dict[int, tuple[list[Any], list[tuple[int, list[Any]]], list[Any]]] = (
            self.__dict__.setdefault("_plans", {})
        )
        if id(net) not in cache:
            cache[id(net)] = self.plan(net)
        return cache[id(net)]

    def eval_rewrites(
        self,
        env: str,
        gs: str,
        keys: str,
        nets: Sequence[tuple[str, LNet, Any, Any]],
        at: Mapping[int, int],
        sigma: str = "σ0",
    ) -> tuple[str, str, list[str]]:
        """The `rw` terms for each network's entry at the boundary assignment ``at`` (named
        ``sigma``), the `show` terms for its constant and groups, and the declarations of its
        contraction."""
        M = self.M
        evals, shows, decls = [], [], []
        for name, net, sq, g in nets:
            shows.append(
                f"show sqL {_paren(env)}.shape {name} = {_list_pairs(sq)} from by decide +kernel"
            )
            if self.use_plan(net):
                decls += self.plan_decls(name, self.plan(net, at), f"{_paren(env)}.shape.dim")
                evals.append(
                    f"eval_ve_at {_paren(env)} {M} {gs} Pt {keys} {name} (by norm_num) "
                    f"{K} hP {sigma} L{name} {K} {K} ST{name} FN{name} {K} CH{name} {K} {K} {K}"
                )
                evals.append(
                    f"eval_ve_groups {_paren(env)} {M} {gs} (by norm_num) FN{name} {sigma}"
                )
                shows.append(
                    f"show gnorm {M} (ffold {_paren(env)}.shape.dim FN{name} {sigma}) = "
                    f"{_groups_text(g)} from by decide +kernel"
                )
            else:
                evals.append(
                    f"eval_cyc {_paren(env)} {M} {gs} Pt {keys} {name} {sigma} "
                    f"(by norm_num) (by decide +kernel) hP"
                )
                shows.append(
                    f"show evalG {_paren(env)}.shape {M} Pt {name} {sigma} = "
                    f"{_groups_text(g)} from by decide +kernel"
                )
        return ", ".join(evals), ", ".join(shows), decls

    def groups_brute(self, net: LNet, sigma: Mapping[int, int]) -> dict[tuple[int, ...], list[int]]:
        """Mirror of `evalG`: one vector of length `M` per atom monomial, zero ones dropped."""
        total: Vec = {}
        ranges = [range(self.labdim(x)) for x in net.summed]
        if math.prod(len(r) for r in ranges) * max(len(net.nodes), 1) > MAX_TERMS:
            raise NetUnsupported("the networks are too large to evaluate at the counterexample")
        for values in itertools.product(*ranges):
            tau = dict(sigma)
            for x, v in zip(net.summed, values, strict=True):
                tau[x] = v
            acc: Vec = {((), 0): 1}
            for n in net.nodes:
                acc = _mul(acc, self.node(n, tau), self.M)
                if not acc:
                    break
            for key, c in acc.items():
                _add(total, key, c, self.M)
        out: dict[tuple[int, ...], list[int]] = {}
        for (ks, e), c in total.items():
            out.setdefault(ks, [0] * self.M)[e] += c
        return {k: v for k, v in sorted(out.items()) if any(v)}

    # contraction, a mirror of `leafOK`, `leafAt`, `elimNew` and `chainNew`

    def table(self, scope: Sequence[int], entry: Callable[[dict[int, int]], Vec]) -> list[Vec]:
        dims = [self.labdim(x) for x in scope]
        if math.prod(dims) > MAX_TERMS:
            raise NetUnsupported("a factor table is too large at the counterexample")
        out = []
        terms = self.__dict__.get("_vec_terms", 0)
        for i in range(math.prod(dims)):
            tau, rest = {}, i
            for x, d in zip(scope, dims, strict=True):
                tau[x], rest = rest % d, rest // d
            value = entry(tau)
            terms += len(value)
            if terms > MAX_TERMS:
                raise NetUnsupported(
                    f"the factor tables hold more than {MAX_TERMS} terms at the counterexample"
                )
            out.append(value)
        self.__dict__["_vec_terms"] = terms
        return out

    def at(self, fac: tuple[tuple[int, ...], list[Vec]], tau: Mapping[int, int]) -> Vec:
        scope, tab = fac
        i, mul = 0, 1
        for x in scope:
            i += tau.get(x, 0) * mul
            mul *= self.labdim(x)
        return tab[i] if i < len(tab) else {}

    def plan_order(
        self, scopes: Sequence[tuple[int, ...]], left: Sequence[int]
    ) -> list[tuple[int, tuple[int, ...]]]:
        """Each label of ``left`` in elimination order with its new factor's scope, from the
        factor scopes alone; raises when a factor has over `MAX_TERMS` entries."""
        if any(math.prod(self.labdim(x) for x in sc) > MAX_TERMS for sc in scopes):
            raise NetUnsupported("a factor table is too large at the counterexample")
        facs = dict(enumerate(scopes))
        order: list[tuple[int, tuple[int, ...]]] = []
        holds: dict[int, set[int]] = {l: set() for l in left}
        for i, sc in facs.items():
            for x in sc:
                holds.setdefault(x, set()).add(i)

        def cost(l: int) -> int:
            return math.prod(self.labdim(x) for x in {x for i in holds[l] for x in facs[i]} - {l})

        costs = {l: cost(l) for l in left}
        heap = [(c, l) for l, c in costs.items()]
        heapq.heapify(heap)
        while costs:
            c, l = heapq.heappop(heap)
            if costs.get(l) != c:
                continue
            del costs[l]
            ins = sorted(holds[l])
            scope = tuple(dict.fromkeys(x for i in ins for x in facs[i] if x != l))
            if math.prod(self.labdim(x) for x in scope) * self.labdim(l) > MAX_TERMS:
                raise NetUnsupported("an intermediate factor is too large")
            for i in ins:
                for x in facs.pop(i):
                    holds[x].discard(i)
            new = len(scopes) + len(order)
            facs[new] = scope
            for x in scope:
                holds[x].add(new)
            for x in scope:
                if x in costs and costs[x] != (c := cost(x)):
                    costs[x] = c
                    heapq.heappush(heap, (c, x))
            order.append((l, scope))
        return order

    def plan(
        self, net: LNet, at: Mapping[int, int] | None = None
    ) -> tuple[list[Any], list[tuple[int, list[Any]]], list[Any]]:
        """Leaves, elimination steps and final factors of ``net``; with ``at``, the leaves read
        the boundary labels from ``at`` and leave them out of their scopes."""
        pinned = dict(at or {})

        def leaf_of(n: LNode) -> Callable[[dict[int, int]], Vec]:
            return lambda tau: self.node(n, {**tau, **pinned})

        self.__dict__["_vec_terms"] = 0

        scopes = [
            tuple(x for x in dict.fromkeys((*n.outs, *n.ins)) if x not in pinned) for n in net.nodes
        ]
        order = self.plan_order(scopes, list(dict.fromkeys(net.summed)))
        leaves = []
        for n, sc in zip(net.nodes, scopes, strict=True):
            leaves.append((sc, self.table(sc, leaf_of(n))))
        facs = list(leaves)
        steps = []
        for l, scope in order:
            ins = [f for f in facs if l in f[0]]
            outs = [f for f in facs if l not in f[0]]

            def entry(tau: dict[int, int], ins: list[Any] = ins, l: int = l) -> Vec:
                total: Vec = {}
                for j in range(self.labdim(l)):
                    t2 = {**tau, l: j}
                    acc: Vec = {((), 0): 1}
                    for f in ins:
                        acc = _mul(acc, self.at(f, t2), self.M)
                        if not acc:
                            break
                    for key, c in acc.items():
                        _add(total, key, c, self.M)
                return total

            new = (scope, self.table(scope, entry))
            facs = outs + [new]
            steps.append((l, list(facs)))
        return leaves, steps, facs

    def final_groups(
        self, final: list[Any], sigma: Mapping[int, int]
    ) -> dict[tuple[int, ...], list[int]]:
        acc: Vec = {((), 0): 1}
        for f in final:
            acc = _mul(acc, self.at(f, sigma), self.M)
        out: dict[tuple[int, ...], list[int]] = {}
        for (ks, e), c in acc.items():
            out.setdefault(ks, [0] * self.M)[e] += c
        return {k: v for k, v in sorted(out.items()) if any(v)}

    def use_plan(self, net: LNet) -> bool:
        return math.prod(self.labdim(x) for x in dict.fromkeys(net.summed)) > BRUTE_LIMIT

    def plan_decls(
        self, tag: str, plan: tuple[list[Any], list[Any], list[Any]], dim: str
    ) -> list[str]:
        """Each factor a definition, each factor list between steps the list of their names,
        each step's `elimNew` a `decide +kernel` theorem of its own and `CH{tag}` the chain
        through `chainNew_step`."""
        leaves, steps, _final = plan
        out: list[str] = []
        scopes: dict[str, tuple[int, ...]] = {}

        def fac(name: str, f: Any) -> str:
            scopes[name] = tuple(f[0])
            out.append(f"def {name} : Fac := {_fac(f, self.labdim)}")
            return name

        state = [fac(f"{tag}a{i}", f) for i, f in enumerate(leaves)]
        lists = [state]
        news = []
        for k, (l, fs) in enumerate(steps):
            new = fac(f"{tag}b{k}", fs[-1])
            news.append((l, new))
            state = [x for x in state if l not in scopes[x]] + [new]
            assert [scopes[x] for x in state] == [tuple(f[0]) for f in fs]
            lists.append(state)
        for k, st in enumerate(lists):
            body = "[" + ", ".join(st) + "]" if st else "([] : List Fac)"
            out.append(f"def {tag}F{k} : List Fac := {body}")
        n = len(news)
        out.append(f"def {tag}S{n} : List (ℕ × Fac) := []")
        for k in range(n - 1, -1, -1):
            l, new = news[k]
            out.append(f"def {tag}S{k} : List (ℕ × Fac) := ({l}, {new}) :: {tag}S{k + 1}")
        out.append(
            f"theorem {tag}C{n} : chainNew {self.M} {dim} {tag}F{n} {tag}S{n} {tag}F{n} = true :="
        )
        out[-1] += f"\n  chainNew_nil {self.M} {dim} {tag}F{n}"
        for k in range(n - 1, -1, -1):
            l, new = news[k]
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}E{k} : "
                f"elimNew {self.M} {dim} {l} {tag}F{k} {new} = true := by decide +kernel"
            )
            head = f"chainNew {self.M} {dim} {tag}F{k} {tag}S{k} {tag}F{n} = true"
            out.append(
                f"theorem {tag}C{k} : {head} :=\n  chainNew_step {self.M} {dim} {l} {tag}F{k} "
                f"{tag}F{k + 1} {new} {tag}S{k + 1} {tag}F{n} {tag}E{k} rfl {tag}C{k + 1}"
            )
        out.append(f"/-- The leaves of {tag}. -/\ndef L{tag} : List Fac := {tag}F0")
        out.append(f"/-- The eliminations of {tag}. -/\ndef ST{tag} : List (ℕ × Fac) := {tag}S0")
        out.append(f"/-- The final factors of {tag}. -/\ndef FN{tag} : List Fac := {tag}F{n}")
        out.append(
            f"theorem CH{tag} : chainNew {self.M} {dim} L{tag} ST{tag} FN{tag} = true := {tag}C0"
        )
        return out

    # the order of ζ

    def zero_vector(self, ph: int) -> bool:
        """The phase vector ``ph`` is zero at every index."""
        specs = self.out.phase_specs
        entries, rule = specs[ph] if ph < len(specs) else ({}, None)
        if rule is not None and sp.sympify(rule) != 0:
            return False
        return all(sp.sympify(v) == 0 for v in entries.values())

    def wide(self) -> bool:
        """A phased node is wider than `MAX_TERMS`, the order chosen has a cyclotomic field
        above `MAX_CYCLOTOMIC_DEGREE` or a phase vector is sparse."""
        m = getattr(self, "M", None)
        if m is None:
            return bool(getattr(self, "wide_node", False))
        return bool(getattr(self, "sparse", {})) or sp.totient(m) > MAX_CYCLOTOMIC_DEGREE

    def sparse_of(self, ph: int) -> dict[int, sp.Rational] | None:
        """The entries of the phase vector ``ph`` at the point, when its Lean body is a chain of
        at most `MAX_SPARSE` cases and it has no rule."""
        specs = self.out.phase_specs
        entries, rule = specs[ph] if ph < len(specs) else ({}, None)
        if (
            rule is not None
            or self.out.family
            or ph in self.out.phase_tables
            or ph in self.out.phase_polys
        ):
            return None
        if len(entries) > MAX_SPARSE:
            return None
        return {k: self.phase(ph, k) for k in sorted(entries)}

    def choose_m(self) -> None:
        needs = {1}
        self.keys: list[tuple[int, int]] = []
        self.ckeys: list[tuple[int, int]] = []
        self.zs: list[int] = []
        self.tabs: dict[int, tuple[list[int], int]] = {}
        self.polys: dict[int, DigitPoly] = {}
        self.sparse: dict[int, dict[int, sp.Rational]] = {}
        seen: set[tuple[int, int]] = set()
        dens: list[sp.Rational] = []
        for net in (self.a.net, self.b.net):
            for n in net.nodes:
                if _head(n.kind) in ("B", "S"):
                    continue
                d = self.dimv(n.dim)
                if d <= 0:
                    raise NetUnsupported("a node of dimension 0")
                needs.add(d)
                if not _phased(n.kind):
                    continue
                if (
                    (self.sparse_all or d >= SPARSE_DIM)
                    and not _weighted(n.kind)
                    and not self.zero_vector(n.ph)
                ):
                    sv = self.sparse.get(n.ph) or self.sparse_of(n.ph)
                    if sv is not None:
                        self.sparse[n.ph] = sv
                        needs.update(int(t.q) for t in sv.values())
                        continue
                dp = self.out.phase_polys.get(n.ph)
                if dp is not None and not self.out.family and not _weighted(n.kind):
                    self.polys[n.ph] = dp
                    needs.add(dp.den)
                    continue
                if d > MAX_TERMS and (_weighted(n.kind) or not self.zero_vector(n.ph)):
                    self.wide_node = True
                    raise NetUnsupported(f"a node of dimension {d}, above {MAX_TERMS}")
                if _weighted(n.kind):
                    for j in range(d):
                        if (n.ph, j) not in self.ckeys:
                            self.ckeys.append((n.ph, j))
                    continue
                if self.zero_vector(n.ph):
                    if n.ph not in self.zs:
                        self.zs.append(n.ph)
                    continue
                tab = self.out.phase_tables.get(n.ph)
                if tab is not None and not self.out.family:
                    self.tabs[n.ph] = tab
                    needs.add(tab[1])
                    continue
                for j in range(d):
                    if (n.ph, j) not in seen:
                        seen.add((n.ph, j))
                        self.keys.append((n.ph, j))
                        dens.append(self.phase(n.ph, j))
        for t in dens:
            needs.add(int(t.q))
        self.atoms_seen: set[sp.Expr] = set()
        for e in (self.at_point(self.s0), self.at_point(self.s1)):
            needs |= self.atom_needs(e)
        for ph, j in self.ckeys:
            for _ks, part in self.coef_parts(ph, j):
                needs |= self.atom_needs(part)
        for net in (self.a.net, self.b.net):
            for d, c in self.sq_list(net):
                if c:
                    needs |= self.atom_needs(Rt(d))
        self.M = math.lcm(*needs)
        if self.root_first and _radicands(self) and sp.totient(self.M) > ROOT_DEGREE:
            raise RootFirst(f"square roots in a cyclotomic field above degree {ROOT_DEGREE}")
        self.ptab: dict[tuple[int, int], tuple[int, tuple[int, ...]]] = {}
        for (ph, j), t in zip(self.keys, dens, strict=True):
            self.ptab[(ph, j)] = (int((t * self.M) % self.M), ())
        self.qtab: dict[int, int] = {}
        self.ctab: dict[tuple[int, int], Vec] = {}
        polys = {
            key: [(ks, self.poly(part)) for ks, part in self.coef_parts(*key)] for key in self.ckeys
        }
        for (ph, _j), parts in polys.items():
            for _ks, f in parts:
                for c in f.coeffs():
                    self.qtab[ph] = math.lcm(self.qtab.get(ph, 1), int(sp.Rational(c).q))
        for (ph, j), parts in polys.items():
            vec: Vec = {}
            for ks, f in parts:
                for (e,), c in f.terms():
                    _add(vec, (ks, int(e)), int(sp.Rational(c) * self.qtab[ph]), self.M)
            self.ctab[(ph, j)] = vec

    def coef_parts(self, ph: int, k: int) -> list[tuple[tuple[int, ...], sp.Expr]]:
        """Coefficient ``k`` of ``ph`` as ``[((), A), ((1,), B)]`` with value ``A + B √root``
        when :attr:`root` is set (:func:`_root_split`), else ``[((), coefficient)]``."""
        e = self.coef_at(ph, k)
        if not self.root:
            return [((), e)]
        a, b = _root_split(e, self.root)
        return [((), a), ((1,), b)] if b != 0 else [((), a)]

    def coef_at(self, ph: int, k: int) -> sp.Expr:
        """Coefficient ``k`` of the weighted spider vector ``ph`` at the point."""
        if k == 0:
            return sp.Integer(1)
        body = self.out.weight_tab.get(ph)
        models = self.out.coef_models.get(body) if body is not None else None
        if models is None:
            raise NetUnsupported("a coefficient vector without concrete entries")
        return self.at_point(models.get(k, sp.Integer(1)))

    def P(self, ph: int, k: int) -> tuple[int, tuple[int, ...]]:
        dp = getattr(self, "polys", {}).get(ph)
        if dp is not None:
            return (dp.value(k) * (self.M // dp.den)) % self.M, ()
        tab = getattr(self, "tabs", {}).get(ph)
        if tab is not None:
            nums, den = tab
            return ((nums[k] if k < len(nums) else 0) * (self.M // den)) % self.M, ()
        sv = getattr(self, "sparse", {}).get(ph)
        if sv is not None:
            return int((sv.get(k, sp.Integer(0)) * self.M) % self.M), ()
        return self.ptab.get((ph, k), (0, ()))

    def at_point(self, model: sp.Expr) -> sp.Expr:
        e = sp.sympify(model)
        subs = {s: self.point[str(s)] for s in e.free_symbols if s != II and str(s) in self.point}
        missing = [s for s in e.free_symbols if s != II and str(s) not in self.point]
        if missing:
            raise NetUnsupported(f"the counterexample gives no value for {missing[0]}")
        exps = {a: self.closed_exp(a, subs) for a in e.atoms(Ex)}
        return e.xreplace({**{a: v for a, v in exps.items() if v is not None}, **subs})

    def closed_exp(self, a: sp.Expr, subs: Mapping[sp.Expr, sp.Expr]) -> sp.Expr | None:
        """``e^t`` at the point as a power of ``om q`` when ``t`` is 2πi times a rational there,
        its Lean equation kept in :attr:`exp_facts`; None otherwise."""
        turns = sp.expand(a.args[0].xreplace(dict(subs)) / (2 * sp.pi * sp.I))
        if not turns.is_Rational:
            return None
        q, p = int(turns.q), int(turns.p) % int(turns.q)
        value = Om(q) ** p
        facts = self.__dict__.setdefault("exp_facts", {})
        if a not in facts:
            lhs = self.instantiate(self.out.sc.text(a))
            theta = f"((({int(turns.p)} : ℝ) / {q}) : ℝ)"
            facts[a] = (
                f"{lhs} = om {q} ^ {p} := (show {lhs} = ex {theta} by "
                "unfold ex; refine congrArg Complex.exp ?_; push_cast; ring).trans "
                f"(ex_of {q} {p} ({(int(turns.p) - p) // q}) (by norm_num) (by norm_num))"
            )
        return value

    def exp_lines(self) -> list[str]:
        """The equations of :attr:`exp_facts` as hypotheses ``hx0``, ``hx1``, ..., each in the
        form the scalar goals have after their casts."""
        out = []
        for i, text in enumerate(self.__dict__.get("exp_facts", {}).values()):
            out += [
                f"have hx{i} : {text}",
                f"try simp only [pow_zero, pow_one, mul_one, Nat.cast_one, inv_one] at hx{i}",
                f"try push_cast at hx{i}",
            ]
        return out

    def exp_step(self) -> str:
        """The step that rewrites a scalar goal by the :meth:`exp_lines`, before its proof."""
        names = [f"hx{i}" for i in range(len(self.__dict__.get("exp_facts", {})))]
        return f"(try simp only [{', '.join(names)}]) <;> " if names else ""

    def atom_needs(self, e: sp.Expr) -> set[int]:
        needs: set[int] = set()
        for a in sp.preorder_traversal(sp.sympify(e)):
            if a == II:
                needs.add(4)
            elif isinstance(a, Rt):
                _, s = _square_split(_int(a.args[0]))
                for q in sp.primefactors(s):
                    needs.add({2: 8, 3: 12}.get(q, q if q % 4 == 1 else 4 * q))
            elif isinstance(a, Om):
                needs.add(_int(a.args[0]))
            elif isinstance(a, Ex):
                raise NetUnsupported(f"the exponential {a} at the counterexample")
        return needs

    # exact values in ℚ(ζ)

    def phi(self) -> sp.Poly:
        if sp.totient(self.M) > MAX_CYCLOTOMIC_DEGREE:
            raise NetUnsupported(
                f"the cyclotomic field of order {self.M} has degree above {MAX_CYCLOTOMIC_DEGREE}"
            )
        memo = self.__dict__.setdefault("_phi_memo", {})
        if self.M not in memo:
            memo[self.M] = sp.Poly(sp.cyclotomic_poly(self.M, _Z), _Z, domain="QQ")
        return cast(sp.Poly, memo[self.M])

    def big_field(self) -> bool:
        """Whether Φ_M has degree above `MAX_CYCLOTOMIC_DEGREE` in a :attr:`sparse_all` run."""
        return self.sparse_all and bool(sp.totient(self.M) > MAX_CYCLOTOMIC_DEGREE)

    def modulus(self) -> sp.Poly:
        """Φ_M, or ``ζ^M - 1`` for a big field."""
        if self.big_field():
            return sp.Poly(_Z**self.M - 1, _Z, domain="QQ")
        return self.phi()

    def subfield(self, f: sp.Poly) -> tuple[int, int, sp.Poly]:
        """``(k, m, g)`` with ``f(ζ) = g(ζ^k)``, ``k`` the gcd of ``M`` and the exponents of
        ``f``, ``m = M / k`` of degree at most `MAX_CYCLOTOMIC_DEGREE`, ``g`` in ``y``
        reduced modulo Φ_m."""
        k = self.M
        for (e,), c in f.terms():
            if c:
                k = math.gcd(k, int(e))
        m = self.M // k
        if sp.totient(m) > MAX_CYCLOTOMIC_DEGREE:
            raise NetUnsupported(
                f"the cyclotomic field of order {m} has degree above {MAX_CYCLOTOMIC_DEGREE}"
            )
        g = sp.Poly(sum(c * _Y ** (int(e) // k) for (e,), c in f.terms()), _Y, domain="QQ")
        return k, m, g.rem(sp.Poly(sp.cyclotomic_poly(m, _Y), _Y, domain="QQ"))

    def lift(self, k: int, g: sp.Poly) -> sp.Poly:
        """``g(ζ^k)`` as a polynomial in ζ."""
        return sp.Poly(sum(c * _Z ** (int(e) * k) for (e,), c in g.terms()), _Z, domain="QQ")

    def reduced(self, f: sp.Poly) -> sp.Poly:
        """``f`` modulo Φ_M; for a big field modulo Φ_m of the subfield ``f`` lies in, unchanged
        when that is big too."""
        if not self.big_field():
            return f.rem(self.phi())
        try:
            k, _m, g = self.subfield(f)
        except NetUnsupported:
            return f
        return self.lift(k, g)

    def inverse(self, f: sp.Poly) -> sp.Poly:
        """``1 / f`` in ℚ(ζ), ``conj f / |f|^2`` when ``|f|^2`` is rational; for a big field
        computed in the subfield ``f`` lies in."""
        if not self.big_field():
            phi = self.phi()
            conj = sp.Poly.from_dict(
                {(-int(e) % self.M,): c for (e,), c in f.terms()}, _Z, domain="QQ"
            ).rem(phi)
            norm = (f * conj).rem(phi)
            if norm.is_ground and not norm.is_zero:
                return conj.quo_ground(norm.LC())
            return sp.Poly(sp.invert(f.as_expr(), phi.as_expr(), _Z), _Z, domain="QQ")
        k, m, g = self.subfield(f)
        inv = sp.invert(g.as_expr(), sp.cyclotomic_poly(m, _Y), _Y)
        return self.lift(k, sp.Poly(inv, _Y, domain="QQ"))

    def power(self, base: sp.Poly, n: int) -> sp.Poly:
        """``base ** n`` modulo :meth:`modulus` by square and multiply, reduced at each product;
        for a big field of sparse polynomials modulo ``ζ^M - 1`` (:func:`_cyclic_mul`)."""
        if not self.big_field():
            phi = self.modulus()
            acc, sq = sp.Poly(1, _Z, domain="QQ"), base.rem(phi)
            while n:
                if n & 1:
                    acc = (acc * sq).rem(phi)
                n >>= 1
                if n:
                    sq = (sq * sq).rem(phi)
            return acc
        M = self.M
        b = {int(e) % M: Fraction(int(c.numerator), int(c.denominator)) for (e,), c in base.terms()}
        out: dict[int, Fraction] = {0: Fraction(1)}
        while n:
            if n & 1:
                out = _cyclic_mul(out, b, M)
            n >>= 1
            if n:
                b = _cyclic_mul(b, b, M)
        return sp.Poly.from_dict(
            {(e,): sp.Rational(c.numerator, c.denominator) for e, c in out.items()}, _Z, domain="QQ"
        )

    def poly(self, e: sp.Expr) -> sp.Poly:
        """``e`` as a polynomial in ζ reduced modulo Φ_M (:meth:`reduced`)."""
        q = _rational(e)
        if q is not None:
            return sp.Poly(q, _Z, domain="QQ")
        rest = _unit_free(e)
        q = _rational(rest)
        if q is not None and self.big_field():
            units = [f for f in sp.Mul.make_args(e) if isinstance(f.as_base_exp()[0], Om)]
            return self.reduced(self.poly_expr(q * sp.Mul(*units)))
        return self.reduced(self.poly_expr(e))

    def poly_expr(self, e: sp.Expr) -> sp.Poly:
        """``e`` as a polynomial in ζ modulo :meth:`modulus`."""
        if self.big_field():
            return _poly_of(self.sparse_expr(e))
        return self.dense_expr(e)

    def sparse_expr(self, e: sp.Expr) -> dict[int, Fraction]:
        """``e`` as a sparse polynomial in ζ (exponent to coefficient) modulo ``ζ^M - 1``."""
        e = sp.sympify(e)
        M = self.M
        if e.is_Rational:
            return {0: Fraction(int(e.p), int(e.q))} if e else {}
        if e == _Z or isinstance(e, Om) and _int(e.args[0]) == M:
            return {1 % M: Fraction(1)}
        if e.is_Add:
            out: dict[int, Fraction] = {}
            for x in e.args:
                for k, c in self.sparse_expr(x).items():
                    v = out.get(k, Fraction(0)) + c
                    if v:
                        out[k] = v
                    else:
                        out.pop(k, None)
            return out
        if e.is_Mul:
            out = {0: Fraction(1)}
            for x in e.args:
                out = _cyclic_mul(out, self.sparse_expr(x), M)
            return out
        if e.is_Pow and e.args[1].is_Integer:
            n = int(e.args[1])
            b = self.sparse_expr(e.args[0])
            if n < 0:
                b, n = _sparse_of(self.inverse(_poly_of(b))), -n
            out = {0: Fraction(1)}
            while n:
                if n & 1:
                    out = _cyclic_mul(out, b, M)
                n >>= 1
                if n:
                    b = _cyclic_mul(b, b, M)
            return out
        if isinstance(e, NC):
            k = _int(e.args[0])
            return {0: Fraction(k)} if k else {}
        if isinstance(e, Inv):
            root = self.root_inverse(e.args[0]) if self.big_field() else None
            if root is not None:
                return self.sparse_expr(root)
            inner = self.sparse_expr(e.args[0])
            if not inner:
                return inner
            return _sparse_of(self.inverse(_poly_of(inner)))
        sub = self.substitute(e, emit=False)
        if sub is None:
            raise NetUnsupported(f"no exact value for {e}")
        return self.sparse_expr(sub[0])

    def dense_expr(self, e: sp.Expr) -> sp.Poly:
        """``e`` as a polynomial in ζ by dense sympy arithmetic modulo :meth:`modulus`."""
        e = sp.sympify(e)
        phi = self.modulus()
        if e.is_Rational:
            return sp.Poly(e, _Z, domain="QQ")
        if e == _Z or isinstance(e, Om) and _int(e.args[0]) == self.M:
            return sp.Poly(_Z, _Z, domain="QQ")
        if e.is_Add:
            out = sp.Poly(0, _Z, domain="QQ")
            for x in e.args:
                out = out + self.poly_expr(x)
            return out.rem(phi)
        if e.is_Mul:
            out = sp.Poly(1, _Z, domain="QQ")
            for x in e.args:
                out = (out * self.poly_expr(x)).rem(phi)
            return out
        if e.is_Pow and e.args[1].is_Integer:
            n = int(e.args[1])
            base = self.poly_expr(e.args[0])
            if n < 0:
                base, n = self.inverse(base), -n
            return self.power(base, n)
        if isinstance(e, NC):
            return sp.Poly(_int(e.args[0]), _Z, domain="QQ")
        if isinstance(e, Inv):
            inner = self.poly_expr(e.args[0])
            if inner.is_zero:
                return inner
            return self.inverse(inner)
        sub = self.substitute(e, emit=False)
        if sub is None:
            raise NetUnsupported(f"no exact value for {e}")
        return self.poly_expr(sub[0])

    def substitute(self, a: sp.Expr, emit: bool = True) -> tuple[sp.Expr, str] | None:
        """``a`` in terms of other atoms or ζ, with a Lean proof of ``a = that``; ``emit``
        declares the facts that proof uses."""
        M = self.M
        if a == II:
            return _Z ** (M // 4), f"I_sub {M} {M // 4} (by norm_num) (by norm_num)"
        if isinstance(a, Om):
            m = _int(a.args[0])
            if m == M:
                return None
            return _Z ** (M // m), f"om_sub {M} {m} {M // m} (by norm_num) (by norm_num)"
        if isinstance(a, Rt):
            x = _int(a.args[0])
            k, s = _square_split(x)
            if x == 1:
                return sp.Integer(1), "rt_one"
            if k != 1:
                return k * Rt(s), f"rt_split {x} {k} {s} (by norm_num)"
            if s == 2:
                return _Z ** (M // 8) + _Z ** (
                    7 * (M // 8)
                ), f"rt_sub2 {M} {M // 8} (by norm_num) (by norm_num)"
            if s == 3:
                return _Z ** (M // 12) + _Z ** (
                    11 * (M // 12)
                ), f"rt_sub3 {M} {M // 12} (by norm_num) (by norm_num)"
            if not sp.isprime(s):
                q = min(sp.primefactors(s))
                return Rt(q) * Rt(s // q), f"rt_prod {s} {q} {s // q} (by norm_num)"
            return self.gauss(s, emit)
        return None

    def gauss(self, p: int, emit: bool = True) -> tuple[sp.Expr, str]:
        """√p for an odd prime p as a quadratic Gauss sum in ζ, with its Lean proof; raises
        before the sum is squared when :meth:`phi` does."""
        from archytaszx.semantics.lean_numeric import ball_tree

        M = self.M
        if not emit:
            g: sp.Expr = sum(sp.legendre_symbol(a, p) * _Z ** (a * (M // p)) for a in range(1, p))
            h = _Z ** (M // 4) * g if p % 4 == 3 else g
            val = complex(sp.N(h.xreplace({_Z: sp.exp(2 * sp.pi * sp.I / M)}), 30))
            return sp.expand(-h if val.real < 0 else h), ""
        if not self.big_field():
            self.phi()
        g = sum(sp.legendre_symbol(a, p) * _Z ** (a * (M // p)) for a in range(1, p))
        h = _Z ** (M // 4) * g if p % 4 == 3 else g
        val = complex(sp.N(h.xreplace({_Z: sp.exp(2 * sp.pi * sp.I / M)}), 30))
        if val.real < 0:
            h = -h
        h = sp.expand(h)
        lines, text, ball, x, _y, r = ball_tree(M, self.out, h, f"g{p}_")
        if not x > r:
            raise NetUnsupported(f"the Gauss sum for √{p} is not separated from zero")
        cert = self.combination(sp.expand(h**2 - p), [])
        self.facts += lines
        return h, (
            f"(sqrt_of_sq {text} {p} (by {cert}) (re_pos_of_near {ball} (by norm_num))).symm"
        )

    # the certificate

    def symbolize(self, e: sp.Expr) -> sp.Expr:
        """``e`` with every atom a symbol of :attr:`atom_sym`, ``om M`` as ζ."""
        e = sp.sympify(e)
        if e.is_Rational or e.is_Symbol and e != II:
            return e
        if e == _Z:
            return e
        if e.is_Add:
            return sp.Add(*(self.symbolize(x) for x in e.args))
        if e.is_Mul:
            return sp.Mul(*(self.symbolize(x) for x in e.args))
        if e.is_Pow and e.args[1].is_Integer and int(e.args[1]) >= 0:
            return self.symbolize(e.args[0]) ** int(e.args[1])
        if isinstance(e, NC):
            return sp.Integer(_int(e.args[0]))
        if isinstance(e, Om) and _int(e.args[0]) == self.M:
            return _Z
        if e == II or isinstance(e, (Rt, Om, Inv)):
            if e not in self.atom_sym:
                self.atom_sym[e] = sp.Symbol(f"atom_lean_{len(self.atom_sym)}")
                self.sym_atom[self.atom_sym[e]] = e
            return self.atom_sym[e]
        raise NetUnsupported(f"no polynomial model for {e}")

    def splits(self, a: sp.Expr) -> bool:
        """Whether ``a`` is ``√(k² s)`` or its inverse with :meth:`root_inverse`."""
        return self.root_inverse(a.args[0] if isinstance(a, Inv) else a) is not None

    def root_inverse(self, inner: sp.Expr) -> sp.Expr | None:
        """`√s / (k s)` for ``inner = √(k² s)`` with a prime factor of ``s`` above 3 and
        ``k > 1`` or :meth:`steep`, else None."""
        if not isinstance(inner, Rt):
            return None
        k, s = _square_split(_int(inner.args[0]))
        if not _gauss_root(Rt(s)) or not (k > 1 or self.steep(s)):
            return None
        return Rt(s) / (k * s)

    def steep(self, s: int) -> bool:
        """Whether a :attr:`sparse_all` run has `√s` in no cyclotomic field of degree at most
        `MAX_CYCLOTOMIC_DEGREE`."""
        if not self.big_field():
            return False
        return bool(sp.totient(math.lcm(*self.atom_needs(Rt(s)))) > MAX_CYCLOTOMIC_DEGREE)

    def fact(self, atom: sp.Expr) -> None:
        """Declares ``h_i : atom = rhs`` for ``atom`` and every atom its right side needs."""
        if atom in self.fact_of:
            return
        if isinstance(atom, Inv):
            inner = atom.args[0]
            f = self.root_inverse(inner)
            for x in sp.preorder_traversal(inner) if f is None else ():
                if (x == II or isinstance(x, (Rt, Om, Inv))) and not (
                    isinstance(x, Om) and _int(x.args[0]) == self.M
                ):
                    self.fact(x)
            if f is None:
                f = self.poly(atom).as_expr()
            goal = self.symbolize(inner) * self.symbolize(f) - 1
            proof = f"inv_eq_of_mul_eq_one_right (by {self.combination(goal, [])})"
            rhs = f
        else:
            sub = self.substitute(atom)
            if sub is None:
                return
            rhs, lemma = sub
            proof = f"by have e := {lemma}; linear_combination e"
            for x in () if self.splits(atom) else sp.preorder_traversal(sp.sympify(rhs)):
                if x == II or isinstance(x, (Rt, Om, Inv)):
                    self.fact(x)
        name = f"hf{len(self.facts)}"
        self.symbolize(atom)
        self.fact_of[atom] = (name, rhs)
        lhs = self.text(atom)
        if not any(c.isalpha() for c in lhs):
            lhs = f"({lhs} : ℂ)"
        stmt = f"{lhs} = {self.text(rhs)}"
        self.facts.append(f"have {name} : {stmt} := {proof}")

    def combination(self, target: sp.Expr, hyps: Sequence[tuple[sp.Expr, str]]) -> str:
        """``linear_combination`` proving ``target = 0`` from ``hyps`` (``lhs - rhs`` with
        a coefficient each) and the atom facts, ``ζ^M = 1`` and the prime-gon sums."""
        terms = [(c, name) for c, name in hyps]
        rest = sp.expand(target - sum(c * self.hyp_diff[name] for c, name in hyps))
        free = set(self.free)
        for _ in range(64):
            rest = self.reduce_inverses(rest, terms)
            rest = self.reduce_squares(rest, terms)
            atoms = sorted(
                (s for s in rest.free_symbols if s != _Z and s not in free),
                key=lambda s: (not self.splits(self.sym_atom[s]), str(s)),
            )
            if not atoms:
                break
            s = atoms[0]
            atom = self.sym_atom[s]
            self.fact(atom)
            name, rhs = self.fact_of[atom]
            rhs_s = self.symbolize(rhs)
            new = sp.expand(rest.xreplace({s: rhs_s}))
            q, r = sp.div(sp.Poly(rest - new, s), sp.Poly(s - rhs_s, s))
            if not r.is_zero:
                raise NetUnsupported("an atom substitution left a remainder")
            terms.append((q.as_expr(), name))
            rest = new
        else:
            raise NetUnsupported("atom substitution did not terminate")
        for x, xi, name in self.inv_pairs:
            if rest.has(x) and rest.has(xi):
                q, r = sp.reduced(rest, [x * xi - 1], x, xi)
                if q[0] != 0:
                    terms.append((q[0], name))
                rest = sp.expand(r)
        if rest != 0 and not self.rel_lines:
            self.relations()
        if rest != 0:
            q, r = _div_cyclic(rest, self.M)
            if sp.expand(q) != 0:
                terms.append((sp.expand(q), "hzM"))
            rest = sp.expand(r)
        if rest != 0 and self.big_field():
            terms += self.sub_terms(rest)
        elif rest != 0:
            quot, rem = sp.div(rest, self.phi().as_expr(), _Z)
            if sp.expand(rem) != 0:
                raise NetUnsupported("the scalar identity does not hold in ℚ(ζ)")
            for coeff, name in zip(self.bezout, self.rel_names, strict=True):
                c = sp.expand(quot * coeff.as_expr())
                if c != 0:
                    terms.append((c, name))
        parts = [f"({self.text(self.unsym(c))}) * {name}" for c, name in terms if sp.expand(c) != 0]
        return "linear_combination " + (" + ".join(parts) if parts else "0")

    def reduce_squares(self, rest: sp.Expr, terms: list[tuple[sp.Expr, str]]) -> sp.Expr:
        """``rest`` with each √x atom and its inverse of degree below 2, by ``a² = c``."""
        for s in sorted((s for s in rest.free_symbols if s != _Z), key=str):
            sq = self.square(self.sym_atom[s])
            if sq is None or sp.degree(rest, s) < 2:
                continue
            name, c = sq
            q, r = sp.div(sp.Poly(rest, s), sp.Poly(s**2 - c, s))
            terms.append((q.as_expr(), name))
            rest = sp.expand(r.as_expr())
        return rest

    def reduce_inverses(self, rest: sp.Expr, terms: list[tuple[sp.Expr, str]]) -> sp.Expr:
        """``rest`` reduced by ``√x · (√x)⁻¹ = 1`` for each pair of atoms it holds; unchanged
        in a run without :attr:`sparse_all` whose Φ_M has degree above
        `MAX_CYCLOTOMIC_DEGREE`."""
        if not self.sparse_all and sp.totient(self.M) > MAX_CYCLOTOMIC_DEGREE:
            return rest
        for s in sorted((s for s in rest.free_symbols if s in self.sym_atom), key=str):
            atom = self.sym_atom[s]
            if not (isinstance(atom, Inv) and isinstance(atom.args[0], Rt)):
                continue
            x = self.atom_sym.get(atom.args[0])
            if x is None or not rest.has(x) or not rest.has(s):
                continue
            name = self.inverse_pair(atom.args[0])
            q, r = sp.reduced(rest, [x * s - 1], x, s)
            if q[0] != 0:
                terms.append((q[0], name))
            rest = sp.expand(r)
        return rest

    def inverse_pair(self, root: sp.Expr) -> str:
        """``h : √x * (√x)⁻¹ = 1`` for the atom ``root = √x``, declared once."""
        if root in self.inv_of:
            return self.inv_of[root]
        x = _int(root.args[0])
        name = f"hiv{len(self.inv_of)}"
        self.inv_of[root] = name
        self.hyp_diff[name] = self.symbolize(root) * self.symbolize(Inv(root)) - 1
        self.facts.append(
            f"have {name} : {self.text(root)} * {self.text(Inv(root))} = 1 := "
            f"mul_inv_cancel₀ (rt_ne {x} (by norm_num))"
        )
        return name

    def square(self, atom: sp.Expr) -> tuple[str, sp.Expr] | None:
        """``h : atom ^ 2 = c`` for ``√x`` and ``(√x)⁻¹``, declared once."""
        if atom in self.sq_of:
            return self.sq_of[atom]
        if isinstance(atom, Rt):
            x = _int(atom.args[0])
            c, proof = sp.Integer(x), f"by have e := rt_sq' {x}; linear_combination e"
        elif isinstance(atom, Inv) and isinstance(atom.args[0], Rt):
            x = _int(atom.args[0].args[0])
            c, proof = sp.Rational(1, x), f"by rw [inv_pow, rt_sq' {x}]; ring"
        else:
            return None
        name = f"hsq{len(self.sq_of)}"
        self.sq_of[atom] = (name, c)
        self.hyp_diff[name] = self.symbolize(atom) ** 2 - c
        self.facts.append(f"have {name} : {self.text(atom)} ^ 2 = {self.text(c)} := {proof}")
        return self.sq_of[atom]

    def unsym(self, e: sp.Expr) -> sp.Expr:
        return sp.sympify(e).xreplace(self.sym_atom).xreplace({_Z: Om(self.M)})

    def text(self, e: sp.Expr) -> str:
        e = sp.sympify(e).xreplace({_Z: Om(self.M)})
        return self.lean(sp.expand(e) if e.is_Add else e)

    def lean(self, e: sp.Expr) -> str:
        """``e`` as a Lean ℂ term, free symbols by their texts."""
        if e in self.free:
            return self.free[e]
        if not (e.free_symbols & set(self.free)):
            return self.out.sc.text(e)
        if e.is_Add:
            return "(" + " + ".join(self.lean(a) for a in e.args) + ")"
        if e.is_Mul:
            return "(" + " * ".join(self.lean(a) for a in e.args) + ")"
        if e.is_Pow and e.args[1].is_Integer and int(e.args[1]) >= 0:
            return f"({self.lean(e.args[0])} ^ {int(e.args[1])})"
        raise NetUnsupported(f"cannot write {e} in Lean")

    def relations(self) -> None:
        """``ζ^M = 1`` and each prime ``p ∣ M``'s ``Σ_{j<p} ζ^{jM/p} = 0``, with Bézout
        coefficients writing Φ_M over them."""
        M = self.M
        big = self.big_field()
        phi = None if big else self.phi()
        rels = [] if big else [sp.Poly(_Z**M - 1, _Z, domain="QQ")]
        names = ["hzM"]
        self.rel_lines: list[str] = [
            f"have hzM : om {M} ^ {M} = 1 := om_pow_self {M} (by norm_num)"
        ]
        self.hyp_diff["hzM"] = _Z**M - 1
        for p in sp.primefactors(M):
            step = M // p
            g = sum(_Z ** (j * step) for j in range(p))
            name = f"hg{p}"
            text = " + ".join("(1 : ℂ)" if j == 0 else f"om {M} ^ {j * step}" for j in range(p))
            self.rel_lines.append(
                f"have {name} : {text} = 0 := by simpa [Finset.sum_range_succ] using "
                f"om_geom {M} {p} (by norm_num) (by norm_num) (by norm_num)"
            )
            if not big:
                rels.append(sp.Poly(g, _Z, domain="QQ"))
            names.append(name)
            self.hyp_diff[name] = g
        self.rel_names = names
        if big:
            self.bezout: list[sp.Poly] = []
            return
        cur = rels[0]
        coeffs = [sp.Poly(1, _Z, domain="QQ")] + [sp.Poly(0, _Z, domain="QQ")] * (len(rels) - 1)
        for i, g in enumerate(rels[1:], start=1):
            s, t, h = sp.gcdex(cur, g)
            coeffs = [c * s for c in coeffs]
            coeffs[i] = coeffs[i] + t
            cur = h
        lead = cur.LC()
        coeffs = [c * (1 / lead) for c in coeffs]
        if (cur * (1 / lead)) != phi:
            raise NetUnsupported("the relations of ζ do not generate Φ_M")
        self.bezout = coeffs
        self.rel_names = names

    def sub_terms(self, rest: sp.Expr) -> list[tuple[sp.Expr, str]]:
        """For a big field: ``rest = R(ζ^k)`` with ``Φ_m ∣ R``, ``m = M / k``, written over
        ``hzM`` and the ``hg`` sums of the primes of ``m`` (``y^m - 1`` and
        ``Σ_{j<p} y^{jm/p}`` at ``y = ζ^k``) through their Bézout coefficients."""
        k, m, g = self.subfield(sp.Poly(rest, _Z, domain="QQ"))
        if not g.is_zero:
            raise NetUnsupported("the scalar identity does not hold in ℚ(ζ)")
        R = sp.Poly(
            sum(c * _Y ** (int(e) // k) for (e,), c in sp.Poly(rest, _Z).terms()), _Y, domain="QQ"
        )
        quot = R.quo(sp.Poly(sp.cyclotomic_poly(m, _Y), _Y, domain="QQ"))
        rels = [sp.Poly(_Y**m - 1, _Y, domain="QQ")]
        names = ["hzM"]
        for p in sp.primefactors(m):
            rels.append(sp.Poly(sum(_Y ** (j * (m // p)) for j in range(p)), _Y, domain="QQ"))
            names.append(f"hg{p}")
        cur = rels[0]
        coeffs = [sp.Poly(1, _Y, domain="QQ")] + [sp.Poly(0, _Y, domain="QQ")] * (len(rels) - 1)
        for i, r in enumerate(rels[1:], start=1):
            s, t, h = sp.gcdex(cur, r)
            coeffs = [c * s for c in coeffs]
            coeffs[i] = coeffs[i] + t
            cur = h
        lead = cur.LC()
        if cur * (1 / lead) != sp.Poly(sp.cyclotomic_poly(m, _Y), _Y, domain="QQ"):
            raise NetUnsupported("the relations of ζ do not generate Φ_m")
        out = []
        for coeff, name in zip(coeffs, names, strict=True):
            c = (quot * coeff * (1 / lead)).as_expr().xreplace({_Y: _Z**k})
            c = sp.expand(c)
            if c != 0:
                out.append((c, name))
        return out

    # the source

    def init_cert(self) -> None:
        """Empty fact tables and the relations of ζ."""
        self.atom_sym: dict[sp.Expr, sp.Symbol] = {}
        self.sym_atom: dict[sp.Symbol, sp.Expr] = {}
        self.fact_of: dict[sp.Expr, tuple[str, sp.Expr]] = {}
        self.sq_of: dict[sp.Expr, tuple[str, sp.Expr]] = {}
        self.inv_of: dict[sp.Expr, str] = {}
        self.free: dict[sp.Symbol, str] = getattr(self, "free", {})
        self.inv_pairs: list[tuple[sp.Symbol, sp.Symbol, str]] = getattr(self, "inv_pairs", [])
        self.facts: list[str] = []
        self.rel_lines = []
        self.hyp_diff: dict[str, sp.Expr] = {}
        self.bezout = []

    def table_entries(self, steps: Sequence[tuple[int, list[Any], Any]]) -> int:
        """The entries of the tables of the elimination ``steps``."""
        scopes = ({x for f in ins for x in f[0]} - {l} for l, ins, _new in steps)
        return sum(math.prod(self.labdim(x) for x in scope) for scope in scopes)

    def run(self, name: str) -> str:
        if self.arity:
            return self.arity_source(name)
        self.setup_env()
        self.choose_m()
        bnd = self.a.net.bnd
        if sorted(bnd) != sorted(self.b.net.bnd):
            raise NetUnsupported("the diagrams have different boundaries")
        sq0, sq1 = self.sqw_list(self.a.net), self.sqw_list(self.b.net)
        k0, k1 = _kw_val(_kw_nf(sq0)), _kw_val(_kw_nf(sq1))
        s0, s1 = self.at_point(self.s0), self.at_point(self.s1)
        lm = _root_factor([s0 * k0, s1 * k1])
        if self.sparse_all or _gauss_root(lm):
            self.lmul = lm
        f0, f1 = self.poly(self.lmul * s0 * k0), self.poly(self.lmul * s1 * k1)
        lcd = math.lcm(*(int(sp.Rational(c).q) for f in (f0, f1) for c in f.coeffs()))
        vecs = [_coeff_terms(f, lcd) for f in (f0, f1)]
        found: tuple[Any, ...] | None = None
        primes: Iterator[tuple[int, int]] = _primes(self.M)
        if self.root:
            primes = (
                (p, w)
                for p, w in primes
                if self.root % p and sp.legendre_symbol(self.root % p, p) == 1
            )
        for p, w in itertools.islice(primes, MAX_PRIMES):
            self.p, self.w = p, w
            fr = [sum(c * pow(w, i, p) for i, c in v) % p for v in vecs]
            if self.root:
                self.set_root(int(sp.sqrt_mod(self.root, p)))
                found = self.root_sigma(fr)
            else:
                found = self.find_sigma(fr)
            if found is not None:
                break
        if found is None:
            raise NetUnsupported("the networks agree mod p at every assignment checked")
        sigma, plans = found[0], found[1]
        self.sigma, self.residues = sigma, [pl[2] for pl in plans]
        self.orders = [
            [step[0] for step in (pl[1] if pl[0] == "res" else pl[1].final)[1]] for pl in plans
        ]
        self.entries = sum(self.table_entries(pl[1][1]) for pl in plans if pl[0] == "res")
        if self.root:
            self.plans2 = found[2]
            self.residues2 = [pl[2] for pl in self.plans2]
        self.init_cert()
        if self.root:
            self.free[self.symbolize(Rt(self.root))] = self.out.sc.text(Rt(self.root))
        hfs = []
        for s, k, v in ((s0, k0, vecs[0]), (s1, k1, vecs[1])):
            goal = lcd * self.symbolize(self.lmul * s) * self.symbolize(k) - sum(
                c * _Z**i for i, c in v
            )
            hfs.append(self.combination(sp.expand(goal), []))
        return self.source_res(name, sigma, sq0, sq1, plans, lcd, vecs, hfs)

    # residues mod p

    def res(self, v: Vec) -> int:
        """Mirror of `tmN`, of `tmNA` at :attr:`u` when :attr:`root` is set."""
        if self.root:
            return (
                sum(
                    c * pow(self.w, e % self.M, self.p) * self.apow(ks[0] if ks else 0)
                    for (ks, e), c in v.items()
                )
                % self.p
            )
        return sum(c * pow(self.w, e % self.M, self.p) for (_ks, e), c in v.items()) % self.p

    def uses_atom(self, net: LNet) -> bool:
        """With :attr:`root` set, whether a weighted node of ``net`` has a coefficient entry
        with a `√root` part."""
        if not self.root:
            return False
        phs = {n.ph for n in net.nodes if _weighted(n.kind)}
        return any(ks for (ph, _j), v in self.ctab.items() if ph in phs for (ks, _e) in v)

    def net_ckeys(self, net: LNet) -> list[tuple[int, int]]:
        """The coefficient keys of the weighted nodes of ``net``."""
        phs = {n.ph for n in net.nodes if _weighted(n.kind)}
        return [(ph, j) for ph, j in self.ckeys if ph in phs]

    def apow(self, k: int) -> int:
        """Mirror of `apow`: :attr:`u` to the ``k`` mod p, through :attr:`ui` for ``k < 0``."""
        return pow(self.u, k, self.p) if k >= 0 else pow(self.ui, -k, self.p)

    def set_root(self, u: int) -> None:
        """:attr:`u` and its inverse :attr:`ui` mod p."""
        self.u, self.ui = u, pow(u, -1, self.p)

    def root_sigma(self, fr: Sequence[int]) -> tuple[dict[int, int], list[Any], list[Any]] | None:
        """A boundary assignment where `f₀(w) r₀ ≠ f₁(w) r₁` mod p at the root :attr:`u` and at
        ``p - u``, with both networks' residue contractions at each."""
        p, u1 = self.p, self.u
        nets = [self.a.net, self.b.net]
        bnd = self.a.net.bnd
        ranges = [self.labdim(x) for x in bnd]

        def at(sigma: dict[int, int], u: int, prev: list[Any] | None = None) -> list[Any]:
            self.set_root(u)
            out = []
            for i, net in enumerate(nets):
                if prev is not None and not self.uses_atom(net):
                    out.append(prev[i])
                else:
                    out.append(self.net_plan(net, sigma))
            return out

        def differ(pls: list[Any]) -> bool:
            return bool((fr[0] * pls[0][2] - fr[1] * pls[1][2]) % p)

        out = None
        cands = itertools.chain(self.hinted(bnd), _odometer(ranges))
        if self.summed_at is not None:
            put = self.summed_at
            cands = itertools.chain([tuple(put[x] for x in bnd)] if put else self.hinted(bnd))
        for count, values in enumerate(cands):
            if count >= MAX_PINNED:
                break
            sigma = dict(zip(bnd, values, strict=True))
            one = at(sigma, u1)
            if not differ(one):
                continue
            two = at(sigma, p - u1, one)
            if differ(two):
                out = sigma, one, two
                break
        self.set_root(u1)
        return out

    def node_res(self, n: LNode, sigma: Mapping[int, int]) -> int:
        """``res(node(n, sigma))``, kept per (p, w, kind, dimension, phase, leg values)."""
        key = (
            self.p,
            self.w,
            self.u,
            n.kind,
            n.dim,
            n.ph,
            tuple(sigma.get(x, 0) for x in n.outs),
            tuple(sigma.get(x, 0) for x in n.ins),
        )
        memo: dict[Any, int] = self.__dict__.setdefault("_node_res", {})
        value = memo.get(key)
        if value is None:
            if _head(n.kind) in ("Bun", "X"):
                os = [sigma.get(x, 0) for x in n.outs]
                is_ = [sigma.get(x, 0) for x in n.ins]
                value = self.tensor_res(n.kind, self.dimv(n.dim), n.ph, os, is_)
            else:
                value = int(self.res(self.node(n, sigma)))
            memo[key] = value
        return value

    def tensor_res(self, kind: Any, d: int, ph: int, os: Sequence[int], is_: Sequence[int]) -> int:
        """``res(tensor(...))``, a `Bun` as the product of its copies' residues mod p."""
        if _head(kind) == "X":
            q = self.M // d
            c = (q * sum(os) + q * (d - 1) * sum(is_)) % self.M
            memo: dict[Any, int] = self.__dict__.setdefault("_tx_res", {})
            key = (self.p, self.w, self.M, ph, d, c)
            if key not in memo:
                memo[key] = int(self.res(self.tx(ph, d, os, is_)))
            return memo[key]
        if _head(kind) != "Bun":
            return int(self.res(self.tensor(kind, d, ph, os, is_)))
        b = kind[2]
        acc = 1
        for i in range(self.mult(kind[1])):
            acc = (
                acc
                * self.tensor_res(
                    b,
                    d,
                    ph,
                    self.copy_legs(d, i, _outcs(b, len(os)), os),
                    self.copy_legs(d, i, _incs(b, len(is_)), is_),
                )
                % self.p
            )
            if not acc:
                break
        return acc

    def share_node_res(self, other: _Refuter) -> None:
        """Takes ``other``'s :meth:`node_res` values when both evaluate every node alike, and drops
        ``other``'s :meth:`res_sum` tables."""
        other.__dict__.pop("_rsum", None)
        other.__dict__.pop("_rarr", None)
        names = ("M", "ptab", "tabs", "polys", "sparse", "ctab", "qtab", "dimv_tab", "ks")
        if all(getattr(self, k, None) == getattr(other, k, None) for k in names):
            self.__dict__["_node_res"] = other.__dict__.setdefault("_node_res", {})

    def hinted(self, bnd: Sequence[int]) -> list[tuple[int, ...]]:
        """The engine's witness index as a value per boundary label, when it fits: a bundled
        label reads the next entries as the digits of its copies (:meth:`digs_c` inverted)."""
        ranges = [self.labdim(x) for x in bnd]
        if self.hint is None or sorted(bnd) != list(range(len(bnd))):
            return []
        order = sorted(range(len(bnd)), key=lambda i: bnd[i])
        hint = list(self.hint)
        if len(hint) != len(bnd):
            grouped = self.bundled_hint(sorted(bnd), hint)
            if grouped is None:
                return []
            hint = grouped
        ranges = [ranges[i] for i in order]
        if not all(0 <= v < r for v, r in zip(hint, ranges, strict=True)):
            return []
        out = [0] * len(bnd)
        for slot, i in enumerate(order):
            out[i] = hint[slot]
        return [tuple(out)]

    def slot_values(self, sigma: Mapping[int, int]) -> tuple[int, ...]:
        """The boundary values ``sigma`` one per slot, a bundled label as the digits of its
        copies: :meth:`hinted` inverted."""
        out, vals = self.out, []
        for x in sorted(self.a.net.bnd):
            idx = out.labs.get(x, 0)
            c = out.chain(idx) if out.family else ()
            d = self.dimv(out.root(idx)) if c else 0
            vals += self.digs_c(d, c, int(sigma[x]))
        return tuple(vals)

    def bundled_hint(self, labels: Sequence[int], hint: Sequence[int]) -> list[int] | None:
        """One value per label of ``labels`` from ``hint``, a bundled label taking as many
        entries as its copies; None when the counts do not match."""
        out = self.out

        def value(d: int, c: tuple[int, ...], ys: Sequence[int]) -> int:
            if not c:
                return int(ys[0])
            per = math.prod(self.mult(x) for x in c[1:])
            b = d**per
            return sum(
                value(d, c[1:], ys[i * per : (i + 1) * per]) * b**i for i in range(self.mult(c[0]))
            )

        vals: list[int] = []
        pos = 0
        for x in labels:
            idx = out.labs.get(x, 0)
            c = out.chain(idx) if out.family else ()
            k = math.prod(self.mult(m) for m in c)
            if pos + k > len(hint):
                return None
            vals.append(value(self.dimv(out.root(idx)), c, hint[pos : pos + k]))
            pos += k
        return vals if pos == len(hint) else None

    def net_plan(self, net: LNet, sigma: Mapping[int, int]) -> tuple[str, Any, int]:
        """The residue contraction of ``net`` at ``sigma``: by tables, else by substitution and
        geometric sums, the substitution first when a node's table has over `SYM_FIRST` entries;
        with the residue it gives. By tables only when ``net`` reads the adjoined root, by
        :func:`sum_plan` only when ``summed_at`` is set."""
        if self.summed_at is not None:
            sp_ = sum_plan(self, net, sigma)
            return "sym", sp_, sp_.value
        if self.uses_atom(net):
            pl = self.res_plan(net, sigma)
            return "res", pl, self.res_final(pl[2], sigma)
        legs = [dict.fromkeys((*n.outs, *n.ins)) for n in net.nodes]
        widest = max(
            (math.prod(self.labdim(x) for x in ls if x not in sigma) for ls in legs), default=1
        )
        if widest > SYM_FIRST:
            with contextlib.suppress(NetUnsupported):
                sp_ = sym_plan(self, net, sigma)
                return "sym", sp_, sp_.value
        try:
            pl = self.res_plan(net, sigma)
            return "res", pl, self.res_final(pl[2], sigma)
        except NetUnsupported:
            sp_ = sym_plan(self, net, sigma)
            return "sym", sp_, sp_.value

    def find_sigma(self, fr: Sequence[int]) -> tuple[dict[int, int], list[Any]] | None:
        """A boundary assignment where `f₀(w) r₀ ≠ f₁(w) r₁` mod p, with both networks'
        residue contractions there."""
        bnd = self.a.net.bnd
        nets = [self.a.net, self.b.net]
        ranges = [self.labdim(x) for x in bnd]
        cands = itertools.chain(self.hinted(bnd), _odometer(ranges))
        if self.summed_at is not None:
            put = self.summed_at
            cands = itertools.chain([tuple(put[x] for x in bnd)] if put else self.hinted(bnd))
        for count, values in enumerate(cands):
            if count >= MAX_PINNED:
                break
            sigma = dict(zip(bnd, values, strict=True))
            plans = [self.net_plan(net, sigma) for net in nets]
            if (fr[0] * plans[0][2] - fr[1] * plans[1][2]) % self.p:
                return sigma, plans
        try:
            free = [self.res_plan(net, {}) for net in nets]
        except NetUnsupported:
            return None
        cands = itertools.chain(self.hinted(bnd), _odometer(ranges))
        for count, values in enumerate(cands):
            if count >= MAX_ASSIGNMENTS:
                break
            sigma = dict(zip(bnd, values, strict=True))
            r = [self.res_final(pl[2], sigma) for pl in free]
            if (fr[0] * r[0] - fr[1] * r[1]) % self.p:
                return sigma, [self.net_plan(net, sigma) for net in nets]
        return None

    def res_final(self, final: Sequence[Any], sigma: Mapping[int, int]) -> int:
        """Mirror of `rfold`."""
        acc = 1
        for f in reversed(final):
            acc = self.res_at(f, sigma) * acc % self.p
        return acc

    def res_at(self, fac: tuple[tuple[int, ...], list[int]], tau: Mapping[int, int]) -> int:
        """Mirror of `RFac.at`."""
        scope, tab = fac
        i, mul = 0, 1
        for x in scope:
            i += tau.get(x, 0) * mul
            mul *= self.labdim(x)
        return tab[i]

    def x_tables(self, net: LNet, leaves: Sequence[Any]) -> list[str | None]:
        """Per leaf, its `LeafH` when its node is an X node whose table times `d` reaches
        `LEAF_X_MIN`: `.xd` (checked by `leafXD`) with the residues at one output `s < d` and
        no inputs packed `b` bits each when its scope is its distinct legs, else `.x`
        (`leafXR`) with them as a table; None otherwise."""
        out: list[str | None] = []
        for n, (scope, tab) in zip(net.nodes, leaves, strict=True):
            d = self.dimv(n.dim)
            if n.kind != "X" or self.M % d or len(tab) * d < LEAF_X_MIN:
                out.append(None)
                continue
            g = [self.res(self.tx(n.ph, d, [s], [])) for s in range(d)]
            legs = [*n.outs, *n.ins]
            if len(set(legs)) == len(legs) and set(legs) == set(scope):
                b = max(1, max(g).bit_length())
                out.append(f".xd {_nat_lit(sum(v << (b * s) for s, v in enumerate(g)))} {b}")
            else:
                out.append(".x (RT.node [" + ", ".join(f"RT.leaf {v}" for v in g) + "])")
        return out

    def v_tables(
        self, net: LNet, leaves: Sequence[Any], gs: Sequence[str | None]
    ) -> list[str | None]:
        """Per leaf without a `gs` entry, in a table of at least `LEAF_GEN_MIN` entries or a
        field of order at least `WIDE_ORDER`, its
        closed form `NF` (checked by `leafV`): `.z`, `.x` or `.f` with the residues at each
        value packed `b` bits each, else (and in a table shorter than the dimension) `.raw`;
        None otherwise."""
        out: list[str | None] = []
        for n, (_scope, tab), g0 in zip(net.nodes, leaves, gs, strict=True):
            if g0 is not None or len(tab) < LEAF_GEN_MIN and self.M < WIDE_ORDER:
                out.append(None)
                continue
            out.append(self.nf_of(n) if len(tab) >= self.dimv(n.dim) else ".raw")
        return out

    def nf_of(self, n: LNode) -> str:
        """The node's closed form `NF`: `.z`, `.x` or `.f` with the residues at each value
        packed `b` bits each, else `.raw`."""
        d = self.dimv(n.dim)
        if n.kind == "Z" and (n.outs or n.ins):
            g, nf = [self.res(self.tz(n.ph, d, [k])) for k in range(d)], ".z"
        elif n.kind == "X" and d and not self.M % d:
            g, nf = [self.res(self.tx(n.ph, d, [s], [])) for s in range(d)], ".x"
        elif n.kind == "F" and len(n.outs) == len(n.ins) == 1 and d and not self.M % d:
            g = [pow(self.w, self.M // d * s % self.M, self.p) for s in range(d)]
            nf = ".f"
        else:
            return ".raw"
        b = max(1, max(g).bit_length())
        return f"({nf} {_nat_lit(sum(v << (b * s) for s, v in enumerate(g)))} {b})"

    def v_table(self, env: str, net: str, n: LNode, scope: Sequence[int], nf: str) -> str:
        """The `vdesc` table of `leafV` for the node ``n`` with closed form ``nf`` over
        ``scope``."""
        sc = _ints_nat(list(scope))
        val = f"nfVal {env}.shape {self.M} Pt Ct {self.p} {self.w} {n.lean()}"
        return f"vdesc {env}.shape.dim (fun vs => {val} (lv {net}.bnd σ0 {sc} vs) {nf}) {sc} []"

    def res_decls(
        self,
        tag: str,
        plan: tuple[list[Any], list[Any], list[Any]],
        dim: str,
        packed: bool = False,
        gen: Mapping[int, str] | None = None,
        uniform: bool = False,
        indexed: bool = False,
    ) -> list[str]:
        """Each residue factor a definition (`packed` as `_rfac` packs, leaf `i` with the table
        `gen[i]` when given); with `indexed` the chain by :meth:`res_idx`, otherwise
        `{tag}S{k}` the steps from `k` on, each with the names `{tag}I{k}`
        of the factors it sums, each step's `elimR` over them a `decide +kernel` theorem of its
        own, `{tag}M{j}` the factor list after `j * SCHED_CHUNK` steps, `{tag}K{j}` its
        `schedR` through the next `SCHED_CHUNK` steps by `schedR_cons` with `rfl`, and `CH{tag}`
        by `schedR_chain`; when `uniform` (every label of dimension index 0) the steps
        over the constant dimension and `CH{tag}` through `dim_uniform`."""
        leaves, steps, _final = plan
        p = self.p
        full = dim
        if uniform and dim.endswith(".dim"):
            dim = f"(fun _ => {dim[:-4]}.dimv 0)"
        self.__dict__.setdefault("_res_dim", {})[tag] = dim
        out: list[str] = []
        scopes: dict[str, tuple[int, ...]] = {}
        gen = gen or {}

        lits: dict[str, str] = {}
        counts: dict[str, list[int]] = {}
        shared: list[int] = []

        def share(text: str) -> str:
            hit = counts.setdefault(text, [len(counts), 0])
            hit[1] += 1
            return f"\x00{hit[0]}\x01"

        def fac(name: str, f: Any, table: str | None = None) -> str:
            scopes[name] = tuple(f[0])
            if table is not None:
                sc = _ints_nat(list(f[0]))
                out.append(f"noncomputable def {name} : RFac := ⟨{sc}, {table}⟩")
                if (
                    GEN_LITERAL
                    and len(f[0]) >= 2
                    and len(f[1]) >= GEN_LIT_MIN
                    and len(set(f[1])) > 1
                ):
                    lits[name] = f"{name}P"
                    out.append(f"def {name}P : RFac := {_rfac_unpk(f, self.labdim, p)}")
                    out.extend(_rows_eq(name, f"{name}P", self.labdim(f[0][0])))
                return name
            if (
                (packed or ELIM_DESCENT)
                and len(f[1]) >= RT_PACK_MIN
                and not _sparse_tree(f, self.labdim)
            ):
                out.append(f"def {name} : RFac := {_rfac_unpk(f, self.labdim, p)}")
                return name
            if SHARE_ROWS:
                body = _rfac(f, self.labdim, packed or ELIM_DESCENT, share)
                out.append(f"noncomputable def {name} : RFac := {body}")
                shared.append(len(out) - 1)
                return name
            out.append(f"def {name} : RFac := {_rfac(f, self.labdim, packed or ELIM_DESCENT)}")
            return name

        state = [fac(f"{tag}a{i}", f, gen.get(i)) for i, f in enumerate(leaves)]
        if indexed:
            self.res_idx(tag, steps, dim, full, state, scopes, fac, out, frozenset(gen), lits)
            return _share_rows(tag, out, shared, counts)
        first = state
        marks = [state]
        news = []
        inss = []
        untrim = self.__dict__.get("_untrim", {})
        fstate = list(leaves)
        for k, (l, ins_f, newf) in enumerate(steps):
            hit = untrim.get(id(newf))
            trim = hit is not None and hit[0] is newf
            new = fac(f"{tag}b{k}", hit[1] if hit and trim else newf)
            news.append((l, new))
            inss.append([x for x in state if l in scopes[x]])
            kept = f"{new}.trim" if trim else new
            scopes[kept] = () if trim else scopes[new]
            state = [x for x in state if l not in scopes[x]] + [kept]
            assert [f for f in fstate if l in f[0]] == ins_f
            fstate = [f for f in fstate if l not in f[0]] + [newf]
            assert [scopes[x] for x in state] == [tuple(f[0]) for f in fstate]
            if (k + 1) % SCHED_CHUNK == 0 and k + 1 < len(steps):
                marks.append(state)
        nc = {f"{tag}a{i}" for i in gen}

        def kw(names: Sequence[str]) -> str:
            return "noncomputable def" if nc.intersection(names) else "def"

        def names(xs: Sequence[str]) -> str:
            return "[" + ", ".join(xs) + "]" if xs else "([] : List RFac)"

        n = len(news)
        ty = "List (ℕ × RFac × List RFac)"
        out.append(
            f"/-- The elimination check of a step of {tag}. -/\n"
            f"noncomputable def {tag}EP (s : ℕ × RFac × List RFac) : Bool :=\n"
            f"  elimR {p} {dim} s.1 s.2.2 s.2.1"
        )
        out.append(f"def {tag}S{n} : {ty} := []")
        out.append(f"theorem {tag}A{n} : ({tag}S{n}).all {tag}EP = true := rfl")
        late = "def"
        for k in range(n - 1, -1, -1):
            l, new = news[k]
            out.append(f"{kw(inss[k])} {tag}I{k} : List RFac := {names(inss[k])}")
            ins = steps[k][1]
            hit = [x for x in inss[k] if x in lits]
            if hit:
                lit = names([lits.get(x, x) for x in inss[k]])
                out.append(f"def {tag}I{k}P : List RFac := {lit}")
                out += self.elim_decls(f"{tag}E{k}P", l, f"{tag}I{k}P", new, scopes[new], dim, ins)
                eqs = ", ".join(f"{x}E" for x in dict.fromkeys(hit))
                out.append(
                    f"theorem {tag}E{k} : elimR {p} {dim} {l} {tag}I{k} {new} = true := by\n"
                    f"  rw [show {tag}I{k} = {tag}I{k}P by\n"
                    f"    show {names(inss[k])} = {lit}\n"
                    f"    rw [{eqs}]]\n  exact {tag}E{k}P"
                )
            else:
                out += self.elim_decls(f"{tag}E{k}", l, f"{tag}I{k}", new, scopes[new], dim, ins)
            if kw(inss[k]) != "def":
                late = kw(inss[k])
            out.append(f"{late} {tag}S{k} : {ty} := ({l}, {new}, {tag}I{k}) :: {tag}S{k + 1}")
            out.append(
                f"theorem {tag}A{k} : ({tag}S{k}).all {tag}EP = true :=\n  allR_cons {tag}EP "
                f"({l}, {new}, {tag}I{k}) {tag}S{k + 1} {tag}E{k} {tag}A{k + 1}"
            )
        out.append(f"/-- The leaves of {tag}. -/\n{kw(first)} L{tag} : List RFac := {names(first)}")
        out.append(
            f"/-- The eliminations of {tag}. -/\n{late} ST{tag} : List (ℕ × RFac) := "
            f"{tag}S0.map fun s => (s.1, s.2.1)"
        )
        out.append(
            f"/-- The final factors of {tag}. -/\n{kw(state)} FN{tag} : List RFac := {names(state)}"
        )
        ms = [f"L{tag}"] + [f"{tag}M{j}" for j in range(1, len(marks))]
        for j in range(1, len(marks)):
            out.append(f"{kw(marks[j])} {tag}M{j} : List RFac := {names(marks[j])}")
        for j in range(len(marks) - 1, -1, -1):
            a, b = j * SCHED_CHUNK, min(n, (j + 1) * SCHED_CHUNK)
            body = "".join(
                f"\n  schedR_cons {news[k][0]} {news[k][1]} {tag}I{k} {tag}S{k + 1} _ FN{tag} rfl ("
                for k in range(a, b)
            )
            if j == len(marks) - 1:
                body += f"\n  schedR_nil _ FN{tag} rfl"
            else:
                body += f"\n  schedR_eq _ {ms[j + 1]} {tag}S{b} FN{tag} rfl {tag}K{j + 1}"
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {tag}K{j} : schedR {ms[j]} {tag}S{a} "
                f"FN{tag} :={body}{')' * (b - a)}"
            )
        chain = f"schedR_chain {p} {dim} {tag}S0 L{tag} FN{tag} {tag}K0 {tag}A0"
        if dim != full:
            chain = f"by\n  rw [dim_uniform {full[:-4]} (by decide +kernel)]\n  exact {chain}"
        out.append(
            f"theorem CH{tag} : chainR {p} {full} L{tag} ST{tag} FN{tag} = true :=\n  {chain}"
        )
        self.__dict__.setdefault("_res_ms", {})[tag] = sum(1 << x for x in {lab for lab, _ in news})
        return _share_rows(tag, out, shared, counts)

    def res_idx(
        self,
        tag: str,
        steps: Sequence[Any],
        dim: str,
        full: str,
        leaves: Sequence[str],
        scopes: dict[str, tuple[int, ...]],
        fac: Callable[..., str],
        out: list[str],
        gen: frozenset[int] = frozenset(),
        lits: Mapping[str, str] | None = None,
    ) -> None:
        """The indexed chain of ``tag`` onto ``out``: factor `i` leaf `i` below the leaf
        count, else step `i - nL`'s new factor trimmed; `{tag}LC{j}`/`{tag}SC{j}` the leaves
        and steps (label, new factor, indices summed) in chunks of `IDX_CHUNK`, `{tag}G`
        their `gI`, each step's `elimR` a theorem `{tag}E{k}`, `{tag}A{j}` a chunk's checks (by
        `elimR_renL` from the templates of `elim_templates` when it lists the chunk; a step
        summing leaves of ``lits`` is checked on their literals `{tag}I{k}P`),
        `{tag}AA` all of them, `FN{tag}` the final factors and `{tag}LB` the step labels."""
        p, B = self.p, IDX_CHUNK
        lits = lits or {}
        nl = len(leaves)
        iscope = {i: scopes[x] for i, x in enumerate(leaves)}
        live = list(range(nl))
        untrim = self.__dict__.get("_untrim", {})
        rows = []
        for k, (l, ins_f, newf) in enumerate(steps):
            hit = untrim.get(id(newf))
            trim = hit is not None and hit[0] is newf
            new = fac(f"{tag}b{k}", hit[1] if hit and trim else newf)
            idx = [i for i in live if l in iscope[i]]
            assert [iscope[i] for i in idx] == [tuple(f[0]) for f in ins_f]
            rows.append((l, new, idx, ins_f))
            iscope[nl + k] = () if trim else scopes[new]
            live = [i for i in live if l not in iscope[i]] + [nl + k]
        g = f"{tag}G"
        nd = "noncomputable def"

        def lst(xs: Sequence[str], ty: str) -> str:
            return "[" + ", ".join(xs) + "]" if xs else f"([] : {ty})"

        lcs = [leaves[a : a + B] for a in range(0, nl, B)]
        scs = [rows[a : a + B] for a in range(0, len(rows), B)]
        for j, c in enumerate(lcs):
            out.append(f"{nd} {tag}LC{j} : List RFac := {lst(c, 'List RFac')}")
        sty = "List (ℕ × RFac × List ℕ)"
        for j, rc in enumerate(scs):
            items = [f"({l}, {new}, {_ints_nat(idx)})" for l, new, idx, _ in rc]
            out.append(f"def {tag}SC{j} : {sty} := {lst(items, sty)}")
        lc = lst([f"{tag}LC{j}" for j in range(len(lcs))], "List (List RFac)")
        sc = lst([f"{tag}SC{j}" for j in range(len(scs))], f"List ({sty})")
        out.append(
            f"/-- The leaves of {tag}. -/\n{nd} L{tag} : List RFac := {lst(leaves, 'List RFac')}"
        )
        out.append(f"{nd} {tag}LCs : List (List RFac) := {lc}")
        out.append(f"def {tag}SCs : List ({sty}) := {sc}")
        out.append(
            f"/-- The factors of {tag} by index. -/\n"
            f"{nd} {g} : ℕ → RFac := gI {B} {nl} {tag}LCs {tag}SCs"
        )
        out.append(
            f"/-- The elimination check of a step of {tag}. -/\n"
            f"{nd} {tag}EP (s : ℕ × RFac × List ℕ) : Bool :=\n"
            f"  elimR {p} {dim} s.1 (s.2.2.map {g}) s.2.1"
        )
        temps, ren = self.elim_templates(rows, scopes, [s[2] for s in steps], gen, nl, dim)
        kept = set(temps)
        for k, (l, new, idx, ins_f) in enumerate(rows):
            if k // B in ren and k not in kept:
                continue
            fs = f"({_ints_nat(idx)}.map {g})"
            lit = [leaves[i] for i in idx if i < nl and leaves[i] in lits]
            if not lit:
                out += self.elim_decls(f"{tag}E{k}", l, fs, new, scopes[new], dim, ins_f)
                continue
            facs = [lits[leaves[i]] if i < nl and leaves[i] in lits else f"{g} {i}" for i in idx]
            out.append(f"{nd} {tag}I{k}P : List RFac := {lst(facs, 'List RFac')}")
            out += self.elim_decls(f"{tag}E{k}P", l, f"{tag}I{k}P", new, scopes[new], dim, ins_f)
            eqs = ", ".join(f"← {x}E" for x in dict.fromkeys(lit))
            out.append(
                f"theorem {tag}E{k} : elimR {p} {dim} {l} {fs} {new} = true := by\n"
                f"  rw [show {fs} = {tag}I{k}P by\n    show _ = {lst(facs, 'List RFac')}\n"
                f"    rw [{eqs}]; rfl]\n  exact {tag}E{k}P"
            )
        if temps:
            items = [f"({rows[k][0]}, {rows[k][1]}, {_ints_nat(rows[k][2])})" for k in temps]
            body = "".join(
                f"\n  allR_cons {tag}EP {t} _ {tag}E{k} ("
                for t, k in zip(items, temps, strict=True)
            )
            out.append(
                f"/-- The elimination templates of {tag}. -/\n"
                f"{nd} {tag}T : {sty} := {lst(items, sty)}"
            )
            out.append(f"theorem {tag}TA : {tag}T.all {tag}EP = true :={body}rfl{')' * len(temps)}")
            out.append(
                f"theorem {tag}TL : ({tag}T.all fun s => (s.2.2.map {g}).all fun G => "
                f"G.scope.contains s.1) = true := by decide +kernel"
            )
        for j, rc in enumerate(scs):
            if j in ren:
                cst = dim[len("(fun _ => ") : -1]
                out.append(
                    f"set_option maxHeartbeats 0 in\n"
                    f"theorem {tag}A{j} : {tag}SC{j}.all {tag}EP = true :=\n"
                    f"  elimR_renL {p} ({cst}) {g} {tag}T {tag}TA {tag}TL {tag}SC{j} "
                    f"{_ints_nat(ren[j])} (by decide +kernel)"
                )
                continue
            body = "".join(
                f"\n  allR_cons {tag}EP ({l}, {new}, {_ints_nat(idx)}) _ {tag}E{j * B + i} ("
                for i, (l, new, idx, _) in enumerate(rc)
            )
            out.append(
                f"theorem {tag}A{j} : {tag}SC{j}.all {tag}EP = true :={body}rfl{')' * len(rc)}"
            )
        hs = "".join(f", {tag}A{j}" for j in range(len(scs)))
        out.append(
            f"theorem {tag}AA : {tag}SCs.all (fun c => c.all {tag}EP) = true := by\n"
            f"  simp only [{tag}SCs, List.all_cons, List.all_nil{hs}, Bool.and_true, Bool.true_and]"
        )
        out.append(
            f"/-- The final factors of {tag}. -/\n"
            f"{nd} FN{tag} : List RFac := {_ints_nat(live)}.map {g}"
        )
        labs = [l for l, *_ in rows]
        out.append(f"/-- The step labels of {tag}. -/\ndef {tag}LB : List ℕ := {_ints_nat(labs)}")
        ms = sum(1 << x for x in set(labs))
        self.__dict__.setdefault("_res_ms", {})[tag] = ms
        self.__dict__.setdefault("_res_idx", {})[tag] = (nl, _ints_nat(live), full)

    def elim_templates(
        self,
        rows: Sequence[tuple[int, str, Sequence[int], Sequence[Any]]],
        scopes: Mapping[str, tuple[int, ...]],
        news: Sequence[Any],
        gen: frozenset[int],
        nl: int,
        dim: str,
    ) -> tuple[list[int], dict[int, list[int]]]:
        """The template steps of ``rows`` and, for each chunk of `IDX_CHUNK` steps at least half
        of which relabel an earlier step, the template index of each of its steps; two steps
        relabel when their tables and their scopes by position in the new scope and the
        label agree."""
        if not (RENAME_ELIMS and dim.startswith("(fun _ => ")):
            return [], {}
        first: dict[tuple[Any, ...], int] = {}
        src: list[int] = []
        ids: dict[tuple[int, ...], int] = {}
        tabs: dict[int, tuple[Any, int]] = {}

        def table(f: Any) -> int:
            hit = tabs.get(id(f))
            if hit is None:
                size = math.prod(self.labdim(x) for x in f[0])
                vals = tuple(int(f[1][i]) for i in range(size))
                hit = tabs[id(f)] = (f, ids.setdefault(vals, len(ids)))
            return hit[1]

        untrim = self.__dict__.get("_untrim", {})
        for k, (l, new, idx, ins_f) in enumerate(rows):
            at = {x: i for i, x in enumerate([*scopes[new], l])}
            newf = news[k]
            hit = untrim.get(id(newf))
            whole = hit[1] if hit is not None and hit[0] is newf else newf
            key = (
                len(scopes[new]),
                table(whole),
                tuple(
                    (tuple(at[x] for x in f[0]), table(f), i < nl and i in gen)
                    for i, f in zip(idx, ins_f, strict=True)
                ),
            )
            src.append(first.setdefault(key, k) if len(at) == len(scopes[new]) + 1 else k)
        ren: dict[int, list[int]] = {}
        for a in range(0, len(rows), IDX_CHUNK):
            part = src[a : a + IDX_CHUNK]
            if 2 * sum(s != a + i for i, s in enumerate(part)) >= len(part):
                ren[a // IDX_CHUNK] = part
        temps = sorted({s for part in ren.values() for s in part})
        pos = {k: i for i, k in enumerate(temps)}
        return temps, {j: [pos[s] for s in part] for j, part in ren.items()}

    def chain_decls(self, tag: str, net: str, bnd: Sequence[int]) -> list[str]:
        """`CV{tag}` the `ChainV` of the indexed chain ``tag`` over ``net``'s boundary
        ``bnd`` by `chainI_out`, through `chainV_D` and `dim_uniform` when its steps run over
        the constant dimension."""
        dim = self.__dict__["_res_dim"][tag]
        nl, fin, full = self.__dict__["_res_idx"][tag]
        mu = self.__dict__["_res_ms"][tag] | sum(1 << x for x in set(bnd))
        pf = (
            f"chainI_out {self.p} {dim} {net}.bnd {IDX_CHUNK} {nl} {tag}LCs {tag}SCs {fin} "
            f"L{tag} {tag}LB FN{tag} (by norm_num) {K} rfl {K} rfl {tag}AA {PERM} {K} "
            f"{mu:#x} {K} {K}"
        )
        if dim != full:
            pf = f"chainV_D (dim_uniform {full[:-4]} {K}) ({pf})"
        head = f"theorem CV{tag} : ChainV {self.p} {full} {net}.bnd L{tag} {tag}LB FN{tag}"
        return [f"set_option maxHeartbeats 0 in\n{head} :=\n  {pf}"]

    def dis_proof(self, tag: str) -> str:
        """The boundary of the indexed chain ``tag`` apart from its step labels by
        `dis_mask`."""
        ms = self.__dict__["_res_ms"][tag]
        return f"(dis_mask _ _ {ms:#x} {K} {K})"

    def leaf_decls(
        self,
        tag: str,
        env: str,
        n: int,
        tables: bool,
        atom: tuple[int, int] | None = None,
        net: str | None = None,
        vleaves: Mapping[int, tuple[str, str, str]] | None = None,
        dimf: str | None = None,
        bnd: Sequence[int] = (),
        nodes: Sequence[Any] | None = None,
        facs: Sequence[Any] | None = None,
    ) -> list[str]:
        """`Q{tag}` the leaf check of `eval_res` (`eval_resG` when `tables`, `eval_resA` at the
        root and inverse ``atom``; `leafRM` over the dimension function ``dimf``, the mask of
        the boundary ``bnd`` and `σP` when given) over the network ``net`` (default ``tag``),
        `H{tag}{k}` its `all` over the leaves from `k` on: with `leafRM` `LEAF_CHUNK` leaves
        per `decide +kernel` theorem through `zipAll_dropN`, otherwise one leaf per theorem
        through `zipAll_drop`, leaf `k` of ``vleaves`` (node text, closed form, scope text) by
        `leafV_of` with its definition by `rfl`; with `leafRM`, `RENAME_LEAVES` and ``nodes``
        and ``facs`` given, a chunk whose leaves all relabel templates `T{tag}` (checked once
        in `TH{tag}`) by `leafRM_renL`."""
        M, p, w = self.M, self.p, self.w
        net = net or tag
        if tables:
            ty, chk, ls = "Node × RFac × LeafH", "leafG", f"(L{tag}.zip G{tag})"
            arg = "q.1 q.2.1 q.2.2"
        else:
            ty, chk, ls, arg = "Node × RFac", "leafR", f"L{tag}", "q.1 q.2"
        wt = f"{w}"
        if atom is not None:
            chk, wt = "leafRA", f"{w} {atom[0]} {atom[1]}"
        shape = f"{env}.shape"
        u = f"{net}.bnd σ0"
        if dimf is not None and chk == "leafR":
            chk, shape = "leafRM", f"{env}.shape {dimf}"
            u = f"{sum(1 << x for x in set(bnd)):#x} σP"
        q = f"fun q => {chk} {shape} {M} Pt Ct {p} {wt} {u} {arg}"
        out = [f"/-- The leaf check of {tag}. -/\nnoncomputable def Q{tag} : {ty} → Bool := {q}"]

        def head(k: int) -> str:
            return f"(({net}.nodes.drop {k}).zip ({ls}.drop {k})).all Q{tag} = true"

        out.append(f"theorem H{tag}{n} : {head(n)} := by decide +kernel")
        vleaves = vleaves or {}
        c = LEAF_CHUNK if chk == "leafRM" else 1
        ren: dict[int, str] = {}
        cst = dimf[len("(fun _ => ") :] if dimf and dimf.startswith("(fun _ => ") else None
        if cst and chk == "leafRM" and RENAME_LEAVES and nodes is not None and facs is not None:
            ren = self.leaf_templates(
                tag, shape, wt, sum(1 << x for x in set(bnd)), nodes, facs, out
            )
        segs = [(a, min(n, a + c)) for a in range(0, n, c)]
        if ren:
            segs = []
            a = 0
            while a < n:
                b, cap = a + 1, (REN_RUN if a in ren else c)
                while b < n and b - a < cap and (b in ren) == (a in ren):
                    b += 1
                segs.append((a, b))
                a = b
        for a, b in reversed(segs):
            if c > 1 and ren and all(k in ren for k in range(a, b)):
                rs = "[" + ", ".join(ren[k] for k in range(a, b)) + "]"
                out.append(
                    f"theorem H{tag}{a} : {head(a)} :=\n  zipAll_dropN _ _ _ {a} {b - a} "
                    f"(leafRM_renL {env}.shape ({cst} {M} Pt Ct {p} {wt} {u} (fun _ => 0) "
                    f"T{tag} TH{tag} _ "
                    f"{rs} (by decide +kernel)) H{tag}{b}"
                )
                continue
            if c > 1 and not any(k in vleaves for k in range(a, b)):
                out.append(
                    f"theorem H{tag}{a} : {head(a)} :=\n  zipAll_dropN _ _ _ {a} {b - a} "
                    f"(by decide +kernel) H{tag}{b}"
                )
                continue
            for k in range(b - 1, a - 1, -1):
                one = "(by decide +kernel)"
                if k in vleaves:
                    node, nf, sc = vleaves[k]
                    one = (
                        f"(take1_of _ _ _ {k} ({node} : Node) ({tag}a{k}, .v {nf}) rfl rfl\n    "
                        f"(leafV_of {env}.shape {M} Pt Ct {p} {w} {net}.bnd σ0 {node} {tag}a{k} "
                        f"{nf} (by decide +kernel) {sc} rfl))"
                    )
                out.append(
                    f"theorem H{tag}{k} : {head(k)} :=\n  zipAll_drop _ _ _ {k} {one} H{tag}{k + 1}"
                )
        return out

    def leaf_templates(
        self,
        tag: str,
        shape: str,
        wt: str,
        mask: int,
        nodes: Sequence[Any],
        facs: Sequence[Any],
        out: list[str],
    ) -> dict[int, str]:
        """`T{tag}` the distinct leaves with scope labels renamed to their positions and
        `TH{tag}` their `leafRM` at mask 0 onto ``out``; for each leaf whose labels lie in its
        scope, no scope label in ``mask``, its `renL` entry (template index, scope)."""
        keys: dict[tuple[Any, ...], int] = {}
        items: list[str] = []
        ren: dict[int, str] = {}
        for k, (nd, f) in enumerate(zip(nodes, facs, strict=True)):
            scope = [int(x) for x in f[0]]
            pos = {x: i for i, x in enumerate(scope)}
            if len(pos) < len(scope) or any(x not in pos for x in nd.labels()):
                continue
            if any(mask >> x & 1 for x in scope):
                continue
            size = math.prod(self.labdim(x) for x in scope)
            t = nd.rename(pos.__getitem__).lean()
            key = (t, len(scope), tuple(int(f[1][i]) for i in range(size)))
            if key not in keys:
                keys[key] = len(items)
                items.append(f"({t}, ⟨{_ints_nat(list(range(len(scope))))}, {tag}a{k}.table⟩)")
            ren[k] = f"({keys[key]}, {_ints_nat(scope)})"
        if not items:
            return {}
        out.append(
            f"/-- The leaf templates of {tag}. -/\n"
            f"noncomputable def T{tag} : List (Node × RFac) := [{', '.join(items)}]"
        )
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem TH{tag} : T{tag}.all (fun q => leafRM {shape} "
            f"{self.M} Pt Ct {self.p} {wt} 0 (fun _ => 0) q.1 q.2) = true := by decide +kernel"
        )
        return ren

    def table_decls(self) -> list[str]:
        """`Pt`, `Ct` and `Qt`: the powers of ζ of the phase entries, the coefficient entries
        and their denominators."""
        M = self.M
        dense = self.dense_keys()
        pt = ", ".join(
            f"(({ph}, {j}), ({self.P(ph, j)[0]}, []))" for ph, j in self.keys if ph not in dense
        )
        ct = ", ".join(f"(({ph}, {j}), {_terms(self.ctab[(ph, j)])})" for ph, j in self.ckeys)
        qt = ", ".join(f"({ph}, {q})" for ph, q in sorted(self.qtab.items()))
        cases = "".join(f"  | {ph}, _ => (0, [])\n" for ph in self.zs) + "".join(
            f"  | {ph}, k => ((({self.table_get(nums)} * {M // den}) % {M}).toNat, []" + ")\n"
            for ph, (nums, den) in self.tabs.items()
        )
        cases += "".join(
            f"  | {ph}, k => ((({dp.lean()} * {M // dp.den}) % {M}).toNat, [])\n"
            for ph, dp in self.polys.items()
        )
        cases += "".join(self.sparse_cases(ph) for ph in self.sparse)
        cases += "".join(
            f"  | {ph}, k => (({_ints_nat(vals)} : List ℕ).getD k 0, [])\n"
            for ph, vals in dense.items()
        )
        return [
            (
                f"/-- Each phase entry's power of `om {M}`. -/\n"
                f"def Pt : ℕ → ℕ → ℕ × List ℤ\n{cases}"
                f"  | i, k => ((([{pt}] : List ((ℕ × ℕ) × (ℕ × List ℤ))).lookup (i, k))"
                ".getD (0, []))"
            ),
            (
                "/-- Each coefficient entry times its denominator as a formal sum. -/\n"
                f"def Ct (i k : ℕ) : Terms := ((([{ct}] : List ((ℕ × ℕ) × Terms))"
                ".lookup (i, k)).getD [])"
            ),
            (
                "/-- Each coefficient vector's denominator. -/\n"
                f"def Qt (i : ℕ) : ℕ := ((([{qt}] : List (ℕ × ℕ)).lookup i).getD 1)"
            ),
        ]

    def vector_proof(self, unfold: str) -> str:
        """The phase vectors known at every index read from `Pt`."""
        M = self.M
        if not (self.zs or self.tabs or self.polys or self.sparse):
            return "by intro i hi; simp at hi"
        fproof = "by\n    intro i hi k\n    fin_cases hi"
        for _ph in self.zs:
            fproof += f"\n    · simp [{unfold}, Pt, ex_zero, mono_nil]"
        for _nums, den in self.tabs.values():
            fproof += (
                f"\n    · simp only [{unfold}, Pt, List.map_nil, mono_nil]"
                f"\n      exact (ex_tab {M} {den} {M // den} (by norm_num) (by norm_num) _ "
                f"({den} : ℝ) (by norm_num)).trans (mul_one _).symm"
            )
        for dp in self.polys.values():
            fproof += (
                f"\n    · simp only [{unfold}, Pt, List.map_nil, mono_nil]"
                f"\n      exact (ex_tab {M} {dp.den} {M // dp.den} (by norm_num) "
                f"(by norm_num) _ ({dp.den} : ℝ) (by norm_num)).trans (mul_one _).symm"
            )
        for ph in self.sparse:
            fproof += self.sparse_proof(ph, unfold)
        return fproof

    def source_res(
        self,
        name: str,
        sigma: Mapping[int, int],
        sq0: list[tuple[int, int, int, int]],
        sq1: list[tuple[int, int, int, int]],
        plans: list[Any],
        lcd: int,
        vecs: list[list[tuple[int, int]]],
        hfs: list[str],
    ) -> str:
        out = self.out
        head = self.statement()
        summed = not self.root and any(v[-1][0] >= VECTOR_MAX for v in vecs if v)
        f0, f1 = (_terms_text(v) if summed else _ints(_dense(v)) for v in vecs)
        value = "tv, List.sum_cons, List.sum_nil, mono_nil, add_zero" if summed else "cvz"
        params = out.param_items()
        bare = out.free_mults()
        args = [self.value_text(raw, ty) for raw, _, ty in params]
        args += [self.value_text(raw, "ℕ") for raw, _ in bare]
        args += self.positive_args(params)
        env = _paren(self.instantiate(out.env))
        binders = _join(out.binders, out.hyps)
        M, p, w = self.M, self.p, self.w
        dim = f"{env}.shape.dim"
        uni = not any(self.out.labs.values())
        xs = f"[{self.out.sc.text(Rt(self.root))}]" if self.root else "[]"
        sig = ", ".join(f"({x}, {v})" for x, v in sorted(sigma.items()))
        sbw = max(1, max((int(v) for v in sigma.values()), default=0).bit_length())
        spk = sum(int(v) << (int(x) * sbw) for x, v in sigma.items())
        unfold = "Fam.env, F, Φ" if out.family else "E, Φ"
        fs = [*self.zs, *self.tabs, *self.polys, *self.sparse]
        fsl = _ints_nat(fs)
        phok = ", ".join(self.phase_proof(ph, j, unfold) for ph, j in self.keys)
        coefok = ", ".join(
            f"by rw [show Qt {ph} = {self.qtab[ph]} from rfl]; norm_num, {self.coef_proof(ph, j)}"
            for ph, j in self.ckeys
        )
        decls = [
            *self.table_decls(),
            (
                "/-- The boundary assignment where the diagrams differ. -/\n"
                f"def σ0 (l : ℕ) : ℕ := ((([{sig}] : List (ℕ × ℕ)).lookup l).getD 0)"
            ),
            (
                "/-- `σ0` packed in fields of equal width. -/\n"
                f"def σP (l : ℕ) : ℕ := ({spk:#x} >>> (l * {sbw})) % 2 ^ {sbw}"
            ),
        ]
        nets = [(self.a.name, sq0, plans[0])]
        if self.b.name != self.a.name:
            nets.append((self.b.name, sq1, plans[1]))
        keys, ckeys = _list_pairs(self.keys), _list_pairs(self.ckeys)
        fproof = self.vector_proof(unfold)
        body = [
            "  intro h",
            f"  have he := h {' '.join(args)}" if args and binders else "  have he := h",
            f"  have hp : Fact (Nat.Prime {p}) := ⟨{self.prime_proof()}⟩",
            (
                f"  have hw := {prim_head(M)} {p} {w} {M} (by norm_num) (by norm_num) "
                f"{_fac_list(M)} "
                f"{K} (by norm_num) {K} {K}"
            ),
            f"  have hw1 : (({w} : ℕ) : ZMod {p}) ^ {M} = 1 := hw.pow_eq_one",
            f"  have hP : PhOK {env} {M} [] Pt {keys} := {_anon(phok)}",
            *(f"  {line}" for line in self.rel_lines),
            *(f"  {line}" for line in (*self.facts, *self.exp_lines())),
            (f"  have hC : CoefOK {env} {M} {xs} Ct Qt {ckeys} := {_anon(coefok)}"),
            (
                f"  have hF : ∀ i ∈ ({fsl} : List ℕ), ∀ k, ex ({env}.phase i k) = "
                f"om {M} ^ (Pt i k).1 * mono (([] : List ℝ).map ex) (Pt i k).2 := {fproof}"
            ),
        ]
        if self.root:
            x, u, ui = self.root, self.u, self.ui
            u2, ui2 = p - u, pow(p - u, -1, p)
            empty = (
                "(by intro i hi k; fin_cases hi <;> rfl)" if fs else "(by intro i hi; simp at hi)"
            )
            body += [
                f"  have hx : ∀ y ∈ {xs}, y ≠ 0 := by simpa using rt_ne {x} (by norm_num)",
                f"  have hPA := phok_atoms {xs} {keys} hP {K}",
                f"  have hFA := hf_atoms {xs} {fsl} hF {empty}",
                f"  have ha := rt_sqZ {x}",
                (
                    f"  obtain ⟨hu, hu0, hu', hui, hui'⟩ := root_facts {p} {u} {u2} {ui} {ui2} "
                    f"{x} {K} {K} {K} {K} {K}"
                ),
            ]
        unbnd = _ints_nat(list(self.a.net.bnd))
        for i, (tag, _sq, (route, plan, _r)) in enumerate(nets):
            lnet = self.a.net if i == 0 else self.b.net
            ck, hc = ckeys, "hC"
            if self.root and not self.uses_atom(lnet):
                ck, hc = _list_pairs(self.net_ckeys(lnet)), f"hC{i}"
                coef_i = ", ".join(
                    f"by rw [show Qt {ph} = {self.qtab[ph]} from rfl]; norm_num, "
                    f"{self.coef_proof(ph, j, False)}"
                    for ph, j in self.net_ckeys(lnet)
                )
                body.append(f"  have {hc} : CoefOK {env} {M} [] Ct Qt {ck} := {_anon(coef_i)}")
            if self.root and self.uses_atom(lnet):
                body.append(
                    f"  have e{i} := eval_WA {env} {M} {xs} hx Pt Ct Qt {keys} {ckeys} {fsl} "
                    f"{tag} σ0 (by norm_num) {K} hPA hC hFA"
                )
                n_leaves = len(plan[0])
                for pre, h, at, pl in (
                    ("r", "hui", (u, ui), plan),
                    ("rr", "hui'", (u2, ui2), self.plans2[i][1]),
                ):
                    rtag = tag if pre == "r" else f"R{tag}"
                    decls += self.res_decls(rtag, pl, dim, uniform=uni, indexed=True)
                    decls += self.chain_decls(rtag, tag, lnet.bnd)
                    decls += self.leaf_decls(rtag, env, n_leaves, False, at, tag)
                    body.append(
                        f"  have {pre}{i} := eval_resA {env}.shape {M} Pt Ct {p} {w} {at[0]} "
                        f"{at[1]} hw1 (by norm_num) {h} {tag} σ0 L{rtag} {K} H{rtag}0 "
                        f"{rtag}LB FN{rtag} {K} CV{rtag} {self.dis_proof(rtag)} {K}"
                    )
                continue
            ckl = self.net_ckeys(lnet) if self.root and not self.uses_atom(lnet) else self.ckeys
            bl, cbl = _blocks(self.keys), _blocks(ckl)
            hok = (
                K
                if bl is None or cbl is None
                else f"(allOKWB _ _ _ _ {_list_pairs(bl)} {_list_pairs(cbl)} _ _ {K} {K} {K})"
            )
            body.append(
                f"  have e{i} := eval_W {env} {M} [] Pt Ct Qt {keys} {ck} {fsl} {tag} σ0 "
                f"(by norm_num) {hok} hP {hc} hF"
            )
            if route == "res":
                gs = self.x_tables(lnet, plan[0])
                vs = self.v_tables(lnet, plan[0], gs)
                gen = {
                    k: self.v_table(env, tag, n, f[0], nf)
                    for k, (n, f, nf) in enumerate(zip(lnet.nodes, plan[0], vs, strict=True))
                    if nf is not None
                }
                decls += self.res_decls(tag, plan, dim, gen=gen, uniform=uni, indexed=True)
                decls += self.chain_decls(tag, tag, lnet.bnd)
                gs = [f".v {v}" if v is not None else g for g, v in zip(gs, vs, strict=True)]
                if any(g is not None for g in gs):
                    items = ", ".join(".plain" if g is None else f"({g})" for g in gs)
                    decls.append(
                        f"/-- How {tag}'s leaves are checked. -/\n"
                        f"def G{tag} : List LeafH := [{items}]"
                    )
                    vl = {
                        k: (n.lean(), nf, _ints_nat(list(f[0])))
                        for k, (n, f, nf) in enumerate(zip(lnet.nodes, plan[0], vs, strict=True))
                        if nf is not None
                    }
                    decls += self.leaf_decls(tag, env, len(plan[0]), True, vleaves=vl)
                    body.append(
                        f"  have r{i} := {wide(M, 'eval_resG')} {env}.shape {M} Pt Ct {p} {w} "
                        f"(by norm_num) hw1 (by norm_num) {bound(M)}{tag} σ0 L{tag} G{tag} {K} "
                        f"H{tag}0 "
                        f"{tag}LB FN{tag} {PERM} CV{tag} {self.dis_proof(tag)} {K}"
                    )
                else:
                    dimf = f"(fun _ => {env}.shape.dimv 0)" if uni else None
                    decls += self.leaf_decls(
                        tag,
                        env,
                        len(plan[0]),
                        False,
                        dimf=dimf,
                        bnd=lnet.bnd,
                        nodes=lnet.nodes if uni else None,
                        facs=plan[0],
                    )
                    hl = f"H{tag}0"
                    if uni:
                        hl = (
                            f"(leafR_M _ _ _ _ _ _ _ _ _ _ _ (dim_uniform {env}.shape {K}) {K} {K} "
                            f"_ _ H{tag}0)"
                        )
                    body.append(
                        f"  have r{i} := {wide(M, 'eval_res')} {env}.shape {M} Pt Ct {p} {w} "
                        f"(by norm_num) hw1 (by norm_num) {bound(M)}{tag} σ0 L{tag} {K} {hl} "
                        f"{tag}LB FN{tag} {PERM} CV{tag} {self.dis_proof(tag)} {K}"
                    )
            else:
                more, term = sym_decls(self, tag, lnet, plan, env, unbnd)
                decls += more
                body.append(f"  have r{i} := {term}")
            if self.root:
                body.append(
                    f"  have rr{i} := strip_pair {p} {w} {self.u} {p - self.u} {M} "
                    f"{self.out.sc.text(Rt(self.root))} ⟨e{i}, r{i}⟩"
                )
        two = "1" if len(nets) > 1 else "0"
        if self.root:
            pair = [
                f"⟨e{i}, r{i}, rr{i}⟩"
                if self.uses_atom(self.a.net if i == 0 else self.b.net)
                else f"rr{i}"
                for i in (0, int(two))
            ]
            body.append(
                f"  refine refute_resA σ0 (inRange_of _ _ _ {K}) {M} {p} {w} (by norm_num) hw "
                f"{self.out.sc.text(Rt(self.root))} (({self.root} : ℕ) : ℤ) ha {self.u} "
                f"{p - self.u} hu hu0 hu' _ _ _ _ _ _ _ _ {pair[0]} {pair[1]} he "
                f"{self.l_text(lcd)} {f0} {f1} ?_ ?_ {K} {K}"
            )
        else:
            lemma = "refute_resT" if summed else wide(M, "refute_res")
            body.append(
                f"  refine {lemma} σ0 (inRange_of _ _ _ {K}) {M} {p} {w} "
                f"(by norm_num) {'' if summed else bound(M)}hw "
                f"_ _ _ _ _ _ ⟨e0, r0⟩ ⟨e{two}, r{two}⟩ he {self.l_text(lcd)} {f0} "
                f"{f1} ?_ ?_ {K}"
            )
        for (tag, sq, _plan), hf in zip([nets[0], nets[-1]], hfs, strict=True):
            o, den = _kw_nf(sq)
            body += [
                (
                    f"  · rw [KW_nf {env}.shape Qt {tag} {_ints_nat(o)} {_nat_lit(den)} "
                    "(by decide +kernel)]"
                ),
                (
                    "    simp only [rtInv, List.map_cons, List.map_nil, List.prod_cons, "
                    f"List.prod_nil, {value}, pow_zero, pow_one, mul_one, Nat.cast_one, "
                    f"inv_one] <;> (try push_cast) <;> {self.exp_step()}{hf}"
                ),
            ]
        theorem = (
            "set_option maxHeartbeats 0 in\n"
            f"/-- The diagrams are not equal: they differ at {self.point_note()}. -/\n"
            f"theorem {name} :\n    {head} := by\n" + "\n".join(body)
        )
        out.decls += [*decls, theorem]
        self.diagram_negation(name)
        return out.source(
            lead=f"  refutation at {self.point_note()}, ζ = om {M}, mod {p}",
            imports=REFUTE_IMPORTS,
            drain=True,
        )

    def diagram_negation(self, name: str) -> None:
        """The refutation ``name`` restated as ``¬ DEqual`` over the engine's diagrams."""
        out = self.out
        if out.family:
            out.family_diagram_theorem(
                name,
                self.scalar_text(self.s0),
                self.a,
                self.scalar_text(self.s1),
                self.b,
                negated=True,
            )
        else:
            out.diagram_theorem(
                name,
                _join(out.binders, out.hyps),
                _join(out.args, out.hyp_args),
                self.scalar_text(self.s0),
                self.a,
                self.scalar_text(self.s1),
                self.b,
                negated=True,
            )

    def dense_keys(self) -> dict[int, list[int]]:
        """The phase vectors whose keys are every index below at least `PT_DENSE_MIN`, each
        with its powers of `om M` in index order (`Pt` reads them by `getD`)."""
        by_ph: dict[int, list[int]] = {}
        for ph, j in self.keys:
            by_ph.setdefault(ph, []).append(j)
        return {
            ph: [self.P(ph, j)[0] for j in range(len(js))]
            for ph, js in by_ph.items()
            if len(js) >= PT_DENSE_MIN and sorted(js) == list(range(len(js)))
        }

    def l_text(self, lcd: int) -> str:
        """The multiplier `L` of `refute_res`: ``lcd`` times :attr:`lmul`."""
        if self.lmul == 1:
            return f"({lcd} : ℂ)"
        return f"(({lcd} : ℂ) * {self.out.sc.text(self.lmul)})"

    def prime_proof(self) -> str:
        """:func:`prime_text` of `p`, by `prime_lucas` at every size with :attr:`sparse_all`."""
        return prime_text(self.p, 0 if self.sparse_all else LUCAS_MIN)

    def sparse_cases(self, ph: int) -> str:
        """The `Pt` case of the sparse phase vector ``ph``: an `if` chain over its entries."""
        body = "(0, [])"
        for k, t in reversed(list(self.sparse[ph].items())):
            body = f"if k = {k} then ({int((t * self.M) % self.M)}, []) else {body}"
        return f"  | {ph}, k => {body}\n"

    def sparse_proof(self, ph: int, unfold: str) -> str:
        """The `hF` case of the sparse phase vector ``ph``, one `ex_atoms` per entry."""
        M = self.M
        ks = list(self.sparse[ph])
        hs = ", ".join(f"h{i}" for i in range(len(ks)))
        out = (
            f"\n    · simp only [{unfold}, Pt, List.map_nil, mono_nil]"
            f"\n      by_cases hk : k ∈ ({_ints(ks)} : List ℕ)"
            "\n      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk"
            f"\n        rcases hk with {' | '.join(['rfl'] * len(ks))}"
        )
        for t in self.sparse[ph].values():
            e = int((t * M) % M)
            z = int((t * M - e) / M)
            out += (
                "\n        · simp (config := {decide := true}) only [↓reduceIte, Nat.reduceEqDiff]"
                f"; rw [ex_atoms {M} {e} ({z}) [] [] (by norm_num) (by norm_num), List.map_nil]"
            )
        split = f"obtain ⟨{hs}⟩ := hk" if len(ks) > 1 else "have h0 := hk"
        return out + (
            "\n      · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hk"
            f"\n        {split}"
            f"\n        simp only [{hs}, if_false]"
            "\n        simp [ex_zero, mono_nil]"
        )

    def coef_proof(self, ph: int, j: int, atoms: bool | None = None) -> str:
        """`Qt ph * coef ph j = tv (om M) xs (Ct ph j)` by the atom facts, ``xs`` the adjoined
        root when ``atoms`` (default: :attr:`root` is set), else `[]`."""
        q = self.qtab[ph]
        c = self.ctab[(ph, j)]
        if self.root if atoms is None else atoms:
            r = self.symbolize(Rt(self.root))
            goal = q * self.symbolize(self.coef_at(ph, j)) - sum(
                v * _Z**e * r ** (ks[0] if ks else 0) for (ks, e), v in c.items()
            )
            cert = self.combination(sp.expand(goal), [])
            return (
                f"by rw [show Qt {ph} = {q} from rfl, show Ct {ph} {j} = {_terms(c)} from rfl]; "
                "simp only [E, Ψ, tv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, "
                "mono_nil, mono_one, List.headD, zpow_zero, zpow_one, mul_one] <;> "
                f"(try push_cast) <;> {self.exp_step()}{cert}"
            )
        goal = q * self.symbolize(self.coef_at(ph, j)) - sum(v * _Z**e for (_ks, e), v in c.items())
        cert = self.combination(sp.expand(goal), [])
        return (
            f"by rw [show Qt {ph} = {q} from rfl, show Ct {ph} {j} = {_terms(c)} from rfl]; "
            "simp only [E, Ψ, tv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, "
            f"mono_nil_left] <;> (try push_cast) <;> {self.exp_step()}{cert}"
        )

    def table_get(self, nums: Sequence[int]) -> str:
        """Entry `k` of ``nums`` as a Lean `ℤ` term, read from the export's chunk definitions
        past `TABLE_CHUNK` entries."""
        if len(nums) > TABLE_CHUNK:
            return str(self.out.table_get(nums))
        return f"(({_ints(nums)}) : List ℤ).getD k 0"

    def desc_cost(self, scope: Sequence[int], ins: Sequence[Any], l: int) -> int | None:
        """The cursor steps of `descR` over ``scope`` with the factors ``ins`` summing ``l``,
        a mirror of its descent on the packed tables; None past `DESC_MAX`."""
        memo = self.__dict__.setdefault("_ptrees", {})
        cs = []
        for f in ins:
            if id(f) not in memo:
                memo[id(f)] = (f, _ptree(f, self.labdim))
            cs.append((tuple(f[0]), memo[id(f)][1]))
        steps = 0

        def go(xs: Sequence[int], cs: list[tuple[tuple[int, ...], Any]]) -> bool:
            nonlocal steps
            dl = self.labdim(l)
            steps += len(cs) * (1 if xs else 1 + 2 * dl)
            if steps > DESC_MAX:
                return False
            if not xs or any(c[1] == (0,) for c in cs):
                return True
            x = xs[0]
            for v in range(self.labdim(x)):
                nxt = []
                for c in cs:
                    if c[0] and c[0][0] == x:
                        steps += v
                        nxt.append((c[0][1:], c[1] if len(c[1]) == 1 else c[1][1][v]))
                    else:
                        nxt.append(c)
                if not go(xs[1:], nxt):
                    return False
            return True

        return steps if go(list(scope), cs) else None

    def elim_decls(
        self,
        name: str,
        l: int,
        fs: str,
        new: str,
        scope: Sequence[int],
        dim: str,
        ins: Sequence[Any] | None = None,
    ) -> list[str]:
        """The theorem ``name`` that `elimR` holds: with `ELIM_DESCENT` by `elimT_ok` from one
        `decide +kernel` when the descent over the factors ``ins`` takes at most `DESC_MAX`
        cursor steps; otherwise one `decide +kernel`, or through `elimR_chunks` one theorem
        per value list of the shortest prefix of ``scope`` whose chunks hold at most
        `ELIM_CHUNK` entry sums each."""
        p = self.p
        head = f"elimR {p} {dim} {l} {fs} {new} = true"
        combo = ins is not None and any(id(f) in self.__dict__.get("_combo_fac", ()) for f in ins)
        xa_big = (
            self.__dict__.get("_xa_plan", False)
            and self.labdim(l) * math.prod(self.labdim(x) for x in scope) > XA_DESC_MAX
        )
        if (
            ELIM_DESCENT
            and not combo
            and not xa_big
            and (ins is None or self.desc_cost(scope, ins, l) is not None)
        ):
            text = (
                f"set_option maxHeartbeats 0 in\ntheorem {name} : {head} :=\n"
                f"  elimT_ok {p} {dim} {l} {fs} {new} (by decide +kernel)"
            )
            return [text]
        delta = self.delta_decls(name, head, l, fs, new, scope, dim, ins) if combo else None
        if delta is not None:
            return delta
        d = [self.labdim(x) for x in scope]
        k = 0
        while k < len(scope) and math.prod(d[k:]) * self.labdim(l) > ELIM_CHUNK:
            k += 1
        if math.prod(d[:k]) > ELIM_MANY:
            k = 1
            while k < len(scope) and math.prod(d[k:]) * self.labdim(l) > ELIM_CHUNK_BIG:
                k += 1
        if k == 0:
            return [f"set_option maxHeartbeats 0 in\ntheorem {name} : {head} := by decide +kernel"]
        pre, rest = list(scope[:k]), list(scope[k:])
        vss: list[list[int]] = [[]]
        for x in reversed(pre):
            vss = [[j, *vs] for vs in vss for j in range(self.labdim(x))]
        pt, rt = _ints_nat(pre), _ints_nat(rest)
        desc = CHUNK_DESCENT and ins is not None and l not in scope
        for f in ins or ():
            left = list(f[0])
            for x in [*scope, l]:
                if left and left[0] == x:
                    left.pop(0)
            desc = desc and not left
        packed = self.pack_decls(name, l, fs, new, scope, dim, ins) if desc and ins else None
        out = []
        for i, vs in enumerate(vss if packed is None else vss[-1:]):
            head_c = f"elimC {p} {dim} {l} {fs} {new} {pt} {rt} {_ints_nat(vs)} = true"
            if desc:
                out.append(
                    f"set_option maxHeartbeats 0 in\ntheorem {name}c{i} : {head_c} :=\n"
                    f"  elimCD_ok {p} {dim} {l} {fs} {new} {pt} {rt} {_ints_nat(vs)} "
                    "(by decide +kernel)"
                )
                continue
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {name}c{i} : {head_c} := by decide +kernel"
            )
        if packed is not None:
            plain = len(out[0]) * len(vss)
            PACK_SHORTER.get()[f"theorem {name} : {head} :=\n  elimR_packs "] = max(
                0, plain - sum(map(len, packed))
            )
            return packed
        lst = "[" + ", ".join(_ints_nat(vs) for vs in vss) + "]"
        chunks = ", ".join(f"{name}c{i}" for i in range(len(vss)))
        out.append(
            f"set_option maxHeartbeats 0 in\ntheorem {name} : {head} :=\n"
            f"  elimR_chunks {p} {dim} {l} {fs} {new} {pt} {rt} rfl (by decide +kernel) {lst} "
            f"(by decide +kernel)\n    (by simp only [List.all_cons, List.all_nil, Bool.and_true, "
            f"Bool.true_and, {chunks}])"
        )
        return out

    def pack_decls(
        self,
        name: str,
        l: int,
        fs: str,
        new: str,
        scope: Sequence[int],
        dim: str,
        ins: Sequence[Any],
    ) -> list[str] | None:
        """The theorem ``name`` that `elimR` holds through `elimR_packs`: the labels of
        ``scope`` in several factors are fixed, and leading ones until a packed number has at
        most `ELIM_PACK` fields; None below `ELIM_PACK_MIN` fields."""
        p, d = self.p, {x: self.labdim(x) for x in scope}
        held = {x: sum(x in f[0] for f in ins) for x in scope}
        fixed = {x for x in scope if held[x] > 1}
        for x in scope:
            if math.prod(d[y] for y in scope if y not in fixed) <= ELIM_PACK:
                break
            fixed.add(x)
        size = math.prod(d[y] for y in scope if y not in fixed)
        if size < ELIM_PACK_MIN:
            return None
        w = (p ** len(ins) * self.labdim(l)).bit_length()
        fx = [x for x in scope if x in fixed]
        vss: list[list[int]] = [[]]
        for x in reversed(fx):
            vss = [[j, *vs] for vs in vss for j in range(d[x])]
        levels = []
        for vs in vss:
            at = dict(zip(fx, vs, strict=True))
            width, lv = w, []
            for x in reversed(scope):
                if x in at:
                    lv.append((x, 0, at[x]))
                else:
                    lv.append((x, d[x], width))
                    width *= d[x]
            levels.append("[" + ", ".join(map(str, reversed(lv))) + "]")
        moves = self.labdim(l) * len(ins)
        step = max(1, min(ELIM_PACK // size, ELIM_MOVES // moves))
        groups = ["[" + ", ".join(levels[i : i + step]) + "]" for i in range(0, len(levels), step)]
        args = f"{p} {w} {dim} {l} {fs} {new}"
        opt = "set_option maxHeartbeats 0 in\n"
        out = [
            f"{opt}theorem {name}c{i} : ({g} : List (List (ℕ × ℕ × ℕ))).all (elimP {args}) "
            "= true := by decide +kernel"
            for i, g in enumerate(groups)
        ]
        chunks = "".join(f"packs_cons {name}c{i} (" for i in range(len(groups)))
        out.append(
            f"{opt}theorem {name} : elimR {p} {dim} {l} {fs} {new} = true :=\n"
            f"  elimR_packs {args} {_ints_nat(fx)} (by decide +kernel) (by decide +kernel)\n"
            f"    [{', '.join(groups)}] (by decide +kernel)\n"
            f"    ({chunks}rfl{')' * len(groups)})"
        )
        return out

    def delta_decls(
        self,
        name: str,
        head: str,
        l: int,
        fs: str,
        new: str,
        scope: Sequence[int],
        dim: str,
        ins: Sequence[Any] | None,
    ) -> list[str] | None:
        """The theorem ``name`` through `elimR_dchunks` when a factor of ``ins`` is a delta
        `linRT` table with ``l``'s coefficient a unit mod its dimension, one `elimDC` theorem
        per value list of the shortest prefix of ``scope`` whose chunks hold at most
        `ELIM_DCHUNK` entries; else None."""
        info = self.__dict__.get("_combo_lin", {})
        for i, f in enumerate(ins or ()):
            if id(f) not in info:
                continue
            sc, etext, ce, dn, tab = info[id(f)]
            c = _lin_coef(ce, l)
            if (
                c is None
                or l not in sc
                or any(self.labdim(y) != dn for y in sc)
                or any(tab[1:])
                or math.gcd(c, dn) != 1
                or dn < 2
            ):
                continue
            ci = pow(c, -1, dn)
            d = [self.labdim(x) for x in scope]
            k = 0
            while k < len(scope) and math.prod(d[k:]) > ELIM_DCHUNK:
                k += 1
            pre, rest = list(scope[:k]), list(scope[k:])
            vss: list[list[int]] = [[]]
            for x in reversed(pre):
                vss = [[j, *vs] for vs in vss for j in range(self.labdim(x))]
            pt, rt = _ints_nat(pre), _ints_nat(rest)
            p = self.p
            tail = f"{etext} {dn} {ci} {pt} {rt}"
            out = [
                f"set_option maxHeartbeats 0 in\ntheorem {name}c{j} : elimDC {p} {dim} {l} {fs} "
                f"{new} {tail} {_ints_nat(vs)} = true := by decide +kernel"
                for j, vs in enumerate(vss)
            ]
            lst = "[" + ", ".join(_ints_nat(vs) for vs in vss) + "]"
            chunks = ", ".join(f"{name}c{j}" for j in range(len(vss)))
            out.append(
                f"set_option maxHeartbeats 0 in\ntheorem {name} : {head} :=\n"
                f"  elimR_dchunks {p} {dim} {l} {fs} {new} {_ints_nat(sc)} {etext} {dn} {c} {ci} "
                f"{_ints_nat(tab)} {i} rfl (by decide +kernel) {pt} {rt} rfl (by decide +kernel) "
                f"{lst} (by decide +kernel)\n    (by simp only [List.all_cons, List.all_nil, "
                f"Bool.and_true, Bool.true_and, {chunks}])"
            )
            return out
        return None

    def res_count(self, size: int) -> None:
        """Counts ``size`` residue entries against `MAX_TERMS` and `MAX_RES_ENTRIES`, or
        `MAX_FRESH_ENTRIES` under :data:`~archytaszx.semantics.lean_subst.FRESH_COUNTS`."""
        from archytaszx.semantics.lean_subst import FRESH_COUNTS

        total = self.__dict__.get("_res_entries", 0) + size
        cap = MAX_FRESH_ENTRIES if FRESH_COUNTS.get() else MAX_RES_ENTRIES
        if size > MAX_TERMS or total > cap:
            raise NetUnsupported("a residue table is too large at the counterexample")
        self.__dict__["_res_entries"] = total

    def res_table(self, scope: Sequence[int], entry: Callable[[dict[int, int]], int]) -> list[int]:
        dims = [self.labdim(x) for x in scope]
        size = math.prod(dims)
        self.res_count(size)
        out = []
        for i in range(size):
            tau, rest = {}, i
            for x, d in zip(scope, dims, strict=True):
                tau[x], rest = rest % d, rest // d
            out.append(entry(tau))
        return out

    def res_sum(
        self, scope: Sequence[int], l: int, ins: Sequence[Any], count: bool = True
    ) -> list[int]:
        """The table over ``scope`` of the sum over ``l`` of the product of ``ins`` mod p, first
        label least significant, by broadcasting `numpy` arrays."""
        dims = [self.labdim(x) for x in scope]
        if count:
            self.res_count(math.prod(dims))
        memo: dict[Any, list[int]] = self.__dict__.setdefault("_rsum", {})
        key = (self.p, tuple(scope), l, tuple((tuple(fs), tuple(tab)) for fs, tab in ins))
        if key not in memo:
            memo[key] = self._res_sum(scope, l, ins, dims)
        return memo[key]

    def _res_sum(
        self, scope: Sequence[int], l: int, ins: Sequence[Any], dims: list[int]
    ) -> list[int]:
        """`res_sum` without its memo."""
        axes = [*scope, l]
        full = [*dims, self.labdim(l)]
        dt: Any = np.int64 if self.p < 2**31 else object
        acc = np.ones([1] * len(axes), dtype=dt)
        arrs: dict[int, Any] = self.__dict__.setdefault("_rarr", {})
        for fs, tab in ins:
            fd = [self.labdim(x) for x in fs]
            got = arrs.get(id(tab))
            if got is None or got[0] is not tab or got[1].dtype != dt:
                got = arrs[id(tab)] = (tab, np.asarray(tab, dtype=dt))
            arr = got[1].reshape(fd, order="F")
            have = [x for x in axes if x in fs]
            if fs:
                arr = arr.transpose([list(fs).index(x) for x in have])
            arr = arr.reshape([full[i] if x in fs else 1 for i, x in enumerate(axes)])
            acc = acc * arr % self.p
        acc = np.broadcast_to(acc, full).sum(axis=-1) % self.p
        out = np.asarray(acc).reshape(-1, order="F")
        return out.tolist() if dt is not object else [int(v) for v in out]

    MAX_TABLE = MAX_TERMS

    def res_plan(
        self, net: LNet, at: Mapping[int, int]
    ) -> tuple[list[Any], list[tuple[int, list[Any], Any]], list[Any]]:
        """Residue leaves, elimination steps and final factors of ``net``, the leaves reading
        the labels of ``at`` from it; a mirror of `leafR` and `elimR`."""
        pinned = dict(at)
        self.__dict__["_res_entries"] = 0
        leaves = []
        cache = self.__dict__.setdefault("_res_leaves", {})
        for n in net.nodes:
            legs = tuple(dict.fromkeys((*n.outs, *n.ins)))
            scope = tuple(x for x in legs if x not in pinned)
            key = (
                self.p,
                self.w,
                self.u,
                self.M,
                id(n),
                tuple((x, pinned[x]) for x in legs if x in pinned),
            )

            def leaf(tau: dict[int, int], n: LNode = n) -> int:
                return self.node_res(n, {**tau, **pinned})

            if key in cache:
                self.res_count(math.prod(self.labdim(x) for x in scope))
            else:
                cache[key] = self.res_table(scope, leaf)
            leaves.append((scope, cache[key]))
        return self.res_sorted(*self.res_eliminate(leaves, list(dict.fromkeys(net.summed))))

    def res_sorted(
        self, leaves: list[Any], steps: list[tuple[int, list[Any], Any]], final: list[Any]
    ) -> tuple[list[Any], list[tuple[int, list[Any], Any]], list[Any]]:
        """The plan with every factor's scope ordered by elimination step, latest first and
        labels never eliminated before them, its table transposed to match."""
        when = {l: k for k, (l, _ins, _new) in enumerate(steps)}

        def key(x: int) -> tuple[int, int]:
            return (-when.get(x, len(steps)), x)

        def sort(f: Any) -> Any:
            scope, tab = f
            new = tuple(sorted(scope, key=key))
            if new == tuple(scope):
                return f
            dims = [self.labdim(x) for x in scope]
            arr = np.asarray(tab, dtype=object).reshape(dims, order="F")
            arr = arr.transpose([list(scope).index(x) for x in new])
            return new, [int(v) for v in arr.reshape(-1, order="F")]

        memo: dict[int, Any] = {}

        def once(f: Any) -> Any:
            if id(f) not in memo:
                memo[id(f)] = (f, sort(f))
            return memo[id(f)][1]

        untrim = self.__dict__.setdefault("_untrim", {})
        for _l, _ins, new in steps:
            if id(new) in untrim:
                t, full = untrim[id(new)]
                untrim[id(t)] = (t, sort(full))
        return (
            [once(f) for f in leaves],
            [(l, [once(f) for f in ins], once(new)) for l, ins, new in steps],
            [once(f) for f in final],
        )

    def res_eliminate(
        self, leaves: list[Any], labels: Sequence[int]
    ) -> tuple[list[Any], list[tuple[int, list[Any], Any]], list[Any]]:
        """The elimination of ``labels`` from the residue factors ``leaves``, a mirror of
        `elimR` and `elimStepR`, each next label the one whose new table has the fewest nonzero
        entries, else, when that order exceeds the residue entry limits, the one whose new
        table is smallest; each step its label, the factors it sums and its new factor (the
        factor list after it: the one before it without the summed factors, then the new one);
        a constant new factor is kept with no scope, its full form in `_untrim`; in
        :attr:`order` when that lists the same labels."""
        if self.order is not None and sorted(self.order) == sorted(labels):
            return self._eliminate_in(leaves, self.order)
        start = self.__dict__.get("_res_entries", 0)
        try:
            return self._res_eliminate(leaves, labels, False)
        except NetUnsupported:
            self.__dict__["_res_entries"] = start
            return self._res_eliminate(leaves, labels, True)

    def _eliminate_in(
        self, leaves: list[Any], order: Sequence[int]
    ) -> tuple[list[Any], list[tuple[int, list[Any], Any]], list[Any]]:
        """`res_eliminate` with the labels summed in ``order``, no table kept in a memo."""
        facs, steps = list(leaves), []
        for l in order:
            ins = [f for f in facs if l in f[0]]
            scope = tuple(dict.fromkeys(x for f in ins for x in f[0] if x != l))
            dims = [self.labdim(x) for x in scope]
            self.res_count(math.prod(dims))
            table = self._res_sum(scope, l, ins, dims)
            self.__dict__.pop("_rarr", None)
            new = (scope, table) if len(set(table)) > 1 else ((), table[:1])
            facs = [*(f for f in facs if l not in f[0]), new]
            steps.append((l, ins, new))
        return leaves, steps, facs

    def _res_eliminate(
        self, leaves: list[Any], labels: Sequence[int], by_size: bool
    ) -> tuple[list[Any], list[tuple[int, list[Any], Any]], list[Any]]:
        """`res_eliminate` in one order: fewest nonzero entries, or smallest table when
        ``by_size``."""
        facd: dict[int, Any] = dict(enumerate(leaves))
        nid = len(facd)
        idx: dict[int, set[int]] = {}
        for i, f in facd.items():
            for x in f[0]:
                idx.setdefault(x, set()).add(i)

        trial: dict[int, tuple[tuple[int, ...], list[int]] | None] = {}

        def table(l: int) -> tuple[tuple[int, ...], list[int]] | None:
            if l not in trial:
                hit = idx.get(l, set())
                ins = [f for i, f in facd.items() if i in hit]
                scope = tuple(dict.fromkeys(x for f in ins for x in f[0] if x != l))
                big = math.prod(self.labdim(x) for x in scope) > self.MAX_TABLE
                trial[l] = None if big else (scope, self.res_sum(scope, l, ins, count=False))
            return trial[l]

        def cost(l: int) -> tuple[int, int]:
            if by_size:
                hit = idx.get(l, set())
                scope = dict.fromkeys(x for i in hit for x in facd[i][0] if x != l)
                return (0, math.prod(self.labdim(x) for x in scope))
            t = table(l)
            return (1, 0) if t is None else (0, len(t[1]) - t[1].count(0))

        steps = []
        untrim: dict[int, tuple[Any, Any]] = self.__dict__.setdefault("_untrim", {})
        left: list[int] = list(labels)
        costs = {x: cost(x) for x in left}
        while left:
            l = min(left, key=lambda x: (costs[x], x))
            left.remove(l)
            t = trial.pop(l, None)
            hit = idx.pop(l, set())
            ins = [f for i, f in facd.items() if i in hit]
            scope = tuple(dict.fromkeys(x for f in ins for x in f[0] if x != l))
            if t is None:
                new = (scope, self.res_sum(scope, l, ins))
            else:
                self.res_count(math.prod(self.labdim(x) for x in scope))
                new = t
            if scope and len(set(new[1])) == 1:
                full, new = new, ((), new[1][:1])
                untrim[id(new)] = (new, full)
            for i in hit:
                for x in facd.pop(i)[0]:
                    if x != l:
                        idx[x].discard(i)
            facd[nid] = new
            for x in new[0]:
                idx.setdefault(x, set()).add(nid)
            nid += 1
            for x in scope:
                trial.pop(x, None)
                if x in costs:
                    costs[x] = cost(x)
            steps.append((l, ins, new))
        facs = list(facd.values())
        return leaves, steps, facs

    def env_at(self) -> str:
        """The environment term the statement's instance has at the point."""
        out = self.out
        if out.family:
            text = out.env_text(out.ks_vals)
        else:
            text = out.env
        return self.instantiate(text)

    def instantiate(self, text: str) -> str:
        for raw, (n, ty) in self.out.sym.params.items():
            if raw == "k_lean_index":
                continue
            text = re.sub(rf"(?<![\w.']){re.escape(n)}(?![\w'])", self.value_text(raw, ty), text)
        return text

    def value_text(self, raw: str, ty: str) -> str:
        if raw not in self.point:
            raise NetUnsupported(f"the counterexample gives no value for {raw}")
        v = sp.Rational(self.point[raw])
        if ty == "ℕ":
            if v.q != 1 or v < 0:
                raise NetUnsupported(f"{raw} = {v} is not a natural number")
            return str(int(v))
        if v.q == 1:
            return f"({int(v.p)} : {ty})"
        return f"(({int(v.p)} : {ty}) / {int(v.q)})"

    def statement(self) -> str:
        """The refuted claim, prepared after the family's binders."""
        out = self.out
        if out.family:
            out.sp_binders, out.sp_args = out.binders, out.args
            out.sp_hyps, out.sp_hyp_args = out.hyps, out.hyp_args
            bare = [n for _, n in out.free_mults()]
            out.ks_vals = list(out.mult_names)
            out.ks_syms = list(out.mult_exprs)
            out.binders = _join(out.binders, *(f"({n} : ℕ)" for n in bare))
            out.args = _join(out.args, *bare)
            out.range_mults()
            out.env = out.env_text(out.ks_vals)
        stmt = out.statement(self.scalar_text(self.s0), self.a, self.scalar_text(self.s1), self.b)
        binders = _join(out.binders, out.hyps)
        return f"¬ ∀ {binders}, {stmt}" if binders else f"¬ {stmt}"

    def scalar_text(self, model: sp.Expr) -> str:
        """A diagram scalar as Lean."""
        return self.out.text(model)

    def arity_source(self, name: str) -> str:
        """The refutation of diagrams whose boundaries have different sizes."""
        head = self.loosely(self.statement())
        self.take_opaques()
        args = self.zero_args()
        apply = f"(h {args})" if args else "h"
        intro = " ".join([*self.loose, "h"])
        theorem = (
            "set_option maxHeartbeats 0 in\n"
            "/-- The diagrams are not equal: their boundaries differ in size. -/\n"
            f"theorem {name} :\n    {head} := by\n"
            f"  intro {intro}\n  exact refute_bnd (by decide) {apply}"
        )
        self.out.decls.append(theorem)
        self.arity_diagrams(name)
        return self.out.source(lead="  refutation: the boundaries differ in size")

    def loosely(self, head: str) -> str:
        """``head`` for every value of each scalar without an exact Lean form."""
        return f"∀ {' '.join(self.loose)} : ℂ, {head}" if self.loose else head

    def take_opaques(self) -> list[str]:
        """The Lean names of the opaque scalars, taken out of the export's parameters."""
        sym = self.out.sym
        found = [s for s, _ in self.out.sc.opaques.values()]
        names = [sym.name(s, "ℂ") for s in found]
        for s in found:
            sym.params.pop(str(s), None)
        return names

    def interface_source(self, name: str, theorem: str, lead: str) -> str:
        """``theorem`` then ``name_diagrams``: ``¬ DEqual`` over the engine's diagrams at the point,
        from their boundary dimension values (``not_DEqual_of_dims``), for every value of each
        scalar without an exact Lean form."""
        out = self.out
        if self.a.source is None:
            raise NetUnsupported("an interface refutation of a boxed diagram")
        la = self.bare_literal(self.a.source, "DI0")
        lb = self.bare_literal(self.b_diagram, "DI1")
        binders = _join(out.binders, out.hyps)
        stmt = (
            f"DEqual {out.env} {_paren(self.scalar_text(self.s0))} {la} "
            f"{_paren(self.scalar_text(self.s1))} {lb}"
        )
        head = f"¬ ∀ {binders}, {stmt}" if binders else f"¬ {stmt}"
        self.take_opaques()
        args = self.point_args()
        apply = f"(h {args})" if args else "h"
        if self.loose:
            if any(re.search(rf"\b{re.escape(n)}\b", d) for n in self.loose for d in out.decls):
                raise NetUnsupported("a table entry has no exact Lean form")
            head = self.loosely(head)
        intro = " ".join([*self.loose, "h"])
        out.decls.append(theorem)
        out.decls.append(
            "/-- The diagrams' boundary dimension values differ at the point. -/\n"
            f"theorem {name}_diagrams :\n    {head} := by\n"
            f"  intro {intro}\n  exact not_DEqual_of_dims (by decide +kernel) {apply}"
        )
        return out.source(lead=lead)

    def bare_literal(self, d: Diagram, dname: str) -> str:
        """``d`` as the Lean ``Diagram`` ``dname``: each node's kind, dimension and phase indices
        those of its network node, each leg's dimension index its dimension's."""
        out = self.out

        def alloc(dim: object, chain: object) -> int:
            return out.label(out.dim_for(dim, chain))  # type: ignore[arg-type]

        net, _order, _port = out.translate(d, None, alloc, register=False)

        def port(ref: PortRef) -> str:
            side = "true" if ref.direction is Direction.OUTPUT else "false"
            return f"⟨{int(ref.node_id)}, {side}, {ref.index}⟩"

        nodes = []
        for nid, n in zip(sorted(d.nodes), net.nodes, strict=True):
            node = d.nodes[nid]
            outs = [out.raw_index(p.dim) for p in node.outputs]
            ins = [out.raw_index(p.dim) for p in node.inputs]
            legs = [*node.outputs, *node.inputs]
            ndim = n.dim
            if legs and n.dim == out.dim(legs[0].dim) and n.kind not in ("B", "S"):
                ndim = out.raw_index(legs[0].dim)
            nodes.append(f"⟨{int(nid)}, {_klean(n.kind)}, {ndim}, {n.ph}, {outs}, {ins}⟩")
        wires = [f"({port(w.a)}, {port(w.b)})" for w in sorted(d.wires, key=lambda w: w.sort_key())]
        out.decls += _diagram_def(
            f"{out.describe(d)}, as the engine's diagram.",
            dname,
            nodes,
            wires,
            list(map(port, d.boundary_outputs)),
            list(map(port, d.boundary_inputs)),
        )
        return out.dim_ids(dname)

    def point_args(self) -> str:
        """Arguments instantiating every binder at the point."""
        params = self.out.param_items()
        if any(b for b in self.out.mult_bare):
            raise NetUnsupported("an interface refutation of a family")
        args = [self.value_text(raw, ty) for raw, _n, ty in params]
        args += self.positive_args(params)
        return " ".join(args)

    def arity_diagrams(self, name: str) -> None:
        """``¬ DEqual`` over the engine's diagrams from the lengths of their boundary dimension
        lists."""
        out = self.out
        assert self.a.source is not None
        saved, out.nb = out.nb, None
        try:
            b = out.labelled(self.b_diagram)
        finally:
            out.nb = saved
        la = out.diagram_literal(self.a.source, self.a.net, self.a.name, bridge=False)
        lb = out.diagram_literal(self.b_diagram, b.net, b.name, bridge=False)
        if la is None or lb is None:
            if self.loose:
                raise NetUnsupported("a diagram scalar has no exact Lean form")
            return
        binders = _join(out.binders, out.hyps)
        stmt = (
            f"DEqual {out.env} {_paren(self.scalar_text(self.s0))} {la[0]} "
            f"{_paren(self.scalar_text(self.s1))} {lb[0]}"
        )
        head = self.loosely(f"∀ {binders}, ¬ {stmt}" if binders else f"¬ {stmt}")
        self.take_opaques()
        intro = f"intro {_join(*self.loose, out.args if binders else '', out.hyp_args)} h"
        out.decls.append(
            "/-- The diagrams' boundary dimension lists differ in length. -/\n"
            f"theorem {name}_diagrams :\n    {head} := by\n"
            f"  {intro}\n  exact absurd (congrArg List.length h.1) (by decide +kernel)"
        )

    def zero_args(self) -> str:
        """Arguments instantiating every binder at the first of the values 1, 2, ... (0, 1, ...
        for one that is no natural number) where every scalar is defined."""
        if self.out.where_mults:
            raise NetUnsupported("an interface refutation with a scalar undefined at some copies")
        params = self.out.param_items()
        bare = self.out.free_mults()
        for shift in range(ZERO_TRIES):
            for spread in (0, 1):
                values = {
                    raw: shift + i * spread + (ty == "ℕ") for i, (raw, _, ty) in enumerate(params)
                }
                if all(c.holds(values) for c in self.out.where):
                    break
            else:
                continue
            break
        else:
            raise NetUnsupported("no small values at which every scalar is defined")
        args = [
            str(values[raw]) if ty == "ℕ" else f"({values[raw]} : {ty})" for raw, _, ty in params
        ]
        args += ["0"] * len(bare)
        args += self.positive_args(params)
        return " ".join(args)

    def phase_proof(self, ph: int, j: int, unfold: str) -> str:
        t = self.phase(ph, j)
        p = self.P(ph, j)[0]
        z = (t * self.M - p) / self.M
        top = self.exponent_bound(self.phase_model(ph, j))
        opt = f"set_option exponentiation.threshold {top} in " if top > EXP_THRESHOLD else ""
        return f"ex_atoms {self.M} {p} ({int(z)}) [] [] (by norm_num) (by {opt}norm_num [{unfold}])"

    def exponent_bound(self, e: sp.Expr) -> int:
        """The largest integer exponent of ``e`` at the point."""
        top = 0
        for a in sp.preorder_traversal(e):
            if a.is_Pow:
                v = self.val(a.exp)
                if v.is_Integer:
                    top = max(top, abs(int(v)))
        return top

    def point_note(self) -> str:
        return ", ".join(f"{k} = {v}" for k, v in sorted(self.point.items())) or "no parameters"


def _rational(e: sp.Expr) -> sp.Rational | None:
    """``e`` as a rational number when its atoms are square roots, inverses and numerals
    whose value is rational."""
    e = sp.sympify(e)
    if any(isinstance(a, (Om, Ex)) or a == II for a in sp.preorder_traversal(e)):
        return None
    v = e.replace(lambda a: isinstance(a, Rt), lambda a: sp.sqrt(a.args[0]))
    v = v.replace(lambda a: isinstance(a, Inv), lambda a: 1 / a.args[0])
    v = v.replace(lambda a: isinstance(a, NC), lambda a: a.args[0])
    v = sp.simplify(v)
    return sp.Rational(v) if v.is_Rational else None


def _root_split(e: sp.Expr, x: int) -> tuple[sp.Expr, sp.Expr]:
    """``(A, B)`` free of ``√x`` with ``e = A + B √x``: ``√x`` read as ``R``, ``(√x)⁻¹`` as
    ``R / x``, and ``R^k`` as ``x^(k div 2) R^(k mod 2)``."""
    r = sp.Dummy("root_lean")
    body = sp.expand(sp.sympify(e).xreplace({Inv(Rt(x)): r / x}).xreplace({Rt(x): r}))
    a, b = sp.Integer(0), sp.Integer(0)
    for term in sp.Add.make_args(body):
        coeff, dep = term.as_independent(r, as_Add=False)
        k = 0 if dep == 1 else int(dep.as_base_exp()[1])
        if dep != 1 and dep.as_base_exp()[0] != r:
            raise NetUnsupported(f"{e} is not a polynomial in √{x}")
        part = coeff * sp.Integer(x) ** (k // 2)
        if k % 2:
            b += part
        else:
            a += part
    return sp.expand(a), sp.expand(b)


def _radicands(r: _Refuter) -> list[int]:
    """The radicands ``x > 1`` of the square roots in ``r``'s coefficient entries, largest
    first."""
    found: set[int] = set()
    for ph, j in getattr(r, "ckeys", []):
        with contextlib.suppress(NetUnsupported, ScalarUnsupported):
            for a in sp.preorder_traversal(r.coef_at(ph, j)):
                if isinstance(a, Rt) and _int(a.args[0]) > 1:
                    found.add(_int(a.args[0]))
    return sorted(found, reverse=True)


def _rooted(
    left: Diagram,
    right: Diagram,
    point: Mapping[str, object],
    describe: Callable[[Diagram], str] | None,
    name: str,
    base: _Refuter,
) -> str | None:
    """The residue refutation with each radicand of ``base``'s coefficients in turn as the
    adjoined root (:attr:`_Refuter.root`), importing `ArchytasZX.RefuteRoot`; None when none
    works."""
    from archytaszx.semantics.refute_check import RecheckFailed, checked_residue

    for x in _radicands(base):
        r = _Refuter(left, right, point, describe)
        r.hint, r.root = base.hint, x
        try:
            src = checked_residue(r.run(name), left, right, point, describe, r)
        except (ScalarUnsupported, NetUnsupported) as exc:
            if isinstance(exc, RecheckFailed):
                raise
            continue
        return refutation_imports(src).replace(
            "\nimport ArchytasZX.GaussSign\n", "\nimport ArchytasZX.GaussSign\n" + ROOT_IMPORT, 1
        )
    return None


def _unit_free(e: sp.Expr) -> sp.Expr:
    """``e`` without its factors that are powers of a root of unity."""
    return sp.Mul(*(f for f in sp.Mul.make_args(e) if not isinstance(f.as_base_exp()[0], Om)))


def _root_factor(es: Sequence[sp.Expr]) -> sp.Expr:
    """``√x`` for the squarefree ``x`` with ``√x · e`` rational times a root of unity for every
    ``e`` of ``es``, or 1 when there is none."""
    x = 1
    es = [_unit_free(e) for e in es]
    for e in es:
        if _rational(e) is not None:
            continue
        sq = _rational(e * e)
        if sq is None or sq <= 0:
            return sp.Integer(1)
        _, x = _square_split(int(sq.p * sq.q))
        break
    if x == 1:
        return sp.Integer(1)
    r = Rt(x)
    return r if all(_rational(r * e) is not None for e in es) else sp.Integer(1)


def _gauss_root(r: sp.Expr) -> bool:
    """Whether ``r`` is ``√x`` with a prime factor of ``x`` above 3."""
    return isinstance(r, Rt) and any(q > 3 for q in sp.primefactors(_int(r.args[0])))


def prime_text(p: int, least: int = LUCAS_MIN) -> str:
    """`Nat.Prime p`: by `norm_num`, or from ``least`` on by `prime_lucas` (by `prime_lucasB` at
    the bit length of `p` when `p` is at least `2 ^ 64`) with a primitive root and the
    factorisation of `p - 1`."""
    if p < least:
        return "by norm_num"
    g = int(sp.primitive_root(p))
    head = f"prime_lucas {p} {g}" if p < 1 << 64 else f"prime_lucasB {p.bit_length()} {p} {g}"
    return (
        f"{head} (by norm_num) (by norm_num) {_fac_list(p - 1)} (by norm_num) (by norm_num) {K} {K}"
    )


def _fac_list(m: int) -> str:
    """The prime factorisation of ``m`` as a Lean list of pairs."""
    return "[" + ", ".join(f"({q}, {e})" for q, e in sorted(sp.factorint(m).items())) + "]"


def _kw(sq: Sequence[tuple[int, int, int, int]]) -> sp.Expr:
    """The value of `KW` from its `sqLW` list."""
    return sp.Mul(*(Inv(Rt(d)) ** c * sp.Rational(1, q) ** k for d, c, q, k in sq))


def _kw_nf(sq: Sequence[tuple[int, int, int, int]]) -> tuple[list[int], int]:
    """Mirror of `kwNF`: the unpaired roots and the denominator of a `sqLW` list."""
    o: list[int] = []
    den = 1
    for d, c, q, k in sq:
        den = den * d ** (c // 2) * q**k
        if c % 2 and d in o:
            o.remove(d)
            den *= d
        elif c % 2:
            o.insert(0, d)
    return o, den


def _kw_val(nf: tuple[list[int], int]) -> sp.Expr:
    """The value of `rtInv o * D⁻¹` for ``nf = (o, D)``."""
    return sp.Mul(*(Inv(Rt(d)) for d in nf[0])) * sp.Rational(1, nf[1])


def _coeff_terms(f: sp.Poly, scale: int) -> list[tuple[int, int]]:
    """The nonzero coefficients of scale f as integers with their powers, lowest first."""
    return sorted((int(e), int(sp.Rational(c) * scale)) for (e,), c in f.terms() if c)


def _dense(terms: Sequence[tuple[int, int]]) -> list[int]:
    """The coefficient vector of ``terms``, constant first."""
    out = [0] * (terms[-1][0] + 1) if terms else []
    for e, c in terms:
        out[e] = c
    return out


def _terms_text(terms: Sequence[tuple[int, int]]) -> str:
    """``terms`` as a Lean formal sum without atoms."""
    return "([" + ", ".join(f"({c}, {e}, [])" for e, c in terms) + "] : Terms)"


def _coeff_list(f: sp.Poly, scale: int) -> list[int]:
    """The coefficients of scale f, constant first, as integers."""
    return _dense(_coeff_terms(f, scale))


def _primes(m: int) -> Iterator[tuple[int, int]]:
    """Primes p = 1 mod m above RES_PRIME_FLOOR, each with an element of order m."""
    t = RES_PRIME_FLOOR // m + 1
    while True:
        p = m * t + 1
        t += 1
        if not sp.isprime(p):
            continue
        g = sp.primitive_root(p)
        yield p, pow(int(g), (p - 1) // m, p)


def _odometer(sizes: Sequence[int]) -> Iterator[tuple[int, ...]]:
    """Every index tuple below ``sizes`` in :func:`itertools.product` order, without
    materialising any axis."""
    if any(size <= 0 for size in sizes):
        return
    current = [0] * len(sizes)
    while True:
        yield tuple(current)
        position = len(sizes) - 1
        while position >= 0:
            current[position] += 1
            if current[position] < sizes[position]:
                break
            current[position] = 0
            position -= 1
        if position < 0:
            return


def _add(v: Vec, key: Key, c: int, m: int) -> None:
    key = (_ktrim(key[0]), key[1] % m)
    n = v.get(key, 0) + c
    if n:
        v[key] = n
    else:
        v.pop(key, None)


def _mul(a: Vec, b: Vec, m: int) -> Vec:
    out: Vec = {}
    for (ka, ea), ca in a.items():
        for (kb, eb), cb in b.items():
            _add(out, (_kadd(ka, kb), ea + eb), ca * cb, m)
    return out


def _const(c: int) -> Vec:
    return {((), 0): c} if c else {}


def _kadd(a: Sequence[int], b: Sequence[int]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n))


def _ktrim(k: Sequence[int]) -> tuple[int, ...]:
    k = list(k)
    while k and k[-1] == 0:
        k.pop()
    return tuple(k)


def _int(e: object) -> int:
    v = sp.sympify(e)
    if not v.is_Integer:
        raise NetUnsupported(f"{e} is not an integer at the counterexample")
    return int(v)


def _square_split(x: int) -> tuple[int, int]:
    """``(k, s)`` with ``x = k² s`` and ``s`` squarefree."""
    if x == 0:
        return 0, 1
    k, s = 1, 1
    for p, e in sp.factorint(x).items():
        k *= p ** (e // 2)
        s *= p ** (e % 2)
    return k, s


def _unsupported(a: sp.Expr) -> int:
    raise NetUnsupported(f"{a} at the counterexample")


def _list_pairs(ps: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"


def _blocks(ps: Sequence[tuple[int, int]]) -> list[tuple[int, int]] | None:
    """Blocks ``(i, d)`` whose `kgen` is ``ps``, or None."""
    bl: list[tuple[int, int]] = []
    for a, b in ps:
        if bl and bl[-1][0] == a and bl[-1][1] == b:
            bl[-1] = (a, b + 1)
        elif b == 0:
            bl.append((a, 1))
        else:
            return None
    return bl


def _terms(v: Vec) -> str:
    """A vector as the formal sum `compact` gives: groups by monomial, exponents ascending."""
    by: dict[tuple[int, ...], dict[int, int]] = {}
    for (ks, e), c in v.items():
        if c:
            by.setdefault(ks, {})[e] = c
    items = [f"({c}, {e}, {_ints(list(k))})" for k in sorted(by) for e, c in sorted(by[k].items())]
    return "[" + ", ".join(items) + "]" if items else "([] : Terms)"


def _fac(f: Any, dim: Callable[[int], int]) -> str:
    """A factor as a Lean `Fac`: its flat table, first label least significant, nested one
    level per label with the first label outermost."""
    scope, tab = f

    def nest(rest: Sequence[int], base: int, stride: int) -> str:
        if not rest:
            return f"FT.leaf {_paren(_terms(tab[base]) if base < len(tab) else '([] : Terms)')}"
        d = dim(rest[0])
        kids = ", ".join(nest(rest[1:], base + v * stride, stride * d) for v in range(d))
        return f"FT.node [{kids}]"

    return f"⟨{_ints_nat(list(scope))}, {nest(list(scope), 0, 1)}⟩"


def _rfac(
    f: Any,
    dim: Callable[[int], int],
    packed: bool = False,
    share: Callable[[str], str] | None = None,
) -> str:
    """A residue factor as a Lean `RFac`, nested as `_fac` nests; `packed` writes a subtable of
    equal entries as one leaf; `share` maps the text of each proper `RT.node` subtree to the
    text written in its place."""
    scope, tab = f

    def nest(rest: Sequence[int], base: int, stride: int) -> tuple[str, int | None]:
        if not rest:
            return f"RT.leaf {tab[base]}", tab[base]
        d = dim(rest[0])
        kids = [nest(rest[1:], base + v * stride, stride * d) for v in range(d)]
        vals = {k[1] for k in kids}
        if packed and len(vals) == 1 and None not in vals:
            return kids[0]
        text = "RT.node [" + ", ".join(k[0] for k in kids) + "]"
        if share is not None and len(rest) < len(scope):
            text = share(text)
        return text, None

    return f"⟨{_ints_nat(list(scope))}, {nest(list(scope), 0, 1)[0]}⟩"


def _sparse_tree(f: Any, dim: Callable[[int], int]) -> bool:
    """Whether the tree `_rfac` packs has fewer than `RT_PACK_MIN` leaves and at most one per
    `SPARSE_TREE` entries."""
    scope, tab = f
    level: list[Any] = list(tab)
    leaves = [1] * len(level)
    for x in reversed(scope):
        d = dim(x)
        m = len(level) // d
        up: list[Any] = []
        sums: list[int] = []
        for i in range(m):
            v = level[i]
            if v is not None and all(level[i + k * m] == v for k in range(1, d)):
                up.append(v)
                sums.append(1)
            else:
                up.append(None)
                sums.append(sum(leaves[i + k * m] for k in range(d)))
        level, leaves = up, sums
    return leaves[0] < RT_PACK_MIN and leaves[0] * SPARSE_TREE <= len(tab)


def _share_rows(
    tag: str, out: list[str], shared: Sequence[int], counts: Mapping[str, Sequence[int]]
) -> list[str]:
    """``out`` with the subtree marks of the lines ``shared`` resolved: a subtree met at least
    twice as `{tag}R{k}`, defined before the first of those lines, any other written inline;
    every `def` of ``out`` a `noncomputable def`."""
    if not shared:
        return out
    texts = {i: t for t, (i, _c) in counts.items()}
    many = {i for t, (i, c) in counts.items() if c >= 2}
    names = {i: f"{tag}R{k}" for k, i in enumerate(sorted(many))}
    mark = re.compile("\x00([0-9]+)\x01")

    def put(m: re.Match[str]) -> str:
        i = int(m.group(1))
        return names[i] if i in names else mark.sub(put, texts[i])

    for j in shared:
        out[j] = mark.sub(put, out[j])
    out = [re.sub(r"(?m)^def ", "noncomputable def ", d) for d in out]
    defs = [f"noncomputable def {names[i]} : RT := {mark.sub(put, texts[i])}" for i in sorted(many)]
    return out[: shared[0]] + defs + out[shared[0] :]


def _rows_eq(a: str, b: str, n: int) -> list[str]:
    """The theorem `{a}E : a = b` by `RFac.ext_rows`, its `n` rows decided `ROW_CHUNK` at a
    time in theorems `{a}R{j}`."""
    cuts = list(range(0, n, ROW_CHUNK))
    out = [
        f"set_option maxHeartbeats 0 in\ntheorem {a}R{j} : RT.rowsEq {a}.table {b}.table {c} "
        f"{min(ROW_CHUNK, n - c)} = true := by decide +kernel"
        for j, c in enumerate(cuts)
    ]
    proof = f"{a}R{len(cuts) - 1}"
    for j in range(len(cuts) - 2, -1, -1):
        c = cuts[j]
        proof = f"(RT.rowsEq_add _ _ {c} {ROW_CHUNK} {n - c - ROW_CHUNK} {a}R{j}\n    {proof})"
    out.append(
        f"set_option maxHeartbeats 0 in\ntheorem {a}E : {a} = {b} :=\n  RFac.ext_rows _ _ {n} rfl "
        f"(by decide +kernel) (by decide +kernel)\n    {proof}"
    )
    return out


def _rfac_unpk(f: Any, dim: Callable[[int], int], p: int) -> str:
    """A residue factor as a Lean `RFac` whose table is `RT.unpk` of its entries packed in one
    number, `b` bits each, the entry at label values `v` at position
    `sum v[i] * prod(dims[i+1:])`."""
    scope, tab = f
    dims = [dim(x) for x in scope]
    b = max(1, (p - 1).bit_length())
    pos = [0]
    for i in range(len(dims)):
        inner = math.prod(dims[i + 1 :])
        pos = [q + v * inner for v in range(dims[i]) for q in pos]
    vals = [0] * len(pos)
    for t, q in enumerate(pos):
        vals[q] = tab[t]
    n = int("".join(f"{v:0{b}b}" for v in reversed(vals)) or "0", 2)
    return f"⟨{_ints_nat(list(scope))}, RT.unpk {b} {_ints_nat(dims)} {_nat_chunks(n)}⟩"


def _nat_chunks(n: int) -> str:
    """A natural number as `natChunks UNPK_CHUNK_BITS` of its chunks, lowest first."""
    mask = (1 << UNPK_CHUNK_BITS) - 1
    chunks = []
    while n:
        chunks.append(f"0x{n & mask:x}")
        n >>= UNPK_CHUNK_BITS
    return f"(natChunks {UNPK_CHUNK_BITS} [{', '.join(chunks)}])"


def _ptree(f: Any, dim: Callable[[int], int]) -> Any:
    """A residue factor's table as `_rfac` packs it: ``(v,)`` a leaf, ``("N", kids)`` a
    level."""
    scope, tab = f

    def nest(rest: Sequence[int], base: int, stride: int) -> Any:
        if not rest:
            return (tab[base],)
        d = dim(rest[0])
        kids = [nest(rest[1:], base + v * stride, stride * d) for v in range(d)]
        if all(len(k) == 1 for k in kids) and len({k[0] for k in kids}) == 1:
            return kids[0]
        return ("N", kids)

    return nest(list(scope), 0, 1)


def _anon(parts: str) -> str:
    """The proof of a list predicate ending in `True` from its comma-separated parts."""
    return f"⟨{parts}, trivial⟩" if parts else "trivial"


def _nat_lit(v: int) -> str:
    """A natural number as a Lean literal: decimal up to 12000 bits, else hexadecimal."""
    return str(v) if v.bit_length() <= 12000 else f"0x{v:x}"


def _lin_coef(e: Any, l: int) -> int | None:
    """Mirror of `LX.ulin`."""
    h = e[0]
    if h == "v":
        return 1 if e[1] == l else 0
    if h == "c":
        return 0
    if h == "add":
        a, b = _lin_coef(e[1], l), _lin_coef(e[2], l)
        return None if a is None or b is None else a + b
    if h == "mul":
        a = _lin_coef(e[2], l)
        return None if a is None else e[1] * a
    return None


def _ints_nat(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]" if xs else "([] : List ℕ)"


def _groups_text(g: Mapping[tuple[int, ...], Sequence[int]]) -> str:
    """Groups as the Lean literal `evalG` gives."""
    if not g:
        return "([] : Grp)"
    return "[" + ", ".join(f"({_ints(list(k))}, {_ints(list(v))})" for k, v in g.items()) + "]"


def _groups(c: Sequence[int]) -> str:
    """A vector as the groups `evalG` gives without atoms."""
    return f"[([], {_ints(c)})]" if any(c) else "([] : Grp)"


def _ints(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]" if xs else "([] : List ℤ)"


__all__ = ["export_interface_refutation", "export_refutation"]
