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

"""Lean 4 refutations of two concrete qubit diagrams through their reduced path sums.

:func:`export_sum_refutation` proves each network's entry at one boundary value from its path
sum: the pin steps or rounds of :mod:`archytaszx.semantics.lean_pathsum`, the boundary digits
replaced by their values (``fix_sound`` in ArchytasZX/PathSumRefute.lean), the reduction steps,
then the terms left counted as a formal sum of roots of unity (``side_tally``). ``refute_res``
compares the two scaled entries modulo a prime. The two sums need no common canonical form.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import (
    Cyclo,
    PathSum,
    PathSumError,
    PhasePoly,
    _cyclo_inverse,
    _sqrt_integer,
    f2_sum,
    reduce,
    with_sqrt2,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import lean_pathsum as lp
from archytaszx.semantics.lean_literals import table_defs
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_scalar import Inv, Om, Rt, ScalarUnsupported
from archytaszx.semantics.lean_scaled import guarded
from archytaszx.semantics.lean_sumorder import (
    own_orders,
    row_goal,
    row_text,
    row_value,
    sparse_prime,
    sparse_rows,
)
from archytaszx.semantics.pathsum_diagram import from_diagram

SUM_LINE = "  refutation through both path sums at the boundary value "
"""The header line of an :func:`export_sum_refutation`, before the value of each leg."""
LEFT_BITS = 10
"""Most path variables a reduced side may still sum."""
SUM_ORDER = 1024
"""Largest order of the root of unity whose powers are all written; above it only those with a
coefficient (:mod:`~archytaszx.semantics.lean_sumorder`)."""
PRIMES = 4
"""Most primes tried."""
HALVES = 64
"""Least power of (rt 2)⁻¹ that :func:`_key_lines` halves."""

LIST_NODES = 400
"""Fewest nodes of a pair whose node facts come from one check of each side's node list and
whose rounds from one sort."""
LABELS = {"L": 1 << 16, "R": 1 << 17}
"""The first label of each side's wires."""
K = "(by decide +kernel)"


@dataclass
class _Side:
    """One side's network with its steps after the boundary digits are replaced, the pin steps
    before, its rounds' lines, path sum and rewrites, the product of each step list's factors,
    and its counted terms at the boundary value (None as in :func:`_terms`)."""

    net: lp._NetSide
    pins: list[str]
    rounds: tuple[list[str], str, list[str]]
    pin_factor: sp.Expr
    factor: sp.Expr
    terms: list[tuple[int, int]] | None

    @property
    def scale(self) -> sp.Expr:
        """The entry over the value of :attr:`terms`."""
        net = self.net
        root = Inv(Rt(sp.Integer(2))) ** net.sqrt2_inv
        return self.factor * self.pin_factor * 2**net.summed_at_once * sp.Mul(*net.weights) * root


def _pure_sum(diagram: Diagram) -> PathSum:
    """The path sum of ``diagram`` without amplitude atoms; raises NetUnsupported."""
    raw = from_diagram(diagram, w_nodes=True, triangles=True)
    if not isinstance(raw, PathSum) or raw.amps or lp._tied(raw):
        raise NetUnsupported("a side has no qubit path sum without amplitude atoms")
    return raw


def _reduced(raw: PathSum) -> tuple[PathSum, list[str], list[int]]:
    """``raw`` reduced, the Lean steps of its trace and the path left in their order."""
    red = reduce(raw)
    if len(red.path) > LEFT_BITS and not red.is_zero:
        raise NetUnsupported(f"a side's reduced path sum keeps {len(red.path)} variables")
    cur = sorted(raw.path)
    for step in red.trace:
        cur = lp.trace_step(step, cur)[1]
    return red, lp._steps(raw, red, [], False), cur


def _witness(left: Diagram, right: Diagram, index: Sequence[int] | None) -> frozenset[int]:
    """The boundary digits that are 1 at ``index``, else at the entry
    :func:`~archytaszx.semantics.pathsum_diagram.compare_path_sums` finds."""
    from archytaszx.semantics.decide import _RESIDUAL_PATHS
    from archytaszx.semantics.pathsum_diagram import compare_path_sums, port_bits

    if index is None:
        index = compare_path_sums(left, right, _RESIDUAL_PATHS.get()).index
    bits = port_bits(left)
    if index is None or len(index) != len(bits) or bits != port_bits(right):
        raise NetUnsupported("no boundary value where the two path sums differ")
    out: set[int] = set()
    at = 0
    for v, k in zip(index, bits, strict=True):
        out |= {at + j for j in range(k) if int(v) >> j & 1}
        at += k
    return frozenset(out)


def _fixed(raw: PathSum, ones: frozenset[int]) -> PathSum:
    """Mirror of PSem.fixS: ``raw`` with its boundary digits in ``ones`` 1 and the others 0."""
    zeros, bnd = frozenset(raw.boundary) - ones, frozenset(raw.boundary)
    phase = PhasePoly()
    for mono, c in raw.phase.terms.items():
        if not mono & zeros:
            phase.add(mono - bnd, c)
    cons = [f2_sum(mono - bnd for mono in q if not mono & zeros) for q in raw.constraints]
    return PathSum((), set(raw.path), phase, raw.const, raw.sqrt2, [q for q in cons if q])


def _terms(red: PathSum, path: Sequence[int], m: int) -> list[tuple[int, int]] | None:
    """Mirror of PSem.tallyT: (count, exponent over ``m``) in Lean's order, None for a sum with
    the check ``1 = 0`` and more than :data:`LEFT_BITS` path variables."""
    from archytaszx.semantics.lean_amp import tally_at

    if len(path) > LEFT_BITS:
        return None
    phase = [(mono, int(c * m) % m) for mono, c in red.phase.terms.items()]
    return [(c, e) for c, (e, _) in tally_at(phase, red.constraints, path, (), m, frozenset())]


def _value(expr: sp.Expr) -> Cyclo:
    """The number an expression over Rt, Inv and Om stands for."""
    if expr.is_Rational:
        return Cyclo.rational(Fraction(int(expr.p), int(expr.q)))
    if expr.is_Add or expr.is_Mul:
        out = Cyclo.rational(0 if expr.is_Add else 1)
        for a in expr.args:
            out = out + _value(a) if expr.is_Add else out * _value(a)
        return out
    if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
        out, base, k = Cyclo.rational(1), _value(expr.args[0]), int(expr.args[1])
        while k:
            out, base, k = out * base if k & 1 else out, base * base, k >> 1
        return out
    if isinstance(expr, Rt) and expr.args[0].is_Integer:
        return with_sqrt2(*_sqrt_integer(int(expr.args[0])))
    if isinstance(expr, Om) and expr.args[0].is_Integer:
        return Cyclo.root(Fraction(1, int(expr.args[0])))
    if isinstance(expr, Inv):
        inverse = _cyclo_inverse(_value(expr.args[0]))
        if inverse is not None:
            return inverse
    raise NetUnsupported(f"no cyclotomic value of {expr}")


def _side(
    diagram: Diagram,
    m: int,
    ones: frozenset[int],
    phases: list[tuple[str, int]],
    coefs: dict[int, str],
    tag: str,
    large: bool,
) -> _Side:
    """The side ``tag`` of ``diagram`` over the phase modulus ``m``."""
    batch, raw = lp._batch(_pure_sum(diagram))
    red, steps, path = _reduced(_fixed(raw, ones))
    if large:
        steps = lp._joined(steps)
    net, _ = lp._net_side(diagram, m, phases, LABELS[tag], coefs, share=large)
    net.batch = batch
    rounds = lp._batched(tag, net, m, large)
    pins = [] if net.summed_at_once else net.steps
    net.steps = [".norm", *([f".perm {sorted(raw.path)}"] if raw.path else []), *steps]
    pin_factor, factor = (lp._fac_model(s, m) for s in (pins, net.steps))
    return _Side(net, pins, rounds, pin_factor, factor, _terms(red, path, m))


def _modulus(diagrams: Sequence[Diagram]) -> int:
    """A common order of the phases of the path sums and phase tables of ``diagrams``."""
    m = 8
    for d in diagrams:
        terms = _pure_sum(d).phase.terms.values()
        m = math.lcm(m, lp._table_modulus(d), *(c.denominator for c in terms))
    return m


def _vectors(values: Sequence[Cyclo], m: int) -> tuple[Fraction, list[list[int]]]:
    """The positive rational ``c`` and, for each value, the integers ``f`` with
    ``c value = Σ f_i ζ_m^i``, without a common factor."""
    rows = [value.reduced(m) for value in values]
    entries = [x for row in rows for x in row if x]
    if not entries:
        raise NetUnsupported("both sides are zero")
    low = math.lcm(*(x.denominator for x in entries))
    scale = Fraction(low, math.gcd(*(int(x * low) for x in entries)))
    out = [[int(x * scale) for x in row] for row in rows]
    for row in out:
        while row and row[-1] == 0:
            row.pop()
    return scale, out


def _key_lines(sc: Any, lhs: sp.Expr, poly: sp.Expr) -> list[str]:
    """The proof that ``lhs = poly``, a power of (rt 2)⁻¹ from :data:`HALVES` on halved."""
    return ["      " + ln for ln in lp.halved_proof(sc, lhs, poly, HALVES).splitlines()]


def _prime(
    rows: Sequence[Sequence[int]], sides: Sequence[_Side], m: int
) -> tuple[int, int, list[int]]:
    """A prime, an element of order ``m`` and both sides' residues, the scaled entries different
    modulo it; raises NetUnsupported when they agree at the first :data:`PRIMES`."""
    from archytaszx.semantics.lean_refute import _primes

    for p, w in itertools.islice(_primes(m), PRIMES):
        res = [sum(c * pow(w, e, p) for c, e in side.terms or ()) % p for side in sides]
        ends = [
            sum(c * pow(w, i, p) for i, c in enumerate(row)) * r % p
            for row, r in zip(rows, res, strict=True)
        ]
        if ends[0] != ends[1]:
            return p, w, res
    raise NetUnsupported("the two entries agree")


def export_sum_refutation(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    index: Sequence[int] | None = None,
) -> str:
    """Lean 4 source proving ``left ≠ right`` for two concrete diagrams over the dimensions 2^k,
    at the boundary value ``index`` or one found; raises NetUnsupported outside that class,
    or when a side that is not 0 keeps more than :data:`LEFT_BITS` path variables."""
    try:
        return guarded(left, right, lambda: _export(left, right, name, index))
    except (PathSumError, ScalarUnsupported) as exc:
        raise NetUnsupported(f"no path-sum refutation: {exc}") from exc


def _export(left: Diagram, right: Diagram, name: str, index: Sequence[int] | None) -> str:
    """:func:`export_sum_refutation` before its errors are renamed."""
    from archytaszx.semantics.lean_refute import _fac_list, prime_text
    from archytaszx.semantics.lean_subst import prim_head

    ones = _witness(left, right, index)
    m = _modulus((left, right))
    large = len(left.nodes) + len(right.nodes) >= LIST_NODES
    while True:
        phases: list[tuple[str, int]] = []
        coefs: dict[int, str] = {}
        side_l = _side(left, m, ones, phases, coefs, "L", large)
        side_r = _side(right, m, ones, phases, coefs, "R", large)
        values = [_value(side.net.scalar * side.scale) for side in (side_l, side_r)]
        order = math.lcm(m, *(v.n for v in values))
        if order == m:
            break
        m = order
    net_l, net_r = side_l.net, side_r.net
    ports = range(net_l.boundary)
    if net_l.boundary != net_r.boundary or any(net_l.k_of[i] != net_r.k_of[i] for i in ports):
        raise NetUnsupported("the boundary ports carry different dimensions")
    sparse = m > SUM_ORDER
    if sparse:
        scale, terms = sparse_rows(values, m)
        p, w, res = sparse_prime(terms, (side_l.terms or [], side_r.terms or []), m)
        texts, ends = [row_text(row) for row in terms], [row_value(row, m) for row in terms]
    else:
        scale, rows = _vectors(values, m)
        p, w, res = _prime(rows, (side_l, side_r), m)
        texts = [str(row) for row in rows]
        ends = [sp.Add(*(c * Om(sp.Integer(m)) ** i for i, c in enumerate(row))) for row in rows]
    sc = lp._scalars()
    lam = sp.Rational(scale.numerator, scale.denominator)
    at = {i: sum((v in ones) << j for j, v in enumerate(net_l.dig[i])) for i in ports}
    bnd, set_ones = list(range(net_l.bnd_vars)), sorted(ones)
    listed: tuple[list[str], list[int]] | None = None
    if large and net_l.rows and net_r.rows:
        listed = lp._phase_table(phases, m)
    lines = [
        "/-- The boundary assignment where the diagrams differ. -/",
        (
            f"def σ0 (l : ℕ) : ℕ := (({[(i, v) for i, v in at.items()]} : List (ℕ × ℕ)).lookup l)"
            ".getD 0"
        ),
        "",
    ]
    prime = prime_text(p)
    proof = [
        "  intro he",
        f"  have hp : Fact (Nat.Prime {p}) := ⟨{prime}⟩",
        (
            f"  have hw := {prim_head(m)} {p} {w} {m} (by norm_num) (by norm_num) {_fac_list(m)} "
            f"{K} (by norm_num) {K} {K}"
        ),
        f"  have hw1 : (({w} : ℕ) : ZMod {p}) ^ {m} = 1 := hw.pow_eq_one",
    ]
    goals = []
    for tag, side, poly, r in (("L", side_l, ends[0], res[0]), ("R", side_r, ends[1], res[1])):
        net = side.net
        table, data, rewrites = side.rounds
        summands = ", ".join(f"({c}, {e}, [])" for c, e in side.terms or ())
        const = f"({lp._weights_text(net)}(rt 2)⁻¹ ^ {net.sqrt2_inv})"
        if net.summed_at_once:
            const = f"(({2**net.summed_at_once} : ℂ) * {const})"
        pinned: list[str] = []
        first: list[str] = []
        if side.pins:
            pinned = [
                f"def stepsP{tag} : List Step := [{', '.join(side.pins)}]",
                "",
                *lp._fac_lines(f"P{tag}", side.pins, m, sc.text(side.pin_factor)),
                lp.CHAIN_OPTION,
                f"run_chain pre{tag} {m} stepsP{tag} {data} {lp.RUN_BLOCK}",
                "",
            ]
            first = [
                f"    run_sound {m} (by norm_num) stepsP{tag} {data} _ _ pre{tag}_ok, pre{tag}_eq,",
                f"    facP{tag},",
            ]
            data, const = f"pre{tag}", f"(({sc.text(side.pin_factor)}) * {const})"
        fixed = f"(fixS {bnd} {set_ones} {data})"
        start: list[str] = []
        used: list[str] = []
        fixing = f"fix_sound {m} _ {data} {K} hτ"
        if large:
            masks = f"{sum(1 << x for x in bnd)} {sum(1 << x for x in set_ones)}"
            start, fixed, used = lp._stated(f"fixed{tag}", f"(fixSB {masks} {data})")
            fixing = f"fixB_sound {m} _ {data} {masks} {K} {K} hτ"
        scale_text = f"({sc.text(side.factor)}) * {const}"
        lines += [
            *(lp._listed_lines(tag, net, m, listed[1]) if listed else lp._net_lines(tag, net, m)),
            *table,
            *pinned,
            f"def steps{tag} : List Step := [{', '.join(net.steps)}]",
            "",
            *lp._fac_lines(tag, net.steps, m, sc.text(side.factor)),
            *start,
            lp.CHAIN_OPTION,
            f"run_chain run{tag} {m} steps{tag} {fixed} {lp.RUN_BLOCK}",
            "",
            *(
                [
                    f"/-- The terms of N{tag}'s reduced path sum at `σ0`. -/",
                    f"def T{tag} : Terms := [{summands}]",
                    "",
                ]
                if side.terms is not None
                else []
            ),
            f"/-- N{tag}'s path sum reduced where the boundary is that of `σ0`. -/",
            f"theorem sum{tag} (τ : ℕ → ZMod 2)",
            f"    (hτ : ∀ x ∈ ({bnd} : List ℕ), τ x = chi {set_ones} x) :",
            f"    PSem.val {m} (joinAll (ps{tag}.map Prod.snd)).c {lp._net_data(tag)} τ =",
            f"      PSem.val {m} ({scale_text}) run{tag} τ := by",
            f"  rw [c{tag},",
            *(f"    {rw}," for rw in rewrites),
            *first,
            f"    {fixing},",
            *(f"    {rw}," for rw in used),
            (
                f"    run_sound {m} (by norm_num) steps{tag} {fixed} _ _ run{tag}_ok, run{tag}_eq, "
                f"fac{tag}]"
            ),
            "",
        ]
        checked = K
        if large:
            pairs = ", ".join(f"({i}, {v})" for i, v in at.items())
            args = f"{bnd} {set_ones} [{pairs}] {sum(1 << x for x in set_ones)}"
            lines += [
                f"theorem bnd{tag} : InRange E N{tag}.bnd σ0 ∧",
                f"    ({bnd} : List ℕ).all (fun x => decide (",
                f"      dbits own{tag} (PSem.clamp N{tag}.bnd σ0) x = chi {set_ones} x)) = true :=",
                f"  bnd_tab net{tag} σ0 {args} (fun _ => rfl) {K}",
                "",
            ]
            checked = f"bnd{tag}.2"
        proof += [
            f"  have h{tag} : InRange E N{tag}.bnd σ0 := "
            + (f"bnd{tag}.1" if large else f"inRange_of _ _ _ {K}"),
            *(
                [
                    (
                        f"  have e{tag} := side_res (T := T{tag}) "
                        f"(side_tally net{tag} (by norm_num) σ0 h{tag}"
                    ),
                    f"    _ run{tag} {bnd} {set_ones} sum{tag} {K} {checked})",
                    (
                        f"    {K} (by norm_num) hw1 (by norm_num) "
                        f"({K[1:-1]} : tmN {p} {w} {m} T{tag} = {r})"
                    ),
                ]
                if side.terms is not None
                else [
                    f"  have e{tag} := side_zero (p := {p}) (w := {w}) net{tag} σ0 h{tag}",
                    f"    _ run{tag} {bnd} {set_ones} sum{tag} {K} {checked}",
                ]
            ),
        ]
        lhs = lam * net.scalar * side.scale
        closing = ["    simp only [cvz]", "    push_cast", "    linear_combination key"]
        if sparse:
            lhs = own_orders(lhs)
            closing = row_goal((lhs, poly), m)
        goals += [
            f"  · have key : ({sc.text(lhs)} : ℂ) = {sc.text(poly)} :=",
            *_key_lines(sc, lhs, poly),
            *closing,
        ]
    s_l, s_r = sc.text(net_l.scalar), sc.text(net_r.scalar)
    body = lp.NetBody(
        lines,
        {**net_l.k_of, **net_r.k_of},
        s_l,
        s_r,
        m,
        sides=((left, net_l, LABELS["L"]), (right, net_r, LABELS["R"])),
    )
    diagrams = lp.diagram_lines(body, name, reads=large, negated=True)
    if not diagrams:
        raise NetUnsupported("a diagram has no literal")
    where = ", ".join(str(v) for v in at.values())
    lemma = f"refute_res σ0 hL {m} {p} {w} (by norm_num) (by norm_num)"
    if sparse:
        lemma = f"refute_resT σ0 hL {m} {p} {w} (by norm_num)"
    ns = "ArchytasZX.PathSumRefutation"
    source = "\n".join(
        [
            f"/-\n{SUM_LINE}({where}), ζ = om {m}, mod {p}\n-/",
            "",
            "import ArchytasZX.PathSumNetW",
            *(["import ArchytasZX.PathSumNodes", "import ArchytasZX.Lit"] if listed else []),
            *(
                ["import ArchytasZX.BridgeRead", "import ArchytasZX.PathSumPinBlocks"]
                if large
                else []
            ),
            "import ArchytasZX.PathSumRefute",
            *(["import ArchytasZX.RefuteSym"] if prime.startswith("prime_lucas") else []),
            *(["import ArchytasZX.PathSumZero"] if None in (side_l.terms, side_r.terms) else []),
            "",
            f"namespace {ns}",
            "",
            "open ArchytasZX ArchytasZX.PSem",
            "",
            *lp.NET_OPTIONS,
            "set_option Elab.async false",
            "set_option linter.all false",
            "",
            *lp.net_env(phases, body.labs, "2 ^ k", m, coefs, table=listed),
            *lines,
            "set_option maxHeartbeats 0 in",
            "/-- The two networks are not equal: they differ at `σ0`. -/",
            f"theorem {name} : ¬ Equal E ({s_l}) NL ({s_r}) NR := by",
            *proof,
            f"  refine {lemma} hw _ _ _ _ _ _",
            f"    eL eR he {sc.text(lam)} {texts[0]} {texts[1]} ?_ ?_ {K}",
            *goals,
            "",
            *diagrams,
            f"end {ns}",
            "",
        ]
    )
    return table_defs(source) if listed else source


__all__ = ["SUM_LINE", "export_sum_refutation"]
