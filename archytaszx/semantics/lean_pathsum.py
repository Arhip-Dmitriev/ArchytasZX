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

"""Lean output for a path-sum EQUAL. export_pair writes each side's reduction trace as one
rule-lemma instance per step (ArchytasZX/PathSum.lean) and the canonical forms' equality by rfl.
export_proof writes the theorem that both sides' path sums have one value at every boundary
assignment (ArchytasZX/PathSumRules.lean): each side's trace replayed as a step list checked by
``decide``, the canonical pivots as canon steps, and the constants' identity by
``linear_combination``. export_net proves ``Equal`` of the two diagrams' networks: each network's
value as its fragments' path sum (ArchytasZX/PathSumNet.lean), pin steps onto from_diagram's
variables, then export_proof's steps. None enumerates a sum.
"""

from __future__ import annotations

import itertools
import math
import re
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, NamedTuple, cast

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.pathsum import (
    ONE,
    Canon,
    Cyclo,
    F2Poly,
    ModPoly,
    PathSum,
    PathSumUnsupported,
    PhasePoly,
    QuditCanon,
    QuditPathSum,
    Step,
    canonical,
    canonical_qudit,
    reduce,
    reduce_qudit,
    sum_quarter,
)
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_scalar import EXP_THRESHOLD
from archytaszx.semantics.pathsum_diagram import from_diagram

_LEMMA = {
    "elim": "ps_elim",
    "hh_pivot": "ps_hh_pin",
    "hh_gen": "ps_hh_gen",
    "rem": "ps_rem",
    "hh_constraint": "ps_hh",
    "hh_nl": "ps_hh_nl",
    "q_elim": "q_elim",
    "q_hh_pivot": "q_hh",
    "q_hh_constraint": "q_hh",
    "q_gauss": "q_gauss",
}
"""The PathSum.lean lemma each rule's step instantiates."""


def _rat(v: Fraction) -> str:
    """A rational as a Lean term."""
    return f"({v.numerator} / {v.denominator} : ℚ)" if v.denominator != 1 else f"({v} : ℚ)"


def _f2(poly: frozenset[frozenset[int]] | None) -> str:
    """An F_2 polynomial as a list of monomials."""
    if poly is None:
        return "[]"
    return "[" + ", ".join(str(sorted(m)) for m in sorted(poly, key=lambda m: sorted(m))) + "]"


def _step_line(tag: str, k: int, step: Step, p: int | None) -> list[str]:
    """One step: its data as a comment and the instance of its rule lemma; raises
    :class:`PathSumUnsupported` for a rule with no PathSum.lean lemma."""
    if step.rule not in _LEMMA and step.rule not in ("omega", "omega_conj", "dyadic"):
        raise PathSumUnsupported(f"no PathSum.lean lemma for the {step.rule} step")
    data = f"var {step.var}"
    if step.pivot is not None:
        data += f", pivot {step.pivot}"
    if step.value is not None:
        data += f", value {_f2(step.value)}"
    if step.group:
        data += f", digits {list(step.group)}, fresh {list(step.fresh)}"
        data += ", bits [" + ", ".join(_f2(b) for b in step.values) + "]"
    if step.poly:
        data += f", poly {[(list(m), c) for m, c in step.poly]}"
    if step.rule in ("omega", "omega_conj"):
        pair = (
            ("ps_omega0", "ps_omega1")
            if step.rule == "omega"
            else (
                "ps_omega_conj0",
                "ps_omega_conj1",
            )
        )
        body = f"example := And.intro {pair[0]} {pair[1]}"
    elif step.rule == "dyadic":
        body = f"example (S : ℕ) := ps_dyadic {len(step.group)} S"
    elif step.rule.startswith("q_") and p is not None:
        args = f" {p}" + (f" {step.pivot}" if step.rule == "q_gauss" else "")
        body = f"example := @{_LEMMA[step.rule]}{args}"
    else:
        body = f"example := @{_LEMMA[step.rule]}"
    return [f"-- {tag} step {k}: [{step.rule}] {data}", body]


def _const(c: Cyclo, n: int) -> str:
    """A constant's reduced coefficients over zeta_n."""
    return "[" + ", ".join(_rat(v) for v in c.reduced(n)) + "]"


def _canon_term(canon: Canon, n: int) -> str:
    """A qubit canonical form as a PSCanon literal."""
    rows = ", ".join(f"({p}, {[list(m) for m in rest]})" for p, rest in canon.rows)
    phase = ", ".join(f"({list(m)}, {_rat(c)})" for m, c in canon.phase)
    return (
        f"{{ rows := [{rows}], phase := [{phase}], const := {_const(canon.const, n)}, n := {n} }}"
    )


def _qcanon_term(canon: QuditCanon, n: int) -> str:
    """A qudit canonical form as a QCanon literal."""

    def terms(ts: Sequence[tuple[tuple[tuple[int, int], ...], int]]) -> str:
        return "[" + ", ".join(f"({[tuple(t) for t in m]}, {c})" for m, c in ts) + "]"

    rows = ", ".join(f"({q}, {terms(rest)})" for q, rest in canon.rows)
    return (
        f"{{ rows := [{rows}], phase := {terms(canon.phase)}, "
        f"const := {_const(canon.const, n)}, n := {n}, p := {canon.p} }}"
    )


@same_boundary(PathSumUnsupported)
def export_pair(left: Diagram, right: Diagram, name: str = "pair") -> str:
    """The Lean file text for a pair whose path sums reduce to one canonical form; raises
    :class:`PathSumUnsupported` otherwise."""
    raw_l, raw_r = from_diagram(left), from_diagram(right)
    lines = [
        "import ArchytasZX.PathSum",
        "",
        "/-!",
        f"# Path-sum certificate `{name}`",
        "",
        "Left trace, canonical-form equality, right trace (reversed for R = canonical form).",
        "-/",
        "",
        f"namespace ArchytasZX.PathSumCert.{name}",
        "",
    ]
    if isinstance(raw_l, QuditPathSum) and isinstance(raw_r, QuditPathSum):
        ql, qr = reduce_qudit(raw_l), reduce_qudit(raw_r)
        qcl, qcr = canonical_qudit(ql), canonical_qudit(qr)
        if qcl is None or qcr is None or not qcl.same(qcr) or qcl.zero:
            raise PathSumUnsupported("the qudit path sums do not reduce to one canonical form")
        n = math.lcm(qcl.const.n, qcr.const.n)
        canon_l, canon_r, struct = _qcanon_term(qcl, n), _qcanon_term(qcr, n), "QCanon"
        traces, p = (ql.trace, qr.trace), raw_l.p
    elif isinstance(raw_l, PathSum) and isinstance(raw_r, PathSum):
        bl, br = reduce(raw_l), reduce(raw_r)
        cl, cr = canonical(bl), canonical(br)
        if cl is None or cr is None or not cl.same(cr) or cl.zero:
            raise PathSumUnsupported("the path sums do not reduce to one canonical form")
        n = math.lcm(cl.const.n, cr.const.n)
        canon_l, canon_r, struct = _canon_term(cl, n), _canon_term(cr, n), "PSCanon"
        traces, p = (bl.trace, br.trace), None
    else:
        raise PathSumUnsupported("the two path sums have different bases")
    for k, step in enumerate(traces[0]):
        lines += _step_line("L", k, step, p)
    lines += [
        "",
        f"def canonL : {struct} := {canon_l}",
        f"def canonR : {struct} := {canon_r}",
        "",
        "theorem canon_eq : canonL = canonR := rfl",
        "",
    ]
    for k, step in enumerate(traces[1]):
        lines += _step_line("R", k, step, p)
    lines += ["", f"end ArchytasZX.PathSumCert.{name}", ""]
    return "\n".join(lines)


def _elimination_order(
    constraints: Sequence[frozenset[frozenset[int]]], boundary: Sequence[int]
) -> list[int]:
    """The pivots of pathsum.eliminate in the order it takes them."""
    from archytaszx.algebra.pathsum import f2_substitute

    work = [c for c in constraints if c]
    order: list[int] = []
    progress = True
    while work and progress:
        progress = False
        for v in sorted(set(boundary) - set(order)):
            single = frozenset({v})
            hit = next(
                (c for c in work if single in c and not any(v in m for m in c if m != single)),
                None,
            )
            if hit is None:
                continue
            work.remove(hit)
            rest = frozenset(hit - {single})
            work = [f2_substitute(c, v, rest) for c in work]
            work = [c for c in work if c]
            order.append(v)
            progress = True
    return order


def _data_term(ps: PathSum, m: int) -> str:
    """A path sum as a PSem.Data literal, coefficients k of k / m turns."""
    phase = ", ".join(
        f"({sorted(mono)}, {int(c * m) % m})"
        for mono, c in sorted(ps.phase.terms.items(), key=lambda t: (len(t[0]), sorted(t[0])))
    )
    cons = ", ".join(
        "[" + ", ".join(str(sorted(mono)) for mono in sorted(q, key=sorted)) + "]"
        for q in ps.constraints
    )
    return f"{{ path := {sorted(ps.path)}, phase := [{phase}], cons := [{cons}], rows := [] }}"


_HEAD_STEP = {
    "elim": ".elim",
    "hh_constraint": ".hhCons",
    "omega": ".omega",
    "omega_conj": ".omegaConj",
}
"""The PathSumRules step summing out a head variable, per rule."""

_PAIR_STEP = {"hh_pivot": ".hhPivot", "hh_gen": ".hhGen", "hh_nl": ".hhNl"}
"""The PathSumRules step reading the head two variables, per rule."""


def trace_step(step: Step, cur: list[int]) -> tuple[list[str], list[int]]:
    """The PSem.Step texts replaying one trace step on the path ``cur``, and the path after."""
    y, z = step.var, step.pivot
    if step.rule in _HEAD_STEP:
        rest = [v for v in cur if v != y]
        return [f".front {y}", _HEAD_STEP[step.rule]], rest
    if step.rule == "rem":
        cur = [y, *(v for v in cur if v != y)]
        return [f".front {y}", ".rem"], cur
    if step.rule == "bsub":
        return [f".bsub {y}"], cur
    if step.rule == "pin" and step.value is not None:
        monos = ", ".join(str(m) for m in sorted(sorted(m) for m in step.value))
        return [f".front {y}", ".norm", f".pin [{monos}]"], [v for v in cur if v != y]
    if step.rule == "indicator":
        return [f".front {y}", ".indic"], [v for v in cur if v != y]
    if step.rule == "dyadic":
        rest = [v for v in cur if v not in step.group]
        poly = ", ".join(f"({[v for v, _e in m]}, {c})" for m, c in step.poly)
        bits = "[" + ", ".join(_f2(b) for b in step.values) + "]"
        return [
            *(f".front {v}" for v in reversed(step.group)),
            f".dyadicB {list(step.group)} [{poly}] {list(step.fresh)} {bits}",
        ], [*step.fresh, *rest]
    if step.rule == "dyadic_columns":
        rest = [v for v in cur if v not in step.group]
        fronts = [f".front {v}" for v in reversed(step.group)]
        return [*fronts, f".columns {list(step.group)}"], rest
    if step.rule in _PAIR_STEP and z is not None:
        rest = [v for v in cur if v not in (y, z)]
        return [f".front {z}", f".front {y}", _PAIR_STEP[step.rule]], (
            rest if step.rule == "hh_pivot" else [y, *rest]
        )
    raise PathSumUnsupported(f"the rule {step.rule} has no PathSumRules step")


def _steps(raw: PathSum, ps: PathSum, order: Sequence[int], boolean: bool) -> list[str]:
    """The PSem.Step list replaying the trace of ``ps``, reduced from ``raw``, then the canon
    steps at ``order`` (gather, bcanon and pdrop steps when ``boolean``)."""
    cur = sorted(raw.path)
    out: list[str] = []
    normal = False
    for step in ps.trace:
        texts, cur = trace_step(step, cur)
        if step.rule == "pin" and normal:
            texts.remove(".norm")
        normal = step.rule == "pin"
        out += texts
    if out[-1:] == [".indic"] and not order and ps.phase.terms:
        out.append(".norm")
    if boolean:
        return [*out, ".gather", *(f".bcanon {v}" for v in order), ".pdrop"]
    return out + [f".canon {v}" for v in order]


def _const_model(c: Cyclo, k: int) -> sp.Expr:
    """``c * sqrt(2)^k`` over the lean_scalar atoms Om and Rt."""
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    value = sum(
        (sp.Rational(v.numerator, v.denominator) * Om(c.n) ** e for e, v in sorted(c.c.items())),
        sp.Integer(0),
    )
    root = Rt(2) ** k if k >= 0 else Inv(Rt(2)) ** (-k)
    return sp.expand(value * root)


def _fac_model(steps: Sequence[str], m: int) -> sp.Expr:
    """The product of the steps' PathSumRules factors, zeta_8 written as ``Om(m)^(m / 8)``."""
    from archytaszx.semantics.lean_scalar import Om, Rt

    out = sp.Integer(1)
    for st in steps:
        if st in (".elim", ".hhCons", ".hhPivot", ".hhNl"):
            out *= 2
        elif st == ".omega":
            out *= Rt(2) * Om(m) ** (m // 8)
        elif st == ".omegaConj":
            out *= Rt(2) * Om(m) ** (7 * m // 8)
        elif st.startswith(".columns "):
            out *= 2 ** (st.count(",") + 1)
        elif st.startswith(".elims "):
            out *= 2 ** int(st.split()[2])
    return out


ELIM_BATCH = 16
"""The fewest unused path variables `.elims` drops in one step."""


def _joined(steps: Sequence[str]) -> list[str]:
    """``steps`` with the `.elim` steps of a stretch of head steps gathered into one `.elims`."""
    out: list[str] = []
    stretch: list[str] = []
    gone: list[int] = []

    def close() -> None:
        if len(gone) < ELIM_BATCH:
            for y in gone:
                stretch.extend((f".front {y}", ".elim"))
        else:
            mask = sum(1 << (2 * y if y < 1 << 20 else 2 * (y - (1 << 20)) + 1) for y in gone)
            stretch.append(f".elims {hex(mask)} {len(gone)}")
        out.extend(stretch)
        stretch.clear()
        gone.clear()

    for st in steps:
        if st == ".elim" and stretch and stretch[-1].startswith(".front "):
            gone.append(int(stretch.pop().split()[1]))
        elif st.startswith(".front ") or st in (".hhPivot", ".hhCons"):
            stretch.append(st)
        else:
            close()
            out.append(st)
    close()
    return out


FAC_COUNT = 200
"""Steps from which a side's step factors are counted by `facN`."""


def _fac_counts(steps: Sequence[str]) -> tuple[int, int, int]:
    """The exponents of `facN` for ``steps``."""
    two = sum(st in (".elim", ".hhCons", ".hhPivot", ".hhNl") for st in steps)
    two += sum(st.count(",") + 1 for st in steps if st.startswith(".columns "))
    two += sum(int(st.split()[2]) for st in steps if st.startswith(".elims "))
    return two, steps.count(".omega"), steps.count(".omegaConj")


def _fac_lines(side: str, steps: Sequence[str], m: int, text: str) -> list[str]:
    """The theorem that side ``side``'s step factors multiply to ``text``."""
    lines = [f"theorem fac{side} : facs steps{side} = {text} := by"]
    if len(steps) >= FAC_COUNT or any(st.startswith(".elims ") for st in steps):
        two, w, wc = _fac_counts(steps)
        lines.append(f"  rw [facs_eq steps{side} {two} {w} {wc} (by decide +kernel)]")
        if not (w or wc):
            lines[:0] = [f"set_option exponentiation.threshold {two + 1} in"]
            return [*lines, "  norm_num", ""]
    elif any(st.startswith(".columns ") for st in steps):
        lines.append(f"  simp only [steps{side}, facs, fac, List.length_cons, List.length_nil]")
    else:
        lines.append(f"  simp only [steps{side}, facs, fac]")
    if m != 8 and any(st in (".omega", ".omegaConj") for st in steps):
        lines.append(f"  rw [om_sub {m} 8 {m // 8} (by norm_num) (by norm_num)]")
    return [*lines, "  ring", ""]


def _const_turn(ps: PathSum, m: int, boolean: bool, pivots: Sequence[int] | None = None) -> int:
    """The constant phase term of the canonical form of a reduced sum over ``pivots`` (default
    the boundary), in units of 1 / m."""
    from archytaszx.algebra.pathsum import boolean_eliminate, eliminate

    rows = (
        boolean_eliminate(ps.constraints, ps.boundary)[0]
        if boolean
        else eliminate(ps.constraints, ps.boundary if pivots is None else sorted(pivots))
    )
    phase = ps.phase.copy()
    for pivot, rest in cast(list[tuple[int, frozenset[frozenset[int]]]], rows or []):
        phase.substitute(pivot, rest)
    return int(phase.terms.get(frozenset(), Fraction(0)) * m) % m


def _leftover(red: PathSum) -> bool:
    """Whether the Boolean elimination of a reduced sum leaves a support other than 1."""
    from archytaszx.algebra.pathsum import boolean_eliminate, eliminate

    if eliminate(red.constraints, red.boundary) is not None:
        return False
    return boolean_eliminate(red.constraints, red.boundary)[1] != ONE


class _LiftRaises(PathSumUnsupported):
    """A canonical form whose XOR lift raises, with both reduced sums."""

    def __init__(self, red_l: PathSum, red_r: PathSum) -> None:
        super().__init__("an XOR lift of the canonical form raises")
        self.red_l, self.red_r = red_l, red_r


def _parity_turn(red_l: PathSum, red_r: PathSum, m: int) -> int:
    """The constant of the left phase minus the right one, every row substituted, in units of
    1 / m; raises :class:`PathSumUnsupported` when the forms differ by more than a constant, a
    constraint has no pivot or a lift raises."""
    from archytaszx.algebra.pathsum import EMPTY, eliminate, parity_difference

    can_l, can_r = canonical(red_l, parity=True), canonical(red_r, parity=True)
    if can_l is None or can_r is None or can_l.zero or can_r.zero:
        raise PathSumUnsupported("the path sums do not reduce to one canonical form")
    diff = parity_difference(can_l, can_r)
    if diff is None or set(diff.terms) - {EMPTY}:
        raise PathSumUnsupported("the phase difference of the canonical forms is not constant")
    if can_l.const * Cyclo.root(diff.terms.get(EMPTY, Fraction(0))) != can_r.const:
        raise PathSumUnsupported("the canonical forms differ in their constants")
    rows = eliminate(red_l.constraints, red_l.boundary)
    if rows is None or rows == [None]:
        raise PathSumUnsupported("a constraint has no pivot")
    phase = red_l.phase.copy()
    for mono, c in red_r.phase.terms.items():
        phase.add(mono, -c)
    for pivot, rest in cast(list[tuple[int, frozenset[frozenset[int]]]], rows):
        phase.substitute(pivot, rest)
    if set(phase.terms) - {EMPTY}:
        raise PathSumUnsupported("the phase difference is not constant")
    return int(phase.terms.get(EMPTY, Fraction(0)) * m) % m


def _parity_plan(
    raw_l: PathSum, raw_r: PathSum, held: _LiftRaises, m_min: int = 1
) -> tuple[int, int, list[int], list[str], list[str]]:
    """The phase modulus M, the constant turn k of the phase difference, eliminate's pivots and
    each side's steps ending in canonH steps, for reduced sums whose canonical form takes an
    XOR lift that raises; raises :class:`PathSumUnsupported` outside that route."""
    from archytaszx.algebra.pathsum import eliminate

    red_l, red_r = held.red_l, held.red_r
    if any(eliminate(red.constraints, red.boundary) is None for red in (red_l, red_r)):
        raise PathSumUnsupported("the parity route has no Boolean elimination")
    m = math.lcm(4, m_min)
    for ps in (raw_l, raw_r):
        for c in ps.phase.terms.values():
            m = math.lcm(m, c.denominator)
    if any(st.rule in ("omega", "omega_conj") for st in (*red_l.trace, *red_r.trace)):
        m = math.lcm(m, 8)
    k = _parity_turn(red_l, red_r, m)
    order = _elimination_order(red_l.constraints, red_l.boundary)
    steps_l, steps_r = (
        [*_steps(raw, red, (), False), *(f".canonH {v}" for v in order)]
        for raw, red in ((raw_l, red_l), (raw_r, red_r))
    )
    return m, k, order, steps_l, steps_r


def _export_parity_proof(raw_l: PathSum, raw_r: PathSum, held: _LiftRaises, name: str) -> str:
    """:func:`export_proof` for reduced sums whose canonical form takes an XOR lift that raises
    (ArchytasZX/PathSumParity.lean): canonH steps make the rows with the phase kept, and
    finalP_sound compares the phases through their difference, each row substituted."""
    from archytaszx.semantics.lean_scalar import Om

    m, k, order, steps_l, steps_r = _parity_plan(raw_l, raw_r, held)
    f_l, f_r = _fac_model(steps_l, m), _fac_model(steps_r, m)
    sc = _scalars()
    c_l, c_r = _const_model(raw_l.const, raw_l.sqrt2), _const_model(raw_r.const, raw_r.sqrt2)
    lhs = f_l * c_l * Om(m) ** k
    rhs = f_r * c_r
    proof = sc.prove(lhs, rhs)
    ns = f"ArchytasZX.PathSumProof.{name}"
    lines = [
        "import ArchytasZX.PathSumChain",
        "",
        "/-!",
        f"# Path-sum proof `{name}`",
        "",
        "Both path sums, each side's steps replayed through checkpoints (`run_chain`), the rows",
        "made with the phases kept (`canonH`), the constants' identity, and the value equality at",
        "every boundary assignment through the phase difference (`finalP_sound`).",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *PROOF_OPTIONS,
        "",
        f"def sL : Data := {_data_term(raw_l, m)}",
        f"def sR : Data := {_data_term(raw_r, m)}",
        f"def stepsL : List Step := [{', '.join(steps_l)}]",
        f"def stepsR : List Step := [{', '.join(steps_r)}]",
        "",
        *_fac_lines("L", steps_l, m, sc.text(f_l)),
        *_fac_lines("R", steps_r, m, sc.text(f_r)),
        f"theorem consts : ({sc.text(f_l)}) * {sc.text(c_l)} * om {m} ^ {k} =",
        f"    ({sc.text(f_r)}) * {sc.text(c_r)} := by",
        f"  have key : {sc.text(lhs)} = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        *_chain_lines("run", m, "sL", "sR"),
        "theorem main (σ : ℕ → ZMod 2) :",
        f"    PSem.val {m} {sc.text(c_l)} sL σ = PSem.val {m} {sc.text(c_r)} sR σ := by",
        f"  rw [run_sound {m} (by norm_num) stepsL sL _ σ runL_ok, runL_eq,",
        f"    run_sound {m} (by norm_num) stepsR sR _ σ runR_ok, runR_eq]",
        f"  apply finalP_sound {m} (by norm_num) _ _ {order} _ _ σ {k} (by decide) (by decide)",
        "  simpa only [facL, facR] using consts",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def _directed(raw: PathSum, known: frozenset[int]) -> PathSum:
    """``raw`` reduced with [HH] first on each variable whose quotient reads ``known`` and one
    path variable, that variable the pivot."""
    from archytaszx.algebra.pathsum import f2_substitute

    out = raw.copy()
    moved = True
    while moved:
        moved = False
        terms: dict[int, list[tuple[frozenset[int], Fraction]]] = {}
        for mono, c in out.phase.terms.items():
            for v in mono:
                terms.setdefault(v, []).append((mono, c))
        for y in sorted(out.path):
            found = terms.get(y, [])
            if not found or any(c != Fraction(1, 2) for _m, c in found):
                continue
            q = frozenset(mono - {y} for mono, _c in found)
            free = {v for mono in q for v in mono} - known
            if len(free) != 1:
                continue
            (z,) = free
            if z not in out.path or [mono for mono in q if z in mono] != [frozenset({z})]:
                continue
            value = frozenset(q - {frozenset({z})})
            for mono, _c in found:
                del out.phase.terms[mono]
            out.phase.substitute(z, value)
            out.constraints = [f2_substitute(c, z, value) for c in out.constraints]
            out.path -= {y, z}
            out.sqrt2 += 2
            out.trace.append(Step("hh_pivot", y, z, value))
            moved = True
            break
    return reduce(out)


def _triangle_amps(raw: PathSum, diagram: Diagram) -> bool:
    """Whether the amplitude atoms of ``raw`` are the zero-base atoms of the triangles of
    ``diagram`` and nothing else."""
    from archytaszx.diagram.generators import TRIANGLE, TRIANGLE_INVERSE

    names = (TRIANGLE.name, TRIANGLE_INVERSE.name)
    count = sum(n.generator_type.name in names for n in diagram.nodes.values())
    return len(raw.amps) == count and all(a.is_zero for a, _f in raw.amps)


TRIANGLE_TERMS = 2000
"""The most monomials of a path sum with triangles that :func:`_reduce_held` reduces."""

TRIANGLE_CHARS = 1_200_000
"""The longest proof text over networks with triangles; Lean takes 498 s and 5.1 GB at 1.0
million characters (incrementer/main at n = 39)."""


SIGN_CHARS = 210_000
"""The longest proof text when :func:`_signed` holds for a side; Lean takes 117 s and 5.1 GB at
202 thousand characters (coined_quantum_walk/main at n = 8) and over 9.6 GB at 235 thousand."""


def _signed(raw: PathSum) -> bool:
    """Whether [Indicator] without signs in the phase leaves an atom or a path variable."""
    from archytaszx.algebra.pathsum import zero_indicators

    with zero_indicators():
        red = reduce(raw)
    return bool(red.amps or red.path)


def _monomials(raw: PathSum) -> int:
    """The monomials of the phase, the constraints and the atom exponents of ``raw``."""
    held = [*raw.constraints, *(f for _a, f in raw.amps)]
    return len(raw.phase.terms) + sum(map(len, held))


def _reduce_held(raw: PathSum) -> PathSum:
    """``raw``, its zero-base atoms read as constraints, reduced with [Indicator], again with its
    signs in the phase when an atom or a path variable is left; raises
    :class:`PathSumUnsupported` above :data:`TRIANGLE_TERMS`, when an atom is left or when the
    constant changes."""
    from archytaszx.algebra.pathsum import zero_indicators

    if not raw.amps:
        return reduce(raw)
    if _monomials(raw) > TRIANGLE_TERMS:
        raise PathSumUnsupported("the triangles' path sum is above TRIANGLE_TERMS monomials")
    with zero_indicators():
        red = reduce(raw)
    if red.amps or red.path:
        with zero_indicators(signs=True):
            red = reduce(raw)
    if (
        red.amps
        or red.const != raw.const
        and not any(st.rule in ("omega", "omega_conj") for st in red.trace)
    ):
        raise PathSumUnsupported("the triangles' constraints leave an amplitude atom")
    return red


def _replays(constraints: Sequence[frozenset[frozenset[int]]], order: Sequence[int]) -> bool:
    """Whether each variable of ``order`` in turn is a degree-one pivot and none is left over."""
    from archytaszx.algebra.pathsum import f2_substitute

    work = [c for c in constraints if c]
    for v in order:
        single = frozenset({v})
        hit = next(
            (c for c in work if single in c and not any(v in m for m in c if m != single)), None
        )
        if hit is None:
            return False
        work.remove(hit)
        work = [r for c in work if (r := f2_substitute(c, v, frozenset(hit - {single})))]
    return not work


def _shared_order(red_l: PathSum, red_r: PathSum) -> list[int] | None:
    """One side's pivots, in an order both sides' eliminations take, on which the canonical forms
    are the same; None without one."""
    from archytaszx.algebra.pathsum import eliminate

    for a, b in ((red_l, red_r), (red_r, red_l)):
        rows = eliminate(b.constraints, b.boundary)
        if not rows or rows[0] is None:
            continue
        pivots = [r[0] for r in rows if r is not None]
        for order in (
            _elimination_order(a.constraints, pivots),
            _elimination_order(b.constraints, pivots),
        ):
            if not all(_replays(x.constraints, order) for x in (a, b)):
                continue
            can_a, can_b = canonical(a, pivots=order), canonical(b, pivots=order)
            if can_a is not None and can_b is not None and can_a.same(can_b):
                return order
    return None


def _plan(
    raw_l: PathSum,
    raw_r: PathSum,
    m_min: int = 1,
    support: bool = False,
    ends: Sequence[frozenset[int]] = (),
) -> tuple[PathSum, PathSum, list[int], bool, int, list[str], list[str]]:
    """Both reduced sums, the canonical pivots, whether Boolean elimination is needed, the
    phase modulus M (a multiple of ``m_min``) and each side's PSem.Step list; raises
    :class:`PathSumUnsupported` when the sums do not reduce to one canonical form, or their
    Boolean eliminations differ or leave a support other than 1 (a support shared by both
    sides allowed when ``support``). When Boolean elimination is needed, the first of ``ends``
    whose :func:`_directed` reductions do without it is taken instead."""
    if any(not a.is_zero for raw in (raw_l, raw_r) for a, _f in raw.amps):
        raise PathSumUnsupported("export_proof has no amplitude atoms")
    red_l, red_r = _reduce_held(raw_l), _reduce_held(raw_r)
    try:
        can_l, can_r = canonical(red_l), canonical(red_r)
    except PathSumUnsupported as e:
        raise _LiftRaises(red_l, red_r) from e
    if can_l is None or can_r is None or can_l.zero or can_r.zero:
        raise PathSumUnsupported("the path sums do not reduce to one canonical form")
    shared = None
    if not can_l.same(can_r):
        shared = _shared_order(red_l, red_r) if raw_l.amps or raw_r.amps else None
        if shared is None:
            raise PathSumUnsupported("the path sums do not reduce to one canonical form")
    m = math.lcm(4, m_min)
    for ps in (raw_l, raw_r):
        for c in ps.phase.terms.values():
            m = math.lcm(m, c.denominator)
    if any(st.rule in ("omega", "omega_conj") for st in (*red_l.trace, *red_r.trace)):
        m = math.lcm(m, 8)
    from archytaszx.algebra.pathsum import boolean_eliminate, eliminate

    boolean = shared is None and any(
        eliminate(red.constraints, red.boundary) is None for red in (red_l, red_r)
    )
    for known in ends if boolean and not raw_l.amps and not raw_r.amps else ():
        try:
            dir_l, dir_r = _directed(raw_l, known), _directed(raw_r, known)
            if any(eliminate(x.constraints, x.boundary) is None for x in (dir_l, dir_r)):
                continue
            can_l, can_r = canonical(dir_l), canonical(dir_r)
        except PathSumUnsupported:
            continue
        if can_l is not None and can_r is not None and can_l.same(can_r):
            red_l, red_r, boolean = dir_l, dir_r, False
            break
    if boolean:
        rows_l, g_l = boolean_eliminate(red_l.constraints, red_l.boundary)
        rows_r, g_r = boolean_eliminate(red_r.constraints, red_r.boundary)
        order = [v for v, _r in rows_l]
        if g_l != g_r or (g_l != ONE and not support) or order != [v for v, _r in rows_r]:
            raise PathSumUnsupported("the Boolean eliminations differ or leave a support")
    else:
        order = shared or _elimination_order(red_l.constraints, red_l.boundary)
    steps_l = _steps(raw_l, red_l, order, boolean)
    steps_r = _steps(raw_r, red_r, order, boolean)
    return red_l, red_r, order, boolean, m, steps_l, steps_r


def _scalars() -> Any:
    """The lean_scalar renderer of path-sum constants."""
    from archytaszx.semantics.lean_scalar import Scalars

    return Scalars(
        nat=lambda sym: str(sym),
        other=lambda sym: (str(sym), "ℂ"),
        positive=lambda x: "(by norm_num)",
    )


def _quartered(*raws: PathSum) -> bool:
    """Whether the reduction of some path sum takes a [Quarter] or [Turn] step or [Average] on a
    context."""
    rules = ("quarter", "turn", "turn_held", "average_ctx")
    return any(st.rule in rules for raw in raws for st in reduce(raw).trace)


PROOF_OPTIONS = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
"""The options of an :func:`export_proof` file."""


@same_boundary(PathSumUnsupported)
def export_proof(left: Diagram, right: Diagram, name: str = "pair") -> str:
    """The Lean file proving that both diagrams' path sums agree at every boundary assignment;
    raises :class:`PathSumUnsupported` when they do not reduce to one canonical form or a
    trace step has no PathSumRules step."""
    raw_l, raw_r = from_diagram(left), from_diagram(right)
    if not isinstance(raw_l, PathSum) or not isinstance(raw_r, PathSum):
        raise PathSumUnsupported("export_proof covers qubit path sums only")
    return export_sums(raw_l, raw_r, name)


def export_sums(raw_l: PathSum, raw_r: PathSum, name: str = "pair") -> str:
    """:func:`export_proof` of two qubit path sums."""
    from archytaszx.semantics.lean_scalar import Om

    if raw_l.amps or raw_r.amps or _quartered(raw_l, raw_r):
        return _export_amp_proof(raw_l, raw_r, name)
    try:
        red_l, red_r, _order, boolean, m, steps_l, steps_r = _plan(raw_l, raw_r, support=True)
    except _LiftRaises as held:
        return _export_parity_proof(raw_l, raw_r, held, name)
    support = _leftover(red_l)
    f_l, f_r = _fac_model(steps_l, m), _fac_model(steps_r, m)
    k_l, k_r = _const_turn(red_l, m, boolean), _const_turn(red_r, m, boolean)
    sc = _scalars()
    c_l, c_r = _const_model(raw_l.const, raw_l.sqrt2), _const_model(raw_r.const, raw_r.sqrt2)
    lhs = f_l * c_l * Om(m) ** k_l
    rhs = f_r * c_r * Om(m) ** k_r
    proof = sc.prove(lhs, rhs)
    ns = f"ArchytasZX.PathSumProof.{name}"
    lines = [
        "import ArchytasZX.PathSumChain",
        "",
        "/-!",
        f"# Path-sum proof `{name}`",
        "",
        "Both path sums, each side's steps replayed through checkpoints (`run_chain`), the",
        "constants' identity, and the value equality at every boundary assignment.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *PROOF_OPTIONS,
        "",
        f"def sL : Data := {_data_term(raw_l, m)}",
        f"def sR : Data := {_data_term(raw_r, m)}",
        f"def stepsL : List Step := [{', '.join(steps_l)}]",
        f"def stepsR : List Step := [{', '.join(steps_r)}]",
        "",
        *_fac_lines("L", steps_l, m, sc.text(f_l)),
        *_fac_lines("R", steps_r, m, sc.text(f_r)),
        f"theorem consts : ({sc.text(f_l)}) * {sc.text(c_l)} * om {m} ^ {k_l} =",
        f"    ({sc.text(f_r)}) * {sc.text(c_r)} * om {m} ^ {k_r} := by",
        f"  have key : {sc.text(lhs)} = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        *_chain_lines("run", m, "sL", "sR"),
        "theorem main (σ : ℕ → ZMod 2) :",
        f"    PSem.val {m} {sc.text(c_l)} sL σ = PSem.val {m} {sc.text(c_r)} sR σ := by",
        f"  rw [run_sound {m} (by norm_num) stepsL sL _ σ runL_ok, runL_eq,",
        f"    run_sound {m} (by norm_num) stepsR sR _ σ runR_ok, runR_eq]",
        (
            f"  apply {'finalS_sound' if support else 'final_sound'} {m} (by norm_num) _ _ _ _ σ "
            f"{k_l} {k_r} (by decide) (by decide)"
        ),
        "    (by decide)",
        "  simpa only [facL, facR] using consts",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def _data_text(ps: PathSum, m: int, path: Sequence[int]) -> str:
    """A path sum with the path ``path`` as a PSem.Data literal."""
    rest = _data_term(ps, m).split(", phase := ", 1)[1]
    return f"{{ path := {list(path)}, phase := {rest}"


@dataclass
class AmpPlan:
    """Both sides' runs with atoms, their initial inner paths, held variables and atoms, the
    phase modulus, the constant turns of the reduced sums and whether a support other than 1
    is left."""

    coefs: Any
    runs: tuple[Any, Any]
    starts: tuple[tuple[list[int], list[int], list[Any]], tuple[list[int], list[int], list[Any]]]
    m: int
    turns: tuple[int, int]
    support: bool = False

    @property
    def final(self) -> str:
        """The PathSumAmp or PathSumSupport theorem comparing the final sums."""
        return "afinalS_perm" if self.support else "afinal_perm"


def amp_plan(sides: tuple[Any, Any]) -> tuple[AmpPlan, PathSum, PathSum]:
    """The runs of two path sums with atoms (each an initial AmpRun on its raw sum, the steps
    already written kept), reduced, with canon steps at the elimination pivots and the atoms
    substituted, normalised and merged (gather, bcanon and pdrop steps when a side needs Boolean
    elimination); raises :class:`PathSumUnsupported` when the sums do not reduce to one
    canonical form, their Boolean eliminations differ, or they end on different atoms."""
    from archytaszx.algebra.pathsum import boolean_eliminate, eliminate
    from archytaszx.semantics.lean_amp import reduce_run

    (raw_l, run_l), (raw_r, run_r) = sides
    red_l, red_r = reduce(raw_l), reduce(raw_r)
    can_l, can_r = canonical(red_l), canonical(red_r)
    if can_l is None or can_r is None or can_l.zero or can_r.zero:
        raise PathSumUnsupported("the path sums do not reduce to one canonical form")
    atom_form = not can_l.same(can_r)
    if atom_form and (
        (can_l.rows, can_l.support, can_l.boundary) != (can_r.rows, can_r.support, can_r.boundary)
    ):
        raise PathSumUnsupported("the path sums do not reduce to one canonical form")
    rows_l = eliminate(red_l.constraints, red_l.boundary)
    rows_r = eliminate(red_r.constraints, red_r.boundary)
    boolean = rows_l is None or rows_r is None
    if boolean:
        rows_l, g_l = boolean_eliminate(red_l.constraints, red_l.boundary)
        rows_r, g_r = boolean_eliminate(red_r.constraints, red_r.boundary)
        order = [v for v, _r in rows_l]
        if g_l != g_r or order != [v for v, _r in rows_r]:
            raise PathSumUnsupported("the Boolean eliminations differ")
        canon_steps = [".gather", *(f".bcanon {v}" for v in order), ".pdrop"]
    else:
        order = _elimination_order(red_l.constraints, red_l.boundary)
        canon_steps = [f".canon {v}" for v in order]
    support_poly = frozenset(frozenset(m) for m in can_l.support) if can_l.support else ONE
    saved = (run_l.snapshot(), run_r.snapshot(), len(run_l.coefs.values))
    modes = [(False, False)]
    if boolean and g_l != ONE:
        modes += [(True, False), (True, True)]
    for drop, split in modes:
        starts = []
        for run, red, rows, can in ((run_l, red_l, rows_l, can_l), (run_r, red_r, rows_r, can_r)):
            run.support = g_l if drop else None
            starts.append((list(run.cur), list(run.held), list(run.atoms)))
            reduce_run(run, red.trace)
            run.inner(canon_steps)
            run.substitute(cast(list[tuple[int, frozenset[frozenset[int]]]], rows))
            if atom_form:
                run.normalize([(frozenset(m), c) for m, c in can.phase], support_poly, split)
        if run_l.final_key() == run_r.final_key():
            break
        if (drop, split) != modes[-1]:
            run_l.restore(saved[0])
            run_r.restore(saved[1])
            del run_l.coefs.values[saved[2] :]
    else:
        raise PathSumUnsupported("the reduced sums carry different amplitude atoms")
    m = run_l.coefs.m
    turns = (_const_turn(red_l, m, boolean), _const_turn(red_r, m, boolean))
    support = boolean and g_l != ONE
    plan = AmpPlan(run_l.coefs, (run_l, run_r), (starts[0], starts[1]), m, turns, support)
    return plan, red_l, red_r


def amp_modulus(raws: Iterable[PathSum], m_min: int = 1) -> int:
    """The phase modulus of path sums with atoms: a multiple of 8, of ``m_min`` and of every
    phase denominator."""
    m = math.lcm(8, m_min)
    for ps in raws:
        for c in ps.phase.terms.values():
            m = math.lcm(m, c.denominator)
    return m


def _export_amp_proof(raw_l: PathSum, raw_r: PathSum, name: str) -> str:
    """:func:`export_proof` for path sums with amplitude atoms (ArchytasZX/PathSumAmp.lean):
    each side's AStep list replayed and checked by ``decide``, the coefficient identities of its
    [Average], zero, unit and merge steps, and the constants' identity."""
    from archytaszx.semantics.lean_amp import (
        Coefs,
        afac_lines,
        atoms_text,
        initial,
        qreqs_lines,
        reqs_lines,
    )
    from archytaszx.semantics.lean_scalar import Om

    m = amp_modulus((raw_l, raw_r))
    coefs = Coefs(m)
    plan, _red_l, _red_r = amp_plan(
        (
            (raw_l, initial(coefs, raw_l.path, raw_l.amps)),
            (raw_r, initial(coefs, raw_r.path, raw_r.amps)),
        )
    )
    sc = _scalars()
    run_l, run_r = plan.runs
    k_l, k_r = plan.turns
    fl_lines, f_l = afac_lines("L", run_l, sc)
    fr_lines, f_r = afac_lines("R", run_r, sc)
    c_l, c_r = _const_model(raw_l.const, raw_l.sqrt2), _const_model(raw_r.const, raw_r.sqrt2)
    lhs = f_l * c_l * Om(m) ** k_l
    rhs = f_r * c_r * Om(m) ** k_r
    proof = sc.prove(lhs, rhs)
    ns = f"ArchytasZX.PathSumProof.{name}"
    data = []
    for tag, raw, (cur, held, atoms), run in (
        ("L", raw_l, plan.starts[0], run_l),
        ("R", raw_r, plan.starts[1], run_r),
    ):
        data += [
            f"def s{tag} : Data := {_data_text(raw, m, cur)}",
            f"def t{tag} : AData := ⟨s{tag}, {held}, {atoms_text(atoms)}⟩",
            f"def steps{tag} : List AStep := [{', '.join(run.steps)}]",
            "",
        ]
    lines = [
        "import ArchytasZX.PathSumChain",
        "",
        "/-!",
        f"# Path-sum proof `{name}` with amplitude atoms",
        "",
        "Both path sums with their atoms, each side's steps replayed through checkpoints",
        "(`aruns_chain`), the coefficient identities, the constants' identity, and the value",
        "equality at every boundary assignment.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *NET_OPTIONS,
        "",
        *coefs.lean_def(sc),
        *data,
        *fl_lines,
        *fr_lines,
        *reqs_lines("L", run_l, coefs, sc, "stepsL"),
        *reqs_lines("R", run_r, coefs, sc, "stepsR"),
        *qreqs_lines("L", run_l, sc, "stepsL"),
        *qreqs_lines("R", run_r, sc, "stepsR"),
        f"theorem consts : ({sc.text(f_l)}) * {sc.text(c_l)} * om {m} ^ {k_l} =",
        f"    ({sc.text(f_r)}) * {sc.text(c_r)} * om {m} ^ {k_r} := by",
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        *_chain_lines("aruns", m, "tL", "tR"),
        "/-- Both path sums with atoms agree at every boundary assignment. -/",
        "theorem main (σ : ℕ → ZMod 2) :",
        f"    valA {m} {sc.text(c_l)} A tL σ = valA {m} {sc.text(c_r)} A tR σ := by",
        f"  rw [aruns_sound {m} (by norm_num) A stepsL tL _ σ reqsL qreqsL arunsL_ok, arunsL_eq,",
        f"    aruns_sound {m} (by norm_num) A stepsR tR _ σ reqsR qreqsR arunsR_ok, arunsR_eq]",
        f"  apply {plan.final} {m} (by norm_num) _ _ A _ _ σ {k_l} {k_r} (by decide) (by decide)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "  simpa only [facL, facR] using consts",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


_Q_HEAD = {"q_elim": ".elim", "q_hh_constraint": ".hhCons"}
"""The PathSumQudit step summing out a head variable, per rule."""


def _qdata_term(ps: QuditPathSum) -> str:
    """A qudit path sum as a QSem.Data literal."""

    def poly(q: ModPoly) -> str:
        return "[" + ", ".join(f"({[tuple(t) for t in m]}, {c})" for m, c in q.key()) + "]"

    cons = ", ".join(poly(q) for q in ps.constraints)
    return (
        f"{{ path := {sorted(ps.path)}, phase := {poly(ps.phase)}, cons := [{cons}], rows := [] }}"
    )


def _qudit_order(constraints: Sequence[ModPoly], boundary: Sequence[int]) -> list[int]:
    """The pivots of pathsum.eliminate_qudit in the order it takes them."""
    from archytaszx.algebra.pathsum import _q_linear_pivot

    work = [c for c in constraints if c.terms]
    order: list[int] = []
    progress = True
    while work and progress:
        progress = False
        for v in sorted(set(boundary) - set(order)):
            hit = next(
                ((c, f[1]) for c in work if (f := _q_linear_pivot(c, {v}, -1)) is not None),
                None,
            )
            if hit is None:
                continue
            c, a = hit
            work.remove(c)
            value = (c + ModPoly(c.p, {((v, 1),): -a % c.p})).scale(-pow(a, -1, c.p))
            work = [w.substitute(v, value) for w in work]
            work = [w for w in work if w.terms]
            order.append(v)
            progress = True
    return order


def _qudit_steps(raw: QuditPathSum, red: QuditPathSum, order: Sequence[int]) -> list[str]:
    """The QSem.Step list replaying the trace of ``red``, reduced from ``raw``, then the canon
    steps at ``order`` and a final normalisation."""
    cur = sorted(raw.path)
    out: list[str] = []
    for step in red.trace:
        y, z = step.var, step.pivot
        if step.rule in _Q_HEAD or step.rule == "q_gauss":
            cur.remove(y)
            out.append(f".perm {[y, *cur]}")
            out.append(f".gauss {z}" if step.rule == "q_gauss" else _Q_HEAD[step.rule])
        elif step.rule == "q_hh_pivot" and z is not None:
            cur = [v for v in cur if v not in (y, z)]
            out += [f".perm {[y, z, *cur]}", ".hhPivot"]
        else:
            raise PathSumUnsupported(f"the rule {step.rule} has no PathSumQudit step")
    return [*out, *(f".canon {v}" for v in order), ".norm"]


def _qudit_const_turn(red: QuditPathSum, order: Sequence[int]) -> int:
    """The constant phase term of the canonical form of a reduced qudit sum."""
    from archytaszx.algebra.pathsum import eliminate_qudit

    rows = cast(list[tuple[int, ModPoly]], eliminate_qudit(red.constraints, red.boundary) or [])
    if [v for v, _r in rows] != sorted(order):
        raise PathSumUnsupported("the qudit elimination pivots differ")
    phase = red.phase.copy()
    for pivot, rest in rows:
        phase = phase.substitute(pivot, rest)
    return phase.terms.get((), 0) % red.p


def _cyclo_model(c: Cyclo, n: int) -> sp.Expr:
    """``c`` over ``Om(n)``, n a multiple of c's order."""
    from archytaszx.semantics.lean_scalar import Om

    return sum(
        (
            sp.Rational(v.numerator, v.denominator) * Om(n) ** (e * n // c.n)
            for e, v in sorted(c.c.items())
        ),
        sp.Integer(0),
    )


def _legendre_model(a: int, p: int, n: int) -> sp.Expr:
    """``G(a)`` in its Legendre form over ``Om(n)``."""
    from archytaszx.algebra.pathsum import legendre
    from archytaszx.semantics.lean_scalar import Om

    return legendre(a, p) * sum(
        (legendre(k, p) * Om(n) ** (k * n // p) for k in range(1, p)), sp.Integer(0)
    )


@same_boundary(PathSumUnsupported)
def export_qudit_proof(left: Diagram, right: Diagram, name: str = "pair") -> str:
    """The Lean file proving that two diagrams' qudit path sums over Z_p, p an odd prime, agree
    at every boundary assignment (ArchytasZX/PathSumQudit.lean): each side's trace replayed as
    a step list checked by ``decide``, [Gauss] factors in their Legendre form, the canonical
    pivots as canon steps and the constants' identity by ``linear_combination``; raises
    :class:`PathSumUnsupported` when they do not reduce to one canonical form or a trace step
    has no PathSumQudit step."""
    from archytaszx.algebra.pathsum import legendre
    from archytaszx.semantics.lean_scalar import Om

    raw_l, raw_r = from_diagram(left), from_diagram(right)
    if not isinstance(raw_l, QuditPathSum) or not isinstance(raw_r, QuditPathSum):
        raise PathSumUnsupported("export_qudit_proof covers odd prime path sums only")
    if raw_l.p != raw_r.p or raw_l.boundary != raw_r.boundary:
        raise PathSumUnsupported("the two path sums have different bases or boundaries")
    if any(ps.atoms or ps.katoms for ps in (raw_l, raw_r)):
        raise PathSumUnsupported("export_qudit_proof has no atoms")
    p = raw_l.p
    red_l, red_r = reduce_qudit(raw_l), reduce_qudit(raw_r)
    can_l, can_r = canonical_qudit(red_l), canonical_qudit(red_r)
    if can_l is None or can_r is None or not can_l.same(can_r) or can_l.zero:
        raise PathSumUnsupported("the qudit path sums do not reduce to one canonical form")
    order = _qudit_order(red_l.constraints, red_l.boundary)
    if order != _qudit_order(red_r.constraints, red_r.boundary):
        raise PathSumUnsupported("the qudit elimination orders differ")
    steps_l = _qudit_steps(raw_l, red_l, order)
    steps_r = _qudit_steps(raw_r, red_r, order)
    k_l, k_r = _qudit_const_turn(red_l, order), _qudit_const_turn(red_r, order)
    n = math.lcm(p, raw_l.const.n, raw_r.const.n)
    sc = _scalars()

    def fac(steps: Sequence[str]) -> tuple[str, sp.Expr]:
        texts, model = [], sp.Integer(1)
        for st in steps:
            if st in (".elim", ".hhCons", ".hhPivot"):
                texts.append(f"({p} : ℂ)")
                model *= p
            elif st.startswith(".gauss "):
                a = int(st.split()[1])
                texts.append(f"qg {p} {a}")
                model *= _legendre_model(a, p, n)
        return (" * ".join(texts) or "1"), model

    (ft_l, fm_l), (ft_r, fm_r) = fac(steps_l), fac(steps_r)
    c_l, c_r = _cyclo_model(raw_l.const, n), _cyclo_model(raw_r.const, n)
    lhs = fm_l * c_l * Om(n) ** (k_l * n // p)
    rhs = fm_r * c_r * Om(n) ** (k_r * n // p)
    proof = sc.prove(lhs, rhs)
    gauss = sorted({int(st.split()[1]) for st in (*steps_l, *steps_r) if st.startswith(".gauss")})
    lg_vals = {k: legendre(k, p) if k % p else 0 for k in range(p)}
    for a in gauss:
        lg_vals[a] = legendre(a, p)
    sub = f"rw [om_sub {n} {p} {n // p} (by norm_num) (by norm_num)]" if n != p else "skip"
    lines = [
        "import ArchytasZX.GaussSign",
        "import ArchytasZX.PathSumQuditChain",
        "",
        "/-!",
        f"# Qudit path-sum proof `{name}` over Z_{p}",
        "",
        "Both path sums, each side's steps replayed through checkpoints (`qrun_chain`), the Gauss",
        "sums in their Legendre form, the constants' identity, and the value equality at every",
        "boundary assignment.",
        "-/",
        "",
        f"namespace ArchytasZX.PathSumQuditProof.{name}",
        "",
        "open ArchytasZX ArchytasZX.QSem",
        "",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 4000000",
        "set_option linter.unusedTactic false",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unreachableTactic false",
        "",
        f"instance : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
        "",
        f"def sL : QSem.Data := {_qdata_term(raw_l)}",
        f"def sR : QSem.Data := {_qdata_term(raw_r)}",
        f"def stepsL : List QSem.Step := [{', '.join(steps_l)}]",
        f"def stepsR : List QSem.Step := [{', '.join(steps_r)}]",
        "",
        *(f"theorem lg{k} : lg {p} {k} = {v} := by decide" for k, v in sorted(lg_vals.items())),
        "",
    ]
    for a in gauss:
        value = sc.text(_legendre_model(a, p, n))
        lines += [
            f"theorem qg{a} : qg {p} {a} = {value} := by",
            f"  rw [qg_legendre (by norm_num) {a} (by decide)]",
            "  simp only [Finset.sum_range_succ, Finset.sum_range_zero, "
            + ", ".join(f"lg{k}" for k in sorted(lg_vals))
            + "]",
            f"  {sub}",
            "  push_cast",
            "  ring",
            "",
        ]
    for side, steps, text in (("L", steps_l, ft_l), ("R", steps_r, ft_r)):
        lines += [
            f"theorem fac{side} : QSem.facs {p} steps{side} = {text} := by",
            f"  simp only [steps{side}, QSem.facs, QSem.fac]",
            "  push_cast",
            "  ring",
            "",
        ]
    lines += [
        f"theorem consts : ({ft_l}) * ({sc.text(c_l)}) * om {p} ^ {k_l} =",
        f"    ({ft_r}) * ({sc.text(c_r)}) * om {p} ^ {k_r} := by",
        *(f"  rw [qg{a}]" for a in gauss),
        f"  {sub}",
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        *_chain_lines("qrun", p, "sL", "sR"),
        "/-- The two path sums agree at every boundary assignment. -/",
        f"theorem main (σ : ℕ → ZMod {p}) :",
        f"    QSem.val {p} ({sc.text(c_l)}) sL σ = QSem.val {p} ({sc.text(c_r)}) sR σ := by",
        "  rw [QSem.run_sound stepsL sL _ σ qrunL_ok, qrunL_eq,",
        "    QSem.run_sound stepsR sR _ σ qrunR_ok, qrunR_eq]",
        f"  apply QSem.final_sound _ _ _ _ σ {k_l} {k_r} (by decide) (by decide) (by decide)",
        "  first | (rw [facL, facR]; exact consts) | rw [facL, facR]",
        "",
        f"end ArchytasZX.PathSumQuditProof.{name}",
        "",
    ]
    return "\n".join(lines)


PIN_OFFSET = 1 << 20
"""The first digit variable of a summed wire that is pinned to another digit variable."""

QPIN_OFFSET = 1 << 18
"""The first label of a summed wire on Z_p whose class variable is taken."""

TAB_BITS = 6
"""The fewest digits of a node whose phase table is checked by one transform (``polyTab``)."""
DENSE_MAX = 1 << 20
"""The most entries of one phase table a qubit network export writes as a list literal."""


RULE_BITS = 10
"""The fewest digits of a node whose linear phase rule or few entries are written as an
expression."""

SPARSE_SHARE = 16
"""The least ratio of a phase table's length to the terms of its entries' expansions."""


def _by_rule(node: Any, k: int) -> bool:
    """Whether the phase of an unweighted node on 2^k is written as an expression, not a table:
    above ``DENSE_MAX`` entries, or on at least ``RULE_BITS`` digits a rule linear in the index or
    a few entries (:func:`_few_entries`)."""
    from archytaszx.semantics.pathsum_diagram import _linear_rule

    if node.phase is not None and node.phase.is_weighted:
        return False
    if (1 << k) > DENSE_MAX:
        return True
    return k >= RULE_BITS and (_linear_rule(node) is not None or _few_entries(node, k))


def _few_entries(node: Any, k: int) -> bool:
    """Whether the phase of an unweighted node on 2^k has no rule and rational entries whose
    expansions over the digits have at most ``2^k / SPARSE_SHARE`` terms together."""
    phase = node.phase
    if phase is None or phase.stored_rule is not None or not phase._entries:
        return False
    if sum(1 << (k - i.bit_count()) for i in phase._entries) * SPARSE_SHARE > 1 << k:
        return False
    return all(ph.to_sympy_turns().is_Rational for ph in phase._entries.values())


def _dense_ok(nid: object, size: int) -> int:
    """``size``; raises :class:`PathSumUnsupported` above ``DENSE_MAX``."""
    if size > DENSE_MAX:
        raise PathSumUnsupported(f"node {nid!r} has a phase table of {size} entries")
    return size


def _poly_text(terms: Iterable[tuple[Iterable[int], int]]) -> str:
    """A PSem.Poly literal."""
    return "[" + ", ".join(f"({sorted(m)}, {c})" for m, c in terms) + "]"


def _table_poly(digits: list[int], table: list[Fraction], m: int) -> tuple[str, list[int]]:
    """The interpolation of ``table`` over ``digits`` as a Poly in units of 1 / m, and the table
    in units of 1 / m; raises when an entry is off the 1 / m grid."""
    terms, ts = _table_terms(digits, table, m)
    return _poly_text(terms), ts


def _table_terms(
    digits: list[int], table: list[Fraction], m: int
) -> tuple[list[tuple[list[int], int]], list[int]]:
    """The terms of :func:`_table_poly`'s Poly and the table in units of 1 / m."""
    from archytaszx.semantics.pathsum_diagram import _interpolate

    ts = []
    for t in table:
        v = (t % 1) * m
        if v.denominator != 1:
            raise PathSumUnsupported(f"a phase {t} off the 1/{m} grid")
        ts.append(int(v))
    poly = PhasePoly()
    _interpolate(poly, digits, table)
    terms = []
    for mono, c in sorted(poly.terms.items(), key=lambda t: (len(t[0]), sorted(t[0]))):
        v = (c % 1) * m
        if v.denominator != 1:
            raise PathSumUnsupported(f"a phase coefficient {c} off the 1/{m} grid")
        if int(v):
            terms.append((sorted(mono), int(v)))
    return terms, ts


@dataclass
class _NetSide:
    """One diagram's network over digit variables, its fragments and its steps."""

    raw: PathSum
    nodes: list[str]
    frags: list[str]
    proofs: list[str]
    summed: list[int]
    labels: list[int]
    dig: dict[int, list[int]]
    k_of: dict[int, int]
    boundary: int
    bnd_vars: int
    sqrt2_inv: int
    steps: list[str]
    scalar: sp.Expr
    weights: list[sp.Expr]
    atoms: list[str] = field(default_factory=list)
    node_atoms: list[Any] = field(default_factory=list)
    pins: list[tuple[int, int]] = field(default_factory=list)
    held0: list[int] = field(default_factory=list)
    cur0: list[int] = field(default_factory=list)
    wpins: list[tuple[int, Any]] = field(default_factory=list)
    table: str = ""
    batch: list[tuple[list[int], list[tuple[int, int]]]] = field(default_factory=list)
    truth: _Truth | None = None
    rows: list[str] = field(default_factory=list)

    @property
    def summed_at_once(self) -> int:
        """The number of variables the rounds and the table sum."""
        return sum(len(ys) for ys, _e in self.batch) + (self.truth.pairs if self.truth else 0)


BATCH_MIN = 16
"""The fewest variables a side's first :func:`_batch` round sums together."""

BATCH_NEXT = 8
"""The fewest variables a later :func:`_batch` round sums together."""


def _batch(
    raw: PathSum, trace: Sequence[Step] | None = None
) -> tuple[list[tuple[list[int], list[tuple[int, int]]]], PathSum]:
    """Rounds of variables summed together, each reading exactly ``[y z] + [y w]`` at half
    coefficients, with the renaming of each round as edges (variable, parent) from the root of
    its class; and the path sum after them. No round when the first is below BATCH_MIN. With
    ``trace``, only the variables its leading [HH] steps sum, each class kept under the name the
    steps keep."""
    from archytaszx.algebra.pathsum import f2_add

    led = list(itertools.takewhile(lambda s: s.rule == "hh_pivot", trace or ()))
    summed = {s.var for s in led}
    gone_at = {s.pivot: i for i, s in enumerate(led)}

    rounds: list[tuple[list[int], list[tuple[int, int]]]] = []
    if raw.amps:
        return rounds, raw
    out = raw
    while True:
        terms: dict[int, list[tuple[frozenset[int], Fraction]]] = {}
        for mono, c in out.phase.terms.items():
            for v in mono:
                terms.setdefault(v, []).append((mono, c))
        held = {v for q in out.constraints for mono in q for v in mono}
        root: dict[int, int] = {}

        def find(x: int, root: dict[int, int] = root) -> int:
            while x in root:
                x = root[x]
            return x

        ys: list[int] = []
        ends: set[int] = set()
        near: dict[int, list[int]] = {}
        for y in sorted(out.path):
            found = terms.get(y, [])
            if y in held or y in ends or len(found) != 2 or (trace is not None and y not in summed):
                continue
            if any(len(mono) != 2 or c != Fraction(1, 2) for mono, c in found):
                continue
            z, w = sorted(v for mono, _c in found for v in mono if v != y)
            a, b = find(z), find(w)
            if z in ys or w in ys or a == b or (a not in out.path and b not in out.path):
                continue
            if b not in out.path or gone_at.get(b, len(led)) > gone_at.get(a, len(led)):
                a, b = b, a
            if trace is not None and b not in gone_at:
                continue
            root[b] = a
            ys.append(y)
            ends |= {z, w}
            near.setdefault(z, []).append(w)
            near.setdefault(w, []).append(z)
        if len(ys) < (BATCH_NEXT if rounds else BATCH_MIN):
            return rounds, out
        edges: list[tuple[int, int]] = []
        seen = {find(x) for x in near}
        queue = sorted(seen)
        while queue:
            x = queue.pop(0)
            for z in near[x]:
                if z not in seen:
                    seen.add(z)
                    edges.append((z, x))
                    queue.append(z)
        gone = set(ys)
        nxt = out.copy()
        nxt.phase.terms = {}
        for mono, c in out.phase.terms.items():
            if not mono & gone:
                nxt.phase.add(frozenset(find(v) for v in mono), c)
        cons = []
        for q in out.constraints:
            new: frozenset[frozenset[int]] = frozenset()
            for mono in q:
                new = f2_add(new, frozenset({frozenset(find(v) for v in mono)}))
            cons.append(new)
        nxt.constraints = [q for q in cons if q]
        nxt.path = out.path - gone - {x for x, _p in edges}
        nxt.sqrt2 += 2 * len(ys)
        rounds.append((ys, edges))
        out = nxt


PIN_TABLE = 64
"""The most pin steps a side replays one at a time; more are substituted together (``pinsS``)."""


def _tree(rows: Sequence[tuple[int, int, int]], lo: int = 0, hi: int | None = None) -> str:
    """The ``RenT`` search tree of ``rows`` (key, value, rank) in key order."""
    hi = len(rows) if hi is None else hi
    if lo >= hi:
        return ".leaf"
    k = (lo + hi) // 2
    x, value, rank = rows[k]
    text = str(value) if value < 1 << 64 else hex(value)
    return f"(.node {_tree(rows, lo, k)} {x} {text} {rank} {_tree(rows, k + 1, hi)})"


def _pin_table(pins: Sequence[tuple[int, int]], flat: bool = False) -> str:
    """The ``RenT`` search tree of ``pins`` (variable, parent): each variable with the root of
    its parent chain and its depth, with ``flat`` its parent and 1."""
    parent = dict(pins)
    found: dict[int, tuple[int, int]] = {x: (p, 1) for x, p in pins} if flat else {}
    for x in () if flat else parent:
        chain = []
        y = x
        while y in parent and y not in found:
            chain.append(y)
            y = parent[y]
        root, rank = found.get(y, (y, 0))
        for z in reversed(chain):
            rank += 1
            found[z] = (root, rank)
    return _tree([(x, *found[x]) for x in sorted(found)])


TRUTH_VARS = 12
"""The most free variables a :class:`_Masks` reads as truth tables."""

TRUTH_WORK = 6000
"""The least :func:`_work` of a side's steps for which a :class:`_Truth` replaces them."""

TRUTH_BLOCK = 4
"""The number of elimination steps between two stated sums of a :class:`_Truth`."""

MaskPoly = dict[int, int]
"""An F_2 polynomial: the truth table over the free variables of each monomial, a bit mask of
the other variables."""


@dataclass
class _MaskSum:
    """The path positions, phase, constraints and solved constraints of PSem.MS."""

    path: list[int]
    phase: MaskPoly
    cons: list[MaskPoly]
    rows: list[MaskPoly] = field(default_factory=list)

    def text(self) -> str:
        """The PSem.MS literal."""

        def poly(q: MaskPoly) -> str:
            terms = (f"({k}, {v if v < 1 << 64 else hex(v)})" for k, v in sorted(q.items()))
            return f"[{', '.join(terms)}]"

        cons, rows = (f"[{', '.join(map(poly, qs))}]" for qs in (self.cons, self.rows))
        return f"⟨{self.path}, {poly(self.phase)}, {cons}, {rows}⟩"


@dataclass
class _Truth:
    """A path sum over ``path`` eliminated with truth tables over ``free``, the other variables
    ``unk`` at their positions: the blocks of steps with the sum after each, those of the
    constraints ``cons`` it equals, and the number of variables its sums remove in pairs."""

    path: list[int]
    free: list[int]
    unk: list[int]
    blocks: list[tuple[list[str], _MaskSum]]
    target: list[tuple[list[str], _MaskSum]]
    cons: list[list[list[int]]]
    pairs: int
    size: int


def _var_mask(x: int, free: Sequence[int]) -> int:
    """The truth table of ``x`` over ``free``, the last variable the lowest bit."""
    if not free:
        return 0
    half = 1 << (1 << (len(free) - 1))
    return half * (half - 1) if x == free[0] else (half + 1) * _var_mask(x, free[1:])


def _bits(k: int) -> Iterator[int]:
    """The positions of the ones of ``k``, lowest first."""
    while k:
        low = k & -k
        yield low.bit_length() - 1
        k ^= low


def _without(q: MaskPoly, v: int) -> MaskPoly:
    """The terms of ``q`` without the variable at ``v``."""
    return {k: m for k, m in q.items() if not k >> v & 1}


def _mask_subst(q: MaskPoly, v: int, value: MaskPoly) -> MaskPoly:
    """``q`` with the variable at ``v`` set to ``value``."""
    out = _without(q, v)
    for k, m in q.items():
        if k >> v & 1:
            for k2, m2 in value.items():
                key = k ^ 1 << v | k2
                out[key] = out.get(key, 0) ^ m & m2
    return {k: m for k, m in out.items() if m}


class _Masks:
    """The elimination of PathSumTruth.lean over the free variables ``free``."""

    def __init__(self, free: Sequence[int], unk: Sequence[int]) -> None:
        self.free, self.unk = list(free), list(unk)
        self.pos = {v: i for i, v in enumerate(unk)}
        self.masks = {v: _var_mask(v, free) for v in free}
        self.full = (1 << (1 << len(free))) - 1

    def poly(self, terms: Iterable[frozenset[int]]) -> MaskPoly:
        """The polynomial of ``terms``."""
        out: MaskPoly = {}
        for mono in terms:
            key, mask = 0, self.full
            for v in mono:
                if v in self.pos:
                    key |= 1 << self.pos[v]
                else:
                    mask &= self.masks[v]
            out[key] = out.get(key, 0) ^ mask
        return {k: m for k, m in out.items() if m}

    def unit(self, q: MaskPoly, v: int) -> bool:
        """Whether the variable at ``v`` occurs in ``q`` as one term alone with coefficient 1."""
        return q.get(1 << v) == self.full and sum(k >> v & 1 for k in q) == 1

    def _next(self, s: _MaskSum) -> tuple[int, int, int | None] | None:
        """The written terms, position and pivot of the cheapest sum of a path variable."""
        best: tuple[int, int, int | None] | None = None
        in_cons: dict[int, int] = {}
        for q in s.cons:
            for k in q:
                for v in _bits(k):
                    in_cons[v] = in_cons.get(v, 0) + 1
        occurs: dict[int, list[int]] = {}
        for k in s.phase:
            for v in _bits(k):
                occurs.setdefault(v, []).append(k)
        path = sum(1 << p for p in s.path)
        for p in s.path:
            if p in in_cons:
                continue
            quot = [k ^ 1 << p for k in occurs.get(p, ())]
            met = twice = 0
            for k in quot:
                twice |= met & k
                met |= k
            if not met & path:
                return 0, p, None
            single = sum(k for k in quot if k and not k & k - 1 and not k & twice)
            for v in _bits(single & path):
                if s.phase[1 << v | 1 << p] != self.full:
                    continue
                hits = len(occurs[v]) - 1 + in_cons.get(v, 0)
                cost = (len(quot) - 1) * hits
                if best is None or cost < best[0]:
                    best = cost, p, v
        return best

    def run(self, s: _MaskSum, order: Sequence[int]) -> tuple[list[tuple[str, _MaskSum]], int]:
        """Each step with the sum after it, an empty one unless it ends a block of
        :data:`TRUTH_BLOCK` or is the last, the path variables first and then the constraints
        solved for the positions ``order``, and the number of terms written."""
        out: list[tuple[str, _MaskSum]] = []
        size = 0

        def add(text: str) -> None:
            if len(out) % TRUTH_BLOCK:
                out[-1] = (out[-1][0], _MaskSum([], {}, []))
            out.append((text, s))

        while s.path and (step := self._next(s)) is not None:
            cost, p, v = step
            size += cost
            quot = {k ^ 1 << p: m for k, m in s.phase.items() if k >> p & 1}
            phase, path = _without(s.phase, p), [x for x in s.path if x not in (p, v)]
            if v is None:
                s = _MaskSum(path, phase, [quot, *s.cons])
                add(f".dual {p}")
            else:
                value = _without(quot, v)
                cons = [_mask_subst(q, v, value) for q in s.cons]
                s = _MaskSum(path, _mask_subst(phase, v, value), cons)
                add(f".piv {p} {v}")
        todo, moved = list(order), not s.path
        while moved:
            moved = False
            for v in list(todo):
                i = next((i for i, q in enumerate(s.cons) if self.unit(q, v)), None)
                if i is None:
                    continue
                row, value = s.cons[i], _without(s.cons[i], v)
                cons = [_mask_subst(q, v, value) for j, q in enumerate(s.cons) if j != i]
                rows = [_mask_subst(q, v, value) for q in s.rows]
                size += len(value) * sum(k >> v & 1 for q in (*s.cons, *s.rows) for k in q)
                phase = _mask_subst(s.phase, v, value)
                s = _MaskSum([], phase, [q for q in cons if q], [*rows, row])
                add(f".solve {v}")
                todo.remove(v)
                moved = True
        return out, size

    def agree(self, s: _MaskSum, t: _MaskSum) -> bool:
        """Whether PSem.finOK holds."""
        if s.path or t.path or any(k for x in (s, t) for q in x.cons for k in q):
            return False
        allowed = []
        for x in (s, t):
            mask = self.full
            for q in x.cons:
                for m in q.values():
                    mask &= self.full ^ m
            allowed.append(mask)
        if allowed[0] != allowed[1]:
            return False

        def cut(q: MaskPoly) -> frozenset[tuple[int, int]]:
            return frozenset((k, m & allowed[0]) for k, m in q.items() if m & allowed[0])

        return {cut(q) for q in s.rows} == {cut(q) for q in t.rows} and not (
            cut(s.phase) or cut(t.phase)
        )


def _blocks(steps: Sequence[tuple[str, _MaskSum]]) -> list[tuple[list[str], _MaskSum]]:
    """The steps in blocks of TRUTH_BLOCK, each with the sum after it."""
    parts = [steps[i : i + TRUTH_BLOCK] for i in range(0, len(steps), TRUTH_BLOCK)]
    return [([text for text, _s in part], part[-1][1]) for part in parts]


def _truth(raw: PathSum, cons: Sequence[F2Poly], ends: Sequence[frozenset[int]]) -> _Truth | None:
    """The cheapest elimination of ``raw`` to the constraints ``cons`` with truth tables over
    the boundary variables ``ends`` or those occurring together; None when ``raw`` has
    constraints or a coefficient other than 1/2, or no choice ends on ``cons``."""
    if raw.amps or raw.constraints or any(c != Fraction(1, 2) for c in raw.phase.terms.values()):
        return None
    bnd = frozenset(raw.boundary)
    joint = frozenset(v for m in raw.phase.terms if len(m & bnd) >= 2 for v in m & bnd)
    best: _Truth | None = None
    for free in dict.fromkeys((*ends, joint, *(joint | e for e in ends))):
        if not 0 < len(free) <= TRUTH_VARS:
            continue
        masks = _Masks(sorted(free), sorted((raw.path | bnd) - free))
        order = [masks.pos[v] for v in sorted(bnd - free)]
        start = _MaskSum(sorted(masks.pos[v] for v in raw.path), masks.poly(raw.phase.terms), [])
        goal = _MaskSum([], {}, [masks.poly(q) for q in cons])
        steps, size = masks.run(start, order)
        target, more = masks.run(goal, order)
        size += more + len(start.phase)
        if best is not None and best.size <= size:
            continue
        if not masks.agree(steps[-1][1] if steps else start, target[-1][1] if target else goal):
            continue
        best = _Truth(
            sorted(raw.path),
            masks.free,
            masks.unk,
            _blocks(steps),
            _blocks(target),
            [sorted((sorted(mono) for mono in q), key=lambda x: (len(x), x)) for q in cons],
            sum(not text.startswith(".solve") for text, _s in steps),
            size,
        )
    return best


def _after_truth(raw: PathSum, t: _Truth) -> PathSum:
    """The path sum ``raw`` equals after its table."""
    cons = [frozenset(frozenset(mono) for mono in q) for q in t.cons]
    return PathSum(raw.boundary, set(), PhasePoly(), raw.const, raw.sqrt2 + 2 * t.pairs, cons)


def _truths(
    diagram: Diagram, raws: Sequence[PathSum], reds: Sequence[PathSum], boolean: bool
) -> list[_Truth | None]:
    """The table of each side whose steps write over TRUTH_WORK terms (either side when
    ``boolean``), onto the reduced constraints with the fewest terms."""
    ends = _ends(diagram, raws[0].boundary)
    goals = [
        [q for q in red.constraints if q]
        for red in reds
        if not red.path and not red.amps and not red.phase.terms
    ]
    if not goals:
        return [None, None]
    goal = min(goals, key=lambda qs: sum(map(len, qs)))
    return [
        _truth(raw, goal, ends)
        if boolean
        or _work(raw, red, _elimination_order(red.constraints, red.boundary)) > TRUTH_WORK
        else None
        for raw, red in zip(raws, reds, strict=True)
    ]


def _work(raw: PathSum, red: PathSum, order: Sequence[int]) -> int:
    """The number of terms the substitutions of ``red``'s trace and of the canonical steps at
    ``order`` write."""
    from archytaszx.algebra.pathsum import f2_substitute

    if raw.amps:
        return 0
    phase, total = raw.phase.copy(), 0
    for st in red.trace:
        if st.rule != "hh_pivot" or st.pivot is None or st.value is None:
            continue
        phase.terms = {mono: c for mono, c in phase.terms.items() if st.var not in mono}
        total += len(st.value) * sum(st.pivot in mono for mono in phase.terms)
        phase.substitute(st.pivot, st.value)
    cons = [q for q in red.constraints if q]
    for v in order:
        one = frozenset({v})
        hit = next((q for q in cons if [m for m in q if v in m] == [one]), None)
        if hit is None:
            break
        value = hit - {one}
        total += len(value) * sum(v in m for q in cons if q is not hit for m in q)
        cons = [f2_substitute(q, v, value) for q in cons if q is not hit]
        if total > TRUTH_WORK:
            break
    return total


def _net_data(tag: str) -> str:
    """The path sum of side ``tag``'s network."""
    return f"(netDataD dig{tag} N{tag} (ps{tag}.map Prod.snd))"


_ROW = re.compile(r"⟨\.(\w), \[(.*?)\], \[(.*?)\], (\d+), \d+, \[(.*?)\], (.*)⟩")
"""A listed node: kind, outputs, inputs, digits, own variables and phase polynomial."""


def _plain_round(side: _NetSide, ys: Sequence[int], m: int) -> bool:
    """Whether in the sum of ``side``'s listed one-digit nodes, its pins applied and no term
    normalised, each of ``ys`` is in exactly two terms, both a product of two variables at
    ``m / 2``."""
    root = {int(k): int(v) for k, v in re.findall(r"(\d+) (\d+) \d+", side.table)}
    keys = set(ys)
    seen: dict[int, int] = dict.fromkeys(ys, 0)
    for row in side.rows:
        found = _ROW.fullmatch(row)
        if found is None or found[1] in "BS" or found[4] != "1":
            return False
        outs, ins, own = (_ints(found[i]) for i in (2, 3, 5))
        legs = [side.dig[x][0] for x in outs + ins]
        poly = re.findall(r"\(\[(.*?)\], (\d+)\)", found[6])
        terms = [(_ints(mono), int(c)) for mono, c in poly]
        if found[1] == "X":
            terms += [([x, own[0]], m // 2) for x in legs]
        elif found[1] == "F":
            terms.append((legs, m // 2))
        for mono, c in terms:
            at = [root.get(v, v) for v in mono]
            held = keys.intersection(at)
            if held and (len(held) != 1 or len(set(at)) != 2 or len(at) != 2 or 2 * c != m):
                return False
            for y in held:
                seen[y] += 1
    return bool(side.rows) and all(n == 2 for n in seen.values())


def _half_checks(half: str, pin: str, run: str, m: int, bound: int, large: bool) -> list[str]:
    """The side conditions of a round of halved variables and its ties, whose keys are below
    ``bound``, on the path sum ``run``."""
    if not large:
        check = f"hhsOK {m} {half} {run} && pinsOK {pin} (hhsS {half} {run})"
        return [f"theorem {half}_ok : ({check}) = true := by decide +kernel"]
    after = f"(hhsF {half} {run})"
    goals = {
        f"{half}_keys": f"hhsK {m} {half} {run}",
        f"{half}_phase": f"hhsP {m} {half} {run}",
        f"{half}_cons": f"hhsC {half} {run}",
        f"{half}_runs": f"(runsEnd {half}.keys (keyed {half} {run})).isEmpty",
        f"{pin}_ord": f"{pin}.ord 0 {bound}",
        f"{pin}_path": f"((pathMask {pin} {after}.path).beq {pin}.mask && "
        f"(pathCount {pin} {after}.path).beq {pin}.size)",
        f"{pin}_cons": f"(consMask {pin} {after}.cons).beq {pin}.mask",
    }
    names = list(goals)
    return [
        *(f"theorem {name} : {goal} = true := by decide +kernel" for name, goal in goals.items()),
        f"theorem {half}_ok : hhsFOK {m} {half} {run} = true :=",
        f"  hhsFOK_of {' '.join(names[:4])}",
        f"theorem {pin}_ok : PinsB {pin} {after} :=",
        f"  .of_masks {bound} {' '.join(names[4:])}",
        "",
    ]


def _batched(
    tag: str, side: _NetSide, m: int, large: bool = False
) -> tuple[list[str], str, list[str]]:
    """:func:`_start` followed by the side's :func:`_batch` rounds, each on the normal form of
    the sum before it, and its table: the lines, with ``start<tag>`` carrying the value over
    all of them; ``large`` reads a round's quotients off one sort (``hhsF``), the first round's
    before any normal form when :func:`_plain_round` holds."""
    lines, data, rewrites = _start(tag, side, m, large)
    if not side.batch and side.truth is None:
        return lines, data, rewrites
    first, simps = _net_data(tag), []
    hhs = "hhsF" if large else "hhsS"
    sound = "hhsF_sound" if large else "hhs_sound"
    for k, (ys, edges) in enumerate(side.batch):
        run, half, pin = f"run{k}{tag}", f"half{k}{tag}", f"tie{k}{tag}"
        steps = ", ".join(side.steps) if k == 0 else ".norm"
        if large and k == 0 and side.table and _plain_round(side, ys, m):
            run = data
        else:
            lines += [
                f"def steps{k}{tag} : List Step := [{steps}]",
                "",
                CHAIN_OPTION,
                f"run_chain {run} {m} steps{k}{tag} {data} {RUN_BLOCK}",
                "",
            ]
            rewrites.append(
                f"run_sound {m} (by norm_num) steps{k}{tag} {data} _ _ {run}_ok, {run}_eq"
            )
            simps.append(f"steps{k}{tag}")
        lines += [
            f"def {half} : RenT := {_pin_table([(y, y) for y in ys], flat=True)}",
            f"def {pin} : RenT := {_pin_table(edges)}",
            "",
            *_half_checks(half, pin, run, m, max((x for x, _ in edges), default=0) + 1, large),
            f"theorem {half}_len : {half}.keys.length = {len(ys)} := by decide +kernel",
            "",
        ]
        half_ok, pin_ok, pins = (
            (f"{half}_ok", f"{pin}_ok", "pinsB_sound")
            if large
            else (*(f"(Bool.and_eq_true_iff.1 {half}_ok).{i}" for i in (1, 2)), "pins_sound")
        )
        rewrites += [
            f"{sound} {m} _ {half} {run} _ {half_ok}, {half}_len",
            f"{pins} {m} _ {pin} ({hhs} {half} {run}) _ {pin_ok}",
        ]
        data = f"(pinsS {pin} ({hhs} {half} {run}))"
        if large:
            more, data, used = _stated(f"tied{k}{tag}", data)
            lines += more
            rewrites += used
    if side.truth is not None:
        more, data, used = _truth_lines(tag, side, m, data)
        lines += more
        rewrites += used
        simps.append(f"steps{len(side.batch)}{tag}")
    total = 2**side.summed_at_once
    top = side.summed_at_once
    lines += [f"set_option exponentiation.threshold {top} in"] if top > EXP_THRESHOLD else []
    lines += [
        f"theorem start{tag} (c : ℂ) (σ : ℕ → ZMod 2) :",
        f"    PSem.val {m} c {first} σ = PSem.val {m} (({total} : ℂ) * c) {data} σ := by",
        f"  rw [{(chr(10) + '    ').join(w + ',' for w in rewrites).rstrip(',')}]",
        "  congr 1",
        *([f"  simp only [{', '.join(simps)}, facs, fac]"] if simps else []),
        "  ring",
        "",
    ]
    return lines, data, [f"start{tag}"]


def _truth_lines(tag: str, side: _NetSide, m: int, data: str) -> tuple[list[str], str, list[str]]:
    """The lines checking side ``tag``'s table, the path sum after it and the rewrites from
    ``data`` to it."""
    t = side.truth
    assert t is not None
    k = len(side.batch)
    pre = [".norm", *([f".perm {t.path}"] if t.path else [])] if k else side.steps
    run, tab = f"run{k}{tag}", f"tab{tag}"
    rows = [(v, _var_mask(v, t.free), 1) for v in t.free]
    rows += [(v, i, 2) for i, v in enumerate(t.unk)]
    full = hex((1 << (1 << len(t.free))) - 1)

    def chain(name: str, blocks: Sequence[tuple[list[str], _MaskSum]]) -> list[str]:
        states = [f"def {name}{i} : MS := {s.text()}" for i, (_t, s) in enumerate(blocks)]
        items = (f"([{', '.join(ts)}], {name}{i})" for i, (ts, _s) in enumerate(blocks))
        return [*states, f"def {name} : List (List MStep × MS) := [{', '.join(items)}]"]

    args = f"{m} {full} {t.free} {t.unk} {tab} elim{tag} goal{tag} cut{tag} {run}"
    lines = [
        f"def steps{k}{tag} : List Step := [{', '.join(pre)}]",
        "",
        CHAIN_OPTION,
        f"run_chain {run} {m} steps{k}{tag} {data} {RUN_BLOCK}",
        "",
        f"def {tab} : RenT := {_tree(sorted(rows))}",
        f"def cut{tag} : List F2 := {t.cons}",
        *chain(f"elim{tag}", t.blocks),
        *chain(f"goal{tag}", t.target),
        "",
        f"theorem {tab}_ok : truthOK {args} = true := by decide +kernel",
        f"theorem {tab}_len : nfac elim{tag} = {t.pairs} := by decide +kernel",
        "",
    ]
    rewrites = [
        f"run_sound {m} (by norm_num) steps{k}{tag} {data} _ _ {run}_ok, {run}_eq",
        f"truth_sound {args.replace(' ', ' _ ', 1)} _ {tab}_ok, {tab}_len",
    ]
    return lines, f"({{ path := [], phase := [], cons := cut{tag}, rows := [] }} : Data)", rewrites


def _start(
    tag: str, side: _NetSide, m: int, stated: bool = False
) -> tuple[list[str], str, list[str]]:
    """The path sum side ``tag``'s steps run on, the lines defining its pin table and the
    rewrites from the network's sum to it; ``stated`` writes the network's sum out as the
    literal ``raw<tag>``."""
    data = _net_data(tag)
    if not side.table:
        return [], data, []
    lines: list[str] = []
    rewrites: list[str] = []
    if stated:
        more, data, rewrites = _stated(f"raw{tag}", data)
        lines += more
    lines += [
        f"def pins{tag} : RenT := {side.table}",
        "",
        f"pins_chain pins{tag} {data} {PIN_BLOCK}"
        if stated
        else f"theorem pins{tag}_ok : pinsOK pins{tag} {data} = true := by decide +kernel",
        "",
    ]
    rewrites.append(
        f"{'pinsB_sound' if stated else 'pins_sound'} {m} _ pins{tag} {data} _ pins{tag}_ok"
    )
    data = f"(pinsS pins{tag} {data})"
    if stated:
        more, data, used = _stated(f"pinned{tag}", data)
        lines += more
        rewrites += used
    return lines, data, rewrites


def _stated(name: str, data: str) -> tuple[list[str], str, list[str]]:
    """The lines writing the path sum ``data`` out as the literal ``name``, the name and the
    rewrite to it."""
    return [f"data_lit {name} {data}", ""], name, [f"{name}_eq"]


def _start_amp(tag: str, side: _NetSide, m: int) -> tuple[list[str], str, list[str]]:
    """:func:`_start` with atoms, through ``pinsA``."""
    data = f"(netDataA dig{tag} N{tag} (ps{tag}.map (·.2.1)) (ps{tag}.map (·.2.2)))"
    if not side.table:
        return [], data, []
    lines = [
        f"def pins{tag} : RenT := {side.table}",
        "",
        f"theorem pins{tag}_ok : pinsOK pins{tag} (releaseAll {data}).s = true := by",
        "  decide +kernel",
        "",
    ]
    return (
        lines,
        f"(pinsA pins{tag} {data})",
        [f"pinsA_sound {m} _ A pins{tag} {data} _ pins{tag}_ok"],
    )


def _net_side(
    diagram: Diagram,
    m: int,
    phases: list[tuple[str, int]],
    label0: int,
    coefs: dict[int, str] | None = None,
    amp: Any = None,
    tabs: dict[int, str] | None = None,
    prefer: Mapping[Any, int] | None = None,
    share: bool = False,
) -> tuple[_NetSide, PathSum]:
    """The network of ``diagram`` over digit variables numbered as from_diagram's: boundary port
    i is label i with its boundary digits, a summed wire is label ``label0 + w``, its digit j
    the class's variable when that is a path variable not yet taken, else a variable from
    PIN_OFFSET; each Z spider's digit j is anchored at the leg through which a search from the
    class's variable first reaches it; the pin steps substitute the other summed digits deepest
    first; ``phases`` collects the phase vectors' Lean bodies and ``coefs`` each weighted
    spider's base coefficient by its phase index; a legless spider takes its own digits as X
    does, a weighted one its turns over a common magnitude. With ``amp`` (a lean_amp.Coefs), a
    weighted spider whose weights are 0 or sqrt(2) times the magnitude takes atoms on its anchor
    digits (Z with legs) or its own digits (X, legless Z) and its coefficient index table by
    phase index in ``tabs``; the side then holds every summed digit and fragment path variable
    and keeps its pins and no steps. A node listed in ``prefer`` takes that phase index when
    its phase vector, coefficient and index table equal the ones already there. With ``share``,
    equal phase vectors without weights have one index."""
    from archytaszx.algebra.pathsum import constant
    from archytaszx.diagram.generators import (
        DIM_BINDER,
        DIM_SPLITTER,
        FOURIER_BOX,
        TRIANGLE,
        TRIANGLE_INVERSE,
        W_NODE,
        X_SPIDER,
        Z_SPIDER,
    )
    from archytaszx.diagram.graph import Direction, NodeId, PortRef
    from archytaszx.semantics.lean_scalar import Rt
    from archytaszx.semantics.pathsum_diagram import _phase_bits, _turns_table, _weights

    lay: dict[str, Any] = {}
    raw = from_diagram(diagram, lay, w_nodes=True, triangles=amp is None, cyclotomic=True)
    if not isinstance(raw, PathSum):
        raise PathSumUnsupported("the network export covers qubit path sums only")
    d: Diagram = lay["diagram"]
    digit: dict[PortRef, list[int]] = lay["digit"]
    names = {
        Z_SPIDER.name: ".Z",
        X_SPIDER.name: ".X",
        FOURIER_BOX.name: ".F",
        DIM_BINDER.name: ".B",
        DIM_SPLITTER.name: ".S",
        W_NODE.name: ".W",
        TRIANGLE.name: ".T",
        TRIANGLE_INVERSE.name: ".Ti",
    }
    bnd = [*d.boundary_outputs, *d.boundary_inputs]
    label: dict[PortRef, int] = {}
    dig: dict[int, list[int]] = {}
    cls: dict[int, int] = {}
    v = 0
    for i, ref in enumerate(bnd):
        label[ref] = i
        dig[i] = list(range(v, v + len(digit[ref])))
        for j, x in enumerate(dig[i]):
            cls[x] = digit[ref][j]
        v += len(digit[ref])
    nb_vars = v
    taken: set[int] = set()
    summed: list[int] = []
    nxt = PIN_OFFSET
    for w, wire in enumerate(sorted(d.wires, key=lambda w: w.sort_key())):
        if wire.a in label or wire.b in label:
            raise PathSumUnsupported("a wire on a boundary port")
        lab = label0 + w
        ds = []
        for cv in digit[wire.a]:
            if cv >= nb_vars and cv not in taken:
                x = cv
                taken.add(cv)
            else:
                x, nxt = nxt, nxt + 1
            ds.append(x)
            cls[x] = cv
        label[wire.a] = label[wire.b] = lab
        dig[lab] = ds
        summed.append(lab)
    owner = {x: (lab, j) for lab, ds in dig.items() for j, x in enumerate(ds)}
    k_of = {lab: len(ds) for lab, ds in dig.items()}
    outs: dict[NodeId, list[int]] = {}
    ins: dict[NodeId, list[int]] = {}
    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        if node.generator_type.name not in names:
            raise PathSumUnsupported(f"node {nid!r} is a {node.generator_type.name}")
        n_o, n_i = len(node.legs(Direction.OUTPUT)), len(node.legs(Direction.INPUT))
        outs[nid] = [label[PortRef(nid, Direction.OUTPUT, j)] for j in range(n_o)]
        ins[nid] = [label[PortRef(nid, Direction.INPUT, j)] for j in range(n_i)]
        if not outs[nid] and not ins[nid] and names[node.generator_type.name] not in (".Z", ".X"):
            raise PathSumUnsupported(f"node {nid!r} has no legs")
    # hyperedges over digit variables: ("z", nid, j) sets and binder pairs
    edges: list[tuple[object, list[int]]] = []
    pair_of: dict[NodeId, tuple[int, int, int]] = {}
    for nid in sorted(d.nodes):
        kind = names[d.nodes[nid].generator_type.name]
        legs = outs[nid] + ins[nid]
        if kind == ".Z" and legs:
            ks = {k_of[lab] for lab in legs}
            if len(ks) != 1:
                raise PathSumUnsupported(f"node {nid!r} joins legs of different dimensions")
            for j in range(ks.pop()):
                edges.append((("z", nid, j), [dig[lab][j] for lab in legs]))
        elif kind in (".B", ".S"):
            whole, (a, b) = (outs[nid][0], ins[nid]) if kind == ".B" else (ins[nid][0], outs[nid])
            pair_of[nid] = (whole, a, b)
            for x, y in zip(dig[whole], dig[b] + dig[a], strict=True):
                edges.append((("b", nid), [x, y]))
    on: dict[int, list[int]] = {}
    for e, (_key, vs) in enumerate(edges):
        for x in vs:
            on.setdefault(x, []).append(e)
    entry: dict[int, int] = {}
    parent: dict[int, int] = {}
    reached: list[int] = []
    for root in sorted({x for x, c in cls.items() if x == c}):
        seen, queue = {root}, [root]
        while queue:
            x = queue.pop(0)
            for e in on.get(x, []):
                if e in entry:
                    continue
                entry[e] = x
                for y in edges[e][1]:
                    if y not in seen:
                        seen.add(y)
                        parent[y] = x
                        reached.append(y)
                        queue.append(y)
    if len(entry) != len(edges):
        raise PathSumUnsupported("a digit constraint not reached from its class's variable")
    anchor = {key: owner[entry[e]][0] for e, (key, _vs) in enumerate(edges)}
    nodes, frags, proofs = [], [], []
    side_atoms: list[list[Any]] = []
    weights: list[sp.Expr] = []
    rows: dict[Any, str] = {}
    numbered = {v: i for i, v in enumerate(phases, 1) if i not in (coefs or {})}
    k_inv = 0
    common = "E σ ownL labsL digL hown hσ _ rfl"
    own_ys = {**lay["fresh"], **lay.get("zdigits", {})}
    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        kind = names[node.generator_type.name]
        os_, is_ = outs[nid], ins[nid]
        legs = os_ + is_
        if kind in (".B", ".S"):
            whole, a, b = pair_of[nid]
            p, q = k_of[a], k_of[b]
            nodes.append(f"⟨{kind}, {os_}, {is_}, {p}, {q}⟩")
            frags.append(f"bFrag digL {whole} {a} {b}")
            rows[nid] = f"⟨{kind}, {os_}, {is_}, {p}, {q}, [{whole}, {a}, {b}], []⟩"
            lemma = "b_frag" if kind == ".B" else "s_frag"
            proofs.append(
                f"{lemma} {common} {p} {q} rfl rfl {whole} {a} {b} rfl rfl {DK} "
                f"{DK} {DK} rfl rfl rfl {m}"
            )
            side_atoms.append([])
            if amp is not None:
                nil = f"atoms_nil A {m} _ _ ({proofs[-1]})"
                proofs[-1] = f"fvalA_of {m} A _ _ _ (by decide) ({nil})"
            continue
        if kind == ".W":
            if any(k_of[lab] != 1 for lab in legs):
                raise PathSumUnsupported(f"node {nid!r} is a W on dimension 2^k, k != 1")
            nodes.append(f"⟨.W, {os_}, {is_}, 1, 0⟩")
            frags.append(f"wFrag digL {os_} {is_[0]}")
            proofs.append(f"wnode_frag {common} rfl {is_[0]} rfl (by decide) {m}")
            side_atoms.append([])
            if amp is not None:
                nil = f"atoms_nil A {m} _ _ ({proofs[-1]})"
                proofs[-1] = f"fvalA_of {m} A _ _ _ (by decide) ({nil})"
            continue
        if kind in (".T", ".Ti"):
            if any(k_of[lab] != 1 for lab in legs):
                raise PathSumUnsupported(f"node {nid!r} is a triangle on dimension 2^k, k != 1")
            nodes.append(f"⟨{kind}, {os_}, {is_}, 1, 0⟩")
            half = "" if kind == ".T" else f"{m // 2} "
            frags.append(f"{'tFrag' if kind == '.T' else 'tiFrag'} {half}digL {os_[0]} {is_[0]}")
            proof = f"{common} {os_[0]} {is_[0]} rfl rfl (by decide) {m}"
            proofs.append(
                f"t_frag {proof}"
                if kind == ".T"
                else f"ti_frag {proof} {half}(by norm_num) (by norm_num)"
            )
            side_atoms.append([])
            continue
        k = k_of[legs[0]] if legs else _phase_bits(nid, node)
        if kind == ".F":
            nodes.append(f"⟨.F, {os_}, {is_}, {k}, 0⟩")
            frags.append(f"fFragD {m} {1 << k} {k} digL {os_[0]} {is_[0]}")
            rows[nid] = f"⟨.F, {os_}, {is_}, {k}, 0, [], []⟩"
            proofs.append(
                f"f_frag_dig {common} {k} rfl {os_[0]} {is_[0]} rfl rfl {DK} {DK} "
                f"rfl rfl {m} {1 << k} {m >> k} (by norm_num) (by norm_num) (by norm_num)"
            )
            side_atoms.append([])
            if amp is not None:
                nil = f"atoms_nil A {m} _ _ ({proofs[-1]})"
                proofs[-1] = f"fvalA_of {m} A _ _ _ (by decide) ({nil})"
            k_inv += k
            continue
        weighted = node.phase is not None and node.phase.is_weighted
        zero: list[int] = []
        extra: list[Any] = []
        if weighted:
            table, zero, extra, mag, mag_k = _weights(nid, node, _dense_ok(nid, 1 << k), True)
            if (any(zero) or extra) and amp is None:
                raise PathSumUnsupported(f"node {nid!r} has weights of different magnitudes")
        big = _by_rule(node, k)
        if not weighted and not big:
            table = _turns_table(nid, node, _dense_ok(nid, 1 << k))
        legless = kind == ".Z" and not legs
        if kind == ".Z" and legs:
            as_ = [anchor[("z", nid, j)] for j in range(k)]
            anchor_vars = [dig[a][j] for j, a in enumerate(as_)]
        else:
            ys = own_ys[nid]
            anchor_vars = ys
        ts: list[int] = []
        if big:
            poly, r_text, s_text = _expr_poly(nid, node, k, anchor_vars, m)
            body = f"((uval ({r_text} : UPoly) v + spv ({s_text} : List (ℕ × ℤ)) v : ℤ) : ℝ)"
            phok = (
                f"(phOK_of_expr {m} (by norm_num) _ {DK} {poly} ({r_text} : UPoly) "
                f"({s_text} : List (ℕ × ℤ)) {DK} _ (fun v => rfl) {DK})"
            )
        else:
            poly, ts = _table_poly(anchor_vars, table, m)
            body = f"(({ts} : List ℕ).getD v 0 : ℕ)"
        ph = 0
        shared = False
        if big or any(ts) or weighted:
            vec = (body, m)
            want = (prefer or {}).get(nid)
            if (
                want is not None
                and 0 < want <= len(phases)
                and phases[want - 1] == vec
                and (weighted or want not in (coefs or {}))
            ):
                ph, shared = want, True
            elif share and not weighted and vec in numbered:
                ph = numbered[vec]
            else:
                phases.append(vec)
                ph = len(phases)
                if not weighted:
                    numbered[vec] = ph
        ts_text = f"({ts if ph else []} : List ℕ)"
        tab = DK if k < TAB_BITS else f"(tableOK_of_tab _ _ _ _ {DK} {DK} {DK})"
        nodes.append(f"⟨{kind}{'W' if weighted else ''}, {os_}, {is_}, {k}, {ph}⟩")
        if kind == ".Z" and legs:
            frag = f"zFragD digL {as_} {legs} {poly}"
            if big:
                proof = (
                    f"z_frag_digP {common} {k} rfl {DK} {DK} {as_} rfl {DK} "
                    f"{legs[0]} {DK} {m} {poly} {phok} {DK} {DK}"
                )
            else:
                proof = (
                    f"z_frag_dig {common} {k} rfl {DK} {DK} {as_} rfl {DK} "
                    f"{legs[0]} {DK} {m} (by norm_num) {poly} {ts_text} (fun v => rfl) "
                    f"{tab} {DK} {DK}"
                )
        else:
            frag = f"xFragD {m} {1 << k} {k} digL {poly} {ys} {os_} {is_}"
            if big:
                proof = (
                    f"x_frag_digP {common} {k} rfl {DK} {DK} {ys} rfl {DK} "
                    f"{DK} {m} {1 << k} {m >> k} (by norm_num) (by norm_num) (by norm_num) "
                    f"{poly} {phok} {DK}"
                )
            else:
                proof = (
                    f"x_frag_dig {common} {k} rfl {DK} {DK} {ys} rfl {DK} "
                    f"{DK} {m} {1 << k} {m >> k} (by norm_num) (by norm_num) (by norm_num) "
                    f"{poly} {ts_text} (fun v => rfl) {tab} {DK}"
                )
            k_inv += k * len(legs)
        if legless:
            proof = f"(val_z_legless E σ _ rfl rfl rfl).trans ({proof})"
        elif not weighted and amp is None:
            at = as_ if kind == ".Z" else ys
            rows[nid] = f"⟨{kind}, {os_}, {is_}, {k}, {ph}, {at}, {poly}⟩"
        node_atoms: list[Any] = []
        if weighted:
            w = sp.Rational(mag.numerator, mag.denominator) * Rt(2) ** mag_k
            sc = _scalars()
            c_text = sc.text(w)
            if coefs is None:
                raise PathSumUnsupported(f"node {nid!r} carries weights and no coefficient table")
            if shared and coefs.get(ph) != c_text:
                raise PathSumUnsupported(f"node {nid!r} shares a phase index of another weight")
            coefs[ph] = c_text
            weights.append(w)
            lemma = "val_zw" if kind == ".Z" else "val_xw"
            if any(zero) or extra:
                from archytaszx.algebra.pathsum import Cyclo
                from archytaszx.semantics.lean_amp import atoms_text
                from archytaszx.semantics.pathsum_diagram import _f2_indicator

                inds = [(Cyclo.rational(0), zero), *extra]
                inds = [(c, t) for c, t in inds if any(t)]
                node_atoms = [(amp.index(c), _f2_indicator(anchor_vars, t)) for c, t in inds]
                tbl = [
                    [j for (j, _f), (_c, t) in zip(node_atoms, inds, strict=True) if t[v]]
                    for v in range(1 << k)
                ]
                if tabs is None:
                    raise PathSumUnsupported(f"node {nid!r} carries atoms and no index table")
                if shared and tabs.get(ph) != str(tbl):
                    raise PathSumUnsupported(f"node {nid!r} shares a phase index of other atoms")
                tabs[ph] = str(tbl)
                frag = f"({frag}).scale ({c_text})"
                if kind == ".Z" and legs:
                    proof = (
                        f"za_frag E σ ownL labsL digL hown hσ _ rfl {k} rfl (by decide) "
                        f"(by decide) {as_} rfl (by decide) {legs[0]} (by decide) (by decide) "
                        f"{m} _ ({c_text}) A {tbl} {atoms_text(node_atoms)} (fun v => rfl) "
                        f"(by decide) ({proof})"
                    )
                else:
                    proof = (
                        f"xa_frag {common} {k} rfl (by decide) (by decide) {ys} rfl (by decide) "
                        f"(by decide) {m} {1 << k} {m >> k} (by norm_num) (by norm_num) "
                        f"(by norm_num) {poly} {ts_text} (fun v => rfl) (by decide) (by decide) "
                        f"({c_text}) A {tbl} {atoms_text(node_atoms)} (fun v => rfl) (by decide)"
                    )
                    if legless:
                        proof = f"(val_zw_legless E σ _ rfl rfl rfl).trans ({proof})"
            else:
                if shared and ph in (tabs or {}):
                    raise PathSumUnsupported(f"node {nid!r} shares a phase index of other atoms")
                frag = f"({frag}).scale ({c_text})"
                proof = (
                    f"w_frag E σ _ _ _ _ _ ({c_text}) ({lemma} E σ _ rfl ({c_text}) "
                    f"(fun v => rfl)) ({proof})"
                )
        if amp is not None and not node_atoms:
            proof = f"atoms_nil A {m} _ _ ({proof})"
        if amp is not None and (kind == ".Z" and legs or not node_atoms):
            proof = f"fvalA_of {m} A _ _ _ (by decide) ({proof})"
        frags.append(frag)
        proofs.append(proof)
        side_atoms.append(node_atoms)
    cur = [x for lab in summed for x in dig[lab]]
    cur += [y for nid in sorted(d.nodes) for y in own_ys.get(nid, [])]
    if amp is not None:
        from archytaszx.semantics.lean_amp import atoms_text

        held0 = list(cur)
        pins = [(x, parent[x]) for x in reversed(reached) if x >= PIN_OFFSET]
        pinned = {x for x, _p in pins} | {x for x, _v in lay["wpins"]}
        if sorted(x for x in cur if x not in pinned) != sorted(raw.path):
            raise PathSumUnsupported("the pinned network keeps other path variables")
        c, kc = constant(d.scalar.to_sympy())
        side = _NetSide(
            raw,
            nodes,
            frags,
            proofs,
            summed,
            sorted(dig),
            dig,
            k_of,
            len(bnd),
            nb_vars,
            k_inv,
            [],
            _const_model(c, kc),
            weights,
            [atoms_text(a) for a in side_atoms],
            side_atoms,
            pins,
            held0,
            [],
            list(lay["wpins"]),
        )
        return side, raw
    steps: list[str] = []
    pairs = [(x, parent[x]) for x in reversed(reached) if x >= PIN_OFFSET]
    gone = {x for x, _p in pairs} | {x for x, _v in lay["wpins"]}
    for x, p in pairs:
        if len(pairs) <= PIN_TABLE:
            steps += [f".front {x}", f".pin [[{p}]]"]
    steps.append(".norm")
    for x, value in lay["wpins"]:
        monos = ", ".join(str(sorted(mono)) for mono in sorted(value, key=sorted))
        steps += [f".front {x}", f".pin [{monos}]"]
    held = len(cur)
    cur = [x for x in cur if x not in gone]
    if held - len(cur) != len(gone) or sorted(cur) != sorted(raw.path):
        raise PathSumUnsupported("the pinned network keeps other path variables")
    if cur:
        steps.append(f".perm {sorted(cur)}")
    c, kc = constant(d.scalar.to_sympy())
    side = _NetSide(
        raw,
        nodes,
        frags,
        proofs,
        summed,
        sorted(dig),
        dig,
        k_of,
        len(bnd),
        nb_vars,
        k_inv,
        steps,
        _const_model(c, kc),
        weights,
        table=_pin_table(pairs) if len(pairs) > PIN_TABLE else "",
        rows=[rows[nid] for nid in sorted(d.nodes)] if len(rows) == len(d.nodes) else [],
    )
    return side, raw


def _table_modulus(diagram: Diagram) -> int:
    """The least common denominator of the phase tables (in turns) of the Z and X spiders of
    ``diagram`` on dimensions 2^k."""
    from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
    from archytaszx.diagram.graph import Direction, PortRef
    from archytaszx.semantics.pathsum_diagram import _bits, _phase_bits, _turns_table, _weights

    out = 1
    for nid in sorted(diagram.nodes):
        node = diagram.nodes[nid]
        if node.generator_type.name not in (Z_SPIDER.name, X_SPIDER.name) or node.phase is None:
            continue
        if node.outputs or node.inputs:
            ref = PortRef(nid, Direction.OUTPUT if node.outputs else Direction.INPUT, 0)
            k = _bits(diagram, ref)
        else:
            k = _phase_bits(nid, node)
        if _by_rule(node, k):
            rule, entries = _phase_expr(nid, node, k)
            for _, t in rule + entries:
                out = math.lcm(out, t.denominator)
            continue
        table = (
            _weights(nid, node, _dense_ok(nid, 1 << k), True)[0]
            if node.phase.is_weighted
            else _turns_table(nid, node, _dense_ok(nid, 1 << k))
        )
        for t in table:
            out = math.lcm(out, Fraction(t % 1).denominator)
    return out


EXPR_TERMS_MAX = 1 << 16
"""The most terms of a phase polynomial expanded from a phase expression."""


def _phase_expr(
    nid: object, node: Any, k: int
) -> tuple[list[tuple[int, Fraction]], list[tuple[int, Fraction]]]:
    """The phase of an unweighted node on 2^k in turns: its rule as (exponent, coefficient)
    pairs in the index, and its entries as (index, value) pairs."""
    from archytaszx.algebra.phase import INDEX

    phase = node.phase
    if phase is None:
        return [], []
    rule: list[tuple[int, Fraction]] = []
    if phase.stored_rule is not None:
        expr = sp.expand(phase.stored_rule.to_sympy_turns())
        if expr.free_symbols - {INDEX}:
            raise PathSumUnsupported(f"node {nid!r} has a symbolic phase rule")
        poly = sp.Poly(expr, INDEX)
        for (e,), c in sorted(poly.terms()):
            if not c.is_Rational:
                raise PathSumUnsupported(f"node {nid!r} has a phase rule {expr}")
            rule.append((int(e), Fraction(int(c.p), int(c.q))))
    entries = []
    for i, ph in sorted(phase._entries.items()):
        t = ph.to_sympy_turns()
        if not t.is_Rational or not 0 < i < 1 << k:
            raise PathSumUnsupported(f"node {nid!r} has a phase entry {t} at {i}")
        entries.append((i, Fraction(int(t.p), int(t.q))))
    return rule, entries


def _expr_poly(nid: object, node: Any, k: int, ds: list[int], m: int) -> tuple[str, str, str]:
    """The phase of an unweighted node on 2^k expanded over its digit variables ``ds`` (each
    index ``Σ 2^j x_j``, ``x_j^2 = x_j``) as a Poly literal in units of 1 / m, with its rule
    and entries as ``UPoly`` and entry-list literals in units of 1 / m."""
    rule, entries = _phase_expr(nid, node, k)

    def units(t: Fraction) -> int:
        v = t * m
        if v.denominator != 1:
            raise PathSumUnsupported(f"a phase {t} off the 1/{m} grid")
        return int(v)

    def mul(
        a: dict[frozenset[int], int], b: dict[frozenset[int], int]
    ) -> dict[frozenset[int], int]:
        out: dict[frozenset[int], int] = {}
        for ma, ca in a.items():
            for mb, cb in b.items():
                mo = ma | mb
                out[mo] = (out.get(mo, 0) + ca * cb) % m
                if len(out) > EXPR_TERMS_MAX:
                    raise PathSumUnsupported(f"node {nid!r} expands to too many phase terms")
        return {mo: c for mo, c in out.items() if c}

    total: dict[frozenset[int], int] = {}

    def add(q: dict[frozenset[int], int], c: int) -> None:
        for mo, v in q.items():
            total[mo] = (total.get(mo, 0) + c * v) % m

    lin = {frozenset([x]): (1 << j) % m for j, x in enumerate(ds)}
    rs, ss = [], []
    for e, t in rule:
        c = units(t)
        rs.append((e, c))
        q: dict[frozenset[int], int] = {frozenset(): 1}
        for _ in range(e):
            q = mul(lin, q)
        add(q, c)
    for i, t in entries:
        c = units(t)
        ss.append((i, c))
        q = {frozenset(): 1}
        for j, x in enumerate(ds):
            bit = {frozenset([x]): 1} if i >> j & 1 else {frozenset(): 1, frozenset([x]): m - 1}
            q = mul(bit, q)
        add(q, c)
    terms = [
        (sorted(mo), c)
        for mo, c in sorted(total.items(), key=lambda t: (len(t[0]), sorted(t[0])))
        if c % m
    ]
    if len(terms) > EXPR_TERMS_MAX:
        raise PathSumUnsupported(f"node {nid!r} expands to too many phase terms")
    r_text = "[" + ", ".join(f"({e}, {c})" for e, c in rs) + "]"
    s_text = "[" + ", ".join(f"({i}, {c})" for i, c in ss) + "]"
    return _poly_text(terms), r_text, s_text


def _weights_text(side: _NetSide) -> str:
    """The product of a side's weighted spiders' base coefficients, each followed by ``*``."""
    sc = _scalars()
    return "".join(f"{sc.text(w)} * " for w in side.weights)


def _dig_tree(es: Sequence[tuple[int, list[int]]]) -> str:
    """The balanced `DigT` literal of the key-sorted digit table `es`."""
    if not es:
        return ".leaf"
    m = len(es) // 2
    k, v = es[m]
    return f"(.node {_dig_tree(es[:m])} {k} {v} {_dig_tree(es[m + 1 :])})"


def _digit_table(tag: str, side: _NetSide) -> list[str]:
    """``dig<tag>`` read off one packed number, else the empty list: every label one digit, the
    labels the boundary and one run."""
    nb, labs = side.boundary, side.labels
    off = labs[nb] if len(labs) > nb else nb
    if labs != [*range(nb), *range(off, off + len(labs) - nb)]:
        return []
    if any(len(side.dig[lab]) != 1 for lab in labs):
        return []
    digits = [side.dig[lab][0] for lab in labs]
    w = max(digits, default=0).bit_length() or 1
    packed = int("".join(format(x, f"0{w}b") for x in reversed(digits)) or "0", 2)
    return [
        f"def digW{tag} : ℕ := 0x{packed:x}",
        f"def dig{tag} (l : ℕ) : List ℕ := digP {w} {nb} {off} digW{tag} l",
    ]


def _own_lines(tag: str, side: _NetSide, packed: bool = False) -> list[str]:
    """The owner table, labels, digit table and its search tree of one side, the tree's agreement
    with the table and their ownOK fact by `ownOK_tabF`; with ``packed`` the digits by
    :func:`_digit_table` where it applies."""
    own = [(x, (lab, j)) for lab in side.labels for j, x in enumerate(side.dig[lab])]
    dig_tbl = [(lab, side.dig[lab]) for lab in side.labels]
    return [
        f"def own{tag} : Own := {own}",
        f"def labs{tag} : List ℕ := {side.labels}",
        f"def digT{tag} : List (ℕ × List ℕ) := {dig_tbl}",
        *(
            (_digit_table(tag, side) if packed else [])
            or [
                f"def digB{tag} : DigT := {_dig_tree(sorted(dig_tbl))}",
                f"def dig{tag} (l : ℕ) : List ℕ := digB{tag}.find l",
            ]
        ),
        "",
        f"theorem dig{tag}OK : digAgree digT{tag} dig{tag} = true := by decide +kernel",
        "",
        f"theorem own{tag}OK : ownOK own{tag} labs{tag} dig{tag} = true :=",
        f"  ownOK_tabF own{tag} labs{tag} digT{tag} dig{tag} (by decide +kernel) dig{tag}OK",
        "",
    ]


def _net_lines(tag: str, side: _NetSide, m: int) -> list[str]:
    """The digit tables, the network, its fragments and the NetPSD facts of one side: each
    node's fact its own theorem, the fragment list in chunks of NODE_CHUNK, each chunk's facts
    one theorem."""
    proofs = [
        p.replace("ownL", f"own{tag}").replace("labsL", f"labs{tag}").replace("digL", f"dig{tag}")
        for p in side.proofs
    ]
    hyp = f"(∀ l ∈ labs{tag}, σ l < 2 ^ (dig{tag} l).length)"
    out = [
        *_own_lines(tag, side),
        (
            f"def N{tag} : Net := ⟨[{', '.join(side.nodes)}], {side.summed}, "
            f"{list(range(side.boundary))}⟩"
        ),
        "",
    ]
    names = []
    for i, (n, f, pr) in enumerate(zip(side.nodes, side.frags, proofs, strict=True)):
        q = f"q{tag}{i}"
        names.append(q)
        out += [
            f"noncomputable def {q} : Node × Frag := ({n}, {f.replace('digL', f'dig{tag}')})",
            "",
            f"theorem nd{tag}{i} (σ : ℕ → ℕ) (hσ : {hyp}) :",
            f"    ArchytasZX.val E σ {q}.1 = fval {m} {q}.2 (dbits own{tag} σ) := by",
            f"  have hown := own{tag}OK",
            f"  exact {pr}",
            "",
        ]
    chunks = [names[k : k + NODE_CHUNK] for k in range(0, len(names), NODE_CHUNK)] or [[]]
    for j, ch in enumerate(chunks):
        body = "[" + ", ".join(ch) + "]" if ch else "([] : List (Node × Frag))"
        out += [f"noncomputable def ps{tag}c{j} : List (Node × Frag) := {body}", ""]
        first = names.index(ch[0]) if ch else 0
        out += [
            f"theorem ch{tag}{j} : ∀ p ∈ ps{tag}c{j}, ∀ σ, {hyp} →",
            f"    ArchytasZX.val E σ p.1 = fval {m} p.2 (dbits own{tag} σ) := by",
            "  intro p hp",
            f"  simp only [ps{tag}c{j}, List.mem_cons, List.not_mem_nil, or_false] at hp",
        ]
        if ch:
            out += [
                f"  rcases hp with {' | '.join('rfl' for _ in ch)}",
                f"  exacts [{', '.join(f'nd{tag}{first + k}' for k in range(len(ch)))}]",
            ]
        out.append("")
    parts = [f"ps{tag}c{j}" for j in range(len(chunks))]
    joined = parts[-1]
    for part in reversed(parts[:-1]):
        joined = f"{part} ++ ({joined})"
    out += [f"noncomputable def ps{tag} : List (Node × Frag) := {joined}", ""]
    node = ["  node := by", "    intro p hp"]
    if len(parts) > 1:
        node += [
            f"    simp only [ps{tag}, List.mem_append] at hp",
            f"    rcases hp with {' | '.join('h' for _ in parts)}",
            f"    exacts [{', '.join(f'ch{tag}{j} p h' for j in range(len(parts)))}]",
        ]
    else:
        node += [f"    exact ch{tag}0 p hp"]
    unfold = ", ".join([f"ps{tag}", *parts, *names])
    out += [
        f"theorem net{tag} : NetPSD E N{tag} {m} own{tag} labs{tag} dig{tag} ps{tag} where",
        f"  ownok := own{tag}OK",
        "  nodes := rfl",
        *node,
        "  disj := disjB_pairwise _ (by decide +kernel)",
        f"  dims := dims_tabF E labs{tag} digT{tag} dig{tag} (by decide +kernel) dig{tag}OK",
        f"  cover := cover_of N{tag} (by decide +kernel)",
        f"  sub := sub_of N{tag} labs{tag} (by decide +kernel)",
        "",
        (
            f"theorem c{tag} : (joinAll (ps{tag}.map Prod.snd)).c = "
            f"{_weights_text(side)}(rt 2)⁻¹ ^ {side.sqrt2_inv} := by"
        ),
        "  rw [joinAll_c]",
        f"  simp only [{unfold}, {C_SIMP}]",
        "  ring",
        "",
    ]
    return out


def _listed_lines(tag: str, side: _NetSide, m: int, off: Sequence[int] = ()) -> list[str]:
    """:func:`_net_lines` with every node fact from one check of the node list, over the phase
    table ``PT``, each node at one of the indices ``off`` by its own proof."""
    size = LIST_CHUNK
    chunks = [side.rows[k : k + size] for k in range(0, len(side.rows), size)]
    joined = f"ns{tag}{len(chunks) - 1}"
    for j in reversed(range(len(chunks) - 1)):
        joined = f"ns{tag}{j} ++ ({joined})"
    own, labs, dig = f"own{tag}", f"labs{tag}", f"dig{tag}"
    ruled = [
        i
        for i, n in enumerate(side.nodes)
        if n.startswith(("⟨.Z,", "⟨.X,")) and int(n[:-1].rsplit(", ", 1)[1]) in off
    ]
    own_facts: list[str] = []
    for i in ruled:
        proof = side.proofs[i].replace("ownL", own).replace("labsL", labs).replace("digL", dig)
        own_facts += [
            f"def r{tag}{i} : NS := {side.rows[i]}",
            "",
            f"theorem nd{tag}{i} (σ : ℕ → ℕ) (hσ : ∀ l ∈ {labs}, σ l < 2 ^ ({dig} l).length) :",
            (
                f"    ArchytasZX.val E σ r{tag}{i}.node = fval {m} (r{tag}{i}.frag {m} {dig}) "
                f"(dbits {own} σ) := by"
            ),
            f"  have hown := {own}OK",
            f"  exact {proof}",
            "",
        ]
    sound, rest = "nodes_sound", f"PT_ok ns{tag} {DK}"
    if off:
        facts = "fun _ h => absurd h List.not_mem_nil"
        for i in reversed(ruled):
            facts = f"List.forall_mem_cons.2 ⟨nd{tag}{i}, {facts}⟩"
        listed = ", ".join(f"r{tag}{i}" for i in ruled)
        sound, rest = "nodes_sound_off", f"{list(off)} PT_ok ns{tag} [{listed}] {DK} ({facts}) {DK}"
    checks = [DK] * 5
    split: list[str] = []
    if len(chunks) > 1:
        kept = f"(ns{{}}.filter fun s => decide (s.phi ∉ {list(off)}))"
        for j in range(len(chunks)):
            arg = kept.format(f"{tag}{j}") if off else f"ns{tag}{j}"
            split += [
                f"theorem ns{tag}{j}_ok : NS.allOK {m} {own} {labs} {dig} PT {arg} = true :=",
                "  by decide +kernel",
                "",
            ]
        whole = f"ns{tag}{len(chunks) - 1}_ok"
        for j in reversed(range(len(chunks) - 1)):
            whole = f"NS.allOK_{'filter' if off else 'append'} ns{tag}{j}_ok ({whole})"
        names = " ".join(f"ns{tag}{j}" for j in range(len(chunks)))
        split += [f"disj_chain disj{tag} {m} {dig} ns{tag} {names}", ""]
        for name, claim in (
            ("dims", f"dimsT E {labs} digT{tag}"),
            ("cover", f"allIn (N{tag}.int ++ N{tag}.bnd) (labelsOf N{tag}.nodes)"),
            ("sub", f"allIn {labs} (N{tag}.int ++ N{tag}.bnd)"),
        ):
            split += [f"theorem {name}{tag} : {claim} = true := by decide +kernel", ""]
        checks = [f"({whole})", f"disj{tag}", f"dims{tag}", f"cover{tag}", f"sub{tag}"]
        rest = rest.removesuffix(DK) + checks[0]
    return [
        *_own_lines(tag, side, True),
        *(f"def ns{tag}{j} : List NS := [{', '.join(ch)}]" for j, ch in enumerate(chunks)),
        f"def ns{tag} : List NS := {joined}",
        "",
        (f"def N{tag} : Net := ⟨ns{tag}.map NS.node, {side.summed}, {list(range(side.boundary))}⟩"),
        "",
        f"noncomputable def ps{tag} : List (Node × Frag) := ns{tag}.map (NS.pair {m} {dig})",
        "",
        *own_facts,
        *split,
        f"theorem net{tag} : NetPSD E N{tag} {m} {own} {labs} {dig} ps{tag} where",
        f"  ownok := {own}OK",
        f"  nodes := nodes_fst {m} {dig} ns{tag}",
        (
            f"  node := {sound} E {own} {labs} {dig} {own}OK {m} (by norm_num) PT "
            f"(fun _ => rfl) {rest}"
        ),
        f"  disj := disjF_pairwise _ {checks[1]}",
        f"  dims := dims_tabF E {labs} digT{tag} {dig} {checks[2]} {dig}OK",
        f"  cover := cover_of N{tag} {checks[3]}",
        f"  sub := sub_of N{tag} {labs} {checks[4]}",
        "",
        f"theorem c{tag} : (joinAll (ps{tag}.map Prod.snd)).c = (rt 2)⁻¹ ^ {side.sqrt2_inv} :=",
        f"  (nodes_c {m} {dig} ns{tag}).trans (congrArg _ {DK})",
        "",
    ]


def _phase_table(phases: Sequence[tuple[str, int]], m: int) -> tuple[list[str], list[int]]:
    """The numerators over ``m`` of the phase vectors of :func:`net_env` as one list, and the
    indices of those that are no table over ``m``."""
    rows, off = ["[]"], []
    for i, (body, order) in enumerate(phases, 1):
        ts = body.removeprefix("((").removesuffix(" : List ℕ).getD v 0 : ℕ)")
        listed = order == m and body == f"(({ts} : List ℕ).getD v 0 : ℕ)"
        rows.append(ts if listed else "[]")
        if not listed:
            off.append(i)
    return [
        "/-- Numerators of the phase vectors. -/",
        f"def PTs : List (List ℕ) := [{', '.join(rows)}]",
        "",
        "/-- Numerators of the phase vector `i`. -/",
        "def PT (i : ℕ) : List ℕ := PTs.getD i []",
        "",
    ], off


def _listed_phi(phases: Sequence[tuple[str, int]], m: int, off: Sequence[int]) -> list[str]:
    """The phase vectors of :func:`net_env` read from ``PT``, those at ``off`` as written."""
    rules = [f"  if i = {i} then fun v => {phases[i - 1][0]} / (({m} : ℕ) : ℝ) else" for i in off]
    return [
        "noncomputable def Φ (i : ℕ) : ℕ → ℝ :=",
        *rules,
        f"  fun v => (((PT i).getD v 0 : ℕ) : ℝ) / (({m} : ℕ) : ℝ)",
    ]


def _table_fact(m: int, off: Sequence[int]) -> list[str]:
    """``PT_ok``: the phase vectors of ``E`` but those at ``off`` are the rows of ``PT``."""
    held = f" (h : i ∉ {list(off)})" if off else ""
    steps = ", ".join("if_neg (fun e => h (by simp [e]))" for _ in off)
    head = f"theorem PT_ok (i v : ℕ){held} : E.phase i v = (((PT i).getD v 0 : ℕ) : ℝ) / ({m} : ℕ)"
    if not off:
        return [f"{head} := rfl", ""]
    return [f"{head} := by", "  show Φ i v = _", f"  rw [Φ, {steps}]", ""]


LIST_CHUNK = 200
"""Nodes per definition of a side's node list."""

NODE_CHUNK = 25
"""Nodes per chunk theorem of a NetPSD node fact."""

C_SIMP = (
    "List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, "
    "List.prod_nil, zFragD_c, xFragD_c, fFragD_c, bFrag_c, wFrag_c, tFrag_c, tiFrag_c, "
    "Frag.scale_c, "
    "List.length_cons, List.length_nil"
)
"""The simp set of a side's fragment-constant product after `joinAll_c`."""

DK = "(by decide +kernel)"
"""The side conditions of the Z, X, F, B and S fragment lemmas."""


@dataclass
class NetBody:
    """One network proof's Lean lines (over the shared ``E``), its labels' digit counts and the
    two diagrams' scalars as Lean terms."""

    lines: list[str]
    labs: dict[int, int]
    s_l: str
    s_r: str
    m: int
    head: list[str] = field(default_factory=list)
    tabs: dict[int, str] = field(default_factory=dict)
    sides: tuple[tuple[Diagram, Any, int], ...] = ()
    pre: list[str] = field(default_factory=list)
    """Top-level Lean lines placed ahead of the proof's namespace."""
    phi: str = ""
    """The namespace whose phase vectors ``Φ`` the shared ``E`` takes, when not empty."""
    ph_tab: list[tuple[str, int]] = field(default_factory=list)
    """The phase vector bodies of ``phi``'s indices from 1, over their modulus."""
    table: tuple[list[str], list[int]] | None = None
    """The table ``PT`` of the phase vectors, when a side lists its nodes."""
    large: bool = False
    """Whether the diagrams' literals are read by ``DBridge.bridgeF``."""


@dataclass
class _ZeroPlan:
    """The phase modulus of a pair of zero diagrams and, per side, its trace steps to a
    constraint 1 = 0, or None for a side whose scalar is zero."""

    m: int
    steps: tuple[list[str] | None, list[str] | None]


def _zero_plan(left: Diagram, right: Diagram, m_min: int) -> _ZeroPlan | None:
    """The zero plan of two diagrams each with scalar zero or a network reducing to a
    constraint 1 = 0; None otherwise."""
    m = math.lcm(4, m_min)
    steps: list[list[str] | None] = []
    for d in (left, right):
        raw = from_diagram(d, w_nodes=True)
        if not isinstance(raw, PathSum) or raw.amps:
            return None
        for c in raw.phase.terms.values():
            m = math.lcm(m, c.denominator)
        if simplify(d.scalar.to_sympy()) == 0:
            steps.append(None)
            continue
        red = reduce(raw)
        if ONE not in red.constraints:
            return None
        if any(st.rule in ("omega", "omega_conj") for st in red.trace):
            m = math.lcm(m, 8)
        steps.append([*_steps(raw, red, [], False), ".norm"])
    return _ZeroPlan(m, (steps[0], steps[1]))


def _zero_body(
    left: Diagram,
    right: Diagram,
    name: str,
    phases: list[tuple[str, int]],
    coefs: dict[int, str] | None,
    plan: _ZeroPlan,
) -> NetBody:
    """:func:`net_body` for a zero plan: each network side run to a constraint 1 = 0 and
    ``val_of_zeroOK``, each other side times its zero scalar."""
    m = plan.m
    side_l, _ = _net_side(left, m, phases, 1 << 16, coefs)
    side_r, _ = _net_side(right, m, phases, 1 << 17, coefs)
    if [side_l.k_of[i] for i in range(side_l.boundary)] != [
        side_r.k_of[i] for i in range(side_r.boundary)
    ]:
        raise PathSumUnsupported("the boundary ports carry different dimensions")
    sc = _scalars()
    s_l, s_r = sc.text(side_l.scalar), sc.text(side_r.scalar)
    lines = [*_net_lines("L", side_l, m), *_net_lines("R", side_r, m)]
    rws: list[str] = []
    for tag, side, steps in (("L", side_l, plan.steps[0]), ("R", side_r, plan.steps[1])):
        if steps is None:
            continue
        table, data, pinned = _start(tag, side, m)
        lines += [
            *table,
            f"def steps{tag} : List Step := [{', '.join([*side.steps, *steps])}]",
            "",
            CHAIN_OPTION,
            f"run_chain run{tag} {m} steps{tag} {data} {RUN_BLOCK}",
            "",
        ]
        rws += [
            *pinned,
            f"run_sound {m} (by norm_num) steps{tag} {data} _ _ run{tag}_ok, run{tag}_eq",
            f"PSem.val_of_zeroOK {m} _ run{tag} _ (by decide +kernel)",
        ]
    lines += [
        "/-- The two networks are equal (both zero). -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        "  apply equal_psd2 _ _ netL netR rfl",
        "  intro σ",
        *([f"  rw [{',\n    '.join(rws)}]"] if rws else []),
        "  simp",
        "",
    ]
    return NetBody(
        lines,
        {**side_l.k_of, **side_r.k_of},
        s_l,
        s_r,
        m,
        sides=((left, side_l, 1 << 16), (right, side_r, 1 << 17)),
    )


def _ends(diagram: Diagram, boundary: Sequence[int]) -> list[frozenset[int]]:
    """The input digits and the output digits of ``boundary``."""
    from archytaszx.semantics.pathsum_diagram import _bits

    cut = sum(_bits(diagram, ref) for ref in diagram.boundary_outputs)
    return [frozenset(boundary[cut:]), frozenset(boundary[:cut])]


HALVES = 512
"""Least power of (rt 2)⁻¹ in a closing scalar identity that :func:`net_body` halves."""


def _halves(side: sp.Expr, least: int, name: str) -> tuple[str, sp.Expr, sp.Expr] | None:
    """For a product ``side`` with a power of (rt 2)⁻¹ from ``least`` on: the ``half_pow`` step
    ``name`` joining it to the rational factor, the product of the other factors and ``side``
    after the step."""
    from archytaszx.semantics.lean_scalar import Inv, Rt

    root = Inv(Rt(sp.Integer(2)))
    coef, rest = side.as_coeff_Mul()
    n = sp.sympify(rest.as_powers_dict().get(root, 0))
    if not coef.is_Rational or not coef or not (n.is_Integer and n >= least):
        return None
    k, odd = divmod(int(n), 2)
    top = abs(int(coef.p))
    half = Fraction(top, 1 << k)
    a, b = half.numerator, half.denominator
    other = sp.Mul(sp.Rational(1 if coef > 0 else -1, coef.q), rest / root**n)
    step = f"have {name} := half_pow {k} {odd} {top} {a} {b} (by norm_num) (by decide +kernel)"
    return step, other, other * sp.Rational(a, b) * root**odd


def halved_proof(sc: Any, lhs: sp.Expr, rhs: sp.Expr, least: int) -> str:
    """The proof that ``lhs = rhs``, each side's power of (rt 2)⁻¹ from ``least`` on first joined
    to its rational factor by ``half_pow``."""
    cut_l, cut_r = _halves(lhs, least, "half"), _halves(rhs, least, "halfR")
    if cut_l is None and cut_r is None:
        return str(sc.prove(lhs, rhs))
    small_l, small_r = (cut[2] if cut else e for cut, e in ((cut_l, lhs), (cut_r, rhs)))
    sums = [f"({sc.text(cut_l[1])}) * half + "] if cut_l else []
    ends = [f" - ({sc.text(cut_r[1])}) * halfR"] if cut_r else []
    return "\n".join(
        [
            "by",
            *(f"  {cut[0]}" for cut in (cut_l, cut_r) if cut),
            f"  have small : ({sc.text(small_l)} : ℂ) = {sc.text(small_r)} :=",
            *("    " + ln for ln in sc.prove(small_l, small_r).splitlines()),
            f"  linear_combination {''.join(sums)}small{''.join(ends)}",
        ]
    )


class _CongPlan(NamedTuple):
    """Each side's reduced sum, steps and Lean groups, the substituted boundary variables, the
    phase modulus and the constant phase term in units of its inverse."""

    red: tuple[PathSum, PathSum]
    steps: tuple[list[str], list[str]]
    groups: tuple[str, str]
    m: int
    turn: int


def _cong_checks(m: int, bnd: Sequence[int], k_l: int, k_r: int) -> list[str]:
    """The side conditions of `finalCB_sound` on the sides' runs, one theorem each."""
    done_l, done_r = f"(congsB {m} groupsL runL)", f"(congsB {m} groupsR runR)"
    goals = {
        "congL_ok": f"congsOKB {m} groupsL runL = true",
        "congR_ok": f"congsOKB {m} groupsR runR = true",
        "congs_eq": f"finalEB {bnd} {done_l} {done_r} = true",
        "turnL": f"constK {done_l}.phase = {k_l}",
        "turnR": f"constK {done_r}.phase = {k_r}",
        "agreeLR": f"({bnd} : List ℕ).all"
        " (fun x => decide (List.lookup x ownL = List.lookup x ownR)) = true",
    }
    return [f"theorem {name} : {goal} := by decide +kernel" for name, goal in goals.items()] + [""]


def _group_lines(cong: _CongPlan | None) -> list[str]:
    """The two lists of groups of a :class:`_CongPlan`."""
    if cong is None:
        return []
    left, right = cong.groups
    return [f"def groupsL : List Grp := {left}", f"def groupsR : List Grp := {right}", ""]


def _cong_plan(raw_l: PathSum, raw_r: PathSum, m_min: int) -> _CongPlan | None:
    """The plan of a pair with :func:`~archytaszx.semantics.pathsum_congruence.common_forms`: the
    steps of its reduction, each boundary variable set to its least equal and the groups' digits
    first on the path; else None."""
    from archytaszx.semantics.pathsum_congruence import common_forms

    forms = common_forms(raw_l, raw_r)
    if forms is None:
        return None
    m = math.lcm(8, m_min, *(1 << g.congruence[0] for g in forms[0].groups))
    for ps in (raw_l, raw_r):
        m = math.lcm(m, *(c.denominator for c in ps.phase.terms.values()))
    fresh = 1 + max(v for ps in (raw_l, raw_r) for v in (*ps.path, *ps.boundary))
    steps: list[list[str]] = []
    groups: list[str] = []
    for raw, form in zip((raw_l, raw_r), forms, strict=True):
        order = [v for v in sorted(form.names) if form.names[v] != v]
        path = [y for g in form.groups for y in g.digits]
        steps.append([*_steps(raw, form.reduced, order, False), f".perm {path}", ".norm"])
        rows, at = [], fresh
        for g in form.groups:
            fs = list(range(at, at + len(g.digits)))
            at += len(fs)
            rows.append(
                f"⟨{g.digits}, {_poly_text(g.s)}, {g.factor}, {_poly_text(g.congruence[1])}, {fs}⟩"
            )
        groups.append(f"[{', '.join(rows)}]")
    turn = int(forms[0].phase.get(frozenset(), Fraction(0)) * m) % m
    red = (forms[0].reduced, forms[1].reduced)
    return _CongPlan(red, (steps[0], steps[1]), (groups[0], groups[1]), m, turn)


def net_body(
    left: Diagram,
    right: Diagram,
    name: str,
    phases: list[tuple[str, int]],
    m_min: int = 1,
    coefs: dict[int, str] | None = None,
    prefer: Mapping[Any, int] | None = None,
    batch: bool = False,
) -> NetBody:
    """The lines proving ``Equal E sL NL sR NR`` for the networks of two diagrams of Z, X, F, B
    and S nodes on dimensions 2^k and W nodes on dimension 2, their phase vectors appended to
    ``phases`` (the left side's nodes in ``prefer`` on those phase indices, see
    :func:`_net_side`), phases over a multiple of ``m_min`` (see :func:`export_net`), each side
    zero by its scalar or by a constraint 1 = 0 included, with ``batch`` each side's
    :func:`_batch` rounds before its steps (none when the sums after them do not reduce to one
    canonical form); raises :class:`PathSumUnsupported` outside that class or when the sums do
    not reduce to one canonical form."""
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    raw_l = from_diagram(left, w_nodes=True, triangles=True)
    raw_r = from_diagram(right, w_nodes=True, triangles=True)
    if not isinstance(raw_l, PathSum) or not isinstance(raw_r, PathSum):
        raise PathSumUnsupported("the network export covers qubit path sums only")
    if raw_l.boundary != raw_r.boundary:
        raise PathSumUnsupported("the boundaries differ")
    m_min = math.lcm(m_min, _table_modulus(left), _table_modulus(right))
    parity: tuple[int, list[int]] | None = None
    (batch_l, raw_l), (batch_r, raw_r) = (
        _batch(raw) if batch else ([], raw) for raw in (raw_l, raw_r)
    )
    cong = _cong_plan(raw_l, raw_r, m_min) if batch else None
    order: list[int] = []
    boolean = False
    try:
        try:
            if cong is not None:
                (red_l, red_r), (steps_l, steps_r), m = cong.red, cong.steps, cong.m
            else:
                red_l, red_r, order, boolean, m, steps_l, steps_r = _plan(
                    raw_l, raw_r, m_min, support=True, ends=_ends(left, raw_l.boundary)
                )
        except _LiftRaises as held:
            m, k_p, order_p, steps_l, steps_r = _parity_plan(raw_l, raw_r, held, m_min)
            red_l, red_r, boolean, parity = held.red_l, held.red_r, False, (k_p, order_p)
    except PathSumUnsupported:
        if batch_l or batch_r:
            return net_body(left, right, name, phases, m_min, coefs, prefer)
        zero = _zero_plan(left, right, m_min)
        if zero is None:
            raise
        return _zero_body(left, right, name, phases, coefs, zero)
    pivots = None if boolean or parity is not None else order
    truths: list[_Truth | None] = [None, None]
    if batch and parity is None and cong is None:
        truths = _truths(left, (raw_l, raw_r), (red_l, red_r), boolean)
        new_l, new_r = (
            raw if t is None else _after_truth(raw, t)
            for raw, t in zip((raw_l, raw_r), truths, strict=True)
        )
        if all(truths):
            raw_l, raw_r = red_l, red_r = new_l, new_r
            boolean, steps_l, steps_r, pivots = False, [], [], None
        elif any(truths):
            try:
                plan = _plan(new_l, new_r, m, support=True, ends=_ends(left, raw_l.boundary))
                raw_l, raw_r = new_l, new_r
                red_l, red_r, order, boolean, m, steps_l, steps_r = plan
                pivots = None if boolean else order
            except (PathSumUnsupported, _LiftRaises):
                truths = [None, None]
    large = cong is not None and len(left.nodes) + len(right.nodes) >= CONG_NODES
    side_l, _ = _net_side(left, m, phases, 1 << 16, coefs, prefer=prefer, share=large)
    side_r, _ = _net_side(right, m, phases, 1 << 17, coefs, share=large)
    side_l.truth, side_r.truth = truths
    if [side_l.k_of[i] for i in range(side_l.boundary)] != [
        side_r.k_of[i] for i in range(side_r.boundary)
    ]:
        raise PathSumUnsupported("the boundary ports carry different dimensions")
    side_l.batch, side_r.batch = batch_l, batch_r
    tab_l, d_l, pin_l = _batched("L", side_l, m, large)
    tab_r, d_r, pin_r = _batched("R", side_r, m, large)
    for side, raw, steps in ((side_l, raw_l, steps_l), (side_r, raw_r, steps_r)):
        if side.summed_at_once:
            side.steps = [".norm", *([f".perm {sorted(raw.path)}"] if raw.path else [])]
        side.steps += _joined(steps) if large else steps
    b_l, b_r = (2**side.summed_at_once for side in (side_l, side_r))
    f_l, f_r = _fac_model(side_l.steps, m), _fac_model(side_r.steps, m)
    bnd = list(range(side_l.bnd_vars))
    checks: list[str] = []
    agree = [
        f"    val_agree {m} _ runL {bnd} _ _ (by decide +kernel) (by decide +kernel)",
        f"      (dbits_agree ownL ownR _ {bnd} (by decide +kernel))]",
    ]
    if cong is not None:
        k_l = k_r = cong.turn
        agree = []
        final = [
            f"  apply finalC_sound {m} (by norm_num) _ _ groupsL groupsR runL runR {bnd} _ _",
            f"    {k_l} {k_r} (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            "    (by decide +kernel) (by decide +kernel)",
            f"    (dbits_agree ownL ownR _ {bnd} (by decide +kernel))",
        ]
        if large:
            checks = _cong_checks(m, bnd, k_l, k_r)
            final = [
                f"  apply finalCB_sound {m} (by norm_num) _ _ groupsL groupsR runL runR {bnd} _ _",
                f"    {k_l} {k_r} congL_ok congR_ok congs_eq turnL turnR",
                f"    (dbits_agree ownL ownR _ {bnd} agreeLR)",
            ]
    elif parity is None:
        k_l, k_r = (_const_turn(red, m, boolean, pivots) for red in (red_l, red_r))
        lemma = "finalS_sound" if pivots is None and _leftover(red_l) else "final_sound"
        final = [
            (
                f"  apply {lemma} {m} "
                f"(by norm_num) _ _ _ _ _ {k_l} {k_r} (by decide +kernel) (by decide +kernel)"
            ),
            "    (by decide +kernel)",
        ]
    else:
        k_l, k_r = parity[0], 0
        final = [
            f"  apply finalP_sound {m} (by norm_num) _ _ {parity[1]} _ _ _ {k_l}",
            "    (by decide +kernel) (by decide +kernel)",
        ]
    sc = _scalars()
    s_l, s_r = sc.text(side_l.scalar), sc.text(side_r.scalar)
    w_l, w_r = sp.Mul(*side_l.weights), sp.Mul(*side_r.weights)
    lhs = f_l * b_l * side_l.scalar * w_l * Inv(Rt(2)) ** side_l.sqrt2_inv * Om(m) ** k_l
    rhs = f_r * b_r * side_r.scalar * w_r * Inv(Rt(2)) ** side_r.sqrt2_inv * Om(m) ** k_r
    proof = halved_proof(sc, lhs, rhs, HALVES)
    c_l = f"({s_l}) * ({_weights_text(side_l)}(rt 2)⁻¹ ^ {side_l.sqrt2_inv})"
    c_r = f"({s_r}) * ({_weights_text(side_r)}(rt 2)⁻¹ ^ {side_r.sqrt2_inv})"
    c_l = f"({b_l} : ℂ) * ({c_l})" if side_l.summed_at_once else c_l
    c_r = f"({b_r} : ℂ) * ({c_r})" if side_r.summed_at_once else c_r
    turn_r = "" if parity is not None else f" * om {m} ^ {k_r}"
    listed = large and bool(side_l.rows or side_r.rows)
    table = _phase_table(phases, m) if listed else None
    lines = [
        *(
            _listed_lines("L", side_l, m, table[1])
            if table and side_l.rows
            else _net_lines("L", side_l, m)
        ),
        *(
            _listed_lines("R", side_r, m, table[1])
            if table and side_r.rows
            else _net_lines("R", side_r, m)
        ),
        *tab_l,
        *tab_r,
        f"def stepsL : List Step := [{', '.join(side_l.steps)}]",
        f"def stepsR : List Step := [{', '.join(side_r.steps)}]",
        "",
        *_group_lines(cong),
        *_fac_lines("L", side_l.steps, m, sc.text(f_l)),
        *_fac_lines("R", side_r.steps, m, sc.text(f_r)),
        f"theorem consts : ({sc.text(f_l)}) * ({c_l}) * om {m} ^ {k_l} =",
        f"    ({sc.text(f_r)}) * ({c_r}){turn_r} := by",
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        *_chain_lines("run", m, d_l, d_r),
        *checks,
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        "  apply equal_psd2 _ _ netL netR rfl",
        "  intro σ",
        "  rw [cL, cR, ← val_smul, ← val_smul,",
        *(f"    {w}," for w in (*pin_l, *pin_r)),
        f"    run_sound {m} (by norm_num) stepsL {d_l} _ _ runL_ok, runL_eq,",
        f"    run_sound {m} (by norm_num) stepsR {d_r} _ _ runR_ok, runR_eq"
        + ("]" if cong is not None else ","),
        *agree,
        *final,
        "  first | (rw [facL, facR]; exact consts) | rw [facL, facR]",
        "",
    ]
    return NetBody(
        lines,
        {**side_l.k_of, **side_r.k_of},
        s_l,
        s_r,
        m,
        sides=((left, side_l, 1 << 16), (right, side_r, 1 << 17)),
        table=table,
        large=large,
    )


CONG_NODES = 100
"""The least nodes of a pair compared by congruences for its proof to list them (`NS`)."""


_NODE = re.compile(r"⟨(\.\w+), \[([\d, ]*)\], \[([\d, ]*)\], (\d+), (\d+)⟩")
"""A network node's text: kind, output labels, input labels, dimension index, phase index."""


def _ints(text: str) -> list[int]:
    """A comma-separated list of naturals."""
    return [int(t) for t in text.split(",") if t.strip()]


@dataclass
class Literal:
    """A diagram's Lean literal ``D<tag>``: its lines, the offset of its wire labels, and the
    renaming ``π`` of its network's summed labels onto the export's (empty when they agree)."""

    lines: list[str]
    off: int
    perm: list[tuple[int, int]]


def _swap(src: Sequence[int], dst: Sequence[int]) -> list[tuple[int, int]]:
    """A permutation of ``src`` and ``dst`` taking ``src[j]`` to ``dst[j]``, as pairs."""
    f = dict(zip(src, dst, strict=True))
    free = [x for x in src if x not in set(dst)]
    for x, y in zip([x for x in dst if x not in f], free, strict=True):
        f[x] = y
    return sorted(f.items())


BRIDGE_WIRES = 128
"""Diagrams of at least this many wires are tied to their network by ``DBridge.bridgeD``."""


def literal(
    tag: str,
    diagram: Diagram,
    nodes: Sequence[str],
    summed: Sequence[int],
    dim_of: Mapping[int, int] | None,
    label0: int,
    labs: str = "labs",
    bnd_labels: Sequence[int] | None = None,
    table: Mapping[int, int] | None = None,
    reads: bool = False,
) -> Literal | None:
    """The Lean ``Diagram`` ``D<tag>`` of ``diagram``, each node's kind, dimension and phase
    indices those of its network node in ``nodes`` (sorted node order, boundary port ``i`` the
    label ``bnd_labels[i]``, ``i`` when None, wire ``j`` the label ``summed[j]`` in sorted wire
    order) and each leg's dimension index ``dim_of`` at its label (0 when None), with
    ``D<tag>_chk`` against ``labs`` and, when the boundary labels are the slots and ``summed`` is
    consecutive, ``D<tag>_net : D<tag>.toNet off = N<tag>``, both from ``DBridge.bridgeD`` when
    ``table`` (the entries of ``labs``) is given and the diagram has at least BRIDGE_WIRES wires,
    by ``DBridge.bridgeF`` with ``reads``; None
    when the network does not label the ports that way."""
    from archytaszx.diagram.graph import Direction, PortRef
    from archytaszx.semantics.lean_net import LIST_SPLIT, LNet, LNode, _bridge_decls, _bridge_plan

    wires = sorted(diagram.wires, key=lambda w: w.sort_key())
    if diagram.bang_boxes or len(diagram.nodes) != len(nodes) or len(wires) != len(summed):
        return None
    bnd = [*diagram.boundary_outputs, *diagram.boundary_inputs]
    slots = list(range(len(bnd))) if bnd_labels is None else list(bnd_labels)
    if len(slots) != len(bnd):
        return None
    label = dict(zip(bnd, slots, strict=True))
    for j, w in enumerate(wires):
        label[w.a] = label[w.b] = summed[j]
    consecutive = bool(summed) and list(summed) == list(range(summed[0], summed[0] + len(summed)))
    off = summed[0] if consecutive else label0
    if off < len(bnd) or any(x < len(bnd) for x in summed):
        return None

    def port(ref: PortRef) -> str:
        out = "true" if ref.direction is Direction.OUTPUT else "false"
        return f"⟨{int(ref.node_id)}, {out}, {ref.index}⟩"

    def dim(lab: int | None) -> int | None:
        if lab is None:
            return None
        return 0 if dim_of is None else dim_of.get(lab)

    out = []
    net_nodes, legs = [], []
    for nid, text in zip(sorted(diagram.nodes), nodes, strict=True):
        m = _NODE.fullmatch(text)
        if m is None:
            return None
        node = diagram.nodes[nid]
        outs, ins = _ints(m.group(2)), _ints(m.group(3))
        want_o = [label.get(PortRef(nid, Direction.OUTPUT, j)) for j in range(len(node.outputs))]
        want_i = [label.get(PortRef(nid, Direction.INPUT, j)) for j in range(len(node.inputs))]
        o_dims, i_dims = [dim(lab) for lab in want_o], [dim(lab) for lab in want_i]
        if outs != want_o or ins != want_i or None in o_dims + i_dims:
            return None
        out.append(f"⟨{int(nid)}, {m.group(1)}, {m.group(4)}, {m.group(5)}, {o_dims}, {i_dims}⟩")
        net_nodes.append(LNode(m.group(1), tuple(outs), tuple(ins), int(m[4]), int(m[5])))
        legs.append(([x or 0 for x in o_dims], [x or 0 for x in i_dims]))
    links = [f"({port(w.a)}, {port(w.b)})" for w in wires]
    d = f"D{tag}"
    lines = [
        f"/-- The engine's diagram of N{tag}. -/",
        f"def {d} : Diagram :=",
        f"  {{ nodes := [{', '.join(out)}],",
        f"    wires := [{', '.join(links)}],",
        f"    outs := [{', '.join(map(port, diagram.boundary_outputs))}],",
        f"    ins := [{', '.join(map(port, diagram.boundary_inputs))}] }}",
        "",
    ]
    perm = [] if consecutive or not summed else _swap(range(off, off + len(summed)), summed)
    straight = (consecutive or not summed) and slots == list(range(len(bnd)))
    if table is not None and straight and (reads or len(wires) >= BRIDGE_WIRES):
        net = LNet(tuple(net_nodes), tuple(summed), tuple(slots))
        plan = _bridge_plan(diagram, net, off, legs, table)
        if plan is not None:
            width, bits, packed, b, dims = plan
            if reads:
                lines += _read_bridge(tag, plan, diagram, off, labs)
                return Literal(lines, off, perm)
            whole = d if max(len(net_nodes), len(wires)) <= LIST_SPLIT else f"({d})"
            args = f"{width} {bits} {b} {off} WB{tag} LT{tag} {d} N{tag} {labs}"
            lines += [
                f"/-- {d}'s wires, packed. -/",
                f"def WB{tag} : ℕ := 0x{packed:x}",
                f"/-- {d}'s dimension index at each label, {b} bits each. -/",
                f"def LT{tag} : ℕ := 0x{dims:x}",
                "",
                *_bridge_decls(tag, plan, whole, off, labs, len(net_nodes), len(wires)),
                "",
                (
                    f"theorem {d}_net : {d}.toNet {off} = N{tag} := "
                    f"(DBridge.bridgeD_ok {args} {d}_bd).2"
                ),
                "",
                (
                    f"theorem {d}_chk : {d}.check {labs} {off} = true := "
                    f"(DBridge.bridgeD_ok {args} {d}_bd).1"
                ),
                "",
            ]
            return Literal(lines, off, perm)
    if straight:
        lines += [f"theorem {d}_net : {d}.toNet {off} = N{tag} := by decide +kernel", ""]
    lines += [f"theorem {d}_chk : {d}.check {labs} {off} = true := by decide +kernel", ""]
    return Literal(lines, off, perm)


def _read_bridge(
    tag: str, plan: tuple[int, int, int, int, int], diagram: Diagram, off: int, labs: str
) -> list[str]:
    """``D<tag>_chk`` and ``D<tag>_net`` by ``DBridge.bridgeF``, the wires, the boundary and the
    dimension indices read from tables of short numbers."""
    from archytaszx.diagram.graph import Direction
    from archytaszx.semantics.lean_cucc import pages
    from archytaszx.semantics.lean_net import _pkey

    width, bits, packed, b, dims = plan
    d, m = f"D{tag}", len(diagram.wires)
    nb = len(diagram.boundary_outputs) + len(diagram.boundary_inputs)
    raw = packed.to_bytes((2 * bits * m + 7) // 8 + 1, "little")

    def wire(j: int) -> int:
        at, shift = divmod(2 * bits * j, 8)
        part = int.from_bytes(raw[at : at + (2 * bits + 15) // 8], "little")
        return (part >> shift) % (1 << (2 * bits))

    ports = [
        _pkey(width, (int(r.node_id), r.direction is Direction.OUTPUT, r.index))
        for r in (*diagram.boundary_outputs, *diagram.boundary_inputs)
    ]
    entries = [(dims >> (b * x)) % (1 << b) for x in (*range(nb), *range(off, off + m))]
    same = len(set(entries)) == 1
    lt = (
        f"(fun _ => {entries[0]})"
        if same
        else f"(fun l => DBridge.rdP {b} LT{tag} (DBridge.slot {nb} {off} l))"
    )
    wf, bf = f"(DBridge.rdP {2 * bits} WB{tag})", f"(DBridge.rdP {bits} BK{tag})"
    leg = f"(DBridge.legF {bits} {off} {nb} {m} {wf} {bf}\n    {lt})"
    facts = [
        ("bl", f"{d}.bnd.length = {nb}"),
        ("wl", f"{d}.wires.length = {m}"),
        ("bb", f"DBridge.goBF {width} {bits} {bf} {d}.bnd 0 = true"),
        ("bw", f"DBridge.goWF {width} {bits} {wf} {d}.wires 0 = true"),
        ("bn", f"DBridge.goNF {width} {leg}\n    {d}.nodes N{tag}.nodes 0 ({nb} + 2 * {m}) = true"),
        ("bt", f"DBridge.labsF {lt} {nb} {off} {m} {labs} = true"),
        ("bi", f"N{tag}.int = (List.range {m}).map ({off} + ·)"),
        ("bs", f"N{tag}.bnd = List.range {nb}"),
    ]
    out = [
        f"/-- {d}'s wires' keys, {2 * bits} bits each. -/",
        f"def WB{tag} : List (List ℕ) := {pages([wire(j) for j in range(m)], 2 * bits)}",
        "",
        f"/-- {d}'s boundary keys, {bits} bits each. -/",
        f"def BK{tag} : List (List ℕ) := {pages(ports, bits)}",
        "",
    ]
    if not same:
        out += [
            f"/-- {d}'s dimension index at each label, {b} bits each. -/",
            f"def LT{tag} : List (List ℕ) := {pages(entries, b)}",
            "",
        ]
    for nm, st in facts:
        out += [f"theorem {d}_{nm} : {st} := by decide +kernel", ""]
    names = " ".join(f"{d}_{nm}" for nm, _ in facts)
    return [
        *out,
        f"theorem {d}_bd : {d}.check {labs} {off} = true ∧ {d}.toNet {off} = N{tag} :=",
        f"  DBridge.bridgeF {wf} {bf}\n    {lt} (by decide) {names}",
        "",
        f"theorem {d}_net : {d}.toNet {off} = N{tag} := {d}_bd.2",
        "",
        f"theorem {d}_chk : {d}.check {labs} {off} = true := {d}_bd.1",
        "",
    ]


def diagram_lines(
    body: NetBody, name: str, reads: bool = False, negated: bool = False
) -> list[str]:
    """The theorem ``name_diagrams``: the ``Equal`` of ``name``, or ``¬ Equal`` when
    ``negated``, restated over ``DEqual`` of the engine's diagrams through ``DEqual_iff``; empty
    when either diagram has no literal (see :func:`literal`, also for ``reads``)."""
    if len(body.sides) != 2:
        return []
    (dl, sl, ol), (dr, sr, orr) = body.sides
    lit_l = literal("L", dl, sl.nodes, sl.summed, sl.k_of, ol, table=body.labs, reads=reads)
    lit_r = literal("R", dr, sr.nodes, sr.summed, sr.k_of, orr, table=body.labs, reads=reads)
    if lit_l is None or lit_r is None or lit_l.perm or lit_r.perm:
        return []
    return [
        *lit_l.lines,
        *lit_r.lines,
        "/-- The theorem on the engine's diagrams, through `DEqual_iff`. -/",
        (
            f"theorem {name}_diagrams : {'¬ ' if negated else ''}DEqual E ({body.s_l}) DL "
            f"({body.s_r}) DR := by"
        ),
        (
            f"  rw [DEqual_iff (o₁ := {lit_l.off}) (o₂ := {lit_r.off}) (L := labs) rfl DL_chk "
            "DR_chk, DL_net, DR_net]"
        ),
        f"  exact {name}",
        "",
    ]


def iso_diagram_lines(body: NetBody, name: str) -> list[str]:
    """The theorem ``name_diagrams`` for a network export whose labels all have dimension index
    0: ``DEqual`` of the engine's diagrams at ``E`` with the label table ``labsD``, through each
    literal's network renamed onto the export's (``iso``) and ``DEqual_of_labs``; empty when
    either diagram has no literal (see :func:`literal`)."""
    if len(body.sides) != 2:
        return []
    lits = [
        literal(tag, d, side.nodes, side.summed, None, label0, "labsD")
        for tag, (d, side, label0) in zip("LR", body.sides, strict=True)
    ]
    if lits[0] is None or lits[1] is None:
        return []
    lit_l, lit_r = lits[0], lits[1]
    labels = sorted(
        {
            x
            for (_d, side, _o), lit in zip(body.sides, (lit_l, lit_r), strict=True)
            for x in (*range(side.boundary), *range(lit.off, lit.off + len(side.summed)))
        }
    )

    def iso(tag: str, s: str, lit: Literal) -> str:
        order = list(range(len(body.sides["LR".index(tag)][1].nodes)))
        return (
            f"(iso E ({s}) (D{tag}.toNet {lit.off}) N{tag} {lit.perm} {order} (by decide +kernel))"
        )

    return [
        f"def labsD : List (ℕ × ℕ) := {[(x, 0) for x in labels]}",
        "",
        *lit_l.lines,
        *lit_r.lines,
        "/-- The theorem on the engine's diagrams, through `iso` and `DEqual_of_labs`. -/",
        (
            f"theorem {name}_diagrams : DEqual {{ E with labs := labsD }} ({body.s_l}) DL "
            f"({body.s_r}) DR :="
        ),
        (f"  DEqual_of_labs (o₁ := {lit_l.off}) (o₂ := {lit_r.off}) (fun _ => rfl) DL_chk DR_chk"),
        f"    (({iso('L', body.s_l, lit_l)}.trans {name}).trans",
        f"      {iso('R', body.s_r, lit_r)}.symm)",
        "",
    ]


def labelled_diagram_lines(
    body: NetBody, name: str, dims: Sequence[Mapping[int, int]]
) -> tuple[list[str], dict[int, int]]:
    """The theorem ``name_diagrams``: ``DEqual`` at ``E`` of the engine's diagrams, each
    literal's legs of dimension index ``dims[side]`` at their network labels, through each
    literal's network renamed onto the export's (``iso``) and ``DEqual_iff``; and the labels of
    the literals' networks with their dimension indices, for ``E``'s table. Empty when either
    diagram has no literal (see :func:`literal`)."""
    if len(body.sides) != 2:
        return [], {}
    lits = [
        literal(tag, d, side.nodes, side.summed, dim, label0)
        for tag, (d, side, label0), dim in zip("LR", body.sides, dims, strict=True)
    ]
    if lits[0] is None or lits[1] is None:
        return [], {}
    lit_l, lit_r = lits[0], lits[1]
    labs: dict[int, int] = {}
    for (_d, side, _o), lit, dim in zip(body.sides, (lit_l, lit_r), dims, strict=True):
        for j, x in enumerate(side.summed):
            labs[lit.off + j] = dim[x]

    def iso(tag: str, s: str, lit: Literal) -> str:
        order = list(range(len(body.sides["LR".index(tag)][1].nodes)))
        return (
            f"(iso E ({s}) (D{tag}.toNet {lit.off}) N{tag} {lit.perm} {order} (by decide +kernel))"
        )

    lines = [
        *lit_l.lines,
        *lit_r.lines,
        "/-- The theorem on the engine's diagrams, through `iso` and `DEqual_iff`. -/",
        f"theorem {name}_diagrams : DEqual E ({body.s_l}) DL ({body.s_r}) DR :=",
        f"  (DEqual_iff (o₁ := {lit_l.off}) (o₂ := {lit_r.off}) (L := labs) rfl DL_chk DR_chk).2",
        f"    (({iso('L', body.s_l, lit_l)}.trans {name}).trans",
        f"      {iso('R', body.s_r, lit_r)}.symm)",
        "",
    ]
    return lines, labs


def net_env(
    phases: Sequence[tuple[str, int]],
    labs: dict[int, int],
    dims: str,
    m: int,
    coefs: Mapping[int, str] | None = None,
    tabs: Mapping[int, str] | None = None,
    table: tuple[list[str], list[int]] | None = None,
) -> list[str]:
    """The shared environment ``E`` of network proofs: ``Δ k`` as ``dims``, the phase vectors,
    phase index 0 the zero vector over ``m``, each label's digit count, and at each index of
    ``coefs`` the coefficient vector ``C ex (Φ i v)``, times the product of ``A`` over the
    indices ``tabs[i][v]`` at an index of ``tabs``, 1 elsewhere; with ``table``
    (:func:`_phase_table`), the vectors read from it and ``PT_ok``."""
    tabs = tabs or {}
    phi = [
        "noncomputable def Φ : ℕ → ℕ → ℝ",
        *(f"  | {i} => fun v => {body} / (({o} : ℕ) : ℝ)" for i, (body, o) in enumerate(phases, 1)),
        f"  | _ => fun v => ((([] : List ℕ).getD v 0 : ℕ) : ℝ) / (({m} : ℕ) : ℝ)",
    ]
    return [
        "/-- Dimension values by digit count. -/",
        f"def Δ (k : ℕ) : ℕ := {dims}",
        "",
        *(table[0] if table else []),
        "/-- Phase vectors in turns. -/",
        *(_listed_phi(phases, m, table[1]) if table else phi),
        "",
        f"def labs : List (ℕ × ℕ) := {sorted(labs.items())}",
        "",
        *(
            [
                "/-- Coefficient vectors. -/",
                "noncomputable def Ψ : ℕ → ℕ → ℂ",
                *(
                    f"  | {i} => fun v => {c} * ex (Φ {i} v)"
                    + (
                        f" * ((({tabs[i]} : List (List ℕ)).getD v []).map A).prod"
                        if i in tabs
                        else ""
                    )
                    for i, c in sorted(coefs.items())
                ),
                "  | _ => fun _ => 1",
                "",
                "noncomputable def E : Env := { dimv := Δ, phase := Φ, labs := labs, coef := Ψ }",
            ]
            if coefs
            else ["noncomputable def E : Env := { dimv := Δ, phase := Φ, labs := labs }"]
        ),
        "",
        *(_table_fact(m, table[1]) if table else []),
    ]


def _anet_split(
    tag: str, side: _NetSide, m: int, proofs: Sequence[str]
) -> tuple[list[str], list[str], str]:
    """The nodes' fragments with atoms and facts of :func:`_anet_lines`, each its own
    declaration, in chunks of NODE_CHUNK: those lines, the ``node`` field and the names that
    unfold the list."""
    hyp = f"(∀ l ∈ labs{tag}, σ l < 2 ^ (dig{tag} l).length)"
    out, names = [], []
    for i, (n, f, a, pr) in enumerate(zip(side.nodes, side.frags, side.atoms, proofs, strict=True)):
        q = f"q{tag}{i}"
        names.append(q)
        triple = f"({n}, {f}, {a})".replace("digL", f"dig{tag}")
        out += [
            f"noncomputable def {q} : Node × Frag × Atoms := {triple}",
            "",
            f"theorem nd{tag}{i} (σ : ℕ → ℕ) (hσ : {hyp}) :",
            f"    ArchytasZX.val E σ {q}.1 = fvalA {m} A {q}.2.1 {q}.2.2 (dbits own{tag} σ) := by",
            f"  have hown := own{tag}OK",
            f"  exact {pr}",
            "",
        ]
    chunks = [names[k : k + NODE_CHUNK] for k in range(0, len(names), NODE_CHUNK)]
    for j, ch in enumerate(chunks):
        out += [
            f"noncomputable def ps{tag}c{j} : List (Node × Frag × Atoms) := [{', '.join(ch)}]",
            "",
            f"theorem ch{tag}{j} : ∀ p ∈ ps{tag}c{j}, ∀ σ, {hyp} →",
            f"    ArchytasZX.val E σ p.1 = fvalA {m} A p.2.1 p.2.2 (dbits own{tag} σ) := by",
            "  intro p hp",
            f"  simp only [ps{tag}c{j}, List.mem_cons, List.not_mem_nil, or_false] at hp",
            f"  rcases hp with {' | '.join('rfl' for _ in ch)}",
            f"  exacts [{', '.join(f'nd{tag}{j * NODE_CHUNK + k}' for k in range(len(ch)))}]",
            "",
        ]
    parts = [f"ps{tag}c{j}" for j in range(len(chunks))]
    joined = parts[-1]
    for part in reversed(parts[:-1]):
        joined = f"{part} ++ ({joined})"
    out += [f"noncomputable def ps{tag} : List (Node × Frag × Atoms) := {joined}", ""]
    node = [
        "    intro p hp",
        f"    simp only [ps{tag}, List.mem_append] at hp",
        f"    rcases hp with {' | '.join('h' for _ in parts)}",
        f"    exacts [{', '.join(f'ch{tag}{j} p h' for j in range(len(parts)))}]",
    ]
    return out, node, ", ".join([f"ps{tag}", *parts, *names])


def _anet_lines(tag: str, side: _NetSide, m: int) -> list[str]:
    """The digit tables, the network, its fragments with atoms and the NetPSDA facts of one
    side, past NODE_CHUNK nodes by :func:`_anet_split` and kernel decisions."""
    triples = ", ".join(
        f"({n}, {f}, {a})" for n, f, a in zip(side.nodes, side.frags, side.atoms, strict=True)
    )
    cases = " | ".join("rfl" for _ in side.nodes)
    proofs = [
        p.replace("ownL", f"own{tag}").replace("labsL", f"labs{tag}").replace("digL", f"dig{tag}")
        for p in side.proofs
    ]
    if len(side.nodes) > NODE_CHUNK:
        frags, node, unfold = _anet_split(tag, side, m, proofs)
        facts = [
            "  disj := disjAB_pairwise _ (by decide +kernel)",
            f"  dims := dims_tabF E labs{tag} digT{tag} dig{tag} (by decide +kernel) dig{tag}OK",
            f"  cover := cover_of N{tag} (by decide +kernel)",
            f"  sub := sub_of N{tag} labs{tag} (by decide +kernel)",
        ]
    else:
        frags = [
            (
                f"noncomputable def ps{tag} : List (Node × Frag × Atoms) := "
                f"[{triples.replace('digL', f'dig{tag}')}]"
            ),
            "",
        ]
        node = [
            "    intro p hp σ hσ",
            f"    have hown := own{tag}OK",
            f"    simp only [ps{tag}, List.mem_cons, List.not_mem_nil, or_false] at hp",
            *([f"    rcases hp with {cases}"] if proofs else []),
            *(f"    · exact {pr}" for pr in proofs),
        ]
        unfold = f"ps{tag}"
        facts = [f"  {k} := by decide" for k in ("disj", "dims", "cover", "sub")]
    return [
        *_own_lines(tag, side),
        (
            f"def N{tag} : Net := ⟨[{', '.join(side.nodes)}], {side.summed}, "
            f"{list(range(side.boundary))}⟩"
        ),
        "",
        *frags,
        f"theorem net{tag} : NetPSDA E N{tag} {m} A own{tag} labs{tag} dig{tag} ps{tag} where",
        f"  ownok := own{tag}OK",
        "  nodes := rfl",
        "  node := by",
        *node,
        *facts,
        "",
        (
            f"theorem c{tag} : (joinAll (ps{tag}.map (·.2.1))).c = "
            f"{_weights_text(side)}(rt 2)⁻¹ ^ {side.sqrt2_inv} := by"
        ),
        "  rw [joinAll_c]",
        f"  simp only [{unfold}, {C_SIMP}]",
        "  ring",
        "",
    ]


def _net_run(side: _NetSide, coefs: Any, together: bool = False) -> Any:
    """The AmpRun of a network side from its held digits, fragment paths and atoms through its
    pins: a pinned digit an atom reads is substituted in the atoms along its pin constraint,
    its parent held first when on the path; with ``together`` more than PIN_TABLE pins of digits
    no atom comes to read go to ``side.table`` and the run starts after them (``pinsA``)."""
    from archytaszx.algebra.pathsum import f2_substitute
    from archytaszx.semantics.lean_amp import AmpRun

    atoms = [a for node in side.node_atoms for a in node]
    run = AmpRun(coefs, list(side.cur0), list(side.held0), atoms)
    pins = side.pins
    read = run.avars()
    for x, p in pins:
        if x in read:
            read.add(p)
    free = [(x, p) for x, p in pins if x not in read]
    if together and len(free) > PIN_TABLE:
        side.table = _pin_table(free)
        pins = [(x, p) for x, p in pins if x in read]
        keys, held = {x for x, _p in free}, run.avars()
        path = [*(v for v in run.held if v not in held), *run.cur]
        run.cur = [v for v in path if v not in keys]
        run.held = [v for v in run.held if v in held]
    run.release()
    for x, p in pins:
        if x in run.avars():
            if p in run.cur:
                rest = [v for v in run.cur if v != p]
                run.inner([f".front {p}"])
                run.steps.append(".hold")
                run.cur, run.held = rest, [p, *run.held]
            run.steps.append(f".asubB {x} [[{p}]]")
            one = frozenset({frozenset({p})})
            run.atoms = [(j, f2_substitute(f, x, one)) for j, f in run.atoms]
            run.release()
        rest = [v for v in run.cur if v != x]
        run.inner([f".front {x}", f".pin [[{p}]]"])
        run.cur = rest
    run.inner([".norm"])
    for x, value in side.wpins:
        run.pin(x, value)
    return run


TABLE_BITS = 12
"""The most boundary digits plus variables left on one side that :func:`table_plan` takes."""

QUARTER_READS = 3
"""The most path variables read by a sum :func:`_sum_quarters` carries out."""


def _sum_quarters(red: Any, run: Any) -> None:
    """[Quarter] in ``red`` and ``run`` on each variable left, lowest first, whose digits read
    at most :data:`QUARTER_READS` path variables, those held first."""
    for y in sorted(red.path):
        terms = [(mono, c) for mono, c in red.phase.terms.items() if y in mono]
        reads = {v for mono, _c in terms for v in mono if v != y and v in red.path}
        carried = red.amp_vars() | {v for c in red.constraints for mono in c for v in mono}
        if (
            not terms
            or len(reads) > QUARTER_READS
            or y in carried | run.avars()
            or y not in run.cur
            or any(4 % c.denominator for _mono, c in terms)
        ):
            continue
        sum_quarter(red, y, terms)
        run.hold(reads)
        run.quarter(y, *red.trace[-1].values)
        run.fold(set(run.cur) | set(run.held))


Tally = list[tuple[int, tuple[int, tuple[int, ...]]]]
"""Counted terms (exponent of zeta_m, coefficient indices), in the order of PSem.tally."""


def table_plan(sides: tuple[Any, Any]) -> list[tuple[Tally, Tally]]:
    """The runs of two path sums with atoms reduced as far as the rules go, and the distinct
    pairs of their tallies (PathSumTable.lean) over the values of the boundary digits; raises
    :class:`PathSumUnsupported` past :data:`TABLE_BITS`."""
    from archytaszx.semantics.lean_amp import reduce_run, tallies

    found = []
    for raw, run in sides:
        red = reduce(raw)
        reduce_run(run, red.trace, True)
        if len(raw.boundary) + len(run.held) + len(run.cur) > TABLE_BITS:
            _sum_quarters(red, run)
        if len(raw.boundary) + len(run.held) + len(run.cur) > TABLE_BITS:
            raise PathSumUnsupported(
                f"{len(raw.boundary)} boundary digits and {len(run.held) + len(run.cur)} left "
                f"variables, over {TABLE_BITS}"
            )
        found.append(tallies(run, red, raw.boundary))
    out: list[tuple[Tally, Tally]] = []
    for pair in zip(*found, strict=True):
        if pair not in out:
            out.append(pair)
    return out


def _table_rows(
    table: Sequence[tuple[Tally, Tally]],
    m: int,
    coefs: Any,
    sc: Any,
    models: tuple[sp.Expr, sp.Expr],
    texts: tuple[str, str],
) -> list[str]:
    """The pairs of tallies ``rows`` and ``rows_eq``: each side's constant (``models``, written
    ``texts``) times its tally's value are equal for every pair."""
    from archytaszx.semantics.lean_scalar import Om, ScalarUnsupported

    def value(tally: Tally) -> sp.Expr:
        return sp.Add(
            *(n * Om(m) ** e * sp.Mul(*(coefs.model(j) for j in js)) for n, (e, js) in tally)
        )

    def literal(tally: Tally) -> str:
        return "[" + ", ".join(f"({n}, {e}, {list(js)})" for n, (e, js) in tally) + "]"

    lines: list[str] = []
    for i, (a, b) in enumerate(table):
        head = [
            f"theorem row{i} : {texts[0]} * tsumV {m} A {literal(a)} =",
            f"    {texts[1]} * tsumV {m} A {literal(b)} := by",
        ]
        if not a and not b:
            lines += [*head, "  simp [tsumV]", ""]
            continue
        if (texts[0], a) == (texts[1], b):
            lines += [*head, "  rfl", ""]
            continue
        lhs, rhs = sp.expand(models[0] * value(a)), sp.expand(models[1] * value(b))
        try:
            proof = halved_proof(sc, lhs, rhs, HALVES)
        except ScalarUnsupported as exc:
            raise PathSumUnsupported(f"no proof at a boundary value: {exc}") from exc
        lines += [
            *head,
            f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
            *("    " + ln for ln in proof.splitlines()),
            (
                "  simp only [tsumV, termV, A, List.map_cons, List.map_nil, List.sum_cons, "
                "List.sum_nil, List.prod_cons, List.prod_nil]"
            ),
            "  push_cast",
            "  linear_combination key",
            "",
        ]
    listed = ", ".join(f"({literal(a)}, {literal(b)})" for a, b in table)
    proof = "".join(f"(List.forall_mem_cons.2 ⟨row{i}, " for i in range(len(table)))
    return [
        *lines,
        "/-- Both sides' tallies at the boundary values. -/",
        f"def rows : List (List (ℕ × Term) × List (ℕ × Term)) := [{listed}]",
        "",
        f"theorem rows_eq : ∀ p ∈ rows, {texts[0]} * tsumV {m} A p.1 =",
        f"    {texts[1]} * tsumV {m} A p.2 :=",
        f"  {proof}List.forall_mem_nil _{'⟩)' * len(table)}",
        "",
    ]


def net_amp_body(
    left: Diagram,
    right: Diagram,
    name: str,
    phases: list[tuple[str, int]],
    coefs: dict[int, str],
    tabs: dict[int, str],
    m_min: int = 1,
    shared: Any = None,
    prefer: Mapping[Any, int] | None = None,
    listed: bool = False,
) -> tuple[NetBody, Any]:
    """The lines proving ``Equal E sL NL sR NR`` for two networks with amplitude atoms (see
    :func:`export_net`), the left side's nodes in ``prefer`` on those phase indices (see
    :func:`_net_side`), and the atoms' coefficients (a lean_amp.Coefs, ``shared`` when
    given); with ``listed``, a side of CONG_NODES nodes or more and no atoms through
    :func:`_lifted`."""
    from archytaszx.semantics.lean_amp import (
        Coefs,
        afac_lines,
        qreqs_lines,
        rational_root,
        reqs_lines,
    )
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    raw_l, raw_r = (from_diagram(x, w_nodes=True, cyclotomic=True) for x in (left, right))
    if not isinstance(raw_l, PathSum) or not isinstance(raw_r, PathSum):
        raise PathSumUnsupported("the network export covers qubit path sums only")
    if raw_l.boundary != raw_r.boundary:
        raise PathSumUnsupported("the boundaries differ")
    m_min = math.lcm(m_min, _table_modulus(left), _table_modulus(right))
    levels = [a.n for r in (raw_l, raw_r) for a, _f in r.amps if rational_root(a) is None]
    m = amp_modulus((raw_l, raw_r), math.lcm(m_min, *levels))
    amp = Coefs(m) if shared is None else shared
    if amp.m != m:
        raise PathSumUnsupported(f"the shared coefficients are over zeta_{amp.m}, not zeta_{m}")
    lift_l, lift_r = (
        _lifted(tag, x, raw, m, phases, 1 << bit, amp) if listed else None
        for tag, x, raw, bit in (("L", left, raw_l, 16), ("R", right, raw_r, 17))
    )
    side_l = (
        lift_l.side if lift_l else _net_side(left, m, phases, 1 << 16, coefs, amp, tabs, prefer)[0]
    )
    side_r = lift_r.side if lift_r else _net_side(right, m, phases, 1 << 17, coefs, amp, tabs)[0]
    if [side_l.k_of[i] for i in range(side_l.boundary)] != [
        side_r.k_of[i] for i in range(side_r.boundary)
    ]:
        raise PathSumUnsupported("the boundary ports carry different dimensions")
    run_l = lift_l.run if lift_l else _net_run(side_l, amp, True)
    run_r = lift_r.run if lift_r else _net_run(side_r, amp, True)
    raw_l = lift_l.raw if lift_l else raw_l
    raw_r = lift_r.raw if lift_r else raw_r
    plan: AmpPlan | None = None
    table: list[tuple[Tally, Tally]] = []
    saved = (run_l.snapshot(), run_r.snapshot(), len(amp.values))
    try:
        plan, _red_l, _red_r = amp_plan(((raw_l, run_l), (raw_r, run_r)))
    except PathSumUnsupported:
        run_l.restore(saved[0])
        run_r.restore(saved[1])
        del amp.values[saved[2] :]
        table = table_plan(((raw_l, run_l), (raw_r, run_r)))
    k_l, k_r = plan.turns if plan is not None else (0, 0)
    sc = _scalars()
    fl_lines, f_l = afac_lines("L", run_l, sc)
    fr_lines, f_r = afac_lines("R", run_r, sc)
    s_l, s_r = sc.text(side_l.scalar), sc.text(side_r.scalar)
    w_l, w_r = (2**x.summed_at_once * sp.Mul(*x.weights) for x in (side_l, side_r))
    lhs = f_l * side_l.scalar * w_l * Inv(Rt(2)) ** side_l.sqrt2_inv * Om(m) ** k_l
    rhs = f_r * side_r.scalar * w_r * Inv(Rt(2)) ** side_r.sqrt2_inv * Om(m) ** k_r
    bnd = list(range(side_l.bnd_vars))
    pins_l, t_l, rw_l = lift_l.start if lift_l else _start_amp("L", side_l, m)
    pins_r, t_r, rw_r = lift_r.start if lift_r else _start_amp("R", side_r, m)
    b_l, b_r = (
        f"({2**x.summed_at_once} : ℂ) * " if x.summed_at_once else "" for x in (side_l, side_r)
    )
    const_l = (
        f"({sc.text(f_l)}) * "
        f"(({s_l}) * ({b_l}{_weights_text(side_l)}(rt 2)⁻¹ ^ {side_l.sqrt2_inv}))"
    )
    const_r = (
        f"({sc.text(f_r)}) * "
        f"(({s_r}) * ({b_r}{_weights_text(side_r)}(rt 2)⁻¹ ^ {side_r.sqrt2_inv}))"
    )
    table_ph = _phase_table(phases, m) if lift_l or lift_r else None
    off = table_ph[1] if table_ph else []
    net_l, net_r = (
        f"net{x}.noAtoms A" if y else f"net{x}" for x, y in (("L", lift_l), ("R", lift_r))
    )
    if plan is None:
        compared = _table_rows(table, m, amp, sc, (lhs, rhs), (const_l, const_r))
        ending = [
            "    facL, facR]",
            f"  exact tfinal {m} (by norm_num) _ _ A _ _ {bnd} _ _ rows",
            f"    (dbits_agree ownL ownR _ {bnd} (by decide +kernel))",
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel) rows_eq",
        ]
    else:
        compared = [
            f"theorem consts : {const_l} * om {m} ^ {k_l} =",
            f"    {const_r} * om {m} ^ {k_r} := by",
            f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
            *("    " + ln for ln in sc.prove(lhs, rhs).splitlines()),
            "  linear_combination key",
            "",
        ]
        ending = [
            f"    valA_agree {m} _ A arunsL {bnd} _ _ (by decide +kernel) (by decide +kernel)",
            "      (by decide +kernel) (by decide +kernel)",
            f"      (dbits_agree ownL ownR _ {bnd} (by decide +kernel))]",
            f"  apply {plan.final} {m} (by norm_num) _ _ A _ _ _ {k_l} {k_r}",
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            "    (by decide +kernel) (by decide +kernel)",
            "  first | (rw [facL, facR]; exact consts) | rw [facL, facR]",
        ]
    firsts = [f"lift{x}" if y else f"c{x}" for x, y in (("L", lift_l), ("R", lift_r))]
    lines = [
        *(_listed_lines("L", side_l, m, off) if lift_l else _anet_lines("L", side_l, m)),
        *(_listed_lines("R", side_r, m, off) if lift_r else _anet_lines("R", side_r, m)),
        f"def stepsL : List AStep := [{', '.join(run_l.steps)}]",
        f"def stepsR : List AStep := [{', '.join(run_r.steps)}]",
        "",
        *fl_lines,
        *fr_lines,
        *reqs_lines("L", run_l, amp, sc, "stepsL"),
        *reqs_lines("R", run_r, amp, sc, "stepsR"),
        *qreqs_lines("L", run_l, sc, "stepsL"),
        *qreqs_lines("R", run_r, sc, "stepsR"),
        *compared,
        *pins_l,
        *pins_r,
        *_chain_lines("aruns", m, t_l, t_r, (len(run_l.steps), len(run_r.steps))),
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        f"  apply equal_psda2 _ _ ({net_l}) ({net_r}) rfl",
        "  intro σ",
        f"  rw [{', '.join(firsts)}, ← valA_smul, ← valA_smul,",
        *(f"    {step}," for step in (*rw_l, *rw_r)),
        "    aruns_eq (by norm_num) reqsL qreqsL arunsL_ok arunsL_eq,",
        "    aruns_eq (by norm_num) reqsR qreqsR arunsR_ok arunsR_eq,",
        *ending,
        "",
    ]
    sides = ((left, side_l, 1 << 16), (right, side_r, 1 << 17))
    body = NetBody(
        lines,
        {**side_l.k_of, **side_r.k_of},
        s_l,
        s_r,
        m,
        sides=sides,
        table=table_ph,
        large=table_ph is not None,
    )
    return body, amp


@dataclass
class _Lifted:
    """A side without atoms summed as a plain path sum: the side, the sum its run starts from,
    that run, and the start lines, state and rewrites in the place of :func:`_start_amp`'s."""

    side: _NetSide
    raw: PathSum
    run: Any
    start: tuple[list[str], str, list[str]]


def _lifted(
    tag: str,
    diagram: Diagram,
    raw: PathSum,
    m: int,
    phases: list[tuple[str, int]],
    label0: int,
    coefs: Any,
) -> _Lifted | None:
    """The side ``tag`` with its nodes listed, its pins in one table and its first [HH] steps in
    rounds; None for one with atoms, under CONG_NODES nodes or with a node :class:`NS` lacks."""
    from archytaszx.semantics.lean_amp import AmpRun

    if raw.amps or len(diagram.nodes) < CONG_NODES:
        return None
    before = len(phases)
    side, _ = _net_side(diagram, m, phases, label0, {}, share=True)
    if not side.rows:
        del phases[before:]
        return None
    side.batch, raw = _batch(raw, reduce(raw).trace)
    lines, data, rewrites = _batched(tag, side, m, True)
    run = AmpRun(coefs, sorted(raw.path), [], [])
    order = [f".perm {run.cur}"] if run.cur else []
    run.inner([*([] if side.batch else side.steps), ".norm", *order])
    total = f"({2**side.summed_at_once} : ℂ) * " if side.batch else ""
    lines += [
        f"theorem lift{tag} (σ : ℕ → ZMod 2) :",
        f"    valA {m} (joinAll ((ps{tag}.map noAtoms).map (·.2.1))).c A (netDataA dig{tag} N{tag}",
        f"      ((ps{tag}.map noAtoms).map (·.2.1)) ((ps{tag}.map noAtoms).map (·.2.2))) σ =",
        f"    valA {m} ({total}(rt 2)⁻¹ ^ {side.sqrt2_inv}) A ⟨{data}, [], []⟩ σ := by",
        f"  rw [valA_noAtoms, {', '.join([f'c{tag}', *rewrites])}]",
        f"  exact val_lift {m} _ A {data} σ",
        "",
    ]
    return _Lifted(side, raw, run, (lines, f"(⟨{data}, [], []⟩ : AData)", []))


NET_OPTIONS = [
    "set_option maxRecDepth 100000",
    "set_option maxHeartbeats 4000000",
    "set_option linter.unusedSimpArgs false",
    "set_option linter.unusedTactic false",
]
"""The options of a network proof file."""

DEEP_OPTIONS = [x.replace("maxRecDepth 100000", "maxRecDepth 2000000") for x in NET_OPTIONS]
"""The options of a network proof file with lists above LIST_SPLIT entries."""

CHAIN_BLOCK = 20
"""The steps between two checkpoints of run_chain and aruns_chain (ArchytasZX/PathSumChain)."""

RUN_BLOCK = 4
"""The steps between two checkpoints of the run_chain and aruns_chain of a side's reduction."""

PIN_BLOCK = 512
"""The path variables and the constraints checked by one theorem of pins_chain."""

LONG_RUN = 300
"""The most steps of a network side with atoms checked in blocks of RUN_BLOCK."""

LONG_BLOCK = 16
"""The steps between two checkpoints of a network side's aruns_chain past LONG_RUN steps."""

CHAIN_OPTION = "set_option maxHeartbeats 0 in"
"""The line before every run_chain, aruns_chain and qrun_chain command."""


def _chain_lines(
    kind: str, m: int, start_l: str, start_r: str, steps: tuple[int, int] = (0, 0)
) -> list[str]:
    """The run_chain (``kind`` "run"), aruns_chain ("aruns") or qrun_chain ("qrun") commands stating
    ``{kind}L_ok``, ``{kind}L_eq``, ``{kind}R_ok`` and ``{kind}R_eq`` for ``stepsL`` from
    ``start_l`` and ``stepsR`` from ``start_r``, in blocks of LONG_BLOCK for a side whose count
    in ``steps`` is past LONG_RUN."""
    block_l, block_r = (LONG_BLOCK if n > LONG_RUN else RUN_BLOCK for n in steps)
    return [
        CHAIN_OPTION,
        f"{kind}_chain {kind}L {m} stepsL {start_l} {block_l}",
        CHAIN_OPTION,
        f"{kind}_chain {kind}R {m} stepsR {start_r} {block_r}",
        "",
    ]


def net_quarter_body(
    left: Diagram,
    right: Diagram,
    name: str,
    phases: list[tuple[str, int]],
    coefs: dict[int, str],
    m_min: int = 1,
    shared: Any = None,
    prefer: Mapping[Any, int] | None = None,
) -> tuple[NetBody, Any]:
    """The lines proving ``Equal E sL NL sR NR`` for two networks without atoms whose
    reductions take [Quarter] steps (see :func:`export_net`): each side's pin steps on its
    network's sum, then its reduction replayed with atoms from no held variable and no atom; the
    left side's nodes in ``prefer`` on those phase indices (see :func:`_net_side`); and the
    atoms' coefficients (a lean_amp.Coefs, ``shared`` when given)."""
    from archytaszx.semantics.lean_amp import AmpRun, Coefs, afac_lines, qreqs_lines, reqs_lines
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    raw_l, raw_r = from_diagram(left, w_nodes=True), from_diagram(right, w_nodes=True)
    if not isinstance(raw_l, PathSum) or not isinstance(raw_r, PathSum):
        raise PathSumUnsupported("the network export covers qubit path sums only")
    if raw_l.boundary != raw_r.boundary:
        raise PathSumUnsupported("the boundaries differ")
    m_min = math.lcm(m_min, _table_modulus(left), _table_modulus(right))
    m = amp_modulus((raw_l, raw_r), m_min)
    amp = Coefs(m) if shared is None else shared
    if amp.m != m:
        raise PathSumUnsupported(f"the shared coefficients are over zeta_{amp.m}, not zeta_{m}")
    side_l, _ = _net_side(left, m, phases, 1 << 16, coefs, prefer=prefer)
    side_r, _ = _net_side(right, m, phases, 1 << 17, coefs)
    if [side_l.k_of[i] for i in range(side_l.boundary)] != [
        side_r.k_of[i] for i in range(side_r.boundary)
    ]:
        raise PathSumUnsupported("the boundary ports carry different dimensions")
    run_l = AmpRun(amp, sorted(raw_l.path), [], [])
    run_r = AmpRun(amp, sorted(raw_r.path), [], [])
    plan, _red_l, _red_r = amp_plan(((raw_l, run_l), (raw_r, run_r)))
    k_l, k_r = plan.turns
    sc = _scalars()
    p_l, p_r = _fac_model(side_l.steps, m), _fac_model(side_r.steps, m)
    fl_lines, f_l = afac_lines("AL", run_l, sc)
    fr_lines, f_r = afac_lines("AR", run_r, sc)
    s_l, s_r = sc.text(side_l.scalar), sc.text(side_r.scalar)
    w_l, w_r = sp.Mul(*side_l.weights), sp.Mul(*side_r.weights)
    lhs = f_l * p_l * side_l.scalar * w_l * Inv(Rt(2)) ** side_l.sqrt2_inv * Om(m) ** k_l
    rhs = f_r * p_r * side_r.scalar * w_r * Inv(Rt(2)) ** side_r.sqrt2_inv * Om(m) ** k_r
    proof = sc.prove(lhs, rhs)
    bnd = list(range(side_l.bnd_vars))
    tab_l, d_l, pin_l = _start("L", side_l, m)
    tab_r, d_r, pin_r = _start("R", side_r, m)
    lines = [
        *_net_lines("L", side_l, m),
        *_net_lines("R", side_r, m),
        *tab_l,
        *tab_r,
        f"def stepsL : List Step := [{', '.join(side_l.steps)}]",
        f"def stepsR : List Step := [{', '.join(side_r.steps)}]",
        f"def stepsAL : List AStep := [{', '.join(run_l.steps)}]",
        f"def stepsAR : List AStep := [{', '.join(run_r.steps)}]",
        "",
        *_fac_lines("L", side_l.steps, m, sc.text(p_l)),
        *_fac_lines("R", side_r.steps, m, sc.text(p_r)),
        *fl_lines,
        *fr_lines,
        *reqs_lines("AL", run_l, amp, sc, "stepsAL"),
        *reqs_lines("AR", run_r, amp, sc, "stepsAR"),
        *qreqs_lines("AL", run_l, sc, "stepsAL"),
        *qreqs_lines("AR", run_r, sc, "stepsAR"),
        (
            f"theorem consts : ({sc.text(f_l)}) * (({sc.text(p_l)}) * (({s_l}) * "
            f"({_weights_text(side_l)}(rt 2)⁻¹ ^ {side_l.sqrt2_inv}))) * om {m} ^ {k_l} ="
        ),
        (
            f"    ({sc.text(f_r)}) * (({sc.text(p_r)}) * (({s_r}) * "
            f"({_weights_text(side_r)}(rt 2)⁻¹ ^ {side_r.sqrt2_inv}))) * om {m} ^ {k_r} := by"
        ),
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        "  linear_combination key",
        "",
        CHAIN_OPTION,
        f"run_chain runL {m} stepsL {d_l} {CHAIN_BLOCK}",
        CHAIN_OPTION,
        f"run_chain runR {m} stepsR {d_r} {CHAIN_BLOCK}",
        CHAIN_OPTION,
        f"aruns_chain arunL {m} stepsAL ⟨runL, [], []⟩ {CHAIN_BLOCK}",
        CHAIN_OPTION,
        f"aruns_chain arunR {m} stepsAR ⟨runR, [], []⟩ {CHAIN_BLOCK}",
        "",
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        "  apply equal_psd2 _ _ netL netR rfl",
        "  intro σ",
        "  rw [cL, cR, ← val_smul, ← val_smul,",
        *(f"    {w}," for w in (*pin_l, *pin_r)),
        f"    run_sound {m} (by norm_num) stepsL {d_l} _ _ runL_ok, runL_eq,",
        f"    run_sound {m} (by norm_num) stepsR {d_r} _ _ runR_ok, runR_eq,",
        f"    ← valA_nil {m} _ A, ← valA_nil {m} _ A,",
        (
            f"    aruns_sound {m} (by norm_num) A stepsAL ⟨runL, [], []⟩ _ _ reqsAL qreqsAL "
            "arunL_ok, arunL_eq,"
        ),
        (
            f"    aruns_sound {m} (by norm_num) A stepsAR ⟨runR, [], []⟩ _ _ reqsAR qreqsAR "
            "arunR_ok, arunR_eq,"
        ),
        f"    valA_agree {m} _ A arunL {bnd} _ _ (by decide +kernel) (by decide +kernel)",
        "      (by decide +kernel) (by decide +kernel)",
        f"      (dbits_agree ownL ownR _ {bnd} (by decide +kernel))]",
        f"  apply {plan.final} {m} (by norm_num) _ _ A _ _ _ {k_l} {k_r}",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "  rw [facL, facR, facAL, facAR]",
        "  exact consts",
        "",
    ]
    sides = ((left, side_l, 1 << 16), (right, side_r, 1 << 17))
    return NetBody(lines, {**side_l.k_of, **side_r.k_of}, s_l, s_r, m, sides=sides), amp


def _tied(ps: PathSum) -> bool:
    """Whether a constraint of ``ps`` reads a path variable."""
    return any(x in ps.path for con in ps.constraints for mono in con for x in mono)


_PHASE_AT = re.compile(r"(\d+)⟩$")


class _CuccSides(NamedTuple):
    """The two networks of a pair, their phase vectors, label bit counts and scalars."""

    left: _NetSide
    right: _NetSide
    phases: list[tuple[str, int]]
    labs: dict[int, int]
    scalars: tuple[str, str]

    def args(
        self,
    ) -> tuple[
        tuple[list[str], list[int]],
        tuple[list[str], list[int]],
        int,
        tuple[str, str],
        list[tuple[str, int]],
        dict[int, int],
    ]:
        """The arguments of :func:`~archytaszx.semantics.lean_cucc.match`."""
        return (
            (self.left.nodes, self.left.summed),
            (self.right.nodes, self.right.summed),
            self.left.boundary,
            self.scalars,
            self.phases,
            self.labs,
        )


def _phases_shared(diagram: Diagram, m: int) -> tuple[_NetSide, list[tuple[str, int]]]:
    """The network of ``diagram`` over ``m``, equal phase vectors under one index from 1, and
    the distinct vectors."""
    every: list[tuple[str, int]] = []
    side, _ = _net_side(diagram, m, every, 1 << 16)
    own = {vec: i for i, vec in enumerate(dict.fromkeys(every), 1)}
    to = [0, *(own[vec] for vec in every)]
    side.nodes = [_PHASE_AT.sub(lambda t: f"{to[int(t[1])]}⟩", x) for x in side.nodes]
    return side, list(own)


def _cuccaro_sides(left: Diagram, right: Diagram) -> _CuccSides | None:
    """The networks of a pair with the counts of a cuccaro adder instance, None else."""
    from archytaszx.semantics import lean_cucc

    n_out, n_in = len(left.boundary_outputs), len(left.boundary_inputs)
    ports = n_in + n_out
    if lean_cucc.copies(len(left.nodes), ports) is None:
        return None
    if (len(right.boundary_outputs), len(right.boundary_inputs)) != (n_out, n_in):
        return None
    if any(node.phase is not None for node in right.nodes.values()):
        return None
    if _table_modulus(left) != 8:
        return None
    side_l, phases = _phases_shared(left, 8)
    side_r, _ = _net_side(right, 8, [], 1 << 17)
    side_r.nodes = [
        re.sub(r"\d+⟩$", "0⟩", t) if t.startswith(("⟨.X", "⟨.Z")) else t for t in side_r.nodes
    ]
    if side_l.boundary != ports or side_r.boundary != ports:
        return None
    if any(side_l.k_of[x] != side_r.k_of[x] for x in range(ports)):
        return None
    sc = _scalars()
    labs = dict(sorted({**side_l.k_of, **side_r.k_of}.items()))
    scalars = (sc.text(side_l.scalar), sc.text(side_r.scalar))
    return _CuccSides(side_l, side_r, phases, labs, scalars)


def cuccaro_cells(left: Diagram, right: Diagram) -> int | None:
    """The cell count n when ``left`` is the cuccaro adder circuit on n cells and ``right`` the
    two-register adder, by the side conditions of ``CuccInst.inst_lin``; None else."""
    from archytaszx.algebra.pathsum import PathSumError
    from archytaszx.semantics import lean_cucc
    from archytaszx.semantics.lean_scalar import ScalarUnsupported

    try:
        sides = _cuccaro_sides(left, right)
        found = None if sides is None else lean_cucc.match(*sides.args())
    except (PathSumError, ScalarUnsupported, ValueError):
        return None
    return None if found is None else found.n


def export_cuccaro(
    left: Diagram, right: Diagram, name: str = "main", diagrams: bool = False
) -> str | None:
    """The Lean source of ``left = right`` when it is a cuccaro adder instance
    (:func:`~archytaszx.semantics.lean_cucc.proof_lines`), read off the networks; None else."""
    from archytaszx.semantics import lean_cucc
    from archytaszx.semantics.lean_net import LIST_SPLIT

    sides = _cuccaro_sides(left, right)
    lines = None if sides is None else lean_cucc.proof_lines(*sides.args(), name=name)
    if sides is None or lines is None:
        return None
    side_l, side_r, phases, labs, (s_l, s_r) = sides
    m = 8
    body = NetBody(
        lines, labs, s_l, s_r, m, sides=((left, side_l, 1 << 16), (right, side_r, 1 << 17))
    )
    ns = "ArchytasZX.PathSumNetProof"
    return "\n".join(
        [
            "import ArchytasZX.PathSumNetW",
            "import ArchytasZX.CuccLin",
            "",
            "/-!",
            f"# Cuccaro adder proof `{name}` over the networks",
            "",
            "The left network is the chain of adder cells relabelled through `rdT`, the right one",
            "the adder's specification; `CuccInst.inst_lin` gives `Equal` from the checks `s_*`.",
            "-/",
            "",
            f"namespace {ns}",
            "",
            "open ArchytasZX ArchytasZX.PSem ArchytasZX.CuccSpec ArchytasZX.CuccInst",
            "",
            *(NET_OPTIONS if len(left.nodes) <= LIST_SPLIT else DEEP_OPTIONS),
            "",
            *net_env(phases, labs, "2 ^ k", m),
            *lines,
            *(diagram_lines(body, name, reads=True) if diagrams else []),
            f"end {ns}",
            "",
        ]
    )


@same_boundary(PathSumUnsupported)
def export_net(
    left: Diagram, right: Diagram, name: str = "main", diagrams: bool = False, batch: bool = True
) -> str:
    """Lean 4 source proving ``Equal E sL NL sR NR`` for the networks of two diagrams of Z, X,
    F, B and S nodes on dimensions 2^k and W nodes on dimension 2: each network's value is its
    fragments' path sum over digit variables (NetPSD.eval_eq), whose pin steps reach
    from_diagram's variables (a W node's sum constraint pinned at a path variable), then each
    side's reduction steps, the two final sums matched on the boundary digits (val_agree) and
    the final comparison; with ``diagrams``, then ``name_diagrams``, its ``DEqual`` over the
    engine's diagrams (:func:`diagram_lines`); raises :class:`PathSumUnsupported` outside that
    class or when the sums do not reduce to one canonical form."""
    from archytaszx.semantics.lean_literals import table_defs
    from archytaszx.semantics.pathsum_congruence import common_forms

    cuccaro = export_cuccaro(left, right, name, diagrams)
    if cuccaro is not None:
        return cuccaro
    phases: list[tuple[str, int]] = []
    coefs: dict[int, str] = {}
    sides = (left, right)
    raws = [from_diagram(d, w_nodes=True, triangles=True, cyclotomic=True) for d in sides]
    pss = [r for r in raws if isinstance(r, PathSum)]
    if any(
        _tied(r) or not _triangle_amps(r, d)
        for r, d in zip(raws, sides, strict=True)
        if isinstance(r, PathSum)
    ):
        return _export_amp_net(left, right, name, diagrams)
    plain = len(pss) == 2 and not any(r.amps for r in pss)
    if plain and common_forms(*pss) is None and _quartered(*pss):
        return _export_quarter_net(left, right, name, diagrams)
    body = net_body(left, right, name, phases, coefs=coefs, batch=batch)
    support = any("finalS_sound" in ln for ln in body.lines)
    congruences = any("finalC" in ln for ln in body.lines)
    ns = "ArchytasZX.PathSumNetProof"
    lines = [
        "import ArchytasZX.PathSumNetW",
        *(["import ArchytasZX.PathSumSupport"] if support else []),
        *(["import ArchytasZX.PathSumCong"] if congruences else []),
        *(["import ArchytasZX.PathSumNodes", "import ArchytasZX.Lit"] if body.table else []),
        *(
            ["import ArchytasZX.BridgeRead", "import ArchytasZX.PathSumPinBlocks"]
            if body.large
            else []
        ),
        "",
        "/-!",
        f"# Path-sum proof `{name}` over the networks",
        "",
        "Each network's value is its fragments' path sum over digit variables; pin steps",
        "substitute the summed digits of one class into one variable, the reduction steps",
        "follow, and the final comparison gives `Equal`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *NET_OPTIONS,
        "",
        *(["set_option Elab.async false", "set_option linter.all false", ""] if body.large else []),
        *net_env(phases, body.labs, "2 ^ k", body.m, coefs, table=body.table),
        *body.lines,
        *(diagram_lines(body, name, reads=body.large) if diagrams else []),
        f"end {ns}",
        "",
    ]
    text = "\n".join(lines)
    if body.table:
        text = table_defs(text)
    if any(r.amps for r in pss) and len(text) > TRIANGLE_CHARS:
        raise PathSumUnsupported("the proof over triangles is above TRIANGLE_CHARS")
    if len(text) > SIGN_CHARS and any(r.amps and _signed(r) for r in pss):
        raise PathSumUnsupported("the proof over triangles with signs is above SIGN_CHARS")
    return text


def _export_quarter_net(left: Diagram, right: Diagram, name: str, diagrams: bool = False) -> str:
    """:func:`export_net` for networks without atoms whose reductions take [Quarter] steps
    (ArchytasZX/PathSumNetAmp.lean)."""
    phases: list[tuple[str, int]] = []
    coefs: dict[int, str] = {}
    body, amp = net_quarter_body(left, right, name, phases, coefs)
    sc = _scalars()
    lines = [
        "import ArchytasZX.PathSumNetAmp",
        "import ArchytasZX.PathSumChain",
        "",
        "/-!",
        f"# Path-sum proof `{name}` over the networks through [Quarter]",
        "",
        "Each network's value is its fragments' path sum; pin steps substitute the summed digits",
        "of one class into one variable, the reduction steps follow with amplitude atoms from",
        "[Quarter], and the final comparison gives `Equal`.",
        "-/",
        "",
        "namespace ArchytasZX.PathSumNetProof",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *NET_OPTIONS,
        "",
        *amp.lean_def(sc),
        *net_env(phases, body.labs, "2 ^ k", body.m, coefs),
        *body.lines,
        *(diagram_lines(body, name) if diagrams else []),
        "end ArchytasZX.PathSumNetProof",
        "",
    ]
    return "\n".join(lines)


def _export_amp_net(left: Diagram, right: Diagram, name: str, diagrams: bool = False) -> str:
    """:func:`export_net` for networks whose path sums carry amplitude atoms
    (ArchytasZX/PathSumNetAmp.lean)."""
    from archytaszx.semantics.lean_literals import table_defs

    phases: list[tuple[str, int]] = []
    coefs: dict[int, str] = {}
    tabs: dict[int, str] = {}
    try:
        body, amp = net_amp_body(left, right, name, phases, coefs, tabs, listed=True)
    except PathSumUnsupported:
        if max(len(left.nodes), len(right.nodes)) < CONG_NODES:
            raise
        phases, coefs, tabs = [], {}, {}
        body, amp = net_amp_body(left, right, name, phases, coefs, tabs)
    ns = "ArchytasZX.PathSumNetProof"
    sc = _scalars()
    support = any("afinalS_perm" in ln for ln in body.lines)
    table = any("exact tfinal" in ln for ln in body.lines)
    lines = [
        "import ArchytasZX.PathSumNetAmp",
        *(["import ArchytasZX.PathSumSupport"] if support else []),
        *(["import ArchytasZX.PathSumTable"] if table else []),
        *(LARGE_IMPORTS if body.large else []),
        "",
        "/-!",
        f"# Path-sum proof `{name}` over the networks with amplitude atoms",
        "",
        "Each network's value is its fragments' path sum with the summed digits held and the",
        "weighted spiders' atoms; pin steps, atom substitutions, [Average] and the reduction",
        "steps follow, and the final comparison gives `Equal`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem",
        "",
        *NET_OPTIONS,
        "",
        *(["set_option Elab.async false", "set_option linter.all false", ""] if body.large else []),
        *amp.lean_def(sc),
        *net_env(phases, body.labs, "2 ^ k", body.m, coefs, tabs, body.table),
        *body.lines,
        *(diagram_lines(body, name, reads=body.large) if diagrams else []),
        f"end {ns}",
        "",
    ]
    text = "\n".join(lines)
    return table_defs(text) if body.large else text


LARGE_IMPORTS = [
    f"import ArchytasZX.{x}" for x in ("PathSumNodes", "Lit", "BridgeRead", "PathSumPinBlocks")
]
"""The imports of a proof with a side from :func:`_lifted`."""


def _qpoly(q: ModPoly) -> str:
    """A QSem.Poly literal."""
    return "[" + ", ".join(f"({[tuple(t) for t in m]}, {c})" for m, c in q.key()) + "]"


def _qvar(p: int, v: int) -> ModPoly:
    """The variable ``v`` over F_p."""
    return ModPoly(p, {((v, 1),): 1})


@dataclass
class _QNetSide:
    """One diagram's network over Z_p: nodes, fragments, fragment proofs, summed labels, the
    number of boundary labels, the power of ``1 / sqrt p`` in its fragments, its steps, the
    reduced path sum after the pins, and its scalar."""

    nodes: list[str]
    frags: list[str]
    proofs: list[str]
    summed: list[int]
    boundary: int
    inv_root: int
    steps: list[str]
    red: QuditPathSum
    order: list[int]
    scalar: sp.Expr


def _qnet_side(diagram: Diagram, phases: list[tuple[str, int]], sc: Any) -> _QNetSide:
    """The network of ``diagram`` over Z_p, every label of dimension p: boundary port i is label
    i, a summed wire is labelled by its class's variable when that is a path variable not yet
    taken, else by a label from QPIN_OFFSET; each Z spider is anchored at the leg through which a
    search from the class's variable first reaches it; the pin steps set the other summed labels
    to their anchors deepest first, then the trace of the pinned sum's reduction follows."""
    from archytaszx.diagram.generators import FOURIER_BOX, X_SPIDER, Z_SPIDER
    from archytaszx.diagram.graph import Direction, NodeId, PortRef
    from archytaszx.semantics.pathsum_diagram import _qudit_table, _turns_table

    lay: dict[str, Any] = {}
    raw = from_diagram(diagram, lay)
    if not isinstance(raw, QuditPathSum):
        raise PathSumUnsupported("the qudit network export covers odd prime path sums only")
    if raw.atoms or raw.katoms:
        raise PathSumUnsupported("the qudit network export has no atoms")
    p = raw.p
    d: Diagram = lay["diagram"]
    digit: dict[PortRef, list[int]] = lay["digit"]
    names = {Z_SPIDER.name: ".Z", X_SPIDER.name: ".X", FOURIER_BOX.name: ".F"}
    bnd = [*d.boundary_outputs, *d.boundary_inputs]
    label: dict[PortRef, int] = {}
    cls: dict[int, int] = {}
    for ref, ds in digit.items():
        if len(ds) != 1:
            raise PathSumUnsupported(f"a leg of dimension {p}^{len(ds)}")
    for i, ref in enumerate(bnd):
        label[ref] = i
        cls[i] = digit[ref][0]
    nb = len(bnd)
    taken: set[int] = set()
    summed: list[int] = []
    nxt = QPIN_OFFSET
    for wire in sorted(d.wires, key=lambda w: w.sort_key()):
        if wire.a in label or wire.b in label:
            raise PathSumUnsupported("a wire on a boundary port")
        cv = digit[wire.a][0]
        if cv >= nb and cv not in taken:
            x = cv
            taken.add(cv)
        else:
            x, nxt = nxt, nxt + 1
        cls[x] = cv
        label[wire.a] = label[wire.b] = x
        summed.append(x)
    outs: dict[NodeId, list[int]] = {}
    ins: dict[NodeId, list[int]] = {}
    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        if node.generator_type.name not in names:
            raise PathSumUnsupported(f"node {nid!r} is a {node.generator_type.name}")
        if node.phase is not None and node.phase.is_weighted:
            raise PathSumUnsupported(f"node {nid!r} carries weights")
        n_o, n_i = len(node.legs(Direction.OUTPUT)), len(node.legs(Direction.INPUT))
        outs[nid] = [label[PortRef(nid, Direction.OUTPUT, j)] for j in range(n_o)]
        ins[nid] = [label[PortRef(nid, Direction.INPUT, j)] for j in range(n_i)]
        if not outs[nid] and not ins[nid]:
            raise PathSumUnsupported(f"node {nid!r} has no legs")
    zs = [nid for nid in sorted(d.nodes) if names[d.nodes[nid].generator_type.name] == ".Z"]
    on: dict[int, list[NodeId]] = {}
    for nid in zs:
        for x in outs[nid] + ins[nid]:
            on.setdefault(x, []).append(nid)
    entry: dict[NodeId, int] = {}
    parent: dict[int, int] = {}
    reached: list[int] = []
    for root in sorted(x for x, c in cls.items() if x == c):
        seen, queue = {root}, [root]
        while queue:
            x = queue.pop(0)
            for nid in on.get(x, []):
                if nid in entry:
                    continue
                entry[nid] = x
                for y in outs[nid] + ins[nid]:
                    if y not in seen:
                        seen.add(y)
                        parent[y] = x
                        reached.append(y)
                        queue.append(y)
    if len(entry) != len(zs):
        raise PathSumUnsupported("a Z spider not reached from its class's variable")
    xs = [nid for nid in sorted(d.nodes) if names[d.nodes[nid].generator_type.name] == ".X"]
    fresh = dict(zip(xs, sorted(raw.path)[len(raw.path) - len(xs) :], strict=True))
    nodes, frags, proofs = [], [], []
    phase = ModPoly(p)
    cons: list[ModPoly] = []
    path = list(summed)
    inv_root = 0
    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        kind = names[node.generator_type.name]
        os_, is_ = outs[nid], ins[nid]
        legs = os_ + is_
        if kind == ".F":
            if os_[0] == is_[0]:
                raise PathSumUnsupported(f"node {nid!r} is an F on a self-loop")
            nodes.append(f"⟨.F, {os_}, {is_}, 0, 0⟩")
            frags.append(f"fFragQ {p} {os_[0]} {is_[0]}")
            proofs.append(f"f_frag_q (p := {p}) E σ _ rfl rfl {os_[0]} {is_[0]} rfl rfl")
            phase = phase + _qvar(p, os_[0]) * _qvar(p, is_[0])
            inv_root += 1
            continue
        var = entry[nid] if kind == ".Z" else fresh[nid]
        table = _qudit_table(nid, node, [var], p)
        ts = []
        for t in _turns_table(nid, node, p):
            v = (t % 1) * p
            if v.denominator != 1:
                raise PathSumUnsupported(f"node {nid!r} has a phase {t} off the 1/{p} grid")
            ts.append(int(v))
        ph = 0
        if any(ts):
            phases.append((f"(({ts} : List ℕ).getD v 0 : ℕ)", p))
            ph = len(phases)
        ts_text = f"({ts if ph else []} : List ℕ)"
        nodes.append(f"⟨{kind}, {os_}, {is_}, 0, {ph}⟩")
        poly = _qpoly(table)
        phase = phase + table
        if kind == ".Z":
            frags.append(f"zFragQ {p} {var} {legs} {poly}")
            proofs.append(
                f"z_frag_q (p := {p}) E σ hσ _ rfl rfl {var} (by decide) {poly} {ts_text} "
                "(fun v => rfl) (by decide)"
            )
            cons += [_qvar(p, var) + _qvar(p, leg).scale(-1) for leg in legs]
        else:
            frags.append(f"xFragQ {p} {var} {poly} {os_} {is_}")
            proofs.append(
                f"x_frag_q (p := {p}) E σ hσ _ rfl rfl {var} (by decide) {poly} {ts_text} "
                "(fun v => rfl) (by decide)"
            )
            for leg in os_:
                phase = phase + _qvar(p, var) * _qvar(p, leg)
            for leg in is_:
                phase = phase + (_qvar(p, var) * _qvar(p, leg)).scale(-1)
            path.append(var)
            inv_root += len(legs)
    steps: list[str] = []
    for x in reversed(reached):
        if x < QPIN_OFFSET:
            continue
        a = parent[x]
        hit = next(
            (
                q
                for q in cons
                if (c := q.terms.get(((x, 1),), 0))
                and x not in (q + ModPoly(p, {((x, 1),): -c % p})).variables()
                and (q + ModPoly(p, {((x, 1),): -c % p})).scale(-pow(c, -1, p)).terms
                == {((a, 1),): 1}
            ),
            None,
        )
        if hit is None:
            raise PathSumUnsupported(f"no constraint sets the label {x} to {a}")
        cons.remove(hit)
        path.remove(x)
        steps += [f".perm {[x, *path]}", f".pin {a}"]
        value = _qvar(p, a)
        phase = phase.substitute(x, value)
        cons = [q.substitute(x, value) for q in cons]
    steps.append(".norm")
    if sorted(path) != sorted(raw.path):
        raise PathSumUnsupported("the pinned network keeps other path variables")
    sim = QuditPathSum(p, raw.boundary, set(path), phase, raw.const, [q for q in cons if q.terms])
    red = reduce_qudit(sim)
    order = _qudit_order(red.constraints, red.boundary)
    steps += _qudit_steps(sim, red, order)
    scalar = sc.model(d.scalar.to_sympy())
    if sc.opaques:
        raise PathSumUnsupported(f"the scalar {d.scalar} has no exact Lean form")
    return _QNetSide(nodes, frags, proofs, summed, nb, inv_root, steps, red, order, scalar)


def _qnet_lines(tag: str, side: _QNetSide, p: int) -> list[str]:
    """The network, its fragments and its QNetPS facts of one side."""
    pairs = ", ".join(f"({n}, {f})" for n, f in zip(side.nodes, side.frags, strict=True))
    cases = " | ".join("rfl" for _ in side.nodes)
    return [
        (
            f"def N{tag} : Net := ⟨[{', '.join(side.nodes)}], {side.summed}, "
            f"{list(range(side.boundary))}⟩"
        ),
        "",
        f"noncomputable def ps{tag} : List (Node × QFrag) := [{pairs}]",
        "",
        f"theorem net{tag} : QNetPS E N{tag} {p} ps{tag} where",
        "  nodes := rfl",
        "  node := by",
        "    intro q hq σ hσ",
        f"    simp only [ps{tag}, List.mem_cons, List.not_mem_nil, or_false] at hq",
        f"    rcases hq with {cases}",
        *(f"    · exact {pr}" for pr in side.proofs),
        "  disj := by decide",
        "  dims := by decide",
        "  cover := by decide",
        "",
        (
            f"theorem c{tag} : (qjoinAll (ps{tag}.map Prod.snd)).c = "
            f"(rt {p})⁻¹ ^ {side.inv_root} := by"
        ),
        (
            f"  simp only [ps{tag}, List.map_cons, List.map_nil, qjoinAll, QFrag.join, QFrag.unit, "
            "zFragQ, xFragQ, fFragQ, List.length_cons, List.length_nil]"
        ),
        "  ring",
        "",
    ]


def qnet_body(left: Diagram, right: Diagram, name: str, phases: list[tuple[str, int]]) -> NetBody:
    """The lines proving ``Equal E sL NL sR NR`` for the networks of two diagrams of Z, X and F
    nodes on one odd prime dimension p, their phase vectors appended to ``phases`` (see
    :func:`export_qudit_net`); ``labs`` is empty and ``m`` is p."""
    from archytaszx.algebra.pathsum import legendre
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    sc = _scalars()
    side_l = _qnet_side(left, phases, sc)
    side_r = _qnet_side(right, phases, sc)
    p = side_l.red.p
    if side_r.red.p != p or side_l.red.boundary != side_r.red.boundary:
        raise PathSumUnsupported("the two path sums have different bases or boundaries")
    can_l, can_r = canonical_qudit(side_l.red), canonical_qudit(side_r.red)
    if can_l is None or can_r is None or not can_l.same(can_r) or can_l.zero:
        raise PathSumUnsupported("the qudit path sums do not reduce to one canonical form")
    if side_l.order != side_r.order:
        raise PathSumUnsupported("the qudit elimination orders differ")
    k_l = _qudit_const_turn(side_l.red, side_l.order)
    k_r = _qudit_const_turn(side_r.red, side_r.order)
    n = 12 if p == 3 else p
    sub = f"rw [om_sub {n} {p} {n // p} (by norm_num) (by norm_num)]" if n != p else "skip"

    def fac(steps: Sequence[str]) -> tuple[str, sp.Expr]:
        texts, model = [], sp.Integer(1)
        for st in steps:
            if st in (".elim", ".hhCons", ".hhPivot"):
                texts.append(f"({p} : ℂ)")
                model *= p
            elif st.startswith(".gauss "):
                a = int(st.split()[1])
                texts.append(f"qg {p} {a}")
                model *= _legendre_model(a, p, n)
        return (" * ".join(texts) or "1"), model

    (ft_l, fm_l), (ft_r, fm_r) = fac(side_l.steps), fac(side_r.steps)
    s_l, s_r = sc.text(side_l.scalar), sc.text(side_r.scalar)
    root = Inv(Rt(sp.Integer(p)))
    lhs = fm_l * side_l.scalar * root**side_l.inv_root * Om(n) ** (k_l * n // p)
    rhs = fm_r * side_r.scalar * root**side_r.inv_root * Om(n) ** (k_r * n // p)
    proof = sc.prove(lhs, rhs)
    steps_all = (*side_l.steps, *side_r.steps)
    gauss = sorted({int(st.split()[1]) for st in steps_all if st.startswith(".gauss")})
    lg_vals = {k: legendre(k, p) if k % p else 0 for k in range(p)}
    lines = [
        *_qnet_lines("L", side_l, p),
        *_qnet_lines("R", side_r, p),
        f"def stepsL : List QSem.Step := [{', '.join(side_l.steps)}]",
        f"def stepsR : List QSem.Step := [{', '.join(side_r.steps)}]",
        "",
        *(f"theorem lg{k} : lg {p} {k} = {v} := by decide" for k, v in sorted(lg_vals.items())),
        "",
    ]
    for a in gauss:
        lines += [
            f"theorem qg{a} : qg {p} {a} = {sc.text(_legendre_model(a, p, n))} := by",
            f"  rw [qg_legendre (by norm_num) {a} (by decide)]",
            "  simp only [Finset.sum_range_succ, Finset.sum_range_zero, "
            + ", ".join(f"lg{k}" for k in sorted(lg_vals))
            + "]",
            f"  {sub}",
            "  push_cast",
            "  ring",
            "",
        ]
    for side, text in (("L", ft_l), ("R", ft_r)):
        lines += [
            f"theorem fac{side} : QSem.facs {p} steps{side} = {text} := by",
            f"  simp only [steps{side}, QSem.facs, QSem.fac]",
            "  push_cast",
            "  ring",
            "",
        ]
    lines += [
        (
            f"theorem consts : ({ft_l}) * (({s_l}) * (rt {p})⁻¹ ^ {side_l.inv_root}) * "
            f"om {p} ^ {k_l} ="
        ),
        f"    ({ft_r}) * (({s_r}) * (rt {p})⁻¹ ^ {side_r.inv_root}) * om {p} ^ {k_r} := by",
        f"  have key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("    " + ln for ln in proof.splitlines()),
        *(f"  all_goals rw [qg{a}]" for a in gauss),
        f"  all_goals {sub}",
        "  all_goals linear_combination key",
        "",
        *_chain_lines(
            "qrun", p, "(qnetData NL (psL.map Prod.snd))", "(qnetData NR (psR.map Prod.snd))"
        ),
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        "  apply equal_qps _ _ netL netR rfl",
        "  intro τ",
        "  rw [← QSem.val_smul, ← QSem.val_smul,",
        "    QSem.run_sound stepsL (qnetData NL (psL.map Prod.snd)) _ τ qrunL_ok, qrunL_eq,",
        "    QSem.run_sound stepsR (qnetData NR (psR.map Prod.snd)) _ τ qrunR_ok, qrunR_eq]",
        f"  apply QSem.final_sound _ _ _ _ τ {k_l} {k_r} (by decide) (by decide) (by decide)",
        "  rw [facL, facR, cL, cR]",
        "  all_goals exact consts",
        "",
    ]
    labs = {x: 1 for side in (side_l, side_r) for x in (*range(side.boundary), *side.summed)}
    sides = ((left, side_l, QDIAGRAM_LABEL0), (right, side_r, QDIAGRAM_LABEL0))
    return NetBody(lines, labs, s_l, s_r, p, sides=sides)


QDIAGRAM_LABEL0 = 1 << 24
"""The first wire label of a qudit diagram literal's network."""


QNET_OPTIONS = [
    *NET_OPTIONS,
    "set_option linter.unreachableTactic false",
    "set_option linter.unusedVariables false",
]
"""The options of a qudit network proof file."""


@same_boundary(PathSumUnsupported)
def export_qudit_net(
    left: Diagram, right: Diagram, name: str = "main", diagrams: bool = False
) -> str:
    """Lean 4 source proving ``Equal E sL NL sR NR`` for the networks of two diagrams of Z, X
    and F nodes on one odd prime dimension p (ArchytasZX/PathSumQuditNet.lean): each network's
    value is its fragments' path sum over Z_p (QNetPS.eval_eq), pin steps set the summed labels
    of one class to one variable, each side's reduction trace is replayed, the Gauss sums take
    their Legendre form and the final comparison gives ``Equal``; raises
    :class:`PathSumUnsupported` outside that class or when the sums do not reduce to one
    canonical form, :class:`ScalarUnsupported` when the constants' identity has no proof; with
    ``diagrams``, then ``name_diagrams`` over the engine's diagrams (:func:`iso_diagram_lines`)."""
    phases: list[tuple[str, int]] = []
    body = qnet_body(left, right, name, phases)
    extra = iso_diagram_lines(body, name) if diagrams else []
    p = body.m
    ns = "ArchytasZX.PathSumQuditNetProof"
    lines = [
        "import ArchytasZX.PathSumQuditNet",
        *(["import ArchytasZX.EqualLabs"] if extra else []),
        "",
        "/-!",
        f"# Qudit network proof `{name}` over Z_{p}",
        "",
        "Each network's value is its fragments' path sum over Z_p; pin steps set the summed labels",
        "of one class to one variable, the reduction steps follow, and the final comparison gives",
        "`Equal`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.QSem",
        "",
        *QNET_OPTIONS,
        "",
        f"instance : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
        "",
        *net_env(phases, {}, str(p), p),
        *body.lines,
        *extra,
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


MIX_FRESH = 1 << 12
"""The offset of X spiders' path variables past a mixed side's first label."""

MIX_ENT = 1 << 13
"""The offset of indicator entry variables past a mixed side's first label."""

MIX_LABEL0 = 1 << 16
"""The mixed side's first label."""

MIX_SPAN = 1 << 16
"""The labels of a mixed side past its first label; the qubit side's first label is the mixed
side's plus MIX_SPAN."""


@dataclass
class _MixSide:
    """One mixed diagram's network over labels of dimension 2, 3 and 6 that are their own digit
    variables: nodes, Z_3 and F_2 fragments, node proofs, labels with their dimensions, summed
    labels, indicator entries and the powers of ``1 / sqrt 2`` and ``1 / sqrt 3``."""

    nodes: list[str]
    frags3: list[str]
    frags2: list[str]
    proofs: list[str]
    dims: dict[int, int]
    summed: list[int]
    boundary: int
    ents: list[tuple[int, int, int, int, int]]
    inv2: int
    inv3: int
    path3: list[int] = field(default_factory=list)
    phase3: ModPoly = field(default_factory=lambda: ModPoly(3))
    cons3: list[ModPoly] = field(default_factory=list)
    path2: list[int] = field(default_factory=list)
    phase2: PhasePoly = field(default_factory=PhasePoly)
    cons2: list[F2Poly] = field(default_factory=list)


def _mixed_modulus(diagram: Diagram) -> int:
    """The least common denominator of 1/2 and the phase tables (in turns) of the Z and X
    spiders on dimensions 2 and 6."""
    from archytaszx.diagram.generators import X_SPIDER, Z_SPIDER
    from archytaszx.semantics.pathsum_diagram import _legs, _turns_table
    from archytaszx.semantics.pathsum_mixed import _dim

    out = 2
    for nid in sorted(diagram.nodes):
        node = diagram.nodes[nid]
        legs = _legs(nid, node)
        if node.generator_type.name not in (Z_SPIDER.name, X_SPIDER.name) or not legs:
            continue
        d = _dim(diagram, legs[0][0])
        if d in (2, 6):
            for t in _turns_table(nid, node, d):
                out = math.lcm(out, Fraction(t % 1).denominator)
    return out


def _mixed_net_side(
    diagram: Diagram, tag: str, label0: int, m: int, phases: list[tuple[str, int]]
) -> _MixSide:
    """The network of a mixed diagram: boundary port i is label i, wire w label ``label0 + w``,
    each label its own F_2 and Z_3 digit variable; X spiders take fresh variables from
    ``label0 + MIX_FRESH``, each Z spider on 6 the indicator entries ``(u1, l0, 1, 0, 1)``,
    ``(u2, l0, 1, 0, 2)`` of its first leg l0 with u1, u2 from ``label0 + MIX_ENT``; node
    proofs by node_q2, node_q3, node_b and node_z6."""
    from archytaszx.diagram.generators import (
        DIM_BINDER,
        DIM_SPLITTER,
        FOURIER_BOX,
        X_SPIDER,
        Z_SPIDER,
    )
    from archytaszx.diagram.graph import Direction, PortRef
    from archytaszx.semantics.pathsum_diagram import _legs, _qudit_table, _turns_table
    from archytaszx.semantics.pathsum_mixed import _dim, is_mixed

    if not is_mixed(diagram):
        raise PathSumUnsupported("the mixed network export covers diagrams on 2, 3 and 6")
    d = diagram
    bnd = [*d.boundary_outputs, *d.boundary_inputs]
    label: dict[PortRef, int] = {}
    dims: dict[int, int] = {}
    for i, ref in enumerate(bnd):
        if _dim(d, ref) != 2:
            raise PathSumUnsupported("a boundary leg of the mixed diagram is not of dimension 2")
        label[ref] = i
        dims[i] = 2
    summed: list[int] = []
    for w, wire in enumerate(sorted(d.wires, key=lambda w: w.sort_key())):
        if wire.a in label or wire.b in label:
            raise PathSumUnsupported("a wire on a boundary port")
        if _dim(d, wire.a) != _dim(d, wire.b):
            raise PathSumUnsupported("a wire joins two dimensions")
        lab = label0 + w
        label[wire.a] = label[wire.b] = lab
        dims[lab] = _dim(d, wire.a)
        summed.append(lab)
    if len(summed) >= MIX_FRESH or len(bnd) > label0:
        raise PathSumUnsupported("too many wires for the mixed label offsets")
    hw = f"ms{tag}OK"
    q2 = f"E {m} A ms{tag} {hw} es{tag} own{tag} qlabs{tag} dig{tag} own{tag}OK"
    common = f"E σ' own{tag} qlabs{tag} dig{tag} own{tag}OK hσ' _ rfl"
    nodes, frags3, frags2, proofs = [], [], [], []
    ents: list[tuple[int, int, int, int, int]] = []
    fresh = label0 + MIX_FRESH
    ent = label0 + MIX_ENT
    inv2 = inv3 = 0
    path3 = [lab for lab in summed if dims[lab] in (3, 6)]
    phase3 = ModPoly(3)
    cons3: list[ModPoly] = []
    path2: list[int] = []
    phase2 = PhasePoly()
    cons2: list[F2Poly] = []

    def eq2(x: int, y: int) -> None:
        if x != y:
            cons2.append(frozenset({frozenset({x}), frozenset({y})}))

    def add2(terms: Iterable[tuple[Iterable[int], int]]) -> None:
        for mono, c in terms:
            phase2.add(mono, Fraction(c, m))

    for nid in sorted(d.nodes):
        node = d.nodes[nid]
        name = node.generator_type.name
        legs = _legs(nid, node)
        if not legs:
            raise PathSumUnsupported(f"node {nid!r} has no legs")
        if node.phase is not None and node.phase.is_weighted:
            raise PathSumUnsupported(f"node {nid!r} carries weights")
        os_ = [label[PortRef(nid, Direction.OUTPUT, j)] for j in range(len(node.outputs))]
        is_ = [label[PortRef(nid, Direction.INPUT, j)] for j in range(len(node.inputs))]
        ls = os_ + is_
        k = _dim(d, legs[0][0])
        if name in (DIM_BINDER.name, DIM_SPLITTER.name):
            binder = name == DIM_BINDER.name
            whole, (a, b) = (os_[0], is_) if binder else (is_[0], os_)
            if (dims[whole], dims[a], dims[b]) != (6, 3, 2):
                raise PathSumUnsupported(f"node {nid!r} is not a (3, 2) {name} on 6")
            kind, lemma = (".B", "val_binder") if binder else (".S", "val_splitter")
            cons3.append(_qvar(3, whole) + _qvar(3, a).scale(-1))
            eq2(whole, b)
            nodes.append(f"⟨{kind}, {os_}, {is_}, 3, 2⟩")
            frags3.append(f"bFrag3 {whole} {a}")
            frags2.append(f"bFrag2 {whole} {b}")
            proofs.append(
                f"node_b E {m} A ms{tag} {hw} es{tag} _ {whole} {a} {b} "
                f"(fun σ => {lemma} E σ _ {whole} {a} {b} rfl rfl rfl rfl rfl) "
                f"⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ σ hσ"
            )
            continue
        if any(dims[lab] != k for lab in ls):
            raise PathSumUnsupported(f"node {nid!r} joins legs of different dimensions")
        if name not in (Z_SPIDER.name, X_SPIDER.name, FOURIER_BOX.name):
            raise PathSumUnsupported(f"node {nid!r} is a {name}")
        if k == 6:
            if name != Z_SPIDER.name:
                raise PathSumUnsupported(f"node {nid!r} is a {name} on dimension 6")
            table = _turns_table(nid, node, 6)
            t8 = [*table, table[2] + table[4] - table[0], table[3] + table[5] - table[1]]
            l0, u1, u2 = ls[0], ent, ent + 1
            ent += 2
            ents += [(u1, l0, 1, 0, 1), (u2, l0, 1, 0, 2)]
            cons3 += [_qvar(3, l0) + _qvar(3, lab).scale(-1) for lab in ls]
            terms8, ts8 = _table_terms([l0, u1, u2], t8, m)
            poly = _poly_text(terms8)
            add2(terms8)
            for lab in ls:
                eq2(l0, lab)
            ts = ts8[:6]
            ph = 0
            if any(ts):
                phases.append((f"(({ts} : List ℕ).getD v 0 : ℕ)", m))
                ph = len(phases)
            nodes.append(f"⟨.Z, {os_}, {is_}, 6, {ph}⟩")
            frags3.append(f"z6Frag3 {l0} {ls}")
            frags2.append(f"z6Frag2 {l0} {ls} {poly}")
            proofs.append(
                f"node_z6 E {m} A ms{tag} {hw} es{tag} _ rfl rfl {l0} {u1} {u2} (by decide) "
                f"(by norm_num) {poly} ({ts if ph else []} : List ℕ) {ts8} (fun v => rfl) "
                f"(by decide) (by decide) (by decide) (by decide) (by decide) es{tag}nd "
                f"(by decide) (by decide) σ hσ"
            )
            continue
        if k == 3:
            kind = {Z_SPIDER.name: ".Z", X_SPIDER.name: ".X", FOURIER_BOX.name: ".F"}[name]
            if kind == ".F":
                o, i = os_[0], is_[0]
                if o == i:
                    raise PathSumUnsupported(f"node {nid!r} is an F on a self-loop")
                nodes.append(f"⟨.F, {os_}, {is_}, 3, 0⟩")
                frags3.append(f"QSem.fFragQ 3 {o} {i}")
                phase3 = phase3 + _qvar(3, o) * _qvar(3, i)
                inner = f"fun σ' _ => QSem.f_frag_q (p := 3) E σ' _ rfl rfl {o} {i} rfl rfl"
                inv3 += 1
            else:
                var = ls[0] if kind == ".Z" else fresh
                if kind == ".X":
                    fresh += 1
                table3 = _qudit_table(nid, node, [var], 3)
                poly3 = _qpoly(table3)
                phase3 = phase3 + table3
                if kind == ".Z":
                    cons3 += [_qvar(3, var) + _qvar(3, lab).scale(-1) for lab in ls]
                else:
                    path3.append(var)
                    for o in os_:
                        phase3 = phase3 + _qvar(3, var) * _qvar(3, o)
                    for i in is_:
                        phase3 = phase3 + (_qvar(3, var) * _qvar(3, i)).scale(-1)
                ts = []
                for t in _turns_table(nid, node, 3):
                    v = (t % 1) * 3
                    if v.denominator != 1:
                        raise PathSumUnsupported(f"node {nid!r} has a phase {t} off the 1/3 grid")
                    ts.append(int(v))
                phases.append((f"(({ts} : List ℕ).getD v 0 : ℕ)", 3))
                ph = len(phases)
                nodes.append(f"⟨{kind}, {os_}, {is_}, 3, {ph}⟩")
                if kind == ".Z":
                    frags3.append(f"QSem.zFragQ 3 {var} {ls} {poly3}")
                    lemma = "QSem.z_frag_q"
                else:
                    frags3.append(f"QSem.xFragQ 3 {var} {poly3} {os_} {is_}")
                    lemma = "QSem.x_frag_q"
                    inv3 += len(ls)
                inner = (
                    f"fun σ' hσ' => {lemma} (p := 3) E σ' hσ' _ rfl rfl {var} (by decide) "
                    f"{poly3} ({ts} : List ℕ) (fun v => rfl) (by decide)"
                )
            frags2.append("Frag.unit")
            proofs.append(
                f"node_q3 E {m} A ms{tag} {hw} _ _ ({inner}) (by decide) (by decide) σ hσ _"
            )
            continue
        # dimension 2
        table = _turns_table(nid, node, 2)
        if name == FOURIER_BOX.name:
            o, i = os_[0], is_[0]
            nodes.append(f"⟨.F, {os_}, {is_}, 2, 0⟩")
            frag = f"fFragD {m} 2 1 dig{tag} {o} {i}"
            inner = (
                f"f_frag_dig {common} 1 (by decide) {o} {i} rfl rfl {DK} {DK} rfl rfl "
                f"{m} 2 {m // 2} (by norm_num) (by norm_num) (by norm_num)"
            )
            vs = [o, i]
            inv2 += 1
            add2([([o, i], m // 2)])
        else:
            z = name == Z_SPIDER.name
            ys = [ls[0]] if z else [fresh]
            if not z:
                fresh += 1
            terms, ts = _table_terms(ys, table, m)
            poly = _poly_text(terms)
            add2(terms)
            if z:
                for lab in ls:
                    eq2(ys[0], lab)
            else:
                path2.append(ys[0])
                add2([([lab, ys[0]], m // 2) for lab in ls])
            ph = 0
            if any(ts):
                phases.append((f"(({ts} : List ℕ).getD v 0 : ℕ)", m))
                ph = len(phases)
            ts_text = f"({ts if ph else []} : List ℕ)"
            nodes.append(f"⟨{'.Z' if z else '.X'}, {os_}, {is_}, 2, {ph}⟩")
            if z:
                frag = f"zFragD dig{tag} {ys} {ls} {poly}"
                inner = (
                    f"z_frag_dig {common} 1 (by decide) {DK} {DK} {ys} rfl {DK} {ls[0]} {DK} "
                    f"{m} (by norm_num) {poly} {ts_text} (fun v => rfl) {DK} {DK} {DK}"
                )
                vs = list(dict.fromkeys(ls))
            else:
                frag = f"xFragD {m} 2 1 dig{tag} {poly} {ys} {os_} {is_}"
                inner = (
                    f"x_frag_dig {common} 1 (by decide) {DK} {DK} {ys} rfl {DK} {DK} "
                    f"{m} 2 {m // 2} (by norm_num) (by norm_num) (by norm_num) {poly} "
                    f"{ts_text} (fun v => rfl) {DK} {DK}"
                )
                vs = [*ys, *dict.fromkeys(ls)]
                inv2 += len(ls)
        frags3.append("QSem.QFrag.unit")
        frags2.append(frag)
        proofs.append(
            f"node_q2 {q2} _ _ [] (fun σ' hσ' => fvalA_of {m} A _ _ _ (by decide) "
            f"(atoms_nil A {m} _ _ ({inner}))) ql{tag} {vs} {DK} {DK} {DK} σ hσ _"
        )
    if fresh > label0 + MIX_ENT:
        raise PathSumUnsupported("too many X spiders for the mixed label offsets")
    if ent > label0 + MIX_SPAN:
        raise PathSumUnsupported("too many indicator entries for the mixed label offsets")
    return _MixSide(
        nodes,
        frags3,
        frags2,
        proofs,
        dims,
        summed,
        len(bnd),
        ents,
        inv2,
        inv3,
        path3,
        phase3,
        [c for c in cons3 if c.terms],
        path2,
        phase2,
        cons2,
    )


def _mix_lines(tag: str, side: _MixSide, m: int) -> list[str]:
    """The labels, owner table, network, fragments, entries and NetPSM fact of one mixed side."""
    qlabs = sorted(lab for lab, k in side.dims.items() if k == 2)
    ms = [(lab, k, lab, lab) for lab, k in sorted(side.dims.items())]
    mi = [(lab, side.dims[lab], lab, lab) for lab in side.summed]
    own = [(lab, (lab, 0)) for lab in qlabs]
    ty = "(Node × QSem.QFrag) × Frag × Atoms"
    stmt = (
        f"ArchytasZX.val E σ p.1.1 = QSem.fval 3 p.1.2 (mtrits ms{tag} σ) * "
        f"fvalA {m} A p.2.1 p.2.2 (liftA es{tag} (mtrits ms{tag} σ) (mbits ms{tag} σ))"
    )
    nds: list[str] = []
    names: list[str] = []
    for i, (n, f3, f2, pr) in enumerate(
        zip(side.nodes, side.frags3, side.frags2, side.proofs, strict=True)
    ):
        q = f"p{tag}{i}"
        names.append(q)
        nds += [
            f"noncomputable def {q} : {ty} := (({n}, {f3}), {f2}, [])",
            "",
            f"theorem nd{tag}{i} (σ : ℕ → ℕ) (hσ : MIn ms{tag} σ) :",
            f"    {stmt.replace('p.', f'{q}.')} :=",
            f"  {pr}",
            "",
        ]
    chunks = [names[k : k + NODE_CHUNK] for k in range(0, len(names), NODE_CHUNK)]
    for j, ch in enumerate(chunks):
        first = names.index(ch[0])
        nds += [
            f"noncomputable def ps{tag}c{j} : List ({ty}) := [{', '.join(ch)}]",
            "",
            f"theorem ch{tag}{j} : ∀ p ∈ ps{tag}c{j}, ∀ σ, MIn ms{tag} σ → {stmt} := by",
            "  intro p hp",
            f"  simp only [ps{tag}c{j}, List.mem_cons, List.not_mem_nil, or_false] at hp",
            f"  rcases hp with {' | '.join('rfl' for _ in ch)}",
            f"  exacts [{', '.join(f'nd{tag}{first + k}' for k in range(len(ch)))}]",
            "",
        ]
    parts = [f"ps{tag}c{j}" for j in range(len(chunks))]
    joined = parts[-1]
    for part in reversed(parts[:-1]):
        joined = f"{part} ++ ({joined})"
    node = ["  node := by", "    intro p hp"]
    if len(parts) > 1:
        node += [
            f"    simp only [ps{tag}, List.mem_append] at hp",
            f"    rcases hp with {' | '.join('h' for _ in parts)}",
            f"    exacts [{', '.join(f'ch{tag}{j} p h' for j in range(len(parts)))}]",
        ]
    else:
        node += [f"    exact ch{tag}0 p hp"]
    return [
        f"def ms{tag} : List MLab := {ms}",
        f"def mi{tag} : List MLab := {mi}",
        f"def es{tag} : List Ent := {side.ents}",
        f"def own{tag} : Own := {own}",
        f"def qlabs{tag} : List ℕ := {qlabs}",
        f"def digT{tag} : List (ℕ × List ℕ) := {[(lab, [lab]) for lab in qlabs]}",
        f"def dig{tag} (l : ℕ) : List ℕ := (digT{tag}.lookup l).getD []",
        "",
        f"theorem ms{tag}OK : mOK ms{tag} = true := by decide +kernel",
        "",
        f"theorem own{tag}OK : ownOK own{tag} qlabs{tag} dig{tag} = true :=",
        f"  ownOK_tab own{tag} qlabs{tag} digT{tag} (by decide +kernel)",
        "",
        f"theorem ql{tag} : qlabs{tag}.all (fun l => decide ((l, 2, l, l) ∈ ms{tag}) &&",
        f"    decide (dig{tag} l = [l]) && decide (l ∉ es{tag}.map (·.1))) = true := by",
        "  decide +kernel",
        "",
        f"theorem es{tag}nd : (es{tag}.map (·.1)).Nodup := by decide +kernel",
        "",
        (
            f"def N{tag} : Net := ⟨[{', '.join(side.nodes)}], {side.summed}, "
            f"{list(range(side.boundary))}⟩"
        ),
        "",
        *nds,
        f"noncomputable def ps{tag} : List ({ty}) := {joined}",
        "",
        f"theorem net{tag} : NetPSM E N{tag} {m} A ms{tag} mi{tag} es{tag} ps{tag} where",
        f"  ok := ms{tag}OK",
        "  nodes := rfl",
        *node,
        "  disj3 := disj3_of _ (by decide +kernel)",
        "  disj2 := disj2_of _ (by decide +kernel)",
        "  dims := by decide +kernel",
        "  sub := by decide +kernel",
        "  int := rfl",
        "  bnd := by decide +kernel",
        f"  cover := cover_of N{tag} (by decide +kernel)",
        "",
    ]


@dataclass
class _Z3Run:
    """The Z_3 replay of a mixed side: definitions, the theorem lines, the final qubit data's
    name and the power of 3 it gains."""

    defs: list[str]
    thm: list[str]
    q: str
    fac: int
    subs: list[tuple[int, int]] = field(default_factory=list)
    pairs: list[tuple[int, int]] = field(default_factory=list)


def _z3_lines(tag: str, side: _MixSide, m: int) -> _Z3Run:
    """The Z_3 replay of a mixed side as ``theorem z3{tag}``: eqQ pins by mval_pin, [HH] pivots
    by mval_hhPivot, duplicate entries by mval_dup, one [Count3] per entry pair, then mval_end;
    each intermediate state a definition."""
    path = list(side.path3)
    phase = side.phase3.copy()
    cons = [c.copy() for c in side.cons3]
    ents = list(side.ents)
    common = f"{m} c A"
    defs: list[str] = []
    cur = {"t": f"t{tag}0", "e": f"es{tag}", "q": f"q{tag}0"}
    steps: list[tuple[str, dict[str, str], str]] = []
    count = [0]
    fac = 0
    subs: list[tuple[int, int]] = []
    pairs: list[tuple[int, int]] = []

    def new(kind: str, ty: str, body: str) -> None:
        count[0] += 1
        name = f"{kind}{tag}{count[0]}"
        defs.append(f"noncomputable def {name} : {ty} := {body}")
        cur[kind] = name

    def step(lemma: str, f3: str = "") -> None:
        steps.append((lemma, dict(cur), f3))

    def perm(order: list[int]) -> None:
        t0 = cur["t"]
        step(f"mval_perm {common} {cur['q']} {t0} {cur['e']} τ ρ {order} (by decide +kernel)")
        new("t", "QSem.Data", f"⟨{order}, {t0}.phase, {t0}.cons, {t0}.rows⟩")

    changed = True
    while changed:
        changed = False
        for c in cons:
            vs = sorted(c.variables())
            if len(vs) != 2:
                continue
            x = next((u for u in vs if u in path), None)
            if x is None:
                continue
            y = next(u for u in vs if u != x)
            if path[0] != x:
                path = [x, *(u for u in path if u != x)]
                perm(path)
            t0, e0 = cur["t"], cur["e"]
            rest = path[1:]
            step(
                f"mval_pin {common} {cur['q']} {t0} {e0} {y} (by decide +kernel) τ ρ {x} {rest} "
                "(by decide +kernel) (by decide)"
            )
            new("t", "QSem.Data", f"QSem.pinS 3 {y} {t0}")
            new("e", "List Ent", f"{e0}.map (pinE {x} {y} 1 0)")
            path = rest
            cons.remove(c)
            cons = [q for q in (q.substitute(x, _qvar(3, y)) for q in cons) if q.terms]
            phase = phase.substitute(x, _qvar(3, y))
            ents = [(u, y if z == x else z, a, b, k) for u, z, a, b, k in ents]
            changed = True
            break
    if cons:
        raise PathSumUnsupported("a Z_3 constraint of the mixed side is not a pin")
    step(f"mval_norm {common} {cur['q']} {cur['t']} {cur['e']} τ ρ")
    new("t", "QSem.Data", f"QSem.normS 3 {cur['t']}")
    entvars = {z for _u, z, *_ in ents}
    progress = True
    while progress:
        progress = False
        for y in path:
            if y in entvars or phase.degree_in(y) != 1:
                continue
            lin = phase.coefficient(y, 1)
            if () in lin.terms or any(len(mo) > 1 or mo[0][1] > 1 for mo in lin.terms):
                continue
            z = next((x for x in sorted(lin.variables()) if x not in entvars and x in path), None)
            if z is None:
                continue
            path = [y, z, *(u for u in path if u not in (y, z))]
            perm(path)
            t0, e0 = cur["t"], cur["e"]
            rest = path[2:]
            step(
                f"mval_hhPivot {common} {cur['q']} {t0} {e0} {e0} {y} {z} {rest} "
                "(by decide +kernel) (by decide +kernel) (by decide +kernel) τ "
                f"(fun ρ => liftA_rho _ _ τ {e0} fun e he => Function.update_of_ne "
                f"((by decide +kernel : ∀ e ∈ {e0}, e.2.1 ≠ {z}) e he) _ _) ρ",
                "3 * ",
            )
            fac += 1
            cz = lin.terms[((z, 1),)]
            rem = lin.copy()
            rem.terms.pop(((z, 1),))
            phase = phase.without(y).substitute(z, rem.scale(-pow(cz, -1, 3)))
            new("t", "QSem.Data", f"QSem.hhPivotS 3 {t0}")
            path = rest
            progress = True
            break
    first: dict[tuple[int, int, int, int], tuple[int, int, int, int, int]] = {}
    for e in ents:
        key = e[1:]
        if key not in first:
            first[key] = e
            continue
        e1 = first[key]
        q0, e0 = cur["q"], cur["e"]
        step(
            f"mval_dup {m} (by norm_num) c A {q0} {cur['t']} {e0} {e1} {e} (by decide +kernel) "
            "(by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel) "
            "(by decide +kernel) (by decide +kernel) (by decide +kernel) τ ρ"
        )
        new("q", "AData", f"substA {m} {e[0]} [[{e1[0]}]] {q0}")
        subs.append((e[0], e1[0]))
        new("e", "List Ent", f"{e0}.erase {e}")
    left = list(first.values())
    for s in sorted({z for _u, z, *_ in left}):
        pair = sorted((e for e in left if e[1] == s), key=lambda e: e[4])
        if [e[2:] for e in pair] != [(1, 0, 1), (1, 0, 2)] or s not in path:
            raise PathSumUnsupported("a Z_3 variable of the mixed side is not one entry pair")
        path = [s, *(u for u in path if u != s)]
        perm(path)
        others = [e for e in left if e[1] != s]
        q0, t0 = cur["q"], cur["t"]
        rest = path[1:]
        u1, u2 = pair[0][0], pair[1][0]
        pairs.append((u1, u2))
        step(
            f"mval_count3 {common} {q0} {t0} {others} {u1} {u2} {s} 0 {rest} "
            "(by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) "
            "(by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) τ ρ"
        )
        new("q", "AData", f"⟨{q0}.s, {u1} :: {u2} :: {q0}.held, (0, [[{u1}, {u2}]]) :: {q0}.atoms⟩")
        new("t", "QSem.Data", f"⟨{rest}, {t0}.phase, {t0}.cons, {t0}.rows⟩")
        new("e", "List Ent", f"{others}")
        left = others
        path = rest
    if path or phase.terms:
        raise PathSumUnsupported("the Z_3 part of the mixed side does not reduce to a constant")
    thm = [
        f"theorem z3{tag} (c : ℂ) (τ : ℕ → ZMod 2) (ρ : ℕ → ZMod 3) :",
        f"    mval {common} q{tag}0 t{tag}0 es{tag} τ ρ =",
        f"      3 ^ {fac} * valA {common} {cur['q']} τ := by",
    ]
    for i, (lemma, before, f3) in enumerate(steps):
        after = steps[i + 1][1] if i + 1 < len(steps) else cur
        lhs = f"mval {common} {before['q']} {before['t']} {before['e']} τ ρ"
        rhs = f"{f3}mval {common} {after['q']} {after['t']} {after['e']} τ ρ"
        thm.append(f"  rw [show {lhs} = {rhs} from {lemma}]")
    thm += [
        f"  rw [show {cur['e']} = [] from rfl,",
        f"    mval_end {m} (by norm_num) c A {cur['q']} {cur['t']} τ ρ (by decide +kernel)",
        "      (by decide +kernel) (by decide +kernel) (by decide +kernel)]",
        "  ring",
        "",
    ]
    join2 = f"(joinAll (ps{tag}.map (·.2.1)))"
    join3 = f"(QSem.qjoinAll (ps{tag}.map (·.1.2)))"
    head = [
        (
            f"noncomputable def q{tag}0 : AData := ⟨⟨[], {join2}.phase, {join2}.cons, []⟩, "
            f"bvars mi{tag} ++ {join2}.path, (ps{tag}.map (·.2.2)).flatten⟩"
        ),
        (
            f"noncomputable def t{tag}0 : QSem.Data := ⟨tvars mi{tag} ++ {join3}.path, "
            f"{join3}.phase, {join3}.cons, []⟩"
        ),
    ]
    return _Z3Run([*head, *defs, ""], thm, cur["q"], fac, subs, pairs)


def _mix_qubit(
    side: _MixSide, z3: _Z3Run, amp: Any, boundary: tuple[int, ...]
) -> tuple[PathSum, Any]:
    """The qubit path sum of a mixed side's final data after its Z_3 replay and its F_2 pins, in
    Lean labels, and its AmpRun: held the entry pairs (last first), the summed F_2 labels and
    the fragments' paths, the duplicate entries substituted, one zero atom per entry pair; each
    equality constraint's class pinned deepest first along a search from its boundary labels
    (else its least variable)."""
    from archytaszx.algebra.pathsum import f2_substitute
    from archytaszx.semantics.lean_amp import AmpRun

    held = [lab for lab in side.summed if side.dims[lab] != 3] + list(side.path2)
    phase = side.phase2.copy()
    cons = list(side.cons2)
    for z, b in z3.subs:
        new = PhasePoly()
        for mono, c in phase.terms.items():
            new.add((mono - {z}) | {b} if z in mono else mono, c)
        phase = new
        one = frozenset({frozenset({b})})
        cons = [f2_substitute(eq, z, one) for eq in cons]
    atoms: list[tuple[int, F2Poly]] = []
    zero = amp.index(Cyclo.rational(0))
    for u1, u2 in z3.pairs:
        held = [u1, u2, *held]
        atoms = [(zero, frozenset({frozenset({u1, u2})})), *atoms]
    adj: dict[int, list[int]] = {}
    for eq in cons:
        if len(eq) == 2 and all(len(mo) == 1 for mo in eq):
            x, y = sorted(next(iter(mo)) for mo in eq)
            adj.setdefault(x, []).append(y)
            adj.setdefault(y, []).append(x)
    path = set(held)
    seen: set[int] = set()
    reached: list[tuple[int, int]] = []
    starts = [v for v in boundary if v in adj] + sorted(adj)
    for v0 in starts:
        if v0 in seen:
            continue
        comp, stack = {v0}, [v0]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in comp:
                    comp.add(w)
                    stack.append(w)
        roots = [v for v in starts if v in comp and v not in path] or [v0]
        roots = list(dict.fromkeys(roots))
        seen |= set(roots)
        queue = list(roots)
        while queue:
            u = queue.pop(0)
            for w in sorted(adj[u]):
                if w not in seen:
                    seen.add(w)
                    reached.append((w, u))
                    queue.append(w)
    run = AmpRun(amp, [], held, atoms)
    run.release()
    read = run.avars()
    for x, p in reversed(reached):
        if x not in path or x in read:
            raise PathSumUnsupported(f"the F_2 variable {x} of the mixed side is not a free pin")
        one = frozenset({frozenset({p})})
        new = PhasePoly()
        for mono, c in phase.terms.items():
            new.add((mono - {x}) | {p} if x in mono else mono, c)
        phase = new
        cons = [f2_substitute(eq, x, one) for eq in cons]
        path.discard(x)
        rest = [v for v in run.cur if v != x]
        run.inner([f".front {x}", f".pin [[{p}]]"])
        run.cur = rest
    run.inner([".norm"])
    raw = PathSum(
        boundary,
        path,
        phase,
        Cyclo.rational(1),
        0,
        list(dict.fromkeys(eq for eq in cons if eq)),
        [],
        [(Cyclo.rational(0), f) for _j, f in atoms],
    )
    return raw, run


def _mix_c_lines(tag: str, side: _MixSide) -> list[str]:
    """The constants of a mixed side's joined F_2 and Z_3 fragments."""
    nodes = [f"p{tag}{i}" for i in range(len(side.nodes))]
    chunks = [f"ps{tag}c{j}" for j in range((len(nodes) + NODE_CHUNK - 1) // NODE_CHUNK)]
    unfold = ", ".join([f"ps{tag}", *chunks, *nodes])
    common = "List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append"
    return [
        f"theorem c{tag} : (joinAll (ps{tag}.map (·.2.1))).c = (rt 2)⁻¹ ^ {side.inv2} := by",
        f"  simp only [{unfold}, {common}, joinAll, Frag.join, Frag.unit, zFragD, xFragD,",
        "    fFragD, bFrag2, z6Frag2, List.length_cons, List.length_nil]",
        "  ring",
        "",
        (
            f"theorem c3{tag} : (QSem.qjoinAll (ps{tag}.map (·.1.2))).c = "
            f"(rt 3)⁻¹ ^ {side.inv3} := by"
        ),
        f"  simp only [{unfold}, {common}, QSem.qjoinAll, QSem.QFrag.join, QSem.QFrag.unit,",
        "    QSem.zFragQ, QSem.xFragQ, QSem.fFragQ, bFrag3, z6Frag3, List.length_cons,",
        "    List.length_nil]",
        "  ring",
        "",
    ]


def mixed_net_body(
    left: Diagram, right: Diagram, name: str, phases: list[tuple[str, int]]
) -> tuple[NetBody, Any]:
    """The lines proving ``Equal E sL NL sR NR`` for a mixed network on the left and a qubit
    network with atoms on the right: NetPSM.eval_mval and the Z_3 replay z3L give the left as a
    qubit path sum with zero atoms, then each side's AmpRun steps, the boundary bits matched
    (mbits_dbits) and the final comparison; and the atoms' coefficients."""
    from archytaszx.algebra.pathsum import constant
    from archytaszx.semantics.lean_amp import Coefs, afac_lines, qreqs_lines, reqs_lines
    from archytaszx.semantics.lean_scalar import Inv, Om, Rt

    raw_r = from_diagram(right, w_nodes=True)
    if not isinstance(raw_r, PathSum):
        raise PathSumUnsupported("the right side of the mixed export is not a qubit path sum")
    m = math.lcm(8, _mixed_modulus(left), _table_modulus(right))
    side_l = _mixed_net_side(left, "L", MIX_LABEL0, m, phases)
    z3 = _z3_lines("L", side_l, m)
    amp = Coefs(m)
    if amp.index(Cyclo.rational(0)) != 0:
        raise PathSumUnsupported("the zero coefficient is not at index 0")
    bnd = tuple(range(side_l.boundary))
    if raw_r.boundary != bnd:
        raise PathSumUnsupported("the right side's boundary digits are not its port labels")
    raw_l, run_l = _mix_qubit(side_l, z3, amp, bnd)
    side_r, _ = _net_side(right, m, phases, MIX_LABEL0 + MIX_SPAN, {}, amp, {})
    if side_r.boundary != side_l.boundary or any(
        side_r.dig[i] != [i] for i in range(side_r.boundary)
    ):
        raise PathSumUnsupported("the right side's boundary labels are not one bit each")
    run_r = _net_run(side_r, amp)
    plan, _red_l, _red_r = amp_plan(((raw_l, run_l), (raw_r, run_r)))
    k_l, k_r = plan.turns
    sc = _scalars()
    fl_lines, f_l = afac_lines("L", run_l, sc)
    fr_lines, f_r = afac_lines("R", run_r, sc)
    c, kc = constant(left.scalar.to_sympy())
    scal_l = _const_model(c, kc)
    s_l, s_r = sc.text(scal_l), sc.text(side_r.scalar)
    w_r = sp.Mul(*side_r.weights)
    lhs = (
        scal_l
        * Inv(Rt(3)) ** side_l.inv3
        * sp.Integer(3) ** z3.fac
        * f_l
        * Inv(Rt(2)) ** side_l.inv2
        * Om(m) ** k_l
    )
    rhs = f_r * side_r.scalar * w_r * Inv(Rt(2)) ** side_r.sqrt2_inv * Om(m) ** k_r
    proof = sc.prove(lhs, rhs)
    t_r = "(netDataA digR NR (psR.map (·.2.1)) (psR.map (·.2.2)))"
    bl = list(bnd)
    labs = {**side_l.dims, **{lab: 1 << k for lab, k in side_r.k_of.items()}}
    lines = [
        *_mix_lines("L", side_l, m),
        *_mix_c_lines("L", side_l),
        *z3.defs,
        *z3.thm,
        *_anet_lines("R", side_r, m),
        f"def stepsL : List AStep := [{', '.join(run_l.steps)}]",
        f"def stepsR : List AStep := [{', '.join(run_r.steps)}]",
        "",
        *fl_lines,
        *fr_lines,
        *reqs_lines("L", run_l, amp, sc, "stepsL"),
        *reqs_lines("R", run_r, amp, sc, "stepsR"),
        *qreqs_lines("L", run_l, sc, "stepsL"),
        *qreqs_lines("R", run_r, sc, "stepsR"),
        f"theorem key : ({sc.text(lhs)} : ℂ) = {sc.text(rhs)} :=",
        *("  " + ln for ln in proof.splitlines()),
        "",
        *_chain_lines("aruns", m, z3.q, t_r),
        "theorem evalL (σ : ℕ → ℕ) (hσ : InRange E NL.bnd σ) :",
        "    eval E NL σ = (QSem.qjoinAll (psL.map (·.1.2))).c *",
        f"      (3 ^ {z3.fac} * valA {m} (joinAll (psL.map (·.2.1))).c A {z3.q}",
        "        (mbits msL (clamp NL.bnd σ))) := by",
        "  rw [netL.eval_mval (by decide +kernel) (by decide +kernel) σ hσ]",
        "  exact congrArg _ (z3L _ _ _)",
        "",
        "/-- The two networks are equal. -/",
        f"theorem {name} : Equal E ({s_l}) NL ({s_r}) NR := by",
        "  refine ⟨List.Perm.refl _, fun σ hσ => ?_⟩",
        "  have hσR : InRange E NR.bnd σ := hσ",
        "  rw [evalL σ hσ, netR.eval_eq σ hσR, show clamp NL.bnd σ = clamp NR.bnd σ from rfl,",
        f"    c3L, cL, cR, aruns_sound {m} (by norm_num) A stepsL {z3.q} _ _ reqsL qreqsL",
        f"    arunsL_ok, arunsL_eq, aruns_sound {m} (by norm_num) A stepsR {t_r} _ _ reqsR",
        f"    qreqsR arunsR_ok, arunsR_eq, valA_agree {m} _ A arunsL {bl} _ _ (by decide +kernel)",
        "      (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        f"      (mbits_dbits msL ownR labsR digR ownROK (by decide +kernel) _ {bl}",
        "        (by decide +kernel))]",
        "  simp only [← valA_smul]",
        f"  apply {plan.final} {m} (by norm_num) _ _ A _ _ _ {k_l} {k_r}",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel)",
        "  rw [facL, facR]",
        "  linear_combination key",
        "",
    ]
    sides = ((left, side_l, MIX_DIAGRAM_LABEL0), (right, side_r, MIX_DIAGRAM_LABEL0 << 1))
    return NetBody(lines, labs, s_l, s_r, m, sides=sides), amp


MIX_DIAGRAM_LABEL0 = 1 << 24
"""The first wire label of the mixed side's diagram literal's network; the qubit side's is
twice it."""

MIX_DIMS = "if k = 1 then 2 else k"
"""The dimension of a label's value in a mixed network proof: 2 for one bit, else itself."""


@same_boundary(PathSumUnsupported)
def export_mixed_net(
    left: Diagram, right: Diagram, name: str = "main", diagrams: bool = False
) -> str:
    """Lean 4 source proving ``Equal E sL NL sR NR`` for a diagram on dimensions 2, 3 and 6 against
    a qubit diagram (ArchytasZX/PathSumMixedNet.lean, see :func:`mixed_net_body`); raises
    :class:`PathSumUnsupported` outside that class or when the sums do not reduce to one
    canonical form; with ``diagrams``, then ``name_diagrams`` over the engine's diagrams
    (:func:`labelled_diagram_lines`), their networks' labels added to ``E``'s table."""
    from archytaszx.semantics.pathsum_mixed import is_mixed

    if not is_mixed(left):
        raise PathSumUnsupported("the mixed network export takes a mixed left side")
    phases: list[tuple[str, int]] = []
    body, amp = mixed_net_body(left, right, name, phases)
    extra: list[str] = []
    if diagrams:
        side_l, side_r = body.sides[0][1], body.sides[1][1]
        dims = (side_l.dims, {lab: 1 << k for lab, k in side_r.k_of.items()})
        extra, more = labelled_diagram_lines(body, name, dims)
        body.labs.update(more)
    sc = _scalars()
    support = any("afinalS_perm" in ln for ln in body.lines)
    ns = "ArchytasZX.PathSumMixedProof"
    lines = [
        "import ArchytasZX.PathSumMixedNet",
        "import ArchytasZX.PathSumChain",
        *(["import ArchytasZX.PathSumSupport"] if support else []),
        "",
        "/-!",
        f"# Path-sum proof `{name}` over a mixed network and a qubit network",
        "",
        "The mixed network's value is its Z_3 and F_2 fragments' mixed path sum; the Z_3 replay",
        "leaves a qubit path sum with zero atoms, the F_2 pins and both sides' reduction steps",
        "follow, and the final comparison gives `Equal`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open ArchytasZX ArchytasZX.PSem ArchytasZX.MSem",
        "",
        *QNET_OPTIONS,
        "",
        *amp.lean_def(sc),
        *net_env(phases, body.labs, MIX_DIMS, body.m),
        *body.lines,
        *extra,
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


__all__ = [
    "NET_OPTIONS",
    "QNET_OPTIONS",
    "NetBody",
    "export_mixed_net",
    "export_net",
    "export_pair",
    "export_proof",
    "export_qudit_net",
    "export_qudit_proof",
    "export_sums",
    "net_body",
    "net_env",
    "qnet_body",
]
