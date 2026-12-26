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

"""Lean proofs of coefficient identities of spiders at a symbolic dimension.

A spider's coefficient at ``k`` is ``w(k) · e^{2πi p(k)}``, 1 at ``k = 0``. An identity between
such coefficients is split into the cases ``k = 0``, ``k = i`` for each written entry and the
rest; in each case the weights and the phases are two identities that
:meth:`~archytaszx.semantics.lean_scalar.Scalars.prove` certifies.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING, Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.pathsum import exact
from archytaszx.algebra.phase import INDEX, PhaseVector
from archytaszx.semantics.lean_scalar import Om, Range, Scalars, ScalarUnsupported

if TYPE_CHECKING:
    from archytaszx.semantics.lean_net import LNode

K = sp.Symbol("k_lean_index", integer=True, nonnegative=True)
_LITERAL = (
    "Nat.reduceEqDiff, reduceIte, one_ne_zero, zero_ne_one, OfNat.ofNat_ne_zero, "
    "OfNat.zero_ne_ofNat, zero_add, ex_zero, Nat.cast_one, Nat.cast_ofNat"
)


_CHOOSE3 = (
    "(fun m => by induction m with | zero => simp | succ m ih => (rw [Nat.choose_succ_succ]; "
    "push_cast; rw [ih, Nat.cast_choose_two]; ring) : ∀ m : ℕ, ((Nat.choose m 3 : ℕ) : ℂ) = "
    "(m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) / 6)"
)


class Coefs:
    """The coefficients of the spiders of one step, ``ex`` its exporter, at dimension ``dim``."""

    def __init__(self, ex: Any, dim: int, nodes: Sequence[LNode]) -> None:
        self.ex = ex
        self.dim = dim
        self.pvs = [self._pv(n) for n in nodes]
        self.weighted = [n.kind in ("ZW", "XW") for n in nodes]
        self.sc = ex.sc
        ex.sym.params.setdefault(K.name, ("k", "ℕ"))
        self.sc.nats.add(K.name)

    def _pv(self, n: LNode) -> PhaseVector | None:
        if n.ph == 0:
            return None
        if n.ph not in self.ex.coef_pvs:
            raise ScalarUnsupported("a phase that is not written as a vector")
        pv: PhaseVector = self.ex.coef_pvs[n.ph]
        return pv

    # one coefficient

    def phase(self, i: int, at: int | None) -> sp.Expr:
        """The phase of node ``i`` in turns at the index ``at``, at ``K`` for None."""
        pv = self.pvs[i]
        if pv is None:
            return sp.Integer(0)
        out = sp.Integer(0)
        if at is not None and at in pv.entries():
            out += exact(pv.entries()[at].to_sympy_turns())
        if pv.rule is not None:
            out += pv.rule.to_sympy_turns().xreplace({INDEX: K if at is None else sp.Integer(at)})
        return out

    def weight(self, i: int, at: int | None) -> sp.Expr:
        """The model of node ``i``'s weight at the index ``at``, at ``K`` for None."""
        pv = self.pvs[i]
        if pv is None or not self.weighted[i]:
            return sp.Integer(1)
        if at is not None and at in pv.weights():
            return self.sc.model(pv.weights()[at].to_sympy())
        if pv.weight_rule is None:
            return sp.Integer(1)
        rule = pv.weight_rule.to_sympy()
        if INDEX not in rule.free_symbols:
            return self.sc.model(rule)
        model = self.sc._model(rule.xreplace({INDEX: K}))
        return model if at is None else model.xreplace({K: sp.Integer(at)})

    def phase_text(self, i: int) -> str:
        pv = self.pvs[i]
        return "0" if pv is None else self.ex.phase_body(pv)

    def weight_text(self, i: int) -> str:
        pv = self.pvs[i]
        return "1" if pv is None or not self.weighted[i] else self.ex.weight_body(pv)

    # cases

    def entries(self) -> list[int]:
        """The indices some node has an entry for."""
        out: set[int] = set()
        for pv, w in zip(self.pvs, self.weighted, strict=True):
            if pv is not None:
                out |= {int(i) for i in pv.entries()} | (
                    {int(i) for i in pv.weights()} if w else set()
                )
        return sorted(out - {0})

    def split(self, fn: str, case: Callable[[int | None, str], list[str]], zero: str) -> str:
        """The tactic block over ``k = 0`` (closed by ``zero``), each entry index and the rest;
        ``case`` gives the steps at an index from the simp set that resolves its ``if``."""
        d = self.ex.dim_exprs[self.dim]
        lines = [f"have hkd : k < {self.ex.dims[self.dim]} := hk", f"simp only [{self.unfold(fn)}]"]
        lines += ["rcases Nat.eq_zero_or_pos k with h0 | h0", f"· subst h0; {zero}"]
        other = ["if_neg h0.ne'"]
        for i in self.entries():
            lines.append(f"by_cases h{i} : k = {i}")
            with Range(self.sc, K, d, i):
                steps = [_at(s, i) for s in case(i, _LITERAL)]
            lines.append(f"· subst h{i}; {'; '.join(steps)}")
            other.append(f"if_neg h{i}")
        with Range(self.sc, K, d, None):
            lines += case(None, f"{', '.join(other)}, {_LITERAL}")
        return "\n    ".join(lines)

    def unfold(self, fn: str) -> str:
        psi = ", Ψ" if self.ex.weight_tab else ""
        return f"{fn + ', ' if fn else ''}{self.ex.unfold}, Φ{psi}"

    def product(self, fn: str) -> str:
        """A proof of ``∀ k < E.dimv dim, c₀ k = ∏ cᵢ k`` for the first node against the others;
        ``fn`` the coefficient function, empty for the phases alone."""
        rest = range(1, len(self.pvs))
        phased = any(pv is not None and (pv.entries() or pv.rule is not None) for pv in self.pvs)

        def case(at: int | None, ifs: str) -> list[str]:
            red = f"(try simp only [{ifs}])"
            lhs = self.weight(0, at)
            rhs = sp.Mul(*(self.weight(i, at) for i in rest), evaluate=False)
            proof = _tactic(self.sc.prove(lhs, rhs))
            wl, wr = self.weight_text(0), " * ".join(f"({self.weight_text(i)})" for i in rest)
            steps = [f"have hw : (({wl}) : ℂ) = {wr} := (by {red}; all_goals ({proof}))"]
            if phased:
                pl = f"ex ({self.phase_text(0)})"
                pr = " * ".join(f"ex ({self.phase_text(i)})" for i in rest)
                steps.append(f"have hp : {pl} = {pr} := (by {self.turns(at, red)})")
                steps.append(
                    f"have h : (({wl}) : ℂ) * {pl} = ({wr}) * ({pr}) := congrArg₂ (· * ·) hw hp"
                )
            else:
                steps.append("have h := hw")
            steps.append(f"(try simp only [{ifs}] at h)")
            steps.append(red)
            steps.append("all_goals (first | linear_combination h | ring1)")
            return steps

        return f"(by\n    intro k hk\n    {self.split(fn, case, 'simp [ex_zero]')})"

    def turns(self, at: int | None, red: str) -> str:
        """Tactics for ``ex p₀ = ∏ ex pᵢ``: ``p₀ = Σ pᵢ + z`` for an integer ``z``."""
        rest = range(1, len(self.pvs))
        left, right = self.phase(0, at), [self.phase(i, at) for i in rest]
        z, whole = _integer(left - sp.Add(*right), self.sc)
        models = [self.sc._model(p) for p in right]
        proof = _tactic(self.sc.prove(self.sc._model(left), sp.Add(*models, z, evaluate=False)))
        halves = "all_goals simp only [Nat.cast_choose_two]; " if "Nat.choose" in whole else ""
        if re.search(r"Nat.choose \S+ 3", whole):
            halves = f"have c3 := {_CHOOSE3}; all_goals simp only [c3, Nat.cast_choose_two]; "
        add = "rw [← ex_add]; " if len(right) == 2 else ""
        return (
            f"{add}refine ex_congr_int ⟨{whole}, ?_⟩; {red}; "
            f"all_goals apply Complex.ofReal_injective; all_goals push_cast; "
            f"{halves}all_goals ({proof})"
        )

    def value(self, i: int, at: int | None, ifs: str, haves: list[str]) -> sp.Expr:
        """The model of node ``i``'s coefficient at ``at`` with a rational phase, the rewrite of
        that phase added to ``haves``."""
        p = self.phase(i, at)
        if not p.is_Rational:
            raise ScalarUnsupported("a phase that varies with d or k beside a sum of weights")
        w = self.weight(i, at)
        if p == 0:
            return w
        m, z = int(p.q), int(sp.floor(p))
        q = int(p.p) - z * m
        text = self.phase_text(i)
        name = f"e{len(haves) // 2}"
        proof = f"ex_of {m} {q} ({z}) (by norm_num) (by simp only [{ifs}]; norm_num)"
        haves.append(f"have {name} : ex ({text}) = om {m} ^ {q} := {proof}")
        haves.append(f"(try simp only [{ifs}] at {name})")
        return w * Om(sp.Integer(m)) ** q

    def equation(self, right: Callable[[Callable[[int], sp.Expr]], sp.Expr], fn: str = "zc") -> str:
        """Tactics for ``c₀ k = right`` of the other nodes' models, ``k ≠ 0`` given as ``hk0``."""

        def case(at: int | None, ifs: str) -> list[str]:
            haves: list[str] = []
            lhs = self.value(0, at, ifs, haves)
            rhs = right(lambda i: self.value(i, at, ifs, haves))
            names = [h.split()[1] for h in haves[::2]]
            simps = ", ".join([ifs, *names])
            return [
                *haves,
                f"(try simp only [{simps}])",
                f"all_goals ({_tactic(self.sc.prove(lhs, rhs))})",
            ]

        return self.split(fn, case, "exact absurd rfl hk0")


def linear_turns(pvs: Sequence[PhaseVector | None]) -> bool:
    """Whether each phase rule is a sum of products of powers of symbols and numbers and the first
    vector's phases are the sum of the others' up to an integer of size at most 2 at each index."""
    keys: set[int] = set()
    for pv in pvs:
        if pv is not None:
            keys |= set(pv.entries())
            if pv.rule is not None:
                rule = pv.rule.to_sympy_turns()
                if any(p.args[0].is_Add for p in rule.atoms(sp.Pow)) or sp.expand(rule) != rule:
                    return False

    def turns(pv: PhaseVector | None, at: int | None) -> sp.Expr:
        if pv is None:
            return sp.Integer(0)
        out = (
            sp.Integer(0)
            if at is None or at not in pv.entries()
            else pv.entries()[at].to_sympy_turns()
        )
        return out + (0 if pv.rule is None else pv.rule.to_sympy_turns())

    for at in [None, *sorted(keys - {0})]:
        gap = sp.expand(turns(pvs[0], at) - sp.Add(*(turns(pv, at) for pv in pvs[1:])))
        if not gap.is_Integer or abs(int(gap)) > 2:
            return False
    return True


def _integer(expr: sp.Expr, sc: Scalars) -> tuple[sp.Expr, str]:
    """``expr`` and its Lean ℤ term, for a polynomial in naturals of degree at most 3 in each with
    integer coefficients over 1, ``x`` and the binomials of ``x`` over 2 and 3, or integer ones."""
    z = sp.expand(simplify(expr))
    free = sorted(z.free_symbols, key=str)
    if all(str(x) in sc.nats for x in free) and z.is_polynomial(*free):
        if all(c.is_Integer for c in sp.Poly(z, *free, sp.Dummy()).coeffs()):
            return z, sc.int_text(z)
        pairs = {(x, j): sp.Symbol(f"choose_{i}_{j}") for i, x in enumerate(free) for j in (2, 3)}
        poly = sp.Poly(z, *free)
        powers = {x**2: 2 * pairs[x, 2] + x for x in free}
        powers |= {x**3: 6 * pairs[x, 3] + 6 * pairs[x, 2] + x for x in free}
        over = sp.expand(z.xreplace(powers))
        whole = all(c.is_Integer for c in sp.Poly(over, *free, *pairs.values()).coeffs())
        if whole and max(poly.degree_list()) <= 3:
            text = sc.int_text(over, {str(c) for c in pairs.values()})
            for (x, j), c in pairs.items():
                text = text.replace(f"({c} : ℤ)", f"((Nat.choose {sc.nat(x)} {j} : ℕ) : ℤ)")
            return z, text
    raise ScalarUnsupported(f"no proof that the phases differ by the whole number {z}")


def _tactic(proof: str) -> str:
    return proof.removeprefix("by ")


def _at(step: str, i: int) -> str:
    """``step`` with the index ``k`` replaced by the literal ``i``."""
    if "∑ k" in step:
        raise ScalarUnsupported("a sum at a written index")
    return re.sub(r"(?<![\w.'])k(?![\w'])", f"({i} : ℕ)", step)
