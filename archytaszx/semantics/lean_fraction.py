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

"""Lean proofs of a pair whose scalars are equal but written differently.

:func:`export_fraction` proves the pair with both scalars 1 by its own export, the equality of
the two scalars as polynomials in their sizes, powers ``p^n`` and roots where every divisor is
nonzero, and joins them.
"""

from __future__ import annotations

import math
import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field, replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.lean_net import NetUnsupported, _Export, _paren, scalar_counts
from archytaszx.semantics.lean_scalar import Cr, Ex, Inv, Rt, ScalarUnsupported, signed_parts
from archytaszx.semantics.lean_stated import LeanText, held

__all__ = ["export_fraction", "same_fraction", "unproved_scalars"]

BASE_NS = "ArchytasZX.Export.Unscaled"
_EXPORT = re.compile(r"\bArchytasZX\.Export\b(?!\.)")
_BODY = re.compile(r"DEqual (\(E [^()]*\)|E) 1 (\w+) 1 (\w+)")


CASES = 32
"""Most values of a count checked one by one before a divisor's growth decides the rest."""


@dataclass
class _Ring:
    """Scalar models as polynomials: a generator per size ``n``, power ``p^n`` of a prime or a
    size, root ``rt d`` or ``(d - 1)^(1/2)``, power ``(rt d)^n`` or ``(d - 1)^n``, sign
    ``(-1)^n``, and ``w`` for the inverse of ``whole``; with ``split`` the root of a product is
    the product of the roots."""

    out: _Export
    split: bool = False
    texts: dict[sp.Symbol, str] = field(default_factory=dict)
    reals: dict[sp.Symbol, str] = field(default_factory=dict)
    kinds: dict[sp.Symbol, tuple[str, sp.Expr, sp.Expr]] = field(default_factory=dict)
    known: dict[tuple[str, sp.Expr, sp.Expr], sp.Symbol] = field(default_factory=dict)
    relations: dict[sp.Symbol, tuple[sp.Expr, str]] = field(default_factory=dict)
    atoms: dict[sp.Expr, tuple[sp.Expr, str]] = field(default_factory=dict)
    lines: list[str] = field(default_factory=list)
    whole: sp.Expr = sp.S.One

    W = sp.Symbol("w_inverse")

    def generator(self, kind: str, base: sp.Expr, exponent: sp.Expr = sp.S.One) -> sp.Symbol:
        """The generator of a size, a power of one, or a root, with its relation stated."""
        key = (kind, base, exponent)
        if key in self.known:
            return self.known[key]
        sc = self.out.sc
        x = sp.Symbol(f"g{len(self.known)}")
        self.known[key], self.kinds[x] = x, key
        if kind == "difference root":
            self.texts[x] = sc.text(Cr(base))
            square = self.poly(base)
            proof = (
                f"by\n    have h := Complex.cpow_nat_inv_pow {sc.text(base)} (n := 2) two_ne_zero"
                "\n    linear_combination h"
            )
            return self.related(x, square, proof)
        if kind == "difference power":
            self.texts[x] = f"({sc.text(base)} ^ {sc.nat_text(exponent)})"
            return x
        size = sc.nat_text(abs(base) if kind == "sign" else base)
        real, root = f"({size} : ℝ)", f"(rt {size})"
        if kind == "size":
            self.texts[x], self.reals[x] = sc.text(base), real
            return x
        if kind == "sign":
            self.texts[x] = f"((-1 : ℂ) ^ {sc.nat_text(exponent)})"
            square = sp.Integer(1)
            proof = "by rw [← pow_mul, mul_comm, pow_mul]; norm_num"
        elif kind == "root":
            self.texts[x], self.reals[x] = root, f"(Real.sqrt {real})"
            square = self.poly(base)
            proof = f"by\n    have h := rt_sq' {size}\n    push_cast at h\n    linear_combination h"
        else:
            power = sc.nat_text(exponent)
            if kind == "power":
                self.texts[x] = f"({sc.text(base)} ^ {power})"
                self.reals[x] = f"({real} ^ {power})"
                return x
            self.texts[x] = f"({root} ^ {power})"
            self.reals[x] = f"((Real.sqrt {real}) ^ {power})"
            low = self.generator("root", base)
            whole = sp.Pow(base, exponent, evaluate=False)
            square = self.poly(whole)
            then = f"\n    exact {self.atoms[whole][1]}" if whole in self.atoms else ""
            proof = (
                f"by\n    have h : {self.texts[x]} ^ 2 = ({sc.text(base)} ^ {power}) := by\n"
                f"      rw [pow_right_comm, {self.relations[low][1]}]\n    rw [h]{then}"
            )
        return self.related(x, square, proof)

    def related(self, x: sp.Symbol, square: sp.Expr, proof: str) -> sp.Symbol:
        """The generator ``x`` with ``x^2 = square`` stated."""
        tag = f"hr{len(self.relations)}"
        self.relations[x] = (square, tag)
        self.lines.append(f"  have {tag} : {self.texts[x]} ^ 2 = {self.text(square)} := {proof}")
        return x

    def text(self, e: sp.Expr) -> str:
        """A polynomial in the generators and ``w`` as Lean."""
        terms = []
        for term in sp.Add.make_args(sp.expand(e)):
            c, rest = term.as_coeff_Mul()
            parts = [] if c == 1 and rest != 1 else [self.out.sc.text(c)]
            for factor in sp.Mul.make_args(rest) if rest != 1 else ():
                x, k = factor.as_base_exp()
                name = "w" if x == self.W else self.texts[x]
                parts.append(name if k == 1 else f"{name} ^ {k}")
            terms.append(" * ".join(parts))
        return _paren(" + ".join(terms))

    def count(self, x: sp.Expr) -> bool:
        """Whether ``x`` is a size or count."""
        return bool(x.is_Symbol) and str(x) in self.out.sc.nats

    def counts(self, x: sp.Expr) -> bool:
        """Whether ``x`` is a product of sizes and counts."""
        return all(self.count(f.as_base_exp()[0]) for f in sp.Mul.make_args(x))

    def powers(self, exponent: sp.Expr) -> list[tuple[sp.Symbol, int]]:
        """``exponent`` as products of counts with positive integer factors."""
        out = []
        for term in sp.Add.make_args(sp.expand(exponent)):
            k, x = term.as_coeff_Mul()
            if not (self.counts(x) and k.is_Integer and k > 0):
                raise NetUnsupported(f"the exponent {exponent}")
            out.append((x, int(k)))
        return out

    def poly(self, e: sp.Expr) -> sp.Expr:
        """A scalar model without divisors as a polynomial, its composite powers stated."""
        if e in self.atoms:
            return self.atoms[e][0]
        if e.is_Rational:
            return e
        if self.count(e):
            return self.generator("size", e)
        if e.is_Add or e.is_Mul:
            return sp.expand(e.func(*(self.poly(x) for x in e.args)))
        if isinstance(e, Rt):
            return self.root(e) if self.split else self.generator("root", e.args[0])
        if isinstance(e, Cr):
            return self.generator("difference root", e.args[0])
        if isinstance(e, Ex):
            return self.turn(e)
        if not e.is_Pow:
            raise NetUnsupported(f"the scalar {e}")
        base, exponent = e.args
        if exponent.is_Integer and int(exponent) >= 0:
            return sp.expand(self.poly(base) ** int(exponent))
        counts = self.powers(exponent)
        if isinstance(base, Rt):
            parts = [self.generator("root power", base.args[0], x) ** c for x, c in counts]
            return sp.Mul(*parts)
        if self.count(base):
            return sp.Mul(*(self.generator("power", base, x) ** c for x, c in counts))
        if base.is_Add and all(self.count(x) for x in base.free_symbols):
            return sp.Mul(*(self.generator("difference power", base, x) ** c for x, c in counts))
        if base == -1:
            return sp.Mul(*(self.generator("sign", base, x) ** c for x, c in counts))
        if not base.is_Integer or base in (0, 1):
            raise NetUnsupported(f"the power {e}")
        primes, negative = sp.factorint(abs(int(base))), base < 0
        signs = (self.generator("sign", sp.Integer(-1), x) ** c for x, c in counts if negative)
        value = sp.Mul(
            *signs,
            *(
                self.generator("power", sp.Integer(p), x) ** (k * c)
                for p, k in primes.items()
                for x, c in counts
            ),
        )
        if negative or len(primes) > 1 or max(primes.values()) > 1:
            split = " * ".join(
                [
                    *(["(-1 : ℂ)"] if negative else []),
                    *(f"(({p} : ℂ) ^ {k})" for p, k in primes.items()),
                ]
            )
            proof = (
                f"by\n    rw [show ({base} : ℂ) = {split} from by norm_num]\n"
                "    simp only [mul_pow, ← pow_mul]\n    ring"
            )
            self.state(e, value, proof)
        return value

    def root(self, e: sp.Expr) -> sp.Expr:
        """The root of a product as the product of the roots of its factors."""
        constant, found = sp.factor_list(e.args[0])
        factors = [
            sp.Integer(p) for p, k in sp.factorint(int(constant)).items() for _ in range(k)
        ] + [f for f, k in found for _ in range(k)]
        if len(factors) < 2:
            return self.generator("root", e.args[0])
        texts = [self.out.sc.nat_text(f) for f in factors]
        product = " * ".join(texts)
        value = sp.Mul(*(self.generator("root", f) for f in factors))
        whole = self.out.sc.nat_text(e.args[0])
        muls = ", ".join(["rt_mul"] * (len(factors) - 1))
        self.state(
            e, value, f"by\n    rewrite [show {whole} = {product} from by ring, {muls}]\n    ring"
        )
        return value

    def turn(self, e: sp.Expr) -> sp.Expr:
        """``exp(k pi i n)`` for an integer ``k`` as ``1`` or ``(-1)^n``."""
        k, x = sp.expand(e.args[0] / (sp.pi * sp.I)).as_coeff_Mul()
        if not (k.is_Integer and self.counts(x)):
            raise NetUnsupported(f"the scalar {e}")
        odd = int(k) % 2
        value = self.generator("sign", sp.Integer(-1), x) if odd else sp.Integer(1)
        turns, unit = (int(k) - odd) // 2, "(-1 : ℂ)" if odd else "(1 : ℂ)"
        angle = f"({'(Real.pi : ℂ) * Complex.I' if odd else '0'})"
        half = "Complex.exp_pi_mul_I" if odd else "Complex.exp_zero"
        n = self.out.sc.nat_text(x)
        self.state(
            e,
            value,
            "by\n"
            f"    have hb : Complex.exp ({angle} + (({turns} : ℤ) : ℂ) * "
            f"(2 * (Real.pi : ℂ) * Complex.I)) = {unit} := by\n"
            f"      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, {half}, mul_one]\n"
            f"    have hp := congrArg (· ^ {n}) hb\n"
            "    simp only [← Complex.exp_nat_mul, one_pow] at hp\n"
            "    rw [← hp]\n"
            "    congr 1\n"
            "    push_cast\n"
            "    ring",
        )
        return value

    def state(self, e: sp.Expr, value: sp.Expr, proof: str) -> None:
        """States that the model ``e`` is ``value``."""
        tag = f"hi{len(self.atoms)}"
        self.atoms[e] = (value, tag)
        self.lines.append(f"  have {tag} : {self.out.sc.text(e)} = {self.text(value)} := {proof}")

    def quotient(self, e: sp.Expr) -> tuple[sp.Expr, sp.Expr] | None:
        """``(b/c)^n`` as the pair ``b^n``, ``c^n``, and ``b^(n-m)`` as ``b^n``, ``b^m``; None for
        another model."""
        if not e.is_Pow or not e.args[1].free_symbols:
            return None
        base, exponent = e.args
        if isinstance(base, Inv):
            return sp.Integer(1), sp.Pow(base.args[0], exponent)
        if base.is_Rational and base.q > 1 and base > 0:
            return sp.Pow(sp.Integer(base.p), exponent), sp.Pow(sp.Integer(base.q), exponent)
        up, down = signed_parts(exponent)
        if base.is_Integer and base > 1 and down != 0:
            return sp.Pow(base, up), sp.Pow(base, down)
        return None

    def fractions(self, e: sp.Expr) -> Iterator[sp.Expr]:
        """The inverses and powers of quotients in ``e``, inner ones first."""
        if self.quotient(e) is not None:
            yield e
            return
        for x in e.args:
            yield from self.fractions(x)
        if isinstance(e, Inv):
            yield e

    def rational(self, e: sp.Expr) -> sp.Expr:
        """A scalar model as a quotient of polynomials."""
        if isinstance(e, Inv):
            return sp.cancel(1 / self.rational(e.args[0]))
        if e.is_Add or e.is_Mul:
            return sp.cancel(e.func(*(self.rational(x) for x in e.args)))
        if e.is_Pow and e.args[1].is_Integer:
            return sp.cancel(self.rational(e.args[0]) ** int(e.args[1]))
        parts = self.quotient(e)
        return self.poly(e) if parts is None else self.poly(parts[0]) / self.poly(parts[1])

    def value(self, e: sp.Expr) -> sp.Expr:
        """A scalar model as a polynomial in the generators and ``w``."""
        if e in self.atoms:
            return self.atoms[e][0]
        if e.is_Add or e.is_Mul or (e.is_Pow and e.args[1].is_Integer):
            return sp.expand(e.func(*(self.value(x) for x in e.args)))
        return self.poly(e)

    def cofactors(self, difference: sp.Expr) -> str:
        """The sum of multiples of ``hw`` and of the relations that is ``difference``."""
        poly = sp.Poly(sp.expand(difference), self.W)
        top, whole = max(poly.degree(), 0), self.whole
        coefficients = [(m, c) for (m,), c in poly.terms()]
        rest = sp.expand(sp.Add(*(c * whole ** (top - m) for m, c in coefficients)))
        by_w = sp.expand(
            sp.Add(
                *(
                    -c * self.W**m * (whole * self.W) ** j
                    for m, c in coefficients
                    for j in range(top - m)
                )
            )
        )
        parts = [] if by_w == 0 else [f"{self.text(by_w)} * hw"]
        if rest != 0 and self.relations:
            tags = list(self.relations.items())
            order = [*reversed(self.relations), *(x for x in self.texts if x not in self.relations)]
            quotients, rest = sp.reduced(
                rest, [x**2 - square for x, (square, _) in tags], *order, order="lex"
            )
            parts += [
                f"{self.text(q * self.W**top)} * {tag}"
                for q, (_, (_, tag)) in zip(quotients, tags, strict=True)
                if q != 0
            ]
        if rest != 0:
            raise NetUnsupported("the scalars are not one fraction written in two ways")
        return " + ".join(parts) or "0"

    def rewrites(self, *models: sp.Expr) -> str:
        """The rewrite of the stated parts of ``models`` to their values, outer ones first."""
        found: dict[sp.Expr, None] = {}

        def visit(e: sp.Expr) -> None:
            if e in self.atoms:
                found[e] = None
                return
            for x in e.args:
                visit(x)

        for e in models:
            visit(e)
        order = sorted(found, key=lambda e: -sp.count_ops(e))
        return f"rewrite [{', '.join(self.atoms[e][1] for e in order)}]; " if order else ""

    def invert(self, e: sp.Expr) -> None:
        """States the value of the inverse, or power of a quotient, ``e``."""
        if e in self.atoms:
            return
        parts = self.quotient(e)
        if parts is None:
            top, bottom = self.rational(e).as_numer_denom()
            value = sp.expand(top * sp.cancel(self.whole / bottom) * self.W)
            inner = e.args[0]
            proof = self.cofactors(self.value(inner) * value - 1)
            self.state(
                e,
                value,
                "inv_eq_of_mul_eq_one_right (by\n"
                f"    {self.rewrites(inner)}linear_combination {proof})",
            )
            return
        top, bottom = (self.poly(x) for x in parts)
        part = sp.cancel(self.whole / bottom)
        base = e.args[0]
        if isinstance(base, Inv):
            unit = f"inv_mul_cancel₀ {self.out.sc.nonzero_expr(base.args[0])}, one_pow"
            proof = f"by rw [← mul_pow, {unit}]"
        else:
            steps = [f"← {self.atoms[x][1]}" for x in parts if x in self.atoms]
            if base.is_Integer and top != 1:
                steps.append("mul_assoc")
            proof = f"by\n      rw [{', '.join([*steps, '← mul_pow'])}]\n      norm_num"
        text = self.out.sc.text(e)
        self.state(
            e,
            sp.expand(top * part * self.W),
            f"by\n    have h : {text} * {self.text(bottom)} = {self.text(top)} := {proof}\n"
            f"    linear_combination {self.text(part * self.W)} * h - {text} * hw",
        )


@dataclass
class _Facts:
    """What the hypotheses say of a ring: the polynomials that are not 0, each with the Lean text
    from ``{}``, a proof that it vanishes, to ``False``; the values a count does not take; the
    positive sizes."""

    nonzero: list[tuple[sp.Expr, str]] = field(default_factory=list)
    excluded: dict[str, dict[int, str]] = field(default_factory=dict)
    positive: set[str] = field(default_factory=set)

    def values(self, count: sp.Expr) -> dict[int, str]:
        """The values a count, or a product of counts, does not take, each with its proof."""
        if count.is_Symbol:
            return self.excluded.get(str(count), {})
        said = [self.excluded.get(str(x), {}).get(0) for x in count.args]
        if not count.is_Mul or None in said:
            return {}
        proof = str(said[0])
        for s in said[1:]:
            proof = f"(Nat.mul_ne_zero {proof} {s})"
        return {0: proof}


def _facts(ring: _Ring) -> _Facts:
    """The facts of the hypotheses of ``ring``'s export."""
    out, facts = ring.out, _Facts()
    names = {n: raw for raw, (n, _) in out.sym.params.items()}
    for n in out.positive(list(out.sym.params.values())):
        facts.positive.add(names[n])
        facts.excluded.setdefault(names[n], {})[0] = f"(Nat.pos_iff_ne_zero.1 ‹0 < {n}›)"
    for c in out.where:
        if c.ranges or c.exponent is not None:
            continue
        said = f"‹{out.condition(c)}›"
        if c.excluded is not None:
            facts.excluded.setdefault(str(c.excluded[0]), {})[int(c.excluded[1])] = said
            continue
        try:
            model = out.sc.model(c.base)
            base = ring.poly(model)
        except NetUnsupported:
            continue
        facts.nonzero.append((base, f"{said} (by {ring.rewrites(model)}linear_combination {{}})"))
    sizes = {str(base): x for (kind, base, _), x in ring.known.items() if kind == "size"}
    for raw, values in facts.excluded.items():
        for v, said in values.items():
            if raw in sizes:
                x = sizes[raw]
                goal = f"{ring.texts[x]} = ({v} : ℂ)"
                proof = f"{said} (by exact_mod_cast (by linear_combination {{}} : {goal}))"
                facts.nonzero.append((x - v, proof))
    return facts


def _factor_nonzero(ring: _Ring, f: sp.Expr, tag: str) -> list[str]:
    """The Lean lines of ``tag : f ≠ 0`` for a polynomial; NetUnsupported when no rule here
    shows it."""
    facts = _facts(ring)
    text = ring.text(f)
    head = f"  have {tag} : {text} ≠ 0 := "
    if f.is_number and f != 0:
        return [f"{head}by norm_num"]
    roots = {square: x**2 for x, (square, _) in ring.relations.items() if square.is_Symbol}

    def plain(e: sp.Expr) -> sp.Expr:
        return sp.expand(e.xreplace(roots))

    for base, said in facts.nonzero:
        q = sp.cancel(plain(base) / plain(f))
        if q.is_polynomial(*ring.texts):
            given = f"{ring.text(q)} * h + {ring.cofactors(base - q * f)}"
            return [f"{head}fun h => {said.format(given)}"]

    def sure(x: sp.Symbol) -> bool:
        base = ring.kinds[x][1]
        return bool(base.is_Integer) or str(base) in facts.positive

    poly = sp.Poly(f, *sorted(f.free_symbols, key=str))
    signed = any(x not in ring.reals for x in poly.gens)
    if (
        not signed
        and all(c > 0 for c in poly.coeffs())
        and any(all(sure(x) for x, k in zip(poly.gens, m, strict=True) if k) for m in poly.monoms())
    ):
        real = text
        for x in poly.gens:
            real = real.replace(ring.texts[x], ring.reals[x])
        real = real.replace(" : ℂ)", " : ℝ)")
        return [
            f"{head}by",
            f"    have p : (0 : ℝ) < {real} := by positivity",
            f"    have e : {text} = (({real} : ℝ) : ℂ) := by",
            "      (try simp only [rt])",
            "      push_cast <;> ring",
            "    rw [e]",
            "    exact Complex.ofReal_ne_zero.2 p.ne'",
        ]
    root = next((x for x in reversed(ring.relations) if x in poly.gens), None)
    if root is not None:
        square = ring.relations[root][0]
        other = f.subs(root, -root)
        other = sp.Integer(1) if sp.expand(f - other) == 0 else other
        norm = sp.rem(sp.expand(f * other), root**2 - square, root)
        given = f"{ring.text(other)} * h + {ring.cofactors(norm - other * f)}"
        return [
            *_factor_nonzero(ring, sp.expand(norm), f"{tag}n"),
            f"{head}fun h => {tag}n (by linear_combination {given})",
        ]
    if len(poly.gens) != 1:
        return _powers_nonzero(ring, poly, facts, tag, head)
    (x,) = poly.gens
    kind, base, exponent = ring.kinds[x]
    if kind != "size" and not base.is_Integer:
        raise NetUnsupported(f"no proof that {text} is not 0")
    count = base if kind == "size" else exponent
    return [*_count_nonzero(ring, f, count, facts.values(count), tag, head)]


def _powers_nonzero(ring: _Ring, poly: sp.Poly, facts: _Facts, tag: str, head: str) -> list[str]:
    """``f ≠ 0`` for a polynomial in ``c^n``, ``c`` composite, or a multiple of ``a^n - b^n``
    where ``n ≠ 0``."""
    text = ring.text(poly.as_expr())
    kinds = [ring.kinds[x] for x in poly.gens]
    count = kinds[0][2]
    if any(k != "power" or not b.is_Integer or n != count for k, b, n in kinds):
        raise NetUnsupported(f"no proof that {text} is not 0")
    n = ring.out.sc.nat_text(count)
    excluded = facts.values(count)
    monoms = [m for m in poly.monoms() if any(m)]
    step = [math.gcd(*(m[i] for m in monoms)) for i in range(len(kinds))]
    unit = math.gcd(*step)
    step = [k // unit for k in step] if unit else step
    degrees = [m[0] // step[0] if step[0] else 0 for m in poly.monoms()]
    if all(step) and all(
        list(m) == [k * s for s in step] for m, k in zip(poly.monoms(), degrees, strict=True)
    ):
        base = sp.Mul(*(b**s for (_, b, _), s in zip(kinds, step, strict=True)))
        x = ring.generator("power", base, count)
        f = sp.Add(*(c * x**k for c, k in zip(poly.coeffs(), degrees, strict=True)))
        whole = f"{text} = {ring.text(f)}"
        split = " * ".join(f"(({b} : ℂ) ^ {s})" for (_, b, _), s in zip(kinds, step, strict=True))
        return [
            *_count_nonzero(
                ring, f, count, excluded, f"{tag}c", f"  have {tag}c : {ring.text(f)} ≠ 0 := "
            ),
            f"{head}by",
            f"    have e : {whole} := by",
            f"      rw [show ({base} : ℂ) = {split} from by norm_num]",
            "      simp only [mul_pow, ← pow_mul]",
            "      ring",
            f"    rw [e]; exact {tag}c",
        ]
    terms = poly.terms()
    if len(terms) != 2 or terms[0][1] + terms[1][1] != 0 or 0 not in excluded:
        raise NetUnsupported(f"no proof that {text} is not 0")
    a, b = (sp.Mul(*(p**k for (_, p, _), k in zip(kinds, m, strict=True))) for m, _ in terms)
    products = [
        " * ".join(f"(({p} : ℂ) ^ {k})" for (_, p, _), k in zip(kinds, m, strict=True))
        for m, _ in terms
    ]
    c = ring.out.sc.text(terms[0][1])
    return [
        f"{head}by",
        f"    have e : {text} = {c} * (({a} : ℂ) ^ {n} - ({b} : ℂ) ^ {n}) := by",
        f"      rw [show ({a} : ℂ) = {products[0]} from by norm_num,",
        f"        show ({b} : ℂ) = {products[1]} from by norm_num]",
        "      simp only [mul_pow, ← pow_mul]",
        "      ring",
        "    rw [e]",
        "    refine mul_ne_zero (by norm_num) (sub_ne_zero.2 fun h => ?_)",
        f"    have hn : {a} ^ {n} = {b} ^ {n} := by exact_mod_cast h",
        f"    exact absurd (Nat.pow_left_injective {excluded[0]} hn) (by norm_num)",
    ]


def _count_nonzero(
    ring: _Ring, f: sp.Expr, count: sp.Symbol, excluded: dict[int, str], tag: str, head: str
) -> Iterator[str]:
    """``f ≠ 0`` in one generator, a count or ``p^count``: the values of the count below a bound
    one by one, from there on a polynomial with coefficients of one sign."""
    (x,) = f.free_symbols
    kind, base, _ = ring.kinds[x]
    sized = kind == "size"
    u = sp.Symbol("u")
    grown, sign = sp.Poly(0, u), 0
    low = 0
    while low <= CASES and not sign:
        grown = sp.Poly(f.subs(x, low + u if sized else base**low * (1 + u)), u)
        if grown.eval(0) != 0 and len({c > 0 for c in grown.coeffs()}) == 1:
            sign = 1 if grown.LC() > 0 else -1
            break
        if grown.eval(0) == 0 and low not in excluded:
            raise NetUnsupported(f"{ring.text(f)} is 0 at {count} = {low}")
        low += 1
    if not sign:
        raise NetUnsupported(f"no proof that {ring.text(f)} is not 0")
    generic = "(x : ℂ)" if sized else f"(({base} : ℂ) ^ x)"
    stated = ring.text(f).replace(ring.texts[x], generic)
    used = [v for v in sorted(excluded) if v < low]
    hyps = "".join(f"x ≠ {v} → " for v in used)
    yield f"  have {tag}g : ∀ x : ℕ, {hyps}{stated} ≠ 0 := by"
    yield "    intro x" + "".join(f" hv{v}" for v in used)
    yield f"    rcases Nat.lt_or_ge x {low} with hx | hx"
    yield "    · interval_cases x" if low else "    · omega"
    for v in range(low):
        zero = f.subs(x, v if sized else base**v) == 0
        yield f"      · {f'exact absurd rfl hv{v}' if zero else 'norm_num'}"
    yield "    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx"
    there = f"(({low} + u : ℕ) : ℂ)"
    start = "push_cast"
    if not sized:
        least = f"(Nat.one_le_pow u {base} (by norm_num))"
        yield f"      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le {least}"
        yield f"      have hc : ({base} : ℂ) ^ u = 1 + m := by exact_mod_cast hm"
        there, start = f"(({base} : ℂ) ^ ({low} + u))", "rw [pow_add, hc]; push_cast"
    name = "u" if sized else "m"
    terms = " + ".join(f"{sign * c} * {name} ^ {m}" for (m,), c in grown.terms())
    yield f"      have e : {stated.replace(generic, there)} = ({sign}) * (({terms} : ℕ) : ℂ) := by"
    yield f"        {start}; ring"
    yield "      rw [e]"
    yield "      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by positivity))"
    given = "".join(f" {excluded[v]}" for v in used)
    yield f"{head}{tag}g {ring.out.sc.nat_text(count)}{given}"


def _equality(out: _Export, a: sp.Expr, b: sp.Expr, stated: str) -> list[str]:
    """The Lean lines of :func:`_equality_over`, with roots of products whole, else split."""
    try:
        return _equality_over(_Ring(out), a, b, stated)
    except NetUnsupported:
        roots = [x.args[0] for e in (a, b) for x in e.atoms(Rt) if x.args[0].is_Add]
        if not roots:
            raise
        return _equality_over(_Ring(out, split=True), a, b, stated)


def _equality_over(ring: _Ring, a: sp.Expr, b: sp.Expr, stated: str) -> list[str]:
    """The Lean lines of ``hc : stated``, the scalar models ``a = b``: every inverse a multiple of
    the inverse ``w`` of the least common multiple of the divisors, and the difference a
    combination of ``w`` times it minus 1 and the relations of the roots."""
    if ring.out.sc.opaques:
        raise NetUnsupported("a scalar outside the exact model")
    ring.rational(a), ring.rational(b)
    fractions = list(dict.fromkeys([*ring.fractions(a), *ring.fractions(b)]))
    if fractions:
        for e in fractions:
            ring.whole = sp.lcm(ring.whole, ring.rational(e).as_numer_denom()[1])
        ring.whole = sp.expand(ring.whole)
        unit, parts = sp.factor_list(ring.whole)
        joined = "(by norm_num)"
        for i, (f, power) in enumerate(parts):
            ring.lines += _factor_nonzero(ring, sp.sympify(f), f"hz{i}")
            joined = f"(mul_ne_zero {joined} (pow_ne_zero {power} hz{i}))"
        product = " * ".join(
            [f"({unit} : ℂ)", *(f"{ring.text(sp.sympify(f))} ^ {p}" for f, p in parts)]
        )
        text = ring.text(ring.whole)
        ring.lines += [
            f"  have hz : {text} ≠ 0 := by",
            f"    have e : {text} = {product} := by ring",
            f"    rw [e]; exact {joined}",
            f"  obtain ⟨w, hw⟩ : ∃ w : ℂ, {text} * w = 1 := ⟨_, mul_inv_cancel₀ hz⟩",
        ]
        for e in fractions:
            ring.invert(e)
    proof = ring.cofactors(ring.value(a) - ring.value(b))
    return [
        *ring.lines,
        f"  have hc : {stated} := by",
        f"    {ring.rewrites(a, b)}linear_combination {proof}",
    ]


def _models(left: Diagram, right: Diagram) -> tuple[_Export, sp.Expr, sp.Expr]:
    """An export over the parameters of the two scalars, and their models."""
    parts = []
    for side in (left, right):
        part = Diagram()
        part.set_scalar(side.scalar)
        part.set_divisors(side.divisors)
        parts.append(part)
    out = _Export(lambda d: "")
    out.sc.products = True
    out.sym.counts = scalar_counts(*parts)
    for x in {str(x): x for p in parts for x in p.scalar.to_sympy().free_symbols}.values():
        if not (x.is_integer and x.is_nonnegative):
            raise NetUnsupported("a scalar over a real or complex parameter")
        out.sym.name(x, "ℕ")
        out.sc.nats.add(str(x))
    a, b = (out.scalar(p.scalar) for p in parts)
    out.text(a), out.text(b)
    out.set_params(*parts)
    return out, a, b


def same_fraction(left: Diagram, right: Diagram) -> bool:
    """Whether the scalars differ as written and :func:`export_fraction` proves them equal."""
    if left.scalar == right.scalar:
        return False
    try:
        out, a, b = _models(left, right)
        _equality(out, a, b, f"{out.text(a)} = {out.text(b)}")
    except (NetUnsupported, ScalarUnsupported):
        return False
    return True


def _plain(e: sp.Expr) -> bool:
    """Whether ``e`` is a sum of products of numbers, sizes, their half powers and powers of a
    positive number or a size with a sum of counts as exponent."""
    if e.is_Add or e.is_Mul:
        return all(_plain(x) for x in e.args)
    if not e.is_Pow or e.is_number:
        return bool(e.is_Rational or e.is_Symbol or (e.is_Pow and e.base.is_Rational))
    base, exponent = e.args
    if not exponent.is_number:
        linear = sp.Poly(exponent, *exponent.free_symbols).total_degree() == 1
        return linear and bool(base.is_Symbol or (base.is_Rational and base > 0))
    if exponent.is_Integer and exponent > 0:
        return _plain(base)
    return bool((2 * exponent).is_Integer and (base.is_Symbol or base.is_Mul) and _plain(base))


def unproved_scalars(left: Diagram, right: Diagram) -> bool:
    """Whether the scalars differ as written, hold a size, are not both :func:`_plain`, and are
    no :func:`same_fraction`."""
    a, b = left.scalar.to_sympy(), right.scalar.to_sympy()
    if a == b or not a.free_symbols | b.free_symbols or (_plain(a) and _plain(b)):
        return False
    return not same_fraction(left, right)


def _unscaled(diagram: Diagram) -> Diagram:
    """``diagram`` with scalar 1 and no recorded divisor."""
    out = diagram.copy()
    out.set_scalar(Scalar(sp.Integer(1)))
    out.set_divisors(())
    return out


def export_fraction(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
) -> str:
    """Lean 4 source proving ``left = right`` from the pair with both scalars 1 and the equality
    of the two scalars; NetUnsupported when :func:`same_fraction` does not hold."""
    from archytaszx.semantics.lean_restrict import RestrictUnsupported, _binders, _final
    from archytaszx.semantics.lean_scaled import _equal_source, _final_namespace, _split

    if left.bang_boxes or right.bang_boxes or left.scalar == right.scalar:
        raise NetUnsupported("the scalars are not one fraction written in two ways")
    try:
        out, a, b = _models(left, right)
        c0, c1 = out.text(a), out.text(b)
        facts = _equality(out, a, b, f"{c0} = {c1}")
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    source = _equal_source(_unscaled(left), _unscaled(right), describe)
    try:
        final, binders, body = _final(source, "main")
    except RestrictUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    read = _BODY.fullmatch(" ".join(body.split()))
    if read is None or "\naxiom " in source:
        raise NetUnsupported("the pair without its scalars has no proof over the diagrams")
    env, d0, d1 = read.groups()

    mine, _ = _binders(f"{out.binders} {out.hyps}")
    kept = [
        replace(b, names=tuple(re.sub(r"^h_def", "h_base", n) for n in b.names)) for b in binders
    ]
    known = {n for b in kept for n in b.names}
    kinds = {" ".join(b.type.split()) for b in kept}
    for b in mine:
        if b.names[0].startswith("h_") and " ".join(b.type.split()) in kinds:
            continue
        if not known >= set(b.names):
            kept.append(b)
    kept.sort(key=lambda b: b.names[0].startswith("h_"))
    args = " ".join(n for b in binders for n in b.names)
    args = re.sub(r"\bh_def", "h_base", args)
    imports, text = _split(source)
    text = _EXPORT.sub(BASE_NS, text)
    spot = _final_namespace(text)
    env = env.replace("E", f"{spot}.E", 1)
    lines = [
        f"/-- `{c0} = {c1}` where no divisor is 0, and the pair with both scalars 1 ({spot}). -/",
        f"theorem {name}_diagrams {' '.join(b.text() for b in kept)} :",
        f"    DEqual {env} {_paren(c0)} {spot}.{d0} {_paren(c1)} {spot}.{d1} := by",
        *facts,
        f"  have h := {spot}.{final} {args}",
        "  refine ⟨h.1, fun σ hσ => ?_⟩",
    ]
    if d0 == d1:
        lines.append("  rw [hc]")
    else:
        lines += ["  have e := h.2 σ hσ", "  simp only [one_mul] at e", "  rw [e, hc]"]
    printed = {b.text() for b in kept}
    given = [replace(h, name=re.sub(r"^h_def", "h_base", h.name)) for h in held(source)]
    given = [h for h in [*given, *out.assumed] if h.printed() in printed]
    note = "  The scalars are one fraction written in two ways: the pair with both scalars 1, then"
    head = source.split("-/\n", 1)[0].removeprefix("/-\n") if source.startswith("/-") else ""
    return LeanText(
        f"/-\n{note}\n  the equality of the scalars.\n{head}-/\n\n"
        + "\n".join(imports)
        + f"\n{text.rstrip()}\n\nnamespace ArchytasZX.Export\n\nopen ArchytasZX\n\n"
        + "\n".join(lines)
        + "\n\nend ArchytasZX.Export\n",
        given,
    )
