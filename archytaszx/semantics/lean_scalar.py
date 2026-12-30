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

"""Exact scalars written in Lean, and Lean proofs of identities between them.

A scalar is a sympy expression over the atoms ``Rt(x)`` (``√x`` for a natural ``x``),
``Cr(x)`` (the principal root ``x^(1/2)`` of a difference ``x``),
``Om(m)`` (``e^{2πi/m}``), ``Inv(e)`` (``e⁻¹``), ``Ex(t)`` (``e^t``), the imaginary unit,
free symbols and, with a :class:`Field`, a real root ``θ`` of an integer polynomial ``p`` over
which the field's atoms are written. An identity ``a = b`` is proved by ``linear_combination``
over the relations ``√x² = x``, ``e · e⁻¹ = 1``, ``ω_m^m = 1``, ``i² = -1`` and ``p(θ) = 0``,
with coefficients from a polynomial division; Lean's ``ring`` checks the result.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import TYPE_CHECKING

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.scalar import ModDelta, ModGcd

if TYPE_CHECKING:
    from archytaszx.algebra.pathsum import Cyclo

_Mono = tuple[int, ...]
_Pol = dict[_Mono, Fraction]


class ScalarUnsupported(Exception):
    """A scalar or identity outside what this module writes or proves."""


Rt = sp.Function("Rt")
Cr = sp.Function("Cr")
Om = sp.Function("Om")
Inv = sp.Function("Inv")
Ex = sp.Function("Ex")
GS = sp.Function("GS")
"""The sum over k < D of e^{2πi θ k}: arguments D (natural) and θ (real)."""
NC = sp.Function("NC")
II = sp.Symbol("ii")
EXP_THRESHOLD = 256
"""Lean's default ``exponentiation.threshold``: its tactics evaluate no larger power."""


def signed_parts(e: sp.Expr) -> tuple[sp.Expr, sp.Expr]:
    """``(p, q)`` with ``e = p - q``, no term of either having a negative coefficient."""
    down = [t for t in sp.Add.make_args(e) if t.as_coeff_Mul()[0].is_negative]
    return e + sp.Add(*(-t for t in down)), sp.Add(*(-t for t in down))


def raised_power(exponent: int, end: str = " ") -> str:
    """The option before a tactic that evaluates a power up to ``exponent``, followed by ``end``;
    "" when Lean's default allows it."""
    if exponent <= EXP_THRESHOLD:
        return ""
    return f"set_option exponentiation.threshold {exponent} in{end}"


@dataclass
class Field:
    """A real root ``theta`` of ``poly`` (an expression in ``theta``), the Lean proof text of
    ``poly = 0`` over ℂ, each atom's form over ``theta`` and :data:`II`, and the inverse of a
    nonzero form."""

    theta: sp.Symbol
    poly: sp.Expr
    relation: str
    forms: dict[sp.Expr, sp.Expr]
    inverse: Callable[[sp.Expr], sp.Expr]


def _closed_value(expr: sp.Expr) -> Cyclo:
    """A closed expression as a cyclotomic number, reciprocals of sums included; raises
    :class:`PathSumError` when it is not one."""
    from archytaszx.algebra.pathsum import (
        Cyclo,
        PathSumUnsupported,
        _cyclo_inverse,
        constant,
        with_sqrt2,
    )

    if expr.is_Add or expr.is_Mul:
        out = Cyclo.rational(0 if expr.is_Add else 1)
        for a in expr.args:
            out = out + _closed_value(a) if expr.is_Add else out * _closed_value(a)
        return out
    if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) < 0:
        base = _cyclo_inverse(_closed_value(expr.args[0]))
        if base is None:
            raise PathSumUnsupported(f"{expr} divides by zero")
        out = Cyclo.rational(1)
        for _ in range(-int(expr.args[1])):
            out = out * base
        return out
    return with_sqrt2(*constant(expr))


def _closed_root(expr: sp.Expr) -> sp.Expr | None:
    """``√r`` or ``(√r)⁻¹`` over ``Rt`` when ``expr`` is that power, or its conjugate, of a
    closed expression with the positive rational value ``r``; None otherwise."""
    from archytaszx.algebra.pathsum import PathSumError, _positive_rational

    if isinstance(expr, sp.conjugate):
        expr = expr.args[0]
    if not (expr.is_Pow and abs(expr.args[1]) == sp.Rational(1, 2)):
        return None
    try:
        value = _positive_rational(_closed_value(expr.args[0]))
    except PathSumError:
        return None
    if value is None:
        return None
    p, q = value.numerator, value.denominator
    return Rt(sp.Integer(p * q)) / (q if expr.args[1] > 0 else p)


MOST_PRIME = 100_000
"""The largest prime factor of the order of a root of unity whose sum of powers is written out."""


class Range:
    """While open, ``sc`` proves values nonzero for ``0 < k < dim``, or at ``k = at`` in place of
    a variable ``k``."""

    def __init__(self, sc: Scalars, k: sp.Symbol, dim: sp.Expr, at: int | None) -> None:
        self.sc, self.k, self.dim, self.at = sc, k, dim, at

    def __enter__(self) -> None:
        self.sc.range = self

    def __exit__(self, *_: object) -> None:
        self.sc.range = None

    def least(self, free: Sequence[sp.Symbol]) -> list[tuple[sp.Symbol, sp.Expr, sp.Symbol]]:
        """Each symbol of ``free`` as a least value plus a natural variable, ``k`` first."""
        out = []
        low = sp.Integer(1 if self.at is None else self.at)
        needs_k = self.at is None and (self.k in free or self.dim in free)
        if needs_k:
            s = sp.Symbol("u_k", nonnegative=True)
            out.append((self.k, low + s, s))
            low = low + s
        for j, x in enumerate(x for x in free if x != self.k):
            t = sp.Symbol(f"u_{j}", nonnegative=True)
            base = low + 1 if x == self.dim else sp.Integer(1 if x in self.dim.free_symbols else 0)
            out.append((x, base + t, t))
        return out


@dataclass(frozen=True)
class Given:
    """A hypothesis ``name``: ``base ≠ 0``, for ``1 ≤ k < dim`` if ``dim`` is set; ``point`` when
    it is written ``x ≠ value``."""

    name: str
    base: sp.Expr
    dim: sp.Expr | None = None
    point: tuple[sp.Symbol, sp.Expr] | None = None


@dataclass
class Scalars:
    """Renders scalars over named symbols and proves identities between them.

    ``nat`` names a natural-number symbol's Lean binder, ``other`` a real or complex one with
    its Lean type; ``positive`` gives the Lean proof that a natural expression is positive;
    with ``closed`` a root of a closed expression of rational value is a root of that value;
    with ``products`` an exponent may hold products of natural symbols, with ``powers`` their
    powers.
    """

    nat: Callable[[sp.Symbol], str]
    other: Callable[[sp.Symbol], tuple[str, str]]
    positive: Callable[[str], str]
    nats: set[str] = field(default_factory=set)
    opaques: dict[str, tuple[sp.Symbol, sp.Expr]] = field(default_factory=dict)
    alg: Field | None = None
    closed: bool = False
    products: bool = False
    powers: bool = False
    range: Range | None = None
    given: list[Given] = field(default_factory=list)

    # conversion from engine scalars

    def model(self, expr: sp.Expr) -> sp.Expr:
        """``expr`` over this module's atoms, a subterm without one as an opaque symbol."""
        try:
            out = self._model(sp.sympify(expr))
            self.text(out)
            return out
        except ScalarUnsupported:
            return self.opaque(sp.sympify(expr))

    def opaque(self, expr: sp.Expr) -> sp.Symbol:
        """The opaque complex symbol standing for ``expr``."""
        key = sp.srepr(expr)
        if key not in self.opaques:
            self.opaques[key] = (sp.Symbol(f"opaque_{len(self.opaques) + 1}"), expr)
        return self.opaques[key][0]

    def _model(self, expr: sp.Expr) -> sp.Expr:
        if self.alg is not None and expr in self.alg.forms:
            return self.alg.forms[expr]
        if expr.is_Number or expr.is_Symbol:
            return expr
        if isinstance(expr, (ModDelta, ModGcd)):
            if not all(self._nat_arg(a) for a in expr.args):
                raise ScalarUnsupported(f"{expr} has a non-natural argument")
            return expr
        if self.closed and expr.is_number:
            root = _closed_root(expr)
            if root is not None:
                return root
        if expr is sp.I:
            return II
        if expr is sp.pi:
            raise ScalarUnsupported("a bare π")
        if expr is sp.E:
            return Ex(sp.Integer(1))
        if expr.is_Add:
            return sp.Add(*(self.model(a) for a in expr.args))
        if expr.is_Mul:
            return sp.Mul(*(self.model(a) for a in expr.args))
        if expr.is_Pow and expr.args[1].free_symbols:
            base, exp = expr.args
            try:
                return self._power(base, exp)
            except ScalarUnsupported:
                if sp.expand(exp) == exp:
                    raise
                return self._power(base, sp.expand(exp))
        if expr.is_Pow and expr.args[0] == -1 and expr.args[1].is_Rational:
            q = sp.Rational(expr.args[1]) / 2 % 1
            return Om(q.q) ** q.p if q != 0 else sp.Integer(1)
        if expr.is_Pow:
            base, exp = expr.args
            if exp.is_Integer:
                inner = self.model(base)
                if int(exp) >= 0:
                    return inner ** int(exp)
                if self.alg is not None and inner.has(self.alg.theta):
                    return sp.expand(self.alg.inverse(inner) ** (-int(exp)))
                return Inv(inner) ** (-int(exp))
            if exp.is_Rational and exp.q == 2 and self._natural(base):
                root = Rt(base) if self._nat_arg(base) else Cr(base)
                return root**exp.p if exp.p > 0 else Inv(root) ** (-exp.p)
            root = _closed_root(expr) if expr.is_number else None
            if root is not None:
                return root
            raise ScalarUnsupported(f"the power {expr}")
        if isinstance(expr, sp.conjugate) and expr.is_number:
            root = _closed_root(expr)
            if root is not None:
                return root
        if isinstance(expr, sp.Sum) and len(expr.limits) == 1:
            k, lo, hi = expr.limits[0]
            f = expr.function
            if lo == 0 and isinstance(f, sp.exp):
                arg = sp.expand(f.args[0] / (2 * sp.pi * sp.I))
                theta = simplify(arg / k)
                if theta.free_symbols.isdisjoint({k}) and sp.expand(theta * k - arg) == 0:
                    out = GS(sp.expand(hi + 1), theta)
                    self.text(out)
                    return out
            raise ScalarUnsupported(f"the sum {expr}")
        if isinstance(expr, sp.exp):
            arg = sp.expand(expr.args[0] / (2 * sp.pi * sp.I))
            if arg.is_Rational:
                q = sp.Rational(arg) % 1
                return Om(q.q) ** q.p if q != 0 else sp.Integer(1)
            return Ex(expr.args[0])
        raise ScalarUnsupported(f"the scalar {expr} ({type(expr).__name__})")

    def _power(self, base: sp.Expr, exp: sp.Expr) -> sp.Expr:
        """``base^exp`` as one power for each term of ``exp``, which is a number times a product of
        natural symbols and their powers."""
        const, rest = exp.as_coeff_Add()
        if base == 0 and const.is_negative:
            raise ScalarUnsupported(f"the power {base}^({exp})")
        out = self.model(base**const) if const != 0 else sp.Integer(1)
        for term in sp.Add.make_args(rest):
            coeff, sym = term.as_coeff_Mul()
            powers = [x.as_base_exp() for x in sp.Mul.make_args(sym)]
            counts = all(
                x.is_Symbol and x.is_integer and x.is_nonnegative and n.is_Integer and n > 0
                for x, n in powers
            )
            many = (self.products and sym.is_Mul) or (self.powers and sym.is_Pow)
            if not (sym.is_Symbol or counts or (many and self._nat_arg(sym))):
                raise ScalarUnsupported(f"the exponent {exp}")
            out = out * sp.Pow(self.model(base**coeff), sym)
        return out

    def _nat_arg(self, e: sp.Expr) -> bool:
        """Whether ``e`` is a natural-number expression over natural symbols."""
        try:
            self.nat_text(e)
        except ScalarUnsupported:
            return False
        return all(str(s) in self.nats for s in e.free_symbols) and not (
            e.is_Integer and int(e) < 0
        )

    def _natural(self, base: sp.Expr) -> bool:
        if base.is_Integer:
            return int(base) > 0
        return (
            bool(base.free_symbols)
            and all(str(s) in self.nats for s in base.free_symbols)
            and (base.is_Mul or base.is_Pow or base.is_Symbol or base.is_Add)
        )

    # rendering

    def nat_text(self, expr: sp.Expr) -> str:
        """A natural-number expression as a Lean ℕ term."""
        expr = sp.sympify(expr)
        if expr.is_Integer and int(expr) >= 0:
            return str(int(expr))
        if expr.is_Symbol:
            return self.nat(expr)
        if expr.is_Add:
            return "(" + " + ".join(self.nat_text(a) for a in expr.args) + ")"
        if expr.is_Mul:
            return "(" + " * ".join(self.nat_text(a) for a in expr.args) + ")"
        if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
            return f"({self.nat_text(expr.args[0])} ^ {int(expr.args[1])})"
        if expr.is_Pow and not expr.args[1].is_number:
            return f"({self.nat_text(expr.args[0])} ^ {self.nat_text(expr.args[1])})"
        raise ScalarUnsupported(f"{expr} is not a natural number")

    def text(self, expr: sp.Expr) -> str:
        """``expr`` as a Lean ℂ term."""
        expr = sp.sympify(expr)
        if expr == 1:
            return "1"
        if expr.is_Integer:
            v = int(expr)
            return f"({v} : ℂ)" if v >= 0 else f"(-{-v} : ℂ)"
        if expr.is_Rational:
            return f"(({expr.p} : ℂ) / {expr.q})"
        if expr == II:
            return "Complex.I"
        if expr.is_Symbol:
            if str(expr) in self.nats:
                return f"({self.nat(expr)} : ℂ)"
            name, ty = self.other(expr)
            return name if ty == "ℂ" else f"({name} : ℂ)"
        if expr.is_Add:
            return "(" + " + ".join(self.text(a) for a in expr.args) + ")"
        if expr.is_Mul:
            return "(" + " * ".join(self.text(a) for a in expr.args) + ")"
        if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
            return f"({self.text(expr.args[0])} ^ {int(expr.args[1])})"
        if expr.is_Pow and expr.args[1].free_symbols:
            up, down = signed_parts(expr.args[1])
            if down != 0:
                if not expr.args[0].is_Rational or expr.args[0] == 0:
                    raise ScalarUnsupported(f"the exponent {expr.args[1]}")
                below = f"({self.text(1 / expr.args[0])} ^ {self.nat_text(down)})"
                return below if up == 0 else f"({self.text(expr.args[0] ** up)} * {below})"
            return f"({self.text(expr.args[0])} ^ {self.nat_text(expr.args[1])})"
        if isinstance(expr, Rt):
            return f"(rt {self.nat_text(expr.args[0])})"
        if isinstance(expr, Cr):
            return f"({self.text(expr.args[0])} ^ ((2 : ℕ) : ℂ)⁻¹)"
        if isinstance(expr, Om):
            return f"(om {self.nat_text(expr.args[0])})"
        if isinstance(expr, NC):
            return f"(({self.nat_text(expr.args[0])} : ℕ) : ℂ)"
        if isinstance(expr, ModDelta):
            j, m = (self.nat_text(a) for a in expr.args)
            return f"(if {j} % {m} = 0 then (1 : ℂ) else 0)"
        if isinstance(expr, ModGcd):
            c, m = (self.nat_text(a) for a in expr.args)
            return f"((Nat.gcd {c} {m} : ℕ) : ℂ)"
        if isinstance(expr, Inv):
            return f"({self.text(expr.args[0])})⁻¹"
        if isinstance(expr, Ex):
            return f"(Complex.exp {self.complex_text(expr.args[0])})"
        if isinstance(expr, GS):
            return (
                f"(∑ k ∈ Finset.range {self.nat_text(expr.args[0])}, "
                f"ex ({self.real_text(expr.args[1])} * (k : ℝ)))"
            )
        raise ScalarUnsupported(f"cannot write {expr} in Lean")

    def real_text(self, expr: sp.Expr) -> str:
        """A real expression (rationals, real symbols, sums and products) as a Lean ℝ term."""
        expr = sp.sympify(expr)
        if expr.is_Integer:
            return f"({int(expr)} : ℝ)"
        if expr.is_Rational:
            return f"(({expr.p} : ℝ) / {expr.q})"
        if expr.is_Symbol:
            name, ty = self.other(expr)
            if ty == "ℂ":
                raise ScalarUnsupported(f"the symbol {expr} is not real")
            return name if ty == "ℝ" else f"({name} : ℝ)"
        if expr.is_Add:
            return "(" + " + ".join(self.real_text(a) for a in expr.args) + ")"
        if expr.is_Mul:
            return "(" + " * ".join(self.real_text(a) for a in expr.args) + ")"
        raise ScalarUnsupported(f"cannot write {expr} as a real number")

    def complex_text(self, expr: sp.Expr) -> str:
        """A plain sympy expression (π, I, rationals, symbols) as a Lean ℂ term."""
        expr = sp.sympify(expr)
        if expr is sp.pi:
            return "(Real.pi : ℂ)"
        if expr is sp.I:
            return "Complex.I"
        if expr.is_Number or expr.is_Symbol or expr.is_Add or expr.is_Mul or expr.is_Pow:
            if expr.is_Add:
                return "(" + " + ".join(self.complex_text(a) for a in expr.args) + ")"
            if expr.is_Mul:
                return "(" + " * ".join(self.complex_text(a) for a in expr.args) + ")"
            if expr.is_Pow and expr.args[1].is_Integer:
                p = int(expr.args[1])
                base = self.complex_text(expr.args[0])
                return f"({base} ^ {p})" if p >= 0 else f"({base} ^ {-p})⁻¹"
            return self.text(expr)
        raise ScalarUnsupported(f"cannot write {expr} in Lean")

    # proofs

    def nonzero(self, atom: sp.Expr) -> str:
        """A Lean proof that ``atom ≠ 0``."""
        if self.range is not None and (atom.is_Add or atom.is_Mul or atom.is_Pow):
            try:
                return self._nonzero_in_range(atom)
            except ScalarUnsupported:
                proof = self._nonzero_given(atom)
                if proof is None:
                    raise
                return proof
        if isinstance(atom, Rt):
            x = self.nat_text(atom.args[0])
            return f"(rt_ne {x} {self.positive(x)})"
        if isinstance(atom, Om):
            x = self.nat_text(atom.args[0])
            return f"(om_ne_zero {x} {self.positive(x)})"
        if isinstance(atom, Ex):
            return "(Complex.exp_ne_zero _)"
        if isinstance(atom, NC):
            x = self.nat_text(atom.args[0])
            return (
                f"(Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 {self.positive(x)}) "
                f": (({x} : ℕ) : ℂ) ≠ 0)"
            )
        if atom.is_Symbol and str(atom) in self.nats:
            x = self.nat(atom)
            return (
                f"(Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 {self.positive(x)}) : ({x} : ℂ) ≠ 0)"
            )
        if atom.is_Integer:
            return f"(by norm_num : ({int(atom)} : ℂ) ≠ 0)"
        if atom.is_Add and atom.free_symbols:
            return self._nonzero_in_range(atom)
        if isinstance(atom, GS) or atom.is_Symbol:
            raise ScalarUnsupported(f"no proof that {atom} is nonzero")
        return f"(by norm_num [Complex.ext_iff] : {self.text(atom)} ≠ 0)"

    def _nonzero_given(self, e: sp.Expr) -> str | None:
        """``e ≠ 0`` from :attr:`given`, each factor of ``e`` a factor of a hypothesis."""
        if not self.given or e.atoms(sp.Function) or not e.is_polynomial(*e.free_symbols):
            return None
        lead, factors = sp.factor_list(e)
        if not lead.is_Rational:
            return None
        proof, form = self.nonzero_expr(lead), lead
        for f, m in factors:
            part = self._factor_given(f)
            if part is None:
                return None
            proof = f"(mul_ne_zero {proof} (pow_ne_zero {m} {part}))"
            form = f"{self.text(lead) if form is lead else form} * {self.text(f)} ^ {m}"
        text = self.text(e)
        return f"((by rw [show {text} = {form} by ring]; exact {proof}) : {text} ≠ 0)"

    def _factor_given(self, f: sp.Expr) -> str | None:
        """``f ≠ 0`` from a hypothesis on a multiple of ``f``."""
        bounds = self.range
        for h in self.given:
            base, args = h.base, ""
            if h.dim is not None:
                if bounds is None or sp.expand(h.dim - bounds.dim) != 0:
                    continue
                k = "k" if bounds.at is None else str(bounds.at)
                args = f" {k} h0 hkd"
                if bounds.at is not None:
                    base = base.xreplace({bounds.k: sp.Integer(bounds.at)})
            rest = sp.cancel(base / f)
            if not rest.is_polynomial(*rest.free_symbols):
                continue
            by = f"by linear_combination ({self.text(sp.expand(rest))}) * h"
            if h.point is not None:
                x, value = (self.text(sp.sympify(v)) for v in h.point)
                by = f"by exact_mod_cast ({by} : {x} = {value})"
            return f"((fun h => {h.name}{args} ({by})) : {self.text(f)} ≠ 0)"
        return None

    def _nonzero_in_range(self, e: sp.Expr) -> str:
        """``e ≠ 0`` factor by factor; a polynomial with rational coefficients in naturals is
        moved to the least values of :class:`Range`, else to 0, and has positive coefficients
        there."""
        if e.is_Mul:
            args = list(e.args)
            proof = self.nonzero(args[0])
            for a in args[1:]:
                proof = f"(mul_ne_zero {proof} {self.nonzero(a)})"
            return proof
        if e.is_Pow:
            return f"(pow_ne_zero _ {self.nonzero(e.args[0])})"
        free = sorted(e.free_symbols, key=str)
        if not free or not all(str(x) in self.nats for x in free) or not e.is_polynomial(*free):
            raise ScalarUnsupported(f"no proof that {e} is nonzero")
        poly = sp.Poly(e, *free)
        if not all(c.is_Rational for c in poly.coeffs()):
            raise ScalarUnsupported(f"no proof that {e} is nonzero")
        m = sp.ilcm(1, *(c.q for c in poly.coeffs()))
        bounds = self.range or Range(self, sp.Symbol("k"), sp.Integer(1), 0)
        least = bounds.least(free)
        moved = {x: v for x, v, _ in least}
        new = [t for _, _, t in least]
        shifted = sp.Poly(sp.expand((m * e).xreplace(moved)), *new)
        const = shifted.coeff_monomial(1)
        if const < 0:
            m, shifted, const = -m, -shifted, -const
        if const == 0 or any(c < 0 for c in shifted.coeffs()):
            raise ScalarUnsupported(f"no proof that {e} is nonzero for every index")
        whole = self.int_text(sp.expand(m * e))

        def small(v: sp.Expr) -> str:
            return self.int_text(v, {str(t) for t in new})

        steps = []
        for x, v, t in least:
            name, low = self.nat(x), v - t
            gap = f"((({name} : ℤ) - {small(low)}).toNat)"
            steps.append(
                f"obtain ⟨{t}, h{t}⟩ : ∃ {t} : ℕ, ({name} : ℤ) = {small(v)} := ⟨{gap}, by omega⟩"
            )
        used = ", ".join(f"h{t}" for x, _, t in reversed(least) if x in free)
        steps.append(f"rw [show {whole} = {small(shifted.as_expr())} from by rw [{used}]; ring]")
        steps.append("positivity")
        return (
            f"((fun h => absurd (show (({whole} : ℤ) : ℂ) = 0 by push_cast; "
            f"linear_combination ({self.text(sp.Integer(m))}) * h) "
            f"(Int.cast_ne_zero.2 (by {'; '.join(steps)}))) : {self.text(e)} ≠ 0)"
        )

    def int_text(self, expr: sp.Expr, own: frozenset[str] | set[str] = frozenset()) -> str:
        """A polynomial with integer coefficients in naturals as a Lean ℤ term; the symbols named
        in ``own`` keep their names."""
        expr = sp.sympify(expr)
        if expr.is_Integer:
            return f"({int(expr)} : ℤ)"
        if expr.is_Symbol:
            return f"({expr if str(expr) in own else self.nat(expr)} : ℤ)"
        if expr.is_Add or expr.is_Mul:
            op = " + " if expr.is_Add else " * "
            return "(" + op.join(self.int_text(a, own) for a in expr.args) + ")"
        if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
            return f"({self.int_text(expr.args[0], own)} ^ {int(expr.args[1])})"
        raise ScalarUnsupported(f"cannot write {expr} as an integer")

    def _cofactor(self, q: sp.Expr, back: dict[sp.Symbol, sp.Expr]) -> str:
        """``q`` in Lean with the atom ``back[s]`` for each symbol ``s``, powers kept apart."""
        if q.is_Symbol:
            return self.text(back[q])
        if q.is_Add or q.is_Mul:
            op = " + " if q.is_Add else " * "
            return "(" + op.join(self._cofactor(a, back) for a in q.args) + ")"
        if q.is_Pow:
            return f"({self._cofactor(q.args[0], back)} ^ {int(q.args[1])})"
        return self.text(q)

    def _power_relations(
        self, atoms: dict[sp.Expr, sp.Symbol], sym: Callable[[sp.Expr], sp.Symbol]
    ) -> list[tuple[sp.Expr, str]]:
        """``(p/q)^e q^e = p^e``, ``(p m)^e = p^e m^e`` for a prime ``p`` and ``((-1)^e)^2 = 1``
        for the powers of rationals among ``atoms`` with exponents without a negative term."""
        out = []
        queue = [
            a
            for a in atoms
            if a.is_Pow and a.args[0].is_Rational and signed_parts(a.args[1])[1] == 0
        ]

        def power(b: sp.Expr, e: sp.Expr) -> tuple[sp.Expr, str]:
            if b == 1:
                return sp.Integer(1), "(1 : ℂ)"
            a = sp.Pow(b, e, evaluate=False)
            if a not in atoms:
                queue.append(a)
            return sym(a), f"({self.text(b)} ^ {self.nat_text(e)})"

        while queue:
            a = queue.pop()
            b, e = a.args
            s, st = power(b, e)
            if b == 0 or b == 1:
                continue
            if b == -1:
                proof = "(by rw [← pow_mul, mul_comm, pow_mul]; norm_num)"
                out.append((s**2 - 1, f"({st} ^ 2 = 1 := {proof})"))
                continue
            join = "(by rw [← mul_pow]; norm_num)"
            if b.q != 1:
                (q, qt), (p, pt) = power(sp.Integer(b.q), e), power(sp.Integer(b.p), e)
                out.append((s * q - p, f"({st} * {qt} = {pt} := {join})"))
                continue
            f = -1 if b < 0 else min(sp.primefactors(b))
            if b / f == 1:
                continue
            (p, pt), (r, rt) = power(sp.Integer(f), e), power(sp.Integer(b / f), e)
            out.append((s - p * r, f"({st} = {pt} * {rt} := {join})"))
        return out

    def nonzero_expr(self, expr: sp.Expr) -> str:
        """A Lean proof that ``expr`` as written by :meth:`text` is nonzero."""
        expr = sp.sympify(expr)
        if self.alg is not None and expr.has(self.alg.theta):
            inv = self.alg.inverse(expr)
            body = self.prove(expr * inv, sp.Integer(1))
            return (
                f"(left_ne_zero_of_mul_eq_one (show {self.text(expr)} * {self.text(inv)} = 1 "
                f"{body}))"
            )
        if expr == 1:
            return "one_ne_zero"
        if expr.is_Rational and not expr.is_Integer:
            return f"(by norm_num : {self.text(expr)} ≠ 0)"
        if expr.is_Mul:
            args = list(expr.args)
            proof = self.nonzero_expr(args[0])
            for a in args[1:]:
                proof = f"(mul_ne_zero {proof} {self.nonzero_expr(a)})"
            return proof
        if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
            return f"(pow_ne_zero {int(expr.args[1])} {self.nonzero_expr(expr.args[0])})"
        if isinstance(expr, Inv):
            return f"(inv_ne_zero {self.nonzero_expr(expr.args[0])})"
        if expr == II:
            return "Complex.I_ne_zero"
        return self.nonzero(expr)

    def _gauss_relation(
        self,
        p: int,
        m: int,
        atoms: dict[sp.Expr, sp.Symbol],
        poly: Callable[[sp.Expr], sp.Expr],
    ) -> tuple[sp.Expr, str] | None:
        """``Σ_k (k/p) om m ^ (k m/p) = I^h (-1)^g √p`` (``gauss_rt``, h = (p-1)/2) as a relation
        over the atoms, ``I^h`` written as ``(-1)^(h/2)`` for even ``h``, else through the atom
        ``I`` or ``I = om m' ^ (m'/4)``; None when ``h`` is odd and neither atom is present."""
        from archytaszx.algebra.pathsum import legendre

        h = (p - 1) // 2
        q = m // p
        g = sum(1 for j in range(h) if p < 2 * (2 * j + 1))
        lgs = [legendre(k, p) if k % p else 0 for k in range(p)]
        steps: list[str] = []
        if h % 2 == 0:
            i_h: sp.Expr = sp.Integer(-1) ** (h // 2)
            steps.append(
                f"rw [show Complex.I ^ {h} = (-1) ^ {h // 2} by rw [show {h} = 2 * {h // 2} by "
                "norm_num, pow_mul, Complex.I_sq]] at g"
            )
        elif II in atoms:
            i_h = II**h
        else:
            four = next(
                (
                    int(a.args[0])
                    for a in atoms
                    if isinstance(a, Om) and a.args[0].is_Integer and int(a.args[0]) % 4 == 0
                ),
                None,
            )
            if four is None:
                return None
            i_h = Om(sp.Integer(four)) ** (four // 4 * h)
            steps.append(
                f"rw [I_sub {four} {four // 4} (by norm_num) (by norm_num), ← pow_mul] at g"
            )
        lhs = sp.Add(*(c * Om(sp.Integer(m)) ** (k * q) for k, c in enumerate(lgs) if c))
        rhs = i_h * sp.Integer(-1) ** g * Rt(sp.Integer(p))
        n = h * p + 2 * p
        lg_rw = ", ".join(f"show QSem.lg {p} {k} = {c} from by decide" for k, c in enumerate(lgs))
        tactic = "; ".join(
            [
                (
                    f"have g := gauss_rt {p} {n} (by norm_num) (by norm_num) (by decide +kernel) "
                    "(by decide +kernel)"
                ),
                f"rw [om_sub {m} {p} {q} (by norm_num) (by norm_num)] at g",
                (
                    f"simp only [Finset.sum_range_succ, Finset.sum_range_zero, {lg_rw}, "
                    f"show gneg {p} = {g} from by decide] at g"
                ),
                *steps,
                "push_cast at g",
                "linear_combination g",
            ]
        )
        statement = f"{self.text(lhs)} = {self.text(rhs)}"
        return poly(lhs) - poly(rhs), f"({statement} := (by {tactic}))"

    def prove(self, lhs: sp.Expr, rhs: sp.Expr) -> str:
        """A Lean tactic proving ``lhs = rhs`` written by :meth:`text`."""
        relations: list[tuple[sp.Expr, str]] = []
        atoms: dict[sp.Expr, sp.Symbol] = {}

        def sym(atom: sp.Expr) -> sp.Symbol:
            if atom not in atoms:
                atoms[atom] = sp.Symbol(f"a{len(atoms)}")
            return atoms[atom]

        def poly(expr: sp.Expr) -> sp.Expr:
            if expr.is_Number:
                return expr
            if expr == II:
                s = sym(II)
                return s
            if expr.is_Symbol:
                return sym(expr)
            if expr.is_Add:
                return sp.Add(*(poly(a) for a in expr.args))
            if expr.is_Mul:
                return sp.Mul(*(poly(a) for a in expr.args))
            if expr.is_Pow and expr.args[1].is_Integer and int(expr.args[1]) >= 0:
                return poly(expr.args[0]) ** int(expr.args[1])
            if expr.is_Pow and expr.args[1].free_symbols:
                base, exp = expr.args
                const, rest = sp.expand(exp).as_coeff_Add()
                if not const.is_Integer or int(const) < 0:
                    raise ScalarUnsupported(f"the exponent {exp}")
                return sym(sp.Pow(base, rest, evaluate=False)) * poly(base) ** int(const)
            if isinstance(expr, NC):
                return poly(expr.args[0])
            if isinstance(expr, (Rt, Cr, Om, Ex, Inv, GS, ModDelta, ModGcd)):
                return sym(expr)
            raise ScalarUnsupported(f"no polynomial model for {expr}")

        diff = sp.expand(poly(lhs) - poly(rhs))
        if diff == 0:
            return "by ring"
        seen: set[sp.Expr] = set()
        queue = list(atoms)
        while queue:
            atom = queue.pop()
            if atom in seen:
                continue
            seen.add(atom)
            s = atoms[atom]
            if atom == II:
                relations.append((s**2 + 1, "Complex.I_sq"))
            elif self.alg is not None and atom == self.alg.theta:
                relations.append((poly(self.alg.poly), self.alg.relation))
            elif isinstance(atom, Rt):
                x = atom.args[0]
                before = set(atoms)
                square = f"(rt_sq' {self.nat_text(x)})"
                if self.range is not None and not (x.is_Symbol or x.is_Integer):
                    side = self.text(atom)
                    square = f"({side} ^ 2 = {self.text(x)} := (by rw [rt_sq']; push_cast; ring))"
                relations.append((s**2 - poly(x), square))
                queue += [a for a in atoms if a not in before]
            elif isinstance(atom, Cr):
                before = set(atoms)
                square = (
                    f"(Complex.cpow_nat_inv_pow {self.text(atom.args[0])} (n := 2) two_ne_zero)"
                )
                relations.append((s**2 - poly(atom.args[0]), square))
                queue += [a for a in atoms if a not in before]
            elif isinstance(atom, Om) and not atom.args[0].is_number:
                continue
            elif isinstance(atom, Om):
                m = atom.args[0]
                if not m.is_Integer:
                    raise ScalarUnsupported("a root of unity of symbolic order")
                order = int(m)
                if max(sp.primefactors(order), default=1) > MOST_PRIME:
                    raise ScalarUnsupported(
                        f"a root of unity of order {order}, with a prime factor above {MOST_PRIME}"
                    )
                relations.append((s**order - 1, f"(om_pow_self {order} (by norm_num))"))
                for prime in sp.primefactors(order):
                    step = order // prime
                    rel = sp.Add(*(s ** (j * step) for j in range(prime)))
                    text = " + ".join(
                        "(1 : ℂ)" if j == 0 else f"om {order} ^ {j * step}" for j in range(prime)
                    )
                    proof = (
                        f"({text} = 0 := (by simpa [Finset.sum_range_succ] using "
                        f"om_geom {order} {prime} (by norm_num) (by norm_num) (by norm_num)))"
                    )
                    relations.append((rel, proof))
            elif isinstance(atom, Inv):
                before = set(atoms)
                inner = poly(atom.args[0])
                inner_atom = atom.args[0]
                proof = self.nonzero(inner_atom)
                relations.append((inner * s - 1, f"(mul_inv_cancel₀ {proof})"))
                queue += [a for a in atoms if a not in before]
        orders = sorted(int(a.args[0]) for a in atoms if isinstance(a, Om) and a.args[0].is_Integer)
        for small in orders:
            big = next((b for b in orders if b > small and b % small == 0), None)
            if big is not None:
                relations.append(
                    (
                        atoms[Om(sp.Integer(small))] - atoms[Om(sp.Integer(big))] ** (big // small),
                        f"(om_sub {big} {small} {big // small} (by norm_num) (by norm_num))",
                    )
                )
        for root, base, other in ((2, 8, 7), (3, 12, 11)):
            if Rt(sp.Integer(root)) not in atoms:
                continue
            for atom in list(atoms):
                if isinstance(atom, Om) and atom.args[0].is_Integer and atom.args[0] % base == 0:
                    m = int(atom.args[0])
                    q = m // base
                    s = atoms[atom]
                    relations.append(
                        (
                            atoms[Rt(sp.Integer(root))] - s**q - s ** (other * q),
                            f"(rt_sub{root} {m} {q} (by norm_num) (by norm_num))",
                        )
                    )
        if II in atoms:
            for atom in list(atoms):
                if isinstance(atom, Om) and atom.args[0].is_Integer and atom.args[0] % 4 == 0:
                    m = int(atom.args[0])
                    relations.append(
                        (
                            atoms[II] - atoms[atom] ** (m // 4),
                            f"(I_sub {m} {m // 4} (by norm_num) (by norm_num))",
                        )
                    )
        if Rt(sp.Integer(5)) in atoms:
            for atom in list(atoms):
                if isinstance(atom, Om) and atom.args[0].is_Integer and atom.args[0] % 5 == 0:
                    m = int(atom.args[0])
                    q = m // 5
                    s = atoms[atom]
                    relations.append(
                        (
                            atoms[Rt(sp.Integer(5))] - 1 - 2 * s**q - 2 * s ** (4 * q),
                            f"(rt_sub5 {m} {q} (by norm_num) (by norm_num))",
                        )
                    )
        for atom in list(atoms):
            if not (isinstance(atom, Rt) and atom.args[0].is_Integer):
                continue
            p = int(atom.args[0])
            if p in (2, 3, 5) or not sp.isprime(p):
                continue
            for om_atom in list(atoms):
                if not (isinstance(om_atom, Om) and om_atom.args[0].is_Integer):
                    continue
                m = int(om_atom.args[0])
                if m % p == 0:
                    found = self._gauss_relation(p, m, atoms, poly)
                    if found is not None:
                        relations.append(found)
        for atom in list(atoms):
            if atom.is_Pow and atom.args[1].free_symbols and isinstance(atom.args[0], Inv):
                inner = atom.args[0].args[0]
                partner = sp.Pow(inner, atom.args[1], evaluate=False)
                if partner in atoms:
                    e = self.nat_text(atom.args[1])
                    stmt = f"{self.text(inner)} ^ {e} * ({self.text(inner)})⁻¹ ^ {e} = 1"
                    proof = (
                        f"({stmt} := (by rw [← mul_pow, mul_inv_cancel₀ "
                        f"{self.nonzero(inner)}, one_pow]))"
                    )
                    relations.append((atoms[partner] * atoms[atom] - 1, proof))
        if self.range is not None:
            relations += self._power_relations(atoms, sym)
        gens = list(atoms.values())
        if not gens or not relations:
            raise ScalarUnsupported(f"{lhs} = {rhs} does not hold")
        quotients = _lift(diff, [r for r, _ in relations], gens)
        if quotients is None:
            raise ScalarUnsupported(f"{lhs} = {rhs} is not implied by the relations")
        back = {s: a for a, s in atoms.items()}
        haves = []
        terms = []
        for i, (q, (_, proof)) in enumerate(zip(quotients, relations, strict=True)):
            q = sp.expand(q)
            if q == 0:
                continue
            if proof.startswith("(") and ":= (by" in proof:
                haves.append(f"have r{i} : {proof[1:-1]}")
            else:
                haves.append(f"have r{i} := {proof}")
            cof = self.text(q.xreplace(back)) if self.range is None else self._cofactor(q, back)
            terms.append(f"({cof}) * r{i}")
        if not terms:
            return "by ring"
        return "by " + "; ".join([*haves, "linear_combination " + " + ".join(terms)])


def _lift(target: sp.Expr, rels: list[sp.Expr], gens: list[sp.Symbol]) -> list[sp.Expr] | None:
    """Cofactors ``c`` with ``target = Σ c_i rels_i``, or None if ``target`` is not in the
    ideal; division by ``rels`` in order, else Buchberger's algorithm over grevlex with the
    Gebauer–Möller pair criteria, the sugar selection strategy and every basis element's
    cofactors tracked."""
    n = len(rels)
    polys: list[_Pol] = []
    cofs: list[list[_Pol]] = []
    leads: list[_Mono] = []
    sugar: list[int] = []
    active: list[int] = []
    pairs: list[tuple[int, tuple[int, _Mono], int, int, _Mono]] = []

    def poly(e: sp.Expr) -> _Pol:
        return {
            m: Fraction(int(c.p), int(c.q))
            for m, c in sp.Poly(e, *gens, domain="QQ").terms()
            if c != 0
        }

    def reduce(f: _Pol, cof: list[_Pol], using: Sequence[int]) -> _Pol:
        rem: _Pol = {}
        while f:
            m = max(f, key=_grevlex)
            c = f[m]
            for k in using:
                gm = leads[k]
                if _divides(gm, m):
                    t = tuple(x - y for x, y in zip(m, gm, strict=True))
                    q = c / polys[k][gm]
                    _axpy(f, q, t, polys[k])
                    for ci, gi in zip(cof, cofs[k], strict=True):
                        _axpy(ci, q, t, gi)
                    break
            else:
                rem[m] = c
                del f[m]
        return rem

    def add(f: _Pol, cof: list[_Pol], s: int) -> None:
        h = len(polys)
        hm = max(f, key=_grevlex)
        polys.append(f)
        cofs.append(cof)
        leads.append(hm)
        sugar.append(s)
        fresh = [(g, _lcm(hm, leads[g])) for g in active]
        kept: list[tuple[int, _Mono]] = []
        while fresh:
            g, l1 = fresh.pop(0)
            if _coprime(hm, leads[g]) or not any(_divides(l2, l1) for _, l2 in fresh + kept):
                kept.append((g, l1))
        pairs[:] = [
            p
            for p in pairs
            if not (
                _divides(hm, p[4])
                and _lcm(leads[p[2]], hm) != p[4]
                and _lcm(leads[p[3]], hm) != p[4]
            )
        ]
        for g, l1 in kept:
            if not _coprime(hm, leads[g]):
                d = sum(l1)
                ps = max(s + d - sum(hm), sugar[g] + d - sum(leads[g]))
                pairs.append((ps, _grevlex(l1), h, g, l1))
        active[:] = [g for g in active if not _divides(hm, leads[g])] + [h]

    for i, r in enumerate(rels):
        f = poly(r)
        if f:
            cof: list[_Pol] = [{} for _ in range(n)]
            cof[i] = {(0,) * len(gens): Fraction(1)}
            add(f, cof, max(sum(m) for m in f))
    out: list[_Pol] = [{} for _ in range(n)]
    if not reduce(poly(target), out, range(len(polys))):
        return _cofactors(out, gens)
    while pairs:
        best = min(range(len(pairs)), key=lambda k: pairs[k][:2])
        ps, _, i, j, lc = pairs.pop(best)
        ti = tuple(z - x for z, x in zip(lc, leads[i], strict=True))
        tj = tuple(z - x for z, x in zip(lc, leads[j], strict=True))
        ci = -1 / polys[i][leads[i]]
        cj = 1 / polys[j][leads[j]]
        spoly: _Pol = {}
        _axpy(spoly, ci, ti, polys[i])
        _axpy(spoly, cj, tj, polys[j])
        scof: list[_Pol] = [{} for _ in range(n)]
        for k in range(n):
            _axpy(scof[k], ci, ti, cofs[i][k])
            _axpy(scof[k], cj, tj, cofs[j][k])
        r = reduce(spoly, scof, active)
        if r:
            add(r, scof, ps)
    out = [{} for _ in range(n)]
    if reduce(poly(target), out, range(len(polys))):
        return None
    return _cofactors(out, gens)


def _cofactors(cof: list[_Pol], gens: list[sp.Symbol]) -> list[sp.Expr]:
    """The negated cofactor polynomials as sympy expressions."""
    return [
        (-sp.Poly.from_dict(c, *gens, domain="QQ")).as_expr() if c else sp.Integer(0) for c in cof
    ]


def _grevlex(m: _Mono) -> tuple[int, _Mono]:
    """The sort key of ``m`` in the graded reverse lexicographic order."""
    return sum(m), tuple(-x for x in reversed(m))


def _divides(a: _Mono, b: _Mono) -> bool:
    return all(x <= y for x, y in zip(a, b, strict=True))


def _lcm(a: _Mono, b: _Mono) -> _Mono:
    return tuple(max(x, y) for x, y in zip(a, b, strict=True))


def _coprime(a: _Mono, b: _Mono) -> bool:
    return all(x == 0 or y == 0 for x, y in zip(a, b, strict=True))


def _axpy(f: _Pol, c: Fraction, m: _Mono, g: _Pol) -> None:
    """``f -= c · x^m · g`` in place."""
    for gm, gc in g.items():
        t = tuple(x + y for x, y in zip(m, gm, strict=True))
        v = f.get(t, Fraction(0)) - c * gc
        if v:
            f[t] = v
        else:
            f.pop(t, None)
