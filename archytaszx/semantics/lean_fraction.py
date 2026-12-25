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

"""Lean proofs of a pair whose scalars are equal as fractions but written differently.

:func:`export_fraction` proves the pair with both scalars 1 by its own export, the equality of
the two scalars by ``field_simp`` and ``ring`` where every divisor is nonzero, and joins them.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import replace

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.lean_net import NetUnsupported, _Export, _paren, scalar_counts

__all__ = ["export_fraction", "same_fraction", "unproved_scalars"]

BASE_NS = "ArchytasZX.Export.Unscaled"
_EXPORT = re.compile(r"\bArchytasZX\.Export\b(?!\.)")
_BODY = re.compile(r"DEqual (\(E [^()]*\)|E) 1 (\w+) 1 (\w+)")


def _divisors(*scalars: sp.Expr) -> list[sp.Expr]:
    """The bases of the negative powers of ``scalars``."""
    powers = {p for s in scalars for p in s.atoms(sp.Pow) if p.exp.is_negative}
    return sorted({p.base for p in powers if p.base.free_symbols}, key=str)


def same_fraction(left: Diagram, right: Diagram) -> bool:
    """Whether the scalars differ as written, are quotients of polynomials in integer symbols
    with rational coefficients, and are equal."""
    a, b = left.scalar.to_sympy(), right.scalar.to_sympy()
    names = a.free_symbols | b.free_symbols
    if a == b or not _divisors(a, b) or not all(x.is_integer for x in names):
        return False
    if not all(e.is_rational_function(*names) for e in (a, b)):
        return False
    top = sp.together(a - b).as_numer_denom()[0]
    return bool(sp.expand(top) == 0)


def unproved_scalars(left: Diagram, right: Diagram) -> bool:
    """Whether the scalars differ as written, have a divisor with a symbol and are no
    :func:`same_fraction`."""
    a, b = left.scalar.to_sympy(), right.scalar.to_sympy()
    return a != b and bool(_divisors(a, b)) and not same_fraction(left, right)


def _unscaled(diagram: Diagram) -> Diagram:
    """``diagram`` with scalar 1 and no recorded divisor."""
    out = diagram.copy()
    out.set_scalar(Scalar(sp.Integer(1)))
    out.set_divisors(())
    return out


def _nonzero(out: _Export, base: sp.Expr, tag: str) -> list[str]:
    """The Lean lines of ``tag : base ≠ 0`` from the hypotheses of ``out``."""
    text = out.text(out.sc.model(base))
    unit, parts = sp.factor_list(base)
    lines, names = [], []
    for i, (factor, power) in enumerate(parts):
        f = sp.sympify(factor)
        shown = out.text(out.sc.model(f))
        name = f"{tag}_{i}"
        poly = sp.Poly(f, *sorted(f.free_symbols, key=str))
        if poly.total_degree() == 1:
            whole = " + ".join(
                f"({c} : ℤ)"
                + "".join(
                    f" * ({out.sym.name(x, 'ℕ')} : ℤ)"
                    for x, k in zip(poly.gens, m, strict=True)
                    if k
                )
                for m, c in poly.terms()
            )
            proof = (
                "by\n    first\n    | assumption\n    | intro h\n"
                f"      have h1 : (({whole} : ℤ) : ℂ) = 0 := by push_cast; linear_combination h\n"
                f"      have h2 : {whole} = 0 := by exact_mod_cast h1\n      omega"
            )
        else:
            proof = "by first | assumption | exact_mod_cast (by positivity)"
        lines.append(f"  have {name} : {shown} ≠ 0 := {proof}")
        names.append(f"(pow_ne_zero {power} {name})")
    product = " * ".join(
        [f"({unit} : ℂ)", *(f"{out.text(out.sc.model(sp.sympify(f)))} ^ {p}" for f, p in parts)]
    )
    joined = "(by norm_num)"
    for n in names:
        joined = f"(mul_ne_zero {joined} {n})"
    lines.append(f"  have {tag} : {text} ≠ 0 := by")
    lines.append(f"    have e : {text} = {product} := by ring")
    lines.append(f"    rw [e]; exact {joined}")
    return lines


def _equality(out: _Export, a: sp.Expr, b: sp.Expr, stated: str) -> list[str]:
    """The Lean lines of ``hc : stated``, ``a = b``: every inverse a multiple of the inverse ``w``
    of the least common multiple of the divisors, and the difference a multiple of ``w`` times it
    minus 1."""
    bases = _divisors(a, b)
    whole = sp.lcm_list(bases)
    lines = _nonzero(out, whole, "hz")
    out.sym.params["w_lean_inverse"] = ("w", "ℂ")
    w = sp.Symbol("w_lean_inverse")

    def text(e: sp.Expr) -> str:
        return out.text(out.sc.model(sp.expand(e)))

    lines.append(f"  obtain ⟨w, hw⟩ : ∃ w : ℂ, {text(whole)} * w = 1 := ⟨_, mul_inv_cancel₀ hz⟩")
    swaps = {}
    for i, base in enumerate(bases):
        part = sp.cancel(whole / base)
        swaps[base] = part * w
        lines.append(
            f"  have hi{i} : ({text(base)})⁻¹ = {_paren(text(part))} * w :=\n"
            "    inv_eq_of_mul_eq_one_right (by linear_combination hw)"
        )

    inverses = {
        p: swaps.get(p.base, p.base) ** -p.exp
        for e in (a, b)
        for p in e.atoms(sp.Pow)
        if p.exp.is_negative
    }
    inverses = {p: v for p, v in inverses.items() if p.base.free_symbols}
    factor = sp.cancel(sp.expand(a.xreplace(inverses) - b.xreplace(inverses)) / (whole * w - 1))
    if not factor.is_polynomial(w, *whole.free_symbols):
        raise NetUnsupported("the scalars are not one fraction written in two ways")
    names = ", ".join(f"hi{i}" for i in range(len(bases)))
    return [
        *lines,
        f"  have hc : {stated} := by",
        f"    simp only [mul_inv, ← inv_pow, {names}]",
        f"    linear_combination {_paren(text(factor))} * hw",
    ]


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

    if left.bang_boxes or right.bang_boxes or not same_fraction(left, right):
        raise NetUnsupported("the scalars are not one fraction written in two ways")
    source = _equal_source(_unscaled(left), _unscaled(right), describe)
    try:
        final, binders, body = _final(source, "main")
    except RestrictUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc
    read = _BODY.fullmatch(" ".join(body.split()))
    if read is None or "\naxiom " in source:
        raise NetUnsupported("the pair without its scalars has no proof over the diagrams")
    env, d0, d1 = read.groups()

    parts = []
    for side in (left, right):
        part = Diagram()
        part.set_scalar(side.scalar)
        part.set_divisors(side.divisors)
        parts.append(part)
    out = _Export(describe or (lambda d: ""))
    out.sym.counts = scalar_counts(*parts)
    symbols = {str(x): x for p in parts for x in p.scalar.to_sympy().free_symbols}
    for x in symbols.values():
        out.sym.name(x, "ℕ")
    c0, c1 = (out.text(out.scalar(p.scalar)) for p in parts)
    out.set_params(*parts)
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
    facts = _equality(out, parts[0].scalar.to_sympy(), parts[1].scalar.to_sympy(), f"{c0} = {c1}")
    lines = [
        f"/-- `{c0} = {c1}` where no divisor is 0, and the pair with both scalars 1 ({spot}). -/",
        f"theorem {name}_diagrams {' '.join(b.text() for b in kept)} :",
        f"    DEqual {env} {_paren(c0)} {spot}.{d0} {_paren(c1)} {spot}.{d1} := by",
        *facts,
        f"  have h := {spot}.{final} {args}",
        "  refine ⟨h.1, fun σ hσ => ?_⟩",
        "  have e := h.2 σ hσ",
        "  simp only [one_mul] at e",
        "  rw [e, hc]",
    ]
    note = "  The scalars are one fraction written in two ways: the pair with both scalars 1, then"
    head = source.split("-/\n", 1)[0].removeprefix("/-\n") if source.startswith("/-") else ""
    return (
        f"/-\n{note}\n  the equality of the scalars.\n{head}-/\n\n"
        + "\n".join(imports)
        + f"\n{text.rstrip()}\n\nnamespace ArchytasZX.Export\n\nopen ArchytasZX\n\n"
        + "\n".join(lines)
        + "\n\nend ArchytasZX.Export\n"
    )
