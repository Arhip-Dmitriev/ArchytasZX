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

"""Lean export of the kernel rules within and recursion on general boxes.

``within`` opens the links between the context and what is in it: two parts, one the same on both
sides, one the premise with its slots under other names. ``recursion`` is a strong induction on one
of the counts that get smaller.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import replace
from typing import TYPE_CHECKING

from archytaszx.diagram import family_moves
from archytaszx.diagram.family_glue import Context, Slots, at_terms, glue
from archytaszx.diagram.general import GeneralDiagram
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.links import Wires, member
from archytaszx.diagram.ranges import (
    both,
    conjuncts,
    satisfiable,
    subst_cond,
    var,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import _Fam, prop
from archytaszx.semantics.lean_range_match import Joints, _own, _Way, as_it_is, match_lemma

if TYPE_CHECKING:
    from archytaszx.semantics.kernel import Pair, Theorem
    from archytaszx.semantics.lean_range_steps import RangeExport


def within_lemma(out: RangeExport, big: Pair, small: Pair, context: Context) -> str:
    """The sides ``big``, those of ``small`` in ``context``, are equal when those of ``small`` are:
    the name of the lemma."""
    from archytaszx.semantics.kernel import opened, split_parts

    a, c = out.fam(big[0]), out.fam(big[1])
    outside = frozenset(range(len(_family(context.around).nodes)))
    cuts = _joints(big[0], outside), _joints(big[1], outside)
    pair = opened(*big, *cuts)
    parts = split_parts(*pair, outside, outside)
    x, y = out.fam(pair[0]), out.fam(pair[1])
    if out.fam(parts[0][0]).name != out.fam(parts[0][1]).name:
        raise NetUnsupported("a context written in two ways")
    out.heads.add("import ArchytasZX.RangeMatch")
    params, assumed = a.params, a.family.assumed
    args, head = out.args(params, "(by gd)"), out.binders(params, assumed)
    s, t = out.fam(small[0]), out.fam(small[1])
    given = f"(ih : ∀ σ, {s.call}.ev σ = {t.call}.ev σ)"

    inner = out.fresh("r")
    lemmas, beta = [], ""
    ends = [out.fam(d) for d in parts[1]]
    for one, two in zip(ends, (s, t), strict=True):
        there, back, legs = as_it_is(one, two)
        joints = replace(_slots(one, two, context.inner), name=beta)
        name, beta = match_lemma(out, one, two, there, back, legs, joints)
        lemmas.append(name)
    out.decls.append(
        f"theorem {inner} {head}\n    {given} (σ : Lab → ℕ) :\n"
        f"    {ends[0].call}.ev σ = {ends[1].call}.ev σ := by\n"
        f"  refine (GFam.ev_map ({lemmas[0]} {args}) σ).trans ?_\n"
        f"  refine (ih _).trans ?_\n"
        f"  exact (GFam.ev_map ({lemmas[1]} {args}) σ).symm"
    )
    apart = out.fresh("o")
    calls = ["(Eq.refl _)", f"({inner} {args} ih _)"]
    body = out.in_parts(x, y, (outside, outside), parts, calls)
    out.decls.append(
        f"theorem {apart} {head}\n    {given} (σ : Lab → ℕ) :\n"
        f"    {x.call}.ev σ = {y.call}.ev σ := by\n{body}"
    )
    whole = out.fresh("q")
    body = out.opened(a, c, x, y, cuts, f"{apart} {args} ih")
    out.decls.append(
        f"theorem {whole} {head}\n    {given} (σ : Lab → ℕ) :\n"
        f"    {a.call}.ev σ = {c.call}.ev σ := by\n{body}"
    )
    return whole


def _family(d: Diagram):  # type: ignore[no-untyped-def]
    assert d.family is not None
    return d.family


def _joints(d: Diagram, outside: frozenset[int]) -> list[tuple[int, bool]]:
    """The links between the nodes ``outside`` and the others, the end outside first."""
    out = []
    for i, w in enumerate(_family(d).wires):
        if w.kind == "link":
            at = [int(ref.node_id) in outside for ref, _ in w.ends]
            if at[0] != at[1]:
                out.append((i, at[1]))
    return out


def _slots(one: _Fam, two: _Fam, inner: tuple[Slots, ...]) -> Joints:
    """Each slot family of ``one``, opened at an inner item, as slots of ``two``."""
    if len(one.items) != len(inner):
        raise NetUnsupported("another count of joints of a context")
    assumed = one.family.assumed
    back: list[list[_Way]] = [[] for _ in two.items]
    to = []
    for n, (w, at) in enumerate(zip(one.items, inner, strict=True)):
        to.append((at.item, at.terms))
        wire: Wires[int] = Wires(w.kind, w.range, ((0, at.terms),), w.text)
        rng = two.items[at.item].range
        cond, found = member(wire, 0, rng.vars)
        if satisfiable(assumed, _own(rng), cond):
            back[at.item].append(_Way(cond, n, tuple(found[x] for x in w.range.names)))
    return Joints(to, back)


def recursion_body(out: RangeExport, t: Theorem, a: _Fam, c: _Fam) -> str:
    """The proof of a recursion."""
    from archytaszx.semantics.kernel import step_sides

    steps: Mapping[str, int] = t.inference.data["steps"]  # type: ignore[assignment]
    context: Context = t.inference.data["context"]  # type: ignore[assignment]
    values: tuple[Mapping[str, int], ...] = t.inference.data["bases"]  # type: ignore[assignment]
    *bases, first, second = t.inference.premises
    one, two = step_sides(t.lhs, t.rhs, steps, context)
    names = out.premise(first, *one), out.premise(second, *two)

    whole = t.lhs, family_moves.aligned(t.lhs, t.rhs)
    if out.fam(whole[1]).name != c.name:
        raise NetUnsupported("a side written over other index names")
    put = {n: var(n) + by for n, by in steps.items()}
    when = conjuncts(both(subst_cond(a.family.assumed, put), a.family.assumed))
    around = GeneralDiagram(
        replace(_family(context.around), stated=when), context.around.scalar, {}
    )
    context = Context(around, context.inner)
    small = at_terms(whole[0], {}, when), at_terms(whole[1], {}, when)
    glued = glue(context, small[0]), glue(context, small[1])
    if [out.fam(d).name for d in glued] != [out.fam(d).name for d in (one[1], two[0])]:
        raise NetUnsupported("a context written over other index names")
    lemma = within_lemma(out, (one[1], two[0]), small, context)
    s, x = [out.fam(d) for d in small], (out.fam(one[0]), out.fam(two[1]))

    params = a.params
    lower = {n: f"m{i}" for i, n in enumerate(steps)}
    text = {**params, **lower}
    raised = {n: f"({q} + {steps[n]})" if n in steps else q for n, q in params.items()}
    maps = {}
    for given, news in ((raised, x), (params, s)):
        for side, (old, new) in enumerate(zip((a, c), news, strict=True)):
            copy = replace(new, call=f"({old.name} {out.args(given, '(by gd)')})")
            name, _ = match_lemma(out, copy, new, *as_it_is(copy, new))
            maps[given is raised, side] = f"GFam.ev_map ({name} {out.args(text, '(by gd)')}) σ"

    args = out.args(text, "(by gd)")
    lead, *others = [params[n] for n in steps]
    also = "".join(f"{q} " for q in others)
    before = prop(subst_cond(a.family.assumed, {n: var(n) - by for n, by in steps.items()}), params)
    split, proofs = [], []
    for at, base in zip(values, bases, strict=True):
        split.append(" ∧ ".join(f"{params[n]} = {k}" for n, k in at.items()))
        proof = out.base(base, t, a, c, dict(at))
        proofs.append(f"  · obtain {_both(len(at))} := h\n{proof}\n")
    cases = " | ".join("h" for _ in (*split, before))
    found = "".join(
        f"    obtain ⟨{lower[n]}, rfl⟩ : ∃ m, {params[n]} = m + {by} := "
        f"⟨{params[n]} - {by}, by gd⟩\n"
        for n, by in steps.items()
    )
    smaller = " ".join([lower[n] for n in steps if n != next(iter(steps))])
    smaller = f"{smaller} " if smaller else ""
    lead_low = lower[next(iter(steps))]
    return (
        f"  revert {also}hp σ\n  induction {lead} using Nat.strong_induction_on with\n"
        f"  | _ {lead} ih =>\n  intro {also}hp σ\n"
        f"  rcases (by gd : {' ∨ '.join([*split, before])}) with {cases}\n"
        + "".join(proofs)
        + "  · skip\n"
        + found
        + f"    refine ({maps[True, 0]}).trans ?_\n"
        + f"    refine ({names[0]} {args} _).trans ?_\n"
        + f"    refine ({lemma} {args} (fun σ => ({maps[False, 0]}).symm.trans\n"
        + f"      ((ih {lead_low} (by omega) {smaller}(by gd) σ).trans\n"
        + f"        ({maps[False, 1]}))) _).trans ?_\n"
        + f"    refine ({names[1]} {args} _).trans ?_\n"
        + f"    exact ({maps[True, 1]}).symm"
    )


def _both(n: int) -> str:
    """The pattern of ``n`` equations."""
    return "rfl" if n == 1 else f"⟨{', '.join(['rfl'] * n)}⟩"


__all__ = ["recursion_body", "within_lemma"]
