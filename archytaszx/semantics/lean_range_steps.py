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

"""Lean export of a kernel theorem on diagrams with general boxes: one lemma per inference.

``tidy`` goes through ``GFam.ev_map``, ``cut`` through ``GFam.cut_congr``, ``parts`` and ``copies``
through ``GFam.place_congr``, ``without_boxes`` through ``Fam.net_congr`` over the network export
of its premise. A rule without a lemma raises NetUnsupported.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping, Sequence
from typing import TYPE_CHECKING, Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram import family_moves, family_parts
from archytaszx.diagram.family_fuse import Joint
from archytaszx.diagram.family_glue import Context
from archytaszx.diagram.family_match import Legs, Piece
from archytaszx.diagram.family_moves import _solved, _value_of, _without
from archytaszx.diagram.general import Family
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.mixed import is_pure
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Lin,
    Term,
    Word,
    both,
    equal,
    hidden,
    num,
    satisfiable,
    subst,
    subst_cond,
    var,
)
from archytaszx.semantics.lean_imports import light_imports
from archytaszx.semantics.lean_net import NetUnsupported, _Export
from archytaszx.semantics.lean_range import (
    LISTED,
    FamWriter,
    WordText,
    _Alt,
    _alt,
    _cases,
    _Fam,
    _label,
    _Map,
    _pick,
    _proof,
    _table,
    further,
    nat,
    prop,
    sizes,
    where_stated,
)
from archytaszx.semantics.lean_range_fuse import fuse_lemmas
from archytaszx.semantics.lean_range_items import labels_apart, wired_lemma
from archytaszx.semantics.lean_range_match import bypass_lemma, match_lemma, straight_lemma
from archytaszx.semantics.lean_range_read import ReadBackError, read_back
from archytaszx.semantics.lean_range_recur import recursion_body, within_lemma
from archytaszx.semantics.lean_range_remove import Data, removal_body
from archytaszx.semantics.lean_range_unroll import Unrolled, _texts, unroll_lemma, unrolled
from archytaszx.semantics.lean_stated import Hypothesis, LeanText, binders, typed

if TYPE_CHECKING:
    from archytaszx.semantics.kernel import Cuts, Pair, Theorem

Spot = tuple[int, list[str]]
"""A family and Lean terms for its indices."""

LISTED_RULES = ("relabel", "tidy", "parts", "copies", "without_boxes", "cases", "no_values")
"""The rules exported for kinds that name their ports."""
EMPTY_LIST = "absurd h (List.not_mem_nil)"


def _rows(alts: Sequence[_Alt], on: str, one: Callable[[int], str]) -> str:
    """One bullet: a line per family of the label ``on``."""
    if not alts:
        return "  · exact fun _ h => h.elim\n"
    lines = "".join(f"    · {one(i)}\n" for i in range(len(alts)))
    return f"  · rintro {on} {_cases(alts)}\n{lines}"


def _same_slots(a: _Fam, c: _Fam) -> str:
    """The two sides have the same slots."""
    if not a.slots:
        return "exact fun _ => Iff.rfl"
    rows = "".join(
        f"\n      · exact {_pick(i, len(a.slots), _proof(x.binders))}"
        for i, x in enumerate(a.slots)
    )
    return (
        "intro b\n    constructor\n"
        f"    · rintro {_cases(a.slots)}{rows}\n    · rintro {_cases(c.slots)}{rows}"
    )


def _by_value(turns: Sequence[int] | None, table: str) -> str:
    """One more way to compare phases: at each index, up to the whole turns of ``turns``."""
    if turns is None:
        return ""
    rows = ", ".join(f"GFam.ex_turn ({z}) (by norm_num [{table}])" for z in turns)
    return f" | (replace hk : k < {len(turns)} := hk; interval_cases k; exacts [{rows}])"


class RangeExport(FamWriter):
    """The Lean file of one theorem."""

    def __init__(self) -> None:
        super().__init__()
        self.leaves = 0
        self.plain: list[str] = []
        self.proved: dict[tuple[str, str], str] = {}
        self.rates: dict[str, str] = {}
        self.held: dict[str, list[Hypothesis]] = {}
        self.heads = {"import ArchytasZX.RangeMore", "import ArchytasZX.RangeScalar"}

    def theorem(self, t: Theorem) -> str:
        """The lemma ``lhs.ev σ = rhs.ev σ`` of ``t``."""
        a, c = self.fam(t.lhs), self.fam(t.rhs)
        key = (a.name, c.name)
        if key not in self.proved:
            rules = {
                "refl": self.relabel,
                "relabel": self.relabel,
                "tidy": self.tidied,
                "cut": self.cut,
                "parts": self.parts,
                "copies": self.copies,
                "without_boxes": self.without_boxes,
                "removal": self.removal,
                "cases": self.cases,
                "no_values": self.no_values,
                "join_items": self.join_items,
                "wires": self.wires,
                "renamed_copies": self.renamed_copies,
                "identities": self.identities,
                "straight": self.straight,
                "fused": self.fused,
                "within": self.within,
                "recursion": self.recursion,
                "trans": self.trans,
                "symm": self.symm,
            }
            rule = rules.get(t.inference.kind)
            if rule is None:
                raise NetUnsupported(f"the {t.inference.kind} rule of general boxes has no export")
            if t.inference.kind not in LISTED_RULES and any(
                self.named_legs(q, i) for q in (a, c) for i in range(len(q.nodes))
            ):
                raise NetUnsupported(f"a binder or splitter in the {t.inference.kind} rule")
            body = rule(t, a, c)
            name = self.fresh("t")
            self.decls.append(
                f"theorem {name} {self.binders(a.params, a.family.assumed)} (σ : Lab → ℕ) :\n"
                f"    {a.call}.ev σ = {c.call}.ev σ := by\n{body}"
            )
            self.proved[key] = name
        return self.proved[key]

    def premise(self, t: Theorem, a: Diagram, c: Diagram) -> str:
        """The lemma of the premise ``t``, which is about ``a`` and ``c``."""
        name = self.theorem(t)
        if (self.fam(a).name, self.fam(c).name) != (self.fam(t.lhs).name, self.fam(t.rhs).name):
            raise NetUnsupported("a premise written over other index names")
        return name

    def relabel(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        if a.name != c.name:
            raise NetUnsupported("two sides equal up to names, written differently")
        return "  rfl"

    def tidied(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        left = family_moves.tidy(t.lhs)
        right = family_moves.aligned(left, family_moves.tidy(t.rhs))
        name = self.premise(t.inference.premises[0], left, right)
        x, y = self.fam(left), self.fam(right)
        args = self.args(a.params, "(by gd)")
        one = self.map_lemma(a, x, _tidy_map(a, x), a.call)
        two = self.map_lemma(c, y, _tidy_map(c, y), c.call)
        return (
            f"  refine (GFam.ev_map ({one} {args}) σ).trans ?_\n"
            f"  refine ({name} {args} _).trans ?_\n"
            f"  exact (GFam.ev_map ({two} {args}) σ).symm"
        )

    # -- induction on a count --------------------------------------------------------------------

    def removal(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        if any(x.words for q in (a, c) for x in (*q.ports, *q.nodes)):
            raise NetUnsupported("an induction over a box with a word index")
        data = t.inference.data
        count, step, least = data["count"], data["step"], data["least"]
        assert isinstance(count, str) and isinstance(step, int) and isinstance(least, int)
        *bases, rest = t.inference.premises
        at = [k for k in range(least + step) if a.family.may(equal(var(count), num(k)))]
        proofs = {
            k: self.base(base, t, a, c, {count: k}) for k, base in zip(at, bases, strict=True)
        }
        found: Data = (count, step, least, data["maps"])  # type: ignore[assignment]
        name = self.theorem(rest)
        self.heads.add("import ArchytasZX.RangeRemove")
        return removal_body(self, (t.lhs, t.rhs), found, proofs.__getitem__, name)

    def base(self, t: Theorem, whole: Theorem, a: _Fam, c: _Fam, put: dict[str, int]) -> str:
        """The proof of ``whole`` with numbers for some counts from ``t``, which has them."""
        numbers = {n: str(k) for n, k in put.items()}
        calls = [
            f"({old.name} {self.args({**old.params, **numbers}, '(by gd)')})" for old in (a, c)
        ]
        if t.lhs.family is None or t.rhs.family is None:
            from archytaszx.semantics import kernel
            from archytaszx.semantics.family_proof import plain_proof

            made = [unrolled(d, put) for d in (whole.lhs, whole.rhs)]
            pair = made[0].diagram, made[1].diagram
            try:
                t = kernel.without_boxes(t, *pair)
            except kernel.KernelError as exc:
                again = plain_proof(*family_parts.plain_pair(*pair))
                if again is None:
                    raise NetUnsupported(f"a base case in another order: {exc}") from exc
                t = kernel.without_boxes(again, *pair)
            name = self.theorem(t)
            x, y = self.fam(t.lhs), self.fam(t.rhs)
            lemmas = [
                unroll_lemma(self, old, call, new, u)
                for old, call, new, u in zip((a, c), calls, (x, y), made, strict=True)
            ]
        else:
            name = self.theorem(t)
            x, y = self.fam(t.lhs), self.fam(t.rhs)
            lemmas = [
                self.map_lemma(old, new, _Follow(old, new).map(), call)
                for old, call, new in zip((a, c), calls, (x, y), strict=True)
            ]
        args = self.args(x.params, "(by gd)")
        return (
            f"    refine (GFam.ev_map ({lemmas[0]} {args}) σ).trans ?_\n"
            f"    refine ({name} {args} _).trans ?_\n"
            f"    exact (GFam.ev_map ({lemmas[1]} {args}) σ).symm"
        )

    def cases(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        first, second = t.inference.premises
        cond = t.inference.data["cond"]
        assert isinstance(cond, Cond)
        args = self.args(a.params, "(by gd)")
        names = [self.theorem(p) for p in (first, second)]
        return (
            f"  by_cases hc : {prop(cond, a.params)}\n"
            f"  · exact {names[0]} {args} σ\n  · exact {names[1]} {args} σ"
        )

    def no_values(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        return "  exfalso\n  gd"

    # -- boundary items --------------------------------------------------------------------------

    def join_items(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import joined_items

        groups: Sequence[Sequence[int]] = t.inference.data["groups"]  # type: ignore[assignment]
        left, right = joined_items(t.lhs, t.rhs, groups)
        name = self.premise(t.inference.premises[0], left, right)
        x, y = self.fam(left), self.fam(right)
        one = self.map_lemma(a, x, _join_map(a, x, groups), a.call)
        two = self.map_lemma(c, y, _join_map(c, y, groups), c.call, beta=self.beta)
        args = self.args(a.params, "(by gd)")
        return (
            f"  refine (GFam.ev_map ({one} {args}) σ).trans ?_\n"
            f"  refine ({name} {args} _).trans ?_\n"
            f"  exact (GFam.ev_map ({two} {args}) σ).symm"
        )

    def wires(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import wired

        items: tuple[Sequence[int], Sequence[int]] = t.inference.data["items"]  # type: ignore[assignment]
        left, right = wired(t.lhs, t.rhs, *items)
        name = self.premise(t.inference.premises[0], left, right)
        args = self.args(a.params, "(by gd)")
        out = ""
        for one in self.wired(t.lhs, items[0], left):
            out += f"  refine (GFam.ev_wired ({one} {args}) σ).trans ?_\n"
        out += f"  refine ({name} {args} σ).trans ?_\n"
        *more, last = self.wired(t.rhs, items[1], right) or [""]
        if not last:
            return out + "  rfl"
        for two in more:
            out += f"  refine Eq.trans ?_ (GFam.ev_wired ({two} {args}) σ).symm\n"
        return out + f"  exact (GFam.ev_wired ({last} {args}) σ).symm"

    def wired(self, d: Diagram, items: Sequence[int], end: Diagram) -> list[str]:
        """The lemmas that put a spider on each of ``items``: one lemma, or one per item where two
        spiders have a label in common."""
        if not items:
            return []
        if labels_apart(self.fam(d), self.fam(end), items):
            return [wired_lemma(self, self.fam(d), self.fam(end), items)]
        lemmas = []
        for k in items:
            more = family_parts.with_wires(d, [k])
            lemmas.append(wired_lemma(self, self.fam(d), self.fam(more), [k]))
            d = more
        if self.fam(d).name != self.fam(end).name:
            raise NetUnsupported("spiders on items in another order")
        return lemmas

    # -- copies under other names ----------------------------------------------------------------

    def renamed_copies(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        right = self.fam(family_moves.aligned(t.lhs, t.rhs))
        if right.name != c.name:
            raise NetUnsupported("a side written over other index names")
        if a.name == c.name:
            return "  rfl"
        data = t.inference.data
        there: Sequence[Piece] = data["there"]  # type: ignore[assignment]
        back: Sequence[Piece] = data["back"]  # type: ignore[assignment]
        legs: Legs = data.get("legs", ((), ()))  # type: ignore[assignment]
        self.heads.add("import ArchytasZX.RangeMatch")
        name, _ = match_lemma(self, a, right, there, back, legs)
        return f"  exact GFam.ev_map ({name} {self.args(a.params, '(by gd)')}) σ"

    def identities(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import bare

        nodes: tuple[Sequence[int], Sequence[int]] = t.inference.data["nodes"]  # type: ignore[assignment]
        self.heads.add("import ArchytasZX.RangeMatch")
        left, right = bare(t.lhs, t.rhs, *nodes)
        name = self.premise(t.inference.premises[0], left, right)
        args = self.args(a.params, "(by gd)")
        out = ""
        for lemma in self.without(t.lhs, nodes[0], left):
            out += f"  refine (GFam.ev_bypass ({lemma} {args}) σ).trans ?_\n"
        out += f"  refine ({name} {args} σ).trans ?_\n"
        for lemma in self.without(t.rhs, nodes[1], right):
            out += f"  refine Eq.trans ?_ (GFam.ev_bypass ({lemma} {args}) σ).symm\n"
        return out + "  rfl"

    def straight(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import straight_sides

        nodes: tuple[Sequence[int], Sequence[int]] = t.inference.data["nodes"]  # type: ignore[assignment]
        left, right = straight_sides(t.lhs, t.rhs, *nodes)
        name = self.premise(t.inference.premises[0], left, right)
        args = self.args(a.params, "(by gd)")
        out = ""
        if nodes[0]:
            lemma = straight_lemma(self, a, self.fam(left), nodes[0])
            out += f"  refine (GFam.ev_straight ({lemma} {args}) σ).trans ?_\n"
        out += f"  refine ({name} {args} σ).trans ?_\n"
        if nodes[1]:
            lemma = straight_lemma(self, c, self.fam(right), nodes[1])
            return out + f"  exact (GFam.ev_straight ({lemma} {args}) σ).symm"
        return out + "  rfl"

    def without(self, d: Diagram, nodes: Sequence[int], end: Diagram) -> list[str]:
        """The lemmas that take ``nodes`` out of ``d`` one after the other."""
        lemmas = []
        left = list(nodes)
        while left:
            at = left.pop(0)
            less = family_parts.without_identities(d, [at])
            lemmas.append(bypass_lemma(self, self.fam(d), self.fam(less), at))
            left = [i - (i > at) for i in left]
            d = less
        if self.fam(d).name != self.fam(end).name:
            raise NetUnsupported("identity spiders taken out in another order")
        return lemmas

    def fused(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import fused_sides

        joints: tuple[Sequence[Joint], Sequence[Joint]] = t.inference.data["joints"]  # type: ignore[assignment]
        self.heads.add("import ArchytasZX.RangeMerge")
        left, right = fused_sides(t.lhs, t.rhs, *joints)
        name = self.premise(t.inference.premises[0], left, right)
        args = self.args(a.params, "(by gd)")
        out = ""
        for lemma in fuse_lemmas(self, t.lhs, joints[0], left):
            out += f"  refine ({lemma} {args}) σ).trans ?_\n"
        out += f"  refine ({name} {args} σ).trans ?_\n"
        for lemma in fuse_lemmas(self, t.rhs, joints[1], right):
            out += f"  refine Eq.trans ?_ ({lemma} {args}) σ).symm\n"
        return out + "  rfl"

    def trans(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        args = self.args(a.params, "(by gd)")
        one, two = (self.theorem(p) for p in t.inference.premises)
        return f"  exact ({one} {args} σ).trans ({two} {args} σ)"

    def symm(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        name = self.theorem(t.inference.premises[0])
        return f"  exact ({name} {self.args(a.params, '(by gd)')} σ).symm"

    # -- recursion -------------------------------------------------------------------------------

    def within(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        context: Context = t.inference.data["context"]  # type: ignore[assignment]
        (inner,) = t.inference.premises
        small = inner.lhs, family_moves.aligned(inner.lhs, inner.rhs)
        name = self.premise(inner, *small)
        args = self.args(a.params, "(by gd)")
        lemma = within_lemma(self, (t.lhs, t.rhs), small, context)
        return f"  exact {lemma} {args} (fun σ => {name} {args} σ) σ"

    def recursion(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        return recursion_body(self, t, a, c)

    # -- opened links ----------------------------------------------------------------------------

    def cut(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import opened

        cuts: tuple[Cuts, Cuts] = t.inference.data["cuts"]  # type: ignore[assignment]
        left, right = opened(t.lhs, t.rhs, *cuts)
        name = self.premise(t.inference.premises[0], left, right)
        call = f"{name} {self.args(a.params)}"
        return self.opened(a, c, self.fam(left), self.fam(right), cuts, call)

    def opened(self, a: _Fam, c: _Fam, x: _Fam, y: _Fam, cuts: tuple[Cuts, Cuts], call: str) -> str:
        """The proof from ``call``, the equation of the sides ``x`` and ``y`` with links open."""
        if not any(cuts):
            return f"  exact {call} σ"
        params, assumed = a.params, a.family.assumed
        args = self.args(params)
        rel = self.fresh("R")
        first = len(a.slots)
        pairs = []
        for n in range(len(cuts[0])):
            alt = x.slots[first + 2 * n]
            ends = [_label(first + 2 * n + k, alt.binders) for k in (0, 1)]
            pairs.append(_Alt(alt.range, alt.names, f"({ends[0]}, {ends[1]})"))
        stated = " ∨ ".join(q.stated(params, "r") for q in pairs)
        self.decls.append(
            f"@[reducible] def {rel} {self.binders(params, assumed)} : Lab × Lab → Prop := "
            f"fun r =>\n  {stated}"
        )
        lemmas = [
            self.cut_lemma(old, new, f"({rel} {args})", pairs, own)
            for old, new, own in zip((a, c), (x, y), cuts, strict=True)
        ]
        return (
            f"  refine GFam.cut_congr ({lemmas[0]} {args}) ({lemmas[1]} {args}) ?_ ?_ ?_ "
            f"(fun τ => {call} τ) σ\n"
            f"  · {_same_slots(a, c)}\n  · {_same_slots(x, y)}\n"
            f"  · rintro b {_cases(x.slots)} <;> rfl"
        )

    def cut_lemma(
        self,
        old: _Fam,
        new: _Fam,
        rel: str,
        pairs: Sequence[_Alt],
        cuts: Sequence[tuple[int, bool]],
    ) -> str:
        """``GFam.Cut`` of ``old`` to ``new``."""
        places = [i for i, w in enumerate(old.family.wires) if w.kind == "link"]
        gone = [places.index(at) for at, _ in cuts]
        kept = [i for i in range(len(old.joins)) if i not in gone]
        name = self.fresh("c")
        first, slots, joins = len(old.slots), len(new.slots), len(old.joins)

        def side(n: int) -> str:
            return "inr" if cuts[n][1] else "inl"

        def link(i: int) -> str:
            terms = old.joins[i].binders
            if i in kept:
                return f"exact Or.inl {_pick(kept.index(i), len(kept), _proof(terms))}"
            n = gone.index(i)
            ends = ", ".join(_label(first + 2 * n + k, terms) for k in (0, 1))
            here = _pick(n, len(pairs), _proof(terms))
            return f"exact Or.inr ⟨({ends}), {here}, Or.{side(n)} rfl⟩"

        def back(i: int) -> str:
            return f"exact {_pick(kept[i], joins, _proof(new.joins[i].binders))}"

        def pair(n: int) -> str:
            terms = pairs[n].binders
            own = ", ".join(_pick(first + 2 * n + k, slots, _proof(terms)) for k in (0, 1))
            return f"exact ⟨{own}, Or.{side(n)} {_pick(gone[n], joins, _proof(terms))}⟩"

        def slot(i: int) -> str:
            return f"exact ⟨{_pick(i, slots, _proof(old.slots[i].binders))}, rfl⟩"

        self.decls.append(
            f"theorem {name} {self.binders(old.params, old.family.assumed)} :\n"
            f"    GFam.Cut {old.call} {new.call} {rel} := by\n"
            "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩\n"
            + _rows(old.joins, "k", link)
            + _rows(new.joins, "k", back)
            + _rows(pairs, "r", pair)
            + _rows(old.slots, "b", slot)
        )
        return name

    # -- places ----------------------------------------------------------------------------------

    def split(
        self, a: _Fam, xs: str, alts: Sequence[_Alt], at: Callable[[int], Spot]
    ) -> tuple[str, str, str]:
        """``GFam.Split`` of ``a`` with a copy of node ``i`` at the place ``at(i)``: the names of
        the lemma and of the two place functions."""
        params, assumed = a.params, a.family.assumed
        owner = [int(ref.node_id) for ref in a.refs]
        ports = [(x.label, _label(*at(owner[i]))) for i, x in enumerate(a.ports)]
        nodes = [(x.label, _label(*at(i))) for i, x in enumerate(a.nodes)]
        pi = self.named(params, assumed, "pi", ports)
        pn = self.named(params, assumed, "pn", nodes)
        args, name = self.args(params), self.fresh("s")
        lab = f"first | rfl | glab | (simp [{pi}, {pn}] <;> omega)"

        def node(i: int) -> str:
            to, terms = at(i)
            return f"exact {_pick(to, len(alts), _proof(terms))}"

        self.decls.append(
            f"theorem {name} {self.binders(params, assumed)} :\n"
            f"    GFam.Split {a.call} ({xs} {args}) ({pi} {args}) ({pn} {args}) := by\n"
            "  constructor\n"
            + _rows(a.ports, "p", lambda _: lab)
            + _rows(a.joins, "k", lambda _: lab)
            + _rows(a.nodes, "n", lambda i: "exact " + self.legs_proof(a, i, lab))
            + _rows(a.nodes, "n", node)
        )
        return name, pi, pn

    def place_set(self, a: _Fam, alts: Sequence[_Alt]) -> tuple[str, str]:
        """The set of places: the names of the predicate and of its finiteness."""
        params, assumed = a.params, a.family.assumed
        xs, fin = self.fresh("X"), self.fresh("fin")
        stated = " ∨ ".join(x.stated(params, "x") for x in alts)
        head = self.binders(params, assumed)
        self.decls.append(f"@[reducible] def {xs} {head} : Lab → Prop := fun x =>\n  {stated}")
        proof = self.finite(alts, a, len(alts))
        self.decls.append(
            f"theorem {fin} {head} : {{x | {xs} {self.args(params)} x}}.Finite :=\n  {proof}"
        )
        return xs, fin

    def at_place(self, a: _Fam, s: tuple[str, str, str], x: str) -> str:
        """The part of ``a`` at ``x``."""
        args = self.args(a.params, "(by gd)")
        p = f"({s[0]} {args})"
        on = f"({s[1]} {args}) ({s[2]} {args})"
        return f"(GFam.place {a.call} {on} {p}.own {p}.link {p}.legs {x})"

    def places(
        self,
        a: _Fam,
        c: _Fam,
        alts: Sequence[_Alt],
        ats: Sequence[Callable[[int], Spot]],
        parts: Sequence[tuple[str, _Fam, _Fam, _Map, _Map]],
    ) -> str:
        """The product over the places ``alts``; ``parts`` gives per place the lemma of its
        equation or its proof in brackets, the two sides there and their renamings."""
        args = self.args(a.params)
        xs, fin = self.place_set(a, alts)
        sa, sc = (self.split(q, xs, alts, at) for q, at in zip((a, c), ats, strict=True))
        body = (
            f"  refine GFam.place_congr ({fin} {args}) ({sa[0]} {args}) ({sc[0]} {args}) ?_ σ\n"
            f"  rintro x {_cases(alts)} τ\n"
        )
        for i, (name, x, y, mx, my) in enumerate(parts):
            new = [n for n in x.params if n not in a.params]
            spot = _label(i, [x.params[n] for n in new])
            free = sorted(alts[i].binders, key=lambda q: isinstance(q, WordText))
            if len(free) != len(new):
                raise NetUnsupported(f"a part over {len(new)} of {len(free)} indices of its box")
            lemmas = [
                self.map_lemma(
                    old, to, m, self.at_place(old, s, spot), f"{old.name}, {s[1]}, {s[2]}"
                )
                for old, to, m, s in ((a, x, mx, sa), (c, y, my, sc))
            ]
            given = {**a.params, **dict(zip(new, free, strict=True))}
            full = self.args({n: given[n] for n in x.params}, "(by gd)")
            call = name if name.startswith("(") else f"({name} {full} _)"
            body += (
                f"  · refine (GFam.ev_map ({lemmas[0]} {full}) τ).trans ?_\n"
                f"    refine {call}.trans ?_\n"
                f"    exact (GFam.ev_map ({lemmas[1]} {full}) τ).symm\n"
            )
        return body

    def parts(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import split_parts

        nodes: tuple[frozenset[int], frozenset[int]] = t.inference.data["nodes"]  # type: ignore[assignment]
        pairs = split_parts(t.lhs, t.rhs, *nodes)
        calls = [
            self.premise(premise, *pair)
            for pair, premise in zip(pairs, t.inference.premises, strict=True)
        ]
        return self.in_parts(a, c, nodes, pairs, calls)

    def in_parts(
        self,
        a: _Fam,
        c: _Fam,
        nodes: tuple[frozenset[int], frozenset[int]],
        pairs: tuple[Pair, Pair],
        calls: Sequence[str],
    ) -> str:
        """The proof from ``calls``, the equations of the two parts ``pairs``."""
        alts = [_Alt(Range(), {}, _label(i, [])) for i in (0, 1)]

        def at(own: frozenset[int]) -> Callable[[int], Spot]:
            return lambda i: (0 if i in own else 1, [])

        parts = []
        for k, (pair, call) in enumerate(zip(pairs, calls, strict=True)):
            x, y = self.fam(pair[0]), self.fam(pair[1])
            maps = [
                _part_map(old, new, [(i in own) == (k == 0) for i in range(len(old.nodes))])
                for old, new, own in zip((a, c), (x, y), nodes, strict=True)
            ]
            parts.append((call, x, y, maps[0], maps[1]))
        return self.places(a, c, alts, [at(own) for own in nodes], parts)

    def copies(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        from archytaszx.semantics.kernel import copy_pair

        index: Range = t.inference.data["index"]  # type: ignore[assignment]
        names: tuple[str, ...] = t.inference.data["names"]  # type: ignore[assignment]
        where: tuple[family_parts.Places, family_parts.Places]
        where = t.inference.data["places"]  # type: ignore[assignment]
        pair = copy_pair(t.lhs, t.rhs, index, where, names)
        before = self.fixed
        self.fixed = {**before, **_fixed_words(index, names)}
        name = self.premise(t.inference.premises[0], *pair)
        x, y = self.fam(pair[0]), self.fam(pair[1])
        x.params, y.params = self.params(x.family), self.params(y.family)

        def at(fam: _Fam, places: family_parts.Places) -> Callable[[int], Spot]:
            def one(i: int) -> Spot:
                home = fam.family.homes[i]
                assert home is not None
                return 0, fam.terms(fam.nodes[i], places[home])

            return one

        maps = [
            _copy_map(old, new, d, index, places, names)
            for old, new, d, places in zip((a, c), (x, y), (t.lhs, t.rhs), where, strict=True)
        ]
        alts = [_alt(index, lambda q: _label(0, list(q.values())))]
        ats = [at(a, where[0]), at(c, where[1])]
        body = self.places(a, c, alts, ats, [(name, x, y, maps[0], maps[1])])
        self.fixed = before
        return body

    # -- sides without indices -------------------------------------------------------------------

    def without_boxes(self, t: Theorem, a: _Fam, c: _Fam) -> str:
        (inner,) = t.inference.premises
        plain, other = family_parts.plain_pair(t.lhs, t.rhs)
        out = _Export(lambda d: f"a diagram of {len(d.nodes)} nodes")
        out.naturals = _in_powers(t) & a.params.keys()
        source = out.finish(inner, "leaf")
        stated = re.search(r"^theorem leaf(.*?):\n", source, re.MULTILINE | re.DOTALL)
        if "sorry" in source or stated is None:
            raise NetUnsupported("no network export of a side without indices")
        if out.unproved:
            raise NetUnsupported("a step between sides without indices that has no Lean proof")
        space = self.leaf(source)
        given = {**a.params, **self.reals}
        for symbol, reading in _plain_readings(a.family, c.family).items():
            given[symbol] = nat(reading, a.params)
        missing = [raw for raw, _, _ in out.param_items() if raw not in given]
        if missing:
            raise NetUnsupported(f"unknown parameters {missing} of a network")
        args = "".join(f" ({given[raw]})" for raw, _, _ in out.param_items())
        env = f"({space}.E{args})"
        nets = [self.net_lemma(f, d, out, space, env) for f, d in ((a, plain), (c, other))]
        mine = self.args(a.params)
        applied = f"{space}.leaf{args}" + " (by gd)" * stated.group(1).count("(h_")
        net = out.labelled(plain)
        labels = [net.port[w.ends[0][0]] for w in a.items]
        slots = _cases(a.slots) if a.slots else ""
        again = slots.replace("h", "h2")
        if a.slots:
            same = f"rintro b {slots} <;> rfl"
            rows = [
                "rfl" if i == j else f"exact absurd (show {x} = {y} from e) (by decide)"
                for i, x in enumerate(labels)
                for j, y in enumerate(labels)
            ]
            once = f"rintro b {slots} c {again} e" + "".join(f"\n    · {row}" for row in rows)
        else:
            same = once = "exact fun _ h => h.elim"
        return (
            f"  have := GFam.net_congr ({nets[0]} {mine}) ({nets[1]} {mine}) ?_ ?_ ?_ ?_\n"
            f"    ({applied}) σ\n"
            "  · simpa using this\n"
            f"  · {_same_slots(a, c)}\n  · {same}\n  · {once}\n"
            + _listed(net.net.bnd, labels, len(a.slots))
        )

    def leaf(self, source: str) -> str:
        """The file ``source`` in a namespace of its own: its name."""
        self.leaves += 1
        space = f"Leaf{self.leaves}"
        source = light_imports(source)
        self.heads |= set(re.findall(r"^import .*$", source, re.MULTILINE))
        body = re.sub(r"^import .*$", "", source, flags=re.MULTILINE)
        self.decls.append(f"namespace {space}\n{body}\nend {space}")
        inside = re.search(r"^namespace (\S+)", body, re.MULTILINE)
        return space if inside is None else f"{space}.{inside.group(1)}"

    def slots_back(self, u: Unrolled, x: _Fam) -> str:
        """The slot of ``x`` at each slot of the family it unrolls."""
        ways = [(_label(i, _texts(values)), _label(k, [])) for k, (i, values) in enumerate(u.items)]
        return self.named(x.params, x.family.assumed, "s", ways)

    def net_lemma(
        self,
        a: _Fam,
        d: Diagram,
        out: _Export,
        space: str,
        env: str,
        turns: Mapping[int, Sequence[int]] | None = None,
    ) -> str:
        """``GFam.Net`` of ``a`` and the network of the plain diagram ``d``; ``turns`` gives, for a
        node, how many whole turns its phase at each index is above that in ``d``."""
        net = out.labelled(d)
        labels = [net.port[ref] for ref in a.refs]
        order = [int(i) for i in net.order]
        lab, nd, name = self.fresh("l"), self.fresh("nd"), self.fresh("n")
        table = _table([(str(i), str(x)) for i, x in enumerate(labels)], "0", "p.1")
        self.decls.append(f"@[reducible] def {lab} : Lab → ℕ := fun p => {table}")
        nodes = [net.net.nodes[order.index(i)] for i in range(len(a.nodes))]
        rest = "⟨.Z, [], [], 0, 0⟩"
        table = _table([(str(i), n.lean()) for i, n in enumerate(nodes)], rest, "p.1")
        self.decls.append(f"@[reducible] def {nd} : Lab → Node := fun p => {table}")
        inner = set(net.net.summed)
        ends = [a.refs.index(w.ends[0][0]) for w in a.items]

        def held(i: int) -> str:
            return f"(show {labels[ends[i]]} ∈ {space}.{net.name}.bnd by decide)"

        def joined(i: int) -> str:
            lines = []
            for j in range(len(a.ports)):
                if labels[i] != labels[j]:
                    lines.append("exact absurd e (by decide)")
                else:
                    lines.append("exact Or.inl rfl" if i == j else self.linked(a, i, j))
            split = _cases(a.ports).replace("h", "h2")
            return f"rintro q {split} e" + "".join(f"\n      · {x}" for x in lines)

        def opened(i: int) -> str:
            if labels[i] in inner:
                return "exact fun e => absurd e (by decide)"
            k = [labels[j] for j in ends].index(labels[i])
            return f"exact fun _ => ⟨{_label(k, [])}, {_pick(k, len(a.slots), _proof([]))}, rfl⟩"

        def weight(i: int) -> str:
            node = a.family.nodes[i][1]
            sides = [
                [
                    k
                    for k, ref in enumerate(a.refs)
                    if int(ref.node_id) == i and ref.direction is side
                ]
                for side in (Direction.OUTPUT, Direction.INPUT)
            ]
            lists = ["[" + ", ".join(_label(k, []) for k in own) + "]" for own in sides]
            proofs = [self.side(a, i, own) for own in sides]
            if node.generator_type in LISTED:
                return "intro τ\n      rfl"
            if node.generator_type not in (Z_SPIDER, X_SPIDER):
                fork = node.generator_type == W_NODE
                rule, once = ("val_W", " (by decide)") if fork else ("val_M", "")
                outs = f"os := {lists[0]}" if fork else f"o := {lists[0][1:-1]}"
                ends = f"({outs}) (i := {lists[1][1:-1]}) "
                own = f"{ends}({proofs[0]})\n        ({proofs[1]})"
                return f"intro τ\n      exact GFam.{rule} {own}{once} _"
            kind = "Z" if node.generator_type == Z_SPIDER else "X"
            once = " (by decide) (by decide)" if kind == "X" else ""
            table = f"{space}.E, {space}.Φ"
            if node.phase is not None and node.phase.is_weighted:
                return (
                    f"intro τ\n      exact GFam.val_{kind}w (c' := {env}.coef {nodes[i].ph}) "
                    f"(os := {lists[0]}) (is := {lists[1]})\n"
                    f"        (fun k _ => by first | rfl | (simp [{table}, {space}.Ψ]; done))\n"
                    f"        ({proofs[0]})\n        ({proofs[1]}){once} _"
                )
            return (
                f"intro τ\n      exact GFam.val_{kind} (φ := {env}.phase {nodes[i].ph}) "
                f"(os := {lists[0]}) (is := {lists[1]})\n"
                f"        (fun k hk => by first | rfl | (simp [{table}]; done) | "
                f"(simp [{table}]; ring_nf; done){_by_value((turns or {}).get(i), table)})\n"
                f"        ({proofs[0]})\n        ({proofs[1]}){once} _"
            )

        listing = "[" + ", ".join(_label(i, []) for i in order) + "]"
        self.decls.append(
            f"theorem {name} {self.binders(a.params, a.family.assumed)} :\n"
            f"    GFam.Net {a.call} {env} {space}.{net.name} {lab} {nd} {listing} := by\n"
            "  constructor\n"
            + _rows(a.ports, "p", lambda _: "exact ⟨by decide, rfl⟩")
            + _listed(net.net.summed, labels, len(a.ports))
            + _rows(a.joins, "k", lambda _: "rfl")
            + _rows(a.ports, "p", joined)
            + _rows(a.slots, "b", lambda i: f"exact {held(i)}")
            + _rows(a.ports, "p", opened)
            + "  · decide\n  · decide\n  · intro n\n    constructor\n"
            + ("    · rintro " + (f"{_cases(a.nodes)} <;> simp\n" if a.nodes else "⟨⟩\n"))
            + _member(order, len(a.nodes), "", "    ")
            + "\n  · decide\n  · rfl\n"
            + _rows(a.nodes, "n", weight)
        )
        return name

    def linked(self, a: _Fam, i: int, j: int) -> str:
        """A link between the ports ``i`` and ``j``."""
        for k, w in enumerate(a.links):
            ends = [a.refs.index(ref) for ref, _ in w.ends]
            if ends in ([i, j], [j, i]):
                side = "inl" if ends == [i, j] else "inr"
                return f"exact Or.inr (Or.{side} {_pick(k, len(a.joins), _proof([]))})"
        raise NetUnsupported("one wire label at two ports without a link")

    def side(self, a: _Fam, node: int, own: Sequence[int]) -> str:
        """The ports of a node copy on one side are the listed ones."""
        lines = [
            "simp"
            if i in own
            else f"exact absurd {'h2' if int(ref.node_id) == node else 'h1'} (by simp)"
            for i, ref in enumerate(a.refs)
        ]
        pad = "          "
        return (
            f"by\n{pad}intro p\n{pad}constructor\n{pad}· rintro ⟨{_cases(a.ports)}, h1, h2⟩\n"
            + "".join(f"{pad}  · {x}\n" for x in lines)
            + _member(own, len(a.ports), ", rfl, rfl", pad)
        )

    # -- the file --------------------------------------------------------------------------------

    def name_sizes(self, diagrams: Sequence[Diagram]) -> None:
        """Takes the sizes of ``diagrams`` as parameters, no others."""
        families = [d.family for d in diagrams if d.family is not None]
        self.sizes = tuple(sorted(set[str]().union(*map(sizes, families))))
        self.rates.clear()

    def name_reals(self, diagrams: Sequence[Diagram]) -> None:
        """Names the phase parameters of ``diagrams``."""
        families = [d.family for d in diagrams if d.family is not None]
        numbers = set[str]().union(*map(sizes, families))
        for f in families:
            known = {*f.counts, *f.dims, *f.indices, *(n for n, _ in f.readings), *numbers}
            for _, node in f.nodes:
                for x in sorted(() if node.phase is None else node.phase.free_symbols - known):
                    self.reals.setdefault(x, "r_" + re.sub(r"\W", "_", x))

    def state(self, t: Theorem, name: str) -> dict[str, str]:
        """Adds the theorem ``name`` over the sizes of ``t`` and the phase parameters of
        :meth:`name_reals`; the Lean names of its counts, dimensions and sizes."""
        self.name_sizes(diagrams_of(t))
        whole = t
        t = _without_scalar(t)
        last = self.theorem(t)
        a, c = self.fam(t.lhs), self.fam(t.rhs)
        assumed = where_stated(a.family.assumed, a.params, whole.lhs, whole.rhs)
        nats = {n: t for n, t in a.params.items() if not isinstance(t, WordText)}
        own, more = further(whole.lhs, whole.rhs, typed(nats, self.reals))
        self.held[name] = [self.assumption(a.params, assumed), *more]
        said = binders(own).lstrip() + "".join(f" {h.printed()}" for h in more)
        said = f"{said.strip()} " if said else ""
        given = "hp" if assumed == a.family.assumed else "(by gd)"
        proof = f"{last} {self.args(a.params, given)} σ"
        one, two = "", ""
        if t is not whole:
            one, two, steps = self.factors(whole, a)
            proof = f"by\n  rw [{last} {self.args(a.params, '(by gd)')} σ]{steps}"
        self.decls.append(
            "/-- Both sides have the same entries at every value of the counts, dimensions and "
            "phase\nparameters the conditions allow. -/\n"
            f"theorem {name} {self.binders(a.params, assumed)} {said}(σ : Lab → ℕ) :\n"
            f"    {one}{a.call}.ev σ = {two}{c.call}.ev σ :=\n  {proof}"
        )
        return a.params

    def factors(self, t: Theorem, a: _Fam) -> tuple[str, str, str]:
        """The factors of both sides, and the tactics that join them once the values are one."""
        from archytaszx.semantics.box_scalars import factors, match_scalars

        match = match_scalars(t.lhs, t.rhs)
        sides = (t.lhs, t.rhs)
        found = [factors(d) for d in sides]
        texts = [{i: (rng, self.scalar(a, rng, x)) for i, (rng, x) in f.items()} for f in found]
        steps: list[str] = []
        rates: list[dict[int, str]] = [
            {i: self.rate(a, *x) for i, x in row.items()} for row in texts
        ]
        for row in match.rows:
            for k in (0, 1):
                if len(row[k]) == 1 < len(row[1 - k]):
                    parts = [texts[1 - k][i][1] for i in row[1 - k]]
                    name, lemmas = self.rate_parts(a, texts[k][row[k][0]][0], parts)
                    rates[k][row[k][0]] = name
                    steps += lemmas
        for i, j in match.flips:
            steps.append(self.rate_flip(a, rates[1][j], rates[0][i], texts[0][i][0]))
        shown = [
            "" if d.scalar.is_one or match.powers[1 - k] else self.scalar(a, Range(), d.scalar)
            for k, d in enumerate(sides)
        ]
        for k, powers in enumerate(match.powers):
            if powers:
                parts = [shown[k]] if shown[k] else []
                for i, count in powers:
                    text = f"({texts[k][i][1]}) ^ ({nat(count, a.params)})"
                    parts.append(text)
                    steps.append(self.rate_power(a, rates[k][i], text))
                shown[1 - k] = " * ".join(parts)
        args = self.args(a.params, "(by gd)")
        out = [
            "".join(f"{x} * " for x in (*([text] if text else []), *names))
            for text, names in zip(
                shown, ([f"({q} {args})" for q in r.values()] for r in rates), strict=True
            )
        ]
        lines = "".join(f"\n  rw [{name} {args}]" for name in steps)
        return out[0], out[1], lines + ("" if out[0] == out[1] and not steps else "\n  try ring")

    def scalar(self, a: _Fam, rng: Range, scalar: Scalar) -> str:
        """A scalar over the indices of ``rng``."""
        alt = _alt(rng, lambda q: _label(0, list(q.values())))
        if not scalar.free_symbols <= {*a.params, *self.reals, *alt.names}:
            raise NetUnsupported("a scalar with a parameter of its own")
        return self.printer(a, alt).sym.render(scalar.to_sympy(), "ℂ", "ℕ")

    def rate(self, a: _Fam, rng: Range, text: str) -> str:
        """The product over a range of the scalar ``text`` of a copy: its name."""
        alt = _alt(rng, lambda q: _label(0, list(q.values())))
        body = (
            f"GFam.rate (fun p => {alt.stated(a.params, 'p')})\n"
            f"    ({self.finite([alt], a, 1)})\n"
            f"    (fun p => {_table([(alt.label, text)], '1')})"
        )
        if body not in self.rates:
            self.rates[body] = self.fresh("Q")
            self.decls.append(
                f"@[reducible] noncomputable def {self.rates[body]} "
                f"{self.binders(a.params, a.family.assumed)} : ℂ :=\n  {body}"
            )
        return self.rates[body]

    def rate_parts(self, a: _Fam, rng: Range, parts: Sequence[str]) -> tuple[str, list[str]]:
        """The product over ``rng`` of the product of ``parts``, and the lemmas that split it."""
        text, name = parts[-1], self.rate(a, rng, parts[-1])
        pattern = _alt(rng, lambda q: _label(0, list(q.values()))).pattern()
        lemmas = []
        for part in reversed(parts[:-1]):
            text = f"({part}) * ({text})"
            rest, name = name, self.rate(a, rng, text)
            lemmas.append(self.fresh("e"))
            args = self.args(a.params)
            self.decls.append(
                f"theorem {lemmas[-1]} {self.binders(a.params, a.family.assumed)} :\n"
                f"    {name} {args} = {self.rate(a, rng, part)} {args} * {rest} {args} :=\n"
                f"  GFam.rate_mul (by rintro p {pattern}; rfl)"
            )
        return name, lemmas[::-1]

    def rate_flip(self, a: _Fam, rate: str, other: str, rng: Range) -> str:
        """``rate`` is ``other`` with its copies in reverse: the name of the lemma."""
        from archytaszx.semantics.box_scalars import copies_below

        count = copies_below(rng)
        assert count is not None
        n, name, args = nat(count, a.params), self.fresh("e"), self.args(a.params)
        way = "  · rintro ⟨v, rfl, h⟩\n    exact ⟨v, rfl, by omega⟩\n"
        self.decls.append(
            f"theorem {name} {self.binders(a.params, a.family.assumed)} :\n"
            f"    {rate} {args} = {other} {args} := by\n"
            f"  refine GFam.rate_flip (n := {n}) (fun p => ?_) fun v w h => ?_\n"
            f"  · constructor\n{way.replace('  ·', '    ·', 1).replace('    exact', '      exact')}"
            f"{way.replace('  ·', '    ·', 1).replace('    exact', '      exact')}"
            "  · obtain rfl := h\n"
            "    first\n      | rfl\n      | (simp; done)\n"
            "      | (push_cast; field_simp; done)\n      | (push_cast; field_simp; ring)"
        )
        return name

    def rate_power(self, a: _Fam, rate: str, text: str) -> str:
        """``rate`` is the power ``text``: the name of the lemma."""
        name = self.fresh("e")
        way = "  · rintro ⟨v, rfl, h⟩\n    exact ⟨v, rfl, by omega⟩\n"
        self.decls.append(
            f"theorem {name} {self.binders(a.params, a.family.assumed)} :\n"
            f"    {rate} {self.args(a.params)} = {text} := by\n"
            f"  refine GFam.rate_pow (fun p => ?_) fun v => rfl\n  constructor\n{way}{way}".rstrip()
        )
        return name


DOUBLED = (
    "The two sides are the doubled diagrams: each node next to its conjugate, a discard a spider "
    "that\n  joins the two copies of its wire"
)
"""The header note of a file about diagrams with discards."""


def lean_text(out: RangeExport, note: str = "") -> str:
    """The file of the declarations of ``out``, ``note`` in its header."""
    first = f"  {note}.\n" if note else ""
    return (
        f"/-\n{first}  Each diagram is a GFam: its ports, links, boundary slots and node copies as "
        "predicates on\n  labels (family, numbers, words), its value the sum GFam.ev.\n"
        + "".join(
            f"  The {w} side has no general boxes: each label has no index.\n" for w in out.plain
        )
        + "-/\n"
        + "\n".join(sorted(out.heads))
        + "\n\nset_option maxRecDepth 100000\nset_option linter.all false\n"
        "set_option maxHeartbeats 4000000\n"
        "open ArchytasZX\n\nnamespace General\n\n" + "\n\n".join(out.decls) + "\n\nend General\n"
    )


def _without_scalar(t: Theorem) -> Theorem:
    """The theorem without the scalars of the diagrams and of their boxes."""
    from archytaszx.semantics import kernel

    if t.inference.kind == "scaled":
        return t.inference.premises[0]
    sides = [d.family for d in (t.lhs, t.rhs)]
    if all(d.scalar.is_one for d in (t.lhs, t.rhs)) and not any(
        b.copy_scalar is not None for f in sides if f is not None for b in f.boxes
    ):
        return t
    if t.inference.kind == "relabel":
        return kernel.relabel(kernel.unscaled(t.lhs), kernel.unscaled(t.rhs))
    raise NetUnsupported("a scalar on a diagram with general boxes")


def export_general(t: Theorem, name: str = "main") -> str:
    """The Lean source of ``t``; NetUnsupported when a rule or a generator has no export. A side
    without general boxes is stated as a family without boxes."""
    from archytaszx.semantics import kernel

    out = RangeExport()
    out.plain = [w for w, d in (("left", t.lhs), ("right", t.rhs)) if d.family is None]
    if t.inference.kind == "as_family":
        (t,) = t.inference.premises
    if not (is_pure(t.lhs) and is_pure(t.rhs)) and t.inference.kind == "relabel":
        two, bare = kernel.channel_pairs(t.lhs, t.rhs)
        again = None if bare is None else kernel.relabel(*bare)
        t = kernel.channels(kernel.relabel(*two), again, t.lhs, t.rhs)
    stated = {name: t}
    if t.inference.kind == "channels":
        stated = dict(zip((name, f"{name}_without_discard"), t.inference.premises, strict=False))
    for one in stated.values():
        out.name_reals(diagrams_of(one))
    params = {title: out.state(one, title) for title, one in stated.items()}
    text = lean_text(out, DOUBLED if t.inference.kind == "channels" else "")
    for title, one in stated.items():
        named = {lean: n for n, lean in (*params[title].items(), *out.reals.items())}
        try:
            read_back(text, title, (one.lhs, one.rhs), named)
        except ReadBackError as exc:
            raise NetUnsupported(f"the file read back is not shown to be the pair: {exc}") from exc
    return LeanText(text, out.held[name])


def _listed(labels: Sequence[int], at: Sequence[int], n: int) -> str:
    """One bullet: each wire label of a list is that of one of ``n`` families."""
    if not labels:
        return "  · exact fun l hl => absurd hl (List.not_mem_nil)\n"
    rows = "".join(
        f"    · exact ⟨{_label(at.index(x), [])}, {_pick(at.index(x), n, _proof([]))}, rfl⟩\n"
        for x in labels
    )
    return f"  · intro l hl\n    fin_cases hl\n{rows}"


def _member(own: Sequence[int], n: int, rest: str, pad: str) -> str:
    """One bullet: each label of the list ``own`` is one of ``n`` families."""
    if not own:
        return f"{pad}· exact fun h => {EMPTY_LIST}"
    rows = []
    for i in own:
        here = _pick(i, n, _proof([]))
        rows.append(f"{pad}  · exact {f'⟨{here}{rest}⟩' if rest else here}")
    return (
        f"{pad}· intro h\n"
        f"{pad}  simp only [List.mem_cons, List.not_mem_nil, or_false] at h\n"
        f"{pad}  rcases h with {' | '.join('rfl' for _ in own)}\n" + "\n".join(rows)
    )


def diagrams_of(t: Theorem) -> list[Diagram]:
    """The diagrams with general boxes of a proof."""
    out = [t.lhs, t.rhs]
    for p in t.inference.premises:
        if p.lhs.family is not None:
            out += diagrams_of(p)
    return out


def _in_powers(t: Theorem) -> set[str]:
    """The symbols in the exponents of the phases of both sides."""
    phases = [
        x.to_sympy_turns()
        for d in (t.lhs, t.rhs)
        for _, node in (() if d.family is None else d.family.nodes)
        if node.phase is not None
        for x in (*node.phase.entries().values(), node.phase.rule)
        if x is not None
    ]
    powers = set[Any]().union(*(e.atoms(sp.Pow) for e in phases))
    return {str(x) for e in powers for x in e.exp.free_symbols}


def _plain_readings(a: Family, c: Family) -> dict[str, Lin]:
    """The symbols of :func:`~archytaszx.diagram.family_parts.plain_pair` with what they read."""
    known = list(dict.fromkeys(reading for f in (a, c) for _, reading in f.readings))
    out = {}
    for i, reading in enumerate(known):
        if not isinstance(reading, Lin):
            raise NetUnsupported("digits of a word in the Lean export of a general box")
        out[hidden("digits", i)] = reading
    return out


# -- where the families go -----------------------------------------------------------------------


def _solution(assumed: Cond, rng: Range, kept: Sequence[str]) -> dict[str, Term]:
    """The indices of ``rng`` outside ``kept`` as terms over ``kept``."""
    gone: dict[str, Term] = {}
    while len(rng.vars) > len(kept):
        for v in rng.vars:
            value = None if str(v.name) in kept else _value_of(assumed, rng, v)
            if value is not None:
                rng, gone = _without(rng, gone, {str(v.name): value})
                break
        else:
            raise NetUnsupported("an index that is no term over the others")
    return gone


class _Follow:
    """The families of ``a`` in order, those that stay matched with the families of ``c``."""

    def __init__(self, a: _Fam, c: _Fam) -> None:
        self.a, self.c = a, c

    def stays(self, node: int, x: _Alt) -> bool:
        """Whether a family at ``node`` is kept."""
        return True

    def pins(self, node: int) -> Cond:
        """Equations between the indices of ``node`` and the parameters of ``c``."""
        return TRUE

    def kept(self, old: _Alt, new: _Alt) -> list[str]:
        """The indices of ``old`` that ``new`` still has."""
        kept = [n for n in old.names if n in new.names]
        if len(kept) != len(new.names):
            raise NetUnsupported("an index with another name")
        return kept

    def way(self, old: _Alt, new: _Alt, pins: Cond) -> tuple[list[str], list[str]]:
        """The indices of ``new`` over ``old``, and back."""
        names = self.kept(old, new)
        rng = Range(old.range.vars, both(old.range.guard, pins))
        gone = _solution(self.c.family.assumed, rng, names)
        return self.told(old, new, names, gone)

    def told(
        self, old: _Alt, new: _Alt, names: Sequence[str], gone: Mapping[str, Term]
    ) -> tuple[list[str], list[str]]:
        """The indices ``names`` of ``old``, and all of them over those of ``new``."""
        over = {**self.c.params, **dict(zip(names, new.binders, strict=True))}
        terms = [gone.get(n, v) for n, v in zip(old.range.names, old.range.vars, strict=True)]
        return [old.names[n] for n in names], [nat(term, over) for term in terms]

    def run(
        self, old: Sequence[_Alt], new: Sequence[_Alt], nodes: Sequence[int], pins: Sequence[Cond]
    ) -> tuple[list[Spot | None], list[Spot]]:
        to: list[Spot | None] = []
        back: list[Spot] = []
        for i, x in enumerate(old):
            if not self.stays(nodes[i], x):
                to.append(None)
                continue
            if len(back) == len(new):
                raise NetUnsupported("a family without a counterpart")
            there, here = self.way(x, new[len(back)], pins[i])
            to.append((len(back), there))
            back.append((i, here))
        if len(back) != len(new):
            raise NetUnsupported("a family without a counterpart")
        return to, back

    def wires(
        self, ws: Sequence[Wires[PortRef]], old: Sequence[_Alt], new: Sequence[_Alt]
    ) -> tuple[list[Spot | None], list[Spot]]:
        nodes, pins = [], []
        for w in ws:
            ref, terms = w.ends[0]
            node = int(ref.node_id)
            home = self.a.family.range_of(self.a.family.homes[node])
            nodes.append(node)
            pins.append(subst_cond(self.pins(node), dict(zip(home.names, terms, strict=False))))
        return self.run(old, new, nodes, pins)

    def map(self) -> _Map:
        a, c = self.a, self.c
        owner = [int(r.node_id) for r in a.refs]
        ports = self.run(a.ports, c.ports, owner, [self.pins(i) for i in owner])
        every = list(range(len(a.nodes)))
        nodes = self.run(a.nodes, c.nodes, every, [self.pins(i) for i in every])
        links = self.wires(a.links, a.joins, c.joins)
        slots = self.wires(a.items, a.slots, c.slots)
        return _Map(*ports, *nodes, *links, *slots)


def _tidy_map(a: _Fam, c: _Fam) -> _Map:
    """The renaming of :func:`~archytaszx.diagram.family_moves.tidy`, ``c`` maybe over the index
    names of the other side."""
    assumed = a.family.assumed

    class Tidy(_Follow):
        def stays(self, node: int, x: _Alt) -> bool:
            home = a.nodes[node].range.guard
            return satisfiable(assumed, home) and satisfiable(assumed, x.range.guard)

        def kept(self, old: _Alt, new: _Alt) -> list[str]:
            own = [n for n in old.names if n in new.names]
            return own if len(own) == len(new.names) else list(_solved(assumed, old.range)[0].names)

    return Tidy(a, c).map()


def _join_map(a: _Fam, c: _Fam, groups: Sequence[Sequence[int]]) -> _Map:
    """Everything as it is, each group of slots at the place of its first one."""
    first = {k: group[0] for group in groups for k in group}
    kept = [k for k in range(len(a.slots)) if first.get(k, k) == k]

    def same(xs: Sequence[_Alt]) -> list[Spot]:
        return [(i, x.binders) for i, x in enumerate(xs)]

    ports, nodes, joins = same(a.ports), same(a.nodes), same(a.joins)
    slots = [(kept.index(first.get(k, k)), x.binders) for k, x in enumerate(a.slots)]
    back = [(k, a.slots[k].binders) for k in kept]
    several = {kept.index(group[0]): list(group) for group in groups}
    return _Map([*ports], ports, [*nodes], nodes, [*joins], joins, [*slots], back, several)


def _part_map(a: _Fam, c: _Fam, nodes: Sequence[bool]) -> _Map:
    """The renaming of :func:`~archytaszx.diagram.family_parts.part`, ``c`` maybe over other
    index names."""

    class Part(_Follow):
        def stays(self, node: int, x: _Alt) -> bool:
            return nodes[node]

        def kept(self, old: _Alt, new: _Alt) -> list[str]:
            return list(old.names)

    return Part(a, c).map()


def _fixed_words(index: Range, names: Sequence[str]) -> dict[str, Word]:
    """The words among the names of a copy."""
    values: dict[str, Term] = {}
    for v, name in zip(index.vars, names, strict=True):
        new: Term = var(name)
        if isinstance(v, Word):
            new = Word(name, subst(v.size, values), subst(v.base, values))
        values[str(v.name)] = new
    return {w.name: w for w in values.values() if isinstance(w, Word)}


def _copy_map(
    a: _Fam,
    c: _Fam,
    d: Diagram,
    index: Range,
    places: family_parts.Places,
    names: Sequence[str],
) -> _Map:
    """The renaming of :func:`~archytaszx.diagram.family_parts.one_copy`."""
    boxes, wires = family_parts.copy_values(d, index, places, names)
    joins = [v for v, w in zip(wires, a.family.wires, strict=True) if w.kind == "link"]
    slots = [v for v, w in zip(wires, a.family.wires, strict=True) if w.kind != "link"]
    at = [boxes[home] for home in a.family.homes if home is not None]
    follow = _Follow(a, c)

    def run(
        old: Sequence[_Alt], new: Sequence[_Alt], fixed: Sequence[Mapping[str, Term]]
    ) -> tuple[list[Spot | None], list[Spot]]:
        to: list[Spot | None] = []
        back: list[Spot] = []
        for i, (x, y, gone) in enumerate(zip(old, new, fixed, strict=True)):
            kept = [n for n in x.names if n not in gone]
            there, here = follow.told(x, y, kept, gone)
            to.append((i, there))
            back.append((i, here))
        return to, back

    owner = [at[int(r.node_id)] for r in a.refs]
    return _Map(
        *run(a.ports, c.ports, owner),
        *run(a.nodes, c.nodes, at),
        *run(a.joins, c.joins, joins),
        *run(a.slots, c.slots, slots),
    )


__all__ = ["RangeExport", "export_general"]
