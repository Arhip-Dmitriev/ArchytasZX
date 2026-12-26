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

"""Lean export of the kernel rule removal: ``GFam.Remove`` for each side, and the induction.

The larger diagram ``G``, the smaller one ``O`` and the rest ``R`` are ``GFam`` terms; each field of
``Remove`` is one bullet, one case per family of labels, with the witnesses read off the
:class:`~archytaszx.diagram.family_moves._Remover` that computed the rest.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING, Any, cast

from archytaszx.diagram.family_moves import (
    Embedding,
    Kept,
    Key,
    _all_equal,
    _Remover,
    aligned,
)
from archytaszx.diagram.graph import Diagram, PortRef
from archytaszx.diagram.links import Range, member
from archytaszx.diagram.ranges import (
    Cond,
    Term,
    both,
    equal,
    negated,
    num,
    satisfiable,
    subst_term,
    var,
)
from archytaszx.semantics.lean_range import (
    _Alt,
    _alt,
    _cases,
    _choice,
    _label,
    _pick,
    _proof,
    _through,
    nat,
    prop,
    same_phase,
)

if TYPE_CHECKING:
    from archytaszx.semantics.lean_range_steps import RangeExport

Data = tuple[str, int, int, tuple[Embedding, Embedding]]
"""The count, the step, the least value and the two embeddings."""

Way = tuple[Cond, str]
"""A case: its condition and the proof term there."""


def _rows(on: str, alts: Sequence[_Alt], one: Callable[[int], str], more: str = "") -> str:
    """One bullet: a line per family of the label ``on``, after the names ``more``."""
    if not alts:
        return "  · exact fun _ h => h.elim\n"
    lines = "".join(f"    · {one(i)}\n" for i in range(len(alts)))
    return f"  · rintro {on} {_cases(alts)}{more}\n{lines}"


def _second(alts: Sequence[_Alt]) -> str:
    """The pattern of a second label, over names of its own."""
    return _cases(alts).replace("h", "h2").replace("v", "u")


def _none(first: bool, mid: str) -> str:
    """A bullet about two labels when the first or the second one has no family."""
    before = "_ h" if first else "_ _" + " _" * len(mid.split()) + " _ h"
    return f"  · exact fun {before} => h.elim\n"


def _pairs(
    xs: Sequence[_Alt],
    ys: Sequence[_Alt],
    mid: str,
    last: str,
    one: Callable[[int, int], str],
) -> str:
    """One bullet for two labels: a line ``one(i, j)`` per pair of families."""
    if not xs or not ys:
        return _none(not xs, mid)
    lines = "".join(f"    · {one(i, j)}\n" for i in range(len(xs)) for j in range(len(ys)))
    return f"  · rintro _ {_cases(xs)}{mid} _ {_second(ys)}{last}\n{lines}"


def _known(x: int | None, y: int | None) -> str | None:
    """The proof when the images of two families are in the families ``x`` and ``y``."""
    if x is None or y is None or x == y:
        return None
    return f"exact absurd (show ({x} : ℕ) = {y} from congrArg Prod.fst e) (by decide)"


class _Side:
    """One side of a removal."""

    def __init__(self, out: RangeExport, d: Diagram, rest: Diagram, r: _Remover, step: int) -> None:
        self.out, self.r = out, r
        self.small, self.rest = out.fam(d), out.fam(rest)
        self.f = r.f
        params = self.small.params
        self.up = {**params, r.count: f"({params[r.count]} + {step})"}
        self.big = f"({self.small.name} {out.args(self.up, '(by gd)')})"
        refs = r.draft.refs()
        self.port_at: dict[Key, int] = {k: self.rest.refs.index(p) for k, p in refs.items()}
        self.node_at: dict[tuple[str, int], int] = {}
        for i, home in enumerate(self.f.homes):
            if home is not None:
                self.node_at["new", i] = len(self.node_at)
            if i in r.slots:
                self.node_at["hub", i] = len(self.node_at)
        self.key_of: dict[int, tuple[str, Any]] = {
            z: cast("tuple[str, Any]", k) for k, z in self.port_at.items()
        }
        self.node_of = {z: k for k, z in self.node_at.items()}
        self.ports = self.larger([w for w in self.f.ports.values()])
        self.links = self.larger([w.range for w in self.small.links])
        self.slots = self.larger([w.range for w in self.small.items])
        self.nodes = self.larger([self.f.range_of(h) for h in self.f.homes])
        self.hubs = [i for i in sorted(r.slots)]
        self.hub_alts = [self.small.nodes[i] for i in self.hubs]

    def larger(self, ranges: Sequence[Range]) -> list[_Alt]:
        """The families over ``ranges`` at the larger count."""

        def own(i: int) -> Callable[[dict[str, str]], str]:
            return lambda q: _label(i, list(q.values()))

        return [_alt(w.given(self.r.up), own(i)) for i, w in enumerate(ranges)]

    def terms(self, alt: _Alt, terms: Sequence[Term]) -> list[str]:
        return [nat(t, {**self.small.params, **alt.names}) for t in terms]

    def index(self, port: PortRef) -> int:
        return self.small.refs.index(port)

    def ways(self, alt: _Alt, found: Sequence[tuple[Cond, str]]) -> str:
        """The proof that follows the first case that holds."""
        own = both(self.r.assumed, alt.range.guard)
        found = [(c, text) for c, text in found if satisfiable(own, c)]
        if not found:
            return "exfalso; omega"
        if len(found) == 1:
            return found[0][1]
        names = {**self.small.params, **alt.names}
        cases = " ∨ ".join(prop(c, names) for c, _ in found)
        split = f"rcases (by gd : {cases}) with {' | '.join('e0' for _ in found)}"
        return split + "".join(f"\n      · {text}" for _, text in found)

    # -- the maps --------------------------------------------------------------------------------

    def declare(self) -> None:
        """The functions on labels of this side."""
        out, r, small, rest = self.out, self.r, self.small, self.rest
        params, assumed = small.params, rest.family.assumed

        def named(stem: str, cases: list[tuple[str, str]]) -> str:
            return out.named(params, assumed, stem, cases)

        self.g_o = named(
            "gO",
            [
                (x.label, _label(i, self.terms(x, r.moved(p, small.family.ports[p].vars))))
                for i, (p, x) in enumerate(zip(small.refs, small.ports, strict=True))
            ],
        )
        cases = []
        for z, x in enumerate(rest.ports):
            kind, what = self.key_of[z]
            to = 1000 + z if kind == "join" else self.index(what)
            cases.append((x.label, _label(to, x.binders)))
        self.g_r = named("gR", cases)
        self.n_o = named(
            "nO",
            [(x.label, _label(i, self.image(i, x))) for i, x in enumerate(small.nodes)],
        )
        self.n_r = named(
            "nR",
            [(x.label, _label(self.node_of[z][1], x.binders)) for z, x in enumerate(rest.nodes)],
        )
        self.s = named(
            "s",
            [
                (small.nodes[i].label, _label(self.index(r.slots[i]), small.nodes[i].binders))
                for i in self.hubs
            ],
        )
        self.t = named("t", [(small.nodes[i].label, self.join_label(i)) for i in self.hubs])
        self.hub = named(
            "hub",
            [
                (
                    small.nodes[i].label,
                    _label(self.node_at["hub", i], self.image(i, small.nodes[i])),
                )
                for i in self.hubs
            ],
        )
        self.h = out.fresh("H")
        stated = " ∨ ".join(x.stated(params, "p") for x in self.hub_alts) or "False"
        out.decls.append(
            f"@[reducible] def {self.h} {out.binders(params, assumed)} : Lab → Prop := "
            f"fun p =>\n  {stated}"
        )

    def image(self, node: int, x: _Alt) -> list[str]:
        """The indices of the image of a node copy."""
        home = self.f.homes[node]
        return [] if home is None else self.terms(x, self.r.maps[home])

    def join_label(self, node: int) -> str:
        return _label(self.port_at["join", node], self.image(node, self.small.nodes[node]))

    def before(self, node: int, terms: Sequence[Term]) -> Sequence[Term]:
        """The node copy whose image has the indices ``terms``."""
        home = self.f.homes[node]
        return () if home is None else self.r.preimage(home, terms)[1]

    # -- the lemma -------------------------------------------------------------------------------

    def lemma(self, j: str, joined: int, at: str, beta_o: str, beta_r: str) -> str:
        """``GFam.Remove`` of this side: the name of the lemma."""
        out, r, small, rest = self.out, self.r, self.small, self.rest
        params, assumed = small.params, rest.family.assumed
        args = out.args(params)
        self.moves = (
            f"⟨{j} {args}, {at} {args}, {self.h} {args}, {self.s} {args}, {self.t} {args}, "
            f"{self.hub} {args}⟩"
        )
        name = out.fresh("r")
        ds = [self.g_o, self.g_r, self.n_o, self.n_r, self.s, self.t, self.hub, j, at]
        defs = ", ".join([*ds, beta_o, beta_r, small.name, rest.name])
        lab = f"first | rfl | glab | (simp [{defs}] <;> omega)"
        close = (
            f"first | rfl | (exfalso; simp [{defs}] at e; done) | "
            f"(exfalso; simp [{defs}] at e; omega) | (simp [{defs}] at e ⊢ <;> omega)"
        )
        ports, nodes, links, slots = small.ports, small.nodes, small.joins, small.slots
        hubs = self.hub_alts
        n_ports, n_nodes = len(ports), len(nodes)

        def pick(i: int, n: int, terms: Sequence[str]) -> str:
            return _pick(i, n, _proof(terms, f"({lab})"))

        def hub_pick(node: int, terms: Sequence[str]) -> str:
            return pick(self.hubs.index(node), len(hubs), terms)

        no_hub = "fun h hh => by exact hh.elim"
        if hubs:
            no_hub = f"by rintro _ {_second(hubs)} e <;> {close}"
        tag = [i < joined for i in range(len(rest.items))]
        no_join = f"exact absurd hj (by simp [{j}])"

        def is_join(z: int) -> str:
            return f"(show {z} < {joined} by omega)"

        def hub_row(one: Callable[[int], str]) -> str:
            return _rows("_", hubs, lambda k: one(self.hubs[k]))

        def hubs_ok(i: int) -> str:
            x = nodes[i]
            image = self.image(i, x)
            slot = self.index(r.slots[i])
            return (
                f"exact ⟨{pick(i, n_nodes, x.binders)}, {pick(slot, n_ports, x.binders)}, rfl, "
                f"{pick(self.port_at['join', i], len(rest.ports), image)}, rfl, by {lab}⟩"
            )

        def hub_join(i: int) -> str:
            x = nodes[i]
            found = []
            for z in range(joined):
                k = self.tags[z]
                w = small.items[k]
                if self.key_at(z) != ("join", i):
                    continue
                cond, back = member(w, 0, self.f.range_of(self.f.homes[i]).vars)
                u = self.terms(x, [back[n] for n in w.range.names])
                here = pick(z, len(rest.items), u)
                found.append(
                    (cond, f"exact ⟨{_label(z, u)}, {here}, {is_join(z)}, by {lab}, by {lab}⟩")
                )
            return self.ways(x, found)

        def port_o(i: int) -> str:
            x, p = ports[i], small.refs[i]
            if r.slots.get(int(p.node_id)) == p:
                hub = int(p.node_id)
                there = _label(hub, x.binders)
                return f"exact absurd (by {lab}) (hn {there} {hub_pick(hub, x.binders)})"
            to = self.terms(x, r.moved(p, small.family.ports[p].vars))
            return f"exact ⟨{pick(i, n_ports, to)}, by {lab}, by {lab}, rfl⟩"

        def port_r(z: int) -> str:
            x = rest.ports[z]
            kind, what = self.key_of[z]
            if kind == "join":
                back = self.terms(x, self.before(what, x.range.vars))
                there = _label(what, back)
                return f"exact absurd (by {lab}) (hn {there} {hub_pick(what, back)})"
            here = pick(self.index(what), n_ports, x.binders)
            return f"exact ⟨{here}, by {lab}, by {lab}, rfl⟩"

        def port_onto(i: int) -> str:
            x, p = self.ports[i], small.refs[i]
            terms = x.range.vars
            found, stay = r.places(p, terms)
            ways = []
            for cond, key in found:
                if key not in self.port_at:
                    continue
                z = self.port_at[key]
                here = pick(z, len(rest.ports), x.binders)
                ways.append((cond, f"exact Or.inr ⟨{_label(z, x.binders)}, {here}, {no_hub}, rfl⟩"))
            box = r.box_of(p)
            back = self.terms(x, () if box is None else r.preimage(box, terms)[1])
            here = pick(i, n_ports, back)
            ways.append((stay, f"exact Or.inl ⟨{_label(i, back)}, {here}, {no_hub}, by {lab}⟩"))
            return self.ways(x, ways)

        big_links = [w.given(r.up) for w in small.links]

        def link_pick(n: int, terms: Sequence[str], turned: bool) -> str:
            return f"Or.{'inr' if turned else 'inl'} {pick(n, len(links), terms)}"

        def link_o(i: int) -> str:
            x, w = links[i], small.links[i]
            (p0, t0), (p1, t1) = w.ends
            a, b = r.moved(p0, t0), r.moved(p1, t1)
            ways = []
            for n, big in enumerate(big_links):
                for e in (0, 1):
                    if (big.ends[e][0], big.ends[1 - e][0]) != (p0, p1):
                        continue
                    cond, at = member(big, e, a)
                    other = [subst_term(t, at) for t in big.ends[1 - e][1]]
                    cond = both(cond, _all_equal(other, b))
                    u = self.terms(x, [at[m] for m in big.range.names])
                    ways.append((cond, f"exact {link_pick(n, u, e == 1)}"))
            return self.ways(x, ways)

        def link_r(i: int) -> str:
            return f"exact {link_pick(r.between[i][0], rest.joins[i].binders, False)}"

        def link_j(z: int) -> str:
            if not tag[z]:
                return no_join
            met = r.met[z]
            x, w = slots[self.tags[z]], small.items[self.tags[z]]
            if met is None:
                port, terms = w.ends[0]
                u = self.terms(x, terms)
                node = int(port.node_id)
                return f"exact Or.inl ⟨{_label(node, u)}, {hub_pick(node, u)}, by {lab}⟩"
            n, e, at = met
            u = self.terms(x, [at[m] for m in big_links[n].range.names])
            return f"exact Or.inr ({link_pick(n, u, e == 1)})"

        def link_onto(n: int) -> str:
            x, big = self.links[n], big_links[n]
            (p0, t0), (p1, t1) = big.ends
            f0, s0 = r.places(p0, t0)
            f1, s1 = r.places(p1, t1)
            ways = []
            for (c0, k0), (c1, k1) in itertools.product(f0, f1):
                if (n, k0, k1) not in r.between:
                    continue
                i = r.between.index((n, k0, k1))
                pair = f"({_label(self.port_at[k0], self.terms(x, t0))}, "
                pair += f"{_label(self.port_at[k1], self.terms(x, t1))})"
                here = pick(i, len(rest.joins), x.binders)
                ways.append(
                    (both(c0, c1), f"exact Or.inr (Or.inl ⟨{pair}, {here}, Or.inl (by {lab})⟩)")
                )
            b0, b1 = self.back_port(p0, t0), self.back_port(p1, t1)
            for i, w in enumerate(small.links):
                for e in (0, 1):
                    if (w.ends[e][0], w.ends[1 - e][0]) != (p0, p1):
                        continue
                    cond, at = member(w, e, b0)
                    other = [subst_term(t, at) for t in w.ends[1 - e][1]]
                    cond = both(s0, s1, cond, _all_equal(other, b1))
                    u = [at[m] for m in w.range.names]
                    ends = [
                        _label(self.index(q), self.terms(x, [subst_term(t, at) for t in ts]))
                        for q, ts in w.ends
                    ]
                    here = pick(i, len(links), self.terms(x, u))
                    side = "inl" if e == 0 else "inr"
                    ways.append(
                        (
                            cond,
                            (
                                f"exact Or.inl ⟨({ends[0]}, {ends[1]}), {here}, "
                                f"Or.{side} (by {lab})⟩"
                            ),
                        )
                    )
            for e, (p, back, stay) in enumerate(((p0, b0, s0), (p1, b1, s1))):
                for cond, key in (f1, f0)[e]:
                    for z in range(joined):
                        met = r.met[z]
                        w = small.items[self.tags[z]]
                        if met is None or met[:2] != (n, e) or self.key_at(z) != key:
                            continue
                        if w.ends[0][0] != p:
                            continue
                        inside, at = member(w, 0, back)
                        u = [at[m] for m in w.range.names]
                        here = pick(z, len(rest.items), self.terms(x, u))
                        side = "inl" if e == 0 else "inr"
                        ways.append(
                            (
                                both(stay, cond, inside),
                                (
                                    f"exact Or.inr (Or.inr ⟨{_label(z, self.terms(x, u))}, {here}, "
                                    f"{is_join(z)}, {no_hub}, Or.{side} (by {lab})⟩)"
                                ),
                            )
                        )
            return self.ways(x, ways)

        def eval_o(k: int, which: int) -> str:
            """``βO`` of a slot in its case ``which``."""
            return _through(which, len(self.kept[k]), lab)

        def slot_o(k: int) -> str:
            x, w = slots[k], small.items[k]
            ways = []
            for i, (spot, rng, terms) in enumerate(self.kept.get(k, [])):
                u = self.terms(x, terms)
                to = _label(spot, u)
                here = pick(spot, len(slots), u)
                ev = eval_o(k, i)
                ways.append(
                    (
                        rng.guard,
                        (
                            f"have e1 : {beta_o} {args} {x.label} = {to} := {ev}; "
                            f"rw [e1]; exact ⟨{here}, by {lab}⟩"
                        ),
                    )
                )
            for z in range(joined):
                if self.tags[z] == k:
                    here = pick(z, len(rest.items), x.binders)
                    cond = rest.items[z].range.at(w.range.vars)
                    there = f"hn {_label(z, x.binders)} {here} {is_join(z)}"
                    ways.append((cond, f"exact absurd rfl ({there})"))
            return self.ways(x, ways)

        def slot_r(z: int) -> str:
            if tag[z]:
                return f"exact absurd {is_join(z)} hj"
            here = pick(self.tags[z], len(slots), rest.slots[z].binders)
            return f"exact ⟨{here}, by {lab}⟩"

        not_join = f"(by simp [{j}])"

        def slot_onto(k: int) -> str:
            x, w = self.slots[k], small.items[k].given(r.up)
            port, terms = w.ends[0]
            found, stay = r.places(port, terms)
            ways = []
            for cond, key in found:
                for z in range(joined, len(rest.items)):
                    if self.tags[z] == k and self.key_at(z) == key:
                        here = pick(z, len(rest.items), x.binders)
                        spot = _label(z, x.binders)
                        ways.append((cond, f"exact Or.inr ⟨{spot}, {here}, {not_join}, rfl⟩"))
            back = self.back_port(port, terms)
            for n, item in enumerate(small.items):
                if item.ends[0][0] != port:
                    continue
                inside, at = member(item, 0, back)
                u = self.terms(x, [at[m] for m in item.range.names])
                for i, (to, _, _) in enumerate(self.kept.get(n, [])):
                    if to != k:
                        continue
                    here = pick(n, len(slots), u)
                    not_j = "fun _ h => h.elim"
                    if rest.slots:
                        not_j = (
                            f"by rintro _ {_second(rest.slots)} hj e <;> "
                            f"first | (refine absurd hj ?_; simp [{j}]; done) | ({close})"
                        )
                    ways.append(
                        (
                            both(stay, inside),
                            f"exact Or.inl ⟨{_label(n, u)}, {here}, {not_j}, {eval_o(n, i)}⟩",
                        )
                    )
            return self.ways(x, ways)

        def node_o(i: int) -> str:
            here = pick(i, n_nodes, self.image(i, nodes[i]))
            return f"exact ⟨{here}, by {lab}{same_phase(small, i)}⟩"

        def node_r(z: int) -> str:
            kind, i = self.node_of[z]
            x = rest.nodes[z]
            if kind == "hub":
                back = self.terms(x, self.before(i, x.range.vars))
                return f"exact absurd (by {lab}) (hn {_label(i, back)} {hub_pick(i, back)})"
            return f"exact ⟨{pick(i, n_nodes, x.binders)}, by {lab}{same_phase(rest, z)}⟩"

        def node_onto(i: int) -> str:
            x, home = self.nodes[i], self.f.homes[i]
            if home is None:
                return f"exact Or.inl ⟨{_label(i, [])}, {pick(i, n_nodes, [])}, by {lab}⟩"
            inside, back = r.preimage(home, x.range.vars)
            z = self.node_at["new", i]
            u = self.terms(x, back)
            old = f"exact Or.inl ⟨{_label(i, u)}, {pick(i, n_nodes, u)}, by {lab}⟩"
            here = pick(z, len(rest.nodes), x.binders)
            new = f"exact Or.inr ⟨{_label(z, x.binders)}, {here}, {no_hub}, rfl⟩"
            return self.ways(x, [(inside, old), (negated(inside), new)])

        def touching(xs: Sequence[_Alt], close2: str) -> str:
            if not hubs or not xs:
                return _none(not xs, "")
            return (
                f"  · rintro _ {_cases(xs)} _ {_second(hubs)} <;>\n"
                f"      exact ⟨fun e => by {close2}, fun e => by {close2}⟩\n"
            )

        def slot_hub(xs: Sequence[_Alt], mid: str, one: Callable[[int, int], str]) -> str:
            if not hubs or not xs:
                return _none(not xs, mid)
            lines = "".join(
                f"    · {one(i, h)}\n" for i in range(len(xs)) for h in range(len(hubs))
            )
            return f"  · rintro _ {_cases(xs)}{mid} _ {_second(hubs)} e\n{lines}"

        def free_o(k: int, h: int) -> str:
            port = small.items[k].ends[0][0]
            if r.slots[self.hubs[h]] != port:
                return close
            x = slots[k]
            for z in range(joined):
                if self.tags[z] == k:
                    here = pick(z, len(rest.items), x.binders)
                    return f"exact ⟨{_label(z, x.binders)}, {here}, {is_join(z)}, rfl⟩"
            return "exfalso; omega"

        def free_r(z: int, h: int) -> str:
            if self.key_at(z) != ("join", self.hubs[h]):
                return close
            return f"exact ⟨{is_join(z)}, by {close}⟩"

        def refuted(hyp: str, label: str, i: int, n: int, terms: Sequence[str], more: str) -> str:
            """The label is one that ``hyp`` excludes."""
            here = _pick(i, n, "⟨" + ", ".join([*terms, "?_", "?_"]) + "⟩")
            return (
                f"(refine absurd ?_ ({hyp} {label} {here}{more}) <;> "
                f"first | rfl | glab | gd | (simp [{defs}] <;> omega))"
            )

        def by_port(hyp: str, i: int) -> list[str]:
            node = int(small.refs[i].node_id)
            if r.slots.get(node) != small.refs[i]:
                return []
            terms = ports[i].binders
            at = self.hubs.index(node)
            return [refuted(hyp, _label(node, terms), at, len(hubs), terms, "")]

        def by_hub(hyp: str, key: tuple[str, Any], what: str, x: _Alt) -> list[str]:
            if key[0] != what:
                return []
            back = self.terms(x, self.before(key[1], x.range.vars))
            at = self.hubs.index(key[1])
            return [refuted(hyp, _label(key[1], back), at, len(hubs), back, "")]

        def by_rest_port(hyp: str, z: int) -> list[str]:
            return by_hub(hyp, self.key_of[z], "join", rest.ports[z])

        def by_rest_node(hyp: str, z: int) -> list[str]:
            return by_hub(hyp, self.node_of[z], "hub", rest.nodes[z])

        def by_slot(hyp: str, k: int) -> list[str]:
            terms, n = slots[k].binders, len(rest.items)
            return [
                refuted(hyp, _label(z, terms), z, n, terms, f" {is_join(z)}")
                for z in range(joined)
                if self.tags[z] == k
            ]

        def neither(hyp: str, i: int) -> list[str]:
            return []

        def shut(
            x: Callable[[int], int | None],
            y: Callable[[int], int | None],
            left: Callable[[str, int], list[str]] = neither,
            right: Callable[[str, int], list[str]] = neither,
        ) -> Callable[[int, int], str]:
            """``close`` for two families with their images and what refutes each."""

            def one(i: int, j: int) -> str:
                known = _known(x(i), y(j))
                if known is not None:
                    return known
                others = [re.sub(r"\bv(\d+)", r"u\1", t) for t in right("n2", j)]
                return " | ".join(["first", *left("n1", i), *others, close[len("first | ") :]])

            return one

        def same(i: int) -> int | None:
            return i

        def of_hub(k: int) -> int | None:
            return self.node_at["hub", self.hubs[k]]

        def of_rest_port(z: int) -> int | None:
            kind, what = self.key_of[z]
            return 1000 + z if kind == "join" else self.index(what)

        def of_rest_node(z: int) -> int | None:
            return self.node_of[z][1]

        def of_slot(k: int) -> int | None:
            stay = self.kept.get(k, [])
            return stay[0][0] if len(stay) == 1 else None

        def of_rest_slot(z: int) -> int | None:
            return self.tags[z]

        def rest_slot(first: Callable[[int, int], str], both_: bool) -> Callable[[int, int], str]:
            def line(i: int, j: int) -> str:
                if both_ and tag[i]:
                    return f"exact absurd {is_join(i)} n1"
                return f"exact absurd {is_join(j)} n2" if tag[j] else first(i, j)

            return line

        rest_ports = shut(of_rest_port, of_rest_port, by_rest_port, by_rest_port)
        all_ports = shut(same, of_rest_port, by_port, by_rest_port)
        rest_nodes = shut(of_rest_node, of_rest_node, by_rest_node, by_rest_node)
        all_nodes = shut(same, of_rest_node, neither, by_rest_node)
        rest_slots = rest_slot(shut(of_rest_slot, of_rest_slot), True)
        all_slots = rest_slot(shut(of_slot, of_rest_slot, by_slot), False)
        legs = "exact fun p hp => absurd hp (List.not_mem_nil)"
        body = (
            _rows(
                "_",
                rest.slots,
                lambda z: (
                    f"exact {pick(self.tags[z], len(slots), rest.slots[z].binders)}"
                    if tag[z]
                    else no_join
                ),
                " hj",
            )
            + hub_row(hubs_ok)
            + _pairs(hubs, hubs, "", " e", shut(of_hub, of_hub))
            + hub_row(lambda i: "exact ⟨_, _, rfl, NK.kind_one _, rfl, rfl⟩")
            + hub_row(hub_join)
            + slot_hub(slots, "", free_o)
            + slot_hub(rest.slots, "", free_r)
            + slot_hub(rest.slots, " hj", lambda z, h: close if tag[z] else no_join)
            + touching(links, close)
            + touching(rest.joins, close)
            + _rows("_", nodes, lambda i: legs)
            + _rows("_", rest.nodes, lambda i: legs)
            + _rows("_", ports, port_o, " hn")
            + _rows("_", rest.ports, port_r, " hn")
            + _rows("_", self.ports, port_onto)
            + _pairs(ports, ports, "", " e", shut(same, same))
            + _pairs(rest.ports, rest.ports, " n1", " n2 e", rest_ports)
            + _pairs(ports, rest.ports, " n1", " n2 e", all_ports)
            + _rows("_", links, link_o)
            + _rows("_", rest.joins, link_r)
            + _rows("_", rest.slots, link_j, " hj")
            + _rows("_", self.links, link_onto)
            + _rows("_", slots, slot_o, " hn")
            + _rows("_", rest.slots, slot_r, " hj")
            + _rows("_", self.slots, slot_onto)
            + _pairs(slots, slots, " n1", " n2 e", shut(of_slot, of_slot, by_slot, by_slot))
            + _pairs(rest.slots, rest.slots, " n1", " n2 e", rest_slots)
            + _pairs(slots, rest.slots, " n1", " n2 e", all_slots)
            + _rows("_", nodes, node_o)
            + _rows("_", rest.nodes, node_r, " hn")
            + _rows("_", self.nodes, node_onto)
            + _pairs(nodes, nodes, "", " e", shut(same, same))
            + _pairs(rest.nodes, rest.nodes, " n1", " n2 e", rest_nodes)
            + _pairs(nodes, rest.nodes, "", " n2 e", all_nodes)
        )
        out.decls.append(
            f"theorem {name} {out.binders(params, assumed)} :\n"
            f"    GFam.Remove {self.big} {small.call} {rest.call} {self.moves}\n"
            f"      ({self.g_o} {args}) ({self.g_r} {args})\n"
            f"      ({self.n_o} {args}) ({self.n_r} {args}) "
            f"({beta_o} {args}) ({beta_r} {args}) := by\n  constructor\n{body}"
        )
        return name

    tags: Sequence[int] = ()
    kept: Kept

    def key_at(self, z: int) -> tuple[str, Any]:
        """The key of the port at the slot ``z`` of the rest."""
        return self.key_of[self.rest.refs.index(self.rest.items[z].ends[0][0])]

    def back_port(self, port: PortRef, terms: Sequence[Term]) -> Sequence[Term]:
        """The port copy whose image has the indices ``terms``."""
        box = self.r.box_of(port)
        return () if box is None else self.r.preimage(box, terms)[1]


def removal_body(
    out: RangeExport,
    sides: tuple[Diagram, Diagram],
    data: Data,
    base: Callable[[int], str],
    step_name: str,
) -> str:
    """The proof of the equation of ``sides`` by induction: ``base(k)`` proves it at the count
    ``k``, ``step_name`` is the lemma on the two rests."""
    count, step, least, maps = data
    runs = [_Remover(d, count, step, least, m) for d, m in zip(sides, maps, strict=True)]
    made = [r.run() for r in runs]
    rests = (made[0].rest, aligned(made[0].rest, made[1].rest))
    pair = [_Side(out, d, e, r, step) for d, e, r in zip(sides, rests, runs, strict=True)]
    left = pair[0]
    small, rest = left.small, left.rest
    params, assumed = small.params, rest.family.assumed
    joined = sum(kind == "slot" for kind, _ in made[0].tags)
    for p, m in zip(pair, made, strict=True):
        p.tags = [k for _, k in m.tags]
        p.kept = m.kept
    j = out.fresh("J")
    head = out.binders(params, assumed)
    out.decls.append(f"@[reducible] def {j} {head} : Lab → Prop := fun r => r.1 < {joined}")
    at = out.named(
        params,
        assumed,
        "j",
        [(rest.slots[z].label, _label(left.tags[z], rest.slots[z].binders)) for z in range(joined)],
    )
    cases = []
    for k, stay in sorted(made[0].kept.items()):
        x = small.slots[k]
        names = {**params, **x.names}
        texts = [
            (prop(rng.guard, names), _label(to, left.terms(x, terms))) for to, rng, terms in stay
        ]
        cases.append((x.label, _choice(texts)))
    beta_o = out.named(params, assumed, "bO", cases)
    beta_r = out.named(
        params,
        assumed,
        "bR",
        [
            (x.label, _label(left.tags[z], x.binders))
            for z, x in enumerate(rest.slots)
            if z >= joined
        ],
    )
    lemmas = []
    for p in pair:
        p.declare()
        lemmas.append(p.lemma(j, joined, at, beta_o, beta_r))
    name = params[count]
    args = out.args(params, "(by gd)")
    c, d = pair[0], pair[1]

    def iff(xs: Sequence[_Alt]) -> str:
        if not xs:
            return "fun _ => Iff.rfl"
        rows = "".join(
            f"\n        · exact {_pick(i, len(xs), _proof(x.binders))}" for i, x in enumerate(xs)
        )
        two = f"\n      · rintro {_cases(xs)}{rows}" * 2
        return f"by\n      intro b\n      constructor{two}"

    def dims(xs: Sequence[_Alt]) -> str:
        return f"by rintro b {_cases(xs)} <;> first | rfl | simp" if xs else "fun _ h => h.elim"

    congr = out.fresh("q")
    out.decls.append(
        f"theorem {congr} {head}\n"
        f"    (ih : ∀ σ, {c.small.call}.ev σ = {d.small.call}.ev σ) (σ : Lab → ℕ) :\n"
        f"    {c.big}.ev σ = {d.big}.ev σ := by\n"
        f"  refine GFam.remove_congr ({lemmas[0]} {out.args(params)}) ({lemmas[1]} "
        f"{out.args(params)}) rfl rfl ?_ ?_ ?_ ?_ ih\n"
        f"    (fun σ => {step_name} {args} σ) σ\n"
        f"  · exact {iff(c.small.slots)}\n  · exact {iff(rest.slots)}\n"
        f"  · exact {dims(c.small.slots)}\n  · exact {dims(rest.slots)}"
    )
    small_values = [k for k in range(least + step) if small.family.may(equal(var(count), num(k)))]
    split = " ∨ ".join([*(f"{name} = {k}" for k in small_values), f"{least + step} ≤ {name}"])
    text = (
        f"  revert hp σ\n  induction {name} using Nat.strong_induction_on with\n"
        f"  | _ {name} ih =>\n  intro hp σ\n"
        f"  rcases (by omega : {split}) with {' | '.join(['h'] * (len(small_values) + 1))}\n"
    )
    for k in small_values:
        text += f"  · subst h\n{base(k)}\n"
    lower = {**params, count: "m"}
    return text + (
        f"  · obtain ⟨m, rfl⟩ : ∃ m, {name} = m + {step} := ⟨{name} - {step}, by omega⟩\n"
        f"    exact {congr} {out.args(lower, '(by gd)')} (fun σ => ih m (by omega) (by gd) σ) σ"
    )


__all__ = ["removal_body"]
