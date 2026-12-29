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

"""Lean export of the kernel rule fused on general boxes.

:func:`fuse_lemmas` writes per joint ``GFam.Slide``, when the spider that goes has a phase, and
``GFam.Merge``.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import NamedTuple

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.family_fuse import Joint, fusion, with_phase_moved
from archytaszx.diagram.generators import W_NODE, X_SPIDER
from archytaszx.diagram.graph import Diagram, NodeId, PortRef
from archytaszx.diagram.links import member
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Term,
    both,
    negated,
    satisfiable,
    subst_term,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import (
    NOWHERE,
    FamWriter,
    _Alt,
    _cases,
    _choice,
    _Fam,
    _label,
    _pick,
    _proof,
    prop,
)
from archytaszx.semantics.lean_range_match import LAB, PAD, PAIR, _bullet, _own, _split, _value


class _Meet(NamedTuple):
    """Where ``cond`` holds, a label of the family ``to`` at ``terms``; ``link`` is the position of
    the link in between, ``at`` its indices."""

    cond: Cond
    to: int
    terms: tuple[Term, ...]
    link: int = 0
    at: tuple[Term, ...] = ()


class _Joint:
    """The links of one fusion in ``a``: ``guest`` goes into ``hub``."""

    def __init__(self, a: _Fam, joint: Joint) -> None:
        self.a, self.assumed = a, a.family.assumed
        f = a.family
        links = [i for i, w in enumerate(f.wires) if w.kind == "link"]
        self.links = [(links.index(i), a.links[links.index(i)], far) for i, far in joint]
        _, w, far = self.links[0]
        self.q = a.refs.index(w.ends[far][0])
        self.hub, self.guest = (int(w.ends[e][0].node_id) for e in (1 - far, far))
        self.home, self.inside = (f.range_of(f.homes[i]) for i in (self.guest, self.hub))
        size = len(self.inside.vars)
        self.near: list[_Meet] = []
        for i, w, far in self.links:
            cond, found = member(w, far, self.home.vars)
            ref, there = w.ends[1 - far]
            terms = tuple(subst_term(t, found) for t in there)
            own = tuple(found[n] for n in w.range.names)
            self.near.append(_Meet(cond, a.refs.index(ref), terms, i, own))
        self.hubs = [_Meet(x.cond, self.hub, x.terms[:size], x.link) for x in self.near]
        self.used: dict[int, list[_Meet]] = {}
        for i, w, far in self.links:
            ref = w.ends[1 - far][0]
            cond, found = member(w, 1 - far, f.ports[ref].vars)
            terms = tuple(subst_term(t, found) for t in w.ends[far][1])
            self.used.setdefault(a.refs.index(ref), []).append(_Meet(cond, self.guest, terms, i))

    def table(self, x: _Alt, ways: Sequence[_Meet], last: str = "") -> str:
        """The image of the labels ``x``, ``last`` where no condition holds."""
        found = [(self.text(w.cond, x), _label(w.to, self.a.terms(x, w.terms))) for w in ways]
        return _choice([*found, ("", last)] if last else found)

    def text(self, cond: Cond, x: _Alt) -> str:
        return prop(cond, {**self.a.params, **x.names})

    def label(self, x: _Alt, w: _Meet) -> str:
        return _label(w.to, self.a.terms(x, w.terms))


class _Writer:
    """The parts that the two lemmas share."""

    def __init__(self, out: FamWriter, a: _Fam, joint: Joint) -> None:
        self.out, self.a, self.j = out, a, _Joint(a, joint)
        self.params, self.assumed = a.params, a.family.assumed
        self.args = out.args(self.params)
        self.x = a.nodes[self.j.guest]
        guest = [(self.x.label, self.j.table(self.x, self.j.near))]
        self.near = self.named("a", guest)
        self.hub = self.named("m", [(self.x.label, self.j.table(self.x, self.j.hubs))])
        self.far = self.named("b", [(self.x.label, _label(self.j.q, self.x.binders))])

    def named(self, stem: str, cases: list[tuple[str, str]]) -> str:
        return self.out.named(self.params, self.assumed, stem, cases)

    def call(self, name: str) -> str:
        return f"({name} {self.args})"

    def off(self, i: int, k: int) -> str:
        return f"(show ({i} : ℕ) ≠ {k} by decide)"

    def port(self, i: int, terms: Sequence[str]) -> str:
        return _pick(i, len(self.a.ports), _proof(terms))

    def node(self, i: int, terms: Sequence[str]) -> str:
        return _pick(i, len(self.a.nodes), _proof(terms))

    def guest(self, x: _Alt, w: _Meet) -> tuple[str, str]:
        """The copy of the guest at the terms of ``w`` over ``x``: its label and its proof."""
        terms = self.a.terms(x, w.terms)
        return _label(self.j.guest, terms), f"⟨{self.node(self.j.guest, terms)}, rfl⟩"

    def met(self, w: _Meet) -> str:
        """The parts on the ports and the link of a guest that ``w`` joins to its hub."""
        a, x = self.a, self.x
        far = next(far for i, _, far in self.j.links if i == w.link)
        here = f"⟨{', '.join([*a.terms(x, w.at), PAIR, 'by gd'])}⟩"
        joined = f"Or.{'inl' if far else 'inr'} {_pick(w.link, len(a.joins), here)}"
        own = self.port(w.to, a.terms(x, w.terms)), self.port(self.j.q, x.binders)
        return f"⟨{own[0]}, {own[1]}, {joined}, by {LAB}, rfl⟩"


def _turns(fused: PhaseVector | None, parts: Sequence[PhaseVector | None]) -> list[int]:
    """The whole turns by which the listed phases of ``fused`` differ from the sum of ``parts``,
    none for a rule in the index."""
    if any(pv is not None and pv.stored_rule is not None for pv in (fused, *parts)):
        return []
    listed = [{} if pv is None else pv.entries() for pv in (fused, *parts)]
    out: set[int] = set()
    for k in set[int]().union(*listed):
        one, *rest = (e[k].to_sympy_turns() if k in e else sp.Integer(0) for e in listed)
        z = one - sum(rest)
        if z.is_Integer:
            out.add(int(z))
    return sorted(out - {0})


def slide_lemma(out: FamWriter, a: _Fam, c: _Fam, joint: Joint) -> str:
    """``GFam.Slide`` of ``a`` and ``c``, which has the phase of the guest at the hub: its name."""
    s = _Writer(out, a, joint)
    j = s.j
    ((_, w, far),) = j.links
    p = w.ends[1 - far][0]
    if p in dict(a.family.legs):
        at: tuple[Term, ...] = ()
    else:
        found = member(w, 1 - far, j.inside.vars)[1]
        at = tuple(subst_term(t, found) for t in w.ends[far][1])
    back = _Meet(TRUE, j.guest, at)
    x = a.nodes[j.hub]
    t = s.named("t", [(x.label, j.label(x, back))])
    name = out.fresh("s")

    def guest(i: int) -> str:
        if i != j.guest:
            return f"exact fun e => absurd e {s.off(i, j.guest)}"
        f, g = a.family.nodes, c.family.nodes
        turns = _turns(g[j.hub][1].phase, [f[j.hub][1].phase, f[j.guest][1].phase])
        same = "NK.kind_mul (fun k => by gphase)"
        if turns:
            ways = " | ".join(f"exact ⟨{z}, by norm_num⟩" for z in turns)
            same = (
                "NK.kind_mul_turns (fun k => by\n"
                f"{PAD}    split_ifs <;> first | exact ⟨0, by push_cast; greal⟩ | {ways})"
            )
        kinds = f"rfl, NK.kind_one _, rfl, {same}"
        return (
            f"intro _\n{PAD}exact ⟨⟨{s.off(j.hub, j.guest)}, by {LAB}⟩, {s.met(j.near[0])},\n"
            f"{PAD}  _, _, _, {kinds}⟩"
        )

    def rest(i: int) -> str:
        if i == j.guest:
            return "exact fun e => absurd rfl e"
        if i != j.hub:
            return "exact fun _ => Or.inl rfl"
        label, here = s.guest(x, back)
        return f"exact fun _ => Or.inr ⟨{label}, {here}, by {LAB}⟩"

    out.decls.append(
        f"theorem {name} {out.binders(s.params, s.assumed)} :\n"
        f"    GFam.Slide {a.call} {c.call} {j.guest} {s.call(s.hub)} {s.call(s.near)} "
        f"{s.call(s.far)} {s.call(t)} := by\n  constructor\n"
        + "  · rfl\n" * 8
        + _bullet(a.nodes, "n", guest)
        + _bullet(a.nodes, "n", rest)
    )
    return name


def merge_lemma(
    out: FamWriter, a: _Fam, c: _Fam, joint: Joint, ports: Sequence[tuple[PortRef, PortRef]]
) -> str:
    """``GFam.Merge`` of ``a`` and ``c``, which is ``a`` after the fusion: its name. ``ports`` maps
    the ports of the two spiders to those of the hub in ``c``."""
    s = _Writer(out, a, joint)
    j, x = s.j, s.x
    gone = f"({len(c.ports)}, [], [])"
    known = dict(ports)
    to: dict[int, int] = {}
    for i, ref in enumerate(a.refs):
        k = int(ref.node_id)
        if k not in (j.hub, j.guest):
            known[ref] = PortRef(NodeId(k - (k > j.guest)), ref.direction, ref.index)
        if ref in known:
            to[i] = c.refs.index(known[ref])
    if len(to) != len(c.refs):
        raise NetUnsupported("other ports after a fusion")
    source = {k: i for i, k in to.items()}
    nodes = [i for i in range(len(a.nodes)) if i != j.guest]
    links = [i for i in range(len(a.joins)) if i not in [q for q, _, _ in j.links]]
    if (len(nodes), len(links)) != (len(c.nodes), len(c.joins)):
        raise NetUnsupported("other families after a fusion")
    size = len(j.inside.vars)

    def of_guest(i: int) -> bool:
        return int(a.refs[i].node_id) == j.guest

    def free(i: int) -> Cond:
        """Where a copy of the port ``i`` has none of the links of the fusion."""
        return both(*(negated(w.cond) for w in j.used.get(i, ())))

    def moved(i: int) -> list[str]:
        """The indices in ``c`` of a port that stays."""
        return _image(a, j, a.ports[i].names, of_guest(i))

    def image(i: int) -> str:
        if i not in to:
            return gone
        label = _label(to[i], moved(i))
        return _choice([(j.text(free(i), a.ports[i]), label), ("", gone)]) if i in j.used else label

    f = s.named("f", [(y.label, image(i)) for i, y in enumerate(a.ports)])
    g = s.named(
        "g",
        [
            (y.label, _label(source[k], y.binders[size if of_guest(source[k]) else 0 :]))
            for k, y in enumerate(c.ports)
        ],
    )
    fn = s.named(
        "u", [(a.nodes[i].label, _label(k, c.nodes[k].binders)) for k, i in enumerate(nodes)]
    )
    gn = s.named("w", [(y.label, _label(nodes[k], y.binders)) for k, y in enumerate(c.nodes)])
    t = s.named(
        "t", [(a.ports[i].label, j.table(a.ports[i], ways, NOWHERE)) for i, ways in j.used.items()]
    )
    name = out.fresh("y")

    def value(h: str, ways: int = 2) -> str:
        return _value(h, ways)

    at_near, at_hub = _value(s.near, len(j.near)), _value(s.hub, len(j.near))

    def ways(i: int) -> int:
        return 2 if i in j.used and i in to else 1

    def guest(i: int) -> str:
        if i != j.guest:
            return f"exact fun e => absurd e {s.off(i, j.guest)}"
        texts, bodies = [], []
        halves = "Or.inl ⟨_, rfl, rfl, NK.kind_one _⟩"
        kind = a.family.nodes[j.guest][1].generator_type
        if kind is W_NODE:
            halves = f"Or.inr (Or.inl ⟨by gd, rfl, rfl, rfl, rfl, rfl, by\n{only()}⟩)"
        elif kind is X_SPIDER:
            halves = "GFam.Halves.ofX rfl rfl rfl"
        for w in j.near:
            if not satisfiable(s.assumed, _own(j.home), w.cond):
                continue
            label, host = j.label(x, w), j.label(x, j.hubs[j.near.index(w)])
            back = _value(t, len(j.used[w.to]) + 1)
            texts.append(j.text(w.cond, x))
            bodies.append(
                f"have e1 : {s.near} {s.args} {x.label} = {label} := {at_near}\n"
                f"have e2 : {f} {s.args} {label} = {gone} := {value(f, ways(w.to))}\n"
                f"have e3 : {s.hub} {s.args} {x.label} = {host} := {at_hub}\n"
                f"rw [e1, e2, e3]\nexact ⟨⟨{s.off(j.hub, j.guest)}, {back}⟩, {s.met(w)},\n"
                f"  ⟨rfl, rfl⟩, _, {halves}, rfl, rfl⟩"
            )
        return f"intro _\n{PAD}" + _split(texts, bodies)

    def only() -> str:
        """The input of a W node is its only one."""
        rows = []
        for i, ref in enumerate(a.refs):
            node = int(ref.node_id)
            row = "exact fun _ e => absurd e (show ¬(true = false) by decide)"
            if node != j.guest:
                row = f"exact fun e => absurd (congrArg Prod.fst e) {s.off(node, j.guest)}"
            elif i == j.q:
                row = "intro e _; cases e; rfl"
            rows.append(f"{PAD}      · {row}")
        return f"{PAD}      rintro p {_cases(a.ports)}\n" + "\n".join(rows)

    def into(i: int) -> str:
        y, node = a.ports[i], int(a.refs[i].node_id)
        if i == j.q:
            label, here = s.guest(y, _Meet(TRUE, j.guest, tuple(j.home.vars)))
            return f"exact Or.inl ⟨{label}, {here}, Or.inr rfl⟩"
        texts, bodies = [], []
        for w in j.used.get(i, ()):
            if satisfiable(s.assumed, _own(y.range), w.cond):
                label, here = s.guest(y, w)
                near = _value(s.near, len(j.near))
                texts.append(j.text(w.cond, y))
                bodies.append(f"exact Or.inl ⟨{label}, {here}, Or.inl (Eq.symm ({near}))⟩")
        if i in to:
            texts.append(j.text(free(i), y))
            here = _pick(to[i], len(c.ports), _proof(moved(i)))
            own = f"Or.inl ⟨{s.off(node, j.guest)}, rfl⟩"
            if of_guest(i):
                first = _Alt(j.home, dict(zip(j.home.names, y.binders, strict=False)), "")
                copy, host = _label(j.guest, first.binders), j.label(first, j.hubs[0])
                same = f"(show {s.hub} {s.args} {copy} = {host} from {at_hub})"
                own = (
                    f"Or.inr ⟨rfl, Eq.trans (by {LAB}) (congrArg ({fn} {s.args}) (Eq.symm {same}))⟩"
                )
            label = _label(to[i], moved(i))
            bodies.append(
                f"have e1 : {f} {s.args} {y.label} = {label} := {value(f, ways(i))}\n"
                f"rw [e1]\nexact Or.inr ⟨⟨{here}, by {LAB}, rfl, rfl⟩, {own}⟩"
            )
        return _split(texts, bodies)

    def back(k: int) -> str:
        i, y = source[k], c.ports[k]
        here = s.port(i, y.binders[size if of_guest(i) else 0 :])
        return f"exact ⟨{here}, {value(f, ways(i))}⟩"

    def kept(i: int) -> str:
        if i == j.guest:
            return "exact fun e => absurd rfl e"
        here = _pick(nodes.index(i), len(nodes), _proof(a.nodes[i].binders))
        return f"exact fun _ => ⟨{here}, rfl, rfl⟩"

    def node_back(k: int) -> str:
        here = s.node(nodes[k], c.nodes[k].binders)
        return f"exact ⟨{here}, {s.off(nodes[k], j.guest)}, rfl⟩"

    def link(i: int) -> str:
        y, w = a.joins[i], a.links[i]
        joint_at = next((far for q, _, far in j.links if q == i), None)
        if joint_at is not None:
            label, here = s.guest(y, _Meet(TRUE, j.guest, tuple(w.ends[joint_at][1])))
            ends = f"(Eq.symm ({_value(s.near, len(j.near))}))", f"(by {LAB})"
            pair = ends if joint_at else ends[::-1]
            side = "inl" if joint_at else "inr"
            return f"exact Or.inl ⟨{label}, {here}, Or.{side} (congrArg₂ Prod.mk {' '.join(pair)})⟩"
        refs = [a.refs.index(ref) for ref, _ in w.ends]
        if not satisfiable(s.assumed, _own(w.range)):
            return "exfalso; gom"
        lines, images = [], []
        for e, (q, (_, terms)) in enumerate(zip(refs, w.ends, strict=True), 1):
            if q not in to:
                raise NetUnsupported("a link at a port that is gone")
            own = a.terms(y, terms)
            names = dict(zip(a.family.ports[a.refs[q]].names, own, strict=True))
            at = _image(a, j, names, of_guest(q))
            images.append(f"{f} {s.args} {_label(q, own)}")
            lines.append(f"have e{e} : {images[-1]} = {_label(to[q], at)} := {value(f, ways(q))}\n")
        here = f"⟨{', '.join([*y.binders, PAIR, 'by gd'])}⟩"
        one, two = images
        text = (
            "".join(lines)
            + f"change _ ∨ GFam.K {c.call} ({one}, {two}) ∨ GFam.K {c.call} ({two}, {one})\n"
            + f"rw [e1, e2]\nexact Or.inr (Or.inl {_pick(links.index(i), len(links), here)})"
        )
        return text.replace("\n", f"\n{PAD}")

    def link_back(k: int) -> str:
        here = f"⟨{', '.join([*c.joins[k].binders, PAIR, 'by gd'])}⟩"
        return f"exact Or.inl {_pick(links[k], len(a.joins), here)}"

    def slot(i: int) -> str:
        return f"exact Eq.symm ({value(f, ways(a.refs.index(a.items[i].ends[0][0])))})"

    slots = "exact fun _ => Iff.rfl"
    if a.slots:
        rows = "".join(
            f"\n      · exact {_pick(i, len(a.slots), _proof(y.binders))}"
            for i, y in enumerate(a.slots)
        )
        slots = (
            f"intro b\n    constructor\n    · rintro {_cases(c.slots)}{rows}\n"
            f"    · rintro {_cases(a.slots)}{rows}"
        )
    names = " ".join(map(s.call, (f, g, fn, gn, s.hub, s.near, s.far, t)))
    out.decls.append(
        f"theorem {name} {out.binders(s.params, s.assumed)} :\n"
        f"    GFam.Merge {a.call} {c.call} {j.guest} {len(c.ports)}\n      {names} := by\n"
        "  constructor\n"
        + _bullet(c.ports, "x", lambda k: f"exact {s.off(k, len(c.ports))}")
        + _bullet(a.nodes, "n", guest)
        + _bullet(a.ports, "x", into)
        + _bullet(c.ports, "x", back)
        + _bullet(a.nodes, "n", kept)
        + _bullet(c.nodes, "n", node_back)
        + _bullet(a.joins, "k", link)
        + _bullet(c.joins, "k", link_back)
        + f"  · {slots}\n"
        + _bullet(a.slots, "b", slot)
    )
    return name


def _image(a: _Fam, j: _Joint, names: dict[str, str], guest: bool) -> list[str]:
    """The indices after the fusion of the port copy ``names``."""
    own = list(names.values())
    if not guest:
        return own
    first = dict(zip(j.home.names, own, strict=False))
    return [*a.terms(_Alt(j.home, first, ""), j.hubs[0].terms), *own]


def fuse_lemmas(out: FamWriter, d: Diagram, joints: Sequence[Joint], end: Diagram) -> list[str]:
    """The calls of the lemmas, each without its arguments, that take ``d`` over the ``joints``."""
    calls = []
    for joint in joints:
        i, far = joint[0]
        assert d.family is not None
        guest = d.family.nodes[int(d.family.wires[i].ends[far][0].node_id)][1]
        if guest.phase is not None and not guest.phase.is_zero:
            over = with_phase_moved(d, joint)
            calls.append(f"GFam.ev_slide ({slide_lemma(out, out.fam(d), out.fam(over), joint)}")
            d = over
        less, ports = fusion(d, joint)
        calls.append(f"GFam.ev_merge ({merge_lemma(out, out.fam(d), out.fam(less), joint, ports)}")
        d = less
    if out.fam(d).name != out.fam(end).name:
        raise NetUnsupported("a fusion written in another way")
    return calls


__all__ = ["fuse_lemmas", "merge_lemma", "slide_lemma"]
