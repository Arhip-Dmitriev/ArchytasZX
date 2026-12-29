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

"""Lean export of the kernel rules renamed_copies, identities and straight on general boxes.

:func:`match_lemma` writes ``GFam.Map`` when a family goes to several families, one per condition;
:func:`bypass_lemma` writes ``GFam.Bypass`` for one node that is an identity spider.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import NamedTuple

from archytaszx.diagram.family_match import LegPiece, Legs, Piece
from archytaszx.diagram.graph import Direction, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Term,
    both,
    equal,
    satisfiable,
    subst_cond,
    subst_term,
)
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import (
    NOWHERE,
    SAME,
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

LAB = "first | rfl | glab"
PLAIN = (
    "true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, if_true, "
    "if_false"
)
PAIR = f"(congrArg₂ Prod.mk (by {LAB}) (by {LAB}))"
PAD = "      "


@dataclass(frozen=True)
class _Way:
    """Where the condition holds, the family ``to`` at ``terms``."""

    cond: Cond
    to: int
    terms: tuple[Term, ...]


class _Image(NamedTuple):
    """Where ``cond`` holds, the images of the two ends of a link and the link there: its
    position, the end that is the first image, its indices."""

    cond: Cond
    ends: tuple[_Way, _Way]
    link: int
    first: int
    at: list[Term]


class _Near(NamedTuple):
    """Where ``cond`` holds, the link at a port of a spider: its position, its end there and its
    indices, and the port at its other end with its indices."""

    cond: Cond
    link: int
    end: int
    at: list[Term]
    port: int
    terms: list[Term]


def _reached(i: int, ways: int) -> str:
    """The tactic that takes the value ``i`` of a choice of ``ways``."""
    term, guards = "?_", i
    if i < ways - 1:
        term, guards = f"((ite_eq_left ?_).trans {term})", i + 1
    for _ in range(i):
        term = f"((ite_eq_right ?_).trans {term})"
    return f"refine {term} <;> [{'gd; ' * guards}({LAB})]" if guards else LAB


def _value(name: str, ways: int = 1, likely: Sequence[int] = ()) -> str:
    """The proof that a function on labels has a value, one of ``ways`` in its table there, those
    at ``likely`` tried first."""
    if ways < 2:
        return f"by {LAB}"
    cases = "split_ifs <;> (first | rfl | (exfalso; gom) | glab)"
    each = [f"({_reached(i, ways)})" for i in range(ways)]
    first = "".join(f"{each[i]} | " for i in likely)
    rest = " | ".join(x for i, x in enumerate(each) if i not in likely)
    tail = f" | {rest}" if rest else ""
    return f"by first | {first}(simp only [{name}, {PLAIN}]; {cases}){tail} | rfl | glab"


def _own(rng: Range) -> Cond:
    return rng.at(rng.vars)


def _split(texts: Sequence[str], bodies: Sequence[str]) -> str:
    """One case per condition, the others closed at the end."""
    if not texts:
        return "exfalso; gom"
    if len(texts) == 1:
        return bodies[0].replace("\n", f"\n{PAD}")
    out = ""
    for text, body in zip(texts, bodies, strict=True):
        inner = body.replace("\n", f"\n{PAD}  ")
        out += f"by_cases e : {text}\n{PAD}· {inner}\n{PAD}"
    return out + "exfalso; gom"


def _bullet(alts: Sequence[_Alt], on: str, one: Callable[[int], str]) -> str:
    """One field: a line per family of the label ``on``."""
    if not alts:
        return f"  · rintro {on} h\n    exact h.elim\n"
    lines = "".join(f"    · {one(i)}\n" for i in range(len(alts)))
    return f"  · rintro {on} {_cases(alts)}\n{lines}"


_FIELD_CHARS = 60_000
"""The most characters of a ``GFam.Map`` proved in one theorem."""
_FIELDS = {
    "into": "∀ p, {a}.S p → {c}.S ({f} p) ∧ {g} ({f} p) = p ∧ {c}.dim ({f} p) = {a}.dim p ∧ "
    "{c}.own ({f} p) = {fn} ({a}.own p) ∧ {c}.out ({f} p) = {a}.out p",
    "back": "∀ p, {c}.S p → {a}.S ({g} p) ∧ {f} ({g} p) = p",
    "link": "∀ k, {a}.K k → {c}.K ({f} k.1, {f} k.2) ∨ {c}.K ({f} k.2, {f} k.1)",
    "link_back": "∀ k, {c}.K k → {a}.K ({g} k.1, {g} k.2) ∨ {a}.K ({g} k.2, {g} k.1)",
    "slot": "∀ b, {c}.B b → {a}.B ({beta} b) ∧ {c}.slot b = {f} ({a}.slot ({beta} b))",
    "slot_onto": "∀ b, {a}.B b → ∃ c, {c}.B c ∧ {beta} c = b",
    "node": "∀ n, {a}.N n → {c}.N ({fn} n) ∧ {gn} ({fn} n) = n ∧ "
    "{c}.kind ({fn} n) = ({a}.kind n).map {f}",
    "node_back": "∀ n, {c}.N n → {a}.N ({gn} n) ∧ {fn} ({gn} n) = n",
}
"""The fields of ``GFam.Map`` in order, over its arguments."""


def _map_theorem(
    head: tuple[str, str, str], sides: Mapping[str, str], fields: Sequence[str]
) -> str:
    """``GFam.Map`` of ``sides`` under a name, binders and arguments ``head``: one theorem, or
    one for each field past :data:`_FIELD_CHARS` characters."""
    name, binders, args = head
    goal = "GFam.Map {a} {c} {f} {g}\n      {fn} {gn} {beta}".format(**sides)
    whole = f"theorem {name} {binders} :\n    {goal} :="
    if sum(map(len, fields)) <= _FIELD_CHARS:
        return f"{whole} by\n  constructor\n{''.join(fields)}"
    parts = [
        f"theorem {name}_{field} {binders} :\n    {stated.format(**sides)} := by\n"
        + re.sub(r"^  ", "", proof, flags=re.MULTILINE).replace("· ", "  ", 1)
        for (field, stated), proof in zip(_FIELDS.items(), fields, strict=True)
    ]
    given = ", ".join(f"{name}_{field} {args}" for field in _FIELDS)
    return "\n".join([*parts, f"{whole}\n  ⟨{given}⟩\n"])


@dataclass(frozen=True)
class Joints:
    """Per slot family of the source the slot of the target that it is, with its indices, and per
    slot family of the target the ways back; ``name`` is the function of the ways back when it is
    there already."""

    to: Sequence[tuple[int, tuple[Term, ...]]]
    back: Sequence[Sequence[_Way]]
    name: str = ""


class _Side:
    """The labels of ``a`` and where each goes in ``c``."""

    def __init__(self, a: _Fam, c: _Fam, pieces: Sequence[Piece], legs: Sequence[LegPiece]) -> None:
        self.a, self.c = a, c
        self.assumed = a.family.assumed
        f = a.family
        named = {int(p.source.node_id) for p in legs}
        self.nodes = [
            self.met(
                f.range_of(home),
                [_Way(p.cond, p.target, p.terms) for p in pieces if p.source == i],
            )
            for i, home in enumerate(f.homes)
        ]
        self.ports = []
        for ref, rng in f.ports.items():
            i = int(ref.node_id)
            if i in named:
                ways = [
                    _Way(p.cond, c.refs.index(p.target), p.terms) for p in legs if p.source == ref
                ]
            else:
                values = f.range_of(f.homes[i]).bind(rng.vars)
                ways = [
                    _Way(
                        subst_cond(w.cond, values),
                        c.refs.index(replace(ref, node_id=NodeId(w.to))),
                        tuple(subst_term(t, values) for t in w.terms),
                    )
                    for w in self.nodes[i]
                ]
            self.ports.append(self.met(rng, ways))
        self.joins = [self.links(w) for w in a.links]

    def met(self, rng: Range, ways: Sequence[_Way]) -> list[_Way]:
        """The ways some copy takes."""
        out = [w for w in ways if satisfiable(self.assumed, _own(rng), w.cond)]
        return out or list(ways[:1])

    def at(self, ref: PortRef, terms: Sequence[Term]) -> list[_Way]:
        """Where the port copy ``terms`` goes."""
        own = self.a.family.ports[ref].bind(terms)
        return [
            _Way(subst_cond(w.cond, own), w.to, tuple(subst_term(t, own) for t in w.terms))
            for w in self.ports[self.a.refs.index(ref)]
        ]

    def taken(self, i: int, terms: Sequence[Term], *given: Cond, node: bool = False) -> list[int]:
        """The ways of the port (or node) family ``i`` that its copy ``terms`` can take where
        ``given`` holds."""
        f = self.a.family
        rng = f.range_of(f.homes[i]) if node else f.ports[self.a.refs[i]]
        ways = self.nodes[i] if node else self.ports[i]
        if len(ways) < 2:
            return []
        own = rng.bind(terms)
        held = both(self.assumed, *given)
        return [k for k, w in enumerate(ways) if satisfiable(held, subst_cond(w.cond, own))]

    def links(self, w: Wires[PortRef]) -> list[_Image]:
        """The images of a link, one per case."""
        out = []
        for one, two in itertools.product(*(self.at(ref, terms) for ref, terms in w.ends)):
            here = both(self.assumed, _own(w.range), one.cond, two.cond)
            if not satisfiable(here):
                continue
            for (k, x), e in itertools.product(enumerate(self.c.links), (0, 1)):
                ports = self.c.refs.index(x.ends[e][0]), self.c.refs.index(x.ends[1 - e][0])
                if ports != (one.to, two.to):
                    continue
                cond, at = member(x, e, one.terms)
                far = [subst_term(t, at) for t in x.ends[1 - e][1]]
                same = both(*(equal(s, t) for s, t in zip(far, two.terms, strict=True)))
                if satisfiable(here, cond, same):
                    full = both(one.cond, two.cond, cond, same)
                    out.append(_Image(full, (one, two), k, e, [at[n] for n in x.range.names]))
        if not out and satisfiable(self.assumed, _own(w.range)):
            raise NetUnsupported("a link of a family without an image")
        return out

    def label(self, way: _Way, alt: _Alt) -> str:
        return _label(way.to, self.a.terms(alt, way.terms))

    def text(self, cond: Cond, alt: _Alt) -> str:
        return prop(cond, {**self.a.params, **alt.names})

    def table(self, alts: Sequence[_Alt], ways: Sequence[Sequence[_Way]]) -> list[tuple[str, str]]:
        """Each label with its image."""
        out = []
        for x, ws in zip(alts, ways, strict=True):
            found = [(self.text(w.cond, x), self.label(w, x)) for w in ws]
            out.append((x.label, _choice(found) if found else NOWHERE))
        return out


def match_lemma(
    out: FamWriter,
    a: _Fam,
    c: _Fam,
    there: Sequence[Piece],
    back: Sequence[Piece],
    legs: Legs = ((), ()),
    joints: Joints | None = None,
) -> tuple[str, str]:
    """``GFam.Map`` from ``a`` to ``c`` by the pieces, the slots as they are or by ``joints``: its
    name and that of the function on slots."""
    params, assumed = a.params, a.family.assumed
    args = out.args(params)
    to, fro = _Side(a, c, there, legs[0]), _Side(c, a, back, legs[1])
    f = out.named(params, assumed, "f", to.table(a.ports, to.ports))
    g = out.named(params, assumed, "g", fro.table(c.ports, fro.ports))
    fn = out.named(params, assumed, "u", to.table(a.nodes, to.nodes))
    gn = out.named(params, assumed, "w", fro.table(c.nodes, fro.nodes))
    beta, slots = "id", ""
    if joints is not None:
        beta = joints.name or out.named(params, assumed, "b", fro.table(c.slots, joints.back))
        slots = f" {args}"
    name = out.fresh("m")

    def value(
        h: str, x: str, y: str, e: str, ways: Sequence[_Way], likely: Sequence[int] = ()
    ) -> str:
        return f"have {e} : {h} {args} {x} = {y} := {_value(h, len(ways), likely)}\n"

    def port(side: _Side, other: _Side, h: str, k: str, forward: bool) -> Callable[[int], str]:
        def one(i: int) -> str:
            x, ways = side.a.ports[i], side.ports[i]
            rng = side.a.family.ports[side.a.refs[i]]
            bodies = []
            for n, w in enumerate(ways):
                here_is = _own(rng), w.cond
                terms = side.a.terms(x, w.terms)
                here = _pick(w.to, len(side.c.ports), _proof(terms))
                body = value(h, x.label, side.label(w, x), "e1", ways, [n])
                rest = ""
                if forward:
                    node, far = int(side.a.refs[i].node_id), int(side.c.refs[w.to].node_id)
                    own = _label(node, x.binders[: len(side.a.nodes[node].names)])
                    top = _label(far, terms[: len(side.c.nodes[far].names)])
                    size = len(side.a.nodes[node].names)
                    likely = side.taken(node, rng.vars[:size], *here_is, node=True)
                    body += value(fn, own, top, "e2", side.nodes[node], likely)
                    rest = f", by {LAB}, e2.symm, rfl"
                likely = other.taken(w.to, w.terms, *here_is)
                again = _value(k, len(other.ports[w.to]), likely)
                bodies.append(f"{body}rw [e1]\nexact ⟨{here}, ({again}){rest}⟩")
            return _split([side.text(w.cond, x) for w in ways], bodies)

        return one

    def node(side: _Side, other: _Side, h: str, k: str, forward: bool) -> Callable[[int], str]:
        def one(i: int) -> str:
            x, ways = side.a.nodes[i], side.nodes[i]
            rng = side.a.family.range_of(side.a.family.homes[i])
            bodies = []
            for n, w in enumerate(ways):
                here = _pick(w.to, len(side.c.nodes), _proof(side.a.terms(x, w.terms)))
                last = f", by first | rfl | ({SAME})" if forward else ""
                body = value(h, x.label, side.label(w, x), "e1", ways, [n])
                likely = other.taken(w.to, w.terms, _own(rng), w.cond, node=True)
                again = _value(k, len(other.nodes[w.to]), likely)
                bodies.append(f"{body}rw [e1]\nexact ⟨{here}, ({again}){last}⟩")
            return _split([side.text(w.cond, x) for w in ways], bodies)

        return one

    def link(side: _Side, h: str) -> Callable[[int], str]:
        def one(i: int) -> str:
            x, w = side.a.joins[i], side.a.links[i]
            refs = [side.a.refs.index(ref) for ref, _ in w.ends]
            ends = [_label(k, side.a.terms(x, t)) for k, (_, t) in zip(refs, w.ends, strict=True)]
            to = f"(f := {h} {args}) (x := {ends[0]}) (y := {ends[1]})"
            bodies = []
            for way in side.joins[i]:
                here = f"⟨{', '.join([*side.a.terms(x, way.at), PAIR, 'by gd'])}⟩"
                one_is, two_is = (
                    side.taken(k, t, _own(w.range), way.cond)
                    for k, (_, t) in zip(refs, w.ends, strict=True)
                )
                bodies.append(
                    value(h, ends[0], side.label(way.ends[0], x), "e1", side.ports[refs[0]], one_is)
                    + value(
                        h, ends[1], side.label(way.ends[1], x), "e2", side.ports[refs[1]], two_is
                    )
                    + f"refine GFam.joined_of {to} (by {LAB}) (by {LAB}) ?_\nrw [e1, e2]\n"
                    + f"exact Or.{'inr' if way.first else 'inl'} "
                    + _pick(way.link, len(side.c.joins), here)
                )
            return _split([side.text(way.cond, x) for way in side.joins[i]], bodies)

        return one

    def moved(i: int) -> str:
        assert joints is not None
        x, bodies = c.slots[i], []
        for w in joints.back[i]:
            here = _pick(w.to, len(a.slots), _proof(c.terms(x, w.terms)))
            body = value(beta, x.label, fro.label(w, x), "e1", joints.back[i])
            own = to.ports[a.refs.index(a.items[w.to].ends[0][0])]
            bodies.append(f"{body}rw [e1]\nexact ⟨{here}, ({_value(f, len(own))})⟩")
        return _split([fro.text(w.cond, x) for w in joints.back[i]], bodies)

    def slot(i: int) -> str:
        if joints is not None:
            return moved(i)
        labels, own = [], to.ports[a.refs.index(a.items[i].ends[0][0])]
        for fam in (a, c):
            ref, terms = fam.items[i].ends[0]
            labels.append(_label(fam.refs.index(ref), fam.terms(fam.slots[i], terms)))
        here = _pick(i, len(a.slots), _proof(c.slots[i].binders))
        again = f"e1.symm.trans (congrArg ({f} {args}) (by {LAB}))"
        return (
            f"{value(f, labels[0], labels[1], 'e1', own)}{PAD}"
            f"first | exact ⟨{here}, e1.symm⟩ | exact ⟨{here}, {again}⟩"
        )

    def onto(i: int) -> str:
        x = a.slots[i]
        if joints is None:
            return f"exact ⟨{x.label}, {_pick(i, len(c.slots), _proof(x.binders))}, rfl⟩"
        k, own = joints.to[i]
        terms = a.terms(x, own)
        again = _value(beta, len(joints.back[k]))
        return f"exact ⟨{_label(k, terms)}, {_pick(k, len(c.slots), _proof(terms))}, ({again})⟩"

    sides = {
        "a": a.call,
        "c": c.call,
        "f": f"({f} {args})",
        "g": f"({g} {args})",
        "fn": f"({fn} {args})",
        "gn": f"({gn} {args})",
        "beta": f"({beta}{slots})",
    }
    fields = [
        _bullet(a.ports, "p", port(to, fro, f, g, True)),
        _bullet(c.ports, "p", port(fro, to, g, f, False)),
        _bullet(a.joins, "k", link(to, f)),
        _bullet(c.joins, "k", link(fro, g)),
        _bullet(c.slots, "b", slot),
        _bullet(a.slots, "b", onto),
        _bullet(a.nodes, "n", node(to, fro, fn, gn, True)),
        _bullet(c.nodes, "n", node(fro, to, gn, fn, False)),
    ]
    out.decls.append(_map_theorem((name, out.binders(params, assumed), args), sides, fields))
    return name, beta


def as_it_is(a: _Fam, c: _Fam) -> tuple[list[Piece], list[Piece], Legs]:
    """The pieces between two families with the same nodes, ports and links in their places."""
    out: list[list[Piece]] = []
    legs: list[list[LegPiece]] = []
    for f in (a.family, c.family):
        own = {int(ref.node_id) for ref, _ in f.legs}
        homes = [f.range_of(home) for home in f.homes]
        out.append([Piece(i, i, TRUE, tuple(rng.vars)) for i, rng in enumerate(homes)])
        legs.append(
            [
                LegPiece(ref, ref, TRUE, tuple(rng.vars))
                for ref, rng in f.ports.items()
                if int(ref.node_id) in own
            ]
        )
    return out[0], out[1], (legs[0], legs[1])


# -- identity spiders ----------------------------------------------------------------------------


class _Spider:
    """The links of ``a`` around its node ``spider`` and those of ``a`` without it."""

    def __init__(self, a: _Fam, spider: int) -> None:
        self.a, self.assumed = a, a.family.assumed
        self.home = a.family.range_of(a.family.homes[spider])
        self.ports = tuple(
            a.refs.index(PortRef(NodeId(spider), side, 0))
            for side in (Direction.INPUT, Direction.OUTPUT)
        )
        self.met: tuple[dict[int, int], dict[int, int]] = ({}, {})
        old = []
        for i, w in enumerate(a.links):
            ends = [
                (self.ports.index(k), e)
                for e, (ref, _) in enumerate(w.ends)
                if (k := a.refs.index(ref)) in self.ports
            ]
            if ends:
                self.met[ends[0][0]][i] = ends[0][1]
            elif satisfiable(self.assumed, _own(w.range)):
                old.append(i)
        self.made: list[tuple[int, ...]] = [(i,) for i in old]
        self.made += [ij for ij in itertools.product(*self.met) if self.meet(*ij)]

    def meet(self, i: int, j: int) -> bool:
        """Whether two links meet at some copy of the spider."""
        x = self.a.links[i]
        cond, _ = member(self.a.links[j], self.met[1][j], x.ends[self.met[0][i]][1])
        return satisfiable(self.assumed, _own(x.range), cond)

    def near(self, side: int) -> Iterator[_Near]:
        """The links at one port of a copy of the spider."""
        for i, e in self.met[side].items():
            w = self.a.links[i]
            cond, at = member(w, e, self.home.vars)
            ref, there = w.ends[1 - e]
            if satisfiable(self.assumed, _own(self.home), cond):
                own, far = [at[n] for n in w.range.names], [subst_term(t, at) for t in there]
                yield _Near(cond, i, e, own, self.a.refs.index(ref), far)


def bypass_lemma(out: FamWriter, a: _Fam, c: _Fam, spider: int) -> str:
    """``GFam.Bypass`` of ``a`` and ``c``, which is ``a`` without the node ``spider``: its name."""
    params, assumed = a.params, a.family.assumed
    args = out.args(params)
    around, alt = _Spider(a, spider), a.nodes[spider]
    made, (pa, pb) = around.made, around.ports
    ports = [i for i in range(len(a.refs)) if i not in around.ports]
    nodes = [i for i in range(len(a.nodes)) if i != spider]
    if (len(ports), len(nodes), len(made)) != (len(c.refs), len(c.nodes), len(c.joins)):
        raise NetUnsupported("other families without an identity spider")
    names: Mapping[str, str] = {**params, **alt.names}
    ways = [list(around.near(side)) for side in (0, 1)]
    if not all(ways):
        raise NetUnsupported("an identity spider without a link")

    def far(x: _Near) -> str:
        return _label(x.port, a.terms(alt, x.terms))

    def named(stem: str, xs: Sequence[_Alt], to: Sequence[int]) -> str:
        cases = [(x.label, _label(i, x.binders)) for x, i in zip(xs, to, strict=True)]
        return out.named(params, assumed, stem, cases)

    f = named("f", [a.ports[i] for i in ports], range(len(ports)))
    g = named("g", c.ports, ports)
    fn = named("u", [a.nodes[i] for i in nodes], range(len(nodes)))
    gn = named("w", c.nodes, nodes)
    p, q = (
        out.named(
            params,
            assumed,
            stem,
            [(alt.label, _choice([(prop(x.cond, names), far(x)) for x in xs]))],
        )
        for stem, xs in zip("pq", ways, strict=True)
    )
    name = out.fresh("i")

    def off(i: int) -> str:
        return f"⟨show ({i} : ℕ) ≠ {pa} by decide, show ({i} : ℕ) ≠ {pb} by decide⟩"

    def other(i: int) -> str:
        return f"(show ({i} : ℕ) ≠ {spider} by decide)"

    def held(i: int, terms: Sequence[str]) -> str:
        return _pick(i, len(a.ports), _proof(terms))

    def into(i: int) -> str:
        x = a.ports[i]
        if i in around.ports:
            here = _pick(spider, len(a.nodes), _proof(x.binders))
            return f"exact Or.inl ⟨Or.{'inl' if i == pa else 'inr'} rfl, {here}⟩"
        here = _pick(ports.index(i), len(ports), _proof(x.binders))
        return (
            f"exact Or.inr ⟨{off(i)}, {other(int(a.refs[i].node_id))}, {here}, rfl, rfl, rfl, rfl⟩"
        )

    def port_back(k: int) -> str:
        return f"exact ⟨{held(ports[k], c.ports[k].binders)}, {off(ports[k])}, rfl⟩"

    def kept(i: int) -> str:
        if i == spider:
            return "exact fun e => absurd rfl e"
        here = _pick(nodes.index(i), len(nodes), _proof(a.nodes[i].binders))
        return f"exact fun _ => ⟨{here}, rfl, rfl, fun x hx => absurd hx (List.not_mem_nil)⟩"

    def met(x: _Near) -> str:
        here = f"⟨{', '.join([*a.terms(alt, x.at), PAIR, 'by gd'])}⟩"
        return f"Or.{'inr' if x.end else 'inl'} {_pick(x.link, len(a.joins), here)}"

    def alone(k: int) -> bool:
        """Whether a joined link has the indices of its second link only."""
        first, second = (len(a.links[i].range.vars) for i in made[k])
        return first > 0 and len(c.links[k].range.vars) == second

    def gone(i: int) -> str:
        if i != spider:
            return f"exact fun e => absurd e {other(i)}"
        texts, bodies = [], []
        for one, two in itertools.product(*ways):
            if not satisfiable(assumed, _own(around.home), one.cond, two.cond):
                continue
            k = made.index((one.link, two.link))
            own = two.at if alone(k) else [*one.at, *two.at]
            joined = f"⟨{', '.join([*a.terms(alt, own), PAIR, 'by gd'])}⟩"
            ends = [f"⟨{held(x.port, a.terms(alt, x.terms))}, {off(x.port)}⟩" for x in (one, two)]
            texts.append(prop(both(one.cond, two.cond), names))
            bodies.append(
                "".join(
                    f"have {e} : {h} {args} {alt.label} = {far(x)} := {_value(h, len(xs))}\n"
                    for e, h, x, xs in (("e1", p, one, ways[0]), ("e2", q, two, ways[1]))
                )
                + "rw [e1, e2]\n"
                + f"exact ⟨⟨{held(pa, alt.binders)}, {held(pb, alt.binders)}, rfl, rfl⟩,\n"
                + f"  ⟨NK.kind_one _, rfl, rfl⟩, {ends[0]}, {ends[1]},\n"
                + f"  {met(one)}, {met(two)},\n"
                + f"  Or.inl {_pick(k, len(made), joined)}⟩"
            )
        return f"intro _\n{PAD}" + _split(texts, bodies)

    def node_back(k: int) -> str:
        here = _pick(nodes[k], len(a.nodes), _proof(c.nodes[k].binders))
        return f"exact ⟨{here}, {other(nodes[k])}, rfl⟩"

    def link(i: int) -> str:
        x, w = a.joins[i], a.links[i]
        side = next((s for s in (0, 1) if i in around.met[s]), None)
        if side is None:
            if (i,) not in made:
                return "exfalso; gom"
            offs = ", ".join(off(a.refs.index(ref)) for ref, _ in w.ends)
            here = _pick(made.index((i,)), len(made), _proof(x.binders))
            return f"exact Or.inl ⟨{offs}, Or.inl {here}⟩"
        e = around.met[side][i]
        terms = a.terms(x, w.ends[e][1])
        here = _pick(spider, len(a.nodes), _proof(terms))
        ends = [f"(by {LAB})", f"(Eq.symm ({_value((p, q)[side], len(ways[side]))}))"]
        pair = _pick(2 * side + e, 4, f"(congrArg₂ Prod.mk {ends[e]} {ends[1 - e]})")
        return f"exact Or.inr ⟨{_label(spider, terms)}, ⟨{here}, rfl⟩, {pair}⟩"

    def link_back(k: int) -> str:
        x, i = c.joins[k], made[k][0]
        if len(made[k]) == 1:
            return f"exact Or.inl (Or.inl {_pick(i, len(a.joins), _proof(x.binders))})"
        side = int(alone(k))
        i = made[k][side]
        w = a.links[i]
        size = len(w.range.vars)
        own = _Alt(w.range, dict(zip(w.range.names, x.binders[:size], strict=True)), "")
        terms = a.terms(own, w.ends[around.met[side][i]][1])
        here = _pick(spider, len(a.nodes), _proof(terms))
        ends = ", ".join(
            f"Eq.symm ({_value(h, len(xs))})" for h, xs in zip((p, q), ways, strict=True)
        )
        return f"exact Or.inr ⟨{_label(spider, terms)}, ⟨{here}, rfl⟩, Or.inl ⟨{ends}⟩⟩"

    def slot(i: int) -> str:
        return f"exact ⟨rfl, {off(a.refs.index(a.items[i].ends[0][0]))}⟩"

    slots = "exact fun _ => Iff.rfl"
    if a.slots:
        rows = "".join(
            f"\n      · exact {_pick(i, len(a.slots), _proof(x.binders))}"
            for i, x in enumerate(a.slots)
        )
        slots = (
            f"intro b\n    constructor\n    · rintro {_cases(c.slots)}{rows}\n"
            f"    · rintro {_cases(a.slots)}{rows}"
        )
    out.decls.append(
        f"theorem {name} {out.binders(params, assumed)} :\n"
        f"    GFam.Bypass {a.call} {c.call} {spider} {pa} {pb} ({f} {args}) ({g} {args})\n"
        f"      ({fn} {args}) ({gn} {args}) ({p} {args}) ({q} {args}) := by\n  constructor\n"
        "  · decide\n"
        + _bullet(a.ports, "x", into)
        + _bullet(c.ports, "x", port_back)
        + _bullet(a.nodes, "n", kept)
        + _bullet(a.nodes, "n", gone)
        + _bullet(c.nodes, "n", node_back)
        + _bullet(a.joins, "k", link)
        + _bullet(c.joins, "k", link_back)
        + f"  · {slots}\n"
        + _bullet(a.slots, "b", slot)
    )
    return name


def straight_lemma(out: FamWriter, a: _Fam, c: _Fam, nodes: Sequence[int]) -> str:
    """``GFam.Straight`` of ``a`` and ``c``, which has a Z spider at each of ``nodes``: its name."""

    def kind(i: int) -> str:
        if i not in nodes:
            return "exact Or.inl rfl"
        x = a.nodes[i]
        own = {ref.direction: k for k, ref in enumerate(a.refs) if int(ref.node_id) == i}
        ends = own[Direction.OUTPUT], own[Direction.INPUT]
        labels = ", ".join(_label(k, x.binders) for k in ends)
        held = ", ".join(
            f"⟨{_pick(k, len(a.ports), _proof(x.binders))}, rfl, rfl, rfl⟩" for k in ends
        )
        rows = []
        for k, ref in enumerate(a.refs):
            node = int(ref.node_id)
            row = f"intro e; cases e; exact Or.{'inl' if k == ends[0] else 'inr'} rfl"
            if node != i:
                apart = f"(show ({node} : ℕ) ≠ {i} by decide)"
                row = f"exact fun e => absurd (congrArg Prod.fst e) {apart}"
            rows.append(f"\n{PAD}· {row}")
        return (
            f"refine Or.inr ⟨_, {labels}, rfl, rfl, {held}, ?_⟩\n"
            f"{PAD}rintro x {_cases(a.ports)}{''.join(rows)}"
        )

    name = out.fresh("s")
    out.decls.append(
        f"theorem {name} {out.binders(a.params, a.family.assumed)} :\n"
        f"    GFam.Straight {a.call} {c.call} := by\n  constructor\n"
        + "  · rfl\n" * 8
        + _bullet(a.nodes, "n", kind)
    )
    return name


__all__ = ["Joints", "as_it_is", "bypass_lemma", "match_lemma", "straight_lemma"]
