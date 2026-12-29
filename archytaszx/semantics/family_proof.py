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

"""Search for kernel proofs of equations between diagrams with general boxes, for every value of
the counts.

An equation is made tidy, then settled when the copies of one side are the copies of the other
under other names, or split: by a condition without indices, into parts no link joins,
into its copies once the links both sides share are cut, or by induction on a count, what a
removal leaves being the next equation. Without an index left it goes to
:func:`~archytaszx.semantics.decide.decide_equal`.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import BangBoxDomainError
from archytaszx.diagram.family_fuse import Joint, fuse, one_spider
from archytaszx.diagram.family_glue import Context, at_terms, glue
from archytaszx.diagram.family_match import find_match, find_spiders, mirrors
from archytaszx.diagram.family_moves import (
    Embedding,
    LostLink,
    MoveError,
    NeedsSlot,
    aligned,
    blocks_of,
    tidy,
)
from archytaszx.diagram.family_parts import (
    Places,
    names_in,
    plain_pair,
    straightened,
    with_wires,
    without_ends,
    without_identities,
)
from archytaszx.diagram.family_split import (
    find_linked,
    hub_links,
    renaming,
    same_places,
    split,
    split_conditions,
    split_places,
    unit_pockets,
)
from archytaszx.diagram.family_steps import Pocket, Step, around, ends_of, pocket, shifts
from archytaszx.diagram.general import Family
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, NodeId, PortRef
from archytaszx.diagram.links import LinkError, Range, Wires, member
from archytaszx.diagram.mixed import is_pure
from archytaszx.diagram.ranges import (
    Cond,
    Lin,
    RangeError,
    Term,
    Word,
    at_most,
    both,
    conjuncts,
    equal,
    hidden,
    names_of,
    negated,
    num,
    subst_cond,
    subst_term,
    var,
)
from archytaszx.semantics import kernel
from archytaszx.semantics.box_scalars import ScalarMatchError, match_scalars

DEPTH = 10
"""The most equations one inside the other."""

MATCHING = True
"""Whether :func:`default_ways` has a search with ``match`` and ``recursion``."""

BASES = 8
"""The largest base value of a recursion, plus one."""

NESTED = 2
"""The most recursions one inside the other."""

APART = (W_NODE, X_SPIDER)
"""The generators that an identity spider keeps from fusing."""

GOALS = 120
"""The most equations of one search."""


def plain_proof(a: Diagram, b: Diagram) -> kernel.Theorem | None:
    """The answer of ``decide_equal`` when it is a theorem for all values."""
    from archytaszx.semantics.decide import decide_equal

    proof = decide_equal(a, b).proof
    if isinstance(proof, kernel.Theorem) and not proof.domain and not proof.assumptions:
        return proof
    return None


GATHER = ("gather",)
"""The search that fuses into the spiders of the boundary (:meth:`_Search.gathered`)."""


def default_ways() -> tuple[tuple[str, ...], ...]:
    """What the searches try on an equation with indices, one search after the other."""
    if MATCHING:
        return (("copies", "induction"), ("match", "copies", "induction", "recursion"), GATHER)
    return (("copies", "induction"),)


@dataclass
class _Search:
    """One search: ``ways`` lists what is tried on an equation with indices, ``match`` first,
    the others in order."""

    ways: Sequence[str] = ("copies", "induction")
    left: int = GOALS
    stopped: str = ""
    notes: list[str] = field(default_factory=list)
    nested: int = NESTED
    first: str | None = None

    def solve(self, a: Diagram, b: Diagram, depth: int = 0) -> kernel.Theorem | None:
        """A theorem ``a = b``, or None."""
        self.left -= 1
        if depth > DEPTH or self.left < 0:
            self.stopped = f"{GOALS} equations" if self.left < 0 else f"depth {DEPTH}"
            return None
        if a.family is None or b.family is None:
            if "match" not in self.ways or a.family is b.family:
                return self.plain(a, b)
            try:
                found = self.solve(*kernel.as_families(a, b), depth + 1)
                return None if found is None else kernel.as_family(found, a, b)
            except kernel.KernelError as exc:
                self.notes.append(str(exc))
                return None
        for attempt in (kernel.relabel, kernel.no_values):
            try:
                return attempt(a, b)
            except (kernel.KernelError, MoveError, RangeError, LinkError):
                pass
        try:
            x = tidy(a)
            try:
                y = tidy(aligned(a, b))
            except MoveError:
                y = tidy(aligned(x, tidy(b)))
            found = self.solve_tidy(x, y, depth)
            return None if found is None else kernel.tidied(found, a, b)
        except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
            self.notes.append(str(exc))
            return None

    def plain(self, a: Diagram, b: Diagram) -> kernel.Theorem | None:
        """:func:`plain_proof` of an equation without general boxes."""
        if a.family is not None or b.family is not None:
            return None
        proof = plain_proof(a, b)
        if proof is None:
            self.notes.append("an equation without general boxes is left without a proof")
        return proof

    def solve_tidy(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        try:
            return kernel.relabel(a, b)
        except kernel.KernelError:
            pass
        assert a.family is not None and b.family is not None
        if "gather" in self.ways:
            return self.gathered(a, b, depth)
        if "match" in self.ways:
            found = self.matched(a, b)
            if found is not None:
                return found
        groups = _joinable(a, b)
        if groups:
            x, y = kernel.joined_items(a, b, groups)
            found = self.solve(x, y, depth)
            if found is not None:
                return kernel.join_items(found, a, b, groups)
        turned = _bends(a), _bends(b)
        if "match" in self.ways and any(turned):
            found = self.solve(*kernel.straight_sides(a, b, *turned), depth)
            return None if found is None else kernel.straight(found, a, b, *turned)
        cond = _open_condition(a.family) or _open_condition(b.family)
        if cond is not None and "recursion" in self.ways:
            found = self.recursion(a, b, depth)
            if found is not None:
                return found
        if cond is not None:
            one, two = kernel.two_cases(a, b, cond)
            first = self.solve(*one, depth + 1)
            second = None if first is None else self.solve(*two, depth + 1)
            if first is None or second is None:
                return None
            return kernel.cases(first, second, a, b, cond)
        if not a.family.boxes and not b.family.boxes:
            found = self.plain(*plain_pair(a, b))
            return None if found is None else kernel.without_boxes(found, a, b)
        if "match" in self.ways:
            found = self.shorter(a, b, depth) or self.fused(a, b, depth)
            if found is not None:
                return found
        tries = {"copies": self.copies, "induction": self.induction, "recursion": self.recursion}
        for way in (w for w in self.ways if w != "match"):
            found = tries[way](a, b, depth)
            if found is not None:
                return found
        return None

    def shorter(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """The equation without the identity spiders that W nodes and X spiders meet."""
        nodes = _between(a), _between(b)
        if not any(nodes):
            return self.ended(a, b, depth)
        rest = self.solve(*kernel.bare(a, b, *nodes), depth)
        return None if rest is None else kernel.identities(rest, a, b, *nodes)

    def ended(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """The equation without the identity spiders between a boundary item and a W node or X
        spider."""
        ends = _at_ends(a), _at_ends(b)
        if not any(ends):
            return None
        short = [
            without_ends(d, [i for i, _ in found]) for d, found in zip((a, b), ends, strict=True)
        ]
        rest = self.solve(short[0], aligned(*short), depth)
        if rest is None:
            return None
        sides = []
        for d, less, found in zip((a, b), (rest.lhs, rest.rhs), ends, strict=True):
            items = tuple(k for _, k in found)
            same = kernel.relabel(*kernel.wired(d, less, (), items)) if items else kernel.refl(d)
            sides.append(kernel.wires(same, d, less, (), items) if items else same)
        return kernel.trans(kernel.trans(sides[0], rest), kernel.symm(sides[1]))

    def fused(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """The equation with every link between two spiders of one colour or two W nodes fused that
        can be."""
        steps: tuple[list[Joint], list[Joint]] = ([], [])
        for d, done in zip((a, b), steps, strict=True):
            while (found := _fusion(d)) is not None:
                at, d = found
                done.append(at)
        if not any(steps):
            return None
        rest = self.solve(*kernel.fused_sides(a, b, *steps), depth + 1)
        return None if rest is None else kernel.fused(rest, a, b, *steps)

    def gathered(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """The equation with a Z spider on each boundary item, every Z spider linked to one
        fused into it and every X spider with one leg on a Fourier box turned into a Z."""
        assert a.family is not None and b.family is not None
        items = [range(len(blocks_of(d))) for d in (a, b)]
        if not items[0] or len(items[0]) != len(items[1]):
            return None
        x, y = kernel.wired(a, b, *items)
        found = self.gather(x, y, depth)
        return None if found is None else kernel.wires(found, a, b, *items)

    def gather(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """:meth:`gathered` once the boundary items have their spiders: fusions, then turns of
        whole spiders, then splits at the spiders of the boundary, then one split at a unit, then
        all of them, until the two sides match."""
        if depth > DEPTH:
            return None
        sides = self.in_order(a), self.in_order(b)
        for ways in ((), ("turn",), ("turn", "hubs")):
            done = []
            for side in sides:
                found, cond = self.gather_side(side, ways)
                if cond is not None:
                    return self.gather_cases(a, b, cond, depth)
                done.append(found)
            sides = done[0], done[1]
            same = self.meet(*sides)
            if same is not None:
                return same
        ways = ("turn", "hubs")
        for k in (0, 1):
            for node, cond in split_conditions(sides[k].rhs, True):
                if node is None:
                    return self.gather_cases(a, b, cond, depth)
                step = kernel.trans(sides[k], self.split_at(sides[k].rhs, node, cond))
                found, more = self.gather_side(step, ways)
                if more is None:
                    same = self.meet(*((found, sides[1]) if k == 0 else (sides[0], found)))
                    if same is not None:
                        return same
        done = []
        for side in sides:
            found, cond = self.gather_side(side, (*ways, "units"))
            if cond is not None:
                return self.gather_cases(a, b, cond, depth)
            done.append(found)
        return self.meet(*done)

    def meet(self, one: kernel.Theorem, two: kernel.Theorem) -> kernel.Theorem | None:
        """The left sides of two theorems equal when their right sides match from the boundary on,
        or node by node in order."""
        x, y = one.rhs, two.rhs
        for find in (find_linked, lambda u, _: renaming(u, same_places(u))):
            try:
                u, v = tidy(x), tidy(aligned(x, y))
                maps = find(u, v)
                if maps is None:
                    continue
                same = kernel.tidied(kernel.renamed_copies(u, v, *maps), x, y)
            except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
                self.notes.append(str(exc))
                continue
            return kernel.trans(kernel.trans(one, same), kernel.symm(two))
        return None

    def split_at(self, d: Diagram, node: int, cond: Cond) -> kernel.Theorem:
        """The copies of ``node`` with ``cond`` and those without it as two nodes."""
        maps = renaming(d, split_places(d, node, cond))
        return kernel.renamed_copies(d, split(d, node, cond), *maps)

    def in_order(self, d: Diagram) -> kernel.Theorem:
        """``d`` with its boundary items last."""
        return kernel.renamed_copies(d, aligned(d, d), *renaming(d, same_places(d)))

    def gather_cases(self, a: Diagram, b: Diagram, cond: Cond, depth: int) -> kernel.Theorem | None:
        """:meth:`gather` where ``cond`` holds, and where it does not."""
        found = []
        for x, y in kernel.two_cases(a, b, cond):
            u = tidy(x)
            part = self.gather(u, tidy(aligned(x, y)), depth + 1)
            if part is None:
                return None
            found.append(kernel.tidied(part, x, y))
        return kernel.cases(found[0], found[1], a, b, cond)

    def gather_side(
        self, done: kernel.Theorem, ways: Sequence[str]
    ) -> tuple[kernel.Theorem, Cond | None]:
        """One side gathered by ``ways``, or the condition on the counts that is open on the
        way."""
        while True:
            done = self.gather_hubs(done)
            step = self.gather_step(done.rhs, ways)
            if step is None:
                return done, None
            if not isinstance(step, kernel.Theorem):
                return done, step
            done = kernel.trans(done, step)

    def gather_hubs(self, done: kernel.Theorem) -> kernel.Theorem:
        """Every Z spider linked to one with a boundary item fused into it where it can be."""
        d = x = done.rhs
        joints: list[Joint] = []
        going = True
        while going:
            going = False
            assert x.family is not None
            for k, far in hub_links(x.family):
                try:
                    x = fuse(x, ((k, far),))
                except (MoveError, RangeError, LinkError, BangBoxDomainError):
                    continue
                joints.append(((k, far),))
                going = True
                break
        if not joints:
            return done
        x = aligned(x, x)
        u, v = kernel.fused_sides(d, x, joints, ())
        same = kernel.renamed_copies(u, v, *renaming(u, same_places(u)))
        return kernel.trans(done, kernel.fused(same, d, x, joints, ()))

    def gather_step(self, d: Diagram, ways: Sequence[str]) -> kernel.Theorem | Cond | None:
        """One turn, or one split or condition on the counts."""
        for inner in unit_pockets(d) if "turn" in ways else ():
            search = _Search(("copies",))
            small = search.solve(inner.inside, aligned(inner.inside, inner.simple))
            if small is None:
                continue
            sides = [glue(inner.context, x) for x in (small.lhs, small.rhs)]
            first = kernel.renamed_copies(d, sides[0], *renaming(d, inner.places))
            return kernel.trans(first, kernel.within(small, inner.context, *sides))
        for way in ("hubs", "units"):
            for node, cond in split_conditions(d, way == "units") if way in ways else ():
                return cond if node is None else self.split_at(d, node, cond)
        return None

    def matched(self, a: Diagram, b: Diagram) -> kernel.Theorem | None:
        """The copies of one side as copies of the other, as they are or without the identity
        spiders between links."""
        try:
            legs = find_spiders(a, b)
            if legs is not None:
                return kernel.renamed_copies(a, b, *legs)
        except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
            self.notes.append(str(exc))
        spiders = _identities(a), _identities(b)
        for nodes in (((), ()), spiders) if any(spiders) else (((), ()),):
            try:
                x, y = kernel.bare(a, b, *nodes) if any(nodes) else (a, b)
                u, v = (tidy(x), tidy(aligned(x, y))) if any(nodes) else (a, b)
                pieces = find_match(u, v) or (find_spiders(u, v) if any(nodes) else None)
                if pieces is None:
                    continue
                found = kernel.renamed_copies(u, v, *pieces)
                if any(nodes):
                    found = kernel.identities(kernel.tidied(found, x, y), a, b, *nodes)
                return found
            except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
                self.notes.append(str(exc))
        for ways in mirrors(a, b):
            try:
                return kernel.renamed_copies(a, b, *ways)
            except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
                self.notes.append(str(exc))
        return None

    # -- copies --------------------------------------------------------------------------------

    def copies(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """Parts, else the copies, else the same with every shared link cut, or with an identity
        spider where only one side has a link."""
        found = self.product(a, b, depth)
        if found is not None:
            return found
        cuts_a, cuts_b = _shared_links(a, b)
        if cuts_a:
            x, y = kernel.opened(a, b, cuts_a, cuts_b)
            found = self.product(x, y, depth)
            if found is not None:
                return kernel.cut(found, a, b, cuts_a, cuts_b)
        items = _wire_items(a, b)
        if not any(items):
            return None
        if depth >= DEPTH:
            self.stopped = f"depth {DEPTH}"
            return None
        x, y = kernel.wired(a, b, *items)
        found = self.copies(x, y, depth + 1)
        return None if found is None else kernel.wires(found, a, b, *items)

    def product(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """By parts, or by the copies of one part."""
        split = _parts(a, b)
        if split is not None:
            one, two = kernel.split_parts(a, b, *split)
            first = self.solve(*one, depth + 1)
            second = None if first is None else self.solve(*two, depth + 1)
            if first is None or second is None:
                return None
            return kernel.parts(first, second, a, b, *split)
        for index, places in _copy_places(a, aligned(a, b)):
            taken = names_in(a) | names_in(b)
            fresh = [hidden("copy", k) for k in range(len(index.vars) + len(taken))]
            names = tuple([n for n in fresh if n not in taken][: len(index.vars)])
            try:
                x, y = kernel.copy_pair(a, b, index, places, names)
            except kernel.KernelError as exc:
                self.notes.append(str(exc))
                continue
            found = self.solve(x, y, depth + 1)
            if found is not None:
                return kernel.each_copy(found, a, b, index, places, names)
        return None

    # -- induction -----------------------------------------------------------------------------

    def induction(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """By a removal on one of the counts."""
        f = a.family
        assert f is not None and b.family is not None
        b = aligned(a, b)
        if self.first is not None:
            return None
        for count, step in itertools.product((n for n in f.counts if n in f.open), (1, 2)):
            found = self.induct(a, b, count, step, depth)
            if found is not None:
                return found
        return None

    def induct(
        self, a: Diagram, b: Diagram, count: str, step: int, depth: int
    ) -> kernel.Theorem | None:
        """By a removal at ``count + step`` from 1 or 0; a closing link both sides have is cut."""
        maps = []
        lost: list[int | None] = []
        for d in (a, b):
            found, at = _embedding(d, count, step)
            maps.append(found)
            lost.append(at)
        if maps[0] is None or maps[1] is None:
            pair = _pair_with(a, b, lost)
            if pair is None:
                return None
            x, y = kernel.opened(a, b, *pair)
            if depth >= DEPTH:
                self.stopped = f"depth {DEPTH}"
                return None
            opened = self.induct(x, y, count, step, depth + 1)
            return None if opened is None else kernel.cut(opened, a, b, *pair)
        pair_of = maps[0], maps[1]
        for least in (1, 0):
            proof = self.removed(a, b, count, step, least, pair_of, depth)
            if proof is not None:
                return proof
        return None

    def removed(
        self,
        a: Diagram,
        b: Diagram,
        count: str,
        step: int,
        least: int,
        maps: tuple[Embedding, Embedding],
        depth: int,
    ) -> kernel.Theorem | None:
        """The removal by ``maps`` at ``count + step`` from ``least`` on."""
        assert a.family is not None
        try:
            rests = kernel.removal_rests(a, b, count, step, least, maps)
        except kernel.KernelError as exc:
            self.notes.append(str(exc))
            return None
        bases = []
        for k in range(least + step):
            if not a.family.may(Cond("eq", term=var(count) - k)):
                continue
            base = self.solve(a.substitute({count: k}), b.substitute({count: k}), depth + 1)
            if base is None:
                return None
            bases.append(base)
        rest = self.solve(*rests, depth + 1)
        if rest is None:
            return None
        return kernel.removal(a, b, count, step, least, maps, bases, rest)

    # -- recursion -----------------------------------------------------------------------------

    def recursion(self, a: Diagram, b: Diagram, depth: int) -> kernel.Theorem | None:
        """By what a copy of one side at a smaller count leaves of it, the other side put in
        its place."""
        f = a.family
        assert f is not None
        b = aligned(a, b)
        most, first = self.nested, self.first
        for self.nested in range(most):
            for steps in _steps([n for n in f.counts if n in f.open]):
                if first is not None and first not in steps:
                    continue
                self.first = None
                for x, y in ((a, b), (b, a)):
                    found = self.recurse(x, y, steps, depth)
                    if found is not None:
                        self.nested = most
                        return found if x is a else kernel.symm(found)
                self.first = first
        self.nested = most
        return None

    def recurse(
        self, a: Diagram, b: Diagram, steps: Mapping[str, int], depth: int
    ) -> kernel.Theorem | None:
        """:meth:`recursion` with the counts ``steps`` larger, the context from ``a``."""
        for step in _outer_steps(a, steps):
            self.left -= 1
            if self.left < 0:
                return None
            try:
                one, two = kernel.step_sides(a, b, steps, step.context)
                proof = _in_context(*one, step)
            except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
                self.notes.append(str(exc))
                continue
            rest = self.solve(*two, depth + 1)
            if rest is not None:
                return self.based(a, b, steps, (step.context, proof, rest), depth)
        for inner in _pockets(a, steps):
            self.left -= 1
            if self.left < 0:
                return None
            try:
                one, two = kernel.step_sides(a, b, steps, inner.outer)
                x, y = kernel.wired(*two, (), range(len(blocks_of(a))))
                rest = self.solve(x, y, depth + 1)
                if rest is None:
                    continue
                rest = kernel.wires(rest, *two, (), range(len(blocks_of(a))))
                small = self.solve(inner.inside, aligned(inner.inside, inner.simple), depth + 1)
                if small is None:
                    continue
                proof = _with_pocket(*one, inner, small)
            except (kernel.KernelError, MoveError, RangeError, LinkError) as exc:
                self.notes.append(str(exc))
                continue
            return self.based(a, b, steps, (inner.outer, proof, rest), depth)
        return None

    def based(
        self,
        a: Diagram,
        b: Diagram,
        steps: Mapping[str, int],
        found: tuple[Context, kernel.Theorem, kernel.Theorem],
        depth: int,
    ) -> kernel.Theorem | None:
        """The recursion with this step, once the values outside it are proved."""
        f = a.family
        assert f is not None
        before = subst_cond(f.assumed, {n: var(n) - by for n, by in steps.items()})
        outside = negated(before)
        for count in steps:
            if not f.may(outside, at_most(num(BASES), var(count))):
                break
        else:
            return None
        bases = []
        for k in range(BASES):
            if not f.may(equal(var(count), num(k)), outside):
                continue
            at = {count: k}
            base = self.solve(a.substitute(at), b.substitute(at), depth + 1)
            if base is None:
                return None
            bases.append((at, base))
        context, first, second = found
        return kernel.recursion(a, b, steps, context, bases, first, second)


def _steps(counts: Sequence[str]) -> Iterator[dict[str, int]]:
    """The counts that get larger in one step: one by 1, two by 1, one by 2."""
    for size, by in ((1, 1), (2, 1), (1, 2)):
        for some in itertools.combinations(counts, size):
            yield dict.fromkeys(some, by)


def _pockets(a: Diagram, steps: Mapping[str, int]) -> Iterator[Pocket]:
    """What ``a`` with the counts ``steps`` larger has inside ``a`` in the place of one node,
    when that is a diagram without indices."""
    f = a.family
    assert f is not None
    big, small = _at_both(a, steps)
    for maps in shifts(f, max(steps.values())):
        for seed in (i for i, home in enumerate(f.homes) if home is None):
            try:
                found = pocket(big, small, maps, seed)
                inside = tidy(found.inside).family
            except (MoveError, RangeError, LinkError, BangBoxDomainError):
                continue
            if not inside.boxes and len(inside.nodes) > 1:
                yield found


def _at_both(a: Diagram, steps: Mapping[str, int]) -> tuple[Diagram, Diagram]:
    """``a`` with the counts ``steps`` larger, an identity spider on every boundary item, and
    ``a``, where the conditions hold at both."""
    assert a.family is not None
    put: dict[str, Term] = {n: var(n) + by for n, by in steps.items()}
    stated = conjuncts(both(subst_cond(a.family.assumed, put), a.family.assumed))
    big = at_terms(a, put, stated)
    return with_wires(big, range(len(blocks_of(big)))), at_terms(a, {}, stated)


def _with_pocket(a: Diagram, b: Diagram, inner: Pocket, small: kernel.Theorem) -> kernel.Theorem:
    """``a`` at the larger count is ``b``, ``a`` at the smaller one between identity spiders."""
    items = range(len(blocks_of(a)))
    x, y = kernel.wired(a, b, items, ())
    sides = [glue(inner.context, d) for d in (small.lhs, small.rhs)]
    first = kernel.renamed_copies(x, sides[0], *inner.first)
    middle = kernel.within(small, inner.context, *sides)
    last = kernel.renamed_copies(sides[1], y, *inner.second)
    return kernel.wires(kernel.trans(kernel.trans(first, middle), last), a, b, items, ())


def _outer_steps(a: Diagram, steps: Mapping[str, int]) -> Iterator[Step]:
    """What ``a`` with the counts ``steps`` larger has around ``a``."""
    f = a.family
    assert f is not None
    big, small = _at_both(a, steps)
    spiders, more = ends_of(a), ends_of(a, ranged=True)
    for maps in shifts(f, max(steps.values())):
        for ends in dict.fromkeys((spiders, (), more)):
            try:
                yield around(big, small, maps, ends)
            except (MoveError, RangeError, LinkError, BangBoxDomainError):
                continue


def _in_context(a: Diagram, b: Diagram, step: Step) -> kernel.Theorem:
    """``a`` at the larger count is ``b``, ``a`` at the smaller one in the context of ``step``."""
    items = range(len(blocks_of(a)))
    x, y = kernel.wired(a, b, items, ())
    u, v = kernel.bare(x, y, (), step.spiders)
    found = kernel.renamed_copies(u, v, step.there, step.back, step.legs)
    return kernel.wires(kernel.identities(found, x, y, (), step.spiders), a, b, items, ())


def _fusion(d: Diagram) -> tuple[Joint, Diagram] | None:
    """The first links that fuse, into the spider with fewer indices, and the diagram after."""
    f = d.family
    assert f is not None
    groups: dict[tuple[PortRef, NodeId], list[tuple[int, int]]] = {}
    for i, w in enumerate(f.wires):
        if w.kind == "link":
            for far in (1, 0):
                key = w.ends[far][0], w.ends[1 - far][0].node_id
                groups.setdefault(key, []).append((i, far))
    for (port, near), joint in groups.items():
        sizes = [len(f.range_of(f.homes[int(i)]).vars) for i in (near, port.node_id)]
        if sizes[0] > sizes[1]:
            continue
        try:
            return tuple(joint), fuse(d, joint)
        except (MoveError, RangeError, LinkError, BangBoxDomainError):
            continue
    return None


def _through_spider(a: Diagram, b: Diagram, ways: Sequence[str]) -> kernel.Theorem | None:
    """``a = b`` by the one spider that each of them is, when neither is written as one."""
    if a.family is None or b.family is None or any(map(_written_as_spider, (a, b))):
        return None
    middle = one_spider(a)
    if middle is None:
        return None
    first = _Search(ways).solve(a, middle)
    second = None if first is None else _Search(ways).solve(middle, b)
    if first is None or second is None:
        return None
    try:
        return kernel.trans(first, second)
    except kernel.KernelError:
        return None


def _written_as_spider(d: Diagram) -> bool:
    """Whether at most one node, in no box, is left besides identity spiders, or some node has a
    phase."""
    try:
        f = tidy(d).family
    except (MoveError, RangeError, LinkError):
        return True
    assert f is not None
    if any(n.phase is not None for _, n in f.nodes):
        return True
    ranged = {int(p.node_id) for p, _ in f.legs}
    rest = [
        i
        for i, (_, n) in enumerate(f.nodes)
        if i in ranged or (len(n.inputs), len(n.outputs)) != (1, 1)
    ]
    return not rest or (len(rest) == 1 and f.homes[rest[0]] is None)


def _joinable(a: Diagram, b: Diagram) -> list[tuple[int, ...]]:
    """Groups of boundary items without indices that meet one port on both sides."""
    found: dict[tuple[PortRef, PortRef], list[int]] = {}
    for k, (x, y) in enumerate(zip(blocks_of(a), blocks_of(aligned(a, b)), strict=True)):
        if not x.range.vars and not x.ends[0][1] and not y.ends[0][1]:
            found.setdefault((x.ends[0][0], y.ends[0][0]), []).append(k)
    out = [tuple(ks) for ks in found.values() if len(ks) > 1]
    good = []
    for group in out:
        try:
            kernel.joined_items(a, b, [group])
        except kernel.KernelError:
            continue
        good.append(group)
    return good


def _at_ends(d: Diagram) -> list[tuple[int, int]]:
    """The identity spiders without indices between a boundary item and a W node or
    X spider, with the item."""
    f = d.family
    assert f is not None
    out: list[tuple[int, int]] = []
    for k, item in enumerate(blocks_of(d)):
        i = int(item.ends[0][0].node_id)
        ends = [[int(p.node_id) for p, _ in w.ends] for w in f.wires if w.kind == "link"]
        far = {j for pair in ends if i in pair for j in pair if j != i}
        if len(far) != 1 or f.nodes[far.pop()][1].generator_type not in APART:
            continue
        try:
            without_ends(d, [*(n for n, _ in out), i])
        except (MoveError, RangeError, LinkError, BangBoxDomainError):
            continue
        out.append((i, k))
    return out


def _between(d: Diagram) -> tuple[int, ...]:
    """The spiders of :func:`_identities` that links join to W nodes and X spiders only."""
    f = d.family
    assert f is not None
    out: list[int] = []
    for i in _identities(d):
        ends = [[int(p.node_id) for p, _ in w.ends] for w in f.wires if w.kind == "link"]
        far = {j for pair in ends if i in pair for j in pair if j != i}
        if far and all(f.nodes[j][1].generator_type in APART for j in far):
            try:
                without_identities(d, (*out, i))
            except (MoveError, RangeError, LinkError, BangBoxDomainError):
                continue
            out.append(i)
    return tuple(out)


def _bends(d: Diagram) -> tuple[int, ...]:
    """The X spiders in boxes that are wires."""
    f = d.family
    assert f is not None
    out = []
    for i, (_, n) in enumerate(f.nodes):
        if n.generator_type is X_SPIDER and f.homes[i] is not None:
            try:
                straightened(d, (i,))
            except (MoveError, RangeError, LinkError, BangBoxDomainError):
                continue
            out.append(i)
    return tuple(out)


def _identities(d: Diagram) -> tuple[int, ...]:
    """The phaseless Z spiders of one input and one output that only links meet."""
    f = d.family
    assert f is not None
    bound = {int(p.node_id) for w in f.wires if w.kind != "link" for p, _ in w.ends}
    legs = {int(p.node_id) for p, _ in f.legs}
    return tuple(
        i
        for i, (_, n) in enumerate(f.nodes)
        if n.generator_type is Z_SPIDER
        and n.phase is None
        and (len(n.inputs), len(n.outputs)) == (1, 1)
        and i not in bound | legs
    )


def _open_condition(f: Family) -> Cond | None:
    """A condition on counts alone inside a guard, or None."""
    guards = [(w.range, w.range.guard) for w in f.wires]
    guards += [(b.range, b.range.guard) for b in f.boxes]
    for rng, guard in guards:
        for cond in _conditions(guard):
            names = names_of(cond)
            alone = bool(names) and not names & set(rng.names)
            if alone and f.may(cond) and f.may(negated(cond)):
                return cond
    return None


def _conditions(cond: Cond) -> Iterator[Cond]:
    if cond.kind in ("and", "or"):
        for part in cond.parts:
            yield from _conditions(part)
    else:
        yield cond


def _wire_items(a: Diagram, b: Diagram) -> tuple[list[int], list[int]]:
    """Per side the boundary items at a port that a link of the other side meets under the same
    name, the other side having another port in that place."""
    assert a.family is not None and b.family is not None
    out: tuple[list[int], list[int]] = ([], [])
    named = []
    for d in (a.family, b.family):
        linked = {d.port_names[p] for w in d.wires if w.kind == "link" for p, _ in w.ends}
        named.append(linked)
    for k, (x, y) in enumerate(zip(blocks_of(a), blocks_of(b), strict=True)):
        p, q = a.family.port_names[x.ends[0][0]], b.family.port_names[y.ends[0][0]]
        if p != q and p in named[1]:
            out[0].append(k)
        elif p != q and q in named[0]:
            out[1].append(k)
    return out


# -- links both sides have ---------------------------------------------------------------------


def _links(d: Diagram) -> list[int]:
    assert d.family is not None
    return [i for i, w in enumerate(d.family.wires) if w.kind == "link"]


def _cut_pair(a: Diagram, b: Diagram, i: int, j: int) -> bool | None:
    """Whether the ends of link ``j`` of ``b`` are turned against link ``i`` of ``a``, None when
    the two do not have the same ends open."""
    for turned in (False, True):
        try:
            kernel.opened(a, b, [(i, False)], [(j, turned)])
        except (kernel.KernelError, RangeError):
            continue
        return turned
    return None


def _nearness(a: Diagram, b: Diagram, i: int, j: int) -> int:
    """How many ends of the two links have the same terms at a port of the same name."""
    assert a.family is not None and b.family is not None
    x, y = a.family.wires[i], b.family.wires[j]
    if [isinstance(v, Word) for v in x.range.vars] != [isinstance(v, Word) for v in y.range.vars]:
        return 0
    names = dict(zip(y.range.names, x.range.vars, strict=False))
    ends = {(b.family.port_names[p], tuple(subst_term(t, names) for t in ts)) for p, ts in y.ends}
    return sum((a.family.port_names[p], ts) in ends for p, ts in x.ends)


def _shared_links(a: Diagram, b: Diagram) -> tuple[list[tuple[int, bool]], list[tuple[int, bool]]]:
    """Pairs of links to cut on both sides, each link once, the most alike first."""
    pairs = [(-_nearness(a, b, i, j), i, j) for i in _links(a) for j in _links(b)]
    cuts_a: list[tuple[int, bool]] = []
    cuts_b: list[tuple[int, bool]] = []
    for near, i, j in sorted(pairs):
        if not near or any(i == k for k, _ in cuts_a) or any(j == k for k, _ in cuts_b):
            continue
        turned = _cut_pair(a, b, i, j)
        if turned is not None:
            cuts_a.append((i, False))
            cuts_b.append((j, turned))
    return cuts_a, cuts_b


def _pair_with(
    a: Diagram, b: Diagram, lost: Sequence[int | None]
) -> tuple[list[tuple[int, bool]], list[tuple[int, bool]]] | None:
    """The link of one side that no embedding keeps, with one of the other side."""
    if lost[0] is not None:
        pairs = [(lost[0], j) for j in _links(b)]
    elif lost[1] is not None:
        pairs = [(i, lost[1]) for i in _links(a)]
    else:
        return None
    for i, j in sorted(pairs, key=lambda p: -_nearness(a, b, *p)):
        turned = _cut_pair(a, b, i, j)
        if turned is not None:
            return [(i, False)], [(j, turned)]
    return None


# -- parts and copies --------------------------------------------------------------------------


def _parts(a: Diagram, b: Diagram) -> tuple[frozenset[int], frozenset[int]] | None:
    """The nodes of both sides joined, by links or by boundary items in the same place, to the
    first node of ``a``, unless these are all."""
    assert a.family is not None and b.family is not None
    up: dict[object, object] = {}

    def root(x: object) -> object:
        while up.setdefault(x, x) != x:
            x = up[x]
        return x

    for side, d in enumerate((a, b)):
        assert d.family is not None
        for i in range(len(d.family.nodes)):
            root((side, i))
        for w in d.family.wires:
            if w.kind == "link":
                (p, _), (q, _) = w.ends
                up[root((side, int(p.node_id)))] = root((side, int(q.node_id)))
        for k, item in enumerate(blocks_of(d)):
            up[root((side, int(item.ends[0][0].node_id)))] = root(("item", k))
    if not a.family.nodes:
        return None
    first = root((0, 0))
    mine = [
        frozenset(i for i in range(len(d.family.nodes)) if root((side, i)) == first)  # type: ignore[union-attr]
        for side, d in enumerate((a, b))
    ]
    if len(mine[0]) == len(a.family.nodes) and len(mine[1]) == len(b.family.nodes):
        return None
    return mine[0], mine[1]


def _spread(f: Family, places: dict[int, tuple[Term, ...]]) -> None:
    """Adds the place of each home box that a link joins to one with a place, links that meet
    every copy first."""
    links = [w for w in f.wires if w.kind == "link"]
    for whole in (True, False):
        for w in links * len(f.boxes):
            for e in (0, 1):
                here = f.homes[int(w.ends[e][0].node_id)]
                there = f.homes[int(w.ends[1 - e][0].node_id)]
                if here in places and there is not None and there not in places:
                    found = _through(f, w, 1 - e, _place(f, places, w.ends[e]), whole)
                    if found is not None:
                        places[there] = found


def _place(f: Family, places: Places, end: tuple[PortRef, tuple[Term, ...]]) -> tuple[Term, ...]:
    """The place of the node at an end of a wire, over the names of the wire."""
    home = f.homes[int(end[0].node_id)]
    assert home is not None
    rng = f.boxes[home].range
    at = rng.bind(end[1][: len(rng.vars)])
    return tuple(subst_term(t, at) for t in places[home])


def _through(
    f: Family, w: Wires[PortRef], end: int, at: Sequence[Term], whole: bool
) -> tuple[Term, ...] | None:
    """The place ``at``, over the names of ``w``, over the indices of the node at ``end``; with
    ``whole`` only when ``w`` meets every copy of the port."""
    port = w.ends[end][0]
    home = f.homes[int(port.node_id)]
    assert home is not None
    rng = f.ports[port]
    try:
        cond, found = member(w, end, rng.vars)
        if whole and f.may(rng.at(rng.vars), negated(cond)):
            return None
        out = tuple(subst_term(t, found) for t in at)
    except (LinkError, RangeError):
        return None
    names = frozenset[str]().union(*map(names_of, out)) if out else frozenset[str]()
    extra = set(f.ports[port].names) - set(f.boxes[home].range.names)
    return None if names & extra else out


def _copy_places(a: Diagram, b: Diagram) -> Iterator[tuple[Range, tuple[Places, Places]]]:
    """Candidates: the indices of one box of ``a``, and the place of every node of both sides."""
    f, g = a.family, b.family
    assert f is not None and g is not None
    if None in f.homes or None in g.homes:
        return
    homes = sorted({h for h in f.homes if h is not None}, key=lambda h: -len(f.boxes[h].range.vars))
    items = list(zip(blocks_of(a), blocks_of(b), strict=True))
    for start in homes:
        rng = f.boxes[start].range
        mine: dict[int, tuple[Term, ...]] = {start: tuple(_bare(v) for v in rng.vars)}
        _spread(f, mine)
        if mine.keys() != set(f.homes):
            continue
        other: dict[int, tuple[Term, ...]] = {}
        while (found := _best_place(f, g, mine, other, items)) is not None:
            other[found[0]] = found[1]
            _spread(g, other)
        if other.keys() == set(g.homes):
            yield rng, (mine, other)


def _best_place(
    f: Family,
    g: Family,
    mine: Places,
    other: Places,
    items: Sequence[tuple[Wires[PortRef], Wires[PortRef]]],
) -> tuple[int, tuple[Term, ...]] | None:
    """A home box of ``g`` without a place and its place read off a boundary item: one that
    meets every copy first, then the one that reads the most indices bare."""
    found = []
    for whole, (x, y) in itertools.product((True, False), items):
        home = g.homes[int(y.ends[0][0].node_id)]
        assert home is not None
        if home in other:
            continue
        at = _through(g, y, 0, _place(f, mine, x.ends[0]), whole)
        if at is not None:
            bare = {t.name for t in at if not (isinstance(t, Word) and t.steps)}
            found.append((whole, len(bare & set(g.boxes[home].range.names)), home, at))
    if not found:
        return None
    best = max(found, key=lambda q: q[:2])
    return best[2], best[3]


def _bare(v: Term) -> Term:
    return Word(v.name, v.size, v.base) if isinstance(v, Word) else v


# -- embeddings --------------------------------------------------------------------------------


def _embedding(d: Diagram, count: str, step: int) -> tuple[Embedding | None, int | None]:
    """An embedding for the removal at ``count + step``: each index as it is or plus ``step``,
    per box; else a link that the first one loses."""
    from archytaszx.diagram.family_moves import remove

    f = d.family
    assert f is not None
    lost: int | None = None
    names = sorted(
        {
            n
            for b in f.boxes
            for v, n in zip(b.range.vars, b.range.names, strict=True)
            if isinstance(v, Lin)
        }
    )
    shifts: list[tuple[str, ...]] = [()]
    shifts += [c for k in (len(names), 1) for c in itertools.combinations(names, k)]
    roots = [i for i, b in enumerate(f.boxes) if b.parent is None]
    choices: list[dict[int, tuple[str, ...]]] = [dict.fromkeys(roots, s) for s in shifts]
    if len(roots) <= 3:
        choices += [
            dict(zip(roots, c, strict=True))
            for c in itertools.product(((), tuple(names)), repeat=len(roots))
        ]
    for choice in choices:
        maps = []
        for i, b in enumerate(f.boxes):
            top = i
            while (parent := f.boxes[top].parent) is not None:
                top = parent
            up: dict[str, Term] = {n: var(n) + step for n in choice[top] if n in b.range.names}
            maps.append(tuple(subst_term(v, up) for v in b.range.vars))
        slots: dict[int, PortRef] = {}
        while True:
            embedding = Embedding(tuple(maps), dict(slots))
            try:
                remove(d, count, step, 1, embedding)
            except NeedsSlot as exc:
                slot = _slot(f, exc.node) if exc.node not in slots else None
                if slot is None:
                    break
                slots[exc.node] = slot
                continue
            except LostLink as exc:
                if lost is None:
                    lost = exc.at
                break
            except MoveError:
                break
            return embedding, None
    return None, lost


def _slot(f: Family, node: int) -> PortRef | None:
    """The first single port of the node that a boundary item lists."""
    legs = {p for p, _ in f.legs}
    for w in f.wires:
        if w.kind != "link":
            for port, _ in w.ends:
                if int(port.node_id) == node and port not in legs:
                    return port
    return None


def count_proof(left: Diagram, right: Diagram, count: str) -> kernel.Theorem | None:
    """A theorem ``left = right`` from smaller values of ``count``, and of one more count where
    needed, with every rule of the kernel, or None."""
    search = _Search(("match", "copies", "induction", "recursion"), first=count)
    return search.solve(left, right)


def _rated(d: Diagram) -> bool:
    """Whether a box has a scalar."""
    return d.family is not None and any(b.copy_scalar is not None for b in d.family.boxes)


def _channels(
    left: Diagram, right: Diagram, ways: Sequence[str] | None, stopped: list[str] | None
) -> kernel.Theorem | None:
    """:func:`general_proof` of the doubled sides, and of the sides at the counts without a
    discard."""
    try:
        two, bare = kernel.channel_pairs(left, right)
        found = [general_proof(*pair, ways, stopped) for pair in (two, bare) if pair is not None]
        if any(t is None for t in found):
            return None
        first, *rest = [t for t in found if t is not None]
        return kernel.channels(first, rest[0] if rest else None, left, right)
    except kernel.KernelError:
        return None


def general_proof(
    left: Diagram,
    right: Diagram,
    ways: Sequence[str] | None = None,
    stopped: list[str] | None = None,
) -> kernel.Theorem | None:
    """A theorem ``left = right``, or None; one search with ``ways``, empty for identical diagrams
    only, or those of :func:`default_ways`. ``stopped`` takes the size at which the last search
    was cut off."""
    searches = default_ways() if ways is None else (tuple(ways),)
    try:
        return kernel.relabel(left, right)
    except kernel.KernelError:
        pass
    if left.family is None and right.family is None:
        return None
    if not (is_pure(left) and is_pure(right)):
        return _channels(left, right, ways, stopped)
    pair, apart = (left, right), False
    if left.family is not None and right.family is not None:
        try:
            pair = kernel.unscaled(left), kernel.unscaled(right)
        except kernel.KernelError:
            return None
        rated = _rated(left) or _rated(right)
        if rated or any(d.scalar != Scalar.one() for d in (left, right)):
            try:
                match_scalars(left, right)
                apart = True
            except ScalarMatchError:
                if rated:
                    return None
        if not apart:
            pair = left, right
    cut = ""
    for tried in filter(None, searches):
        found = _through_spider(*pair, tried) if "recursion" in tried else None
        search = _Search(tried)
        found = found or search.solve(*pair)
        if found is not None:
            try:
                return kernel.scaled(found, left, right) if apart else found
            except kernel.KernelError:
                return None
        cut = search.stopped or cut
    if cut and stopped is not None:
        stopped.append(cut)
    return None


__all__ = [
    "DEPTH",
    "GATHER",
    "GOALS",
    "MATCHING",
    "count_proof",
    "default_ways",
    "general_proof",
    "plain_proof",
]
