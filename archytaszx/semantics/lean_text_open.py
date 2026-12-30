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

"""``main_text`` for texts that leave dimensions or counts open.

An export that ends in ``∀ d n, DEqual …`` over its diagrams gets
``theorem main_text (u_d u_n : ℕ) (h_d : 0 < u_d) : SameAt [("d", u_d), ("n", u_n)] T0 T1``. The
variable of a name ``n`` of the texts is ``u_n``. The reader's
result at variables is written out by ``sym%`` (``ArchytasZX/ReadSym.lean``) and checked by the
kernel at ``d + 1`` for each dimension ``d`` with a positivity hypothesis.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

from archytaszx.semantics.lean_text_discard import Traced
from archytaszx.semantics.lean_text_discard_chain import Chained
from archytaszx.semantics.lean_text_linked import Linked

NUMBERS = (10007, 10163, 10429, 10711, 11003, 11393, 11789, 12227, 12689, 13177, 13681, 14221)
"""The numbers that can stand for the open names while a text is read by the elaborator."""

SMALL = (211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271)
"""The numbers in place of :data:`NUMBERS` for a text with powers that are too large at those."""

MOST = 5
"""The most open names."""


PREFIX = "u_"
"""What the Lean variable of a text's name starts with."""


def bound(name: str) -> str:
    """The Lean variable of the text's name ``name``."""
    return PREFIX + name


@dataclass(frozen=True, slots=True)
class Open:
    """The names a theorem leaves open: all of them in order, those with a positivity hypothesis,
    and the hypotheses as ``(name, statement)``."""

    names: tuple[str, ...]
    positive: tuple[str, ...]
    hyps: tuple[tuple[str, str], ...]
    numbers: tuple[int, ...]

    @property
    def bound(self) -> list[str]:
        """The Lean variables of the names."""
        return [bound(x) for x in self.names]

    @property
    def binder(self) -> str:
        """The names as a binder."""
        return f"({' '.join(self.bound)} : ℕ)"

    @property
    def values(self) -> str:
        """The values in ``SameAt``."""
        return "[" + ", ".join(f'("{x}", {bound(x)})' for x in self.names) + "]"

    @property
    def standing(self) -> str:
        """The names with their numbers for ``sym%``."""
        return "[" + ", ".join(f"{x} := {k}" for x, k in zip(self.bound, self.numbers)) + "]"

    @property
    def least(self) -> dict[str, int]:
        """The least values the theorem speaks of."""
        return {x: int(x in self.positive) for x in self.names}

    @property
    def above_zero(self) -> str:
        """The hypotheses as binders of the form ``0 < x``."""
        return "".join(
            f" ({h} : 0 < {bound(x)})" for (h, _), x in zip(self.hyps, self.positive, strict=True)
        )

    def shifted(self) -> list[str]:
        """The names, ``x + 1`` for a positive one."""
        return [f"({bound(x)} + 1)" if x in self.positive else bound(x) for x in self.names]


def opened(names: list[str], hyps: list[tuple[str, str]], held: Iterable[int]) -> Open | None:
    """The open names with their hypotheses, none of the numbers that stand for them in ``held``;
    None for a hypothesis other than ``0 < x``."""
    positive = []
    for _, said in hyps:
        m = re.fullmatch(rf"(?:0 < |1 ≤ ){PREFIX}(\w+)", said)
        if m is None or m[1] not in names:
            return None
        positive.append(m[1])
    held = set(held)
    numbers = [n for n in NUMBERS if n not in held][: len(names)]
    return Open(tuple(names), tuple(positive), tuple(hyps), tuple(numbers))


def side(
    i: int | str,
    quoted: str,
    free: Open,
    env: str,
    diagram: tuple[str, str, str],
    boxed: bool,
    doubled: tuple[bool, bool],
    unfold: str,
    scalar: str,
    tactic: str,
    linked: Linked | None = None,
    well: bool = False,
    traced: Traced | None = None,
    open_chain: Chained | None = None,
) -> str:
    """The Lean text of side ``i``: ``diagram`` is the diagram's name, its form in the theorem
    (empty for a plain one, else the expansion) and its copy counts; ``boxed``: whether it has
    boxes; ``doubled``: whether the pair and this side hold a discard; ``tactic`` proves its
    scalar; ``linked``: the side when its boxes have links; ``well``: whether a plain diagram has
    the theorem ``_ok``; ``traced``: the side when its discards are open; ``open_chain``: the same
    of a side whose box has links."""
    name, form, counts = diagram
    whole = env
    if linked is not None:
        name, env = linked.base, f"{{ {env} with mult := fun _ => {linked.count} }}"
    both, own = (str(x).lower() for x in doubled)
    mode = both
    if traced is not None:
        name, mode = traced.name, "opened"
    if open_chain is not None:
        name, mode = open_chain.base, "opened"
        env = f"{{ {env} with mult := fun _ => {open_chain.count} }}"
    t = f"T{i}"
    vs = " ".join(free.bound)
    at = " ".join(free.shifted())
    codes = ", ".join(
        f"({int.from_bytes(x.encode(), 'big')}, {y})"
        for x, y in zip(free.names, free.shifted(), strict=True)
    )
    plus = ", ".join(str(int.from_bytes(x.encode(), "big")) for x in free.positive)
    values = dict(zip(free.names, free.shifted(), strict=True))
    given = f"[{codes}]"
    held = "PosIn.nil _"
    for x in reversed(free.positive):
        key = int.from_bytes(x.encode(), "big")
        at_x = f"(c := {key}) (v := {values[x]}) (cs := {given})"
        held = f"PosIn.cons {at_x} rfl (Nat.succ_pos _) ({held})"
    held = f"({held})"
    quotes = ", ".join(f'"{x}"' for x in free.names)
    keys = ", ".join(str(int.from_bytes(x.encode(), "big")) for x in free.names)
    named = ", ".join(f'("{x}", {y})' for x, y in zip(free.names, free.shifted(), strict=True))

    def sym(what: str) -> str:
        return f"sym% {what} {t} {mode} {name} ({env}) {free.standing}"

    def fact(tail: str, said: str) -> str:
        return f"theorem {t}_{tail} : ∀ {vs} : ℕ, {said} := krfl\n"

    src = f"({t}_src {vs})"
    up = f"({src}.up {both})"
    dia = f"{up}.dia" if traced is None and open_chain is None else f"{src}.opened"
    k, dl = f"{t}_pairs", f"{t}_dims"
    ways = f"{src}.outs.all (·.out) && {src}.ins.all (!·.out)"
    far = f"{src}.links.map (fun l => {src}.dia.portDim l.2.{{}})"
    out = [
        linked.defined if linked is not None else "",
        traced.defined if traced is not None else "",
        open_chain.defined if open_chain is not None else "",
        f"\n/-- The text of side {i}. -/\ndef {t} : String := {quoted}\n",
        f"theorem {t}_chars : {t} = String.ofList (chars% {t}) := krfl\n",
        (
            f"/-- What side {i} says. -/\nnoncomputable def {t}_src {free.binder} : Read.Src :=\n"
            f"  {sym('src')}\n"
        ),
        (
            f"/-- Side {i} by the indices of {name}. -/\ndef {t}_dia {free.binder} : Diagram :=\n"
            f"  {sym('dia')}\n"
        ),
        f"def {k} {free.binder} : List PhI := {sym('pairs')}\n",
        f"def {dl} {free.binder} : List ℕ := {sym('dims')}\n",
        f"def {t}_scalars {free.binder} : List Ex := {sym('scalars')}\n",
        f"noncomputable def {t}_copies {free.binder} : List (Ex × ℕ) := {sym('copies')}\n",
        f"def {t}_classes {free.binder} : List PhC := {sym('classes')}\n",
        (
            f"theorem {t}_codes {free.binder} : codes [{named}] = some [{codes}] :=\n"
            f"  codes_zip [{quotes}] [{keys}] [{', '.join(free.shifted())}] krfl krfl\n"
        ),
        (
            f"/-- What side {i} says, its sizes as typed. -/\n"
            f"noncomputable def {t}_text {free.binder} : Read.Src :=\n  {sym('text')}\n"
        ),
        fact("keyed", f"readV [{plus}] [{keys}] [{codes}] (chars% {t}) = some ({t}_text {at})"),
        (
            f"theorem {t}_form {free.binder} : {t}_text {at} = {t}_src {at} := by\n"
            f"  text_sizes [{unfold}]\n"
        ),
        (
            f"theorem {t}_read {free.binder} :\n"
            f"    readC [{codes}] (chars% {t}) = some ({t}_src {at}) :=\n"
            f"  (readC_ofV (ks := [{keys}]) {held} rfl ({t}_keyed {vs})).trans\n"
            f"    (congrArg some ({t}_form {vs}))\n"
        ),
        fact("once", f"{src}.onceb = true"),
        fact("mixed", f"{src}.mixed = {own}"),
        fact(
            "typed",
            f"{src}.wires.map (fun w => {src}.dia.portDim w.1) = "
            f"{src}.wires.map fun w => {src}.dia.portDim w.2",
        ),
        *(
            [
                fact("bound", f"({ways} && {src}.fitBy fun _ _ => true) = true"),
                fact("even", f"{far.format('1')} = {far.format('2')}"),
                (
                    f"theorem {t}_ends {free.binder} : ({ways} && {src}.fit) = true :=\n"
                    f"  ends_of ({t}_bound {vs}) ({t}_even {vs})\n"
                ),
            ]
            if linked is not None or open_chain is not None
            else [fact("ends", f"({ways} && {src}.fit) = true")]
        ),
        fact("sc", f"{src}.scalar = {t}_scalars {vs}"),
        fact("ec", f"{src}.eachC = {t}_copies {vs}"),
        fact("shape", f"{dia} = subD ({env}).dimv ({env}).mult ({t}_dia {vs})"),
        fact("cls", f"({k} {vs}).map (PhI.cls {src}) = {t}_classes {vs}"),
        fact(
            "dimS",
            f"({k} {vs}).map (PhI.dimS ({env}) {src}) = ({k} {vs}).map fun p => ({env}).dimv p.2.1",
        ),
    ]
    hyps = free.above_zero
    out.append(
        f"theorem {t}_pos {free.binder}{hyps} : ∀ i ∈ {dl} {vs}, 0 < ({env}).dimv i := by\n"
        f"  unfold {dl}\n  text_dims\n"
    )
    ruled = f"by\n  unfold {t}_classes\n  text_rules [{unfold}]"
    if "cal.env []" in env:
        out.append(fact("ruled", f"({t}_classes {vs}).all (calOK cal) = true"))
        ruled = f"\n  cal_rules ({t}_ruled {vs})"
    out.append(
        f"theorem {t}_phases {free.binder}{hyps} : "
        f"∀ c ∈ {t}_classes {vs}, PhC.OK ({env}) c := {ruled}\n"
    )
    outs = f"(outN {counts} ({sym('outs')}))" if form else f"{name}.outs.length"
    target = f"({name}.{form} {counts})" if form else name
    total = f"totL ({t}_scalars {vs}) ({t}_copies {vs})"
    value = f"({total} * (starRingEnd ℂ) ({total}))" if doubled[0] else f"({total})"
    pos = " ".join(f"(Nat.succ_pos {bound(x)})" for x in free.positive)
    own_ = ", ".join(f"{t}_{x} {at}" for x in ("once", "mixed", "typed", "ends", "sc", "ec"))
    if linked is not None and not linked.bare:
        outs = linked.outs
        target = f"({linked.goal})"
        fit = linked.fit.format(pairs=f"({k} {vs})", dims=f"({dl} {vs})", dia=f"({t}_dia {vs})")
        out.append(fact("links", f"{src}.links.map (·.2) = {linked.links}"))
        rings = f"{src}.links.all ({src}.loops.contains ·.1)"
        out.append(
            fact("loops", f"(decide ({src}.loops ≠ []) && {rings}) = true")
            if linked.ring
            else fact("loops", f"{src}.loops = []")
        )
        out.append(fact("zero", f"{src}.phases.lookup 0 = none"))
        out.append(fact("fit", f"{fit} = true"))
        proof = (
            f"{linked.lemma} ({t}_codes {vs}) ({t}_fit {at}) {t}_flat {t}_chars\n    "
            f"({t}_read {vs}) ⟨{own_}⟩\n"
            f"    ({t}_shape {at}) ({t}_links {at}) ({t}_loops {at})"
            f"{' (Nat.succ_pos _)' if linked.ring else ''} ({t}_zero {at})\n"
        )
        out.append(
            f"theorem {t}_flat (j : ℕ) : ({whole}).phase 0 j = 0 := by\n"
            f"  first | rfl | simp [{unfold}]\n"
        )
        if linked.ring == "none":
            none = f"chkSB ({k} {vs}) ({dl} {vs}) {linked.ends} ({t}_dia {vs}) {name} = true"
            out.append(fact("none", none))
            out.append(fact("some", f"decide ({src}.links ≠ []) = true"))
    elif open_chain is not None:
        g = f"{src}.nodes.filter (·.kind = .G)"
        fam, pairs = open_chain.family, open_chain.links
        out += [
            fact("links", f"{src}.links.map (·.2) = {pairs}"),
            fact("loops", f"{src}.loops = []"),
            fact("zero", f"{src}.phases.lookup 0 = none"),
            fact("cut", f"({g}).map (fun n => (n.outs, n.ins)) = ({g}).map fun n => ([], [n.dim])"),
            fact("wide", f"{src}.outs.length = {open_chain.outs}"),
            fact("slots", f"{src}.slots = {open_chain.slots}"),
            fact(
                "fit",
                f"(chkSD ({k} {vs}) ({dl} {vs}) ({t}_dia {vs}) {name} {pairs} {fam}"
                f" {open_chain.added} && copied ({t}_dia {vs}) {name} {pairs} {fam}"
                f" {open_chain.added}) = true",
            ),
            open_chain.proved,
        ]
        proof = (
            f"sideL_ok ({t}_codes {vs}) ({t}_fit {at}) {fam}_shut ({fam}_flat {at}) {t}_chars\n    "
            f"({t}_read {vs}) ⟨{own_}⟩\n"
            f"    ({t}_shape {at}) ({t}_links {at}) ({t}_loops {at}) ({t}_zero {at})\n"
            f"    ({t}_cut {at}) ({t}_wide {at}) ({t}_slots {at})\n"
        )
    elif traced is not None:
        g = f"{src}.nodes.filter (·.kind = .G)"
        cut = f"{src}.opened"
        out += [
            fact("links", f"{src}.links = []"),
            fact("zero", f"{src}.phases.lookup 0 = none"),
            fact("cut", f"({g}).map (fun n => (n.outs, n.ins)) = ({g}).map fun n => ([], [n.dim])"),
            fact("wide", f"{src}.outs.length = {traced.outs}"),
            fact("slots", f"{src}.slots = {traced.slots}"),
            fact(
                "wires",
                f"{cut}.wires.map (fun w => {cut}.portDim w.1) = "
                f"{cut}.wires.map fun w => {cut}.portDim w.2",
            ),
            fact(
                "fit",
                f"chkCh ({k} {vs}) ({dl} {vs}) {traced.slots} ({t}_dia {vs}) {name} = true",
            ),
            traced.proved,
        ]
        proof = (
            f"sideCh_ok ({t}_codes {vs}) (Diagram.WF_of_WFb {name}_ok.1) {t}_chars\n    "
            f"({t}_read {vs}) ⟨{own_}⟩\n"
            f"    ({t}_shape {at}) ⟨{t}_links {at}, {t}_zero {at}, {t}_cut {at}⟩\n"
            f"    ({t}_wide {at}) ({t}_slots {at}) ({t}_wires {at}) ({t}_fit {at})\n"
        )
    elif boxed:
        out.append(fact("links", f"{up}.links = []"))
        out.append(
            fact(
                "fit", f"chkSB ({k} {vs}) ({dl} {vs}) ({sym('outs')}) ({t}_dia {vs}) {name} = true"
            )
        )
        proof = (
            f"sideSB_ok ({t}_codes {vs}) (Diagram.WF_of_WFb {name}_ok.1) {t}_chars\n    "
            f"({t}_read {vs}) ⟨{own_}⟩\n"
            f"    ({t}_shape {at}) ({t}_links {at}) ({t}_fit {at})\n"
        )
    else:
        out.append(
            fact("fit", f"chkSP ({sym('tab')}) ({k} {vs}) ({dl} {vs}) ({t}_dia {vs}) {name} = true")
        )
        if linked is not None:
            target = f"({linked.goal})"
            cases = "cases u <;> exact krfl" if linked.ring else "exact krfl"
            out.append(
                f"theorem {t}_plain : ∀ {vs} : ℕ, {target} = {name} := by\n  intro u\n  {cases}\n"
            )
        if form or linked is not None or well:
            if form:
                out.append(fact("plain", f"{target} = {name}"))
            shaped = f"(Diagram.WF_of_WFb {name}_ok.1)"
            same = f"({t}_plain {at})" if form or linked is not None else "rfl"
            proof = f"sideSP_ok ({t}_codes {vs}) (wired_of_WF {shaped}) {shaped}.wdim {same}"
        else:
            proof = f"sideSP_ok ({t}_codes {vs}) (wired_of_fit {name}_chk ({t}_fit {at}))"
            proof += f" (dims_of_check {name}_chk) rfl"
        proof += f" {t}_chars ({t}_read {vs}) ⟨{own_}⟩\n    ({t}_shape {at}) ({t}_fit {at})\n"
    proof += f"    ({t}_pos {at} {pos}) ({t}_cls {at}) ({t}_dimS {at}) ({t}_phases {at} {pos})\n"
    said = f"SideAt [{named}] {both} {own} {{outs}} {t} {{env}}\n    {{value}} {{target}}"
    said = said.format(
        outs=_at(outs, free),
        env=f"({_at(whole, free)})",
        value=_at(value, free),
        target=_at(target, free),
    )
    if traced is not None:
        said = f"SideCh [{named}] {own} {traced.outs} {traced.slots} {t} ({_at(whole, free)})\n"
        said += f"    ({_at(total, free)}) {name}"
    if open_chain is not None:
        n, fam, m = _at(open_chain.count, free), open_chain.family, open_chain.slots
        said = (
            f"SideV [{named}] {own} {open_chain.outs} {t} ({_at(total, free)})\n"
            f"    ({fam}.base.shapeTo ({_at(env, free)}) (fun _ => {n}) {m})\n"
            f"    fun u u' => {fam}.base.famTraced {fam}.links {n} ({_at(env, free)})\n"
            f"      ({fam}.base.bnd.drop {m}) {m} u u'"
        )
    if linked is not None and linked.ring and not linked.bare:
        out.append(_by_cases(t, vs, said, proof, linked.ring, pos))
    else:
        out.append(f"theorem {t}_side {free.binder} :\n    {said} :=\n  {proof}")
    out.append(
        f"theorem {t}_total {free.binder}{hyps} :\n    {value} = 1 * {scalar} := by\n"
        f"  unfold {t}_scalars {t}_copies\n  {tactic}\n"
    )
    return "\n".join(out)


def _by_cases(t: str, x: str, said: str, proof: str, ring: str, pos: str) -> str:
    """The theorem of a ring's side by cases of its count ``x``."""

    def at(term: str, value: str) -> str:
        return re.sub(rf"\b{re.escape(x)}\b", value, term)

    zero = proof
    own = ", ".join(f"{t}_{part} {x}" for part in ("once", "mixed", "typed", "ends", "sc", "ec"))
    if ring == "none":
        zero = (
            f"sideSZ_ok ({t}_codes {x}) (Diagram.WF_of_WFb (by decide +kernel))\n"
            f"    (by decide +kernel) rfl {t}_chars ({t}_read {x}) ⟨{own}⟩\n"
            f"    ({t}_shape {x}) (of_decide_eq_true ({t}_some {x}))\n"
            f"    ({t}_loops {x}) ({t}_none {x})\n"
            f"    ({t}_pos {x} {pos}) ({t}_cls {x}) ({t}_dimS {x}) ({t}_phases {x} {pos})\n"
        )
    return (
        f"theorem {t}_side : ∀ {x} : ℕ,\n    {said}\n"
        f"  | 0 => {at(zero, '0')}  | {x} + 1 => {at(proof, f'({x} + 1)')}"
    )


def used_names(names: Sequence[str]) -> str:
    """The proof that one of the texts uses each of ``names``."""
    rows = ", ".join(f'"{x}"' for x in names)
    codes = ", ".join(str(int.from_bytes(x.encode(), "big")) for x in names)
    return f"(ns := [{rows}]) rfl\n    (uses_chars (cs := [{codes}]) T0_chars T1_chars krfl krfl)"


def closing(free: Open, proof: str) -> str:
    """The Lean text of ``main_text``."""
    vs = " ".join(free.bound)
    hyps = "".join(f" ({h} : {said})" for h, said in free.hyps)
    shift = "".join(
        f"  obtain ⟨{x}, rfl⟩ : ∃ m, {x} = m + 1 := ⟨{x} - 1, by omega⟩\n"
        for x in map(bound, free.positive)
    )
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    at = " ".join(free.shifted())
    return f"""
/-- For these values of the open names the two texts are read and are the same tensor. -/
theorem main_text {free.binder}{hyps} : SameAt {free.values} T0 T1 := by
{shift}  exact sameAt_of (c := 1) {used_names(free.names)}
    ({proof}) rfl (T0_side {vs}) (T1_side {vs})
    (T0_total {at}{pos}) (T1_total {at}{pos})
"""


def closing_chain(free: Open, proof: str, sides: Sequence[Chained], env: str) -> str:
    """The Lean text of ``main_text`` for texts with discards in a chain."""
    whole = closing_traced(free, "", ("", ""), True).split("  exact sameChannel_of", 1)[0]
    vs = " ".join(free.bound)
    at = " ".join(free.shifted())
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    a, b = (x.family for x in sides)
    return (
        f"{whole.replace(' : SameChannel ', ' : SameChain ')}"
        f"  exact sameChain_of (c := 1) (E := {_at(env, free)}) {used_names(free.names)} rfl\n"
        f"    (T0_side {vs}) (T1_side {vs}) (by decide +kernel)\n"
        f"    (D := {sides[0].over}.base) (D' := {sides[1].over}.base)\n"
        f"    (by decide +kernel) (by decide +kernel) ({proof})\n"
        f"    ({a}_holds {at}) ({b}_holds {at})\n"
        f"    (T0_total {at}{pos}) (T1_total {at}{pos})\n"
    )


def closing_traced(free: Open, proof: str, names: tuple[str, str], keyed: bool) -> str:
    """The Lean text of ``main_text`` for texts with discards and copies whose doubled diagrams have
    the ``names``; ``keyed``: whether ``proof`` has the second in the first's key order."""
    whole = closing(free, "").split("  exact sameAt_of", 1)[0]
    whole = whole.replace(
        "are the same tensor. -/",
        "are the same channel: each discard is a sum\nover the value of its wire, in every copy, "
        "of the entry times the conjugate entry. -/",
    ).replace(" : SameAt ", " : SameChannel ")
    vs = " ".join(free.bound)
    at = " ".join(free.shifted())
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    a, b = names
    given = f"({proof})"
    if not keyed:
        same = f"show {a}.keySig = {b}.keySig by decide +kernel"
        given = f"(by\n      rw [{same}, Diagram.expandKs_keySig]\n      exact {proof})"
    return (
        f"{whole}  exact sameChannel_of (c := 1) {used_names(free.names)} rfl\n"
        f"    (T0_side {vs}) (T1_side {vs}) (by decide +kernel)\n"
        f"    (Diagram.WF_of_WFb {a}_ok.1) (Diagram.WF_of_WFb {b}_ok.1)\n"
        f"    (by decide +kernel) {given}\n    (A0_traces {at}) (A1_traces {at})\n"
        f"    (T0_total {at}{pos}) (T1_total {at}{pos})\n"
    )


def _at(term: str, free: Open) -> str:
    """``term`` with each positive name ``x`` as ``x + 1``."""
    for x in map(bound, free.positive):
        term = re.sub(rf"(?<![\w.'\"]){re.escape(x)}(?![\w'\"]| :=)", f"({x} + 1)", term)
    return term
