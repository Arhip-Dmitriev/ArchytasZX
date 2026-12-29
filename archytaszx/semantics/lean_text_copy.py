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

"""``main_text`` for texts whose phases read the copy index.

Such an export ends in ``DEqual (joinEnv K R fun j => e j) … (F.famExpand n) …``: the first ``K``
phase rows are the same at every copy, the next ``R`` are copy ``j``'s, read from ``e j``. The text
without the words ``index j`` is read with ``j`` as one more open name (:func:`copied`), and
``sideBy_ok`` of ``ArchytasZX/ReadCopy.lean`` joins the copies.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace

from archytaszx.semantics.lean_text_linked import Linked
from archytaszx.semantics.lean_text_open import Open, bound, side, used_names

_INDEX = re.compile(r"^(\s*repeat\b[^:]*?)\s+index\s+([A-Za-z_]\w*)(?=\s*:)", re.MULTILINE)
_JOINED = re.compile(r"\(?joinEnv (\d+) (\d+) fun (\w+) => (.*)", re.DOTALL)

REDUCED = "joinEnv, Nat.reduceLT, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd"
"""What unfolds a row of the joined environment."""


@dataclass(frozen=True, slots=True)
class Joined:
    """The environment ``whole`` of an export with copy phases: ``shared`` rows, ``own`` rows per
    copy, and the environment of copy ``index``."""

    whole: str
    shared: int
    own: int
    index: str
    each: str

    def at(self, copy: str) -> str:
        """The environment of the copy ``copy``."""
        return re.sub(rf"\b{self.index}\b", copy, self.each)


def joined(env: str) -> Joined | None:
    """``env`` as a :class:`Joined`, None for another one."""
    text = env.strip()
    m = _JOINED.fullmatch(text)
    if m is None:
        return None
    each = m[4].strip()
    if text.startswith("("):
        each = each[:-1].strip()
    return Joined(text, int(m[1]), int(m[2]), m[3], each)


def indices(text: str) -> list[str]:
    """The index names of the ``repeat`` lines of ``text``, each once."""
    return list(dict.fromkeys(m[2] for m in _INDEX.finditer(text)))


def bare(text: str) -> str:
    """``text`` without the words ``index j``."""
    return _INDEX.sub(r"\1", text)


def with_index(free: Open, name: str, held: set[int]) -> Open:
    """``free`` with the index ``name`` as its last open name."""
    from archytaszx.semantics.lean_text_open import NUMBERS, SMALL

    numbers = SMALL if free.numbers[0] in SMALL else NUMBERS
    number = next(k for k in numbers if k not in free.numbers and k not in held)
    return replace(free, names=(*free.names, name), numbers=(*free.numbers, number))


def copied(
    i: int,
    quoted: tuple[str, str],
    free: Open,
    env: Joined,
    linked: Linked,
    unfold: str,
    scalar: str,
    tactic: str,
) -> str:
    """The Lean text of side ``i``: ``quoted`` the text and the text without its index, ``free`` the
    open names, the index last."""
    t, b = f"T{i}", f"T{i}b"
    index = bound(free.names[-1])
    readers = replace(linked, fit=linked.fit.replace("{readers}", f"{t}_readers"))
    facts = side(
        f"{i}b",
        quoted[1],
        free,
        env.at(f"({index} : ℕ)"),
        (linked.base, "", ""),
        True,
        (False, False),
        unfold,
        scalar,
        tactic,
        readers,
    )
    start, stop = facts.index(f"theorem {b}_flat "), facts.index(f"theorem {b}_total ")
    names = replace(free, names=free.names[:-1], numbers=free.numbers[:-1])
    vs, at = " ".join(names.bound), " ".join(names.shifted())
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    given = ", ".join(f'("{x}", {y})' for x, y in zip(names.names, names.shifted(), strict=True))

    def shifted(term: str) -> str:
        for x in map(bound, names.positive):
            term = re.sub(rf"(?<![\w.'\"]){re.escape(x)}(?![\w'\"]| :=)", f"({x} + 1)", term)
        return term

    own = ", ".join(f"{b}_{x} {at} 0" for x in ("once", "mixed", "typed", "ends", "sc", "ec"))
    row = "by intro j i hi; interval_cases i <;> rfl"
    return f"""
/-- The text of side {i}. -/
def {t} : String := {quoted[0]}

theorem {t}_chars : {t} = String.ofList (chars% {t}) := krfl

/-- The nodes of side {i} whose phases read the copy index. -/
def {t}_readers : List ℕ := readers (lines (lex (chars% {t}) 0 0 0))
{facts[:start].replace(f"The text of side {i}b", f"The text {t} without its index")}
theorem {t}_rows : ∀ {vs} : ℕ, {linked.family}.ph =
    rowsBy {t}_readers {env.own} ({b}_dia {at} 0).nodes {linked.base}.nodes := krfl

theorem {t}_by {names.binder} :
    SideBy [{given}] {shifted(linked.outs)} {t} {shifted(env.whole)}
    (totL ({b}_scalars {at} 0) ({b}_copies {at} 0)) ({shifted(linked.goal)}) :=
  sideBy_ok (e := fun c : ℕ => {shifted(env.at("c"))}) (A := {env.shared}) (r := {env.own})
    (S := fun c => {b}_src {at} c) (C := fun c => {b}_classes {at} c) (X₀ := {b}_dia {at} 0)
    (readBy_of (js := ["{free.names[-1]}"]) {t}_chars {b}_chars (fun c => {b}_codes {vs} c)
      (fun c => {b}_read {vs} c) krfl krfl rfl krfl krfl)
    ({b}_fit {at} 0) ({t}_rows {vs}) (fun _ => rfl)
    ({row}) (fun j => by first | rfl | simp [{unfold}])
    ⟨{own}⟩ (fun c => {b}_shape {at} c) ({b}_links {at} 0) ({b}_loops {at} 0) ({b}_zero {at} 0)
    ({b}_pos {at} 0{pos}) (fun c => {b}_cls {at} c) (fun c => {b}_dimS {at} c)
    (fun c => {b}_phases {at} c{pos})

{facts[stop:]}"""


def uncopied(i: int, free: Open) -> str:
    """The side ``i`` of a text that names no index, as a side of texts with copy phases."""
    vs = " ".join(free.bound)
    return (
        f"\ntheorem T{i}_by {free.binder} :=\n"
        f"  sideBy_plain T{i}_chars krfl ⟨krfl, krfl, krfl⟩ (T{i}_side {vs})\n"
    )


def closing_by(free: Open, proof: str, marked: tuple[bool, bool]) -> str:
    """The Lean text of ``main_text``; ``marked``: the sides made by :func:`copied`."""
    vs, at = " ".join(free.bound), " ".join(free.shifted())
    hyps = "".join(f" ({h} : {said})" for h, said in free.hyps)
    shift = "".join(
        f"  obtain ⟨{x}, rfl⟩ : ∃ m, {x} = m + 1 := ⟨{x} - 1, by omega⟩\n"
        for x in map(bound, free.positive)
    )
    pos = "".join(f" (Nat.succ_pos {bound(x)})" for x in free.positive)
    totals = " ".join(
        f"(T{i}b_total {at} 0{pos})" if by else f"(T{i}_total {at}{pos})"
        for i, by in enumerate(marked)
    )
    return f"""
/-- For these values of the open names the two texts are read and are the same tensor. -/
theorem main_text {free.binder}{hyps} : SameBy {free.values} T0 T1 := by
{shift}  exact sameBy_of (c := 1) {used_names(free.names)}
    ({proof}) (T0_by {vs}) (T1_by {vs})
    {totals}
"""


__all__ = [
    "REDUCED",
    "Joined",
    "bare",
    "closing_by",
    "copied",
    "indices",
    "joined",
    "uncopied",
    "with_index",
]
