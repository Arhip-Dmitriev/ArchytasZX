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

"""Lean export of the kernel rule wires: ``GFam.Wired`` for an identity spider on boundary items."""

from __future__ import annotations

from collections.abc import Callable, Sequence

from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_range import (
    FamWriter,
    _Alt,
    _cases,
    _Fam,
    _label,
    _pick,
    _proof,
)


def _second(alts: Sequence[_Alt]) -> str:
    """The pattern of a second label, over names of its own, its equation kept as ``e``."""
    return _cases(alts).replace("h", "h2").replace("v", "u").replace("y", "z").replace("rfl", "e")


def _places(a: _Fam, c: _Fam, items: Sequence[int]) -> tuple[list[int], list[int]]:
    """Per item the two ports of its spider in ``c``: at the old port, and at the slot."""
    near = [c.refs.index(c.items[k].ends[0][0]) for k in items]
    far = [c.refs.index(c.links[len(a.joins) + n].ends[0][0]) for n in range(len(items))]
    return far, near


def labels_apart(a: _Fam, c: _Fam, items: Sequence[int]) -> bool:
    """Whether no port or node of one spider on ``items`` has the label of one of another."""
    back: dict[str, str] = {}
    for n, (k, *ports) in enumerate(zip(items, *_places(a, c, items), strict=True)):
        x = a.slots[k]
        for i in (*ports, len(a.nodes) + n):
            if back.setdefault(_label(i, x.binders), x.label) != x.label:
                return False
    return True


def wired_lemma(out: FamWriter, a: _Fam, c: _Fam, items: Sequence[int]) -> str:
    """``GFam.Wired`` of ``a`` and ``c``, which has a spider on each of ``items``: its name."""
    params, assumed = a.params, a.family.assumed
    ports, nodes, joins = len(a.ports), len(a.nodes), len(a.joins)
    held = [a.slots[k] for k in items]
    far, near = _places(a, c, items)
    args = out.args(params)

    def named(stem: str, to: Sequence[int]) -> str:
        return out.named(
            params,
            assumed,
            stem,
            [(x.label, _label(i, x.binders)) for x, i in zip(held, to, strict=True)],
        )

    fa, fb = named("a", far), named("b", near)
    fc = named("c", [nodes + n for n in range(len(items))])
    back = [
        (_label(i, x.binders), x.label)
        for n, x in enumerate(held)
        for i in dict.fromkeys((far[n], near[n], nodes + n))
    ]
    if len(dict(back)) != len(set(back)):
        raise NetUnsupported("two wires with one label")
    g = out.named(params, assumed, "g", list(dict(back).items()))
    on = out.fresh("H")
    stated = " ∨ ".join(x.stated(params, "p") for x in held)
    out.decls.append(
        f"@[reducible] def {on} {out.binders(params, assumed)} : Lab → Prop := fun p =>\n  {stated}"
    )

    def there(n: int, terms: Sequence[str]) -> str:
        return _pick(n, len(held), _proof(terms))

    def iff(
        old: Sequence[_Alt], new: Sequence[_Alt], made: Callable[[int], tuple[int, str]], two: bool
    ) -> str:
        """A family of ``c`` is one of ``a`` or a new one."""
        lines = ["  · intro p\n    constructor\n", f"    · rintro {_cases(new)}\n"]
        for i, x in enumerate(new):
            if i < len(old):
                text = f"Or.inl {_pick(i, len(old), _proof(x.binders))}"
            else:
                n, how = made(i)
                text = f"Or.inr ⟨{held[n].label}, {there(n, x.binders)}, {how}⟩"
            lines.append(f"      · exact {text}\n")
        end = "(rfl | rfl)" if two else "rfl"
        first = _cases(old) if old else "h"
        lines.append(f"    · rintro ({first} | ⟨_, {_cases(held)}, {end}⟩)\n")
        if not old:
            lines.append("      · exact h.elim\n")
        for i, x in enumerate(old):
            lines.append(f"      · exact {_pick(i, len(new), _proof(x.binders))}\n")
        at = {(n, how): i for i in range(len(old), len(new)) for n, how in [made(i)]}
        for n, x in enumerate(held):
            for how in ("Or.inl rfl", "Or.inr rfl") if two else ("rfl",):
                lines.append(f"      · exact {_pick(at[n, how], len(new), _proof(x.binders))}\n")
        return "".join(lines)

    def port(i: int) -> tuple[int, str]:
        return (far.index(i), "Or.inl rfl") if i in far else (near.index(i), "Or.inr rfl")

    def fresh(name: str, old: Sequence[_Alt]) -> str:
        return (
            f"  · rintro _ {_cases(held)} q <;> rcases q with {_second(old)} <;>\n"
            f"      exact absurd e (by simp [{name}])\n"
        )

    def each(old: Sequence[_Alt], text: str = "rfl") -> str:
        return (
            f"  · rintro _ {_cases(old)} <;> {text}\n" if old else "  · exact fun _ h => h.elim\n"
        )

    again = _cases(held).replace("h", "h2").replace("v", "u").replace("y", "z")
    same = "".join(
        f"      · exact {_pick(i, len(a.slots), _proof(x.binders))}\n"
        for i, x in enumerate(a.slots)
    )
    kept = "".join(
        f"    · exact fun hn => absurd {there(items.index(k), x.binders)} hn\n"
        if k in items
        else "    · exact fun _ => rfl\n"
        for k, x in enumerate(a.slots)
    )
    wire = "".join(
        f"    · exact ⟨{_pick(k, len(a.slots), _proof(x.binders))}, rfl, NK.kind_one _, rfl, rfl, "
        "rfl, rfl⟩\n"
        for k, x in zip(items, held, strict=True)
    )
    name = out.fresh("s")
    out.decls.append(
        f"theorem {name} {out.binders(params, assumed)} :\n"
        f"    GFam.Wired {a.call} {c.call} ({on} {args}) ({fa} {args}) ({fb} {args})\n"
        f"      ({fc} {args}) ({g} {args}) := by\n  constructor\n"
        + iff(a.ports, c.ports, port, True)
        + fresh(fa, a.ports)
        + fresh(fb, a.ports)
        + f"  · rintro _ {_cases(held)} _ {again} <;> simp [{fa}, {fb}]\n"
        + each(held, "exact ⟨rfl, rfl, rfl⟩")
        + each(a.ports)
        + iff(a.joins, c.joins, lambda i: (i - joins, "rfl"), False)
        + f"  · intro b\n    constructor\n    · rintro {_cases(c.slots)}\n{same}"
        + f"    · rintro {_cases(a.slots)}\n{same}"
        + f"  · rintro _ {_cases(a.slots)}\n{kept}"
        + iff(a.nodes, c.nodes, lambda i: (i - nodes, "rfl"), False)
        + fresh(fc, a.nodes)
        + f"  · rintro _ {_cases(held)}\n{wire}"
        + each(a.nodes)
        + each(a.ports)
        + each(a.ports)
    )
    assert ports + 2 * len(items) == len(c.ports)
    return name


__all__ = ["wired_lemma"]
