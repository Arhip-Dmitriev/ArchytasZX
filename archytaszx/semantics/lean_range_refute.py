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

"""Lean refutations of an equation between diagrams with general boxes.

The theorem is ``¬ ∀ counts dimensions σ, F.ev σ = G.ev σ`` over the two ``GFam`` terms of the
pair. The numbers of the counterexample go in for the names; both sides are unrolled there to
families without indices, which :func:`~archytaszx.semantics.lean_range_unroll.unroll_lemma`
relates to ``F`` and ``G``; ``GFam.net_equal`` carries the equation to the networks of the two
expanded diagrams, whose refutation by :mod:`archytaszx.semantics.lean_refute` ends the proof.
"""

from __future__ import annotations

import re
from collections.abc import Mapping

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.phase import INDEX, PhaseVector
from archytaszx.diagram import family_parts
from archytaszx.diagram.general import Family
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.lean_net import NetUnsupported, _Export, _net_def
from archytaszx.semantics.lean_range import LISTED, WEIGHTS, _cases, _label, own_dim
from archytaszx.semantics.lean_range_read import ReadBackError, read_back
from archytaszx.semantics.lean_range_steps import RangeExport, _same_slots, lean_text
from archytaszx.semantics.lean_range_unroll import Unrolled, _texts, unroll_lemma, unrolled


def _values(left: Diagram, right: Diagram, point: Mapping[str, object]) -> dict[str, int]:
    """A number for each count and dimension of the pair."""
    assert left.family is not None and right.family is not None
    out: dict[str, int] = {}
    for n in dict.fromkeys(n for f in (left.family, right.family) for n in (*f.counts, *f.dims)):
        value = point.get(n)
        if not isinstance(value, int):
            raise NetUnsupported(f"no number for {n} in the counterexample")
        out[n] = value
    return out


def _kinds(call: str, u: Unrolled) -> list[str]:
    """The kind of each node of the unrolled ``call``, as the kind of the copy it was."""
    olds = [_label(i, _texts(values)) for i, values in u.nodes]
    nodes = u.diagram.family.nodes
    return [
        "" if node.generator_type in LISTED else f"{call}.kind {old}"
        for old, (_, node) in zip(olds, nodes, strict=True)
    ]


def _turns(whole: Family, u: Unrolled, put: Mapping[str, int]) -> dict[int, list[int]]:
    """For each node of ``u`` whose phase is written over names: the whole turns, at each index,
    of that phase at ``put`` above the phase of the copy. NetUnsupported where a difference is no
    whole number, and for weights over names."""
    at, out = whole.given(put), {}
    for k, ((i, values), (_, copy)) in enumerate(zip(u.nodes, u.diagram.family.nodes, strict=True)):
        node = whole.nodes[i][1]
        old, new = node.phase, copy.phase
        if old is None:
            continue
        if old.is_weighted:
            if not own_dim(node).is_concrete or old.free_symbols or old.rule is not None:
                raise NetUnsupported("the refutation of a weighted spider written over names")
            continue
        if own_dim(node).is_concrete and not old.free_symbols and old.rule is None:
            continue
        point = dict(zip(whole.range_of(whole.homes[i]).names, values, strict=True))
        numbers = {**put, **at._numbers(old.free_symbols, point)}
        width = own_dim(copy)
        if not width.is_concrete or width.to_int() > WEIGHTS:
            raise NetUnsupported(f"a refutation at a dimension above {WEIGHTS}")
        rows = []
        for index in range(width.to_int()):
            above = _written(old, index, numbers) - (0 if new is None else _written(new, index, {}))
            if not above.is_Integer:
                raise NetUnsupported("a phase that is no rational number at the counterexample")
            rows.append(int(above))
        out[k] = rows
    return out


def _written(pv: PhaseVector, index: int, numbers: Mapping[str, int]) -> sp.Expr:
    """The phase of ``pv`` at ``index`` in turns, not reduced; a value that is not rational is
    returned as NaN."""
    entry = pv.entries().get(index)
    turns = sp.Integer(0) if entry is None else entry.to_sympy_turns()
    if pv.rule is not None and index:
        turns += pv.rule.to_sympy_turns().xreplace({INDEX: sp.Integer(index)})
    turns = turns.subs({x: numbers[str(x)] for x in turns.free_symbols if str(x) in numbers})
    return turns if turns.is_Rational else sp.nan


def export_general_refutation(
    left: Diagram, right: Diagram, point: Mapping[str, object], name: str = "main"
) -> str:
    """The Lean source that refutes ``left = right`` at ``point``; NetUnsupported when a side has
    no export or the counterexample gives a value that is no whole number."""
    from archytaszx.semantics import kernel

    if left.family is None or right.family is None:
        raise NetUnsupported("a side without general boxes")
    if {*point} - {*left.family.counts, *left.family.dims}:
        raise NetUnsupported("a refutation at a value of a phase parameter")
    put = _values(left, right, point)
    out = RangeExport()
    a, c = out.fam(left), out.fam(right)
    if a.params != c.params or out.reals:
        raise NetUnsupported("two sides with different parameters")
    made = [unrolled(d, put) for d in (left, right)]
    turned = [_turns(f, u, put) for f, u in zip((left.family, right.family), made, strict=True)]
    pair = family_parts.plain_pair(made[0].diagram, made[1].diagram)
    source = kernel.lean(kernel.Refutation(*pair, {}))
    found = re.search(r"^theorem main :\n    ¬ Equal E 1 (N0) 1 (N1) := by\n", source, re.MULTILINE)
    if found is None or "sorry" in source or "NP" in source:
        raise NetUnsupported("a refutation of the expanded pair in another form")
    nets = _Export(lambda d: "")
    for k, d in enumerate(pair):
        made_net = nets.labelled(d)
        text = _net_def("", made_net.name, made_net.net)[-1].split("\n", 1)[1]
        if made_net.name != found.group(k + 1) or f"\n{text}\n" not in source:
            raise NetUnsupported("the expanded pair is written over other labels")
    space = out.leaf(source)
    calls = [f"({f.name} {' '.join(str(put[n]) for n in f.params)} (by gd))" for f in (a, c)]
    x, y = (out.fam(u.diagram, _kinds(call, u)) for call, u in zip(calls, made, strict=True))
    lemmas = [unroll_lemma(out, a, calls[0], x, made[0])]
    beta = out.beta
    lemmas.append(unroll_lemma(out, c, calls[1], y, made[1], beta))
    back = out.slots_back(made[0], x)
    env = f"{space}.E"
    ends = [
        out.net_lemma(f, d, nets, space, env, turns)
        for f, d, turns in zip((x, y), pair, turned, strict=True)
    ]
    slots = _cases(x.slots) if x.slots else ""
    same = f"rintro b {slots} <;> rfl" if x.slots else "exact fun _ h => h.elim"
    here = f"first | rfl | glab | (simp [{beta}, {back}] <;> omega)"
    undone = f"rintro b {slots} <;> ({here})" if x.slots else "exact fun _ h => h.elim"
    numbers = " ".join(str(put[n]) for n in a.params)
    done = "(by gd)"
    proof = (
        "by\n  intro H\n"
        f"  refine {space}.main (GFam.net_equal (s := 1) (t := 1) (δ := {back} {done})\n"
        f"    ({lemmas[0]} {done}) ({lemmas[1]} {done}) ?_ ({ends[0]} {done}) ({ends[1]} {done})\n"
        f"    ?_ ?_ (by decide) fun σ => ?_)\n"
        f"  · {undone}\n  · {_same_slots(x, y)}\n  · {same}\n"
        f"  · simpa using H {numbers} {done} σ"
    )
    out.decls.append(
        "/-- The two sides differ at some allowed counts and dimensions. -/\n"
        f"theorem {name} :\n    ¬ ∀ {out.binders(a.params, a.family.assumed)} (σ : Lab → ℕ),\n"
        f"      {a.call}.ev σ = {c.call}.ev σ := {proof}"
    )
    text = lean_text(out)
    try:
        read_back(text, name, (left, right), {lean: n for n, lean in a.params.items()}, True)
    except ReadBackError as exc:
        raise NetUnsupported(f"the file read back is not shown to be the pair: {exc}") from exc
    return text


__all__ = ["export_general_refutation"]
