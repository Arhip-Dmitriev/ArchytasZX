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

"""Diagrams with general boxes written in Lean, for every count.

Each diagram becomes a ``GFam`` of ``ArchytasZX.RangeFam``: predicates on labels
``(family, numbers, words)``. :meth:`FamWriter.map_lemma` writes a renaming between two of them.
The witnesses are written out; what is left are linear facts for ``omega``.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import INDEX, PhaseVector
from archytaszx.diagram.family_moves import _draft
from archytaszx.diagram.general import Family
from archytaszx.diagram.generators import (
    DIM_BINDER,
    DIM_SPLITTER,
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
)
from archytaszx.diagram.graph import Diagram, Direction, Node, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.ranges import (
    FALSE,
    TRUE,
    Atom,
    Cond,
    Lin,
    Quot,
    Read,
    Term,
    Word,
    at_most,
    below,
    both,
    conjuncts,
    either,
    equal,
    holds,
    names_of,
    negated,
    num,
    satisfiable,
    var,
    words_of,
)
from archytaszx.semantics.defined import Defined, copy_conditions, needed_conditions
from archytaszx.semantics.lean_net import NetUnsupported, _Export
from archytaszx.semantics.lean_stated import Bound, Hypothesis, hypotheses, own_symbols, written
from archytaszx.semantics.lean_stated import Names as Stated

Names = Mapping[str, str]
"""The Lean term of each name."""


class WordText(str):
    """The Lean text of a word."""

    __slots__ = ()


# -- terms and conditions ------------------------------------------------------------------------


SAME = "refine congrArg (_) (funext fun k => congrArg ex ?_); gphase"
"""The proof that two copies of one spider have equal phases."""


WEIGHTS = 64
"""The largest number whose weighted spiders are exported coefficient by coefficient."""

COEFFICIENTS = (
    "a weighted spider of a symbolic dimension with a phase, or with a weight that is no polynomial"
)
"""The weighted spiders whose coefficient identities have no Lean proof."""


def _provable_weights(pv: PhaseVector) -> bool:
    """No phase, and weights of sums, products, whole powers and inverses of single names."""
    if pv.entries() or pv.rule is not None:
        return False
    return all(
        isinstance(x, (sp.Add, sp.Mul, sp.Symbol, sp.Rational))
        or (isinstance(x, sp.Pow) and x.exp.is_Integer and (x.exp > 0 or x.base.is_Symbol))
        for w in pv.weights().values()
        for x in sp.preorder_traversal(w.to_sympy())
    )


def weight_symbols(pv: PhaseVector) -> set[Any]:
    """The symbols of the weights of ``pv`` without its index."""
    rule = () if pv.weight_rule is None else (pv.weight_rule,)
    exprs = [w.to_sympy() for w in (*pv.weights().values(), *rule)]
    return set().union(*(e.free_symbols for e in exprs)) - {INDEX}


def _whole_turns(
    phase: PhaseVector, images: Names, other: PhaseVector | None, names: Names
) -> list[str]:
    """The whole turns, both signs, in the index ``k`` as Lean integers, by which ``phase`` at the
    Lean terms ``images`` of its indices differs from ``other``, whose indices ``names`` gives;
    none for a term that is no sum or product."""
    if other is None:
        return []
    back = {text: name for name, text in names.items()}

    def read(text: str) -> sp.Expr:
        plain = re.sub(r"\((\w+) : [ℤℕ]\)", r"\1", text.replace("Int.toNat", ""))
        held = {x: sp.Symbol(back.get(x, x)) for x in re.findall(r"[^\W\d]\w*", plain)}
        return sp.sympify(plain, locals=held)

    def turns(vector: PhaseVector) -> tuple[dict[int, sp.Expr], sp.Expr]:
        rule = vector.stored_rule
        listed = {k: e.to_sympy_turns() for k, e in vector.entries().items()}
        return listed, sp.Integer(0) if rule is None else rule.to_sympy_turns()

    def bare(e: sp.Expr, values: Mapping[str, sp.Expr]) -> sp.Expr:
        return e.xreplace(
            {x: values.get(x.name, sp.Symbol(x.name)) for x in e.free_symbols if x != INDEX}
        )

    here, there = turns(phase), turns(other)
    try:
        values = {n: read(t) for n, t in images.items()}
    except (sp.SympifyError, SyntaxError, TypeError, AttributeError):
        return []
    k = sp.Symbol("k")
    out: set[str] = set()
    pairs = [(here[0].get(i, 0), there[0].get(i, 0)) for i in {*here[0], *there[0]}]
    for one, two in (*pairs, (here[1], there[1])):
        gap = sp.expand(bare(sp.sympify(one), values) - bare(sp.sympify(two), {}))
        gap = gap.xreplace({INDEX: k})
        if gap == 0 or gap.free_symbols - {k} or not gap.is_polynomial(k):
            continue
        cs = sp.Poly(gap, k).all_coeffs()[::-1]
        if all(c.is_Integer for c in cs):
            for sign in (1, -1):
                out.add(" + ".join(f"({sign * c}) * (k : ℤ) ^ {e}" for e, c in enumerate(cs) if c))
    return sorted(out)


def same_phase(fam: _Fam, i: int) -> str:
    """A further way to prove the kind of node ``i``, when its phase reads an index or a count."""
    f, phase = fam.family, fam.family.nodes[i][1].phase
    read = {*f.indices, *f.counts, *(n for n, _ in f.readings)}
    return f" | ({SAME})" if phase is not None and phase.free_symbols & read else ""


def _is_nat(term: Lin) -> bool:
    """Whether every part of ``term`` is a natural number as written."""
    return (
        term.const >= 0
        and all(c > 0 for _, c in term.coeffs)
        and all(
            isinstance(a, str | Read) or (isinstance(a, Quot) and _is_nat(a.of))
            for a, _ in term.coeffs
        )
    )


def _atom(atom: Atom, names: Names, ints: bool) -> str:
    if isinstance(atom, str):
        if atom not in names:
            raise NetUnsupported(f"{atom} is no parameter of a part of the family")
        return f"({names[atom]} : ℤ)" if ints else names[atom]
    if isinstance(atom, Quot):
        inner = _sum(atom.of, names, ints)
        return f"({inner} {'%' if atom.rest else '/'} {atom.by})"
    text = _digit(atom.word, atom.at, names)
    return f"(({text} : ℕ) : ℤ)" if ints else text


def _digit(word: Word, at: Lin, names: Names) -> str:
    """The digit of ``word`` at ``at``, read through its steps as
    :func:`~archytaszx.diagram.ranges.satisfiable` does."""
    if not word.steps:
        text = names[word.name] if word.name else "([] : List ℕ)"
        if _is_nat(at):
            return f"(rd {text} {_sum(at, names, False)})"
        return f"(rdz {text} {_sum(at, names, True)})"
    step, low = word.steps[-1], word.before
    size, new = low.length, num(0)
    if step.kind == "rev":
        return _digit(low, size - 1 - at, names)
    if step.kind == "init":
        here = at_most(size - 1, at)
    elif step.kind == "tail":
        here = below(at, num(0))
    else:
        new = step.digit
        here = equal(at, {"put": step.at, "first": num(0), "last": size}[step.kind])
    if here.term.is_number:
        if holds(here, {}):
            return nat(new, names)
        return _digit(low, at + _SHIFT.get(step.kind, 0), names)
    rest = _digit(low, at + _SHIFT.get(step.kind, 0), names)
    return f"(if {prop(here, names)} then {nat(new, names)} else {rest})"


_SHIFT = {"first": -1, "tail": 1}


def _word(word: Word, names: Names) -> WordText:
    text = names[word.name] if word.name else "([] : List ℕ)"
    for step in word.steps:
        x = nat(step.digit, names)
        text = {
            "put": f"({text}.set {nat(step.at, names)} {x})",
            "first": f"({x} :: {text})",
            "last": f"({text} ++ [{x}])",
            "init": f"{text}.dropLast",
            "tail": f"{text}.tail",
            "rev": f"{text}.reverse",
        }[step.kind]
    return WordText(text)


def _sum(term: Lin, names: Names, ints: bool) -> str:
    parts = [
        _atom(a, names, ints) if c == 1 else f"{c if c > 0 else f'({c})'} * {_atom(a, names, ints)}"
        for a, c in term.coeffs
    ]
    if term.const or not parts:
        parts.append(str(term.const) if term.const >= 0 else f"({term.const})")
    return parts[0] if len(parts) == 1 else f"({' + '.join(parts)})"


def nat(term: Term, names: Names) -> str:
    """``term`` as a Lean natural number or word."""
    if isinstance(term, Word):
        return _word(term, names)
    if _is_nat(term):
        return _sum(term, names, False)
    text = _sum(term, names, True)
    return f"(Int.toNat {text})" if len(term.coeffs) != 1 or term.const else f"(Int.toNat ({text}))"


def _signs(term: Lin) -> tuple[Lin, Lin]:
    """``term`` as the difference of two terms without minus signs."""
    plus = Lin(max(term.const, 0), tuple((a, c) for a, c in term.coeffs if c > 0))
    minus = Lin(max(-term.const, 0), tuple((a, -c) for a, c in term.coeffs if c < 0))
    return plus, minus


def _pruned(cond: Cond) -> Cond:
    """A conjunction, the cases of its disjunctions that another part excludes left out."""
    if cond.kind != "and":
        return cond
    parts = [
        either(*(q for q in p.parts if negated(q) not in cond.parts)) if p.kind == "or" else p
        for p in cond.parts
    ]
    return FALSE if FALSE in parts else both(*parts)


def _folded(cond: Cond) -> Cond:
    """``cond`` without the parts that numbers settle or that no natural numbers meet."""
    if cond.kind in ("and", "or"):
        parts = [_folded(p) for p in cond.parts]
        if cond.kind == "and":
            return _pruned(both(*parts))
        return TRUE if TRUE in parts else either(*parts)
    plus, minus = _signs(cond.term)
    if not (_is_nat(plus) and _is_nat(minus)):
        return cond
    if (minus == Lin() and plus.const) or (cond.kind == "eq" and plus == Lin() and minus.const):
        return FALSE
    if plus == Lin() and not minus.coeffs and (cond.kind == "le" or minus == Lin()):
        return TRUE
    return cond


def prop(cond: Cond, names: Names) -> str:
    """``cond`` as a Lean proposition, shortened by :func:`_folded`."""
    short = _folded(cond)
    if short in (TRUE, FALSE) and cond not in (TRUE, FALSE):
        return "0 = 0" if short == TRUE else "1 ≤ 0"
    return _prop(short, names)


def _prop(cond: Cond, names: Names) -> str:
    """``cond`` as a Lean proposition, as it is."""
    if cond.kind in ("and", "or"):
        if not cond.parts:
            return "True" if cond.kind == "and" else "False"
        if cond.kind == "or" and any(p.kind == "and" and not p.parts for p in cond.parts):
            return "True"
        return (
            "("
            + {"and": " ∧ ", "or": " ∨ "}[cond.kind].join(_prop(p, names) for p in cond.parts)
            + ")"
        )
    plus, minus = _signs(cond.term)
    ints = not (_is_nat(plus) and _is_nat(minus))
    sign = "≤" if cond.kind == "le" else "="
    return f"{_sum(plus, names, ints)} {sign} {_sum(minus, names, ints)}"


def where_stated(assumed: Cond, names: Collection[str], left: Diagram, right: Diagram) -> Cond:
    """``assumed`` without the single values of the counts and dimensions ``names`` at which a
    side is undefined, those below a least value of ``assumed`` left out."""
    low = [b for b in _least(assumed) if b.relation == "≤"]
    points = [
        c.excluded for c in needed_conditions(left, right) if not any(b.implies(c) for b in low)
    ]
    parts = [
        at_most(num(1), var(x.name)) if v == 0 else negated(equal(var(x.name), num(int(v))))
        for x, v in (p for p in points if p is not None)
        if x.name in names and v >= 0
    ]
    return both(assumed, *parts)


def further(left: Diagram, right: Diagram, names: Stated) -> tuple[Stated, list[Hypothesis]]:
    """The conditions of the sides that :func:`where_stated` does not hold, as hypotheses
    ``h_def``, and the symbols only they read; a condition on an index of a box is stated for every
    copy."""
    families = [(d, d.family) for d in (left, right) if d.family is not None]
    indices = frozenset[str]().union(*(f.indices for _, f in families))
    more = own_symbols((left, right), names, ("σ", "hp"))
    known = {**names, **more}
    rest = [
        c
        for c in needed_conditions(left, right)
        if c.excluded is None or names.get(str(c.excluded[0].name), ("", ""))[1] != "ℕ"
    ]
    out = hypotheses([c for c in rest if not c.free_symbols & indices], known)
    for c in rest:
        if not c.free_symbols & indices:
            continue
        texts = [
            _at_copies(c, f.range_of(i), known)
            for d, f in families
            for i, own in copy_conditions(d)
            if own == c
        ]
        if texts and all(texts):
            said = " ∧ ".join(f"({t})" for t in dict.fromkeys(texts))
            out.append(Hypothesis(f"h_def{len(out)}", said, (c,)))
    return more, out


def _at_copies(c: Defined, rng: Range, known: Stated) -> str:
    """``∀ i_j : ℕ, guard → c`` over the indices of ``rng``, empty when one is a word or ``c``
    has no text."""
    if any(isinstance(v, Word) for v in rng.vars) or words_of(rng.guard):
        return ""
    own = {x: "i_" + re.sub(r"\W", "_", x.replace("·", "")) for x in rng.names}
    names = {**known, **{x: (t, "ℕ") for x, t in own.items()}}
    if len({t for t, _ in names.values()}) < len(names):
        return ""
    text = written(c, names)
    nats = {x: t for x, (t, kind) in names.items() if kind == "ℕ"}
    if not text or not names_of(rng.guard) <= nats.keys():
        return ""
    return f"∀ {' '.join(own.values())} : ℕ, {prop(rng.guard, nats)} → {text}"


def _least(assumed: Cond) -> Iterator[Bound]:
    """The conjuncts of ``assumed`` that are a least value or a value left out of one count."""
    for part in conjuncts(assumed):
        term = part.term
        if part.kind == "le" and len(term.coeffs) == 1:
            ((atom, factor),) = term.coeffs
            if isinstance(atom, str) and factor == -1 and term.const >= 0:
                yield Bound(atom, "≤", term.const)
        for name in names_of(part) if part.kind == "or" else ():
            low = part.parts[0].term
            value = 1 - low.const if isinstance(low, Lin) else -1
            if value > 0 and part == negated(equal(var(name), num(value))):
                yield Bound(name, "≠", value)


def held(word: Word, names: Names) -> str:
    """The length and the bound of the digits of a named word."""
    text = names[word.name]
    return f"{text}.length = {nat(word.size, names)} ∧ GBelow {nat(word.base, names)} {text}"


def _table(cases: Sequence[tuple[str, str]], rest: str, on: str = "p") -> str:
    return f"match {on} with " + "".join(f"| {a} => {b} " for a, b in cases) + f"| _ => {rest}"


def _pick(i: int, n: int, inner: str) -> str:
    """The proof ``inner`` of alternative ``i`` of ``n``."""
    out = inner if i == n - 1 else f"Or.inl {inner}"
    for _ in range(i):
        out = f"Or.inr ({out})"
    return f"({out})"


def _choice(ways: Sequence[tuple[str, str]]) -> str:
    """The value of the first condition that holds, the last one without a test."""
    out = ways[-1][1]
    for cond, value in reversed(ways[:-1]):
        out = f"(if {cond} then {value} else {out})"
    return out


def _through(i: int, n: int, lab: str) -> str:
    """The proof that a :func:`_choice` of ``n`` has its value ``i``."""
    out = f"(by {lab})"
    if i < n - 1:
        out = f"((ite_eq_left (by gd)).trans {out})"
    for _ in range(i):
        out = f"((ite_eq_right (by gd)).trans {out})"
    return out


NOWHERE = "(0, [], [])"
ENTRIES = {
    W_NODE: "GFam.gW {}",
    FOURIER_BOX: "fun a b _ => fou {} a b",
    TRIANGLE: "fun a b _ => tT a b",
    TRIANGLE_INVERSE: "fun a b _ => tTi a b",
}
"""The entry of a node by the sums of its legs, over its dimension."""
LISTED = (DIM_BINDER, DIM_SPLITTER)
"""Generators whose entry reads their legs one by one."""
LISTED_ENTRY = "(v.getD 0 0) (v.getD 1 0) (v.getD 2 0)"
"""The product leg and the two factors, by their places in the list of a kind."""
NO_LEG = "absurd hp (List.not_mem_nil)"


def own_dim(node: Node) -> Dim:
    """The dimension of a node with legs of one dimension, or of a phase vector without legs."""
    legs = (*node.inputs, *node.outputs)
    if legs:
        return legs[0].dim
    if node.phase is None:
        raise NetUnsupported("a spider without legs or phases in a general box")
    return node.phase.dim


def sizes(f: Family) -> set[str]:
    """The symbols of the dimensions of ``f`` that its ranges do not name."""
    dims = [leg.dim for _, node in f.nodes for leg in (*node.inputs, *node.outputs)]
    dims += [node.phase.dim for _, node in f.nodes if node.phase is not None]
    known = {*f.counts, *f.dims, *f.indices}
    return {str(x) for dim in dims for x in dim.free_symbols} - known


# -- one side ------------------------------------------------------------------------------------


@dataclass
class _Alt:
    """One family of labels: its range, its Lean index names and its label over them."""

    range: Range
    names: dict[str, str]
    label: str

    @property
    def binders(self) -> list[str]:
        return list(self.names.values())

    @property
    def words(self) -> list[Word]:
        """The indices that are words."""
        return [v for v in self.range.vars if isinstance(v, Word)]

    def stated(self, params: Names, on: str) -> str:
        """``on`` is a label of the family."""
        names = {**params, **self.names}
        parts = [held(w, names) for w in self.words]
        guard = " ∧ ".join([*parts, prop(self.range.guard, names)])
        bound = f"∃ {' '.join(self.binders)}, " if self.names else ""
        if any(f"({x} : ℤ)" in self.label for x in self.binders):
            typed = [(x, "List ℕ" if isinstance(x, WordText) else "ℕ") for x in self.binders]
            bound = f"∃ {' '.join(f'({x} : {kind})' for x, kind in typed)}, "
        return f"({bound}{on} = {self.label} ∧ {guard})"

    def pattern(self) -> str:
        return "⟨" + ", ".join([*self.binders, "rfl", "h"]) + "⟩"


@dataclass
class _Fam:
    """A diagram as a Lean ``GFam``: its alternatives of ports, links, slots and node copies."""

    family: Family
    params: dict[str, str]
    refs: list[PortRef]
    links: list[Wires[PortRef]]
    items: list[Wires[PortRef]]
    ports: list[_Alt]
    joins: list[_Alt]
    slots: list[_Alt]
    nodes: list[_Alt]
    call: str = ""
    name: str = ""

    def terms(self, alt: _Alt, terms: Sequence[Term]) -> list[str]:
        """Terms over the indices of ``alt`` in Lean."""
        return [nat(t, {**self.params, **alt.names}) for t in terms]


def _label(i: int, terms: Sequence[str]) -> str:
    numbers = [t for t in terms if not isinstance(t, WordText)]
    words = [t for t in terms if isinstance(t, WordText)]
    return f"({i}, [{', '.join(numbers)}], [{', '.join(words)}])"


def _alt(rng: Range, label: Callable[[dict[str, str]], str]) -> _Alt:
    names: dict[str, str] = {}
    for i, v in enumerate(rng.vars):
        names[str(v.name)] = WordText(f"y{i}") if isinstance(v, Word) else f"v{i}"
    return _Alt(rng, names, label(names))


def _cases(alts: Sequence[_Alt], extra: str = "") -> str:
    """The ``rintro`` pattern of a label of one of the families."""
    one = [a.pattern() for a in alts] or ["⟨⟩"]
    if extra:
        one = [f"⟨{p}, {extra}⟩" for p in one] if len(one) == 1 else one
    body = " | ".join(one)
    if len(one) != 1:
        body = f"({body})"
    if extra and len(one) != 1:
        return f"⟨{body}, {extra}⟩"
    return body


@dataclass
class _Map:
    """Where each family goes, as ``(target, terms)`` over the indices of the source, both ways."""

    ports: list[tuple[int, list[str]] | None]
    ports_back: list[tuple[int, list[str]]]
    nodes: list[tuple[int, list[str]] | None]
    nodes_back: list[tuple[int, list[str]]]
    links: list[tuple[int, list[str]] | None]
    links_back: list[tuple[int, list[str]]]
    slots: list[tuple[int, list[str]] | None]
    slots_back: list[tuple[int, list[str]]]
    groups: dict[int, list[int]] = field(default_factory=dict)
    """The slots of the source that one slot of the target stands for."""


class FamWriter:
    """Declarations of diagrams with general boxes and of renamings."""

    def __init__(self) -> None:
        self.decls: list[str] = []
        self.fams: dict[str, _Fam] = {}
        self.made = 0
        self.reals: dict[str, str] = {}
        self.sizes: tuple[str, ...] = ()
        self.beta = ""
        self.fixed: dict[str, Word] = {}
        self.heads: set[str] = set()

    def fresh(self, stem: str) -> str:
        self.made += 1
        return f"{stem}{self.made}"

    # -- contexts --------------------------------------------------------------------------------

    def params(self, f: Family) -> dict[str, str]:
        """The Lean names of the counts, the dimensions and the fixed words."""
        out: dict[str, str] = {}
        numbers = (*f.counts, *f.dims, *self.sizes)
        for n in (*(n for n in numbers if n not in self.fixed), *self.fixed):
            plain = "p_" + re.sub(r"\W", "_", n.replace("·", ""))
            while plain in out.values():
                plain += "'"
            out[n] = WordText(plain) if n in self.fixed else plain
        return out

    def binders(self, params: Names, assumed: Cond) -> str:
        reals = "".join(f"({n} : ℝ) " for n in self.reals.values())
        words = [w for n, w in self.fixed.items() if n in params]
        numbers = [t for t in params.values() if not isinstance(t, WordText)]
        lists = "".join(f"({params[w.name]} : List ℕ) " for w in words)
        named = f"({' '.join(numbers)} : ℕ) " if numbers else ""
        return f"{reals}{named}{lists}{self.assumption(params, assumed).printed()}"

    def assumption(self, params: Names, assumed: Cond) -> Hypothesis:
        """The hypothesis ``hp`` that the counts and words of ``params`` meet ``assumed``."""
        words = [w for n, w in self.fixed.items() if n in params]
        least = [at_most(num(1), var(n)) for n in self.sizes if n in params]
        assumed = both(assumed, *least)
        stated = " ∧ ".join([*(held(w, params) for w in words), _prop(_pruned(assumed), params)])
        return Hypothesis("hp", stated, tuple(_least(assumed)))

    def args(self, params: Names, proof: str = "hp") -> str:
        return " ".join([*self.reals.values(), *params.values(), proof])

    # -- one side --------------------------------------------------------------------------------

    def bound(self, assumed: Cond, ranges: Sequence[Range]) -> Lin:
        """A term above every index value, length and base."""
        names = sorted({n for r in ranges for n in _count_names(r)} - set(self.fixed))
        most = num(1)
        for _ in range(12):
            low = [(r, v) for r in ranges for v in r.vars if isinstance(v, Lin)]
            words = [(r, v) for r in ranges for v in r.vars if isinstance(v, Word)]
            low += [(r, t + 1) for r, v in words for t in (v.size, v.base)]
            if not any(satisfiable(assumed, r.guard, at_most(most, v)) for r, v in low):
                return most
            most = most * 2
            for n in names:
                most = most + var(n)
        raise NetUnsupported("no bound on an index of a general box")

    def finite(self, xs: Sequence[_Alt], fam: _Fam, size: int) -> str:
        """The labels of ``xs``, families below ``size``, are finitely many."""
        if not xs:
            return "Set.finite_empty.subset (fun _ h => h)"
        long = max(len(x.names) for x in xs)
        most = nat(self.bound(fam.family.assumed, [x.range for x in xs]), fam.params)
        tail = "refine ⟨by simp, ⟨by simp, ?_⟩, by simp, by simp⟩ <;> simp <;> omega"
        if not long:
            tail = "refine ⟨by simp, ⟨by simp, by simp⟩, by simp, by simp⟩"
        if any(x.words for x in xs):
            tail = (
                "refine ⟨by simp, ⟨by simp <;> omega, ?_⟩, by simp <;> omega, ?_⟩ <;> "
                "first | (simp <;> gom) | gwithin"
            )
            return (
                f"finite_labels {size} ({long} + {most}) {most} (by\n"
                f"      rintro p {_cases(xs)} <;> ({tail}))"
            )
        return f"finite_labels {size} {long} {most} (by rintro p {_cases(xs)} <;> {tail})"

    def fam(self, diagram: Diagram, kinds: Sequence[str] = ()) -> _Fam:
        """The declaration of ``diagram``, its nodes of the given ``kinds`` when there are any."""
        d = _draft(diagram)
        f = diagram.family
        assert f is not None
        if str(diagram.scalar.to_sympy()) != "1" or any(b.copy_scalar is not None for b in f.boxes):
            raise NetUnsupported("a scalar on a diagram with general boxes")
        varying = {*f.indices, *(n for n, _ in f.readings)}
        for _, node in f.nodes:
            for leg in (*node.inputs, *node.outputs):
                if varying & {str(x) for x in leg.dim.to_sympy().free_symbols}:
                    raise NetUnsupported("a wire dimension that depends on the index of its copy")
        params = self.params(f)
        refs = list(f.ports)
        pid = {ref: i for i, ref in enumerate(refs)}
        links: list[Wires[PortRef]] = [w for w in f.wires if w.kind == "link"]
        items: list[Wires[PortRef]] = [w for w in d.wires if w.kind != "link"]  # type: ignore[misc]

        def end(w: Wires[PortRef], k: int, names: dict[str, str]) -> str:
            ref, terms = w.ends[k]
            return _label(pid[ref], [nat(t, {**params, **names}) for t in terms])

        def own(i: int) -> Callable[[dict[str, str]], str]:
            return lambda q: _label(i, list(q.values()))

        def both_ends(w: Wires[PortRef]) -> Callable[[dict[str, str]], str]:
            return lambda q: f"({end(w, 0, q)}, {end(w, 1, q)})"

        out = _Fam(
            f,
            params,
            refs,
            links,
            items,
            [_alt(r, own(i)) for i, r in enumerate(f.ports.values())],
            [_alt(w.range, both_ends(w)) for w in links],
            [_alt(w.range, own(i)) for i, w in enumerate(items)],
            [_alt(f.range_of(h), own(i)) for i, h in enumerate(f.homes)],
        )
        self.declare(out, end, kinds)
        return out

    def kind(self, fam: _Fam, i: int) -> str:
        """The ``NK`` of node ``i`` over its indices."""
        f, alt = fam.family, fam.nodes[i]
        node = f.nodes[i][1]
        if node.generator_type not in (Z_SPIDER, X_SPIDER, *ENTRIES, *LISTED):
            raise NetUnsupported(f"a general box around {node.generator_type.name}")
        out = self.printer(fam, alt)
        if node.generator_type in LISTED:
            sizes = node.inputs if node.generator_type == DIM_BINDER else node.outputs
            s, t = (out.sym.render(leg.dim.to_sympy(), "ℕ", "ℕ") for leg in sizes)
            named = ", ".join(self.named_legs(fam, i))
            return f"NK.L [{named}] (fun v => tB {s} {t} {LISTED_ENTRY})"
        width = out.sym.render(own_dim(node).to_sympy(), "ℕ", "ℕ")
        if node.generator_type in ENTRIES:
            return f"NK.C ({ENTRIES[node.generator_type].format(width)})"
        letter = "Z" if node.generator_type == Z_SPIDER else "X"
        pv = node.phase
        if pv is not None and pv.is_weighted:
            if not {str(x) for x in weight_symbols(pv)} <= {*f.dims, *self.sizes}:
                raise NetUnsupported("a weight with an index, a count or a parameter")
            if pv.free_symbols & {*f.indices, *f.counts, *(n for n, _ in f.readings)}:
                raise NetUnsupported("a weighted spider whose phase reads an index or a count")
            if letter == "X" or pv.weight_rule is not None:
                raise NetUnsupported("a weighted X spider, or a weight for every index")
            if pv.dim.is_concrete and pv.dim.to_int() > WEIGHTS:
                raise NetUnsupported(f"a weighted spider of a dimension above {WEIGHTS}")
            if not own_dim(node).is_concrete and not _provable_weights(pv):
                raise NetUnsupported(COEFFICIENTS)
            return f"NK.{letter} {width} (fun k => {out.weights(pv)})"
        body = "0" if pv is None or pv.is_zero else out.phase_body(pv)
        return f"NK.{letter} {width} (fun k => ex ({body}))"

    def named_legs(self, fam: _Fam, i: int) -> list[str]:
        """The ports that the kind of node ``i`` names: of a binder or a splitter the product leg,
        then the two factors."""
        node, alt = fam.family.nodes[i][1], fam.nodes[i]
        if node.generator_type not in LISTED:
            return []
        own = {(r.direction, r.index): k for k, r in enumerate(fam.refs) if int(r.node_id) == i}
        one, two = Direction.OUTPUT, Direction.INPUT
        if node.generator_type != DIM_BINDER:
            one, two = two, one
        ports = [own[one, 0], own[two, 0], own[two, 1]]
        if any(len(fam.ports[k].binders) != len(alt.binders) for k in ports):
            raise NetUnsupported("a leg with a range of its own on a binder or splitter")
        return [_label(k, list(alt.names.values())) for k in ports]

    def legs_proof(self, fam: _Fam, i: int, tactic: str) -> str:
        """``fun p hp`` over the ports that the kind of node ``i`` names, each by ``tactic``."""
        named = self.named_legs(fam, i)
        if not named:
            return f"fun p hp => {NO_LEG}"
        return (
            f"fun p hp => by\n          change p ∈ [{', '.join(named)}] at hp\n"
            "          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
            f"          rcases hp with rfl | rfl | rfl <;> ({tactic})"
        )

    def printer(self, fam: _Fam, alt: _Alt | None = None) -> _Export:
        """A writer of dimensions and phases over the indices of ``alt``."""
        out = _Export(lambda d: "")
        out.sym.params.update(
            {n: (t, "ℕ") for n, t in fam.params.items() if not isinstance(t, WordText)}
        )
        out.sym.params.update({n: (t, "ℝ") for n, t in self.reals.items()})
        if alt is not None:
            out.sym.params.update(
                {n: (t, "ℕ") for n, t in alt.names.items() if not isinstance(t, WordText)}
            )
            for name, reading in fam.family.readings:
                if isinstance(reading, Lin) and names_in_scope(reading, fam, alt):
                    text = nat(reading, {**fam.params, **alt.names})
                    out.sym.params[name] = (f"({text} : ℕ)", "ℕ")
        return out

    def declare(
        self,
        fam: _Fam,
        end: Callable[[Wires[PortRef], int, dict[str, str]], str],
        kinds: Sequence[str] = (),
    ) -> None:
        f, params = fam.family, fam.params
        made = [self.kind(fam, i) for i in range(len(fam.nodes))]
        ports, nodes, slots = fam.ports, fam.nodes, fam.slots
        printer = self.printer(fam)

        def alts(xs: Sequence[_Alt], on: str) -> str:
            return " ∨ ".join(a.stated(params, on) for a in xs) or "False"

        owner = [int(r.node_id) for r in fam.refs]
        own = [
            (a.label, _label(owner[i], a.binders[: len(nodes[owner[i]].names)]))
            for i, a in enumerate(ports)
        ]
        dims = [
            (
                str(i),
                printer.sym.render(
                    f.nodes[owner[i]][1].legs(r.direction)[r.index].dim.to_sympy(), "ℕ", "ℕ"
                ),
            )
            for i, r in enumerate(fam.refs)
        ]
        outs = [
            (str(i), "true" if r.direction is Direction.OUTPUT else "false")
            for i, r in enumerate(fam.refs)
        ]
        size = max([len(fam.refs), len(nodes), len(slots), 1])

        def fin(xs: Sequence[_Alt]) -> str:
            return self.finite(xs, fam, size)

        def each(xs: Sequence[_Alt], one: Callable[[int, _Alt], str], on: str = "p") -> str:
            if not xs:
                return "fun _ h => h.elim"
            lines = "".join(f"\n    · exact {one(i, a)}" for i, a in enumerate(xs))
            return f"by\n    rintro {on} {_cases(xs)}{lines}"

        def port(ref: PortRef, terms: list[str]) -> str:
            i = fam.refs.index(ref)
            return _pick(i, len(ports), _proof(terms))

        def link(i: int, a: _Alt) -> str:
            w = fam.links[i]
            return "⟨" + ", ".join(port(ref, fam.terms(a, terms)) for ref, terms in w.ends) + "⟩"

        def held(i: int, a: _Alt) -> str:
            ref, terms = fam.items[i].ends[0]
            return port(ref, fam.terms(a, terms))

        def home(i: int, a: _Alt) -> str:
            node = owner[i]
            return _pick(node, len(nodes), _proof(a.binders[: len(nodes[node].names)]))

        def named(i: int, a: _Alt) -> str:
            own = [k for k, node in enumerate(owner) if node == i]
            ways = [f"exact {_pick(k, len(ports), _proof(a.binders))}" for k in own]
            return self.legs_proof(fam, i, f"first | {' | '.join(ways)}")

        body = [
            f"  S p := {alts(ports, 'p')}",
            f"  K k := {alts(fam.joins, 'k')}",
            f"  B b := {alts(slots, 'b')}",
            f"  N n := {alts(nodes, 'n')}",
            f"  dim p := {_table(dims, '0', 'p.1')}",
            f"  own p := {_table(own, NOWHERE)}",
            f"  out p := {_table(outs, 'false', 'p.1')}",
            "  slot b := "
            + _table(
                [(a.label, end(w, 0, a.names)) for a, w in zip(slots, fam.items, strict=True)],
                NOWHERE,
                "b",
            ),
            "  kind n := "
            + _table(
                [
                    (a.label, k)
                    for a, k in zip(
                        nodes,
                        [x or y for x, y in zip(kinds or made, made, strict=True)],
                        strict=True,
                    )
                ],
                "NK.L [] (fun _ => 1)",
                "n",
            ),
            f"  finS := {fin(ports)}",
            f"  finB := {fin(slots)}",
            f"  finN := {fin(nodes)}",
            f"  link := {each(fam.joins, link, 'k')}",
            f"  held := {each(slots, held, 'b')}",
            f"  home := {each(ports, home)}",
            f"  legs := {each(nodes, named, 'n')}",
        ]
        head = self.binders(params, f.assumed)
        text = f"{head} : GFam where\n" + "\n".join(body)
        if text in self.fams:
            fam.name, fam.call = self.fams[text].name, self.fams[text].call
            return
        fam.name = self.fresh("F")
        fam.call = f"({fam.name} {self.args(params, '(by gd)')})"
        self.fams[text] = fam
        self.decls.append(f"@[reducible] noncomputable def {fam.name} {text}")

    # -- renamings -------------------------------------------------------------------------------

    def moved(
        self,
        a: _Fam,
        i: int,
        c: _Fam,
        to: tuple[int, list[str]],
        back: Sequence[tuple[int, list[str]]],
    ) -> list[str]:
        """The proof that the phase of node ``i`` of ``a``, which reads its indices, is that of
        the node ``to`` of ``c``: each index rewritten to the term over the indices there."""
        phase, old, new = a.family.nodes[i][1].phase, a.nodes[i], c.nodes[to[0]]
        numbers = {n: t for n, t in old.names.items() if not isinstance(t, WordText)}
        if phase is None or not phase.free_symbols & numbers.keys():
            return []
        there = {n: f"({t})" for n, t in zip(new.binders, to[1], strict=True)}
        moves = [
            f"(show {x} = {over} by gd)"
            for n, x, over in zip(
                old.names,
                old.binders,
                [re.sub(r"\b[vy]\d+\b", lambda q: there[q.group()], x) for x in back[to[0]][1]],
                strict=True,
            )
            if n in numbers and not re.search(rf"\b{x}\b", over)
        ]
        if not moves:
            return [f"({SAME})"]
        move = f"simp only [{', '.join(moves)}]"
        images = {n: back[to[0]][1][k] for k, n in enumerate(old.names) if n in numbers}
        held = {**c.params, **new.names}
        turns = _whole_turns(phase, images, c.family.nodes[to[0]][1].phase, held)
        if turns:
            ways = " | ".join(f"exact GFam.ex_turn ({z}) (by greal)" for z in turns)
            split = f"split_ifs <;> first | exact congrArg ex (by greal) | {ways}"
            return [f"(refine congrArg (_) (funext fun k => ?_); {move} <;> {split})"]
        first, last = SAME.split("; ")
        return [f"({first}; {move} <;> {last})"]

    def named(self, params: Names, assumed: Cond, stem: str, cases: list[tuple[str, str]]) -> str:
        """A function on labels, applied to the parameters."""
        name = self.fresh(stem)
        self.decls.append(
            f"@[reducible] def {name} {self.binders(params, assumed)} : Lab → Lab := fun p =>\n"
            f"  {_table(cases, NOWHERE)}"
        )
        return name

    def map_lemma(
        self, a: _Fam, c: _Fam, m: _Map, source: str, place: str = "", beta: str = ""
    ) -> str:
        """``GFam.Map`` from ``source`` to ``c``, the name of the lemma; ``place`` lists the
        definitions that give the place of a label when ``source`` is a place of ``a``, ``beta``
        the map of slots when it is there already."""
        params, assumed = c.params, c.family.assumed

        def way(
            xs: Sequence[_Alt], to: Sequence[tuple[int, list[str]] | None]
        ) -> list[tuple[str, str]]:
            return [(x.label, _label(*t)) for x, t in zip(xs, to, strict=True) if t is not None]

        f = self.named(params, assumed, "f", way(a.ports, m.ports))
        g = self.named(params, assumed, "g", way(c.ports, m.ports_back))
        fn = self.named(params, assumed, "u", way(a.nodes, m.nodes))
        gn = self.named(params, assumed, "w", way(c.nodes, m.nodes_back))
        whole = way(c.slots, m.slots_back)
        for i, ks in m.groups.items():
            ways = [(prop(a.slots[k].range.guard, params), _label(k, [])) for k in ks]
            whole[i] = whole[i][0], _choice(ways)
        beta = beta or self.named(params, assumed, "b", whole)
        self.beta = beta
        args = self.args(params)
        name = self.fresh("m")
        extra = "e" if place else ""
        there = f"by first | rfl | glab | (simp [{place}] <;> omega)"
        two = "exact congrArg₂ Prod.mk (by first | rfl | glab) (by first | rfl | glab)"
        lab = f"(first | rfl | glab | {two} | (simp [{f}, {g}, {fn}, {gn}, {beta}] <;> omega))"

        def split(xs: Sequence[_Alt], on: str, own: bool) -> tuple[str, str]:
            if not xs:
                return (
                    f"rintro {on} h",
                    "\n    exact h.elim" if not own or not extra else "\n    exact h.1.elim",
                )
            return f"rintro {on} {_cases(xs, extra if own else '')}", ""

        def block(xs: Sequence[_Alt], on: str, own: bool, one: Callable[[int], str]) -> str:
            head, rest = split(xs, on, own)
            if rest:
                return f"  · {head}{rest}\n"
            lines = ""
            for i in range(len(xs)):
                text = one(i)
                if own and place:
                    dead = f"first | (exfalso; gom) | exact absurd e (by simp [{place}])"
                    text = dead if text == gone else f"simp [{place}] at e; {text}"
                lines += f"    · {text}\n"
            return f"  · {head}\n{lines}"

        gone = "exfalso; gom"
        inside = f", {there}" if extra else ""

        def proof(terms: Sequence[str]) -> str:
            return _proof(terms, lab)

        def into(i: int) -> str:
            t = m.ports[i]
            if t is None:
                return gone
            return (
                f"exact ⟨{_pick(t[0], len(c.ports), proof(t[1]))}, by {lab}, by {lab}, by {lab}, "
                f"by {lab}⟩"
            )

        def back(i: int) -> str:
            t = m.ports_back[i]
            here = _pick(t[0], len(a.ports), proof(t[1]))
            here = f"⟨{here}{inside}⟩" if extra else here
            return f"exact ⟨{here}, by {lab}⟩"

        def link(i: int) -> str:
            t = m.links[i]
            if t is None:
                return gone
            return f"exact Or.inl {_pick(t[0], len(c.joins), proof(t[1]))}"

        def link_back(i: int) -> str:
            t = m.links_back[i]
            here = _pick(t[0], len(a.joins), proof(t[1]))
            here = f"⟨{here}{inside}⟩" if extra else here
            return f"exact Or.inl {here}"

        def of_group(i: int) -> str:
            ks = m.groups[i]
            there = " ∨ ".join(prop(a.slots[k].range.guard, params) for k in ks)
            text = f"rcases (by gd : {there}) with {' | '.join('e0' for _ in ks)}"
            for n, k in enumerate(ks):
                text += (
                    f"\n      · have e1 : {beta} {args} {_label(i, [])} = {_label(k, [])} := "
                    f"{_through(n, len(ks), lab)}\n        rw [e1]\n"
                    f"        exact ⟨{_pick(k, len(a.slots), proof([]))}, by {lab}⟩"
                )
            return text

        def slot(i: int) -> str:
            if i in m.groups:
                return of_group(i)
            t = m.slots_back[i]
            here = _pick(t[0], len(a.slots), proof(t[1]))
            here = f"⟨{here}{inside}⟩" if extra else here
            return f"exact ⟨{here}, by {lab}⟩"

        def onto(i: int) -> str:
            t = m.slots[i]
            if t is None:
                return gone
            same = f"by {lab}"
            if t[0] in m.groups:
                ks = m.groups[t[0]]
                same = _through(ks.index(i), len(ks), lab)
            return f"exact ⟨{_label(*t)}, {_pick(t[0], len(c.slots), proof(t[1]))}, {same}⟩"

        def node(i: int) -> str:
            t = m.nodes[i]
            if t is None:
                return gone
            ways = [
                "rfl",
                f"(simp [{fn}, {f}, NK.map] <;> omega)"
                if self.named_legs(a, i)
                else f"(simp [{fn}, NK.map] <;> omega)",
                *self.moved(a, i, c, t, m.nodes_back),
            ]
            kind = f"(first | {' | '.join(ways)})"
            return f"exact ⟨{_pick(t[0], len(c.nodes), proof(t[1]))}, by {lab}, by {kind}⟩"

        def node_back(i: int) -> str:
            t = m.nodes_back[i]
            here = _pick(t[0], len(a.nodes), proof(t[1]))
            here = f"⟨{here}{inside}⟩" if extra else here
            return f"exact ⟨{here}, by {lab}⟩"

        self.decls.append(
            f"theorem {name} {self.binders(params, assumed)} :\n"
            f"    GFam.Map {source} {c.call} ({f} {args}) ({g} {args})\n"
            f"      ({fn} {args}) ({gn} {args}) ({beta} {args}) := by\n  constructor\n"
            + block(a.ports, "p", True, into)
            + block(c.ports, "p", False, back)
            + block(a.joins, "k", True, link)
            + block(c.joins, "k", False, link_back)
            + block(c.slots, "b", False, slot)
            + block(a.slots, "b", True, onto)
            + block(a.nodes, "n", True, node)
            + block(c.nodes, "n", False, node_back)
        )
        return name


def _proof(terms: Sequence[str], lab: str = "rfl") -> str:
    """A label of a family at ``terms``: its equation and its guard."""
    first = "rfl" if lab == "rfl" else f"by {lab}"
    return "⟨" + ", ".join([*terms, first, "by gd"]) + "⟩"


def names_in_scope(reading: Lin, fam: _Fam, alt: _Alt) -> bool:
    """Whether ``reading`` reads parameters and indices of ``alt`` only."""
    return names_of(reading) <= {*fam.params, *alt.names}


def _count_names(rng: Range) -> set[str]:
    words = [v for v in rng.vars if isinstance(v, Word)] + list(words_of(rng.guard))
    named = {w.name for w in words}
    read = names_of(rng.guard).union(*(names_of(t) for w in words for t in (w.size, w.base)))
    return set(read) - set(rng.names) - named
