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

"""The texts of two diagrams with general boxes, read in Lean and tied to an exported equation.

:func:`text_theorem` writes ``main_text : SameG [..] T0 T1``, or ``DifferG`` for a refutation: Lean
reads both texts and proves that the exported families are what they say (``GSrc.Means`` of
``ArchytasZX.ReadRange``). Each side is compared with the reading of
:mod:`~archytaszx.semantics.lean_range_text` before anything is written;
:class:`~archytaszx.semantics.lean_range_text.RangeUnread` names a form that has no proof.
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.algebra.phase import INDEX
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.general import Box, GeneralDiagram
from archytaszx.diagram.generators import (
    FOURIER_BOX,
    TRIANGLE,
    TRIANGLE_INVERSE,
    W_NODE,
    X_SPIDER,
    Z_SPIDER,
)
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.diagram.links import LinkError, Range, Wires, member
from archytaszx.diagram.ranges import (
    TRUE,
    Cond,
    Lin,
    Term,
    at_most,
    below,
    both,
    either,
    equal,
    negated,
    num,
    quotient,
    satisfiable,
    subst_cond,
    subst_term,
    var,
)
from archytaszx.semantics import lean_read as R
from archytaszx.semantics.box_ranges import as_ranges
from archytaszx.semantics.lean_range import _Alt, _cases, _Fam, _pick, nat, own_dim, prop
from archytaszx.semantics.lean_range_steps import RangeExport
from archytaszx.semantics.lean_range_text import (
    WORDS,
    Cd,
    Ex,
    Port,
    RangeUnread,
    Rg,
    Source,
    put,
    read_ranges,
    read_values,
)
from archytaszx.semantics.lean_range_text import Fam as Family_
from archytaszx.semantics.lean_text_scalar import Uncovered, closing_tactic

KINDS = {
    Z_SPIDER: "Z",
    X_SPIDER: "X",
    W_NODE: "W",
    FOURIER_BOX: "F",
    TRIANGLE: "T",
    TRIANGLE_INVERSE: "Ti",
}
STATED = (
    "main_text states that Lean reads the diagram texts T0 and T1 and that they mean the same "
    "tensor at every value their conditions allow"
)
"""What the line says of an export with the texts of general boxes."""
DIFFER = (
    "main_text states that Lean reads the diagram texts T0 and T1 and that at some values their "
    "conditions allow they mean different tensors"
)
"""What the line says of a refutation with the texts of general boxes."""
LEVELS = 16
"""The largest dimension whose phases are compared level by level."""
_SIGN = {"+": "add", "-": "sub", "*": "mul", "/": "div", "^": "pow"}
_POWER = re.compile(
    r"\((?P<of>.*)\) \^ (?:(?P<count>\([^()]*(?:\([^()]*\)[^()]*)*\))"
    r"|(?P<two>\((?P<n>\([^()]*\)) \* \((?P=n) - 1\) / 2\)))"
)
"""The scalar of a copy to the number of copies or of pairs."""
_ROOT = re.compile(r"\(\(Real\.sqrt \((\w+) : ℝ\) : ℂ\)\)")
"""The root of a name or of a number."""
_NONE = "fun _ h => absurd h List.not_mem_nil"


# -- the value that Lean reads ---------------------------------------------------------------------


def code(name: str) -> int:
    return int.from_bytes(name.encode(), "big")


def _token(word: str) -> str:
    """``word`` as the Lean lexer gives it."""
    c = stem = number = 0
    for a in word.encode():
        c = c * 256 + a
        if chr(a).isdigit():
            number = number * 10 + a - 48
        else:
            stem, number = c, 0
    return f".w {c} {stem} {number}"


def _name(word: str) -> int:
    return int(word[1:]) if word.startswith("#") else code(word)


def _ex(e: Ex) -> str:
    if e[0] == "num":
        return f"(.num {e[1]})"
    if e[0] == "var":
        return f"(.var {_name(e[1])})"
    if e[0] == "neg":
        return f"(.neg {_ex(e[1])})"
    if e[0] == "call":
        return f"(.call {code(e[1])} {_ex(e[2])})"
    return f"(.{_SIGN[e[0]]} {_ex(e[1])} {_ex(e[2])})"


def _cd(c: Cd) -> str:
    if c[0] == "tt":
        return ".tt"
    if c[0] in ("le", "lt", "eq"):
        return f"(.{c[0]} {_ex(c[1])} {_ex(c[2])})"
    return "(." + " ".join([c[0], *map(_cd, c[1:])]) + ")"


def _list(xs: Sequence[Any]) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def _port(p: Port) -> str:
    return f"⟨{code(p[0])}, {str(p[1]).lower()}, {p[2]}⟩"


def _rg(g: Rg) -> str:
    return f"⟨{_list([_name(x) for x in g.names])}, {_cd(g.cond)}⟩"


def _family(f: Family_) -> str:
    ends = [f"({_port(p)}, {_list([_ex(t) for t in terms])})" for p, terms in f.ends]
    return f"⟨{_list([_name(x) for x in f.names])}, {_cd(f.cond)}, {_list(ends)}⟩"


def literal(s: Source) -> str:
    """``s`` as the fields of a Lean ``GSrc``."""
    nodes = [
        f"⟨{code(n.name)}, .{n.kind}, {n.ins}, {n.outs}, {_ex(n.dim)}, "
        f"{_list([f'({_token(k)}, {_ex(e)})' for k, e in n.phases])}⟩"
        for n in s.nodes
    ]
    rows: dict[str, Sequence[Any]] = {
        "nodes": nodes,
        "home": [_rg(g) for g in s.home],
        "legs": [f"({_port(p)}, {_rg(g)})" for p, g in s.legs],
        "links": [_family(f) for f in s.links],
        "slots": [_family(f) for f in s.slots],
        "given": [_cd(c) for c in s.given],
        "vals": [f"({code(x)}, {v})" for x, v in s.values],
        "dims": [code(x) for x in s.dims],
        "scal": [_ex(e) for e in s.scalars],
        "cops": [
            f"⟨{_ex(c.scalar)}, {_ex(c.count)}, {'true' if c.pair else 'false'}⟩" for c in s.copies
        ],
    }
    return "\n".join(f"  {k} := {_list(v)}" for k, v in rows.items())


# -- terms, conditions and phases over Lean names --------------------------------------------------

Names = Mapping[str, str]


def _int(e: Ex, names: Names) -> str:
    """The whole number ``e``, names as whole numbers."""
    if e[0] == "num":
        return f"({e[1]} : ℤ)"
    if e[0] == "var":
        return names[e[1]]
    if e[0] == "neg":
        return f"(-{_int(e[1], names)})"
    a, b = _int(e[1], names), _int(e[2], names)
    return f"({a} ^ Int.toNat {b})" if e[0] == "^" else f"({a} {e[0]} {b})"


def _real(e: Ex, names: Names) -> str:
    if e[0] == "num":
        return f"(({e[1]} : ℕ) : ℝ)"
    if e[0] == "var":
        return f"(({names[e[1]]} : ℤ) : ℝ)"
    if e[0] == "neg":
        return f"(-{_real(e[1], names)})"
    second = _int(e[2], names) if e[0] == "^" else _real(e[2], names)
    return f"({_real(e[1], names)} {e[0]} {second})"


def _prop(c: Cd, names: Names) -> str:
    if c[0] == "tt":
        return "True"
    if c[0] == "no":
        return f"(¬{_prop(c[1], names)})"
    if c[0] in ("and", "or"):
        sign = "∧" if c[0] == "and" else "∨"
        return f"({_prop(c[1], names)} {sign} {_prop(c[2], names)})"
    sign = {"le": "≤", "lt": "<", "eq": "="}[c[0]]
    return f"({_int(c[1], names)} {sign} {_int(c[2], names)})"


def _lin(e: Ex) -> Lin:
    if e[0] == "num":
        return num(int(e[1]))
    if e[0] == "var":
        return var(e[1])
    if e[0] == "neg":
        return _lin(e[1]) * -1
    if e[0] == "/":
        return quotient(_lin(e[1]), int(e[2][1]), False)
    if e[0] == "-" and e[2] == ("*", ("/", e[1], e[2][-1]), e[2][-1]):
        return quotient(_lin(e[1]), int(e[2][-1][1]), True)
    a, b = _lin(e[1]), _lin(e[2])
    if e[0] == "*":
        return b * a.const if a.is_number else a * b.const
    return a + b if e[0] == "+" else a - b


def _cond(c: Cd) -> Cond:
    if c[0] == "tt":
        return TRUE
    if c[0] == "no":
        return negated(_cond(c[1]))
    if c[0] in ("and", "or"):
        return (both if c[0] == "and" else either)(_cond(c[1]), _cond(c[2]))
    make = {"le": at_most, "lt": below, "eq": equal}[c[0]]
    return make(_lin(c[1]), _lin(c[2]))


def _symbolic(e: Ex, symbols: Mapping[str, Any]) -> Any:
    if e[0] == "num":
        return sp.Integer(int(e[1]))
    if e[0] == "var":
        return symbols[e[1]]
    if e[0] == "neg":
        return -_symbolic(e[1], symbols)
    a, b = _symbolic(e[1], symbols), _symbolic(e[2], symbols)
    return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: a / b}.get(
        e[0], lambda: a**b
    )()


def _exponents(e: Ex) -> list[Ex]:
    """The exponents in ``e``, each once."""
    inner = [x for part in e[1:] if isinstance(part, tuple) for x in _exponents(part)]
    return list(dict.fromkeys([*([e[2]] if e[0] == "^" else []), *inner]))


def _by(statement: str) -> str:
    """The proof of a linear ``statement``."""
    return "trivial" if statement == "True" else f"(show {statement} by omega)"


def _guard(statement: str) -> str:
    return "trivial" if statement == "True" else "by omega"


def _written(e: Ex) -> str:
    """The scalar ``e`` as a text."""
    if e[0] in ("num", "var"):
        return str(e[1])
    if e[0] == "neg":
        return f"(-{_written(e[1])})"
    if e[0] == "call":
        return f"{e[1]}({_written(e[2])})"
    return f"({_written(e[1])} {e[0]} {_written(e[2])})"


# -- one side --------------------------------------------------------------------------------------


@dataclass
class _Side:
    """A text read, next to the exported family that says the same."""

    out: RangeExport
    source: Source
    fam: _Fam
    at: int
    binders: str
    args: str
    given_values: dict[str, int]
    order: list[int] = field(default_factory=list)
    """The exported link of each link of the text."""

    def __post_init__(self) -> None:
        self.counts = {n: f"({v} : ℤ)" for n, v in self.given_values.items()}
        self.counts |= {n: f"({t} : ℤ)" for n, t in self.fam.params.items()}
        known = [equal(var(n), num(v)) for n, v in self.given_values.items()]
        self.assumed = both(self.fam.family.assumed, *known)
        self.check()

    # -- the comparison

    def ref(self, p: Port) -> PortRef:
        f = self.fam.family
        side = Direction.OUTPUT if p[1] else Direction.INPUT
        i = [name for name, _ in f.nodes].index(p[0])
        return PortRef(type(self.fam.refs[0].node_id)(i), side, p[2])

    def check(self) -> None:
        """RangeUnread unless the text and the family have the same parts in the same order, with
        equal ranges and terms."""
        f, s = self.fam.family, self.source
        mine = [(n.name, n.kind, n.ins, n.outs) for n in s.nodes]
        its = [
            (name, KINDS.get(n.generator_type), len(n.inputs), len(n.outputs))
            for name, n in f.nodes
        ]
        if mine != its:
            raise RangeUnread("the nodes of the diagram are not those of the text")
        if [self.ref(p) for p, _ in s.legs] != self.fam.refs:
            raise RangeUnread("the legs of the diagram are not those of the text")
        for g, alt in zip(
            [*s.home, *(g for _, g in s.legs)], [*self.fam.nodes, *self.fam.ports], strict=True
        ):
            self.same_range(g, alt, "a box")
        for n, (name, node) in zip(s.nodes, f.nodes, strict=True):
            size = _symbolic(n.dim, _Symbols()) - own_dim(node).to_sympy().xreplace(_PLAIN)
            if sp.simplify(size.subs(self.given_values)) != 0:
                raise RangeUnread(f"node {name}: another dimension than in the text")
        if len(s.links) != len(self.fam.links) or len(s.slots) != len(self.fam.items):
            raise RangeUnread("the wires of the diagram are not those of the text")
        for w in s.links:
            free = [j for j in range(len(self.fam.links)) if j not in self.order]
            j = next((j for j in free if self.same_wires(w, self.fam.links[j])), None)
            if j is None:
                raise RangeUnread("a link of the text is not one of the diagram in this form")
            self.order.append(j)
        for w, item in zip(s.slots, self.fam.items, strict=True):
            if not self.same_wires(w, item):
                raise RangeUnread("the boundary of the diagram is not that of the text")

    def alike(self, a: Cond, b: Cond) -> bool:
        return not (
            satisfiable(self.assumed, a, negated(b)) or satisfiable(self.assumed, b, negated(a))
        )

    def same_range(self, g: Rg, alt: _Alt, what: str) -> None:
        if len(g.names) != len(alt.range.names):
            raise RangeUnread(f"{what} has other indices than in the text")
        names = {n: var(x) for n, x in zip(alt.range.names, g.names, strict=True)}
        if not self.alike(_cond(g.cond), subst_cond(alt.range.guard, names)):
            raise RangeUnread(f"{what} has another range than in the text")

    def same_wires(self, f: Family_, w: Wires[PortRef]) -> bool:
        if [self.ref(p) for p, _ in f.ends] != [p for p, _ in w.ends]:
            return False
        if len(f.names) != len(w.range.names):
            return False
        names = {n: var(x) for n, x in zip(w.range.names, f.names, strict=True)}
        for (_, mine), (_, its) in zip(f.ends, w.ends, strict=True):
            if [_lin(t) for t in mine] != [subst_term(t, names) for t in its]:
                return False
        return self.alike(_cond(f.cond), subst_cond(w.range.guard, names))

    # -- names

    def over(self, names: Sequence[str], letter: str = "v", cast: bool = True) -> dict[str, str]:
        """The Lean whole numbers of the names of a range and of the counts."""
        own = {x: f"{letter}{i}" for i, x in enumerate(names)}
        return {**self.counts, **{x: f"({v} : ℤ)" if cast else v for x, v in own.items()}}

    def label(self, e: tuple[Port, tuple[Ex, ...]], names: Names) -> list[str]:
        return [f"Int.toNat {_int(t, names)}" for t in e[1]]

    def leg(self, p: Port) -> int:
        return [q for q, _ in self.source.legs].index(p)

    @staticmethod
    def equal(mine: Sequence[str], its: Sequence[str]) -> str:
        """The proof that two labels of one family are equal."""
        out = "rfl"
        for a, b in zip(reversed(mine), reversed(its), strict=True):
            out = f"(congrArg₂ List.cons (show {a} = {b} by omega) {out})"
        return f"(lab_congr rfl {out} rfl)"

    # -- the fields of ``Means``

    def text(self) -> str:
        """The value read, the reading and the meaning of the side, as declarations."""
        i, fam = self.at, self.fam
        names = _list([code(n) for n in fam.params if n not in self.given_values])
        pairs = _pairs(fam.params, self.given_values)
        self.values = f"env ({pairs} ++ G{i}.vals)"
        fields = "".join(
            f"  {name} := by\n{body}"
            for name, body in (
                ("given", self.given()),
                ("vals", self.vals()),
                ("dims", self.dims()),
                ("levels", self.levels()),
                ("legs", self.legs()),
                ("fams", self.fams()),
                ("port", self.port()),
                ("link", self.link()),
                ("slot", self.slot()),
                ("node", self.node()),
                ("node_onto", self.onto()),
                ("met", self.met()),
                ("once", self.once()),
            )
        )
        return (
            f"abbrev G{i} : GSrc where\n{literal(self.source)}\n\n"
            f"theorem read{i} : readG {names} T{i}.toList = some G{i} :=\n"
            f"  readG_of chars{i} lexed{i} krfl krfl\n\n"
            f"theorem means{i} {self.binders} :\n    G{i}.Means ({self.values})\n"
            f"      ({fam.name} {self.args}) where\n{fields}"
        )

    def scaled(self, scalar: str) -> str:
        """The theorem that the text's scalar is ``scalar``, empty for 1."""
        i, copies = self.at, self.source.copies
        env = f"({_pairs(self.fam.params, self.given_values)} ++ G{i}.vals)"
        head = f"theorem scaled{i} {self.binders} :\n    G{i}.Scaled {env} {_one(scalar)} := by\n"
        first, *each = _factors(scalar) if copies else [scalar]
        if len(each) != len(copies):
            raise RangeUnread("the scalars of the copies are not those of the text")
        rows = f"  have a : G{i}.Line {env} {_one(first)} :=\n    {self.line(first)}\n"
        if not copies:
            return f"{head}{rows}  exact a.scaled rfl"
        proof = "copied_nil"
        for c, factor in reversed([*zip(copies, each, strict=True)]):
            found = _POWER.fullmatch(factor)
            if found is None or bool(found["two"]) != c.pair:
                raise RangeUnread(f"the factor {factor} is not one of the copies of a box")
            count = f"Int.toNat {_int(c.count, self.counts)}"
            same = f"show {count} = {found['n']} by omega"
            number = f"by show {count} = {found['count']}; omega"
            if c.pair:
                number = (
                    f"by show Nat.choose ({count}) 2 = {found['two']}; "
                    f"rw [{same}, Nat.choose_two_right]"
                )
            proof = f"copied_cons {self.closes(c.scalar, found['of'])}\n      ({number}) ({proof})"
        return f"{head}{rows}  exact ⟨_, _, a, {proof},\n    by simp only [mul_assoc, mul_one]⟩"

    def line(self, scalar: str) -> str:
        """The proof that the line ``scalar`` says ``scalar``."""
        if not self.source.scalars:
            if scalar not in ("", "1"):
                raise RangeUnread("a scalar that the text does not give")
            return "scaled_none rfl"
        return f"scaled_one rfl {self.closes(self.source.scalars[0], scalar)}"

    def closes(self, e: Ex, scalar: str) -> str:
        """The proofs that ``e`` has a value without a divisor 0, and that it is ``scalar``."""
        values = {**self.fam.params, **{n: str(v) for n, v in self.given_values.items()}}
        pairs = [(code(n), values[n]) for n in values if n not in self.given_values]
        pairs += [(code(n), str(v)) for n, v in self.source.values]
        least = [n for n in values if not satisfiable(self.assumed, below(var(n), num(1)))]
        if not R._safe_for_all(e, least, None):
            raise RangeUnread("a scalar with a divisor or a power of what may be 0")
        open_ = {t: n for n, t in self.fam.params.items() if n not in self.given_values}
        text = _written(put(e, {n: ("num", v) for n, v in self.given_values.items()}))
        try:
            goal = _ROOT.sub(r"(rt \1)", scalar) or "(1 : ℂ)"
            tactic = closing_tactic([(text, "1")], goal, open_, least, False)
        except Uncovered as exc:
            raise RangeUnread(f"the scalar {text} is of a form that is not covered: {exc}") from exc
        if goal != (scalar or "(1 : ℂ)"):
            roots = "simp only [rt, Nat.cast_ofNat]"
            tactic = f"rw [show {scalar} = {goal} by {roots}]; {tactic}"
        known = _list([code(n) for n in least])
        refused = f"show ({known} : List ℕ).any (Nat.beq {{}}) = true from h"
        above = [
            f"have h{code(n)} : 0 < {values[n]} := (by omega)" for n in least if n in open_.values()
        ]
        tactic = "; ".join([*above, tactic])
        rows = _NONE
        for c, v in reversed(pairs):
            shown = (
                f"show 0 < {v} by omega"
                if c in map(code, least)
                else f"absurd ({refused.format(c)}) (by decide)"
            )
            rows = f"List.forall_mem_cons.2 ⟨fun h => {shown}, {rows}⟩"
        closed = _ex(put(e, {n: ("num", v) for n, v in values.items()}))
        listed = _list([f"({c}, {v})" for c, v in pairs])
        return (
            f"(P := {known}) (f := {closed}) (s := {_one(scalar)})\n"
            f"    (show Pos _ {listed} from pos_of ({rows}))\n"
            f"    (by decide +kernel) rfl (by {tactic})"
        )

    def given(self) -> str:
        if not self.source.given:
            return "    intro c h; cases h\n"
        rows = "".join(f"    · {_exact(_prop(c, self.counts))}\n" for c in self.source.given)
        return f"    intro c h; fin_cases h\n{rows}"

    def vals(self) -> str:
        rows = "    · rfl\n" * len(self.source.values)
        return f"    intro v h; fin_cases h\n{rows}" if rows else "    intro v h; cases h\n"

    def dims(self) -> str:
        rows = "".join(f"    · exact {_by(f'1 ≤ {self.counts[x]}')}\n" for x in self.source.dims)
        return f"    intro c h; fin_cases h\n{rows}" if rows else "    intro c h; cases h\n"

    def levels(self) -> str:
        """Every level written is below the dimension of its node."""
        rows = _NONE
        for n in reversed(self.source.nodes):
            row = _NONE
            for level, _ in reversed(n.phases):
                shown = "Or.inl rfl"
                if level.isdigit() and int(level):
                    size = _symbolic(n.dim, _Symbols())
                    if not (n.dim[0] in ("num", "var")) or satisfiable(
                        self.assumed, below(_lin(n.dim), num(int(level) + 1))
                    ):
                        raise RangeUnread(f"node {n.name}: level {level} can be past {size}")
                    stated = f"({level} : ℤ) < {_int(n.dim, self.counts)}"
                    shown = f"Or.inr (show {stated} by omega)"
                row = f"List.forall_mem_cons.2 ⟨{shown}, {row}⟩"
            rows = f"List.forall_mem_cons.2 ⟨{row}, {rows}⟩"
        return f"    exact {rows}\n"

    def least(self, terms: Sequence[str]) -> str:
        out = _NONE
        for t in reversed(terms):
            out = f"List.forall_mem_cons.2 ⟨show 0 ≤ {t} by omega, {out}⟩"
        return out

    def bound(self, names: Sequence[str], cond: Cd, body: str) -> str:
        own = self.over(names, cast=False)
        intro = " ".join(f"v{i}" for i in range(len(names)))
        return (
            f"    · intro {intro} h\n      have h : {_prop(cond, own)} := h\n      exact {body}\n"
        )

    def legs(self) -> str:
        rows = "".join(
            self.bound(g.names, g.cond, self.least([f"v{i}" for i in range(len(g.names))]))
            for _, g in self.source.legs
        )
        return f"    intro g h; fin_cases h\n{rows}"

    def fams(self) -> str:
        rows = ""
        for f in self.families:
            own = self.over(f.names, cast=False)
            ends = _NONE
            for _, terms in reversed(f.ends):
                each = self.least([_int(t, own) for t in terms])
                ends = f"List.forall_mem_cons.2 ⟨{each}, {ends}⟩"
            first = self.least([f"v{i}" for i in range(len(f.names))])
            rows += self.bound(f.names, f.cond, f"⟨{first}, {ends}⟩")
        return f"    intro g h; fin_cases h\n{rows}" if rows else "    intro g h; cases h\n"

    @property
    def families(self) -> list[Family_]:
        return [*self.source.links, *self.source.slots]

    @staticmethod
    def mine(i: int, inner: str) -> str:
        """Alternative ``i`` of a relation of the text."""
        out = f"Or.inl {inner}"
        for _ in range(i):
            out = f"Or.inr ({out})"
        return f"({out})"

    @staticmethod
    def vs(names: Sequence[str], letter: str = "v") -> list[str]:
        return [f"{letter}{i}" for i in range(len(names))]

    def forward(
        self, ranges: Sequence[tuple[Sequence[str], Cd]], form: str, body: list[str]
    ) -> str:
        """Cases over the alternatives of the text; ``form`` is the pattern after the indices."""
        cases = ["⟨" + ", ".join([*self.vs(names), form]) + "⟩" for names, _ in ranges]
        head = " | ".join([*cases, "h"])
        rows = ""
        for (names, cond), one in zip(ranges, body, strict=True):
            stated = _prop(cond, self.over(names))
            rows += f"      · have h : {stated} := h\n        exact {one}\n"
        return f"({head})\n{rows}      · exact h.elim\n" if cases else "h\n      exact h.elim\n"

    def there(self, alts: Sequence[_Alt], i: int, terms: Sequence[str]) -> str:
        """Alternative ``i`` of the family at ``terms``."""
        guard = _guard(prop(alts[i].range.guard, {**self.fam.params, **alts[i].names}))
        return _pick(i, len(alts), "⟨" + ", ".join([*terms, "rfl", guard]) + "⟩")

    def port(self) -> str:
        legs, ports = self.source.legs, self.fam.ports
        ahead = [
            f"⟨{self.there(ports, i, self.vs(g.names))}, rfl, rfl, rfl⟩"
            for i, (_, g) in enumerate(legs)
        ]
        cases = self.forward([(g.names, g.cond) for _, g in legs], "rfl, h, rfl, rfl, rfl", ahead)
        rows = ""
        for i, (_, g) in enumerate(legs):
            guard = _by(_prop(g.cond, self.over(g.names)))
            own = ", ".join([*self.vs(g.names), "rfl", guard, "rfl", "rfl", "rfl"])
            rows += f"      · exact {self.mine(i, f'⟨{own}⟩')}\n"
        return (
            f"    intro p d n o\n    constructor\n    · rintro {cases}"
            f"    · rintro {_cases(ports, 'rfl, rfl, rfl')}\n{rows}"
        )

    def link(self) -> str:
        links, joins = self.source.links, self.fam.joins
        if not links:
            return "    intro k; exact Iff.rfl\n"
        ahead = []
        for i, f in enumerate(links):
            j = self.order[i]
            its = [self.fam.terms(joins[j], t) for _, t in self.fam.links[j].ends]
            same = [
                self.equal(self.label(e, self.over(f.names)), t)
                for e, t in zip(f.ends, its, strict=True)
            ]
            guard = _guard(prop(joins[j].range.guard, {**self.fam.params, **joins[j].names}))
            own = ", ".join([*self.vs(f.names), f"congrArg₂ Prod.mk {same[0]} {same[1]}", guard])
            ahead.append(_pick(j, len(joins), f"⟨{own}⟩"))
        cases = self.forward([(f.names, f.cond) for f in links], "h, rfl", ahead)
        rows = ""
        for j in range(len(joins)):
            i = self.order.index(j)
            f = links[i]
            its = [self.fam.terms(joins[j], t) for _, t in self.fam.links[j].ends]
            same = [
                self.equal(t, self.label(e, self.over(f.names)))
                for e, t in zip(f.ends, its, strict=True)
            ]
            guard = _by(_prop(f.cond, self.over(f.names)))
            pair = f"congrArg₂ Prod.mk {same[0]} {same[1]}"
            own = ", ".join([*self.vs(f.names), guard, pair])
            rows += f"      · exact {self.mine(i, f'⟨{own}⟩')}\n"
        back = f"    · rintro {_cases(joins)}\n{rows}"
        return f"    intro k\n    constructor\n    · rintro {cases}{back}"

    def slot(self) -> str:
        items, slots = self.source.slots, self.fam.slots
        if not items:
            return "    intro b p; exact ⟨fun h => h.elim, fun h => h.1.elim⟩\n"
        ahead, rows = [], ""
        for i, f in enumerate(items):
            its = self.fam.terms(slots[i], self.fam.items[i].ends[0][1])
            mine = self.label(f.ends[0], self.over(f.names))
            ahead.append(f"⟨{self.there(slots, i, self.vs(f.names))}, {self.equal(its, mine)}⟩")
            guard = _by(_prop(f.cond, self.over(f.names)))
            own = ", ".join([*self.vs(f.names), "rfl", guard, self.equal(its, mine)])
            rows += f"      · exact {self.mine(i, f'⟨{own}⟩')}\n"
        cases = self.forward([(f.names, f.cond) for f in items], "rfl, h, rfl", ahead)
        return (
            f"    intro b p\n    constructor\n    · rintro {cases}"
            f"    · rintro {_cases(slots, 'rfl')}\n{rows}"
        )

    def node(self) -> str:
        home, nodes = self.source.home, self.fam.nodes
        cases = [", ".join([*self.vs(g.names), "rfl, h, rfl"]) for g in home]
        rows = ""
        for i, g in enumerate(home):
            stated = _prop(g.cond, self.over(g.names))
            rows += f"    · have h : {stated} := h\n"
            here = self.there(nodes, i, self.vs(g.names))
            if self.source.nodes[i].kind in "ZX":
                rows += f"      refine ⟨{here}, rfl, fun k _ => ?_⟩\n{self.phase(i)}"
            else:
                rows += f"      exact ⟨{here}, rfl⟩\n"
        head = " | ".join([*(f"⟨{c}⟩" for c in cases), "h"])
        return f"    rintro n k ({head})\n{rows}    · exact h.elim\n"

    def phase(self, i: int) -> str:
        """The proof that the phase of node ``i`` at the level ``k`` is that of the text."""
        node, (name, its) = self.source.nodes[i], self.fam.family.nodes[i]
        if not node.phases:
            if its.phase is not None and not its.phase.is_zero:
                raise RangeUnread(f"node {name}: a phase that the text does not give")
            return "      rfl\n"
        g = self.source.home[i]
        rename = dict(zip(self.fam.nodes[i].range.names, g.names, strict=True))
        plain = {x: sp.Symbol(y) for x, y in rename.items()}
        names = self.over(g.names)
        level, first = node.phases[0]
        powers = self.powers(i)
        first_step = f"      {powers}\n" if powers else ""
        if its.phase is None:
            raise RangeUnread(f"node {name}: a phase that the diagram does not have")

        def read(turns: Any) -> Any:
            to = {x: plain.get(str(x), sp.Symbol(str(x))) for x in turns.free_symbols if x != INDEX}
            return turns.xreplace(to).subs(self.given_values)

        if not level.isdigit():
            rule = its.phase.rule
            symbols = _Symbols({level: INDEX})
            mine = _symbolic(first, symbols).subs(self.given_values)
            size = its.phase.dim
            if rule is None and size.is_concrete and size.to_int() <= LEVELS:
                at = {int(k): read(p.to_sympy_turns()) for k, p in its.phase.entries().items()}
                said = _real(first, {**names, level: "((k : ℕ) : ℤ)"})
                turns = "0"
                for at_level in range(size.to_int()):
                    gap = sp.simplify(mine.subs(INDEX, at_level) - at.get(at_level, 0))
                    if not gap.is_integer or not gap.is_number:
                        raise RangeUnread(f"node {name}: another phase at level {at_level}")
                    turns = f"if k = {at_level} then {gap} else {turns}" if gap else turns
                return (
                    f"      refine ex_turn ({turns}) (show {said} = _ from ?_)\n{first_step}"
                    f"      have hk : k < {size.to_int()} := by assumption\n"
                    "      interval_cases k <;> first | (norm_num; done) | (norm_num; ring1)\n"
                )
            if rule is None or its.phase.entries() or not _zero(mine - read(rule.to_sympy_turns())):
                raise RangeUnread(f"node {name}: the phase of the diagram is in another form")
            if not _zero(mine.subs(INDEX, 0)):
                raise RangeUnread(f"node {name}: a phase that is not 0 at level 0")
            said = _real(first, {**names, level: "((k : ℕ) : ℤ)"})
            return (
                f"      refine congrArg ex (show {said} = _ from ?_)\n{first_step}"
                "      by_cases hk : k = 0\n"
                "      · subst hk; simp\n      · simp only [hk, ite_false]; push_cast; ring1\n"
            )
        if its.phase.rule is not None or level == "0":
            raise RangeUnread(f"node {name}: the phase of the diagram is in another form")
        there = {int(k): read(p.to_sympy_turns()) for k, p in its.phase.entries().items()}
        turns, said = "0", "0"
        for k, e in reversed(node.phases):
            gap = sp.simplify(
                _symbolic(e, _Symbols()).subs(self.given_values) - there.pop(int(k), sp.Integer(0))
            )
            if not gap.is_integer or not gap.is_number:
                raise RangeUnread(f"node {name}: another phase at level {k} than in the text")
            turns = f"if k = {k} then {gap} else {turns}"
            said = f"if k = {k} then {_real(e, names)} else {said}"
        if there:
            raise RangeUnread(f"node {name}: a phase that the text does not give")
        return (
            f"      refine ex_turn ({turns}) (show ({said} : ℝ) = _ from ?_)\n{first_step}"
            "      split_ifs <;> first | (push_cast; ring1) | (simp; done)\n"
        )

    def powers(self, i: int) -> str:
        """The rewriting of the exponents in the phases of node ``i`` to natural numbers."""
        node, g = self.source.nodes[i], self.source.home[i]
        names = self.over(g.names)
        plain = {**self.fam.params, **dict(zip(g.names, self.vs(g.names), strict=True))}
        plain |= {n: str(v) for n, v in self.given_values.items()}
        out = []
        for e in dict.fromkeys(x for _, value in node.phases for x in _exponents(value)):
            if satisfiable(self.assumed, _cond(g.cond), below(_lin(e), num(0))):
                raise RangeUnread(f"node {node.name}: a power that can have a negative exponent")
            out += [f"(show {_int(e, names)} = (({nat(_lin(e), plain)} : ℕ) : ℤ) by omega)"]
        return f"rw [{', '.join(f'{x}, zpow_natCast' for x in out)}]" if out else ""

    def onto(self) -> str:
        rows = "".join(
            f"    · exact ⟨_, {self.mine(i, f'⟨{x}⟩')}⟩\n"
            for i, x in enumerate(
                ", ".join([*self.vs(g.names), "rfl", _by(_prop(g.cond, self.over(g.names))), "rfl"])
                for g in self.source.home
            )
        )
        return f"    rintro n {_cases(self.fam.nodes)}\n{rows}"

    # -- every port copy is met once

    def ends(self) -> list[tuple[int, int, int]]:
        """The leg of each end of each family, as ``(leg, family, end)``."""
        return [
            (self.leg(p), i, e)
            for i, f in enumerate(self.families)
            for e, (p, _) in enumerate(f.ends)
        ]

    def met(self) -> str:
        rows = ""
        for leg, (p, g) in enumerate(self.source.legs):
            own = {x: f"v{i}" for i, x in enumerate(self.fam.ports[leg].range.names)}
            ways = [(i, e) for q, i, e in self.ends() if q == leg]
            rows += f"    · {self.meets(p, g, own, ways)}"
        return f"    rintro p {_cases(self.fam.ports)}\n{rows}"

    def meets(self, p: Port, g: Rg, own: dict[str, str], ways: list[tuple[int, int]]) -> str:
        """The family that meets a copy of the port ``p``, by the condition that holds."""
        here = {**self.fam.params, **{x: f"v{i}" for i, x in enumerate(g.names)}}
        apart = [f"·{x}" for x in g.names]
        names = {**here, **dict(zip(apart, self.vs(g.names), strict=True))}
        found = []
        for i, e in ways:
            f = self.families[i]
            ends = tuple((self.ref(q), tuple(_lin(t) for t in terms)) for q, terms in f.ends)
            rng = Range(tuple(var(x) for x in f.names), _cond(f.cond))
            try:
                cond, at = member(Wires("link", rng, ends), e, [var(x) for x in apart])
            except LinkError as exc:
                raise RangeUnread(f"the index of a link is not read off its end: {exc}") from exc
            found.append((i, e, cond, [at[x] for x in f.names]))
        guard = subst_cond(_cond(g.cond), dict(zip(g.names, map(var, apart), strict=True)))
        if not found or satisfiable(self.assumed, guard, *(negated(c) for _, _, c, _ in found)):
            raise RangeUnread(f"a copy of {p[0]}.{'out' if p[1] else 'in'}{p[2]} is on no wire")
        rows = [self.meeting(i, e, at, names, len(g.names)) for i, e, _, at in found]
        if len(rows) == 1:
            return f"exact {rows[0]}\n"
        stated = " ∨ ".join(prop(c, names) for _, _, c, _ in found)
        body = "".join(f"      · exact {r}\n" for r in rows)
        return f"rcases (by omega : {stated}) with {' | '.join('h' for _ in rows)}\n{body}"

    def meeting(self, i: int, e: int, at: Sequence[Term], names: Names, width: int) -> str:
        f = self.families[i]
        values = [nat(t, names) for t in at]
        over = {
            **self.counts,
            **{x: f"(({v} : ℕ) : ℤ)" for x, v in zip(f.names, values, strict=True)},
        }
        same = self.equal(self.vs(range(width)), self.label(f.ends[e], over))  # type: ignore[arg-type]
        inner = self.mine(e, f"⟨rfl, {same}⟩")
        proof = "⟨" + ", ".join([*values, _by(_prop(f.cond, over)), inner]) + "⟩"
        return f"⟨({i}, {_list(values)}, {e}), {self.mine(i, proof)}⟩"

    def once(self) -> str:
        if not self.families:
            return "    intro p y z h; exact h.elim\n"
        stated: list[str] = []
        first: list[str] = []
        second: list[str] = []
        for i, f in enumerate(self.families):
            over = self.over(f.names)
            ends = [
                f"(z = ({i}, {_list(self.vs(f.names))}, {e}) ∧ p = "
                f"({self.leg(p)}, {_list([f'Int.toNat {_int(t, over)}' for t in terms])}, []))"
                for e, (p, terms) in enumerate(f.ends)
            ]
            bound = f"∃ {' '.join(self.vs(f.names))} : ℕ, " if f.names else ""
            stated.append(f"({bound}{_prop(f.cond, over)} ∧ ({' ∨ '.join([*ends, 'False'])}))")
            for letter, held, one, rows in (("v", "h", "rfl", first), ("w", "g", "e", second)):
                here = " | ".join([*(f"⟨rfl, {one}⟩" for _ in f.ends), "q"])
                rows.append(f"⟨{', '.join([*self.vs(f.names, letter), held, f'({here})'])}⟩")
        ends_ = self.ends()
        out = (
            f"    have key : ∀ z p, G{self.at}.met ({self.values}) 0 "
            f"(G{self.at}.links ++ G{self.at}.slots) z p →\n        "
            + " ∨\n        ".join([*stated, "False"])
            + " := fun _ _ h => h\n    intro p y z hy hz\n"
            f"    rcases key y p hy with ({' | '.join([*first, 'q'])})\n"
        )
        for i, f in enumerate(self.families):
            for e in range(len(f.ends)):
                leg = next(q for q, j, k in ends_ if (j, k) == (i, e))
                out += f"    · rcases key z _ hz with ({' | '.join([*second, 'q'])})\n"
                for j, other in enumerate(self.families):
                    for k in range(len(other.ends)):
                        to = next(q for q, a, b in ends_ if (a, b) == (j, k))
                        out += f"      · {self.apart((leg, i, e), (to, j, k))}\n"
                    out += "      · exact q.elim\n"
                out += "      · exact q.elim\n"
            out += "    · exact q.elim\n"
        return out + "    · exact q.elim\n"

    def apart(self, a: tuple[int, int, int], b: tuple[int, int, int]) -> str:
        """Two ends that meet one port copy are the same end."""
        if a[0] != b[0]:
            return f"exact absurd (show {a[0]} = {b[0]} from congrArg Prod.fst e) (by decide)"
        same = a[1:] == b[1:]
        if same and not self.families[a[1]].names:
            return "rfl"
        lemmas = "Prod.mk.injEq, List.cons.injEq, and_true, true_and"
        width = len(self.source.legs[a[0]][1].names)
        if same:
            return f"simp only [{lemmas}] at e ⊢; omega"
        return f"simp only [{lemmas}] at e; omega" if width else "exfalso; omega"


class _Symbols(dict[str, Any]):
    """The symbol of each name."""

    def __missing__(self, name: str) -> Any:
        return sp.Symbol(name)


class _Plain(dict[Any, Any]):
    """Symbols without assumptions."""

    def get(self, key: Any, default: Any = None) -> Any:
        return sp.Symbol(str(key)) if isinstance(key, sp.Symbol) else default

    def __contains__(self, key: object) -> bool:
        return isinstance(key, sp.Symbol)

    def __getitem__(self, key: Any) -> Any:
        return sp.Symbol(str(key))


_PLAIN = _Plain()


def _zero(e: Any) -> bool:
    return bool(simplify(sp.expand(e)) == 0)


def _exact(statement: str) -> str:
    return f"exact {_by(statement)}"


# -- both sides ------------------------------------------------------------------------------------


def _string(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def text_theorem(
    out: RangeExport,
    pair: Sequence[_Fam],
    texts: Sequence[str],
    scalars: Sequence[str] = ("", ""),
    differ: bool = False,
) -> list[str]:
    """The declarations up to ``main_text`` for the theorem ``main`` of ``out`` about ``pair``
    with the factors ``scalars``, a refutation when ``differ``;
    :class:`RangeUnread` when a text or a side is not covered."""
    a, c = pair
    if out.reals:
        raise RangeUnread(f"the real parameter {next(iter(out.reals))} next to general boxes")
    if out.fixed:
        raise RangeUnread(WORDS)
    if a.params != c.params:
        raise RangeUnread("the two families have different parameters")
    sources, held = _read(a, texts)
    open_ = [n for n in a.params if n not in held]
    pair = a, c = (
        replace(a, params={n: str(held.get(n, t)) for n, t in a.params.items()}),
        replace(c, params={n: str(held.get(n, t)) for n, t in c.params.items()}),
    )
    assumed = subst_cond(a.family.assumed, {n: num(v) for n, v in held.items()})
    binders = out.binders({n: a.params[n] for n in open_}, assumed)
    args = out.args(a.params, "(by gd)" if held else "hp")
    factors = [_closed(s, a.params, held) for s in scalars]
    sides = [
        _Side(out, s, fam, i, binders, args, held)
        for i, (s, fam) in enumerate(zip(sources, pair, strict=True))
    ]
    dims = [[_slot_dims(fam) for fam in pair]]
    ways = [[w.ends[0][0].direction for w in fam.items] for fam in pair]
    if ways[0] != ways[1]:
        raise RangeUnread("boundary legs on other sides")
    if any(x != y for x, y in dims):
        raise RangeUnread("boundary legs of other dimensions on the two sides")
    if [len(x.names) for x in a.slots] != [len(x.names) for x in c.slots]:
        raise RangeUnread("boundary legs with other indices on the two sides")

    def slots(x: _Fam, y: _Fam) -> str:
        if not x.slots:
            return "fun h => h"
        rows = "".join(
            f"\n      · exact {sides[0].there(y.slots, i, alt.binders)}"
            for i, alt in enumerate(x.slots)
        )
        return f"by\n      rintro {_cases(x.slots)}{rows}"

    scaled = [side.scaled(s) for side, s in zip(sides, factors, strict=True)]
    named = _list([f'("{n}", {a.params[n]})' for n in open_])
    codes = "rfl"
    for _ in open_:
        codes = f"codes_cons (by decide +kernel) (by decide +kernel) ({codes})"
    own = out.args({n: a.params[n] for n in open_})
    equal_dims = "fun _ h => h.elim"
    if a.slots:
        rows = "".join("\n      · rfl" for _ in a.slots)
        equal_dims = f"by\n      rintro x {_cases(a.slots)}{rows}"
    equal_sides = equal_dims
    heads = [
        f"def T{i} : String := {_string(t)}\n\n"
        f"theorem chars{i} : T{i} = String.ofList (chars% T{i}) := krfl\n\n"
        f"abbrev L{i} : List Tok := lexed% T{i}\n\n"
        f"theorem lexed{i} : lex (chars% T{i}) 0 0 0 = L{i} := krfl"
        for i, t in enumerate(texts)
    ]
    first = set(R._WORD.findall(texts[0]))
    used = "".join(
        f"\n    · exact uses_{side} (uses_words (c := {code(n)}) chars{i} lexed{i} krfl)"
        for n in open_
        for i, side in ((0, "left") if n in first else (1, "right"),)
    )
    proof = f"main {args} σ"
    proof = proof if factors[0] else f"(one_mul _).trans ({proof})"
    proof = proof if factors[1] else f"({proof}).trans (one_mul _).symm"
    ending = f"fun σ => {proof}"
    head = (
        "/-- Lean reads both texts, and they mean the same tensor at every value the conditions "
        f"allow. -/\ntheorem main_text {binders} :\n    SameG {named} T0 T1 := by\n"
    )
    if differ:
        if held or any(factors):
            raise RangeUnread("a refutation of texts with a value or a scalar")
        ending = "σ, fun e => h (by rwa [one_mul, one_mul] at e)"
        head = (
            "/-- Lean reads both texts, and at some values the conditions allow their tensors "
            f"differ. -/\ntheorem main_text :\n    ∃ {binders}, DifferG {named} T0 T1 := by\n"
            f"  by_contra H\n  refine main fun {args} σ => by_contra fun h => "
            f"H ⟨{', '.join(own.split())}, ?_⟩\n"
        )
    stated = (
        f"{head}  refine ⟨{_pairs(a.params, held)}, {codes}, ?_,\n"
        f"    G0, G1, read0, read1, {a.name} {args}, {c.name} {args},\n"
        f"    means0 {own}, means1 {own}, fun x => ⟨?_, ?_⟩, ?_, ?_,\n"
        f"    {factors[0] or '1'}, {factors[1] or '1'}, scaled0 {own}, scaled1 {own},\n"
        f"    {ending}⟩\n"
        f"  · intro c h; fin_cases h{used}\n"
        f"  · exact {slots(a, c)}\n  · exact {slots(c, a)}\n  · exact {equal_dims}\n"
        f"  · exact {equal_sides}"
    )
    return ["open Read ReadG", *heads, *(side.text() for side in sides), *scaled, stated]


_MAIN = re.compile(
    r"^theorem main [^\n]* \(σ : Lab → ℕ\) :\n    (.*?)\((F\d+) [^\n]*?\)\.ev σ ="
    r"(?: |\n +)(.*?)\((F\d+) [^\n]*\)\.ev σ :=",
    re.MULTILINE,
)
_DIFFERS = re.compile(
    r"^theorem main :\n    ¬ ∀ [^\n]* \(σ : Lab → ℕ\),\n"
    r"      ()\((F\d+) [^\n]*?\)\.ev σ = ()\((F\d+) [^\n]*\)\.ev σ :=",
    re.MULTILINE,
)
_LARGEST = 1_700_000
_DEF = "@[reducible] noncomputable def "
_END = "\nend General\n"


def with_ranges_text(source: str, left: Diagram, right: Diagram, texts: Sequence[str]) -> str:
    """The export ``source`` of ``left = right`` with ``main_text`` about the two ``texts`` at its
    end; :class:`RangeUnread` when there is none."""
    equal, differ = _MAIN.search(source), _DIFFERS.search(source)
    stated = equal or differ
    if (
        stated is None
        or not source.endswith(_END)
        or (left.family is None) != (right.family is None)
    ):
        raise RangeUnread("an export that does not state both sides over index ranges")
    if re.search(r"^axiom ", source, re.MULTILINE):
        raise RangeUnread("the export rests on axioms")
    if any(b.copy_scalar is not None for d in (left, right) for b in _boxes(d)):
        raise RangeUnread("a scalar of the copies of a box")
    scalars = [x.removesuffix(" * ") for x in (stated[1], stated[3])]
    if left.family is None:
        scalars = [_factors(x)[0] for x in scalars]
    values = {str(x): v for d in (left, right) for x, v in d.parameters.items()}
    if left.family is None:
        left, right = _plain(left, texts[0]), _plain(right, texts[1])
    for sides in ((left, right), tuple(d.substitute(values) for d in (left, right))):
        out = RangeExport()
        out.name_reals(sides)
        out.name_sizes(sides)
        found = [
            _stated(out, d, name, source)
            for d, name in zip(sides, (stated[2], stated[4]), strict=True)
        ]
        pair = [fam for fam in found if fam is not None]
        if len(pair) == 2:
            break
    else:
        raise RangeUnread("the export states another form of the diagram than its text")
    text = "\n\n".join(text_theorem(out, pair, texts, scalars, equal is None))
    heads = "import ArchytasZX.ReadRangeScal\n"
    at = source.index("import ")
    whole = source[:at] + heads + source[at:].removesuffix(_END) + "\n" + text + "\n" + _END
    if len(whole) > _LARGEST:
        raise RangeUnread(
            f"with the texts the file has {len(whole)} characters, more than {_LARGEST}: "
            "Lean can need over 8 GB for it"
        )
    return whole


def with_ranges(source: str, left: Diagram, right: Diagram) -> tuple[str, str]:
    """What the export then states, and it: :func:`with_ranges_text` with the texts of ``left``
    and ``right`` without their comments, with ``dim d`` added where they lack it."""
    texts = [_bare(side) for side in (left, right)]
    sized = [_sized(text, side) for text, side in zip(texts, (left, right), strict=True)]
    added = " and ".join(f"T{i}" for i in (0, 1) if sized[i] != texts[i])
    plain = DIFFER if _DIFFERS.search(source) else STATED
    said = f"{plain}; the line dim d is added in {added}" if added else plain
    try:
        return said, with_ranges_text(source, left, right, sized)
    except RangeUnread as first:
        if sized == texts:
            raise
        try:
            return plain, with_ranges_text(source, left, right, texts)
        except RangeUnread:
            raise first from None


def _bare(side: Diagram) -> str:
    """The text of ``side`` without its comments."""
    from archytaszx.repl.blocktext import BlockTextError, source_text

    try:
        rows = [row.split("#", 1)[0].rstrip() for row in source_text(side).split("\n")]
    except BlockTextError as exc:
        raise RangeUnread(str(exc)) from exc
    text = "\n".join(rows).strip("\n") + "\n"
    if re.search(r"[^\n -~]", text):
        raise RangeUnread("the text has characters that Lean does not read")
    return text


def _sized(text: str, side: Diagram) -> str:
    """``text`` after a line ``dim d`` if it has no such line and still says ``side``."""
    from archytaszx.repl.blocktext import reads_as

    more = f"dim d\n{text}"
    given = re.search(r"(^|;)\s*dim\b", text, re.MULTILINE)
    return text if given or not reads_as(more, side) else more


def _plain(side: Diagram, text: str) -> Diagram:
    """The boxes of ``side`` as ranges, its nodes named as in ``text``."""
    side = side.copy()
    side.set_parameters({})
    try:
        out = as_ranges(side)
    except PathSumUnsupported as exc:
        raise RangeUnread(str(exc)) from exc
    family = out.family
    names = [str(x) for x in (*family.counts, *family.dims)]
    given = [x for x, _ in read_values(text)]
    nodes = read_ranges(text, [n for n in names if n not in given]).nodes
    if len(nodes) != len(family.nodes):
        raise RangeUnread("the nodes of the diagram are not those of the text")
    named = tuple((n.name, node) for n, (_, node) in zip(nodes, family.nodes, strict=True))
    return GeneralDiagram(replace(family, nodes=named), Scalar.one(), {})


def _boxes(side: Diagram) -> Sequence[Box]:
    return () if side.family is None else side.family.boxes


def _one(scalar: str) -> str:
    return f"({scalar})" if scalar else "1"


def _factors(product: str) -> list[str]:
    """The factors of ``(..) * (..) * ..``, without their brackets."""
    out, depth, at = [], 0, 0
    for i, ch in enumerate(product):
        depth += (ch == "(") - (ch == ")")
        if not depth and ch == ")":
            out.append(product[at + 1 : i])
            at = i + len(") * ")
    if " * ".join(f"({x})" for x in out) != product:
        raise RangeUnread("a scalar that is no product of the scalars of the text")
    return out


def _closed(scalar: str, params: Names, held: Mapping[str, int]) -> str:
    """The factor ``scalar`` of the theorem at the values ``held``."""
    for name, value in held.items():
        if name in params:
            scalar = re.sub(rf"(?<![\w.]){re.escape(params[name])}(?![\w'.])", str(value), scalar)
    return scalar


def _stated(out: RangeExport, d: Diagram, name: str, source: str) -> _Fam | None:
    """The family ``name`` of ``source`` if it is that of ``d``."""
    from archytaszx.semantics.kernel import unscaled

    if d.divisors:
        raise RangeUnread("a scalar with a divisor next to general boxes")
    fam = out.fam(unscaled(d))
    body = next(x for x in out.decls if x.startswith(f"{_DEF}{fam.name} "))
    same = body.replace(f"{_DEF}{fam.name} ", f"{_DEF}{name} ", 1) in source
    return replace(fam, name=name) if same else None


def _pairs(params: Names, held: Mapping[str, int]) -> str:
    """The codes of the open names with their values."""
    return _list([f"({code(n)}, {t})" for n, t in params.items() if n not in held])


def _read(a: _Fam, texts: Sequence[str]) -> tuple[list[Source], dict[str, int]]:
    """Both texts read, and the values of the names that both give one."""
    sources = []
    for text in texts:
        given = [x for x, _ in read_values(text)]
        sources.append(read_ranges(text, [n for n in a.params if n not in given]))
    held, other = (dict(s.values) for s in sources)
    if held != other:
        raise RangeUnread("a name with a value in one of the texts only")
    return sources, held


def _slot_dims(fam: _Fam) -> list[str]:
    """The dimension of each boundary item."""
    nodes = fam.family.nodes
    return [
        repr(nodes[int(p.node_id)][1].legs(p.direction)[p.index].dim)
        for p, _ in (w.ends[0] for w in fam.items)
    ]


__all__ = ["DIFFER", "STATED", "code", "literal", "text_theorem", "with_ranges", "with_ranges_text"]
