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

"""Reads the two diagrams of a Lean file of general boxes back and compares them with a pair.

:func:`read_back` parses the statement of the main theorem and the two ``GFam`` it names. Ports,
links, boundary slots and nodes are compared family by family: conditions and index terms by
:func:`~archytaszx.diagram.ranges.satisfiable`, dimensions and phases as expressions.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator, Mapping, Sequence
from itertools import product
from typing import Any

import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra.branch import simplify
from archytaszx.algebra.phase import INDEX, PhaseVector
from archytaszx.diagram.general import Box, DigitSum, Family, reading_text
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
from archytaszx.diagram.graph import Diagram, Direction, Node, NodeId, PortRef
from archytaszx.diagram.links import Range, Wires
from archytaszx.diagram.ranges import (
    FALSE,
    TRUE,
    Cond,
    Lin,
    RangeError,
    Step,
    Term,
    Word,
    at_most,
    below,
    both,
    either,
    equal,
    names_of,
    negated,
    num,
    quotient,
    satisfiable,
    subst,
    subst_cond,
    var,
)
from archytaszx.semantics.boundary import mismatch
from archytaszx.semantics.lean_range import further, sizes, where_stated
from archytaszx.semantics.lean_stated import binders, typed

Tree = tuple[Any, ...]
"""A parsed Lean term: its head and its parts."""


class ReadBackError(Exception):
    """The Lean file does not state the pair, or is written in a way that is not read."""


# -- the parser ----------------------------------------------------------------------------------

_TOKEN = re.compile(r"\s*(\d+|[A-Za-zσℕℝℤℂ_][\w']*|=>|::|\+\+|⁻¹|[∃∧∨≤=+\-*/%^()\[\],:.|])")
_LEVELS = (("::", "++"), ("+", "-"), ("*", "/", "%"))
_FIELDS = {"getD": 2, "set": 2, "dropLast": 0, "tail": 0, "reverse": 0, "length": 0}
_CALLS = {"rd": 2, "rdz": 2, "GBelow": 2, "Int.toNat": 1, "ex": 1, "fou": 3, "tT": 2, "tTi": 2}
_CALLS |= {
    "Real.sqrt": 1,
    "Complex.exp": 1,
    "GFam.gW": 1,
    "NK.C": 1,
    "NK.Z": 2,
    "NK.X": 2,
    "NK.L": 2,
    "tB": 5,
    "rt": 1,
    "om": 1,
}


class _Parser:
    """Recursive descent over the Lean terms of a family."""

    def __init__(self, text: str) -> None:
        self.toks: list[str] = []
        at = 0
        while at < len(text.rstrip()):
            m = _TOKEN.match(text, at)
            if m is None:
                raise ReadBackError(f"unread text in the Lean file: {text[at : at + 40]!r}")
            self.toks.append(m.group(1))
            at = m.end()
        self.i = 0

    @property
    def now(self) -> str:
        return self.toks[self.i] if self.i < len(self.toks) else ""

    def take(self, *wanted: str) -> str:
        tok = self.now
        if not tok or (wanted and tok not in wanted):
            raise ReadBackError(f"{tok or 'the end'!r} in the Lean file, not {wanted}")
        self.i += 1
        return tok

    def all(self) -> Tree:
        """The whole text as one term."""
        out = self.prop()
        if self.now:
            raise ReadBackError(f"text after a term of the Lean file: {self.now!r}")
        return out

    def prop(self) -> Tree:
        """A disjunction of conjunctions of comparisons."""
        return self.several("∨", "or", lambda: self.several("∧", "and", self.compared))

    def several(self, sign: str, head: str, one: Callable[[], Tree]) -> Tree:
        out = [one()]
        while self.now == sign:
            self.take()
            out.append(one())
        return out[0] if len(out) == 1 else (head, *out)

    def compared(self) -> Tree:
        if self.now == "∃":
            self.take()
            names = []
            while self.now != ",":
                if self.now == "(":
                    self.take()
                    names.append(self.take())
                    self.take(":")
                    if self.take("ℕ", "List") == "List":
                        self.take("ℕ")
                    self.take(")")
                else:
                    names.append(self.take())
            self.take()
            return ("exists", tuple(names), self.prop())
        left = self.term(0)
        if self.now in ("=", "≤"):
            return (self.take(), left, self.term(0))
        return left

    def term(self, level: int) -> Tree:
        """Binary operators from ``level`` on; those of lists bind to the right."""
        if level == len(_LEVELS):
            return self.power()
        out = self.term(level + 1)
        while self.now in _LEVELS[level]:
            sign = self.take()
            out = (sign, out, self.term(level if level == 0 else level + 1))
        return out

    def power(self) -> Tree:
        if self.now == "-":
            self.take()
            return ("neg", self.power())
        out = self.call()
        if self.now == "^":
            self.take()
            out = ("^", out, self.power())
        return out

    def call(self) -> Tree:
        """A name with its arguments, or one closed term."""
        if self.now == "if":
            self.take()
            cond = self.prop()
            self.take("then")
            yes = self.term(0)
            self.take("else")
            return ("if", cond, yes, self.term(0))
        if self.now == "fun":
            self.take()
            names = []
            while self.now != "=>":
                names.append(self.take())
            self.take()
            return ("fun", tuple(names), self.term(0))
        name = self.now
        if re.match(r"[A-Za-z]", name):
            self.take()
            while self.now == "." and self.toks[self.i + 1] not in _FIELDS:
                self.take()
                name += "." + self.take()
            if name in _CALLS:
                return (name, *(self.closed() for _ in range(_CALLS[name])))
            return self.after(("name", name))
        return self.closed()

    def closed(self) -> Tree:
        """A term that needs no brackets as an argument."""
        tok = self.take()
        if tok.isdigit():
            return self.after(("num", int(tok)))
        if tok == "(":
            parts = [self.prop()]
            while self.now == ",":
                self.take()
                parts.append(self.prop())
            if self.now == ":" and len(parts) == 1:
                self.take()
                kind = self.take("ℕ", "ℤ", "ℝ", "ℂ", "List")
                if kind == "List":
                    self.take("ℕ")
                parts = [("cast", parts[0], kind)]
            self.take(")")
            return self.after(parts[0] if len(parts) == 1 else ("tuple", *parts))
        if tok == "[":
            items: list[Tree] = []
            while self.now != "]":
                items.append(self.term(0))
                if self.now != "]":
                    self.take(",")
            self.take()
            return ("list", *items)
        if re.match(r"[A-Za-z_σ]", tok):
            return self.after(("name", tok))
        raise ReadBackError(f"{tok!r} in the Lean file")

    def after(self, out: Tree) -> Tree:
        """The fields and the inverse sign after a closed term."""
        while self.now in (".", "⁻¹"):
            if self.take() == "⁻¹":
                out = ("inv", out)
                continue
            field = self.take(*_FIELDS)
            out = (field, out, *(self.closed() for _ in range(_FIELDS[field])))
        return out


def _parsed(text: str) -> Tree:
    return _Parser(text).all()


# -- terms and conditions ------------------------------------------------------------------------

Ways = list[tuple[Cond, Any]]
"""A value by cases."""


PLAIN_STEPS = {"dropLast": Step("init"), "tail": Step("tail"), "reverse": Step("rev")}
"""The steps of a word without a digit."""


class _Terms:
    """Numbers, words and conditions of the engine from Lean terms."""

    def __init__(self, names: Mapping[str, Term]) -> None:
        self.names = names

    def ways(self, parts: Sequence[Tree], put: Callable[..., Any]) -> Ways:
        """``put`` of the values of ``parts``, by cases."""
        return [
            (both(*(c for c, _ in row)), put(*(v for _, v in row)))
            for row in product(*(self.term(p) for p in parts))
        ]

    def term(self, t: Tree) -> Ways:
        """A natural number, an integer or a word."""
        head, *rest = t
        if head == "num":
            return [(TRUE, num(rest[0]))]
        if head == "name" and rest[0] in self.names:
            return [(TRUE, self.names[rest[0]])]
        if head == "cast" and rest[1] in ("ℕ", "ℤ", "List"):
            return self.term(rest[0])
        if head == "neg":
            return self.ways(rest, lambda a: num(0) - a)
        if head == "+":
            return self.ways(rest, lambda a, b: a + b)
        if head == "*" and rest[0][0] in ("num", "neg"):
            return self.ways(rest, lambda a, b: b * a.const)
        if head in ("/", "%") and rest[1][0] == "num" and rest[1][1] > 0:
            return [(c, quotient(v, rest[1][1], head == "%")) for c, v in self.term(rest[0])]
        if head == "Int.toNat":
            out: Ways = []
            for c, v in self.term(rest[0]):
                out += [(both(c, at_most(num(0), v)), v), (both(c, below(v, num(0))), num(0))]
            return out
        if head == "if":
            cond = self.cond(rest[0])
            return [(both(cond, c), v) for c, v in self.term(rest[1])] + [
                (both(negated(cond), c), v) for c, v in self.term(rest[2])
            ]
        if head in ("rd", "rdz"):
            return self.ways(rest, self.read)
        if head == "length":
            return self.ways(rest, lambda w: w.length)
        return self.word(t)

    @staticmethod
    def read(word: Word, at: Lin) -> Lin:
        if word.steps:
            raise ReadBackError("a digit of a changed word in the Lean file")
        return word.digit(at)

    def word(self, t: Tree) -> Ways:
        head, *rest = t
        if head in PLAIN_STEPS:
            return self.ways(rest, lambda w: w.then(PLAIN_STEPS[head]))
        if head == "set":
            return self.ways(rest, lambda w, i, x: w.then(Step("put", x, i)))
        if head == "::":
            return self.ways(rest, lambda x, w: w.then(Step("first", x)))
        if head == "++" and rest[1][0] == "list" and len(rest[1]) == 2:
            return self.ways([rest[0], rest[1][1]], lambda w, x: w.then(Step("last", x)))
        if t == ("list",):
            return [(TRUE, Word("", num(0), num(1)))]
        raise ReadBackError(f"the term {head!r} in the Lean file")

    def cond(self, t: Tree) -> Cond:
        """A condition on numbers."""
        head, *rest = t
        if head in ("and", "or"):
            return (both if head == "and" else either)(*map(self.cond, rest))
        if t in (("name", "True"), ("name", "False")):
            return TRUE if rest[0] == "True" else FALSE
        if head in ("=", "≤"):
            put = equal if head == "=" else at_most
            return either(*(both(c, v) for c, v in self.ways(rest, put)))
        raise ReadBackError(f"the condition {head!r} in the Lean file")


# -- one diagram ---------------------------------------------------------------------------------


class _Fields:
    """The text of one ``GFam`` declaration."""

    def __init__(self, text: str, name: str) -> None:
        m = re.search(
            rf"^@\[reducible\] noncomputable def {name} (.*?) : GFam where\n", text, re.MULTILINE
        )
        if m is None or text.count(f"def {name} ") != 1:
            raise ReadBackError(f"no single family {name} in the Lean file")
        self.head = m.group(1)
        body = text[m.end() :].split("\n\n", 1)[0]
        self.lines: dict[str, str] = {}
        for line in body.split("\n"):
            f = re.match(r"  (\w+)( \w)? := (.*)$", line)
            if f is not None:
                if f.group(1) in self.lines:
                    raise ReadBackError(f"two values of {f.group(1)} in the Lean file")
                self.lines[f.group(1)] = f.group(3)

    def alternatives(self, field: str) -> list[Tree]:
        tree = _parsed(self.lines[field])
        if tree == ("name", "False"):
            return []
        return list(tree[1:]) if tree[0] == "or" else [tree]

    def table(self, field: str, on: str, rest: str) -> list[tuple[Tree, Tree]]:
        """The rows of a ``match`` with its last row checked."""
        start, *rows = re.split(r" ?\| ", self.lines[field])
        if start != f"match {on} with" or not rows or rows.pop() != f"_ => {rest}":
            raise ReadBackError(f"the table {field} in the Lean file")
        out = []
        for row in rows:
            at, value = row.split(" => ", 1)
            out.append((_parsed(at), _parsed(value)))
        return out


class _Reader:
    """One ``GFam`` against one diagram."""

    def __init__(self, fields: _Fields, diagram: Diagram, named: Mapping[str, str]) -> None:
        f = diagram.family
        if f is None:
            raise ReadBackError("a diagram without general boxes")
        self.fields, self.f, self.named = fields, f, named
        self.sizes = sizes(f) & set(named.values())
        self.assumed = both(
            f.assumed, *(at_most(num(1), var(n)) for n in named.values() if n in self.sizes)
        )
        self.params: dict[str, Term] = {
            lean: var(n) for lean, n in named.items() if n in (*f.counts, *f.dims, *self.sizes)
        }
        self.refs = list(f.ports)
        self.links = [w for w in f.wires if w.kind == "link"]
        self.items = [
            Wires(w.kind, w.range, (end,)) for w in f.wires if w.kind != "link" for end in w.ends
        ]
        if diagram.divisors:
            raise ReadBackError("a scalar that the Lean file does not state")
        phases = [n.phase for _, n in f.nodes if n.phase is not None]
        read = frozenset[str]().union(*(p.free_symbols for p in phases))
        for name, reading in f.readings:
            if name in read and isinstance(reading, DigitSum):
                raise ReadBackError(f"{reading_text(reading)} in a phase is not compared")
        self.scalar = diagram.scalar.to_sympy()

    def fail(self, what: str) -> None:
        raise ReadBackError(f"the Lean file has another {what} than the diagram")

    def same(self, ways: Ways, wanted: Term, given: Cond, what: str) -> None:
        """Every case of ``ways`` is ``wanted`` where ``given`` holds."""
        for cond, value in ways:
            if value == wanted:
                continue
            if isinstance(value, Word) != isinstance(wanted, Word) or satisfiable(
                self.assumed, given, cond, negated(equal(value, wanted))
            ):
                self.fail(what)

    def label(self, t: Tree, i: int, terms: Sequence[Term], given: Cond, on: _Terms) -> None:
        """``t`` is the label of family ``i`` at ``terms``."""
        numbers = [x for x in terms if not isinstance(x, Word)]
        words = [x for x in terms if isinstance(x, Word)]
        if (
            t[0] != "tuple"
            or t[1] != ("num", i)
            or [(p[0], len(p) - 1) for p in t[2:]] != [("list", len(numbers)), ("list", len(words))]
        ):
            self.fail("label")
        wanted: list[Term] = [*numbers, *words]
        for part, value in zip((*t[2][1:], *t[3][1:]), wanted, strict=True):
            self.same(on.term(part), value, given, "index")

    def pattern(self, t: Tree, i: int, rng: Range) -> _Terms:
        """The plain label of family ``i`` in a ``match``, its names bound to those of ``rng``."""
        words = [isinstance(v, Word) for v in rng.vars]
        shape = [("num", i), ("list", words.count(False)), ("list", words.count(True))]
        if t[0] != "tuple" or [t[1], *((p[0], len(p) - 1) for p in t[2:])] != shape:
            self.fail("table of labels")
        numbers, lists = iter(t[2][1:]), iter(t[3][1:])
        names = [next(lists) if w else next(numbers) for w in words]
        if any(x[0] != "name" for x in names):
            self.fail("table of labels")
        return self.bound([x[1] for x in names], rng)

    def bound(self, names: Sequence[str], rng: Range) -> _Terms:
        if len(names) != len(rng.vars) or len({*names, *self.params}) != len(names) + len(
            self.params
        ):
            self.fail("list of indices")
        return _Terms({**self.params, **dict(zip(names, rng.vars, strict=True))})

    def range(self, t: Tree, on: str, rng: Range) -> tuple[Tree, _Terms]:
        """The label of ``{on | t}``, whose condition is that of ``rng``."""
        names: tuple[str, ...] = ()
        if t[0] == "exists":
            _, names, t = t
        terms = self.bound(names, rng)
        if t[0] != "and" or t[1][:2] != ("=", ("name", on)):
            self.fail("form of a set of labels")
        rest = list(t[2:])
        held: list[Cond] = []
        for name, v in zip(names, rng.vars, strict=True):
            if isinstance(v, Word):
                held.append(TRUE)
                size, base = rest.pop(0), rest.pop(0)
                if size[:2] != ("=", ("length", ("name", name))) or base[::2] != (
                    "GBelow",
                    ("name", name),
                ):
                    self.fail("word")
                self.same(terms.term(size[2]), v.size, rng.guard, "length of a word")
                self.same(terms.term(base[1]), v.base, rng.guard, "base of a word")
        found = both(*map(terms.cond, rest))
        for one, other in ((found, rng.guard), (rng.guard, found)):
            if one != other and satisfiable(self.assumed, one, negated(other)):
                self.fail("range")
        return t[1][2], terms

    def end(self, t: Tree, end: tuple[PortRef, Sequence[Term]], given: Cond, on: _Terms) -> None:
        self.label(t, self.refs.index(end[0]), end[1], given, on)

    def sets(self) -> None:
        """Ports, links, boundary slots and nodes with their ranges."""
        f = self.f
        ranges = [f.range_of(h) for h in f.homes]
        owned = [(i, r) for i, r in enumerate(f.ports.values())]
        plain = {
            "S": ("p", owned),
            "B": ("b", [(i, w.range) for i, w in enumerate(self.items)]),
            "N": ("n", list(enumerate(ranges))),
        }
        for field, (on, wanted) in plain.items():
            for t, (i, rng) in self.pairs(self.fields.alternatives(field), wanted):
                label, terms = self.range(t, on, rng)
                self.label(label, i, rng.vars, rng.guard, terms)
        for t, w in self.pairs(self.fields.alternatives("K"), self.links):
            label, terms = self.range(t, "k", w.range)
            if label[0] != "tuple" or len(label) != 3:
                self.fail("link")
            for part, end in zip(label[1:], w.ends, strict=True):
                self.end(part, end, w.range.guard, terms)

    def pairs(self, found: Sequence[Any], wanted: Sequence[Any]) -> Iterator[tuple[Any, Any]]:
        if len(found) != len(wanted):
            self.fail("number of families")
        return zip(found, wanted, strict=True)

    def tables(self) -> None:
        """Owners, directions and dimensions of ports, and the ports of the slots."""
        f, get = self.f, self.fields.table
        nowhere = "(0, [], [])"
        dims, outs = get("dim", "p.1", "0"), get("out", "p.1", "false")
        for i, ((ref, rng), (at, to), (d, dim), (o, out)) in enumerate(
            zip(f.ports.items(), get("own", "p", nowhere), dims, outs, strict=True)
        ):
            node = int(ref.node_id)
            home = f.range_of(f.homes[node])
            self.label(to, node, rng.vars[: len(home.vars)], rng.guard, self.pattern(at, i, rng))
            leg = f.nodes[node][1].legs(ref.direction)[ref.index]
            if d != ("num", i) or o != ("num", i):
                self.fail("table of ports")
            self.equal(_Real(self, None).value(dim, nat=True), leg.dim.to_sympy(), "dimension")
            if out != ("name", "true" if ref.direction is Direction.OUTPUT else "false"):
                self.fail("direction")
        for i, ((at, to), w) in enumerate(self.pairs(get("slot", "b", nowhere), self.items)):
            on = self.pattern(at, i, w.range)
            self.end(to, w.ends[0], w.range.guard, on)

    def kinds(self) -> None:
        """Generators, their dimensions and phases."""
        f = self.f
        rows = self.fields.table("kind", "n", "NK.L [] (fun _ => 1)")
        for i, ((at, kind), (_, node)) in enumerate(self.pairs(rows, f.nodes)):
            rng = f.range_of(f.homes[i])
            self.kind(kind, i, node, _Real(self, (self.pattern(at, i, rng), rng.guard)))

    def listed(self, t: Tree, i: int, node: Node, real: _Real) -> None:
        """A binder or a splitter: its product leg, its factors and their dimensions."""
        whole, parts = (Direction.OUTPUT, Direction.INPUT), node.inputs
        if node.generator_type == DIM_SPLITTER:
            whole, parts = (Direction.INPUT, Direction.OUTPUT), node.outputs
        legs = [
            PortRef(NodeId(i), way, k) for way, k in zip((*whole, whole[1]), (0, 0, 1), strict=True)
        ]
        entry = [("getD", ("name", "v"), ("num", k), ("num", 0)) for k in range(3)]
        if t[0] != "NK.L" or t[1][0] != "list" or len(t[1]) != 4 or t[2][:2] != ("fun", ("v",)):
            self.fail("generator")
        body = t[2][2]
        if body[0] != "tB" or [*body[3:]] != entry:
            self.fail("generator")
        assert real.at is not None
        terms, given = real.at
        for label, ref in zip(t[1][1:], legs, strict=True):
            home = self.f.range_of(self.f.homes[i])
            self.label(label, self.refs.index(ref), home.vars, given, terms)
        for size, leg in zip(body[1:3], parts, strict=True):
            self.equal(real.value(size, nat=True), leg.dim.to_sympy(), "dimension")

    def kind(self, t: Tree, i: int, node: Node, real: _Real) -> None:
        made = node.generator_type
        if made in (DIM_BINDER, DIM_SPLITTER):
            self.listed(t, i, node, real)
            return
        legs = (*node.inputs, *node.outputs)
        if not legs and node.phase is None:
            self.fail("generator")
        dim = (legs[0].dim if legs else node.phase.dim).to_sympy()  # type: ignore[union-attr]
        if made in (Z_SPIDER, X_SPIDER):
            if t[0] != ("NK.Z" if made == Z_SPIDER else "NK.X"):
                self.fail("generator")
            self.equal(real.value(t[1], nat=True), dim, "dimension")
            if t[2][:2] != ("fun", ("k",)):
                self.fail("form of a phase")
            if node.phase is not None and node.phase.is_weighted:
                self.weights(t[2][2], node.phase, real)
                return
            if t[2][2][0] != "ex":
                self.fail("form of a phase")
            self.phase(t[2][2][1], node, real)
            return
        a, b = ("name", "a"), ("name", "b")
        forms: dict[Any, Callable[[Tree], Tree]] = {
            W_NODE: lambda x: ("GFam.gW", x),
            FOURIER_BOX: lambda x: ("fun", ("a", "b", "_"), ("fou", x, a, b)),
            TRIANGLE: lambda x: ("fun", ("a", "b", "_"), ("tT", a, b)),
            TRIANGLE_INVERSE: lambda x: ("fun", ("a", "b", "_"), ("tTi", a, b)),
        }
        if made not in forms or t[0] != "NK.C":
            self.fail("generator")
        width = t[1][1] if made == W_NODE else t[1][2][1]
        if t[1] != forms[made](width):
            self.fail("generator")
        if made in (W_NODE, FOURIER_BOX):
            self.equal(real.value(width, nat=True), dim, "dimension")

    def phase(self, t: Tree, node: Node, real: _Real) -> None:
        """The phase of ``node`` at each index the file names, at 0 and at any other index."""
        pv = node.phase
        named = {0, *_numbers(t), *(() if pv is None else pv.entries())}
        for k in sorted(named):
            wanted = sp.Integer(0) if pv is None else pv.get(k).to_sympy_turns()
            self.equal(real.value(t, sp.Integer(k)), wanted, "phase")
        k = PHASE_K
        wanted = sp.Integer(0)
        if pv is not None and pv.rule is not None:
            wanted = pv.rule.to_sympy_turns().xreplace({INDEX: k})
        self.equal(real.value(t, k), wanted, "phase")

    def weights(self, t: Tree, pv: PhaseVector, real: _Real) -> None:
        """The coefficients: at each index of a fixed dimension; else at each index either side
        names, at 0 and at any other index."""

        def turned(x: sp.Expr) -> sp.Expr:
            return sp.exp(2 * sp.pi * sp.I * x)

        fixed = range(pv.dim.to_int()) if pv.dim.is_concrete else None
        named = {0, *_numbers(t), *pv.entries(), *pv.weights()} if fixed is None else fixed
        for i in sorted(named):
            wanted = pv.weight(i).to_sympy() * turned(pv.get(i).to_sympy_turns())
            self.equal(real.value(t, sp.Integer(i)), wanted, "weight")
        if fixed is None:
            k = PHASE_K
            weight = sp.Integer(1) if pv.weight_rule is None else pv.weight_rule.to_sympy()
            phase = sp.Integer(0) if pv.rule is None else pv.rule.to_sympy_turns()
            wanted = (weight * turned(phase)).xreplace({INDEX: k})
            self.equal(real.value(t, k), wanted, "weight")

    def equal(self, a: sp.Expr, b: sp.Expr, what: str) -> None:
        """``a`` and ``b`` are equal; an inverse of a number that may be 0 is compared as a term."""
        plain = {s: s if s == PHASE_K else self.symbol(str(s.name)) for s in b.free_symbols}
        if simplify(sp.expand(a - _inverses(b.xreplace(plain)))) != 0:
            self.fail(what)

    def symbol(self, name: str) -> sp.Symbol:
        """A dimension is at least 1; a count, an index or a reading is whole and at least 0; any
        other parameter is real."""
        f = self.f
        if name in f.dims or name in self.sizes:
            return sp.Symbol(name, integer=True, positive=True)
        if name in f.counts or name in f.indices or name in dict(f.readings):
            return sp.Symbol(name, integer=True, nonnegative=True)
        return sp.Symbol(name, real=True)

    def root(self, x: sp.Expr, given: Cond) -> sp.Expr:
        """``sqrt(x)`` for an ``x`` that is at least 0 wherever the diagram is allowed and
        ``given`` holds."""
        for part in sp.Mul.make_args(sp.factor(x)):
            if part.is_nonnegative:
                continue
            low = _linear(part)
            if low is None or satisfiable(self.assumed, given, below(low, num(0))):
                raise ReadBackError(f"the root of {x}, which can be negative")
        return sp.sqrt(x)

    def factor(self, given: str, args: str, text: str) -> None:
        """``given`` is the scalar of the diagram, left out when 1, times the product of each box
        with a scalar, in order, read from the declarations of the file ``text``."""
        rates = re.findall(rf"\((Q\d+) {re.escape(args)} \(by gd\)\) \* ", given)
        tail = "".join(f"({q} {args} (by gd)) * " for q in rates)
        if not given.endswith(tail):
            raise ReadBackError("the scalar of the main theorem")
        plain = given[: len(given) - len(tail)].removesuffix(" * ")
        found = _Real(self, None).value(_product(plain)) if plain else sp.Integer(1)
        self.equal(found, self.scalar, "scalar")
        boxes = [b for b in self.f.boxes if b.copy_scalar is not None]
        for name, box in self.pairs(rates, boxes):
            self.rate(name, box, text)

    def rate(self, name: str, box: Box, text: str) -> None:
        """The product ``name`` is over the range of ``box`` and of its scalar."""
        form = (
            rf"^@\[reducible\] noncomputable def {name} (.*?) : ℂ :=\n"
            r"  GFam\.rate \(fun p => (.*)\)\n"
            rf"    \(.*\)\n    \(fun p => match p with \| (.*?) => (.*) \| _ => 1\)$"
        )
        found = re.findall(form, re.sub(r"\n +rintro p ", " rintro p ", text), re.MULTILINE)
        if len(found) != 1 or text.count(f"def {name} ") != 1 or found[0][0] != self.fields.head:
            raise ReadBackError("the scalar of a box in the Lean file")
        _, inside, at, value = found[0]
        label, terms = self.range(_parsed(inside), "p", box.range)
        self.label(label, 0, box.range.vars, box.range.guard, terms)
        real = _Real(self, (self.pattern(_parsed(at), 0, box.range), box.range.guard))
        assert box.copy_scalar is not None
        self.equal(real.value(_parsed(value)), box.copy_scalar.to_sympy(), "scalar on a box")

    def check(self) -> None:
        self.sets()
        self.tables()
        self.kinds()


def _numbers(t: Any) -> set[int]:
    """The numbers the index is compared with."""
    if not isinstance(t, tuple):
        return set()
    if t[:2] == ("=", ("name", "k")) and t[2][0] == "num":
        return {t[2][1]}
    return set().union(*map(_numbers, t)) if t else set()


PHASE_K = sp.Symbol("phase index", integer=True, positive=True)
"""An index above 0 that the file does not name."""

INVERSE = sp.Function("inverse")
"""The inverse of a number that may be 0."""


def _inverse(x: sp.Expr) -> sp.Expr:
    """``1 / x``, factor by factor."""
    out = sp.Integer(1)
    for part in sp.Mul.make_args(sp.factor(x)):
        base, power = part.as_base_exp()
        out *= 1 / part if part.is_nonzero else INVERSE(base) ** power
    return out


def _linear(x: sp.Expr) -> Lin | None:
    """``x`` as a whole-number combination of whole names, None for another expression."""
    out = Lin()
    for part in sp.Add.make_args(sp.expand(x)):
        c, atom = part.as_coeff_Mul()
        if not c.is_Integer or not (atom == 1 or (atom.is_Symbol and atom.is_integer)):
            return None
        out = out + (num(int(c)) if atom == 1 else var(str(atom.name)) * int(c))
    return out


def _inverses(x: sp.Expr) -> sp.Expr:
    """``x`` with :func:`_inverse` at its negative powers."""
    return x.replace(
        lambda e: e.is_Pow and e.exp.is_Rational and e.exp < 0,
        lambda e: _inverse(e.base) ** (-e.exp),
    )


def _product(text: str) -> Tree:
    """``text`` as it stands before a ``*``."""
    head, *parts = _parsed(f"{text} * 1")
    if head != "*" or parts[1] != ("num", 1):
        raise ReadBackError("the scalar of the main theorem")
    given: Tree = parts[0]
    return given


CONSTANTS = {"Complex.I": sp.I, "Real.pi": sp.pi}
"""Numbers with a name."""


class _Real:
    """Real and dimension expressions over the parameters and the indices of one node."""

    def __init__(self, reader: _Reader, at: tuple[_Terms, Cond] | None) -> None:
        self.reader, self.at = reader, at

    def value(self, t: Tree, k: sp.Expr | None = None, nat: bool = False) -> sp.Expr:
        """``t`` at the phase index ``k``; a symbol ``k`` is no number the file names. ``nat``
        marks a term over ℕ, which may hold no difference, quotient or inverse."""
        head, *rest = t
        if head == "num":
            return sp.Integer(rest[0])
        if head == "name":
            if rest[0] == "k" and k is not None:
                return k
            if rest[0] in CONSTANTS:
                return CONSTANTS[rest[0]]
            if rest[0] in self.reader.named:
                return self.reader.symbol(self.reader.named[rest[0]])
            return self.reading(t)
        if head == "cast":
            if rest[1] not in ("ℕ", "ℝ", "ℂ"):
                return self.reading(rest[0])
            return self.value(rest[0], k, rest[1] == "ℕ")
        if head == "if" and rest[0][:2] == ("=", ("name", "k")) and rest[0][2][0] == "num":
            return self.value(rest[1] if k == rest[0][2][1] else rest[2], k, nat)
        if head in ("rd", "rdz", "Int.toNat", "%", "if"):
            return self.reading(t)
        if nat and head in ("neg", "inv", "-", "/"):
            raise ReadBackError(f"{head!r} between whole numbers in the Lean file")
        whole = nat or head in ("rt", "om")
        parts = [self.value(x, k, whole or (head == "^" and i == 1)) for i, x in enumerate(rest)]
        if head == "neg":
            return -parts[0]
        if head == "inv":
            return _inverse(parts[0])
        if head == "ex":
            return sp.exp(2 * sp.pi * sp.I * parts[0])
        if head == "om":
            return sp.exp(2 * sp.pi * sp.I / parts[0])
        if head in ("rt", "Real.sqrt"):
            return self.reader.root(parts[0], TRUE if self.at is None else self.at[1])
        if head == "Complex.exp":
            return sp.exp(parts[0])
        if head in ("+", "-", "*", "/", "^"):
            a, b = parts
            return (
                {"+": a + b, "-": a - b, "*": a * b, "^": a**b}[head]
                if head != "/"
                else a * _inverse(b)
            )
        raise ReadBackError(f"the expression {head!r} in the Lean file")

    def reading(self, t: Tree) -> sp.Expr:
        """The symbol of the diagram for the number that ``t`` reads from the indices."""
        if self.at is None:
            raise ReadBackError("an index in a dimension of the Lean file")
        terms, given = self.at
        ways = terms.term(t)
        own = [(str(v.name), v) for v in terms.names.values() if isinstance(v, Lin) and v.name]
        for name, reading in (*own, *self.reader.f.readings):
            if not isinstance(reading, Lin) or not names_of(reading) & names_of_all(terms):
                continue
            if all(
                v == reading
                or not satisfiable(self.reader.assumed, given, c, negated(equal(v, reading)))
                for c, v in ways
            ):
                return self.reader.symbol(name)
        raise ReadBackError("a number in a phase of the Lean file that the diagram does not read")


def names_of_all(terms: _Terms) -> frozenset[str]:
    """The names of the engine that ``terms`` binds."""
    return frozenset().union(*(names_of(t) for t in terms.names.values()))


# -- the pair ------------------------------------------------------------------------------------


def _same_boundary(left: Family, right: Family) -> None:
    """The slots of one label are the same boundary leg on both sides."""

    def stop() -> None:
        raise ReadBackError("the two sides list other boundary items")

    items = [[w for w in f.wires if w.kind != "link"] for f in (left, right)]
    if [(w.kind, len(w.ends)) for w in items[0]] != [(w.kind, len(w.ends)) for w in items[1]]:
        stop()
    for a, b in zip(*items, strict=True):
        if len(a.range.vars) != len(b.range.vars):
            stop()
        over = dict(zip(b.range.names, a.range.vars, strict=True))
        guard = both(a.range.guard, *map(_sized, a.range.vars))
        for x, y in zip(a.range.vars, b.range.vars, strict=True):
            if isinstance(x, Word) != isinstance(y, Word):
                stop()
            if isinstance(x, Word) and isinstance(y, Word):
                for one, other in ((x.size, y.size), (x.base, y.base)):
                    apart = negated(equal(one, subst(other, over)))
                    if satisfiable(left.assumed, guard, apart):
                        stop()
        here, there = a.range.guard, subst_cond(b.range.guard, over)
        for this, that in ((here, there), (there, here)):
            if this != that and satisfiable(left.assumed, this, negated(that)):
                stop()


def _sized(v: Term) -> Cond:
    """A word has no negative length."""
    return at_most(num(0), v.size) if isinstance(v, Word) else TRUE


def read_back(
    text: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    named: Mapping[str, str],
    refuted: bool = False,
) -> None:
    """Refuse with :class:`ReadBackError` unless the theorem ``name`` states that the values of
    ``pair`` are equal; ``named`` gives what each Lean parameter stands for."""
    try:
        _compare(text, name, pair, named, refuted)
    except RangeError as exc:
        raise ReadBackError(f"the Lean file and the diagram are not compared: {exc}") from exc


def _meanings(pair: tuple[Diagram, Diagram], meant: set[str], real: bool) -> None:
    """A natural parameter is a count or a dimension of both sides, a real one no count,
    dimension, index or reading of either side."""
    for d in pair:
        f = d.family
        if f is None:
            raise ReadBackError("a diagram without general boxes")
        free = {*f.counts, *f.dims, *sizes(f)}
        bound = {
            *f.indices,
            *(n for n, _ in f.readings),
            *(n for b in f.boxes for n in b.range.names),
        }
        if meant & (free | bound) if real else not meant <= free:
            raise ReadBackError("a parameter of the Lean file with another meaning in the diagram")


def _without_further(head: str, pair: tuple[Diagram, Diagram], named: Mapping[str, str]) -> str:
    """The binders ``head`` of the main theorem without the hypotheses ``h_def``, refused unless
    they are the ones of ``pair``."""
    m = re.match(r"((?:\(\S+ : ℝ\) )*)\(([^:()]*) : ℕ\) ", head)
    if m is None:
        raise ReadBackError("the parameters of the main theorem")
    nats = {named[x]: x for x in m[2].split() if x in named}
    reals = {named[x]: x for x in re.findall(r"\((\S+) : ℝ\)", m[1]) if x in named}
    own, given = further(*pair, typed(nats, reals))
    said = binders(own) + "".join(f" {h.printed()}" for h in given)
    if not head.endswith(said):
        raise ReadBackError("the conditions of the main theorem")
    head = head.removesuffix(said)
    if "(h_def" in head:
        raise ReadBackError("another condition in the main theorem")
    return head


def _compare(
    text: str,
    name: str,
    pair: tuple[Diagram, Diagram],
    named: Mapping[str, str],
    refuted: bool,
) -> None:
    form = rf"^theorem {name} (.*?) \(σ : Lab → ℕ\) :\n    (.*?) :=\n"
    if refuted:
        form = rf"^theorem {name} :\n    ¬ ∀ (.*?) \(σ : Lab → ℕ\),\n      (.*?) := by\n"
    found = re.findall(form, text, re.MULTILINE)
    if len(found) != 1:
        raise ReadBackError("no single main theorem in the Lean file")
    head, claim = found[0]
    if not refuted:
        head = _without_further(head, pair, named)
    lists = re.fullmatch(r"((?:\(\S+ : ℝ\) )*)\(([^:()]*) : ℕ\) \(hp : (.*)\)", head)
    if lists is None:
        raise ReadBackError("the parameters of the main theorem")
    names = [*re.findall(r"\((\S+) : ℝ\)", lists.group(1)), *lists.group(2).split()]
    if len({named.get(n) for n in names} - {None}) != len(names):
        raise ReadBackError("two parameters of the Lean file with one meaning")
    _meanings(pair, {named.get(n, "") for n in names[: -len(lists.group(2).split())]}, True)
    _meanings(pair, {named.get(n, "") for n in lists.group(2).split()}, False)
    args = " ".join(names)
    m = re.fullmatch(
        rf"((?:.+ \* )?)\((\w+) {re.escape(args)} \(by gd\)\)\.ev σ = "
        rf"((?:.+ \* )?)\((\w+) {re.escape(args)} \(by gd\)\)\.ev σ",
        claim,
    )
    if m is None:
        raise ReadBackError("the claim of the main theorem")
    for factor, family, diagram in zip(m.groups()[::2], m.groups()[1::2], pair, strict=True):
        fields = _Fields(text, family)
        own = re.fullmatch(r"(.*) \(hp : (.*)\)", fields.head)
        if own is None or own[1] != head[: lists.start(3) - len(" (hp : ")]:
            raise ReadBackError("a family with other parameters than the main theorem")
        reader = _Reader(fields, diagram, {n: named[n] for n in names})
        meant = set(named.values())
        whole = reader.assumed if refuted else where_stated(reader.assumed, meant, *pair)
        for text_, wanted in ((own[2], reader.assumed), (lists.group(3), whole)):
            stated = _Terms(reader.params).cond(_parsed(text_))
            for one, other in ((stated, wanted), (wanted, stated)):
                if one != other and satisfiable(one, negated(other)):
                    reader.fail("condition on the counts and dimensions")
        reader.factor(factor, args, text)
        reader.check()
    left, right = (d.family for d in pair)
    assert left is not None and right is not None
    _same_boundary(left, right)
    if (reason := mismatch(*pair)) is not None:
        raise ReadBackError(reason)


__all__ = ["ReadBackError", "read_back"]
