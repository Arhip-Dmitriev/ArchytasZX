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

"""The networks of RadixNet.lean, RadixPass.lean and LowChain.lean against the engine's lemmas: the
Lean definitions are read from their files, evaluated, and compared with both sides of the lemma."""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator
from functools import cache, partial
from pathlib import Path
from typing import Any

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

import archytaszx
from archytaszx.algebra.phase import INDEX, INDEX2, PairPhase
from archytaszx.diagram.bangbox import expand_concrete_boxes
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import lemmas

LEAN = Path(archytaszx.__file__).parent / "lean" / "ArchytasZX"

TOKENS = re.compile(
    r"\s*(::|:=|=>|≤|∧|\.\.|\.[A-Za-z]\w*|[A-Za-z_][\w.]*|\d+|[⟨⟩\[\](){},+\-*^=<·])", re.DOTALL
)
STOP = {",", ")", "]", "⟩", "}", "::", "=>", "then", "else", "=", "<", "≤", "∧", ":=", "+", "-"}
STOP |= {"*", "^"}


class Reader:
    """An evaluator of the Lean terms the network definitions are written in."""

    def __init__(self, text: str, scope: dict[str, Any]) -> None:
        self.tokens = TOKENS.findall(text)
        assert "".join(self.tokens) == re.sub(r"\s+", "", text), text
        self.at, self.scope, self.live = 0, dict(scope), True

    def peek(self) -> str:
        return self.tokens[self.at] if self.at < len(self.tokens) else ")"

    def take(self, want: str | None = None) -> str:
        token = self.peek()
        assert want is None or token == want, (want, self.tokens[self.at - 5 : self.at + 5])
        self.at += 1
        return token

    def term(self) -> Any:
        if self.peek() == "if":
            return self.choice()
        if self.peek() == "fun":
            return self.function()
        head = self.sum()
        if self.peek() == "::":
            self.take()
            return [head, *self.term()]
        return head

    def skipping(self, live: bool) -> Any:
        old, self.live = self.live, self.live and live
        value = self.term()
        self.live = old
        return value

    def choice(self) -> Any:
        self.take("if")
        test = self.test()
        self.take("then")
        yes = self.skipping(test)
        self.take("else")
        no = self.skipping(not test)
        return yes if test else no

    def test(self) -> bool:
        left = self.sum()
        if self.peek() == "then":
            return bool(left)
        relation, right = self.take(), self.sum()
        return bool({"=": left == right, "<": left < right, "≤": left <= right}[relation])

    def function(self) -> Callable[..., Any]:
        self.take("fun")
        names = []
        while self.peek() != "=>":
            names.append(self.take())
        self.take("=>")
        start, scope = self.at, dict(self.scope)
        depth = 0
        while self.at < len(self.tokens) and not (
            depth == 0 and self.peek() in {",", ")", "⟩", "}"}
        ):
            depth += (self.peek() in {"(", "⟨", "[", "{"}) - (self.peek() in {")", "⟩", "]", "}"})
            self.at += 1
        body = self.tokens[start : self.at]

        def call(*values: Any) -> Any:
            inner = Reader("", {**scope, **dict(zip(names, values, strict=True))})
            inner.tokens = body
            return inner.whole()

        return call

    def sum(self) -> Any:
        value = self.product()
        while self.peek() in {"+", "-"}:
            sign, other = self.take(), self.product()
            value = value + other if sign == "+" else max(value - other, 0)
        return value

    def product(self) -> Any:
        value = self.power()
        while self.peek() == "*":
            self.take()
            value = value * self.power()
        return value

    def power(self) -> Any:
        value = self.application()
        if self.peek() == "^":
            self.take()
            return value ** self.power()
        return value

    def application(self) -> Any:
        head = self.atom()
        arguments: list[Any] = []
        while self.peek() not in STOP and self.at < len(self.tokens):
            if self.peek() == ".map":
                assert not arguments
                self.take()
                over = head
                f = self.function() if self.peek() == "fun" else self.atom()
                return [f(x) for x in over] if self.live else []
            arguments.append(self.atom())
        if not arguments:
            return head
        if isinstance(head, str):
            return (head, *arguments)
        return head(*arguments) if self.live else 0

    def atom(self) -> Any:
        token = self.take()
        if token.isdigit():
            return int(token)
        if token in {"⟨", "["}:
            close, items = {"⟨": "⟩", "[": "]"}[token], []
            while self.peek() != close:
                items.append(self.term())
                if self.peek() == ",":
                    self.take()
            self.take(close)
            return tuple(items) if token == "⟨" else items
        if token == "{":
            fields = {}
            while True:
                name = self.take()
                self.take(":=")
                fields[name] = self.term()
                if self.take() == "}":
                    return fields
        if token == "(":
            return self.bracket()
        return token if token.startswith(".") else self.scope[token]

    def bracket(self) -> Any:
        if self.peek() == "-":
            self.take()
            value = -self.term()
            self.take(")")
            return value
        depth, end = 1, self.at
        while depth:
            depth += (self.tokens[end] == "(") - (self.tokens[end] == ")")
            end += 1
        inner = self.tokens[self.at : end - 1]
        if "·" in inner:
            self.at, scope = end, dict(self.scope)

            def section(value: Any) -> Any:
                reader = Reader("", {**scope, "hole": value})
                reader.tokens = ["hole" if t == "·" else t for t in inner]
                return reader.whole()

            return section
        value = self.term()
        if self.peek() == ",":
            self.take()
            value = (value, self.term())
        self.take(")")
        return value

    def whole(self) -> Any:
        value = self.term()
        assert self.at == len(self.tokens), self.tokens[self.at :]
        return value


def definitions(text: str) -> dict[str, Any]:
    """The values of the ``def``s of a Lean file's text, functions for those with arguments."""
    scope: dict[str, Any] = {"List.range": lambda n: list(range(n))}
    found = re.finditer(
        r"^def (\w+)((?: \((?:[^()]|\([^()]*\))*\))*) : [^\n]*? :=(.*?)(?=\n\n)",
        text,
        re.MULTILINE | re.DOTALL,
    )
    for match in found:
        names = [n for group in re.findall(r"\(([\w ]+) :", match[2]) for n in group.split()]

        def call(*values: Any, body: str = match[3], names: list[str] = names) -> Any:
            return Reader(body, {**scope, **dict(zip(names, values, strict=True))}).whole()

        scope[match[1]] = call if names else call()
    return scope


@cache
def source(name: str) -> str:
    return (LEAN / f"{name}.lean").read_text(encoding="utf-8")


Row = tuple[str, list[int], list[int], sp.Expr, sp.Expr]
Table = tuple[list[Row], dict[int, sp.Expr], list[int]]


def lean_table(net: tuple[Any, ...], env: dict[str, Any]) -> Table:
    """Nodes, label dimensions and boundary of a Lean network in the environment ``env``."""
    nodes, summed, boundary = net
    labels, dim = dict(env["labs"]), env["dimv"]
    assert len(labels) == len(env["labs"])
    rows: list[Row] = []
    for kind, outs, ins, d, ph in nodes:
        second = sp.sympify(dim(ph) if kind in {".B", ".S"} else 0)
        if isinstance(kind, tuple):
            kind, second = kind[0], sp.sympify(kind[3])
        elif kind not in {".B", ".S"}:
            assert ph == 0 and env["phase"](0, 0) == 0
        rows.append((kind, outs, ins, sp.sympify(dim(d)), second))
    used = {x for _, outs, ins, _, _ in rows for x in (*outs, *ins)}
    assert used == {*summed, *boundary}
    assert len({*summed, *boundary}) == len(summed) + len(boundary)
    return rows, {x: sp.sympify(dim(labels[x])) for x in used}, boundary


def engine_table(diagram: Diagram, outputs_first: bool) -> Table:
    """Nodes, label dimensions and boundary of an engine diagram, a label per wire and slot."""
    label: dict[Any, int] = {}
    slots = [list(diagram.boundary_outputs), list(diagram.boundary_inputs)]
    ports = [p for side in (slots if outputs_first else slots[::-1]) for p in side]
    for port in ports:
        label[port] = len(label)
    for wire in diagram.wires:
        label[wire.a] = label[wire.b] = 1000 + len(label)
    rows: list[Row] = []
    dims: dict[int, sp.Expr] = {}
    for node_id, node in diagram.nodes.items():
        name = node.generator_type.name
        legs = {
            side: [
                label[lemmas._out(node_id, i) if out else lemmas._in(node_id, i)] for i in range(n)
            ]
            for side, out, n in (("o", True, len(node.outputs)), ("i", False, len(node.inputs)))
        }
        for x, leg in zip([*legs["o"], *legs["i"]], [*node.outputs, *node.inputs], strict=True):
            assert dims.setdefault(x, leg.dim.to_sympy()) == leg.dim.to_sympy()
        if isinstance(node.phase, PairPhase):
            turns = node.phase.pair.to_sympy_turns() / (INDEX * INDEX2)
            sign = sp.Integer(-1 if turns.could_extract_minus_sign() else 1)
            rows.append((".ZP", legs["o"], legs["i"], sp.simplify(sign / turns), sign))
            continue
        assert node.phase is None or node.phase.is_zero
        kind = "." + name
        if name in "BS":
            top, low = (p.dim.to_sympy() for p in (node.inputs if name == "B" else node.outputs))
            rows.append((kind, legs["o"], legs["i"], top, low))
        else:
            dim = (*node.outputs, *node.inputs)[0].dim.to_sympy()
            rows.append((kind, legs["o"], legs["i"], dim, sp.Integer(0)))
    return rows, dims, [label[p] for p in ports]


def same(a: Table, b: Table) -> bool:
    """Whether a renaming of the labels that keeps the boundary order takes ``a`` to ``b``, legs in
    order."""
    (rows, dims, bound), (others, other_dims, other_bound) = a, b
    if (len(rows), len(dims), len(bound)) != (len(others), len(other_dims), len(other_bound)):
        return False

    def joined(names: dict[int, int], xs: list[int], ys: list[int]) -> dict[int, int] | None:
        if len(xs) != len(ys):
            return None
        names = dict(names)
        for x, y in zip(xs, ys, strict=True):
            if names.setdefault(x, y) != y or sp.expand(dims[x] - other_dims[y]) != 0:
                return None
        return names if len(set(names.values())) == len(names) else None

    def search(names: dict[int, int], i: int, left: frozenset[int]) -> Iterator[bool]:
        if i == len(rows):
            yield True
            return
        kind, outs, ins, dim, second = rows[i]
        for j in sorted(left):
            k, o, n, e, s = others[j]
            if k != kind or sp.expand(e - dim) != 0 or sp.expand(s - second) != 0:
                continue
            step = joined(names, outs, o) if len(ins) == len(n) else None
            step = None if step is None else joined(step, ins, n)
            if step is not None:
                yield from search(step, i + 1, left - {j})

    start = joined({}, bound, other_bound)
    return start is not None and any(search(start, 0, frozenset(range(len(others)))))


S, T, D = (sp.Symbol(x, integer=True, positive=True) for x in "std")


def radix_tables(text: str, net: str, labels: str) -> Table:
    names, env = definitions(text), definitions(source("RadixNet"))["env"]
    return lean_table(names[net], env(S, T, names[labels]))


def chain_tables(text: str, net: str, split: bool, p: int) -> Table:
    names = definitions(text)
    return lean_table(names[net](split, p), names["powE"](D, p))


RADIX: tuple[tuple[str, lemmas.Lemma, tuple[str, str], tuple[str, str]], ...] = (
    (
        "fourier_radix",
        lemmas.FOURIER_RADIX,
        ("fourierL", "fourierLabs"),
        ("fourierR", "fourierLabs"),
    ),
    ("pair_wires", lemmas.PAIR_WIRES, ("passL", "passLabs"), ("wiresR", "passLabs")),
    ("radix_pass", lemmas.RADIX_PASS, ("passL", "passLabs"), ("passR", "passLabs")),
    (
        "inverse_radix",
        lemmas.INVERSE_RADIX,
        ("inverseL", "inverseLabs"),
        ("inverseR", "inverseLabsR"),
    ),
)


def radix_file(name: str) -> str:
    return source("RadixNet" if name == "fourier_radix" else "RadixPass")


@pytest.mark.parametrize("name", [r[0] for r in RADIX])
def test_the_radix_networks_are_the_lemma(name: str) -> None:
    text = radix_file(name)
    _, entry, *nets = next(r for r in RADIX if r[0] == name)
    assert entry.name == name
    engine = [engine_table(d, True) for d in entry.build(sp.Tuple(S, T))]
    for side, (net, labels) in zip(engine, nets, strict=True):
        table = radix_tables(text, net, labels)
        assert same(table, side), (name, net)
    assert not same(radix_tables(text, *nets[0]), engine[1])


@pytest.mark.parametrize("name", [r[0] for r in RADIX])
def test_the_radix_theorems_state_the_networks(name: str) -> None:
    head = rf"theorem {name} \(s t : ℕ\)(?: \(hs : 0 < s\) \(ht : 0 < t\))? :(.*?):= by"
    stated = re.search(head, radix_file(name), re.DOTALL)
    assert stated is not None
    text = " ".join(stated[1].split())
    (left, labels), (right, others) = next(r for r in RADIX if r[0] == name)[2:]
    if labels == others:
        assert text == f"Equal (env s t {labels}) 1 {left} 1 {right}"
    else:
        ends = f"({left}.bnd.map fun l => labDim (env s t {labels}) l) = "
        ends += f"({right}.bnd.map fun l => labDim (env s t {others}) l)"
        assert text == (
            f"{ends} ∧ ∀ σ, InRange (env s t {labels}) {left}.bnd σ → "
            f"eval (env s t {labels}) {left} σ = eval (env s t {others}) {right} σ"
        )


CHAINS = (("low_split", lemmas.LOW_SPLIT, True), ("low_bind", lemmas.LOW_BIND, False))


@pytest.mark.parametrize("p", range(6))
@pytest.mark.parametrize("name", [c[0] for c in CHAINS])
def test_the_low_chains_are_the_lemma(name: str, p: int) -> None:
    text = source("LowChain")
    _, entry, split = next(c for c in CHAINS if c[0] == name)
    assert entry.name == name
    engine = [engine_table(expand_concrete_boxes(d), not split) for d in entry.build(sp.Integer(p))]
    for side, net in zip(engine, ("leftN", "rightN"), strict=True):
        assert same(chain_tables(text, net, split, p), side), (name, net, p)
    if p:
        assert not same(chain_tables(text, "leftN", split, p), engine[1])
        assert not same(chain_tables(text, "leftN", not split, p), engine[0])


@pytest.mark.parametrize("name", [c[0] for c in CHAINS])
def test_the_low_chain_theorems_state_the_networks(name: str) -> None:
    split = "true" if name == "low_split" else "false"
    statement = f"Equal (powE d p) 1 (leftN {split} p) 1 (rightN {split} p)"
    assert f"theorem {name} (d p : ℕ) : {statement} :=" in source("LowChain")


RADIX_CHANGES = {
    "pair sign": ("passR", "passLabs", 1, "⟨.ZP 0 1 1, [12]", "⟨.ZP 0 1 (-1), [12]"),
    "pair size": (
        "passR",
        "passLabs",
        1,
        "⟨.ZP 0 1 1, [12], [8], 2, 0⟩",
        "⟨.ZP 0 1 1, [12], [8], 0, 0⟩",
    ),
    "splitter outputs": (
        "passL",
        "passLabs",
        0,
        "⟨.S, [0, 1], [4], 0, 1⟩",
        "⟨.S, [1, 0], [4], 0, 1⟩",
    ),
    "a label's size": ("passL", "passLabs", 0, "(4, 2), (6, 0), (7, 0)", "(4, 1), (6, 0), (7, 0)"),
    "a Fourier box less": (
        "passR",
        "passLabs",
        1,
        "⟨.F, [11], [10], 0, 0⟩",
        "⟨.Z, [11], [10], 0, 0⟩",
    ),
}

CHAIN_CHANGES = {
    "binder order": ("leftN", 0, "bs t (reg p (j + 1)) (2 + j) (reg p j) 1 (j + 1)",
                     "bs t (reg p (j + 1)) (reg p j) (2 + j) 1 (j + 1)"),
    "low size": ("leftN", 0, "(reg p j) 1 (j + 1)", "(reg p j) 1 j"),
    "digit order": ("rightN", 1, "(2 + j) (p + 3 + j) 1 j", "(1 + p - j) (p + 3 + j) 1 j"),
    "low digit on top": ("rightN", 1, "bs t 0 (p + 3 + p) 1 p 1", "bs t 0 1 (p + 3 + p) 1 p"),
}  # fmt: skip


def altered(text: str, old: str, new: str) -> str:
    assert text.count(old) >= 1
    return text.replace(old, new, 1)


@pytest.mark.parametrize("change", RADIX_CHANGES)
def test_an_altered_radix_network_is_refused(change: str) -> None:
    net, labels, side, old, new = RADIX_CHANGES[change]
    engine = engine_table(lemmas.RADIX_PASS.build(sp.Tuple(S, T))[side], True)
    assert same(radix_tables(source("RadixPass"), net, labels), engine)
    assert not same(radix_tables(altered(source("RadixPass"), old, new), net, labels), engine)


@pytest.mark.parametrize("change", CHAIN_CHANGES)
def test_an_altered_low_chain_is_refused(change: str) -> None:
    net, side, old, new = CHAIN_CHANGES[change]
    engine = engine_table(expand_concrete_boxes(lemmas.LOW_SPLIT.build(sp.Integer(3))[side]), False)
    read = partial(chain_tables, net=net, split=True, p=3)
    assert same(read(source("LowChain")), engine)
    assert not same(read(altered(source("LowChain"), old, new)), engine)
