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

"""The proof that a text's scalar with open names is the scalar of the export.

Both are read as trees. ``scal_at`` proves two products of powers equal by their exponents over
the logarithms of the names and of the numbers, ``scal_ring`` two sums as elements of a ring whose
atoms are the names, their roots, their powers with an open exponent and the inverses of sums.
:func:`closing_tactic` does the same comparison and names the one that succeeds.
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from typing import Any

import sympy as sp  # type: ignore[import-untyped]

Tree = tuple[Any, ...]
"""``("num", n)``, ``("name", x)``, ``("I",)``, ``("pi",)`` or an operation with its arguments."""

Exponents = dict[object, sp.Expr]
"""The exponents of a product of powers by base: a name, a number, or :data:`TURN`."""

TURN = "pi*I"
"""The key of the coefficient of ``pi*I`` in the exponent of a phase."""

_TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][\w.']*)|(⁻¹)|(\S))")
_ONE: Tree = ("num", 1)
_HALF: Tree = ("div", _ONE, ("num", 2))
_MINUS_HALF: Tree = ("div", ("neg", _ONE), ("num", 2))


class Uncovered(Exception):
    """A scalar that neither proof covers."""


class _Parser:
    """A recursive-descent reader of a text's scalar or, for ``lean``, of a Lean term over ℂ."""

    def __init__(self, text: str, lean: bool) -> None:
        self.toks = [m[m.lastindex or 0] for m in _TOKEN.finditer(text)]
        self.at = 0
        self.lean = lean

    def peek(self) -> str:
        return self.toks[self.at] if self.at < len(self.toks) else ""

    def take(self, want: str = "") -> str:
        tok = self.peek()
        if not tok or (want and tok != want):
            raise Uncovered("it is not written with +, -, *, /, ^, sqrt, exp, pi and I")
        self.at += 1
        return tok

    def whole(self) -> Tree:
        out = self.sum()
        if self.peek():
            self.take("the end")
        return out

    def sum(self) -> Tree:
        out = self.product()
        while self.peek() in ("+", "-"):
            out = ("add" if self.take() == "+" else "sub", out, self.product())
        return out

    def product(self) -> Tree:
        out = self.signed()
        while self.peek() in ("*", "/"):
            out = ("mul" if self.take() == "*" else "div", out, self.signed())
        return out

    def signed(self) -> Tree:
        if self.peek() == "-":
            self.take()
            return ("neg", self.power())
        return self.power()

    def power(self) -> Tree:
        out = self.atom()
        while self.lean and self.peek() == "⁻¹":
            self.take()
            out = ("inv", out)
        if self.peek() == "^":
            self.take()
            out = ("pow", out, self.signed())
        return out

    def atom(self) -> Tree:
        tok = self.take()
        if tok == "(":
            out = self.sum()
            if self.lean and self.peek() == ":":
                self.take()
                self.take()
            self.take(")")
            return out
        if tok.isdigit():
            return ("num", int(tok))
        if not re.match(r"[A-Za-z_]", tok):
            self.take("a value")
        if self.lean and tok in ("rt", "om", "Complex.exp"):
            return ({"rt": "sqrt", "om": "om"}.get(tok, "exp"), self.atom())
        if not self.lean and tok in ("sqrt", "exp"):
            self.take("(")
            inner = self.sum()
            self.take(")")
            return (tok, inner)
        if tok in (("Complex.I", "Real.pi") if self.lean else ("I", "pi")):
            return (tok.rpartition(".")[2],)
        return ("name", tok)


def _symbol(name: str) -> sp.Symbol:
    return sp.Symbol(name, positive=True)


def _plain(tree: Tree) -> sp.Expr:
    """An exponent or the argument of ``exp`` as a sympy expression."""
    kind, *args = tree
    if kind == "num":
        return sp.Integer(args[0])
    if kind == "name":
        return _symbol(args[0])
    if kind in ("I", "pi"):
        return sp.I if kind == "I" else sp.pi
    if kind == "neg":
        return -_plain(args[0])
    if kind == "inv":
        return 1 / _plain(args[0])
    if kind == "pow" and args[1][0] == "num":
        return _plain(args[0]) ** args[1][1]
    if kind in ("add", "sub", "mul", "div"):
        a, b = map(_plain, args)
        if kind in ("add", "sub"):
            return a + b if kind == "add" else a - b
        return a * b if kind == "mul" else a / b
    raise Uncovered("an exponent holds more than sums, products and quotients")


def _scaled(a: Exponents, w: sp.Expr) -> Exponents:
    return {k: sp.expand(v * w) for k, v in a.items()}


def _joined(a: Exponents, b: Exponents) -> Exponents:
    keys = [*a, *(k for k in b if k not in a)]
    return {k: sp.expand(a.get(k, sp.S.Zero) + b.get(k, sp.S.Zero)) for k in keys}


def _exponents(tree: Tree, positive: Sequence[str]) -> Exponents:
    """The exponents of a product of powers, the names in ``positive`` being at least 1; Uncovered
    for another scalar."""
    kind, *args = tree
    if kind == "num":
        if args[0] == 0:
            raise Uncovered("it holds the factor 0")
        return {} if args[0] == 1 else {args[0]: sp.S.One}
    if kind == "name":
        if args[0] not in positive:
            raise Uncovered(f"{args[0]} may be 0")
        return {args[0]: sp.S.One}
    if kind == "I":
        return {TURN: sp.Rational(1, 2)}
    if kind == "neg":
        return _joined(_exponents(args[0], positive), {TURN: sp.S.One})
    if kind in ("mul", "div"):
        a, b = (_exponents(x, positive) for x in args)
        return _joined(a, b if kind == "mul" else _scaled(b, sp.S.NegativeOne))
    if kind == "inv":
        return _scaled(_exponents(args[0], positive), sp.S.NegativeOne)
    if kind in ("pow", "sqrt"):
        base = _exponents(args[0], positive)
        power = _plain(args[1]) if kind == "pow" else sp.Rational(1, 2)
        if TURN in base and (kind == "sqrt" or args[1][0] not in ("num", "name")):
            raise Uncovered(
                "a number that is not positive has a power whose exponent is no number and no name"
            )
        return _scaled(base, power)
    if kind == "exp":
        turn = sp.expand(_plain(args[0]) / (sp.pi * sp.I))
        if turn.has(sp.I, sp.pi):
            raise Uncovered("it holds an exponential that is no root of one")
        return {TURN: turn}
    if kind == "om":
        return {TURN: sp.expand(2 / _plain(args[0]))}
    raise Uncovered("it holds a sum" if kind in ("add", "sub") else f"it holds {kind}")


def _has_sum(tree: Tree) -> bool:
    """Whether ``tree`` has a sum outside its exponents."""
    parts = tree[1:2] if tree[0] in ("pow", "exp") else tree[1:]
    return tree[0] in ("add", "sub") or any(_has_sum(x) for x in parts if isinstance(x, tuple))


def _has_name(tree: Tree) -> bool:
    return tree[0] == "name" or any(_has_name(x) for x in tree[1:] if isinstance(x, tuple))


def _element(tree: Tree) -> sp.Expr:
    """The scalar as an element of the ring; Uncovered for another scalar."""
    kind, *args = tree
    if kind == "num":
        return sp.Integer(args[0])
    if kind == "name":
        return _symbol(args[0])
    if kind in ("add", "sub"):
        a, b = map(_element, args)
        return sp.expand(a + b if kind == "add" else a - b)
    if kind == "mul":
        return sp.expand(_element(args[0]) * _element(args[1]))
    if kind == "neg":
        return sp.expand(-_element(args[0]))
    if kind == "div":
        return sp.expand(_element(args[0]) * _inverse(_element(args[1])))
    if kind == "inv":
        return sp.expand(_inverse(_element(args[0])))
    if kind == "sqrt" or (kind == "pow" and args[1] in (_HALF, _MINUS_HALF)):
        if args[0][0] != "name":
            raise Uncovered("it holds a sum and the root of an expression")
        root = _symbol(f"sqrt {args[0][1]}")
        return root if kind == "sqrt" or args[1] == _HALF else _inverse(root)
    if kind == "pow" and args[1][0] == "num":
        return sp.expand(_element(args[0]) ** args[1][1])
    if kind == "pow" and args[1][0] == "name" and args[0][0] in ("num", "name"):
        return _symbol(f"{args[0][1]}^{args[1][1]}")
    raise Uncovered("it holds a sum, and a phase or a power that is not covered")


def _inverse(value: sp.Expr) -> sp.Expr:
    """The inverse: of a product by its factors, of an atom or a sum as an atom."""
    if value.is_Rational:
        if value == 0:
            raise Uncovered("it divides by 0")
        return 1 / value
    if value.is_Mul:
        return sp.Mul(*map(_inverse, value.args))
    if value.is_Pow:
        return _inverse(value.args[0]) ** value.args[1]
    content, rest = value.as_content_primitive()
    return _symbol(f"1/({rest})") / content


def _renamed(tree: Tree, names: Mapping[str, str]) -> Tree:
    """``tree`` with the texts' names for the Lean variables."""
    if tree[0] == "name":
        if tree[1] not in names:
            raise Uncovered("the proof keeps a part of it as it stands")
        return ("name", names[tree[1]])
    return tuple(_renamed(a, names) if isinstance(a, tuple) else a for a in tree)


def read_lean(text: str, names: Mapping[str, str]) -> Tree:
    """The tree of a Lean term, ``names`` having the texts' names by Lean variable."""
    return _renamed(_Parser(text, lean=True).whole(), names)


def closing_tactic(
    texts: Sequence[tuple[str, str]],
    scalar: str,
    names: Mapping[str, str],
    positive: Sequence[str],
    doubled: bool,
) -> str:
    """The tactic, ``scal_at``, ``scal_by`` or ``scal_ring``, that proves the product of a text's
    scalars, each with its count in ``texts``, equal to the export's ``scalar``; Uncovered when
    neither does. ``names`` has the texts' names by Lean variable, ``positive`` those that are at
    least 1; ``doubled``: the text's side is the product with its conjugate."""
    parts = [(_Parser(t, lean=False).whole(), _Parser(n, lean=False).whole()) for t, n in texts]
    goal = read_lean(scalar, names)
    try:
        said: Exponents = {}
        for tree, count in parts:
            said = _joined(said, _scaled(_exponents(tree, positive), _plain(count)))
        if doubled:
            said = {k: 2 * v for k, v in said.items() if k != TURN}
        want = _joined(said, _scaled(_exponents(goal, positive), sp.S.NegativeOne))
        turns = sp.simplify(want.pop(TURN, sp.S.Zero) / 2)
        if turns.is_Integer and all(sp.simplify(v) == 0 for v in want.values()):
            return f"scal_by (eq_of_exp_turn ({turns}))" if turns else "scal_at"
        why = "its powers are not written as those of the proof"
    except Uncovered as exc:
        why = str(exc)
    if doubled or any(count != _ONE for _, count in parts):
        raise Uncovered(why)
    try:
        value: sp.Expr = sp.S.One
        for tree, _ in parts:
            value = sp.expand(value * _element(tree))
        same = sp.expand(value - _element(goal)) == 0
    except Uncovered:
        if any(_has_sum(tree) for tree in (goal, *(tree for tree, _ in parts))):
            raise
        same = False
    if not same:
        raise Uncovered(why)
    return "scal_ring"


def _turn(tree: Tree) -> sp.Rational | None:
    """The half turns of a product of phases, None for another scalar."""
    kind, *args = tree
    if kind in ("exp", "om"):
        try:
            turn = _exponents(tree, ()).get(TURN, sp.S.Zero)
        except Uncovered:
            return None
        return turn if turn.is_Rational else None
    if kind in ("mul", "div"):
        a, b = map(_turn, args)
        return None if a is None or b is None else a + b if kind == "mul" else a - b
    if kind == "inv" or (kind == "pow" and args[1][0] == "num"):
        inner = _turn(args[0])
        return None if inner is None else -inner if kind == "inv" else inner * args[1][1]
    return None


def _turns(tree: Tree) -> list[sp.Rational]:
    """The half turns of the largest phases in ``tree``."""
    turn = _turn(tree)
    if turn is not None:
        return [turn]
    return [t for x in tree[1:] if isinstance(x, tuple) for t in _turns(x)]


def _phase(turn: sp.Rational, order: int) -> sp.Expr:
    """A phase as a signed power of the ``order``-th root of one, or, at order 0, by its value when
    the root has one in Lean, else as a name of its own."""
    if order:
        k = int(turn / 2 * order) % order
        half = order // 2
        return (-1) ** (k // half) * sp.Symbol("root") ** (k % half)
    part = (turn / 2) % 1
    if 24 % part.q == 0:
        return sp.expand(sp.cos(2 * sp.pi * part) + sp.I * sp.sin(2 * sp.pi * part))
    if 2 * part.p < part.q:
        return sp.Symbol(f"om {part.q} {part.p}")
    return -_phase(turn - 1, 0)


def _phased(tree: Tree, order: int) -> sp.Expr:
    """The scalar with its phases by :func:`_phase`, expanded."""
    turn = _turn(tree)
    if turn is not None:
        return _phase(turn, order)
    kind, *args = tree
    if kind == "num":
        return sp.Integer(args[0])
    if kind in ("I", "pi"):
        return sp.Symbol(kind) if order or kind == "pi" else sp.I
    if kind == "neg":
        return -_phased(args[0], order)
    if kind == "sqrt" or (kind == "pow" and args[1] == _HALF):
        if args[0][0] != "num":
            raise Uncovered("it holds a sum of phases and the root of an expression")
        root = sp.sqrt(args[0][1])
        return root if root.is_Integer or not order else _symbol(f"sqrt {args[0][1]}")
    if kind == "pow" and args[1][0] == "num":
        return sp.expand(_phased(args[0], order) ** args[1][1])
    if kind in ("add", "sub", "mul", "div"):
        a, b = (_phased(x, order) for x in args)
        if kind in ("add", "sub"):
            return a + b if kind == "add" else a - b
        return sp.expand(a * (b if kind == "mul" else _inverse(b)))
    if kind == "inv":
        return _inverse(_phased(args[0], order))
    raise Uncovered("it holds a sum of phases and a power that is not covered")


def _halved(value: sp.Expr, order: int) -> sp.Expr:
    """``value`` with the powers of the ``order``-th root below half a turn."""
    root, half = sp.Symbol("root"), order // 2
    return sp.expand(value).replace(
        lambda e: e.is_Pow and e.base == root and e.exp.is_Integer,
        lambda e: (-1) ** ((e.exp // half) % 2) * root ** (e.exp % half),
    )


def phase_sums(texts: Sequence[tuple[str, str]], scalar: str) -> None:
    """Uncovered when a sum of phases beyond the 24th roots of one, in a text's scalars without
    names, is not the export's ``scalar`` by the relation of a root of one to its opposite."""
    if "exp" not in "".join(t for t, _ in texts):
        return
    said = _ONE
    for text, count in texts:
        times = int(_plain(_Parser(count, lean=False).whole()))
        said = ("mul", said, ("pow", _Parser(text, lean=False).whole(), ("num", times)))
    goal = _Parser(scalar, lean=True).whole()
    if _has_name(goal):
        return
    turns = _turns(said) + _turns(goal)
    if not _has_sum(said) or all(24 % (t / 2).q == 0 for t in turns):
        return
    order = int(sp.ilcm(2, *((t / 2).q for t in turns)))
    if _halved(_phased(said, order) - _phased(goal, order), order) == 0:
        return
    if sp.expand(_phased(said, 0) - _phased(goal, 0)) != 0:
        raise Uncovered("it holds a sum of phases that the proof writes otherwise")
