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

"""The normal form of a scalar without names, computed as ``ArchytasZX/ReadForm.lean`` does.

A scalar is a sum of terms ``c sqrt(m) w^k``, ``c`` rational, ``m`` without square factors,
``w = exp(pi*I/h)`` and ``k < h``. :func:`form_tactic` gives the tactic that compares two of them
and refuses what the Lean computation refuses or what is beyond :data:`MOST_STEPS`.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterable, Sequence
from fractions import Fraction
from math import ceil, floor, gcd, lcm

from archytaszx.semantics.lean_text_scalar import Tree, Uncovered, parsed

Poly = dict[tuple[int, int], Fraction]
"""The coefficients by ``(m, k)``."""

MOST_STEPS = 4_000
"""The most additions of a term in one comparison."""

MOST_POWER = 400
"""The largest exponent."""

MOST_BITS = 4_000
"""The most bits of a number."""

_ONE: Poly = {(1, 0): Fraction(1)}
_ZERO = Fraction(0)
_PRIMES = (2, 3, 5, 7, 11, 13)


def _checked(n: int) -> int:
    if n > MOST_POWER:
        raise Uncovered(f"the exponent {n} is more than {MOST_POWER}")
    return n


def _exact(value: Fraction) -> Fraction:
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > MOST_BITS:
        raise Uncovered(f"a number has more than {MOST_BITS} bits")
    return value


Linear = tuple[Fraction, Fraction, Fraction, Fraction]


def _linear(tree: Tree) -> Linear:
    """``(r, p, i, t)`` for the exponent ``r + p*pi + i*I + t*pi*I``."""
    kind, *args = tree
    if kind == "num":
        return Fraction(args[0]), _ZERO, _ZERO, _ZERO
    if kind == "pi":
        return _ZERO, Fraction(1), _ZERO, _ZERO
    if kind == "I":
        return _ZERO, _ZERO, Fraction(1), _ZERO
    if kind == "neg":
        r, p, i, t = _linear(args[0])
        return -r, -p, -i, -t
    if kind == "inv":
        return _linear(("div", ("num", 1), args[0]))
    if kind == "pow" and args[1][0] == "num":
        x = _linear(args[0])
        if any(x[1:]):
            raise Uncovered("an exponent holds a power of pi or I")
        return _exact(x[0] ** _checked(args[1][1])), _ZERO, _ZERO, _ZERO
    if kind not in ("add", "sub", "mul", "div"):
        raise Uncovered("an exponent holds more than numbers, pi and I")
    a, b = map(_linear, args)
    if kind == "add":
        return a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]
    if kind == "sub":
        return a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3]
    if kind == "div":
        if any(b[1:]) or not b[0]:
            raise Uncovered("an exponent is divided by more than a number")
        return a[0] / b[0], a[1] / b[0], a[2] / b[0], a[3] / b[0]
    if (a[1] or a[3]) and (b[1] or b[3]):
        raise Uncovered("an exponent holds a square of pi")
    return (
        a[0] * b[0] - a[2] * b[2],
        a[0] * b[1] + a[1] * b[0] - a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] + a[2] * b[0],
        a[0] * b[3] + a[3] * b[0] + a[1] * b[2] + a[2] * b[1],
    )


def _rational(tree: Tree) -> Fraction:
    r, *rest = _linear(tree)
    if any(rest):
        raise Uncovered("a power has an exponent that is no rational number")
    return r


def _turn(tree: Tree) -> Fraction | None:
    """The half turns of a product of phases, None for another scalar."""
    kind, *args = tree
    if kind == "num":
        return _ZERO if args[0] == 1 else None
    if kind == "I":
        return Fraction(1, 2)
    if kind == "om":
        return Fraction(2) / _rational(args[0])
    if kind == "exp":
        r, p, i, t = _linear(args[0])
        if r or p or i:
            raise Uncovered("it holds an exponential that is no root of one")
        return t
    if kind in ("neg", "inv"):
        inner = _turn(args[0])
        return None if inner is None else inner + 1 if kind == "neg" else -inner
    if kind in ("mul", "div"):
        a, b = map(_turn, args)
        return None if a is None or b is None else a + b if kind == "mul" else a - b
    if kind == "pow" and args[1][0] == "num":
        inner = _turn(args[0])
        return None if inner is None else inner * args[1][1]
    return None


def _main(t: Fraction) -> Fraction:
    return t + 2 * floor((1 - t) / 2)


def _phases(tree: Tree) -> list[Fraction]:
    """The half turns of the phases that the form of ``tree`` holds."""
    kind, *args = tree
    if kind in ("exp", "om", "I"):
        return [_turn(tree) or _ZERO]
    if kind == "pow" and (t := _turn(tree)) is not None:
        return [t]
    if kind == "sqrt" or kind == "pow":
        d = 2 if kind == "sqrt" else _rational(args[1]).denominator
        t = _turn(args[0]) if d > 1 else None
        return _phases(args[0]) + ([] if t is None else [_main(t) / d])
    return [t for x in args if isinstance(x, tuple) for t in _phases(x)]


def _square(n: int) -> int:
    """The largest ``g`` found with ``g**2`` dividing ``n``."""
    g, p = 1, 2
    for _ in range(1000):
        if n < p * p:
            break
        if n % (p * p) == 0:
            n, g = n // (p * p), g * p
        else:
            p += 1
    return g


class _Forms:
    """The computation over ``exp(pi*I/h)``, its steps counted."""

    def __init__(self, h: int) -> None:
        self.h = h
        self.steps = 0

    def low(self, c: Fraction, m: int, k: int) -> tuple[tuple[int, int], Fraction]:
        k %= 2 * self.h
        return ((m, k), c) if k < self.h else ((m, k - self.h), -c)

    def put(self, out: Poly, key: tuple[int, int], c: Fraction) -> None:
        self.steps += len(out) + 1
        if self.steps > MOST_STEPS:
            raise Uncovered("it has too many terms")
        value = _exact(out.pop(key, _ZERO) + c)
        if value:
            out[key] = value

    def add(self, a: Poly, b: Poly) -> Poly:
        out = dict(b)
        for key, c in a.items():
            self.put(out, key, c)
        return out

    def mul(self, a: Poly, b: Poly) -> Poly:
        out: Poly = {}
        for (m, k), c in a.items():
            for (n, j), e in b.items():
                g = gcd(m, n)
                self.put(out, *self.low(c * e * g, m // g * (n // g), k + j))
        return out

    def power(self, a: Poly, n: int) -> Poly:
        out = _ONE
        for _ in range(_checked(n)):
            out = self.mul(out, a)
        return out

    def conj(self, a: Poly) -> Poly:
        out: Poly = {}
        for (m, k), c in a.items():
            self.put(out, *self.low(c, m, 2 * self.h - k))
        return out

    def inverse(self, a: Poly) -> Poly:
        if len(a) == 1:
            (((m, k), c),) = a.items()
            return dict([self.low(1 / (c * m), m, 2 * self.h - k)])
        signs: list[Callable[[tuple[int, int]], bool]] = [lambda x: self.h == 2 and x[1] == 1]
        signs += [lambda x, q=q: x[0] % q == 0 for q in _PRIMES]  # type: ignore[misc, unused-ignore]
        q, r = a, _ONE
        for sign in signs:
            if any(map(sign, q)):
                flipped = {x: -c if sign(x) else c for x, c in q.items()}
                q, r = self.mul(q, flipped), self.mul(r, flipped)
        if set(q) != {(1, 0)}:
            raise Uncovered("it divides by zero or by a sum whose inverse is not found")
        return {x: c / q[1, 0] for x, c in r.items()}

    def phase(self, t: Fraction) -> Poly:
        k = t * self.h
        if k.denominator == 1:
            return dict([self.low(Fraction(1), 1, int(k))])
        quarter = Fraction(1, 4)
        root = {(2, 0): quarter, (2, 1): -quarter, (6, 0): quarter, (6, 1): quarter}
        return self.power(root, int(t * 12) % 24)

    def part(self, tree: Tree, d: int) -> Poly:
        """``tree ** (1/d)``."""
        t = _turn(tree)
        if t is not None:
            return self.phase(_main(t) / d)
        value = self.form(tree) if d == 2 else {}
        c = value.get((1, 0), _ZERO)
        if d != 2 or len(value) != 1 or c <= 0:
            raise Uncovered(
                "it holds a root of more than a positive number, or a root other than the square "
                "root"
            )
        n = c.numerator * c.denominator
        g = _square(n)
        return {(n // g**2, 0): Fraction(g, c.denominator)}

    def form(self, tree: Tree) -> Poly:
        kind, *args = tree
        if kind == "num":
            return {(1, 0): _exact(Fraction(args[0]))} if args[0] else {}
        if kind in ("I", "exp", "om"):
            return self.phase(_turn(tree) or _ZERO)
        if kind == "neg":
            return {x: -c for x, c in self.form(args[0]).items()}
        if kind == "sqrt":
            return self.part(args[0], 2)
        if kind in ("add", "sub"):
            a, b = map(self.form, args)
            return self.add(a, b if kind == "add" else {x: -c for x, c in b.items()})
        if kind == "mul":
            return self.mul(self.form(args[0]), self.form(args[1]))
        if kind == "div":
            return self.mul(self.form(args[0]), self.inverse(self.form(args[1])))
        if kind == "inv":
            return self.mul(_ONE, self.inverse(self.form(args[0])))
        if kind != "pow":
            raise Uncovered(f"it holds {kind}")
        t = _turn(tree)
        if t is not None:
            return self.phase(t)
        x = _rational(args[1])
        base = self.form(args[0]) if x.denominator == 1 else self.part(args[0], x.denominator)
        out = self.power(base, abs(x.numerator))
        return self.inverse(out) if x < 0 else out


def _order(trees: Iterable[Tree]) -> int:
    """The ``h`` over which the forms of ``trees`` are computed."""
    order = lcm(*(t.denominator for tree in trees for t in _phases(tree)))
    return 2 if 12 % order == 0 else order


def form_tactic(texts: Sequence[tuple[str, str]], scalar: str, doubled: bool) -> str:
    """The tactic that proves the product of the texts' scalars, each with its count, equal to the
    export's ``scalar``; Uncovered when their forms differ or are not computed. ``doubled``: the
    text's side is the product with its conjugate."""
    parts = [(parsed(t), _linear(parsed(n))[0]) for t, n in texts]
    goal = parsed(scalar, lean=True)
    forms = _Forms(_order([goal, *(tree for tree, _ in parts)]))
    said = _ONE
    for tree, count in reversed(parts):
        value = forms.form(tree)
        said = forms.mul(value if count == 1 else forms.power(value, ceil(count)), said)
    if doubled:
        said = forms.mul(said, forms.conj(said))
    if said != forms.form(goal):
        raise Uncovered("the proof writes it in a form that is not reduced to the same")
    return f"scal_form {forms.h}"


Weight = Sequence[tuple[str, str]]
"""The entries of a weight: a level or the name for it, and the value."""

_CASE = re.compile(r"if k = (\d+) then (.*?) else (.*)", re.DOTALL)


def _at_level(tree: Tree, name: str, k: int) -> Tree:
    if tree == ("name", name):
        return ("num", k)
    return tuple(_at_level(x, name, k) if isinstance(x, tuple) else x for x in tree)


def _said_weight(weight: Weight, k: int) -> Tree:
    for level, value in weight:
        if not level.isdigit() or int(level) == k:
            return _at_level(parsed(value), level, k)
    return ("num", 1)


def _proved_weight(row: str, k: int) -> Tree:
    while case := _CASE.fullmatch(row.strip()):
        if int(case[1]) == k:
            row = case[2]
            break
        row = case[3]
    return _at_level(parsed(row, lean=True), "k", k)


def weight_order(weights: Sequence[Weight], rows: Sequence[tuple[str, int]]) -> int:
    """The ``h`` over which each of ``rows``, the export's weights as Lean terms over ``k`` with
    their dimensions, has the form of one of the text's ``weights`` or its conjugate; Uncovered
    without one."""
    said = [[_said_weight(w, k) for k in range(1, max(d for _, d in rows))] for w in weights]
    proved = [[_proved_weight(row, k) for k in range(d)] for row, d in rows]
    h = _order(x for xs in (*said, *proved) for x in xs)

    def form(tree: Tree) -> tuple[Poly, Poly]:
        forms = _Forms(h)
        value = forms.form(tree)
        return value, forms.conj(value)

    texts = [[form(x) for x in xs] for xs in said]
    if any(all(value == _ONE for value, _ in text) for text in texts):
        raise Uncovered("it is 1 at every level, and the proof leaves it out")
    for xs in proved:
        first, *want = (form(x)[0] for x in xs)
        if first != _ONE:
            raise Uncovered("the proof writes a weight that is not 1 at level 0")
        if not any(
            all(pair[c] == x for pair, x in zip(text, want, strict=False))
            for text in texts
            for c in (0, 1)
        ):
            raise Uncovered("the proof writes a weight in a form that is not reduced to the same")
    return h
