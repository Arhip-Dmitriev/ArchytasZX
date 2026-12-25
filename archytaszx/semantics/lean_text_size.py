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

"""The normal form of sizes that ``text_sizes`` of ``ArchytasZX/ReadSym.lean`` compares.

A size is a sum of products of powers. Its form gives each product its number and the exponents of
its bases: the primes, the names and the sums under an open exponent. Exponents are forms too.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping
from typing import Any

from archytaszx.semantics.lean_text_scalar import Tree, Uncovered, read_lean

Form = frozenset[tuple[Any, int]]
"""The pairs of a product, itself pairs of a base and the form of its exponent, and its number."""

_LARGEST = 64
"""The largest number written out as an exponent of a sum."""

_LARGEST_POWER = 3_000
"""The largest number written out as another exponent."""

_MOST_BITS = 4_000
"""The most bits of a number."""


def _sum(terms: list[tuple[Any, int]]) -> Form:
    out: dict[Any, int] = {}
    for key, n in terms:
        out[key] = out.get(key, 0) + n
    return frozenset((k, n) for k, n in out.items() if n)


def _product(a: Form, b: Form) -> Form:
    terms = []
    for p, n in a:
        for q, m in b:
            powers = dict(p)
            for base, e in q:
                powers[base] = _sum([*powers.get(base, frozenset()), *e])
            terms.append((frozenset(powers.items()), n * m))
    return _sum(terms)


def _number(n: int) -> Form:
    if n.bit_length() > _MOST_BITS:
        raise Uncovered(f"a number has more than {_MOST_BITS} bits")
    return _sum([(frozenset(), n)])


def _factors(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    return {**out, n: out.get(n, 0) + 1} if n > 1 else out


def _power(base: Form, exponent: Form) -> Form:
    whole = dict(exponent).get(frozenset(), 0)
    rest = frozenset((k, n) for k, n in exponent if k)
    if whole > _LARGEST and len(base) > 1:
        raise Uncovered(f"a sum has an exponent of more than {_LARGEST}")
    if whole > _LARGEST_POWER:
        raise Uncovered(f"an exponent is more than {_LARGEST_POWER}")
    out = _number(1)
    if len(base) == 1:
        ((powers, n),) = base
        raised = {b: _product(e, _number(whole)) for b, e in powers} if whole else {}
        if whole * n.bit_length() > _MOST_BITS + whole:
            raise Uncovered(f"a number has more than {_MOST_BITS} bits")
        out = _sum([(frozenset(raised.items()), n**whole)])
    else:
        for _ in range(whole):
            out = _product(out, base)
    if not rest:
        return out
    if not base:
        raise Uncovered("0 has an open exponent")
    if len(base) == 1:
        ((powers, n),) = base
        bases = {b: _product(e, rest) for b, e in powers}
        for p, k in _factors(n).items():
            bases[p] = _product(_number(k), rest)
        return _product(out, _sum([(frozenset(bases.items()), 1)]))
    return _product(out, _sum([(frozenset({(base, rest)}), 1)]))


def size_form(tree: Tree) -> Form:
    """The normal form of ``tree``; Uncovered for a size with another operation than +, * and ^."""
    if tree[0] == "num":
        return _number(int(tree[1]))
    if tree[0] == "name":
        return _sum([(frozenset({(tree[1], _number(1))}), 1)])
    if tree[0] not in ("add", "mul", "pow"):
        raise Uncovered("a size is not written with +, * and ^")
    a, b = (size_form(x) for x in tree[1:])
    if tree[0] == "add":
        return _sum([*a, *b])
    return _product(a, b) if tree[0] == "mul" else _power(a, b)


def missing_size(said: Collection[Tree], proved: Collection[str], names: Mapping[str, str]) -> bool:
    """Whether a size of a text, ``said``, is none of the proof's by their forms, ``names`` having
    the texts' names by Lean variable."""
    trees = [read_lean(x, names) for x in proved]
    forms = set()
    for tree in trees:
        try:
            forms.add(size_form(tree))
        except Uncovered:
            continue
    return any(t not in trees and size_form(t) not in forms for t in said)
