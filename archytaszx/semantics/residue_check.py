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

"""Randomised equality check of two diagrams at concrete counts, in exact arithmetic modulo primes.

:func:`residue_check` lays out both diagrams copy by copy, puts one random vector on each boundary
leg, contracts each side to one residue and compares. Numbers go through a ring homomorphism from
the cyclotomic integers (a random primitive root of unity modulo a random prime), so there is no
rounding. The module reads the stored fields of a :class:`~archytaszx.diagram.graph.Diagram` and
calls no expansion, substitution, contraction or scalar normalisation of the engine.
:mod:`archytaszx.semantics.decision_check` runs it on the pairs behind an EQUAL.

A result is ``pass`` (with an upper bound on the chance that an unequal pair passes),
``mismatch``, or ``not run`` with what stopped it. The limits count operations and elements, and
the seed is a hash of the pair, so a run repeats exactly on any machine.
"""

from __future__ import annotations

import contextvars
import hashlib
import heapq
import math
import random
from collections.abc import Hashable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

import mpmath  # type: ignore[import-untyped]
import numpy as np
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.diagram.graph import Diagram, Direction, PortRef

__all__ = ["WORK_LIMIT", "ResidueCheck", "residue_check"]

WORK_LIMIT = 4_000_000
"""The default work of one check, one unit being about a microsecond on a laptop."""
_MAX_BYTES = 1 << 29
_PRIME_BITS = 62
_MAX_SUM_TERMS = 1 << 14
_MAX_GAUSS_PRIME = 1 << 16
_FLOAT_BITS = 3000
_SMALL_PRIMES = tuple(int(q) for q in sp.primerange(_MAX_GAUSS_PRIME))

Env = Mapping[str, int]
Monomial = tuple[tuple[str, int], ...]
Poly = dict[Monomial, Fraction]
Key = Hashable


class _NotRun(Exception):
    """The check cannot be carried out, as the message says."""


class _WorkLimit(_NotRun):
    """The work of the check is used up."""


@dataclass(slots=True)
class _Budget:
    """The work done so far, in units, and its limit."""

    limit: int
    spent: int = 0


_BUDGET: contextvars.ContextVar[_Budget | None] = contextvars.ContextVar(
    "residue_check_budget", default=None
)


def _spend(units: int) -> None:
    """Count ``units`` of work; raise at the limit."""
    budget = _BUDGET.get()
    if budget is None:
        return
    budget.spent += units
    if budget.spent > budget.limit:
        raise _WorkLimit(f"over {budget.limit} units of work")


@dataclass(frozen=True, slots=True)
class ResidueCheck:
    """The outcome of one :func:`residue_check`."""

    status: str
    """``"pass"``, ``"mismatch"`` or ``"not run"``."""
    reason: str = ""
    bound: float | None = None
    """For a pass: an upper bound on the chance that an unequal pair passes."""
    legs: int = 0
    seed: int = 0
    primes: tuple[int, ...] = ()
    residues: tuple[tuple[int, int], ...] = ()
    """Per prime, the residues of the two sides."""
    work: int = 0
    """The units of work counted, at most the limit plus one step."""


# -- integer and phase polynomials ----------------------------------------------------------


def _constant(poly: Poly) -> Fraction | None:
    """The value of a constant polynomial, else None."""
    if not poly:
        return Fraction(0)
    if len(poly) == 1 and () in poly:
        return poly[()]
    return None


def _poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for mono, c in b.items():
        total = out.get(mono, Fraction(0)) + c
        if total:
            out[mono] = total
        else:
            out.pop(mono, None)
    return out


def _poly_mul(a: Poly, b: Poly) -> Poly:
    """The product, with powers of the letter ``I`` reduced by ``I**2 == -1``."""
    out: Poly = {}
    _spend(4 * len(a) * len(b))
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            powers = dict(m1)
            for name, e in m2:
                powers[name] = powers.get(name, 0) + e
            c = c1 * c2
            turns = powers.pop("I", 0) % 4
            if turns >= 2:
                c = -c
            if turns % 2:
                powers["I"] = 1
            mono = tuple(sorted((n, e) for n, e in powers.items() if e))
            out = _poly_add(out, {mono: c})
    return out


def _whole(expr: sp.Basic, env: Env) -> int:
    """The integer value of ``expr``."""
    value = _constant(_poly(expr, env))
    if value is None or value.denominator != 1:
        raise _NotRun(f"no integer value for {expr}")
    return value.numerator


def _ranges(expr: sp.Basic, env: Env) -> Iterator[dict[str, int]]:
    """The assignments of a finite sum's or product's variables, over ``env``."""
    limits = list(reversed(expr.args[1:]))
    todo: list[tuple[int, dict[str, int]]] = [(0, dict(env))]
    count = 0
    while todo:
        depth, here = todo.pop()
        if depth == len(limits):
            count += 1
            if count > _MAX_SUM_TERMS:
                raise _NotRun("a scalar sum with too many terms")
            yield here
            continue
        name, low, high = limits[depth].args
        first, last = _whole(low, here), _whole(high, here)
        if last - first > _MAX_SUM_TERMS:
            raise _NotRun("a scalar sum with too many terms")
        todo += [(depth + 1, {**here, str(name): v}) for v in range(first, last + 1)]


def _integer_function(expr: sp.Basic, env: Env) -> int | None:
    """The value of a delta, gcd, residue or rounding function at constants; None for any other
    expression."""
    name = type(expr).__name__
    if name == "KroneckerDelta":
        difference = _constant(_poly(expr.args[0] - expr.args[1], env))
        if difference is None:
            raise _NotRun(f"no value for {expr}")
        return int(difference == 0)
    if name in ("ModDelta", "ModGcd", "ModResidue", "Mod"):
        a, m = _whole(expr.args[0], env), _whole(expr.args[1], env)
        if m < 1:
            raise _NotRun(f"modulus {m} in {expr}")
        if name == "ModDelta":
            return int(a % m == 0)
        return math.gcd(a, m) if name == "ModGcd" else a % m
    if name in ("floor", "ceiling", "Abs", "Max", "Min"):
        values = [_constant(_poly(a, env)) for a in expr.args]
        if any(v is None for v in values):
            raise _NotRun(f"no value for {expr}")
        known = [v for v in values if v is not None]
        if name == "floor":
            return math.floor(known[0])
        if name == "ceiling":
            return math.ceil(known[0])
        result = abs(known[0]) if name == "Abs" else max(known) if name == "Max" else min(known)
        if result.denominator != 1:
            raise _NotRun(f"no integer value for {expr}")
        return result.numerator
    return None


def _poly(expr: sp.Basic, env: Env) -> Poly:
    """``expr`` at ``env`` as a rational polynomial in its other symbols and the letters ``I``
    and ``pi``."""
    _spend(4)
    if expr.is_Rational:
        value = Fraction(int(expr.p), int(expr.q))
        return {(): value} if value else {}
    if expr.is_Symbol:
        name = str(expr.name)
        if name in env:
            return {(): Fraction(env[name])} if env[name] else {}
        if expr.is_integer:
            raise _NotRun(f"no value for the integer {name}")
        return {((name, 1),): Fraction(1)}
    if expr is sp.I or expr is sp.pi:
        return {(("I" if expr is sp.I else "pi", 1),): Fraction(1)}
    if expr.is_Add:
        out: Poly = {}
        for arg in expr.args:
            out = _poly_add(out, _poly(arg, env))
        return out
    if expr.is_Mul:
        out = {(): Fraction(1)}
        for arg in expr.args:
            out = _poly_mul(out, _poly(arg, env))
            if not out:
                return out
        return out
    if expr.is_Pow:
        e = _whole(expr.args[1], env)
        base = _poly(expr.args[0], env)
        value_of_base = _constant(base)
        if value_of_base is not None:
            if value_of_base == 0 and e < 0:
                raise _NotRun(f"division by zero in {expr}")
            power = value_of_base**e
            return {(): power} if power else {}
        if not 0 <= e <= 64:
            raise _NotRun(f"power {expr} of a free symbol")
        out = {(): Fraction(1)}
        for _ in range(e):
            out = _poly_mul(out, base)
        return out
    if type(expr).__name__ == "Sum":
        out = {}
        for here in _ranges(expr, env):
            out = _poly_add(out, _poly(expr.args[0], here))
        return out
    whole = _integer_function(expr, env)
    if whole is None:
        raise _NotRun(f"unsupported expression {type(expr).__name__}")
    return {(): Fraction(whole)} if whole else {}


# -- number rings ---------------------------------------------------------------------------


class _Sizes:
    """The collecting pass: a number is its ``(height, degree)`` bound, and the root order and
    the denominators of the free phases are recorded."""

    def __init__(self) -> None:
        self.order = 8
        self.shares: dict[Monomial, int] = {}
        self.radicands: set[int] = set()

    def const(self, value: Fraction) -> tuple[float, Fraction]:
        if not value:
            return (0.0, Fraction(0))
        return (math.log2(abs(value.numerator)) + math.log2(value.denominator), Fraction(0))

    def add(self, parts: Sequence[Any]) -> tuple[float, Fraction]:
        return (
            sum(p[0] for p in parts) + math.log2(max(1, len(parts))),
            sum((p[1] for p in parts), Fraction(0)),
        )

    def mul(self, a: Any, b: Any) -> tuple[float, Fraction]:
        return (a[0] + b[0], a[1] + b[1])

    def power(self, a: Any, e: int) -> tuple[float, Fraction]:
        return (abs(e) * a[0], abs(e) * a[1])

    def turn(self, turns: Poly, conj: bool) -> tuple[float, Fraction]:
        degree = Fraction(0)
        for mono, c in turns.items():
            if mono == ():
                self.order = math.lcm(self.order, c.denominator)
            else:
                self.shares[mono] = math.lcm(self.shares.get(mono, 1), c.denominator)
                degree += abs(c)
        return (0.0, degree)

    def root_of(self, primes: Iterable[int]) -> tuple[float, Fraction]:
        height = 0.0
        for q in primes:
            height += math.log2(q)
            if q > _MAX_GAUSS_PRIME:
                self.radicands.add(q)
            else:
                self.order = math.lcm(self.order, 8 if q == 2 else 4 * q)
        return (height, Fraction(0))

    def free(self, name: str, conj: bool) -> tuple[float, Fraction]:
        return (0.0, Fraction(1))


class _Floats:
    """Complex numbers of :data:`_FLOAT_BITS` bits."""

    def __init__(self) -> None:
        self.mp = mpmath.MPContext()
        self.mp.prec = _FLOAT_BITS

    def const(self, value: Fraction) -> Any:
        _spend(40)
        return self.mp.mpf(value.numerator) / value.denominator

    def add(self, parts: Sequence[Any]) -> Any:
        return sum(parts, self.mp.mpf(0))

    def mul(self, a: Any, b: Any) -> Any:
        return a * b

    def power(self, a: Any, e: int) -> Any:
        return a**e

    def turn(self, turns: Poly, conj: bool) -> Any:
        if any(turns.keys() - {()}):
            raise _NotRun("a root of a number with free phases")
        _spend(400)
        angle = 2 * self.const(turns.get((), Fraction(0)))
        return self.mp.expjpi(-angle if conj else angle)

    def root_of(self, primes: Iterable[int]) -> Any:
        return self.mp.sqrt(math.prod(primes))

    def free(self, name: str, conj: bool) -> Any:
        raise _NotRun("a root of a number with free symbols")


class _Residues:
    """The residues modulo a random prime ``p == 1 mod order``, a random primitive root of that
    order, a random unit per free phase and free scalar symbol, and a root of random sign of each
    large factor (independent of the roots of unity of that order)."""

    def __init__(self, sizes: _Sizes, rng: random.Random) -> None:
        n = sizes.order
        large = sorted(sizes.radicands)
        if any(math.gcd(q, n * math.prod(large[:i])) > 1 for i, q in enumerate(large)):
            raise _NotRun("a large factor under two roots or under a root and in a phase")
        factors = _prime_factors(n)
        bits = _PRIME_BITS + n.bit_length()
        while True:
            _spend(10 + bits**3 // 1_000_000)
            p = rng.randrange(1 << _PRIME_BITS, 1 << (_PRIME_BITS + 1)) * n + 1
            if sp.isprime(p) and all(pow(q, (p - 1) // 2, p) == 1 for q in large):
                break
        while True:
            root = pow(rng.randrange(2, p - 1), (p - 1) // n, p)
            if all(pow(root, n // q, p) != 1 for q in factors):
                break
        self.p, self.order, self.root = p, n, root
        self.shares = sizes.shares
        self._rng = rng
        self._units: dict[Hashable, int] = {}
        self._roots: dict[int, int] = {
            q: rng.choice([1, -1]) * int(sp.sqrt_mod(q, p)) % p for q in large
        }

    def unit(self, key: Hashable) -> int:
        """A fixed random nonzero residue per ``key``."""
        if key not in self._units:
            self._units[key] = self._rng.randrange(1, self.p)
        return self._units[key]

    def const(self, value: Fraction) -> int:
        return value.numerator * pow(value.denominator, -1, self.p) % self.p

    def add(self, parts: Sequence[Any]) -> int:
        return int(sum(parts) % self.p)

    def mul(self, a: Any, b: Any) -> int:
        return int(a * b % self.p)

    def power(self, a: Any, e: int) -> int:
        if e < 0 and a == 0:
            raise _NotRun("division by a scalar that vanishes modulo the prime")
        return int(pow(a, e, self.p))

    def turn(self, turns: Poly, conj: bool) -> int:
        out = 1
        for mono, c in turns.items():
            sign = -1 if conj else 1
            if mono == ():
                e = c.numerator * (self.order // c.denominator) * sign
                out = out * pow(self.root, e % self.order, self.p) % self.p
            else:
                e = int(c * self.shares[mono]) * sign
                out = out * pow(self.unit(mono), e, self.p) % self.p
        return out

    def root_of(self, primes: Iterable[int]) -> int:
        """The product of the positive square roots of distinct primes, as Gauss sums."""
        out = 1
        for q in primes:
            if q not in self._roots:
                if q == 2:
                    eighth = pow(self.root, self.order // 8, self.p)
                    value = eighth + pow(eighth, -1, self.p)
                else:
                    step = pow(self.root, self.order // q, self.p)
                    _spend(q)
                    value, power = 0, 1
                    squares = {x * x % q for x in range(1, q)}
                    for a in range(1, q):
                        power = power * step % self.p
                        value += power if a in squares else -power
                    if q % 4 == 3:
                        value *= -pow(self.root, self.order // 4, self.p)
                self._roots[q] = value % self.p
            out = out * self._roots[q] % self.p
        return out

    def free(self, name: str, conj: bool) -> int:
        return self.unit(("scalar", name, conj))


def _prime_factors(n: int) -> list[int]:
    """The primes dividing ``n``, at most one of them above :data:`_MAX_GAUSS_PRIME`."""
    out = []
    _spend(1000)
    for q in _SMALL_PRIMES:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
    if n > 1:
        if not sp.isprime(n):
            raise _NotRun("a root of unity of an order with large factors")
        out.append(n)
    return out


Ring = _Sizes | _Residues | _Floats


def _turns_of(expr: sp.Basic, env: Env) -> Poly:
    """``x`` with ``expr == 2 pi i x``."""
    out: Poly = {}
    for mono, c in _poly(expr, env).items():
        powers = dict(mono)
        if powers.pop("I", 0) != 1 or powers.pop("pi", 0) != 1:
            raise _NotRun("an exponential off the unit circle")
        out[tuple(sorted(powers.items()))] = c / 2
    return out


def _square_root(ring: Ring, value: Fraction) -> Any:
    """The positive square root of a positive rational, factors above :data:`_MAX_GAUSS_PRIME`
    taken together."""
    _spend(50)
    rest, square, primes = value.numerator * value.denominator, 1, []
    for q in _SMALL_PRIMES:
        if rest == 1:
            break
        e = 0
        while rest % q == 0:
            rest //= q
            e += 1
        square *= q ** (e // 2)
        if e % 2:
            primes.append(q)
    whole = math.isqrt(rest)
    if whole * whole == rest:
        square *= whole
    else:
        primes.append(rest)
    return ring.mul(ring.const(Fraction(square, value.denominator)), ring.root_of(primes))


def _cosine_root(ring: Ring, base: sp.Basic, env: Env, conj: bool) -> Any:
    """The principal square root of a real ``base`` of the form ``r (1 + cos t)``, ``r`` rational
    and ``t`` a rational angle: ``sqrt(2 r) cos(t / 2)``."""
    floats = _Floats()
    mp = floats.mp
    value = _number(floats, base, env, False)
    size = abs(mp.re(value))
    small = mp.mpf(2) ** (-_FLOAT_BITS // 2)
    if abs(mp.im(value)) > small or size < small:
        raise _NotRun("an unsupported root")
    for parts in (1, 8, 16, 10, 12, 24, 32):
        for a in range((parts + 1) // 2):
            ratio = size / (1 + mp.cospi(mp.mpf(2 * a) / parts))
            _spend(2000)
            r = _close_fraction(ratio)
            if r is None:
                continue
            turns: Poly = {(): Fraction(a, 2 * parts)}
            back: Poly = {(): Fraction(-a, 2 * parts)}
            half = ring.mul(
                ring.const(Fraction(1, 2)),
                ring.add([ring.turn(turns, False), ring.turn(back, False)]),
            )
            root = ring.mul(_square_root(ring, 2 * r), half)
            if mp.re(value) < 0:
                root = ring.mul(root, ring.turn({(): Fraction(1, 4)}, conj))
            if isinstance(ring, _Residues) and ring.power(root, 2) != _number(
                ring, base, env, conj
            ):
                raise _NotRun("an unsupported root")
            return root
    raise _NotRun("an unsupported root")


def _close_fraction(value: Any) -> Fraction | None:
    """The fraction of denominator below ``2 ** (bits / 4)`` within ``2 ** (-3 bits / 4)`` of a
    positive ``value``, else None."""
    scaled = Fraction(int(value * 2**_FLOAT_BITS), 2**_FLOAT_BITS)
    near = scaled.limit_denominator(2 ** (_FLOAT_BITS // 4))
    if near <= 0 or abs(near - scaled) > Fraction(1, 2 ** (3 * _FLOAT_BITS // 4)):
        return None
    return near


def _number(ring: Ring, expr: sp.Basic, env: Env, conj: bool) -> Any:
    """The number ``expr`` at ``env`` in ``ring``, or its complex conjugate."""
    _spend(4)
    if expr.is_Rational:
        return ring.const(Fraction(int(expr.p), int(expr.q)))
    if expr is sp.I:
        return ring.turn({(): Fraction(1, 4)}, conj)
    if expr.is_Symbol:
        if str(expr.name) in env:
            return ring.const(Fraction(env[str(expr.name)]))
        if expr.is_integer:
            raise _NotRun(f"no value for the integer {expr.name}")
        return ring.free(str(expr.name), conj and expr.is_real is not True)
    if expr.is_Add:
        return ring.add([_number(ring, a, env, conj) for a in expr.args])
    name = type(expr).__name__
    if name == "Sum":
        return ring.add([_number(ring, expr.args[0], here, conj) for here in _ranges(expr, env)])
    if expr.is_Mul or name == "Product":
        out = ring.const(Fraction(1))
        for factor, here in (
            [(a, env) for a in expr.args]
            if expr.is_Mul
            else [(expr.args[0], here) for here in _ranges(expr, env)]
        ):
            out = ring.mul(out, _number(ring, factor, here, conj))
        return out
    if name == "exp":
        return ring.turn(_turns_of(expr.args[0], env), conj)
    if name in ("cos", "sin"):
        turns = _turns_of(expr.args[0] * sp.I, env)
        back = {m: -c for m, c in turns.items()}
        up, down = ring.turn(turns, False), ring.turn(back, False)
        if name == "sin":
            quarter = ring.turn({(): Fraction(-1, 4)}, False)
            up = ring.mul(up, quarter)
            down = ring.mul(down, ring.turn({(): Fraction(1, 4)}, False))
        return ring.mul(ring.const(Fraction(1, 2)), ring.add([up, down]))
    if name == "conjugate":
        return _number(ring, expr.args[0], env, not conj)
    if expr.is_Pow:
        return _power(ring, expr, env, conj)
    whole = _integer_function(expr, env)
    if whole is None:
        raise _NotRun(f"unsupported scalar {name}")
    return ring.const(Fraction(whole))


def _power(ring: Ring, expr: sp.Basic, env: Env, conj: bool) -> Any:
    """:func:`_number` of a power with an integer or half-integer exponent, or of a power of
    -1 or i."""
    base, exponent = expr.args
    e = _constant(_poly(exponent, env))
    if e is None:
        raise _NotRun(f"a power with the free exponent {exponent}")
    if e.denominator == 1:
        return ring.power(_number(ring, base, env, conj), e.numerator)
    if base is sp.I:
        return ring.turn({(): e / 4}, conj)
    try:
        value = _constant(_poly(base, env))
    except _NotRun:
        value = None
    if value is None and e.denominator == 2:
        root = _cosine_root(ring, base, env, conj)
        return ring.mul(root, ring.power(_number(ring, base, env, conj), math.floor(e)))
    if value is None or value == 0:
        raise _NotRun(f"unsupported root {expr}")
    phase = ring.turn({(): e / 2}, conj) if value < 0 else ring.const(Fraction(1))
    if abs(value) == 1:
        return phase
    if e.denominator != 2:
        raise _NotRun(f"unsupported root {expr}")
    whole = ring.power(ring.const(abs(value)), math.floor(e))
    return ring.mul(phase, ring.mul(whole, _square_root(ring, abs(value))))


# -- copy layout ----------------------------------------------------------------------------


@dataclass(slots=True)
class _Tensor:
    """One generator instance: its leg variables, outputs then inputs."""

    kind: str
    outs: list[int]
    ins: list[int]
    phase: Any
    env: dict[str, int]
    dim: int
    conj: bool = False


@dataclass(slots=True)
class _Net:
    """A diagram at concrete counts: tensors over joined leg variables, the boundary variables
    (outputs then inputs) and the scalar factors."""

    dims: list[int] = field(default_factory=list)
    up: list[int] = field(default_factory=list)
    tensors: list[_Tensor] = field(default_factory=list)
    outs: list[int] = field(default_factory=list)
    ins: list[int] = field(default_factory=list)
    scalars: list[tuple[Any, dict[str, int], bool]] = field(default_factory=list)
    grounds: list[int] = field(default_factory=list)

    def new(self, dim: int) -> int:
        self.dims.append(dim)
        self.up.append(len(self.up))
        return len(self.up) - 1

    def find(self, v: int) -> int:
        while self.up[v] != v:
            self.up[v] = self.up[self.up[v]]
            v = self.up[v]
        return v

    def join(self, a: int, b: int) -> None:
        a, b = self.find(a), self.find(b)
        if self.dims[a] != self.dims[b]:
            raise _NotRun(f"a wire joins dimensions {self.dims[a]} and {self.dims[b]}")
        self.up[max(a, b)] = min(a, b)


Port = tuple[Key, bool, int]
"""A port: its node (or link end), whether it is an output, its position."""
Context = tuple[Any, ...]
"""The copy tags of the enclosing boxes, outermost first."""


def _port(ref: PortRef) -> Port:
    return (ref.node_id, ref.direction is Direction.OUTPUT, ref.index)


class _Layout:
    """The copy-by-copy layout of one diagram at the counts ``env``."""

    def __init__(self, diagram: Diagram, env: Env, max_nodes: int) -> None:
        self.net = _Net()
        self.env = dict(env)
        self.nodes: Mapping[Any, Any] = diagram.nodes
        for box in diagram.bang_boxes.values():
            for name in (box.index, box.pair_index, box.level, box.position):
                if name is not None:
                    self.env.pop(name, None)
        self.boxes: dict[Key, Any] = {k: b for k, b in diagram.bang_boxes.items() if b.node_scope}
        self.grown: dict[Port, list[Any]] = {}
        for _, box in sorted(diagram.bang_boxes.items()):
            for ref in box.port_scope:
                self.grown.setdefault(_port(ref), []).append(box.multiplicity)
        self.parents: dict[Key, Key | None] = {}
        for k, b in self.boxes.items():
            holder = b.parent
            while holder is not None and holder not in self.boxes:
                holder = diagram.bang_boxes[holder].parent
            self.parents[k] = holder
        self.max_nodes = max_nodes
        self.paths: dict[Key, tuple[Key, ...]] = {}
        self.dims: dict[tuple[Any, Context], int] = {}
        self.envs: dict[Key, dict[Context, dict[str, int]]] = {None: {(): self.env}}
        self.kids: dict[tuple[Key, Context], list[Any]] = {}
        self.ends: dict[Key, tuple[Any, bool, Key]] = {}
        self.zips: dict[Key, Key] = {}
        self.legs: dict[tuple[Key, Context], dict[tuple[bool, int], list[int]]] = {}
        self.special: dict[Port, Port] = {}
        self.leaves: dict[Port, Key] = {}
        self._build(diagram)

    # copies

    def path(self, node: Key) -> tuple[Key, ...]:
        """The boxes holding ``node``, outermost first."""
        if node not in self.paths:
            holders = [k for k, b in self.boxes.items() if node in b.node_scope]
            chain: list[Key] = []
            here: Key | None = None
            while len(chain) < len(holders):
                below = [k for k in holders if self.parents[k] == here]
                if len(below) != 1:
                    raise _NotRun(f"the boxes over node {node} are not nested")
                here = below[0]
                chain.append(here)
            self.paths[node] = tuple(chain)
        return self.paths[node]

    def count(self, mult: Any, env: Env) -> int:
        """The value of a multiplicity."""
        k = _whole(mult.to_sympy(), env)
        if k < 0:
            raise _NotRun(f"the copy count {mult} is {k}")
        if k > self.max_nodes:
            raise _NotRun(f"more than {self.max_nodes} copies")
        return k

    def copies(self, key: Key, env: dict[str, int]) -> list[tuple[Any, dict[str, int]]]:
        """The copy tags of box ``key`` in a context reading ``env``, each with its indices."""
        if key in self.zips:
            child = self.boxes[self.zips[key]]
            k = self.count(child.multiplicity, env)
            return [(j, {child.index: j} if child.index else {}) for j in range(k)]
        box = self.boxes[key]
        k = self.count(box.multiplicity, env) if box.feed is None else 0
        named: list[tuple[Any, list[tuple[str | None, int]]]]
        if box.pair_of is not None:
            over = self.boxes[box.pair_of]
            size = self.count(over.multiplicity, env)
            named = [
                ((i, j), [(over.index, i), (box.pair_index, j)])
                for i in range(size)
                for j in range(i + 1, size)
            ]
        elif box.tree:
            coords = self.coordinates(len(box.tree), k)
            named = [
                (c, [(box.level, c[0]), (box.position, c[1]), (box.index, i)])
                for i, c in enumerate(coords)
            ]
        else:
            if box.feed is not None:
                tree = self.boxes[box.feed]
                k = len(tree.tree) ** self.count(tree.multiplicity, env)
            named = [(m, [(box.index, m)]) for m in range(k)]
        return [(tag, {n: v for n, v in names if n is not None}) for tag, names in named]

    def coordinates(self, b: int, k: int) -> list[tuple[int, int]]:
        """The ``(level, position)`` pairs of a ``b``-ary tree of depth ``k``."""
        if k and b > 1 and k * math.log2(b) > math.log2(self.max_nodes):
            raise _NotRun(f"more than {self.max_nodes} copies")
        return [(level, pos) for level in range(1, k + 1) for pos in range(b ** (level - 1))]

    def contexts(self, key: Key | None) -> dict[Context, dict[str, int]]:
        """Every copy of box ``key`` in every copy of the boxes around it, with its symbols."""
        if key not in self.envs:
            found: dict[Context, dict[str, int]] = {}
            for ctx, env in self.contexts(self.parents[key]).items():
                tags = []
                for tag, names in self.copies(key, env):
                    _spend(4)
                    if any(n in env for n in names):
                        raise _NotRun(f"the index names {sorted(names)} are used twice")
                    tags.append(tag)
                    found[(*ctx, tag)] = {**env, **names}
                self.kids[(key, ctx)] = tags
                if len(found) > self.max_nodes:
                    raise _NotRun(f"more than {self.max_nodes} copies")
            self.envs[key] = found
        return self.envs[key]

    def tags(self, key: Key, ctx: Context) -> list[Any]:
        """The copy tags of box ``key`` inside the context ``ctx``."""
        self.contexts(key)
        return self.kids[(key, ctx)]

    # legs

    def dim(self, port: Port, ctx: Context) -> int:
        """The dimension of ``port`` in context ``ctx``."""
        node, output, index = port
        if node in self.ends:
            expr, last, inside = self.ends[node]
            box = self.boxes[inside]
            count = len(self.tags(inside, ctx[: len(self.path_of_box(inside)) - 1]))
            first = {box.index: count - 1 if last else 0, box.level: 1, box.position: 0}
            env = self.contexts(self.path(node)[-1] if self.path(node) else None)[ctx]
            env = {**env, **{n: v for n, v in first.items() if n is not None}}
        else:
            legs = self.nodes[node].outputs if output else self.nodes[node].inputs
            if index >= len(legs):
                raise _NotRun(f"port {port} does not exist")
            expr = legs[index].dim.to_sympy()
            env = self.contexts(self.path(node)[-1] if self.path(node) else None)[ctx]
        names = tuple(sorted((s.name, env.get(s.name)) for s in expr.free_symbols))
        key = (expr, names)
        if key not in self.dims:
            self.dims[key] = _whole(expr, env)
            if self.dims[key] < 1:
                raise _NotRun(f"dimension {self.dims[key]}")
        return self.dims[key]

    def leg(self, port: Port, ctx: Context) -> int:
        """A new leg of ``port`` in context ``ctx``."""
        _spend(12)
        v = self.net.new(self.dim(port, ctx))
        self.legs.setdefault((port[0], ctx), {}).setdefault(port[1:], []).append(v)
        return v

    def extend(
        self, path: Sequence[Key], ctx: Context, fixed: Mapping[Key, tuple[Any, int]]
    ) -> Iterator[Context]:
        """Every context of ``path`` starting with ``ctx``, each box of ``fixed`` at its tag and
        of its count."""
        if len(ctx) == len(path):
            yield ctx
            return
        key = path[len(ctx)]
        tags = self.tags(key, ctx)
        if key in fixed:
            tag, count = fixed[key]
            if len(tags) != count:
                raise _NotRun("boxes wired copy to copy differ in count")
            tags = [tag]
        for tag in tags:
            yield from self.extend(path, (*ctx, tag), fixed)

    def group(self, key: Key) -> Key:
        """The root of the alignment group of box ``key``."""
        if key in self.zips:
            return key
        root = self.boxes[key].align
        return key if root is None else root

    def tied(self, x: Key, y: Key, ends: tuple[Port, Port]) -> str | None:
        """How the copies of two boxes are wired: ``same`` copy to copy, ``left`` or ``right``
        for a pair box ``x`` over ``y``, None for every copy to every copy."""
        if x in self.zips or y in self.zips:
            return "same"
        if self.group(x) == self.group(y):
            return "same"
        box = self.boxes[x]
        if box.pair_of == y:
            if ends[1] in {_port(r) for r in box.left_ports}:
                return "left"
            if ends[1] in {_port(r) for r in box.right_ports}:
                return "right"
            raise _NotRun("a pair box wired to neither a left nor a right port")
        return None

    def wire(self, a: Port, b: Port) -> None:
        """Every copy of the wire between ``a`` and ``b``."""
        pa, pb = self.path(a[0]), self.path(b[0])
        shared = 0
        while shared < min(len(pa), len(pb)) and pa[shared] == pb[shared]:
            shared += 1
        if any(self.boxes[y].pair_of in pa for y in pb[shared:] if y in self.boxes):
            a, b, pa, pb = b, a, pb, pa
        ties = [
            (i, y, how)
            for i in range(shared, len(pa))
            for y in pb[shared:]
            if (how := self.tied(pa[i], y, (a, b))) is not None
        ]
        for i, y, how in ties:
            deeper = i != shared or y != pb[shared]
            if deeper and (how != "same" or pa[i] in self.zips or y in self.zips):
                raise _NotRun("copy-to-copy wiring below another box")
        for base in self.contexts(pa[shared - 1] if shared else None):
            for left in self.extend(pa, base, {}):
                fixed = {}
                for i, y, how in ties:
                    if how == "same":
                        fixed[y] = left[i], len(self.tags(pa[i], left[:i]))
                    else:
                        tag = left[i][0 if how == "left" else 1]
                        fixed[y] = tag, len(self.tags(y, base))
                for right in self.extend(pb, base, fixed):
                    self.net.join(self.leg(a, left), self.leg(b, right))
            if any(how == "same" for _, _, how in ties) and not self.level(pa, pb, base, ties):
                raise _NotRun("boxes wired copy to copy differ in count")

    def level(
        self,
        pa: Sequence[Key],
        pb: Sequence[Key],
        base: Context,
        ties: Sequence[tuple[int, Key, str]],
    ) -> bool:
        """Whether, in the context ``base``, tied boxes directly below it have equal counts."""
        return all(
            len(self.tags(pa[i], base)) == len(self.tags(y, base))
            for i, y, _ in ties
            if i == len(base) and y == pb[len(base)]
        )

    # links and trees

    def end(self, port: Port, box: Key, last: bool, child: Key | None) -> Port:
        """An identity standing between ``port`` and whatever the stored diagram joins it to; its
        port facing outwards."""
        node = ("end", box, port)
        parent = self.path_of_box(box)[:-1]
        if child is not None:
            zipped = ("zip", box, port)
            self.zips[zipped] = child
            self.parents[zipped] = self.parents[box]
            parent = (*parent, zipped)
        self.paths[node] = parent
        legs = self.nodes[port[0]].outputs if port[1] else self.nodes[port[0]].inputs
        self.ends[node] = (legs[port[2]].dim.to_sympy(), last, box)
        self.special[port] = (node, True, 0)
        return (node, True, 0)

    def path_of_box(self, key: Key) -> tuple[Key, ...]:
        """The boxes from the outermost down to ``key``."""
        chain: list[Key] = []
        here: Key | None = key
        while here is not None:
            chain.append(here)
            here = self.parents[here]
        return tuple(reversed(chain))

    def link_child(self, key: Key, p: Port, q: Port) -> Key | None:
        """The child box holding both ports of a link of ``key``, None when they lie directly in
        ``key``."""
        own = self.path_of_box(key)
        below = [self.path(r[0])[len(own) :] for r in (p, q)]
        if any(self.path(r[0])[: len(own)] != own for r in (p, q)):
            raise _NotRun("a link port outside its box")
        if below[0] != below[1] or len(below[0]) > 1:
            raise _NotRun("a link through two boxes")
        return below[0][0] if below[0] else None

    def join_links(self, key: Key, p: Port, q: Port, child: Key | None) -> None:
        """Every copy of the chain link from ``p`` to ``q`` of box ``key``."""
        box = self.boxes[key]
        for ctx in self.contexts(self.parents[key]):
            tags = self.tags(key, ctx)
            inner: list[Context] = [()]
            if child is not None:
                rows = {tuple(self.tags(child, (*ctx, m))) for m in tags}
                if not box.cyclic:
                    rows.add(tuple(self.tags(("zip", key, q), ctx)))
                if len(rows) > 1:
                    raise _NotRun("a linked child box whose count varies along the chain")
                inner = [(j,) for row in rows for j in row]
            for j in inner:
                ups = [self.leg(p, (*ctx, m, *j)) for m in tags]
                downs = [self.leg(q, (*ctx, m, *j)) for m in tags]
                if box.cyclic:
                    downs = downs[1:] + downs[:1]
                else:
                    ups.insert(0, self.leg((("end", key, q), False, 0), (*ctx, *j)))
                    downs.append(self.leg((("end", key, p), False, 0), (*ctx, *j)))
                for a, b in zip(ups, downs, strict=True):
                    self.net.join(a, b)

    def tree_leaves(self, key: Key, ctx: Context) -> list[tuple[Port, Context]]:
        """The leaf ports of tree box ``key`` in context ``ctx``, in order."""
        box = self.boxes[key]
        tags = self.tags(key, ctx)
        if not tags:
            return [((("end", key, _port(box.tree_parent)), False, 0), ctx)]
        depth = tags[-1][0]
        return [(_port(ref), (*ctx, tag)) for tag in tags if tag[0] == depth for ref in box.tree]

    def join_tree(self, key: Key, fed: Key | None) -> None:
        """The wires inside tree box ``key``, and from its leaves to the box they feed."""
        box = self.boxes[key]
        root, b = _port(box.tree_parent), len(box.tree)
        for ctx in self.contexts(self.parents[key]):
            tags = self.tags(key, ctx)
            if tags:
                head = self.leg((("end", key, root), False, 0), ctx)
                self.net.join(head, self.leg(root, (*ctx, tags[0])))
            for level, pos in tags:
                if level == tags[-1][0]:
                    continue
                for i, ref in enumerate(box.tree):
                    below = self.leg(root, (*ctx, (level + 1, b * pos + i)))
                    self.net.join(self.leg(_port(ref), (*ctx, (level, pos))), below)
            if fed is not None:
                port = _port(self.boxes[fed].feed_port)
                if self.path(port[0]) != self.path_of_box(fed):
                    raise _NotRun("a feed port below a child box")
                leaves = self.tree_leaves(key, ctx)
                for (leaf, where), tag in zip(leaves, self.tags(fed, ctx), strict=True):
                    self.net.join(self.leg(leaf, where), self.leg(port, (*ctx, tag)))

    # boundary

    def slots(self, ports: Sequence[Port], ctx: Context) -> list[int]:
        """The boundary legs of ``ports`` in context ``ctx``: each box one copy-major block at its
        first slot, one block per group of its nodes."""
        out: list[int] = []
        done: set[tuple[Key, int]] = set()
        for port in ports:
            key, part = self.block(port, len(ctx))
            if key is None:
                if port in self.leaves:
                    out += [self.leg(p, c) for p, c in self.tree_leaves(self.leaves[port], ctx)]
                    continue
                path = self.path(port[0])
                env = self.contexts(path[-1] if path else None)[ctx]
                times = math.prod(self.count(m, env) for m in self.grown.get(port, []))
                if len(self.net.up) + times > 8 * self.max_nodes:
                    raise _NotRun("too many legs")
                out += [self.leg(port, ctx) for _ in range(times)]
            elif (key, part) not in done:
                done.add((key, part))
                members = [r for r in ports if self.block(r, len(ctx)) == (key, part)]
                for tag in self.tags(key, ctx):
                    out += self.slots(members, (*ctx, tag))
        return out

    def block(self, port: Port, depth: int) -> tuple[Key | None, int]:
        """The box and the group in it that lay out ``port`` below ``depth`` boxes."""
        path = self.path(port[0])
        if port in self.leaves:
            path = self.path_of_box(self.leaves[port])[:-1]
        if len(path) == depth:
            return None, 0
        key = path[depth]
        groups = self.boxes[key].groups if key in self.boxes else ()
        return key, next((i for i, g in enumerate(groups) if port[0] in g), -1)

    def boundary(self, ports: list[Port]) -> list[int]:
        """The boundary legs in order, the two halves apart for a doubled diagram's boxes."""
        sheets = {
            self.boxes[k].sheets for port in ports for k in self.path(port[0]) if k in self.boxes
        }
        if True not in sheets:
            return self.slots(ports, ())
        if False in sheets or len(ports) % 2:
            raise _NotRun("boxes of a doubled and of a plain diagram on one boundary")
        half = len(ports) // 2
        return self.slots(ports[:half], ()) + self.slots(ports[half:], ())

    def trim_leaves(self, ports: list[Port]) -> list[Port]:
        """``ports`` with each run of tree child ports kept as its first port."""
        drop: set[Port] = set()
        for key, box in self.boxes.items():
            run = [_port(r) for r in box.tree]
            if not run or run[0] not in ports:
                continue
            at = ports.index(run[0])
            if ports[at : at + len(run)] != run:
                raise _NotRun("tree child ports out of order on the boundary")
            self.leaves[run[0]] = key
            drop |= set(run[1:])
        return [p for p in ports if p not in drop]

    # assembly

    def _build(self, diagram: Diagram) -> None:
        wires = [(_port(w.a), _port(w.b)) for w in diagram.sorted_wires()]
        outs = [_port(r) for r in diagram.boundary_outputs]
        ins = [_port(r) for r in diagram.boundary_inputs]
        attached = [p for w in wires for p in w] + outs + ins
        roles: set[Port] = set(attached)
        if len(roles) != len(attached):
            raise _NotRun("a port used twice")
        links: list[tuple[Key, Port, Port, Key | None]] = []
        trees: list[tuple[Key, Key | None]] = []
        for key, box in list(self.boxes.items()):
            for p_ref, q_ref in box.links:
                p, q = _port(p_ref), _port(q_ref)
                child = self.link_child(key, p, q)
                if p in self.special or q in self.special:
                    raise _NotRun("a port in two links")
                if box.cyclic:
                    if (p, q) not in wires and (q, p) not in wires:
                        raise _NotRun("a cyclic link that is not wired")
                    wires = [w for w in wires if w not in ((p, q), (q, p))]
                else:
                    self.end(q, key, False, child)
                    self.end(p, key, True, child)
                links.append((key, p, q, child))
            if box.tree:
                feeds = [k for k, other in self.boxes.items() if other.feed == key]
                if len(feeds) > 1 or any(self.parents[f] != self.parents[key] for f in feeds):
                    raise _NotRun("a tree box feeding boxes elsewhere")
                self.end(_port(box.tree_parent), key, False, None)
                trees.append((key, feeds[0] if feeds else None))
                if feeds:
                    roles |= {_port(r) for r in box.tree}
                    roles.add(_port(self.boxes[feeds[0]].feed_port))
        for node_id, node in self.nodes.items():
            for output, legs in ((True, node.outputs), (False, node.inputs)):
                for i in range(len(legs)):
                    if (node_id, output, i) not in roles:
                        raise _NotRun(f"port {(node_id, output, i)} is neither wired nor open")
        if any(port not in outs and port not in ins for port in self.grown):
            raise _NotRun("a leg box over a wired leg")
        for a, b in wires:
            self.wire(self.special.get(a, a), self.special.get(b, b))
        for key, p, q, child in links:
            self.join_links(key, p, q, child)
        for key, fed in trees:
            self.join_tree(key, fed)
        outs = self.trim_leaves([self.special.get(r, r) for r in outs])
        ins = self.trim_leaves([self.special.get(r, r) for r in ins])
        self.net.outs, self.net.ins = self.boundary(outs), self.boundary(ins)
        self._tensors()
        self.net.scalars.append((diagram.scalar.to_sympy(), dict(self.env), False))
        for key, box in self.boxes.items():
            if box.copy_scalar is not None:
                expr = box.copy_scalar.to_sympy()
                self.net.scalars += [(expr, env, False) for env in self.contexts(key).values()]

    def _tensors(self) -> None:
        """The tensor of every node copy, link ends joined through."""
        net = self.net
        for node in self.ends:
            path = self.path(node)
            for ctx in self.contexts(path[-1] if path else None):
                legs = self.legs.get((node, ctx), {})
                outer, inner = legs.get((True, 0), []), legs.get((False, 0), [])
                if len(outer) != 1 or len(inner) != 1:
                    raise _NotRun("a chain or tree end wired to several copies")
                net.join(outer[0], inner[0])
        for node_id, node in self.nodes.items():
            path = self.path(node_id)
            for ctx, env in self.contexts(path[-1] if path else None).items():
                _spend(20)
                legs = self.legs.get((node_id, ctx), {})
                kind = node.generator_type.name
                if kind not in ("Z", "X"):
                    ports = [(True, i) for i in range(len(node.outputs))]
                    ports += [(False, i) for i in range(len(node.inputs))]
                    loose = [
                        p for p in ports if len(legs.get(p, [])) != 1 and (kind != "W" or not p[0])
                    ]
                    if loose:
                        raise _NotRun(f"a {kind} node copy with a missing or repeated leg")
                outs = [v for i in range(len(node.outputs)) for v in legs.get((True, i), [])]
                ins = [v for i in range(len(node.inputs)) for v in legs.get((False, i), [])]
                if node.outputs or node.inputs:
                    dim = self.dim((node_id, bool(node.outputs), 0), ctx)
                elif node.phase is not None:
                    dim = _whole(node.phase.dim.to_sympy(), env)
                else:
                    raise _NotRun("a node without legs or dimension")
                if kind == "G":
                    net.grounds.append((outs + ins)[0])
                else:
                    if kind in ("Z", "X", "W") and len({net.dims[v] for v in outs + ins} - {dim}):
                        raise _NotRun(f"a {kind} node whose legs have different dimensions")
                    net.tensors.append(_Tensor(kind, outs, ins, node.phase, env, dim))
                if len(net.tensors) > self.max_nodes:
                    raise _NotRun(f"more than {self.max_nodes} nodes")


def _doubled(net: _Net) -> _Net:
    """The net times its complex conjugate, each ground joining the two."""
    size = len(net.up)
    out = _Net(net.dims * 2, net.up + [v + size for v in net.up])
    for t in net.tensors:
        out.tensors.append(t)
        outs, ins = [v + size for v in t.outs], [v + size for v in t.ins]
        out.tensors.append(_Tensor(t.kind, outs, ins, t.phase, t.env, t.dim, True))
    out.outs = net.outs + [v + size for v in net.outs]
    out.ins = net.ins + [v + size for v in net.ins]
    out.scalars = net.scalars + [(e, env, True) for e, env, _ in net.scalars]
    for v in net.grounds:
        out.join(v, v + size)
    return out


# -- tensors and contraction ----------------------------------------------------------------


Factor = tuple[tuple[int, ...], Any]


class _Factors:
    """The factors of a net in a ring: variables and entries, plus a scalar."""

    def __init__(self, net: _Net, ring: Ring, max_elements: int) -> None:
        self.net, self.ring, self.cap = net, ring, max_elements
        self.dims = [net.dims[net.find(v)] for v in range(len(net.up))]
        self.scalar = ring.const(Fraction(1))
        self.items: list[Factor] = []
        self.live: set[int] = {net.find(v) for v in range(len(net.up))}
        self._memo: dict[Any, Any] = {}
        for expr, env, conj in net.scalars:
            self.scale(self.number(expr, env, conj))
        for t in net.tensors:
            getattr(self, "_" + t.kind.lower())(t)

    def scale(self, value: Any) -> None:
        self.scalar = self.ring.mul(self.scalar, value)

    def number(self, expr: sp.Basic, env: Env, conj: bool) -> Any:
        """:func:`_number`, remembered by the values it reads."""
        names = tuple(sorted((s.name, env.get(s.name)) for s in expr.free_symbols))
        key = (expr, names, conj)
        if key not in self._memo:
            self._memo[key] = _number(self.ring, expr, env, conj)
        return self._memo[key]

    def fresh(self, dim: int) -> int:
        self.dims.append(dim)
        self.live.add(len(self.dims) - 1)
        return len(self.dims) - 1

    def put(self, variables: Sequence[int], entries: Any) -> None:
        """Add a factor, taking the diagonal over repeated variables."""
        _spend(5)
        seen = list(variables)
        array = entries
        for v in sorted(set(seen)):
            while seen.count(v) > 1:
                i = seen.index(v)
                j = seen.index(v, i + 1)
                array = np.diagonal(array, axis1=i, axis2=j)
                del seen[j], seen[i]
                seen.append(v)
        self.items.append((tuple(seen), array))

    def table(self, shape: Sequence[int], entry: Any) -> Any:
        """The array of ``entry(index)`` over ``shape``."""
        if math.prod(shape) > self.cap:
            raise _NotRun(f"a node with more than {self.cap} entries")
        _spend(20 + 4 * math.prod(shape))
        array = np.empty(tuple(shape), dtype=object)
        for index in np.ndindex(*shape):
            array[index] = entry(*index)
        return array

    def constant(self, key: Hashable, shape: Sequence[int], entry: Any) -> Any:
        """:meth:`table`, remembered under ``key``."""
        if key not in self._memo:
            self._memo[key] = self.table(shape, entry)
        return self._memo[key]

    def legs(self, t: _Tensor) -> list[int]:
        return [self.net.find(v) for v in (*t.outs, *t.ins)]

    def coefficients(self, t: _Tensor) -> Any | None:
        """The spider coefficients of ``t`` by basis value, None when all are 1."""
        phase = t.phase
        if phase is None:
            return None
        entries, weights = phase._entries, phase._weights
        rule, weight_rule = phase.stored_rule, phase._weight_rule
        if not entries and not weights and rule is None and weight_rule is None:
            return None
        names = tuple(sorted((n, t.env[n]) for n in phase.free_symbols if n in t.env))
        key = ("coefficients", phase, names, t.dim, t.conj)
        if key in self._memo:
            return self._memo[key]

        def entry(k: int) -> Any:
            if k == 0:
                return self.ring.const(Fraction(1))
            env = {**t.env, "_phase_k": k}
            turns: Poly = {}
            for part in (entries.get(k), rule):
                if part is not None:
                    turns = _poly_add(turns, _poly(part.to_sympy_turns(), env))
            value = self.ring.turn(turns, t.conj)
            weight = weights.get(k, weight_rule)
            if weight is None:
                return value
            return self.ring.mul(value, _number(self.ring, weight.to_sympy(), env, t.conj))

        return self.constant(key, (t.dim,), entry)

    def _z(self, t: _Tensor) -> None:
        legs = self.legs(t)
        hub = legs[0] if legs else self.fresh(t.dim)
        for v in legs[1:]:
            if v != hub:
                raise AssertionError("spider legs not joined")
        values = self.coefficients(t)
        if values is not None:
            self.put([hub], values)

    def _fourier(self, dim: int, conj: bool) -> Any:
        sign = -1 if conj else 1
        powers: dict[int, Any] = {}

        def entry(j: int, k: int) -> Any:
            e = sign * j * k % dim
            if e not in powers:
                powers[e] = self.ring.turn({(): Fraction(e, dim)}, False)
            return powers[e]

        return self.constant(("F", dim, conj), (dim, dim), entry)

    def _normalise(self, dim: int, count: int) -> None:
        """Multiply in ``dim ** (-count / 2)``."""
        self.scale(self.ring.power(self.ring.const(Fraction(dim)), -((count + 1) // 2)))
        if count % 2:
            self.scale(_square_root(self.ring, Fraction(dim)))

    def _x(self, t: _Tensor) -> None:
        hub = self.fresh(t.dim)
        values = self.coefficients(t)
        if values is not None:
            self.put([hub], values)
        for v in t.outs:
            self.put([self.net.find(v), hub], self._fourier(t.dim, t.conj))
        for v in t.ins:
            self.put([self.net.find(v), hub], self._fourier(t.dim, not t.conj))
        self._normalise(t.dim, len(t.outs) + len(t.ins))

    def _f(self, t: _Tensor) -> None:
        self.put(self.legs(t), self._fourier(t.dim, t.conj))
        self._normalise(t.dim, 1)

    def small(self, name: str, shape: Sequence[int], entry: Any) -> Any:
        """A table of the integers -1, 0 and 1."""
        known = {v: self.ring.const(Fraction(v)) for v in (-1, 0, 1)}
        return self.constant((name, *shape), shape, lambda *i: known[int(entry(*i))])

    def _t(self, t: _Tensor) -> None:
        self.put(self.legs(t), self.small("T", (t.dim, t.dim), lambda o, i: o in (0, i)))

    def _ti(self, t: _Tensor) -> None:
        def entry(o: int, i: int) -> int:
            return 1 if o == i else -1 if o == 0 else 0

        self.put(self.legs(t), self.small("Ti", (t.dim, t.dim), entry))

    def _w(self, t: _Tensor) -> None:
        """A row of two-output nodes, each splitting one output off."""
        source = self.net.find(t.ins[0])
        outs = [self.net.find(v) for v in t.outs]
        d = t.dim
        if not outs:
            self.put([source], self.small("W0", (d,), lambda i: i == 0))
            return
        split = self.small("W2", (d, d, d), lambda a, b, i: a + b == i and 0 in (a, b))
        while len(outs) > 1:
            rest = self.fresh(d)
            self.put([outs.pop(), rest, source], split)
            source = rest
        self.put([outs[0], source], self.small("1", (d, d), lambda a, b: a == b))

    def _b(self, t: _Tensor) -> None:
        whole, a, b = self.legs(t)
        shape = (self.dims[whole], self.dims[a], self.dims[b])
        if shape[0] != shape[1] * shape[2]:
            raise _NotRun("a binder of the wrong dimension")
        self.put([whole, a, b], self.small("B", shape, lambda w, x, y: w == x * shape[2] + y))

    def _s(self, t: _Tensor) -> None:
        self._b(_Tensor("B", t.ins, t.outs, None, t.env, t.dim))

    def _zp(self, t: _Tensor) -> None:
        if len(self.legs(t)) != 2:
            raise _NotRun("a Zp node without its two legs")
        a, b = self.legs(t)
        turns = t.phase.pair.to_sympy_turns()

        def entry(x: int, y: int) -> Any:
            here = {**t.env, "_phase_k": x, "_phase_k2": y}
            return self.ring.turn(_poly(turns, here), t.conj)

        self.put([a, b], self.table((self.dims[a], self.dims[b]), entry))


def _joined(net: _Net) -> _Net:
    """``net`` with the legs of every Z spider joined into one variable."""
    for t in net.tensors:
        if t.kind == "Z":
            legs = [*t.outs, *t.ins]
            for v in legs[1:]:
                net.join(legs[0], v)
    return net


def _order(
    dims: Sequence[int],
    live: Iterable[int],
    items: Iterable[tuple[int, ...]],
    noise: float,
    seed: int,
) -> tuple[int, int, list[int]]:
    """An elimination order of the variables, the smallest neighbourhood first up to ``noise``:
    its largest intermediate result, its total work and the order."""
    rng = random.Random(seed)
    near: dict[int, set[int]] = {v: set() for v in live}
    for names in items:
        for v in names:
            near[v].update(names)
    for v, others in near.items():
        others.discard(v)

    def score(v: int) -> float:
        size = sum(math.log2(dims[u]) for u in near[v])
        return size - noise * math.log(-math.log(rng.random() or 0.5)) if noise else size

    current = {v: score(v) for v in near}
    heap = [(c, v) for v, c in current.items()]
    heapq.heapify(heap)
    peak = work = 0
    order: list[int] = []
    while heap:
        c, v = heapq.heappop(heap)
        if v not in near or current[v] != c:
            continue
        others = near.pop(v)
        _spend(10 + 4 * len(others) + len(others) ** 2 // 2)
        size = dims[v] * math.prod(dims[u] for u in others)
        peak, work = max(peak, size), work + size
        order.append(v)
        for u in others:
            near[u] |= others
            near[u] -= {u, v}
        for u in others:
            current[u] = score(u)
            heapq.heappush(heap, (current[u], u))
    return peak, work, order


def _best_order(factors: _Factors) -> list[int]:
    """The best of several orders; raise when each has an intermediate result over the limit."""
    items = [names for names, _ in factors.items]
    best = _order(factors.dims, factors.live, items, 0.0, 0)
    for trial in range(1, 40):
        if best[0] <= 1 << 12 or (trial > 6 and best[0] > factors.cap << 10):
            break
        noise = 0.1 * (1 + trial % 6)
        best = min(best, _order(factors.dims, factors.live, items, noise, trial))
    if best[0] > factors.cap:
        raise _NotRun(
            f"an intermediate result with 2^{math.log2(best[0]):.0f} entries, over the limit"
        )
    return best[2]


_MAX_AXES = 64
"""The most axes of a numpy array."""


def _contract(factors: _Factors, scalar: int, p: int, order: Sequence[int]) -> int:
    """The sum over every variable of the product of the factors, in the given order."""
    dims = factors.dims
    table: dict[int, Factor] = dict(enumerate(factors.items))
    where: dict[int, set[int]] = {v: set() for v in factors.live}
    for i, (variables, _) in table.items():
        for v in variables:
            where[v].add(i)
    total = scalar
    fresh = len(factors.items)
    words = 1 + p.bit_length() // 64
    cost = 1 + words * words // 8
    held_bytes, entry_bytes = 0, 40 + 8 * words
    for v in order:
        _spend(20)
        held = sorted(where.pop(v), key=lambda i: (table[i][1].size, i))
        if not held:
            total = total * dims[v] % p
            continue
        names, array = table[held[0]]
        for i in held[1:]:
            others, more = table[i]
            union = (*names, *(u for u in others if u not in names))
            if len(union) > _MAX_AXES:
                raise _NotRun(f"an intermediate result with more than {_MAX_AXES} legs")
            left = array.reshape(array.shape + (1,) * (len(union) - len(names)))
            axes = sorted(range(len(others)), key=lambda j: union.index(others[j]))
            sizes = [dims[u] if u in others else 1 for u in union]
            size = math.prod(dims[u] for u in union)
            _spend(5 + size * cost // 4)
            if held_bytes + 3 * size * entry_bytes > _MAX_BYTES:
                raise _NotRun("over the memory limit")
            array = left * more.transpose(axes).reshape(sizes) % p
            names = union
        _spend(5 + array.size // 8)
        array = array.sum(axis=names.index(v)) % p
        names = tuple(u for u in names if u != v)
        for i in held:
            gone, freed = table.pop(i)
            if i >= len(factors.items):
                held_bytes -= freed.size * entry_bytes
            for u in gone:
                if u != v:
                    where[u].discard(i)
        if not names:
            total = total * int(array) % p
            continue
        table[fresh] = (names, array)
        held_bytes += array.size * entry_bytes
        for u in names:
            where[u].add(fresh)
        fresh += 1
    return total


# -- the check ------------------------------------------------------------------------------


def _sizes(net: _Net, sizes: _Sizes, max_elements: int) -> tuple[float, Fraction, list[int]]:
    """Height and degree bounds of every entry of ``net``, its root order recorded, and an order
    of contraction."""
    factors = _Factors(net, sizes, max_elements)
    scalar: Any = factors.scalar
    height, degree = scalar
    seen: dict[int, tuple[float, Fraction]] = {}
    for _, array in factors.items:
        if id(array) not in seen:
            cells = [array[i] for i in np.ndindex(*array.shape)]
            seen[id(array)] = (sum(c[0] for c in cells), max(c[1] for c in cells))
        height += seen[id(array)][0]
        degree += seen[id(array)][1]
    height += sum(math.log2(factors.dims[v]) for v in factors.live)
    return height, degree, _best_order(factors)


def _side(
    net: _Net,
    ring: _Residues,
    vectors: list[list[int]],
    order: Sequence[int],
    max_elements: int,
) -> int:
    """The residue of ``net`` with ``vectors`` on its boundary legs."""
    factors = _Factors(net, ring, max_elements)
    for v, vector in zip((*net.outs, *net.ins), vectors, strict=True):
        factors.put([net.find(v)], np.array(vector, dtype=object))
    scalar: Any = factors.scalar
    return _contract(factors, int(scalar), ring.p, order)


def _pair_seed(nets: Sequence[_Net]) -> int:
    """A hash of the numbered legs, the tensors and the scalars of ``nets``."""
    texts: dict[Any, str] = {}

    def text(value: Any, read: Any) -> str:
        if value not in texts:
            texts[value] = read()
            _spend(20 + len(texts[value]))
        return texts[value]

    def phase_text(phase: Any) -> str:
        if phase is None:
            return ""
        if hasattr(phase, "pair"):
            return str(sp.srepr(phase.pair.to_sympy_turns()))
        read: dict[int, str] = {}
        parts = []
        for k in sorted(phase._entries):
            v = phase._entries[k]
            if id(v) not in read:
                read[id(v)] = sp.srepr(v.to_sympy_turns())
            parts.append(f"{k}:{read[id(v)]}")
        parts += [f"{k}*{sp.srepr(v.to_sympy())}" for k, v in sorted(phase._weights.items())]
        rule, weight = phase.stored_rule, phase._weight_rule
        parts.append("-" if rule is None else sp.srepr(rule.to_sympy_turns()))
        parts.append("-" if weight is None else sp.srepr(weight.to_sympy()))
        return ";".join(parts)

    digest = hashlib.sha256()
    for net in nets:
        roots = [net.find(v) for v in range(len(net.up))]
        _spend(len(roots) + 4 * (len(net.tensors) + len(net.scalars)))
        digest.update(repr((net.dims, roots, net.outs, net.ins)).encode())
        for t in net.tensors:
            label = text(("phase", t.phase), lambda t=t: phase_text(t.phase))
            row = (t.kind, t.outs, t.ins, label, sorted(t.env.items()), t.dim, t.conj)
            digest.update(repr(row).encode())
        for expr, env, conj in net.scalars:
            label = text(("scalar", expr), lambda expr=expr: sp.srepr(expr))
            digest.update(repr((label, sorted(env.items()), conj)).encode())
    return int.from_bytes(digest.digest()[:8], "big") >> 1


def residue_check(
    left: Diagram,
    right: Diagram,
    values: Mapping[str, int] | None = None,
    *,
    seed: int | None = None,
    work: int = WORK_LIMIT,
    max_elements: int = 1 << 20,
    max_nodes: int = 20_000,
    channels: bool = False,
    entry: Sequence[int] | None = None,
) -> ResidueCheck:
    """Compare two diagrams at the counts and dimensions ``values``, modulo two random primes.

    A symbol without a value takes the one a side's parameters give, on both sides; other free
    phases and free scalar symbols become random units. ``seed`` replaces the hash of the
    pair the random choices start from; ``work`` limits the counted operations. A diagram with a
    discard is compared through its doubled form, and with ``channels`` every diagram. With
    ``entry``, a value per boundary leg (outputs, then inputs), that one entry is compared; the
    ``bound`` of a pass then counts for it alone.
    """
    budget = _Budget(work)
    token = _BUDGET.set(budget)
    try:
        return _residue_check(
            left, right, values, seed, budget, max_elements, max_nodes, channels, entry
        )
    finally:
        _BUDGET.reset(token)


def _residue_check(
    left: Diagram,
    right: Diagram,
    values: Mapping[str, int] | None,
    seed: int | None,
    budget: _Budget,
    max_elements: int,
    max_nodes: int,
    channels: bool,
    entry: Sequence[int] | None,
) -> ResidueCheck:
    """:func:`residue_check` counting into ``budget``."""
    given = {**right.parameters, **left.parameters, **(values or {})}
    env = {str(k): int(v) for k, v in given.items()}
    legs = 0
    try:
        nets = [_Layout(side, env, max_nodes).net for side in (left, right)]
        if channels or any(net.grounds for net in nets):
            nets = [_doubled(net) for net in nets]
        nets = [_joined(net) for net in nets]
        seed = _pair_seed(nets) if seed is None else seed
        shapes = [
            [[net.dims[net.find(v)] for v in part] for part in (net.outs, net.ins)] for net in nets
        ]
        legs = len(nets[0].outs) + len(nets[0].ins)
        if shapes[0] != shapes[1]:
            return ResidueCheck(
                "mismatch", "the boundary legs differ", None, legs, seed, (), (), budget.spent
            )
        sizes = _Sizes()
        bounds = [_sizes(net, sizes, max_elements) for net in nets]
        height = bounds[0][0] + bounds[1][0] + 1
        share = math.lcm(1, *sizes.shares.values())
        degree = legs + 2 * float((bounds[0][1] + bounds[1][1]) * share)
        rng = random.Random(seed)
        primes: list[int] = []
        residues: list[tuple[int, int]] = []
        bound = 1.0
        for _ in range(2):
            ring = _Residues(sizes, rng)
            dims = [d for part in shapes[0] for d in part]
            _spend(sum(dims))
            if entry is None:
                vectors = [[rng.randrange(ring.p) for _ in range(d)] for d in dims]
            else:
                vectors = [
                    [int(k == at) for k in range(d)] for d, at in zip(dims, entry, strict=True)
                ]
            a, b = (
                _side(net, ring, vectors, plan[2], max_elements)
                for net, plan in zip(nets, bounds, strict=True)
            )
            primes.append(ring.p)
            residues.append((a, b))
            missed = height * math.log(2) * 2 ** len(sizes.radicands) / 2**_PRIME_BITS
            bound *= min(1.0, degree / (ring.p - 1) + missed)
            if a != b:
                break
    except _NotRun as exc:
        return ResidueCheck("not run", str(exc), None, legs, seed or 0, (), (), budget.spent)
    found = (tuple(primes), tuple(residues), budget.spent)
    if residues[-1][0] != residues[-1][1]:
        return ResidueCheck("mismatch", "the residues differ", None, legs, seed, *found)
    return ResidueCheck("pass", "", bound, legs, seed, *found)
