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

"""Lean output for one box beside single nodes at a concrete dimension, against any such diagram
(ArchytasZX/IdxHub.lean, IdxHubNum.lean). :class:`Hub` reads a diagram into the template of an
``HDiagram``: the wire value each leg carries, the powers of one root of unity in the entries, and
the rows of ``table``, which Lean computes again."""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from functools import partial

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.phase import PhaseVector
from archytaszx.diagram.generators import FOURIER_BOX, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.semantics.defined import defined_conditions
from archytaszx.semantics.lean_net import NetUnsupported
from archytaszx.semantics.lean_scalar import _lift

End = tuple[int, bool, int]
"""A template leg: node, output, position."""

Row = tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]
"""Values at the symbolic nodes, numbers of one copy, numbers outside."""

MAX_WORDS = 1 << 12
"""The most values outside the box, and of one copy, that are listed."""


def _need(ok: bool, reason: str) -> None:
    if not ok:
        raise NetUnsupported(reason)


class Hub:
    """A diagram with at most one box, every leg of the one concrete dimension ``d``."""

    def __init__(self, diagram: Diagram, count: sp.Symbol) -> None:
        self.count, self.scalar = count, diagram.scalar.to_sympy()
        boxes = list(diagram.bang_boxes.values())
        _need(len(boxes) <= 1, "more than one box")
        inside: frozenset[int] = frozenset()
        if boxes:
            box = boxes[0]
            plain = not (
                box.port_scope or box.links or box.pair_of or box.tree or box.groups or box.feed
            )
            plain = plain and box.parent is None and box.index is None and box.copy_scalar is None
            _need(plain and box.pair_index is None and box.align is None, "a box of another form")
            _need(sp.expand(box.multiplicity.to_sympy() - count) == 0, "another number of copies")
            inside = box.node_scope
        self.ids = sorted(diagram.nodes)
        at = {nid: t for t, nid in enumerate(self.ids)}
        self.nodes = [diagram.nodes[nid] for nid in self.ids]
        self.boxed = [nid in inside for nid in self.ids]
        dims = {p.dim for n in self.nodes for p in (*n.inputs, *n.outputs)}
        _need(len(dims) == 1 and next(iter(dims)).is_concrete, "legs of several dimensions")
        self.d = int(next(iter(dims)).to_sympy())

        def end(r: PortRef) -> End:
            return at[r.node_id], r.direction is Direction.OUTPUT, r.index

        self.wires = [(end(w.a), end(w.b)) for w in diagram.sorted_wires()]
        self.outs = [end(r) for r in diagram.boundary_outputs]
        self.ins = [end(r) for r in diagram.boundary_inputs]
        self.bnd = [*self.outs, *self.ins]
        _need(not any(self.boxed[p[0]] for p in self.bnd), "a boundary leg in the box")
        self.fans = {
            p
            for a, b in self.wires
            for p, q in ((a, b), (b, a))
            if self.boxed[q[0]] and not self.boxed[p[0]]
        }
        self.kinds = [self._kind(t) for t in range(len(self.nodes))]
        _need(all(self.kinds[p[0]] in ("Z", "ZW") for p in self.fans), "copies at another node")
        self._classes()
        self._phases()
        self.live = self._live()
        self.known: dict[tuple[int, ...], tuple[int, ...]] = {}

    def _kind(self, t: int) -> str:
        n = self.nodes[t]
        if n.generator_type == FOURIER_BOX:
            return "F"
        _need(n.generator_type in (Z_SPIDER, X_SPIDER), f"a {n.generator_type.name} node")
        weighted = n.phase is not None and n.phase.is_weighted
        if n.generator_type == X_SPIDER:
            _need(n.phase is None or n.phase.is_zero, "a phase on an X spider")
            return "X"
        return "ZW" if weighted else "Z"

    def legs(self, t: int) -> Iterator[End]:
        """The legs of node ``t``, outputs first."""
        n = self.nodes[t]
        yield from ((t, True, k) for k in range(len(n.outputs)))
        yield from ((t, False, k) for k in range(len(n.inputs)))

    def _classes(self) -> None:
        """The value classes: ``cls`` of each leg, ``root`` of each class, ``par`` of each leg."""
        near: dict[End, list[End]] = {p: [] for t in range(len(self.nodes)) for p in self.legs(t)}
        for a, b in self.wires:
            near[a].append(b)
            near[b].append(a)
        for t, kind in enumerate(self.kinds):
            if kind in ("Z", "ZW"):
                legs = list(self.legs(t))
                _need(any(p not in self.fans for p in legs), "a spider with only copied legs")
                for p in legs:
                    near[p].extend(q for q in legs if q != p)
        groups: list[tuple[bool, End, list[End]]] = []
        self.par: dict[End, End] = {}
        self.depth = 0
        seen: set[End] = set()
        order = sorted(near, key=lambda p: (self.boxed[p[0]], p in self.fans, p))
        for first in order:
            if first in seen:
                continue
            _need(first not in self.fans, "a value only on copied legs")
            seen.add(first)
            self.par[first], level, group, step = first, [first], [first], 0
            while level:
                after = []
                for p in level:
                    for q in near[p]:
                        if q not in seen and (p not in self.fans or q[0] != p[0]):
                            seen.add(q)
                            self.par[q] = p
                            after.append(q)
                level, step = after, step + 1
                group += after
            self.depth = max(self.depth, step)
            groups.append((self.boxed[first[0]], first, group))
        self.root = [g[1] for g in groups]
        self.cls = {p: c for c, g in enumerate(groups) for p in g[2]}
        self.mo = sum(not g[0] for g in groups)
        self.mi = len(groups) - self.mo

    # -- the rows ----------------------------------------------------------------------------

    def _phases(self) -> None:
        """The root order ``N``, the powers of each numeric phase and the symbolic nodes."""
        turns: list[list[sp.Expr] | None] = []
        for n, kind in zip(self.nodes, self.kinds, strict=True):
            if kind != "Z":
                turns.append(None)
            elif n.phase is None:
                turns.append([sp.Integer(0)] * self.d)
            else:
                assert isinstance(n.phase, PhaseVector)
                turns.append([n.phase.get(k).to_sympy_turns() for k in range(self.d)])
        self.sym = [
            kind == "ZW" or (kind == "Z" and not all(x.is_Rational for x in t or ()))
            for kind, t in zip(self.kinds, turns, strict=True)
        ]
        _need(not any(s and b for s, b in zip(self.sym, self.boxed, strict=True)), "a symbolic box")
        fixed = [t for t, s in zip(turns, self.sym, strict=True) if t is not None and not s]
        self.N = math.lcm(self.d, *(int(x.q) for t in fixed for x in t))
        self.turns = turns
        self.power = [
            None if t is None or s else [int(x * self.N) % self.N for x in t]
            for t, s in zip(turns, self.sym, strict=True)
        ]

    def mono(self, t: int, value: Callable[[End], int]) -> int | None:
        """The power of the root in the entry of node ``t``, None for 0."""
        n, kind = self.nodes[t], self.kinds[t]
        if self.sym[t]:
            return 0
        if kind == "Z":
            powers = self.power[t]
            assert powers is not None
            return powers[value((t, bool(n.outputs), 0))]
        if kind == "F":
            return self.N // self.d * value((t, True, 0)) * value((t, False, 0))
        out = sum(value((t, True, k)) for k in range(len(n.outputs)))
        inn = sum(value((t, False, k)) for k in range(len(n.inputs)))
        return 0 if (out - inn) % self.d == 0 else None

    def _at(self, values: tuple[int, ...], p: End) -> int:
        """The value of leg ``p`` at the class values."""
        return values[self.cls[p]]

    def product(self, boxed: bool, value: Callable[[End], int]) -> int | None:
        total = 0
        for t in range(len(self.nodes)):
            if self.boxed[t] is boxed:
                k = self.mono(t, value)
                if k is None:
                    return None
                total += k
        return total

    def table(self, slots: tuple[int, ...]) -> list[Row]:
        """The rows at the boundary values ``slots``, in the order Lean lists them."""
        d, copy = self.d, list(itertools.product(range(self.d), repeat=self.mi))
        found: dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]] = {}
        for a in reversed(list(itertools.product(range(d), repeat=self.mo))):
            if tuple(a[self.cls[p]] for p in self.bnd) != slots:
                continue
            k = self.product(False, partial(self._at, a))
            if k is None:
                continue
            near = tuple(a[c] for c in self.live)
            if near not in self.known:
                self.known[near] = self.inner(a, copy)
            inner = self.known[near]
            key = tuple(a[self.cls[next(self.legs(t))]] for t, s in enumerate(self.sym) if s)
            found.setdefault((key, inner), [0] * self.N)[k % self.N] += 1
        return [(key, inner, tuple(out)) for (key, inner), out in found.items()]

    def inner(self, a: tuple[int, ...], copy: list[tuple[int, ...]]) -> tuple[int, ...]:
        """The numbers of copy values with each power at the outside values ``a``."""
        out = [0] * self.N
        for b in copy:
            k = self.product(True, partial(self._at, (*a, *b)))
            if k is not None:
                out[k % self.N] += 1
        return tuple(out)

    def _live(self) -> list[int]:
        """The outside classes the box reads, each at its last mention."""
        seen: list[int] = []
        for t, n in enumerate(self.nodes):
            if self.boxed[t]:
                legs = [self.cls[p] for p in self.legs(t)]
                outs, inns = legs[: len(n.outputs)], legs[len(n.outputs) :]
                seen += [legs[0], (outs or [0])[0], (inns or [0])[0], *legs]
        seen = [c for c in seen if c < self.mo]
        return [c for i, c in enumerate(seen) if c not in seen[i + 1 :]]

    def weights(self, t: int) -> list[sp.Expr]:
        """The entries of a weighted node."""
        phase = self.nodes[t].phase
        assert isinstance(phase, PhaseVector)
        return [phase.coefficient(k).to_sympy() for k in range(self.d)]

    def entries(self, t: int) -> list[sp.Expr]:
        """The entries of a symbolic node as scalars."""
        if self.kinds[t] == "ZW":
            return self.weights(t)
        return [sp.exp(2 * sp.pi * sp.I * x) for x in self.turns[t] or ()]

    def constant(self, boxed: bool) -> tuple[int, int]:
        """The powers of ``d`` and ``1 / √d`` in the entries in or outside the box."""
        a = b = 0
        for t, n in enumerate(self.nodes):
            if self.boxed[t] is boxed and self.kinds[t] in ("F", "X"):
                x = self.kinds[t] == "X"
                a, b = a + x, b + (len(n.outputs) + len(n.inputs) if x else 1)
        return a, b


U, V, S, T, R, C, D = sp.symbols("hub_u hub_v hub_s hub_t hub_r hub_c hub_d")
"""``ex(n / L)`` and its inverse, ``rt q ^ n`` and its inverse, ``hcos``, ``rt q``
and its inverse."""

Z = sp.Symbol("hub_z")
"""``om N`` of the side at hand."""

SPAN = 4
"""The largest power of ``rt q ^ n`` tried in a factor."""


def _frac(x: sp.Rational, ring: str = "ℂ") -> str:
    return f"({x.p} : {ring})" if x.q == 1 else f"(({x.p} : {ring}) / {x.q})"


@dataclass
class _Atom:
    """A subterm with its Lean text, its symbol and the lines that give its relation."""

    text: str
    sym: sp.Symbol
    value: sp.Expr
    lines: list[str]


class _Values:
    """Scalars in one symbol ``n`` over ``rt q ^ n`` and one phase ``ex (k / L * n)``: Lean text
    beside a polynomial over the atoms, each atom with a relation Lean proves."""

    def __init__(self, count: sp.Symbol, q: int, var: str, scalars: Sequence[sp.Expr]) -> None:
        self.count, self.q, self.var = count, q, var
        rates = {
            abs(self._rate(e.args[0] / (2 * sp.pi * sp.I)))
            for x in scalars
            for e in sp.sympify(x).atoms(sp.exp)
        }
        self.start(rates)

    def start(self, rates: Iterable[sp.Rational]) -> None:
        self.L = math.lcm(1, *(int(x.q) for x in rates))
        self.steps = sorted({int(x * self.L) for x in rates} - {0})
        self.used: set[int] = set()
        self.inverses: dict[str, _Atom] = {}
        self.roots: dict[str, tuple[int, str, sp.Expr, dict[sp.Rational, int], sp.Rational]] = {}
        self.factors: set[sp.Rational] = set()
        self.m: int | None = None

    def _rate(self, turns: sp.Expr) -> sp.Rational:
        """``a`` of the turns ``a n``."""
        rate = sp.expand(sp.expand(turns) / self.count)
        _need(rate.is_Rational, f"the exponent {turns}")
        return rate

    def turn(self, rate: sp.Rational) -> tuple[str, sp.Expr]:
        """``ex (rate * n)``."""
        k = rate * self.L
        _need(k.is_Integer, "a phase of another rate")
        k = int(k)
        if k == 0:
            return "1", sp.Integer(1)
        self.used.add(k)
        return self.turned(k), (U if k > 0 else V) ** abs(k)

    def turned(self, k: int) -> str:
        body = f"({abs(k)} : ℝ) / {self.L} * ({self.var} : ℝ)"
        return f"ex ({body})" if k > 0 else f"ex (-({body}))"

    def _surd(self, x: sp.Rational) -> tuple[sp.Rational, int]:
        """``(c, e)`` with ``√x = c · √q ^ e``, ``e`` 0 or 1."""
        _need(bool(x > 0), f"the root of {x}")
        for e in (0, 1):
            c = sp.sqrt(x / sp.Integer(self.q) ** e)
            if c.is_Rational:
                return c, e
        raise NetUnsupported(f"the root of {x}")

    def _step(self, base: sp.Expr) -> int:
        """``j`` with ``base = √q ^ j``."""
        square = sp.nsimplify(sp.expand(base**2))
        _need(square.is_Rational and square > 0 and base.is_positive is True, f"the base {base}")
        j = sp.multiplicity(self.q, square)
        _need(square == sp.Integer(self.q) ** j, f"the base {base}")
        return int(j)

    def power(self, j: int) -> tuple[str, sp.Expr]:
        """``(√q ^ j) ^ n``."""
        if j == 0:
            return "1", sp.Integer(1)
        base = f"rt {self.q}" if j > 0 else f"(rt {self.q})⁻¹"
        text = f"{base} ^ {self.var}"
        return (text if abs(j) == 1 else f"({text}) ^ {abs(j)}"), (S if j > 0 else T) ** abs(j)

    def read(self, e: sp.Expr) -> tuple[str, sp.Expr]:
        """The Lean text of ``e`` and its polynomial."""
        if e.is_Rational:
            return _frac(e), e
        if e.is_Add or e.is_Mul:
            parts = [self.read(a) for a in e.args]
            text = f"({(' + ' if e.is_Add else ' * ').join(t for t, _ in parts)})"
            return text, sp.expand(e.func(*(p for _, p in parts)))
        if isinstance(e, sp.exp):
            text, value = self.turn(self._rate(e.args[0] / (2 * sp.pi * sp.I)))
            return f"({text})", value
        if isinstance(e, sp.conjugate):
            inner = e.args[0]
            _need(inner.is_Pow and inner.args[1] == sp.Rational(1, 2), f"the scalar {e}")
            return self.root(inner.args[0], True)
        _need(e.is_Pow, f"the scalar {e}")
        base, exp = e.args
        if self.count in exp.free_symbols:
            _need(not base.free_symbols, f"the base {base}")
            line = sp.Poly(exp, self.count)
            _need(line.degree() == 1, f"the exponent {exp}")
            rate, const = line.all_coeffs()
            text, value = self.power(self._step(base**rate))
            if const == 0:
                return f"({text})", value
            left, right = self.read(sp.powdenest(base**const, force=True))
            return f"({left} * {text})", sp.expand(right * value)
        if exp.is_Integer:
            text, value = self.read(base) if exp > 0 else self.inverse(base)
            k = abs(int(exp))
            return (text if k == 1 else f"({text} ^ {k})"), sp.expand(value**k)
        _need(exp.is_Rational and exp.q == 2, f"the scalar {e}")
        if base.is_Rational:
            c, odd = self._surd(base**exp.p)
            return (f"({_frac(c)} * rt {self.q})", c * C) if odd else (_frac(c), c)
        _need(exp == sp.Rational(1, 2), f"the scalar {e}")
        return self.root(base, False)

    # -- factors of one real function -----------------------------------------------------------

    def split(self, value: sp.Expr) -> tuple[sp.Rational, int, int, dict[sp.Rational, int]]:
        """``(c, i, j, f)`` with ``value = c u^i s^j Π (1 + b r)^f[b]``."""
        known = {T: 1 / S, V: 1 / U} | {a.sym: 1 / a.value for a in self.inverses.values()}
        while value.free_symbols & known.keys():
            value = value.xreplace(known)
        _need(value.free_symbols <= {U, S}, "a factor of another form")
        for m in [self.m] if self.m else self.steps or [1]:
            for j in sorted(range(-SPAN, SPAN + 1), key=abs):
                form = sp.cancel((value / S**j).subs(S, (U ** (2 * m) + 1) / (2 * R * U**m)))
                num, den = sp.fraction(form)
                i = _low(num) - _low(den)
                form = sp.cancel(form / U**i)
                if U in form.free_symbols:
                    continue
                found = self._linear(form)
                if found is not None:
                    if found[1]:
                        self.m = m
                        self.factors |= found[1].keys()
                    return found[0], i, j, found[1]
        raise NetUnsupported("a factor that is no function of one real part")

    def _linear(self, form: sp.Expr) -> tuple[sp.Rational, dict[sp.Rational, int]] | None:
        """A rational function of ``R`` as ``c Π (1 + b R)^e``, ``|b| ≤ 1``."""
        c = sp.Integer(1)
        out: dict[sp.Rational, int] = {}
        for part, sign in zip(sp.fraction(form), (1, -1), strict=True):
            lead, factors = sp.factor_list(part, R)
            c *= lead**sign
            for f, e in factors:
                line = sp.Poly(f, R).all_coeffs()
                if len(line) != 2 or line[1] == 0 or abs(line[0]) > abs(line[1]):
                    return None
                c *= line[1] ** (sign * e)
                b = line[0] / line[1]
                out[b] = out.get(b, 0) + sign * e
        return (c, {b: e for b, e in out.items() if e}) if c.is_Rational else None

    def weight(self, b: sp.Rational) -> sp.Symbol:
        return sp.Symbol(f"hub_w_{b.p}_{b.q}".replace("-", "m"))

    def line(self, b: sp.Rational, ring: str = "ℂ") -> str:
        """``1 + b r``."""
        _need(self.m is not None, "a factor without a phase")
        value = f"hcos {self.q} (({self.m} : ℝ) / {self.L}) {self.var}"
        return f"(1 + {_frac(b, ring)} * {f'(({value} : ℝ) : ℂ)' if ring == 'ℂ' else value})"

    def flat(self, c: sp.Expr, f: dict[sp.Rational, int]) -> sp.Expr:
        return c * sp.Mul(
            *((1 + b * R) ** e if e > 0 else self.weight(b) ** -e for b, e in f.items())
        )

    def inverse(self, base: sp.Expr) -> tuple[str, sp.Expr]:
        """``base⁻¹``."""
        text, value = self.read(base)
        text = f"{text}⁻¹"
        if text not in self.inverses:
            _need(not any(s.name.startswith("hub_R") for s in value.free_symbols), "a root below")
            c, i, j, f = self.split(value)
            _need(c != 0 and all(b > -1 for b, e in f.items() if e > 0), "a divisor that can be 0")
            flat = self.flat(1 / c, {b: -e for b, e in f.items()})
            flat *= (V if i > 0 else U) ** abs(i) * (T if j > 0 else S) ** abs(j)
            sym = sp.Symbol(f"hub_I{len(self.inverses)}")
            self.inverses[text] = _Atom(text, sym, value, [])
            self.flats[sym] = flat
        return text, self.inverses[text].sym

    flats: dict[sp.Symbol, sp.Expr]

    def root(self, base: sp.Expr, turned: bool) -> tuple[str, sp.Expr]:
        """The principal root of ``base``, or its conjugate."""
        text, value = self.read(base)
        if text not in self.roots:
            c, i, j, f = self.split(value)
            _need(c > 0 and i == 0 and j == 0, "a root of a number that is not real")
            _need(all(b > -1 for b, e in f.items() if e < 0), "a divisor that can be 0")
            self.roots[text] = (len(self.roots), text, value, f, c)
        k = self.roots[text][0]
        name = f"root{k} {self.var}"
        return (
            (f"((starRingEnd ℂ) ({name}))", self.sym(k, True))
            if turned
            else (f"({name})", self.sym(k, False))
        )

    @staticmethod
    def sym(k: int, turned: bool) -> sp.Symbol:
        return sp.Symbol(f"hub_R{k}{'c' if turned else ''}")


def _low(p: sp.Expr) -> int:
    """The least exponent of ``U`` in a polynomial."""
    return min(int(m[0]) for m in sp.Poly(p, U).monoms())


def _nats(x: Iterable[int]) -> str:
    return f"[{', '.join(map(str, x))}]"


def _flag(x: bool) -> str:
    return "true" if x else "false"


def _end(p: End) -> str:
    return f"⟨{p[0]}, {_flag(p[1])}, {p[2]}⟩"


def _excluded(left: Diagram, right: Diagram, count: sp.Symbol) -> list[int]:
    """The values of ``count`` at which a scalar, weight or phase of the sides is undefined."""
    out = set()
    for c in defined_conditions(left, right):
        point = c.excluded
        if point is None or point[0].name != count.name:
            raise NetUnsupported(f"a scalar is defined only where {c.text()}")
        out.add(int(point[1]))
    return sorted(x for x in out if x >= 0)


class _Export:
    """The Lean source of one pair, its theorem without the counts ``out``."""

    def __init__(self, left: Hub, right: Hub, var: str, out: Sequence[int] = ()) -> None:
        self.hubs, self.var = {"L": left, "R": right}, var
        self.held = [f"{var} ≠ {x}" for x in out]
        self.d = left.d
        _need(right.d == left.d and sp.isprime(left.d), "sides of other dimensions")
        _need(len(left.bnd) == len(right.bnd), "boundaries of different lengths")
        for h in (left, right):
            _need(h.d ** max(h.mo, h.mi) <= MAX_WORDS, "too many values")
        exprs: list[sp.Expr] = [left.scalar, right.scalar]
        for h in (left, right):
            for t, s in enumerate(h.sym):
                if s:
                    exprs += h.entries(t)
        self.v = _Values(left.count, left.d, var, exprs)
        self.v.flats = {}
        self.phases: list[tuple[bool, list[sp.Expr]]] = [(False, [sp.Integer(0)] * self.d)]
        self.index = {
            side: [self._phase(h, t) for t in range(len(h.nodes))] for side, h in self.hubs.items()
        }
        self.sy = {
            side: sorted(
                {i for t, i in enumerate(self.index[side]) if h.sym[t] and h.kinds[t] == "Z"}
            )
            for side, h in self.hubs.items()
        }
        self.out: list[str] = []
        self.relations: list[tuple[sp.Expr, str]] = []

    def _phase(self, h: Hub, t: int) -> int:
        """The index of the phase vector of node ``t``."""
        if h.kinds[t] not in ("Z", "ZW"):
            return 0
        weighted = h.kinds[t] == "ZW"
        row = h.weights(t) if weighted else h.turns[t]
        assert row is not None
        if (weighted, row) not in self.phases:
            self.phases.append((weighted, row))
        return self.phases.index((weighted, row))

    # -- polynomials -----------------------------------------------------------------------------

    def show(self, value: sp.Expr, order: int = 1) -> str:
        """A polynomial over the atoms in Lean."""
        v, var = self.v, self.var
        texts = {
            U: f"({v.turned(1)})",
            V: f"({v.turned(-1)})",
            S: f"(rt {self.d} ^ {var})",
            T: f"((rt {self.d})⁻¹ ^ {var})",
            C: f"rt {self.d}",
            D: f"(rt {self.d})⁻¹",
            Z: f"om {order}",
        }
        if v.m is not None:
            texts[R] = f"((hcos {self.d} (({v.m} : ℝ) / {v.L}) {var} : ℝ) : ℂ)"
        texts |= {v.weight(b): f"{v.line(b)}⁻¹" for b in v.factors}
        for k, *_ in v.roots.values():
            texts[v.sym(k, False)] = f"(root{k} {var})"
            texts[v.sym(k, True)] = f"((starRingEnd ℂ) (root{k} {var}))"
        value = sp.expand(value)
        if value == 0:
            return "(0 : ℂ)"
        terms = []
        for term in sp.Add.make_args(value):
            c, rest = term.as_coeff_Mul()
            parts = [] if c == 1 and rest != 1 else [_frac(c)]
            for f in sp.Mul.make_args(rest) if rest != 1 else ():
                base, e = f.as_base_exp()
                parts.append(texts[base] if e == 1 else f"{texts[base]} ^ {e}")
            terms.append(" * ".join(parts))
        return f"({' + '.join(terms)})"

    def combine(self, value: sp.Expr, rels: Sequence[tuple[sp.Expr, str]], order: int = 1) -> str:
        """The tactic proving that ``value`` vanishes by the relations."""
        value = sp.expand(value)
        if value == 0:
            return "ring"
        gens = sorted(
            {s for e in (value, *(r for r, _ in rels)) for s in sp.sympify(e).free_symbols}, key=str
        )
        near = [(r, p) for r, p in rels if r.free_symbols]
        cofactors = _lift(value, [r for r, _ in near], gens) if gens and near else None
        _need(cofactors is not None, "the entries differ")
        assert cofactors is not None
        terms = [
            f"{self.show(c, order)} * {p}"
            for c, (_, p) in zip(cofactors, near, strict=True)
            if sp.expand(c) != 0
        ]
        return "linear_combination " + " + ".join(terms)

    def level(self, value: sp.Expr) -> sp.Expr:
        """``value`` with each reciprocal by its factors."""
        while any(s in self.v.flats for s in value.free_symbols):
            value = sp.expand(value.xreplace(self.v.flats))
        return sp.expand(value)

    def plain(self) -> str:
        """The rewriting of a goal to the atoms."""
        v = self.v
        steps = [f"try rw [inv{k} {self.var}]" for k in reversed(range(len(v.inverses)))]
        names = [f"turn{'m' if k < 0 else ''}{abs(k)}" for k in sorted(v.used) if abs(k) != 1]
        return "\n  ".join([*steps, *([f"try simp only [{', '.join(names)}]"] if names else [])])

    # -- scalars ---------------------------------------------------------------------------------

    def scalars(self) -> None:
        """The atoms, their relations, the scalars, the environment."""
        v, var, d, out = self.v, self.var, self.d, self.out
        texts = {side: v.read(h.scalar) for side, h in self.hubs.items()}
        self.scale = {side: self.level(texts[side][1]) for side in texts}
        rows = []
        for weighted, row in self.phases:
            fixed = not weighted and all(x.is_Rational for x in row)
            rows.append(
                [
                    (_frac(x, "ℝ"), None) if fixed else v.read(x) if weighted else self._turns(x)
                    for x in row
                ]
            )
        self.values = rows
        if v.m is not None:
            v.used |= {v.m, -v.m}
        bound = f"({var} : ℕ)"
        for k in sorted(v.used, key=abs):
            if abs(k) != 1:
                sign = 1 if k > 0 else -1
                out.append(
                    f"theorem turn{'m' if k < 0 else ''}{abs(k)} {bound} : {v.turned(k)} = "
                    f"({v.turned(sign)}) ^ {abs(k)} := by\n"
                    "  rw [ex_npow]\n  congr 1\n  push_cast\n  ring"
                )
        size = f"(by norm_num : 0 < {d})"
        rel = self.relations
        rel.append((U * V - 1, f"ex_mul_neg ((1 : ℝ) / {v.L} * ({var} : ℝ))"))
        rel.append((S * T - 1, f"rt_pow_inv {size} {var}"))
        rel.append((C**2 - d, f"rt_sq' {d}"))
        rel.append((C * D - 1, f"mul_inv_cancel₀ (rt_ne {d} {size})"))
        if v.m is not None:
            rate = f"(({v.m} : ℝ) / {v.L})"
            out.append(
                f"theorem wave {bound} : {self.show(U**v.m)} + {self.show(V**v.m)} = "
                f"{self.show(2 * S * R)} := by\n  have h := ex_hcos {size} {rate} {var}\n"
                f"  {f'simp only [turn{v.m}, turnm{v.m}] at h' if v.m > 1 else 'skip'}\n"
                "  linear_combination h"
            )
            rel.append((U**v.m + V**v.m - 2 * S * R, f"wave {var}"))
        for i, b in enumerate(sorted(v.factors)):
            below = "<" if b > -1 else "≤"
            out.append(
                f"theorem pos{i} {bound} : 0 {below} {v.line(b, 'ℝ')} := by\n"
                f"  have h := hcos_bound (by norm_num : 2 ≤ {d}) (({v.m} : ℝ) / {v.L}) {var}\n"
                "  linarith [h.1, h.2]"
            )
            if b > -1:
                out.append(
                    f"theorem unit{i} {bound} : {v.line(b)} * {v.line(b)}⁻¹ = 1 := by\n"
                    f"  have h := Complex.ofReal_ne_zero.2 (pos{i} {var}).ne'\n"
                    "  push_cast at h\n  exact mul_inv_cancel₀ h"
                )
                rel.append(((1 + b * R) * v.weight(b) - 1, f"unit{i} {var}"))
        for k, atom in enumerate(v.inverses.values()):
            flat = self.level(v.flats[atom.sym])
            v.flats[atom.sym] = flat
            tactic = self.combine(self.level(atom.value) * flat - 1, rel)
            steps = "\n  ".join(self.plain().split("\n  ")[len(v.inverses) - k :])
            steps = steps or "skip"
            out.append(
                f"theorem inv{k} {bound} : {atom.text} = {self.show(flat)} := by\n"
                f"  refine inv_eq_of_mul_eq_one_right ?_\n  {steps}\n  {tactic}"
            )
        places = {b: i for i, b in enumerate(sorted(v.factors))}
        for k, text, value, f, c in v.roots.values():
            out.append(f"noncomputable def root{k} {bound} : ℂ :=\n  {text} ^ ((1 : ℂ) / 2)")
            real, sure = _frac(c, "ℝ"), "(by norm_num)"
            for b, e in f.items():
                near = v.line(b, "ℝ") + ("" if e > 0 else "⁻¹")
                proof = f"(pos{places[b]} {var})" + (".le" if b > -1 else "")
                proof = proof if e > 0 else f"(inv_nonneg.2 {proof})"
                real = f"{real} * {near} ^ {abs(e)}"
                sure = f"(mul_nonneg {sure} (pow_nonneg {proof} {abs(e)}))"
            flat = sp.expand(v.flat(c, f))
            out.append(
                f"theorem half{k} {bound} : root{k} {var} * (starRingEnd ℂ) (root{k} {var}) = "
                f"{self.show(flat)} := by\n"
                f"  have h : (({real} : ℝ) : ℂ) = {self.show(flat)} := by\n"
                "    push_cast\n    ring\n"
                f"  rw [← h]\n  refine half_conj {sure} ?_\n  rw [h]\n  {self.plain()}\n"
                f"  {self.combine(self.level(value) - flat, rel)}"
            )
            rel.append((v.sym(k, False) * v.sym(k, True) - flat, f"half{k} {var}"))
        for side in "LR":
            out.append(
                f"/-- The scalar. -/\nnoncomputable def sc{side} {bound} : ℂ :=\n  {texts[side][0]}"
            )
        self.environment()

    def _turns(self, x: sp.Expr) -> tuple[str, sp.Expr]:
        """A symbolic entry in turns, and the entry."""
        if x == 0:
            return "0", sp.Integer(1)
        text, value = self.v.turn(self.v._rate(x))
        return text.removeprefix("ex ").removeprefix("(").removesuffix(")"), value

    def environment(self) -> None:
        def table(weighted: bool, rest: str) -> str:
            lines = [
                f"    if p = {p} then "
                + "".join(f"if k = {k} then {t} else " for k, (t, _) in enumerate(self.values[p]))
                + f"{rest} else"
                for p, (w, _) in enumerate(self.phases)
                if w is weighted
            ]
            return "\n".join([*lines, f"    {rest}"])

        self.out.append(
            "/-- One dimension, the phases in turns and the weights by index. -/\n"
            f"noncomputable def En ({self.var} : ℕ) : Env where\n  dimv := fun _ => {self.d}\n"
            f"  phase := fun p k =>\n{table(False, '0')}\n  labs := []\n"
            f"  coef := fun p k =>\n{table(True, '1')}"
        )
        self.names: list[str] = []
        for p, (weighted, _) in enumerate(self.phases):
            if not (weighted or any(p in s for s in self.sy.values())):
                continue
            for k, (text, _) in enumerate(self.values[p]):
                name = f"val{p}_{k}"
                self.names.append(name)
                head = f"theorem {name} ({self.var} : ℕ) : "
                if weighted:
                    self.out.append(f"{head}(En {self.var}).coef {p} {k} = {text} := rfl")
                elif text == "0":
                    self.out.append(f"{head}ex ((En {self.var}).phase {p} {k}) = 1 := ex_zero")
                else:
                    self.out.append(
                        f"{head}ex ((En {self.var}).phase {p} {k}) = ex ({text}) := rfl"
                    )

    # -- templates -------------------------------------------------------------------------------

    def template(self, side: str) -> None:
        """The diagram of a side, its form and its rows."""
        h, out, index = self.hubs[side], self.out, self.index[side]
        sy, count = _nats(self.sy[side]), range(len(h.nodes))
        legs = [p for t in count for p in h.legs(t)]

        def held(t: int, output: bool, size: int) -> str:
            return f"[{', '.join(_flag((t, output, k) in h.fans) for k in range(size))}]"

        nodes = ",\n    ".join(
            f"⟨{_flag(h.boxed[t])}, .{h.kinds[t]}, {index[t]}, {held(t, True, len(n.outputs))}, "
            f"{held(t, False, len(n.inputs))}⟩"
            for t, n in enumerate(h.nodes)
        )
        wires = ",\n    ".join(f"({_end(p)}, {_end(q)})" for p, q in h.wires)
        out.append(
            f"/-- The {'left' if side == 'L' else 'right'} side: nodes with their place in the "
            "box, kind, phase index and the legs held once a copy. -/\n"
            f"def H{side} : HDiagram where\n  nodes := [{nodes}]\n  wires := [{wires}]\n"
            f"  outs := [{', '.join(map(_end, h.outs))}]\n  ins := [{', '.join(map(_end, h.ins))}]"
        )
        wide = 2 * max((p[2] for p in legs), default=0) + 2

        def by_leg(name: str, kind: str, rest: str, show: Callable[[End], str]) -> str:
            lines = "".join(f"  | {wide * p[0] + 2 * p[2] + p[1]} => {show(p)}\n" for p in legs)
            head = f"def {name}{side} (p : HEnd) : {kind} := match key{side} p with\n"
            return f"{head}{lines}  | _ => {rest}"

        out.append(f"def key{side} (p : HEnd) : ℕ := {wide} * p.node + 2 * p.pos + p.out.toNat")
        out.append(by_leg("cls", "ℕ", "0", lambda p: str(h.cls[p])))
        out.append(by_leg("par", "HEnd", "p", lambda p: _end(h.par[p])))
        out.append(
            f"def root{side} (c : ℕ) : HEnd := [{', '.join(map(_end, h.root))}].getD c ⟨0, true, 0⟩"
        )
        out.append(
            f"theorem fit{side} : H{side}.Fit cls{side} root{side} par{side} "
            f"{h.depth} {h.mo} {h.mi} := by\n"
            "  hubFit"
        )
        powers: dict[int, list[int]] = {
            i: p for t, i in enumerate(index) if (p := h.power[t]) is not None
        }
        rows = ", ".join(f"({i}, {_nats(p)})" for i, p in sorted(powers.items()))
        out.append(f"def pw{side} (p k : ℕ) : ℕ := (([{rows}].lookup p).getD []).getD k 0")
        self._conditions(side, powers)
        parts = {}
        for boxed, tag in ((True, "in"), (False, "out")):
            cells = ",\n    ".join(self._cell(side, t) for t in count if h.boxed[t] is boxed)
            out.append(f"def {tag}{side} : List CNode := [{cells}]")
            parts[boxed] = f"{tag}{side}_eq"
            out.append(
                f"theorem {tag}{side}_eq : "
                f"part {sy} cls{side} {_flag(boxed)} H{side}.nodes.zipIdx = "
                f"{tag}{side} := by decide +kernel"
            )
        keys = [h.cls[next(h.legs(t))] for t in count if h.sym[t]]
        kinds = ", ".join(f"({_flag(h.kinds[t] == 'ZW')}, {index[t]})" for t in count if h.sym[t])
        for name, lhs, rhs in (
            ("live", f"live {h.mo} in{side}", _nats(h.live)),
            ("keys", f"keys {sy} cls{side} H{side}.nodes.zipIdx", _nats(keys)),
            ("ends", f"H{side}.bnd.map cls{side}", _nats(h.cls[p] for p in h.bnd)),
            ("syms", f"symK {sy} H{side}", f"[{kinds}]"),
            ("cin", f"cstL true H{side}.nodes.zipIdx", str(h.constant(True))),
            ("cout", f"cstL false H{side}.nodes.zipIdx", str(h.constant(False))),
        ):
            out.append(f"theorem {name}{side} : {lhs} = {rhs} := by decide +kernel")

    def _cell(self, side: str, t: int) -> str:
        h = self.hubs[side]
        n = h.nodes[t]
        tag = 0 if h.sym[t] else {"Z": 1, "F": 2, "X": 3}[h.kinds[t]]
        outs = [h.cls[t, True, k] for k in range(len(n.outputs))]
        inns = [h.cls[t, False, k] for k in range(len(n.inputs))]
        head = (outs or inns)[0]
        return f"⟨{tag}, {self.index[side][t]}, {head}, {_nats(outs)}, {_nats(inns)}⟩"

    def _conditions(self, side: str, powers: dict[int, list[int]]) -> None:
        """The conditions of the numeric part."""
        h, sy = self.hubs[side], _nats(self.sy[side])
        among = " ∨ ".join(f"x.ph = {i}" for i in sorted(powers)) or "False"
        lines = [
            (
                f"theorem ok{side} ({self.var} : ℕ) : "
                f"H{side}.NumOK (En {self.var}) {h.N} {h.d} pw{side} {sy} where"
            ),
            "  dim := rfl",
            "  pos := by norm_num",
            "  root := by norm_num",
            "  dvd := by decide",
            "  kinds := by decide +kernel",
            "  phZ := by",
            (
                f"    have h : ∀ x ∈ H{side}.nodes, x.kind = .Z → x.ph ∉ ({sy} : List ℕ) → "
                f"{among} := by"
            ),
            "      decide +kernel",
            "    intro x hx hk hy v hv",
        ]
        if powers:
            lines.append(
                f"    rcases h x hx hk hy with {' | '.join('e' for _ in powers)} <;> rw [e] <;>"
            )
            lines.append("      interval_cases v")
            for i in sorted(powers):
                for x, k in zip(self.phases[i][1], powers[i], strict=True):
                    shift = int(x - sp.Rational(k, h.N))
                    lines.append(
                        f"    · exact ex_of {h.N} {k} ({shift}) (by norm_num) (by norm_num [En])"
                    )
        else:
            lines.append("    exact (h x hx hk hy).elim")
        lines += [
            "  phX := by",
            f"    have h : ∀ x ∈ H{side}.nodes, x.kind = .X → x.ph = 0 := by decide +kernel",
            "    intro x hx hk v hv",
            "    rw [h x hx hk]",
            "    interval_cases v <;> exact ex_zero" if self.d < 8 else "    simp [En, ex_zero]",
            "  out := by decide +kernel",
        ]
        self.out.append("\n".join(lines))

    # -- entries ---------------------------------------------------------------------------------

    def reduced(
        self, side: str, counts: Sequence[int]
    ) -> tuple[sp.Expr, list[tuple[sp.Expr, str]]]:
        """``Σ counts[k] om N ^ k`` as a polynomial, and the relations of ``om N``."""
        n = self.hubs[side].N
        rels = []
        for p in sp.primefactors(n):
            step = n // p
            text = " + ".join("(1 : ℂ)" if j == 0 else f"om {n} ^ {j * step}" for j in range(p))
            line = (
                f"theorem cycle{n}_{p} : {text} = 0 := by\n  simpa [Finset.sum_range_succ] using "
                f"om_geom {n} {p} (by norm_num) (by norm_num) (by norm_num)"
            )
            if line not in self.out:
                self.out.append(line)
            rels.append((sp.Add(*(Z ** (j * step) for j in range(p))), f"cycle{n}_{p}"))
        surd = {2: (8, Z + Z**7), 3: (12, Z + Z**11), 5: (5, 1 + 2 * Z + 2 * Z**4)}.get(self.d)
        phi = sp.cyclotomic_poly(n, Z)
        value = sp.rem(sp.Add(*(c * Z**k for k, c in enumerate(counts))), phi, Z)
        if value.is_Rational:
            return value, rels
        if surd is not None and n % surd[0] == 0:
            q = n // surd[0]
            root = surd[1].subs(Z, Z**q)
            form = sp.rem(root, phi, Z)
            ratio = sp.LC(value, Z) / sp.LC(form, Z)
            if sp.expand(value - ratio * form) == 0:
                rels.append((C - root, f"rt_sub{self.d} {n} {q} (by norm_num) (by norm_num)"))
                return ratio * C, rels
        return value, rels

    def rows(self, side: str) -> None:
        """The tables, the values of their counts and the powers of the copies."""
        h, out, var = self.hubs[side], self.out, self.var
        sy = _nats(self.sy[side])
        self.tables[side] = []
        slots = list(itertools.product(range(h.d), repeat=len(h.bnd)))
        for i, slot in enumerate(slots):
            table = h.table(slot)
            self.tables[side].append(table)
            body = ", ".join(f"({', '.join(map(_nats, r))})" for r in table)
            out.append(
                f"theorem tab{side}{i} : "
                f"H{side}.table {h.N} {h.d} pw{side} {sy} cls{side} {h.mo} {h.mi} "
                f"{_nats(slot)} =\n    [{body}] := by\n"
                f"  rw [table, in{side}_eq, out{side}_eq, live{side}, keys{side}, ends{side}]\n"
                "  decide +kernel"
            )
        rows = [r for t in self.tables[side] for r in t]
        polys: dict[tuple[int, ...], sp.Expr] = {}
        self.sums[side], self.copies[side] = polys, {}
        for counts in dict.fromkeys(c for r in rows for c in r[1:]):
            value, rels = self.reduced(side, counts)
            polys[counts] = value
            full = sp.Add(*(c * Z**k for k, c in enumerate(counts)))
            out.append(
                f"theorem sum{side}{len(polys) - 1} : pv (om {h.N}) {_nats(counts)} = "
                f"{self.show(value, h.N)} := by\n"
                "  simp only [pv, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,\n"
                "    List.sum_cons, List.sum_nil]\n  push_cast\n"
                f"  {self.combine(full - value, rels, h.N)}"
            )
        const = {}
        for boxed, tag in ((True, "in"), (False, "out")):
            a, b = h.constant(boxed)
            value = sp.Rational(h.d) ** a / sp.Integer(h.d) ** ((b + 1) // 2) * C ** (b % 2)
            const[boxed] = value
            rule = f"conv_odd (by norm_num) {a} {b // 2}" if b % 2 else f"conv_even {a} {b // 2}"
            out.append(
                f"theorem c{tag}{side}_eq : conv {h.d} ({a}, {b}) = {self.show(value)} := by\n"
                f"  refine ({rule}).trans ?_\n  push_cast\n  ring"
            )
        self.outside = getattr(self, "outside", {})
        self.outside[side] = const[False]
        a, b = h.constant(True)
        surds = [r for r in self.relations if r[0].free_symbols <= {C, D}]
        for i, counts in enumerate(dict.fromkeys(r[1] for r in rows)):
            value = sp.expand(const[True] * polys[counts])
            square = sp.expand(value**2).subs(C**2, h.d)
            _need(
                value.free_symbols <= {C} and square.is_Rational and square > 0,
                "a copy sum of another form",
            )
            _need(value.subs(C, 1) > 0, "a negative copy sum")
            j = int(sp.multiplicity(h.d, square))
            _need(square == sp.Integer(h.d) ** j, "a copy sum of another form")
            text, power = self.v.power(j)
            base = C**j if j >= 0 else D**-j
            steps = "one_pow" if j == 0 else "pow_right_comm" if abs(j) > 1 else ""
            self.copies[side][counts] = power
            out.append(
                f"theorem copy{side}{i} ({var} : ℕ) : (conv {h.d} ({a}, {b}) * "
                f"{self.show(polys[counts], h.N)}) ^ {var} = {text} := by\n"
                f"  have h : conv {h.d} ({a}, {b}) * {self.show(polys[counts], h.N)} = "
                f"{self.show(base)} := by\n"
                f"    rw [cin{side}_eq]\n"
                f"    {self.combine(value - base, surds)}\n"
                f"  rw [h{', ' + steps if steps else ''}]"
            )

    def entry(self, side: str, i: int) -> sp.Expr:
        """The entry at the ``i``-th boundary values, with its scalar."""
        h = self.hubs[side]
        marks = [self.index[side][t] for t in range(len(h.nodes)) if h.sym[t]]
        total = sp.Integer(0)
        for key, inner, outer in self.tables[side][i]:
            term = self.copies[side][inner] * self.sums[side][outer]
            for p, x in zip(marks, key, strict=True):
                term *= self.values[p][x][1]
            total += term
        return self.level(self.scale[side] * self.outside[side] * total)

    def source(self, name: str) -> str:
        self.tables: dict[str, list[list[Row]]] = {}
        self.sums: dict[str, dict[tuple[int, ...], sp.Expr]] = {}
        self.copies: dict[str, dict[tuple[int, ...], sp.Expr]] = {}
        self.scalars()
        for side in "LR":
            self.template(side)
            self.rows(side)
        left, right = self.hubs["L"], self.hubs["R"]
        var, d, wide = self.var, self.d, len(left.bnd)
        orders = {left.N, right.N}
        _need(
            len(orders) == 1 or not any(x.has(Z) for s in self.sums.values() for x in s.values()),
            "roots of two orders",
        )
        rels = self.relations + self.reduced("L", [])[1]
        if not any(x.has(Z) for s in self.sums.values() for x in s.values()):
            rels = self.relations
        cases = []
        sums = [f"sum{s}{i}" for s in "LR" for i in range(len(self.sums[s]))]
        copies = [f"copy{s}{i}" for s in "LR" for i in range(len(self.copies[s]))]
        slots = list(itertools.product(range(d), repeat=wide))
        for i in range(len(slots)):
            value = sp.expand(self.entry("L", i) - self.entry("R", i))
            try:
                tactic = self.combine(value, rels, left.N)
            except NetUnsupported as exc:
                raise NetUnsupported(f"{exc} at the boundary values {slots[i]}") from exc
            goal = " =\n    ".join(
                f"sc{x} {var} * H{x}.entry (En {var}) {h.N} {d} {_nats(self.sy[x])} {var} "
                f"(H{x}.table {h.N} {d} pw{x} {_nats(self.sy[x])} cls{x} {h.mo} {h.mi} "
                f"{_nats(slots[i])})"
                for x, h in self.hubs.items()
            )
            cases.append(
                f"theorem at{i} ({var} : ℕ) : {goal} := by\n"
                f"  rw [tabL{i}, tabR{i}]\n"
                "  simp only [entry, cinL, coutL, cinR, coutR,\n"
                f"    symR_by (En {var}) symsL, symR_by (En {var}) symsR, List.zip_cons_cons,\n"
                "    List.zip_nil_right, List.zip_nil_left, List.map_cons, List.map_nil,\n"
                "    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,\n"
                "    ite_true, ite_false,\n"
                f"    Bool.false_eq_true, {', '.join([*sums, *self.names])}]\n"
                f"  try simp only [{', '.join(copies)}]\n"
                "  simp only [coutL_eq, coutR_eq, scL, scR]\n"
                f"  {self.plain()}\n  {tactic}"
            )
        self.out += cases
        given = "".join(f" (h_def{i} : {x})" for i, x in enumerate(self.held))
        words = " ∨ ".join(f"τ = {_nats(s)}" for s in slots)
        self.out.append(
            f"theorem {name} ({var} : ℕ){given} :\n"
            f"    DEqual (En {var}) (scL {var}) (HL.toI.expand {var}) "
            f"(scR {var}) (HR.toI.expand {var}) := by\n"
            f"  refine hub_equal fitL fitR (okL {var}) (okR {var}) (b := {wide}) rfl rfl\n"
            "    fun τ h => ?_\n"
            f"  have h : {words} := by\n    simpa [words, List.range_succ] using h\n"
            f"  rcases h with {' | '.join('rfl' for _ in slots)}\n"
            + "\n".join(f"  · exact at{i} {var}" for i in range(len(slots)))
        )
        where = ("`0`", "included")
        if self.held:
            where = "where the", f"scalars are defined: {', '.join(f'`{x}`' for x in self.held)}"
        head = [
            "import ArchytasZX",
            "",
            "/-!",
            "# Two diagrams with one box beside single nodes",
            "",
            f"`{name}`: the two sides are equal for every number `{var}` of copies of the box, "
            + where[0],
            f"{where[1]}. An entry is a sum over the values outside the box of their product times",
            f"the `{var}`-th power of the sum over the values of one copy; `tabL`, `tabR` count.",
            "-/",
            "",
            "namespace ArchytasZX.Export",
            "",
            "open ArchytasZX ArchytasZX.Diagram ArchytasZX.HDiagram",
            "",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 2000000",
            "set_option linter.all false",
            "",
        ]
        return "\n".join(head) + "\n" + "\n\n".join(self.out) + "\n\nend ArchytasZX.Export\n"


def export_hub(left: Diagram, right: Diagram, name: str = "main") -> str:
    """Lean 4 source proving ``left = right`` for every value of their one copy count symbol, each
    side at most one box of that many copies beside single nodes; :class:`NetUnsupported` with the
    reason outside that form or when an entry differs."""
    from archytaszx.semantics.kernel import _var

    symbols = {
        s
        for d in (left, right)
        for b in d.bang_boxes.values()
        for s in b.multiplicity.to_sympy().free_symbols
    }
    _need(len(symbols) == 1, "the box multiplicities have no single symbol")
    count = symbols.pop()
    out = _excluded(left, right, count)
    return _Export(Hub(left, count), Hub(right, count), _var(str(count)), out).source(name)


__all__ = ["Hub", "export_hub"]
