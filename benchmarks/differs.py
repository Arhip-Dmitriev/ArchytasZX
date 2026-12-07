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

"""Whether an F pair differs at a point (docs/manual, benchmark chapter).

Decided from the F record's kind and edit parameters by exact integer arithmetic:

  beyond_oracle, prime_only, coincident_dims  equal iff the phase rule is an integer at every
                                              k < d
  scalar_small_one, box_boundary              equal iff the scalar factor is 1
  beyond_N                                    unrolled: equal iff n <= N or d = 1; boxed:
                                              equal unless n = N + 1 mod N + 2
  qubit_only                                  equal iff d <= 2

An F record's ``differs_at`` table (breaks.differs_table: [n, d, differs] by a dense check at
small points; required, breaks.tabled builds it) decides its own points first. Off the
table, a kind without a rule above is equal where the table shows it equal along the whole
line: at d = 1 when every tabled d = 1 point is equal, at n = 0 when every tabled n = 0
point is equal, at every point when every tabled
point is (a no-op edit), and beyond the largest tabled n (d) when the last TAIL tabled values
of n (d) are equal at every tabled d (n), and at an n beyond the table where the tabled n line
of its d repeats with a period p (at least PERIODS checks of v(m) = v(m + p)) and the tabled m
= n mod p is equal. A gate-kind edit (wrong_phase, missing_gate, swapped_control_target) is
also equal off the table where its gate's own amount and wire dimensions at the point leave the
gate unchanged (_gate_trivial), and is None off the table when its gate on an unrolled
equation differs between the probe n and the next GATE_LATER n. Otherwise it differs at every
point of its domain,
unless its witness is an interface mismatch between a pure side and a doubled side (one side's
boundary is the other's taken twice, and exactly one side of the pair at the witness point is
mixed): such a witness reads no entry, and the pair counts as not differing.
"""

from __future__ import annotations

import functools
import re
from collections import Counter
from typing import Any

import sympy as sp  # type: ignore[import-untyped]

_K, _N, _D = sp.symbols("k n d", integer=True)
TAIL = 3
PERIODS = 3


@functools.cache
def _expr(text: str) -> Any:
    return sp.sympify(text.replace("^", "**"), locals={"k": _K, "n": _N, "d": _D})


@functools.cache
def _ratio(text: str) -> tuple[Any, Any] | None:
    """Integer functions of (n, d) for the numerator and denominator of ``text`` divided by k,
    or None when ``text`` is not k times an expression in n and d."""
    expr = sp.expand(_expr(text))
    coefficient, rest = expr.as_independent(_K)
    body = sp.simplify(rest / _K)
    if coefficient != 0 or _K in body.free_symbols or body.free_symbols - {_N, _D}:
        return None
    num, den = sp.fraction(sp.together(body))
    return sp.lambdify((_N, _D), num, "math"), sp.lambdify((_N, _D), den, "math")


@functools.cache
def _difference(text: str) -> Any:
    """An integer function of (n, d) for ``text`` minus 1, or None when ``text`` has a symbol
    other than n and d."""
    expr = _expr(text) - 1
    if expr.free_symbols - {_N, _D}:
        return None
    return sp.lambdify((_N, _D), expr, "math")


def _phase_trivial(rule: str, n: int | None, d: int) -> bool:
    """Whether the phase rule is an integer at every k < d."""
    if rule.replace(" ", "") == "(k^d-k)/d":
        return _fermat(d)
    ratio = _ratio(rule)
    if ratio is None:
        return False
    num, den = ratio[0](n or 0, d), ratio[1](n or 0, d)
    return bool(den != 0 and num % den == 0)


@functools.cache
def _fermat(d: int) -> bool:
    """Whether k^d = k mod d for every k < d."""
    return all(pow(k, d, d) == k % d for k in range(d))


def _factor_one(factor: str, n: int | None, d: int) -> bool:
    """Whether the scalar factor is 1."""
    difference = _difference(factor)
    return difference is not None and difference(n or 0, d) == 0


_INTERFACE = re.compile(r"left \[(.*?)\]->\[(.*?)\], right \[(.*?)\]->\[(.*?)\]")


def _dims(text: str) -> Counter[int]:
    return Counter(int(v) for v in text.split(",") if v.strip())


def doubling_mismatch(interface: str | None) -> bool:
    """Whether ``interface`` pairs a boundary with the same boundary taken twice."""
    m = _INTERFACE.fullmatch(interface or "")
    if m is None:
        return False
    lo, li, ro, ri = (_dims(g) for g in m.groups())

    def twice(c: Counter[int]) -> Counter[int]:
        return Counter({k: 2 * v for k, v in c.items()})

    return (lo, li) == (twice(ro), twice(ri)) or (ro, ri) == (twice(lo), twice(li))


@functools.cache
def _one_side_mixed(key: str) -> bool:
    """Whether exactly one side of the F pair of the JSON record ``key`` is mixed at its
    witness point; True when the pair does not load."""
    import json

    from benchmarks import breaks

    rec = json.loads(key)
    try:
        inst = breaks.false_instance(rec, {rec["equation"]: _instances()[rec["equation"]]})
    except Exception:  # noqa: BLE001
        return True
    return breaks._one_side_mixed(inst, rec["witness"])


def pure_against_doubled(false: dict[str, Any]) -> bool:
    """Whether the witness of ``false`` is an entry-method interface mismatch of doubling shape
    between a pure side and a mixed side."""
    import json

    witness = false.get("witness") or {}
    if witness.get("method", "entry") != "entry" or not doubling_mismatch(witness.get("interface")):
        return False
    rec = {
        "equation": str(false.get("equation")).removesuffix("!"),
        "kind": false.get("kind"),
        "label": false.get("label"),
        "params": false.get("params") or {},
        "witness": {"n": witness.get("n"), "d": witness.get("d")},
        "equal_where": false.get("equal_where") or {},
    }
    return _one_side_mixed(json.dumps(rec, sort_keys=True, default=str))


@functools.lru_cache(maxsize=4096)
def _table(rows: tuple[tuple[Any, int, bool], ...]) -> dict[tuple[Any, int], bool]:
    return {(n, d): v for n, d, v in rows}


def _table_of(false: dict[str, Any]) -> dict[tuple[Any, int], bool] | None:
    rows = false.get("differs_at")
    if not rows:
        return None
    return _table(tuple((r[0], int(r[1]), bool(r[2])) for r in rows))


def _tail_equal(table: dict[tuple[Any, int], bool], axis: int) -> bool:
    """Whether the last TAIL tabled values of ``axis`` (0: n, 1: d) are equal at every tabled
    value of the other axis."""
    others = {k[1 - axis] for k in table}
    for o in others:
        line = sorted(
            (k[axis], v) for k, v in table.items() if k[1 - axis] == o and k[axis] is not None
        )
        if len(line) < TAIL or any(v for _, v in line[-TAIL:]):
            return False
    return bool(others)


def _periodic_equal(table: dict[tuple[Any, int], bool], n: int, d: int) -> bool:
    """Whether d's tabled n line has a least period p with the tabled m = n mod p equal."""
    line = {k[0]: v for k, v in table.items() if k[1] == d and k[0] is not None}
    if len(line) < 2 or all(line.values()):
        return False
    lo, hi = min(line), max(line)
    for p in range(1, (hi - lo) // 2 + 1):
        pairs = [(m, m + p) for m in line if m + p in line]
        if len(pairs) < PERIODS or any(line[a] != line[b] for a, b in pairs):
            continue
        reps = [m for m in line if (m - n) % p == 0]
        return bool(reps) and not line[reps[0]]
    return False


def _table_equal(table: dict[tuple[Any, int], bool], n: int | None, d: int) -> bool:
    """Whether the table's lines show the pair equal at an untabled ``(n, d)``."""
    if not any(table.values()):
        return True
    for axis, at in ((1, 1), (0, 0)):
        value = d if axis == 1 else n
        line = [v for k, v in table.items() if k[axis] == at]
        if value == at and line and not any(line):
            return True
    ns = [k[0] for k in table if k[0] is not None]
    if (
        n is not None
        and ns
        and n > max(ns)
        and (_tail_equal(table, 0) or _periodic_equal(table, n, d))
    ):
        return True
    return d > max(k[1] for k in table) and _tail_equal(table, 1)


GATE_KINDS = ("wrong_phase", "missing_gate", "swapped_control_target")
MAX_LEVELS = 4096


@functools.cache
def _instances() -> dict[str, Any]:
    """Every S instance of the catalogue by id."""
    from benchmarks import subject

    return {i.id: i for i in subject.instances(list(subject.catalogue()))}


def _gate_view(c: Any, params: dict[str, Any]) -> tuple[Any, tuple[str, ...]]:
    """The gate an edit names in ``c`` and the dimensions of its wires, as text."""
    from benchmarks import breaks, ir

    g = c.gates[breaks._index(c, params)]
    return g, tuple(str(c.dim(q)) for q in ir.gate_wires(g))


@functools.cache
def _edited_gate(equation: str, params_key: str) -> tuple[Any, tuple[str, ...]] | None:
    """The gate a gate-kind edit names and its wire dimensions, symbolic in d (and in n on a
    boxed equation); None when they differ between the unrolled probe n and the next
    GATE_LATER domain n. Raises when the instance or gate is not found."""
    import json

    from benchmarks import breaks, subject

    inst = _instances()[equation.removesuffix("!")]
    params = json.loads(params_key)
    pn = breaks._probe_n(inst)
    view = _gate_view(subject.circuit_at(inst, pn, None), params)
    if inst.equation.form == "unrolled":
        for v in breaks._ns(inst, (pn or 0) + 1, breaks.GATE_LATER):
            if repr(_gate_view(subject.circuit_at(inst, v, None), params)) != repr(view):
                return None
    return view


def _value(x: Any, n: int | None, d: int, k: int | None = None) -> sp.Rational | None:
    """``x`` (a number or text in k, n, d) at the point, None when it is not a rational."""
    expr = _expr(str(x))
    v = expr.subs({_N: n if n is not None else 0, _D: d, _K: k if k is not None else 0})
    return v if v.is_Rational else None


def _diagonal_identity(g: Any, size: int, n: int | None, d: int) -> bool | None:
    """Whether a ZPhase or XPhase is the identity on a wire of ``size`` levels (entries past
    the wire act on no level); None for a rule over more than MAX_LEVELS levels."""
    if g.rule is not None:
        if size > MAX_LEVELS:
            return None
        vals = [_value(g.rule, n, d, k) for k in range(size)]
    else:
        vals = [_value(v, n, d) for key, v in g.entries.items() if int(key) < size]
    return all(v is not None and v.is_integer for v in vals)


def _gate_trivial(false: dict[str, Any], n: int | None, d: int) -> bool | None:
    """Whether a gate-kind edit leaves its gate unchanged at (n, d), from the gate's own amount
    and wire dimensions there: wrong_phase on X, Z, ZPhase or XPhase at one level (an entry
    edit also when its level lies past the wire), on CX or CZ (equal dimensions D) when D
    divides 2 s; missing_gate when the dropped X^a or Z^a has D dividing a, a ZPhase or XPhase
    is an integer at every level, a CX, CZ or F has D = 1; swapped_control_target when a wire
    has one level. False for other gates or an unfound gate; None when the gate differs across
    the unrolled probe n or a dropped rule gate has more than MAX_LEVELS levels."""
    import json

    from benchmarks import ir

    try:
        found = _edited_gate(str(false.get("equation")), json.dumps(false.get("params") or {}))
    except Exception:  # noqa: BLE001
        return False
    if found is None:
        return None
    g, dims = found
    sizes = [_value(x, n, d) for x in dims]
    if any(v is None for v in sizes):
        return False
    size = [int(v) for v in sizes if v is not None]
    kind = false.get("kind")
    two = isinstance(g, (ir.CX, ir.CZ)) and size[0] == size[1]
    if kind == "wrong_phase":
        if isinstance(g, (ir.X, ir.Z)):
            return size[0] == 1
        if isinstance(g, (ir.ZPhase, ir.XPhase)):
            key = min(g.entries) if g.entries else 1
            return size[0] == 1 or (g.rule is None and int(key) >= size[0])
        return two and (2 * g.s) % size[0] == 0
    if kind == "missing_gate":
        if isinstance(g, (ir.X, ir.Z)):
            a = _value(g.a, n, d)
            return a is not None and a.is_integer and int(a) % size[0] == 0
        if isinstance(g, (ir.ZPhase, ir.XPhase)):
            return _diagonal_identity(g, size[0], n, d)
        return (two or isinstance(g, ir.F)) and size[0] == 1
    return isinstance(g, ir.CX) and min(size) == 1


def equal_at(false: dict[str, Any] | None, n: int | None, d: int | None) -> bool | None:
    """True when the F pair of ``false`` is equal at ``(n, d)`` by its differs_at table, its
    kind's closed-form rule or the table's lines, False when it differs there, None when only
    the F record's witness speaks (a witness that pairs a pure boundary with the same boundary
    doubled); False for an S equation and a symbolic point (``d`` None). Raises ValueError for
    an F record without a differs_at key (breaks.tabled adds it)."""
    if false is None:
        return False
    if false.get("kind") is not None and "differs_at" not in false:
        raise ValueError(
            f"F record {false.get('equation')} ({false.get('kind')}) has no differs_at table"
        )
    if d is None:
        return False
    table = _table_of(false)
    if table is not None and (n, d) in table:
        return not table[(n, d)]
    kind = false.get("kind")
    params = false.get("params") or {}
    if kind in ("beyond_oracle", "prime_only", "coincident_dims") and "rule" in params:
        return _phase_trivial(params["rule"], n, d)
    if kind in ("scalar_small_one", "box_boundary") and "factor" in params:
        return _factor_one(params["factor"], n, d)
    if kind == "beyond_N" and n is not None:
        big_n = int(params["N"])
        if "index" in params:
            return n <= big_n or d == 1
        return n % (big_n + 2) != big_n + 1
    if kind == "qubit_only":
        return d <= 2
    if table is not None and _table_equal(table, n, d):
        return True
    if kind in GATE_KINDS:
        trivial = _gate_trivial(false, n, d)
        if trivial is None:
            return None
        if trivial:
            return True
    if kind == "off_by_one_n":
        return False
    if pure_against_doubled(false):
        return None
    return False


def differs(false: dict[str, Any] | None, n: int | None, d: int | None) -> bool:
    """Whether the F pair of ``false`` differs at ``(n, d)`` (:func:`equal_at` False); True for
    an S equation, a symbolic point (``d`` None) or a kind with no equal region."""
    return equal_at(false, n, d) is False


__all__ = ["differs", "doubling_mismatch", "equal_at", "pure_against_doubled"]
