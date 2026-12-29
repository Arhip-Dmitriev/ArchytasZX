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

"""``certificate lean`` over sizes, counts, scalars and phases written in many ways: the text
theorem is accepted by Lean, or the export stays as it is with the reason."""

from __future__ import annotations

import os
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
from pathlib import Path

import pytest

from archytaszx.repl.commands import Session, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.lean_net import check as lean_check
from archytaszx.semantics.lean_net import lean_project
from archytaszx.semantics.lean_text import _kept_names

SIZES = [
    ("d*e", "e*d"),
    ("e*d", "e*d"),
    ("d*d", "d^2"),
    ("d*2", "2*d"),
    ("2*d*2", "4*d"),
    ("d^2*e", "e*d^2"),
    ("d*e*d", "d*e*d"),
    ("(d*e)^2", "d^2*e^2"),
    ("2^n", "2^n"),
    ("d^n", "d^n"),
    ("2*d^n", "d^n*2"),
    ("d^(2*n)", "d^(2*n)"),
    ("10007*d", "d*10007"),
    ("x_1*k_0", "k_0*x_1"),
    ("4^n", "2^(2*n)"),
    ("6^n", "2^n*3^n"),
    ("(2*d)^n", "2^n*d^n"),
    ("(d^2)^n", "d^(2*n)"),
    ("d^(n*2)", "(d^n)^2"),
    ("d^n*e^n", "(d*e)^n"),
    ("d^(n*m)", "(d^n)^m"),
    ("d^(n+1)", "d*d^n"),
    ("2^(n+1)", "2*2^n"),
    ("d^(n+m)", "d^n*d^m"),
    ("d^(2*n+3)", "d^(3+2*n)"),
    ("d^100", "(d^50)^2"),
    ("d^(n+70)", "d^n*d^70"),
    ("2^(n+64)", "2^n*2^64"),
    ("d^257*e^69*d^(4*n)", "d^(4*n)*e^69*d^257"),
]
FIXED = [
    ("exp(2*pi*I/5)^-1", "exp(-2*pi*I/5)"),
    ("exp(pi*I/5)^(1/2)", "exp(pi*I/10)"),
    ("exp(pi*I/5)^(-3/2)", "exp(-3*pi*I/10)"),
    ("4^(1/2)*exp(pi*I/5)", "2*exp(pi*I/5)"),
    ("sqrt(exp(2*pi*I/5))", "exp(pi*I/5)"),
    ("(1+exp(2*pi*I/5))^4", "(1+exp(2*pi*I/5))^4"),
    ("(1+exp(2*pi*I/7))^6", "(1+exp(2*pi*I/7))^6"),
    ("sqrt(2)*sqrt(3)+sqrt(6)*exp(pi*I/5)", "sqrt(6)*(1+exp(pi*I/5))"),
    ("2^300", "4^150"),
]
POWERS = [("exp(2*pi*I/d)^d", "1"), ("exp(pi*I/d)^d", "-1"), ("exp(2*pi*I/d)^d", "exp(2*pi*I)")]
HALVES = ["-1/8", "-1/5", "-1/4", "-1/3", "-5/24", "23/12", "31/16"]
SCALARS = [
    "1/(n+1)",
    "1/(n+d)",
    "1/(2*d+3)",
    "1/(d*(n+1))",
    "n-d",
    "sqrt(n)",
    "(n-3)^2",
    "(n-2)^n",
    "d^(n^2)",
    "1/sqrt(d)",
    "d^(-n/2)",
    "d^((n+1)/2)",
    "(d-1)/(d+1)",
    "sqrt(2*d)",
    "2^(-n/2)",
    "1/(sqrt(d)+1)",
    "(1+I)/sqrt(2)",
    "exp(2*pi*I*n/d)",
    "(-1)^n*sqrt(d)",
    "1/(d+10007)",
    "0^n",
    "1/(2^n-1)",
    "2^n/n",
]
COUNTS = ["n", "n+1", "2*n", "2*n+1", "n+m", "2^n", "2^(n+1)"]
PHASES = ["k/d", "k^2/d", "k*2/d", "k*(k-1)/d", "n*k/d", "k/(d+1)", "k/(n+1)", "k/2^n"]
TURNS = ["1/2", "-1/2", "5/2", "5", "-7/4", "5/3", "25/6", "11/5", "13/8", "-13/7"]
UNSCALED = [("(6^n-2^n)/(3^n-1)", "2^n", 1), ("sqrt(n^2+n)", "sqrt(n)*sqrt(n+1)", 0)]
ROOTS = [
    ("sqrt(d-1)", "sqrt(d-1)"),
    ("sqrt(1-d)", "sqrt(1-d)"),
    ("d*sqrt(d-1)", "sqrt(d-1)*d"),
    ("sqrt(d-1)*sqrt(d-1)", "d-1"),
    ("(d-1)^n", "(d-1)^n"),
]
PRODUCTS = [
    ("2^(n*d)", "2^(n*d)"),
    ("2^(n*d)", "(2^n)^d"),
    ("d^(m*n/2)", "sqrt(d)^(m*n)"),
    ("sqrt(d)^(m*n)", "sqrt(d)^(m*n)"),
    ("sqrt(2)^(m*n)", "2^(m*n/2)"),
    ("(1/sqrt(d))^(m*n)", "d^(-m*n/2)"),
    ("d^(3*m*n/2)", "d^(m*n)*sqrt(d)^(m*n)"),
    ("sqrt(d)^(2*m*n)", "d^(m*n)"),
    ("sqrt(d)^(m*n)*sqrt(d)", "d^((m*n+1)/2)"),
    ("sqrt(2*d)^(m*n)", "2^(m*n/2)*d^(m*n/2)"),
    ("sqrt(d)^(m*n+n)", "d^(m*n/2)*sqrt(d)^n"),
    ("sqrt(d)^(m*(n+1))", "d^((m*n+m)/2)"),
    ("sqrt(d)^(n^2)*sqrt(d)^m", "d^(n^2/2)*d^(m/2)"),
    ("sqrt(d)^(m*n)/sqrt(d)^n", "d^((m*n-n)/2)"),
]
REALS = [("exp(I*pi*n)", "(-1)^n")]
UNREAD = [
    ("sqrt(d)^(m*n/2)", "d^(m*n/4)", "the proof is over the number d^(1/4)"),
    ("1/sqrt(d-1)", "1/sqrt(d-1)", "the theorem assumes 0 < d, d ≠ 1"),
    ("(d-1)^(n/2)", "sqrt(d-1)^n", "a divisor or a power of what may be zero"),
    ("sqrt((d-1)^2)", "d-1", "sqrt((d-1)^2) is of a form that is not covered"),
]
NAMES = {"dim": ["d", "e", "x_1", "k_0"], "count": ["n", "m"]}


def _head(*parts: str) -> str:
    """The ``dim`` and ``count`` lines of the names in ``parts``."""
    text = " ".join(parts)
    lines = []
    for word, names in NAMES.items():
        used = [x for x in names if x in text.replace("dim", "").replace("exp", "")]
        lines += [f"{word} {', '.join(used)}"] if used else []
    return "\n".join(lines)


def _scaled(a: str, b: str) -> tuple[str, str]:
    """Two wires in a row with the scalar ``a``, one wire with ``b``."""
    node = f"{_head('d', a)}\na = Z(1 -> 1, d)"
    return f"{node}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nscalar {a}", f"{node}\nscalar {b}"


def _cases() -> dict[str, tuple[str, str]]:
    cases = {}
    for a, b in SIZES:
        cases[f"size {a} against {b}"] = (
            f"{_head(a)}\na = Z(1 -> 1, {a})\nb = Z(1 -> 1, {a})\nwire a.out0 -- b.in0",
            f"{_head(a)}\na = Z(1 -> 1, {b})",
        )
    for dim, s in product(("dim d", "dim d = 2"), SCALARS):
        head = f"{dim}\ncount n\ng = Z(0 -> 1, d)"
        cases[f"{dim}, scalar {s}"] = (
            f"{head}\nh = Z(1 -> 1, d)\nwire g.out0 -- h.in0\nrepeat n: h.out0\nscalar {s}",
            f"{head}\nrepeat n: g.out0\nscalar {s}",
        )
    for c in COUNTS:
        cases[f"count {c}"] = (
            (
                f"{_head('d', c)}\na = Z(1 -> 1, d)\nb = Z(1 -> 1, d)\n"
                f"wire a.out0 -- b.in0\nrepeat {c}: a, b"
            ),
            f"{_head('d', c)}\nrepeat {c}: a = Z(1 -> 1, d)",
        )
    for p in PHASES:
        node = f"{_head('d', p)}\na = Z(1 -> 1, d) phase{{k: {p}}}"
        cases[f"phase {p}"] = (f"{node}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0", node)
    for p in ("n*k/d", "2*n*k^2/d", "n*(k^2+k)/d", "n^2*k^3/d"):
        node = f"dim d\ncount n\na = Z(1 -> 1, d) phase{{k: {p}}}"
        cases[f"phase {p} in n copies"] = (
            f"{node}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nrepeat n: a, b",
            f"{node}\nrepeat n: a",
        )
    for a, b in POWERS:
        node = "dim d\na = Z(1 -> 1, d)"
        cases[f"scalar {a} against {b}"] = (
            f"{node}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nscalar {a}",
            f"{node}\nscalar {b}",
        )
    for a, b in FIXED:
        node = "dim d = 3\na = Z(1 -> 1, d)"
        cases[f"fixed scalar {a} against {b}"] = (
            f"{node}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nscalar {a}",
            f"{node}\nscalar {b}",
        )
    cases["size 2^223 against 2^100*2^123"] = (
        "a = Z(1 -> 1, 2^223)\nb = Z(1 -> 1, 2^223)\nwire a.out0 -- b.in0",
        "a = Z(1 -> 1, 2^100*2^123)",
    )
    for a, b in (("sqrt(9/4)*5^(1/2)", "3/2*sqrt(5)"), ("sqrt(12/7)", "2*sqrt(3)/sqrt(7)")):
        cases[f"weight {a} against {b}"] = (
            f"dim d = 2\na = Z(1 -> 1, d) weight{{1: {a}}}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0",
            f"dim d = 2\na = Z(1 -> 1, d) weight{{1: {b}}}",
        )
    for q, (a, b) in product(
        HALVES, (("exp({}*pi*I)", "-exp({}*pi*I)"), ("(1-exp({}*pi*I))^2", "(1+exp({}*pi*I))^2"))
    ):
        node = "dim d = 3\na = Z(1 -> 1, d)\nscalar"
        up = str(Fraction(q) + 1)
        cases[f"{a.format(q)} by half a turn"] = (f"{node} {a.format(q)}", f"{node} {b.format(up)}")
    cases["phase of whole turns"] = (
        "dim d\na = Z(1 -> 1, d) phase{k: 1*k}\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0",
        "dim d\na = Z(1 -> 1, d)",
    )
    for q in TURNS:
        node = "dim d = 3\na = Z(1 -> 1, d)"
        more = "\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0"
        low = f"exp({Fraction(q) % 2}*pi*I)"
        cases[f"scalar exp({q}*pi*I)"] = (
            f"{node}{more}\nscalar 2*exp({q}*pi*I)",
            f"{node}\nscalar {low}*2",
        )
        cases[f"weight exp({q}*pi*I)"] = (
            f"{node} weight{{1: exp({q}*pi*I), 2: 1/3}}{more}",
            f"{node} weight{{1: {low}, 2: 1/3}}",
        )
        ground = "g = G(1 -> 0, d)\nwire {}.out0 -- g.in0"
        cases[f"discard exp({q}*pi*I)"] = (
            f"{node}{more}\n{ground.format('b')}\nscalar exp({q}*pi*I)",
            f"{node}\n{ground.format('a')}",
        )
    cases["split of a product in the other order"] = (
        (
            "dim d, e\nb = B(e, d)\ns = S(e, d)\nwire b.out0 -- s.in0\ninputs b.in0, b.in1\n"
            "outputs s.out0, s.out1"
        ),
        "dim d, e\na = Z(1 -> 1, e)\nc = Z(1 -> 1, d)\ninputs a.in0, c.in0\noutputs a.out0, c.out0",
    )
    for row in (*UNSCALED, *ROOTS, *PRODUCTS, *REALS, *UNREAD):
        one, two = str(row[0]), str(row[1])
        cases[f"{one} against {two}"] = _scaled(one, two)
    node = "dim d\ncount n\na = Z(1 -> 1, d) phase{k: "
    cases["phase k*(n-1)/d and k/d"] = (
        f"{node}k*(n-1)/d}}\nb = Z(1 -> 1, d) phase{{k: k/d}}\nwire a.out0 -- b.in0",
        f"{node}k*n/d}}",
    )
    return cases


CASES = _cases()


def _export(name: str, path: str) -> str:
    """The message of the export of a case, written to ``path``."""
    session = Session()
    left, right = CASES[name]
    session.names["lhs"], session.names["rhs"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs").ok
    out = run(session, f"certificate lean {path}")
    assert out.ok
    return "\n".join(str(b.text) for b in out.blocks if hasattr(b, "text"))


@pytest.mark.parametrize("name", CASES)
def test_an_open_size_is_read_or_refused_with_a_reason(name: str, tmp_path: Path) -> None:
    path = tmp_path / "x.lean"
    message = _export(name, str(path))
    source = path.read_text()
    assert ("theorem main_text" in source) == ("lean: main_text states" in message)
    assert ("theorem main_text" in source) != ("not read" in message)
    assert "opaque_" not in source.partition("def T0 : String")[2]


@pytest.mark.parametrize("pair", [*ROOTS, *PRODUCTS, *REALS, *((a, b) for a, b, _ in UNSCALED)])
def test_the_scalar_is_read(pair: tuple[str, str], tmp_path: Path) -> None:
    assert "lean: main_text states" in _export(" against ".join(pair), str(tmp_path / "x.lean"))


def test_a_sum_of_phases_over_a_count_is_read(tmp_path: Path) -> None:
    message = _export("phase k*(n-1)/d and k/d", str(tmp_path / "x.lean"))
    assert "lean: main_text states" in message


@pytest.mark.parametrize("a, b, least", UNSCALED)
def test_the_least_count_is_named(a: str, b: str, least: int, tmp_path: Path) -> None:
    path = tmp_path / "x.lean"
    assert f"every n >= {least}," in _export(f"{a} against {b}", str(path))
    stated = path.read_text().partition("theorem main_text")[2].partition(":=")[0]
    assert ("0 < u_n" in stated) == (least == 1)


@pytest.mark.parametrize("a, b, reason", UNREAD)
def test_the_scalar_is_refused(a: str, b: str, reason: str, tmp_path: Path) -> None:
    path = tmp_path / "x.lean"
    assert reason in _export(f"{a} against {b}", str(path))
    assert "theorem main_text" not in path.read_text()


def test_the_names_of_the_texts_are_kept_from_the_export() -> None:
    source = "def T0 : ℕ := 3\n\ntheorem a : T0 = 3 := rfl\n"
    assert _kept_names(source) == source.replace("T0", "T0_own")
    assert _kept_names("theorem a : T0 = 3 := rfl\n") == "theorem a : T0 = 3 := rfl\n"


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="needs the built Lean library",
)
def test_lean_accepts_the_export_of_every_open_size(tmp_path: Path) -> None:
    paths = {name: str(tmp_path / f"x{i}.lean") for i, name in enumerate(CASES)}
    for name, path in paths.items():
        _export(name, path)
    with ThreadPoolExecutor(2) as pool:
        results = pool.map(lambda p: lean_check(Path(p).read_text(), p), paths.values())
        assert not [name for name, (ok, _) in zip(paths, results, strict=True) if not ok]
