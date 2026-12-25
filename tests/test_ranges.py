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

"""Index terms, the condition solver, and the exactly-one-partner check on families of ports."""

from __future__ import annotations

import itertools
import random

import pytest

from archytaszx.diagram.links import (
    LinkError,
    Misfit,
    Range,
    Wires,
    copies,
    fits,
    partners,
    smallest_misfit,
    tuple_at,
)
from archytaszx.diagram.ranges import (
    STEP_LIMIT,
    Cond,
    RangeError,
    Term,
    Undecided,
    at_most,
    both,
    either,
    holds,
    num,
    satisfiable,
    show,
    show_cond,
    var,
)
from archytaszx.repl.rangetext import RangeTextError, read_cond, read_range, read_term

_COUNTS = ("n", "m", "b")


def _range(text: str) -> Range:
    return read_range(text, Range(), _COUNTS)


def _wires(rng: str, *ends: tuple[str, list[str]], kind: str = "link") -> Wires[str]:
    own = _range(rng) if rng else Range()
    scope = dict(zip(own.names, own.vars, strict=True))
    built = tuple((p, tuple(read_term(t, scope, _COUNTS) for t in terms)) for p, terms in ends)
    assert kind in ("link", "inputs", "outputs")
    return Wires("link" if kind == "link" else "inputs", own, built, rng)


_LEAST = both(*(at_most(num(0), var(c)) for c in _COUNTS), at_most(num(1), var("b")))


def _fits(ports: dict[str, Range], wires: list[Wires[str]]) -> Misfit[str] | None:
    """The answer for all counts, compared with counting partners at small ones."""
    found = fits(ports, wires, _LEAST)
    small = smallest_misfit(ports, wires, _COUNTS, _LEAST, total=5)
    assert (found is None) == (small is None), (found, small)
    return found


@pytest.mark.parametrize(
    "text",
    ["j+1<n", "2*j<=n", "j%2=1", "(j+n)//3<m", "j<n and (j=0 or j=n-1)", "w[j]=0", "w[j:=1][0]=1",
     "rev(w)[j]=(w++1)[n]", "0++w=w++0", "not j=0", "tail(w)[0]<=init(w)[j]"],
)  # fmt: skip
def test_condition_text_reads_back(text: str) -> None:
    rng = _range("j<n, w in 2^n")
    scope = dict(zip(rng.names, rng.vars, strict=True))
    if text == "0++w=w++0":
        with pytest.raises(Undecided):
            read_cond(text, scope, _COUNTS)
        return
    cond = read_cond(text, scope, _COUNTS)
    assert read_cond(show_cond(cond), scope, _COUNTS) == cond


def test_solver_agrees_with_enumeration() -> None:
    rng = random.Random(7)
    names = ("x", "y", "z")
    for _ in range(300):
        conds = [at_most(num(0), var(v)) for v in names] + [at_most(var(v), num(4)) for v in names]
        for _ in range(rng.randint(1, 4)):
            term = num(rng.randint(-5, 5))
            for v in names:
                term = term + var(v) * rng.randint(-4, 4)
            conds.append(Cond(rng.choice(("le", "eq")), term=term))
        if rng.random() < 0.5:
            conds.append(either(*(conds.pop() for _ in range(2))))
        want = any(
            all(holds(c, dict(zip(names, p, strict=True))) for c in conds)
            for p in itertools.product(range(5), repeat=3)
        )
        assert satisfiable(*conds) == want


@pytest.mark.parametrize(
    ("text", "want"),
    [
        ("j<n, w in 2^n when w[j]=2", False),
        ("j<n, w in 2^n when w[j]=1", True),
        ("j<n, w in 2^n when w[j:=1][j]=0", False),
        ("j<n, w in 2^n when rev(w)[j]!=w[n-1-j]", False),
        ("j<n, w in 2^n when rev(w)[j]!=w[j]", True),
        ("j<n, w in 2^n when (w++1)[n]=0", False),
        ("j<n, w in 2^n when (1++w)[j+1]!=w[j]", False),
        ("j<n, w in 2^n when tail(w)[j]!=w[j+1]", False),
        ("w in 2^n when w[n]!=0", False),
        ("j<n when 2*j=2*n-1", False),
        ("j<n when j%3=2 and j//3=4", True),
        ("j<n when j%3=2 and 3*(j//3)=j", False),
    ],
)
def test_words_and_quotients(text: str, want: bool) -> None:
    assert satisfiable(_range(text).guard) == want


def test_step_limit_gives_no_answer() -> None:
    token = STEP_LIMIT.set(20)
    try:
        with pytest.raises(Undecided, match="not shown"):
            satisfiable(_range("j<k<n, w in 2^n when w[j]=1 and w[k]=0 and rev(w)[j]=1").guard)
    finally:
        STEP_LIMIT.reset(token)


@pytest.mark.parametrize("text", ["j", "j<k", "j*j<n", "j<n, j in 2^n", "n<m", "k in 2^n^n"])
def test_refused_ranges(text: str) -> None:
    with pytest.raises((RangeTextError, RangeError)):
        rng = _range(text)
        assert not rng.vars, "a range without an index"
        raise RangeTextError("no index")


def test_copies_in_order() -> None:
    def at(text: str, **counts: int) -> list[object]:
        rng = _range(text)
        return [tuple_at(rng.vars, p) for p in copies(rng, counts)]

    assert at("j<k<n", n=3) == [(0, 1), (0, 2), (1, 2)]
    assert at("1<=j<=n when j%2=1", n=4) == [(1,), (3,)]
    assert at("l<n, w in b^l", n=2, b=2) == [(0, ()), (1, (0,)), (1, (1,))]
    assert at("m<=j<n", n=1, m=3) == []
    assert at("w in 2^(n-1)", n=0) == []


def test_chain_needs_its_empty_case() -> None:
    v = _range("j<n")
    ports = {"h": Range(), "t": Range(), "in": v, "out": v}
    wires = [
        _wires("j<n when j+1<n", ("out", ["j"]), ("in", ["j+1"])),
        _wires("", ("h", []), ("in", ["0"])),
    ]
    head = Wires("link", Range((), read_cond("n>=1", {}, _COUNTS)), wires[1].ends)
    last = _wires("", ("out", ["n-1"]), ("t", []))
    last = Wires("link", head.range, last.ends)
    empty = Wires("link", Range((), read_cond("n=0", {}, _COUNTS)), (("h", ()), ("t", ())))
    assert _fits(ports, [wires[0], head, last, empty]) is None
    missing = _fits(ports, [wires[0], head, last])
    assert missing is not None and (missing.port, missing.what) == ("h", "no partner")
    small = smallest_misfit(ports, [wires[0], head, last], ("n",))
    assert small == ("h", (), "no partner", {"n": 0})
    outside = _fits(ports, [wires[0], wires[1], last, empty])
    assert outside is not None


@pytest.mark.parametrize(
    ("ends", "good"),
    [
        (["n-1-j"], True), (["n-j"], False), (["j"], True), (["0"], None), (["j//2"], None),
    ],
)  # fmt: skip
def test_mirror(ends: list[str], good: bool | None) -> None:
    ports = {"u": _range("j<n"), "v": _range("j<n")}
    wires = [_wires("j<n", ("u", ["j"]), ("v", ends))]
    if good is None:
        with pytest.raises(LinkError, match="no inverse"):
            fits(ports, wires, _LEAST)
    else:
        assert (_fits(ports, wires) is None) == good


@pytest.mark.parametrize(
    ("ends", "good"),
    [
        (["rev(r)", "x"], True),
        (["rev(r)[0:=x]", "rev(r)[0]"], True),
        (["r[0:=x]", "r[0]"], True),
        (["tail(r++x)", "r[0]"], True),
        (["init(x++r)", "r[n-1]"], True),
        (["init(x++r)", "x"], None),
        (["r[0:=x]", "r[1]"], None),
        (["r[0:=x]", "1-r[0]"], True),
        (["r", "0"], None),
    ],
)
def test_word_maps(ends: list[str], good: bool | None) -> None:
    """Maps of ``(r, x)`` with a digit moved; None where the digit read has no inverse."""
    ports = {"u": _range("r in 2^n, x<2 when n>=1"), "v": _range("r in 2^n, x<2 when n>=1")}
    wires = [_wires("r in 2^n, x<2 when n>=1", ("u", ["r", "x"]), ("v", ends))]
    try:
        assert (_fits(ports, wires) is None) == good
    except LinkError:
        assert good is None


def test_partner_counts_at_numbers() -> None:
    ports = {"u": _range("j<n")}
    wires = [_wires("j<n when j%2=0", ("u", ["j"]), kind="inputs")]
    assert partners(ports, wires, {"n": 1}, 100) is None
    assert partners(ports, wires, {"n": 2}, 100) == ("u", (1,), "no partner")
    with pytest.raises(RangeError, match="more than"):
        partners(ports, wires, {"n": 200}, 100)


def test_shown_terms() -> None:
    rng = _range("j<n, w in b^n")
    scope: dict[str, Term] = dict(zip(rng.names, rng.vars, strict=True))
    for text in ("n-1-j", "2*(j%3)+1", "w[j:=0]++1", "rev(1++w)", "w[w[j]+1]", "-j+3"):
        term = read_term(text, scope, _COUNTS)
        assert read_term(show(term), scope, _COUNTS) == term
