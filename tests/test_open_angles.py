"""Phases ``exp(2 pi i p(j))`` of an integer ``j`` through the scalar rewrites and `decide`."""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable
from pathlib import Path

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

import archytaszx
from archytaszx.algebra import branch
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal

J = sp.Symbol("j", integer=True, nonnegative=True)
N = sp.Symbol("n", integer=True, positive=True, multiplicity=True)
X = sp.Symbol("x", positive=True)

ODD = ["2*j + 1", "4*j + 1", "j*(j + 1) + 1", "2*j - 3", "6*j + 3"]
OTHER = ["j", "j + 1", "j**2", "j*(j + 1)", "3*j + 2"]

REWRITES: dict[str, Callable[[sp.Expr], sp.Expr]] = {
    "powsimp": branch.powsimp,
    "simplify": branch.simplify,
    "radsimp": branch.radsimp,
    "Scalar.simplify": lambda e: Scalar(e).simplify().to_sympy(),
}

RAW_CALLS = {
    # dimensions and multiplicities
    "algebra/dimension.py": 1,
    "diagram/bangbox.py": 1,
    "diagram/validate.py": 1,
    "semantics/contract_symbolic.py": 1,
    "semantics/induction.py": 2,
    "semantics/lean_adder.py": 1,
    "semantics/lean_chain.py": 1,
    "semantics/lean_chainfam.py": 1,
    "semantics/lean_net.py": 2,
    "semantics/lean_pairs.py": 1,
    "semantics/lean_range_bridge.py": 1,
    # exponents, without the ``exp``
    "semantics/lean_text_scalar.py": 2,
    # numbers without a free symbol, in lean_hub.py a positive one to a power
    "semantics/defined.py": 1,
    "semantics/lean_hub.py": 1,
    "semantics/lean_meet.py": 1,
    "semantics/lean_refute.py": 1,
}
"""The direct calls of ``sympy.powsimp``, ``simplify`` and ``powdenest`` by file."""


def _at(expr: sp.Expr, value: int) -> complex:
    return complex(sp.N(expr.subs({X: sp.Rational(3, 2), J: value, N: value})))


@pytest.mark.parametrize("name", list(REWRITES))
@pytest.mark.parametrize("symbol", [J, N], ids=["index", "count"])
@pytest.mark.parametrize("text", ODD + OTHER)
def test_a_rewrite_keeps_the_angle(text: str, symbol: sp.Symbol, name: str) -> None:
    for order in (3, 7):
        turns = sp.sympify(text, {"j": symbol}) / order
        root, half = sp.exp(2 * sp.pi * sp.I * turns), sp.exp(sp.pi * sp.I * turns)
        for expr in (
            root * X,
            half / sp.sqrt(X),
            root * half * X,
            sp.factor_terms(root) * X + 1,
            root / (2 + half),
            (root + 1) ** 2 / X,
        ):
            found = REWRITES[name](expr)
            for value in (1, 2, 3):
                assert abs(_at(found, value) - _at(expr, value)) < 1e-9, (expr, found)


@pytest.mark.parametrize("name", list(REWRITES))
def test_a_rewrite_keeps_a_sum_over_the_index(name: str) -> None:
    expr = X * sp.Sum(sp.exp(2 * sp.pi * sp.I * (2 * J + 1) / 7), (J, 0, 4))
    found = REWRITES[name](expr)
    assert abs(_at(found.doit(), 1) - _at(expr.doit(), 1)) < 1e-9
    assert J not in found.free_symbols


CHAIN = """
count n
a = Z(1 -> 1, literal {d}) phase{{1: {turns}}}
repeat n as V index j: a
chain V: a.out0 -> a.in0
inputs a.in0
outputs a.out0
"""


def _chain(d: int, turns: str) -> Diagram:
    found = parse_dsl(CHAIN.format(d=d, turns=turns))
    assert isinstance(found, Diagram)
    return found


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(
    ("each", "whole"),
    [
        ("(2*j+1)/7", "n/7"),
        ("(4*j+1)/5", "(2*n-1)/5"),
        ("(j*(j+1)+1)/7", "(n^2+2)/21"),
        ("j*(j+1)/7", "(n^2-1)/21"),
        ("(2*j+1)/8", "n/8"),
    ],
)
def test_a_chain_of_phases_in_the_index_is_one_phase(d: int, each: str, whole: str) -> None:
    result = decide_equal(_chain(d, each), _chain(d, whole))
    assert result.verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(
    ("each", "whole"),
    [("(2*j+1)/7", "1/7"), ("(4*j+1)/5", "1/5"), ("(j*(j+1)+1)/7", "1/7"), ("(2*j+1)/7", "2*n/7")],
)
def test_a_false_pair_is_refused(d: int, each: str, whole: str) -> None:
    left, right = _chain(d, each), _chain(d, whole)
    with pytest.raises(kernel.KernelError):
        kernel.contraction(left, right)
    assert decide_equal(left, right).verdict is EqualityVerdict.UNEQUAL


def _falling(factors: int, order: int) -> str:
    product = "*".join(["2*j", *(f"(j-{i})" for i in range(1, factors))])
    return f"({product}+1)/{order}"


@pytest.mark.parametrize(("factors", "order", "first"), [(4, 32, 5), (6, 128, 7)])
def test_a_pair_that_first_differs_at_a_large_count_is_not_equal(
    factors: int, order: int, first: int
) -> None:
    open_dim = "\ndim d" + CHAIN.replace("literal {d}", "d")
    left, right = (
        parse_dsl(open_dim.format(turns=turns))
        for turns in (_falling(factors, order), f"1/{order}")
    )
    assert isinstance(left, Diagram) and isinstance(right, Diagram)
    total = sum(sp.sympify(_falling(factors, order)).subs("j", at) for at in range(first))
    assert (total - sp.Rational(1, order) * first) % 1 != 0
    with pytest.raises(kernel.KernelError):
        kernel.contraction(left, right)
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL


@pytest.mark.parametrize("command", ["induct", "prove", "decide"])
@pytest.mark.parametrize(
    ("each", "whole", "clause"),
    [
        ("(2*j+1)/7", "1/7", " for n >= 9"),
        ("(2*j+1)/7", "1/7", " for n >= 40"),
        (_falling(4, 32), "1/32", ""),
        (_falling(4, 32), "1/32", " for n >= 4"),
        (_falling(6, 128), "1/128", ""),
        (_falling(6, 128), "1/128", " for n >= 2"),
    ],
)
def test_a_false_pair_is_not_proved_for_a_range_of_counts(
    command: str, each: str, whole: str, clause: str
) -> None:
    session = Session()
    session.names["l"], session.names["r"] = _chain(3, each), _chain(3, whole)
    assert run(session, "load @l").ok
    outcome = run(session, f"{command} against @r{clause}")
    said = " ".join(b.text for b in outcome.blocks if isinstance(b, Text))
    assert said.startswith(f"{command}: ")
    assert not re.match(r"\w+: (equal|proved)", said), said
    if command == "decide":
        assert said.startswith("decide: unequal"), said


def test_the_direct_sympy_calls_are_the_listed_ones() -> None:
    root = Path(archytaszx.__file__).parent
    call = re.compile(r"\b(?:sp|sympy)\.(?:powsimp|simplify|powdenest)\b(?!`)")
    found = Counter[str]()
    for path in sorted(root.rglob("*.py")):
        name = path.relative_to(root).as_posix()
        if name != "algebra/branch.py":
            found[name] += len(call.findall(path.read_text(encoding="utf-8")))
    assert {k: v for k, v in found.items() if v} == RAW_CALLS
