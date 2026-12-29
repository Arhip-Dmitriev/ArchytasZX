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

"""The residue check behind an EQUAL: repeated wrong rules, drawn values and records."""

import os
import subprocess
import sys
from fractions import Fraction

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.algebra import pathsum
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, run
from archytaszx.semantics import decide as decide_module
from archytaszx.semantics import decision_check, kernel, pathsum_diagram
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.decision_check import _choices, theorem_checks
from archytaszx.semantics.restrict import parse_restriction, validate
from tests.test_aligned_peel import UP
from tests.test_aligned_peel import _chain as _row
from tests.test_commands import ok, texts
from tests.test_discard_sizes import PHASE, _chain, _traced, _wires
from tests.test_discard_sizes import _pair as _mixed_pair
from tests.test_pathsum_exact import _fourier, _merged, _qubit


def _withdrawn(left: Diagram, right: Diagram) -> None:
    """The pair is EQUAL without the check and UNKNOWN with it, both residues printed."""
    assert decide_equal(left, right, value_check=False).claims_equal
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.UNKNOWN
    assert decision.proof is None and decision.checks[-1].status == "mismatch"
    a, b = decision.checks[-1].points[-1][1].residues[-1]
    assert a != b and f"residues {a} and {b}" in decision.reason


def test_equal_monomials_kept_twice(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pathsum_diagram, "f2_sum", frozenset)
    _withdrawn(_merged([1, 2, 2, 1], 16), _qubit([1, 2], 16))


def test_a_third_read_as_a_dyadic(monkeypatch: pytest.MonkeyPatch) -> None:
    def largest(terms: list[tuple[object, Fraction]]) -> int:
        den = max(c.denominator for _m, c in terms)
        return 0 if den & (den - 1) else den

    monkeypatch.setattr(pathsum, "_dyadic_denominator", largest)
    monkeypatch.setattr(pathsum, "_carried_vars", lambda ps: ps.amp_vars())
    _withdrawn(_fourier(Fraction(1, 3)), _fourier(Fraction(1, 4)))


def test_a_phase_lost_without_a_discard(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(decide_module, "_settle_sizes", lambda decision, *_: decision)
    _withdrawn(*_mixed_pair(_traced(), _wires(PHASE)))


def test_an_equal_pair_is_recorded() -> None:
    left = _merged([1, 2, 2, 1], 16)
    decision = decide_equal(left, _qubit([1, 1], 16))
    assert decision.verdict is EqualityVerdict.EQUAL
    pair = decision.checks[0]
    assert pair.what == "pair" and pair.status == "pass"
    ((_, found),) = pair.points
    assert found.bound is not None and found.bound < 1e-20 and len(found.primes) == 2
    again = decide_equal(left, _qubit([1, 1], 16))
    assert again.checks == decision.checks
    other = decide_equal(left, _qubit([1, 1], 16), check_seed=5)
    assert other.checks[0].points[0][1].seed == 5
    assert not decide_equal(left, _qubit([1, 1], 16), value_check=False).checks


def test_the_kernel_rejects_a_wrong_leaf(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pathsum_diagram, "f2_sum", frozenset)
    wrong = kernel.path_sum(_merged([1, 2, 2, 1]), _qubit([1, 2]))
    assert theorem_checks(wrong)[0].status == "mismatch"
    with pytest.raises(kernel.KernelError, match="residues"):
        kernel.check(wrong)
    with decision_check.suspended():
        assert kernel.check(wrong) is wrong


@pytest.mark.parametrize(
    ("facts", "values"),
    [
        ({"integer": True}, [0, 1, 2]),
        ({"integer": True, "positive": True}, [1, 2, 3]),
        ({"odd": True, "positive": True}, [1, 3, 5]),
        ({"even": True, "nonzero": True}, [2, 4, 6]),
        ({"prime": True}, [2, 3, 5]),
    ],
)
def test_integer_symbols_stay_in_their_assumptions(
    facts: dict[str, bool], values: list[int]
) -> None:
    k = sp.Symbol("k", **facts)
    left = _qubit([1, 1])
    left.set_scalar(Scalar(sp.exp(2 * sp.pi * sp.I * k / 3)))
    choices, _ = _choices(left, left, (), {})
    assert choices["k"][:3] == values
    assert decision_check._check_pair("pair", left, left, (), 10**6)[0].status == "pass"


@pytest.mark.parametrize(
    "facts", [{"rational": True}, {"imaginary": True}, {"negative": True, "integer": True}]
)
def test_other_assumptions_are_not_run(facts: dict[str, bool]) -> None:
    left = _qubit([1, 1])
    left.set_scalar(Scalar(sp.Symbol("x", **facts)))
    found, used = decision_check._check_pair("pair", left, left, (), 10**6)
    assert (found.status, used) == ("not run", 0)


def test_counts_stay_in_a_restriction() -> None:
    left, right = _mixed_pair(_chain(), _wires())
    for text, allowed in (("n >= 3", {3, 4, 5}), ("n = 2*m + 1", {1, 3, 5}), ("n = 2", {2})):
        clauses = validate(parse_restriction(text), left, right).clauses
        choices, _ = _choices(left, right, clauses, {})
        assert set(choices["n"][:3]) == allowed


def test_the_work_does_not_depend_on_the_hash_seed() -> None:
    code = (
        "from tests.test_pathsum_exact import _merged, _qubit\n"
        "from archytaszx.semantics.decide import decide_equal\n"
        "d = decide_equal(_merged([1, 2, 2, 1], 6), _qubit([1, 1], 6))\n"
        "print([c.text() for c in d.checks], [c.work for x in d.checks for _, c in x.points])"
    )
    runs = [
        subprocess.run(
            [sys.executable, "-c", code],
            env={**os.environ, "PYTHONHASHSEED": seed, "PYTHONPATH": os.pathsep.join(sys.path)},
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        for seed in ("1", "2")
    ]
    assert runs[0] == runs[1] and "passed" in runs[0]


def test_a_claim_names_its_integer_symbols() -> None:
    left = _qubit([1, 1])
    k = sp.Symbol("k", integer=True, nonnegative=True)
    left.set_scalar(Scalar(sp.exp(2 * sp.pi * sp.I * k / 3)))
    assert kernel.contraction(left, left).statement() == "for every integer k >= 0"
    assert kernel.contraction(_qubit([1, 1]), _qubit([1, 1])).statement() == ""


@pytest.mark.parametrize(
    ("dim", "said"),
    [
        (2, ""),
        (4099, "value check only at n = 0, not at larger counts (a node with "),
        (1000003, "no value check (a node with more than "),
    ],
)
def test_an_equal_says_when_no_value_was_compared(dim: int, said: str) -> None:
    left, right = _row("chain", UP, dim, False), _row("one", UP, dim, False)
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL
    end = "): the answer rests on the kernel proof alone"
    assert said in decision.reason and decision.reason.endswith(end) == bool(said)
    session = Session()
    session.names |= {"l": left, "r": right}
    ok(session, "load @l")
    ok(session, "decide against @r")
    verified = texts(ok(session, "certificate verify"))[-1]
    assert verified.startswith("verify: verified: ") and said in verified
    assert verified.endswith(end) == bool(said)


def test_a_certificate_with_unequal_sides_is_not_verified(monkeypatch: pytest.MonkeyPatch) -> None:
    session = Session()
    session.names |= {"l": _merged([1, 2, 2, 1], 16), "r": _qubit([1, 1], 16)}
    ok(session, "load @l")
    ok(session, "decide against @r")
    ok(session, "certificate emit")
    assert isinstance(session.certificate, kernel.Theorem)
    monkeypatch.setattr(pathsum_diagram, "f2_sum", frozenset)
    session.certificate = kernel.path_sum(_merged([1, 2, 2, 1]), _qubit([1, 2]))
    outcome = run(session, "certificate verify")
    assert not outcome.ok and "value check" in texts(outcome)[-1]
