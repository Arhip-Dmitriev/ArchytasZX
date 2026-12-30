"""No step divides by a scalar that can be 0."""

import numpy as np
import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Session, format_outcome, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.rewrite.match_template import _inverse
from archytaszx.rewrite.rule import RewriteDomainError
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal, decide_general
from archytaszx.semantics.defined import can_vanish
from archytaszx.semantics.induction import (
    InductionDomainError,
    StepDischarge,
    Verdict,
    find_cut_region,
    prove_by_induction,
    replace_region,
    scalar_ratio,
)
from archytaszx.semantics.prove import (
    InductionSide,
    ProofStatus,
    induction_base,
    induction_hypothesis,
    induction_successor,
    prove,
)
from tests.kernel_steps import value

BOX = """
count n
p = X(1 -> 1, literal 2) phase{1: 1/5}
repeat n as A: p
inputs p.in0
outputs p.out0
scalar SC
"""

CHAIN = """
count n
h = X(1 -> 1, literal 2) phase{1: 1/3}
p = X(1 -> 1, literal 2) phase{1: 1/5}
wire h.out0 -- p.in0
repeat n as A: p
chain A: p.out0 -> p.in0
inputs h.in0
outputs p.out0
scalar SC
"""

FALSE = [("n", "2*n"), ("n", "-n"), ("n*(n-1)", "2*n*(n-1)")]
TRUE = [("2^n", "2*2^(n-1)"), ("n+1", "1+n")]


def _pair(text: str, left: str, right: str) -> tuple[Diagram, Diagram]:
    return parse_dsl(text.replace("SC", left)), parse_dsl(text.replace("SC", right))


def _indented(text: str) -> str:
    return "\n".join("    " + line for line in text.strip().split("\n")) + "\n"


def _induct(text: str, left: str, right: str) -> str:
    session = Session()
    run(session, "@rhs =\n" + _indented(text.replace("SC", right)))
    run(session, "load\n" + _indented(text.replace("SC", left)))
    return " ".join(format_outcome(run(session, "induct against @rhs")).split())


@pytest.mark.parametrize("text", [BOX, CHAIN])
@pytest.mark.parametrize(("left", "right"), FALSE)
def test_a_factor_that_is_0_at_0_is_not_cancelled(text: str, left: str, right: str) -> None:
    a, b = _pair(text, left, right)
    assert any(not np.allclose(value(a, {"n": n}), value(b, {"n": n})) for n in (1, 2))
    found = prove_by_induction(a, b, index="n")
    assert found.verdict is Verdict.REFUTED
    said = _induct(text, left, right)
    assert "refuted" in said and "proved" not in said
    unsampled = decide_general(a, b, samples=[], value_check=False)
    assert unsampled.verdict is not EqualityVerdict.EQUAL
    assert decide_equal(a, b).verdict is EqualityVerdict.UNEQUAL
    assert prove(a, b).status is not ProofStatus.PROVED
    assert prove(a, b, refute=False).status is not ProofStatus.PROVED


@pytest.mark.parametrize("text", [BOX, CHAIN])
@pytest.mark.parametrize(("left", "right"), TRUE)
def test_a_factor_that_is_never_0_is_cancelled(text: str, left: str, right: str) -> None:
    a, b = _pair(text, left, right)
    assert all(np.allclose(value(a, {"n": n}), value(b, {"n": n})) for n in (0, 1, 2))
    assert prove_by_induction(a, b, index="n").proved
    assert decide_general(a, b, samples=[], value_check=False).verdict is EqualityVerdict.EQUAL


def test_the_reason_names_a_hypothesis_scalar_that_can_be_0() -> None:
    a, b = _pair(CHAIN, "n", "2*n")
    ladder = [StepDischarge.CHAIN_WINDOW]
    found = prove_by_induction(a, b, index="n", ladder=ladder)
    assert found.verdict is Verdict.INCONCLUSIVE and "can be 0" in found.reason


def test_the_kernel_replaces_no_region_under_a_scalar_that_can_be_0() -> None:
    a, b = _pair(BOX, "n", "2*n")
    hypothesis, other = (induction_hypothesis(d, "n", "k") for d in (a, b))
    peeled = induction_successor(a, "n", "k")
    assert peeled is not None
    region = frozenset(next(iter(peeled.bang_boxes.values())).node_scope)
    with pytest.raises(InductionDomainError, match="can be 0"):
        replace_region(peeled, region, hypothesis, other)
    base = kernel.contraction(induction_base(a, "n"), induction_base(b, "n"))
    side, expose = InductionSide.START, kernel.refl(peeled)
    with pytest.raises(kernel.KernelError, match="can be 0"):
        kernel.induction(a, b, "n", "k", base, side, expose, region, expose)


def test_congr_refuses_a_left_side_that_can_be_0() -> None:
    a, _ = _pair(BOX, "n", "n")
    cut = find_cut_region(a, frozenset(a.nodes), a)
    assert cut is not None
    with pytest.raises(kernel.KernelError, match="can be 0"):
        kernel.congr(kernel.refl(a), a, cut)
    b, _ = _pair(BOX, "2^n", "n")
    cut = find_cut_region(b, frozenset(b.nodes), b)
    assert cut is not None
    assert kernel.congr(kernel.refl(b), b, cut).lhs is b


@pytest.mark.parametrize("text", ["n", "n-3", "s*n", "2^n-2", "d-2", "1+exp(I*pi*t)", "n*(n-1)"])
def test_a_scalar_with_a_zero_divides_nothing(text: str) -> None:
    scalar = _scalar(text)
    assert can_vanish(scalar)
    with pytest.raises(InductionDomainError, match="can be 0"):
        scalar_ratio(Scalar.one(), scalar)


@pytest.mark.parametrize("text", ["2^n", "n+1", "d", "d^(-1/2)", "3", "2^n+1"])
def test_a_scalar_without_a_zero_divides(text: str) -> None:
    scalar = _scalar(text)
    assert not can_vanish(scalar)
    assert scalar_ratio(scalar, scalar) == Scalar.one()


ROOT = "(exp(2*pi*I/3)+1)*(1-1/(n+1))"


@pytest.mark.parametrize(
    "text",
    [
        "0^n",
        "3*0^n",
        "2^n-0^n",
        ROOT,
        "(exp(2*pi*I/3)+1)*(d-2)/d",
        "(1+exp(pi*I/4))*(1-1/(n+1))",
        "(exp(2*pi*I/5)+2)*(1-1/(n+1))",
    ],
)
def test_a_zero_under_a_constant_factor_is_seen(text: str) -> None:
    assert can_vanish(_scalar(text))


def test_a_zero_under_a_root_of_unity_divides_no_region() -> None:
    a, b = _pair(BOX, "n", "2*n")
    scalar = _scalar(ROOT)
    a.set_scalar(scalar)
    b.set_scalar(scalar * _scalar("2"))
    with pytest.raises(InductionDomainError, match="can be 0"):
        replace_region(a, frozenset(a.nodes), a, b)
    cut = find_cut_region(a, frozenset(a.nodes), a)
    assert cut is not None
    with pytest.raises(kernel.KernelError, match="can be 0"):
        kernel.congr(kernel.refl(a), a, cut)


def test_a_rule_scalar_with_a_zero_has_no_converse() -> None:
    with pytest.raises(RewriteDomainError, match="can be 0"):
        _inverse(_scalar("n"))
    assert _inverse(_scalar("2^n")) * _scalar("2^n") == Scalar.one()


def _scalar(text: str) -> Scalar:

    names = {
        "n": sp.Symbol("n", integer=True, nonnegative=True),
        "d": sp.Symbol("d", integer=True, positive=True),
        "s": sp.Symbol("s", real=True),
        "t": sp.Symbol("t", real=True),
    }
    return Scalar(sp.sympify(text.replace("^", "**"), locals=names))
