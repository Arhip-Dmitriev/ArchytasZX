"""Pairs with different boundary inputs, outputs or dimensions, and nearly equal pairs, in the
kernel, the exporters, induction and the session."""

import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult
from archytaszx.diagram.generators import Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.repl.commands import Session, Text, run
from archytaszx.semantics import (
    boundary,
    kernel,
    lean_adder,
    lean_chain,
    lean_chainfam,
    lean_chainnode,
    lean_copyphase,
    lean_linked,
    lean_meet,
    lean_merge,
    lean_pairs,
    lean_pathsum,
    lean_qdigits,
    lean_regroup,
    lean_split,
    lean_sym,
    lean_values,
)
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.induction import (
    InductionGrammarError,
    Verdict,
    prove_by_induction,
)

SHAPES = [((1, 1), (0, 2)), ((0, 2), (1, 1))]
PAIRS = [(d, a, b) for d in (2, 3) for a, b in SHAPES]


def _spider(
    d: Dim | int, shape: tuple[int, int], turns: tuple[int, int] = (0, 1), boxed: bool = False
) -> Diagram:
    """A Z spider of ``shape`` with phase ``turns`` at index 1, beside ``n`` state-effect pairs
    when ``boxed``."""
    dim = d if isinstance(d, Dim) else Dim.concrete(d)
    out = Diagram()
    phase = PhaseVector(dim, {1: Phase.turns(Scalar.rational(*turns).to_sympy())})
    node = out.add_node(Z_SPIDER, [dim] * shape[0], [dim] * shape[1], phase)
    out.set_boundary_inputs([PortRef(node, Direction.INPUT, i) for i in range(shape[0])])
    out.set_boundary_outputs([PortRef(node, Direction.OUTPUT, i) for i in range(shape[1])])
    if boxed:
        state = out.add_node(Z_SPIDER, [], [dim])
        effect = out.add_node(Z_SPIDER, [dim], [])
        out.add_wire(PortRef(state, Direction.OUTPUT, 0), PortRef(effect, Direction.INPUT, 0))
        out.add_bang_box(Mult("n"), node_scope=frozenset({state, effect}))
    return out


def _scaled(diagram: Diagram, scalar: Scalar) -> Diagram:
    out = diagram.copy()
    out.set_scalar(scalar)
    return out


def _session(left: Diagram, right: Diagram) -> Session:
    session = Session()
    session.names.update(l=left, r=right)
    assert run(session, "load @l").ok
    return session


def _said(session: Session, line: str) -> tuple[bool, str]:
    out = run(session, line)
    return out.ok, "\n".join(b.text for b in out.blocks if isinstance(b, Text))


@pytest.mark.parametrize(("d", "a", "b"), PAIRS)
@pytest.mark.parametrize("name", ["iso", "algebraic", "contraction", "path_sum", "symbolic"])
def test_rules_refuse(name: str, d: int, a: tuple[int, int], b: tuple[int, int]) -> None:
    for boxed in (False, True):
        x, y = _spider(d, a, boxed=boxed), _spider(d, b, boxed=boxed)
        with pytest.raises(kernel.KernelError):
            getattr(kernel, name)(x, y)


@pytest.mark.parametrize(("d", "a", "b"), PAIRS)
def test_theorems_refuse(d: int, a: tuple[int, int], b: tuple[int, int]) -> None:
    """Theorem, Symbolic, trans and _onto."""
    x, y = _spider(d, a), _spider(d, b)
    with pytest.raises(kernel.KernelError, match="different boundaries"):
        kernel.Theorem(kernel._TOKEN, x, y, kernel.Inference("contraction"))
    with pytest.raises(kernel.KernelError, match="different boundaries"):
        kernel.Symbolic(x, y, "")
    with pytest.raises(kernel.KernelError):
        kernel.trans(kernel.refl(x), kernel.refl(y))
    with pytest.raises(kernel.KernelError):
        kernel._onto(kernel.refl(x), x, y)


@pytest.mark.parametrize(("d", "a", "b"), PAIRS)
def test_exporters_refuse(d: int, a: tuple[int, int], b: tuple[int, int]) -> None:
    raising = [
        lean_sym.export_symbolic,
        lean_pathsum.export_pair,
        lean_pathsum.export_proof,
        lean_pathsum.export_qudit_proof,
        lean_pathsum.export_net,
        lean_pathsum.export_qudit_net,
        lean_pathsum.export_mixed_net,
        lean_qdigits.export_qudit_digits_net,
        lean_values.export_values,
        lean_chainfam.export_chain_family,
        lean_pairs.export_pair_family,
        lean_chain.export_ends,
        lean_copyphase.export_copy_phase,
        lean_meet.export_meeting,
    ]
    x, y = _spider(d, a), _spider(d, b)
    for export in raising:
        with pytest.raises(Exception, match="different boundaries"):
            export(x, y)  # type: ignore[operator]
    assert lean_adder.export_family(x, y, ("n",)) is None
    assert lean_sym.export_linear(x, y, "main", None, 0) is None
    for silent in (
        lean_chainnode.export_chain_node,
        lean_linked.export_peel,
        lean_linked.export_slide,
        lean_merge.export_merge,
        lean_regroup.export_regroup,
        lean_split.export_split,
    ):
        assert silent(x, y) is None


def test_mismatch() -> None:
    d, m = Dim("d"), Dim("m")
    assert boundary.mismatch(_spider(d, (1, 1)), _spider(d, (1, 1))) is None
    assert boundary.mismatch(_spider(d, (1, 1)), _spider(m, (1, 1))) is not None
    assert boundary.mismatch(_spider(d, (1, 1)), _spider(m, (1, 1)), True) is None
    assert boundary.mismatch(_spider(2, (1, 1)), _spider(3, (1, 1)), True) is not None


@pytest.mark.parametrize(("d", "a", "b"), PAIRS)
def test_induct_refuses_other_boundaries(d: int, a: tuple[int, int], b: tuple[int, int]) -> None:
    """The function, the command, and the certificate after it."""
    x, y = _spider(d, a, boxed=True), _spider(d, b, boxed=True)
    result = prove_by_induction(x, y)
    assert result.verdict is Verdict.REFUTED and "different boundaries" in result.reason
    for command in ("induct", "prove", "decide"):
        session = _session(x, y)
        assert not _said(session, f"{command} against @r")[0]
        for action in ("kernel", "lean", "emit", "verify"):
            ok, text = _said(session, f"certificate {action}")
            assert not ok and " built no " in text


@pytest.mark.parametrize(("d", "a", "b"), PAIRS)
def test_induct_names_where_the_counts_differ(
    d: int, a: tuple[int, int], b: tuple[int, int]
) -> None:
    """The first size at which the output counts of one tensor shape differ."""
    x, y = _spider(d, a, boxed=True), _spider(d, b, boxed=True)
    assert prove_by_induction(x, y).counterexample == 0
    ok, text = _said(_session(x, y), "induct against @r")
    assert not ok and "not reported refuted" not in text
    assert f"counterexample: n = 0: output count mismatch: {a[1]} vs {b[1]}" in text


@pytest.mark.parametrize(
    ("left", "right", "says"),
    [
        ("{n}", "{n+1}", "n = 0 with d = 2: shape mismatch: (2, 2) vs (2, 2, 2)"),
        ("{n+1}", "{2^n}", "n = 2 with d = 2: shape mismatch: "),
    ],
)
def test_induct_names_the_first_size_that_differs(left: str, right: str, says: str) -> None:
    """Counts that differ at every size, and counts that agree at 0 and 1."""
    session = Session()
    for name, power in (("l", left), ("r", right)):
        assert run(session, f"sum_{{k=0}}^{{d-1}} |k>^{power} |k, k>").ok
        assert run(session, f"name {name}").ok
    assert run(session, "load @l").ok
    ok, text = _said(session, "induct d=2 against @r")
    assert not ok and text.startswith("induct: refuted")
    assert f"counterexample: {says}" in text


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize("change", ["1e-12 turns", "1e-10 turns", "scalar"])
def test_nearly_equal(d: int, change: str) -> None:
    """decide, induction and the command on differences below the numeric tolerance."""
    for boxed in (False, True):
        x = _spider(d, (1, 1), boxed=boxed)
        if change == "scalar":
            y = _scaled(x, Scalar.rational(10**12 + 1, 10**12))
        else:
            y = _spider(d, (1, 1), (1, 10 ** int(change[3:5])), boxed)
        assert decide_equal(x, y, prove_equal=False).claims_unequal
    for left, right in ((x, y), (y, x)):
        result = prove_by_induction(left, right)
        assert result.verdict is Verdict.REFUTED and "does not hold" in result.reason
        session = _session(left, right)
        assert not _said(session, "induct against @r")[0]
        ok, text = _said(session, "certificate kernel")
        assert not (ok and "theorem" in text)


def test_a_proved_base_is_the_decision() -> None:
    x, y = _spider(2, (1, 1), boxed=True), _spider(2, (1, 1), (1, 3), True)
    base = _spider(2, (1, 1)), _spider(2, (1, 1), (1, 3))
    unequal = decide_equal(*base, prove_equal=False)
    assert unequal.verdict is not EqualityVerdict.EQUAL
    with pytest.raises(InductionGrammarError, match="not equal"):
        prove_by_induction(x, y, base=0, proved_base=(*base, unequal))
    same = decide_equal(base[0], base[0], prove_equal=False)
    with pytest.raises(InductionGrammarError, match="another pair"):
        prove_by_induction(x, y, base=0, proved_base=(base[0], base[0], same))
    with pytest.raises(InductionGrammarError, match="proved base"):
        prove_by_induction(x, x, base=0, formal=True)


def test_certificate_after_a_check() -> None:
    x = _spider(2, (1, 1), boxed=True)
    session = _session(x, x.copy())
    assert _said(session, "check against @r")[0]
    ok, text = _said(session, "certificate kernel")
    assert not ok and "built no certificate" in text
    assert _said(session, "certificate emit derivation")[0]
