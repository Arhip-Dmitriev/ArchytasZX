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

"""Mixed families at the sizes where neither side has a discard."""

import pytest
import sympy as sp  # type: ignore[import-untyped]

from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.mixed import is_pure
from archytaszx.repl.commands import Session, Text, format_outcome, run
from archytaszx.semantics import kernel
from archytaszx.semantics.check import compare
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.discard_sizes import _zeros, discard_free, size_restrictions
from archytaszx.semantics.prove import ProofStatus, prove
from archytaszx.semantics.restrict import parse_restriction, subst_pair, validate

PHASE = "exp(2*pi*I/7)"


def _chain(copies: str = "n", scalar: str = "1") -> str:
    """A pair of wires with ``copies`` measurements in a chain on the second."""
    return (
        "    dim d\n    count n\n    e = Z(0 -> 2, d)\n"
        "    m = Z(1 -> 2, d)\n    g = G(1 -> 0, d)\n    wire e.out1 -- m.in0, m.out1 -- g.in0\n"
        f"    repeat {copies} as C: m, g\n    chain C: m.out0 -> m.in0\n"
        f"    outputs e.out0, m.out0\n    scalar {scalar}\n"
    )


def _traced(scalar: str = "d^(-n/2)") -> str:
    """A pair of wires beside ``n`` discarded maximally mixed states."""
    return (
        "    dim d\n    count n\n    e = Z(0 -> 2, d)\n    s = Z(0 -> 1, d)\n"
        "    g = G(1 -> 0, d)\n    wire s.out0 -- g.in0\n    repeat n: s, g\n"
        f"    outputs e.out0, e.out1\n    scalar {scalar}\n"
    )


def _wires(scalar: str = "1") -> str:
    """A pair of wires."""
    return (
        "    dim d\n    count n\n    e = Z(0 -> 2, d)\n"
        f"    outputs e.out0, e.out1\n    scalar {scalar}\n"
    )


def _session(left: str, right: str) -> Session:
    """A session with ``left`` loaded and ``right`` as ``@rhs``."""
    session = Session()
    for text in (f"@rhs =\n{right}", f"load\n{left}"):
        assert run(session, text).ok
    return session


def _pair(left: str, right: str) -> tuple[Diagram, Diagram]:
    """The diagrams of ``left`` and ``right``."""
    session = _session(left, right)
    assert session.current is not None
    return session.current, session.names["rhs"]


def _said(session: Session, line: str) -> tuple[bool, str]:
    """The outcome of ``line`` and its text."""
    out = run(session, line)
    return out.ok, "\n".join(b.text for b in out.blocks if isinstance(b, Text))


@pytest.mark.parametrize(
    ("text", "sizes"),
    [("n", {("n", 0)}), ("n + 1", None), ("n - 2", {("n", 2)}), ("2*n - 3", None)],
)
def test_the_zeros_of_a_multiplicity(text: str, sizes: set[tuple[str, int]] | None) -> None:
    expr = sp.sympify(text)
    assert _zeros(expr) == (frozenset() if sizes is None else frozenset({frozenset(sizes)}))


def test_a_product_and_a_sum_of_multiplicities() -> None:
    m, n = sp.symbols("m n")
    assert _zeros(m * n) == frozenset({frozenset({("m", 0)}), frozenset({("n", 0)})})
    assert _zeros(m + n) == frozenset({frozenset({("m", 0), ("n", 0)})})
    assert _zeros(m - n) is None


def test_the_sizes_of_a_family() -> None:
    left, right = _pair(_chain(), _chain())
    assert discard_free(left, right) == frozenset({frozenset({("n", 0)})})
    assert discard_free(*_pair(_chain("n + 1"), _chain("n + 1"))) == frozenset()
    assert discard_free(*_pair(_traced(), _wires())) == frozenset({frozenset({("n", 0)})})
    for text, count in (("n >= 1", 0), ("n = 2", 0), ("n = 0", 1), ("n = 2*k", 1), ("d = 3", 1)):
        restriction = validate(parse_restriction(text), left, right)
        found = size_restrictions(left, right, restriction)
        assert found is not None and len(found) == count, text


@pytest.mark.parametrize("d", [2, 3])
def test_a_global_phase_at_the_size_without_a_discard(d: int) -> None:
    left, right = _pair(_chain(), _chain(scalar=PHASE))
    at = f"d = {d}, n = 0"
    pair = subst_pair(left, right, validate(parse_restriction(at), left, right))
    assert is_pure(pair[0]) and is_pure(pair[1])
    assert decide_equal(*pair).verdict is EqualityVerdict.UNEQUAL
    assert decide_equal(left, right, restrict=at).verdict is EqualityVerdict.UNEQUAL
    assert not compare(left, right, {"d": d, "n": 0}).matched
    assert compare(left, right, {"d": d, "n": 1}).matched
    assert decide_equal(left, right, restrict=at, mixed=True).verdict is EqualityVerdict.EQUAL
    assert prove(left, right, restrict=at).status is ProofStatus.REFUTED


def test_a_global_phase_over_every_size() -> None:
    left, right = _pair(_chain(), _chain(scalar=PHASE))
    decided = decide_equal(left, right)
    assert decided.verdict is EqualityVerdict.UNEQUAL
    assert decided.counterexample is not None and decided.counterexample["n"] == 0
    outcome = prove(left, right)
    assert outcome.status is ProofStatus.REFUTED
    for text in ("n >= 1", "n = 1", "d = 2, n = 2"):
        assert decide_equal(left, right, restrict=text).verdict is EqualityVerdict.EQUAL


@pytest.mark.parametrize(("left", "right"), [(_chain(), _chain()), (_traced(), _wires())])
def test_an_equal_family_at_every_size(left: str, right: str) -> None:
    a, b = _pair(left, right)
    decided = decide_equal(a, b)
    assert decided.verdict is EqualityVerdict.EQUAL
    assert [size.text() for size, _one in decided.sizes] == ["n = 0"]
    assert isinstance(decided.proof, kernel.SizesProof)
    at = decide_equal(a, b, restrict="d = 2, n = 0")
    assert at.verdict is EqualityVerdict.EQUAL and at.doubled is None
    direct = subst_pair(a, b, validate(parse_restriction("d = 2, n = 0"), a, b))
    assert decide_equal(*direct).verdict is EqualityVerdict.EQUAL


def test_a_discard_on_one_side_is_a_channel_comparison() -> None:
    a, b = _pair(_traced(), _wires(PHASE))
    assert decide_equal(a, b, restrict="d = 2, n = 1").verdict is EqualityVerdict.EQUAL
    assert decide_equal(a, b, restrict="d = 2, n = 0").verdict is EqualityVerdict.UNEQUAL


def test_a_theorem_about_channels_has_no_instance_without_a_discard() -> None:
    left, right = _pair(_chain(), _chain(scalar=PHASE))
    theorem = kernel.contraction(left, right)
    clause = validate(parse_restriction("n = 0"), left, right).clauses[0]
    with pytest.raises(kernel.KernelError, match="neither side has a discard"):
        kernel.subst(theorem, clause)
    clause = validate(parse_restriction("n = 1"), left, right).clauses[0]
    assert kernel.subst(theorem, clause)


def test_a_sizes_proof_names_every_size() -> None:
    left, right = _pair(_chain(), _chain())
    proof = decide_equal(left, right).proof
    assert isinstance(proof, kernel.SizesProof)
    assert "namespace ArchytasZX.Export.Size0" in kernel.sizes_symbolic(proof).source
    with pytest.raises(kernel.KernelError, match="not those without a discard"):
        kernel.sizes_symbolic(kernel.SizesProof(proof.channels, (), left, right))


def test_the_export_says_what_it_is_about() -> None:
    session = _session(_chain(), _chain())
    ok, _text = _said(session, "decide against @rhs")
    assert ok
    ok, text = _said(session, "certificate lean")
    assert ok and kernel.CHANNELS_NOTE in text and "at n = 0, where neither side" in text
    ok, _text = _said(session, "decide against @rhs for d = 2, n = 1")
    ok, text = _said(session, "certificate lean")
    assert ok and kernel.CHANNELS_NOTE in text and "Size0" not in text
    ok, _text = _said(session, "decide against @rhs for d = 2, n = 0")
    ok, text = _said(session, "certificate lean")
    assert ok and kernel.CHANNELS_NOTE not in text


def test_the_commands_refuse_the_phase_at_the_size_without_a_discard() -> None:
    session = _session(_chain(), _chain(scalar=PHASE))
    ok, text = _said(session, "decide against @rhs for d = 2, n = 0")
    assert not ok and "decide: unequal" in text
    ok, text = _said(session, "certificate lean")
    assert ok and kernel.CHANNELS_REFUTED not in text
    ok, text = _said(session, "induct d=2 against @rhs")
    assert not ok and "at n = 0, without a discard" in text
    ok, text = _said(session, "prove against @rhs")
    assert not ok


@pytest.mark.parametrize(
    "sides", [(_chain(), _chain("n", PHASE)), (_traced("d^(-n/2)*" + PHASE), _wires())]
)
def test_a_clause_without_the_size_zero_keeps_the_proof(sides: tuple[str, str]) -> None:
    session = _session(*sides)
    for clause in ("n >= 1", "n >= 2", "n = 2, d = 2", "d >= 3, n >= 1"):
        said = format_outcome(run(session, f"prove against @rhs for {clause}"))
        assert said.startswith("prove: proved"), said
    assert "holds for every n for the doubled diagrams" in format_outcome(
        run(session, "decide against @rhs for n >= 2")
    )
    for clause in ("n >= 0", "n != 1"):
        said = format_outcome(run(session, f"prove against @rhs for {clause}"))
        assert said.startswith("prove: refuted"), said
        assert "n = 0" in said, said
