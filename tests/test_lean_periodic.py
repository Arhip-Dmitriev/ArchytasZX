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

"""The periodic Lean export: a chain side as a famNet family, the other side fixed."""

from __future__ import annotations

import os
import re

import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_meet import export_meeting
from archytaszx.semantics.lean_periodic import export_periodic

S_CHAIN = """count n
a = Z(0 -> 1, literal 2)
repeat n as V: x = Z(1 -> 1, literal 2) phase{1: 1/4}
b = X(1 -> 0, literal 2) phase{1: 1/2}
wire a.out0 -- x.in0, x.out0 -- b.in0
chain V: x.out0 -> x.in0"""
"""<1| S^n |+> by a chain of n S spiders."""

PHASED = """count n
a = Z(0 -> 1, literal 2)
b = X(1 -> 0, literal 2) phase{1: 1/2}
wire a.out0 -- b.in0
scalar I^n"""
"""i^n <1|+>."""

FLIPS = """count n
a = X(0 -> 1, literal 2)
repeat n as V: x = X(1 -> 1, literal 2) phase{1: 1/2}
b = X(1 -> 0, literal 2)
wire a.out0 -- x.in0, x.out0 -- b.in0
chain V: x.out0 -> x.in0"""
"""<0| X^n |0> by a chain of n X(pi) spiders."""

PARITY = """count n
a = X(0 -> 1, literal 2)
b = X(1 -> 0, literal 2)
wire a.out0 -- b.in0
scalar (1 + (-1)^n)/2"""
"""<0|0> times the parity of n."""


def _walk(first: int, flip: str) -> str:
    """The gates ``g{first}`` on of one step (R U) of the walk of (X + Z)/2 on two wires, wired in
    a row but for its entries and ends."""
    a = first
    gates = f"g{a} = {_F}, g{a + 1} = {_NOT}, g{a + 2} = {_COPY}, g{a + 3} = {_SUM}, "
    gates += f"g{a + 4} = {_NOT}, g{a + 5} = {_COPY}, g{a + 6} = {_MATCH}, g{a + 7} = {_F}, "
    return gates + f"g{a + 8} = {_F}, g{a + 9} = Z(1 -> 1, literal 2) phase{{1: {flip}}}"


def _wired(first: int) -> str:
    a = first
    rows = [(0, 0, 1, 0), (1, 0, 2, 0), (2, 1, 3, 1), (2, 0, 4, 0), (4, 0, 5, 0), (3, 0, 6, 0)]
    rows += [(5, 1, 7, 0), (7, 0, 6, 1), (5, 0, 8, 0), (8, 0, 9, 0)]
    return ", ".join(f"g{a + x}.out{i} -- g{a + y}.in{j}" for x, i, y, j in rows)


def _join(first: int) -> str:
    return f"g{first + 9}.out0 -- g{first + 10}.in0, g{first + 6}.out0 -- g{first + 13}.in0"


_F, _NOT = "F(literal 2)", "X(1 -> 1, literal 2) phase{1: 1/2}"
_COPY, _SUM, _MATCH = "Z(1 -> 2, literal 2)", "X(2 -> 1, literal 2)", "Z(2 -> 1, literal 2)"


def _chebyshev(flip: str = "1/2") -> str:
    """The Chebyshev block encoding: ``2 n + 1`` steps of the walk, the ancilla prepared and
    selected at zero."""
    return "\n".join(
        [
            "count n",
            "a = X(0 -> 1, literal 2)",
            f"repeat n as V: {_walk(0, flip)}, {_walk(10, flip)}",
            _walk(20, flip).replace(", g", "\ng"),
            "b = X(1 -> 0, literal 2)",
            f"wire {', '.join(map(_wired, (0, 10, 20)))}, {_join(0)}, {_join(10)}",
            "wire a.out0 -- g0.in0, g29.out0 -- b.in0",
            "chain V: g19.out0 -> g0.in0, g16.out0 -> g3.in0",
            "inputs g3.in0",
            "outputs g26.out0",
            "scalar 4^n",
        ]
    )


def _cosine(eighths: int) -> str:
    """The Hadamard gate times ``cos(2 pi (n/4 + eighths/8))``."""
    turn = f"(n/4 + {eighths}/8)"
    return (
        "count n\nf = F(literal 2)\ninputs f.in0\noutputs f.out0\n"
        f"scalar (exp(2*pi*I*{turn}) + exp(-2*pi*I*{turn}))/2"
    )


def _shifts(phase: str, scalar: str) -> tuple[str, str]:
    """``<0| X^n |0>`` over three levels, and ``scalar`` times ``<0|0>``."""
    ends = "count n\na = X(0 -> 1, literal 3)\nb = X(1 -> 0, literal 3)\n"
    wires = "wire a.out0 -- x.in0, x.out0 -- b.in0\nchain V: x.out0 -> x.in0"
    return (
        f"{ends}repeat n as V: x = X(1 -> 1, literal 3) phase{{{phase}}}\n{wires}",
        f"{ends}wire a.out0 -- b.in0\nscalar {scalar}",
    )


THIRDS = "(1 + exp(2*pi*I*n/3) + exp(4*pi*I*n/3))/3"

PERIODIC = {
    "s_chain": (S_CHAIN, PHASED),
    "flips": (PARITY, FLIPS),
    "chebyshev": (_chebyshev(), _cosine(1)),
    "shifts": _shifts("1: 1/3, 2: 2/3", THIRDS),
}
"""Chains equal to a side without boxes only through a period above one."""

ALTERED = {
    "s_chain": (S_CHAIN, PHASED.replace("I^n", "(-I)^n")),
    "flips": (PARITY.replace("1 + ", "1 - "), FLIPS),
    "chebyshev": (_chebyshev(), _cosine(3)),
    "chebyshev_walk": (_chebyshev("1/4"), _cosine(1)),
    "shifts": _shifts("1: 1/3, 2: 1/3", THIRDS),
    "shifts_scalar": _shifts("1: 1/3, 2: 2/3", "(1 + 2*exp(2*pi*I*n/3))/3"),
}


def _theorem(left: str, right: str) -> K.Theorem:
    decision = decide_equal(parse_dsl(left), parse_dsl(right), max_samples=0)
    proof = decision.induction_proof
    assert proof is not None and proof.inference.kind == "periodic", decision.reason
    return proof


def test_the_s_chain_export_states_the_family_at_every_index() -> None:
    """S^4 is the identity: period 4, the instances at 2 and 3 linked."""
    source = export_periodic(_theorem(S_CHAIN, PHASED), name="s_chain", checks=(2, 3))
    assert "theorem main : ∀ k, Equal E (perS sT A 4 k) (famNet W u tl cp hd bd k)" in source
    assert "theorem h0 : Equal E 1 (blkNet W u cp hd 4) c (headNet u hd)" in source
    assert "namespace At3" in source


def test_a_pair_zero_at_one_index_is_exported() -> None:
    """The flips pair at n = 1: the chain side reaches a constraint 1 = 0, the other side has
    scalar zero."""
    source = export_periodic(_theorem(FLIPS, PARITY), name="flips", checks=(2, 3))
    assert "theorem baseEq : Equal E (1) NL ((0 : ℂ)) NR := by" in source
    assert "set_option maxHeartbeats 0 in\nrun_chain runL 4 stepsL" in source
    assert "PSem.val_of_zeroOK 4 _ runL _" in source


def test_a_theorem_of_another_kind_is_refused() -> None:
    wire = parse_dsl("a = Z(1 -> 1, literal 2)\ninputs a.in0\noutputs a.out0")
    with pytest.raises(PathSumUnsupported):
        export_periodic(K.refl(wire))


def _export(name: str) -> str:
    return K.lean(_theorem(*PERIODIC[name]))


@pytest.mark.parametrize("name", PERIODIC)
def test_the_kernel_export_is_over_the_diagrams_without_axioms(name: str) -> None:
    source = _export(name)
    assert "\naxiom " not in source and "sorry" not in source
    assert "period_diagrams" in source and K.diagram_level(source)
    assert "(sA n) (LA.expandOpen cA n)" in source


def test_the_shell_calls_every_step_proved() -> None:
    session = Session()
    session.names["l"], session.names["r"] = map(parse_dsl, PERIODIC["shifts"])
    for line in ("load @l", "decide against @r"):
        assert run(session, line).ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    assert "lean: tensor-network semantics, every step proved" in texts
    assert any(x.endswith("the theorem is over the boxed diagram at every count") for x in texts)


@pytest.mark.parametrize("name", ALTERED)
def test_an_altered_pair_is_not_equal_and_not_exported(name: str) -> None:
    left, right = map(parse_dsl, ALTERED[name])
    assert decide_equal(left, right, max_samples=0).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(PathSumUnsupported):
        export_meeting(left, right)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_s_chain_family(tmp_path: object) -> None:
    source = export_periodic(_theorem(S_CHAIN, PHASED), name="s_chain", checks=(2, 3))
    ok, output = L.check(source, f"{tmp_path}/s_chain.lean")
    assert ok, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_proves_the_flips_family(tmp_path: object) -> None:
    source = export_periodic(_theorem(FLIPS, PARITY), name="flips", checks=(2, 3))
    ok, output = L.check(source, f"{tmp_path}/flips.lean")
    assert ok, output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", PERIODIC)
def test_lean_proves_the_kernel_export(name: str, tmp_path: object) -> None:
    source = _export(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(source, f"{tmp_path}/{name}.lean")
    assert ok and "sorry" not in output, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_rejects_an_altered_kernel_export(tmp_path: object) -> None:
    """The count of the chain, a phase of its box, the sign of the scalar."""
    source = _export("shifts")
    at = source.index("def LA : Diagram")
    head, tail = source[:at], source[at:]
    phase = re.search(r"⟨\d+, \.X, 0, ([1-9]), \[0\], \[0\]⟩", tail)
    assert phase is not None
    altered = [
        tail.replace("LA.expandOpen cA n", "LA.expandOpen cA (n + 1)"),
        tail.replace(phase[0], phase[0].replace(f", {phase[1]}, [", ", 0, [")),
        tail.replace("def sG (n : ℕ) : ℂ := ", "def sG (n : ℕ) : ℂ := -"),
    ]
    for i, bad in enumerate(altered):
        assert bad != tail
        ok, _ = L.check(head + bad, f"{tmp_path}/altered{i}.lean")
        assert not ok
