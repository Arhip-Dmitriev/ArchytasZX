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

"""Families with the same copies under other names, and identity spiders between links."""

from __future__ import annotations

import itertools
from collections.abc import Sequence
from dataclasses import replace
from typing import TypeAlias

import pytest

from archytaszx.diagram import family_moves
from archytaszx.diagram.family_match import Piece, find_match
from archytaszx.diagram.graph import Diagram
from archytaszx.diagram.ranges import Lin, both, negated, num, var
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import family_proof, kernel
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.family_proof import general_proof
from archytaszx.semantics.lean_range_steps import export_general

GATES = ("Z(1 -> 1) phase{k: a*k/d}", "X(1 -> 1) phase{k: b*k/d}")


def run(blocks: Sequence[tuple[str, Sequence[str]]], counts: str = "n, m") -> str:
    """A wire through ``count`` copies of the gates of each block, an identity spider between
    two blocks."""
    out = [f"count {counts}", "s0 = Z(1 -> 1)"]
    for b, (count, gates) in enumerate(blocks):
        names = [f"g{b}_{i}" for i in range(len(gates))]
        out += [f"{x} = {g}" for x, g in zip(names, gates, strict=True)]
        out += [f"s{b + 1} = Z(1 -> 1)", f"repeat j<{count} as B{b}: {', '.join(names)}"]
        out += [f"link {x}.out0[j] -> {y}.in0[j]" for x, y in itertools.pairwise(names)]
        first, last = names[0], names[-1]
        out += [
            f"link {last}.out0[j] -> {first}.in0[j+1] when j+1<{count}",
            f"link s{b}.out0 -> {first}.in0[0] when {count}>=1",
            f"link {last}.out0[{count}-1] -> s{b + 1}.in0 when {count}>=1",
            f"link s{b}.out0 -> s{b + 1}.in0 when {count}=0",
        ]
    return "\n".join([*out, "inputs s0.in0", f"outputs s{len(blocks)}.out0"])


OTHER = (GATES[0], GATES[1].replace("b*k", "2*b*k"))

Blocks: TypeAlias = Sequence[tuple[str, tuple[str, ...]]]

EQUATIONS: dict[str, tuple[Blocks, Blocks, str]] = {
    "U^n U^m = U^(n+m)": ([("n", GATES), ("m", GATES)], [("n+m", GATES)], "n, m"),
    "U^n U^m = U^m U^n": ([("n", GATES), ("m", GATES)], [("m", GATES), ("n", GATES)], "n, m"),
    "U^n U^n = U^(2n)": ([("n", GATES), ("n", GATES)], [("2*n", GATES)], "n"),
    "U^n U^(n+1) = U^(2n+1)": ([("n", GATES), ("n+1", GATES)], [("2*n+1", GATES)], "n"),
    "halves": ([("n//2", GATES), ("n-n//2", GATES)], [("n", GATES)], "n"),
    "(UUU)^n = U^(3n)": ([("n", GATES * 3)], [("3*n", GATES)], "n"),
}


@pytest.mark.parametrize("name", EQUATIONS)
def test_proved_by_a_match_and_not_when_altered(name: str) -> None:
    left, right, counts = EQUATIONS[name]
    a, b = parse_dsl(run(left, counts)), parse_dsl(run(right, counts))
    proof = general_proof(a, b, ("match",))
    assert proof is not None
    assert general_proof(b, a, ("match",)) is not None
    text = export_general(proof)
    assert "GFam.Map" in text and "import ArchytasZX.RangeMatch" in text
    count, gates = left[-1]
    for changed in (
        [*left[:-1], (count, (*gates[:-1], OTHER[1]))],
        [*left[:-1], (f"{count}+1", gates)],
        [*left[:-1], (count, (*gates[:-2], gates[-1], gates[-2]))],
    ):
        assert general_proof(parse_dsl(run(changed, counts)), b, ("match",)) is None


def test_decide_uses_a_match_unless_switched_off(monkeypatch: pytest.MonkeyPatch) -> None:
    left, right, counts = EQUATIONS["halves"]
    a, b = parse_dsl(run(left, counts)), parse_dsl(run(right, counts))
    assert family_proof.MATCHING
    assert decide_equal(a, b).verdict is EqualityVerdict.EQUAL
    wrong = parse_dsl(run([*left[:-1], (left[-1][0], OTHER)], counts))
    assert decide_equal(wrong, b).verdict is EqualityVerdict.UNEQUAL
    monkeypatch.setattr(family_proof, "MATCHING", False)
    assert decide_equal(a, b).verdict is EqualityVerdict.UNKNOWN


def _pair() -> tuple[Diagram, Diagram, list[Piece], list[Piece]]:
    """Two blocks and one block, the identity spider between the two out, and their match."""
    a, b = parse_dsl(run([("n", GATES), ("m", GATES)])), parse_dsl(run([("n+m", GATES)]))
    x, y = kernel.bare(a, b, (3,), ())
    x, y = family_moves.tidy(x), family_moves.tidy(family_moves.aligned(x, y))
    found = find_match(x, y)
    assert found is not None
    kernel.renamed_copies(x, y, *found)
    return x, y, *found


def test_the_kernel_refuses_altered_pieces() -> None:
    x, y, there, back = _pair()
    one = next(i for i, p in enumerate(there) if p.terms)
    piece = there[one]
    term = piece.terms[0]
    assert isinstance(term, Lin)

    def changed(**new: object) -> list[Piece]:
        return [replace(p, **new) if i == one else p for i, p in enumerate(there)]  # type: ignore[arg-type]

    others = [q.target for q in there if q.target != piece.target]
    for bad in (
        [p for i, p in enumerate(there) if i != one],
        changed(terms=(term + 1,)),
        changed(terms=(num(0),)),
        changed(cond=both(piece.cond, negated(piece.cond))),
        changed(target=others[0], terms=()),
        changed(target=99),
        changed(source=99),
        changed(terms=(var("z"),)),
        [*there, replace(piece, terms=(term + 1,))],
    ):
        with pytest.raises(kernel.KernelError):
            kernel.renamed_copies(x, y, bad, back)
        with pytest.raises(kernel.KernelError):
            kernel.renamed_copies(y, x, back, bad)
    with pytest.raises(kernel.KernelError):
        kernel.renamed_copies(x, y, there, back[1:])


CHAIN = """count n
v = Z(1 -> 1) phase{k: PHASE}
repeat j<n as V: v
link v.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[0] when n>=1
outputs v.out0[n-1] when n>=1"""


def test_a_phase_reads_its_own_index() -> None:
    a = CHAIN.replace("PHASE", "j*k/d")
    later = a.replace("j<n as", "1<=j<=n as").replace("[0]", "[1]").replace("[n-1]", "[n]")
    later = later.replace("j+1<n", "1<=j and j<n")
    for other, equal in (
        (later.replace("j*k/d", "(j-1)*k/d"), True),
        (later, False),
        (a.replace("j*k/d", "i*k/d"), False),
        (a.replace("j<n", "i<n").replace("[j", "[i").replace("when j", "when i"), False),
    ):
        found = general_proof(parse_dsl(a), parse_dsl(other), ("match",))
        assert (found is not None) is equal


ROW = """count n
v = Z(1 -> 1) phase{k: a*k/d}; w = X(1 -> 1) phase{k: b*k/d}
repeat 3*n<=j<3*n+2 as V: v,w
link v.out0[j] -> w.in0[j]
link w.out0[j] -> v.in0[j+1] when j+1<3*n+2
inputs v.in0[3*n]
outputs w.out0[3*n+1]"""
WRITTEN = """v = Z(1 -> 1) phase{k: a*k/d}; w = X(1 -> 1) phase{k: b*k/d}
x = Z(1 -> 1) phase{k: a*k/d}; y = X(1 -> 1) phase{k: b*k/d}
wire v.out0 -- w.in0, w.out0 -- x.in0, x.out0 -- y.in0
inputs v.in0
outputs y.out0"""


def test_a_box_against_its_copies_written_out() -> None:
    a, b = parse_dsl(ROW), parse_dsl(WRITTEN)
    assert b.family is None
    for x, y in ((a, b), (b, a)):
        assert general_proof(x, y, ("match",)) is not None
        assert general_proof(x, y, ("copies", "induction")) is None
    for old, new in (("3*n+2", "3*n+3"), ("a*k/d", "2*a*k/d"), ("a*k/d", "(j-3*n)*k/d")):
        other = parse_dsl(
            ROW.replace(old, new).replace("[3*n+1]", "[3*n+2]" if "3*n+" in new else "[3*n+1]")
        )
        assert general_proof(other, b, ("match",)) is None
    with pytest.raises(kernel.KernelError, match="one side with general boxes"):
        kernel.as_families(b, b)
    with pytest.raises(kernel.KernelError, match="one side with general boxes"):
        kernel.as_families(a, a)
