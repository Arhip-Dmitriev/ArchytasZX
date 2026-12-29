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

"""Chains whose copies cancel where they meet, and ``k n`` copies as ``n`` blocks of ``k``: the
verdicts of decide, altered inputs, and the Lean exports."""

from __future__ import annotations

import itertools
import os
import re

import pytest

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.decide import Decision, EqualityVerdict, decide_equal
from archytaszx.semantics.lean_meet import WIRE_NODES
from archytaszx.semantics.lean_net import check, lean_project

QUBIT = "literal 2"


def _chain(gates: list[str], count: str, box: str, index: str = "") -> tuple[str, str, str]:
    names = [f"{box.lower()}{i}" for i in range(len(gates))]
    nodes = ", ".join(f"{a} = {g}" for a, g in zip(names, gates, strict=True))
    wires = ", ".join(f"{a}.out0 -- {b}.in0" for a, b in itertools.pairwise(names))
    text = f"repeat {count} as {box}{index}: {nodes}\n"
    text += f"wire {wires}\n" if wires else ""
    text += f"chain {box}: {names[-1]}.out0 -> {names[0]}.in0\n"
    return text, f"{names[0]}.in0", f"{names[-1]}.out0"


def _row(*parts: tuple[str, str, str], scalar: str = "") -> str:
    wires = ", ".join(f"{a[2]} -- {b[1]}" for a, b in itertools.pairwise(parts))
    return (
        "count n\n"
        + (f"scalar {scalar}\n" if scalar else "")
        + "".join(p[0] for p in parts)
        + (f"wire {wires}\n" if wires else "")
        + f"inputs {parts[0][1]}\noutputs {parts[-1][2]}"
    )


def _z(phase: str, dim: str = QUBIT) -> str:
    return f"Z(1 -> 1, {dim}) phase{{1: {phase}}}"


def _x(phase: str, dim: str = QUBIT) -> str:
    return f"X(1 -> 1, {dim}) phase{{1: {phase}}}"


def _one(gate: str) -> tuple[str, str, str]:
    return f"m = {gate}\n", "m.in0", "m.out0"


def _identity(dim: str = QUBIT) -> str:
    return _row(_one(f"Z(1 -> 1, {dim})"))


def _inverse(p: str, q: str, back: str, dim: str = QUBIT) -> str:
    """``(Z(p) X(q))^n`` then ``(X(-q) Z(back))^n``."""
    first = _chain([_z(p, dim), _x(q, dim)], "n", "A")
    return _row(first, _chain([_x(f"-{q}", dim), _z(back, dim)], "n", "B"))


T = [_z("1/8"), _x("1/8")]
BY_J = " index j"

MEET = {
    "fixed": (_inverse("1/8", "1/8", "-1/8"), _identity()),
    "symbolic": (_inverse("s", "t", "-s"), _identity()),
    "every_d": (_inverse("s", "t", "-s", "d"), _identity("d")),
    "scalar": (
        _row(_chain([_x("1/2")], "n", "A"), _one(_z("1/2")), _chain([_x("1/2")], "n", "B")),
        _row(_one(_z("1/2")), scalar="(-1)^n"),
    ),
    "one_chain": (_row(_chain([_x("1/2")], "2*n + 1", "A")), _row(_one(_x("1/2")))),
}

REGROUP = {
    "blocks": (_row(_chain(T, "2*n", "A")), _row(_chain(T * 2, "n", "A"))),
    "split": (_row(_chain(T * 2, "n", "A")), _row(_chain(T, "2*n", "A"))),
    "both": (_row(_chain(T * 2, "3*n", "A")), _row(_chain(T * 3, "2*n", "A"))),
}


def _by_copy(second: str) -> tuple[str, str]:
    """``2 n`` copies reading ``j`` against ``n`` blocks reading ``2 j`` and ``second``."""
    blocks = [_z("2*j/8"), _x("2*j/8"), _z(f"({second})/8"), _x("(2*j + 1)/8")]
    left = _row(_chain([_z("j/8"), _x("j/8")], "2*n", "A", BY_J))
    return left, _row(_chain(blocks, "n", "A", BY_J))


def _mirror(back: str) -> tuple[str, str]:
    """Copy ``j`` of the first chain meets the copy of the second reading ``back``."""
    first = _chain([_z("j/8"), _x("j/8")], "n", "A", BY_J)
    second = _chain([_x(f"-({back})/8"), _z(f"-({back})/8")], "n", "B", BY_J)
    return _row(first, second), _identity()


def _plain(count: str, phases: list[str], index: str = "") -> str:
    names = [f"z{i}" for i in range(len(phases))]
    nodes = ", ".join(f"{a} = {_z(p)}" for a, p in zip(names, phases, strict=True))
    return (
        f"count n\nrepeat {count} as A{index}: {nodes}\n"
        f"inputs {', '.join(f'{a}.in0' for a in names)}\n"
        f"outputs {', '.join(f'{a}.out0' for a in names)}"
    )


CNOTS = """count n
repeat n as A: a = Z(1 -> 2, literal 2) phase{1: 1/8}, b = X(2 -> 1, literal 2)
repeat n as B: e = Z(1 -> 2, literal 2) phase{1: SIGN1/8}, f = X(2 -> 1, literal 2)
wire a.out1 -- b.in0, e.out1 -- f.in0
chain A: a.out0 -> a.in0, b.out0 -> b.in1
chain B: e.out0 -> e.in0, f.out0 -> f.in1
wire a.out0 -- e.in0, b.out0 -- f.in1
inputs a.in0, b.in1
outputs e.out0, f.out0"""


def _wires(scalar: str) -> str:
    return (
        f"count n\nscalar {scalar}\na = Z(1 -> 1, literal 2)\nb = Z(1 -> 1, literal 2)\n"
        "inputs a.in0, b.in0\noutputs a.out0, b.out0"
    )


OTHER = {
    "remainder": (
        _row(_chain(T, "2*n + 1", "A")),
        _row(_chain(T * 2, "n", "A"), ("p = " + T[0] + "\n", "p.in0", "p.out0"), _one(T[1])),
    ),
    "blocks_by_copy": _by_copy("2*j + 1"),
    "meet_by_copy": _mirror("n - 1 - j"),
    "plain": (_plain("2*n", ["1/8"]), _plain("n", ["1/8", "1/8"])),
    "plain_by_copy": (
        _plain("2*n", ["j/8"], BY_J),
        _plain("n", ["2*j/8", "(2*j + 1)/8"], BY_J),
    ),
    "two_wires": (CNOTS.replace("SIGN", "-"), _wires("2^(-n)")),
}

TRUE = {**MEET, **REGROUP, **OTHER}

FALSE = {
    "sign": (_inverse("1/8", "1/8", "1/8"), _identity()),
    "odd": (_row(_chain([_x("1/2")], "2*n + 1", "A")), _identity()),
    "blocks_by_copy": _by_copy("2*j + 2"),
    "plain_by_copy": (
        _plain("2*n", ["j/8"], BY_J),
        _plain("n", ["(2*j + 1)/8", "2*j/8"], BY_J),
    ),
    "two_wires": (CNOTS.replace("SIGN", ""), _wires("2^(-n)")),
    "two_wires_scalar": (CNOTS.replace("SIGN", "-"), _wires("1")),
}

NOT_EQUAL = {
    "counts": (_row(_chain(T * 2, "3*n", "A")), _row(_chain(T * 3, "3*n", "A"))),
    "meet_by_copy": _mirror("j"),
    "middle": (
        _row(_chain([_x("1/8")], "n", "A"), _one(_z("1/3")), _chain([_x("-1/8")], "n", "B")),
        _row(_one(_z("1/3"))),
    ),
}


def _decide(pair: tuple[str, str]) -> Decision:
    return decide_equal(parse_dsl(pair[0]), parse_dsl(pair[1]), max_samples=0)


def _lean(pair: tuple[str, str]) -> str:
    left, right = map(parse_dsl, pair)
    return kernel.lean(kernel.from_decision(_decide(pair), left, right))


@pytest.mark.parametrize("name", TRUE)
def test_equal_by_a_kernel_theorem(name: str) -> None:
    left, right = map(parse_dsl, TRUE[name])
    found = _decide(TRUE[name])
    assert found.verdict is EqualityVerdict.EQUAL
    theorem = kernel.from_decision(found, left, right)
    assert not theorem.assumptions
    assert kernel._same(theorem.lhs, left) and kernel._same(theorem.rhs, right)


@pytest.mark.parametrize("name", FALSE)
def test_altered_pairs_are_refuted(name: str) -> None:
    assert _decide(FALSE[name]).verdict is EqualityVerdict.UNEQUAL


@pytest.mark.parametrize("name", NOT_EQUAL)
def test_altered_pairs_are_never_equal(name: str) -> None:
    assert _decide(NOT_EQUAL[name]).verdict is not EqualityVerdict.EQUAL


@pytest.mark.parametrize("name", [*MEET, *REGROUP])
def test_the_export_is_over_the_diagrams_without_axioms(name: str) -> None:
    source = _lean({**MEET, **REGROUP}[name])
    assert "\naxiom " not in source and "sorry" not in source
    assert kernel.diagram_level(source)
    if name in REGROUP or name == "one_chain":
        assert ("meet_diagrams" if name in MEET else "regroup_diagrams") in source
        assert WIRE_NODES not in source
    else:
        assert "(FA.famExpand (" in source and "meet_split" in source
        assert f"\n{WIRE_NODES};\n" in source[: source.index("\nnamespace ")]
        assert re.search(r"theorem main .*\n.* \(\(FA\.famExpand \(.*\)\)\.thinAll \[\d", source)


def test_the_shell_calls_the_export_with_joins_proved() -> None:
    session = Session()
    session.names["l"], session.names["r"] = map(parse_dsl, MEET["fixed"])
    for line in ("load @l", "decide against @r"):
        assert run(session, line).ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    assert "lean: tensor-network semantics, every step proved" in texts
    assert any(x.startswith("lean: main_text") for x in texts)
    assert not any(WIRE_NODES in x for x in texts if "theorem main" not in x)


@pytest.mark.parametrize("name", ["remainder", "blocks_by_copy", "meet_by_copy", "plain"])
def test_other_exports_say_that_they_rest_on_axioms(name: str) -> None:
    source = _lean(OTHER[name])
    assert "\naxiom " in source and f"namespace {kernel.OPAQUE_NS}" in source
    assert "Each axiom states one rewrite-rule instance" in source


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", [*MEET, *REGROUP])
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    source = _lean({**MEET, **REGROUP}[name]) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = check(source, f"{tmp_path}/{name}.lean")
    assert ok and "sorry" not in output, output
    assert "[propext, Classical.choice, Quot.sound]" in output


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", ["symbolic", "blocks"])
def test_lean_rejects_an_altered_export(name: str, tmp_path: object) -> None:
    source = _lean({**MEET, **REGROUP}[name])
    at = source.index("def FA : FamDiagram" if name == "symbolic" else "def LA : Diagram")
    head, tail = source[:at], source[at:]
    phase = re.search(r"⟨\d+, \.Z, 0, ([1-9]), \[0\], \[0\]⟩", tail)
    assert phase is not None
    node = phase[0].replace(f", {phase[1]}, [", ", 0, [")
    statement = re.search(r" \^ n\) \((?:LB\.expandOpen cB|FA\.famExpand) \(([^)]*)\)", tail)
    assert statement is not None
    more = statement[0].replace(statement[1], f"{statement[1]} + 1")
    altered = [tail.replace(phase[0], node), tail.replace(statement[0], more, 1)]
    if name == "symbolic":
        link = re.search(r"links := \[⟨(⟨[^⟩]*⟩), (⟨[^⟩]*⟩), (⟨[^⟩]*⟩), (⟨[^⟩]*⟩)⟩", tail)
        assert link is not None
        turned = f"links := [⟨{link[2]}, {link[1]}, {link[4]}, {link[3]}⟩"
        altered.append(tail.replace(link[0], turned, 1))
        altered.append(tail.replace("DA.split cA [", "DA.split cA [0, ").replace("WA [", "WA [0, "))
        taken = re.search(r"\.thinAll \[(\d+)", tail)
        assert taken is not None
        altered.append(tail.replace(taken[0], ".thinAll [0", 1))
        altered.append(tail.replace(f"⟨{taken[1]}, .Z, 0, 0, ", f"⟨{taken[1]}, .Z, 0, 1, ", 1))
    for i, bad in enumerate(altered):
        assert bad != tail
        ok, _ = check(head + bad, f"{tmp_path}/{name}_{i}.lean")
        assert not ok
