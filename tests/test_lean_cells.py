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

"""The Lean export of boxes equal copy by copy: each copy of a chain with an open leg."""

from __future__ import annotations

import itertools
import os
import re

import numpy as np
import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.contract_numeric import contract
from archytaszx.semantics.decide import EqualityVerdict, decide_equal
from archytaszx.semantics.lean_meet import export_meeting


def _cluster(inner: str = "", count: str = "n", last: str = "") -> str:
    """A linear cluster: per copy F, then ``inner`` on the wire, then a copy with an open leg."""
    gates = [g for g in inner.split(";") if g]
    names = ["f", *(f"g{i}" for i in range(len(gates))), "x"]
    rows = "".join(f", {n} = {g}" for n, g in zip(names[1:-1], gates, strict=True))
    wires = [f"{a}.out0 -- {b}.in0" for a, b in itertools.pairwise(names)]
    return "\n".join(
        [
            "count n",
            "a = Z(0 -> 1, d)",
            f"repeat {count} as V: f = F(d){rows}, x = Z(1 -> 2, d)",
            *([f"b = {last}"] if last else []),
            f"wire a.out0 -- f.in0, {', '.join(wires)}",
            *(["wire x.out0 -- b.in0"] if last else []),
            "chain V: x.out0 -> f.in0",
            f"outputs x.out1, {'b' if last else 'x'}.out0",
        ]
    )


def _ring(close: str) -> str:
    """A chain of F and a copy with an open leg, closed by ``close``."""
    return (
        f"count n\nc = {close}\nrepeat n as V: f = F(d), x = Z(1 -> 2, d)\n"
        "wire c.out0 -- f.in0, f.out0 -- x.in0, x.out0 -- c.in0\n"
        "chain V: x.out0 -> f.in0\noutputs x.out1"
    )


def _loops(loop: bool, scalar: str) -> str:
    """A chain of copies with an open leg, a closed wire beside it in the box or not."""
    nodes = ", u = Z(0 -> 1, d), v = Z(1 -> 0, d)" if loop else ""
    return (
        f"count n\na = Z(0 -> 1, d)\nrepeat n as V: x = Z(1 -> 2, d){nodes}\n"
        "b = X(1 -> 0, d)\nwire a.out0 -- x.in0, x.out0 -- b.in0"
        f"{', u.out0 -- v.in0' if loop else ''}\n"
        f"chain V: x.out0 -> x.in0\noutputs x.out1\nscalar {scalar}"
    )


def _two(links: str, split: bool) -> str:
    """Two wires through the box: a copy with an open leg, controlling a shift."""
    nodes, wires = "", "x.out1 -- y.in0"
    if split:
        nodes, wires = "z = Z(1 -> 1, d), ", "x.out1 -- z.in0, z.out0 -- y.in0"
    return (
        "count n\na = Z(0 -> 1, d)\nc = X(0 -> 1, d)\n"
        f"repeat n as V: x = Z(1 -> 3, d), {nodes}y = X(2 -> 1, d)\n"
        f"wire a.out0 -- x.in0, c.out0 -- y.in1, {wires}\n"
        f"chain V: {links}\noutputs x.out2, x.out0, y.out0"
    )


def _turns(phases: str) -> str:
    """A chain of phases that read the copy index, with an open leg per copy."""
    gates = phases.split(";")
    names = [*(f"g{i}" for i in range(len(gates))), "x"]
    rows = ", ".join(
        f"{n} = Z(1 -> 1, literal 2) phase{{1: {p}}}" for n, p in zip(names, gates, strict=False)
    )
    wires = ", ".join(f"{a}.out0 -- {b}.in0" for a, b in itertools.pairwise(names))
    return (
        f"count n\na = Z(0 -> 1, literal 2)\nrepeat n as V index j: {rows}, "
        "h = F(literal 2), x = Z(1 -> 2, literal 2)\n"
        f"wire a.out0 -- h.in0, h.out0 -- g0.in0, {wires}\n"
        "chain V: x.out0 -> h.in0\noutputs x.out1, x.out0"
    )


def _moved(gates: str, first: str, last: str) -> str:
    """A chain of gates and a copy with an open leg between two chains of gates."""
    parts = {"a": first.split(";"), "g": gates.split(";"), "b": last.split(";")}
    rows = {k: [f"{k}{i} = {g}" for i, g in enumerate(gs)] for k, gs in parts.items()}
    names = [f"{k}{i}" for k, gs in parts.items() for i in range(len(gs))]
    wires = ", ".join(f"{a}.out0 -- {b}.in0" for a, b in itertools.pairwise(names))
    cells = ", ".join(rows["g"])
    end = f"g{len(parts['g']) - 1}"
    return (
        "\n".join(["count n", *rows["a"], *rows["b"]])
        + f"\nrepeat n as V: {cells}\nwire {wires}\n"
        + f"chain V: {end}.out0 -> g0.in0\noutputs g{parts['g'].index(COPY)}.out1, {names[-1]}.out0"
    )


def _syndrome(zero: str = "X(0 -> 1, d)", last: str = "i.out0") -> str:
    """A chain through copies that each write the value of one spider outside on it."""
    return (
        f"count n\ni = Z(1 -> 2, d)\nrepeat n as V: z = Z(1 -> 1, d), o = {zero}, "
        f"x = X(2 -> 1, d)\nwire {last} -- z.in0, o.out0 -- x.in0, i.out1 -- x.in1\n"
        "chain V: x.out0 -> z.in0\ninputs i.in0\noutputs z.out0, x.out0"
    )


def _read(scalar: str = "1") -> str:
    """One spider with a leg into every copy and one on the boundary."""
    return (
        f"count n\ni = Z(1 -> 2, d)\nrepeat n as V: e = Z(1 -> 1, d)\n"
        f"wire i.out0 -- e.in0\ninputs i.in0\noutputs e.out0, i.out1\nscalar {scalar}"
    )


def _hub(gates: str, kind: str = "X", scalar: str = "1") -> str:
    """A spider outside the box with a leg into every copy, ``gates`` on it."""
    rows = [f"g{i} = {g}" for i, g in enumerate(gates.split(";"))]
    names = ["h.out1", *(x for i in range(len(rows)) for x in (f"g{i}.in0", f"g{i}.out0"))]
    wires = ", ".join(f"{a} -- {b}" for a, b in zip(names[::2], names[1::2], strict=False))
    return (
        f"count n\nh = {kind}(0 -> 2, d)\nrepeat n as V: {', '.join(rows)}\n"
        f"wire {wires}\noutputs {names[-1]}, h.out0\nscalar {scalar}"
    )


def _fan(gate: str, end: str) -> str:
    """A chain of copies with ``gate`` on the leg of each, ``end`` on the last."""
    return (
        f"count n\na = Z(0 -> 1, d)\nb = {end}\nrepeat n as V: c = Z(1 -> 2, d), f = {gate}\n"
        "wire a.out0 -- c.in0, c.out0 -- b.in0, c.out1 -- f.in0\n"
        "chain V: c.out0 -> c.in0\noutputs f.out0, b.out0"
    )


COPY, QUBIT = "Z(1 -> 2, literal 2)", "F(literal 2)"
PLUS, TURN, TURNED = (
    "Z(0 -> 1, literal 2)",
    "Z(1 -> 1, literal 2) phase{1: 1/8}",
    "Z(0 -> 1, literal 2) phase{1: 1/8}",
)


def _crossed(gates: str = "", links: tuple[str, str] = ("v", "u")) -> str:
    """Two spiders per copy, ``gates`` after the second, the first linked to ``links[0]`` of the
    next copy and the second to ``links[1]``."""
    names = ["v", *(f"g{i}" for i, g in enumerate(gates.split(";")) if g)]
    rows = "".join(f"{n} = {g}\n" for n, g in zip(names[1:], gates.split(";"), strict=False))
    wires = "".join(f"wire {a}.out0 -- {b}.in0\n" for a, b in itertools.pairwise(names))
    return (
        f"count n\ns = F(d)\nu = Z(1 -> 2, d) phase{{k: k/(2*d)}}\nv = X(1 -> 2, d)\ne = F(d)\n"
        f"{rows}repeat n as C: u, {', '.join(names)}\n{wires}"
        f"wire s.out0 -- u.in0, {names[-1]}.out0 -- e.in0\n"
        f"chain C: u.out0 -> {links[0]}.in0, {names[-1]}.out0 -> {links[1]}.in0\n"
        "inputs s.in0, v.in0\noutputs u.out0, e.out0, u.out1, v.out1"
    )


def _uncrossed(copies: int, links: tuple[str, str] = ("v", "u")) -> str:
    """The copies of :func:`_crossed` written one by one."""
    rows = [f"u{i} = Z(1 -> 2, d) phase{{k: k/(2*d)}}\nv{i} = X(1 -> 2, d)" for i in range(copies)]
    wires = [
        f"wire u{i}.out0 -- {links[0]}{i + 1}.in0, v{i}.out0 -- {links[1]}{i + 1}.in0"
        for i in range(copies - 1)
    ]
    legs = ", ".join(f"u{i}.out1, v{i}.out1" for i in range(copies))
    ends = f"wire s.out0 -- u0.in0, v{copies - 1}.out0 -- e.in0\ninputs s.in0, v0.in0"
    outputs = f"outputs u{copies - 1}.out0, e.out0, {legs}"
    return "\n".join(["s = F(d)", "e = F(d)", *rows, *wires, ends, outputs])


WIRE, INVERSE = "Z(1 -> 1, d)", "F(d);F(d)"
FOUR = "F(d);F(d);F(d);F(d)"
TWO = ("x.out0 -> x.in0, y.out0 -> y.in1", "y.out0 -> y.in1, x.out0 -> x.in0")

EQUAL = {
    "cluster": (_cluster(), _cluster(FOUR)),
    "count": (_cluster(count="n + 1"), _cluster(WIRE, "n + 1", last=WIRE)),
    "ring": (_ring(WIRE), _ring("X(1 -> 1, d)")),
    "loops": (_loops(True, "1"), _loops(False, "d^n")),
    "two": (_two(TWO[0], False), _two(TWO[1], True)),
    "turns": (_turns("j/8;j/8"), _turns("j/4")),
    "moved": (
        _moved(f"{QUBIT};{COPY}", PLUS, "Z(1 -> 1, literal 2)"),
        _moved(f"{COPY};{QUBIT}", f"{PLUS};{QUBIT}", QUBIT),
    ),
    "phase": (
        _moved(f"{QUBIT};{COPY};{TURN}", TURNED, "Z(1 -> 1, literal 2)"),
        _moved(f"{TURN};{QUBIT};{COPY}", PLUS, TURN),
    ),
    "hub": (_hub(WIRE), _hub(FOUR)),
    "hub_chain": (_fan(WIRE, WIRE), _hub(WIRE, "Z")),
    "hub_sum": (_fan("F(d)", "F(d)"), _hub(WIRE)),
    "syndrome": (_syndrome(), _read()),
    "crossed": (_crossed(), _crossed(FOUR)),
}
"""Chains equal copy by copy."""

CUT = {
    "hub": "DA.expandK",
    "hub_chain": "FA.famExpand",
    "hub_sum": "FA.famExpand",
    "syndrome": "(DA.linked LA).famExpand",
}
"""The left side of the claims whose chains come from a cut."""

ALTERED = {
    "cluster": (_cluster(), _cluster(INVERSE)),
    "count": (_cluster(count="n + 1"), _cluster(count="n + 1", last="F(d)")),
    "ring": (_ring(WIRE), _ring("F(d)")),
    "loops": (_loops(True, "1"), _loops(False, "d^(2*n)")),
    "turns": (_turns("j/8;j/8"), _turns("j/4 + 1/8")),
    "turns_once": (_turns("j/8;j/8"), _turns("j/8")),
    "moved": (
        _moved(f"{QUBIT};{COPY}", PLUS, "Z(1 -> 1, literal 2)"),
        _moved(f"{COPY};{QUBIT}", f"{PLUS};{QUBIT}", "Z(1 -> 1, literal 2)"),
    ),
    "phase": (
        _moved(f"{QUBIT};{COPY};{TURN}", TURNED, "Z(1 -> 1, literal 2)"),
        _moved(f"{TURN};{QUBIT};{COPY}", TURNED, TURN),
    ),
    "hub": (_hub(WIRE), _hub(INVERSE)),
    "hub_chain": (_fan(WIRE, WIRE), _hub(WIRE)),
    "hub_sum": (_fan("F(d)", "F(d)"), _hub(INVERSE)),
    "syndrome": (_syndrome("X(0 -> 1, d) phase{k: k/d}"), _read()),
    "crossed": (_crossed(), _crossed(links=("u", "v"))),
    "crossed_gate": (_crossed(), _crossed(INVERSE)),
    "syndrome_scalar": (_syndrome(), _read("d^n")),
    "hub_scalar": (_fan("F(d)", "F(d)"), _hub(WIRE, scalar="d^n")),
}
"""A gate, an end, the closing gate, the scalar, a turn of the copies, the start, the
spider changed."""


def _export(name: str) -> str:
    left, right = map(parse_dsl, EQUAL[name])
    return export_meeting(left, right)


@pytest.mark.parametrize("copies", [1, 2, 3])
def test_a_chain_from_one_port_to_the_other_and_back_is_its_copies(copies: int) -> None:
    def values(text: str) -> np.ndarray:
        at = instantiate(parse_dsl(text), {"d": 2, "n": copies})
        return np.asarray(contract(at).tensor)

    family = values(_crossed())
    assert np.allclose(family, values(_uncrossed(copies)))
    straight = values(_uncrossed(copies, ("u", "v")))
    assert np.allclose(family, straight) == (copies == 1)


@pytest.mark.parametrize("name", EQUAL)
def test_the_export_is_over_the_diagrams_without_axioms(name: str) -> None:
    source = _export(name)
    assert "\naxiom " not in source and "sorry" not in source
    assert K.diagram_level(source) and f"({CUT.get(name, 'FA.famExpand')}" in source
    assert ("Diagram.cut_" in source) == (name in CUT)
    assert ("cells_indexed" in source) == (name == "turns")


def test_the_certificate_of_a_decided_pair_is_this_export() -> None:
    session = Session()
    session.names["l"], session.names["r"] = map(parse_dsl, EQUAL["cluster"])
    for line in ("load @l", "decide against @r"):
        assert run(session, line).ok
    texts = [b.text for b in run(session, "certificate lean").blocks if isinstance(b, Text)]
    assert "lean: tensor-network semantics, every step proved" in texts
    assert any("cells_diagrams" in x for x in texts)


@pytest.mark.parametrize("name", ALTERED)
def test_an_altered_pair_is_not_equal_and_not_exported(name: str) -> None:
    left, right = map(parse_dsl, ALTERED[name])
    assert decide_equal(left, right).verdict is not EqualityVerdict.EQUAL
    with pytest.raises(PathSumUnsupported):
        export_meeting(left, right)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("name", EQUAL)
def test_lean_proves_the_export(name: str, tmp_path: object) -> None:
    source = _export(name) + "\n#print axioms ArchytasZX.Export.main\n"
    ok, output = L.check(source, f"{tmp_path}/{name}.lean")
    assert ok and "sorry" not in output, output
    assert "[propext, Classical.choice, Quot.sound]" in output


def _altered(source: str, family: str, change: tuple[str, str]) -> str:
    """The source with the first match of ``change`` after the definition of ``family`` replaced."""
    at = source.index(f"def {family} :")
    bad = re.sub(change[0], change[1], source[at:], count=1)
    assert bad != source[at:]
    return source[:at] + bad


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_rejects_an_altered_export(tmp_path: object) -> None:
    """A phase of a copy, the wiring of the chain, the count of one side, the scalar per copy,
    the spider with a leg into every copy, the ends of a link beside such a spider."""
    turns, two, loops, hub = map(_export, ("turns", "two", "loops", "hub_sum"))
    syndrome = _export("syndrome")
    links = re.search(r"links := \[⟨(.*?), (⟨.*?⟩), (.*?)⟩,\s+⟨(.*?), (⟨.*?⟩), ", two)
    assert links is not None
    altered = [
        _altered(turns, "FA", (r"fun _ j => (\d+) \+ (\d+) \* j", r"fun _ j => \1 + \2 * j + \2")),
        _altered(turns, "FB", (r"fun _ j => (\d+) \+ (\d+) \* j", r"fun _ j => 0")),
        two.replace(links[2], "L2").replace(links[5], links[2]).replace("L2", links[5]),
        _altered(loops, "FB", (r"\(FB\.famExpand n\)", "(FB.famExpand (n + 1))")),
        _altered(loops, "FB", (r"\^ n\) \(FB", "^ (2 * n)) (FB")),
        _altered(hub, "DB", (r"\.X", ".Z")),
        _altered(hub, "DB", (r"\(DB\.expandK fun _ => n\)", "(DB.expandK fun _ => n + 1)")),
        _altered(syndrome, "DA", (r"\.X", ".Z")),
        _altered(syndrome, "LA", (r"⟨(⟨.*?⟩), (⟨.*?⟩), (⟨.*?⟩), (⟨.*?⟩)⟩", r"⟨\1, \2, \4, \3⟩")),
        _altered(syndrome, "DB", (r"\^ n\) \(DB", "^ (n + 1)) (DB")),
    ]
    for i, bad in enumerate(altered):
        ok, _ = L.check(bad, f"{tmp_path}/altered{i}.lean")
        assert not ok, i


def test_the_header_names_each_scalar_of_the_copies_once() -> None:
    text = (
        "dim d\ncount n\nscalar 6^s*7^(s*n)\nrepeat n as A: {}\n"
        "chain A: {} -> a.in0\ninputs a.in0\noutputs {}"
    )
    split = "a = Z(1 -> 1, d) phase{1: s}, b = Z(1 -> 1, d) phase{1: s}"
    left = parse_dsl(text.format(split, "b.out0", "b.out0\nwire a.out0 -- b.in0"))
    right = parse_dsl(text.format("a = Z(1 -> 1, d) phase{1: 2*s}", "a.out0", "a.out0"))
    source = export_meeting(left, right)
    head = source[: source.index("-/")]
    named = dict(re.findall(r"`(opaque_\d)` stands for the scalar (\d)\*\*s\.", head))
    (fixed,), (ratio,) = ([k for k, v in named.items() if v == x] for x in "67")
    assert f"DEqual (Ec d s opaque_1 opaque_2) ({fixed} * ({ratio}) ^ n)" in source
