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

"""The qudit path-sum Lean export over Z_p: step lists, Gauss sums in Legendre form, the network
export with its pin steps, Lean."""

from __future__ import annotations

import os

import pytest

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_pathsum
from archytaszx.semantics.lean_pathsum import (
    CHAIN_OPTION,
    _chain_lines,
    export_mixed_net,
    export_net,
    export_pair,
    export_proof,
    export_qudit_net,
    export_qudit_proof,
)
from archytaszx.semantics.lean_scalar import ScalarUnsupported

_D = "literal 3"

_CUP5 = "b = Z(1 -> 0, literal 5); wire a.out0 -- b.in0"

PAIRS: dict[str, tuple[str, str]] = {
    "gauss": (
        "; ".join(
            [
                f"a = F({_D}); b = Z(1 -> 1, {_D}) phase {{1: 1/3, 2: 1/3}}; c = F({_D})",
                "wire a.out0 -- b.in0; wire b.out0 -- c.in0",
            ]
        ),
        "; ".join(
            [
                f"a = Z(1 -> 1, {_D}) phase {{1: 2/3, 2: 2/3}}; b = F({_D})",
                f"c = Z(1 -> 1, {_D}) phase {{1: 2/3, 2: 2/3}}",
                "wire a.out0 -- b.in0; wire b.out0 -- c.in0; scalar I",
            ]
        ),
    ),
    "f4": (
        "; ".join(
            [
                f"a = F({_D}); b = F({_D}); c = F({_D}); e = F({_D})",
                "wire a.out0 -- b.in0; wire b.out0 -- c.in0; wire c.out0 -- e.in0",
            ]
        ),
        f"a = Z(1 -> 1, {_D})",
    ),
    "xx": (
        f"a = X(1 -> 2, {_D}); b = X(2 -> 1, {_D}); wire a.out0 -- b.in0; wire a.out1 -- b.in1",
        f"a = Z(1 -> 1, {_D})",
    ),
    "g5a2": (
        f"a = Z(0 -> 1, literal 5) phase {{1: 2/5, 2: 3/5, 3: 3/5, 4: 2/5}}; {_CUP5}",
        f"a = Z(0 -> 1, literal 5); {_CUP5}; scalar -sqrt(5)/5",
    ),
}


def _gauss_pair(p: int, a: int, scalar: str) -> tuple[str, str]:
    """``Σ_k ζ_p^(a k^2)`` as a quadratic phase state on a cup, against the cup times ``scalar``."""
    phases = ", ".join(f"{k}: {(a * k * k) % p}/{p}" for k in range(1, p))
    cup = f"b = Z(1 -> 0, literal {p}); wire a.out0 -- b.in0"
    return (
        f"a = Z(0 -> 1, literal {p}) phase {{{phases}}}; {cup}",
        f"a = Z(0 -> 1, literal {p}); {cup}; scalar {scalar}",
    )


PAIRS |= {
    "g7": _gauss_pair(7, 1, "I*sqrt(7)/7"),
    "g7a3": _gauss_pair(7, 3, "-I*sqrt(7)/7"),
    "g13": _gauss_pair(13, 1, "sqrt(13)/13"),
    "g13a2": _gauss_pair(13, 2, "-sqrt(13)/13"),
}


def _export(name: str) -> str:
    left, right = PAIRS[name]
    return export_qudit_proof(parse_dsl(left), parse_dsl(right), name)


QUBIT_NETS: dict[str, tuple[str, str]] = {
    "legless": (
        "a = Z(0 -> 0, literal 2) phase {1: 1/4}; b = Z(1 -> 1, literal 2)",
        "b = Z(1 -> 1, literal 2); scalar 1 + I",
    ),
    "weighted": (
        "a = Z(1 -> 1, literal 4) weight{1: I, 2: -1, 3: -I}",
        "a = Z(1 -> 1, literal 4) phase {1: 1/4, 2: 1/2, 3: 3/4}",
    ),
    "eighths": (
        (
            "a = Z(1 -> 1, literal 2) phase {1: 1/8}; b = Z(1 -> 1, literal 2) phase {1: 1/8}; "
            "wire a.out0 -- b.in0"
        ),
        "a = Z(1 -> 1, literal 2) phase {1: 1/4}",
    ),
    "hadamards": (
        (
            "a = F(literal 2); b = F(literal 2); c = F(literal 2); "
            "wire a.out0 -- b.in0; wire b.out0 -- c.in0"
        ),
        "a = F(literal 2)",
    ),
}
"""Qubit network pairs: a legless spider, a weighted spider, phase tables finer than the sum's."""


def _qubit_net(name: str) -> str:
    left, right = QUBIT_NETS[name]
    return export_net(parse_dsl(left), parse_dsl(right), name)


@pytest.mark.parametrize("kind", ["run", "aruns", "qrun"])
def test_every_chain_command_lifts_the_heartbeat_limit(kind: str) -> None:
    lines = _chain_lines(kind, 4, "sL", "sR")
    chains = [i for i, ln in enumerate(lines) if ln.startswith(f"{kind}_chain ")]
    assert len(chains) == 2
    assert all(i > 0 and lines[i - 1] == CHAIN_OPTION for i in chains)


def test_a_legless_spider_takes_the_legless_x_fragment() -> None:
    assert "(val_z_legless E σ _ rfl rfl rfl).trans" in _qubit_net("legless")


def test_a_weighted_spider_scales_its_fragment() -> None:
    source = _qubit_net("weighted")
    assert "w_frag E σ" in source and "coef := Ψ" in source


def test_the_phase_modulus_covers_every_table() -> None:
    assert "/ ((8 : ℕ) : ℝ)" in _qubit_net("eighths")


def test_net_facts_are_one_pass_checks() -> None:
    source = _qubit_net("eighths")
    assert "theorem digLOK : digAgree digTL digL = true := by decide +kernel" in source
    assert "ownOK_tabF ownL labsL digTL digL (by decide +kernel) digLOK" in source
    assert "disj := disjB_pairwise _ (by decide +kernel)" in source
    assert "dims := dims_tabF E labsL digTL digL (by decide +kernel) digLOK" in source
    assert "cover := cover_of NL (by decide +kernel)" in source
    assert "sub := sub_of NL labsL (by decide +kernel)" in source


def _export_net(name: str) -> str:
    left, right = PAIRS[name]
    return export_qudit_net(parse_dsl(left), parse_dsl(right), name)


def test_a_qudit_network_pins_its_summed_labels() -> None:
    source = _export_net("gauss")
    assert ".pin " in source and "theorem gauss : Equal E" in source
    assert "f_frag_q (p := 3)" in source and "z_frag_q (p := 3)" in source


def test_unequal_qudit_networks_are_refused() -> None:
    left, _ = PAIRS["gauss"]
    with pytest.raises(PathSumUnsupported):
        export_qudit_net(parse_dsl(left), parse_dsl(f"a = Z(1 -> 1, {_D})"))


def test_a_gauss_step_is_replayed_with_its_legendre_form() -> None:
    source = _export("gauss")
    assert "def stepsL : List QSem.Step := [.perm [2], .gauss 1, .norm]" in source
    assert "rw [qg_legendre (by norm_num) 1 (by decide)]" in source
    assert "theorem lg2 : lg 3 2 = -1 := by decide" in source


def test_pivots_and_constraints_become_steps() -> None:
    source = _export("f4")
    assert ".hhPivot" in source and ".hhCons" in source and ".canon 0" in source


def test_a_non_residue_gauss_sum_takes_its_sign() -> None:
    source = _export("g5a2")
    assert ".gauss 2" in source and "theorem lg2 : lg 5 2 = -1 := by decide" in source


def test_a_square_root_of_p_takes_the_gauss_sign() -> None:
    assert "gauss_rt 7 " in _export_net("g7") and "gauss_rt 13 " in _export_net("g13")
    left, _ = PAIRS["g7"]
    _, wrong = _gauss_pair(7, 1, "-I*sqrt(7)/7")
    with pytest.raises((PathSumUnsupported, ScalarUnsupported)):
        export_qudit_net(parse_dsl(left), parse_dsl(wrong))


def test_unequal_qudit_sums_are_refused() -> None:
    left, _ = PAIRS["gauss"]
    with pytest.raises(PathSumUnsupported):
        export_qudit_proof(parse_dsl(left), parse_dsl(f"a = Z(1 -> 1, {_D})"))


def test_qubit_sums_are_refused() -> None:
    wire = parse_dsl("a = Z(1 -> 1, literal 2)")
    with pytest.raises(PathSumUnsupported):
        export_qudit_proof(wire, wire)


def test_a_qubit_proof_sets_its_lean_options() -> None:
    wire = parse_dsl("a = Z(1 -> 1, literal 2)")
    lines = export_proof(wire, wire).splitlines()
    assert "set_option maxRecDepth 100000" in lines
    assert "set_option maxHeartbeats 0" in lines


def _trace(name: str) -> str:
    if name == "wire":
        wire = parse_dsl("a = Z(1 -> 1, literal 2)")
        return export_pair(wire, wire, name)
    left, right = PAIRS[name]
    return export_pair(parse_dsl(left), parse_dsl(right), name)


def test_a_trace_export_names_both_sides() -> None:
    for name in ("wire", "gauss"):
        source = _trace(name)
        assert f"namespace ArchytasZX.PathSumCert.{name}" in source and "sorry" not in source
    left, _ = PAIRS["gauss"]
    with pytest.raises(PathSumUnsupported):
        export_pair(parse_dsl(left), parse_dsl(f"a = Z(1 -> 1, {_D})"))


_MIXED = (
    "a = Z(0 -> 1, literal 3); q = Z(1 -> 1, literal 2); b = B(literal 3, literal 2); "
    "z = Z(1 -> 1, literal 6); s = S(literal 3, literal 2); e = Z(1 -> 0, literal 3); "
    "wire a.out0 -- b.in0; wire q.out0 -- b.in1; wire b.out0 -- z.in0; wire z.out0 -- s.in0; "
    "wire s.out0 -- e.in0; inputs q.in0; outputs s.out1"
)
"""A qubit wire through a binder and splitter on 6 with a qutrit loop: 3 times the wire."""


def _mixed(scalar: str) -> str:
    return export_mixed_net(
        parse_dsl(_MIXED), parse_dsl(f"a = Z(1 -> 1, literal 2); scalar {scalar}"), "mixed"
    )


def test_a_mixed_network_exports_against_its_qubit_side() -> None:
    source = _mixed("3")
    assert "theorem mixed" in source and "sorry" not in source
    with pytest.raises(ScalarUnsupported):
        _mixed("1")


def _mixed_diagrams() -> str:
    right = parse_dsl("a = Z(1 -> 1, literal 2); scalar 3")
    return export_mixed_net(parse_dsl(_MIXED), right, "mixed", diagrams=True)


def test_a_mixed_network_export_ends_in_dequal_of_the_diagrams() -> None:
    from archytaszx.semantics import kernel

    source = _mixed_diagrams()
    assert "theorem mixed_diagrams : DEqual E (1) DL ((3 : ℂ)) DR" in source
    assert kernel.diagram_level(source) and not kernel.diagram_level(_mixed("3"))


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


@needs_lean
@pytest.mark.parametrize("name", sorted(PAIRS))
def test_lean_proves_a_qudit_pair(name: str, tmp_path: object) -> None:
    ok, output = L.check(_export(name), f"{tmp_path}/{name}.lean")
    assert ok, output


@needs_lean
def test_lean_proves_a_mixed_network_pair(tmp_path: object) -> None:
    ok, output = L.check(_mixed("3"), f"{tmp_path}/mixed.lean")
    assert ok, output


@needs_lean
def test_lean_refuses_a_tampered_mixed_diagram_literal(tmp_path: object) -> None:
    source = _mixed_diagrams()
    tampered = source.replace("⟨3, .Z, 6, 0, [6], [6]⟩", "⟨3, .X, 6, 0, [6], [6]⟩", 1)
    assert tampered != source
    ok, _ = L.check(tampered, f"{tmp_path}/mixed_tampered.lean")
    assert not ok


@needs_lean
def test_lean_checks_trace_exports(tmp_path: object) -> None:
    for name in ("wire", "gauss"):
        ok, output = L.check(_trace(name), f"{tmp_path}/trace_{name}.lean")
        assert ok, output


@needs_lean
def test_lean_rejects_a_tampered_qudit_export(tmp_path: object) -> None:
    source = _export("gauss")
    marker = "([(0, 2)], 2)"
    assert marker in source
    ok, _ = L.check(source.replace(marker, "([(0, 2)], 1)"), f"{tmp_path}/tampered.lean")
    assert not ok


@needs_lean
@pytest.mark.parametrize("name", sorted(PAIRS))
def test_lean_proves_a_qudit_network_pair(name: str, tmp_path: object) -> None:
    ok, output = L.check(_export_net(name), f"{tmp_path}/net_{name}.lean")
    assert ok, output


@needs_lean
@pytest.mark.parametrize("name", sorted(QUBIT_NETS))
def test_lean_proves_a_qubit_network_pair(name: str, tmp_path: object) -> None:
    ok, output = L.check(_qubit_net(name), f"{tmp_path}/qnet_{name}.lean")
    assert ok, output


def _halved(monkeypatch: pytest.MonkeyPatch) -> str:
    monkeypatch.setattr(lean_pathsum, "HALVES", 1)
    return _qubit_net("hadamards")


def test_a_closing_scalar_is_halved_on_both_sides(monkeypatch: pytest.MonkeyPatch) -> None:
    assert "half_pow" not in _qubit_net("hadamards")
    source = _halved(monkeypatch)
    assert "have half := half_pow" in source and "have halfR := half_pow" in source


@needs_lean
def test_lean_checks_a_halved_closing_scalar(
    monkeypatch: pytest.MonkeyPatch, tmp_path: object
) -> None:
    ok, output = L.check(_halved(monkeypatch), f"{tmp_path}/halved.lean")
    assert ok, output


def _qubit_diagrams(name: str) -> tuple[str, str]:
    left, right = QUBIT_NETS[name]
    x, y = parse_dsl(left), parse_dsl(right)
    return export_net(x, y, name), export_net(x, y, name, diagrams=True)


@pytest.mark.parametrize("name", sorted(QUBIT_NETS))
def test_a_network_export_ends_in_dequal_of_the_diagrams(name: str) -> None:
    from archytaszx.semantics import kernel

    plain, source = _qubit_diagrams(name)
    assert f"theorem {name}_diagrams : DEqual E" in source and kernel.diagram_level(source)
    assert not kernel.diagram_level(plain)
    head = plain[: plain.rindex("end ArchytasZX")]
    assert source.startswith(head) and source.endswith(plain[len(head) :])


@needs_lean
def test_lean_refuses_a_tampered_diagram_literal(tmp_path: object) -> None:
    _plain, source = _qubit_diagrams("eighths")
    tampered = source.replace("⟨1, .Z, 1, 2, [1], [1]⟩", "⟨1, .X, 1, 2, [1], [1]⟩", 1)
    assert tampered != source
    ok, _ = L.check(tampered, f"{tmp_path}/qnet_tampered.lean")
    assert not ok


def _qudit_diagrams(name: str) -> str:
    left, right = PAIRS[name]
    return export_qudit_net(parse_dsl(left), parse_dsl(right), name, diagrams=True)


@pytest.mark.parametrize("name", sorted(PAIRS))
def test_a_qudit_network_export_ends_in_dequal_of_the_diagrams(name: str) -> None:
    from archytaszx.semantics import kernel

    source = _qudit_diagrams(name)
    assert f"theorem {name}_diagrams : DEqual {{ E with labs := labsD }}" in source
    assert kernel.diagram_level(source) and "DEqual_of_labs" in source
    assert not kernel.diagram_level(_export_net(name))


@needs_lean
def test_lean_refuses_a_tampered_qudit_diagram_literal(tmp_path: object) -> None:
    source = _qudit_diagrams("gauss")
    tampered = source.replace("⟨1, .Z, 0, 1, [0], [0]⟩", "⟨1, .X, 0, 1, [0], [0]⟩", 1)
    assert tampered != source
    ok, _ = L.check(tampered, f"{tmp_path}/qdnet_tampered.lean")
    assert not ok


_Q = "literal 2"

AMP_PAIRS: dict[str, tuple[str, str]] = {
    "average": (
        (
            f"a = Z(0 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = X(1 -> 1, {_Q}); c = Z(1 -> 0, {_Q}); "
            "wire a.out0 -- b.in0; wire b.out0 -- c.in0"
        ),
        "scalar 1 + sqrt(2)",
    ),
    "zero": (
        f"a = Z(1 -> 1, {_Q}) weight{{1: 0}}",
        f"a = X(0 -> 1, {_Q}); b = X(1 -> 0, {_Q}); scalar 1/2",
    ),
    "magnitudes": (
        (
            f"a = Z(1 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = Z(1 -> 1, {_Q}) phase {{1: 1/2}}; "
            "wire a.out0 -- b.in0"
        ),
        f"a = Z(1 -> 1, {_Q}) weight{{1: -sqrt(2)}}",
    ),
    "held_parent": (
        (
            f"a = Z(0 -> 1, {_Q}); c = Z(1 -> 1, {_Q}); b = Z(1 -> 1, {_Q}) weight{{1: sqrt(2)}}; "
            f"d = Z(1 -> 0, {_Q}); wire a.out0 -- c.in0; wire c.out0 -- b.in0; wire b.out0 -- d.in0"
        ),
        "scalar 1 + sqrt(2)",
    ),
    "x_root2": (
        f"a = X(0 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = X(1 -> 0, {_Q}); wire a.out0 -- b.in0",
        "scalar 1 + sqrt(2)",
    ),
    "x_zero": (
        f"a = X(0 -> 1, {_Q}) weight{{1: 0}}; b = X(1 -> 0, {_Q}); wire a.out0 -- b.in0",
        "scalar 1",
    ),
    "x_legless": (f"a = X(0 -> 0, {_Q}) weight{{1: sqrt(2)}}", "scalar 1 + sqrt(2)"),
    "z_legless": (f"a = Z(0 -> 0, {_Q}) weight{{1: sqrt(2)}}", "scalar 1 + sqrt(2)"),
    "z_legless_zero": (f"a = Z(0 -> 0, {_Q}) weight{{1: 0}}", "scalar 1"),
    "fourier": (
        (
            f"a = Z(0 -> 1, {_Q}) weight{{1: sqrt(2)}}; f = F(1 -> 1, {_Q}); "
            f"c = X(1 -> 0, {_Q}); wire a.out0 -- f.in0; wire f.out0 -- c.in0"
        ),
        "scalar 1 + sqrt(2)",
    ),
    "x_into_z": (
        f"a = X(0 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = Z(1 -> 0, {_Q}); wire a.out0 -- b.in0",
        "scalar sqrt(2)",
    ),
    "x_open": (
        f"a = X(0 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = Z(1 -> 1, {_Q}); wire a.out0 -- b.in0",
        f"a = X(0 -> 1, {_Q}) weight{{1: sqrt(2)}}",
    ),
    "x_square": (
        (
            f"a = X(1 -> 1, {_Q}) weight{{1: sqrt(2)}}; b = X(1 -> 1, {_Q}) weight{{1: sqrt(2)}}; "
            "wire a.out0 -- b.in0"
        ),
        (
            f"a = X(1 -> 1, {_Q}) weight{{1: -sqrt(2)}}; "
            f"b = X(1 -> 1, {_Q}) weight{{1: -sqrt(2)}}; wire a.out0 -- b.in0"
        ),
    ),
}
"""Pairs with amplitude atoms: an [Average] after an hh_pivot, a zero weight, weights 1 and
sqrt 2 with a phase, a pinned anchor whose parent is held, atoms on a weighted X spider's and a
legless weighted spider's own digits, an F node beside atoms, a weighted X state into a Z effect
(pin), a weighted X state on an open leg and two fused weighted X spiders ([Average] through a
half phase)."""


def test_weighted_x_legs_reduce_through_pin_and_half_average() -> None:
    assert ".asubB 1 []" in _amp("x_into_z", False)
    assert ".averageH " in _amp("x_open", False)
    assert ".averageH " in _amp("x_square", True)


def _amp(name: str, net: bool) -> str:
    left, right = AMP_PAIRS[name]
    return (export_net if net else export_proof)(parse_dsl(left), parse_dsl(right), name)


def test_an_average_trace_becomes_an_average_step() -> None:
    assert ".average 0 [[]] 1 [] [0]" in _amp("average", False)
    assert "NetPSDA E NL" in _amp("average", True)


def test_a_pinned_atom_digit_holds_its_parent() -> None:
    source = _amp("held_parent", True)
    assert ".hold" in source and ".asubB " in source


@pytest.mark.parametrize(
    "source",
    [
        f"a = X(1 -> 1, {_Q}) weight{{1: sqrt(2)}}",
        f"a = X(1 -> 2, {_Q}) weight{{1: -sqrt(2)/2}}",
        f"a = X(2 -> 1, {_Q}) weight{{1: 0}}",
        f"a = X(0 -> 0, {_Q}) weight{{1: sqrt(2)}}",
        "a = X(1 -> 1, literal 4) weight{1: sqrt(2), 2: 0, 3: -1}",
    ],
)
def test_a_weighted_x_path_sum_is_its_tensor(source: str) -> None:
    import itertools

    import numpy as np

    from archytaszx.algebra.pathsum import PathSum, entry_enumerated
    from archytaszx.semantics.contract_numeric import contract
    from archytaszx.semantics.pathsum_diagram import from_diagram

    diagram = parse_dsl(source)
    ps = from_diagram(diagram)
    assert isinstance(ps, PathSum)
    tensor = np.asarray(contract(diagram).tensor)
    for bits in itertools.product((0, 1), repeat=len(ps.boundary)):
        entry = entry_enumerated(ps, dict(zip(ps.boundary, bits, strict=True)), 1 << 12)
        assert entry is not None
        index, pos = [], 0
        for dim in tensor.shape:
            k = dim.bit_length() - 1
            index.append(sum(bits[pos + j] << j for j in range(k)))
            pos += k
        want = complex(tensor[tuple(index)]) if tensor.ndim else complex(tensor)
        assert abs(entry.to_complex() - want) < 1e-9


def test_unequal_atoms_are_refused() -> None:
    left, _ = AMP_PAIRS["magnitudes"]
    with pytest.raises(PathSumUnsupported):
        export_net(parse_dsl(left), parse_dsl(f"a = Z(1 -> 1, {_Q}) weight{{1: sqrt(2)}}"))


@needs_lean
@pytest.mark.parametrize("name", sorted(AMP_PAIRS))
@pytest.mark.parametrize("net", [False, True])
def test_lean_proves_a_pair_with_atoms(name: str, net: bool, tmp_path: object) -> None:
    ok, output = L.check(_amp(name, net), f"{tmp_path}/amp_{name}_{net}.lean")
    assert ok, output


def _boolean_atoms() -> str:
    """Constraints a (1 + b) = 0 and b (1 + a) = 0 beside an atom sqrt(2)^a, against a + b = 0
    beside sqrt(2)^b, exported with atoms."""
    from fractions import Fraction

    from archytaszx.algebra.pathsum import SQRT2, Cyclo, PathSum, PhasePoly
    from archytaszx.semantics.lean_pathsum import _export_amp_proof

    def ps(path: set[int], terms: list[tuple[int, ...]], atom: int, sqrt2: int) -> PathSum:
        phase = PhasePoly()
        for mono in terms:
            phase.add(mono, Fraction(1, 2))
        amps = [(SQRT2, frozenset({frozenset({atom})}))]
        return PathSum((0, 1), path, phase, Cyclo.rational(1), sqrt2, [], [], amps)

    left = ps({2, 3}, [(2, 0), (2, 0, 1), (3, 1), (3, 0, 1)], 0, 0)
    right = ps({2}, [(2, 0), (2, 1)], 1, 2)
    return _export_amp_proof(left, right, "boolean_atoms")


def test_atoms_take_a_boolean_elimination() -> None:
    source = _boolean_atoms()
    assert ".inner (.gather), .inner (.bcanon 0), .inner (.pdrop), .asub 0" in source


@needs_lean
def test_lean_proves_atoms_through_a_boolean_elimination(tmp_path: object) -> None:
    ok, output = L.check(_boolean_atoms(), f"{tmp_path}/boolean_atoms.lean")
    assert ok, output


@needs_lean
def test_lean_rejects_a_tampered_atom_table(tmp_path: object) -> None:
    source = _amp("held_parent", True)
    marker = "(([[], [0]] : List (List ℕ))"
    assert marker in source
    ok, _ = L.check(source.replace(marker, "(([[], []] : List (List ℕ))"), f"{tmp_path}/t.lean")
    assert not ok


def _ccz_loop(conj: bool, weight: bool) -> str:
    """CCZ on a, b, c from seven T gadgets (conjugate phases when ``conj``), c a closed loop,
    with a sqrt(2) weighted Z spider on the input of a when ``weight``."""
    from itertools import combinations

    sets = [s for k in (1, 2, 3) for s in combinations("abc", k)]
    legs = {q: sum(q in s for s in sets) for q in "abc"}
    lines = [
        f"za = Z(1 -> {1 + legs['a']}, {_Q})",
        f"zb = Z(1 -> {1 + legs['b']}, {_Q})",
        f"zc = Z(0 -> {legs['c']}, {_Q})",
    ]
    port = {"a": 1, "b": 1, "c": 0}
    for i, s in enumerate(sets):
        turn = "1/8" if (len(s) % 2 == 1) != conj else "7/8"
        lines += [
            f"g{i} = X({len(s)} -> 1, {_Q})",
            f"p{i} = Z(1 -> 0, {_Q}) phase {{1: {turn}}}",
            f"wire g{i}.out0 -- p{i}.in0",
        ]
        for j, q in enumerate(s):
            lines.append(f"wire z{q}.out{port[q]} -- g{i}.in{j}")
            port[q] += 1
    if weight:
        lines += [f"w = Z(1 -> 1, {_Q}) weight{{1: sqrt(2)}}", "wire w.out0 -- za.in0"]
    return "; ".join(lines)


def _support(weight: bool, net: bool) -> str:
    """The CCZ loop pair (Boolean elimination with the leftover support 1 + a b), exported."""
    export = export_net if net else export_proof
    left, right = parse_dsl(_ccz_loop(False, weight)), parse_dsl(_ccz_loop(True, weight))
    return export(left, right, "support")


@pytest.mark.parametrize(
    ("weight", "net"), [(True, False), (True, True), (False, False), (False, True)]
)
def test_a_leftover_support_takes_the_support_final(weight: bool, net: bool) -> None:
    source = _support(weight, net)
    assert any(f"import ArchytasZX.{m}" in source for m in ("PathSumSupport", "PathSumChain"))
    assert ("afinalS_perm" if weight else "finalS_sound") in source


@needs_lean
@pytest.mark.parametrize(
    ("weight", "net"), [(True, False), (True, True), (False, False), (False, True)]
)
def test_lean_proves_a_pair_with_a_leftover_support(
    weight: bool, net: bool, tmp_path: object
) -> None:
    ok, output = L.check(_support(weight, net), f"{tmp_path}/support.lean")
    assert ok, output


@needs_lean
@pytest.mark.parametrize("weight", [True, False])
def test_lean_rejects_a_tampered_support_pair(weight: bool, tmp_path: object) -> None:
    source = _support(weight, False)
    assert "([4], 7)" in source
    ok, _ = L.check(source.replace("([4], 7)", "([4], 1)", 1), f"{tmp_path}/t.lean")
    assert not ok


def _adder(c5: int = 2) -> object:
    """Digits 6, 7 with phase Y S / 4, S = x0 + 2 x1 + 3 x2 + 2 x3 + 3 x4 + c5 x5."""
    from fractions import Fraction

    from archytaszx.algebra.pathsum import Cyclo, PathSum, PhasePoly

    phase = PhasePoly()
    for v, c in {0: 1, 1: 2, 2: 3, 3: 2, 4: 3, 5: c5}.items():
        phase.add({6, v}, Fraction(c, 4))
        phase.add({7, v}, Fraction(2 * c % 4, 4))
    return PathSum((0, 1, 2, 3, 4, 5), {6, 7}, phase, Cyclo.rational(1))


def _columns(monkeypatch: pytest.MonkeyPatch) -> str:
    """The adder against itself, both reduced by dyadic_columns, exported."""
    from typing import cast

    from archytaszx.algebra import pathsum
    from archytaszx.semantics.lean_pathsum import export_sums

    monkeypatch.setattr(pathsum, "COLUMN_DIGITS", 1)
    with pathsum.dyadic_columns():
        return export_sums(cast(pathsum.PathSum, _adder()), cast(pathsum.PathSum, _adder()), "c")


def test_a_dyadic_columns_trace_becomes_a_columns_step(monkeypatch: pytest.MonkeyPatch) -> None:
    source = _columns(monkeypatch)
    assert ".front 7, .front 6, .columns [6, 7]" in source
    assert "List.length_cons" in source


@needs_lean
@pytest.mark.parametrize("tamper", [False, True])
def test_lean_checks_a_columns_step(
    monkeypatch: pytest.MonkeyPatch, tamper: bool, tmp_path: object
) -> None:
    source = _columns(monkeypatch)
    if tamper:
        assert "([5, 6], 2)" in source
        source = source.replace("([5, 6], 2)", "([5, 6], 1)", 1)
    ok, output = L.check(source, f"{tmp_path}/columns.lean")
    assert ok != tamper, output


def test_a_step_without_a_lemma_is_unsupported() -> None:
    import pytest

    from archytaszx.algebra.pathsum import PathSumUnsupported, Step
    from archytaszx.semantics.lean_pathsum import _step_line

    with pytest.raises(PathSumUnsupported):
        _step_line("left", 0, Step(rule="bsub", var=0), None)


def test_net_body_tries_the_zero_plan_after_a_failed_parity_plan() -> None:
    from archytaszx.algebra.dimension import Dim
    from archytaszx.algebra.pathsum import PathSumUnsupported
    from archytaszx.diagram.generators import Z_SPIDER
    from archytaszx.diagram.graph import Diagram, Direction, PortRef
    from archytaszx.semantics import lean_pathsum as LP

    d = Diagram()
    node = d.add_node(Z_SPIDER, input_dims=[], output_dims=[Dim(2)])
    d.set_boundary_outputs([PortRef(node, Direction.OUTPUT, 0)])

    def lift(*_a: object, **_k: object) -> None:
        raise LP._LiftRaises(None, None)  # type: ignore[arg-type]

    def parity(*_a: object, **_k: object) -> None:
        raise PathSumUnsupported("parity")

    saved = (LP._plan, LP._parity_plan, LP._zero_plan, LP._zero_body)
    LP._plan, LP._parity_plan = lift, parity  # type: ignore[assignment]
    LP._zero_plan = lambda *_a: "zero"  # type: ignore[assignment]
    LP._zero_body = lambda *_a: "body"  # type: ignore[assignment]
    try:
        assert LP.net_body(d, d.copy(), "t", []) == "body"  # type: ignore[comparison-overlap]
    finally:
        LP._plan, LP._parity_plan, LP._zero_plan, LP._zero_body = saved


@pytest.mark.parametrize(
    ("dim", "phase", "ruled"),
    [
        (4096, "{4095: 1/2}", True),
        (4096, "{4094: 1/4, 4095: 1/2}", True),
        (4096, "{1: 1/2}", False),
        (512, "{511: 1/2}", False),
    ],
)
def test_a_long_table_of_few_entries_is_written_by_them(dim: int, phase: str, ruled: bool) -> None:
    d = parse_dsl(f"a = Z(1 -> 1, literal {dim}) phase{phase}")
    text = export_net(d, d)
    assert (f"spv ([({phase[1:5]}, " in text) == ruled
    assert ("| 1 => fun v => (([0, " in text) != ruled


def test_unused_variables_of_a_stretch_are_dropped_in_one_step() -> None:
    n = lean_pathsum.ELIM_BATCH
    drops = [t for y in range(n) for t in (f".front {y}", ".elim")]
    pivot = [".front 40", ".front 41", ".hhPivot"]
    steps = [".norm", *drops[:6], *pivot, *drops[6:], ".canon 50"]
    joined = lean_pathsum._joined(steps)
    mask = sum(1 << 2 * y for y in range(n))
    assert joined == [".norm", *pivot, f".elims {hex(mask)} {n}", ".canon 50"]
    assert lean_pathsum._fac_counts(joined) == lean_pathsum._fac_counts(steps) == (n + 1, 0, 0)
    assert lean_pathsum._joined([*drops[2:], ".norm"]) == [*drops[2:], ".norm"]
