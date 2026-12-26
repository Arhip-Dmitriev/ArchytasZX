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

"""The Lean export of the QFT circuit, its inverse, the two in series and the shifts by a
fixed integer, over every count n and dimension d > 0; altered circuits refused."""

from __future__ import annotations

import os
import re

import pytest

from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_family
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_adder import fam_literal
from archytaszx.semantics.lean_net import check, lean_project

from .test_qft_fourier import (
    ALTERED,
    EQUAL,
    FOURIER,
    INVERSE,
    INVERSE_FOURIER,
    QFT,
    TWIDDLE,
    WIRES,
    adder,
    shift,
)

FOUND = {
    "qft": "FamQft.famQft hd n",
    "inverse": "FamInverse.famQftInverse hd n",
    "qft then inverse": "FamQftInv.famInverse hd n",
    "shift -1": "FamQftInv.famShift hd (-1) n",
    "shift 5": "FamQftInv.famShift hd (5) n",
}
"""The proof term of each pair of EQUAL that a family theorem states."""

LATE = "n*(n - 1)*(n - 2)*(n - 3)*(n - 4)*(n - 5)"
"""Zero at n = 0 .. 5 only."""


def _export(left: str, right: str, dim: str = "dim d", count: str = "n") -> str | None:
    return lean_family.export_family(
        parse_dsl(f"{dim}\n{left}"), parse_dsl(f"{dim}\n{right}"), (count,)
    )


@pytest.mark.parametrize("name", sorted(EQUAL))
def test_a_family_pair_has_its_theorem_in_both_orders(name: str) -> None:
    left, right = EQUAL[name]
    source, back = _export(left, right), _export(right, left)
    if name not in FOUND:
        assert source is None and back is None
        return
    assert source is not None and back is not None
    assert source.endswith(f"exact {FOUND[name]}\n\n{source.rsplit(chr(10), 2)[-2]}\n")
    assert f"exact ({FOUND[name]}).symm\n" in back
    assert "\naxiom " not in source + back and "sorry" not in source + back
    assert "∀ (d : ℕ), 0 < d → ∀ (n : ℕ)," in source


@pytest.mark.parametrize("dim", ["1", "2", "3"])
def test_a_family_pair_at_a_fixed_dimension(dim: str) -> None:
    for name in FOUND:
        assert _export(*EQUAL[name], dim=f"dim d = {dim}") == _export(*EQUAL[name])


def test_a_family_pair_written_with_its_sizes() -> None:
    def sized(text: str) -> str:
        return text.replace("count n\n", "count n = 3\n")

    for name in FOUND:
        left, right = EQUAL[name]
        assert sized(left) != left
        for sides in ((sized(left), sized(right)), (sized(left), right)):
            assert _export(*sides, dim="dim d = 5") == _export(left, right)
    for left, right in ALTERED.values():
        assert _export(sized(left), sized(right), dim="dim d = 5") is None


def test_a_family_pair_with_other_names() -> None:
    def named(text: str) -> str:
        return re.sub(r"\bn\b", "c", re.sub(r"\bd\b", "q", text))

    for name in FOUND:
        left, right = map(named, EQUAL[name])
        assert _export(left, right, "dim q", "c") == _export(*EQUAL[name])


@pytest.mark.parametrize("name", sorted(ALTERED))
def test_an_altered_circuit_has_no_family_theorem(name: str) -> None:
    left, right = ALTERED[name]
    assert _export(left, right) is None and _export(right, left) is None


@pytest.mark.parametrize("wrong", [f"d^(j - m - 1 - {LATE})*x*y", f"(1 + {LATE})*{TWIDDLE}"])
def test_a_twiddle_that_differs_from_six_digits_on_is_refused(wrong: str) -> None:
    assert _export(QFT.replace(TWIDDLE, wrong), FOURIER) is None
    assert _export(adder().replace("-" + TWIDDLE, f"-({wrong})"), WIRES) is None
    assert _export(INVERSE.replace("-" + TWIDDLE, f"-({wrong})"), INVERSE_FOURIER) is None
    assert _export(INVERSE.replace("-" + TWIDDLE, TWIDDLE), INVERSE_FOURIER) is None


@pytest.mark.parametrize("amount", [f"1 + {LATE}", "5/2", "n", "d", "d^n", "s"])
def test_a_shift_that_is_no_fixed_integer_is_refused(amount: str) -> None:
    assert _export(adder(f"({amount})"), shift(f"({amount})")) is None
    assert _export(adder(f"({amount})"), shift("1")) is None
    assert _export(adder("1"), shift(f"({amount})")) is None


def test_other_sizes_and_scalars_are_refused() -> None:
    assert _export(QFT, FOURIER.replace("F(d^n)", "F(d^(n + 1))")) is None
    assert _export(QFT, INVERSE_FOURIER) is None and _export(INVERSE, FOURIER) is None
    larger = INVERSE_FOURIER.replace("f1 = F(d^n)", "f1 = F(d^(n + 1))")
    assert _export(INVERSE, larger) is None
    flat = INVERSE_FOURIER.replace("F(d^n)", "F(d^(n + 1))")
    assert _export(INVERSE, flat) is None
    assert _export(QFT, FOURIER + "scalar 1/d\n") is None
    assert _export(QFT + "scalar 2\n", FOURIER + "scalar 2\n") is None


@pytest.mark.parametrize("name", sorted(FOUND))
def test_the_theorem_of_decide_is_exported_without_axioms(name: str) -> None:
    left, right = (parse_dsl("dim d\n" + text) for text in EQUAL[name])
    decision = decide_equal(left, right, max_samples=0)
    source = kernel.lean(kernel.from_decision(decision, left, right))
    assert FOUND[name] in source and "\naxiom " not in source


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(FOUND))
def test_lean_proves_the_family_exports(name: str, tmp_path: object) -> None:
    left, right = EQUAL[name]
    for i, source in enumerate((_export(left, right), _export(right, left))):
        assert source is not None
        space = re.findall(r"^namespace (\S+)$", source, re.MULTILINE)[0]
        ok, output = check(source + f"\n#print axioms {space}.main\n", f"{tmp_path}/f{i}.lean")
        assert ok, output
        assert "[propext, Classical.choice, Quot.sound]" in output
    if "shift" in name:
        wrong = re.sub(r"famShift hd \(\S+\)", "famShift hd (2)", source or "")
        assert not check(wrong, f"{tmp_path}/wrong.lean")[0]


SWAPPED_IN = {
    "twiddle sign": "qft",
    "no F": "qft",
    "no pair gates": "qft",
    "output order": "qft",
    "merge order": "qft",
    "size d^(n + 1)": "qft",
    "inverse sign": "qft then inverse",
}
"""The pair of FOUND that each altered pair is put in place of."""


def _altered(name: str) -> str:
    """The export of the true pair with the diagram literals of the altered pair ``name``."""
    left, right = EQUAL[SWAPPED_IN[name]]
    source = _export(left, right)
    assert source is not None
    for side, true, text in zip("LR", (left, right), ALTERED[name], strict=True):
        if text != true:
            literal = fam_literal(parse_dsl("dim d\n" + text), "d")
            old = re.search(
                rf"^def fam{side} : FamDiagram := .*?(?=\n\n)", source, re.MULTILINE | re.DOTALL
            )
            assert old is not None
            source = source.replace(old[0], f"def fam{side} : FamDiagram := {literal}")
    return source


@pytest.mark.parametrize("name", sorted(SWAPPED_IN))
def test_the_source_of_an_altered_circuit_differs(name: str) -> None:
    assert _altered(name) != _export(*EQUAL[SWAPPED_IN[name]])


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
@pytest.mark.parametrize("name", sorted(SWAPPED_IN))
def test_lean_refuses_an_altered_circuit(name: str, tmp_path: object) -> None:
    ok, output = check(_altered(name), f"{tmp_path}/altered.lean")
    assert not ok
    assert "error: Type mismatch" in output and "rfl" in output, output
