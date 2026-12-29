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

"""Ideal membership with cofactors in lean_scalar._lift, and exports of scalars written in two
ways."""

from __future__ import annotations

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.repl.commands import Session, Text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics.lean_scalar import MOST_PRIME, Om, Scalars, ScalarUnsupported, _lift


def _cyclic(n: int) -> tuple[list[sp.Symbol], list[sp.Expr]]:
    """The cyclic-n polynomial system."""
    xs = list(sp.symbols(f"x0:{n}"))
    rels = [
        sp.Add(*(sp.Mul(*(xs[(i + j) % n] for j in range(k))) for i in range(n)))
        for k in range(1, n)
    ]
    return xs, [*rels, sp.Mul(*xs) - 1]


def _top_basis_element(xs: list[sp.Symbol], rels: list[sp.Expr]) -> sp.Expr:
    """The highest-degree element of the reduced grevlex basis."""
    basis = sp.groebner(rels, *xs, order="grevlex").exprs
    return max(basis, key=lambda e: sp.Poly(e, *xs).total_degree())


def test_cyclic5_basis_element_lifts_to_cofactors() -> None:
    xs, rels = _cyclic(5)
    target = _top_basis_element(xs, rels)
    cofactors = _lift(target, rels, xs)
    assert cofactors is not None
    assert sp.expand(sum(c * r for c, r in zip(cofactors, rels, strict=True)) - target) == 0


def test_cyclic4_non_member_is_refused() -> None:
    xs, rels = _cyclic(4)
    assert _lift(xs[0], rels, xs) is None
    assert _lift(sp.Integer(1), rels, xs) is None


def _export(left: str, right: str) -> str:
    session = Session()
    session.names["lhs"], session.names["rhs"] = parse_dsl(left), parse_dsl(right)
    assert run(session, "load @lhs").ok
    assert run(session, "decide against @rhs").ok
    return "\n".join(
        b.text for b in run(session, "certificate lean notexts").blocks if isinstance(b, Text)
    )


def test_one_diagram_with_two_fractions_rewrites_the_scalar_only() -> None:
    spider = "dim d = 3\na = Z(1 -> 1, d)\nscalar "
    source = _export(spider + "1/(1+sqrt(2))", spider + "sqrt(2)-1")
    assert "theorem main_diagrams" in source
    assert source.rstrip().endswith("  rw [hc]\n\nend ArchytasZX.Export")
    pair = "dim d = 3\na = Z(1 -> 1, d)\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nscalar "
    assert "  rw [e, hc]" in _export(pair + "1/(1+sqrt(2))", spider + "sqrt(2)-1")


def test_a_root_of_large_prime_order_is_proved_by_ring_or_refused() -> None:
    order = 1_000_000_007
    scalar = f"\nscalar exp(pi*I/{order})"
    spider = "dim d = 3\na = Z(1 -> 1, d)"
    two = spider + "\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0"
    assert "theorem main_diagrams" in _export(two + scalar, spider + scalar)
    root = Om(sp.Integer(order))
    with pytest.raises(ScalarUnsupported, match=f"prime factor above {MOST_PRIME}"):
        Scalars(str, lambda s: (str(s), "ℝ"), str).prove(root**2, root)


@pytest.mark.parametrize(
    ("phase", "body"),
    [
        ("k*d^n/d^(n+1)", "((k : ℝ) * ((d : ℝ) ^ 1)⁻¹)"),
        ("k*d^(2*n)/d^(3*n)", "((k : ℝ) * ((d : ℝ) ^ n)⁻¹)"),
    ],
)
def test_a_phase_with_one_base_above_and_below_is_written_with_one_power(
    phase: str, body: str
) -> None:
    spider = f"dim d\ncount n\na = Z(1 -> 1, d^n) phase{{k: {phase}}}"
    source = _export(f"{spider}\nb = Z(1 -> 1, d^n)\nwire a.out0 -- b.in0", spider)
    assert f"  | 1 => fun k => (0) + (if k = 0 then 0 else {body})" in source


def test_an_exponent_that_is_also_a_phase_is_no_natural_power() -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import decide_equal

    left = (
        "dim d\nscalar 2^s*3^s\na = Z(1 -> 1, d) phase{1: s}\nb = Z(1 -> 1, d) phase{1: s}\n"
        "wire a.out0 -- b.in0"
    )
    right = "dim d\nscalar 6^s\na = Z(1 -> 1, d) phase{1: 2*s}"
    proof = decide_equal(parse_dsl(left), parse_dsl(right)).proof
    assert isinstance(proof, kernel.Theorem | kernel.Symbolic)
    source = kernel.lean(proof)
    assert "(s : ℝ) (opaque_1 : ℂ)" in source and "ℂ) ^ s" not in source
    assert "opaque_1 stands for the scalar 6**s" in source[: source.index("-/")]


def _power_pair(left: str, right: str, outs: int = 1) -> str:
    """The Lean refutation of ``left`` against ``right``, scalars over a node with phase ``s``."""
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.decide import sample_grid
    from archytaszx.semantics.lean_refute import export_refutation

    text = "dim d\nscalar {}\na = Z(1 -> {}, d) phase{{1: s}}"
    pair = [parse_dsl(text.format(left, 1)), parse_dsl(text.format(right, outs))]
    return export_refutation(pair[0], pair[1], sample_grid(pair[0], pair[1])[0])


@pytest.mark.parametrize(
    ("left", "right", "at"),
    [("2^s", "3^s", "s = 1/2"), ("d*2^s", "d*3^s", "d = 2, s = 1/2")],
)
def test_a_refutation_holds_the_scalars_symbols_at_one_value(
    left: str, right: str, at: str
) -> None:
    source = _power_pair(left, right)
    last = source[source.rindex("theorem main_diagrams") :]
    assert f"  the theorem is at {at}\n" in source[: source.index("-/")]
    assert "(s : ℝ)" not in source and "opaque" not in source
    assert ("(d : ℕ)" in last) == ("d =" not in at)


def test_unequal_boundaries_leave_a_power_scalar_open() -> None:
    source = _power_pair("2^s", "3^s", 2)
    last = source[source.rindex("theorem main_diagrams") :]
    assert "∀ opaque_1 opaque_2 : ℂ, ∀ (d : ℕ) (s : ℝ) (h_d : 0 < d), ¬ DEqual" in last
    assert "opaque_2 stands for the scalar 3**s" in source[: source.index("-/")]
