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

"""Lean proofs over symbolic dimensions by the verified normaliser of symbolic sums."""

from __future__ import annotations

import cmath
import itertools
import math
import os
import random
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.dimension import Dim
from archytaszx.algebra.phase import Phase, PhaseVector
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.bangbox import Mult, _mult_symbol
from archytaszx.diagram.generators import W_NODE, X_SPIDER, Z_SPIDER
from archytaszx.diagram.graph import Diagram, Direction, NodeId, PortRef
from archytaszx.repl.parser import parse_diagram
from archytaszx.semantics import kernel as K
from archytaszx.semantics import lean_net as L
from archytaszx.semantics import lean_sym as S
from archytaszx.semantics.check import compare

from .test_phase14_oracle import seeded_diagram
from .test_phase15_oracle import PROVED

PAIRS: dict[str, tuple[str, str]] = {
    "phase_fusion": (
        "a = Z(1 -> 1, d) phase {1: t}; b = Z(1 -> 1, d) phase {1: s}; wire a.out0 -- b.in0",
        "a = Z(1 -> 1, d) phase {1: t + s}",
    ),
    "x_fusion": (
        "a = X(1 -> 1, d) phase {1: t}; b = X(1 -> 1, d) phase {2: 1/3}; wire a.out0 -- b.in0",
        "a = X(1 -> 1, d) phase {1: t, 2: 1/3}",
    ),
    "fourier": (
        (
            "a = F(d); b = F(d); c = F(d); e = F(d); wire a.out0 -- b.in0; "
            "wire b.out0 -- c.in0; wire c.out0 -- e.in0"
        ),
        "a = Z(1 -> 1, d)",
    ),
    "triangle": ("a = T(d); b = Ti(d); wire a.out0 -- b.in0", "a = Z(1 -> 1, d)"),
    "two_dims": ("a = Z(1 -> 1, d); b = X(1 -> 1, e)", "a = Z(1 -> 1, d); b = Z(1 -> 1, e)"),
    "literal": (
        "a = X(1 -> 1, literal 3); b = X(1 -> 1, literal 3); wire a.out0 -- b.in0",
        "a = X(1 -> 1, literal 3)",
    ),
    "phase_rule": (
        (
            "a = Z(1 -> 1, d) phase {k: k/d}; b = Z(1 -> 1, d) phase {k: k^2/d}; "
            "wire a.out0 -- b.in0"
        ),
        "a = Z(1 -> 1, d) phase {k: (k + k^2)/d}",
    ),
}

CATALOGUE = ("bialgebra_4", "bialgebra_5", "bialgebra_6", "boxed_fusion", "two_index_fusion")

D = Dim.symbol("d")


def _loop(g: Diagram, fused: bool) -> list[NodeId]:
    """A closed Z loop worth ``d``: a state into an effect, or one legless spider."""
    if fused:
        return [g.add_node(Z_SPIDER, [], [], phase=PhaseVector(D))]
    a = g.add_node(Z_SPIDER, [], [D])
    b = g.add_node(Z_SPIDER, [D], [])
    g.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
    return [a, b]


def _boxed(fused: bool, shape: str) -> Diagram:
    """A wire beside two boxed loops: nested, side by side, or nested in one symbol."""
    g = Diagram()
    w = g.add_node(Z_SPIDER, [D], [D])
    g.set_boundary_inputs([PortRef(w, Direction.INPUT, 0)])
    g.set_boundary_outputs([PortRef(w, Direction.OUTPUT, 0)])
    p, q = _loop(g, fused), _loop(g, fused)
    if shape == "two":
        g.add_bang_box(Mult("n"), node_scope=frozenset(p))
        g.add_bang_box(Mult.symbol("m") + 1, node_scope=frozenset(q))
    else:
        outer = g.add_bang_box(Mult("n"), node_scope=frozenset(p + q))
        g.add_bang_box(
            Mult("m" if shape == "nested" else "n"), node_scope=frozenset(q), parent=outer
        )
    return g


def _x_port(fused: bool) -> Diagram:
    """An X spider whose output a port box replicates, its input fed through another X."""
    g = Diagram()
    x = g.add_node(X_SPIDER, [D], [D], phase=PhaseVector(D, {1: Phase.turns(sp.Rational(1, 3))}))
    if fused:
        g.set_boundary_inputs([PortRef(x, Direction.INPUT, 0)])
    else:
        y = g.add_node(X_SPIDER, [D], [D])
        g.add_wire(PortRef(y, Direction.OUTPUT, 0), PortRef(x, Direction.INPUT, 0))
        g.set_boundary_inputs([PortRef(y, Direction.INPUT, 0)])
    ref = PortRef(x, Direction.OUTPUT, 0)
    g.set_boundary_outputs([ref])
    g.add_bang_box(Mult("k"), port_scope=frozenset({ref}))
    return g


def _w_port(fed: bool) -> Diagram:
    """A W node whose second output a port box replicates, its input fed through a Z wire."""
    g = Diagram()
    w = g.add_node(W_NODE, [D], [D, D])
    if fed:
        z = g.add_node(Z_SPIDER, [D], [D])
        g.add_wire(PortRef(z, Direction.OUTPUT, 0), PortRef(w, Direction.INPUT, 0))
        g.set_boundary_inputs([PortRef(z, Direction.INPUT, 0)])
    else:
        g.set_boundary_inputs([PortRef(w, Direction.INPUT, 0)])
    g.set_boundary_outputs([PortRef(w, Direction.OUTPUT, 0), PortRef(w, Direction.OUTPUT, 1)])
    g.add_bang_box(Mult("n"), port_scope=frozenset({PortRef(w, Direction.OUTPUT, 1)}))
    return g


def _scaled_family(boxed: bool) -> Diagram:
    """A wire beside n boxed loops, or beside the scalar d^n."""
    g = Diagram()
    w = g.add_node(Z_SPIDER, [D], [D])
    g.set_boundary_inputs([PortRef(w, Direction.INPUT, 0)])
    g.set_boundary_outputs([PortRef(w, Direction.OUTPUT, 0)])
    if boxed:
        g.add_bang_box(Mult("n"), node_scope=frozenset(_loop(g, False)))
    else:
        power = sp.Symbol("d", integer=True, positive=True) ** _mult_symbol("n")
        g.multiply_scalar(Scalar.from_dim(Dim.from_sympy(power)))
    return g


def _with_two(g: Diagram) -> Diagram:
    g.multiply_scalar(Scalar.rational(2))
    return g


def _with_pi(g: Diagram) -> Diagram:
    g.multiply_scalar(Scalar(sp.pi))
    return g


def _mixed_legs() -> Diagram:
    """A spider whose legs have dimensions d^p and d^q, one of them capped."""
    g = Diagram()
    p, q = D ** Dim.symbol("p"), D ** Dim.symbol("q")
    a = g.add_node(Z_SPIDER, [], [p, q])
    b = g.add_node(Z_SPIDER, [p], [])
    g.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
    g.set_boundary_outputs([PortRef(a, Direction.OUTPUT, 1)])
    return g


def _integer_phase(phased: bool) -> Diagram:
    """A qutrit state with an integer-symbol phase, or without it."""
    g = Diagram()
    j = Phase(sp.Symbol("j", integer=True))
    n = g.add_node(
        Z_SPIDER,
        [],
        [Dim.concrete(3)],
        phase=PhaseVector(Dim.concrete(3), {1: j}) if phased else None,
    )
    g.set_boundary_outputs([PortRef(n, Direction.OUTPUT, 0)])
    return g


BUILT: dict[str, Callable[[], tuple[Diagram, Diagram]]] = {
    "nested_boxes": lambda: (_boxed(False, "nested"), _boxed(True, "nested")),
    "two_multiplicities": lambda: (_boxed(False, "two"), _boxed(True, "two")),
    "nested_one_symbol": lambda: (_boxed(False, "same"), _boxed(True, "same")),
    "x_port_box": lambda: (_x_port(False), _x_port(True)),
    "integer_phase": lambda: (_integer_phase(True), _integer_phase(False)),
    "w_port_box": lambda: (_w_port(True), _w_port(False)),
    "scalar_power": lambda: (_scaled_family(True), _scaled_family(False)),
    "shared_opaque": lambda: (
        _with_pi(parse_diagram(PAIRS["phase_fusion"][0])),
        _with_pi(parse_diagram(PAIRS["phase_fusion"][1])),
    ),
    "opaque_ratio": lambda: (
        _with_pi(_with_two(parse_diagram(PAIRS["phase_fusion"][0]))),
        _with_two(_with_pi(parse_diagram(PAIRS["phase_fusion"][1]))),
    ),
    "mixed_legs": lambda: (_mixed_legs(), _mixed_legs()),
}


def _pair(name: str) -> tuple[Diagram, Diagram]:
    if name in PAIRS:
        left, right = PAIRS[name]
        return parse_diagram(left), parse_diagram(right)
    if name in BUILT:
        return BUILT[name]()
    return PROVED[name]()


def _source(name: str) -> str:
    return S.export_symbolic(*_pair(name))


@pytest.mark.parametrize("name", [*CATALOGUE, *PAIRS, *BUILT])
def test_states_and_proves_the_equality(name: str) -> None:
    source = _source(name)
    assert "theorem main" in source and "equal_sym" in source and "decide +kernel" in source
    assert "sorry" not in source and "\naxiom " not in source


def test_phases_are_quantified_and_floored() -> None:
    source = _source("phase_fusion")
    assert "theorem main (d : ℕ) (t : ℝ) (s : ℝ) (h_d : 2 ≤ d)" in source


def test_a_family_is_proved_by_induction() -> None:
    source = _source("boxed_fusion")
    assert "∀ m : ℕ, Equal ((F d).env (ksOf [m])) 1 N0 1 N1" in source
    assert "Equal.of_split_at" in source and ("symCheck" in source or "equal_symS" in source)


def test_port_boxes_step_by_the_port_lemma() -> None:
    for name in ("two_index_fusion", "x_port_box"):
        source = _source(name)
        assert "Equal.of_port_at" in source and "Spec.portOK_struct" in source


def test_boxed_diagrams_are_bridged_in_linear_time() -> None:
    source = _source("nested_boxes")
    for d in ("D0", "D1"):
        assert f"theorem {d}_bb : BBridge.bridgeB " in source
        assert f"theorem {d}_ok : {d}.FamOK FC " in source
    assert source.count(" := (BBridge.bridgeB_ok ") == 4
    assert "FamOK FC 2 := by decide" not in source


def test_family_diagrams_take_positive_dimensions() -> None:
    source = _source("x_port_box")
    assert "(Fpos d (by omega : 0 < d))\n" in source and "(Fpos d h_d)" not in source


def test_the_key_order_mirror_tells_slot_orders_apart() -> None:
    m0 = L._BoxedMirror(
        [(5, [0], []), (6, [0], []), (12, [0], []), (13, [0], [])],
        [],
        [(5, True, 0), (6, True, 0), (12, True, 0), (13, True, 0)],
        [],
        [(0, 0, None, [6, 13], [])],
    )
    m1 = L._BoxedMirror(
        [(0, [0, 0], []), (1, [0, 0], [])],
        [],
        [(0, True, 0), (0, True, 1), (1, True, 0), (1, True, 1)],
        [],
        [(0, 0, None, [], [(0, True, 1)]), (1, 0, None, [], [(1, True, 1)])],
    )
    assert m0.key_sig() == [([], []), ([], [0]), ([], []), ([1], [])]
    assert m1.key_sig() == [([], []), ([], [0]), ([], []), ([], [0])]
    assert m0.bnd_data(lambda x: x) == m1.bnd_data(lambda x: x)


def test_every_multiplicity_is_inducted_on() -> None:
    source = _source("two_multiplicities")
    assert "∀ n m : ℕ, Equal ((F d).env (ksOf [n, m, (1 + m)]))" in source
    assert source.count("\n  induction ") == 2


def test_nested_boxes_of_one_symbol_get_one_value() -> None:
    source = _source("nested_one_symbol")
    assert "∀ n : ℕ, Equal ((F d).env (ksOf [n, n]))" in source


def test_new_shapes_take_their_lemmas() -> None:
    assert "rule_ex" in _source("phase_rule")
    assert "Equal.of_port_at" in _source("w_port_box")
    assert "Equal.congr_s" in _source("scalar_power")
    assert "Equal.smul" in _source("shared_opaque")


def test_a_dimension_constraint_is_a_hypothesis() -> None:
    source = _source("mixed_legs")
    assert "(hc0 : (d ^ p) = (d ^ q))" in source
    assert "assumes the dimension constraints" in source.split("-/")[0]


def test_a_theorem_falls_back_to_the_normaliser(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics.decide import decide_equal

    left, right = _pair("phase_fusion")
    theorem = K.from_decision(decide_equal(left, right), left, right)

    def refuse(*_args: object, **_kw: object) -> str:
        raise L.NetUnsupported("no lemma")

    monkeypatch.setattr(L, "export", refuse)
    assert "verified normaliser" in K.lean(theorem).split("-/")[0]


def test_a_long_chain_translates_without_recursion() -> None:
    k = 1500
    spiders = "; ".join(f"a{i} = Z(1 -> 1, d)" for i in range(k))
    wires = "; ".join(f"wire a{i}.out0 -- a{i + 1}.in0" for i in range(k - 1))
    g = parse_diagram(f"{spiders}; {wires}")
    assert "theorem" in S.export_symbolic(g, g.copy())


def test_a_failing_proof_builder_leaves_the_verdict(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.semantics import certify_decision
    from archytaszx.semantics.decide import EqualityVerdict, decide_equal

    def deep(*_args: object, **_kw: object) -> None:
        raise RecursionError("maximum recursion depth exceeded")

    monkeypatch.setattr(certify_decision, "decision_proof", deep)
    left, right = _pair("phase_fusion")
    decision = decide_equal(left, right)
    assert decision.verdict is EqualityVerdict.EQUAL_UNCERTIFIED
    assert "RecursionError" in decision.reason


def test_integer_phase_symbols_drop_whole_turns() -> None:
    source = _source("integer_phase")
    assert "(p_j : ℤ)" in source and "phC_den_int" in source


def test_a_box_meeting_a_wire_is_refused() -> None:
    g = Diagram()
    a, _ = _loop(g, False)
    g.add_bang_box(Mult("n"), node_scope=frozenset({a}))
    with pytest.raises(L.NetUnsupported, match="spider meeting the node box has no boundary"):
        S.export_symbolic(g, g.copy())


def test_unequal_diagrams_have_no_proof() -> None:
    left, right = parse_diagram("a = Z(0 -> 1, d)"), parse_diagram("a = X(0 -> 1, d)")
    with pytest.raises(L.NetUnsupported, match="normal forms"):
        S.export_symbolic(left, right)
    with pytest.raises(K.KernelError, match="no symbolic proof"):
        K.symbolic(left, right)


def test_a_missing_scalar_is_caught() -> None:
    left, right = PROVED["bialgebra_4"]()
    right = right.copy()
    right.multiply_scalar(right.scalar.__class__.rational(2))
    with pytest.raises(L.NetUnsupported):
        S.export_symbolic(left, right)


def test_kernel_artefact_carries_the_source() -> None:
    left, right = PROVED["bialgebra_5"]()
    sym = K.symbolic(left, right)
    assert K.lean(sym) == sym.source


# the mirror against numeric contraction


def _value(t: S.STm, dims: list[int], nu: dict[int, int]) -> complex:
    """A term's value by enumeration."""

    def dm(m: S.DMon) -> int:
        return S.dm_den(m, lambda i: dims[i] if i < len(dims) else 1)

    def poly(p: S.IPoly, env: dict[int, int]) -> int:
        out = 0
        for mon, c in p:
            v = c
            for x in mon:
                v *= env[x]
            out += v
        return out

    c = t[0]
    coef = complex(float(c[0])) * cmath.exp(2j * cmath.pi * float(c[1]))
    for i, k in enumerate(c[2]):
        coef *= (dims[i] ** 0.5) ** k
    for x in c[3]:
        coef *= x**0.5
    for a, m in c[5]:
        coef *= math.gcd(abs(a), dm(m))
    assert not c[4]
    total = 0j
    ranges = [range(dm(m)) for _, m in t[1]]
    for values in itertools.product(*ranges):
        env = dict(nu)
        env.update({x: v for (x, _), v in zip(t[1], values, strict=True)})
        body = 1 + 0j
        for m, p in t[2]:
            body *= 1 if poly(p, env) % dm(m) == 0 else 0
        for m, p in t[3]:
            body *= cmath.exp(2j * cmath.pi * poly(p, env) / dm(m))
        total += body
    return coef * total


def _ex_value(e: list[S.STm], dims: list[int], nu: dict[int, int]) -> complex:
    return sum((_value(t, dims, nu) for t in e), 0j)


@pytest.mark.parametrize("seed", range(12))
def test_the_mirror_keeps_the_value(seed: int) -> None:
    diagram = seeded_diagram(seed)
    if diagram is None:
        pytest.skip("no diagram")
    ex = S._SymExport(diagram, diagram, None, {})
    nodes, internal, bnd = ex.net(ex.a.net)
    e = S.tr_net(ex.fl, ex.dtf, ex.ptf, dict(ex.out.labs), nodes, internal)
    assert e is not None
    nf = list(S.nf_ex(ex.fl, e))
    rng = random.Random(seed)
    for d in (2, 3):
        nu = {b: rng.randrange(d) for b in bnd}
        assert abs(_ex_value(e, [d], nu) - _ex_value(nf, [d], nu)) < 1e-6


@pytest.mark.parametrize("src", ["b = B(literal 2, literal 3)", "s = S(literal 2, literal 3)"])
def test_binders_and_splitters_are_deltas(src: str, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(S, "BS_NODES", True)
    diagram = parse_diagram(src)
    ex = S._SymExport(diagram, diagram, None, {})
    nodes, internal, bnd = ex.net(ex.a.net)
    assert S.net_chk(ex.fl, ex.dtf, ex.ptf, dict(ex.out.labs), ex.ix, nodes, internal, bnd)
    e = S.tr_net(ex.fl, ex.dtf, ex.ptf, dict(ex.out.labs), nodes, internal)
    assert e is not None
    kind, os, is_, _dim, _ph = nodes[0]
    k, a, b = (os[0], *is_) if kind == "B" else (is_[0], *os)
    for va in range(2):
        for vb in range(3):
            for vk in range(6):
                want = 1 if vk == 3 * va + vb else 0
                assert abs(_ex_value(e, [], {k: vk, a: va, b: vb}) - want) < 1e-9


def test_the_translation_is_the_tensor() -> None:
    left, right = PROVED["bialgebra_4"]()
    assert compare(left, right, {"d": 3}).matched
    ex = S._SymExport(left, right, None, {})
    for lnet, scalar in ((ex.a.net, ex.s0), (ex.b.net, ex.s1)):
        nodes, internal, _ = ex.net(lnet)
        e = S.tr_net(ex.fl, ex.dtf, ex.ptf, dict(ex.out.labs), nodes, internal)
        assert e is not None and scalar is not None
        values = [_ex_value(S.ex_mul(scalar, e), [3], {0: v}) for v in range(3)]
        if lnet is ex.a.net:
            first = values
        else:
            assert all(abs(a - b) < 1e-9 for a, b in zip(first, values, strict=True))
    assert S.rnorm(Fraction(1), Fraction(3, 4)) == (Fraction(-1), Fraction(1, 4))


def _lin(c: int, *terms: tuple[int, int]) -> S.IPoly:
    """``c + Sum a x`` as an IPoly."""
    out = S.ip_c(c)
    for x, a in terms:
        out = S.ip_add(out, S.ip_smul(a, S.ip_v(x)))
    return out


@pytest.mark.parametrize(
    "delta",
    [
        _lin(11, (0, -10), (5, -1)),
        _lin(13, (0, 10), (5, 1)),
        _lin(20, (0, 10), (5, 1)),
        _lin(0, (0, 10), (1, -10), (5, -1), (6, 1)),
    ],
)
def test_a_digit_split_keeps_the_value(delta: S.IPoly) -> None:
    one = S.of_q(1)
    ten = (10, ())
    t: S.STm = (one, ((5, ten), (6, ten)), (((100, ()), delta),), (((10, ()), _lin(0, (5, 3))),))
    split = S.split_step(t)
    assert split is not None and len(split[2]) == 2
    for x0, x1 in itertools.product(range(-3, 13), range(0, 10, 3)):
        nu = {0: x0, 1: x1}
        assert abs(_value(t, [], nu) - _value(split, [], nu)) < 1e-9


def _residual() -> list[S.STm]:
    """``[x0 = 1 mod 4] w4^(x1) + [x0 = 1 mod 4] w4^(x1 + 2) + [x0 = x1 mod 4] - [x0 = x1 mod
    4]``: zero, the first two terms by the cycle of p = 2."""
    four = (4, ())
    pin = ((four, _lin(-1, (0, 1))),)
    return [
        (S.of_q(1), (), pin, ((four, _lin(0, (1, 1))),)),
        (S.of_q(1), (), pin, ((four, _lin(2, (1, 1))),)),
        (S.of_q(1), (), ((four, _lin(0, (0, 1), (1, -1))),), ()),
        (S.of_q(-1), (), ((four, _lin(0, (0, 1), (1, -1))),), ()),
    ]


def test_a_sum_free_residual_gets_a_cycle_certificate() -> None:
    got = S.fz_cert(_residual())
    assert got is not None
    n, (pv, vs, rows) = got
    assert n == 4 and pv == (0,) and vs == (1,)
    assert all(p == 2 for _vv, _k, p, _a, _q in rows)
    assert S.fz_cert(_residual()[:1]) is None


def _pinned_out() -> list[S.STm]:
    """``Σ_{x5 < 3} [x5 = -1 mod 3] [x5 = -2 mod 3]``: zero, the pin of x5 failing the second
    delta, with no label to split."""
    three = (3, ())
    dels = ((three, _lin(1, (5, 1))), (three, _lin(2, (5, 1))))
    return [(S.of_q(1), ((5, three),), dels, ())]


def test_rg_cert_accepts_a_residual_with_no_label_to_split() -> None:
    got = S.rg_cert(_pinned_out(), {})
    assert got is not None
    assert got[1] == () and got[2] == ((0, S._NO_CERT),)


def test_rg_cert_accepts_a_residual_pinned_by_its_last_unit_of_fuel(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(S, "RG_FUEL", 1)
    got = S.rg_cert(_pinned_out(), {})
    assert got is not None and got[0] == 1


def test_a_rational_table_is_matched_by_ptok() -> None:
    from types import SimpleNamespace

    nums = [0, 2, 1, 14] + [0] * 61
    me = SimpleNamespace(out=SimpleNamespace(phase_tables={1: (nums, 14)}))
    row = [(1, S.ph_c(Fraction(1, 7), []), sp.S(0)), (2, S.ph_c(Fraction(15, 14), []), sp.S(0))]
    assert S._SymExport.tab_row(me, 1, row)  # type: ignore[arg-type]
    assert not S._SymExport.tab_row(me, 1, row[:1])  # type: ignore[arg-type]
    assert not S._SymExport.tab_row(me, 0, row)  # type: ignore[arg-type]


# Lean


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib"))


needs_lean = pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")


def test_mct_raises_the_power_limit_from_256_controls() -> None:
    assert "exponentiation.threshold" not in S.mct_env("E", 255)
    assert "exponentiation.threshold 257 in norm_num" in S.mct_env("E", 256)


@needs_lean
def test_lean_proves_the_mct_phase_past_the_power_limit(tmp_path: Path) -> None:
    source = ["import ArchytasZX.McxEvery", "namespace ArchytasZX"]
    for n in (255, 256, 600):
        line = next(x for x in S.mct_env("E", n).splitlines() if x.startswith("  hφ := "))
        source += [
            f"namespace T{n}",
            "noncomputable def Φ : ℕ → ℕ → ℝ",
            f"  | 3 => fun k => if k = {2 ** (n + 1) - 1} then ((1 : ℝ) / 2) else 0",
            "  | _ => fun _ => 0",
            "noncomputable def E : Env := { dimv := fun _ => 2, phase := Φ, labs := [] }",
            f"theorem hφ : ∀ m, E.phase 3 m = if m = 2 ^ ({n} + 1) - 1 then 1 / 2 else 0 :=",
            line.removeprefix("  hφ :="),
            f"end T{n}",
        ]
    source.append("end ArchytasZX")
    passed, message = L.check("\n".join(source), str(tmp_path / "mct.lean"))
    assert passed, message


@needs_lean
def test_lean_decides_a_cycle_certificate(tmp_path: Path) -> None:
    got = S.fz_cert(_residual())
    assert got is not None
    source = "\n".join(
        [
            "import ArchytasZX.SymFourier",
            "open ArchytasZX.Sym",
            f"def R : List STm := {S._lean_ex(_residual())}",
            f"def C : FzCert := {S._lean_cert(got[1])}",
            f"theorem fz : fzOK {got[0]} C R = true := by decide +kernel",
            "theorem zero (ρ : Val) (hρ : ρ.OK) (ν : ℕ → ℤ) : exDen ρ ν R = 0 :=",
            f"  fz_zero ρ hρ {got[0]} C R fz ν",
        ]
    )
    passed, message = L.check(source, str(tmp_path / "fz.lean"))
    assert passed, message


@needs_lean
def test_lean_decides_a_range_certificate_with_no_split(tmp_path: Path) -> None:
    got = S.rg_cert(_pinned_out(), {})
    assert got is not None
    source = "\n".join(
        [
            "import ArchytasZX.SymRange",
            "open ArchytasZX.Sym",
            f"def R : List STm := {S._lean_ex(_pinned_out())}",
            f"def C : RgCert := {S._lean_rg(got)}",
            "theorem rg : rgOK C R = true := by decide +kernel",
        ]
    )
    passed, message = L.check(source, str(tmp_path / "rg.lean"))
    assert passed, message


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize("name", [*CATALOGUE, *PAIRS, *BUILT])
def test_lean_checks_the_equality(name: str, tmp_path: Path) -> None:
    source = _source(name) + "\n#print axioms ArchytasZX.Export.main\n"
    passed, message = L.check(source, str(tmp_path / f"{name}.lean"))
    assert passed, message
    assert "[propext, Classical.choice, Quot.sound]" in message


_ZP_LEFT = """
dim d
pq = Zp(1 -> 1, d) phase{x, y: C*x*y/d}
inputs pq.in0
outputs pq.out0
"""

_ZP_RIGHT = """
dim d
f = F(d)
scalar sqrt(d)
inputs f.in0
outputs f.out0
"""


def test_a_pair_phase_exports_as_one_zp_node() -> None:
    from archytaszx.repl.parser import parse_dsl

    src = S.export_symbolic(
        parse_dsl(_ZP_LEFT.replace("C", "1")), parse_dsl(_ZP_RIGHT), "zp_fourier"
    )
    assert ".ZP 0 0 (1)" in src
    with pytest.raises(L.NetUnsupported):
        S.export_symbolic(parse_dsl(_ZP_LEFT.replace("C", "2")), parse_dsl(_ZP_RIGHT), "zp_bad")


def test_a_symbolic_binder_is_a_character_sum() -> None:
    terms = S.bs_term((1, (1,)), (1, (0, 1)), 2, 0, 1, 9)
    assert terms is not None and len(terms) == 1
    assert terms[0][1] == ((9, (1, (1, 1))),)


def test_a_radix_adder_cancels_by_symbolic_modulus_steps() -> None:
    from typing import cast

    from archytaszx.semantics import kernel, lemmas

    th = cast(kernel.Theorem, lemmas.proved(lemmas.RADIX_ADD))
    src = S.export_symbolic(th.lhs, th.rhs, "radix_add_sym")
    assert ("symCheckD DGC" in src and "equal_symD" in src) or (
        "dgOK FL DGC" in src and "equal_symSD" in src
    )
    assert "DgOp.pchar" in src and "DgOp.dsplit" in src


def test_a_split_delta_needs_a_small_remainder() -> None:
    q = S.unit_d(2)
    big = S.dm_mul((1, (1,)), q)
    v = S.dvar(2)
    f = (big, (((0, v), 1), ((1,), 1), ((5,), -1)))
    t = (S.of_q(1), (), (f,), ())
    r = ((1, q), (5, q))
    got = S.op_split(r, 0, 2, t)
    assert got is not None
    assert got[2] == ((q, (((1,), 1), ((5,), -1))), ((1, (1,)), (((0,), 1),)))
    f2 = (big, (((0, v), 1), ((1,), 1), ((5,), 1)))
    assert S.op_split(r, 0, 2, (S.of_q(1), (), (f2,), ())) is None


def test_compact_check_restores_the_node_setting_on_a_refusal() -> None:
    import types

    import pytest

    from archytaszx.semantics import lean_sym
    from archytaszx.semantics.lean_net import NetUnsupported

    def refuse(*_args: object) -> bool:
        raise NetUnsupported("refused")

    fake: Any = types.SimpleNamespace(rules=[1], pt=[2], cp_rows={}, rx=[], brief=False)
    fake.compact_rules = lambda: True
    fake._compact_run = lambda args: lean_sym._SymExport._compact_run(fake, args)
    args: tuple[Any, ...] = (None,) * 5 + (([], [], None),) * 2 + (None,) * 2
    saved = (lean_sym.sym_check, lean_sym.fold_steps)
    lean_sym.sym_check, lean_sym.fold_steps = refuse, lambda *_a: []  # type: ignore[assignment]
    try:
        with pytest.raises(NetUnsupported):
            lean_sym._SymExport.compact_check(fake, args)
    finally:
        lean_sym.sym_check, lean_sym.fold_steps = saved
    assert lean_sym._BS_ON is False
    assert fake.rules == [1] and fake.pt == [2]


def test_a_chunked_table_without_a_rule_is_read_by_tab_phc() -> None:
    import types

    from archytaszx.semantics import lean_sym
    from archytaszx.semantics.lean_net import TABLE_CHUNK

    size, den = TABLE_CHUNK + 33, 289
    nums = [j % den for j in range(size)]
    row = [(j, S.ph_c(Fraction(n, den), []), sp.Rational(n, den)) for j, n in enumerate(nums) if n]
    out = types.SimpleNamespace(phase_tables={1: (nums, den)}, table_names={tuple(nums): "PT0"})
    fake: Any = types.SimpleNamespace(out=out, rules=[None, None], cp_rows={})
    fake.tab_row = lambda p, r, chunked=False: lean_sym._SymExport.tab_row(fake, p, r, chunked)
    text = lean_sym._SymExport.ph_proof(fake, 1, row, "E", "ρ", "GS")
    assert f"exact tab_phC ρ PT0 {TABLE_CHUNK} " in text, text[:300]
    assert "by_cases" not in text


def test_a_compact_table_is_checked_from_its_data_not_its_stored_entries() -> None:
    from archytaszx.semantics import lean_sym

    q = (2, 784, 783, 28)
    assert lean_sym.cp_n(q) == 784 and lean_sym.cp_n((1, 5, 2, 7)) == 7
    assert lean_sym.cp_chk((784, ()), q, 0, (), ())
    assert not lean_sym.cp_chk((785, ()), q, 0, (), ())
    row: Any = lean_sym.PhRow([(1, None)])
    row.rule = (lean_sym.CP_MARK, q)
    assert lean_sym.node_chk([], lambda _i: (784, ()), lambda _p: row, 0, 0)
    assert not lean_sym.node_chk([], lambda _i: (100, ()), lambda _p: row, 0, 0)


def test_a_compact_table_without_a_packed_table_gets_its_closed_form() -> None:
    import types

    from archytaszx.semantics import lean_sym

    q = (2, 9, 8, 3)
    ents = {j: sp.Rational(lean_sym.cp_num(q, j) % 9, 9) for j in range(9)}
    ents = {j: v for j, v in ents.items() if v}
    out = types.SimpleNamespace(
        phases=["fun k => 0", "fun k => old"],
        phase_specs=[({}, None), (ents, None)],
        phase_tables={},
        table_names={},
        table_defs=[],
    )
    fake: Any = types.SimpleNamespace(out=out, cp_rows={1: (9, q)})
    fake.cp_exact = lambda p, big_d, qq: lean_sym._SymExport.cp_exact(fake, p, big_d, qq)
    assert fake.cp_exact(1, 9, q)
    assert not fake.cp_exact(1, 9, (2, 9, 7, 3))
    lean_sym._SymExport.cp_closed(fake)
    assert fake.cp_forms == {1: f"(fun k => {lean_sym.cp_text(9, q)})"}
    assert "old" not in out.phases[1]
    out.phase_specs[1] = (ents, sp.Integer(1))
    assert not fake.cp_exact(1, 9, q)


def _scaled(scalar: str) -> str:
    """The normaliser export of a spider fusion under ``scalar``."""
    from archytaszx.repl.parser import parse_diagram

    left = f"""dim d
a = Z(0 -> 1, d)
b = Z(1 -> 2, d)
wire a.out0 -- b.in0
outputs b.out0, b.out1
scalar {scalar}"""
    right = f"dim d\nc = Z(0 -> 2, d)\nscalar {scalar}"
    return S.export_symbolic(parse_diagram(left), parse_diagram(right))


@pytest.mark.parametrize(
    ("scalar", "extra"),
    [
        ("3^(1/2)*I/2*d^(1/2)", True),
        ("1+I*d", True),
        ("I", False),
        ("3^(1/2)*d^(1/2)", False),
        ("I*d+I*d^2", False),
        ("I*d+exp(2*pi*I/8)*d", False),
    ],
)
def test_a_scalar_with_i_and_a_size_gets_the_closing_step(scalar: str, extra: bool) -> None:
    steps = [x for x in _scaled(scalar).splitlines() if x.startswith("  simp (disch := decide)")]
    assert len(steps) == 2
    assert all(x.endswith(S._CLOSE_OR) is extra for x in steps)


@pytest.mark.slow
@needs_lean
@pytest.mark.parametrize(
    "scalar",
    [
        "1/2*I*d^(1/2)",
        "3^(1/2)*I*d^(1/2)",
        "1/2*2^(1/2)*I*d^(1/2)",
        "I*d+d^2+1",
        "I*d+exp(6*pi*I/8)*d",
        "I*d+exp(2*pi*I/5)^2+exp(2*pi*I/5)",
        "I*d^(1/2)*exp(2*pi*I/d)",
        "exp(2*pi*I/3+2*pi*I/d)",
    ],
)
def test_lean_accepts_a_scalar_with_i_or_a_root_of_a_size(scalar: str, tmp_path: Path) -> None:
    ok, message = L.check(_scaled(scalar), str(tmp_path / "scaled.lean"))
    assert ok, message
