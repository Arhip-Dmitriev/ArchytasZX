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

"""The proof kernel: theorems from certificates, refusals, and the Lean 4 export."""

from __future__ import annotations

import itertools
import os
import re
import shutil
import subprocess
from dataclasses import replace

import pytest

from archytaszx.diagram.generators import X_SPIDER, GeneratorType
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import Outcome, Session, Text, run
from archytaszx.semantics import kernel as K
from archytaszx.semantics.certificate import Certificate, Derivation, DerivationKind
from archytaszx.semantics.lean_net import check, lean_project
from archytaszx.semantics.prove import prove

from .test_phase15_oracle import boxed_state_copy
from .test_prove import _certificate, _two_sided
from .test_rules_library_phase11 import identity_chain


def test_theorem_needs_the_kernel() -> None:
    d = _certificate().start
    with pytest.raises(K.KernelError):
        K.Theorem(object(), d, d, K.Inference("refl"))


def test_step_sequence_and_two_sided_proofs() -> None:
    one = K.check(_certificate())
    assert one.axioms() == ["spider_fusion", "spider_fusion"]
    two = K.check(_two_sided())
    assert K.check(_two_sided()).size() == two.size()
    assert "identity_removal" in two.axioms()


def test_induction_proof() -> None:
    induction = prove(*boxed_state_copy()).induction
    assert induction is not None
    theorem = K.check(induction)
    assert theorem.inference.kind == "induction" and theorem.variables == ("n",)
    with pytest.raises(K.KernelError):
        K.check(replace(induction, region=frozenset()))
    with pytest.raises(K.KernelError):
        K.check(replace(induction, base=induction.step))


def test_trans_needs_equal_middles() -> None:
    a = K.check(_certificate())
    with pytest.raises(K.KernelError, match="middle"):
        K.trans(a, a)
    assert K.trans(a, K.symm(a)).rhs is a.lhs


def test_induction_certificates_are_refused() -> None:
    d = _certificate().start
    cert = Certificate(Derivation(DerivationKind.STEP_SEQUENCE, d, d))
    assert K.check(cert).inference.kind == "refl"
    with pytest.raises(K.KernelError):
        K.check("proof")


def test_contraction_checks_the_symbolic_contractions() -> None:
    """Equal sides give a contraction theorem with an opaque axiom; unequal ones are refused."""
    chained = K.check(_certificate())
    theorem = K.contraction(chained.lhs, chained.rhs)
    assert theorem.inference.kind == "contraction"
    assert "axiom contraction1 :" in K.lean(theorem, semantic=False)
    with pytest.raises(K.KernelError, match="contractions differ"):
        K.contraction(chained.lhs, K.check(_two_sided()).lhs)


def test_a_doubled_decision_gives_the_doubled_theorem() -> None:
    """A DOUBLED decision proves its doubled pair, from the originals or the pair itself."""
    import archytaszx.diagram.mixed as M
    from archytaszx.semantics.decide import DecisionMethod, decide_equal

    left, right = M.compose(M.dephase(2), M.dephase(2)), M.dephase(2)
    decision = decide_equal(left, right)
    assert decision.method is DecisionMethod.DOUBLED and decision.doubled is not None
    for pair in ((left, right), decision.doubled):
        theorem = K.from_decision(decision, *pair)
        assert theorem.lhs is decision.doubled[0] and theorem.rhs is decision.doubled[1]
    with pytest.raises(K.KernelError, match="not the doubling"):
        K.from_decision(decision, right, left)


def _declared(source: str) -> set[str]:
    return set(re.findall(r"^(?:axiom|theorem) (\w+)", source, re.MULTILINE))


@pytest.mark.parametrize("make", [_certificate, _two_sided])
def test_lean_chain_opaque(make: object) -> None:
    source = K.lean(K.check(make()), semantic=False)  # type: ignore[operator]
    assert source.startswith("/-") and "namespace ArchytasZX" in source
    assert "axiom Diagram : Type" in source and "theorem main :" in source
    used = set(re.findall(r"\b((?:ax|iso|d)\d+)\b", source))
    assert used <= _declared(source)


@pytest.mark.parametrize("make", [_certificate, _two_sided])
def test_lean_chain_semantic(make: object) -> None:
    source = K.lean(K.check(make()))  # type: ignore[operator]
    assert "import ArchytasZX" in source and "\naxiom " not in source
    assert re.search(r"^theorem main .*:\n    Equal ", source, re.MULTILINE)


def test_lean_induction() -> None:
    induction = prove(*boxed_state_copy()).induction
    assert induction is not None
    source = K.lean(K.check(induction), name="copy", semantic=False)
    assert "theorem copy : ∀ (n : Nat)," in source
    assert "induction n with" in source and "| succ k ih =>" in source
    assert "congrArg" in source
    used = set(re.findall(r"\b((?:ax|iso|d|inst|peel|plug|hole)\d+)\b", source))
    assert used <= _declared(source)


def test_repl_kernel_and_lean(tmp_path: object) -> None:
    left, right = boxed_state_copy()
    s = Session()
    s.names.update(l=left, r=right)
    assert run(s, "load @l").ok and run(s, "prove against @r").ok
    checked = run(s, "certificate kernel")
    assert checked.ok and isinstance(checked.detail, K.Theorem)
    lines = [b.text for b in checked.blocks]  # type: ignore[union-attr]
    assert any(line.startswith("kernel: theorem") and "for all n" in line for line in lines)
    target = f"{tmp_path}/proof.lean"
    wrote = run(s, f"certificate lean {target}")
    assert wrote.ok
    with open(target, encoding="utf-8") as handle:
        assert "induction n with" in handle.read()


def _lean() -> str | None:
    found = shutil.which("lean")
    home = os.path.expanduser("~/.elan/bin/lean")
    return found or (home if os.path.exists(home) else None)


def _mathlib() -> bool:
    return os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib"))


@pytest.mark.skipif(_lean() is None, reason="Lean 4 is not installed")
def test_lean_accepts_the_opaque_induction(tmp_path: object) -> None:
    source = K.lean(K.check(prove(*boxed_state_copy()).induction), semantic=False)
    assert "axiom Diagram : Type" in source
    path = f"{tmp_path}/induction.lean"
    lean = _lean()
    assert lean is not None
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(source)
    done = subprocess.run([lean, path], capture_output=True, text=True, timeout=300, check=False)
    assert done.returncode == 0, done.stdout + done.stderr
    bad = source.replace("ih).trans", "ih.symm).trans")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(bad)
    assert (
        subprocess.run([lean, path], capture_output=True, timeout=300, check=False).returncode != 0
    )


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
@pytest.mark.parametrize("which", ["chain", "two_sided"])
def test_lean_proves_the_semantic_export(which: str, tmp_path: object) -> None:
    artefact = _certificate() if which == "chain" else _two_sided()
    source = K.lean(K.check(artefact)).replace(
        "end ArchytasZX.Export", "#print axioms main\nend ArchytasZX.Export"
    )
    ok, output = check(source, f"{tmp_path}/{which}.lean")
    assert ok, output
    assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in " ".join(output.split())


def test_repl_reports_the_semantic_export() -> None:
    s = Session()
    s.names.update(l=identity_chain(3), r=identity_chain(3, X_SPIDER))
    assert run(s, "load @l").ok and run(s, "prove against @r").ok
    lines = [b.text for b in run(s, "certificate lean").blocks]  # type: ignore[union-attr]
    assert "lean: tensor-network semantics, every step proved" in lines


def test_a_kept_induction_pair_is_not_decided_again() -> None:
    from archytaszx.repl.parser import parse_dsl

    x = parse_dsl("a = Z(1 -> 1, literal 2)")
    y = parse_dsl("a = Z(1 -> 1, literal 2) phase {1: 1/2}")
    K._remember_induction(None, x, y)
    assert K._recalled_induction(x, y) == (True, None)
    assert K._induction_rung(x, y) is None


_ZEROS = """
count n
z = Z(0 -> 0, literal 2) phase{k: k/2}
repeat n as V index m: z
"""


def _zeros_from_one() -> tuple[K.Theorem, Diagram, Diagram]:
    """n copies of a zero scalar = one zero scalar, true for n >= 1 only, by shift."""
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.restrict import GE, MULTIPLICITY, Clause, apply_clause

    left = parse_dsl(_ZEROS)
    right = parse_dsl("z = Z(0 -> 0, literal 2) phase{k: k/2}")
    clause = Clause("n", MULTIPLICITY, GE, a=1, c=1, fresh="m")
    body = K.contraction(apply_clause(left, clause), apply_clause(right, clause))
    return K.shift(body, left, right, clause), left, right


def test_trans_and_symm_keep_a_premise_restriction() -> None:
    from archytaszx.semantics.check import compare

    t, left, right = _zeros_from_one()
    assert not compare(left, right, {"n": 0}).matched
    for u in (K.trans(t, K.refl(right)), K.trans(K.refl(left), t), K.symm(t)):
        assert [c.text() for c in u.domain] == ["n >= 1"]
        assert "n >= 1" in u.statement()


def test_congr_keeps_a_premise_restriction() -> None:
    from archytaszx.algebra.dimension import Dim
    from archytaszx.diagram.generators import Z_SPIDER
    from archytaszx.diagram.graph import Direction, PortRef
    from archytaszx.semantics.induction import find_cut_region
    from archytaszx.semantics.restrict import DIMENSION, GE, Clause, Restriction

    def line(*types: GeneratorType) -> Diagram:
        g = Diagram()
        ids = [g.add_node(ty, [Dim.symbol("d")], [Dim.symbol("d")]) for ty in types]
        for a, b in itertools.pairwise(ids):
            g.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
        g.set_boundary_inputs([PortRef(ids[0], Direction.INPUT, 0)])
        g.set_boundary_outputs([PortRef(ids[-1], Direction.OUTPUT, 0)])
        return g

    small = line(Z_SPIDER)
    floor = Clause("d", DIMENSION, GE, c=3)
    t = K.restricted(K.refl(small), small, small, Restriction((floor,)))
    context = line(Z_SPIDER, X_SPIDER)
    region = frozenset(n for n, v in context.nodes.items() if v.generator_type is Z_SPIDER)
    cut = find_cut_region(context, region, small)
    assert cut is not None
    assert K.congr(t, context, cut).domain == (floor,)


def test_subst_at_a_negative_offset_holds_from_the_offset() -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.restrict import MULTIPLICITY, SHIFT, Clause

    t = K.subst(K.refl(parse_dsl(_ZEROS)), Clause("n", MULTIPLICITY, SHIFT, c=-1, fresh="s"))
    assert "s >= 1" in K.trans(t, K.refl(t.rhs)).statement()
    with pytest.raises(K.KernelError):
        K.subst(t, Clause("s", MULTIPLICITY, SHIFT, c=0, fresh="r"))


_CHAIN = """
count n
c = Z(1 -> 1, literal 2) phase{k: k/4}
r = X(1 -> 1, literal 2) phase{k: k/2}
wire c.out0 -- r.in0
repeat n as V index m: c, r
chain V: r.out0 -> c.in0
inputs c.in0
outputs r.out0
"""


def test_a_chain_box_partly_in_the_region_is_refused() -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.check import compare
    from archytaszx.semantics.induction import (
        CutRegion,
        InductionDomainError,
        _copy_side,
        _open_region,
    )

    a = parse_dsl(_CHAIN)
    b = parse_dsl(_CHAIN.replace("count n", "").split("repeat")[0] + "inputs c.in0\noutputs r.out0")
    assert not compare(a, b, {"n": 2}).matched
    ra, rb = (
        frozenset(n for n, v in d.nodes.items() if v.generator_type is X_SPIDER) for d in (a, b)
    )
    with pytest.raises(K.KernelError):
        K.local_contraction(a, ra, b, rb, _open_region(b, rb))
    rest = frozenset(a.nodes) - ra
    cut = CutRegion(rest, (), (), {})
    with pytest.raises(InductionDomainError):
        _copy_side(a, cut, a.scalar)


_SHORT = """
count n
x = X(1 -> 1, literal 2) phase{1: 1/2}
y = X(1 -> 1, literal 2) phase{1: 1/2}
wire x.out0 -- y.in0
repeat n - 1 as V index m: x
chain V: x.out0 -> x.in0
inputs x.in0
outputs y.out0
"""

_LONG = """
count n
x = X(1 -> 1, literal 2) phase{1: 1/2}
repeat n as V index m: x
chain V: x.out0 -> x.in0
inputs x.in0
outputs x.out0
"""


def test_an_n_minus_one_box_is_inducted_from_one() -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.decide import EqualityVerdict, decide_equal

    left, right = parse_dsl(_SHORT), parse_dsl(_LONG)
    decision = decide_equal(left, right, samples=[], use_symbolic=False)
    assert decision.verdict is EqualityVerdict.EQUAL
    theorem = K.from_decision(decision, left, right)
    assert "n >= 1" in theorem.statement()
    broken = parse_dsl(_LONG.replace("1/2}", "1/4}"))
    assert decide_equal(left, broken, samples=[]).verdict is not EqualityVerdict.EQUAL


_TWOS = """
count n
z = Z(0 -> 0, literal 2) phase{1: 0}
repeat {count} as V index m: z
"""


def test_the_floor_of_a_count_negative_past_small_values() -> None:
    from archytaszx.diagram.bangbox import Mult
    from archytaszx.repl.parser import parse_dsl

    n, m = Mult.symbol("n").to_sympy(), Mult.symbol("m").to_sympy()
    assert K._mult_floor((n - 9) * (n - 11), {}) == ("n", 11)
    assert K._mult_floor(2 ** (n - 2), {}) == ("n", 2)
    assert K._mult_floor(2**n - 5, {}) == ("n", 3)
    for expr in (n, 2**n - 1, 2 ** (2**n - 1), n * m, 2**n * m + m):
        assert K._mult_floor(expr, {}) is None
    assert K._mult_floor(n * m - 1, {"n": 1, "m": 1}) is None
    with pytest.raises(K.KernelError):
        K._mult_floor(n * m - 1, {})
    left = parse_dsl(_TWOS.replace("{count}", "(n - 9)*(n - 11)"))
    assert [c.text() for c in K.contraction(left, left).domain] == ["n >= 11"]


_INNER = """dim d
count n
c = Z(1 -> 1, d)
a = Z(1 -> 1, d)
repeat n as A index j: a, c
repeat {count} as B in A: a
inputs c.in0, a.in0
outputs c.out0, a.out0
"""
"""A box in each of n copies, its count reading the copy index j."""


def test_the_floor_of_a_count_reading_a_copy_index() -> None:
    from archytaszx.repl.parser import parse_dsl

    def domain(diagram: Diagram) -> list[str]:
        return [c.text() for c in K.refl(diagram).domain]

    assert domain(parse_dsl(_INNER.replace("{count}", "j"))) == []
    assert domain(parse_dsl(_INNER.replace("{count}", "(n - 3)*(j + 1)"))) == ["n >= 3"]
    for count in ("j - 2", "(j - 1)*(j - 3)", "2^(j - 1)"):
        with pytest.raises(K.KernelError, match="in some copy"):
            K.refl(parse_dsl(_INNER.replace("{count}", count)))


def test_decide_names_the_floor_of_a_count() -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.decide import EqualityVerdict, decide_equal

    for count, note in (("j", None), ("(n - 3)*(j + 1)", "for n >= 3"), ("j - 2", "")):
        right = _INNER.replace("{count}", count)
        left = right.replace("repeat n", "b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nrepeat n")
        left = left.replace(": a", ": a, b").replace("c.out0, a.out0", "c.out0, b.out0")
        decision = decide_equal(parse_dsl(left), parse_dsl(right), max_samples=0)
        equal = decision.verdict is EqualityVerdict.EQUAL
        assert equal is (note != ""), decision.reason
        assert ("negative count" in decision.reason) is (note is not None)
        assert note is None or note in decision.reason


@pytest.mark.parametrize(
    ("count", "restrict", "equal", "note"),
    [
        ("n - 9", "n = 4", False, "not allowed at n = 4"),
        ("n - 9", "n = 12", True, None),
        ("n - 9", "n = 1000000", True, None),
        ("n - 9", "n = 2*m", True, "for m >= 5,"),
        ("n - 9", "n = 2*m + 9", True, None),
        ("n - 9", "n >= 5", True, "for n >= 9,"),
        ("n - 9", "n >= 9", True, None),
        ("2^(n - 2)", "n = 1", False, "not allowed at n = 1"),
        ("2^(n - 2)", "n = 2*m", True, "for m >= 1,"),
    ],
)
def test_a_restriction_carries_the_floor_of_a_count(
    count: str, restrict: str, equal: bool, note: str | None
) -> None:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.decide import EqualityVerdict, decide_equal
    from archytaszx.semantics.prove import prove_general

    right = f"""dim d
count n
a = Z(1 -> 1, d)
repeat {count} as A: a
inputs a.in0
outputs a.out0
"""
    left = right.replace("repeat", "b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nrepeat")
    left = left.replace(": a\n", ": a, b\n").replace("outputs a", "outputs b")
    pair = parse_dsl(left), parse_dsl(right)
    decision = decide_equal(*pair, restrict=restrict, max_samples=0)
    assert (decision.verdict is EqualityVerdict.EQUAL) is equal, decision.reason
    assert ("negative count" in decision.reason) is (equal and note is not None)
    assert note is None or note in decision.reason
    proof = prove_general(*pair, restrict=restrict, max_samples=0)
    assert proof.proved is equal, proof.reason


@pytest.mark.parametrize(
    ("outer", "inner", "restrict", "fault"),
    [
        ("n", "n + j", "n = 1000000", None),
        ("n", "(n - 2)*j", "n = 1", None),
        ("n", "(n - 2)*j", "n = 1000000", None),
        ("n + 1", "(n - 2)*j", "n = 1", "negative"),
        ("n + 1000000", "(n - 2)*j", "n = 1", "negative"),
        ("n", "j + n - 9", "n = 1000000", None),
        ("n", "j + n - 9", "n = 8", "negative"),
        ("n - 1", "j + n - 9", "n = 1", None),
        ("n - 1", "j + n - 9", "n = 0", "negative"),
        ("n", "j*(j + 1)/2", "n = 1000000", None),
        ("n", "(j + n)/2", "n = 1000000", "not a whole number"),
        ("n", "(j - 3)*(j - 4)", "n = 1000000", None),
        ("n", "(j - 3)*(j - 5)", "n = 4", None),
        ("n", "(j - 3)*(j - 5)", "n = 1000000", "negative"),
        ("m", "j + n + m - 9", "n = 4", "for m >= 5,"),
    ],
)
def test_counts_at_a_fixed_value_are_read_as_expressions(
    outer: str, inner: str, restrict: str, fault: str | None
) -> None:
    import sympy as sp  # type: ignore[import-untyped]

    from archytaszx.diagram.bangbox import Mult
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import count_not_allowed
    from archytaszx.semantics.defined import counts_where
    from archytaszx.semantics.restrict import parse_restriction, validate

    pair = parse_dsl("""dim d
count n, m
a = Z(1 -> 1, d)
b = Z(0 -> 1, d)
c = Z(1 -> 0, d)
wire b.out0 -- c.in0
repeat n as A index j: a, b, c
repeat m as B in A: b, c
inputs a.in0
outputs a.out0
""")
    boxes = sorted(pair.bang_boxes.values(), key=lambda box: box.parent is not None)
    names = {x: sp.Symbol(x, integer=True, nonnegative=True, multiplicity=True) for x in "nmj"}
    for box, text in zip(boxes, (outer, inner), strict=True):
        count = Mult.symbol("n")
        object.__setattr__(count, "_expr", sp.sympify(text, names))
        pair.set_bang_box_multiplicity(box.id, count)
    clauses = validate(parse_restriction(restrict), pair, pair)
    if fault is not None and not fault.startswith("for"):
        with pytest.raises(kernel.KernelError, match=f"not allowed at {restrict}: .*{fault}"):
            counts_where(pair, pair, clauses)
        assert count_not_allowed(pair, pair, restrict) is not None
        return
    note = counts_where(pair, pair, clauses)
    assert (fault or "") in note and bool(note) is (fault is not None)
    assert count_not_allowed(pair, pair, restrict) is None


def test_a_box_negative_at_zero_holds_from_its_floor() -> None:
    """n - 1 copies of 2 = n copies of 2 halved: no side has a box at n = 0, so the theorem
    holds for n >= 1 and no induction over n takes it."""
    from archytaszx.repl.parser import parse_dsl

    left = parse_dsl(_TWOS.replace("{count}", "n - 1"))
    right = parse_dsl(_TWOS.replace("{count}", "n") + "scalar 1/2\n")
    theorem = K.contraction(left, right)
    assert [c.text() for c in theorem.domain] == ["n >= 1"]
    for derived in (K.symm(theorem), K.trans(theorem, K.refl(right))):
        assert "n >= 1" in derived.statement()
    with pytest.raises(K.KernelError, match="n >= 1"):
        K._refuse_on("induction", (theorem,), frozenset({"n"}))


def _shifted_source() -> str:
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.decide import decide_equal

    left, right = parse_dsl(_SHORT), parse_dsl(_LONG)
    decision = decide_equal(left, right, samples=[], use_symbolic=False)
    return K.lean(K.from_decision(decision, left, right))


def test_a_negative_offset_subst_is_stated_for_n_at_least_one() -> None:
    """The n - 1 chain theorem exports over its own diagrams under 1 ≤ n, the family theorem
    applied at n - 1 between instantiation axioms under that hypothesis."""
    source = _shifted_source()
    assert K.SUBSTITUTED not in source
    assert "theorem main : ∀ (n : Nat), 1 ≤ n → " in source
    assert "fun n h_n =>" in source
    assert "+ -1" not in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_checks_a_negative_offset_subst(tmp_path: object) -> None:
    ok, output = check(_shifted_source(), f"{tmp_path}/shifted.lean")
    assert ok, output


def _floored_source(semantic: bool) -> str:
    from archytaszx.repl.parser import parse_dsl

    left = parse_dsl(_TWOS.replace("{count}", "n - 1"))
    right = parse_dsl(_TWOS.replace("{count}", "n") + "scalar 1/2\n")
    return K.lean(K.contraction(left, right), semantic=semantic)


def test_a_box_floor_is_stated_in_the_lean_theorem() -> None:
    """A theorem restricted only by its box floor n >= 1 states 1 ≤ n on main, on its step
    axioms and on the lemma that writes n - 1."""
    opaque = _floored_source(False)
    assert "theorem main : ∀ (n : Nat), 1 ≤ n → " in opaque
    assert "axiom contraction1 : ∀ (n : Nat), 1 ≤ n → " in opaque
    source = _floored_source(True)
    assert "theorem main : ∀ (n : Nat), 1 ≤ n → " in source
    assert re.search(r"theorem fam\d+ : ∀ \(n : Nat\), 1 ≤ n → ", source)
    assert "(n - 1)" in source and "+ -1" not in source


@pytest.mark.skipif(not _mathlib(), reason="the ArchytasZX Lean project has no Mathlib")
def test_lean_checks_a_box_floor(tmp_path: object) -> None:
    for semantic in (False, True):
        ok, output = check(_floored_source(semantic), f"{tmp_path}/floored{semantic}.lean")
        assert ok, output


@pytest.mark.parametrize(
    ("clause", "floors"),
    [("n = 2*r", ["r >= 1"]), ("n = 2*r + 1", []), ("n >= 3", []), ("n = 3*r", ["r >= 1"])],
)
def test_subst_carries_a_box_floor_to_the_fresh_symbol(clause: str, floors: list[str]) -> None:
    """The floor n >= 1 of a premise becomes the floor of the substituted symbol, also where a
    later step drops the clause."""
    from archytaszx.repl.parser import parse_dsl
    from archytaszx.semantics.restrict import parse_restriction, validate

    left = parse_dsl(_TWOS.replace("{count}", "n - 1"))
    right = parse_dsl(_TWOS.replace("{count}", "n") + "scalar 1/2\n")
    (c,) = validate(parse_restriction(clause), left, right).clauses
    theorem = K.subst(K.contraction(left, right), c)
    held = K.restricting(K.symm(theorem))
    assert [x.text() for x in held if x.form == "side"] == floors


_REPEATS = {
    "same": ("a = Z(1 -> 1, d)\nrepeat n - 1: a\n", "a = Z(1 -> 1, d)\nrepeat n - 1: a\n"),
    "fused": (
        "a = Z(1 -> 1, d)\nb = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nrepeat n - 1: a, b\n",
        "a = Z(1 -> 1, d)\nrepeat n - 1: a\n",
    ),
}


@pytest.mark.parametrize("pair", sorted(_REPEATS))
@pytest.mark.parametrize(
    ("clause", "hypothesis"),
    [
        ("n >= 2", "1 ≤ p_n"),
        ("n = 2*r", "1 ≤ (2 * r + 0)"),
        ("n = 2*r + 1", "1 ≤ (2 * r + 1)"),
        ("d = 2", "1 ≤ p_n"),
        ("n = 3", ""),
    ],
)
def test_a_restricted_repeat_of_n_minus_one_exports(
    pair: str, clause: str, hypothesis: str
) -> None:
    """Every certificate command decide points to works under a clause; the Lean theorem of a
    family keeps the box floor as a hypothesis."""
    session = _decided_repeat(*_REPEATS[pair], clause)
    assert run(session, "certificate kernel").ok
    out = run(session, "certificate lean notexts")
    assert out.ok
    source = _texts(out)[-1]
    assert "\naxiom " not in source
    assert hypothesis in source.rsplit("theorem main", 1)[1]


_RING = (
    """dim d
count n = 3
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = X(0 -> 1, d)
g3 = F(d)
g4 = Z(1 -> 2, d)
g5 = Z(2 -> 1, d)
g6 = F(d)
g7 = X(0 -> 1, d)
g8 = F(d)
g9 = Z(1 -> 2, d)
g10 = Z(2 -> 1, d)
g11 = F(d)
g12 = Z(1 -> 2, d)
g13 = Z(2 -> 1, d)
g14 = F(d)
wire g0.out0 -- g1.in0, g2.out0 -- g3.in0, g1.out0 -- g4.in0, g3.out0 -- g5.in0
wire g4.out1 -- g6.in0, g6.out0 -- g5.in1, g7.out0 -- g8.in0, g5.out0 -- g9.in0
wire g8.out0 -- g10.in0, g9.out1 -- g11.in0, g11.out0 -- g10.in1, g10.out0 -- g12.in0
wire g4.out0 -- g13.in0, g12.out1 -- g14.in0, g14.out0 -- g13.in1
repeat n as C0: g7, g8, g9, g10, g11
chain C0: g10.out0 -> g9.in0
outputs g13.out0, g9.out0, g12.out0
""",
    """dim d
count n = 3
a = Z(0 -> 3, d)
fa = F(d)
h = Z(1 -> 1, d)
repeat n as V: v = Z(1 -> 2, d), f = F(d), w = Z(1 -> 1, d)
t = Z(1 -> 2, d)
fb = F(d)
wire a.out1 -- fa.in0, fa.out0 -- h.in0, h.out0 -- v.in0, v.out1 -- f.in0, f.out0 -- w.in0
wire w.out0 -- t.in0, t.out1 -- fb.in0, fb.out0 -- a.out2
chain V: w.out0 -> v.in0
outputs a.out0, v.out0, t.out0
""",
)
_GRID = (
    """dim d = 2
count n
g0 = X(0 -> 1, d)
g1 = F(d)
g2 = Z(2 -> 2, d)
g3 = F(d)
g4 = X(0 -> 1, d)
g5 = Z(1 -> 0, d)
g6 = X(0 -> 1, d)
g7 = F(d)
g8 = Z(2 -> 2, d)
g9 = F(d)
g10 = X(0 -> 1, d)
g11 = Z(1 -> 0, d)
g12 = Z(1 -> 2, d)
g13 = Z(2 -> 1, d)
g14 = F(d)
g15 = Z(1 -> 1, d)
wire g0.out0 -- g1.in0, g1.out0 -- g2.in0, g3.out0 -- g2.in1, g4.out0 -- g3.in0
wire g2.out1 -- g5.in0, g6.out0 -- g7.in0, g7.out0 -- g8.in0, g9.out0 -- g8.in1
wire g10.out0 -- g9.in0, g8.out1 -- g11.in0, g2.out0 -- g12.in0, g8.out0 -- g13.in0
wire g12.out1 -- g14.in0, g14.out0 -- g13.in1, g13.out0 -- g15.in0
repeat n as C0: g0, g1, g2, g3, g15
chain C0: g2.out1 -> g3.in0
repeat n - 1 as C1: g6, g7, g8, g9, g10, g11, g12, g13, g14
chain C1: g13.out0 -> g12.in0
repeat n as C1i in C1: g6, g7, g8, g9, g12, g13, g14
chain C1i: g8.out1 -> g9.in0
outputs g12.out0, g15.out0
scalar d^(n*(n - 1)/2 - n/2)
""",
    """dim d = 2
count n
v = Z(2 -> 3, d)
hv = F(d)
hh = F(d)
hs = X(0 -> 1, d)
he = Z(1 -> 0, d)
vs = X(0 -> 1, d)
ve = Z(1 -> 0, d)
wire hv.out0 -- v.in0, hh.out0 -- v.in1, hs.out0 -- hh.in0, v.out1 -- he.in0
wire vs.out0 -- hv.in0, v.out2 -- ve.in0
repeat n as R: v, hv, hh, hs, he
repeat n as C in R: v, hv, hh
chain C: v.out1 -> hh.in0
chain R: v.out2 -> hv.in0
repeat n as PH: vs
repeat n as PT: ve
outputs v.out0
scalar d^(((n)^2 - 2*(n))/2)
""",
)


@pytest.mark.parametrize(
    ("pair", "clause", "stated"),
    [
        (_RING, "n = 3", "DEqual"),
        (_GRID, "d = 2", "1 ≤ p_n"),
        (_GRID, "n = 2*m", "1 ≤ (2 * m + 0)"),
    ],
)
def test_a_restricted_chain_family_exports(pair: tuple[str, str], clause: str, stated: str) -> None:
    """A chain family at one length with d free, and a family with a floor on n at one d."""
    session = Session()
    session.names["a"], session.names["b"] = _parsed(pair[0]), _parsed(pair[1])
    run(session, "load @a")
    decided = run(session, f"decide against @b for {clause}")
    assert any("certificate kernel" in t for t in _texts(decided))
    assert run(session, "certificate kernel").ok
    out = run(session, "certificate lean notexts")
    assert out.ok
    assert stated in _texts(out)[-1].rsplit("theorem main", 1)[1]


def _texts(outcome: Outcome) -> list[str]:
    return [b.text for b in outcome.blocks if isinstance(b, Text)]


def _parsed(text: str) -> Diagram:
    from archytaszx.repl.parser import parse_dsl

    return parse_dsl(text)


def test_equal_qubit_networks_export_over_one_net() -> None:
    """Both sides one network: every declaration names the one net the export defines."""
    pair = _REPEATS["same"]
    session = _decided_repeat(*pair, "n = 3, d = 2")
    source = _texts(run(session, "certificate lean notexts"))[-1]
    assert "qCheck N0 N0 " in source
    assert "def N1" not in source and not re.search(r"\bN1\b", source)


def _decided_repeat(left: str, right: str, clause: str) -> Session:
    from archytaszx.repl.parser import parse_dsl

    session = Session()
    head = "dim d\ncount n\n"
    session.names["a"], session.names["b"] = parse_dsl(head + left), parse_dsl(head + right)
    run(session, "load @a")
    decided = run(session, f"decide against @b for {clause}")
    assert any("certificate kernel" in t for t in _texts(decided))
    return session


def test_a_box_floor_is_kept_unless_a_value_breaks_it() -> None:
    """A box floor broken by an eq value is not kept; one left alone is."""
    from archytaszx.semantics.restrict import parse_restriction

    floor = K._floor_clause("n", 2)
    assert K._kept(floor, parse_restriction("d = 2"))
    assert K._kept(floor, parse_restriction("n = 2"))
    assert not K._kept(floor, parse_restriction("n = 1"))


def test_a_shift_range_discharges_only_values_inside_it() -> None:
    from fractions import Fraction

    from archytaszx.semantics.kernel import _discharged
    from archytaszx.semantics.restrict import Clause, Domain, parse_restriction

    shift = Clause(
        "s", "multiplicity", "shift", 1, -1, "n", fresh_domain=Domain(lo=Fraction(1), q=1)
    )
    assert _discharged(shift, parse_restriction("n = 5"))
    assert _discharged(shift, parse_restriction("n >= 3"))
    assert not _discharged(shift, parse_restriction("n = 0"))
    assert not _discharged(shift, parse_restriction("m = 5"))


@pytest.mark.parametrize(
    ("count", "clause", "covered"),
    [
        ("s", "n = 2*m", True),
        ("s", "n = 2*m + 1", True),
        ("s", "n != 3", True),
        ("s + 1", "n = 2*m", False),
        ("s + 1", "n = 2*m + 1", True),
        ("s + 1", "n != 3", False),
    ],
)
def test_a_proof_from_a_least_count_is_used_where_it_holds(
    count: str, clause: str, covered: bool
) -> None:
    """A proof for n >= 1 under a clause: refused when both diagrams exist at n = 0 too."""
    from archytaszx.semantics.restrict import Clause, parse_restriction, validate

    head = f"dim d\ncount s\na = Z(1 -> 1, d)\nrepeat {count}: a"
    fused = head.replace("repeat", "b = Z(1 -> 1, d)\nwire a.out0 -- b.in0\nrepeat") + ", b\n"
    shift = Clause("s", "multiplicity", "shift", 1, -1, "n")
    theorem = K.subst(K.contraction(_parsed(fused), _parsed(head + "\n")), shift)
    restriction = validate(parse_restriction(clause), theorem.lhs, theorem.rhs)
    proof = K.RestrictedProof(theorem, restriction, theorem.lhs, theorem.rhs, True)
    if covered:
        assert K.check(proof).domain
        return
    with pytest.raises(K.KernelError, match="only under a restriction"):
        K.check(proof)


def _wire_line(*types: GeneratorType) -> Diagram:
    from archytaszx.algebra.dimension import Dim
    from archytaszx.diagram.graph import Direction, PortRef

    g = Diagram()
    ids = [g.add_node(ty, [Dim.symbol("d")], [Dim.symbol("d")]) for ty in types]
    for a, b in itertools.pairwise(ids):
        g.add_wire(PortRef(a, Direction.OUTPUT, 0), PortRef(b, Direction.INPUT, 0))
    g.set_boundary_inputs([PortRef(ids[0], Direction.INPUT, 0)])
    g.set_boundary_outputs([PortRef(ids[-1], Direction.OUTPUT, 0)])
    return g


def test_named_symbolic_export_keeps_the_restriction() -> None:
    from archytaszx.diagram.generators import Z_SPIDER
    from archytaszx.semantics.restrict import DIMENSION, GE, Clause, Restriction

    small = _wire_line(Z_SPIDER)
    inner = K.symbolic(small, small)
    assert K._renamed(inner.source, "foo") == K.lean(inner, "foo")
    floor = Restriction((Clause("d", DIMENSION, GE, c=3),))
    sym = K.restricted_symbolic(K.RestrictedProof(inner, floor, small, small, False))
    named = K.lean(sym, "foo")
    assert named == K._renamed(K.lean(sym), "foo")
    assert "restricted to" in named and re.search(r"^theorem foo\b", named, re.MULTILINE)
    assert not re.search(r"(?<![\w.'])main(?![\w'])", named)


def test_lean_refuses_unsupported_scalars(monkeypatch: pytest.MonkeyPatch) -> None:
    from archytaszx.diagram.generators import Z_SPIDER
    from archytaszx.semantics import lean_refute, lean_sym
    from archytaszx.semantics.lean_scalar import ScalarUnsupported

    small = _wire_line(Z_SPIDER)

    def refuse(*_: object, **__: object) -> str:
        raise ScalarUnsupported("probe")

    sym = K.symbolic(small, small)
    monkeypatch.setattr(lean_sym, "export_symbolic", refuse)
    monkeypatch.setattr(lean_refute, "export_refutation", refuse)
    with pytest.raises(K.KernelError, match="probe"):
        K.lean(sym, "foo")
    with pytest.raises(K.KernelError, match="probe"):
        K.lean(K.Refutation(small, small, {}), "foo")


@pytest.mark.parametrize(
    ("source", "alone"),
    [
        ("axiom Diagram : Type\naxiom d0 : Diagram\naxiom periodic1 : d0 = d0\n", True),
        ("axiom Diagram : Type\naxiom ax1 : True\naxiom ax2 : True\n", False),
        ("axiom unproved_x1 : True\ntheorem step2 : True := by trivial\n", False),
        ("axiom unproved_x1 : True\ntheorem main : True := unproved_x1\n", True),
        ("theorem main : True := trivial\n", False),
    ],
)
def test_an_export_of_one_axiom_proves_nothing(source: str, alone: bool) -> None:
    assert K.proves_nothing("\n" + source) is alone
