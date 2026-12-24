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

"""Lean 4 refutations of two concrete diagrams equal up to a scalar.

:func:`export_scaled_refutation` refutes ``a • L = b • R`` from three parts in one file: the
equality ``a • L = (b c) • R`` proved by the equality exporters (``c`` the ratio of the two
symbolic contractions, :func:`scalar_ratio`), the refutation ``(b c) • R ≠ b • R`` by
:func:`~archytaszx.semantics.lean_refute.export_refutation`, and the lemma ``scaled_ne``
joining them; each part sits in its own namespace, the refutation part with the equality
part's ``labs``, so that both environments are the same term.
"""

from __future__ import annotations

import contextvars
import re
from collections.abc import Callable

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.pathsum import exact
from archytaszx.algebra.scalar import Scalar
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.lean_net import NetUnsupported

EQ_NS = "ArchytasZX.ExportScaledEq"
"""The namespace of the equality part."""
NE_NS = "ArchytasZX.ExportScaledNe"
"""The namespace of the refutation part."""
SCALED_LINE = "  refutation up to a scalar: L = c • R proved, c • R ≠ R refuted, c = "
"""The header line of a :func:`export_scaled_refutation`, before ``c``."""

_ACTIVE: contextvars.ContextVar[bool] = contextvars.ContextVar("scaled_active", default=False)
_EXPORT = re.compile(r"\bArchytasZX\.Export\b")
_MACRO = re.compile(r"set_option hygiene false in\n/--[^\n]*-/\nmacro \"(\w+)\"[^\n]*\n")
_EQ_STMT = re.compile(r"theorem main_diagrams :\s*DEqual E (.+?) D0 (.+?) D1 :=")
_NE_STMT = re.compile(r"theorem main_diagrams :\s*¬ DEqual E (.+?) D0 (.+?) (D[01]) :=")
_LABS = re.compile(r"^def labs : List \(ℕ × ℕ\) := \[([^\]]*)\]$", re.MULTILINE)
_PAIR = re.compile(r"\((\d+), (\d+)\)")
_E_DEF = re.compile(r"noncomputable def E : Env := \{([^}]*)\}")

LEMMAS = """\
/-- `a • X = c • Y` and `c • Y ≠ b • Y` give `a • X ≠ b • Y`. -/
theorem scaled_ne {E : Env} {a b c : ℂ} {X Y : Diagram} (h₁ : DEqual E a X c Y)
    (hne : ¬ DEqual E c Y b Y) : ¬ DEqual E a X b Y := by
  intro h
  apply hne
  refine ⟨rfl, fun σ hσ => ?_⟩
  have hl : X.bnd.length = Y.bnd.length := by
    simpa [Diagram.bdims] using congrArg List.length h₁.1
  have hX : X.InRange E σ := fun i hi => by
    rw [h₁.1]
    exact hσ i (hl ▸ hi)
  rw [← h₁.2 σ hX]
  exact h.2 σ hX
"""


def scalar_ratio(left: Diagram, right: Diagram) -> sp.Rational | None:
    """The rational ``c`` with ``left = c • right`` by their symbolic contractions, or None."""
    from archytaszx.semantics.contract_symbolic import contract_symbolic
    from archytaszx.semantics.decide import _SYMBOLIC_ERRORS

    try:
        tl, tr = contract_symbolic(left), contract_symbolic(right)
    except _SYMBOLIC_ERRORS:
        return None
    if tl.is_variable_rank or tr.is_variable_rank or tl.dims() != tr.dims():
        return None
    try:
        num, den = exact(tl.entry.to_sympy()), exact(tr.entry.to_sympy())
        if den == 0:
            return None
        ratio = sp.cancel(num / den)
    except (sp.PolynomialError, TypeError, ValueError, ZeroDivisionError):
        return None
    if not isinstance(ratio, sp.Rational) or ratio == 0:
        return None
    return ratio


def _equal_source(left: Diagram, right: Diagram, describe: Callable[[Diagram], str] | None) -> str:
    """The Lean proof of ``left = right`` from
    :func:`~archytaszx.semantics.decide.decide_general`."""
    from archytaszx.semantics import kernel
    from archytaszx.semantics.decide import _NESTED, EqualityVerdict, decide_general
    from archytaszx.semantics.prove import ProofCertificate, ProofOutcome

    token = _NESTED.set(False)
    try:
        decision = decide_general(left, right, describe=describe, value_check=False)
    finally:
        _NESTED.reset(token)
    proof = decision.proof
    if decision.verdict is not EqualityVerdict.EQUAL or proof is None:
        raise NetUnsupported(f"scaled pair not proved equal: {decision.reason}")
    if isinstance(proof, ProofOutcome):
        proof = proof.certificate if proof.certificate is not None else proof.induction
    if isinstance(proof, ProofCertificate):
        proof = kernel.check(proof)
    if not isinstance(proof, (kernel.Theorem, kernel.Symbolic)):
        raise NetUnsupported(f"scaled pair proof {type(proof).__name__} has no Lean export")
    return kernel.lean(proof, describe=describe)


def _split(source: str) -> tuple[list[str], str]:
    """The import lines of ``source`` and its text after the header comment, imports removed."""
    body = source.split("-/\n", 1)[1] if source.startswith("/-") else source
    imports = [line for line in body.splitlines() if line.startswith("import ")]
    rest = "\n".join(line for line in body.splitlines() if not line.startswith("import "))
    return imports, rest


def _block(source: str, head: str) -> str:
    """The declaration starting with the line ``head`` up to its next blank line."""
    at = source.find("\n" + head)
    if at < 0:
        raise NetUnsupported(f"no declaration {head!r}")
    end = source.find("\n\n", at + 1)
    return source[at + 1 + len(head) : end if end >= 0 else len(source)]


def _env_parts(source: str) -> dict[str, str]:
    """Each environment field's definition text, ``labs`` left out."""
    m = _E_DEF.search(source)
    if m is None:
        raise NetUnsupported("no closed environment E")
    out: dict[str, str] = {}
    for field in m.group(1).split(","):
        key, _, value = field.partition(":=")
        key, value = key.strip(), value.strip()
        if key == "labs":
            continue
        name = value.split()[0] if value else ""
        out[key] = value
        for kw in ("def", "noncomputable def"):
            if f"\n{kw} {name} " in source:
                out[key] += "\n" + _block(source, f"{kw} {name} ")
    return out


def _drop_macros(source: str, known: dict[str, str]) -> str:
    """``source`` without the tactic macros of ``known``; a macro of the same name and other
    text raises NetUnsupported."""
    for m in list(_MACRO.finditer(source)):
        name = m.group(1)
        if name in known:
            if known[name] != m.group(0):
                raise NetUnsupported(f"macro {name} differs between the parts")
            source = source.replace(m.group(0), "", 1)
    return source


def export_scaled_refutation(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
) -> str:
    """Lean 4 source proving ``left ≠ right`` for two concrete diagrams with ``left = c • right``,
    ``c ≠ 1`` rational (:func:`scalar_ratio`); raises NetUnsupported when there is none."""
    from archytaszx.semantics.lean_refute import _carried_names

    if _ACTIVE.get():
        raise NetUnsupported("scaled refutation inside a scaled refutation")
    if any(d.bang_boxes or _carried_names(d) for d in (left, right)):
        raise NetUnsupported("scaled refutation takes concrete diagrams")
    token = _ACTIVE.set(True)
    try:
        return _scaled(left, right, name, describe)
    finally:
        _ACTIVE.reset(token)


def _scaled(
    left: Diagram,
    right: Diagram,
    name: str,
    describe: Callable[[Diagram], str] | None,
) -> str:
    """:func:`export_scaled_refutation` after its checks."""
    from archytaszx.semantics.lean_refute import export_refutation

    ratio = scalar_ratio(left, right)
    if ratio is None or ratio == 1:
        raise NetUnsupported("the two sides are not proportional by a rational other than 1")
    scaled = right.copy()
    scaled.multiply_scalar(Scalar.rational(int(ratio.p), int(ratio.q)))
    eq_src = _equal_source(left, scaled, describe)
    ne_src = export_refutation(scaled, right, {}, describe=describe)
    eq_m, ne_m = _EQ_STMT.search(eq_src), _NE_STMT.search(ne_src)
    if eq_m is None or ne_m is None:
        raise NetUnsupported("a part does not end in a closed DEqual statement")
    a, c = eq_m.group(1), eq_m.group(2)
    c_ne, b, ne_d = ne_m.group(1), ne_m.group(2), ne_m.group(3)
    if c != c_ne:
        raise NetUnsupported(f"the scaled scalar reads {c} and {c_ne}")
    literal = _block(eq_src, "def D1 : Diagram :=")
    if any(_block(ne_src, f"def {d} : Diagram :=") != literal for d in ("D0", ne_d)):
        raise NetUnsupported("the two parts write the right side differently")
    if _env_parts(eq_src) != _env_parts(ne_src):
        raise NetUnsupported("the two parts' environments differ")
    ne_src = _shared_labs(eq_src, ne_src)
    eq_imports, eq_body = _split(eq_src)
    ne_imports, ne_body = _split(ne_src)
    macros = {m.group(1): m.group(0) for m in _MACRO.finditer(eq_body)}
    ne_body = _drop_macros(ne_body, macros)
    imports = list(dict.fromkeys([*eq_imports, *ne_imports]))
    eq_body, ne_body = _EXPORT.sub(EQ_NS, eq_body), _EXPORT.sub(NE_NS, ne_body)
    eq_ns = _final_namespace(eq_body)
    ne_ns = _final_namespace(ne_body)
    head = eq_src.split("-/\n", 1)[0].removeprefix("/-\n")
    final = (
        f"namespace ArchytasZX.Export\n\nopen ArchytasZX\n\n{LEMMAS}\n"
        f"/-- `{a} • L ≠ {b} • R`: `L = {c} • R` ({eq_ns}), `{c} • R ≠ {b} • R` ({ne_ns}). -/\n"
        f"theorem {name}_diagrams :\n    ¬ DEqual {eq_ns}.E {a} {eq_ns}.D0 {b} {eq_ns}.D1 := by\n"
        f"  have hD : {eq_ns}.D1 = {ne_ns}.D0 := rfl\n"
        f"  have hne : ¬ DEqual {eq_ns}.E {c} {eq_ns}.D1 {b} {eq_ns}.D1 := by\n"
        f"    have hE : {eq_ns}.E = {ne_ns}.E := rfl\n"
        "    rw [hD, hE]\n"
        f"    exact {ne_ns}.main_diagrams\n"
        f"  exact scaled_ne {eq_ns}.main_diagrams hne\n\n"
        "end ArchytasZX.Export\n"
    )
    if ne_d == "D1":
        final = final.replace(
            f"    exact {ne_ns}.main_diagrams\n",
            f"    have h := {ne_ns}.main_diagrams\n"
            f"    have hD' : {ne_ns}.D1 = {ne_ns}.D0 := rfl\n"
            "    rw [hD'] at h\n    exact h\n",
        )
    return (
        f"/-\n{SCALED_LINE}{ratio}\n{head}-/\n\n" + "\n".join(imports) + "\n"
        f"{eq_body.rstrip()}\n\n{ne_body.rstrip()}\n\n{final}"
    )


def _shared_labs(eq_src: str, ne_src: str) -> str:
    """``ne_src`` with its ``labs`` replaced by the one of ``eq_src``, which must give every
    label of ``ne_src`` its dimension index."""
    eq_line = _LABS.search(eq_src)
    ne_line = _LABS.search(ne_src)
    if eq_line is None or ne_line is None:
        raise NetUnsupported("a part has no labs list")
    eq_map: dict[int, int] = {}
    for k, v in _PAIR.findall(eq_line.group(1)):
        eq_map.setdefault(int(k), int(v))
    ne_map: dict[int, int] = {}
    for k, v in _PAIR.findall(ne_line.group(1)):
        ne_map.setdefault(int(k), int(v))
    if any(eq_map.get(k) != v for k, v in ne_map.items()):
        raise NetUnsupported("the two parts' labs disagree")
    return ne_src.replace(ne_line.group(0), eq_line.group(0), 1)


def _final_namespace(body: str) -> str:
    """The namespace open at the last ``theorem main_diagrams`` of ``body``."""
    at = body.rfind("\ntheorem main_diagrams")
    stack: list[str] = []
    for m in re.finditer(r"^(namespace|end) ([\w.]+)$", body[:at], re.MULTILINE):
        if m.group(1) == "namespace":
            stack.append(m.group(2))
        elif stack and stack[-1] == m.group(2):
            stack.pop()
    if not stack:
        raise NetUnsupported("main_diagrams outside a namespace")
    return ".".join(stack)
