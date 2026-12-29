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

"""The proof of an EQUAL decision: its own certificates, else the normaliser of symbolic sums,
else a search; restricted decisions through the family's proof or the restricted pair's."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction

from archytaszx import trace as _trace
from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.diagram.graph import Diagram
from archytaszx.semantics import (
    kernel,
    lean_chainfam,
    lean_copyphase,
    lean_net,
    lean_pairs,
    lean_sym,
)
from archytaszx.semantics.decide import Decision, DecisionMethod, _family, dimension_floors
from archytaszx.semantics.lean_scalar import ScalarUnsupported
from archytaszx.semantics.prove import ProofCertificate, ProofOutcome, prove_general
from archytaszx.semantics.restrict import Restriction

EqualProof = (
    ProofCertificate
    | ProofOutcome
    | kernel.Theorem
    | kernel.Symbolic
    | kernel.RestrictedProof
    | kernel.FiniteProof
    | kernel.SizesProof
)


def decision_proof(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None = None,
) -> tuple[EqualProof | None, str]:
    """The proof of an EQUAL ``decision`` of ``left = right`` over the pair it is about, with
    the proof at each of its sizes without a discard, or None and the reasons each builder
    gave."""
    proof, why = _channel_proof(decision, left, right, describe)
    if proof is None or not decision.sizes:
        return proof, why
    left, right = _family(left), _family(right)
    sizes: list[kernel.RestrictedProof] = []
    for size, one in decision.sizes:
        with _trace.span("decide.proof.size"):
            held, why = restricted_proof(one, left, right, describe)
        if held is None:
            return None, f"at {size.text()}, without a discard: {why}"
        sizes.append(held)
    return kernel.SizesProof(proof, tuple(sizes), left, right), ""


def _channel_proof(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None = None,
) -> tuple[EqualProof | None, str]:
    """:func:`decision_proof` without the sizes."""
    if decision.restriction is not None and decision.instances:
        return finite_proof(decision, left, right, describe)
    if decision.restriction is not None:
        return restricted_proof(decision, left, right, describe)
    pair = (left, right) if decision.doubled is None else decision.doubled
    inner = decision
    if decision.doubled is not None and decision.inner_method is not None:
        inner = replace(decision, method=decision.inner_method)
    return pair_proof(inner, *pair, describe=describe)


def pair_proof(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None = None,
    concrete_kernel: bool = True,
) -> tuple[ProofCertificate | ProofOutcome | kernel.Theorem | kernel.Symbolic | None, str]:
    """A Lean-checkable proof of ``left = right`` from ``decision``: its own certificates, else
    the normaliser of symbolic sums, else a search; None and the three reasons when all fail. A
    symbolic-contraction verdict tries the normaliser, the kernel's
    :func:`~archytaszx.semantics.kernel.contraction`, the path-sum export, then the search; the
    kernel's contraction first on a concrete pair when ``concrete_kernel`` is set."""
    if decision.method is DecisionMethod.NORMAL_FORM and len(decision.certificates) == 2:
        forward, backward = decision.certificates
        if forward.initial is left and backward.initial is right:
            return (
                ProofCertificate(
                    left,
                    right,
                    forward,
                    backward,
                    tuple(s.rule_name for s in forward.steps),
                    tuple(s.rule_name for s in backward.steps),
                ),
                "",
            )
    if decision.method is DecisionMethod.PATH_SUM:
        return path_sum_proof(left, right)
    contracted = decision.method is DecisionMethod.SYMBOLIC_CONTRACTION
    kernel_first = not contracted or (concrete_kernel and _concrete_pair(left, right))
    why_kernel = ""
    if kernel_first:
        try:
            with _trace.span("decide.proof.kernel"):
                return kernel.from_decision(decision, left, right), ""
        except kernel.KernelError as exc:
            why_kernel = str(exc)
    try:
        with _trace.span("decide.proof.symbolic"):
            return kernel.symbolic(left, right, describe=describe), ""
    except kernel.KernelError as exc:
        why_symbolic = str(exc)
    if contracted:
        if not kernel_first:
            try:
                with _trace.span("decide.proof.kernel"):
                    return kernel.from_decision(decision, left, right), ""
            except kernel.KernelError as exc:
                why_kernel = str(exc)
        found, why_path = path_sum_proof(left, right)
        if found is not None:
            return found, ""
        why_symbolic += f"; {why_path}"
    with _trace.span("decide.proof.search"):
        outcome = prove_general(left, right)
    if outcome.proved:
        return outcome, ""
    return None, f"kernel: {why_kernel}; normaliser: {why_symbolic}; search: {outcome.reason}"


def _concrete_pair(left: Diagram, right: Diagram) -> bool:
    """Whether neither diagram has a parameter or a free symbol in its scalar, a box
    multiplicity or copy scalar, a leg dimension or a phase."""
    from archytaszx.semantics.decide import _symbol_table

    return not (left.parameters or right.parameters or _symbol_table(left, right))


def path_sum_proof(left: Diagram, right: Diagram) -> tuple[kernel.Symbolic | None, str]:
    """The Lean network export of the path sums of ``left = right``, qubit, qudit, qudit over
    digits, then mixed on dimensions 2, 3 and 6, or None and the reasons."""
    from archytaszx.algebra.pathsum import PathSumError
    from archytaszx.semantics.lean_pathsum import (
        export_mixed_net,
        export_net,
        export_qudit_net,
    )
    from archytaszx.semantics.lean_qdigits import export_qudit_digits_net

    try:
        with _trace.span("decide.proof.path_sum"):
            return kernel.Symbolic(left, right, export_net(left, right, diagrams=True)), ""
    except (PathSumError, ScalarUnsupported, kernel.KernelError) as exc:
        why_net = f"path_sum network export: {exc}"
    try:
        with _trace.span("decide.proof.path_sum_qudit"):
            return kernel.Symbolic(left, right, export_qudit_net(left, right, diagrams=True)), ""
    except (PathSumError, ScalarUnsupported, kernel.KernelError) as exc:
        why_qudit = f"qudit network export: {exc}"
    try:
        with _trace.span("decide.proof.path_sum_qudit_digits"):
            return kernel.Symbolic(
                left, right, export_qudit_digits_net(left, right, diagrams=True)
            ), ""
    except (PathSumError, ScalarUnsupported, kernel.KernelError) as exc:
        why_digits = f"qudit digit network export: {exc}"
    try:
        with _trace.span("decide.proof.path_sum_mixed"):
            return kernel.Symbolic(left, right, export_mixed_net(left, right, diagrams=True)), ""
    except (PathSumError, ScalarUnsupported, kernel.KernelError) as exc:
        return None, f"{why_net}; {why_qudit}; {why_digits}; mixed network export: {exc}"


def restricted_proof(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None = None,
) -> tuple[kernel.RestrictedProof | None, str]:
    """The proof of a restricted EQUAL: the family's proof, or the restricted pair's."""
    assert decision.restriction is not None
    family = decision.family_holds
    source = decision.family if family and decision.family is not None else decision
    pair = (left, right) if family else decision.restricted_pair
    if pair is None or source is None:
        return None, "the decision names no pair to prove"
    if source.doubled is not None:
        pair = source.doubled
    inner = source
    if source.doubled is not None and source.inner_method is not None:
        inner = replace(source, method=source.inner_method)
    floors = tuple(decision.floors_used or ())
    evidence: object | None = None
    why = ""
    if floors and not family:
        try:
            evidence = kernel.Symbolic(
                pair[0],
                pair[1],
                lean_sym.export_symbolic(
                    pair[0],
                    pair[1],
                    describe=describe,
                    floors=floors_of(pair, decision.restriction),
                ),
            )
        except (lean_net.NetUnsupported, ScalarUnsupported, kernel.KernelError) as exc:
            evidence, why = None, f"normaliser under floors: {exc}; "
    if evidence is None and family and source.doubled is not None:
        try:
            evidence = kernel.Symbolic(pair[0], pair[1], lean_chainfam.export_chain_family(*pair))
        except (
            PathSumUnsupported,
            lean_net.NetUnsupported,
            ScalarUnsupported,
            kernel.KernelError,
        ) as exc:
            why += f"chain family: {exc}; "
    if evidence is None and family and lean_pairs.has_pairs(*pair):
        try:
            evidence = kernel.Symbolic(pair[0], pair[1], lean_pairs.export_pair_family(*pair))
        except (
            PathSumUnsupported,
            lean_net.NetUnsupported,
            ScalarUnsupported,
            kernel.KernelError,
        ) as exc:
            why += f"pair family: {exc}; "
    if evidence is None and family and source.doubled is None:
        try:
            evidence = kernel.Symbolic(
                pair[0], pair[1], lean_copyphase.export_copy_phase(*pair, describe)
            )
        except (lean_net.NetUnsupported, ScalarUnsupported, kernel.KernelError) as exc:
            why += f"copy-index phases: {exc}; "
    if evidence is None:
        evidence, rest = pair_proof(
            inner, *pair, describe=describe, concrete_kernel=source.doubled is None or family
        )
        why += rest
    if evidence is None:
        return None, why
    if isinstance(evidence, ProofOutcome):
        artefact = evidence.certificate if evidence.certificate is not None else evidence.induction
        if artefact is None:
            return None, f"search: {evidence.reason} (no certificate or induction proof)"
        evidence = artefact
    return (
        kernel.RestrictedProof(evidence, decision.restriction, left, right, family, floors),
        "",
    )


def finite_proof(
    decision: Decision,
    left: Diagram,
    right: Diagram,
    describe: Callable[[Diagram], str] | None = None,
) -> tuple[kernel.FiniteProof | None, str]:
    """The case split of a restricted EQUAL decided instance by instance: each instance's
    :func:`restricted_proof`, or None naming the instances without one."""
    assert decision.restriction is not None
    proofs: list[tuple[dict[str, Fraction], kernel.RestrictedProof]] = []
    missing: list[str] = []
    for at, one in decision.instances:
        label = ", ".join(f"{k} = {v}" for k, v in at.items())
        if one.sizes:
            missing.append(f"{label} (its sizes without a discard are proved apart)")
            continue
        try:
            with _trace.span("decide.proof.instance"):
                proof, why = restricted_proof(one, left, right, describe)
        except RecursionError as exc:
            proof, why = None, f"{type(exc).__name__}: {exc}"
        if proof is None:
            missing.append(f"{label} ({why})")
        else:
            proofs.append((dict(at), proof))
    if missing:
        return None, f"instances without a proof: {'; '.join(missing)}"
    return kernel.FiniteProof(tuple(proofs), decision.restriction, left, right), ""


def floors_of(pair: tuple[Diagram, Diagram], restriction: Restriction) -> dict[str, int]:
    """The pair's dimension floors raised to the restriction's."""
    merged = dimension_floors(*pair)
    for name, low in restriction.floors.items():
        merged[name] = max(merged.get(name, 1), low)
    return merged
