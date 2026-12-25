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

"""Regression tests for F73 (restricted and finite proofs render) and F74 (``show
certificate`` prints the artefact line of ``certificate show``)."""

from __future__ import annotations

import pytest

from archytaszx.diagram.mixed import double
from archytaszx.repl.commands import Session, format_outcome, proof_text, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel
from archytaszx.semantics.restrict import parse_restriction, subst_pair

SHIFT = """@x =
  count n
  x = X(0 -> 1)
  scalar d^((n-1)/2)"""

SHIFT_LOAD = """load
  count n
  z = Z(1 -> 1)
  repeat n: X(0 -> 1) -> z.in0"""

IDLE = """@r =
  dim d = 2
  repeat n as V: e = X(1 -> 1, d)
  inputs e.in0
  outputs e.out0"""

IDLE_LOAD = """load
  dim d = 2
  repeat n as V: e = Z(1 -> 1, d)
  inputs e.in0
  outputs e.out0"""


def _session(*lines: str) -> Session:
    """A session with each line run successfully and the latest proof emitted."""
    s = Session()
    for line in (*lines, "certificate"):
        outcome = run(s, line)
        assert outcome.ok, f"{line!r}: {format_outcome(outcome)}"
    return s


def test_a_restricted_proof_renders() -> None:
    s = _session(SHIFT, SHIFT_LOAD, "decide @x for n >= 1")
    assert isinstance(s.certificate, kernel.RestrictedProof)
    text = proof_text(s.certificate)
    assert "Proof. Under n >= 1, by a proof of the restricted pair" in text
    assert "render: unavailable" not in format_outcome(run(s, "show certificate"))


def test_a_finite_proof_renders_by_cases() -> None:
    s = _session(IDLE, IDLE_LOAD, "decide @r for 1 <= n <= 3")
    assert isinstance(s.certificate, kernel.FiniteProof)
    text = proof_text(s.certificate)
    assert "Proof by cases on 1 <= n <= 3." in text
    assert [line.strip() for line in text.splitlines() if "Case" in line] == [
        "Case n = 1.",
        "Case n = 2.",
        "Case n = 3.",
    ]
    assert "render: unavailable" not in format_outcome(run(s, "show certificate"))


COPY = """@copies =
    count n
    repeat n: X(0 -> 1)
    scalar d^((1-n)/2)"""

COPY_LOAD = """load
    count n
    X(0 -> 1) -> z = Z(1 -> 1)
    repeat n: z.out0"""


def test_show_certificate_is_certificate_show() -> None:
    s = _session(COPY, COPY_LOAD, "prove against @copies", "certificate emit induction")
    shown = format_outcome(run(s, "show certificate"))
    assert shown.splitlines()[0] == "certificate: induction proof over n, 3 steps"
    assert shown == format_outcome(run(s, "certificate show"))


def test_show_certificate_of_a_restricted_proof_is_certificate_show() -> None:
    s = _session(SHIFT, SHIFT_LOAD, "decide @x for n >= 1")
    shown = format_outcome(run(s, "show certificate"))
    assert shown == format_outcome(run(s, "certificate show"))


CLOSED = """a = X(0 -> 1, d)
b = Z(1 -> 0, d)
wire a.out0 -- b.in0
scalar 1/2"""

WIRE = """@rhs =
  dim d = 3
  s = X(0 -> 1, d)
  f = F(d)
  z = Z(1 -> 1, d)
  wire s.out0 -- f.in0, f.out0 -- z.in0
  outputs z.out0"""

SCALED = """load
  dim d = 3
  count n = 2
  s = X(0 -> 1, d)
  f = F(d)
  z = Z(1 -> 1, d)
  y = Z(1 -> 1, d)
  wire s.out0 -- f.in0, f.out0 -- z.in0, z.out0 -- y.in0
  outputs y.out0
  scalar n - 1"""

CHAINED = """load
  dim d = 3
  count n = 2
  s = X(0 -> 1, d)
  f = F(d)
  z = Z(1 -> 1, d)
  wire s.out0 -- f.in0, f.out0 -- z.in0
  repeat n as C: z
  chain C: z.out0 -> z.in0
  outputs z.out0
  scalar n - 1"""


@pytest.mark.parametrize(
    ("load", "clauses", "action", "in_lean"),
    [
        (SCALED, "d = 3, n = 2", "lean", True),
        (SCALED, "d = 3, n = 2", "lean notexts", False),
        (SCALED, "n = 2", "lean", False),
        (CHAINED, "d = 3, n = 2", "lean", False),
    ],
)
def test_a_certified_restricted_pair_says_who_substituted(
    load: str, clauses: str, action: str, in_lean: bool
) -> None:
    s = _session(WIRE, load, f"decide against @rhs for {clauses}")
    text = format_outcome(run(s, f"certificate {action}"))
    assert "uncertified" not in text.lower()
    assert ("theorem main_text" in text) == (action == "lean" and load is SCALED)
    assert (kernel.SUBSTITUTED_IN_LEAN in text) == in_lean
    assert (kernel.SUBSTITUTED in text) != in_lean
    assert ("Lean did not" in text) != in_lean


def test_a_restricted_symbolic_proof_of_another_pair_is_refused() -> None:
    left, right = parse_dsl(CLOSED), parse_dsl(CLOSED.replace("1/2", "1/3"))
    other = kernel.symbolic(right, right)
    proof = kernel.RestrictedProof(other, parse_restriction({"d": "= 2"}), left, left, False)
    with pytest.raises(kernel.KernelError, match="not about the restricted pair"):
        kernel.restricted_symbolic(proof)


TRACED = """@traced =
  dim d = 2
  z = Z(0 -> 2, d)
  g = G(1 -> 0, d)
  wire z.out0 -- g.in0
  outputs z.out1"""


def test_a_restricted_pair_with_a_discard_exports_over_its_doubles() -> None:
    load = TRACED.replace("@traced =", "load") + "\n  scalar d - 1"
    s = _session(TRACED, load, "decide against @traced for d = 2")
    outcome = run(s, "certificate lean notexts")
    assert outcome.ok, format_outcome(outcome)
    assert kernel.CHANNELS_NOTE in format_outcome(outcome)


def test_a_symbolic_proof_over_the_doubles_is_accepted() -> None:
    left = parse_dsl(TRACED.partition("\n")[2])
    pair = subst_pair(left, left, parse_restriction({"d": "= 2"}))
    inner = kernel.symbolic(double(pair[0]), double(pair[1]))
    proof = kernel.RestrictedProof(inner, parse_restriction({"d": "= 2"}), left, left, False)
    assert kernel.diagram_level(kernel.restricted_symbolic(proof).source)
