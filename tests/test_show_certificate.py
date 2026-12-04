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

from archytaszx.repl.commands import Session, format_outcome, proof_text, run
from archytaszx.semantics import kernel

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
