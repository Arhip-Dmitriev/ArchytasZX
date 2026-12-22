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

"""Circuit conversions of benchmarks.tools.rival against Qiskit operators."""

from __future__ import annotations

from typing import Any

import numpy as np
import pytest


def _qram_circuit() -> Any:
    """The Qiskit circuit of qram/main at n = 2 (7 qubits, idle wires included)."""
    from benchmarks import subject
    from benchmarks.tools import rival

    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == "qram/main")
    return rival.qiskit_circuit(rival.qubit_ir(inst, 2))[0]


def test_qasm_keeps_the_map() -> None:
    """qasm_and_phase and transpiled give the operator of the circuit on every input."""
    pytest.importorskip("qiskit")
    from qiskit import qasm2
    from qiskit.quantum_info import Operator

    from benchmarks.tools import rival

    qc = _qram_circuit()
    want = Operator(qc).data
    text, phase = rival.qasm_and_phase(qc)
    back = qasm2.loads(text)
    back.global_phase = phase
    assert np.abs(Operator(back).data - want).max() < 1e-8
    t = rival.transpiled(qc, rival.QELIB_BASIS)
    assert np.abs(Operator(t).data - want).max() < 1e-8


def test_phase_functions_keep_exact_angles() -> None:
    """A PhaseFn on 3 wires is its diagonal, and its rz angles are exact multiples of pi down to
    a turn of 2^-70."""
    pytest.importorskip("qiskit")
    from fractions import Fraction

    from qiskit import qasm2
    from qiskit.quantum_info import Operator

    from benchmarks import ir
    from benchmarks.tools import rival

    vals = [Fraction(0), Fraction(1, 3), Fraction(2, 7), Fraction(1, 2**70), Fraction(5, 8)]

    def f(x: tuple[int, ...]) -> Fraction:
        return vals[(x[0] + 2 * x[1] + 3 * x[2]) % len(vals)] + Fraction(x[0] * x[2], 2**70)

    c = ir.Circuit(("a", "b", "e"), (ir.PhaseFn(("a", "b", "e"), f),))
    qc = rival.qiskit_circuit(c)[0]
    diag = []
    for k in range(8):
        x = (k >> 2 & 1, k >> 1 & 1, k & 1)
        diag.append(np.exp(2j * np.pi * float(f(x))))
    want = rival._little(np.diag(diag), 3)
    assert np.abs(Operator(qc).data - want).max() < 1e-12
    text, phase = rival.qasm_and_phase(qc)
    angles = [line.split("(")[1].split(")")[0] for line in text.splitlines() if "rz(" in line]
    assert angles and all("pi" in a for a in angles)
    assert any("/" in a and int(a.split("/")[1]) % 2**69 == 0 for a in angles)
    back = qasm2.loads(text)
    back.global_phase = phase
    assert np.abs(Operator(back).data - want).max() < 1e-12


def test_scalar_parts_drop_an_imaginary_residue() -> None:
    """The qubitization_chebyshev scalar -(-1)^(1/4)/2 + (-1)^(3/4)/2 is -1/sqrt2."""
    import math

    import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

    from benchmarks.tools import rival

    v = -((-1) ** sp.Rational(1, 4)) / 2 + (-1) ** sp.Rational(3, 4) / 2
    zero, lg, arg = rival.scalar_parts(v)
    assert not zero and abs(lg - math.log(0.5) / 2) < 1e-12 and abs(arg - math.pi) < 1e-12
    with pytest.raises(ValueError, match="not real"):
        rival._real(sp.I)


def test_phase_rules_take_the_point_n() -> None:
    """A ZPhase rule in n and k at n = 4 is diag(1, -1); ZPhase/XPhase entries keep the k = 0
    phase as a global phase."""
    pytest.importorskip("qiskit")
    from qiskit.quantum_info import Operator

    from benchmarks import ir
    from benchmarks.tools import rival

    rule = ir.ZPhase("a", rule="k*n*(n-1)*(n-2)*(n-3)/(24*d)")
    qc = rival.qiskit_circuit(rival._at_n(ir.Circuit(("a",), (rule,)), 4))[0]
    assert np.abs(Operator(qc).data - np.diag([1, -1])).max() < 1e-12
    ent = ir.Circuit(("a",), (ir.ZPhase("a", entries={0: "1/4", 1: "1/2"}),))
    qc = rival.qiskit_circuit(ent)[0]
    assert np.abs(Operator(qc).data - np.diag([1j, -1])).max() < 1e-12
    xent = ir.Circuit(("a",), (ir.XPhase("a", entries={0: "1/4", 1: "1/2"}),))
    h = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    qc = rival.qiskit_circuit(xent)[0]
    assert np.abs(Operator(qc).data - h @ np.diag([1j, -1]) @ h).max() < 1e-12


def test_allocation_failures_are_oom() -> None:
    """A worker abort on a failed Rust allocation, a worker MemoryError chain and an mmap
    ImportError in prepare classify as oom; an exit without such text stays error."""
    from benchmarks import outcomes

    def killed(detail: str, code: int) -> dict[str, Any]:
        rec = {"tool": "quizx", "outcome": "error", "killed_in": "prepare", "exit": code}
        return outcomes.classify({**rec, "kill": f"exit {code}", "detail": detail})

    rust = killed("memory allocation of 32768 bytes failed\nnote: run with RUST_BACKTRACE=1", -6)
    chain = killed("Error\n\nDuring handling of the above exception:\n\nMemoryError", 1)
    assert (rust["outcome"], chain["outcome"]) == ("oom", "oom")
    assert killed("", -11)["outcome"] == "error"
    msg = "ImportError: /x/mtrand.so: failed to map segment from shared object"
    rec = {"tool": "autoq_para", "outcome": "harness_error", "reason": f"prepare: {msg}"}
    assert outcomes.classify({**rec, "detail": msg})["outcome"] == "oom"


def test_a_rival_exit_on_a_failed_allocation_is_oom() -> None:
    """A rival check ending in error with glibc's TLS allocation abort is oom (memory.rival);
    a binary exiting 1 with an allocation failure on stdout is oom; a plain exit stays error."""
    import sys

    from benchmarks import outcomes
    from benchmarks.tools import rival

    def cause(detail: str) -> tuple[str, str]:
        check = {"status": "error", "detail": detail}
        out = outcomes.classify({"tool": "tket", "outcome": "error", "stages": {"check": check}})
        return out["outcome"], out["cause"]

    assert cause("cannot allocate memory for thread-local data: ABORT") == ("oom", "memory.rival")
    assert cause("std::bad_alloc") == ("oom", "memory.rival")
    assert cause("segmentation fault") == ("error", "rival.exit")
    script = "import sys; print('Cannot allocate memory'); sys.exit(1)"
    assert rival.run_binary([sys.executable, "-c", script], 30)["status"] == "oom"
    plain = rival.run_binary([sys.executable, "-c", "import sys; sys.exit(3)"], 30)
    assert plain["status"] == "error"


def test_remaining_error_groups_classify() -> None:
    """qcec's qubit cap is unsupported; a numpy allocation failure in decide, an OpenBLAS
    allocation failure at a worker exit and a rival null return near the cap are oom; a worker
    exiting on PrepareTimeout is a timeout."""
    from benchmarks import outcomes

    def rival(tool: str, detail: str, peak: float | None = None) -> tuple[str, str]:
        check: dict[str, Any] = {"status": "error", "detail": detail}
        if peak is not None:
            check["peak_mb"] = peak
        out = outcomes.classify({"tool": tool, "outcome": "error", "stages": {"check": check}})
        return out["outcome"], out["cause"]

    def killed(tool: str, detail: str) -> tuple[str, str]:
        rec = {"tool": tool, "outcome": "error", "killed_in": "prepare", "exit": 1}
        out = outcomes.classify({**rec, "kill": "exit 1", "detail": detail})
        return out["outcome"], out["cause"]

    cap = "ValueError: Requested too many qubits from package. Qubit datatype only allows up to"
    assert rival("qcec", cap) == ("unsupported", "unsupported.qubit_cap")
    null = "SystemError: error return without exception set"
    assert rival("tket", null, 3300.0) == ("oom", "memory.rival")
    assert rival("tket", null, 100.0)[0] == "error"
    blas = "OpenBLAS error: Memory allocation still failed after 10 retries, giving up."
    assert killed("qcec", blas) == ("oom", "memory.error")
    assert killed("quizx", "PrepareTimeout") == ("timeout", "limit.prepare_cpu")
    rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error"}
    numpy = "RuntimeError: error: Unable to allocate 64.0 GiB for an array with shape (2, 2)"
    rec["stages"] = {"generate": {"status": "ok"}, "decide": {"status": "error", "detail": numpy}}
    out = outcomes.classify(rec)
    assert (out["outcome"], out["cause"]) == ("oom", "memory.error")


def test_a_driver_run_records_its_peak(monkeypatch: pytest.MonkeyPatch, tmp_path: Any) -> None:
    """run_driver records peak_mb on a driver's crash and on its result."""
    import sys
    from pathlib import Path

    from benchmarks.tools import rival

    monkeypatch.setattr(rival, "python", lambda env: Path(sys.executable))
    monkeypatch.setattr(rival, "DRIVERS", tmp_path)
    (tmp_path / "crash.py").write_text("raise SystemError('error return without exception set')")
    (tmp_path / "fine.py").write_text("print('{\"x\": 1}')")
    crash = rival.run_driver("env", "crash", {}, 30)
    fine = rival.run_driver("env", "fine", {}, 30)
    assert crash["status"] == "error" and crash["peak_mb"] > 0
    assert fine["status"] == "ok" and fine["x"] == 1 and fine["peak_mb"] > 0


def test_feynman_refuses_a_boundary_mismatch() -> None:
    """feynman._interface tells a 3-wire state from a 2-wire one and an input from an Init."""
    from benchmarks import ir
    from benchmarks.tools import feynman

    two = ir.Circuit(("a", "b"), (ir.Init("a", 0), ir.Init("b", 0)))
    three = ir.Circuit(("a", "b", "c"), (ir.Init("a", 0), ir.Init("b", 0), ir.Init("c", 0)))
    half = ir.Circuit(("a", "b"), (ir.Init("a", 0),))
    assert feynman._interface(two) == (2, frozenset({0, 1}))
    assert feynman._interface(three) != feynman._interface(two) != feynman._interface(half)


def test_engine_memory_errors_are_oom() -> None:
    """An ArchytasZX decide stage failing with the engine's RuntimeError around a MemoryError
    (plain, in a load line, in an @rhs line) is oom; another load error stays load_refused."""
    from benchmarks import outcomes

    def run(detail: str) -> tuple[str, str]:
        rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error"}
        rec["stages"] = {
            "generate": {"status": "ok"},
            "decide": {"status": "error", "detail": detail},
        }
        out = outcomes.classify(rec)
        return out["outcome"], out["cause"]

    for text in ("error: MemoryError", "load: error: MemoryError", "@rhs =: error: MemoryError:"):
        assert run(f"RuntimeError: {text}\n(detail)") == ("oom", "memory.error")
    assert run("RuntimeError: load: error: bad token") == ("error", "engine.load_refused")


def test_engine_size_bound_refusals_are_oom() -> None:
    """A load line the engine's parser refuses by a size bound (a power or product too large, a
    leg count above the bound) is oom with cause limit.load_size."""
    from benchmarks import outcomes

    def run(detail: str) -> tuple[str, str]:
        rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error"}
        rec["stages"] = {
            "generate": {"status": "ok"},
            "decide": {"status": "error", "detail": detail},
        }
        out = outcomes.classify(rec)
        return out["outcome"], out["cause"]

    for text in (
        "load: error: power (2)^(2999) is too large",
        "@rhs =: error: power (about 2^60)^(about 2^11) is too large",
        "load: error: product is too large",
        "@rhs =: error: leg count above the bound of 4096",
    ):
        assert run(f"RuntimeError: {text}\n(detail)") == ("oom", "limit.load_size")
    assert run("RuntimeError: load: error: power of a symbol") == ("error", "engine.load_refused")


def test_null_return_near_the_cap_is_oom() -> None:
    """An ArchytasZX decide stage failing with "error return without exception set" is oom when
    its peak is within 10% of the worker cap (the record's, else 3481 MiB), else an error."""
    from benchmarks import outcomes

    def run(peak: float, cap: int | None) -> tuple[str, str]:
        rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error"}
        if cap is not None:
            rec["memory_cap_mb"] = cap
        detail = "RuntimeError: error: error return without exception set\n(detail)"
        rec["stages"] = {
            "generate": {"status": "ok"},
            "decide": {"status": "error", "detail": detail, "peak_mb": peak},
        }
        out = outcomes.classify(rec)
        return out["outcome"], out["cause"]

    assert run(3305.8, None) == ("oom", "memory.error")
    assert run(1200.0, None) == ("error", "engine.exception")
    assert run(1900.0, 2000) == ("oom", "memory.error")
    assert run(3305.8, 8000) == ("error", "engine.exception")


def test_null_call_return_near_the_cap_is_oom() -> None:
    """ghz_x_basis/main! n = 1882, d = 5: Symbol.__new__ returning NULL at 3239 MiB is oom."""
    from benchmarks import outcomes

    detail = (
        "RuntimeError: error: <function Symbol.__new__ at 0x154d0ede19e0> returned NULL"
        " without setting an exception\n(detail)"
    )
    rec: dict[str, Any] = {"tool": "archytaszx", "outcome": "error", "memory_cap_mb": 3481}
    rec["stages"] = {
        "generate": {"status": "ok"},
        "decide": {"status": "error", "detail": detail, "peak_mb": 3239.0},
    }
    out = outcomes.classify(rec)
    assert (out["outcome"], out["cause"]) == ("oom", "memory.error")


def test_dizx_amounts_take_the_point_n() -> None:
    """DiZX Clifford ops of Z^(n(n+1)/2) X^n at n = 4, d = 3: Z^1, and X^1 as HAD, Z, HAD^3."""
    from benchmarks import ir
    from benchmarks.tools import dizx, rival

    c = ir.Circuit(("a",), (ir.Z("a", "n*(n+1)/2"), ir.X("a", "n")))
    ops = dizx.clifford_ops(rival._at_n(c, 4), 3)
    assert ops == [["Z", [0], 1], ["HAD", [0], 1], ["Z", [0], 1], ["HAD", [0], 3]]


def test_a_native_panic_is_the_rivals_error() -> None:
    """A QuiZX panic surfacing at a driver line that names no QuiZX call is rival.exception; a
    plain driver exception there stays harness.driver."""
    from benchmarks import outcomes

    tail = (
        'Traceback (most recent call last):\n  File "/r/benchmarks/tools/drivers/zx.py", '
        "line 122, in _ip\n    return g.scalar if g.num_vertices() == 0 else None\n"
    )
    panic = (
        "thread '<unnamed>' (3263347) panicked at quizx/src/scalar.rs:94:25:\n"
        + tail
        + "pyo3_runtime.PanicException: DyadicExponentOverflowError"
    )

    def cause(detail: str) -> tuple[str, str]:
        check = {"status": "error", "detail": detail}
        rec = {"tool": "quizx", "outcome": "error", "stages": {"check": check}}
        out = outcomes.classify(rec)
        return out["outcome"], out["cause"]

    assert cause(panic) == ("error", "rival.exception")
    assert cause(tail + "KeyError: 'x'") == ("harness_error", "harness.driver")


def test_a_long_traceback_keeps_its_exception() -> None:
    """A rival traceback longer than a cause_message keeps its tail (the exception); a long
    decide reason keeps its head."""
    from benchmarks import outcomes

    frame = '  File "/r/site-packages/cirq/x.py", line 1, in f\n    g()\n'
    detail = "Traceback (most recent call last):\n" + frame * 40 + "IndexError: string index"
    check = {"status": "error", "detail": detail}
    out = outcomes.classify({"tool": "cirq", "outcome": "error", "stages": {"check": check}})
    assert out["cause"] == "rival.exception"
    assert out["cause_message"].endswith("IndexError: string index")
    assert len(out["cause_message"]) == outcomes.MESSAGE_CHARS
    reason = "normal forms differ; " + "x" * 400
    assert outcomes.clip(reason) == reason[: outcomes.MESSAGE_CHARS]


def test_cirq_past_einsum_subscripts_is_unsupported() -> None:
    """Cirq at d = 1 on a unitary of more einsum subscripts than numpy names (cyclic_shift
    n = 29: 60 axes and a 2-qudit gate) is unsupported before its driver runs."""
    from benchmarks import subject
    from benchmarks.tools import cirq

    inst = next(
        i for i in subject.instances(list(subject.catalogue())) if i.id == "cyclic_shift/main"
    )
    out = cirq.run(inst, {"point": (29, 1), "config": {"stages": {"timeout_seconds": 1}}})
    assert out["outcome"] == "unsupported"
    assert out["unsupported_code"] == "einsum_subscripts"


def test_result_encoding_survives_a_memory_error(monkeypatch: pytest.MonkeyPatch) -> None:
    """worker.encode_result drops the span trees when encoding the whole record raises
    MemoryError; an ArchytasZX worker dying of a MemoryError traceback is oom."""
    import json

    from benchmarks import outcomes, worker

    real = json.dumps

    def dumps(obj: Any, **kw: Any) -> str:
        if "spans" in real(obj, **kw):
            raise MemoryError
        return real(obj, **kw)

    monkeypatch.setattr(json, "dumps", dumps)
    out = {"outcome": "timeout", "stages": {"decide": {"status": "timeout", "spans": [1] * 9}}}
    rec = json.loads(worker.encode_result(out)[len(worker.RESULT) :])
    assert rec["result_encode"] == "MemoryError"
    assert rec["stages"] == {"decide": {"status": "timeout"}}
    assert worker.encode_spans([{"name": "spans"}]) is None
    assert worker.encode_spans([{"name": "x"}]) == worker.SPANS + '[{"name": "x"}]'
    killed = {"tool": "archytaszx", "outcome": "error", "killed_in": "decide", "exit": 1}
    detail = 'File "json/encoder.py", line 258, in iterencode\nMemoryError'
    out2 = outcomes.classify({**killed, "kill": "exit 1", "detail": detail})
    assert (out2["outcome"], out2["cause"]) == ("oom", "memory.error")


def test_pair_phase_is_exact() -> None:
    """A PairPhase is its diagonal, global phase included, directly and through QASM, and keeps
    an angle of 2^-70 turns exactly."""
    pytest.importorskip("qiskit")
    from qiskit import qasm2
    from qiskit.quantum_info import Operator

    from benchmarks import ir
    from benchmarks.tools import rival

    rule = {(x, y): 1 / 5 + x / 7 + 2 * y / 3 - 3 * x * y / 16 for x in (0, 1) for y in (0, 1)}
    gate = ir.PairPhase("a", "b", "1/5 + x/7 + 2*y/3 - 3*x*y/2^(d+2)")
    qc = rival.qiskit_circuit(ir.Circuit(("a", "b"), (gate,)))[0]
    want = np.diag([np.exp(2j * np.pi * rule[x, y]) for y in (0, 1) for x in (0, 1)])
    assert np.abs(Operator(qc).data - want).max() < 1e-12
    text, phase = rival.qasm_and_phase(qc)
    back = qasm2.loads(text)
    back.global_phase = phase
    assert np.abs(Operator(back).data - want).max() < 1e-12
    tiny = ir.Circuit(("a", "b"), (ir.PairPhase("a", "b", "x*y/2^70"),))
    text = rival.qasm(rival.qiskit_circuit(tiny)[0])
    assert text.count(f"rz(pi/{2**70})") == 2 and text.count(f"rz(-pi/{2**70})") == 1


@pytest.mark.parametrize("key", ["draper_boxed", "fca_boxed"])
@pytest.mark.parametrize("n", [1, 2, 3])
def test_boxed_adder_operator_is_the_specification(key: str, n: int) -> None:
    """The Qiskit operator of the boxed adder equals the specification, and of the adder with
    a global phase of 1/7 turn does not."""
    pytest.importorskip("qiskit")
    from qiskit.quantum_info import Operator

    from benchmarks import breaks, subject
    from benchmarks.tools import rival

    name = f"zz_adder_families/{key}"
    inst = next(i for i in subject.instances(list(subject.catalogue())) if i.id == name)
    var = next(iter(breaks.variants("global_phase", inst, {"false_set": {}})))
    edit = breaks.Edit("global_phase", var.label, var.params)
    bad = subject.Instance(inst.subject, inst.equation, inst.restriction, edit)

    def gap(i: Any) -> float:
        c = rival.qubit_ir(i, n)
        m = len(c.wires)
        spec = rival._little(rival.spec_tensor(i, n, 2).reshape(2**m, 2**m), m)
        return float(np.abs(Operator(rival.qiskit_circuit(c)[0]).data - spec).max())

    assert gap(inst) < 1e-10
    assert gap(bad) > 0.5
