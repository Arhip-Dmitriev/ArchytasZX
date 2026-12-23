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

"""Lean output for one qubit network in closed form. export_cell writes the network of a
diagram with b boundary labels, its path sum reduced to a sum with no path variable by the
steps of lean_pathsum.export_net, and ``{name}Eval``: at every boundary assignment in range the
network's value is its constant times ``[every constraint and row of the reduced sum vanishes]``
at the boundary bits, the phase a multiple of M there by ``decide`` over the 2^b bit vectors
(``phase_ok``), through ``val_final_one`` (ArchytasZX/CellEval.lean)."""

from __future__ import annotations

from archytaszx.algebra.pathsum import PathSumUnsupported
from archytaszx.diagram.graph import Diagram

_TAIL = "/-- The two networks are equal. -/"


def export_cell(diagram: Diagram, name: str = "cell") -> str:
    """Lean 4 source proving ``{name}Eval`` (see the module docstring) for ``diagram``; raises
    :class:`PathSumUnsupported` when its path sum keeps a path variable or its phase is not a
    multiple of the modulus wherever the constraints and rows vanish."""
    from archytaszx.semantics.lean_pathsum import export_net

    src = export_net(diagram, diagram, name, batch=False)
    head, sep, _rest = src.partition(_TAIL)
    if not sep or "final_sound" not in _rest or "finalS_sound" in _rest:
        raise PathSumUnsupported("the reduced sum keeps a path variable or a support row")
    m = _modulus(src)
    fac = _fac(src)
    c_l = _const(src)
    b = _boundary(_rest)
    vs = [f"v{i}" for i in range(b)]
    bits = " ".join(f"(v {i})" for i in range(b))
    lst = "[" + ", ".join(vs) + "]"
    data = "(netDataD digL NL (psL.map Prod.snd))"
    pin = ""
    if "def pinsL : RenT" in head:
        pin = f" pins_sound {m} _ pinsL {data} _ pinsL_ok,"
        data = f"(pinsS pinsL {data})"
    lines = [
        head.rstrip(),
        "",
        "/-- Bit values as an assignment of the variables `0 … b - 1`. -/",
        f"def gb ({' '.join(vs)} : ZMod 2) (x : ℕ) : ZMod 2 := ({lst} : List (ZMod 2)).getD x 0",
        "",
        f"theorem phase_ok : ∀ {' '.join(vs)} : ZMod 2,",
        f"    (∀ q ∈ runL.cons ++ runL.rows, fz (gb {' '.join(vs)}) q = 0) →",
        f"      pn (gb {' '.join(vs)}) runL.phase % {m} = 0 := by",
        "  decide +kernel",
        "",
        "/-- The network's value: its constant times the indicator of the reduced constraints and",
        "rows at the boundary bits. -/",
        f"theorem {name}Eval (σ : ℕ → ℕ) (hσ : InRange E NL.bnd σ) :",
        "    let v : ℕ → ZMod 2 := fun x => ((σ x : ℕ) : ZMod 2)",
        f"    eval E NL σ = (({fac}) * ({c_l})) *",
        f"      (if ∀ q ∈ runL.cons ++ runL.rows, fz (gb {bits}) q = 0 then 1 else 0) := by",
        "  intro v",
        f"  have hb : ∀ x ∈ {list(range(b))}, dbits ownL (clamp NL.bnd σ) x = gb {bits} x := by",
        "    intro x hx",
        "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx",
        f"    rcases hx with {' | '.join('rfl' for _ in range(b))}",
        *(
            f"    · rw [dbits, show List.lookup {i} ownL = some ({i}, 0) by decide +kernel]\n"
            "      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]"
            for i in range(b)
        ),
        (
            f"  rw [netL.eval_eq σ hσ, cL,{pin} run_sound {m} (by norm_num) stepsL _ _ _ runL_ok, "
            "facL,"
        ),
        f"    val_agree {m} _ (run {m} stepsL _) {list(range(b))} _ _",
        "      (by rw [runL_eq]; decide +kernel) (by rw [runL_eq]; decide +kernel) hb,",
        f"    val_final_one {m} (by norm_num) _ _ _ (by rw [runL_eq]; decide +kernel)",
        "      (fun h => by",
        "        have h' := phase_ok _ _ _ _ _ _ (by rw [← runL_eq]; exact h)".replace(
            "_ _ _ _ _ _", " ".join("_" for _ in range(b))
        ),
        "        rw [← runL_eq] at h'",
        f"        refine ⟨pn (gb {bits}) (run {m} stepsL {data}).phase / {m}, ?_⟩",
        "        push_cast",
        "        omega)]",
        "  rw [runL_eq]",
        "  split_ifs <;> simp",
        "",
        "end ArchytasZX.PathSumNetProof",
        "",
    ]
    out = "\n".join(lines)
    return out.replace(
        "import ArchytasZX.PathSumNetW",
        "import ArchytasZX.PathSumNetW\nimport ArchytasZX.CellEval",
        1,
    )


def _modulus(src: str) -> int:
    for ln in src.splitlines():
        if ln.startswith("run_chain runL "):
            return int(ln.split()[2])
    raise PathSumUnsupported("no run chain")


def _fac(src: str) -> str:
    for ln in src.splitlines():
        if ln.startswith("theorem facL : facs stepsL = "):
            return ln.split(" = ", 1)[1].removesuffix(" := by").strip()
    raise PathSumUnsupported("no step factor")


def _const(src: str) -> str:
    for ln in src.splitlines():
        if ln.startswith("theorem cL : (joinAll (psL.map Prod.snd)).c = "):
            return ln.split(" = ", 1)[1].removesuffix(" := by").strip()
    raise PathSumUnsupported("no fragment constant")


def _boundary(proof: str) -> int:
    for ln in proof.splitlines():
        if "val_agree" in ln and "[" in ln:
            return len(ln.split("[", 1)[1].split("]", 1)[0].split(","))
    raise PathSumUnsupported("no boundary agreement")
