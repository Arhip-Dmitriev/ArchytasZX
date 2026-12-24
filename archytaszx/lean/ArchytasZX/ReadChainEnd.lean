/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Read

/-!
# A chain that ends on a spider with fanned legs

`chain_end_differ`, `chain_end_not_same`: the text `TL`, whose chain ends on a leg that moves when the
box is copied, is not the tensor it would be with the leg's place before the copying (`TR`).
-/

namespace ArchytasZX.Read.ChainEnd

open Diagram

/-- A chain that ends on the spider `a` after a leg of `a` wired into the box. -/
def TL : String := "t = Z(1 -> 2, 2)\na = Z(2 -> 0, 2)\nwire t.out1 -- a.in0, t.out0 -- a.in1\nrepeat 2 as b: t\nchain b: t.out0 -> t.in0"
/-- The tensor of `TL` with its last chain wire on that leg. -/
def TR : String := "c = Z(1 -> 0, 2) weight {1: 0}"
def SL : Src := (read TL).getD {}
def SR : Src := (read TR).getD {}
def DL : Diagram := (SL.meant false).getD ⟨[], [], [], [], []⟩
def DR : Diagram := (SR.meant false).getD ⟨[], [], [], [], []⟩

def XL : Diagram := ⟨[⟨3, .Z, 2, 0, [2, 2], [2]⟩, ⟨4, .Z, 2, 0, [2, 2], [2]⟩, ⟨1, .Z, 2, 0, [], [2, 2, 2]⟩],
  [(⟨3, true, 1⟩, ⟨1, false, 0⟩), (⟨4, true, 1⟩, ⟨1, false, 1⟩), (⟨3, true, 0⟩, ⟨4, false, 0⟩),
    (⟨4, true, 0⟩, ⟨1, false, 2⟩)], [], [⟨3, false, 0⟩], []⟩
def XR : Diagram := ⟨[⟨0, .ZW, 2, 396, [], [2]⟩], [], [], [⟨0, false, 0⟩], []⟩

theorem hL : read TL = some SL := by decide +kernel
theorem hR : read TR = some SR := by decide +kernel
theorem mL : SL.meant (SL.mixed || SR.mixed) = some XL := by decide +kernel
theorem mR : SR.meant (SL.mixed || SR.mixed) = some XR := by decide +kernel
theorem mix : (SL.mixed || SR.mixed) = false := by decide +kernel
theorem pL : SL.phases = [] := by decide +kernel
theorem sL : SL.scalar = [] ∧ SL.each = [] ∧ SR.scalar = [] ∧ SR.each = [] := by decide +kernel
theorem pR : SR.phases = [(99, [(.w 49 0 1, .num 0)])] := by decide +kernel
theorem fL : SL.fit = true ∧ SR.fit = true := by decide +kernel
theorem wL : (∀ w ∈ SL.wires, SL.dia.portDim w.1 = SL.dia.portDim w.2) ∧ (∀ w ∈ SR.wires, SR.dia.portDim w.1 = SR.dia.portDim w.2) := by decide +kernel
theorem ioL : (∀ p ∈ SL.outs, p.out = true) ∧ (∀ p ∈ SL.ins, p.out = false) ∧ (∀ p ∈ SR.outs, p.out = true) ∧ (∀ p ∈ SR.ins, p.out = false) := by decide +kernel
theorem oL : SL.Once := by unfold Src.Once; decide +kernel
theorem oR : SR.Once := by unfold Src.Once; decide +kernel
theorem d2 (s : Src) : s.env.dimv 2 = 2 := by simp [Src.env]
theorem phz (j : ℕ) : SL.env.phase 0 j = 0 := by simp [Src.env, pL, phaseAt, at_]
theorem cf (j : ℕ) : SR.env.coef 396 j = if j = 0 then 1 else if j = 1 then 0 else 1 := by
  by_cases h0 : j = 0
  · simp [Src.env, pR, weightAt, h0]
  · by_cases h1 : j = 1
    · subst h1; simp [Src.env, pR, weightAt, at_, isAt, List.lookup, Ex.val]
    · have : ¬ (1 = j) := fun h => h1 h.symm
      simp [Src.env, pR, weightAt, at_, isAt, List.lookup, h0, h1, this]

theorem lin : Finset.range 2 = {0, 1} := by decide

theorem evR (σ : ℕ → ℕ) (h : σ 0 < 2) : XR.eval SR.env σ = if σ 0 = 0 then 1 else 0 := by
  have hl : XR.locate ⟨0, false, 0⟩ = some (.inl 0) := by decide
  have : σ 0 = 0 ∨ σ 0 = 1 := by omega
  rcases this with h | h <;>
  simp [Diagram.eval, sumOver, XR, DNode.node, val, tZw, Finset.sum_range_succ, d2, cf, Diagram.value, Diagram.locate, Diagram.bnd, h]

theorem evL (σ : ℕ → ℕ) (h : σ 0 < 2) : XL.eval SL.env σ = 1 := by
  have l1 : XL.locate ⟨3, false, 0⟩ = some (.inl 0) := by decide
  have l2 : XL.locate ⟨3, true, 0⟩ = some (.inr 2) := by decide
  have l3 : XL.locate ⟨3, true, 1⟩ = some (.inr 0) := by decide
  have l4 : XL.locate ⟨4, false, 0⟩ = some (.inr 2) := by decide
  have l5 : XL.locate ⟨4, true, 0⟩ = some (.inr 3) := by decide
  have l6 : XL.locate ⟨4, true, 1⟩ = some (.inr 1) := by decide
  have l7 : XL.locate ⟨1, false, 0⟩ = some (.inr 0) := by decide
  have l8 : XL.locate ⟨1, false, 1⟩ = some (.inr 1) := by decide
  have l9 : XL.locate ⟨1, false, 2⟩ = some (.inr 3) := by decide
  have w0 : XL.wireDim 0 = 2 := by decide
  have w1 : XL.wireDim 1 = 2 := by decide
  have w2 : XL.wireDim 2 = 2 := by decide
  have w3 : XL.wireDim 3 = 2 := by decide
  have hn : XL.nodes = [⟨3, .Z, 2, 0, [2, 2], [2]⟩, ⟨4, .Z, 2, 0, [2, 2], [2]⟩, ⟨1, .Z, 2, 0, [], [2, 2, 2]⟩] := rfl
  have hw : List.range XL.wires.length = [0, 1, 2, 3] := by decide
  have r2 : List.range 2 = [0, 1] := by decide
  have r3 : List.range 3 = [0, 1, 2] := by decide
  have hc : σ 0 = 0 ∨ σ 0 = 1 := by omega
  unfold Diagram.eval
  rw [hw, hn]
  rcases hc with h | h <;>
  simp [sumOver, w0, w1, w2, w3, d2, DNode.node, r2, r3, val, Diagram.value, l1, l2, l3, l4, l5, l6, l7, l8, l9, tZ,
    Finset.sum_range_succ, phz, ex, h, Function.update, -Finset.sum_boole]

/-- The chain's last wire is on the leg after the two fanned ones: the texts differ. -/
theorem chain_end_differ : Differ TL TR := by
  unfold Differ DifferAt Compare
  refine ⟨by simp, SL, SR, hL, hR, oL, oR, ⟨fun w hw => by rw [wL.1 w hw], ioL.1, ioL.2.1, fL.1⟩,
    ⟨fun w hw => by rw [wL.2 w hw], ioL.2.2.1, ioL.2.2.2, fL.2⟩, XL, XR, mL, mR,
    by unfold Placed; decide +kernel, by unfold Placed; decide +kernel, fun h => ?_⟩
  have h1 := h.2.2 (fun _ => 1) (fun i hi => by
    have hi : i = 0 := by have : XL.bnd.length = 1 := by decide
                          omega
    subst hi
    rw [show XL.bdims.getD 0 0 = 2 by decide, d2]
    exact Nat.one_lt_two)
  rw [evL _ Nat.one_lt_two, evR _ Nat.one_lt_two] at h1
  simp [mix, Src.tot, sL.1, sL.2.1, sL.2.2.1, sL.2.2.2] at h1

theorem chain_end_not_same : ¬ Same TL TR := by
  rintro ⟨-, a, b, ha, hb, -, -, -, -, x, y, hx, hy, -, -, h⟩
  obtain ⟨-, a', b', ha', hb', -, -, -, -, x', y', hx', hy', -, -, h'⟩ := chain_end_differ
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  exact h' h

end ArchytasZX.Read.ChainEnd
