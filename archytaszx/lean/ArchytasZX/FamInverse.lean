/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQft
import ArchytasZX.FamReg
import ArchytasZX.FamWord
import ArchytasZX.RadixPass

/-!
# The inverse QFT circuit is the inverse Fourier matrix

`DV`: the inverse circuit in one box. `DR3`: `n` digits, digit `0` least significant, bound to the
register, `F` three times, the register split with digit `0` most significant. `famQftInverse`: the
same tensor for every `n` and `d > 0`.
-/

namespace ArchytasZX

namespace FamInverse

open List Diagram FamDiagram FamReg

/-- The inverse circuit. -/
def DV : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0, 0], [0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .F, 0, 0, [0], [0]⟩,
          ⟨3, .F, 0, 0, [0], [0]⟩, ⟨4, .Z, 0, 0, [0], [0, 0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩),
          (⟨2, true, 0⟩, ⟨3, false, 0⟩), (⟨3, true, 0⟩, ⟨4, false, 0⟩)],
        outs := [⟨4, true, 0⟩], ins := [⟨0, false, 0⟩],
        boxes := [⟨0, 0, none, [0, 1, 2, 3, 4], []⟩] },
    links := [], pairs := [⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩],
    ph := [], dim := [(5, fun _ c => c)], legs := [] }

/-- The wire value a leg carries: `0` the output digit, `1` the input digit, `2` and `3` the values
between the boxes. -/
def cls (p : Port) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then 1 else if p.node = 1 ∨ p = ⟨2, false, 0⟩ then 2
  else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then 3 else 0

/-- The leg every leg of a value is led to. -/
def root (c : ℕ) : Port :=
  if c = 0 then ⟨4, true, 0⟩ else if c = 1 then ⟨0, false, 0⟩ else if c = 2 then ⟨1, true, 0⟩
  else ⟨2, true, 0⟩

/-- The next leg on the way to the root. -/
def par (p : Port) : Port :=
  if p.node = 0 then ⟨0, false, 0⟩ else if p = ⟨1, false, 0⟩ then ⟨0, true, 0⟩
  else if p.node = 1 ∨ p = ⟨2, false, 0⟩ then ⟨1, true, 0⟩
  else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then ⟨2, true, 0⟩
  else if p.node = 3 then ⟨4, false, 0⟩ else ⟨4, true, 0⟩

theorem boxV : OneBox DV cls root par 7 2 2 := by oneBox

variable {d n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The circuit's entry at input `x`, output `y`: the conjugate of the QFT circuit's. -/
theorem evalV (hd : 0 < d) (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < d) :
    (DV.famExpand n).eval (radE d n φ) σ =
      (starRingEnd ℂ) (qftProd d n (fun t => σ (n + t)) σ) := by
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have hσ' : ∀ i < 2 * n, σ i < (radE d n φ).dimv 0 := fun i hi => by rw [h0 (by omega)]; exact hσ i hi
  rw [boxV.box_eval hσ', sum_Dg_succ]
  have hW : Word ((radE d n φ).dimv 0) n = Word d n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Word_zero _ _
    · rw [h0 hn]
  have hF : ∀ f g : ℕ → ℕ, ∏ j ∈ Finset.range n, fou ((radE d n φ).dimv 0) (f j) (g j) =
      ∏ j ∈ Finset.range n, fou d (f j) (g j) := fun f g => Finset.prod_congr rfl fun j hj => by
    rw [h0 (by have := Finset.mem_range.1 hj; omega)]
  have hterm : ∀ a ∈ Word d n, ∀ b ∈ Word d n,
      DV.Weight n (radE d n φ) (OneBox.vals cls 2 n σ [a, b]) =
      ((∏ j ∈ Finset.range n, fou d (ext a j) (σ (n + j))) *
        (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) *
        ∏ j ∈ Finset.range n, fou d (σ j) (ext b j)) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((σ (n + j) * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
    intro a ha b hb
    have hm : [a, b] ∈ Dg ((radE d n φ).dimv 0) n 2 := mem_Dg.2 ⟨rfl, fun t ht => by
      rw [hW]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha
      · exact hb⟩
    have c0 : ∀ j, clv 2 n σ [a, b] 0 j = σ j := fun j => by simp [clv]
    have c1 : ∀ j, clv 2 n σ [a, b] 1 j = σ (n + j) := fun j => by simp [clv]
    have c2 : ∀ j, clv 2 n σ [a, b] 2 j = ext a j := fun j => by simp [clv, wd]
    have c3 : ∀ j, clv 2 n σ [a, b] 3 j = ext b j := fun j => by simp [clv, wd]
    rw [boxV.weight_box hσ' hm]
    have e' : ∀ f : DPair → ℂ, (DV.pairs.map f).prod =
        f ⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [DV]
    have p1 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), DV.pairW n (radE d n φ)
        (OneBox.vals cls 2 n σ [a, b])
        ⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((σ (n + j) * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      have hP : (radE d n φ).dimv (ixAt n DV.dim 5 (j + 1 + k - j) 0) = d ^ (k + 2) := by
        rw [show ixAt n DV.dim 5 (j + 1 + k - j) 0 = j + 1 + k - j from rfl, dv_at φ (by omega)]
        congr 1; omega
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP]
      have v1 : OneBox.vals cls 2 n σ [a, b] ⟨4, false, 1⟩ (j + 1 + k) j = σ (j + 1 + k) := c0 _
      have v2 : ∀ i, OneBox.vals cls 2 n σ [a, b] ⟨0, true, 1⟩ j i = σ (n + j) := fun i => c1 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    rw [e', p1]
    have zz : ∀ v : ℕ, ex (φ 0 v) = 1 := fun v => by rw [hφ]; exact ex_zero
    have nZ : ∀ i outs ins, ∏ j ∈ Finset.range n,
        OneBox.nodeV DV n (radE d n φ) cls (clv 2 n σ [a, b]) ⟨i, .Z, 0, 0, outs, ins⟩ j = 1 :=
      fun i outs ins => Finset.prod_eq_one fun j _ => by
        have : ixAt n DV.ph i j 0 = 0 := rfl
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true, this]
        exact zz _
    have nF : ∀ i c e, cls ⟨i, true, 0⟩ = c → cls ⟨i, false, 0⟩ = e → ∏ j ∈ Finset.range n,
        OneBox.nodeV DV n (radE d n φ) cls (clv 2 n σ [a, b]) ⟨i, .F, 0, 0, [0], [0]⟩ j =
        ∏ j ∈ Finset.range n, fou d (clv 2 n σ [a, b] c j) (clv 2 n σ [a, b] e j) :=
      fun i c e hc he => by
        rw [← hF]
        exact Finset.prod_congr rfl fun j _ => by simp only [OneBox.nodeV, ite_true, hc, he]
    have nP : ∀ f : DNode → ℂ, (DV.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0, 0], [0]⟩ * f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .F, 0, 0, [0], [0]⟩ *
        f ⟨3, .F, 0, 0, [0], [0]⟩ * f ⟨4, .Z, 0, 0, [0], [0, 0]⟩ := fun f => by
      simp [DV, mul_assoc]
    rw [nP, nZ 0, nZ 4, nF 1 2 1 rfl rfl, nF 2 3 2 rfl rfl, nF 3 0 3 rfl rfl]
    simp only [c0, c1, c2, c3]
    ring
  have hin : ∀ a ∈ Word d n, ∑ l ∈ Dg ((radE d n φ).dimv 0) n 1,
      DV.Weight n (radE d n φ) (OneBox.vals cls 2 n σ (a :: l)) =
      ∑ b ∈ Word d n, DV.Weight n (radE d n φ) (OneBox.vals cls 2 n σ [a, b]) := fun a _ => by
    rw [sum_Dg_succ, hW]
    exact Finset.sum_congr rfl fun b _ => by rw [sum_Dg_zero]
  rw [hW, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp only [← Finset.sum_mul]
  rw [cube_word hd n σ fun j => σ (n + j)]
  simp only [qftProd, map_mul, map_prod, conj_ex]

/-- `n` digits bound with digit `0` least significant, `F` three times, split with digit `0` most
significant. -/
def DR3 : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], []⟩, ⟨1, .B, 0, 0, [0], [0, 0]⟩, ⟨2, .F, 0, 0, [0], [0]⟩,
          ⟨3, .F, 0, 0, [0], [0]⟩, ⟨4, .F, 0, 0, [0], [0]⟩, ⟨5, .S, 0, 0, [0, 0], [0]⟩,
          ⟨6, .Z, 0, 0, [], [0]⟩],
        wires := [(⟨2, true, 0⟩, ⟨3, false, 0⟩), (⟨3, true, 0⟩, ⟨4, false, 0⟩)],
        outs := [⟨5, true, 1⟩], ins := [⟨1, false, 0⟩],
        boxes := [⟨0, 0, none, [1], []⟩, ⟨1, 0, none, [5], []⟩] },
    links := [⟨⟨1, true, 0⟩, ⟨1, false, 1⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩,
              ⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨4, true, 0⟩, ⟨6, false, 0⟩⟩],
    pairs := [], ph := [(1, fun n j => if j = 0 then n else j - 1)],
    dim := [(0, fun n _ => n), (2, fun n _ => if n = 0 then n else n - 1),
      (3, fun n _ => if n = 0 then n else n - 1), (4, fun n _ => if n = 0 then n else n - 1),
      (5, fun n j => if j = 0 then n else j - 1), (6, fun n _ => n)],
    legs := [(⟨0, true, 0⟩, fun n _ => n), (⟨1, true, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
      (⟨1, false, 1⟩, fun n j => if j = 0 then n else j - 1),
      (⟨2, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨2, false, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨3, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨3, false, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨4, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨4, false, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨5, true, 0⟩, fun n j => if j = 0 then n else j - 1),
      (⟨5, false, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1), (⟨6, false, 0⟩, fun n _ => n)] }

theorem flat3 : FlatF DR3 := by flatF

/-- The legs' values: partial binds and splits. -/
def v3 (d n : ℕ) (y x : ℕ → ℕ) (w : ℕ × ℕ) (p : Port) (j _ : ℕ) : ℕ :=
  if p = ⟨1, true, 0⟩ then acc true d x (j + 1)
  else if p = ⟨1, false, 1⟩ then acc true d x j
  else if p = ⟨1, false, 0⟩ then x j
  else if p = ⟨2, false, 0⟩ then acc true d x n
  else if p = ⟨2, true, 0⟩ ∨ p = ⟨3, false, 0⟩ then w.1
  else if p = ⟨3, true, 0⟩ ∨ p = ⟨4, false, 0⟩ then w.2
  else if p = ⟨4, true, 0⟩ then acc false d y n
  else if p = ⟨5, false, 0⟩ then acc false d y (j + 1)
  else if p = ⟨5, true, 1⟩ then y j
  else if p = ⟨5, true, 0⟩ then acc false d y j
  else 0

theorem evalReg3 (hφ : ∀ k, φ 0 k = 0) (hy : ∀ t < n, σ t < d)
    (hx : ∀ t < n, σ (n + t) < d) :
    (DR3.famExpand n).eval (radE d n φ) σ =
      ∑ a ∈ Finset.range (d ^ n), ∑ b ∈ Finset.range (d ^ n),
        fou (d ^ n) a (acc true d (fun t => σ (n + t)) n) *
          (fou (d ^ n) b a * fou (d ^ n) (acc false d σ n) b) := by
  set y := σ with hyd
  set x := fun t => σ (n + t) with hxd
  have hx : ∀ t < n, x t < d := hx
  have c1 : ∀ p j, DR3.cnt n j p = 1 := fun p j => fcnt_one (by simp [DR3]) j
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have i1 : DR3.cn n 1 = n := cn_in (by simp [DR3, inBoxes])
  have i3 : DR3.cn n 5 = n := cn_in (by simp [DR3, inBoxes])
  have i0 : DR3.cn n 0 = 1 := cn_out (by simp [DR3, inBoxes])
  have i2 : DR3.cn n 2 = 1 := cn_out (by simp [DR3, inBoxes])
  have f3 : DR3.cn n 3 = 1 := cn_out (by simp [DR3, inBoxes])
  have f4 : DR3.cn n 4 = 1 := cn_out (by simp [DR3, inBoxes])
  have i4 : DR3.cn n 6 = 1 := cn_out (by simp [DR3, inBoxes])
  have dn : (radE d n φ).dimv (if n = 0 then n else n - 1) = d ^ n := dv φ le_rfl
  have hB : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      (DR3.nodeW n (radE d n φ) u ⟨1, .B, 0, 0, [0], [0, 0]⟩ j ≠ 0 →
        u ⟨1, true, 0⟩ j 0 = stp true d j (u ⟨1, false, 1⟩ j 0) (u ⟨1, false, 0⟩ j 0)) ∧
      (u ⟨1, false, 1⟩ j 0 < d ^ j → u ⟨1, false, 0⟩ j 0 < d →
        u ⟨1, true, 0⟩ j 0 = stp true d j (u ⟨1, false, 1⟩ j 0) (u ⟨1, false, 0⟩ j 0) →
        DR3.nodeW n (radE d n φ) u ⟨1, .B, 0, 0, [0], [0, 0]⟩ j = 1) := by
    intro u j hj
    rw [B_val (c1 _ j) (c1 _ j) (c1 _ j)]
    have e : tB ((radE d n φ).dimv (ixAt n DR3.dim 1 j 0))
        ((radE d n φ).dimv (ixAt n DR3.ph 1 j 0)) = tB d (d ^ j) := by
      have e1 : ixAt n DR3.ph 1 j 0 = if j = 0 then n else j - 1 := rfl
      have e2 : ixAt n DR3.dim 1 j 0 = 0 := rfl
      rw [e1, e2, dv φ hj.le, h0 (by omega)]
    rw [e]
    exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
      rw [he]; exact RadixNet.tB_at hb ha⟩
  have hS : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      (DR3.nodeW n (radE d n φ) u ⟨5, .S, 0, 0, [0, 0], [0]⟩ j ≠ 0 →
        u ⟨5, false, 0⟩ j 0 = stp false d j (u ⟨5, true, 0⟩ j 0) (u ⟨5, true, 1⟩ j 0)) ∧
      (u ⟨5, true, 0⟩ j 0 < d ^ j → u ⟨5, true, 1⟩ j 0 < d →
        u ⟨5, false, 0⟩ j 0 = stp false d j (u ⟨5, true, 0⟩ j 0) (u ⟨5, true, 1⟩ j 0) →
        DR3.nodeW n (radE d n φ) u ⟨5, .S, 0, 0, [0, 0], [0]⟩ j = 1) := by
    intro u j hj
    rw [S_val (c1 _ j) (c1 _ j) (c1 _ j)]
    have e : tB ((radE d n φ).dimv (ixAt n DR3.dim 5 j 0))
        ((radE d n φ).dimv (ixAt n DR3.ph 5 j 0)) = tB (d ^ j) d := by
      have e1 : ixAt n DR3.dim 5 j 0 = if j = 0 then n else j - 1 := rfl
      have e2 : ixAt n DR3.ph 5 j 0 = 0 := rfl
      rw [e1, e2, dv φ hj.le, h0 (by omega)]
    rw [e]
    exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
      rw [he]; exact RadixNet.tB_at ha hb⟩
  have hF : ∀ u : Port → ℕ → ℕ → ℕ, ∀ i, ixAt n DR3.dim i 0 0 = (if n = 0 then n else n - 1) →
      DR3.nodeW n (radE d n φ) u ⟨i, .F, 0, 0, [0], [0]⟩ 0 =
        fou (d ^ n) (u ⟨i, true, 0⟩ 0 0) (u ⟨i, false, 0⟩ 0 0) := by
    intro u i e1
    rw [F_val (c1 _ 0) (c1 _ 0), e1, dn]
  have m0 : (⟨0, .Z, 0, 0, [0], []⟩ : DNode) ∈ DR3.base.nodes := by simp [DR3]
  have m1 : (⟨1, .B, 0, 0, [0], [0, 0]⟩ : DNode) ∈ DR3.base.nodes := by simp [DR3]
  have m3 : (⟨5, .S, 0, 0, [0, 0], [0]⟩ : DNode) ∈ DR3.base.nodes := by simp [DR3]
  have m4 : (⟨6, .Z, 0, 0, [], [0]⟩ : DNode) ∈ DR3.base.nodes := by simp [DR3]
  have l1 : (⟨⟨1, true, 0⟩, ⟨1, false, 1⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink) ∈
      DR3.links := by simp [DR3]
  have l2 : (⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨4, true, 0⟩, ⟨6, false, 0⟩⟩ : FLink) ∈
      DR3.links := by simp [DR3]
  have z4d : ∀ j, ixAt n DR3.dim 6 j 0 = n := fun _ => rfl
  have hkey : ∀ u, DR3.Cons n (radE d n φ) σ u → DR3.Weight n (radE d n φ) u ≠ 0 →
      ∀ p j i, Leg.Ok DR3 n (.c p j i) →
        u p j i = v3 d n y x (u ⟨2, true, 0⟩ 0 0, u ⟨3, true, 0⟩ 0 0) p j i := by
    intro u hc hw p j i hok
    have W1 : u ⟨2, true, 0⟩ 0 0 = u ⟨3, false, 0⟩ 0 0 := (hc.wire (⟨2, true, 0⟩, ⟨3, false, 0⟩) (by simp [DR3]) 0 (by rw [i2]; omega)).1
    have W2 : u ⟨3, true, 0⟩ 0 0 = u ⟨4, false, 0⟩ 0 0 := (hc.wire (⟨3, true, 0⟩, ⟨4, false, 0⟩) (by simp [DR3]) 0 (by rw [f3]; omega)).1
    have hn := Weight_ne hw
    have b0 : ∀ t < n, u ⟨5, true, 1⟩ t 0 = y t := fun t ht => by
      have := hc.bnd 0 (by simp [DR3, Diagram.bnd]) t ht
      simpa [DR3, Diagram.bnd, hyd] using this
    have b1 : ∀ t < n, u ⟨1, false, 0⟩ t 0 = x t := fun t ht => by
      have := hc.bnd 1 (by simp [DR3, Diagram.bnd]) t ht
      simpa [DR3, Diagram.bnd, hxd] using this
    have nB := fun t (ht : t < n) => (hB u t ht).1 (hn _ m1 t (by rw [i1]; exact ht))
    have nS := fun t (ht : t < n) => (hS u t ht).1 (hn _ m3 t (by rw [i3]; exact ht))
    have z0 : u ⟨0, true, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, k1, -⟩ := Z_const rfl (hn _ m0 0 (by rw [i0]; omega))
      have hk : k < (radE d n φ).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have z4 : u ⟨6, false, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, -, k1⟩ := Z_const rfl (hn _ m4 0 (by rw [i4]; omega))
      simp only [z4d, dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have B1 : ∀ t < n, u ⟨1, false, 1⟩ t 0 = acc true d x t := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [acc_zero]
        exact ((hc.link ht _ l1).1).1.symm.trans z0
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l1).2.1) t ht).1
        rw [← this, nB t (by omega), ih (by omega), b1 t (by omega), acc_succ]
    have B2 : ∀ t < n, u ⟨1, true, 0⟩ t 0 = acc true d x (t + 1) := fun t ht => by
      rw [nB t ht, B1 t ht, b1 t ht, acc_succ]
    have S1 : ∀ t < n, u ⟨5, true, 0⟩ t 0 = acc false d y t := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [acc_zero]
        exact ((hc.link ht _ l2).1).1.symm.trans z4
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l2).2.1) t ht).1
        rw [← this, nS t (by omega), ih (by omega), b0 t (by omega), acc_succ]
    have S2 : ∀ t < n, u ⟨5, false, 0⟩ t 0 = acc false d y (t + 1) := fun t ht => by
      rw [nS t ht, S1 t ht, b0 t ht, acc_succ]
    have F1 : u ⟨2, false, 0⟩ 0 0 = acc true d x n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l1).1
        rw [← this.trans rfl, z0, hz, acc_zero]
      · have := ((hc.link hz _ l1).2.2).1
        rw [← this.trans rfl, B2 _ (by omega), show n - 1 + 1 = n by omega]
    have F2 : u ⟨4, true, 0⟩ 0 0 = acc false d y n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l2).1
        rw [← this.trans rfl, z4, hz, acc_zero]
      · have := ((hc.link hz _ l2).2.2).1
        rw [← this.trans rfl, S2 _ (by omega), show n - 1 + 1 = n by omega]
    obtain ⟨hp, hj, hi⟩ := hok
    rw [c1] at hi
    obtain rfl : i = 0 := by omega
    have hp : p ∈ [(⟨5, true, 1⟩ : Port), ⟨1, false, 0⟩, ⟨2, true, 0⟩, ⟨3, false, 0⟩,
        ⟨3, true, 0⟩, ⟨4, false, 0⟩, ⟨1, true, 0⟩, ⟨1, false, 1⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩,
        ⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨4, true, 0⟩, ⟨6, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [i3] at hj; rw [b0 j hj]; simp [v3]
    · rw [i1] at hj; rw [b1 j hj]; simp [v3]
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simp [v3]
    · rw [f3] at hj; obtain rfl : j = 0 := by omega
      simp [v3, W1]
    · rw [f3] at hj; obtain rfl : j = 0 := by omega
      simp [v3]
    · rw [f4] at hj; obtain rfl : j = 0 := by omega
      simp [v3, W2]
    · rw [i1] at hj; simpa [v3] using B2 j hj
    · rw [i1] at hj; simpa [v3] using B1 j hj
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simpa [v3] using F1
    · rw [i0] at hj; obtain rfl : j = 0 := by omega
      simpa [v3] using z0
    · rw [i3] at hj; simpa [v3] using S2 j hj
    · rw [i3] at hj; simpa [v3] using S1 j hj
    · rw [f4] at hj; obtain rfl : j = 0 := by omega
      simpa [v3] using F2
    · rw [i4] at hj; obtain rfl : j = 0 := by omega
      simpa [v3] using z4
  have lx : ∀ t ≤ n, acc true d x t < d ^ t := fun t ht => acc_lt true fun j hj => hx j (by omega)
  have ly : ∀ t ≤ n, acc false d y t < d ^ t := fun t ht => acc_lt false fun j hj => hy j (by omega)
  have p1 : ∀ w j i, v3 d n y x w ⟨1, false, 0⟩ j i = x j := fun w j i => by simp [v3]
  have p3 : ∀ w j i, v3 d n y x w ⟨5, true, 1⟩ j i = y j := fun w j i => by simp [v3]
  have q3 : ∀ w j i, v3 d n y x w ⟨5, true, 0⟩ j i = acc false d y j := fun w j i => by simp [v3]
  have q1 : ∀ w j i, v3 d n y x w ⟨1, false, 1⟩ j i = acc true d x j := fun w j i => by simp [v3]
  have r1 : ∀ w j i, v3 d n y x w ⟨1, true, 0⟩ j i = acc true d x (j + 1) := fun w j i => by simp [v3]
  have r3 : ∀ w j i, v3 d n y x w ⟨5, false, 0⟩ j i = acc false d y (j + 1) := fun w j i => by simp [v3]
  rw [fam_eval flat3 n _ σ (Finset.range (d ^ n) ×ˢ Finset.range (d ^ n)) (fun w => v3 d n y x w)]
  · refine (Finset.sum_congr rfl fun w _ => ?_).trans (Finset.sum_product _ _ fun w =>
      fou (d ^ n) w.1 (acc true d x n) * (fou (d ^ n) w.2 w.1 * fou (d ^ n) (acc false d y n) w.2))
    unfold Weight
    have e : ∀ f : DNode → ℂ, (DR3.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], []⟩ * (f ⟨1, .B, 0, 0, [0], [0, 0]⟩ * (f ⟨2, .F, 0, 0, [0], [0]⟩ *
          (f ⟨3, .F, 0, 0, [0], [0]⟩ * (f ⟨4, .F, 0, 0, [0], [0]⟩ *
            (f ⟨5, .S, 0, 0, [0, 0], [0]⟩ * f ⟨6, .Z, 0, 0, [], [0]⟩))))) :=
      fun f => by simp [DR3]
    have e' : ∀ f : DPair → ℂ, (DR3.pairs.map f).prod = 1 := fun f => by simp [DR3]
    rw [e, e']
    simp only [i0, i1, i2, i3, i4, f3, f4, prod_range_list,
      Finset.prod_range_one]
    have w0 : DR3.nodeW n (radE d n φ) (v3 d n y x w) ⟨0, .Z, 0, 0, [0], []⟩ 0 = 1 := by
      have e2 : ixAt n DR3.ph 0 0 0 = 0 := rfl
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ).dimv n; rw [dv_top]; omega)
        true 0 (by simp) (by rw [c1]; omega) (fun a _ i _ => by simp [v3])
        (fun a ha i _ => by simp at ha), e2]
      exact (congrArg ex (hφ 0)).trans ex_zero
    have w4 : DR3.nodeW n (radE d n φ) (v3 d n y x w) ⟨6, .Z, 0, 0, [], [0]⟩ 0 = 1 := by
      have e2 : ixAt n DR3.ph 6 0 0 = 0 := rfl
      rw [Z_val (k := 0) rfl (by simp only [z4d, dv_top]; omega)
        false 0 (by simp) (by rw [c1]; omega) (fun a ha i _ => by simp at ha)
        (fun a _ i _ => by simp [v3]), e2]
      exact (congrArg ex (hφ 0)).trans ex_zero
    have w1 : ∏ j ∈ Finset.range n, DR3.nodeW n (radE d n φ) (v3 d n y x w)
        ⟨1, .B, 0, 0, [0], [0, 0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      refine (hB _ j hj).2 ?_ ?_ ?_
      · rw [q1]; exact lx j hj.le
      · rw [p1]; exact hx j hj
      · rw [q1, p1, r1, acc_succ]
    have w3 : ∏ j ∈ Finset.range n, DR3.nodeW n (radE d n φ) (v3 d n y x w)
        ⟨5, .S, 0, 0, [0, 0], [0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      refine (hS _ j hj).2 ?_ ?_ ?_
      · rw [q3]; exact ly j hj.le
      · rw [p3]; exact hy j hj
      · rw [q3, p3, r3, acc_succ]
    rw [w0, w1, w3, w4, hF _ 2 rfl, hF _ 3 rfl, hF _ 4 rfl]
    simp [v3]
  · intro w hw
    have hw := Finset.mem_product.1 hw
    have ha := Finset.mem_range.1 hw.1
    have hb := Finset.mem_range.1 hw.2
    have g0 : 0 < (radE d n φ).dimv n := by rw [dv_top]; omega
    refine ⟨fun i hi t ht => ?_, fun l hl j hj => ?_, fun hz l hl => ?_,
      fun hz l hl => ?_, fun p hp j k hjk hk => by simp [DR3] at hp⟩
    · have hi : i < 2 := hi
      interval_cases i
      · simpa [DR3, Diagram.bnd, hyd] using p3 w t 0
      · simpa [DR3, Diagram.bnd, hxd] using p1 w t 0
    · have hl : l ∈ [((⟨2, true, 0⟩ : Port), (⟨3, false, 0⟩ : Port)), (⟨3, true, 0⟩, ⟨4, false, 0⟩)] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [v3], by
          have k : DR3.dimC n ⟨2, true, 0⟩ j = if n = 0 then n else n - 1 := rfl
          rw [k, dn]; simpa [v3] using ha⟩
      · exact ⟨by simp [v3], by
          have k : DR3.dimC n ⟨3, true, 0⟩ j = if n = 0 then n else n - 1 := rfl
          rw [k, dn]; simpa [v3] using hb⟩
    · subst hz
      simp only [DR3, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [v3, acc_zero], g0⟩
      · exact ⟨by simp [v3, acc_zero], g0⟩
    · have dj : ∀ j < n, (radE d n φ).dimv (if j + 1 = 0 then n else j + 1 - 1) = d ^ (j + 1) :=
        fun j hj => dv φ (by omega)
      have hn1 : n - 1 + 1 = n := by omega
      have k3 : ∀ j, DR3.dimC n ⟨5, false, 0⟩ j = if j + 1 = 0 then n else j + 1 - 1 :=
        fun _ => rfl
      have k4 : ∀ j, DR3.dimC n ⟨6, false, 0⟩ j = n :=
        fun _ => rfl
      have hl : l ∈ [(⟨⟨1, true, 0⟩, ⟨1, false, 1⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink),
        ⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨4, true, 0⟩, ⟨6, false, 0⟩⟩] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · refine ⟨⟨by simp [v3, acc_zero], g0⟩, fun j hj => ⟨by rw [r1, q1], ?_⟩,
          by simp [v3, hn1], ?_⟩
        · rw [r1]; exact lt_of_lt_of_eq (lx (j + 1) (by omega)) (dj j (by omega)).symm
        · rw [r1]; exact lt_of_lt_of_eq (lx (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
      · refine ⟨⟨by rw [q3]; simp [v3, acc_zero], ?_⟩, fun j hj => ⟨by rw [r3, q3], ?_⟩,
          by simp [v3, hn1], ?_⟩
        · rw [k4]; simpa [v3] using g0
        · rw [r3, k3]; exact lt_of_lt_of_eq (ly (j + 1) (by omega)) (dj j (by omega)).symm
        · rw [r3, k3]; exact lt_of_lt_of_eq (ly (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
  · intro u hc hw
    refine ⟨_, Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, hkey u hc hw⟩
    · have := (hc.wire (⟨2, true, 0⟩, ⟨3, false, 0⟩) (by simp [DR3]) 0 (by rw [i2]; omega)).2
      exact lt_of_lt_of_eq this dn
    · have := (hc.wire (⟨3, true, 0⟩, ⟨4, false, 0⟩) (by simp [DR3]) 0 (by rw [f3]; omega)).2
      exact lt_of_lt_of_eq this dn
  · intro a _ b _ h
    refine Prod.ext ?_ ?_
    · simpa [v3] using h ⟨2, true, 0⟩ 0 0 ⟨by simp [DR3, used], by rw [i2]; omega, by rw [c1]; omega⟩
    · simpa [v3] using h ⟨3, true, 0⟩ 0 0 ⟨by simp [DR3, used], by rw [f3]; omega, by rw [c1]; omega⟩

/-- The inverse QFT circuit on `n` wires is `F³` over `d ^ n` between digit chains, input wire `0`
least significant, output wire `0` most significant. -/
theorem famQftInverse {d : ℕ} (hd : 0 < d) (n : ℕ) :
    DEqual (radE d n FamQft.φ0) 1 (DV.famExpand n) 1 (DR3.famExpand n) := by
  refine dequal_flat boxV.flat flat3 rfl (fun p hp j => ?_) (fun p hp j => ?_) fun σ hσ => ?_
  · have hp : p ∈ [(⟨4, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · have hp : p ∈ [(⟨5, true, 1⟩ : Port), ⟨1, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hσ : ∀ i < 2 * n, σ i < (radE d n FamQft.φ0).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) FamQft.φ0 (show 0 < n by omega)]; exact hσ i hi
  have hy : ∀ t < n, σ t < d := fun t ht => hσ' t (by omega)
  have hx : ∀ t < n, σ (n + t) < d := fun t ht => hσ' (n + t) (by omega)
  rw [evalV hd (fun _ => rfl) hσ', evalReg3 (fun _ => rfl) hy hx,
    fou_cube (d ^ n) (by positivity) _ _ (acc_lt true hx) (acc_lt false hy), qftProd_eq hd,
    ← digVal_hi, ← lowVal_lo]
  rfl

end FamInverse

end ArchytasZX
