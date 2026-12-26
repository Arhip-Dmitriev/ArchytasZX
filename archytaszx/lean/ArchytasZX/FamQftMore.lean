/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQftInv

/-!
# More circuits of the QFT and its inverse

`DC2`: the QFT circuit, two digit phases in a row and the inverse circuit. `famShift2`: with the
phases `s k d ^ j / d ^ n` and `t k d ^ j / d ^ n` it is the X spider with phase `- (s + t) k / d ^ n`
on the register, for all integers `s` and `t`; `famShift2Wires`: `n` wires when `s + t = 0`.
`famShiftWires`: one digit phase with `s = 0` is `n` wires. `famInverseQft`: the inverse circuit
followed by the QFT circuit (`DI`) is `n` wires. All for every `n` and `d > 0`.
-/

namespace ArchytasZX

namespace FamQftMore

open List Diagram FamDiagram FamQftInv

/-- The QFT circuit, two digit phases, the inverse circuit. -/
def DC2 : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], [0, 0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩,
          ⟨4, .Z, 0, 0, [0, 0], [0]⟩, ⟨5, .F, 0, 0, [0], [0]⟩, ⟨6, .F, 0, 0, [0], [0]⟩,
          ⟨7, .F, 0, 0, [0], [0]⟩, ⟨8, .Z, 0, 0, [0], [0, 0]⟩, ⟨10, .Z, 0, 0, [0], [0]⟩,
          ⟨11, .Z, 0, 0, [0], [0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩),
          (⟨2, true, 0⟩, ⟨10, false, 0⟩), (⟨11, true, 0⟩, ⟨4, false, 0⟩),
          (⟨4, true, 0⟩, ⟨5, false, 0⟩), (⟨5, true, 0⟩, ⟨6, false, 0⟩),
          (⟨6, true, 0⟩, ⟨7, false, 0⟩), (⟨7, true, 0⟩, ⟨8, false, 0⟩),
          (⟨10, true, 0⟩, ⟨11, false, 0⟩)],
        outs := [⟨8, true, 0⟩], ins := [⟨0, false, 0⟩],
        boxes := [⟨0, 0, none, [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], []⟩] },
    links := [],
    pairs := [⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩,
      ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩],
    ph := [(10, fun _ j => j + 1), (11, fun n j => n + 2 + j)],
    dim := [(3, fun _ c => c), (9, fun _ c => c)], legs := [] }

/-- The wire value a leg carries, as in `FamQftInv.cls`. -/
def cls (p : Port) : ℕ := if p.node = 11 then 2 else FamQftInv.cls p

/-- The next leg on the way to the root. -/
def parT (p : Port) : Port :=
  if p = ⟨11, false, 0⟩ then ⟨10, true, 0⟩ else if p.node = 11 then ⟨11, false, 0⟩
  else if p = ⟨4, false, 0⟩ then ⟨11, true, 0⟩ else par true p

theorem boxT : OneBox DC2 cls root parT 8 2 3 := by oneBox

variable {d n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The entry of `DC2`: the sum over the digits after the QFT, both phases at each digit. -/
theorem evalT (hd : 0 < d) (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < d) :
    (DC2.famExpand n).eval (radE d n φ) σ =
      ∑ z ∈ Word d n, qftProd d n (ext z) (fun t => σ (n + t)) *
        ((∏ j ∈ Finset.range n, ex (φ (j + 1) (ext z j))) *
          ∏ j ∈ Finset.range n, ex (φ (n + 2 + j) (ext z j))) *
        (starRingEnd ℂ) (qftProd d n (ext z) σ) := by
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have hσ' : ∀ i < 2 * n, σ i < (radE d n φ).dimv 0 := fun i hi => by rw [h0 (by omega)]; exact hσ i hi
  rw [boxT.box_eval hσ', sum_Dg_succ]
  have hW : Word ((radE d n φ).dimv 0) n = Word d n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Word_zero _ _
    · rw [h0 hn]
  have hF : ∀ f g : ℕ → ℕ, ∏ j ∈ Finset.range n, fou ((radE d n φ).dimv 0) (f j) (g j) =
      ∏ j ∈ Finset.range n, fou d (f j) (g j) := fun f g => Finset.prod_congr rfl fun j hj => by
    rw [h0 (by have := Finset.mem_range.1 hj; omega)]
  have hP : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range (n - 1 - j), ∀ i, ixAt n DC2.dim i (j + 1 + k - j) 0 =
      j + 1 + k - j → (radE d n φ).dimv (ixAt n DC2.dim i (j + 1 + k - j) 0) = d ^ (k + 2) :=
    fun j hj k hk i hi => by
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      rw [hi, dv_at φ (by omega)]
      congr 1; omega
  refine Finset.sum_congr hW fun z hz => ?_
  have hz' : z ∈ Word ((radE d n φ).dimv 0) n := by rw [hW]; exact hz
  rw [sum_Dg_succ]
  have hterm : ∀ a ∈ Word d n, ∀ b ∈ Word d n,
      DC2.Weight n (radE d n φ) (OneBox.vals cls 2 n σ [z, a, b]) =
      ((∏ j ∈ Finset.range n, fou d (ext a j) (ext z j)) *
        (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) *
        ∏ j ∈ Finset.range n, fou d (σ j) (ext b j)) *
      (qftProd d n (ext z) (fun t => σ (n + t)) *
        ((∏ j ∈ Finset.range n, ex (φ (j + 1) (ext z j))) *
          ∏ j ∈ Finset.range n, ex (φ (n + 2 + j) (ext z j))) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2)))) := by
    intro a ha b hb
    have hm : [z, a, b] ∈ Dg ((radE d n φ).dimv 0) n 3 := mem_Dg.2 ⟨rfl, fun t ht => by
      rw [hW]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hz
      · exact ha
      · exact hb⟩
    have c0 : ∀ j, clv 2 n σ [z, a, b] 0 j = σ j := fun j => by simp [clv]
    have c1 : ∀ j, clv 2 n σ [z, a, b] 1 j = σ (n + j) := fun j => by simp [clv]
    have c2 : ∀ j, clv 2 n σ [z, a, b] 2 j = ext z j := fun j => by simp [clv, wd]
    have c3 : ∀ j, clv 2 n σ [z, a, b] 3 j = ext a j := fun j => by simp [clv, wd]
    have c4 : ∀ j, clv 2 n σ [z, a, b] 4 j = ext b j := fun j => by simp [clv, wd]
    rw [boxT.weight_box hσ' hm]
    have e' : ∀ f : DPair → ℂ, (DC2.pairs.map f).prod =
        f ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ *
        f ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [DC2]
    rw [e']
    have p1 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), DC2.pairW n (radE d n φ)
        (OneBox.vals cls 2 n σ [z, a, b])
        ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex ((ext z j * σ (n + (j + 1 + k)) : ℕ) / (d : ℝ) ^ (k + 2)) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 3 rfl]
      have v1 : OneBox.vals cls 2 n σ [z, a, b] ⟨0, false, 1⟩ (j + 1 + k) j = σ (n + (j + 1 + k)) := c1 _
      have v2 : ∀ i, OneBox.vals cls 2 n σ [z, a, b] ⟨2, true, 1⟩ j i = ext z j := fun i => c2 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    have p2 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), DC2.pairW n (radE d n φ)
        (OneBox.vals cls 2 n σ [z, a, b])
        ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 9 rfl]
      have v1 : OneBox.vals cls 2 n σ [z, a, b] ⟨8, false, 1⟩ (j + 1 + k) j = σ (j + 1 + k) := c0 _
      have v2 : ∀ i, OneBox.vals cls 2 n σ [z, a, b] ⟨4, true, 1⟩ j i = ext z j := fun i => c2 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    rw [p1, p2]
    have zz : ∀ v : ℕ, ex (φ 0 v) = 1 := fun v => by rw [hφ]; exact ex_zero
    have nZ : ∀ i outs ins, i ≠ 10 → i ≠ 11 → ∏ j ∈ Finset.range n,
        OneBox.nodeV DC2 n (radE d n φ) cls (clv 2 n σ [z, a, b]) ⟨i, .Z, 0, 0, outs, ins⟩ j = 1 :=
      fun i outs ins hi hi' => Finset.prod_eq_one fun j _ => by
        have : ixAt n DC2.ph i j 0 = 0 := by
          simp [ixAt, DC2, List.lookup, show (i == 10) = false by simpa using hi,
            show (i == 11) = false by simpa using hi']
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true, this]
        exact zz _
    have nF : ∀ i c e, cls ⟨i, true, 0⟩ = c → cls ⟨i, false, 0⟩ = e → ∏ j ∈ Finset.range n,
        OneBox.nodeV DC2 n (radE d n φ) cls (clv 2 n σ [z, a, b]) ⟨i, .F, 0, 0, [0], [0]⟩ j =
        ∏ j ∈ Finset.range n, fou d (clv 2 n σ [z, a, b] c j) (clv 2 n σ [z, a, b] e j) :=
      fun i c e hc he => by
        rw [← hF]
        exact Finset.prod_congr rfl fun j _ => by simp only [OneBox.nodeV, ite_true, hc, he]
    have nP : ∀ f : DNode → ℂ, (DC2.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], [0, 0]⟩ * f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .Z, 0, 0, [0, 0], [0]⟩ *
        f ⟨4, .Z, 0, 0, [0, 0], [0]⟩ * f ⟨5, .F, 0, 0, [0], [0]⟩ * f ⟨6, .F, 0, 0, [0], [0]⟩ *
        f ⟨7, .F, 0, 0, [0], [0]⟩ * f ⟨8, .Z, 0, 0, [0], [0, 0]⟩ *
        (f ⟨10, .Z, 0, 0, [0], [0]⟩ * f ⟨11, .Z, 0, 0, [0], [0]⟩) := fun f => by
      simp [DC2, mul_assoc]
    rw [nP, nZ 0 _ _ (by decide) (by decide), nZ 2 _ _ (by decide) (by decide),
      nZ 4 _ _ (by decide) (by decide), nZ 8 _ _ (by decide) (by decide),
      nF 1 2 1 rfl rfl, nF 5 3 2 rfl rfl, nF 6 4 3 rfl rfl, nF 7 0 4 rfl rfl]
    have n10 : ∀ i (g : ℕ → ℕ), cls ⟨i, true, 0⟩ = 2 → (∀ j, ixAt n DC2.ph i j 0 = g j) →
        ∏ j ∈ Finset.range n, OneBox.nodeV DC2 n (radE d n φ) cls
        (clv 2 n σ [z, a, b]) ⟨i, .Z, 0, 0, [0], [0]⟩ j = ∏ j ∈ Finset.range n, ex (φ (g j) (ext z j)) :=
      fun i g hi hg => Finset.prod_congr rfl fun j _ => by
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true, hg, hi, c2]
        rfl
    rw [n10 10 (fun j => j + 1) rfl fun _ => rfl, n10 11 (fun j => n + 2 + j) rfl fun _ => rfl]
    simp only [c0, c1, c2, c3, c4, qftProd]
    ring
  have hin : ∀ a ∈ Word d n, ∑ l ∈ Dg ((radE d n φ).dimv 0) n 1,
      DC2.Weight n (radE d n φ) (OneBox.vals cls 2 n σ (z :: a :: l)) =
      ∑ b ∈ Word d n, DC2.Weight n (radE d n φ) (OneBox.vals cls 2 n σ [z, a, b]) := fun a _ => by
    rw [sum_Dg_succ, hW]
    exact Finset.sum_congr rfl fun b _ => by rw [sum_Dg_zero]
  rw [hW, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp only [← Finset.sum_mul]
  rw [cube_word hd]
  have hc : (starRingEnd ℂ) (qftProd d n (ext z) σ) =
      (∏ j ∈ Finset.range n, (starRingEnd ℂ) (fou d (ext z j) (σ j))) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
    simp only [qftProd, map_mul, map_prod, conj_ex]
  rw [hc]
  ring

theorem bndT : ∀ p ∈ DC2.base.bnd, ∀ j, DC2.dimC n p j = 0 := by
  intro p hp j
  have hp : p ∈ [(⟨8, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

/-- The phases `s k d ^ j / d ^ n` at index `j + 1`, `t k d ^ j / d ^ n` at `n + 2 + j` and
`- (s + t) k / d ^ n` at `n + 1`. -/
noncomputable def φt (s t : ℤ) (d n i k : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ n then s * k * (d : ℝ) ^ (i - 1) / (d : ℝ) ^ n
  else if i = n + 1 then -((s + t : ℤ) * k / (d : ℝ) ^ n)
  else t * k * (d : ℝ) ^ (i - (n + 2)) / (d : ℝ) ^ n

/-- The digit phases of `s` are the phase of the register's value. -/
theorem prod_digits (s : ℤ) (d n : ℕ) (z : ℕ → ℕ) (f : ℕ → ℝ)
    (h : ∀ j < n, f j = s * z j * (d : ℝ) ^ j / (d : ℝ) ^ n) :
    ∏ j ∈ Finset.range n, ex (f j) = ex (s * lowVal d z n / (d ^ n : ℕ)) := by
  rw [← ex_sum]
  congr 1
  rw [lowVal_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.1 hj)]
  ring

theorem prod_t (s t : ℤ) (d n : ℕ) (z : ℕ → ℕ) :
    (∏ j ∈ Finset.range n, ex (φt s t d n (j + 1) (z j))) *
      ∏ j ∈ Finset.range n, ex (φt s t d n (n + 2 + j) (z j)) =
      ex ((s + t : ℤ) * lowVal d z n / (d ^ n : ℕ)) := by
  rw [prod_digits s d n z, prod_digits t d n z, ← ex_add]
  · congr 1; push_cast; ring
  · intro j _
    simp only [φt, show n + 2 + j ≠ 0 by omega, show ¬ n + 2 + j ≤ n by omega,
      show n + 2 + j ≠ n + 1 by omega, ite_false, show n + 2 + j - (n + 2) = j by omega]
  · intro j hj
    simp only [φt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      if_pos (show j + 1 ≤ n by omega), Nat.add_sub_cancel]

/-- The QFT circuit, the digit phases of `s` and of `t` and the inverse circuit are the shift by
`s + t`. -/
theorem famShift2 {d : ℕ} (hd : 0 < d) (s t : ℤ) (n : ℕ) :
    DEqual (radE d n (φt s t d n)) 1 (DC2.famExpand n) 1
      ((FamReg.DR false false true).famExpand n) := by
  refine dequal_flat boxT.flat (FamReg.flatR _ _ _) rfl bndT (FamReg.bnd0 _ _ _) fun σ hσ => ?_
  have hσ : ∀ i < 2 * n, σ i < (radE d n (φt s t d n)).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) (φt s t d n) (show 0 < n by omega)]; exact hσ i hi
  have hφ : ∀ k, φt s t d n 0 k = 0 := fun k => by simp [φt]
  rw [evalT hd hφ hσ', FamReg.evalReg false false true hφ (fun t ht => hσ' t (by omega))
    (fun t ht => hσ' (n + t) (by omega))]
  have hD : 0 < d ^ n := by positivity
  have h1 : (φt s t d n (n + 1)) = fun k : ℕ => -(((s + t : ℤ) : ℝ) * k / ((d ^ n : ℕ) : ℝ)) := by
    funext k; simp [φt]
  show _ = tX (d ^ n) (φt s t d n (n + 1)) [digVal d σ n] [digVal d (fun t => σ (n + t)) n]
  rw [h1, ← turn_flip hD (s + t), ← sum_word_low]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [prod_t, qftProd_eq hd, qftProd_eq hd, ← lowVal_lo, ← digVal_hi, ← digVal_hi]

theorem bndW : ∀ p ∈ DW.base.bnd, ∀ j, DW.dimC n p j = 0 := by
  intro p hp j
  have hp : p ∈ [(⟨0, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

/-- The circuit of two shifts that cancel is `n` wires. -/
theorem famShift2Wires {d : ℕ} (hd : 0 < d) (s t : ℤ) (n : ℕ) (h : s + t = 0) :
    DEqual (radE d n (φt s t d n)) 1 (DC2.famExpand n) 1 (DW.famExpand n) := by
  refine dequal_flat boxT.flat flatW rfl bndT bndW fun σ hσ => ?_
  have hσ : ∀ i < 2 * n, σ i < (radE d n (φt s t d n)).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) (φt s t d n) (show 0 < n by omega)]; exact hσ i hi
  have hφ : ∀ k, φt s t d n 0 k = 0 := fun k => by simp [φt]
  rw [evalT hd hφ hσ', evalW hφ hσ']
  simp only [prod_t, h, Int.cast_zero, zero_mul, zero_div, ex_zero, mul_one]
  exact wires_sum hd (fun t ht => hσ' (n + t) (by omega)) fun t ht => hσ' t (by omega)

/-- The circuit of a zero shift is `n` wires. -/
theorem famShiftWires {d : ℕ} (hd : 0 < d) (s : ℤ) (n : ℕ) (h : s = 0) :
    DEqual (radE d n (φs s d n)) 1 ((DC true).famExpand n) 1 (DW.famExpand n) := by
  subst h
  refine dequal_flat (boxC true).flat flatW rfl (bndC true) bndW fun σ hσ => ?_
  have hσ : ∀ i < 2 * n, σ i < (radE d n (φs 0 d n)).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) (φs 0 d n) (show 0 < n by omega)]; exact hσ i hi
  have hφ : ∀ i k, φs 0 d n i k = 0 := fun i k => by simp [φs]
  rw [evalC true hd (hφ 0) hσ', evalW (hφ 0) hσ']
  simp only [hφ, ex_zero, Finset.prod_const_one, ite_true, mul_one]
  exact wires_sum hd (fun t ht => hσ' (n + t) (by omega)) fun t ht => hσ' t (by omega)

/-! ## The inverse circuit first -/

/-- The inverse circuit followed by the QFT circuit. -/
def DI : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0, 0], [0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .F, 0, 0, [0], [0]⟩,
          ⟨3, .F, 0, 0, [0], [0]⟩, ⟨4, .Z, 0, 0, [0], [0, 0]⟩, ⟨6, .Z, 0, 0, [0], [0, 0]⟩,
          ⟨7, .F, 0, 0, [0], [0]⟩, ⟨8, .Z, 0, 0, [0, 0], [0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩),
          (⟨2, true, 0⟩, ⟨3, false, 0⟩), (⟨3, true, 0⟩, ⟨4, false, 0⟩),
          (⟨4, true, 0⟩, ⟨6, false, 0⟩), (⟨6, true, 0⟩, ⟨7, false, 0⟩),
          (⟨7, true, 0⟩, ⟨8, false, 0⟩)],
        outs := [⟨8, true, 0⟩], ins := [⟨0, false, 0⟩],
        boxes := [⟨0, 0, none, [0, 1, 2, 3, 4, 6, 7, 8], []⟩] },
    links := [],
    pairs := [⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩,
      ⟨2, 0, ⟨8, true, 1⟩, ⟨6, false, 1⟩, ⟨9, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩],
    ph := [], dim := [(5, fun _ c => c), (9, fun _ c => c)], legs := [] }

/-- The wire value a leg carries: `0` the output digit, `1` the input digit, `2` the digit between
the circuits, `3` and `4` the values between the inverse's boxes. -/
def clI (p : Port) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then 1
  else if p.node = 1 ∨ p = ⟨2, false, 0⟩ then 3
  else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then 4
  else if p.node = 3 ∨ p.node = 4 ∨ p.node = 6 ∨ p = ⟨7, false, 0⟩ then 2 else 0

/-- The leg every leg of a value is led to. -/
def rootI (c : ℕ) : Port :=
  if c = 0 then ⟨8, true, 0⟩ else if c = 1 then ⟨0, false, 0⟩ else if c = 2 then ⟨3, true, 0⟩
  else if c = 3 then ⟨1, true, 0⟩ else ⟨2, true, 0⟩

/-- The next leg on the way to the root. -/
def parI (p : Port) : Port :=
  if p.node = 0 then ⟨0, false, 0⟩ else if p = ⟨1, false, 0⟩ then ⟨0, true, 0⟩
  else if p.node = 1 ∨ p = ⟨2, false, 0⟩ then ⟨1, true, 0⟩
  else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then ⟨2, true, 0⟩
  else if p.node = 3 ∨ p = ⟨4, false, 0⟩ then ⟨3, true, 0⟩ else if p.node = 4 then ⟨4, false, 0⟩
  else if p = ⟨6, false, 0⟩ then ⟨4, true, 0⟩ else if p.node = 6 then ⟨6, false, 0⟩
  else if p = ⟨7, false, 0⟩ then ⟨6, true, 0⟩ else if p.node = 7 then ⟨8, false, 0⟩
  else ⟨8, true, 0⟩

theorem boxI : OneBox DI clI rootI parI 8 2 3 := by oneBox

/-- The entry of `DI`: the sum over the digits after the inverse circuit. -/
theorem evalI (hd : 0 < d) (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < d) :
    (DI.famExpand n).eval (radE d n φ) σ =
      ∑ z ∈ Word d n, qftProd d n σ (ext z) *
        (starRingEnd ℂ) (qftProd d n (fun t => σ (n + t)) (ext z)) := by
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have hσ' : ∀ i < 2 * n, σ i < (radE d n φ).dimv 0 := fun i hi => by rw [h0 (by omega)]; exact hσ i hi
  rw [boxI.box_eval hσ', sum_Dg_succ]
  have hW : Word ((radE d n φ).dimv 0) n = Word d n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Word_zero _ _
    · rw [h0 hn]
  have hF : ∀ f g : ℕ → ℕ, ∏ j ∈ Finset.range n, fou ((radE d n φ).dimv 0) (f j) (g j) =
      ∏ j ∈ Finset.range n, fou d (f j) (g j) := fun f g => Finset.prod_congr rfl fun j hj => by
    rw [h0 (by have := Finset.mem_range.1 hj; omega)]
  have hP : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range (n - 1 - j), ∀ i, ixAt n DI.dim i (j + 1 + k - j) 0 =
      j + 1 + k - j → (radE d n φ).dimv (ixAt n DI.dim i (j + 1 + k - j) 0) = d ^ (k + 2) :=
    fun j hj k hk i hi => by
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      rw [hi, dv_at φ (by omega)]
      congr 1; omega
  refine Finset.sum_congr hW fun z hz => ?_
  have hz' : z ∈ Word ((radE d n φ).dimv 0) n := by rw [hW]; exact hz
  rw [sum_Dg_succ]
  have hterm : ∀ a ∈ Word d n, ∀ b ∈ Word d n,
      DI.Weight n (radE d n φ) (OneBox.vals clI 2 n σ [z, a, b]) =
      ((∏ j ∈ Finset.range n, fou d (ext a j) (σ (n + j))) *
        (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) *
        ∏ j ∈ Finset.range n, fou d (ext z j) (ext b j)) *
      (qftProd d n σ (ext z) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((σ (n + j) * ext z (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2)))) := by
    intro a ha b hb
    have hm : [z, a, b] ∈ Dg ((radE d n φ).dimv 0) n 3 := mem_Dg.2 ⟨rfl, fun t ht => by
      rw [hW]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hz
      · exact ha
      · exact hb⟩
    have c0 : ∀ j, clv 2 n σ [z, a, b] 0 j = σ j := fun j => by simp [clv]
    have c1 : ∀ j, clv 2 n σ [z, a, b] 1 j = σ (n + j) := fun j => by simp [clv]
    have c2 : ∀ j, clv 2 n σ [z, a, b] 2 j = ext z j := fun j => by simp [clv, wd]
    have c3 : ∀ j, clv 2 n σ [z, a, b] 3 j = ext a j := fun j => by simp [clv, wd]
    have c4 : ∀ j, clv 2 n σ [z, a, b] 4 j = ext b j := fun j => by simp [clv, wd]
    rw [boxI.weight_box hσ' hm]
    have e' : ∀ f : DPair → ℂ, (DI.pairs.map f).prod =
        f ⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ *
        f ⟨2, 0, ⟨8, true, 1⟩, ⟨6, false, 1⟩, ⟨9, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [DI]
    rw [e']
    have p1 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), DI.pairW n (radE d n φ)
        (OneBox.vals clI 2 n σ [z, a, b])
        ⟨2, 0, ⟨8, true, 1⟩, ⟨6, false, 1⟩, ⟨9, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex ((σ j * ext z (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2)) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 9 rfl]
      have v1 : OneBox.vals clI 2 n σ [z, a, b] ⟨6, false, 1⟩ (j + 1 + k) j = ext z (j + 1 + k) := c2 _
      have v2 : ∀ i, OneBox.vals clI 2 n σ [z, a, b] ⟨8, true, 1⟩ j i = σ j := fun i => c0 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    have p2 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), DI.pairW n (radE d n φ)
        (OneBox.vals clI 2 n σ [z, a, b])
        ⟨1, 0, ⟨0, true, 1⟩, ⟨4, false, 1⟩, ⟨5, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((σ (n + j) * ext z (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 5 rfl]
      have v1 : OneBox.vals clI 2 n σ [z, a, b] ⟨4, false, 1⟩ (j + 1 + k) j = ext z (j + 1 + k) := c2 _
      have v2 : ∀ i, OneBox.vals clI 2 n σ [z, a, b] ⟨0, true, 1⟩ j i = σ (n + j) := fun i => c1 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    rw [p1, p2]
    have zz : ∀ v : ℕ, ex (φ 0 v) = 1 := fun v => by rw [hφ]; exact ex_zero
    have nZ : ∀ i outs ins, ∏ j ∈ Finset.range n,
        OneBox.nodeV DI n (radE d n φ) clI (clv 2 n σ [z, a, b]) ⟨i, .Z, 0, 0, outs, ins⟩ j = 1 :=
      fun i outs ins => Finset.prod_eq_one fun j _ => by
        have : ixAt n DI.ph i j 0 = 0 := rfl
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true, this]
        exact zz _
    have nF : ∀ i c e, clI ⟨i, true, 0⟩ = c → clI ⟨i, false, 0⟩ = e → ∏ j ∈ Finset.range n,
        OneBox.nodeV DI n (radE d n φ) clI (clv 2 n σ [z, a, b]) ⟨i, .F, 0, 0, [0], [0]⟩ j =
        ∏ j ∈ Finset.range n, fou d (clv 2 n σ [z, a, b] c j) (clv 2 n σ [z, a, b] e j) :=
      fun i c e hc he => by
        rw [← hF]
        exact Finset.prod_congr rfl fun j _ => by simp only [OneBox.nodeV, ite_true, hc, he]
    have nP : ∀ f : DNode → ℂ, (DI.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0, 0], [0]⟩ * f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .F, 0, 0, [0], [0]⟩ *
        f ⟨3, .F, 0, 0, [0], [0]⟩ * f ⟨4, .Z, 0, 0, [0], [0, 0]⟩ * f ⟨6, .Z, 0, 0, [0], [0, 0]⟩ *
        f ⟨7, .F, 0, 0, [0], [0]⟩ * f ⟨8, .Z, 0, 0, [0, 0], [0]⟩ := fun f => by
      simp [DI, mul_assoc]
    rw [nP, nZ 0, nZ 4, nZ 6, nZ 8, nF 1 3 1 rfl rfl, nF 2 4 3 rfl rfl, nF 3 2 4 rfl rfl,
      nF 7 0 2 rfl rfl]
    simp only [c0, c1, c2, c3, c4, qftProd]
    ring
  have hin : ∀ a ∈ Word d n, ∑ l ∈ Dg ((radE d n φ).dimv 0) n 1,
      DI.Weight n (radE d n φ) (OneBox.vals clI 2 n σ (z :: a :: l)) =
      ∑ b ∈ Word d n, DI.Weight n (radE d n φ) (OneBox.vals clI 2 n σ [z, a, b]) := fun a _ => by
    rw [sum_Dg_succ, hW]
    exact Finset.sum_congr rfl fun b _ => by rw [sum_Dg_zero]
  rw [hW, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp only [← Finset.sum_mul]
  rw [cube_word hd n (ext z) fun j => σ (n + j)]
  have hc : (starRingEnd ℂ) (qftProd d n (fun t => σ (n + t)) (ext z)) =
      (∏ j ∈ Finset.range n, (starRingEnd ℂ) (fou d (σ (n + j)) (ext z j))) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((σ (n + j) * ext z (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
    simp only [qftProd, map_mul, map_prod, conj_ex]
  rw [hc]
  ring

theorem bndI : ∀ p ∈ DI.base.bnd, ∀ j, DI.dimC n p j = 0 := by
  intro p hp j
  have hp : p ∈ [(⟨8, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

/-- The columns of the QFT circuit's matrix are orthonormal: the sum over its input digits. -/
theorem wires_sum' {d n : ℕ} (hd : 0 < d) {x y : ℕ → ℕ} (hx : ∀ t < n, x t < d) (hy : ∀ t < n, y t < d) :
    ∑ z ∈ Word d n, qftProd d n y (ext z) * (starRingEnd ℂ) (qftProd d n x (ext z)) =
      if ∀ j < n, y j = x j then 1 else 0 := by
  have hD : 0 < d ^ n := by positivity
  have e : ∀ z ∈ Word d n, qftProd d n y (ext z) * (starRingEnd ℂ) (qftProd d n x (ext z)) =
      (fun k => (starRingEnd ℂ) (fou (d ^ n) (lowVal d x n) k) *
        om (d ^ n) ^ (k * 0) * fou (d ^ n) k (lowVal d y n)) (digVal d (ext z) n) :=
    fun z _ => by
      rw [qftProd_eq hd, qftProd_eq hd, ← lowVal_lo, ← lowVal_lo, ← digVal_hi]
      simp only [mul_one, mul_zero, pow_zero]
      rw [fou_symm _ (lowVal d y n)]
      ring
  rw [Finset.sum_congr rfl e, sum_word_dig d n fun k => (starRingEnd ℂ) (fou (d ^ n) (lowVal d x n) k) *
    om (d ^ n) ^ (k * 0) * fou (d ^ n) k (lowVal d y n), fourier_shift _ _ _ _ hD, zero_add,
    Nat.mod_eq_of_lt (lowVal_lt hy), Nat.mod_eq_of_lt (lowVal_lt hx)]
  refine if_congr ⟨fun h j hj => lowVal_inj hy hx h j hj, fun h => ?_⟩ rfl rfl
  rw [lowVal_sum, lowVal_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

/-- The inverse QFT circuit followed by the QFT circuit is `n` wires. -/
theorem famInverseQft {d : ℕ} (hd : 0 < d) (n : ℕ) :
    DEqual (radE d n FamQft.φ0) 1 (DI.famExpand n) 1 (DW.famExpand n) := by
  refine dequal_flat boxI.flat flatW rfl bndI bndW fun σ hσ => ?_
  have hσ : ∀ i < 2 * n, σ i < (radE d n FamQft.φ0).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) FamQft.φ0 (show 0 < n by omega)]; exact hσ i hi
  rw [evalI hd (fun _ => rfl) hσ', evalW (fun _ => rfl) hσ']
  exact wires_sum' hd (fun t ht => hσ' (n + t) (by omega)) fun t ht => hσ' t (by omega)

end FamQftMore

end ArchytasZX
