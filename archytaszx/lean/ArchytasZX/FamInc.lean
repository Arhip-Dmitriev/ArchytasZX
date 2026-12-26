/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQftInv

/-!
# The ripple increment

`DI`: `n` qubits, each copied to a triangle on every later qubit, the inverse triangle of the product
added to it. `famInc`: `(√2) ^ n` times its expansion is the shift by `1` of the register of the `n`
qubits, the first the least significant digit, for every `n`.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

/-- `DEqual` of two scaled expansions from their entries at boundary values below the dimension
`0`. -/
theorem dequal_flat_smul {F G : FamDiagram} {n : ℕ} {E : Env} {s t : ℂ} (h : FlatF F) (h' : FlatF G)
    (hl : F.base.bnd.length = G.base.bnd.length)
    (hz : ∀ p ∈ F.base.bnd, ∀ j, F.dimC n p j = 0) (hz' : ∀ p ∈ G.base.bnd, ∀ j, G.dimC n p j = 0)
    (he : ∀ σ : ℕ → ℕ, (∀ i < F.base.bnd.length * n, σ i < E.dimv 0) →
      s * (F.famExpand n).eval E σ = t * (G.famExpand n).eval E σ) :
    DEqual E s (F.famExpand n) t (G.famExpand n) := by
  have hb := bdims_flat h n hz
  refine ⟨by rw [hb, bdims_flat h' n hz', hl], fun σ hσ => he σ fun i hi => ?_⟩
  have := hσ i (by have := congrArg List.length hb; simp [bdims] at this; omega)
  rwa [hb, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi] at this

/-- A product over pairs `j < k`, by the later index. -/
theorem prod_pairs (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), f j (j + 1 + k) =
      ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k, f j k := by
  have h : ∀ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), f j (j + 1 + k) =
      ∏ k ∈ Finset.Ico (j + 1) n, f j k := fun j _ => by
    rw [Finset.prod_Ico_eq_prod_range, show n - (j + 1) = n - 1 - j by omega]
  rw [Finset.prod_congr rfl h]
  refine Finset.prod_comm' fun j k => ?_
  simp only [Finset.mem_range, Finset.mem_Ico]
  omega

/-- The X spider of dimension `D` with phase `k ↦ -s k / D` is the shift by `s` mod `D`. -/
theorem tX_shift_by (D : ℕ) (hD : 0 < D) (s o i : ℕ) :
    tX D (fun k => -((s : ℝ) * k / (D : ℝ))) [o] [i] = if o % D = (i + s) % D then 1 else 0 := by
  have hr : (starRingEnd ℂ) (rt D) = rt D := Complex.conj_ofReal _
  have hterm : ∀ k : ℕ, ex (-((s : ℝ) * k / (D : ℝ))) * ([o].map fun o => fou D o k).prod *
      ([i].map fun i => (starRingEnd ℂ) (fou D i k)).prod =
      (rt D * rt D)⁻¹ * (om D ^ (k * o) * (starRingEnd ℂ) (om D) ^ (k * (i + s))) := by
    intro k
    have he : ex (-((s : ℝ) * k / (D : ℝ))) = (starRingEnd ℂ) (om D) ^ (k * s) := by
      rw [conj_om, inv_pow, om_eq_ex, ex_inv]; congr 1; push_cast; ring
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, fou,
      map_div₀, map_pow, he]
    rw [hr, mul_add, pow_add, mul_comm o k, mul_comm i k]
    field_simp
  unfold tX
  simp only [hterm, ← Finset.mul_sum, char_sum D hD, rt_sq]
  split_ifs
  · exact nat_inv_mul D hD
  · simp

end FamDiagram

namespace FamInc

open List Diagram FamDiagram

/-- The increment circuit. -/
def DI : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0, 0], [0]⟩, ⟨1, .X, 0, 0, [0], [0, 0]⟩, ⟨2, .Z, 0, 0, [0], [0]⟩,
          ⟨3, .Ti, 0, 0, [0], [0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨3, true, 0⟩, ⟨1, false, 1⟩),
          (⟨2, true, 0⟩, ⟨3, false, 0⟩)],
        outs := [⟨1, true, 0⟩], ins := [⟨0, false, 0⟩], boxes := [⟨0, 0, none, [0, 1, 2, 3], []⟩] },
    links := [], pairs := [⟨1, 0, ⟨0, true, 1⟩, ⟨2, false, 0⟩, ⟨4, .T, 0, 0, [0], [0]⟩⟩],
    ph := [], dim := [], legs := [] }

/-- The wire value a leg carries: `0` the output digit, `1` the input digit, `2` the product of the
earlier digits, `3` its inverse triangle. -/
def cls (p : Port) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then 1 else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then 2
  else if p.node = 3 ∨ p = ⟨1, false, 1⟩ then 3 else 0

/-- The leg every leg of a value is led to. -/
def root (c : ℕ) : Port :=
  if c = 0 then ⟨1, true, 0⟩ else if c = 1 then ⟨0, false, 0⟩ else if c = 2 then ⟨2, true, 0⟩
  else ⟨3, true, 0⟩

/-- The next leg on the way to the root. -/
def par (p : Port) : Port :=
  if p.node = 0 then ⟨0, false, 0⟩ else if p = ⟨1, false, 0⟩ then ⟨0, true, 0⟩
  else if p.node = 2 ∨ p = ⟨3, false, 0⟩ then ⟨2, true, 0⟩
  else if p.node = 3 ∨ p = ⟨1, false, 1⟩ then ⟨3, true, 0⟩ else ⟨1, true, 0⟩

theorem boxI : OneBox DI cls root par 1 2 2 := by oneBox

/-- The carry into digit `k`. -/
def carry (x : ℕ → ℕ) (k : ℕ) : ℕ := if ∀ t < k, x t = 1 then 1 else 0

theorem carry_zero (x : ℕ → ℕ) : carry x 0 = 1 := by simp [carry]

theorem carry_succ (x : ℕ → ℕ) (k : ℕ) : carry x (k + 1) = if x k = 1 then carry x k else 0 := by
  unfold carry
  by_cases h : x k = 1
  · rw [if_pos h]
    refine if_congr ⟨fun g t ht => g t (by omega), fun g t ht => ?_⟩ rfl rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · exact g t ht
    · exact h
  · rw [if_neg h, if_neg fun g => h (g k (by omega))]

theorem carry_or (x : ℕ → ℕ) (k : ℕ) : carry x k = 0 ∨ carry x k = 1 := by
  unfold carry; split_ifs <;> simp

/-- The digits' sums with their carries are the digits of the successor. -/
theorem low_carry (x : ℕ → ℕ) : ∀ n, (∀ j < n, x j < 2) →
    lowVal 2 (fun k => (x k + carry x k) % 2) n + carry x n * 2 ^ n = lowVal 2 x n + 1
  | 0, _ => by simp [lowVal, carry_zero]
  | n + 1, h => by
    have ih := low_carry x n fun j hj => h j (by omega)
    have hx := h n (by omega)
    simp only [lowVal, carry_succ, pow_succ]
    rcases carry_or x n with hc | hc <;> rw [hc] at ih ⊢ <;> interval_cases x n <;> simp <;> omega

theorem carry_iff {x y : ℕ → ℕ} {n : ℕ} (hx : ∀ j < n, x j < 2) (hy : ∀ j < n, y j < 2) :
    (∀ k < n, y k = (x k + carry x k) % 2) ↔ lowVal 2 y n % 2 ^ n = (lowVal 2 x n + 1) % 2 ^ n := by
  have hz : ∀ j < n, (x j + carry x j) % 2 < 2 := fun j _ => Nat.mod_lt _ (by omega)
  rw [← low_carry x n hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lowVal_lt hy),
    Nat.mod_eq_of_lt (lowVal_lt hz)]
  refine ⟨fun h => ?_, fun h => lowVal_inj hy hz h⟩
  rw [lowVal_sum, lowVal_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

/-- The inverse triangle on the product of triangles at `x 0 … x (k - 1)`. -/
theorem sum_tri {x : ℕ → ℕ} {k v : ℕ} (hx : ∀ j < k, x j < 2) (hv : v < 2) :
    ∑ a ∈ Finset.range 2, tTi v a * ∏ j ∈ Finset.range k, tT a (x j) =
      if v = carry x k then 1 else 0 := by
  have h0 : ∏ j ∈ Finset.range k, tT 0 (x j) = 1 := Finset.prod_eq_one fun j _ => by simp [tT]
  have h1 : ∏ j ∈ Finset.range k, tT 1 (x j) = if ∀ t < k, x t = 1 then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun j hj => by simp [tT, h j (Finset.mem_range.1 hj)]
    · push Not at h
      obtain ⟨t, ht, h⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_range.2 ht) (by simp [tT, Ne.symm h])
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  unfold carry
  interval_cases v <;> split_ifs <;> simp_all [tTi]

/-- The sum of two bits, scaled. -/
theorem xor_val {φ : ℕ → ℝ} (hφ : ∀ k, φ k = 0) {y x v : ℕ} (hy : y < 2) (hx : x < 2) (hv : v < 2) :
    rt 2 * tX 2 φ [y] [x, v] = if y = (x + v) % 2 then 1 else 0 := by
  have hr : (starRingEnd ℂ) (rt 2) = rt 2 := Complex.conj_ofReal _
  have h2 : rt 2 * rt 2 = 2 := by simpa using rt_sq 2
  have h0 : rt 2 ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have ho : om 2 = -1 := by
    unfold om
    rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have key : ∀ r a : ℂ, r ≠ 0 → r * r = 2 → r * (1 / r * (1 / r * (1 / r)) + a / r * (1 / r * (1 / r))) =
      (1 + a) / 2 := fun r a h0 h2 => by rw [← h2]; field_simp
  have e : ∀ t : ℕ, t = y * 1 + (x * 1 + v * 1) → rt 2 * tX 2 φ [y] [x, v] = (1 + (-1) ^ t) / 2 := by
    rintro t rfl
    rw [← key (rt 2) _ h0 h2]
    unfold tX
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hφ, ex_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      fou, map_div₀, map_pow, hr, ho, map_neg, map_one, mul_zero, pow_zero, pow_add]
    ring
  rw [e _ rfl]
  interval_cases y <;> interval_cases x <;> interval_cases v <;> norm_num

variable {n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The circuit's entry at input `x`, output `y`: digit `k` gains its carry. -/
theorem evalI (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < 2) :
    rt 2 ^ n * (DI.famExpand n).eval (radE 2 n φ) σ =
      if ∀ k < n, σ k = (σ (n + k) + carry (fun t => σ (n + t)) k) % 2 then 1 else 0 := by
  have h0 : 0 < n → (radE 2 n φ).dimv 0 = 2 := dv_zero φ
  have hσ' : ∀ i < 2 * n, σ i < (radE 2 n φ).dimv 0 := fun i hi => by rw [h0 (by omega)]; exact hσ i hi
  have hW : Word ((radE 2 n φ).dimv 0) n = Word 2 n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Word_zero _ _
    · rw [h0 hn]
  have hterm : ∀ w ∈ Word 2 n, ∀ v ∈ Word 2 n,
      DI.Weight n (radE 2 n φ) (OneBox.vals cls 2 n σ [w, v]) =
      (∏ k ∈ Finset.range n, tX 2 (φ 0) [σ k] [σ (n + k), ext v k]) *
        ∏ k ∈ Finset.range n, (tTi (ext v k) (ext w k) *
          ∏ j ∈ Finset.range k, tT (ext w k) (σ (n + j))) := by
    intro w hw v hv
    have hm : [w, v] ∈ Dg ((radE 2 n φ).dimv 0) n 2 := mem_Dg.2 ⟨rfl, fun t ht => by
      rw [hW]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hw
      · exact hv⟩
    have c0 : ∀ j, clv 2 n σ [w, v] 0 j = σ j := fun j => by simp [clv]
    have c1 : ∀ j, clv 2 n σ [w, v] 1 j = σ (n + j) := fun j => by simp [clv]
    have c2 : ∀ j, clv 2 n σ [w, v] 2 j = ext w j := fun j => by simp [clv, wd]
    have c3 : ∀ j, clv 2 n σ [w, v] 3 j = ext v j := fun j => by simp [clv, wd]
    rw [boxI.weight_box hσ' hm]
    have e' : ∀ f : DPair → ℂ, (DI.pairs.map f).prod =
        f ⟨1, 0, ⟨0, true, 1⟩, ⟨2, false, 0⟩, ⟨4, .T, 0, 0, [0], [0]⟩⟩ := fun f => by simp [DI]
    have nP : ∀ f : DNode → ℂ, (DI.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0, 0], [0]⟩ * f ⟨1, .X, 0, 0, [0], [0, 0]⟩ * f ⟨2, .Z, 0, 0, [0], [0]⟩ *
        f ⟨3, .Ti, 0, 0, [0], [0]⟩ := fun f => by simp [DI, mul_assoc]
    have p1 : ∀ j k, DI.pairW n (radE 2 n φ) (OneBox.vals cls 2 n σ [w, v])
        ⟨1, 0, ⟨0, true, 1⟩, ⟨2, false, 0⟩, ⟨4, .T, 0, 0, [0], [0]⟩⟩ (j, k) =
        tT (ext w k) (σ (n + j)) := fun j k =>
      congrArg₂ tT (c2 k) (c1 j)
    have nZ : ∀ i outs ins, ∏ j ∈ Finset.range n,
        OneBox.nodeV DI n (radE 2 n φ) cls (clv 2 n σ [w, v]) ⟨i, .Z, 0, 0, outs, ins⟩ j = 1 :=
      fun i outs ins => Finset.prod_eq_one fun j _ => by
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true]
        exact (congrArg ex (hφ _)).trans ex_zero
    have nX : ∏ j ∈ Finset.range n, OneBox.nodeV DI n (radE 2 n φ) cls (clv 2 n σ [w, v])
        ⟨1, .X, 0, 0, [0], [0, 0]⟩ j =
        ∏ j ∈ Finset.range n, tX 2 (φ 0) [σ j] [σ (n + j), ext v j] :=
      Finset.prod_congr rfl fun j hj => by
        have hj := Finset.mem_range.1 hj
        simp only [OneBox.nodeV, reduceCtorEq, ite_false]
        show tX ((radE 2 n φ).dimv 0) (φ 0) [clv 2 n σ [w, v] 0 j]
          [clv 2 n σ [w, v] 1 j, clv 2 n σ [w, v] 3 j] = _
        rw [h0 (by omega), c0, c1, c3]
    have nT : ∏ j ∈ Finset.range n, OneBox.nodeV DI n (radE 2 n φ) cls (clv 2 n σ [w, v])
        ⟨3, .Ti, 0, 0, [0], [0]⟩ j = ∏ j ∈ Finset.range n, tTi (ext v j) (ext w j) :=
      Finset.prod_congr rfl fun j _ => by
        simp only [OneBox.nodeV, reduceCtorEq, ite_false]
        exact congrArg₂ tTi (c3 j) (c2 j)
    rw [e', nP, nZ, nZ, nX, nT]
    simp only [p1]
    rw [prod_pairs n fun j k => tT (ext w k) (σ (n + j)), Finset.prod_mul_distrib]
    ring
  have hin : ∀ w ∈ Word 2 n, ∑ l ∈ Dg ((radE 2 n φ).dimv 0) n 1,
      DI.Weight n (radE 2 n φ) (OneBox.vals cls 2 n σ (w :: l)) =
      ∑ v ∈ Word 2 n, DI.Weight n (radE 2 n φ) (OneBox.vals cls 2 n σ [w, v]) := fun w _ => by
    rw [sum_Dg_succ, hW]
    exact Finset.sum_congr rfl fun b _ => by rw [sum_Dg_zero]
  rw [boxI.box_eval hσ', sum_Dg_succ, hW, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb,
    Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hw : ∀ v ∈ Word 2 n, ∑ w ∈ Word 2 n, ∏ k ∈ Finset.range n, (tTi (ext v k) (ext w k) *
      ∏ j ∈ Finset.range k, tT (ext w k) (σ (n + j))) =
      ∏ k ∈ Finset.range n, if ext v k = carry (fun t => σ (n + t)) k then (1 : ℂ) else 0 :=
    fun v hv => by
      rw [sum_word_prod 2 n fun k a => tTi (ext v k) a * ∏ j ∈ Finset.range k, tT a (σ (n + j))]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      exact sum_tri (x := fun t => σ (n + t)) (fun j hj => hσ _ (by omega)) (ext_lt hv hk)
  rw [Finset.sum_congr rfl fun v hv => by rw [hw v hv, ← Finset.prod_mul_distrib],
    sum_word_prod 2 n fun k a => tX 2 (φ 0) [σ k] [σ (n + k), a] *
      if a = carry (fun t => σ (n + t)) k then (1 : ℂ) else 0,
    ← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  have hk : ∀ k ∈ Finset.range n, rt 2 * ∑ a ∈ Finset.range 2, (tX 2 (φ 0) [σ k] [σ (n + k), a] *
      if a = carry (fun t => σ (n + t)) k then (1 : ℂ) else 0) =
      if σ k = (σ (n + k) + carry (fun t => σ (n + t)) k) % 2 then 1 else 0 := fun k hk => by
    have hk := Finset.mem_range.1 hk
    have hc : carry (fun t => σ (n + t)) k < 2 := by
      rcases carry_or (fun t => σ (n + t)) k with h | h <;> omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hc) fun b _ hb => by rw [if_neg hb, mul_zero],
      if_pos rfl, mul_one]
    exact xor_val hφ (hσ _ (by omega)) (hσ _ (by omega)) hc
  rw [Finset.prod_congr rfl hk, Finset.prod_ite_zero]
  simp

/-- `(√2) ^ n` times the increment circuit is the shift by `1` of the register. -/
theorem famInc (n : ℕ) : DEqual (radE 2 n (FamQftInv.φs 1 2 n)) (rt 2 ^ n) (DI.famExpand n) 1
    ((FamReg.DR true true true).famExpand n) := by
  refine dequal_flat_smul boxI.flat (FamReg.flatR _ _ _) rfl (fun p hp j => ?_) (FamReg.bnd0 _ _ _)
    fun σ hσ => ?_
  · have hp : p ∈ [(⟨1, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hσ : ∀ i < 2 * n, σ i < (radE 2 n (FamQftInv.φs 1 2 n)).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < 2 := fun i hi => by
    rw [← dv_zero (d := 2) (FamQftInv.φs 1 2 n) (show 0 < n by omega)]; exact hσ i hi
  have hφ : ∀ k, FamQftInv.φs 1 2 n 0 k = 0 := fun k => by simp [FamQftInv.φs]
  have h1 : (FamQftInv.φs 1 2 n (n + 1)) = fun k : ℕ => -(((1 : ℕ) : ℝ) * k / ((2 ^ n : ℕ) : ℝ)) := by
    funext k; simp [FamQftInv.φs]
  rw [evalI hφ hσ', FamReg.evalReg true true true hφ (fun t ht => hσ' t (by omega))
    (fun t ht => hσ' (n + t) (by omega)), one_mul]
  show _ = tX (2 ^ n) (FamQftInv.φs 1 2 n (n + 1)) [lowVal 2 σ n] [lowVal 2 (fun t => σ (n + t)) n]
  rw [h1, tX_shift_by _ (by positivity)]
  exact if_congr (carry_iff (fun t ht => hσ' (n + t) (by omega)) fun t ht => hσ' t (by omega)) rfl rfl

end FamInc

end ArchytasZX
