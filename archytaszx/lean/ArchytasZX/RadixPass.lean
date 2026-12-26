/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RadixNet
import ArchytasZX.Unfuse
import ArchytasZX.Weights
import ArchytasZX.CopyPin

/-!
# The inverse radix step and the register between wires as equations of networks

`inverse_radix`, `radix_pass`, `pair_wires`: the engine's library lemmas of the same names, both
sides as networks, for every `s, t > 0`. Dimension indices: `0` is `s`, `1` is `t`, `2` is `s t`.
-/

namespace ArchytasZX

namespace RadixNet

open Finset

/-- Every factor of a nonzero product of node entries is nonzero. -/
theorem val_ne {E : Env} {ns : List Node} {σ : ℕ → ℕ} (h : prodVal E ns σ ≠ 0) :
    ∀ n ∈ ns, val E σ n ≠ 0 := fun n hn h0 =>
  h (List.prod_eq_zero (List.mem_map.2 ⟨n, hn, h0⟩))

theorem tZ_eq {D : ℕ} {φ : ℕ → ℝ} {a : ℕ} {vs : List ℕ} (h : tZ D φ (a :: vs) ≠ 0) :
    ∀ v ∈ vs, v = a := by
  obtain ⟨k, -, hk⟩ := tZ_ne h
  intro v hv
  rw [hk v (List.mem_cons_of_mem _ hv), hk a List.mem_cons_self]

/-- `B(s, t)` then `S(s, t)`: slots `0`, `1` the outputs, `2`, `3` the inputs of size `s`, `t`. -/
def passL : Net := ⟨[⟨.B, [4], [2, 3], 0, 1⟩, ⟨.S, [0, 1], [4], 0, 1⟩], [4], [0, 1, 2, 3]⟩

/-- Two wires as Z spiders. -/
def wiresR : Net := ⟨[⟨.Z, [0], [2], 0, 0⟩, ⟨.Z, [1], [3], 1, 0⟩], [], [0, 1, 2, 3]⟩

/-- `F`, a Z spider and `F³` on the top wire, two Z spiders on the low wire, pair phases
`± x y / (s t)` between. -/
def passR : Net :=
  ⟨[⟨.F, [6], [2], 0, 0⟩, ⟨.Z, [7, 8, 9], [6], 0, 0⟩, ⟨.F, [10], [7], 0, 0⟩, ⟨.F, [11], [10], 0, 0⟩,
    ⟨.F, [0], [11], 0, 0⟩, ⟨.ZP 0 1 1, [12], [8], 2, 0⟩, ⟨.Z, [13], [3, 12], 1, 0⟩,
    ⟨.ZP 0 1 (-1), [14], [9], 2, 0⟩, ⟨.Z, [1], [13, 14], 1, 0⟩],
    [6, 10, 11, 7, 8, 9, 12, 13, 14], [0, 1, 2, 3]⟩

/-- `B(t, s)`, `F³` over `s t`, `S(s, t)`: slots `0`, `1` the outputs, `2`, `3` the inputs of size
`s`, `t`. -/
def inverseL : Net :=
  ⟨[⟨.B, [4], [3, 2], 1, 0⟩, ⟨.F, [6], [4], 2, 0⟩, ⟨.F, [7], [6], 2, 0⟩, ⟨.F, [5], [7], 2, 0⟩,
    ⟨.S, [0, 1], [5], 0, 1⟩], [6, 7, 4, 5], [0, 1, 2, 3]⟩

/-- `F³` on each input, the pair phase `- x y / (s t)` from the `s` input to the `t` output. -/
def inverseR : Net :=
  ⟨[⟨.Z, [6, 7], [2], 0, 0⟩, ⟨.F, [10], [6], 0, 0⟩, ⟨.F, [11], [10], 0, 0⟩, ⟨.F, [0], [11], 0, 0⟩,
    ⟨.ZP 0 1 (-1), [8], [7], 2, 0⟩, ⟨.F, [12], [3], 1, 0⟩, ⟨.F, [13], [12], 1, 0⟩,
    ⟨.F, [9], [13], 1, 0⟩, ⟨.Z, [1], [9, 8], 1, 0⟩],
    [10, 11, 12, 13, 6, 7, 8, 9], [0, 1, 2, 3]⟩

/-- The label dimensions of `passL`, `wiresR` and `passR`. -/
def passLabs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 0), (3, 1), (4, 2), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0),
    (12, 1), (13, 1), (14, 1)]

/-- The label dimensions of `inverseL`. -/
def inverseLabs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 0), (3, 1), (4, 2), (5, 2), (6, 2), (7, 2)]

/-- The label dimensions of `inverseR`. -/
def inverseLabsR : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 0), (3, 1), (6, 0), (7, 0), (8, 1), (9, 1), (10, 0), (11, 0), (12, 1),
    (13, 1)]

theorem fou_swap (d a b : ℕ) : fou d a b = fou d b a := by simp [fou, Nat.mul_comm]

/-- `F ; F ; F` is the conjugate of `F`, the inner sum factored. -/
theorem cube_sum {d i k : ℕ} (hd : 0 < d) (hi : i < d) (hk : k < d) :
    ∑ a ∈ range d, fou d a i * ∑ b ∈ range d, fou d b a * fou d k b =
      (starRingEnd ℂ) (fou d i k) := by
  simp only [Finset.mul_sum]
  exact fou_cube d hd i k hi hk

variable {s t : ℕ} {σ : ℕ → ℕ}

theorem tB_inj (h0 : σ 0 < s) (h1 : σ 1 < t) (h2 : σ 2 < s) (h3 : σ 3 < t) :
    tB s t (σ 2 * t + σ 3) (σ 0) (σ 1) = if σ 0 = σ 2 ∧ σ 1 = σ 3 then 1 else 0 := by
  unfold tB
  refine if_congr ⟨fun h => ?_, fun h => ⟨h0, h1, by rw [h.1, h.2]⟩⟩ rfl rfl
  have e := h.2.2
  have a : σ 2 = σ 0 := by
    have := congrArg (· / t) e
    simpa [Nat.add_div_of_dvd_right, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h3,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by omega : t ≠ 0)), mul_comm _ t,
      Nat.mul_add_div (by omega : t > 0)] using this
  exact ⟨a.symm, by rw [a] at e; omega⟩

theorem evalPassL (h0 : σ 0 < s) (h1 : σ 1 < t) (h2 : σ 2 < s) (h3 : σ 3 < t) :
    eval (env s t passLabs) passL σ = if σ 0 = σ 2 ∧ σ 1 = σ 3 then 1 else 0 := by
  unfold eval
  rw [sum_at _ _ _ (fun x => if x = 4 then σ 2 * t + σ 3 else σ x), ← tB_inj h0 h1 h2 h3]
  · simp [passL, prodVal, val, env, tB_at h2 h3]
  · decide
  · intro l hl
    obtain rfl : l = 4 := by simpa [passL] using hl
    simpa [labDim, env, passLabs, List.lookup] using bind_lt h2 h3
  · intro x hx
    simp only [passL, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp [hx]
  · intro τ ho _ hne l hl
    obtain rfl : l = 4 := by simpa [passL] using hl
    have e := val_ne hne ⟨.B, [4], [2, 3], 0, 1⟩ (by simp [passL])
    have e' := tB_ne (show tB s t (τ 4) (τ 2) (τ 3) ≠ 0 by simpa [val, env] using e)
    rw [ho 2 (by decide), ho 3 (by decide)] at e'
    simpa using e'

/-- The engine's lemma `pair_wires`, for every `s, t > 0`. -/
theorem pair_wires (s t : ℕ) : Equal (env s t passLabs) 1 passL 1 wiresR := by
  refine ⟨List.Perm.refl _, fun σ hσ => ?_⟩
  have h0 : σ 0 < s := hσ 0 (by simp [passL])
  have h1 : σ 1 < t := hσ 1 (by simp [passL])
  have h2 : σ 2 < s := hσ 2 (by simp [passL])
  have h3 : σ 3 < t := hσ 3 (by simp [passL])
  have z : ∀ {D a b : ℕ}, a < D → tZ D (fun _ => 0) [a, b] = if a = b then 1 else 0 := by
    intro D a b ha
    split_ifs with h
    · exact tZ_at ha (fun _ => rfl) (by simp) (by simp [h])
    · by_contra hc
      exact h (tZ_eq hc b (by simp)).symm
  rw [evalPassL h0 h1 h2 h3]
  simp only [eval, wiresR, sumOver, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, one_mul, ite_true, one_ne_zero, ite_false, List.cons_append,
    List.nil_append]
  rw [z h0, z h1]
  by_cases a : σ 0 = σ 2 <;> by_cases b : σ 1 = σ 3 <;> simp [a, b]

theorem evalPassR (hs : 0 < s) (h0 : σ 0 < s) (h2 : σ 2 < s) (h3 : σ 3 < t) :
    eval (env s t passLabs) passR σ = if σ 0 = σ 2 ∧ σ 1 = σ 3 then 1 else 0 := by
  have rest : ∀ m < s, ∀ u v : ℕ,
      sumOver (labDim (env s t passLabs)) [7, 8, 9, 12, 13, 14]
        (prodVal (env s t passLabs) passR.nodes)
        (Function.update (Function.update (Function.update σ 6 m) 10 u) 11 v) =
      if σ 1 = σ 3 then fou s m (σ 2) * (fou s u m * (fou s v u * fou s (σ 0) v)) else 0 := by
    intro m hm u v
    rw [sum_at _ _ _ (fun x => if x = 7 ∨ x = 8 ∨ x = 9 then m else
      if x = 12 ∨ x = 13 ∨ x = 14 then σ 3 else
        Function.update (Function.update (Function.update σ 6 m) 10 u) 11 v x)]
    · have z1 : tZ s (fun _ => 0) [m, m, m, m] = 1 := tZ_at hm (fun _ => rfl) (by simp) (by simp)
      have z2 : tZ t (fun _ => 0) [σ 3, σ 3, σ 3] = 1 :=
        tZ_at h3 (fun _ => rfl) (by simp) (by simp)
      have z3 : tZ t (fun _ => 0) [σ 1, σ 3, σ 3] = if σ 1 = σ 3 then 1 else 0 := by
        split_ifs with h
        · rw [h, z2]
        · by_contra hc
          exact h (tZ_eq hc (σ 3) (by simp)).symm
      have p : ex (((1 : ℤ) : ℝ) * (σ 3 : ℕ) * (m : ℕ) / ((s * t : ℕ) : ℝ)) *
          ex (((-1 : ℤ) : ℝ) * (σ 3 : ℕ) * (m : ℕ) / ((s * t : ℕ) : ℝ)) = 1 := by
        rw [← ex_add, ← ex_zero]; congr 1; push_cast; ring
      simp only [passR, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ite_true, one_ne_zero, ite_false, List.cons_append,
        List.nil_append, Function.update_apply]
      norm_num only [ite_true, ite_false, or_true, true_or, or_false, false_or]
      simp only [tP]
      rw [z1, z2, z3]
      split_ifs with h
      · linear_combination (fou s m (σ 2) * (fou s u m * (fou s v u * fou s (σ 0) v))) * p
      · ring
    · decide
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [labDim, env, passLabs, List.lookup, hm, h3]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
    · intro τ ho _ hne l hl
      have a1 := val_ne hne ⟨.Z, [7, 8, 9], [6], 0, 0⟩ (by simp [passR])
      have a2 := val_ne hne ⟨.Z, [13], [3, 12], 1, 0⟩ (by simp [passR])
      have a3 := val_ne hne ⟨.Z, [1], [13, 14], 1, 0⟩ (by simp [passR])
      have b1 := tZ_eq (vs := [τ 8, τ 9, τ 6]) a1
      have b2 := tZ_eq (vs := [τ 3, τ 12]) a2
      have b3 := tZ_eq (vs := [τ 13, τ 14]) a3
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at b1 b2 b3
      have e6 : τ 6 = m := by rw [ho 6 (by decide)]; simp [Function.update_apply]
      have e3 : τ 3 = σ 3 := by rw [ho 3 (by decide)]; simp [Function.update_apply]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  have six : labDim (env s t passLabs) 6 = s ∧ labDim (env s t passLabs) 10 = s ∧
      labDim (env s t passLabs) 11 = s := by simp [labDim, env, passLabs, List.lookup]
  change sumOver (labDim (env s t passLabs)) (6 :: 10 :: 11 :: [7, 8, 9, 12, 13, 14]) _ σ = _
  simp only [sumOver.eq_2, six.1, six.2.1, six.2.2] at rest ⊢
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl
    fun v _ => rest m (Finset.mem_range.1 hm) u v]
  by_cases h : σ 1 = σ 3
  · simp only [h, ite_true, and_true, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun m hm => by
      rw [cube_sum hs (Finset.mem_range.1 hm) h0, mul_comm]]
    exact fou_unitary' s hs (σ 0) (σ 2) h0 h2
  · simp [h]

/-- The engine's lemma `radix_pass`, for every `s, t > 0`. -/
theorem radix_pass (s t : ℕ) : Equal (env s t passLabs) 1 passL 1 passR := by
  refine ⟨List.Perm.refl _, fun σ hσ => ?_⟩
  have h0 : σ 0 < s := hσ 0 (by simp [passL])
  have h1 : σ 1 < t := hσ 1 (by simp [passL])
  have h2 : σ 2 < s := hσ 2 (by simp [passL])
  have h3 : σ 3 < t := hσ 3 (by simp [passL])
  rw [evalPassL h0 h1 h2 h3, evalPassR (by omega) h0 h2 h3]

theorem evalInverseL (hs : 0 < s) (ht : 0 < t) (h0 : σ 0 < s) (h1 : σ 1 < t) (h2 : σ 2 < s)
    (h3 : σ 3 < t) : eval (env s t inverseLabs) inverseL σ =
      (starRingEnd ℂ) (fou (s * t) (σ 3 * s + σ 2) (σ 0 * t + σ 1)) := by
  have k1 : σ 3 * s + σ 2 < s * t := by rw [mul_comm s t]; exact bind_lt h3 h2
  have k2 : σ 0 * t + σ 1 < s * t := bind_lt h0 h1
  have rest : ∀ u v : ℕ, sumOver (labDim (env s t inverseLabs)) [4, 5]
      (prodVal (env s t inverseLabs) inverseL.nodes)
      (Function.update (Function.update σ 6 u) 7 v) =
      fou (s * t) u (σ 3 * s + σ 2) * (fou (s * t) v u * fou (s * t) (σ 0 * t + σ 1) v) := by
    intro u v
    rw [sum_at _ _ _ (fun x => if x = 4 then σ 3 * s + σ 2 else if x = 5 then σ 0 * t + σ 1 else
      Function.update (Function.update σ 6 u) 7 v x)]
    · simp [inverseL, prodVal, val, env, tB_at h3 h2, tB_at h0 h1]
    · decide
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa [labDim, env, inverseLabs, List.lookup] using k1
      · simpa [labDim, env, inverseLabs, List.lookup] using k2
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2]
    · intro τ ho _ hne l hl
      have a1 := val_ne hne ⟨.B, [4], [3, 2], 1, 0⟩ (by simp [inverseL])
      have a2 := val_ne hne ⟨.S, [0, 1], [5], 0, 1⟩ (by simp [inverseL])
      have b1 := tB_ne (show tB t s (τ 4) (τ 3) (τ 2) ≠ 0 by simpa [val, env] using a1)
      have b2 := tB_ne (show tB s t (τ 5) (τ 0) (τ 1) ≠ 0 by simpa [val, env] using a2)
      have e : ∀ x < 4, τ x = σ x := fun x hx => by
        rw [ho x (by simp; omega)]
        simp [Function.update_apply, show x ≠ 7 by omega, show x ≠ 6 by omega]
      rw [e 3 (by omega), e 2 (by omega)] at b1
      rw [e 0 (by omega), e 1 (by omega)] at b2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa using b1
      · simpa using b2
  have two : labDim (env s t inverseLabs) 6 = s * t ∧ labDim (env s t inverseLabs) 7 = s * t := by
    simp [labDim, env, inverseLabs, List.lookup]
  change sumOver (labDim (env s t inverseLabs)) (6 :: 7 :: [4, 5]) _ σ = _
  rw [sumOver.eq_2, two.1]
  simp only [fun σ' => sumOver.eq_2 (labDim (env s t inverseLabs))
    (prodVal (env s t inverseLabs) inverseL.nodes) σ' 7 [4, 5], two.2, rest]
  exact fou_cube (s * t) (by positivity) _ _ k1 k2

theorem evalInverseR (hs : 0 < s) (ht : 0 < t) (h0 : σ 0 < s) (h1 : σ 1 < t) (h2 : σ 2 < s)
    (h3 : σ 3 < t) : eval (env s t inverseLabsR) inverseR σ =
      (starRingEnd ℂ) (fou s (σ 2) (σ 0)) * (starRingEnd ℂ) (fou t (σ 3) (σ 1)) *
        ex (-((σ 1 * σ 2 : ℕ) / ((s * t : ℕ) : ℝ))) := by
  have rest : ∀ a b c d : ℕ, sumOver (labDim (env s t inverseLabsR)) [6, 7, 8, 9]
      (prodVal (env s t inverseLabsR) inverseR.nodes)
      (Function.update (Function.update (Function.update (Function.update σ 10 a) 11 b) 12 c) 13 d) =
      fou s a (σ 2) * (fou s b a * fou s (σ 0) b) *
        (fou t c (σ 3) * (fou t d c * fou t (σ 1) d)) *
        ex (-((σ 1 * σ 2 : ℕ) / ((s * t : ℕ) : ℝ))) := by
    intro a b c d
    rw [sum_at _ _ _ (fun x => if x = 6 ∨ x = 7 then σ 2 else if x = 8 ∨ x = 9 then σ 1 else
      Function.update (Function.update (Function.update (Function.update σ 10 a) 11 b) 12 c) 13 d x)]
    · have z1 : tZ s (fun _ => 0) [σ 2, σ 2, σ 2] = 1 :=
        tZ_at h2 (fun _ => rfl) (by simp) (by simp)
      have z2 : tZ t (fun _ => 0) [σ 1, σ 1, σ 1] = 1 :=
        tZ_at h1 (fun _ => rfl) (by simp) (by simp)
      have p : ex (((-1 : ℤ) : ℝ) * (σ 1 : ℕ) * (σ 2 : ℕ) / ((s * t : ℕ) : ℝ)) =
          ex (-((σ 1 * σ 2 : ℕ) / ((s * t : ℕ) : ℝ))) := by
        congr 1; push_cast; ring
      simp only [inverseR, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ite_true, one_ne_zero, ite_false, List.cons_append,
        List.nil_append, Function.update_apply]
      norm_num only [ite_true, ite_false, or_true, true_or, or_false, false_or]
      simp only [tP]
      rw [z1, z2, p]
      ring
    · decide
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp [labDim, env, inverseLabsR, List.lookup, h2, h1]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · intro τ ho _ hne l hl
      have a1 := val_ne hne ⟨.Z, [6, 7], [2], 0, 0⟩ (by simp [inverseR])
      have a2 := val_ne hne ⟨.Z, [1], [9, 8], 1, 0⟩ (by simp [inverseR])
      have b1 := tZ_eq (vs := [τ 7, τ 2]) a1
      have b2 := tZ_eq (vs := [τ 9, τ 8]) a2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at b1 b2
      have e : ∀ x < 4, τ x = σ x := fun x hx => by
        rw [ho x (by simp; omega)]
        simp [Function.update_apply, show x ≠ 13 by omega, show x ≠ 12 by omega,
          show x ≠ 11 by omega, show x ≠ 10 by omega]
      have e1 := e 1 (by omega)
      have e2 := e 2 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> norm_num <;> omega
  have four : labDim (env s t inverseLabsR) 10 = s ∧ labDim (env s t inverseLabsR) 11 = s ∧
      labDim (env s t inverseLabsR) 12 = t ∧ labDim (env s t inverseLabsR) 13 = t := by
    simp [labDim, env, inverseLabsR, List.lookup]
  change sumOver (labDim (env s t inverseLabsR)) (10 :: 11 :: 12 :: 13 :: [6, 7, 8, 9]) _ σ = _
  have step := fun σ' l ls => sumOver.eq_2 (labDim (env s t inverseLabsR))
    (prodVal (env s t inverseLabsR) inverseR.nodes) σ' l ls
  rw [step]
  simp only [fun σ' => step σ' 11, fun σ' => step σ' 12, fun σ' => step σ' 13, four.1, four.2.1,
    four.2.2.1, four.2.2.2, rest]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [cube_sum ht h3 h1, cube_sum hs h2 h0]

/-- The engine's lemma `inverse_radix`, for every `s, t > 0`. -/
theorem inverse_radix (s t : ℕ) :
    (inverseL.bnd.map fun l => labDim (env s t inverseLabs) l) =
        (inverseR.bnd.map fun l => labDim (env s t inverseLabsR) l) ∧
      ∀ σ, InRange (env s t inverseLabs) inverseL.bnd σ →
        eval (env s t inverseLabs) inverseL σ = eval (env s t inverseLabsR) inverseR σ := by
  refine ⟨by simp [labDim, env, inverseL, inverseR, inverseLabs, inverseLabsR, List.lookup],
    fun σ hσ => ?_⟩
  have h0 : σ 0 < s := hσ 0 (by simp [inverseL])
  have h1 : σ 1 < t := hσ 1 (by simp [inverseL])
  have h2 : σ 2 < s := hσ 2 (by simp [inverseL])
  have h3 : σ 3 < t := hσ 3 (by simp [inverseL])
  have hs : 0 < s := by omega
  have ht : 0 < t := by omega
  rw [evalInverseL hs ht h0 h1 h2 h3, evalInverseR hs ht h0 h1 h2 h3]
  have e := fou_radix ht hs (σ 0) (σ 1) (σ 3) (σ 2)
  rw [mul_comm t s, fou_swap] at e
  rw [e, map_mul, map_mul, conj_ex, fou_swap s (σ 2), fou_swap t (σ 3)]
  ring

end RadixNet

end ArchytasZX
