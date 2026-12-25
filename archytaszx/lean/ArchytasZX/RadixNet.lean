/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RadixChain
import ArchytasZX.AdderFamFca

/-!
# The radix step as an equation of networks

`fourier_radix`: the engine's library lemma of the same name, both sides as networks, for every
`s, t > 0`. Dimension indices: `0` is `s`, `1` is `t`, `2` is `s t`.
-/

namespace ArchytasZX

namespace RadixNet

open Finset

/-- Dimensions `s`, `t`, `s t` at the labels `labs`, zero phases. -/
def env (s t : ℕ) (labs : List (ℕ × ℕ)) : Env :=
  { dimv := fun i => if i = 0 then s else if i = 1 then t else s * t,
    phase := fun _ _ => 0, labs := labs }

/-- A sum with every nonzero term at `v` on the summed labels, `v` the boundary elsewhere. -/
theorem sum_at (D : ℕ → ℕ) (f : (ℕ → ℕ) → ℂ) (ls : List ℕ) (v σ : ℕ → ℕ) (hn : ls.Nodup)
    (hv : ∀ l ∈ ls, v l < D l) (ho : ∀ x ∉ ls, v x = σ x)
    (h : ∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ ≠ 0 → ∀ l ∈ ls, τ l = v l) :
    sumOver D ls f σ = f v := by
  exact Fca.sumOver_single D ls hn f σ v ho hv h

theorem tB_ne {s t k a b : ℕ} (h : tB s t k a b ≠ 0) : k = a * t + b := by
  unfold tB at h; split_ifs at h with h'
  · exact h'.2.2
  · exact absurd rfl h

theorem tB_at {s t a b : ℕ} (ha : a < s) (hb : b < t) : tB s t (a * t + b) a b = 1 := by
  simp [tB, ha, hb]

theorem bind_lt {s t a b : ℕ} (ha : a < s) (hb : b < t) : a * t + b < s * t := by
  calc a * t + b < a * t + t := by omega
    _ = (a + 1) * t := by ring
    _ ≤ s * t := Nat.mul_le_mul_right t ha

theorem tZ_ne {D : ℕ} {φ : ℕ → ℝ} {vs : List ℕ} (h : tZ D φ vs ≠ 0) :
    ∃ k < D, ∀ v ∈ vs, v = k := by
  unfold tZ at h
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, Finset.mem_range.1 hk, ?_⟩
  by_contra hc
  rw [if_neg hc] at hk'
  exact hk' rfl

theorem tZ_at {D k : ℕ} (hk : k < D) {φ : ℕ → ℝ} (hφ : ∀ k, φ k = 0) {vs : List ℕ} (hne : vs ≠ [])
    (hv : ∀ v ∈ vs, v = k) : tZ D φ vs = 1 := by
  obtain ⟨v, hv0⟩ := List.exists_mem_of_ne_nil vs hne
  unfold tZ
  rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun h' => hj ((h' v hv0).symm.trans (hv v hv0)))
    (fun h' => absurd (Finset.mem_range.2 hk) h'), if_pos hv, hφ, ex_zero]

/-- `B(s, t)`, `F` over `s t`, `S(t, s)`: slots `0` the `s` output, `1` the `t` output, `2` the `s`
input, `3` the `t` input. -/
def fourierL : Net :=
  ⟨[⟨.B, [4], [2, 3], 0, 1⟩, ⟨.F, [5], [4], 2, 0⟩, ⟨.S, [1, 0], [5], 1, 0⟩], [4, 5], [0, 1, 2, 3]⟩

/-- `F` on the `s` input read into the pair phase `x y / (s t)` against the `t` input, `F` on it. -/
def fourierR : Net :=
  ⟨[⟨.F, [6], [2], 0, 0⟩, ⟨.Z, [0, 7], [6], 0, 0⟩, ⟨.ZP 0 1 1, [8], [7], 2, 0⟩,
    ⟨.Z, [9], [3, 8], 1, 0⟩, ⟨.F, [1], [9], 1, 0⟩], [6, 7, 8, 9], [0, 1, 2, 3]⟩

/-- The label dimensions of `fourierL` and `fourierR`. -/
def fourierLabs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 0), (3, 1), (4, 2), (5, 2), (6, 0), (7, 0), (8, 1), (9, 1)]

/-- The engine's lemma `fourier_radix`, for every `s, t > 0`. -/
theorem fourier_radix (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    Equal (env s t fourierLabs) 1 fourierL 1 fourierR := by
  refine ⟨List.Perm.refl _, fun σ hσ => ?_⟩
  have h0 : σ 0 < s := hσ 0 (by simp [fourierL])
  have h1 : σ 1 < t := hσ 1 (by simp [fourierL])
  have h2 : σ 2 < s := hσ 2 (by simp [fourierL])
  have h3 : σ 3 < t := hσ 3 (by simp [fourierL])
  simp only [one_mul]
  have eL : eval (env s t fourierLabs) fourierL σ =
      fou (s * t) (σ 1 * s + σ 0) (σ 2 * t + σ 3) := by
    unfold eval
    rw [sum_at _ _ _ (fun x => if x = 4 then σ 2 * t + σ 3 else if x = 5 then σ 1 * s + σ 0 else σ x)]
    · simp [fourierL, prodVal, val, env, tB_at h2 h3, tB_at h1 h0]
    · decide
    · intro l hl
      simp only [fourierL, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa [labDim, env, fourierLabs, List.lookup] using bind_lt h2 h3
      · simpa [labDim, env, fourierLabs, List.lookup, mul_comm s t] using bind_lt h1 h0
    · intro x hx
      simp only [fourierL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2]
    · intro τ ho _ hne l hl
      simp only [fourierL, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ite_true, one_ne_zero, ite_false] at hne
      have e1 := tB_ne (left_ne_zero_of_mul hne)
      have e2 := tB_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
      rw [ho 2 (by decide), ho 3 (by decide)] at e1
      rw [ho 1 (by decide), ho 0 (by decide)] at e2
      simp only [fourierL, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa using e1
      · simpa using e2
  have eR : eval (env s t fourierLabs) fourierR σ =
      fou s (σ 0) (σ 2) * ex ((σ 0 * σ 3 : ℕ) / ((s * t : ℕ) : ℝ)) * fou t (σ 1) (σ 3) := by
    unfold eval
    rw [sum_at _ _ _ (fun x => if x = 6 ∨ x = 7 then σ 0 else if x = 8 ∨ x = 9 then σ 3 else σ x)]
    · simp only [fourierR, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ite_true, one_ne_zero, ite_false, List.cons_append, List.nil_append]
      norm_num
      rw [tZ_at h0 (fun _ => rfl) (by simp) (by simp), tZ_at h3 (fun _ => rfl) (by simp) (by simp)]
      simp only [tP, one_mul]
      rw [show ((1 : ℤ) : ℝ) * ((σ 3 : ℕ) : ℝ) * ((σ 0 : ℕ) : ℝ) = (σ 0 : ℝ) * (σ 3 : ℝ) by push_cast; ring]
      push_cast
      ring
    · decide
    · intro l hl
      simp only [fourierR, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp [labDim, env, fourierLabs, List.lookup, h0, h3]
    · intro x hx
      simp only [fourierR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2]
    · intro τ ho _ hne l hl
      simp only [fourierR, prodVal, val, env, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, ite_true, one_ne_zero, ite_false, List.cons_append,
        List.nil_append] at hne
      obtain ⟨k, -, hk⟩ := tZ_ne (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
      obtain ⟨m, -, hm⟩ := tZ_ne (left_ne_zero_of_mul (right_ne_zero_of_mul
        (right_ne_zero_of_mul (right_ne_zero_of_mul hne))))
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk hm
      have e0 := ho 0 (by decide)
      have e3 := ho 3 (by decide)
      simp only [fourierR, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> norm_num <;> omega
  rw [eL, eR, fou_radix hs ht]

end RadixNet

end ArchytasZX
