/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.IdxHubNum
import ArchytasZX.Cyclo
import ArchytasZX.BoundedWidth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalars beside one box

`hcos q g n = √q ^ (-n) * cos (2 π g n)` lies above `-1` and at most at `1` for `2 ≤ q`, every `n`
included. A principal root of a real number `≥ 0` times its conjugate is that number.
-/

namespace ArchytasZX

open Diagram HDiagram

/-- `√q ^ (-n) * cos (2 π g n)`. -/
noncomputable def hcos (q : ℕ) (g : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt q)⁻¹ ^ n * Real.cos (2 * Real.pi * (g * n))

theorem hcos_bound {q : ℕ} (hq : 2 ≤ q) (g : ℝ) (n : ℕ) : -1 < hcos q g n ∧ hcos q g n ≤ 1 := by
  unfold hcos
  rcases n with _ | n
  · norm_num
  · have h1 : (1 : ℝ) < Real.sqrt q := by
      rw [Real.lt_sqrt] <;> norm_num
      exact_mod_cast hq
    have h0 : 0 ≤ (Real.sqrt q)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt q)⁻¹ ^ (n + 1) < 1 := pow_lt_one₀ h0 (inv_lt_one_of_one_lt₀ h1) (Nat.succ_ne_zero n)
    have h3 := pow_nonneg h0 (n + 1)
    have h4 := Real.neg_one_le_cos (2 * Real.pi * (g * ((n + 1 : ℕ) : ℝ)))
    have h5 := Real.cos_le_one (2 * Real.pi * (g * ((n + 1 : ℕ) : ℝ)))
    constructor <;> nlinarith

theorem ex_add_neg (g : ℝ) : ex g + ex (-g) = 2 * (Real.cos (2 * Real.pi * g) : ℂ) := by
  unfold ex
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

theorem ex_mul_neg (g : ℝ) : ex g * ex (-g) = 1 := by
  rw [← ex_inv]
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

theorem rt_pow_inv {q : ℕ} (hq : 0 < q) (n : ℕ) : rt q ^ n * (rt q)⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ (rt_ne q hq), one_pow]

theorem ex_hcos {q : ℕ} (hq : 0 < q) (g : ℝ) (n : ℕ) :
    ex (g * n) + ex (-(g * n)) = 2 * rt q ^ n * (hcos q g n : ℂ) := by
  have h := rt_pow_inv hq n
  rw [ex_add_neg, hcos]
  push_cast
  rw [show ((Real.sqrt q : ℝ) : ℂ) = rt q from rfl]
  linear_combination (-2 * Complex.cos (2 * Real.pi * (g * n))) * h

/-- A principal root of a real number `≥ 0` times its conjugate. -/
theorem half_conj {X : ℂ} {x : ℝ} (hx : 0 ≤ x) (h : X = x) :
    X ^ ((1 : ℂ) / 2) * (starRingEnd ℂ) (X ^ ((1 : ℂ) / 2)) = x := by
  subst h
  have : (x : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    norm_num
  rw [this, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

namespace HDiagram

/-- The kinds and phase indices of the symbolic nodes. -/
def symK (sy : List ℕ) (X : HDiagram) : List (Bool × ℕ) :=
  (syms sy X.nodes.zipIdx).map fun q => (decide (q.1.kind = .ZW), q.1.ph)

/-- The entries of symbolic nodes by their kinds and phase indices. -/
theorem symR_by (E : Env) {sy : List ℕ} {X : HDiagram} {l : List (Bool × ℕ)} (h : symK sy X = l)
    (y : List ℕ) : symR E (syms sy X.nodes.zipIdx) y = ((l.zip y).map fun q =>
      if q.1.1 = true then E.coef q.1.2 q.2 else ex (E.phase q.1.2 q.2)).prod := by
  rw [← h, symK, symR, List.zip_map_left, List.map_map]
  simp [Function.comp_def, symV]

theorem conv_even {d : ℕ} (a k : ℕ) : conv d (a, 2 * k) = (d : ℂ) ^ a * ((d : ℂ)⁻¹) ^ k := by
  have : ((Real.sqrt d : ℝ) : ℂ)⁻¹ ^ 2 = (d : ℂ)⁻¹ := by
    rw [inv_pow]
    exact congrArg _ (rt_sq' d)
  rw [conv, pow_mul, this]

theorem conv_odd {d : ℕ} (hd : 0 < d) (a k : ℕ) :
    conv d (a, 2 * k + 1) = (d : ℂ) ^ a * ((d : ℂ)⁻¹) ^ (k + 1) * rt d := by
  have h := conv_even (d := d) a k
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ * rt d := by
    have := rt_sq d
    have hr := rt_ne d hd
    change (rt d)⁻¹ = _
    field_simp
    rw [sq, this]
  unfold conv at h ⊢
  simp only at h ⊢
  rw [pow_succ, ← mul_assoc, h, h2, pow_succ]
  ring

end HDiagram

end ArchytasZX
