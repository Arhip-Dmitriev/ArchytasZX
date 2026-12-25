/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck

/-!
# Equalities of scalars

`scal_any` closes the reading of a scalar: by `scal`, with roots of small squares and products, by the
values of the eighth roots (`scal_eighth`), or as a number and a phase (`scal_turn`).
-/

namespace ArchytasZX.Read

/-! ## Values -/

theorem Ex.val_pi (ρ : ℕ → ℂ) : (Ex.var 28777).val ρ = Real.pi := ite_eq_left rfl

theorem Ex.val_I (ρ : ℕ → ℂ) : (Ex.var 73).val ρ = Complex.I :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_sqrt (ρ : ℕ → ℂ) (a : Ex) :
    (Ex.call 1936814708 a).val ρ = a.val ρ ^ (1 / 2 : ℂ) := ite_eq_left rfl

theorem Ex.val_exp (ρ : ℕ → ℂ) (a : Ex) : (Ex.call 6649968 a).val ρ = Complex.exp (a.val ρ) :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_num (ρ : ℕ → ℂ) (n : ℕ) : (Ex.num n).val ρ = n := rfl
theorem Ex.val_neg (ρ : ℕ → ℂ) (a : Ex) : (Ex.neg a).val ρ = -a.val ρ := rfl
theorem Ex.val_add (ρ : ℕ → ℂ) (a b : Ex) : (Ex.add a b).val ρ = a.val ρ + b.val ρ := rfl
theorem Ex.val_sub (ρ : ℕ → ℂ) (a b : Ex) : (Ex.sub a b).val ρ = a.val ρ - b.val ρ := rfl
theorem Ex.val_mul (ρ : ℕ → ℂ) (a b : Ex) : (Ex.mul a b).val ρ = a.val ρ * b.val ρ := rfl
theorem Ex.val_div (ρ : ℕ → ℂ) (a b : Ex) : (Ex.div a b).val ρ = a.val ρ / b.val ρ := rfl
theorem Ex.val_pow (ρ : ℕ → ℂ) (a b : Ex) : (Ex.pow a b).val ρ = a.val ρ ^ b.val ρ := rfl

/-! ## A number and a phase -/

theorem turn_pow (x : ℂ) : (-1 : ℂ) ^ x = 1 * Complex.exp (Real.pi * Complex.I * x) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, one_mul]

theorem turn_exp (x : ℂ) : Complex.exp x = 1 * Complex.exp x := (one_mul _).symm

theorem turn_om (d : ℕ) : om d = 1 * Complex.exp (2 * Real.pi * Complex.I / d) := (one_mul _).symm

theorem turn_num (z : ℂ) : z = z * Complex.exp 0 := by simp

theorem turn_neg {z c a : ℂ} (h : z = c * Complex.exp a) : -z = -c * Complex.exp a := by
  rw [h, neg_mul]

theorem turn_mul {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b) :
    z * w = c * e * Complex.exp (a + b) := by rw [hz, hw, Complex.exp_add]; ring

theorem turn_div {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b) :
    z / w = c / e * Complex.exp (a - b) := by
  rw [hz, hw, Complex.exp_sub, mul_div_mul_comm]

theorem turn_npow {z c a : ℂ} (h : z = c * Complex.exp a) (n : ℕ) :
    z ^ n = c ^ n * Complex.exp (n * a) := by rw [h, mul_pow, Complex.exp_nat_mul]

theorem turn_conj {z c a : ℂ} (h : z = c * Complex.exp a) :
    (starRingEnd ℂ) z = (starRingEnd ℂ) c * Complex.exp ((starRingEnd ℂ) a) := by
  rw [h, map_mul, Complex.exp_conj]

/-- Two phases `m` half turns apart. -/
theorem eq_of_turn {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b)
    (H : ∃ m : ℤ, a = b + m * (Real.pi * Complex.I) ∧ totL [] [] * (c * (-1) ^ m) = e) :
    z = w := by
  obtain ⟨m, h, hc⟩ := H
  rw [hz, hw, h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← hc]
  simp only [totL, List.map, List.prod_nil, mul_one, one_mul]
  ring

/-- Closes an equality of phases. -/
macro "same_turn" : tactic => `(tactic| (
  try simp only [map_mul, map_div₀, map_neg, map_zero, map_add, map_sub, map_natCast, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring1))

/-- Closes the reading of a scalar with a phase. -/
macro "scal_turn" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    Nat.cast_one]
  apply eq_of_turn
  iterate 2
    on_goal 1 =>
      repeat' first
        | exact turn_pow _
        | exact turn_exp _
        | exact turn_om _
        | apply turn_neg
        | apply turn_mul
        | apply turn_div
        | apply turn_npow
        | apply turn_conj
        | exact turn_num _
  first
    | (refine ⟨0, ?_, ?_⟩
       · same_turn
       · simp only [zpow_zero, mul_one]
         scal
         done)
    | (refine ⟨1, ?_, ?_⟩
       · same_turn
       · simp only [zpow_one]
         scal
         done)
    | (refine ⟨-1, ?_, ?_⟩
       · same_turn
       · simp only [zpow_neg, zpow_one, inv_neg, inv_one]
         scal
         done)
    | (refine ⟨2, ?_, ?_⟩
       · same_turn
       · simp only [Even.neg_one_zpow (by decide : Even (2 : ℤ)), mul_one]
         scal
         done)
    | (refine ⟨-2, ?_, ?_⟩
       · same_turn
       · simp only [Even.neg_one_zpow (by decide : Even (-2 : ℤ)), mul_one]
         scal
         done)
    | (refine ⟨3, ?_, ?_⟩
       · same_turn
       · simp only [Odd.neg_one_zpow (by decide : Odd (3 : ℤ))]
         scal
         done)
    | (refine ⟨-3, ?_, ?_⟩
       · same_turn
       · simp only [Odd.neg_one_zpow (by decide : Odd (-3 : ℤ))]
         scal
         done)
    | (refine ⟨4, ?_, ?_⟩
       · same_turn
       · simp only [Even.neg_one_zpow (by decide : Even (4 : ℤ)), mul_one]
         scal
         done)
    | (refine ⟨-4, ?_, ?_⟩
       · same_turn
       · simp only [Even.neg_one_zpow (by decide : Even (-4 : ℤ)), mul_one]
         scal
         done)))

/-- Roots of the small squares. -/
theorem rt_square : rt 4 = 2 ∧ rt 9 = 3 ∧ rt 16 = 4 ∧ rt 25 = 5 ∧ rt 36 = 6 ∧ rt 49 = 7 ∧ rt 64 = 8 ∧
    rt 81 = 9 ∧ rt 100 = 10 := by
  have h (x k : ℕ) (e : x = k ^ 2 * 1) : rt x = k := by rw [rt_split x k 1 e, rt_one, mul_one]
  exact ⟨h 4 2 rfl, h 9 3 rfl, h 16 4 rfl, h 25 5 rfl, h 36 6 rfl, h 49 7 rfl, h 64 8 rfl, h 81 9 rfl,
    h 100 10 rfl⟩

/-- Roots of products of two small primes. -/
theorem rt_products : rt 6 = rt 2 * rt 3 ∧ rt 10 = rt 2 * rt 5 ∧ rt 14 = rt 2 * rt 7 ∧
    rt 15 = rt 3 * rt 5 := ⟨rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl⟩

/-! ## Eighth roots by their values -/

theorem exp_5 : Complex.exp ((Real.pi : ℂ) * Complex.I * (5 / 4)) =
    -(rt 2 / 2) - rt 2 / 2 * Complex.I := by rw [exp_pi 8 5 _ (by norm_num), om_8_5]

theorem exp_7 : Complex.exp ((Real.pi : ℂ) * Complex.I * (7 / 4)) =
    rt 2 / 2 - rt 2 / 2 * Complex.I := by rw [exp_pi 8 7 _ (by norm_num), om_8_7]

theorem exp_turn {a b : ℂ} (h : a + 2 = b) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * a) = Complex.exp ((Real.pi : ℂ) * Complex.I * b) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by rw [← h]; push_cast; ring⟩

theorem exp_m5 : Complex.exp ((Real.pi : ℂ) * Complex.I * (-5 / 4)) =
    -(rt 2 / 2) + rt 2 / 2 * Complex.I := by rw [exp_turn (b := 3 / 4) (by norm_num), exp_q3a]

theorem exp_m7 : Complex.exp ((Real.pi : ℂ) * Complex.I * (-7 / 4)) =
    rt 2 / 2 + rt 2 / 2 * Complex.I := by rw [exp_turn (b := 1 / 4) (by norm_num), exp_q1a]

/-- Closes the reading of a scalar with eighth roots of one in sums. -/
macro "scal_eighth" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    turn_pow, Nat.cast_one, Nat.cast_ofNat, half_lit1]
  ring_nf
  try simp only [exp_q1a, exp_q3a, exp_5, exp_7, exp_m1a, exp_m3a, exp_m5, exp_m7]
  roots))

/-- Closes the reading of a scalar. -/
macro "scal_any" : tactic => `(tactic| (
  first
    | (scal; done)
    | (scal
       all_goals try norm_num [rt_one, rt_square, rt_products]
       all_goals try ring1
       done)
    | (scal_eighth; done)
    | (scal_turn; done)))

end ArchytasZX.Read
