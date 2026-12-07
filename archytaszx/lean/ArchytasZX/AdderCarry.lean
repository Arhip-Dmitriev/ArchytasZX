/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.AdderFam

/-!
# The two-register carry chain

`carrySum` with copy `k` reading the digit sum `a k + b k` of two registers and a carry of at most
one.

* `carrySum_closed2`: `carrySum` in closed form for digit values `x k ≤ 2 d - 2`, carry-in at most
  `1`.
* `carrySum_add`: the chain over `x k = a k + b k` is
  `[digVal a + digVal b + e_in = e_out d ^ n + digVal s]`.
-/

namespace ArchytasZX

open Finset

theorem digVal_add (d : ℕ) (a b : ℕ → ℕ) :
    ∀ n, digVal d (fun k => a k + b k) n = digVal d a n + digVal d b n
  | 0 => rfl
  | n + 1 => by
    simp only [digVal, digVal_add d a b n]
    ring

/-- `carrySum` in closed form for digit values below `2 d - 1` and a carry-in at most `1`. -/
theorem carrySum_closed2 (d C : ℕ) (hd : 0 < d) (hC : 2 ≤ C) (x x' : ℕ → ℕ)
    (hx : ∀ k, x k + 1 < 2 * d) (hx' : ∀ k, x' k < d) :
    ∀ n ein eout, ein ≤ 1 → carrySum d C x x' n ein eout =
      if digVal d x n + ein = eout * d ^ n + digVal d x' n then 1 else 0 := by
  intro n
  induction n with
  | zero => intro ein eout _; simp [carrySum, digVal]
  | succ n ih =>
    intro ein eout hein
    rw [carrySum, show digVal d x (n + 1) = d * digVal d x n + x n from rfl,
      show digVal d x' (n + 1) = d * digVal d x' n + x' n from rfl]
    have hP : eout * d ^ (n + 1) = d * (eout * d ^ n) := by ring
    rw [hP]
    have hxn := hx n
    have hxn' := hx' n
    by_cases hm : (x n + ein) % d = x' n
    · set c0 := (x n + ein) / d
      have hc0 : x n + ein = x' n + d * c0 := by rw [← hm]; exact digit_carry d _ _
      have hc01 : c0 ≤ 1 := by
        have : (x n + ein) / d < 2 := by rw [Nat.div_lt_iff_lt_mul hd]; omega
        omega
      have hcell : ∀ c, cell d (x n) ein (x' n) c = if c = c0 then 1 else 0 := by
        intro c
        unfold cell
        congr 1
        apply propext
        constructor
        · intro h
          exact Nat.eq_of_mul_eq_mul_left hd (by omega)
        · rintro rfl; exact hc0
      simp only [hcell, ite_mul, one_mul, zero_mul]
      have hcC : c0 ∈ range C := Finset.mem_range.2 (by omega)
      rw [Finset.sum_ite_eq' (range C) c0, ite_eq_left_iff.2 fun h => absurd hcC h,
        ih c0 eout hc01]
      congr 1
      apply propext
      constructor
      · intro h
        have h1 := congrArg (d * ·) h
        simp only [mul_add] at h1
        linarith
      · intro h
        have h1 : d * (digVal d x n + c0) = d * (eout * d ^ n + digVal d x' n) := by
          rw [mul_add, mul_add]; linarith
        exact Nat.eq_of_mul_eq_mul_left hd h1
    · have hcell : ∀ c, cell d (x n) ein (x' n) c = 0 := by
        intro c
        unfold cell
        refine ite_eq_right_iff.2 fun h => absurd ?_ hm
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxn']
      simp only [hcell, zero_mul, Finset.sum_const_zero]
      split_ifs with h
      · exfalso
        apply hm
        have h2 : (d * digVal d x n + (x n + ein)) % d =
            (d * (eout * d ^ n + digVal d x' n) + x' n) % d := by
          congr 1; rw [mul_add]; linarith
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hxn'] at h2
      · rfl

/-- The carry chain over the digit sums of two registers adds them. -/
theorem carrySum_add (d C : ℕ) (hd : 0 < d) (hC : 2 ≤ C) (a b s : ℕ → ℕ)
    (ha : ∀ k, a k < d) (hb : ∀ k, b k < d) (hs : ∀ k, s k < d) (n ein eout : ℕ)
    (hein : ein ≤ 1) :
    carrySum d C (fun k => a k + b k) s n ein eout =
      if digVal d a n + digVal d b n + ein = eout * d ^ n + digVal d s n then 1 else 0 := by
  rw [carrySum_closed2 d C hd hC _ s (fun k => by have := ha k; have := hb k; omega) hs n ein
    eout hein, digVal_add]

end ArchytasZX
