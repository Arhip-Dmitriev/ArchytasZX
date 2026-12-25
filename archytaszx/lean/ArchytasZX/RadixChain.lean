/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.AdderFam

/-!
# A chain of radix steps is the Fourier matrix

`fou_radix`: the entry of `fou (s t)` at `y = q s + r`, `x = a t + b` is `fou s r a`, the turn
`r b / (s t)` and `fou t q b`. `fourier_radix_net`: the same as an equation of networks, a Fourier
box between a binder and a splitter.

`Step A`: the entries `A r n y x` over the radices `r 0, …, r (n - 1)` are `1` at `n = 0` and at
`n + 1` one layer `fou (r 0) (y 0) (x 0)` with the turn of `y 0` against the later inputs, times
`A` over the later radices. `Step.eq_fou`: every such family is the Fourier matrix of size
`∏ r j` between the values `hiVal` (input 0 most significant) and `loVal` (output 0 least
significant).
-/

namespace ArchytasZX

open Complex Finset

theorem ex_nat (k : ℕ) : ex (k : ℝ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add, ih]

theorem om_pow (d k : ℕ) : om d ^ k = ex ((k : ℝ) / d) := by
  unfold om ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem fou_ex (d j k : ℕ) : fou d j k = ex ((j * k : ℕ) / d) / (Real.sqrt d : ℂ) := by
  rw [fou, om_pow]

theorem fou_one : fou 1 0 0 = 1 := by simp [fou]

/-- One radix step of the Fourier matrix. -/
theorem fou_radix {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (q r a b : ℕ) :
    fou (s * t) (q * s + r) (a * t + b) =
      fou s r a * ex ((r * b : ℕ) / ((s * t : ℕ) : ℝ)) * fou t q b := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have ht' : (t : ℝ) ≠ 0 := by positivity
  rw [fou_ex, fou_ex, fou_ex]
  have h : (((q * s + r) * (a * t + b) : ℕ) : ℝ) / ((s * t : ℕ) : ℝ) =
      ((q * a : ℕ) : ℝ) + ((r * a : ℕ) : ℝ) / s + ((r * b : ℕ) : ℝ) / ((s * t : ℕ) : ℝ) +
        ((q * b : ℕ) : ℝ) / t := by
    push_cast; field_simp; ring
  rw [h, ex_add, ex_add, ex_add, ex_nat, one_mul]
  have hq : ((Real.sqrt ((s * t : ℕ) : ℝ) : ℝ) : ℂ) = (Real.sqrt s : ℂ) * (Real.sqrt t : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg s)]; push_cast; rfl
  rw [hq, div_mul_eq_mul_div, div_mul_div_comm]

/-! ## Radix values -/

/-- The product of the first `n` radices. -/
def cprod (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => r 0 * cprod (fun j => r (j + 1)) n

/-- The value of `n` digits, digit `0` most significant. -/
def hiVal (r x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => x 0 * cprod (fun j => r (j + 1)) n + hiVal (fun j => r (j + 1)) (fun j => x (j + 1)) n

/-- The value of `n` digits, digit `0` least significant. -/
def loVal (r y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loVal (fun j => r (j + 1)) (fun j => y (j + 1)) n * r 0 + y 0

theorem rprod_pos {r : ℕ → ℕ} (hr : ∀ j, 0 < r j) : ∀ n, 0 < cprod r n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (hr 0) (rprod_pos (fun j => hr (j + 1)) n)

/-- `A r n y x` is a chain of `n` radix steps: `1` at `n = 0`, one layer and the rest at `n + 1`. -/
structure Step (A : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℂ) : Prop where
  zero : ∀ r y x, A r 0 y x = 1
  succ : ∀ r n y x, (∀ j, 0 < r j) → A r (n + 1) y x =
    fou (r 0) (y 0) (x 0) *
      ex ((y 0 * hiVal (fun j => r (j + 1)) (fun j => x (j + 1)) n : ℕ) / (cprod r (n + 1) : ℝ)) *
      A (fun j => r (j + 1)) n (fun j => y (j + 1)) (fun j => x (j + 1))

/-- A chain of radix steps is the Fourier matrix of the product of its radices. -/
theorem Step.eq_fou {A : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℂ} (h : Step A) :
    ∀ n (r y x : ℕ → ℕ), (∀ j, 0 < r j) →
      A r n y x = fou (cprod r n) (loVal r y n) (hiVal r x n)
  | 0, r, y, x, _ => by rw [h.zero]; exact fou_one.symm
  | n + 1, r, y, x, hr => by
    rw [h.succ r n y x hr, Step.eq_fou h n _ _ _ fun j => hr (j + 1)]
    exact (fou_radix (hr 0) (rprod_pos (fun j => hr (j + 1)) n) _ _ _ _).symm

/-! ## One radix `d` -/

theorem rprod_const (d : ℕ) : ∀ n, cprod (fun _ => d) n = d ^ n
  | 0 => rfl
  | n + 1 => by rw [cprod, rprod_const d n, pow_succ, mul_comm]

theorem loVal_sum (d : ℕ) : ∀ n (y : ℕ → ℕ),
    loVal (fun _ => d) y n = ∑ j ∈ range n, y j * d ^ j
  | 0, _ => rfl
  | n + 1, y => by
    rw [loVal, loVal_sum d n, sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, pow_succ, mul_assoc]

theorem hiVal_sum (d : ℕ) : ∀ n (x : ℕ → ℕ),
    hiVal (fun _ => d) x n = ∑ j ∈ range n, x j * d ^ (n - 1 - j)
  | 0, _ => rfl
  | n + 1, x => by
    rw [hiVal, hiVal_sum d n, rprod_const, sum_range_succ', add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by congr 2; omega

/-- The QFT circuit's entry: `F` on every digit and the turn `y j x k / d ^ (k - j + 1)` for
`j < k`. -/
noncomputable def qftProd (d n : ℕ) (y x : ℕ → ℕ) : ℂ :=
  (∏ j ∈ range n, fou d (y j) (x j)) *
    ∏ j ∈ range n, ∏ k ∈ range (n - 1 - j), ex ((y j * x (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))

theorem qft_turns {d : ℕ} (hd : 0 < d) (n y : ℕ) (x : ℕ → ℕ) :
    ∏ k ∈ range n, ex ((y * x (1 + k) : ℕ) / (d : ℝ) ^ (k + 2)) =
      ex ((y * hiVal (fun _ => d) (fun j => x (j + 1)) n : ℕ) / ((d ^ (n + 1) : ℕ) : ℝ)) := by
  rw [← ex_sum]
  congr 1
  rw [hiVal_sum, Finset.mul_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have e : n + 1 = (n - 1 - k) + (k + 2) := by omega
  rw [e, Nat.add_comm 1 k]
  push_cast
  rw [pow_add (d : ℝ) (n - 1 - k) (k + 2)]
  field_simp

theorem qftProd_succ {d : ℕ} (hd : 0 < d) (n : ℕ) (y x : ℕ → ℕ) :
    qftProd d (n + 1) y x = fou d (y 0) (x 0) *
      ex ((y 0 * hiVal (fun _ => d) (fun j => x (j + 1)) n : ℕ) / ((d ^ (n + 1) : ℕ) : ℝ)) *
      qftProd d n (fun j => y (j + 1)) (fun j => x (j + 1)) := by
  unfold qftProd
  rw [prod_range_succ', prod_range_succ', ← qft_turns hd]
  have h1 : ∏ j ∈ range n, ∏ k ∈ range (n + 1 - 1 - (j + 1)),
        ex ((y (j + 1) * x (j + 1 + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2)) =
      ∏ j ∈ range n, ∏ k ∈ range (n - 1 - j),
        ex ((y (j + 1) * x (j + 1 + k + 1) : ℕ) / (d : ℝ) ^ (k + 2)) :=
    prod_congr rfl fun j _ => by
      rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
      exact prod_congr rfl fun k _ => by rw [show j + 1 + 1 + k = j + 1 + k + 1 by omega]
  rw [h1]
  simp only [zero_add, show n + 1 - 1 - 0 = n by omega]
  ring

/-- The QFT circuit's entry is the Fourier matrix's. -/
theorem qftProd_eq {d : ℕ} (hd : 0 < d) : ∀ n (y x : ℕ → ℕ),
    qftProd d n y x = fou (d ^ n) (loVal (fun _ => d) y n) (hiVal (fun _ => d) x n)
  | 0, y, x => by simp [qftProd, loVal, hiVal, fou]
  | n + 1, y, x => by
    rw [qftProd_succ hd, qftProd_eq hd n, loVal, hiVal, rprod_const, pow_succ', fou_radix hd (by positivity)]

end ArchytasZX
