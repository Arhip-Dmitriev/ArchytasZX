/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamOneBox
import ArchytasZX.CopyPin

/-!
# Sums over digit words

`sum_word_prod`: a sum over words of a product over digits is the product of the sums. `sum_word_low`:
a sum over words of a function of their value is the sum over the values, digit `0` least
significant (`sum_word_dig`: most significant). `cube_word`: three Fourier
boxes on every digit are the conjugate Fourier box on it. `turn_flip`: the Fourier box, a phase
`s k / D` and the conjugate Fourier box are an X spider with the phase `- s k / D`.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

theorem ext_fin {n : ℕ} (z : Fin n → ℕ) (j : Fin n) : ext z j = z j := by simp [ext]

theorem sum_word_prod (d n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ z ∈ Word d n, ∏ j ∈ Finset.range n, f j (ext z j) =
      ∏ j ∈ Finset.range n, ∑ k ∈ Finset.range d, f j k := by
  rw [Finset.prod_range fun j => ∑ k ∈ Finset.range d, f j k, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_range fun j => f j (ext z j)]
  exact Finset.prod_congr rfl fun j _ => by rw [ext_fin]

theorem Word_zero (a b : ℕ) : Word a 0 = Word b 0 := by
  ext z; simp [Word, Fintype.mem_piFinset]

theorem lowVal_inj {d : ℕ} {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, x j < d) → (∀ j < n, y j < d) →
    lowVal d x n = lowVal d y n → ∀ j < n, x j = y j
  | 0, _, _, _ => by simp
  | n + 1, hx, hy, h => by
    have lx := lowVal_lt fun j (hj : j < n) => hx j (by omega)
    have ly := lowVal_lt fun j (hj : j < n) => hy j (by omega)
    simp only [lowVal] at h
    have h1 : x n = y n := by
      have e1 : (x n * d ^ n + lowVal d x n) / d ^ n = x n := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lx, add_zero]
      have e2 : (y n * d ^ n + lowVal d y n) / d ^ n = y n := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ly, add_zero]
      rw [← e1, h, e2]
    rw [h1] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact lowVal_inj (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)) (by omega) j hj
    · exact h1

theorem digVal_inj {d : ℕ} {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, x j < d) → (∀ j < n, y j < d) →
    digVal d x n = digVal d y n → ∀ j < n, x j = y j
  | 0, _, _, _ => by simp
  | n + 1, hx, hy, h => by
    have h1 := hx n (by omega)
    have h2 := hy n (by omega)
    simp only [digVal] at h
    have e1 : (d * digVal d x n + x n) % d = x n := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have e2 : (d * digVal d y n + y n) % d = y n := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    have h3 : x n = y n := by rw [← e1, h, e2]
    have h4 : digVal d x n = digVal d y n := by
      rw [h3] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact digVal_inj (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)) h4 j hj
    · exact h3

theorem sum_word_low (d n : ℕ) (g : ℕ → ℂ) :
    ∑ z ∈ Word d n, g (lowVal d (ext z) n) = ∑ k ∈ Finset.range (d ^ n), g k := by
  have hinj : Set.InjOn (fun z : Fin n → ℕ => lowVal d (ext z) n) (Word d n) := fun z hz w hw h => by
    funext j
    have := lowVal_inj (fun j hj => ext_lt hz hj) (fun j hj => ext_lt hw hj) h j j.2
    rwa [ext_fin, ext_fin] at this
  have himg : (Word d n).image (fun z => lowVal d (ext z) n) = Finset.range (d ^ n) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (lowVal_lt fun j hj => ext_lt hz hj)
    · rw [Finset.card_image_of_injOn hinj]
      simp [Word, Fintype.card_piFinset]
  rw [← himg, Finset.sum_image hinj]

theorem sum_word_dig (d n : ℕ) (g : ℕ → ℂ) :
    ∑ z ∈ Word d n, g (digVal d (ext z) n) = ∑ k ∈ Finset.range (d ^ n), g k := by
  have hinj : Set.InjOn (fun z : Fin n → ℕ => digVal d (ext z) n) (Word d n) := fun z hz w hw h => by
    funext j
    have := digVal_inj (fun j hj => ext_lt hz hj) (fun j hj => ext_lt hw hj) h j j.2
    rwa [ext_fin, ext_fin] at this
  have himg : (Word d n).image (fun z => digVal d (ext z) n) = Finset.range (d ^ n) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (digVal_lt' fun j hj => ext_lt hz hj)
    · rw [Finset.card_image_of_injOn hinj]
      simp [Word, Fintype.card_piFinset]
  rw [← himg, Finset.sum_image hinj]

theorem fou_symm (d a b : ℕ) : fou d a b = fou d b a := by simp [fou, Nat.mul_comm]

/-- `F³` on every digit. -/
theorem cube_word {d : ℕ} (hd : 0 < d) (n : ℕ) (y z : ℕ → ℕ) :
    ∑ a ∈ Word d n, ∑ b ∈ Word d n, (∏ j ∈ Finset.range n, fou d (ext a j) (z j)) *
      (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) * ∏ j ∈ Finset.range n, fou d (y j) (ext b j) =
      ∏ j ∈ Finset.range n, (starRingEnd ℂ) (fou d (z j) (y j)) := by
  have h1 : ∀ a ∈ Word d n, ∑ b ∈ Word d n, (∏ j ∈ Finset.range n, fou d (ext a j) (z j)) *
      (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) * ∏ j ∈ Finset.range n, fou d (y j) (ext b j) =
      ∏ j ∈ Finset.range n, ∑ k ∈ Finset.range d,
        fou d (ext a j) (z j) * fou d k (ext a j) * fou d (y j) k := fun a _ => by
    rw [← sum_word_prod d n fun j k => fou d (ext a j) (z j) * fou d k (ext a j) * fou d (y j) k]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl h1, sum_word_prod d n fun j l => ∑ k ∈ Finset.range d,
    fou d l (z j) * fou d k l * fou d (y j) k]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fou_symm d (z j) (y j), ← fou_three d (y j) (z j) hd, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The entry of `F`, the phase `s k / D` and `conj F` in a row is an X spider's. -/
theorem turn_flip {D : ℕ} (hD : 0 < D) (s : ℤ) (o i : ℕ) :
    ∑ k ∈ Finset.range D, fou D k i * ex (s * k / D) * (starRingEnd ℂ) (fou D k o) =
      tX D (fun k => -(s * k / D)) [o] [i] := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hf : ∀ a k, k < D → fou D a ((D - k) % D) = (starRingEnd ℂ) (fou D a k) := fun a k hk => by
    have hr : (starRingEnd ℂ) (Real.sqrt D : ℂ) = Real.sqrt D := Complex.conj_ofReal _
    rw [fou_ex, fou_ex, map_div₀, conj_ex, hr]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      refine ex_congr_int ⟨a, ?_⟩
      push_cast [Nat.cast_sub hk.le]
      field_simp
      ring
  have he : ∀ k < D, ex (-(s * ((D - k) % D : ℕ) / D)) = ex (s * k / D) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      refine ex_congr_int ⟨-s, ?_⟩
      push_cast [Nat.cast_sub hk.le]
      field_simp
      ring
  have hinv : ∀ k < D, (D - (D - k) % D) % D = k := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · rw [Nat.mod_eq_of_lt (show D - k < D by omega), show D - (D - k) = k by omega,
        Nat.mod_eq_of_lt hk]
  unfold tX
  refine Finset.sum_nbij' (fun k => (D - k) % D) (fun k => (D - k) % D)
    (fun k _ => Finset.mem_range.2 (Nat.mod_lt _ hD)) (fun k _ => Finset.mem_range.2 (Nat.mod_lt _ hD))
    (fun k hk => hinv k (Finset.mem_range.1 hk)) (fun k hk => hinv k (Finset.mem_range.1 hk))
    fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hf o k hk, hf i k hk, he k hk, Complex.conj_conj, fou_symm D k i, fou_symm D k o]
  ring

end FamDiagram

end ArchytasZX
