/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RefuteMod

/-!
# Sums over solved labels

`sumR_solve` sums out a list of labels at once: where the summand is nonzero each of them equals
an expression in the other labels, so the sum over them is the summand at those values.
-/

namespace ArchytasZX

open Finset

section solve

variable {R : Type*} [CommRing R] (D : ℕ → ℕ)

theorem sumR_zero (ls : List ℕ) (f : (ℕ → ℕ) → R) (σ : ℕ → ℕ)
    (h : ∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ = 0) : sumR D ls f σ = 0 := by
  rw [sumR_congr D ls f (fun _ => 0) σ h]
  clear h
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih => simp only [sumR]; exact Finset.sum_eq_zero fun j _ => ih _

/-- A sum whose summand vanishes away from the assignment `a` is the summand at `a`. -/
theorem sumR_single (ls : List ℕ) (hn : ls.Nodup) (f : (ℕ → ℕ) → R) (a σ : ℕ → ℕ)
    (ha : ∀ x ∉ ls, a x = σ x) (hb : ∀ x ∈ ls, a x < D x)
    (h : ∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ ≠ 0 → ∀ x ∈ ls, τ x = a x) :
    sumR D ls f σ = f a := by
  induction ls generalizing σ with
  | nil =>
    have : σ = a := by funext x; exact (ha x (by simp)).symm
    simp only [sumR, this]
  | cons l ls ih =>
    obtain ⟨hl, hn'⟩ := List.nodup_cons.1 hn
    simp only [sumR]
    rw [Finset.sum_eq_single (a l)]
    · apply ih hn'
      · intro x hx
        by_cases hxl : x = l
        · subst hxl; simp
        · rw [Function.update_of_ne hxl]
          exact ha x (by simp [hxl, hx])
      · exact fun x hx => hb x (List.mem_cons_of_mem _ hx)
      · intro τ hτ hr hf x hx
        refine h τ (fun y hy => ?_) (fun y hy => ?_) hf x (List.mem_cons_of_mem _ hx)
        · rw [List.mem_cons, not_or] at hy
          rw [hτ y hy.2, Function.update_of_ne hy.1]
        · rcases List.mem_cons.1 hy with rfl | hy
          · rw [hτ y hl, Function.update_self]; exact hb y List.mem_cons_self
          · exact hr y hy
    · intro j hj hne
      apply sumR_zero
      intro τ hτ hr
      by_contra hf
      have e := h τ (fun y hy => ?_) (fun y hy => ?_) hf l List.mem_cons_self
      · rw [hτ l hl, Function.update_self] at e
        exact hne e
      · rw [List.mem_cons, not_or] at hy
        rw [hτ y hy.2, Function.update_of_ne hy.1]
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [hτ y hl, Function.update_self]; exact Finset.mem_range.1 hj
        · exact hr y hy
    · intro hm
      exact absurd (Finset.mem_range.2 (hb l List.mem_cons_self)) hm

/-- `τ` with each label `x` of `L` read as `v x τ`. -/
def solveAt (L : List ℕ) (v : ℕ → (ℕ → ℕ) → ℕ) (τ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ L then v x τ else τ x

/-- The sum over `R` as the sum over `R'` with the labels `L` read as the values `v`, which read
no label of `L`, when `f` nonzero gives each label of `L` its value. -/
theorem sumR_solve (R₀ R₁ L : List ℕ) (f : (ℕ → ℕ) → R) (v : ℕ → (ℕ → ℕ) → ℕ) (σ : ℕ → ℕ)
    (hR : R₀.Perm (R₁ ++ L)) (hL : L.Nodup)
    (hv : ∀ l ∈ L, ∀ τ, (∀ x ∉ R₁, τ x = σ x) → (∀ x ∈ R₁, τ x < D x) → v l τ < D l)
    (hi : ∀ l ∈ L, ∀ τ τ', (∀ x ∉ L, τ x = τ' x) → v l τ = v l τ')
    (hf : ∀ τ, (∀ x ∉ R₀, τ x = σ x) → (∀ x ∈ R₀, τ x < D x) → f τ ≠ 0 →
      ∀ l ∈ L, τ l = v l τ) :
    sumR D R₀ f σ = sumR D R₁ (fun τ => f (solveAt L v τ)) σ := by
  rw [sumR_perm D hR, sumR_append]
  apply sumR_congr
  intro τ hτ hr
  apply sumR_single D L hL
  · intro x hx; simp [solveAt, hx]
  · intro x hx; simpa [solveAt, hx] using hv x hx τ hτ hr
  · intro τ' hτ' hr' hf' x hx
    have hm : ∀ y, y ∈ R₀ ↔ y ∈ R₁ ∨ y ∈ L := fun y => by rw [hR.mem_iff, List.mem_append]
    have e := hf τ' (fun y hy => ?_) (fun y hy => ?_) hf' x hx
    · rw [e, hi x hx τ' τ hτ']; simp [solveAt, hx]
    · rw [hm, not_or] at hy
      rw [hτ' y hy.2, hτ y hy.1]
    · by_cases hyL : y ∈ L
      · exact hr' y hyL
      · rw [hτ' y hyL]
        exact hr y (((hm y).1 hy).resolve_right hyL)

end solve

end ArchytasZX
