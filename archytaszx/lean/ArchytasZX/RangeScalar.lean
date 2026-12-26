import ArchytasZX.RangeFam

/-!
Products of the scalars of the copies of a general box.
-/

namespace ArchytasZX.GFam

open Finset

/-- The product of `c` over the finitely many labels in `P`. -/
noncomputable def rate (P : Lab → Prop) (fin : {p | P p}.Finite) (c : Lab → ℂ) : ℂ :=
  ∏ p ∈ fin.toFinset, c p

/-- A product of two scalars per copy is the product of the two products. -/
theorem rate_mul {P : Lab → Prop} {fin : {p | P p}.Finite} {c a b : Lab → ℂ}
    (h : ∀ p, P p → c p = a p * b p) : rate P fin c = rate P fin a * rate P fin b := by
  unfold rate
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => h p (fin.mem_toFinset.1 hp)

/-- The labels `(0, [v], [])` with `v < n`. -/
theorem labels_below {P : Lab → Prop} {fin : {p | P p}.Finite} {n : ℕ}
    (hP : ∀ p, P p ↔ ∃ v, p = (0, [v], []) ∧ v < n) :
    fin.toFinset = (range n).image fun v => ((0, [v], []) : Lab) := by
  classical
  ext p
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hP p, Finset.mem_image]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v, Finset.mem_range.2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, rfl, Finset.mem_range.1 hv⟩

/-- Two products over `v < n` agree when the scalar at `v` is the other one at `n - 1 - v`. -/
theorem rate_flip {P : Lab → Prop} {fin : {p | P p}.Finite} {c a : Lab → ℂ} {n : ℕ}
    (hP : ∀ p, P p ↔ ∃ v, p = (0, [v], []) ∧ v < n)
    (h : ∀ v w, v + w + 1 = n → c (0, [v], []) = a (0, [w], [])) :
    rate P fin c = rate P fin a := by
  classical
  unfold rate
  rw [labels_below hP, Finset.prod_image fun x _ y _ h => by simpa using h,
    Finset.prod_image fun x _ y _ h => by simpa using h,
    ← Finset.prod_range_reflect fun v => a (0, [v], [])]
  refine Finset.prod_congr rfl fun v hv => h v _ ?_
  have := Finset.mem_range.1 hv
  omega

/-- One scalar at the `n` labels `(0, [v], [])` with `v < n` gives its `n`-th power. -/
theorem rate_pow {P : Lab → Prop} {fin : {p | P p}.Finite} {c : Lab → ℂ} {s : ℂ} {n : ℕ}
    (hP : ∀ p, P p ↔ ∃ v, p = (0, [v], []) ∧ v < n) (h : ∀ v, c (0, [v], []) = s) :
    rate P fin c = s ^ n := by
  classical
  unfold rate
  rw [labels_below hP, Finset.prod_image fun x _ y _ h => by simpa using h, Finset.prod_congr rfl fun v _ => h v,
    Finset.prod_const, Finset.card_range]

end ArchytasZX.GFam
