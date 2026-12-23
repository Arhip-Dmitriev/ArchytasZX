/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumDigits

/-!
# The value table of a phase polynomial by one transform

`polyTab ds P` lists the values of `P` at every assignment of the digits `ds`, one variable at a
time: the values with it at `0`, and those plus the values of its cofactor. `tableOK_of_tab`:
`tableOK` holds when that table and the stated one agree modulo `M`.
-/

namespace ArchytasZX
namespace PSem

/-- Whether `x` occurs in the list. -/
def hasN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => bif x.beq y then true else hasN x l

theorem hasN_iff (x : ℕ) : ∀ l : List ℕ, hasN x l = true ↔ x ∈ l
  | [] => by simp [hasN]
  | y :: l => by
    have ih := hasN_iff x l
    cases h : x.beq y with
    | true => simp [hasN, Nat.eq_of_beq_eq_true h]
    | false => simp [hasN, h, ih, Nat.ne_of_beq_eq_false h]

/-- The list without `x`. -/
def dropN (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: l => bif x.beq y then dropN x l else y :: dropN x l

theorem dropN_eq (x : ℕ) : ∀ l : List ℕ, dropN x l = l.filter (· != x)
  | [] => rfl
  | y :: l => by
    cases h : x.beq y with
    | true => simp [dropN, dropN_eq x l, (Nat.eq_of_beq_eq_true h).symm]
    | false => simp [dropN, h, dropN_eq x l, Ne.symm (Nat.ne_of_beq_eq_false h)]

/-- The terms without `x`. -/
def restP (x : ℕ) : Poly → Poly
  | [] => []
  | t :: P => bif hasN x t.1 then restP x P else t :: restP x P

/-- The terms with `x`, divided by it. -/
def cofP (x : ℕ) : Poly → Poly
  | [] => []
  | t :: P => bif hasN x t.1 then (dropN x t.1, t.2) :: cofP x P else cofP x P

/-- The sum of the coefficients. -/
def sumP : Poly → ℕ
  | [] => 0
  | t :: P => t.2 + sumP P

/-- `0, b₀, 0, b₁, …`. -/
def weave0 : List ℕ → List ℕ
  | [] => []
  | b :: bs => 0 :: b :: weave0 bs

/-- `a₀, a₀ + b₀, a₁, a₁ + b₁, …`, a missing entry `0`. -/
def weave : List ℕ → List ℕ → List ℕ
  | [], bs => weave0 bs
  | a :: as, bs => a :: (a + bs.headD 0) :: weave as bs.tail

/-- The values of `P` at every assignment of `ds`, the first digit the lowest; a missing entry
`0`. -/
def polyTab : List ℕ → Poly → List ℕ
  | _, [] => []
  | [], t :: P => [sumP (t :: P)]
  | x :: ds, t :: P => weave (polyTab ds (restP x (t :: P))) (polyTab ds (cofP x (t :: P)))

/-- Whether every entry is `0` modulo `M`. -/
def tabZ (M : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => (b % M).beq 0 && tabZ M bs

/-- Whether two tables agree modulo `M`, a missing entry `0`. -/
def tabEq (M : ℕ) : List ℕ → List ℕ → Bool
  | [], bs => tabZ M bs
  | a :: as, bs => (a % M).beq (bs.headD 0 % M) && tabEq M as bs.tail

theorem weave0_get : ∀ (bs : List ℕ) (w : ℕ),
    (weave0 bs).getD (2 * w) 0 = 0 ∧ (weave0 bs).getD (2 * w + 1) 0 = bs.getD w 0
  | [], w => by simp [weave0]
  | b :: bs, 0 => by simp [weave0]
  | b :: bs, w + 1 => by
    have := weave0_get bs w
    simpa [weave0, Nat.mul_add] using this

theorem weave_get : ∀ (as bs : List ℕ) (w : ℕ),
    (weave as bs).getD (2 * w) 0 = as.getD w 0 ∧
      (weave as bs).getD (2 * w + 1) 0 = as.getD w 0 + bs.getD w 0
  | [], bs, w => by simpa [weave] using weave0_get bs w
  | a :: as, bs, 0 => by cases bs <;> simp [weave]
  | a :: as, bs, w + 1 => by
    have := weave_get as bs.tail w
    cases bs <;> simpa [weave, Nat.mul_add] using this

theorem tabZ_get (M : ℕ) : ∀ bs : List ℕ, tabZ M bs = true → ∀ v, bs.getD v 0 % M = 0
  | [], _, v => by simp
  | b :: bs, h, v => by
    simp only [tabZ, Bool.and_eq_true] at h
    cases v with
    | zero => simpa using Nat.eq_of_beq_eq_true h.1
    | succ v => simpa using tabZ_get M bs h.2 v

theorem tabEq_get (M : ℕ) : ∀ (as bs : List ℕ), tabEq M as bs = true →
    ∀ v, as.getD v 0 % M = bs.getD v 0 % M
  | [], bs, h, v => by
    rw [tabZ_get M bs (by simpa [tabEq] using h) v]
    simp
  | a :: as, bs, h, v => by
    simp only [tabEq, Bool.and_eq_true] at h
    cases v with
    | zero => cases bs <;> simpa using Nat.eq_of_beq_eq_true h.1
    | succ v => cases bs <;> simpa using tabEq_get M as _ h.2 v

theorem pn_rest_cof (σ : ℕ → ZMod 2) (x : ℕ) : ∀ P : Poly,
    pn σ P = pn σ (restP x P) + zq (σ x) * pn σ (cofP x P)
  | [] => by simp [restP, cofP, pn]
  | t :: P => by
    have ih := pn_rest_cof σ x P
    cases h : hasN x t.1 with
    | true =>
      have hm := mz_update_in σ x (σ x) t.1 ((hasN_iff x t.1).1 h)
      rw [Function.update_eq_self] at hm
      simp only [restP, cofP, h, Bool.cond_true]
      rw [pn_cons, pn_cons, ih, hm, zq_mul, dropN_eq]
      ring
    | false =>
      simp only [restP, cofP, h, Bool.cond_false]
      rw [pn_cons, pn_cons, ih]
      ring

theorem mem_restP {x : ℕ} {t : Mono × ℕ} : ∀ {P : Poly}, t ∈ restP x P → t ∈ P ∧ x ∉ t.1
  | [], h => by simp [restP] at h
  | u :: P, h => by
    cases hu : hasN x u.1 with
    | true =>
      simp only [restP, hu, Bool.cond_true] at h
      exact ⟨List.mem_cons_of_mem _ (mem_restP h).1, (mem_restP h).2⟩
    | false =>
      simp only [restP, hu, Bool.cond_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨List.mem_cons_self, fun e => by rw [(hasN_iff x _).2 e] at hu; cases hu⟩
      · exact ⟨List.mem_cons_of_mem _ (mem_restP h).1, (mem_restP h).2⟩

theorem mem_cofP {x : ℕ} {t : Mono × ℕ} : ∀ {P : Poly}, t ∈ cofP x P →
    x ∉ t.1 ∧ ∃ u ∈ P, ∀ y ∈ t.1, y ∈ u.1
  | [], h => by simp [cofP] at h
  | u :: P, h => by
    cases hu : hasN x u.1 with
    | true =>
      simp only [cofP, hu, Bool.cond_true, List.mem_cons] at h
      rcases h with rfl | h
      · rw [dropN_eq]
        exact ⟨by simp, u, List.mem_cons_self, fun y hy => (List.mem_filter.1 hy).1⟩
      · obtain ⟨h1, v, hv, h2⟩ := mem_cofP h
        exact ⟨h1, v, List.mem_cons_of_mem _ hv, h2⟩
    | false =>
      simp only [cofP, hu, Bool.cond_false] at h
      obtain ⟨h1, v, hv, h2⟩ := mem_cofP h
      exact ⟨h1, v, List.mem_cons_of_mem _ hv, h2⟩

theorem pn_const (σ : ℕ → ZMod 2) : ∀ P : Poly, (∀ t ∈ P, t.1 = []) → pn σ P = (sumP P : ℕ)
  | [], _ => by simp [pn, sumP]
  | t :: P, h => by
    have h1 : zq (mz σ []) = 1 := by simp [mz]; decide
    rw [pn_cons, pn_const σ P fun u hu => h u (List.mem_cons_of_mem _ hu),
      h t List.mem_cons_self, h1]
    simp [sumP]

theorem polyTab_get : ∀ (ds : List ℕ) (P : Poly) (v : ℕ) (τ : ℕ → ZMod 2), ds.Nodup →
    (∀ t ∈ P, ∀ y ∈ t.1, y ∈ ds) → v < 2 ^ ds.length →
    pn (setBits ds v τ) P = ((polyTab ds P).getD v 0 : ℕ)
  | ds, [], v, τ, _, _, _ => by cases ds <;> simp [polyTab, pn]
  | [], t :: P, v, τ, _, hP, hv => by
    have hv0 : v = 0 := by simpa using hv
    subst hv0
    rw [polyTab, pn_const _ _ fun u hu => List.eq_nil_iff_forall_not_mem.2 fun y hy => by
      simpa using hP u hu y hy]
    simp
  | x :: ds, t :: P, v, τ, hnd, hP, hv => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have hw : v / 2 < 2 ^ ds.length := by
      rw [List.length_cons, pow_succ] at hv
      omega
    have h0 := polyTab_get ds (restP x (t :: P)) (v / 2)
      (Function.update τ x ((v % 2 : ℕ) : ZMod 2)) hnd' (fun u hu y hy => by
        obtain ⟨hu', hxu⟩ := mem_restP hu
        rcases List.mem_cons.1 (hP u hu' y hy) with rfl | h
        · exact absurd hy hxu
        · exact h) hw
    have h1 := polyTab_get ds (cofP x (t :: P)) (v / 2)
      (Function.update τ x ((v % 2 : ℕ) : ZMod 2)) hnd' (fun u hu y hy => by
        obtain ⟨hxu, w, hw', hy'⟩ := mem_cofP hu
        rcases List.mem_cons.1 (hP w hw' y (hy' y hy)) with rfl | h
        · exact absurd hy hxu
        · exact h) hw
    have hsx : setBits ds (v / 2) (Function.update τ x ((v % 2 : ℕ) : ZMod 2)) x =
        ((v % 2 : ℕ) : ZMod 2) := by rw [setBits_not x ds _ _ hx, Function.update_self]
    obtain ⟨g0, g1⟩ := weave_get (polyTab ds (restP x (t :: P))) (polyTab ds (cofP x (t :: P)))
      (v / 2)
    simp only [setBits, polyTab]
    rw [pn_rest_cof _ x, h0, h1, hsx]
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · have ev : v = 2 * (v / 2) := by omega
      rw [e]
      conv_rhs => rw [ev, g0]
      simp [zq]
    · have ev : v = 2 * (v / 2) + 1 := by omega
      rw [e]
      conv_rhs => rw [ev, g1]
      simp [zq]

theorem tableOK_of_tab (M : ℕ) (ds : List ℕ) (P : Poly) (ts : List ℕ) (hnd : ds.Nodup)
    (hP : P.all (fun t => t.1.all fun y => hasN y ds) = true)
    (h : tabEq M (polyTab ds P) ts = true) : tableOK M ds P ts = true := by
  refine List.all_eq_true.2 fun v hv => decide_eq_true ?_
  rw [polyTab_get ds P v _ hnd (fun t ht y hy => (hasN_iff y ds).1
    (List.all_eq_true.1 (List.all_eq_true.1 hP t ht) y hy)) (List.mem_range.1 hv)]
  have := tabEq_get M _ _ h v
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (by exact_mod_cast this)

end PSem
end ArchytasZX
