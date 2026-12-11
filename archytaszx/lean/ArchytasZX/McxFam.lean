/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Weights

/-!
# The literal multi-controlled X family

`mcxNet k b ci co ti to`: the benchmark's literal `MCX` on `k` controls, internal labels
`b … b + 2k + 3`. `mcx_den`: its entry is `[co = ci] [to = ti ⊕ Π ci]`.
-/

namespace ArchytasZX

namespace McxFam

open Finset

/-! ## Bit arithmetic -/

/-- The bits `x 0 … x (j + 1)` packed, `x 0` most significant. -/
def pk (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * x 0 + x 1
  | j + 1 => 2 * pk x j + x (j + 2)

theorem pk_lt (x : ℕ → ℕ) (hx : ∀ i, x i < 2) : ∀ j, pk x j < 2 ^ (j + 2)
  | 0 => by have := hx 0; have := hx 1; simp only [pk]; omega
  | j + 1 => by
    have := pk_lt x hx j; have := hx (j + 2)
    simp only [pk, pow_succ] at *; omega

theorem pk_bit (x : ℕ → ℕ) (hx : ∀ i, x i < 2) :
    ∀ m i, i ≤ m + 1 → pk x m / 2 ^ (m + 1 - i) % 2 = x i
  | 0, i, hi => by
    have := hx 0; have := hx 1
    interval_cases i <;> simp only [pk] <;> omega
  | m + 1, i, hi => by
    have := hx (m + 2)
    by_cases h : i = m + 2
    · subst h; simp only [pk, Nat.sub_self, pow_zero, Nat.div_one]; omega
    · have e : m + 1 + 1 - i = (m + 1 - i) + 1 := by omega
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * pk x m + x (m + 2)) / 2 = pk x m := by omega
      simp only [pk]; rw [this]; exact pk_bit x hx m i (by omega)

theorem pk_ones (x : ℕ → ℕ) (hx : ∀ i, x i < 2) :
    ∀ m, pk x m = 2 ^ (m + 2) - 1 ↔ ∀ i ≤ m + 1, x i = 1
  | 0 => by
    have := hx 0; have := hx 1
    constructor
    · intro h i hi; simp only [pk] at h; interval_cases i <;> omega
    · intro h; have := h 0 (by omega); have := h 1 (by omega); simp only [pk]; omega
  | m + 1 => by
    have ih := pk_ones x hx m
    have hl := pk_lt x hx m
    have := hx (m + 2)
    have hp : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
    simp only [pk, hp]
    constructor
    · intro h i hi
      have h1 : pk x m = 2 ^ (m + 2) - 1 := by omega
      rcases Nat.lt_or_ge i (m + 2) with hi' | hi'
      · exact ih.1 h1 i (by omega)
      · obtain rfl : i = m + 2 := by omega
        omega
    · intro h
      have h1 := ih.2 fun i hi => h i (by omega)
      have h2 := h (m + 2) (by omega)
      have : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
      omega

/-! ## Chains -/

theorem bchain (k : ℕ) (x p : ℕ → ℕ) (hx : ∀ i, x i < 2) :
    (∀ j < k, (if j = 0 then x 0 else p (j - 1)) < 2 ^ (j + 1) ∧ x (j + 1) < 2 ∧
      p j = (if j = 0 then x 0 else p (j - 1)) * 2 + x (j + 1)) ↔ ∀ j < k, p j = pk x j := by
  constructor
  · intro h j
    induction j with
    | zero => intro hj; have := (h 0 hj).2.2; simp only [if_true, zero_add] at this; simp only [pk]; omega
    | succ j ih =>
      intro hj
      have := (h (j + 1) hj).2.2
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
      rw [this, ih (by omega)]; simp only [pk]; ring
  · intro h j hj
    refine ⟨?_, hx _, ?_⟩
    · split_ifs with h0
      · have := hx 0; subst h0; omega
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; rw [h i (by omega)]; exact pk_lt x hx i
    · rw [h j hj]
      split_ifs with h0
      · subst h0; simp only [pk]; ring
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; rw [h i (by omega)]; simp only [pk]; ring

theorem div_two_pow_succ (Z m : ℕ) : Z / 2 ^ m / 2 = Z / 2 ^ (m + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

theorem schain (k Z lo : ℕ) (hk : 2 ≤ k) (hZ : Z < 2 ^ (k + 1)) (hv cv : ℕ → ℕ) :
    (∀ j < k, (if j = 0 then cv 0 else hv j) < 2 ^ (j + 1) ∧
      (if j + 1 = k then lo else cv (j + 1)) < 2 ∧
      (if j + 1 = k then Z else hv (j + 1)) =
        (if j = 0 then cv 0 else hv j) * 2 + (if j + 1 = k then lo else cv (j + 1))) ↔
    (∀ j, 1 ≤ j → j < k → hv j = Z / 2 ^ (k - j)) ∧ lo = Z % 2 ∧
      ∀ i < k, cv i = Z / 2 ^ (k - i) % 2 := by
  have hq : Z / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hZ; omega
  constructor
  · intro h
    have hw : ∀ m < k, (if k - 1 - m + 1 = k then Z else hv (k - 1 - m + 1)) = Z / 2 ^ m := by
      intro m
      induction m with
      | zero => intro _; rw [if_pos (by omega)]; simp
      | succ m ih =>
        intro hm
        have e := (h (k - 1 - m) (by omega)).2.2
        have hl := (h (k - 1 - m) (by omega)).2.1
        rw [ih (by omega), if_neg (show k - 1 - m ≠ 0 by omega)] at e
        rw [show k - 1 - (m + 1) + 1 = k - 1 - m by omega, if_neg (by omega), ← div_two_pow_succ]
        omega
    have hw' : ∀ j < k, (if j + 1 = k then Z else hv (j + 1)) = Z / 2 ^ (k - 1 - j) := by
      intro j hj
      have := hw (k - 1 - j) (by omega)
      rwa [show k - 1 - (k - 1 - j) + 1 = j + 1 by omega] at this
    have hhl : ∀ j < k, (if j = 0 then cv 0 else hv j) = Z / 2 ^ (k - j) ∧
        (if j + 1 = k then lo else cv (j + 1)) = Z / 2 ^ (k - 1 - j) % 2 := by
      intro j hj
      have e := (h j hj).2.2
      have hl := (h j hj).2.1
      rw [hw' j hj] at e
      have e3 : k - j = k - 1 - j + 1 := by omega
      rw [e3, ← div_two_pow_succ]; omega
    refine ⟨fun j h1 hj => ?_, ?_, fun i hi => ?_⟩
    · have := (hhl j hj).1; rwa [if_neg (by omega)] at this
    · have := (hhl (k - 1) (by omega)).2
      rwa [if_pos (by omega), show k - 1 - (k - 1) = 0 by omega, pow_zero, Nat.div_one] at this
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have := (hhl 0 (by omega)).1
        rw [if_pos rfl] at this; rw [this, Nat.sub_zero, Nat.mod_eq_of_lt hq]
      · have := (hhl (i - 1) (by omega)).2
        rwa [if_neg (by omega), show i - 1 + 1 = i by omega,
          show k - 1 - (i - 1) = k - i by omega] at this
  · rintro ⟨h1, h2, h3⟩ j hj
    have hw : (if j + 1 = k then Z else hv (j + 1)) = Z / 2 ^ (k - 1 - j) := by
      split_ifs with e
      · rw [show k - 1 - j = 0 by omega]; simp
      · rw [h1 (j + 1) (by omega) (by omega)]; congr 2; omega
    have hh : (if j = 0 then cv 0 else hv j) = Z / 2 ^ (k - j) := by
      split_ifs with e
      · subst e; rw [h3 0 (by omega), Nat.sub_zero, Nat.mod_eq_of_lt hq]
      · exact h1 j (by omega) hj
    have hl : (if j + 1 = k then lo else cv (j + 1)) = Z / 2 ^ (k - 1 - j) % 2 := by
      split_ifs with e
      · rw [h2, show k - 1 - j = 0 by omega]; simp
      · rw [h3 (j + 1) (by omega), show k - (j + 1) = k - 1 - j by omega]
    rw [hw, hh, hl]
    have e3 : k - j = k - 1 - j + 1 := by omega
    refine ⟨?_, Nat.mod_lt _ (by omega), ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show j + 1 + (k - j) = k + 1 by omega]
      exact hZ
    · rw [e3, ← div_two_pow_succ]; omega

/-! ## The net -/

/-- The hi output label of splitter `j`. -/
def hiL (k b j : ℕ) : ℕ := if j + 1 = k then b + k + 2 else b + 2 * k + 2 - j

/-- Binder `j`. -/
def bNode (k b : ℕ) (ci : ℕ → ℕ) (j : ℕ) : Node :=
  ⟨.B, [b + 1 + j], [if j = 0 then ci 0 else b + j, if j + 1 < k then ci (j + 1) else b], j, 0⟩

/-- Splitter `j`. -/
def sNode (k b : ℕ) (co : ℕ → ℕ) (j : ℕ) : Node :=
  ⟨.S, [if j = 0 then co 0 else hiL k b j, if j + 1 = k then b + k + 3 else co (j + 1)],
    [if j + 1 = k then b + k + 1 else hiL k b (j + 1)], j, 0⟩

/-- A Fourier box. -/
def fNode (o i : ℕ) : Node := ⟨.F, [o], [i], 0, 0⟩

/-- The nodes of the literal MCX. -/
def mcxNodes (k b : ℕ) (ci co : ℕ → ℕ) (ti tt : ℕ) : List Node :=
  [fNode b ti] ++ (List.range k).map (bNode k b ci) ++ [⟨.Z, [b + k + 1], [b + k], k, 3⟩] ++
    (List.range k).reverse.map (sNode k b co) ++
    [fNode (b + 2 * k + 2) (b + k + 3), fNode (b + 2 * k + 3) (b + 2 * k + 2),
      fNode tt (b + 2 * k + 3)]

/-- The literal MCX on `k` controls. -/
def mcxNet (k b : ℕ) (ci co : ℕ → ℕ) (ti tt : ℕ) : Net :=
  ⟨mcxNodes k b ci co ti tt, List.range' b (2 * k + 4),
    (List.range k).map co ++ [tt] ++ (List.range k).map ci ++ [ti]⟩

/-- The bits read by the binder chain: the controls, then the Fourier output. -/
def xs (k b : ℕ) (ci : ℕ → ℕ) (τ : ℕ → ℕ) (i : ℕ) : ℕ := if i < k then τ (ci i) else τ b

/-- The entry away from the pinned labels. -/
noncomputable def G (E : Env) (k b : ℕ) (ci co : ℕ → ℕ) (ti tt : ℕ) (τ : ℕ → ℕ) : ℂ :=
  (if ∀ i < k, τ (co i) = τ (ci i) then 1 else 0) * ex (E.phase 3 (pk (xs k b ci τ) (k - 1))) *
    fou 2 (τ b) (τ ti) * fou 2 (τ (b + 2 * k + 2)) (τ b) *
    fou 2 (τ (b + 2 * k + 3)) (τ (b + 2 * k + 2)) * fou 2 (τ tt) (τ (b + 2 * k + 3))

/-- The pinned labels at their values. -/
def PC (k b : ℕ) (ci : ℕ → ℕ) (τ : ℕ → ℕ) : Prop :=
  (∀ j < k, τ (b + 1 + j) = pk (xs k b ci τ) j) ∧ τ (b + k + 1) = pk (xs k b ci τ) (k - 1) ∧
    (∀ j, 1 ≤ j → j < k → τ (hiL k b j) = pk (xs k b ci τ) (k - 1) / 2 ^ (k - j)) ∧
    τ (b + k + 3) = pk (xs k b ci τ) (k - 1) % 2

theorem prod_range_list {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ k, ((List.range k).map f).prod = ∏ j ∈ range k, f j
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_list f k,
      Finset.prod_range_succ]; simp

theorem tZ_two (d : ℕ) (φ : ℕ → ℝ) (u v : ℕ) :
    tZ d φ [u, v] = if u = v ∧ u < d then ex (φ u) else 0 := by
  unfold tZ
  have : ∀ m ∈ range d, (if ∀ w ∈ [u, v], w = m then ex (φ m) else 0) =
      if u = m then (if u = v then ex (φ u) else 0) else 0 := by
    intro m _
    by_cases h : u = m
    · subst h; by_cases h' : u = v <;> simp [h', eq_comm]
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  by_cases h1 : u < d <;> by_cases h2 : u = v <;> simp [h1, h2]

open Classical in
theorem prod_eq (E : Env) {k b : ℕ} (ci co : ℕ → ℕ) (ti tt : ℕ) (hk : 2 ≤ k)
    (hE : ∀ j ≤ k, E.dimv j = 2 ^ (j + 1)) (τ : ℕ → ℕ) (hx : ∀ i, xs k b ci τ i < 2) :
    prodVal E (mcxNodes k b ci co ti tt) τ =
      if PC k b ci τ then G E k b ci co ti tt τ else 0 := by
  set x := xs k b ci τ with hxd
  set Z := pk x (k - 1) with hZd
  have h0 : E.dimv 0 = 2 := by simpa using hE 0 (by omega)
  have hBv : ∀ j ∈ range k, val E τ (bNode k b ci j) =
      if (if j = 0 then x 0 else τ (b + 1 + (j - 1))) < 2 ^ (j + 1) ∧ x (j + 1) < 2 ∧
        τ (b + 1 + j) = (if j = 0 then x 0 else τ (b + 1 + (j - 1))) * 2 + x (j + 1)
      then 1 else 0 := by
    intro j hj
    have hj := mem_range.1 hj
    have e1 : τ (if j = 0 then ci 0 else b + j) = if j = 0 then x 0 else τ (b + 1 + (j - 1)) := by
      split_ifs with h
      · simp [hxd, xs, show 0 < k by omega]
      · congr 1; omega
    have e2 : τ (if j + 1 < k then ci (j + 1) else b) = x (j + 1) := by
      simp only [hxd, xs]; split_ifs <;> rfl
    simp only [bNode, val, List.map_cons, List.map_nil, hE j (by omega), h0, tB, e1, e2]
  have hSv : ∀ j ∈ range k, val E τ (sNode k b co j) =
      if (if j = 0 then τ (co 0) else τ (hiL k b j)) < 2 ^ (j + 1) ∧
        (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1))) < 2 ∧
        (if j + 1 = k then τ (b + k + 1) else τ (hiL k b (j + 1))) =
          (if j = 0 then τ (co 0) else τ (hiL k b j)) * 2 +
            (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1)))
      then 1 else 0 := by
    intro j hj
    have hj := mem_range.1 hj
    simp only [sNode, val, List.map_cons, List.map_nil, hE j (by omega), h0, tB, apply_ite τ]
  have hP : prodVal E (mcxNodes k b ci co ti tt) τ =
      fou 2 (τ b) (τ ti) * (if ∀ j ∈ range k, ((if j = 0 then x 0 else τ (b + 1 + (j - 1))) <
          2 ^ (j + 1) ∧ x (j + 1) < 2 ∧
          τ (b + 1 + j) = (if j = 0 then x 0 else τ (b + 1 + (j - 1))) * 2 + x (j + 1))
        then 1 else 0) *
      (if τ (b + k + 1) = τ (b + k) ∧ τ (b + k + 1) < 2 ^ (k + 1) then
        ex (E.phase 3 (τ (b + k + 1))) else 0) *
      (if ∀ j ∈ range k, ((if j = 0 then τ (co 0) else τ (hiL k b j)) < 2 ^ (j + 1) ∧
        (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1))) < 2 ∧
        (if j + 1 = k then τ (b + k + 1) else τ (hiL k b (j + 1))) =
          (if j = 0 then τ (co 0) else τ (hiL k b j)) * 2 +
            (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1))))
        then 1 else 0) *
      (fou 2 (τ (b + 2 * k + 2)) (τ (b + k + 3)) *
        (fou 2 (τ (b + 2 * k + 3)) (τ (b + 2 * k + 2)) * fou 2 (τ tt) (τ (b + 2 * k + 3)))) := by
    unfold prodVal mcxNodes
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_reverse, List.prod_reverse, List.map_map, prod_range_list,
      Function.comp_apply]
    rw [Finset.prod_congr rfl hBv, Finset.prod_congr rfl hSv, Finset.prod_boole, Finset.prod_boole]
    simp only [fNode, val, h0, tZ_two, hE k le_rfl, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [hP]
  have hB : (∀ j ∈ range k, ((if j = 0 then x 0 else τ (b + 1 + (j - 1))) <
          2 ^ (j + 1) ∧ x (j + 1) < 2 ∧
          τ (b + 1 + j) = (if j = 0 then x 0 else τ (b + 1 + (j - 1))) * 2 + x (j + 1))) ↔
      ∀ j ∈ range k, τ (b + 1 + j) = pk x j := by
    simp only [Finset.mem_range]; exact bchain k x (fun j => τ (b + 1 + j)) hx
  have hlt := pk_lt x hx (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega] at hlt
  have hbit : ∀ i ≤ k, Z / 2 ^ (k - i) % 2 = x i := by
    intro i hi
    have := pk_bit x hx (k - 1) i (by omega)
    rwa [show k - 1 + 1 - i = k - i by omega] at this
  have ebk : b + k = b + 1 + (k - 1) := by omega
  by_cases hPC : PC k b ci τ
  · obtain ⟨p1, p2, p3, p4⟩ := id hPC
    have hBB := hB.2 (fun j hj => p1 j (mem_range.1 hj))
    have hZC : τ (b + k + 1) = τ (b + k) ∧ τ (b + k + 1) < 2 ^ (k + 1) :=
      ⟨by rw [p2, ebk, p1 _ (by omega)], by rw [p2]; exact hlt⟩
    have hS := schain k (τ (b + k + 1)) (τ (b + k + 3)) hk hZC.2 (fun j => τ (hiL k b j))
      (fun i => τ (co i))
    have hSC : (∀ j ∈ range k, ((if j = 0 then τ (co 0) else τ (hiL k b j)) < 2 ^ (j + 1) ∧
        (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1))) < 2 ∧
        (if j + 1 = k then τ (b + k + 1) else τ (hiL k b (j + 1))) =
          (if j = 0 then τ (co 0) else τ (hiL k b j)) * 2 +
            (if j + 1 = k then τ (b + k + 3) else τ (co (j + 1))))) ↔
        ∀ i < k, τ (co i) = τ (ci i) := by
      simp only [Finset.mem_range]; rw [hS, p2]
      constructor
      · rintro ⟨-, -, h⟩ i hi
        rw [h i hi, hbit i (by omega)]; simp [hxd, xs, hi]
      · intro h
        refine ⟨fun j h1 hj => p3 j h1 hj, p4, fun i hi => ?_⟩
        rw [h i hi, hbit i (by omega)]; simp [hxd, xs, hi]
    have hlo : τ (b + k + 3) = τ b := by
      rw [p4]; have := hbit k le_rfl; simp only [Nat.sub_self, pow_zero, Nat.div_one] at this
      rw [this]; simp [hxd, xs]
    rw [if_pos hBB, if_pos hZC, if_pos hPC]
    simp only [G]
    by_cases hC : ∀ i < k, τ (co i) = τ (ci i)
    · rw [if_pos (hSC.2 hC), if_pos hC, p2, hlo]; ring
    · rw [if_neg (mt hSC.1 hC), if_neg hC]; ring
  · rw [if_neg hPC]
    by_cases hBB : ∀ j ∈ range k, ((if j = 0 then x 0 else τ (b + 1 + (j - 1))) <
          2 ^ (j + 1) ∧ x (j + 1) < 2 ∧
          τ (b + 1 + j) = (if j = 0 then x 0 else τ (b + 1 + (j - 1))) * 2 + x (j + 1))
    · have p1 := hB.1 hBB
      by_cases hZC : τ (b + k + 1) = τ (b + k) ∧ τ (b + k + 1) < 2 ^ (k + 1)
      · have p2 : τ (b + k + 1) = Z := by rw [hZC.1, ebk, p1 _ (mem_range.2 (by omega))]
        have hS := schain k (τ (b + k + 1)) (τ (b + k + 3)) hk hZC.2 (fun j => τ (hiL k b j))
          (fun i => τ (co i))
        rw [if_pos hBB, if_pos hZC]
        rw [if_neg]; · ring
        intro h
        obtain ⟨q1, q2, -⟩ := hS.1 (fun j hj => h j (mem_range.2 hj))
        rw [p2] at q1 q2
        exact hPC ⟨fun j hj => p1 j (mem_range.2 hj), p2, q1, q2⟩
      · rw [if_neg hZC]; ring
    · rw [if_neg hBB]; ring

/-! ## The entry -/

/-- The pinned labels. -/
def P (k b : ℕ) : List ℕ := List.range' (b + 1) (2 * k + 1)

/-- The value of the pinned label `l`. -/
def V (k b : ℕ) (x : ℕ → ℕ) (l : ℕ) : ℕ :=
  if l ≤ b + k then pk x (l - b - 1)
  else if l = b + k + 1 then pk x (k - 1)
  else if l = b + k + 2 then pk x (k - 1) / 2
  else if l = b + k + 3 then pk x (k - 1) % 2
  else pk x (k - 1) / 2 ^ (l - b - k - 2)

/-- The dimension of the pinned label `l`. -/
def pdim (k b l : ℕ) : ℕ :=
  if l ≤ b + k then 2 ^ (l - b + 1)
  else if l = b + k + 1 then 2 ^ (k + 1)
  else if l = b + k + 2 then 2 ^ k
  else if l = b + k + 3 then 2
  else 2 ^ (2 * k + 3 - (l - b))

theorem pc_iff {k b : ℕ} (hk : 2 ≤ k) (ci : ℕ → ℕ) (τ : ℕ → ℕ) :
    PC k b ci τ ↔ ∀ l ∈ P k b, τ l = V k b (xs k b ci τ) l := by
  constructor
  · rintro ⟨p1, p2, p3, p4⟩ l hl
    simp only [P, List.mem_range'_1] at hl
    unfold V
    split_ifs with c1 c2 c3 c4
    · have := p1 (l - b - 1) (by omega); rwa [show b + 1 + (l - b - 1) = l by omega] at this
    · subst c2; exact p2
    · have := p3 (k - 1) (by omega) (by omega)
      rwa [hiL, if_pos (by omega), show k - (k - 1) = 1 by omega, pow_one, ← c3] at this
    · subst c4; exact p4
    · have := p3 (b + 2 * k + 2 - l) (by omega) (by omega)
      rwa [hiL, if_neg (by omega), show b + 2 * k + 2 - (b + 2 * k + 2 - l) = l by omega,
        show k - (b + 2 * k + 2 - l) = l - b - k - 2 by omega] at this
  · intro h
    have m : ∀ l, b + 1 ≤ l → l ≤ b + 2 * k + 1 → l ∈ P k b := fun l h1 h2 => by
      simp only [P, List.mem_range'_1]; omega
    refine ⟨fun j hj => ?_, ?_, fun j h1 hj => ?_, ?_⟩
    · rw [h _ (m _ (by omega) (by omega)), V, if_pos (by omega)]; congr 1; omega
    · rw [h _ (m _ (by omega) (by omega)), V, if_neg (by omega), if_pos rfl]
    · have hl : b + 1 ≤ hiL k b j ∧ hiL k b j ≤ b + 2 * k + 1 := by
        unfold hiL; split_ifs <;> omega
      rw [h _ (m _ hl.1 hl.2)]
      unfold hiL V
      split_ifs <;> first | omega | (rw [show k - j = 1 by omega, pow_one]) | (congr 2; omega)
    · rw [h _ (m _ (by omega) (by omega)), V, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl]

theorem V_lt {k b : ℕ} (hk : 2 ≤ k) (x : ℕ → ℕ) (hx : ∀ i, x i < 2) :
    ∀ l ∈ P k b, V k b x l < pdim k b l := by
  intro l hl
  simp only [P, List.mem_range'_1] at hl
  have hZ := pk_lt x hx (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega] at hZ
  unfold V pdim
  split_ifs with c1 c2 c3 c4
  · have := pk_lt x hx (l - b - 1); rwa [show l - b - 1 + 2 = l - b + 1 by omega] at this
  · exact hZ
  · rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hZ
  · exact Nat.mod_lt _ (by norm_num)
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show 2 * k + 3 - (l - b) + (l - b - k - 2) = k + 1 by omega]; exact hZ

theorem ex_half' : ex (1 / 2) = -1 := by
  unfold ex
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem om_two' : om 2 = -1 := by
  unfold om
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- The entry away from the pinned labels, the phase as a sign. -/
noncomputable def G2 (k b : ℕ) (ci co : ℕ → ℕ) (ti tt : ℕ) (τ : ℕ → ℕ) : ℂ :=
  (if ∀ i < k, τ (co i) = τ (ci i) then 1 else 0) *
    (if (∀ i < k, τ (ci i) = 1) ∧ τ b = 1 then -1 else 1) *
    fou 2 (τ b) (τ ti) * fou 2 (τ (b + 2 * k + 2)) (τ b) *
    fou 2 (τ (b + 2 * k + 3)) (τ (b + 2 * k + 2)) * fou 2 (τ tt) (τ (b + 2 * k + 3))

open Classical in
theorem G_eq (E : Env) {k b : ℕ} (ci co : ℕ → ℕ) (ti tt : ℕ) (hk : 2 ≤ k)
    (hφ : ∀ m, E.phase 3 m = if m = 2 ^ (k + 1) - 1 then 1 / 2 else 0) (τ : ℕ → ℕ)
    (hx : ∀ i, xs k b ci τ i < 2) : G E k b ci co ti tt τ = G2 k b ci co ti tt τ := by
  have ho := pk_ones (xs k b ci τ) hx (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega] at ho
  have e : (∀ i ≤ k - 1 + 1, xs k b ci τ i = 1) ↔ (∀ i < k, τ (ci i) = 1) ∧ τ b = 1 := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega); simpa [xs, hi] using this
      · have := h k (by omega); simpa [xs] using this
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i < k
      · simp [xs, hik, h1 i hik]
      · simp [xs, hik, h2]
  rw [e] at ho
  unfold G G2
  rw [hφ]
  by_cases h : (∀ i < k, τ (ci i) = 1) ∧ τ b = 1
  · rw [if_pos (ho.2 h), if_pos h, ex_half']
  · rw [if_neg (mt ho.1 h), if_neg h, ex_zero]

open Classical in
/-- The literal MCX's entry: `[co = ci] [tt = ti ⊕ Π ci]`. -/
theorem mcx_den (E : Env) {k b : ℕ} (ci co : ℕ → ℕ) (ti tt : ℕ) (hk : 2 ≤ k)
    (hE : ∀ j ≤ k, E.dimv j = 2 ^ (j + 1))
    (hφ : ∀ m, E.phase 3 m = if m = 2 ^ (k + 1) - 1 then 1 / 2 else 0)
    (hD : ∀ l ∈ P k b, labDim E l = pdim k b l)
    (hD2 : labDim E b = 2 ∧ labDim E (b + 2 * k + 2) = 2 ∧ labDim E (b + 2 * k + 3) = 2)
    (hci : ∀ i, ci i < b) (hco : ∀ i, co i < b) (hti : ti < b) (htt : tt < b)
    (σ : ℕ → ℕ) (hσ : ∀ i < k, σ (ci i) < 2) (hσt : σ ti < 2) (hσo : σ tt < 2) :
    eval E (mcxNet k b ci co ti tt) σ =
      if (∀ i < k, σ (co i) = σ (ci i)) ∧
        σ tt = (if ∀ i < k, σ (ci i) = 1 then 1 - σ ti else σ ti) then 1 else 0 := by
  set D := labDim E
  have nP : ∀ y, y < b + 1 ∨ b + 2 * k + 1 < y → y ∉ P k b := fun y hy => by
    simp only [P, List.mem_range'_1]; omega
  have hperm : (List.range' b (2 * k + 4)).Perm ([b, b + 2 * k + 2, b + 2 * k + 3] ++ P k b) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range' ?_).2 fun l => ?_
    · simp [P, List.nodup_append, List.mem_range'_1, List.nodup_range'] <;> omega
    · simp only [P, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false]
      omega
  unfold eval mcxNet
  simp only
  rw [sumOver_perm _ hperm, sumOver_append]
  have inner : ∀ τ' : ℕ → ℕ, (∀ y ∉ [b, b + 2 * k + 2, b + 2 * k + 3], τ' y = σ y) →
      (∀ y ∈ [b, b + 2 * k + 2, b + 2 * k + 3], τ' y < D y) →
      sumOver D (P k b) (prodVal E (mcxNodes k b ci co ti tt)) τ' =
        G2 k b ci co ti tt τ' := by
    intro τ' h1 h2
    have hb2 : τ' b < 2 := by have := h2 b (by simp); rwa [hD2.1] at this
    have hxs : ∀ τ : ℕ → ℕ, (∀ y ∉ P k b, τ y = τ' y) → xs k b ci τ = xs k b ci τ' := by
      intro τ hτ; funext i; simp only [xs]
      split_ifs
      · exact hτ _ (nP _ (Or.inl (by have := hci i; omega)))
      · exact hτ _ (nP _ (Or.inl (by omega)))
    have hx' : ∀ i, xs k b ci τ' i < 2 := by
      intro i; simp only [xs]; split_ifs with hi
      · rw [h1 _ (by simp; have := hci i; omega)]; exact hσ i hi
      · exact hb2
    have hGc : ∀ τ : ℕ → ℕ, (∀ y ∉ P k b, τ y = τ' y) →
        G E k b ci co ti tt τ = G E k b ci co ti tt τ' := by
      intro τ hτ
      have e1 : ∀ i, τ (co i) = τ' (co i) := fun i => hτ _ (nP _ (Or.inl (by have := hco i; omega)))
      have e2 : ∀ i, τ (ci i) = τ' (ci i) := fun i => hτ _ (nP _ (Or.inl (by have := hci i; omega)))
      unfold G
      rw [hxs τ hτ]
      simp only [e1, e2, hτ b (nP _ (Or.inl (by omega))), hτ ti (nP _ (Or.inl (by omega))),
        hτ tt (nP _ (Or.inl (by omega))), hτ (b + 2 * k + 2) (nP _ (Or.inr (by omega))),
        hτ (b + 2 * k + 3) (nP _ (Or.inr (by omega)))]
    rw [sumOver_congr _ _ _ (fun τ => if ∀ l ∈ P k b, τ l = V k b (xs k b ci τ') l then
        G E k b ci co ti tt τ' else 0)]
    · rw [sumOver_pinV (P k b) (by unfold P; exact List.nodup_range') _ (fun w hw => by
        show _ < D w
        rw [hD w hw]; exact V_lt hk _ hx' w hw), G_eq E ci co ti tt hk hφ τ' hx']
    · intro τ hτ _
      have hτ' : ∀ y ∉ P k b, τ y = τ' y := hτ
      rw [prod_eq E ci co ti tt hk hE τ (by rw [hxs τ hτ']; exact hx'), pc_iff hk, hxs τ hτ',
        hGc τ hτ']
      congr
  rw [sumOver_congr _ _ _ (G2 k b ci co ti tt) σ fun τ' h1 h2 => inner τ' h1 h2]
  have n1 : ∀ i, co i ≠ b ∧ co i ≠ b + 2 * k + 2 ∧ co i ≠ b + 2 * k + 3 := fun i => by
    have := hco i; omega
  have n2 : ∀ i, ci i ≠ b ∧ ci i ≠ b + 2 * k + 2 ∧ ci i ≠ b + 2 * k + 3 := fun i => by
    have := hci i; omega
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hf : ∀ j l : ℕ, fou 2 j l = om 2 ^ (j * l) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    intro j l; simp [fou]
  simp only [sumOver, D, hD2.1, hD2.2.1, hD2.2.2, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, G2, Function.update_apply, n1, n2, if_false, hf, om_two']
  simp only [show b ≠ b + 2 * k + 2 by omega, show b ≠ b + 2 * k + 3 by omega,
    show b + 2 * k + 2 ≠ b + 2 * k + 3 by omega, show b + 2 * k + 3 ≠ b + 2 * k + 2 by omega,
    show b + 2 * k + 2 ≠ b by omega, show b + 2 * k + 3 ≠ b by omega,
    show ti ≠ b by omega, show ti ≠ b + 2 * k + 2 by omega, show ti ≠ b + 2 * k + 3 by omega,
    show tt ≠ b by omega, show tt ≠ b + 2 * k + 2 by omega, show tt ≠ b + 2 * k + 3 by omega,
    if_true, if_false]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hr]; norm_num
  have hs4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = 1 / 4 := by rw [inv_pow, h4]; norm_num
  by_cases hA : ∀ i < k, σ (ci i) = 1 <;> by_cases hC : ∀ i < k, σ (co i) = σ (ci i)
  all_goals
    first
    | simp only [iff_true_intro hA, iff_true_intro hC, true_and, and_true, if_true]
    | simp only [iff_true_intro hA, iff_false_intro hC, false_and, and_false, true_and, if_true,
        if_false]
    | simp only [iff_false_intro hA, iff_true_intro hC, true_and, and_true, false_and, if_true,
        if_false]
    | simp only [iff_false_intro hA, iff_false_intro hC, false_and, and_false, if_false]
  all_goals
    interval_cases h0 : σ ti <;> interval_cases h1 : σ tt <;> simp [h4, div_pow] <;> ring_nf <;> simp only [hs4] <;> norm_num <;>
      split_ifs <;> (try norm_num) <;> simp_all

/-! ## Glue semantics -/

/-- `N` with `cp` attached through the labels `cut`, which become summed. -/
def glue (cut : List ℕ) (cp N : Net) : Net :=
  ⟨cp.nodes ++ N.nodes, cp.int ++ cut ++ N.int, N.bnd.filter (· ∉ cut) ++ cp.bnd.filter (· ∉ cut)⟩

/-- The glued entry: the sum over `cp`'s summed labels and the cut of `cp`'s nodes times `N`. -/
theorem eval_glue (E : Env) (cut : List ℕ) (cp N : Net)
    (hoff : ∀ x ∈ labelsOf cp.nodes, x ∉ N.int) (σ : ℕ → ℕ) :
    eval E (glue cut cp N) σ =
      sumOver (labDim E) (cp.int ++ cut) (fun τ => prodVal E cp.nodes τ * eval E N τ) σ := by
  unfold eval glue
  simp only
  rw [sumOver_append]
  refine sumOver_congr _ _ _ _ _ fun τ _ _ => ?_
  have : prodVal E (cp.nodes ++ N.nodes) = fun ρ => prodVal E cp.nodes ρ * prodVal E N.nodes ρ :=
    funext fun ρ => prodVal_append E _ _ ρ
  rw [this, sumOver_const_mul _ _ _ _ _ (prodVal_reads E cp.nodes) hoff]

/-! ## The close step on entries -/

/-- The exact Toffoli entry `[x' = x] [y' = y] [a' = a ⊕ x y]`. -/
def tofE (x y a x' y' a' : ℕ) : ℂ :=
  if x' = x ∧ y' = y ∧ a' = (if x = 1 ∧ y = 1 then 1 - a else a) then 1 else 0

/-- The exact MCX entry on one listed control `u` and the condition `R` of the others. -/
def mcxE (R : Prop) [Decidable R] (u ti u' tt : ℕ) : ℂ :=
  if u' = u ∧ tt = (if u = 1 ∧ R then 1 - ti else ti) then 1 else 0

/-- Toffoli, MCX through the ancilla, Toffoli, with the ancilla clean: MCX on both controls. -/
theorem tof_close (R : Prop) [Decidable R] (x y ti x' y' a' tt : ℕ) (hx : x < 2) (hy : y < 2)
    (ht : ti < 2) :
    ∑ u ∈ range 2, ∑ v ∈ range 2, ∑ x1 ∈ range 2, ∑ y1 ∈ range 2,
        tofE x y 0 x1 y1 u * mcxE R u ti v tt * tofE x1 y1 v x' y' a' =
      if x' = x ∧ y' = y ∧ a' = 0 ∧ tt = (if x = 1 ∧ y = 1 ∧ R then 1 - ti else ti)
      then 1 else 0 := by
  set p : ℕ := if x = 1 ∧ y = 1 then 1 else 0 with hp
  have hp2 : p < 2 := by rw [hp]; split_ifs <;> omega
  have h1 : ∀ u v x1 y1 : ℕ, tofE x y 0 x1 y1 u * mcxE R u ti v tt * tofE x1 y1 v x' y' a' =
      if y1 = y then (if x1 = x then (if u = p then
        mcxE R p ti v tt * tofE x y v x' y' a' else 0) else 0) else 0 := by
    intro u v x1 y1
    by_cases a1 : x1 = x <;> by_cases a2 : y1 = y <;> by_cases a3 : u = p
    all_goals first
      | (subst a1 a2 a3; rw [show tofE x1 y1 0 x1 y1 p = 1 by simp [tofE, hp]]; simp)
      | (simp only [tofE, a1, a2, a3, if_false, if_true]; simp_all)
      | (rw [if_neg a2]; unfold tofE; rw [if_neg (fun h => a2 h.2.1.symm)]; ring)
      | (rw [if_pos a2, if_neg a1]; unfold tofE; rw [if_neg (fun h => a1 h.1.symm)]; ring)
      | (rw [if_pos a2, if_pos a1, if_neg a3]; unfold tofE
         rw [if_neg (fun h => a3 (by rw [hp, h.2.2]; simp))]; ring)
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_range, hx, hy, hp2, if_true]
  have h2 : ∀ v, mcxE R p ti v tt * tofE x y v x' y' a' =
      if v = p then mcxE R p ti p tt * tofE x y p x' y' a' else 0 := by
    intro v; by_cases hv : v = p
    · rw [if_pos hv, hv]
    · rw [if_neg hv]; unfold mcxE; rw [if_neg (fun h => hv h.1)]; ring
  rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_ite_eq', if_pos (mem_range.2 hp2)]
  unfold mcxE tofE
  interval_cases x <;> interval_cases y <;> interval_cases ti <;> by_cases hR : R <;>
    simp [hp, hR] <;> split_ifs <;> simp_all

end McxFam

end ArchytasZX
