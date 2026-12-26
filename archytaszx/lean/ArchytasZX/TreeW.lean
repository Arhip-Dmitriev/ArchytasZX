/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.WAssoc
import ArchytasZX.IdxCount

/-!
# Weighted W nodes on a tree

The edges of a tree with `b` children a node are numbered in heap order: node `t` has the edge `t`
above it and the edges `b t + 1 + k`, `k < b`, below. `tW_sub`: a W node put on one output of a W node.
`tree_sum`: the sum over the edges above the `m` nodes of the product of weighted W nodes is one W node
on the free edges, each weighted by its depth. `tree_full`: the full tree of depth `n`, whose
`heapN b n` nodes leave `b ^ n` free edges.
-/

namespace ArchytasZX

open Finset

theorem tW_nz (d : ℕ) (l : List ℕ) (i : ℕ) : tW d (nz l) i = tW d l i := by
  have h : nz (nz l) = nz l := by simp [nz, List.filter_filter]
  rw [tW_eq, tW_eq, h]

theorem prod_nz (u : ℕ → ℂ) (hu : u 0 = 1) : ∀ l : List ℕ, ((nz l).map u).prod = (l.map u).prod
  | [] => rfl
  | j :: l => by
    rw [nz_cons]
    split_ifs with h
    · subst h
      rw [prod_nz u hu l, List.map_cons, List.prod_cons, hu, one_mul]
    · rw [List.map_cons, List.prod_cons, prod_nz u hu l, List.map_cons, List.prod_cons]

/-- A weighted W node on the first output of a W node. -/
theorem tW_sub {d : ℕ} (hd : 0 < d) {u : ℕ → ℂ} (hu : u 0 = 1) (A B : List ℕ) (i : ℕ) :
    ∑ s ∈ range d, tW d (s :: A) i * (u s * tW d B s) = tW d (A ++ B) i * (B.map u).prod := by
  have hn : nz (A ++ B) = nz A ++ nz B := List.filter_append _ _
  rw [← prod_nz u hu B, ← tW_nz d (A ++ B), hn]
  rcases h : nz B with _ | ⟨v, t⟩
  · rw [Finset.sum_eq_single 0]
    · rw [hu, tW_cons_zero, tW_eq d B, if_pos rfl, if_pos h, List.append_nil, tW_nz]
      simp
    · intro s _ hs
      rw [tW_eq d B, if_neg hs, if_neg (by rw [h]; simp), mul_zero, mul_zero]
    · exact fun h0 => absurd (mem_range.2 hd) h0
  · by_cases hv : t = [] ∧ v < d
    · obtain ⟨rfl, hv⟩ := hv
      have h0 : v ≠ 0 := by
        have : v ∈ nz B := by rw [h]; simp
        simpa using (List.mem_filter.1 this).2
      rw [Finset.sum_eq_single v]
      · rw [tW_eq d B, if_neg h0, if_pos ⟨hv, h⟩, mul_one, List.map_singleton, List.prod_singleton,
          ← tW_nz d (v :: A), nz_cons, if_neg h0]
        rw [tW_perm d (v :: nz A) (nz A ++ [v]) i (List.perm_append_singleton v (nz A)).symm]
      · intro s _ hs
        rw [tW_eq d B, h]
        have e : ¬(s < d ∧ [v] = [s]) := fun e => hs (List.singleton_inj.1 e.2).symm
        rw [if_neg e, if_neg (by simp : ¬[v] = []), ite_self, mul_zero, mul_zero]
      · exact fun h0 => absurd (mem_range.2 hv) h0
    · have hz : tW d (nz A ++ v :: t) i = 0 := by
        rw [← h, ← hn, tW_nz, tW_eq, hn, h]
        have e : ¬(i < d ∧ nz A ++ v :: t = [i]) := by
          rintro ⟨h1, h2⟩
          rcases hA : nz A with _ | ⟨a, l⟩
          · rw [hA, List.nil_append] at h2
            obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h2
            exact hv ⟨rfl, h1⟩
          · rw [hA] at h2
            simp at h2
        rw [if_neg e, if_neg (by simp : ¬nz A ++ v :: t = []), ite_self]
      rw [hz, zero_mul]
      refine Finset.sum_eq_zero fun s hs => ?_
      have e : tW d B s = 0 := by
        rw [tW_eq, h]
        by_cases h0 : s = 0
        · simp [h0]
        · rw [if_neg h0, if_neg]
          rintro ⟨h1, h2⟩
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h2
          exact hv ⟨rfl, h1⟩
      rw [e, mul_zero, mul_zero]

/-- A weight on every output of a W node is the weight at its input. -/
theorem tW_wts {d : ℕ} {u : ℕ → ℂ} (hu : u 0 = 1) (l : List ℕ) (i : ℕ) :
    tW d l i * (l.map u).prod = tW d l i * u i := by
  rw [← prod_nz u hu l, tW_eq]
  by_cases h0 : i = 0
  · subst h0
    by_cases h : nz l = [] <;> simp [h, hu]
  · by_cases h : i < d ∧ nz l = [i]
    · simp [h0, h]
    · simp [h0, h]

/-- The values `x` with those below `m` replaced by `a`. -/
def lowVals {m : ℕ} (a : Fin m → ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ := if h : j < m then a ⟨j, h⟩ else x j

theorem sum_low (B : Finset ℕ) (m : ℕ) (x : ℕ → ℕ) (F : (ℕ → ℕ) → ℂ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin (m + 1) => B), F (lowVals a x) =
      ∑ s ∈ B, ∑ a ∈ Fintype.piFinset (fun _ : Fin m => B),
        F (lowVals a (Function.update x m s)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun a _ => (a (Fin.last m), fun j : Fin m => a j.castSucc))
    (fun p _ => Fin.snoc (α := fun _ => ℕ) p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    exact Finset.mem_product.2 ⟨ha _, Fintype.mem_piFinset.2 fun j => ha _⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Fintype.mem_piFinset] at h2 ⊢
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]; exact h1
    · rw [Fin.snoc_castSucc]; exact h2 j
  · intro a _
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  · intro p _
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp
    · simp
  · intro a _
    congr 1
    funext j
    unfold lowVals
    rcases Nat.lt_trichotomy j m with h | h | h
    · rw [dif_pos (by omega), dif_pos h]; rfl
    · subst h
      rw [dif_pos (by omega), dif_neg (by omega), Function.update_self]; rfl
    · rw [dif_neg (by omega), dif_neg (by omega), Function.update_of_ne (by omega)]

/-- The free edges once `m` nodes are placed. -/
def freeE (b m : ℕ) : List ℕ := List.range' m (b * m + 1 - m)

/-- The edges below node `t`. -/
def kids (b t : ℕ) : List ℕ := (List.range b).map fun k => b * t + 1 + k

theorem kids_eq (b t : ℕ) : kids b t = List.range' (b * t + 1) b := by
  rw [List.range'_eq_map_range]; rfl

theorem freeE_cons {b : ℕ} (hb : 0 < b) (m : ℕ) :
    freeE b m = m :: List.range' (m + 1) (b * m - m) := by
  have : m ≤ b * m := Nat.le_mul_of_pos_left m hb
  unfold freeE
  rw [show b * m + 1 - m = (b * m - m) + 1 by omega, List.range'_succ]

theorem freeE_succ {b : ℕ} (hb : 0 < b) (m : ℕ) :
    freeE b (m + 1) = List.range' (m + 1) (b * m - m) ++ kids b m := by
  have : m ≤ b * m := Nat.le_mul_of_pos_left m hb
  unfold freeE
  rw [kids_eq, show b * m + 1 = (m + 1) + 1 * (b * m - m) by omega, List.range'_append]
  congr 1
  rw [Nat.mul_succ]
  omega

/-- The `m` weighted W nodes, with the values of the edges below them as given. -/
noncomputable def nodesW (d b : ℕ) (w : ℕ → ℂ) (m : ℕ) (x : ℕ → ℕ) : ℂ :=
  ∏ t ∈ range m, w (x t) * tW d ((kids b t).map x) (x t)

theorem tree_sum {d b : ℕ} (hd : 0 < d) (hb : 0 < b) {w : ℕ → ℂ} (hw : w 0 = 1) (g : ℕ → ℕ)
    (h0 : g 0 = 0) (hg : ∀ t, ∀ k < b, g (b * t + 1 + k) = g t + 1) (R : ℕ → ℂ) :
    ∀ (m : ℕ) (x : ℕ → ℕ), (m = 0 → x 0 < d) →
      ∑ a ∈ Fintype.piFinset (fun _ : Fin m => range d),
          R (lowVals a x 0) * nodesW d b w m (lowVals a x) =
        ∑ s ∈ range d, R s * (tW d ((freeE b m).map x) s *
          ((freeE b m).map fun j => w (x j) ^ g j).prod)
  | 0, x, hx => by
    have hl : ∀ a : Fin 0 → ℕ, lowVals a x = x := fun a => funext fun j => by simp [lowVals]
    have hf : freeE b 0 = [0] := by simp [freeE]
    have hx := hx rfl
    simp only [hl, hf, nodesW, Finset.range_zero, Finset.prod_empty, mul_one, List.map_singleton,
      List.prod_singleton, h0, pow_zero, Finset.sum_const, Fintype.card_piFinset,
      Finset.univ_eq_empty, one_smul]
    rw [Finset.sum_eq_single (x 0)]
    · have : tW d [x 0] (x 0) = 1 := by
        rw [tW_eq, nz_cons]
        by_cases h : x 0 = 0 <;> simp [h, hx, nz]
      rw [this, mul_one]
    · intro s _ hs
      have : tW d [x 0] s = 0 := by
        rw [tW_eq, nz_cons]
        by_cases h : x 0 = 0
        · have : s ≠ 0 := fun e => hs (e.trans h.symm)
          simp [h, this, nz]
        · by_cases h' : s = 0
          · simp [h, h']
          · have : ¬x 0 = s := fun e => hs e.symm
            simp [h, h', this, nz]
      rw [this, mul_zero]
    · exact fun h => absurd (mem_range.2 hx) h
  | m + 1, x, _ => by
    have hm : m ≤ b * m := Nat.le_mul_of_pos_left m hb
    rw [sum_low (range d) m x fun y => R (y 0) * nodesW d b w (m + 1) y]
    have hk : ∀ (a : Fin m → ℕ) (s : ℕ), (kids b m).map (lowVals a (Function.update x m s)) =
        (kids b m).map x := fun a s => by
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
      unfold lowVals
      rw [dif_neg (by omega), Function.update_of_ne (by omega)]
    have hs : ∀ (a : Fin m → ℕ) (s : ℕ), lowVals a (Function.update x m s) m = s := fun a s => by
      simp [lowVals]
    set A := List.range' (m + 1) (b * m - m) with hA
    have hr : ∀ s, A.map (Function.update x m s) = A.map x := fun s => by
      refine List.map_congr_left fun j hj => ?_
      have := (List.mem_range'_1.1 hj).1
      rw [Function.update_of_ne (by omega)]
    have hp : ∀ s, A.map (fun j => w (Function.update x m s j) ^ g j) =
        A.map fun j => w (x j) ^ g j := fun s => by
      refine List.map_congr_left fun j hj => ?_
      have := (List.mem_range'_1.1 hj).1
      rw [Function.update_of_ne (by omega)]
    have hc : (kids b m).map (fun j => w (x j) ^ g j) =
        ((kids b m).map x).map fun v => w v ^ (g m + 1) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
      rw [Function.comp_apply, hg m k (List.mem_range.1 hk)]
    calc _ = ∑ s ∈ range d, (∑ a ∈ Fintype.piFinset (fun _ : Fin m => range d),
            R (lowVals a (Function.update x m s) 0) *
              nodesW d b w m (lowVals a (Function.update x m s))) *
            (w s * tW d ((kids b m).map x) s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [nodesW, Finset.prod_range_succ, hk, hs, nodesW]
          ring
      _ = ∑ s ∈ range d, (∑ r ∈ range d, R r * (tW d (s :: A.map x) r *
            (w s ^ g m * (A.map fun j => w (x j) ^ g j).prod))) *
            (w s * tW d ((kids b m).map x) s) := by
          refine Finset.sum_congr rfl fun s hs' => ?_
          rw [tree_sum hd hb hw g h0 hg R m (Function.update x m s)
            (fun e => by subst e; rw [Function.update_self]; exact mem_range.1 hs'), freeE_cons hb m]
          simp only [List.map_cons, List.prod_cons, Function.update_self]
          rw [← hA, hr, hp]
      _ = ∑ r ∈ range d, R r * ((∑ s ∈ range d, tW d (s :: A.map x) r *
            (w s ^ (g m + 1) * tW d ((kids b m).map x) s)) *
              (A.map fun j => w (x j) ^ g j).prod) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [tW_sub hd (u := fun v => w v ^ (g m + 1)) (by simp [hw]), freeE_succ hb m, ← hA,
            List.map_append, List.map_append, List.prod_append, hc]
          ring

/-- The number of nodes of the full tree of depth `n`. -/
def heapN (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b * heapN b n + 1

/-- The depth of an edge. -/
def depE (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => depE b (t / b) + 1
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self t b)

theorem depE_kid {b : ℕ} (hb : 0 < b) (t k : ℕ) (hk : k < b) :
    depE b (b * t + 1 + k) = depE b t + 1 := by
  rw [show b * t + 1 + k = (b * t + k) + 1 by omega, depE, Nat.mul_add_div hb,
    Nat.div_eq_of_lt hk]
  rfl

theorem depE_free {b : ℕ} (hb : 0 < b) : ∀ (n j : ℕ), heapN b n ≤ j → j ≤ b * heapN b n →
    depE b j = n
  | 0, j, _, h => by
    have : j = 0 := by simpa [heapN] using h
    subst this
    rw [depE]
  | n + 1, 0, h, _ => by simp [heapN] at h
  | n + 1, t + 1, h, h' => by
    rw [heapN] at h h'
    rw [depE, depE_free hb n (t / b) ((Nat.le_div_iff_mul_le hb).2 (by rw [Nat.mul_comm]; omega))
      (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hb).2 (by
        rw [Nat.mul_comm] at h'
        rw [Nat.succ_mul]
        have := h'
        rw [Nat.add_mul, Nat.one_mul] at this
        omega)))]

theorem heapN_free {b : ℕ} (hb : 0 < b) : ∀ n, b * heapN b n + 1 - heapN b n = b ^ n
  | 0 => by simp [heapN]
  | n + 1 => by
    have ih := heapN_free hb n
    have : heapN b n ≤ b * heapN b n := Nat.le_mul_of_pos_left _ hb
    have e : b * heapN b n + 1 = b ^ n + heapN b n := by omega
    rw [heapN, e, Nat.mul_add, ← e, pow_succ, Nat.mul_comm (b ^ n) b]
    omega

/-- The full tree of weighted W nodes under a state whose values all have the weight `r`. -/
theorem tree_full {d b : ℕ} (hd : 0 < d) (hb : 0 < b) {w : ℕ → ℂ} (hw : w 0 = 1) (R : ℕ → ℂ) (r : ℂ)
    (hR : ∀ s < d, R s ≠ 0 → w s = r) (n : ℕ) (x : ℕ → ℕ) (hx : n = 0 → x 0 < d) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin (heapN b n) => range d),
        R (lowVals a x 0) * nodesW d b w (heapN b n) (lowVals a x) =
      r ^ n * ∑ s ∈ range d, R s * tW d ((freeE b (heapN b n)).map x) s := by
  rw [tree_sum hd hb hw (depE b) (by rw [depE]) (fun t k hk => depE_kid hb t k hk) R (heapN b n) x
    (fun h => hx (by cases n with | zero => rfl | succ n => simp [heapN] at h)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : (freeE b (heapN b n)).map (fun j => w (x j) ^ depE b j) =
      ((freeE b (heapN b n)).map x).map fun v => w v ^ n := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have h := List.mem_range'_1.1 hj
    have : heapN b n ≤ b * heapN b n := Nat.le_mul_of_pos_left _ hb
    rw [Function.comp_apply, depE_free hb n j h.1 (by omega)]
  rw [e, tW_wts (u := fun v => w v ^ n) (by simp [hw])]
  by_cases h : R s = 0
  · simp [h]
  · rw [hR s (mem_range.1 hs) h]
    ring

end ArchytasZX
