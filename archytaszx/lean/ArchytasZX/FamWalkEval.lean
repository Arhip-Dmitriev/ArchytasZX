/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamWalk

/-!
# The entries of the coined walk step

`evalL`: digit `k` of the output is `x k` plus the carry of the increment, when the coin is `1`, plus
the borrow of the decrement, when it is `0`. `evalR`: the register is `x - 1 + 2 c`. `famWalk`: the two
are equal for every `n ≥ 1`.
-/

namespace ArchytasZX

namespace FamWalk

open IDiagram FamDiagram FamInc

/-! ## One digit -/

/-- The carry into digit `k` when the control `c` is `1`. -/
def cc (c : ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ := if c = 1 then carry x k else 0

theorem cc_lt (c : ℕ) (x : ℕ → ℕ) (k : ℕ) : cc c x k < 2 := by
  unfold cc
  rcases carry_or x k with h | h <;> split_ifs <;> omega

theorem sum_ctl {x : ℕ → ℕ} {c k v : ℕ} (hx : ∀ j < k, x j < 2) (hc : c < 2) (hv : v < 2) :
    ∑ a ∈ Finset.range 2, tTi v a * (tT a c * ∏ j ∈ Finset.range k, tT a (x j)) =
      if v = cc c x k then 1 else 0 := by
  have h := sum_tri (x := fun t => if t = 0 then c else x (t - 1)) (k := k + 1) (v := v)
    (fun j hj => by split_ifs with h; exacts [hc, hx _ (by omega)]) hv
  have e : carry (fun t => if t = 0 then c else x (t - 1)) (k + 1) = cc c x k := by
    unfold cc carry
    by_cases h1 : c = 1
    · rw [if_pos h1]
      refine if_congr ⟨fun g t ht => by simpa using g (t + 1) (by omega), fun g t ht => ?_⟩ rfl rfl
      dsimp only
      split_ifs with h0
      · exact h1
      · exact g _ (by omega)
    · rw [if_neg h1, if_neg fun g => h1 (by simpa using g 0 (by omega))]
  rw [e] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_range_succ', mul_comm (tT a c)]
  simp

/-- The X spider of dimension `D` with phase `k / D` adds `D - 1`. -/
theorem tX_pred {D : ℕ} (hD : 0 < D) {φ : ℕ → ℝ} (hφ : ∀ k < D, φ k = k / D) (o i : ℕ) :
    tX D φ [o] [i] = if o % D = (i + (D - 1)) % D then 1 else 0 := by
  rw [← tX_shift_by D hD (D - 1) o i]
  unfold tX
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : ex (φ k) = ex (-(((D - 1 : ℕ) : ℝ) * k / D)) := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have e : φ k = -(((D - 1 : ℕ) : ℝ) * k / D) + (k : ℝ) := by
      rw [hφ k (Finset.mem_range.1 hk), Nat.cast_sub hD]
      field_simp
      push_cast
      ring
    have h1 : ex (k : ℝ) = 1 := by
      have := ex_npow 1 k
      have h0 : ex 1 = 1 := by
        unfold ex
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      rw [h0, one_pow, mul_one] at this
      exact this.symm
    rw [e]
    have : ∀ a b : ℝ, ex (a + b) = ex a * ex b := fun a b => by
      unfold ex
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this, h1, mul_one]
  rw [h]

/-! ## The circuit -/

abbrev P4 := ℕ × ℕ × ℕ × ℕ

/-- The values of the legs of `L`: per copy the carry and the borrow, and what the inverse
triangles read. -/
def VL (n : ℕ) (σ : ℕ → ℕ) (a : ℕ → P4) (e : IEnd) : ℕ :=
  let j := e.copy.getD 0 0
  let k := e.copy.getD 1 0
  match e.node with
  | 0 => bif e.out then σ 0 else σ (n + 1)
  | 1 => σ (n + 2 + j)
  | 2 => bif e.out then (σ (n + 2 + j) + (a j).1) % 2 else
      bif e.pos == 0 then σ (n + 2 + j) else (a j).1
  | 3 => (a j).2.2.1
  | 4 => bif e.out then (a j).1 else (a j).2.2.1
  | 5 => σ 0
  | 6 => bif e.out then (a j).2.2.1 else σ 0
  | 7 => bif e.out then (a k).2.2.1 else σ (n + 2 + j)
  | 8 => bif e.out then σ (1 + j) else
      bif e.pos == 0 then (σ (n + 2 + j) + (a j).1) % 2 else (a j).2.1
  | 9 => σ (1 + j)
  | 10 => (a j).2.2.2
  | 11 => bif e.out then (a j).2.1 else (a j).2.2.2
  | 12 => σ 0
  | 13 => bif e.out then 1 - σ 0 else σ 0
  | 14 => bif e.out then (a j).2.2.2 else 1 - σ 0
  | _ => bif e.out then (a k).2.2.2 else σ (1 + j)

/-- The bits of a copy. -/
def B4 : Finset P4 :=
  Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2

/-- The product of the entries at copy `j`. -/
noncomputable def gL (n : ℕ) (σ : ℕ → ℕ) (j : ℕ) (b : P4) : ℂ :=
  tX 2 (φw n 0) [(σ (n + 2 + j) + b.1) % 2] [σ (n + 2 + j), b.1] *
    tX 2 (φw n 0) [σ (1 + j)] [(σ (n + 2 + j) + b.1) % 2, b.2.1] *
    ((tTi b.1 b.2.2.1 * (tT b.2.2.1 (σ 0) * ∏ i ∈ Finset.range j, tT b.2.2.1 (σ (n + 2 + i)))) *
      (tTi b.2.1 b.2.2.2 * (tT b.2.2.2 (1 - σ 0) * ∏ i ∈ Finset.range j, tT b.2.2.2 (σ (1 + i)))))

theorem sumL {n : ℕ} {σ : ℕ → ℕ} (hσ : ∀ i < 2 * n + 2, σ i < 2) {j : ℕ} (hj : j < n) :
    2 * ∑ b ∈ B4, gL n σ j b =
      if σ (1 + j) = ((σ (n + 2 + j) + cc (σ 0) (fun t => σ (n + 2 + t)) j) % 2 +
        cc (1 - σ 0) (fun t => σ (1 + t)) j) % 2 then 1 else 0 := by
  have h0 : ∀ k, φw n 0 k = 0 := fun k => rfl
  have hc := hσ 0 (by omega)
  have e : ∀ u ∈ Finset.range 2, ∀ u' ∈ Finset.range 2,
      ∑ v ∈ Finset.range 2, ∑ v' ∈ Finset.range 2, gL n σ j (u, u', v, v') =
        tX 2 (φw n 0) [(σ (n + 2 + j) + u) % 2] [σ (n + 2 + j), u] *
          tX 2 (φw n 0) [σ (1 + j)] [(σ (n + 2 + j) + u) % 2, u'] *
          ((if u = cc (σ 0) (fun t => σ (n + 2 + t)) j then 1 else 0) *
            if u' = cc (1 - σ 0) (fun t => σ (1 + t)) j then 1 else 0) := fun u hu u' hu' => by
    simp only [gL, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_ctl (x := fun t => σ (n + 2 + t)) (fun i hi => hσ _ (by omega)) hc (Finset.mem_range.1 hu),
      sum_ctl (x := fun t => σ (1 + t)) (fun i hi => hσ _ (by omega)) (by omega)
        (Finset.mem_range.1 hu')]
  have e2 : ∑ b ∈ B4, gL n σ j b = ∑ u ∈ Finset.range 2, ∑ u' ∈ Finset.range 2,
      tX 2 (φw n 0) [(σ (n + 2 + j) + u) % 2] [σ (n + 2 + j), u] *
        tX 2 (φw n 0) [σ (1 + j)] [(σ (n + 2 + j) + u) % 2, u'] *
        ((if u = cc (σ 0) (fun t => σ (n + 2 + t)) j then 1 else 0) *
          if u' = cc (1 - σ 0) (fun t => σ (1 + t)) j then 1 else 0) := by
    unfold B4
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    rw [Finset.sum_product]
    exact e u hu u' hu'
  rw [e2]
  clear e2 e
  set K := cc (σ 0) (fun t => σ (n + 2 + t)) j with hK
  set K' := cc (1 - σ 0) (fun t => σ (1 + t)) j with hK'
  have hk : K < 2 := cc_lt _ _ _
  have hk' : K' < 2 := cc_lt _ _ _
  rw [Finset.sum_eq_single_of_mem K (Finset.mem_range.2 hk) fun u _ hu =>
      Finset.sum_eq_zero fun u' _ => by rw [if_neg hu]; ring,
    Finset.sum_eq_single_of_mem K' (Finset.mem_range.2 hk') fun u' _ hu' => by rw [if_neg hu']; ring,
    if_pos rfl, if_pos rfl]
  have x1 := xor_val h0 (y := (σ (n + 2 + j) + K) % 2) (Nat.mod_lt _ (by omega))
    (hσ (n + 2 + j) (by omega)) hk
  have x2 := xor_val h0 (hσ (1 + j) (by omega)) (x := (σ (n + 2 + j) + K) % 2)
    (Nat.mod_lt _ (by omega)) hk'
  rw [if_pos rfl] at x1
  have h2 : rt 2 * rt 2 = 2 := by simpa using rt_sq 2
  rw [← x2, ← h2]
  linear_combination (rt 2 * tX 2 (φw n 0) [σ (1 + j)] [(σ (n + 2 + j) + K) % 2, K']) * x1

theorem slotsL (n : ℕ) : L.slots n =
    ((⟨12, [], true, 0⟩ : IEnd) :: (List.range n).map fun j => ⟨9, [j], true, 0⟩) ++
      ((⟨0, [], false, 0⟩ : IEnd) :: (List.range n).map fun j => ⟨1, [j], false, 0⟩) := by
  simp [IDiagram.slots, L, one, upto, List.map_map, Function.comp_def]

theorem four_slots {α : Type} (n : ℕ) (p q : α) (f g : ℕ → α) :
    let l := (p :: (List.range n).map f) ++ (q :: (List.range n).map g)
    l[0]? = some p ∧ (∀ j < n, l[1 + j]? = some (f j)) ∧ l[n + 1]? = some q ∧
      ∀ j < n, l[n + 2 + j]? = some (g j) := by
  refine ⟨rfl, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), add_comm, List.getElem?_cons_succ]
    simp [hj]
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_map, List.length_range]
    rw [show n + 2 + j - (n + 1) = j + 1 by omega, List.getElem?_cons_succ]
    simp [hj]

theorem four_range (n : ℕ) (σ : ℕ → ℕ) : (List.range (2 * n + 2)).map σ =
    (σ 0 :: (List.range n).map fun j => σ (1 + j)) ++
      (σ (n + 1) :: (List.range n).map fun j => σ (n + 2 + j)) := by
  rw [show 2 * n + 2 = (1 + n) + (1 + n) by ring, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def, List.range_one, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Nat.add_zero, Nat.zero_add]
  rw [Nat.add_comm 1 n]
  congr 2
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  congr 1
  omega

theorem dimL {n : ℕ} {e : IEnd} (he : L.Leg n e) : L.legDim n e = 1 := by
  obtain ⟨t, c, o, k⟩ := e
  obtain ⟨x, hx, hc, hk⟩ := he
  refine legDim_all hx ?_ hk
  have ht : t < 16 := (List.getElem?_eq_some_iff.1 hx).1
  simp only at hx
  clear hc hk
  interval_cases t <;> obtain rfl := Option.some.inj hx <;> cases o <;>
    simp [INode.side] <;> (try (intro y; omega))

/-- An inequality between indices of a word. -/
macro "small" : tactic => `(tactic| first | omega | (simp; done) | (simp; omega))

section EvalL

variable {n : ℕ} {σ : ℕ → ℕ}

theorem weightL (hσ : ∀ i < 2 * n + 2, σ i < 2) {a : ℕ → P4} (ha : ∀ j < n, a j ∈ B4) :
    L.weight n (powE 2 (φw n)) (VL n σ a) =
      fou 2 (σ 0) (σ (n + 1)) * ∏ j ∈ Finset.range n, gL n σ j (a j) := by
  have hc := hσ 0 (by omega)
  have hB : ∀ j < n, (a j).1 < 2 ∧ (a j).2.1 < 2 ∧ (a j).2.2.1 < 2 ∧ (a j).2.2.2 < 2 := fun j hj => by
    simpa [B4] using ha j hj
  set E := powE 2 (φw n) with hE
  set V := VL n σ a with hV
  have c0 : L.col n E V 0 = fou 2 (σ 0) (σ (n + 1)) := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c1 : L.col n E V 1 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j hj => z_val rfl (fun _ => rfl)
      (hσ (n + 2 + j) (by have := Finset.mem_range.1 hj; omega)) (by simp) fun o k _ => rfl
  have c2 : L.col n E V 2 = ∏ j ∈ Finset.range n,
      tX 2 (φw n 0) [(σ (n + 2 + j) + (a j).1) % 2] [σ (n + 2 + j), (a j).1] := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c3 : L.col n E V 3 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j hj => z_val rfl (fun _ => rfl)
      (hB j (Finset.mem_range.1 hj)).2.2.1 (by simp) fun o k _ => rfl
  have c4 : L.col n E V 4 = ∏ j ∈ Finset.range n, tTi (a j).1 (a j).2.2.1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c5 : L.col n E V 5 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) hc (by simp) fun o k _ => rfl
  have c6 : L.col n E V 6 = ∏ j ∈ Finset.range n, tT (a j).2.2.1 (σ 0) := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c7 : L.col n E V 7 = ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
      tT (a j).2.2.1 (σ (n + 2 + i)) := by
    show ((pairsTo n).map _).prod = _; rw [prod_pairsTo]; rfl
  have c8 : L.col n E V 8 = ∏ j ∈ Finset.range n,
      tX 2 (φw n 0) [σ (1 + j)] [(σ (n + 2 + j) + (a j).1) % 2, (a j).2.1] := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c9 : L.col n E V 9 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j hj => z_val rfl (fun _ => rfl)
      (hσ (1 + j) (by have := Finset.mem_range.1 hj; omega)) (by simp) fun o k _ => rfl
  have c10 : L.col n E V 10 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j hj => z_val rfl (fun _ => rfl)
      (hB j (Finset.mem_range.1 hj)).2.2.2 (by simp) fun o k _ => rfl
  have c11 : L.col n E V 11 = ∏ j ∈ Finset.range n, tTi (a j).2.1 (a j).2.2.2 := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c12 : L.col n E V 12 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) hc (by simp) fun o k _ => rfl
  have c13 : L.col n E V 13 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    refine Finset.prod_eq_one fun j _ => ?_
    show tX 2 (φw n 1) [1 - σ 0] [σ 0] = 1
    rw [tX_pred (by omega) fun k hk => ?_, if_pos (by omega)]
    interval_cases k <;> simp [φw]
  have c14 : L.col n E V 14 = ∏ j ∈ Finset.range n, tT (a j).2.2.2 (1 - σ 0) := by
    show ((upto n).map _).prod = _; rw [prod_upto]; rfl
  have c15 : L.col n E V 15 = ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
      tT (a j).2.2.2 (σ (1 + i)) := by
    show ((pairsTo n).map _).prod = _; rw [prod_pairsTo]; rfl
  rw [weight_col, show L.nodes.length = 16 from rfl]
  simp only [Finset.prod_range_succ (fun t => L.col n E V t), Finset.prod_range_zero, one_mul]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  simp only [gL, Finset.prod_mul_distrib, mul_one]
  ring

theorem consL (hσ : ∀ i < 2 * n + 2, σ i < 2) {a : ℕ → P4} (ha : ∀ j < n, a j ∈ B4) :
    L.Cons n (powE 2 (φw n)) σ (VL n σ a) := by
  have hc := hσ 0 (by omega)
  have hB : ∀ j < n, (a j).1 < 2 ∧ (a j).2.1 < 2 ∧ (a j).2.2.1 < 2 ∧ (a j).2.2.2 < 2 := fun j hj => by
    simpa [B4] using ha j hj
  refine ⟨?_, fun w hw s hs => ?_⟩
  · have hl : (L.slots n).length = 2 * n + 2 := by rw [slotsL]; simp; omega
    rw [hl, slotsL, four_range]
    simp only [List.map_append, List.map_cons, List.map_map]
    rfl
  · have hd := (goodL n).legs (w.a n s)
    have hleg : L.Leg n (w.a n s) := hd.1 (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, mem_links.2 ⟨w, hw, s, hs, rfl⟩, by simp⟩))
    rw [dimL hleg]
    clear hleg hd
    obtain ⟨i, hw⟩ := List.mem_iff_getElem?.1 hw
    have hi : i < 18 := (List.getElem?_eq_some_iff.1 hw).1
    interval_cases i <;> obtain rfl := Option.some.inj hw <;> word hs <;> refine ⟨rfl, ?_⟩ <;>
      first
        | exact hc
        | exact hσ _ (by small)
        | exact (hB _ (by small)).1
        | exact (hB _ (by small)).2.1
        | exact (hB _ (by small)).2.2.1
        | exact (hB _ (by small)).2.2.2
        | exact Nat.mod_lt _ (by omega)
        | exact Nat.lt_of_le_of_lt (Nat.sub_le 1 _) Nat.one_lt_two

/-- A nonzero assignment is one of `VL`. -/
theorem onlyL (hσ : ∀ i < 2 * n + 2, σ i < 2) {U : IEnd → ℕ} (hU : L.Cons n (powE 2 (φw n)) σ U)
    (hne : L.weight n (powE 2 (φw n)) U ≠ 0) : ∃ a : ℕ → P4, (∀ j < n, a j ∈ B4) ∧
      ∀ b : ℕ → P4, (∀ j < n, b j = a j) → ∀ e, L.Leg n e → U e = VL n σ b e := by
  have hc := hσ 0 (by omega)
  have mu : ∀ {j}, j < n → [j] ∈ upto n := fun hj => mem_upto.2 ⟨_, hj, rfl⟩
  have mp : ∀ {j k}, j < k → k < n → [j, k] ∈ pairsTo n := fun h h' => mem_pairsTo.2 ⟨_, _, h, h', rfl⟩
  have m1 : [] ∈ one := mem_one.2 rfl
  obtain ⟨t0, t1, t2, t3⟩ := four_slots n (⟨12, [], true, 0⟩ : IEnd) ⟨0, [], false, 0⟩
    (fun j => ⟨9, [j], true, 0⟩) (fun j => ⟨1, [j], false, 0⟩)
  rw [← slotsL] at t0 t1 t2 t3
  have w0 : U ⟨0, [], true, 0⟩ = U ⟨5, [], false, 0⟩ := hU.at (i := 0) rfl m1
  have w1 : ∀ j < n, U ⟨1, [j], true, 0⟩ = U ⟨2, [j], false, 0⟩ := fun j hj => hU.at (i := 1) rfl (mu hj)
  have w2 : ∀ j k, j < k → k < n → U ⟨1, [j], true, k - j⟩ = U ⟨7, [j, k], false, 0⟩ :=
    fun j k h h' => hU.at (i := 2) rfl (mp h h')
  have w3 : ∀ j < n, U ⟨4, [j], true, 0⟩ = U ⟨2, [j], false, 1⟩ := fun j hj => hU.at (i := 3) rfl (mu hj)
  have w4 : ∀ j < n, U ⟨2, [j], true, 0⟩ = U ⟨8, [j], false, 0⟩ := fun j hj => hU.at (i := 4) rfl (mu hj)
  have w5 : ∀ j k, j < k → k < n → U ⟨7, [j, k], true, 0⟩ = U ⟨3, [k], false, j⟩ :=
    fun j k h h' => hU.at (i := 5) rfl (mp h h')
  have w6 : ∀ j < n, U ⟨6, [j], true, 0⟩ = U ⟨3, [j], false, j⟩ := fun j hj => hU.at (i := 6) rfl (mu hj)
  have w7 : ∀ j < n, U ⟨3, [j], true, 0⟩ = U ⟨4, [j], false, 0⟩ := fun j hj => hU.at (i := 7) rfl (mu hj)
  have w8 : U ⟨5, [], true, 0⟩ = U ⟨12, [], false, 0⟩ := hU.at (i := 8) rfl m1
  have w9 : ∀ j < n, U ⟨5, [], true, j + 1⟩ = U ⟨6, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 9) rfl (mu hj)
  have w10 : ∀ j < n, U ⟨11, [j], true, 0⟩ = U ⟨8, [j], false, 1⟩ :=
    fun j hj => hU.at (i := 10) rfl (mu hj)
  have w11 : ∀ j < n, U ⟨8, [j], true, 0⟩ = U ⟨9, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 11) rfl (mu hj)
  have w12 : ∀ j k, j < k → k < n → U ⟨9, [j], true, k - j⟩ = U ⟨15, [j, k], false, 0⟩ :=
    fun j k h h' => hU.at (i := 12) rfl (mp h h')
  have w13 : ∀ j k, j < k → k < n → U ⟨15, [j, k], true, 0⟩ = U ⟨10, [k], false, j⟩ :=
    fun j k h h' => hU.at (i := 13) rfl (mp h h')
  have w14 : ∀ j < n, U ⟨14, [j], true, 0⟩ = U ⟨10, [j], false, j⟩ :=
    fun j hj => hU.at (i := 14) rfl (mu hj)
  have w15 : ∀ j < n, U ⟨10, [j], true, 0⟩ = U ⟨11, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 15) rfl (mu hj)
  have w16 : ∀ j < n, U ⟨12, [], true, j + 1⟩ = U ⟨13, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 16) rfl (mu hj)
  have w17 : ∀ j < n, U ⟨13, [j], true, 0⟩ = U ⟨14, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 17) rfl (mu hj)
  have lt : ∀ (i : ℕ) (w : IWire) (s : List ℕ), L.wires[i]? = some w → s ∈ w.idx n → U (w.a n s) < 2 := fun i w s hw hs => by
    have h := hU.lt hw hs
    rwa [dimL (((goodL n).legs _).1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_links.2
      ⟨w, List.mem_of_getElem? hw, s, hs, rfl⟩, by simp⟩)))] at h
  have z12 := z_from hne (t := 12) rfl rfl m1 (slot_val hU t0) (by simp [INode.side])
  have z5 := z_from hne (t := 5) rfl rfl m1 (w8.trans (z12 false 0 (by simp [INode.side])))
    (by simp [INode.side])
  have z1 : ∀ j < n, _ := fun j hj => z_from hne (t := 1) rfl rfl (mu hj) (slot_val hU (t3 j hj))
    (by simp [INode.side])
  have z9 : ∀ j < n, _ := fun j hj => z_from hne (t := 9) rfl rfl (mu hj) (slot_val hU (t1 j hj))
    (by simp [INode.side])
  have z3 : ∀ j < n, _ := fun j hj => z_from hne (t := 3) rfl rfl (mu hj)
    (v := U ⟨3, [j], true, 0⟩) rfl (by simp [INode.side])
  have z10 : ∀ j < n, _ := fun j hj => z_from hne (t := 10) rfl rfl (mu hj)
    (v := U ⟨10, [j], true, 0⟩) rfl (by simp [INode.side])
  have x2 : ∀ j < n, U ⟨2, [j], true, 0⟩ = (σ (n + 2 + j) + U ⟨4, [j], true, 0⟩) % 2 := fun j hj => by
    have h := col_ne hne (t := 2) rfl (mu hj)
    change tX 2 (φw n 0) [U ⟨2, [j], true, 0⟩] [U ⟨2, [j], false, 0⟩, U ⟨2, [j], false, 1⟩] ≠ 0 at h
    have h := tX_ne (by omega) (fun _ => rfl) h
    have hl : U ⟨2, [j], true, 0⟩ < 2 := lt 4 _ [j] rfl (mu hj)
    rw [← w1 j hj, z1 j hj true 0 (by simp [INode.side]), ← w3 j hj] at h
    simpa [Nat.mod_eq_of_lt hl] using h
  have x13 : ∀ j < n, U ⟨13, [j], true, 0⟩ = 1 - σ 0 := fun j hj => by
    have h := col_ne hne (t := 13) rfl (mu hj)
    change tX 2 (φw n 1) [U ⟨13, [j], true, 0⟩] [U ⟨13, [j], false, 0⟩] ≠ 0 at h
    have hl : U ⟨13, [j], true, 0⟩ < 2 := lt 17 _ [j] rfl (mu hj)
    rw [tX_pred (by omega) fun k hk => by interval_cases k <;> simp [φw], ← w16 j hj,
      z12 true (j + 1) (by simp [INode.side]; omega)] at h
    have h : U ⟨13, [j], true, 0⟩ % 2 = (σ 0 + (2 - 1)) % 2 := by
      by_contra h'
      rw [if_neg h'] at h
      exact h rfl
    omega
  refine ⟨fun j => (U ⟨4, [j], true, 0⟩, U ⟨11, [j], true, 0⟩, U ⟨3, [j], true, 0⟩,
    U ⟨10, [j], true, 0⟩), fun j hj => ?_, fun b hb => ?_⟩
  · have l1 : U ⟨4, [j], true, 0⟩ < 2 := lt 3 _ [j] rfl (mu hj)
    have l2 : U ⟨11, [j], true, 0⟩ < 2 := lt 10 _ [j] rfl (mu hj)
    have l3 : U ⟨3, [j], true, 0⟩ < 2 := lt 7 _ [j] rfl (mu hj)
    have l4 : U ⟨10, [j], true, 0⟩ < 2 := lt 15 _ [j] rfl (mu hj)
    simp [B4, l1, l2, l3, l4]
  have b1 : ∀ j < n, (b j).1 = U ⟨4, [j], true, 0⟩ := fun j hj => by rw [hb j hj]
  have b2 : ∀ j < n, (b j).2.1 = U ⟨11, [j], true, 0⟩ := fun j hj => by rw [hb j hj]
  have b3 : ∀ j < n, (b j).2.2.1 = U ⟨3, [j], true, 0⟩ := fun j hj => by rw [hb j hj]
  have b4 : ∀ j < n, (b j).2.2.2 = U ⟨10, [j], true, 0⟩ := fun j hj => by rw [hb j hj]
  have n0 : U ⟨0, [], true, 0⟩ = σ 0 := w0.trans (z5 false 0 (by simp [INode.side]))
  have n2 : ∀ j < n, U ⟨2, [j], true, 0⟩ = (σ (n + 2 + j) + (b j).1) % 2 := fun j hj => by
    rw [x2 j hj, b1 j hj]
  have n2' : ∀ j < n, U ⟨2, [j], false, 0⟩ = σ (n + 2 + j) := fun j hj =>
    (w1 j hj).symm.trans (z1 j hj true 0 (by simp [INode.side]))
  have n2'' : ∀ j < n, U ⟨2, [j], false, 1⟩ = (b j).1 := fun j hj =>
    (w3 j hj).symm.trans (b1 j hj).symm
  refine (goodL n).leg_ind (fun x hx s hs => ?_) (fun x hx s hs => ?_) fun x hx s hs => ?_
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs; exact slot_val hU t0
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact slot_val hU (t1 j hj)
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs; exact slot_val hU t2
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact slot_val hU (t3 j hj)
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 18 := (List.getElem?_eq_some_iff.1 hx).1
    have key : ∀ {p q : IEnd} {v : ℕ}, U p = U q → U p = v → v = VL n σ b p → v = VL n σ b q →
        U p = VL n σ b p ∧ U q = VL n σ b q := fun h h1 h2 h3 =>
      ⟨h1.trans h2, h.symm.trans (h1.trans h3)⟩
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs; exact key w0 n0 rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w1 j hj) (z1 j hj true 0 (by simp [INode.side])) rfl rfl
    · obtain ⟨j, k, h, h', rfl⟩ := mem_pairsTo.1 hs
      exact key (w2 j k h h') (z1 j (by omega) true (k - j) (by simp [INode.side]; omega))
        rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w3 j hj) (b1 j hj).symm rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w4 j hj) (n2 j hj) rfl rfl
    · obtain ⟨j, k, h, h', rfl⟩ := mem_pairsTo.1 hs
      exact key (w5 j k h h') ((w5 j k h h').trans ((z3 k h' false j
        (by simp [INode.side]; omega)).trans (b3 k h').symm)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w6 j hj) ((w6 j hj).trans ((z3 j hj false j
        (by simp [INode.side])).trans (b3 j hj).symm)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w7 j hj) (b3 j hj).symm rfl rfl
    · rw [mem_one] at hs; subst hs
      exact key w8 (z5 true 0 (by simp [INode.side])) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w9 j hj) (z5 true (j + 1) (by simp [INode.side]; omega)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w10 j hj) (b2 j hj).symm rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w11 j hj) ((w11 j hj).trans (z9 j hj false 0 (by simp [INode.side])))
        rfl rfl
    · obtain ⟨j, k, h, h', rfl⟩ := mem_pairsTo.1 hs
      exact key (w12 j k h h') (z9 j (by omega) true (k - j) (by simp [INode.side]; omega))
        rfl rfl
    · obtain ⟨j, k, h, h', rfl⟩ := mem_pairsTo.1 hs
      exact key (w13 j k h h') ((w13 j k h h').trans ((z10 k h' false j
        (by simp [INode.side]; omega)).trans (b4 k h').symm)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w14 j hj) ((w14 j hj).trans ((z10 j hj false j
        (by simp [INode.side])).trans (b4 j hj).symm)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w15 j hj) (b4 j hj).symm rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w16 j hj) (z12 true (j + 1) (by simp [INode.side]; omega)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
      exact key (w17 j hj) (x13 j hj) rfl rfl

/-- The circuit's entry at coin `σ (n + 1)` and register `x`, output coin `σ 0` and register `y`. -/
theorem evalL (hσ : ∀ i < 2 * n + 2, σ i < 2) :
    2 ^ n * (L.expand n).eval (powE 2 (φw n)) σ = fou 2 (σ 0) (σ (n + 1)) *
      if ∀ j < n, σ (1 + j) = ((σ (n + 2 + j) + cc (σ 0) (fun t => σ (n + 2 + t)) j) % 2 +
        cc (1 - σ 0) (fun t => σ (1 + t)) j) % 2 then 1 else 0 := by
  have hS : ∀ {a : Fin n → P4}, a ∈ Fintype.piFinset (fun _ : Fin n => B4) →
      ∀ j < n, ofCopy 0 a j ∈ B4 := fun {a} ha j hj => by
    rw [ofCopy, dif_pos hj]
    exact Fintype.mem_piFinset.1 ha _
  rw [idx_eval (goodL n) _ σ (Fintype.piFinset fun _ : Fin n => B4) fun a => VL n σ (ofCopy 0 a)]
  · rw [Finset.sum_congr rfl fun a ha => weightL hσ (hS ha), ← Finset.mul_sum, sum_copies,
      mul_left_comm]
    congr 1
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun j hj => sumL hσ (Finset.mem_range.1 hj), Finset.prod_ite_zero]
    simp
  · exact fun a ha => consL hσ (hS ha)
  · intro U hU hne
    obtain ⟨a, ha, h⟩ := onlyL hσ hU hne
    exact ⟨fun j => a j, Fintype.mem_piFinset.2 fun j => ha j j.2,
      h _ fun j hj => by rw [ofCopy, dif_pos hj]⟩
  · intro a _ b _ h
    funext j
    have m : [(j : ℕ)] ∈ upto n := mem_upto.2 ⟨_, j.2, rfl⟩
    have e1 := h ⟨4, [j], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    have e2 := h ⟨11, [j], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    have e3 := h ⟨3, [j], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    have e4 := h ⟨10, [j], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    rw [← ofCopy_lt 0 a j, ← ofCopy_lt 0 b j]
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

end EvalL

end FamWalk

end ArchytasZX
