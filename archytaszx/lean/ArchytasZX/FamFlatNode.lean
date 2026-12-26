/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatSum
import ArchytasZX.RadixNet

/-!
# Node entries of a flat diagram's expansion

`radE d n`: dimension index `i < n` is `d ^ (i + 1)`, every other index `1`; `dv`: the index of
`d ^ j` as the exporter writes it. `Z_const`, `Z_val`, `F_val`, `B_val`, `S_val`: the entries `nodeW`
of the generators; `Weight_ne`: a nonzero weight has every entry nonzero; `dequal_flat`: `DEqual` of
two expansions from their entries. `flatF`: `FlatF` by
`decide`.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

/-- The environment of the powers of `d` with the phase table `φ`. -/
def radE (d n : ℕ) (φ : ℕ → ℕ → ℝ) : Env :=
  { dimv := fun i => if i < n then d ^ (i + 1) else 1, phase := φ, labs := [] }

theorem dv {d n : ℕ} (φ : ℕ → ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    (radE d n φ).dimv (if j = 0 then n else j - 1) = d ^ j := by
  simp only [radE]
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  · have h' : j ≠ 0 := by omega
    simp only [h', ite_false]
    rw [if_pos (by omega), show j - 1 + 1 = j by omega]

theorem dv_zero {d n : ℕ} (φ : ℕ → ℕ → ℝ) (hn : 0 < n) : (radE d n φ).dimv 0 = d := by
  simp [radE, hn]

theorem dv_top {d n : ℕ} (φ : ℕ → ℕ → ℝ) : (radE d n φ).dimv n = 1 := by simp [radE]

theorem dv_at {d n c : ℕ} (φ : ℕ → ℕ → ℝ) (hc : c < n) : (radE d n φ).dimv c = d ^ (c + 1) := by
  simp [radE, hc]

theorem prod_range_list (n : ℕ) (f : ℕ → ℂ) :
    ((range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem prod_jk (n : ℕ) (f : ℕ × ℕ → ℂ) : ((jk n).map f).prod =
    ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), f (j, j + 1 + k) := by
  unfold jk
  rw [prod_flatMap, prod_range_list]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold later
  rw [List.map_map, List.range'_eq_map_range, List.map_map, prod_range_list]
  rfl

variable {F : FamDiagram} {n : ℕ} {E : Env} {u : Port → ℕ → ℕ → ℕ}

theorem Weight_ne (h : F.Weight n E u ≠ 0) :
    ∀ x ∈ F.base.nodes, ∀ j < F.cn n x.id, F.nodeW n E u x j ≠ 0 := by
  intro x hx j hj h0
  refine h (mul_eq_zero.2 (Or.inl (List.prod_eq_zero (List.mem_map.2 ⟨x, hx, ?_⟩))))
  exact List.prod_eq_zero (List.mem_map.2 ⟨j, List.mem_range.2 hj, h0⟩)

theorem mem_sideV {x : ℕ} {out : Bool} {len j v : ℕ} : v ∈ F.sideV n u x out len j ↔
    ∃ k < len, ∃ i < F.cnt n j ⟨x, out, k⟩, u ⟨x, out, k⟩ j i = v := by
  simp [sideV, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The legs of a Z spider with a nonzero entry carry one value. -/
theorem Z_const {x : DNode} {j : ℕ} (hk : x.kind = .Z) (h : F.nodeW n E u x j ≠ 0) :
    ∃ k < E.dimv (ixAt n F.dim x.id j x.dim),
      (∀ a < x.outs.length, ∀ i < F.cnt n j ⟨x.id, true, a⟩, u ⟨x.id, true, a⟩ j i = k) ∧
      ∀ a < x.ins.length, ∀ i < F.cnt n j ⟨x.id, false, a⟩, u ⟨x.id, false, a⟩ j i = k := by
  unfold nodeW at h
  simp only [val, hk, List.map_id] at h
  obtain ⟨k, hk, hv⟩ := RadixNet.tZ_ne h
  exact ⟨k, hk, fun a ha i hi => hv _ (List.mem_append_left _ (mem_sideV.2 ⟨a, ha, i, hi, rfl⟩)),
    fun a ha i hi => hv _ (List.mem_append_right _ (mem_sideV.2 ⟨a, ha, i, hi, rfl⟩))⟩

/-- The entry of a Z spider whose legs carry `k`, one of them the leg `(o, a)`. -/
theorem Z_val {x : DNode} {j k : ℕ} (hx : x.kind = .Z) (hk : k < E.dimv (ixAt n F.dim x.id j x.dim))
    (o : Bool) (a : ℕ) (ha : a < if o then x.outs.length else x.ins.length)
    (hc : 0 < F.cnt n j ⟨x.id, o, a⟩)
    (h1 : ∀ a < x.outs.length, ∀ i < F.cnt n j ⟨x.id, true, a⟩, u ⟨x.id, true, a⟩ j i = k)
    (h2 : ∀ a < x.ins.length, ∀ i < F.cnt n j ⟨x.id, false, a⟩, u ⟨x.id, false, a⟩ j i = k) :
    F.nodeW n E u x j = ex (E.phase (ixAt n F.ph x.id j x.ph) k) := by
  unfold nodeW
  simp only [val, hx, List.map_id]
  refine Fca.tZ_all _ _ _ _ (fun e => ?_) (fun v hv => ?_) hk
  · obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.1 e
    cases o
    · have : u ⟨x.id, false, a⟩ j 0 ∈ F.sideV n u x.id false x.ins.length j :=
        mem_sideV.2 ⟨a, by simpa using ha, 0, hc, rfl⟩
      rw [e2] at this; simp at this
    · have : u ⟨x.id, true, a⟩ j 0 ∈ F.sideV n u x.id true x.outs.length j :=
        mem_sideV.2 ⟨a, by simpa using ha, 0, hc, rfl⟩
      rw [e1] at this; simp at this
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨a, ha, i, hi, rfl⟩ := mem_sideV.1 hv; exact h1 a ha i hi
    · obtain ⟨a, ha, i, hi, rfl⟩ := mem_sideV.1 hv; exact h2 a ha i hi

theorem side_one {x : ℕ} {out : Bool} {j : ℕ} (h0 : F.cnt n j ⟨x, out, 0⟩ = 1) :
    F.sideV n u x out 1 j = [u ⟨x, out, 0⟩ j 0] := by simp [sideV, h0]

theorem side_two {x : ℕ} {out : Bool} {j : ℕ} (h0 : F.cnt n j ⟨x, out, 0⟩ = 1)
    (h1 : F.cnt n j ⟨x, out, 1⟩ = 1) :
    F.sideV n u x out 2 j = [u ⟨x, out, 0⟩ j 0, u ⟨x, out, 1⟩ j 0] := by
  simp [sideV, h0, h1, show range 2 = [0, 1] from rfl]

theorem F_val {id dim ph a b j : ℕ} (h0 : F.cnt n j ⟨id, true, 0⟩ = 1)
    (h1 : F.cnt n j ⟨id, false, 0⟩ = 1) : F.nodeW n E u ⟨id, .F, dim, ph, [a], [b]⟩ j =
      fou (E.dimv (ixAt n F.dim id j dim)) (u ⟨id, true, 0⟩ j 0) (u ⟨id, false, 0⟩ j 0) := by
  unfold nodeW
  simp [side_one h0, side_one h1, val]

theorem B_val {id dim ph a b c j : ℕ} (h0 : F.cnt n j ⟨id, true, 0⟩ = 1)
    (h1 : F.cnt n j ⟨id, false, 0⟩ = 1) (h2 : F.cnt n j ⟨id, false, 1⟩ = 1) :
    F.nodeW n E u ⟨id, .B, dim, ph, [a], [b, c]⟩ j =
      tB (E.dimv (ixAt n F.dim id j dim)) (E.dimv (ixAt n F.ph id j ph)) (u ⟨id, true, 0⟩ j 0)
        (u ⟨id, false, 0⟩ j 0) (u ⟨id, false, 1⟩ j 0) := by
  unfold nodeW
  simp [side_one h0, side_two h1 h2, val]

theorem S_val {id dim ph a b c j : ℕ} (h0 : F.cnt n j ⟨id, false, 0⟩ = 1)
    (h1 : F.cnt n j ⟨id, true, 0⟩ = 1) (h2 : F.cnt n j ⟨id, true, 1⟩ = 1) :
    F.nodeW n E u ⟨id, .S, dim, ph, [a, b], [c]⟩ j =
      tB (E.dimv (ixAt n F.dim id j dim)) (E.dimv (ixAt n F.ph id j ph)) (u ⟨id, false, 0⟩ j 0)
        (u ⟨id, true, 0⟩ j 0) (u ⟨id, true, 1⟩ j 0) := by
  unfold nodeW
  simp [side_one h0, side_two h1 h2, val]

theorem X_val {id dim ph a b j : ℕ} (h0 : F.cnt n j ⟨id, true, 0⟩ = 1)
    (h1 : F.cnt n j ⟨id, false, 0⟩ = 1) : F.nodeW n E u ⟨id, .X, dim, ph, [a], [b]⟩ j =
      tX (E.dimv (ixAt n F.dim id j dim)) (E.phase (ixAt n F.ph id j ph)) [u ⟨id, true, 0⟩ j 0]
        [u ⟨id, false, 0⟩ j 0] := by
  unfold nodeW
  simp [side_one h0, side_one h1, val]

theorem ZP_val (p : DPair) {id dim ph a b dx dy : ℕ} {c : ℤ} (q : ℕ × ℕ)
    (hp : p.node = ⟨id, .ZP dx dy c, dim, ph, [a], [b]⟩) : F.pairW n E u p q =
      ex ((c : ℝ) * u p.right q.2 q.1 * u p.left q.1 (q.2 - q.1 - 1) /
        E.dimv (ixAt n F.dim id (q.2 - q.1) dim)) := by
  unfold pairW
  simp [hp, val, tP]

/-- `FlatF` of a literal. -/
macro "flatF" : tactic => `(tactic| exact
  { base := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩,
    nodup := by decide, valid := by decide, cover := by decide, link := by decide,
    pair := by decide })

/-- Boundary legs of dimension `0` keep it in the expansion. -/
theorem bdims_flat {F : FamDiagram} (h : FlatF F) (n : ℕ)
    (hz : ∀ p ∈ F.base.bnd, ∀ j, F.dimC n p j = 0) :
    (F.famExpand n).bdims = List.replicate (F.base.bnd.length * n) 0 := by
  obtain ⟨I, hI, hsep, hnodes, hwires, hbnd⟩ := famExpand_flat h n
  refine List.eq_replicate_iff.2 ⟨by simp [bdims, hbnd, bndL_len], fun v hv => ?_⟩
  simp only [bdims, hbnd, List.map_map, List.mem_map, Function.comp] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  rw [portDim_emb h hI hsep hnodes (List.mem_append_left _ hl)]
  obtain ⟨p, hp, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
  exact hz p hp t

/-- `DEqual` of two expansions from their entries at boundary values below the dimension `0`. -/
theorem dequal_flat {F G : FamDiagram} {n : ℕ} {E : Env} (h : FlatF F) (h' : FlatF G)
    (hl : F.base.bnd.length = G.base.bnd.length)
    (hz : ∀ p ∈ F.base.bnd, ∀ j, F.dimC n p j = 0) (hz' : ∀ p ∈ G.base.bnd, ∀ j, G.dimC n p j = 0)
    (he : ∀ σ : ℕ → ℕ, (∀ i < F.base.bnd.length * n, σ i < E.dimv 0) →
      (F.famExpand n).eval E σ = (G.famExpand n).eval E σ) :
    DEqual E 1 (F.famExpand n) 1 (G.famExpand n) := by
  have hb := bdims_flat h n hz
  refine ⟨by rw [hb, bdims_flat h' n hz', hl], fun σ hσ => ?_⟩
  rw [one_mul, one_mul]
  refine he σ fun i hi => ?_
  have := hσ i (by have := congrArg List.length hb; simp [bdims] at this; omega)
  rwa [hb, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi] at this

/-! ## Digit values -/

/-- The value of the first `n` digits, digit `0` least significant. -/
def lowVal (d : ℕ) (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => y n * d ^ n + lowVal d y n

theorem lowVal_sum (d : ℕ) (y : ℕ → ℕ) : ∀ n, lowVal d y n = ∑ j ∈ Finset.range n, y j * d ^ j
  | 0 => rfl
  | n + 1 => by rw [lowVal, lowVal_sum d y n, Finset.sum_range_succ, add_comm]

theorem lowVal_lo (d : ℕ) (y : ℕ → ℕ) (n : ℕ) : lowVal d y n = loVal (fun _ => d) y n := by
  rw [lowVal_sum, loVal_sum]

theorem digVal_sum (d : ℕ) (x : ℕ → ℕ) : ∀ n,
    digVal d x n = ∑ j ∈ Finset.range n, x j * d ^ (n - 1 - j)
  | 0 => rfl
  | n + 1 => by
    rw [digVal, digVal_sum d x n, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    · simp

theorem digVal_hi (d : ℕ) (x : ℕ → ℕ) (n : ℕ) : digVal d x n = hiVal (fun _ => d) x n := by
  rw [digVal_sum, hiVal_sum]

theorem lowVal_lt {d : ℕ} {y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, y j < d) → lowVal d y n < d ^ n
  | 0, _ => by simp [lowVal]
  | n + 1, h => by
    rw [lowVal, pow_succ, mul_comm (d ^ n) d]
    exact RadixNet.bind_lt (h n (by omega)) (lowVal_lt fun j hj => h j (by omega))

theorem digVal_lt' {d : ℕ} {x : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, x j < d) → digVal d x n < d ^ n
  | 0, _ => by simp [digVal]
  | n + 1, h => by
    rw [digVal, pow_succ, mul_comm d]
    exact RadixNet.bind_lt (digVal_lt' fun j hj => h j (by omega)) (h n (by omega))

end FamDiagram

/-- `DEqual` read from right to left. -/
theorem DEqual.symm {E : Env} {s t : ℂ} {A B : Diagram} (h : DEqual E s A t B) : DEqual E t B s A := by
  refine ⟨h.1.symm, fun σ hσ => (h.2 σ fun i hi => ?_).symm⟩
  have hl : A.bnd.length = B.bnd.length := by simpa [Diagram.bdims] using congrArg List.length h.1
  rw [h.1]
  exact hσ i (hl ▸ hi)

end ArchytasZX
