/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdChain

/-!
# The entry of a chain box as a matrix power

`copyMat` is the matrix of one copy, `frameMat` that of the part outside the box.
`eval_expandChain`: the entry at `k` copies is `trace (frameMat * copyMat ^ k)`.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {X D : Diagram} {c : DChain}

/-! ## Dimensions -/

theorem portDim_body {p : Port} (hp : p.node ∈ c.box.nodes) : (D.body c).portDim p = D.portDim p := by
  unfold portDim body
  simp only [List.find?_filter]
  rw [show (fun n : DNode => decide (decide (n.id ∈ c.box.nodes) = true ∧ decide (n.id = p.node) = true)) =
    fun n => decide (n.id = p.node) from funext fun n => by
      by_cases h : n.id = p.node <;> simp [h, hp]]

theorem portDim_frame {p : Port} (hp : p.node ∉ c.box.nodes) :
    (D.frame c).portDim p = D.portDim p := by
  unfold portDim frame
  simp only [List.find?_filter]
  rw [show (fun n : DNode => decide ((!decide (n.id ∈ c.box.nodes)) = true ∧ decide (n.id = p.node) = true)) =
    fun n => decide (n.id = p.node) from funext fun n => by
      by_cases h : n.id = p.node <;> simp [h, hp]]

theorem body_node {p : Port} (hp : p ∈ (D.body c).legs) : p.node ∈ c.box.nodes := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have := (List.mem_filter.1 hn).2
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;>
    simpa using this

theorem frame_node {p : Port} (hp : p ∈ (D.frame c).legs) : p.node ∉ c.box.nodes := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have := (List.mem_filter.1 hn).2
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;>
    simpa using this

theorem ChainFit.legs_body (h : D.ChainFit c) {p : Port}
    (hp : p ∈ (D.body c).bnd ∨ ∃ w ∈ (D.body c).wires, w.1 = p ∨ w.2 = p) :
    p ∈ (D.body c).legs := h.2.2.2.2.1.2.mem_iff.1 (mem_ends.2 hp)

theorem ChainFit.legs_frame (h : D.ChainFit c) {p : Port}
    (hp : p ∈ (D.frame c).bnd ∨ ∃ w ∈ (D.frame c).wires, w.1 = p ∨ w.2 = p) :
    p ∈ (D.frame c).legs := h.2.2.2.2.2.1.2.mem_iff.1 (mem_ends.2 hp)

theorem chain_portDim_frame (h : D.ChainFit c) (k : ℕ) {p : Port} (hp : p ∈ (D.frame c).legs) :
    (D.expandChain c k).portDim p = D.portDim p := by
  rw [← portDim_frame (D := D) (frame_node hp)]
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have hX := (chainNodes_perm h.closed k).mem_iff.2 (List.mem_append_left _ hn)
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;>
    rw [portDim_leg (ids_chain h k) hX, portDim_leg h.2.2.2.2.2.1.1 hn]

theorem chain_portDim_body (h : D.ChainFit c) {k j : ℕ} (hj : j < k) {p : Port}
    (hp : p ∈ (D.body c).legs) :
    (D.expandChain c k).portDim (D.cpPort c.box j p) = D.portDim p := by
  rw [← portDim_body (D := D) (body_node hp)]
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have hX := (chainNodes_perm h.closed k).mem_iff.2 (List.mem_append_right _
    (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map_of_mem hn⟩))
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  · exact (portDim_leg (ids_chain h k) hX true i).trans (portDim_leg h.2.2.2.2.1.1 hn true i).symm
  · exact (portDim_leg (ids_chain h k) hX false i).trans (portDim_leg h.2.2.2.2.1.1 hn false i).symm

/-! ## The matrix power -/

/-- The dimensions of the links. -/
def linkDims (D : Diagram) (E : Env) (c : DChain) (i : Fin c.links.length) : ℕ :=
  E.dimv (D.portDim c.links[i].2)

/-- One value per link. -/
abbrev LinkVals (D : Diagram) (E : Env) (c : DChain) : Type :=
  (i : Fin c.links.length) → Fin (D.linkDims E c i)

/-- The matrix of one copy: rows the values at the ports `l.1`, columns those at `l.2`. -/
noncomputable def copyMat (D : Diagram) (E : Env) (c : DChain) :
    Matrix (D.LinkVals E c) (D.LinkVals E c) ℂ :=
  mat E (D.body c) (D.linkDims E c) (D.linkDims E c)

/-- The matrix of the outside at the slot values `σ`: rows the values at the starts of the links,
columns those at the ends. -/
noncomputable def frameMat (D : Diagram) (E : Env) (c : DChain) (σ : ℕ → ℕ) :
    Matrix (D.LinkVals E c) (D.LinkVals E c) ℂ :=
  Matrix.of fun s t => (D.frame c).eval E
    (glue D.bnd.length σ (slots (fun i => s i) (fun i => t i)))

/-- The dimension of a wire of the expansion. -/
def chainDim (D : Diagram) (E : Env) (c : DChain) (k : ℕ) : D.ChainWire c k → ℕ
  | .inl (.inl j) => E.dimv ((D.frame c).wireDim j)
  | .inl (.inr ⟨_, w⟩) => E.dimv ((D.body c).wireDim w)
  | .inr ⟨_, i⟩ => D.linkDims E c i

theorem wireDim_at {j : ℕ} (hj : j < X.wires.length) : X.wireDim j = X.portDim X.wires[j].1 := by
  simp [wireDim, hj]

theorem chain_dims (h : D.ChainFit c) (E : Env) (k : ℕ) (i : D.ChainWire c k) :
    E.dimv ((D.expandChain c k).portDim (D.chainEnds c k i).1) = D.chainDim E c k i := by
  rcases i with (⟨j, hj⟩ | ⟨⟨j, hj⟩, ⟨w, hw⟩⟩) | ⟨⟨t, ht⟩, i⟩
  · have hp := h.legs_frame (.inr ⟨_, List.getElem_mem hj, .inl rfl⟩)
    simp only [chainEnds, chainDim, wireDim_at hj, Fin.getElem_fin]
    rw [chain_portDim_frame h k hp, portDim_frame (frame_node hp)]
  · have hp := h.legs_body (.inr ⟨_, List.getElem_mem hw, .inl rfl⟩)
    simp only [chainEnds, chainDim, wireDim_at hw, Fin.getElem_fin]
    rw [chain_portDim_body h hj hp, portDim_body (body_node hp)]
  · have hl : c.links[i] ∈ c.links := List.getElem_mem i.2
    obtain ⟨-, -, h1, h2⟩ := h.2.2.2.2.2.2 _ hl
    simp only [chainEnds, chainDim, linkAt, linkDims]
    split_ifs with h0
    · rw [chain_portDim_frame h k (h.legs_frame (.inl ?_)), h2]
      rw [frame_bnd]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hl))
    · rw [chain_portDim_body h (by omega) (h.legs_body (.inl ?_)), h1]
      exact List.mem_append_left _ (List.mem_map_of_mem hl)

/-- The wire values split into link values, outside values and one set of inside values per copy. -/
def chainSplit (D : Diagram) (E : Env) (c : DChain) (k : ℕ) :
    ((i : D.ChainWire c k) → Fin (D.chainDim E c k i)) ≃
      (Fin (k + 1) → D.LinkVals E c) ×
        ((j : Fin (D.frame c).wires.length) → Fin (E.dimv ((D.frame c).wireDim j))) ×
          (Fin k → (w : Fin (D.body c).wires.length) → Fin (E.dimv ((D.body c).wireDim w))) where
  toFun x := (fun t i => x (.inr ⟨t, i⟩), fun j => x (.inl (.inl j)), fun j w => x (.inl (.inr ⟨j, w⟩)))
  invFun p
    | .inl (.inl j) => p.2.1 j
    | .inl (.inr ⟨j, w⟩) => p.2.2 j w
    | .inr ⟨t, i⟩ => p.1 t i
  left_inv x := by
    funext i
    rcases i with (_ | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl
  right_inv p := rfl

theorem eval_prodAt (X : Diagram) (E : Env) (σ : ℕ → ℕ) : X.eval E σ =
    ∑ x : (j : Fin X.wires.length) → Fin (E.dimv (X.wireDim j)), X.prodAt E σ (ext0 fun j => x j) :=
  sumOver_range_eq _ _ _

/-- The chain's entry: the outside's matrix times one power of the copy's, traced. -/
theorem eval_expandChain (h : D.ChainFit c) (E : Env) (σ : ℕ → ℕ) (k : ℕ) :
    (D.expandChain c k).eval E σ = Matrix.trace (D.frameMat E c σ * D.copyMat E c ^ k) := by
  have hB := h.2.2.2.2.1
  have hF := h.2.2.2.2.2.1
  have hbn := h.closed.bnd_expand k
  let A : (Fin (k + 1) → D.LinkVals E c) →
      ((j : Fin (D.frame c).wires.length) → Fin (E.dimv ((D.frame c).wireDim j))) → ℂ := fun s y =>
    (D.frame c).prodAt E (glue D.bnd.length σ (slots (fun i => s 0 i) (fun i => s (Fin.last k) i)))
      (ext0 fun j => y j)
  let B : (Fin (k + 1) → D.LinkVals E c) → (j : Fin k) →
      ((w : Fin (D.body c).wires.length) → Fin (E.dimv ((D.body c).wireDim w))) → ℂ := fun s j z =>
    (D.body c).prodAt E (slots (fun i => s j.succ i) (fun i => s j.castSucc i)) (ext0 fun w => z w)
  have key : (D.expandChain c k).eval E σ =
      ∑ x : (i : D.ChainWire c k) → Fin (D.chainDim E c k i),
        A (D.chainSplit E c k x).1 (D.chainSplit E c k x).2.1 *
          ∏ j : Fin k, B (D.chainSplit E c k x).1 j ((D.chainSplit E c k x).2.2 j) := by
    refine eval_index (good_chain h k) E (D.chainEnds c k) ?_ (mem_chainWires h k) _
      (chain_dims h E k) σ _ fun x g hw hb => ?_
    · rw [chainWires_length h k]
      simp
    · rw [((chainNodes_perm h.closed k).map _).prod_eq, List.map_append, List.prod_append]
      congr 1
      · refine prod_eq_prodAt hF E g _ _ (fun i hi => ?_) fun j hj => ?_
        · have hlen := congrArg List.length (frame_bnd (D := D) (c := c))
          simp only [List.length_append, List.length_map] at hlen
          simp only [frame_bnd]
          unfold glue
          split_ifs with h1
          · rw [List.getElem_append_left h1]
            have := hb i (by rw [hbn]; exact h1)
            simpa only [hbn] using this
          · rw [List.getElem_append_right (by omega)]
            obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
            simp only [Nat.add_sub_cancel_left]
            by_cases h2 : i' < c.links.length
            · rw [List.getElem_append_left (by simpa using h2), List.getElem_map, slots_out h2]
              have := (hw (.inr ⟨0, ⟨i', h2⟩⟩)).1
              simp only [chainEnds, linkAt, Fin.val_zero, ite_true] at this
              exact this
            · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
              have h3 : i < c.links.length := by omega
              rw [List.getElem_append_right (by simp), List.getElem_map, slots_in (by simpa using h3)]
              have := (hw (.inr ⟨Fin.last k, ⟨i, h3⟩⟩)).2
              simp only [chainEnds, linkAt, Fin.val_last, ite_true] at this
              simp only [List.length_map, Nat.add_sub_cancel_left]
              exact this
        · have := hw (.inl (.inl ⟨j, hj⟩))
          simp only [chainEnds] at this
          simp only [ext0, hj, dite_true]
          exact this
      · rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, ← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < k := by simpa using h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply, List.map_map]
        refine prod_eq_prodAt hB E (fun q => g (D.cpPort c.box j q)) _ _ (fun i hi => ?_)
          fun w hw' => ?_
        · have hlen : i < c.links.length + c.links.length := by
            simpa [body_bnd] using hi
          simp only [body_bnd]
          by_cases h3 : i < c.links.length
          · rw [List.getElem_append_left (by simpa using h3), List.getElem_map, slots_out h3]
            have := (hw (.inr ⟨⟨j + 1, by omega⟩, ⟨i, h3⟩⟩)).1
            simp only [chainEnds, linkAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this
            exact this
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h3)
            have h4 : i < c.links.length := by omega
            rw [List.getElem_append_right (by simp), List.getElem_map, slots_in (by simpa using h4)]
            have := (hw (.inr ⟨⟨j, by omega⟩, ⟨i, h4⟩⟩)).2
            simp only [chainEnds, linkAt, hj.ne, ite_false] at this
            simp only [List.length_map, Nat.add_sub_cancel_left]
            exact this
        · have := hw (.inl (.inr ⟨⟨j, hj⟩, ⟨w, hw'⟩⟩))
          simp only [chainEnds] at this
          simp only [ext0, hw', dite_true]
          exact this
  rw [key, (D.chainSplit E c k).sum_comp fun p => A p.1 p.2.1 * ∏ j : Fin k, B p.1 j (p.2.2 j),
    Fintype.sum_prod_type]
  have hs : ∀ s, (∑ p : ((j : Fin (D.frame c).wires.length) → Fin (E.dimv ((D.frame c).wireDim j))) ×
      (Fin k → (w : Fin (D.body c).wires.length) → Fin (E.dimv ((D.body c).wireDim w))),
        A s p.1 * ∏ j : Fin k, B s j (p.2 j)) =
      D.frameMat E c σ (s 0) (s (Fin.last k)) *
        ∏ j : Fin k, D.copyMat E c (s j.succ) (s j.castSucc) := fun s => by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · exact (eval_prodAt _ _ _).symm
    · refine Eq.trans ?_ (Finset.prod_congr rfl fun j _ => (eval_prodAt _ _ _).symm)
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_congr rfl fun s _ => hs s, sum_paths (D.copyMat E c) (D.frameMat E c σ)]
  rfl

theorem body_shape (h : D.ChainFit c) (E : Env) :
    (D.body c).HasShape E (D.linkDims E c) (D.linkDims E c) := by
  have hm : ∀ l ∈ c.links, l.1.node ∈ c.box.nodes ∧ l.2.node ∈ c.box.nodes := fun l hl =>
    ⟨body_node (h.legs_body (.inl (List.mem_append_left _ (List.mem_map_of_mem hl)))),
      body_node (h.legs_body (.inl (List.mem_append_right _ (List.mem_map_of_mem hl))))⟩
  constructor
  · refine List.ext_getElem (by simp [body]) fun i h1 h2 => ?_
    have hi : i < c.links.length := by simpa [body] using h1
    have hl := List.getElem_mem hi
    rw [List.getElem_map, List.getElem_ofFn]
    show E.dimv ((D.body c).portDim ((c.links.map (·.1))[i]'(by simpa using hi))) = _
    rw [List.getElem_map, portDim_body (hm _ hl).1, (h.2.2.2.2.2.2 _ hl).2.2.1]
    rfl
  · refine List.ext_getElem (by simp [body]) fun i h1 h2 => ?_
    have hi : i < c.links.length := by simpa [body] using h1
    have hl := List.getElem_mem hi
    rw [List.getElem_map, List.getElem_ofFn]
    show E.dimv ((D.body c).portDim ((c.links.map (·.2))[i]'(by simpa using hi))) = _
    rw [List.getElem_map, portDim_body (hm _ hl).2]
    rfl

open Matrix in
/-- An outside that splits into an end `a` and a start `b`: `a * M ^ k * b`. -/
theorem eval_expandChain_split (h : D.ChainFit c) (E : Env) (σ : ℕ → ℕ) (k : ℕ)
    (a b : D.LinkVals E c → ℂ) (hs : ∀ s t, D.frameMat E c σ s t = a t * b s) :
    (D.expandChain c k).eval E σ = a ⬝ᵥ (D.copyMat E c ^ k) *ᵥ b := by
  rw [eval_expandChain h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hs, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

end Diagram

end ArchytasZX
