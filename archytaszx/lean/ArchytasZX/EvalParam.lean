/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamEval

/-!
# A diagram's entry as a sum over its free values

`sumOver_param`: a sum over labels whose nonzero terms are the assignments `v a`, `a ∈ S`, is the sum
over `S`. `eval_param`: the same for a diagram's entry, the assignments given on its ports, every port
used once (`Once`) and every node leg used.
-/

namespace ArchytasZX

open Finset

theorem sumOver_sum {α : Type*} (D : ℕ → ℕ) (S : Finset α) (g : α → (ℕ → ℕ) → ℂ) :
    ∀ (ls : List ℕ) (σ : ℕ → ℕ),
      sumOver D ls (fun τ => ∑ a ∈ S, g a τ) σ = ∑ a ∈ S, sumOver D ls (g a) σ
  | [], _ => rfl
  | l :: ls, σ => by
    simp only [sumOver, sumOver_sum D S g ls]
    exact Finset.sum_comm

/-- A sum over labels with nonzero terms at the assignments `v a`, `a ∈ S`, only. -/
theorem sumOver_param {α : Type*} (D : ℕ → ℕ) (ls : List ℕ) (hnd : ls.Nodup) (f : (ℕ → ℕ) → ℂ)
    (σ : ℕ → ℕ) (S : Finset α) (v : α → ℕ → ℕ) (h0 : ∀ a ∈ S, ∀ x ∉ ls, v a x = σ x)
    (hr : ∀ a ∈ S, ∀ l ∈ ls, v a l < D l)
    (hs : ∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ ≠ 0 →
      ∃ a ∈ S, ∀ l ∈ ls, τ l = v a l)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (∀ l ∈ ls, v a l = v b l) → a = b) :
    sumOver D ls f σ = ∑ a ∈ S, f (v a) := by
  classical
  rw [sumOver_congr D ls f (fun τ => ∑ a ∈ S, if ∀ l ∈ ls, τ l = v a l then f τ else 0) σ
    (fun τ h1 h2 => ?_), sumOver_sum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Fca.sumOver_single D ls hnd _ σ (v a) (h0 a ha) (hr a ha) (fun τ _ _ hne => ?_)]
    · simp
    · by_contra hc; exact hne (if_neg hc)
  · by_cases hf : f τ = 0
    · simp [hf]
    · obtain ⟨a, ha, hav⟩ := hs τ h1 h2 hf
      rw [Finset.sum_eq_single a (fun b hb hba => if_neg fun h => hba (hinj b hb a ha fun l hl =>
        (h l hl).symm.trans (hav l hl))) (fun h => absurd ha h), if_pos hav]

namespace Diagram

variable (D : Diagram)

/-- Every port of the boundary and the wires. -/
def endsL : List Port := D.bnd ++ D.wires.flatMap fun w => [w.1, w.2]

variable {D}

theorem flatMap_get (l : List (Port × Port)) (hnd : (l.flatMap fun w => [w.1, w.2]).Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) {p : Port} (h1 : l[i].1 = p ∨ l[i].2 = p)
    (h2 : l[j].1 = p ∨ l[j].2 = p) : i = j := by
  rw [List.nodup_flatMap] at hnd
  have hp := List.pairwise_iff_getElem.1 hnd.2
  have hd : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → (l[a].1 = p ∨ l[a].2 = p) →
      (l[b].1 = p ∨ l[b].2 = p) → False := fun a b ha hb hab e1 e2 => by
    have := hp a b ha hb hab
    simp only [Function.onFun, List.disjoint_left] at this
    refine this (a := p) ?_ ?_
    · rcases e1 with e | e <;> simp [e]
    · rcases e2 with e | e <;> simp [e]
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (hd i j hi hj h h1 h2).elim
  · exact h
  · exact (hd j i hj hi h h2 h1).elim

section once

variable (hnd : D.endsL.Nodup)

include hnd

theorem value_bnd1 (σ τ : ℕ → ℕ) {i : ℕ} (hi : i < D.bnd.length) : D.value σ τ D.bnd[i] = σ i := by
  have h1 : D.bnd.Nodup := (List.nodup_append.1 hnd).1
  have : D.bnd.idxOf? D.bnd[i] = some i := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨hi, rfl, fun j hj e => absurd ((List.Nodup.getElem_inj_iff h1).1 e) (by omega)⟩
  simp [value, locate, this]

theorem value_wire1 (σ τ : ℕ → ℕ) {j : ℕ} (hj : j < D.wires.length) {p : Port}
    (hp : D.wires[j].1 = p ∨ D.wires[j].2 = p) : D.value σ τ p = τ j := by
  have h2 := (List.nodup_append.1 hnd).2.1
  have hm : p ∈ D.wires.flatMap fun w => [w.1, w.2] :=
    List.mem_flatMap.2 ⟨_, List.getElem_mem hj, by rcases hp with e | e <;> simp [e]⟩
  have hb : p ∉ D.bnd := fun h => (List.nodup_append.1 hnd).2.2 _ h _ hm rfl
  have h3 : D.bnd.idxOf? p = none := List.idxOf?_eq_none_iff.2 hb
  have h4 : D.wires.findIdx? (fun w => decide (w.1 = p ∨ w.2 = p)) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, decide_eq_true hp, fun i hi => ?_⟩
    simp only [decide_eq_true_eq]
    intro hc
    have := flatMap_get D.wires h2 (by omega) hj hc hp
    omega
  unfold value locate
  rw [h3, h4]
  rfl

/-- An assignment of the ports agreeing with `σ` on the boundary and along wires, in range. -/
def ConsD (D : Diagram) (E : Env) (σ : ℕ → ℕ) (V : Port → ℕ) : Prop :=
  (∀ i (hi : i < D.bnd.length), V D.bnd[i] = σ i) ∧
    ∀ w ∈ D.wires, V w.1 = V w.2 ∧ V w.1 < E.dimv (D.portDim w.1)

/-- The entry of a diagram as the sum over `S` of the node products at the assignments `V a`. -/
theorem eval_param (E : Env) (σ : ℕ → ℕ) {α : Type*} (S : Finset α) (V : α → Port → ℕ)
    (hok : ∀ x ∈ D.nodes, (∀ k < x.outs.length, (⟨x.id, true, k⟩ : Port) ∈ D.endsL) ∧
      ∀ k < x.ins.length, (⟨x.id, false, k⟩ : Port) ∈ D.endsL)
    (hc : ∀ a ∈ S, ConsD D E σ (V a))
    (hs : ∀ U, ConsD D E σ U → (D.nodes.map fun x => val E id (x.node U)).prod ≠ 0 →
      ∃ a ∈ S, ∀ p ∈ D.endsL, U p = V a p)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (∀ p ∈ D.endsL, V a p = V b p) → a = b) :
    D.eval E σ = ∑ a ∈ S, (D.nodes.map fun x => val E id (x.node (V a))).prod := by
  have hwd : ∀ j (hj : j < D.wires.length), D.wireDim j = D.portDim D.wires[j].1 := fun j hj => by
    simp [wireDim, List.getElem?_eq_getElem hj]
  have hends : ∀ p ∈ D.endsL, (∃ i, ∃ hi : i < D.bnd.length, D.bnd[i] = p) ∨
      ∃ j, ∃ hj : j < D.wires.length, D.wires[j].1 = p ∨ D.wires[j].2 = p := by
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
      exact Or.inl ⟨i, hi, e⟩
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hw
      refine Or.inr ⟨j, hj, ?_⟩
      rw [e]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.imp Eq.symm Eq.symm
  set v : α → ℕ → ℕ := fun a j => if h : j < D.wires.length then V a D.wires[j].1 else 0 with hv
  have hval : ∀ a ∈ S, ∀ p ∈ D.endsL, D.value σ (v a) p = V a p := by
    intro a ha p hp
    rcases hends p hp with ⟨i, hi, rfl⟩ | ⟨j, hj, h⟩
    · rw [value_bnd1 hnd σ _ hi, (hc a ha).1 i hi]
    · rw [value_wire1 hnd σ _ hj h]
      simp only [hv, hj, dite_true]
      rcases h with e | e
      · rw [e]
      · rw [← e, ((hc a ha).2 _ (List.getElem_mem hj)).1]
  unfold Diagram.eval
  rw [sumOver_param _ _ List.nodup_range _ _ S v]
  · refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨h1, h2⟩ := hok x hx
    unfold DNode.node
    congr 2
    · exact List.map_congr_left fun k hk => hval a ha _ (h1 k (List.mem_range.1 hk))
    · exact List.map_congr_left fun k hk => hval a ha _ (h2 k (List.mem_range.1 hk))
  · intro a _ x hx
    simp only [hv, List.mem_range] at hx ⊢
    rw [dif_neg hx]
  · intro a ha l hl
    have hl := List.mem_range.1 hl
    simp only [hv, hl, dite_true]
    rw [hwd l hl]
    exact ((hc a ha).2 _ (List.getElem_mem hl)).2
  · intro τ _ hr hne
    have hcU : ConsD D E σ (D.value σ τ) := by
      refine ⟨fun i hi => value_bnd1 hnd σ τ hi, fun w hw => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
      rw [value_wire1 hnd σ τ hj (Or.inl rfl), value_wire1 hnd σ τ hj (Or.inr rfl), ← hwd j hj]
      exact ⟨rfl, hr j (List.mem_range.2 hj)⟩
    obtain ⟨a, ha, h⟩ := hs _ hcU hne
    refine ⟨a, ha, fun l hl => ?_⟩
    have hl := List.mem_range.1 hl
    simp only [hv, hl, dite_true]
    rw [← h, value_wire1 hnd σ τ hl (Or.inl rfl)]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hl, by simp⟩)
  · intro a ha b hb h
    refine hinj a ha b hb fun p hp => ?_
    rw [← hval a ha p hp, ← hval b hb p hp]
    rcases hends p hp with ⟨i, hi, rfl⟩ | ⟨j, hj, h'⟩
    · rw [value_bnd1 hnd σ _ hi, value_bnd1 hnd σ _ hi]
    · rw [value_wire1 hnd σ _ hj h', value_wire1 hnd σ _ hj h']
      exact h j (List.mem_range.2 hj)

end once

end Diagram

end ArchytasZX
