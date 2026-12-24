/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Linked
import ArchytasZX.PortBox
import ArchytasZX.StdBoxes

/-!
# Bundled legs and linked diagrams

A network's bundled leg is its base-`d` digits (`bundled_eq`), a copied generator `Bun m b` the
product of its copies, copy `c` at digit `c` of every leg (`tensor_Bun`). `evalL_eq_sum` is the
linked digit sum of Linked.lean as a plain sum. `netMat` is the matrix of a network whose boundary
labels are split into rows and columns.
-/

namespace ArchytasZX

open Finset

/-- The last `cs.length` legs as their base-`d` digits, least significant first. -/
theorem bundled_eq (mult : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (vs : List ℕ) (cs : List (List ℕ))
    (h : ∀ q ∈ (vs.drop (vs.length - cs.length)).zip cs, q.1 < d ^ (q.2.map mult).prod) :
    bundled mult d vs cs = vs.take (vs.length - cs.length) ++
      ((vs.drop (vs.length - cs.length)).zip cs).flatMap fun q =>
        (List.range (q.2.map mult).prod).map fun i => q.1 / d ^ i % d := by
  unfold bundled tailVals
  congr 1
  generalize vs.drop (vs.length - cs.length) = ws at h
  rw [← List.map_uncurry_zip_eq_zipWith, ← List.flatMap_def]
  exact List.flatMap_congr fun q hq => digsC_eq mult d hd q.2 q.1 (h q hq)

theorem copyLegs_plain (mult : ℕ → ℕ) (d c n k : ℕ) (hk : c < k) (o : Fin n → Fin (d ^ k)) :
    copyLegs mult d c (List.replicate n []) (List.ofFn fun l => (o l : ℕ)) =
      List.ofFn fun l => (finFunctionFinEquiv.symm (o l) ⟨c, hk⟩ : ℕ) := by
  refine List.ext_getElem (by simp [copyLegs]) fun i h1 h2 => ?_
  simp [copyLegs, digit, finFunctionFinEquiv]

/-- `Bun m b` on legs of dimension `d ^ k`, `k = mult m`: the product over the copies `c` of `b` at
digit `c` of every leg. -/
theorem tensor_Bun (E : Env) (m : ℕ) (b : Kind) (d ph p q : ℕ)
    (ho : b.outCs p = List.replicate p []) (hi : b.inCs q = List.replicate q [])
    (o : Fin p → Fin (d ^ E.mult m)) (i : Fin q → Fin (d ^ E.mult m)) :
    tensor E (.Bun m b) d ph (List.ofFn fun l => (o l : ℕ)) (List.ofFn fun l => (i l : ℕ)) =
      ∏ c : Fin (E.mult m), tensor E b d ph
        (List.ofFn fun l => (finFunctionFinEquiv.symm (o l) c : ℕ))
        (List.ofFn fun l => (finFunctionFinEquiv.symm (i l) c : ℕ)) := by
  rw [tensor, ← List.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun c h1 h2 => ?_
  have hc : c < E.mult m := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, copyOuts, copyIns,
    List.length_ofFn, ho, hi]
  rw [copyLegs_plain _ _ _ _ _ hc, copyLegs_plain _ _ _ _ _ hc]

open Classical in
/-- The linked digit sum: over every digit of every leg, the product of the node entries where
all joined digits agree. -/
theorem evalL_eq_sum (L : LDiagram) (hid : (L.base.nodes.map (·.id)).Nodup) (E : Env)
    (ks : ℕ → ℕ) (σ : ℕ → List ℕ → ℕ) : L.evalL E ks σ =
      ∑ x : (k : Fin (L.base.dlabs ks).length) →
          Fin (E.dimv (L.base.portDim (dport (L.base.dlabs ks)[k]))),
        if L.pinsL ks (onLabels (L.base.dlabs ks) (slotsD σ) fun k => x k) then
          L.prodL E ks (onLabels (L.base.dlabs ks) (slotsD σ) fun k => x k) else 0 :=
  sumOver_labels _ _ _ (Diagram.dlabs_nodup L.base ks (DBridge.legs_nodup L.base hid)) _

/-! ## The matrix of a network -/

/-- The matrix of `N`: row the values of the labels `rows`, column those of `cols`. -/
noncomputable def netMat (E : Env) (N : Net) (rows cols : List ℕ) :
    Matrix ((k : Fin rows.length) → Fin (labDim E rows[k]))
      ((k : Fin cols.length) → Fin (labDim E cols[k])) ℂ :=
  Matrix.of fun o i => eval E N (onLabels rows (onLabels cols (fun _ => 0) fun k => i k) fun k => o k)

/-- Every label is summed or on the boundary. -/
def Net.Closed (N : Net) : Prop := ∀ l ∈ labelsOf N.nodes, l ∈ N.int ∨ l ∈ N.bnd

theorem onLabels_mem {ls : List ℕ} {σ : ℕ → ℕ} (x : Fin ls.length → ℕ) {l : ℕ} (hl : l ∈ ls) :
    ∃ k : Fin ls.length, ls[k] = l ∧ onLabels ls σ x l = x k := by
  have h := List.idxOf_lt_length_iff.2 hl
  refine ⟨⟨ls.idxOf l, h⟩, List.getElem_idxOf h, ?_⟩
  unfold onLabels
  rw [dite_eq_left h]

theorem onLabels_off {ls : List ℕ} {σ : ℕ → ℕ} (x : Fin ls.length → ℕ) {l : ℕ} (hl : l ∉ ls) :
    onLabels ls σ x l = σ l := by
  unfold onLabels
  rw [dite_eq_right fun h => hl (List.idxOf_lt_length_iff.1 h)]

theorem eval_net_congr (E : Env) (N : Net) (hc : N.Closed) (σ σ' : ℕ → ℕ)
    (h : ∀ l ∈ N.bnd, σ l = σ' l) : eval E N σ = eval E N σ' :=
  sumOver_ext _ _ _ _ (prodVal_reads E N.nodes) σ σ' fun l hl hn => h l ((hc l hl).resolve_left hn)

theorem Equal_iff_netMat {E : Env} {s₁ s₂ : ℂ} {N₁ N₂ : Net} {rows cols : List ℕ}
    (hr : N₁.bnd.Perm (rows ++ cols)) (hp : N₁.bnd.Perm N₂.bnd) (h₁ : N₁.Closed)
    (h₂ : N₂.Closed) :
    Equal E s₁ N₁ s₂ N₂ ↔ s₁ • netMat E N₁ rows cols = s₂ • netMat E N₂ rows cols := by
  constructor
  · rintro ⟨-, h⟩
    ext o i
    refine h _ fun l hl => ?_
    by_cases hm : l ∈ rows
    · obtain ⟨k, hk, e⟩ := onLabels_mem (σ := onLabels cols (fun _ => 0) fun k => (i k : ℕ))
        (fun k => (o k : ℕ)) hm
      rw [e, ← hk]; exact (o k).2
    · have hm' := (List.mem_append.1 (hr.mem_iff.1 hl)).resolve_left hm
      obtain ⟨k, hk, e⟩ := onLabels_mem (σ := fun _ => 0) (fun k => (i k : ℕ)) hm'
      rw [onLabels_off _ hm, e, ← hk]; exact (i k).2
  · intro h
    refine ⟨hp, fun σ hσ => ?_⟩
    let o : (k : Fin rows.length) → Fin (labDim E rows[k]) := fun k =>
      ⟨σ rows[k], hσ _ (hr.mem_iff.2 (List.mem_append_left _ (List.getElem_mem k.2)))⟩
    let i : (k : Fin cols.length) → Fin (labDim E cols[k]) := fun k =>
      ⟨σ cols[k], hσ _ (hr.mem_iff.2 (List.mem_append_right _ (List.getElem_mem k.2)))⟩
    have hs : ∀ l ∈ N₁.bnd, σ l =
        onLabels rows (onLabels cols (fun _ => 0) fun k => (i k : ℕ)) (fun k => (o k : ℕ)) l := by
      intro l hl
      by_cases hm : l ∈ rows
      · obtain ⟨k, hk, e⟩ := onLabels_mem (σ := onLabels cols (fun _ => 0) fun k => (i k : ℕ))
          (fun k => (o k : ℕ)) hm
        rw [e, ← hk]
      · have hm' := (List.mem_append.1 (hr.mem_iff.1 hl)).resolve_left hm
        obtain ⟨k, hk, e⟩ := onLabels_mem (σ := fun _ => 0) (fun k => (i k : ℕ)) hm'
        rw [onLabels_off _ hm, e, ← hk]
    rw [eval_net_congr E N₁ h₁ _ _ hs,
      eval_net_congr E N₂ h₂ _ _ fun l hl => hs l (hp.mem_iff.2 hl)]
    exact congrFun (congrFun h o) i

end ArchytasZX
