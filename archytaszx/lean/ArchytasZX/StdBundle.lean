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
linked digit sum of Linked.lean as a plain sum.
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

end ArchytasZX
