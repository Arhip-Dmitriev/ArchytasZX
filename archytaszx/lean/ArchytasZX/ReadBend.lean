/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.

`evalD_bent`: a wire outside the boxes cut by a phaseless Z spider with two inputs.
-/
import ArchytasZX.StdExpand
import ArchytasZX.Weights
import ArchytasZX.StdMeaning
import ArchytasZX.LinkedSlide

namespace ArchytasZX

open Finset

namespace Diagram

/-- `D'` is `D` with the wire `(p, q)` cut by the Z spider `x`; `W` the other wires. -/
structure Bent (D D' : Diagram) (x d : ℕ) (p q : Port) (W : List (Port × Port)) : Prop where
  nodes : D'.nodes.Perm (⟨x, .Z, d, 0, [], [d, d]⟩ :: D.nodes)
  wires : D.wires.Perm ((p, q) :: W)
  wires' : D'.wires.Perm ((p, ⟨x, false, 0⟩) :: (q, ⟨x, false, 1⟩) :: W)
  bnd : D'.bnd = D.bnd
  legs : ∀ r ∈ D.legs, D'.legChain r = D.legChain r ∧ D'.tail r = D.tail r ∧ D'.portDim r = D.portDim r
  chain : ∀ n ∈ D.nodes, D'.nodeChain n.id = D.nodeChain n.id
  out : D.legChain p = [] ∧ D.legChain q = [] ∧ D.portDim p = d ∧ D.portDim q = d
  own : D'.nodeChain x = [] ∧ D'.tail ⟨x, false, 0⟩ = [] ∧ D'.tail ⟨x, false, 1⟩ = []

variable {D D' : Diagram} {x d : ℕ} {p q : Port} {W : List (Port × Port)}

private theorem cidx_nil (ks : ℕ → ℕ) : cidx ks [] = [[]] := by simp [cidx]

theorem Bent.range (H : Bent D D' x d p q W) (hW : WF D) (E : Env) (ks : ℕ → ℕ) (σ : ℕ → List ℕ → ℕ)
    (hσ : ∀ i (hi : i < D'.bnd.length), ∀ t ∈ cidx ks (D'.legChain D'.bnd[i]),
      σ i t < E.dimv (D'.portDim D'.bnd[i])) :
    ∀ i (hi : i < D.bnd.length), ∀ t ∈ cidx ks (D.legChain D.bnd[i]), σ i t < E.dimv (D.portDim D.bnd[i]) := by
  intro i hi t ht
  have hi' : i < D'.bnd.length := H.bnd.symm ▸ hi
  have e : D'.bnd[i] = D.bnd[i] := by simp only [H.bnd]
  obtain ⟨l1, -, l3⟩ := H.legs _ (bnd_legs hW (List.getElem_mem hi))
  have := hσ i hi' t (by rw [e, l1]; exact ht)
  rwa [e, l3] at this

/-- The cut wire has the value of the wire. -/
theorem evalD_bent (H : Bent D D' x d p q W) (hW : WF D) (hW' : WF D') (E : Env) (ks : ℕ → ℕ)
    (h0 : ∀ j, ex (E.phase 0 j) = 1) (σ : ℕ → List ℕ → ℕ)
    (hσ' : ∀ i (hi : i < D'.bnd.length), ∀ t ∈ cidx ks (D'.legChain D'.bnd[i]),
      σ i t < E.dimv (D'.portDim D'.bnd[i])) :
    D'.evalD E ks σ = D.evalD E ks σ := by
  have hσ := H.range hW E ks σ hσ'
  have hpq : (p, q) ∈ D.wires := H.wires.mem_iff.2 (by simp)
  have hp' : (p, (⟨x, false, 0⟩ : Port)) ∈ D'.wires := H.wires'.mem_iff.2 (by simp)
  have hq' : (q, (⟨x, false, 1⟩ : Port)) ∈ D'.wires := H.wires'.mem_iff.2 (by simp)
  have hWD : ∀ w ∈ W, w ∈ D.wires := fun w hw => H.wires.mem_iff.2 (by simp [hw])
  have hWD' : ∀ w ∈ W, w ∈ D'.wires := fun w hw => H.wires'.mem_iff.2 (by simp [hw])
  obtain ⟨-, -, lp, lq⟩ := wire_not_bnd hW hpq
  obtain ⟨cp, cq, dp, dq⟩ := H.out
  have cp' : D'.legChain p = [] := by rw [(H.legs p lp).1, cp]
  have cq' : D'.legChain q = [] := by rw [(H.legs q lq).1, cq]
  have nil_ : ([] : List ℕ) ∈ cidx ks [] := by simp [cidx]
  rw [evalD_pin hW E ks σ hσ, evalD_pin hW' E ks σ hσ']
  let R : List ℕ := W.flatMap fun w => (cidx ks (D.legChain w.1)).map (dlab w.1)
  have r1 : (D.wdl ks).Perm (dlab p [] :: R) := by
    refine (H.wires.flatMap_right _).trans ?_
    simp [R, cp, cidx_nil]
  have r2 : (D'.wdl ks).Perm (dlab p [] :: dlab q [] :: R) := by
    refine (H.wires'.flatMap_right _).trans ?_
    have : (W.flatMap fun w => (cidx ks (D'.legChain w.1)).map (dlab w.1)) = R :=
      List.flatMap_congr fun w hw => by rw [(H.legs _ (wire_not_bnd hW (hWD w hw)).2.2.1).1]
    simp [cp', cq', this, cidx_nil]
  have n2 : (dlab p [] :: dlab q [] :: R).Nodup := r2.nodup_iff.1
    (List.nodup_append.1 ((dlabs_perm hW' ks).nodup_iff.1
      (dlabs_nodup D' ks (legs_nodup_of D' hW'.ids)))).1
  obtain ⟨n3, n4⟩ := List.nodup_cons.1 n2
  obtain ⟨n5, -⟩ := List.nodup_cons.1 n4
  have npq : dlab p [] ≠ dlab q [] := fun h => n3 (by simp [h])
  have npR : dlab p [] ∉ R := fun h => n3 (by simp [h])
  have hdim : ∀ l ∈ R, E.dimv (D'.portDim (dport l)) = E.dimv (D.portDim (dport l)) := by
    intro l hl
    obtain ⟨w, hw, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
    rw [dport_dlab, (H.legs _ (wire_not_bnd hW (hWD w hw)).2.2.1).2.2]
  rw [sumOver_perm _ r1, sumOver_perm _ r2]
  show ∑ a ∈ range (E.dimv (D'.portDim (dport (dlab p [])))), ∑ b ∈ range (E.dimv (D'.portDim (dport (dlab q [])))),
      sumOver _ R (fun τ => D'.prodD E ks (D'.pv ks τ))
        (Function.update (Function.update (slotsD σ) (dlab p []) a) (dlab q []) b) =
    ∑ a ∈ range (E.dimv (D.portDim (dport (dlab p [])))),
      sumOver _ R (fun τ => D.prodD E ks (D.pv ks τ)) (Function.update (slotsD σ) (dlab p []) a)
  rw [dport_dlab, dport_dlab, (H.legs p lp).2.2, (H.legs q lq).2.2, dp, dq]
  -- the product with the spider taken out
  have key : ∀ τ, D'.prodD E ks (D'.pv ks τ) = tZ (E.dimv d) (E.phase 0) [τ (dlab p []), τ (dlab q [])] *
      (D.nodes.map fun n => ((cidx ks (D.nodeChain n.id)).map fun t =>
        val E (D'.pv ks τ) (D.dnode ks n t)).prod).prod := by
    intro τ
    have v0 : D'.pv ks τ (dlab ⟨x, false, 0⟩ []) = τ (dlab p []) :=
      pv_w2 hW' ks τ hp' (by rw [← legChain_wire hW' hp', cp']; exact nil_)
    have v1 : D'.pv ks τ (dlab ⟨x, false, 1⟩ []) = τ (dlab q []) :=
      pv_w2 hW' ks τ hq' (by rw [← legChain_wire hW' hq', cq']; exact nil_)
    unfold prodD
    rw [(H.nodes.map _).prod_eq, List.map_cons, List.prod_cons]
    refine congrArg₂ _ ?_ (congrArg List.prod (List.map_congr_left fun n hn => ?_))
    · rw [H.own.1]
      have z : D'.dnode ks ⟨x, .Z, d, 0, [], [d, d]⟩ [] =
          ⟨.Z, [], [dlab ⟨x, false, 0⟩ [], dlab ⟨x, false, 1⟩ []], d, 0⟩ := by
        simp [dnode, H.own.2.1, H.own.2.2, rcidx_nil, List.range_succ]
      simp only [cidx_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [z, val_map]
      simp only [List.map_cons, List.map_nil, v0, v1]
      rfl
    · rw [H.chain n hn]
      refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
      have side : ∀ o : Bool, ((List.range (if o then n.outs else n.ins).length).flatMap fun i =>
          (rcidx ks (D'.tail ⟨n.id, o, i⟩)).map fun s => dlab ⟨n.id, o, i⟩ (t ++ s)) =
          (List.range (if o then n.outs else n.ins).length).flatMap fun i =>
          (rcidx ks (D.tail ⟨n.id, o, i⟩)).map fun s => dlab ⟨n.id, o, i⟩ (t ++ s) := fun o =>
        List.flatMap_congr fun i hi => by
          rw [(H.legs _ (side_mem hn o i (List.mem_range.1 hi))).2.1]
      have so := side true
      have si := side false
      simp only [if_true, Bool.false_eq_true, if_false] at so si
      simp only [dnode, so, si]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  -- only the equal value of the second half counts
  have each : ∀ b, sumOver (fun l => E.dimv (D'.portDim (dport l))) R (fun τ => D'.prodD E ks (D'.pv ks τ))
      (Function.update (Function.update (slotsD σ) (dlab p []) a) (dlab q []) b) =
      if b = a then sumOver (fun l => E.dimv (D.portDim (dport l))) R
        (fun τ => D.prodD E ks (D.pv ks τ)) (Function.update (slotsD σ) (dlab p []) a) else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb
      rw [if_pos rfl, sumOver_congr_dim _ _ R hdim]
      refine sumOver_congr2 _ R _ _ _ _ fun τ τ' h1 h2 h3 _ => ?_
      have tp : τ (dlab p []) = b := by
        rw [h2 _ npR, Function.update_of_ne npq, Function.update_self]
      have tq : τ (dlab q []) = b := by rw [h2 _ n5, Function.update_self]
      have tp' : τ' (dlab p []) = b := by rw [h3 _ npR, Function.update_self]
      have sl : ∀ i t, τ (slab i t) = τ' (slab i t) := by
        intro i t
        have hR : slab i t ∉ R := fun h => by
          obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨u, -, h⟩ := List.mem_map.1 h
          exact dlab_ne_slab _ u i t h
        rw [h2 _ hR, h3 _ hR]
        rw [Function.update_of_ne (dlab_ne_slab _ _ _ _).symm, Function.update_of_ne (dlab_ne_slab _ _ _ _).symm]
      -- the values at the legs of `D`
      have pvs : ∀ r ∈ D.legs, ∀ t ∈ cidx ks (D.legChain r),
          D'.pv ks τ (dlab r t) = D.pv ks τ' (dlab r t) := by
        intro r hr t ht
        have inR : ∀ w ∈ W, ∀ t ∈ cidx ks (D.legChain w.1), dlab w.1 t ∈ R := fun w hw t ht =>
          List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨t, ht, rfl⟩⟩
        have ht' : t ∈ cidx ks (D'.legChain r) := by rw [(H.legs r hr).1]; exact ht
        rcases List.mem_append.1 (hW.perm.mem_iff.2 hr) with h | h
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
          rcases List.mem_cons.1 (H.wires.mem_iff.1 hw) with rfl | hw1
          · simp only [cp, cidx_nil, List.mem_singleton] at ht
            subst ht
            rw [pv_w1 hW' ks τ hp' (by rw [cp']; exact nil_), pv_w1 hW ks τ' hpq (by rw [cp]; exact nil_),
              tp, tp']
          · rw [pv_w1 hW' ks τ (hWD' w hw1) ht', pv_w1 hW ks τ' hw ht]
            exact h1 _ (inR w hw1 t ht)
        rcases List.mem_append.1 h with h | h
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
          rcases List.mem_cons.1 (H.wires.mem_iff.1 hw) with rfl | hw1
          · simp only [cq, cidx_nil, List.mem_singleton] at ht
            subst ht
            rw [pv_w1 hW' ks τ hq' (by rw [cq']; exact nil_), pv_w2 hW ks τ' hpq (by rw [cq]; exact nil_),
              tq, tp']
          · rw [pv_w2 hW' ks τ (hWD' w hw1) ht', pv_w2 hW ks τ' hw ht]
            exact h1 _ (inR w hw1 t (by rw [legChain_wire hW hw]; exact ht))
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
          have hi' : i < D'.bnd.length := H.bnd.symm ▸ hi
          have e : D'.bnd[i] = D.bnd[i] := by simp only [H.bnd]
          have g := pv_bnd hW' ks τ hi' (t := t) (by rw [e]; exact ht')
          rw [e] at g
          rw [g, pv_bnd hW ks τ' hi ht, sl]
      show D'.prodD E ks (D'.pv ks τ) = D.prodD E ks (D.pv ks τ')
      rw [key, tp, tq, tZ_pair (E.dimv d) (E.phase 0) (fun k _ => h0 k) b b ha, if_pos rfl, one_mul]
      unfold prodD
      refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
      refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
      have side : ∀ o : Bool, ((List.range (if o then n.outs else n.ins).length).flatMap fun i =>
          (rcidx ks (D.tail ⟨n.id, o, i⟩)).map fun s => dlab ⟨n.id, o, i⟩ (t ++ s)).map (D'.pv ks τ) =
          ((List.range (if o then n.outs else n.ins).length).flatMap fun i =>
          (rcidx ks (D.tail ⟨n.id, o, i⟩)).map fun s => dlab ⟨n.id, o, i⟩ (t ++ s)).map (D.pv ks τ') := by
        intro o
        refine List.map_congr_left fun l hl => ?_
        obtain ⟨i, hi, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
        exact pvs _ (side_mem hn o i (List.mem_range.1 hi)) _ (mem_cidx_append ks _ _ _ _ ht ((mem_rcidx ks _ _).1 hs))
      have so := side true
      have si := side false
      simp only [if_true, Bool.false_eq_true, if_false] at so si
      exact val_congr E _ _ _ so si
    · rw [if_neg hb]
      refine (sumOver_congr _ R _ (fun _ => 0) _ fun τ h _ => ?_).trans (sumOver_zero _ R _)
      have tp : τ (dlab p []) = a := by
        rw [h _ npR, Function.update_of_ne npq, Function.update_self]
      have tq : τ (dlab q []) = b := by rw [h _ n5, Function.update_self]
      rw [key, tp, tq, tZ_pair' (E.dimv d) (E.phase 0) (fun k _ => h0 k) a b ha, if_neg hb, zero_mul]
  rw [Finset.sum_congr rfl fun b _ => each b, Finset.sum_ite_eq' (range (E.dimv d)) a, if_pos (mem_range.2 ha)]

end Diagram

end ArchytasZX
