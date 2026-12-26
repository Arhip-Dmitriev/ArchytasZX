/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdOpen

/-!
# Phaseless `1 -> 1` spiders inside a diagram

`eval_dropAt`: a phaseless `1 -> 1` spider taken away, its two wires made one, keeps the entry.
`eval_thinAll`: a list of them, on the boundary or not.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {X : Diagram}

/-- `P` at `a`. -/
def sub (a P r : Port) : Port := if r = a then P else r

/-- `X` without the spider with the legs `e.1`, `e.2`: the port wired to `e.2` takes the place of
`e.1`. A spider whose legs are wired to each other, or whose leg `e.2` is on the boundary, stays. -/
def dropAt (X : Diagram) (e : Port × Port) : Diagram :=
  match X.partner e.2 with
  | none => X
  | some P => if P = e.1 then X else
    { X with
      nodes := X.nodes.filter fun n => !decide (n.id = e.1.node)
      wires := (X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2)).map fun w =>
        (sub e.1 P w.1, sub e.1 P w.2)
      outs := X.outs.map (sub e.1 P)
      ins := X.ins.map (sub e.1 P) }

/-- `e` is the two legs of a phaseless `1 -> 1` spider or identity. -/
def Thin (X : Diagram) (e : Port × Port) : Prop :=
  (X.nodes.filter (fun n => decide (n.id = e.1.node)) =
      [⟨e.1.node, .Z, X.portDim e.1, 0, [X.portDim e.1], [X.portDim e.1]⟩] ∨
    X.nodes.filter (fun n => decide (n.id = e.1.node)) =
      [⟨e.1.node, .I, X.portDim e.1, 0, [X.portDim e.1], [X.portDim e.1]⟩]) ∧
  e.1 = ⟨e.1.node, e.1.out, 0⟩ ∧ e.2 = ⟨e.1.node, !e.1.out, 0⟩

instance (X : Diagram) (e : Port × Port) : Decidable (X.Thin e) := by unfold Thin; infer_instance

/-- The wire of a port is one. -/
theorem Good.wire_one (hX : X.Good) {q : Port} {v v' : Port × Port} (hv : v ∈ X.wires)
    (hv' : v' ∈ X.wires) (h : v.1 = q ∨ v.2 = q) (h' : v'.1 = q ∨ v'.2 = q) : v = v' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv'
  have h1 := DBridge.locate_wire X hX.nodup i hi q h
  rw [DBridge.locate_wire X hX.nodup j hj q h'] at h1
  have : j = i := by simpa using h1
  subst this
  rfl

/-- No port is on the boundary and on a wire. -/
theorem Good.bnd_wire (hX : X.Good) {q : Port} {v : Port × Port} (hv : v ∈ X.wires)
    (hq : q ∈ X.bnd) : v.1 ≠ q ∧ v.2 ≠ q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  have h2 := DBridge.locate_bnd X hX.nodup j hj
  constructor <;> intro h
  · have h1 := DBridge.locate_wire X hX.nodup i hi _ (.inl h)
    rw [h2] at h1
    simp at h1
  · have h1 := DBridge.locate_wire X hX.nodup i hi _ (.inr h)
    rw [h2] at h1
    simp at h1

/-- On the boundary it is `dropEnd`. -/
theorem dropAt_bnd (hX : X.Good) {e : Port × Port} (hb : e.1 ∈ X.bnd) :
    X.dropAt e = X.dropEnd e := by
  unfold dropAt dropEnd
  cases hp : X.partner e.2 with
  | none => rfl
  | some P =>
    obtain ⟨w, hw, hwe⟩ := partner_mem hp
    have hP : P ≠ e.1 := by
      rintro rfl
      have := hX.bnd_wire hw hb
      rcases hwe with ⟨-, h⟩ | ⟨-, h⟩
      exacts [this.2 h, this.1 h]
    have hm : (X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2)).map (fun w =>
        (sub e.1 P w.1, sub e.1 P w.2)) = X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2) := by
      refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
      have := hX.bnd_wire (List.mem_filter.1 hv).1 hb
      simp [sub, this.1, this.2]
    simp only [if_neg hP, hm]
    rfl

/-- A spider between two wires taken away keeps the entry. -/
theorem eval_dropMid (hX : X.Good) (ht : X.Typed) {e : Port × Port} (he : X.Thin e)
    (hb : e.1 ∉ X.bnd) (E : Env) (hφ : ∀ j, E.phase 0 j = 0) : Drop E X (X.dropAt e) := by
  cases hp : X.partner e.2 with
  | none =>
    have : X.dropAt e = X := by unfold dropAt; rw [hp]
    rw [this]
    exact ⟨hX, ht, rfl, fun _ _ => rfl⟩
  | some P =>
  by_cases hPe : P = e.1
  · have : X.dropAt e = X := by unfold dropAt; rw [hp]; exact if_pos hPe
    rw [this]
    exact ⟨hX, ht, rfl, fun _ _ => rfl⟩
  obtain ⟨hnode, he1, he2⟩ := he
  set x := e.1.node with hx
  set d := X.portDim e.1 with hd
  obtain ⟨kd, hkd, hf⟩ : ∃ kd : Kind, (kd = .Z ∨ kd = .I) ∧
      X.nodes.filter (fun n => decide (n.id = x)) = [⟨x, kd, d, 0, [d], [d]⟩] :=
    hnode.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  set sp : DNode := ⟨x, kd, d, 0, [d], [d]⟩ with hsp
  obtain ⟨w, hw, hwe⟩ := partner_mem hp
  have hwt : w.1 = e.2 ∨ w.2 = e.2 := hwe.imp (·.1) (·.1)
  have hwP : w.1 = P ∨ w.2 = P := hwe.symm.imp (·.2) (·.2)
  have hwq : ∀ q, (w.1 = q ∨ w.2 = q) → q = e.2 ∨ q = P := by
    rintro q (h | h) <;> rcases hwe with ⟨a, b⟩ | ⟨a, b⟩
    exacts [.inl (h.symm.trans a), .inr (h.symm.trans b), .inr (h.symm.trans b), .inl (h.symm.trans a)]
  set R := X.wires.erase w with hR
  set s : Port × Port → Port × Port := fun v => (sub e.1 P v.1, sub e.1 P v.2) with hs
  set Y := X.dropAt e with hY
  have hYe : Y = { X with
      nodes := X.nodes.filter fun n => !decide (n.id = e.1.node)
      wires := (X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2)).map s
      outs := X.outs.map (sub e.1 P)
      ins := X.ins.map (sub e.1 P) } := by
    rw [hY]; unfold dropAt; rw [hp]; exact if_neg hPe
  have yN : Y.nodes = X.nodes.filter fun n => !decide (n.id = x) := by rw [hYe]
  have sb : ∀ r, r ≠ e.1 → sub e.1 P r = r := fun r h => if_neg h
  have sa : sub e.1 P e.1 = P := if_pos rfl
  have yB : Y.bnd = X.bnd := by
    have h1 : ∀ l : List Port, (∀ r ∈ l, r ∈ X.bnd) → l.map (sub e.1 P) = l := fun l hl =>
      (List.map_congr_left fun r hr => sb r fun h => hb (h ▸ hl r hr)).trans (List.map_id _)
    rw [hYe]
    show X.outs.map (sub e.1 P) ++ X.ins.map (sub e.1 P) = X.outs ++ X.ins
    rw [h1 _ fun r hr => List.mem_append_left _ hr, h1 _ fun r hr => List.mem_append_right _ hr]
  have hW : X.wires.Perm (w :: R) := List.perm_cons_erase hw
  have hRm : ∀ {v}, v ∈ R → v ∈ X.wires := fun h => List.mem_of_mem_erase h
  have hRw : ∀ {v}, v ∈ R → v ≠ w := fun h h' => hX.wires_nodup.not_mem_erase (h' ▸ h)
  have yW : Y.wires = R.map s := by
    rw [hYe, hR, hX.wires_nodup.erase_eq_filter]
    refine congrArg (List.map s) (List.filter_congr fun v hv => ?_)
    by_cases h : v = w
    · subst h; simp [hwt]
    · have : ¬ (v.1 = e.2 ∨ v.2 = e.2) := fun h' => h (hX.wire_one hv hw h' hwt)
      simp [this, h]
  have hN : X.nodes.Perm (sp :: Y.nodes) := by
    have := List.filter_append_perm (fun n : DNode => decide (n.id = x)) X.nodes
    rw [hf, ← yN] at this
    exact this.symm
  have hspm : sp ∈ X.nodes := hN.mem_iff.2 List.mem_cons_self
  have legx : ∀ p ∈ X.legs, p.node = x → p = e.1 ∨ p = e.2 := by
    intro p hp' hpx
    obtain ⟨n, hn, hpn⟩ := List.mem_flatMap.1 hp'
    have hnx : n.id = x := by
      rcases List.mem_append.1 hpn with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;>
        exact hpx
    have : n = sp := by
      have : n ∈ X.nodes.filter fun n => decide (n.id = x) := List.mem_filter.2 ⟨hn, by simpa⟩
      rw [hf] at this
      exact List.mem_singleton.1 this
    subst this
    have hpp : p = ⟨x, true, 0⟩ ∨ p = ⟨x, false, 0⟩ := by
      simpa [DNode.legs, sp] using hpn
    cases ho : e.1.out <;> rw [ho] at he1 he2 <;> rcases hpp with rfl | rfl
    exacts [.inr he2.symm, .inl he1.symm, .inl he1.symm, .inr he2.symm]
  have legs_of : ∀ {p : Port}, (p ∈ X.bnd ∨ ∃ v ∈ X.wires, v.1 = p ∨ v.2 = p) → p ∈ X.legs :=
    fun h => hX.2.mem_iff.1 (mem_ends.2 h)
  have hPx : P.node ≠ x := fun h => by
    rcases legx P (legs_of (.inr ⟨w, hw, hwP⟩)) h with h | h
    · exact hPe h
    · have := hX.nodup
      unfold DBridge.ends at this
      have := (List.nodup_flatMap.1 (List.nodup_append.1 this).2.1).1 w hw
      have hww : w.1 ≠ w.2 := by simpa using this
      rcases hwe with ⟨a, b⟩ | ⟨a, b⟩
      exacts [hww (a.trans (h.symm.trans b.symm)), hww (b.trans (h.trans a.symm))]
  obtain ⟨v0, hv0, h0⟩ : ∃ v ∈ X.wires, v.1 = e.1 ∨ v.2 = e.1 := by
    have : e.1 ∈ X.legs := by
      refine List.mem_flatMap.2 ⟨sp, hspm, ?_⟩
      rw [he1]
      cases e.1.out <;> simp [DNode.legs, sp]
    exact (mem_ends.1 (hX.2.mem_iff.2 this)).resolve_left hb
  have hv0w : v0 ≠ w := fun h => by
    have h12 : e.1 ≠ e.2 := fun h => by
      have := congrArg Port.out h
      rw [he2] at this
      simp at this
    rcases hwq e.1 (h ▸ h0) with h | h
    exacts [h12 h, hPe h.symm]
  have hv0R : v0 ∈ R := (List.mem_erase_of_ne hv0w).2 hv0
  have hPd : X.portDim P = d := by
    have h2 : X.portDim e.2 = d := by
      rw [he2]
      refine (portDim_leg hX.1 hspm _ 0).trans ?_
      split_ifs <;> rfl
    have := ht w hw
    rcases hwe with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this
    exacts [this.symm.trans h2, this.trans h2]
  have yP : ∀ p : Port, p.node ≠ x → Y.portDim p = X.portDim p := fun p h => portDim_drop x h yN
  have hbx : ∀ r ∈ X.bnd, r.node ≠ x := fun r hr h => by
    rcases legx r (legs_of (.inl hr)) h with h | h
    · exact hb (h ▸ hr)
    · rcases hwt with h' | h'
      · exact (hX.bnd_wire hw hr).1 (h'.trans h.symm)
      · exact (hX.bnd_wire hw hr).2 (h'.trans h.symm)
  have yS : ∀ v ∈ R, ∀ q, (v.1 = q ∨ v.2 = q) → Y.portDim (sub e.1 P q) = X.portDim q := by
    intro v hv q hq
    by_cases h : q = e.1
    · rw [h, sa, yP P hPx, hPd]
    · rw [sb q h]
      refine yP q fun h' => ?_
      rcases legx q (legs_of (.inr ⟨v, hRm hv, hq⟩)) h' with h'' | h''
      · exact h h''
      · exact hRw hv (hX.wire_one (hRm hv) hw (h'' ▸ hq) hwt)
  have yL : Y.legs.length + 2 = X.legs.length := by
    unfold legs
    rw [(hN.flatMap_right _).length_eq]
    simp only [List.flatMap_cons, List.length_append, DNode.legs, sp, List.length_map,
      List.length_range, List.length_singleton]
    omega
  have gY : Y.Good := by
    refine good_of_count ?_ (fun p hp' => ?_) ?_
    · have := (hN.map (·.id)).nodup_iff.1 hX.1
      rw [List.map_cons, List.nodup_cons] at this
      exact this.2
    · obtain ⟨n, hn, hpn⟩ := List.mem_flatMap.1 hp'
      have hn' := yN ▸ hn
      have hpx : p.node ≠ x := by
        have h1 : n.id ≠ x := by simpa using (List.mem_filter.1 hn').2
        rcases List.mem_append.1 hpn with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;>
          exact h1
      have p1 : p ≠ e.1 := fun h => hpx (h ▸ rfl)
      have p2 : p ≠ e.2 := fun h => hpx (by rw [h, he2])
      have hpX : p ∈ X.legs := List.mem_flatMap.2 ⟨n, (List.mem_filter.1 hn').1, hpn⟩
      rw [mem_ends, yB]
      rcases mem_ends.1 (hX.2.mem_iff.2 hpX) with h | ⟨v, hv, h⟩
      · exact .inl h
      · refine .inr ?_
        rw [yW]
        by_cases hvw : v = w
        · have hpP : p = P := (hwq p (hvw ▸ h)).resolve_left p2
          refine ⟨s v0, List.mem_map_of_mem hv0R, ?_⟩
          rw [hpP]
          rcases h0 with h' | h'
          · exact .inl (by show sub e.1 P v0.1 = P; rw [h', sa])
          · exact .inr (by show sub e.1 P v0.2 = P; rw [h', sa])
        · refine ⟨s v, List.mem_map_of_mem ((List.mem_erase_of_ne hvw).2 hv), ?_⟩
          rcases h with h | h
          · exact .inl (by show sub e.1 P v.1 = p; rw [h, sb p p1])
          · exact .inr (by show sub e.1 P v.2 = p; rw [h, sb p p1])
    · have h1 := length_ends X
      rw [hX.2.length_eq, hW.length_eq, List.length_cons] at h1
      rw [yB, yW, List.length_map]
      omega
  refine ⟨gY, fun v hv => ?_, ?_, fun σ _ => ?_⟩
  · rw [yW] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact (yS u hu _ (.inl rfl)).trans ((ht u (hRm hu)).trans (yS u hu _ (.inr rfl)).symm)
  · unfold bdims
    rw [yB]
    exact List.map_congr_left fun r hr => yP r (hbx r hr)
  · obtain ⟨j0, hj0, e0⟩ := List.mem_iff_getElem.1 hv0R
    let b0 : Fin R.length → ℕ := fun j => E.dimv (X.portDim R[j].1)
    let F : ((j : Fin R.length) → Fin (b0 j)) → ℂ := fun y =>
      Y.prodAt E σ (ext0 fun j => (y j : ℕ))
    have hd0 : b0 ⟨j0, hj0⟩ = E.dimv d := by
      show E.dimv (X.portDim R[j0].1) = _
      rw [e0]
      rcases h0 with h | h
      · rw [h, hd]
      · rw [ht v0 hv0, h, hd]
    have keyY : Y.eval E σ = ∑ y, F y := by
      refine eval_index gY E (fun j => s R[j]) ?_ (fun v => ?_) b0 (fun j => ?_) σ F
        fun y g hg hb' => ?_
      · rw [yW, List.length_map, Fintype.card_fin]
      · rw [yW, List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
          exact ⟨⟨j, hj⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨_, List.getElem_mem j.2, rfl⟩
      · exact congrArg E.dimv (yS _ (List.getElem_mem j.2) _ (.inl rfl))
      · refine prod_eq_prodAt gY E g _ _ hb' fun j hj => ?_
        have hj' : j < R.length := by simpa [yW] using hj
        have := hg ⟨j, hj'⟩
        simpa [yW, ext0, hj'] using this
    let b : Option (Fin R.length) → ℕ := fun i => i.elim (E.dimv d) b0
    let en : Option (Fin R.length) → Port × Port := fun i => i.elim w fun j => R[j]
    have keyX : X.eval E σ = ∑ y : (i : Option (Fin R.length)) → Fin (b i),
        if (y none : ℕ) = y (some ⟨j0, hj0⟩) then F (fun j => y (some j)) else 0 := by
      refine eval_index hX E en ?_ (fun v => ?_) b (fun i => ?_) σ _ fun y g hg hb' => ?_
      · rw [hW.length_eq]
        simp
      · rw [hW.mem_iff, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact ⟨none, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
            exact ⟨some ⟨j, hj⟩, rfl⟩
        · rintro ⟨_ | j, rfl⟩
          exacts [.inl rfl, .inr (List.getElem_mem j.2)]
      · cases i with
        | none =>
          refine congrArg E.dimv ?_
          show X.portDim w.1 = d
          rcases hwP with h | h
          · rw [h, hPd]
          · rw [ht w hw, h, hPd]
        | some j => rfl
      · have gw := hg none
        have g0 := hg (some ⟨j0, hj0⟩)
        have g1 : g e.1 = y (some ⟨j0, hj0⟩) := by
          have g0' : g v0.1 = y (some ⟨j0, hj0⟩) ∧ g v0.2 = y (some ⟨j0, hj0⟩) := by
            rw [← e0]; exact g0
          rcases h0 with h | h <;> rw [← h]
          exacts [g0'.1, g0'.2]
        have g2 : g e.2 = y none := by
          rcases hwt with h | h <;> rw [← h]
          exacts [gw.1, gw.2]
        have gP : g P = y none := by
          rcases hwP with h | h <;> rw [← h]
          exacts [gw.1, gw.2]
        rw [(hN.map _).prod_eq, List.map_cons, List.prod_cons]
        have hv : val E id (sp.node g) = if (y none : ℕ) = y (some ⟨j0, hj0⟩) then 1 else 0 := by
          have hy : (y none : ℕ) < E.dimv d := (y none).2
          have hr : (y (some ⟨j0, hj0⟩) : ℕ) < E.dimv d := hd0 ▸ (y (some ⟨j0, hj0⟩)).2
          cases ho : e.1.out <;> rw [ho] at he1 he2
          · rw [show sp.node g = ⟨kd, [g e.2], [g e.1], d, 0⟩ by rw [he1, he2]; rfl, g1, g2]
            exact val_one_one E hφ hkd d _ _ hy
          · rw [show sp.node g = ⟨kd, [g e.1], [g e.2], d, 0⟩ by rw [he1, he2]; rfl, g1, g2,
              val_one_one E hφ hkd d _ _ hr]
            simp only [eq_comm]
        rw [hv]
        split_ifs with h
        · rw [one_mul]
          refine prod_eq_prodAt gY E g _ _ (fun i hi => ?_) fun j hj => ?_
          · have hi' : i < X.bnd.length := by simpa [yB] using hi
            simp only [yB]
            exact hb' i hi'
          · have hj' : j < R.length := by simpa [yW] using hj
            have hgj : g R[j].1 = y (some ⟨j, hj'⟩) ∧ g R[j].2 = y (some ⟨j, hj'⟩) :=
              hg (some ⟨j, hj'⟩)
            have hq : ∀ q, g q = y (some ⟨j, hj'⟩) → g (sub e.1 P q) = y (some ⟨j, hj'⟩) := by
              intro q hq
              by_cases h' : q = e.1
              · rw [h', sa, gP, h, ← g1, ← h', hq]
              · rw [sb q h', hq]
            simp only [yW, List.getElem_map, ext0, hj', dite_true]
            exact ⟨hq _ hgj.1, hq _ hgj.2⟩
        · rw [zero_mul]
    rw [keyX, keyY, ← (Equiv.piOptionEquivProd (β := fun i => Fin (b i))).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hr : (y ⟨j0, hj0⟩ : ℕ) < E.dimv d := hd0 ▸ (y ⟨j0, hj0⟩).2
    rw [Finset.sum_eq_single (⟨y ⟨j0, hj0⟩, hr⟩ : Fin (b none))]
    · exact (if_pos (show (y ⟨j0, hj0⟩ : ℕ) = y ⟨j0, hj0⟩ from rfl)).symm
    · intro v _ hv
      exact if_neg fun h => hv (Fin.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A phaseless `1 -> 1` spider taken away keeps the entry. -/
theorem eval_dropAt (hX : X.Good) (ht : X.Typed) {e : Port × Port} (he : X.Thin e) (E : Env)
    (hφ : ∀ j, E.phase 0 j = 0) : Drop E X (X.dropAt e) := by
  by_cases hb : e.1 ∈ X.bnd
  · rw [dropAt_bnd hX hb]
    exact eval_dropEnd hX ht ⟨he.1, hb, he.2⟩ E hφ
  · exact eval_dropMid hX ht he hb E hφ

theorem Thin.keep {e e' : Port × Port} (h : X.Thin e') (hne : e'.1.node ≠ e.1.node) :
    (X.dropAt e).Thin e' := by
  unfold dropAt
  cases hp : X.partner e.2 with
  | none => exact h
  | some P =>
    by_cases hP : P = e.1
    · simpa only [if_pos hP] using h
    · simp only [if_neg hP]
      have hf : (X.nodes.filter fun n => !decide (n.id = e.1.node)).filter
          (fun n => decide (n.id = e'.1.node)) = X.nodes.filter fun n => decide (n.id = e'.1.node) := by
        rw [List.filter_filter]
        refine List.filter_congr fun n _ => ?_
        by_cases hn : n.id = e'.1.node
        · simp [hn, hne]
        · simp [hn]
      unfold Thin
      rw [portDim_drop (X := X) e.1.node hne rfl]
      exact ⟨by simpa only [hf] using h.1, h.2⟩

/-- The legs of the spider `x`, first the output. -/
def thinLegs (x : ℕ) : Port × Port := (⟨x, true, 0⟩, ⟨x, false, 0⟩)

/-- `X` without the spider `x`, taken away at whichever leg has a wire. -/
def thin (X : Diagram) (x : ℕ) : Diagram :=
  if X.partner ⟨x, false, 0⟩ = none then X.dropAt (thinLegs x).swap else X.dropAt (thinLegs x)

/-- `thin` at each entry in turn. -/
def thinAll (X : Diagram) (xs : List ℕ) : Diagram := xs.foldl thin X

/-- `x` is a phaseless `1 -> 1` spider or identity. -/
def IsThin (X : Diagram) (x : ℕ) : Prop := X.Thin (thinLegs x) ∧ X.Thin (thinLegs x).swap

instance (X : Diagram) (x : ℕ) : Decidable (X.IsThin x) := by unfold IsThin; infer_instance

theorem eval_thin (hX : X.Good) (ht : X.Typed) {x : ℕ} (h : X.IsThin x) (E : Env)
    (hφ : ∀ j, E.phase 0 j = 0) : Drop E X (X.thin x) := by
  unfold thin
  split_ifs
  exacts [eval_dropAt hX ht h.2 E hφ, eval_dropAt hX ht h.1 E hφ]

theorem IsThin.keep {x y : ℕ} (h : X.IsThin y) (hne : y ≠ x) : (X.thin x).IsThin y := by
  unfold thin
  split_ifs
  exacts [⟨h.1.keep hne, h.2.keep hne⟩, ⟨h.1.keep hne, h.2.keep hne⟩]

/-- Phaseless `1 -> 1` spiders taken away keep the entry. -/
theorem eval_thinAll (E : Env) (hφ : ∀ j, E.phase 0 j = 0) : ∀ (xs : List ℕ) {X : Diagram},
    X.Good → X.Typed → (∀ x ∈ xs, X.IsThin x) → xs.Nodup → Drop E X (X.thinAll xs)
  | [], _, hX, ht, _, _ => ⟨hX, ht, rfl, fun _ _ => rfl⟩
  | x :: xs, X, hX, ht, h, hn => by
    rw [List.nodup_cons] at hn
    have h1 := eval_thin hX ht (h x List.mem_cons_self) E hφ
    have h2 := eval_thinAll E hφ xs h1.good h1.typed (fun y hy =>
      (h y (List.mem_cons_of_mem _ hy)).keep fun e => hn.1 (e ▸ hy)) hn.2
    refine ⟨h2.good, h2.typed, h2.bdims.trans h1.bdims, fun σ hσ => ?_⟩
    refine (h2.eval σ fun i hi => ?_).trans (h1.eval σ hσ)
    rw [h1.bdims]
    refine hσ i ?_
    have := congrArg List.length h1.bdims
    simp only [bdims, List.length_map] at this
    omega

end Diagram

end ArchytasZX
