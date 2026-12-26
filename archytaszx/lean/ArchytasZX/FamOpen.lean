/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamShut

/-!
# Chain links opened

`F.clo I L` is the family `F` with the inputs `I` and the further links `L`. `eval_clo`: its entry
is the sum over one value per piece of each link of `L` of the entry of `F`, whose slots at the
ports of `L` read those values (`openVal`). `cut_linked`: `cut_diagrams` for a diagram whose box
has chain links.
-/

namespace ArchytasZX

open Finset

namespace FamDiagram

open Diagram

variable (F : FamDiagram) (n : ℕ)

/-- Values on a list in two disjoint parts. -/
def splitKeys {A B : List FWire} (d : FWire → ℕ) (hd : ∀ k ∈ B, k ∉ A) :
    ((k : {k // k ∈ A ++ B}) → Fin (d k)) ≃
      ((k : {k // k ∈ B}) → Fin (d k)) × ((k : {k // k ∈ A}) → Fin (d k)) where
  toFun x := (fun k => x ⟨k.1, List.mem_append_right _ k.2⟩, fun k => x ⟨k.1, List.mem_append_left _ k.2⟩)
  invFun p k := if h : k.1 ∈ A then p.2 ⟨k.1, h⟩ else p.1 ⟨k.1, (List.mem_append.1 k.2).resolve_left h⟩
  left_inv x := by
    funext k
    by_cases h : k.1 ∈ A <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp [hd k.1 k.2]
    · simp [k.2]

variable {F} {n} {I : List Port} {L : List FLink}

theorem keys_clo (hp : F.pairs = []) : (F.clo I L).wireKeys n = F.wireKeys n ++ pieces n L := by
  have hp' : (F.clo I L).pairs = [] := hp
  have hl : (F.clo I L).links = F.links ++ L := rfl
  have hw : (F.clo I L).base.wires = F.base.wires := rfl
  have hb : (F.clo I L).base.boxed = F.base.boxed := rfl
  unfold wireKeys pieces
  rw [hp, hp', hl, hw, hb]
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.flatMap_append,
    List.append_assoc]

theorem pieces_disj (hL : ∀ l ∈ L, l ∉ F.links) (hp : F.pairs = []) :
    ∀ k ∈ pieces n L, k ∉ F.wireKeys n := by
  intro k hk hk'
  obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
  unfold wireKeys at hk'
  rw [hp] at hk'
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_flatMap, List.mem_map] at hk'
  rcases hk' with ⟨w, -, j, -, e⟩ | ⟨l', hl', j, -, e⟩
  · cases e
  · cases e
    exact hL _ hl hl'

theorem valid_clo (h : F.FamFit) (hC : (F.clo I L).FamFit) (hp : F.pairs = []) {l : FLeg}
    (hl : F.Valid n l) : (F.clo I L).Valid n l := by
  cases l with
  | pair a j k o =>
    obtain ⟨p, hp', -⟩ := hl
    rw [hp] at hp'
    simp at hp'
  | «at» q j t => exact ⟨hC.2.2.1.mem_iff.2 (h.2.2.1.mem_iff.1 hl.1), hl.2.1, hl.2.2⟩

/-- A leg reads the same value in both, the link values split off. -/
theorem legVal_clo (h : F.FamFit) (hp : F.pairs = []) {l : FLeg}
    (hl : F.Valid n l) (σ : ℕ → ℕ) {v v' b : FWire → ℕ} (hv : ∀ k ∈ F.wireKeys n, v k = v' k)
    (hb : ∀ k ∈ pieces n L, v k = b k) :
    (F.clo I L).legVal n σ v l = F.legVal n (F.openVal n I L σ b) v' l := by
  unfold legVal
  rw [keys_clo hp, List.find?_append]
  cases hk : (F.wireKeys n).find? fun k => decide ((FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l) with
  | some k => exact hv k (List.mem_of_find?_eq_some hk)
  | none =>
    have hs : l ∈ F.slots n := by
      refine (cover h hl).resolve_right ?_
      rintro ⟨k, hk', e⟩
      exact List.find?_eq_none.1 hk k hk' (decide_eq_true e)
    have hi := List.idxOf_lt_length_iff.2 hs
    have hg : (F.slots n).getD ((F.slots n).idxOf l) (.at Port.dflt 0 0) = l := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    unfold openVal
    simp only [hg, Option.none_or]
    cases hb' : (pieces n L).find? fun k =>
        decide ((FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l) with
    | some k => exact hb k (List.mem_of_find?_eq_some hb')
    | none => rfl

/-- The entry with the links `L` as a sum over their values of the entry without them. -/
theorem eval_clo (h : F.FamFit) (hC : (F.clo I L).FamFit) (hp : F.pairs = [])
    (hL : ∀ l ∈ L, l ∉ F.links) (E : Env) (σ : ℕ → ℕ) (n : ℕ) :
    ((F.clo I L).famExpand n).eval E σ =
      ∑ b : (k : {k // k ∈ pieces n L}) → Fin (E.dimv (F.keyDim n k)),
        (F.famExpand n).eval E (F.openVal n I L σ
          (onPieces (d := fun k => E.dimv (F.keyDim n k)) n b)) := by
  have hd := pieces_disj (n := n) hL hp
  have hp' : (F.clo I L).pairs = [] := hp
  have hk : ∀ k, (F.clo I L).keyDim n k = F.keyDim n k := fun k => by cases k <;> rfl
  have e1 := eval_famExpand hC E σ n
  simp only [hp', List.zipIdx_nil, List.map_nil, List.prod_nil, mul_one] at e1
  rw [e1]
  let G : (FWire → ℕ) → ℂ := fun v => ((F.clo I L).base.nodes.map fun y =>
    ((cps n ((F.clo I L).base.boxed y.id)).map fun j =>
      val E id ((F.clo I L).nodeAt n ((F.clo I L).legVal n σ v) j y)).prod).prod
  have e2 : ∀ (K : List FWire) (d : FWire → ℕ) (hK : (F.clo I L).wireKeys n = K)
      (hdim : ∀ k, E.dimv ((F.clo I L).keyDim n k) = d k),
      ∑ x : (k : {k // k ∈ (F.clo I L).wireKeys n}) → Fin (E.dimv ((F.clo I L).keyDim n k)),
        G ((F.clo I L).onKeys n E x) =
      ∑ x : (k : {k // k ∈ K}) → Fin (d k), G fun k => if h : k ∈ K then (x ⟨k, h⟩ : ℕ) else 0 := by
    intro K d hK hdim
    obtain rfl : (fun k => E.dimv ((F.clo I L).keyDim n k)) = d := funext hdim
    subst hK
    rfl
  refine (e2 _ (fun k => E.dimv (F.keyDim n k)) (keys_clo hp) fun k => by rw [hk]).trans ?_
  rw [← (splitKeys (fun k => E.dimv (F.keyDim n k)) hd).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3 := eval_famExpand h E (F.openVal n I L σ
    (onPieces (d := fun k => E.dimv (F.keyDim n k)) n b)) n
  simp only [hp, List.zipIdx_nil, List.map_nil, List.prod_nil, mul_one] at e3
  rw [e3]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  have key : ∀ l, F.Valid n l → (F.clo I L).legVal n σ (fun k => if h : k ∈ F.wireKeys n ++ pieces n L
      then ((splitKeys (fun k => E.dimv (F.keyDim n k)) hd).symm (b, a) ⟨k, h⟩ : ℕ) else 0) l =
      F.legVal n (F.openVal n I L σ (onPieces (d := fun k => E.dimv (F.keyDim n k)) n b))
        (F.onKeys n E a) l := fun l hl => by
    refine legVal_clo h hp hl σ (fun k hk => ?_) fun k hk => ?_
    · have hk' : k ∈ F.wireKeys n ++ pieces n L := List.mem_append_left _ hk
      simp only [hk', dite_true, splitKeys, Equiv.coe_fn_symm_mk, hk, onKeys]
    · have hk' : k ∈ F.wireKeys n ++ pieces n L := List.mem_append_right _ hk
      simp only [hk', dite_true, splitKeys, Equiv.coe_fn_symm_mk, hd k hk, dite_false, hk, onPieces]
  have hs : ∀ out len, (F.clo I L).sideLegs n j y.id out len = F.sideLegs n j y.id out len :=
    fun _ _ => rfl
  refine congrArg (val E id) ?_
  unfold nodeAt
  simp only [hs]
  congr 1
  · exact List.map_congr_left fun l hl => key l (valid_side h hy hj (.inl hl))
  · exact List.map_congr_left fun l hl => key l (valid_side h hy hj (.inr hl))

/-- The boundary dimensions of a family without pairs and with plain legs. -/
theorem bdims_fit (h : F.FamFit) (hl : F.legs.isEmpty) (n : ℕ) : (F.famExpand n).bdims =
    (F.base.SL fun _ => n).map fun x => F.base.portDim (F.base.bnd.getD x.1 Port.dflt) := by
  obtain ⟨f, R⟩ := exists_read h n
  unfold bdims
  rw [R.bnd]
  unfold slots
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨h1, h2⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
  have hq := List.getElem_mem h1
  simp only [Function.comp_apply, place]
  rw [List.getD_eq_getElem _ _ h1]
  refine (R.dim_at h (mem_places_bnd hq) ?_ (by rw [one_bnd h hq]; omega)).trans ?_
  · rw [h.2.1.legChain_bnd hq, nodeChain] at h2
    cases hb : F.base.boxed F.base.bnd[x.1].node with
    | true =>
      obtain ⟨b, hb', hx⟩ := List.any_eq_true.1 hb
      rw [h.2.1.nodeBoxes hb' (of_decide_eq_true hx)] at h2
      obtain ⟨i, hi, e⟩ : ∃ i < n, x.2 = [i] := by simpa [cidx] using h2
      rw [e]
      simpa [cps] using hi
    | false =>
      rw [h.2.1.nodeBoxes_out fun b hb' hx => by
        have : F.base.boxed F.base.bnd[x.1].node = true :=
          List.any_eq_true.2 ⟨b, hb', decide_eq_true hx⟩
        rw [hb] at this
        simp at this] at h2
      have e : x.2 = [] := by simpa [cidx] using h2
      simp [cps, e]
  · unfold legDim ixAt
    rw [List.isEmpty_iff.1 hl]
    rfl

end FamDiagram

namespace Diagram

variable (C : Diagram) (L : List FLink)

/-- `C` with the links `L`, its outside legs cut to chains. -/
def cutL (c : ℕ) (r : Bool) : FamDiagram := ((C.opn L).cut c r).clo C.ins L

/-- The cut of `C` with the links open is well formed, `C` has one box with every link on it, and
the cut with the links closed is a family. -/
def LinkFit (c : ℕ) (r : Bool) (ds : List ℕ) : Prop :=
  (C.opn L).HubFit c r ds ∧ (C.boxes.length = 1 ∧ ∀ b ∈ C.boxes, b.parent = none ∧ b.ports = []) ∧
    C.EndsIn L ∧ (C.cutL L c r).FamFit ∧ (∀ l ∈ L, l ∉ ((C.opn L).cut c r).links) ∧
    (∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], C.portDim q = C.portDim l.l1 ∧
      ((C.opn L).cut c r).base.portDim q = C.portDim l.l1) ∧
    C.keySig = (C.cutL L c r).base.keySig ∧
    ∀ p ∈ C.bnd, (C.cutL L c r).base.legChain p = C.legChain p ∧
      (C.cutL L c r).base.portDim p = C.portDim p

instance (c : ℕ) (r : Bool) (ds : List ℕ) : Decidable (C.LinkFit L c r ds) := by
  unfold LinkFit; infer_instance

variable {C} {L} {c : ℕ} {r : Bool} {ds : List ℕ}

theorem SL_cutL (h : C.LinkFit L c r ds) (ks : ℕ → ℕ) : (C.cutL L c r).base.SL ks = C.SL ks := by
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := h
  have e : (C.cutL L c r).base.SDom ks = C.SDom ks := by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    have hi : i < C.bnd.length := List.mem_range.1 hi
    have := (h2 _ (List.getElem_mem hi)).1
    rw [← List.getD_eq_getElem _ Port.dflt hi] at this
    exact congrArg (fun l => (cidx ks l).map (i, ·)) this
  unfold SL
  rw [e, h1]

theorem sum_pieces {n : ℕ} {β γ : FWire → ℕ} (h : ∀ k ∈ FamDiagram.pieces n L, β k = γ k)
    (G : (FWire → ℕ) → ℂ) :
    ∑ b : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (β k), G (FamDiagram.onPieces (d := β) n b) =
      ∑ b : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (γ k),
        G (FamDiagram.onPieces (d := γ) n b) := by
  have key : ∀ δ ε : {k // k ∈ FamDiagram.pieces n L} → ℕ, δ = ε →
      ∑ b : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (δ k),
        G (fun k => if h : k ∈ FamDiagram.pieces n L then (b ⟨k, h⟩ : ℕ) else 0) =
      ∑ b : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (ε k),
        G (fun k => if h : k ∈ FamDiagram.pieces n L then (b ⟨k, h⟩ : ℕ) else 0) := by
    rintro δ _ rfl; rfl
  exact key (fun k => β k) (fun k => γ k) (funext fun k => h k k.2)

/-- `C` with the links `L` at `n` copies is its cut with them. -/
theorem cut_linked (h : C.LinkFit L c r ds) {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ) (a : ℂ) :
    DEqual E a ((C.cutL L c r).famExpand n) a ((C.linked L).famExpand n) := by
  have hSL := SL_cutL h
  obtain ⟨hH, ⟨h1, hp⟩, hL, hQ, hd, hdim, -, hb⟩ := h
  obtain ⟨b, hbx⟩ := List.length_eq_one_iff.1 h1
  have hp := hp b (by rw [hbx]; exact List.mem_singleton_self b)
  have u : Shut C L b := ⟨⟨hbx, hp.1, hp.2⟩, WF_of_WFb hH.1, fun p hp =>
    (opn_chain p).symm.trans (hH.2.2.2.1 p hp).1, hL⟩
  have hB : ((C.cutL L c r).famExpand n).bdims = ((C.linked L).famExpand n).bdims := by
    rw [FamDiagram.bdims_fit hQ rfl, u.bdims, hSL]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hi, -⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
    have e : (C.cutL L c r).base.bnd.getD x.1 Port.dflt = C.bnd[x.1] := List.getD_eq_getElem _ _ hi
    have e' : C.bnd.getD x.1 Port.dflt = C.bnd[x.1] := List.getD_eq_getElem _ _ hi
    rw [e, e']
    exact (hb _ (List.getElem_mem hi)).2
  refine ⟨hB, fun σ hσ => congrArg (a * ·) ?_⟩
  have hσ' : ((C.linked L).famExpand n).InRange E σ := inRange_of hB hσ
  have e1 := FamDiagram.eval_clo (F := (C.opn L).cut c r) (I := C.ins) (L := L)
    hH.2.2.2.2.2.2.2.2.1 hQ rfl hd E σ n
  let d : FWire → ℕ := fun k => match k with
    | .link l _ => E.dimv (C.portDim l.l1)
    | _ => 0
  have hs1 : ∀ b : FWire → ℕ, ((C.opn L).cut c r).openVal n C.ins L σ b =
      (linked (C.opn L) []).openVal n C.ins L σ b := by
    have a1 : ((C.opn L).cut c r).slots n = (linked (C.opn L) []).slots n := by
      unfold FamDiagram.slots
      rw [SL_cut hH]
      rfl
    have a2 : (((C.opn L).cut c r).clo C.ins L).slots n =
        ((linked (C.opn L) []).clo C.ins L).slots n := by
      unfold FamDiagram.slots
      rw [show (((C.opn L).cut c r).clo C.ins L).base.SL (fun _ => n) = C.SL fun _ => n from hSL _]
      rfl
    intro b
    funext i
    unfold FamDiagram.openVal
    rw [a1, a2]
  have k1 : ∀ k ∈ FamDiagram.pieces n L, E.dimv (((C.opn L).cut c r).keyDim n k) = d k := by
    intro k hk
    obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
    refine congrArg E.dimv ?_
    have g1 := (hdim l hl l.l1 (by simp)).2
    have g2 := (hdim l hl l.e2 (by simp)).2
    show (if t = 0 then ((C.opn L).cut c r).legDim n l.e2 0 else
      ((C.opn L).cut c r).legDim n l.l1 (t - 1)) = C.portDim l.l1
    split_ifs
    exacts [g2, g1]
  have hd' : ∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t,
      E.dimv (C.portDim q) = d (.link l t) := fun l hl q hq _ =>
    congrArg E.dimv (hdim l hl q hq).1
  have e1' : ((C.cutL L c r).famExpand n).eval E σ = _ := e1.trans (sum_pieces k1 fun b =>
    (((C.opn L).cut c r).famExpand n).eval E (((C.opn L).cut c r).openVal n C.ins L σ b))
  rw [e1', u.eval hd' σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hs1]
  exact (eval_cut hH hφ n _ (u.lt hd' hσ' b)).symm

/-- An equation of the cut as one of the diagram, on the left. -/
theorem cut_linked_left (h : C.LinkFit L c r ds) {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ)
    {a b : ℂ} {Y : Diagram} (e : DEqual E a ((C.cutL L c r).famExpand n) b Y) :
    DEqual E a ((C.linked L).famExpand n) b Y := by
  have k := cut_linked h hφ n a
  exact ⟨k.1.symm.trans e.1, fun σ hσ =>
    (k.2 σ (inRange_of k.1.symm hσ)).symm.trans (e.2 σ (inRange_of k.1.symm hσ))⟩

/-- An equation of the cut as one of the diagram, on the right. -/
theorem cut_linked_right (h : C.LinkFit L c r ds) {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ)
    {a b : ℂ} {Y : Diagram} (e : DEqual E a Y b ((C.cutL L c r).famExpand n)) :
    DEqual E a Y b ((C.linked L).famExpand n) := by
  have k := cut_linked h hφ n b
  exact ⟨e.1.trans k.1, fun σ hσ => (e.2 σ hσ).trans (k.2 σ (inRange_of e.1 hσ))⟩

end Diagram

end ArchytasZX
