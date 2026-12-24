/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadMatch
import ArchytasZX.FamK
import ArchytasZX.BoxedBridge

/-!
# A read text against an exported diagram

`Rel`: two diagrams with the same ids, boxes and boundary, whose dimensions, phases and
multiplicities have the same values and whose wires are the same, in any order and either way
round. `Rel.expandK`, `Rel.plain`: their expansions, or the diagrams themselves, are the same
tensor.
-/

namespace ArchytasZX.Read

open Diagram DBridge BBridge

/-! ## Multiplicities as numbers -/

def nb (f : ℕ → ℕ) (b : DBox) : DBox := { b with mult := f b.mult }

/-- The diagram with every multiplicity index replaced by its value. -/
def numb (f : ℕ → ℕ) (D : Diagram) : Diagram := { D with boxes := D.boxes.map (nb f) }

section
variable (f : ℕ → ℕ) (D : Diagram)

theorem walk_numb (p : DBox → Bool) (hp : ∀ b, p (nb f b) = p b) : ∀ fuel s,
    (numb f D).walk p fuel s = (D.walk p fuel s).map (nb f)
  | 0, _ => rfl
  | n + 1, s => by
    have e : (numb f D).boxes.find? (fun b => p b && b.parent == s) =
        (D.boxes.find? fun b => p b && b.parent == s).map (nb f) := by
      simp only [numb, List.find?_map]
      congr 1
      refine List.find?_congr fun b _ => ?_
      change (p (nb f b) && b.parent == s) = _
      rw [hp]
    simp only [walk, e]
    cases D.boxes.find? (fun b => p b && b.parent == s) with
    | none => rfl
    | some b => simp only [Option.map_some, List.map_cons, walk_numb p hp n]; rfl

theorem nodeBoxes_numb (x : ℕ) : (numb f D).nodeBoxes x = (D.nodeBoxes x).map (nb f) := by
  have := walk_numb f D (fun b => decide (x ∈ b.nodes)) (fun _ => rfl) D.boxes.length none
  simpa [nodeBoxes, numb] using this

theorem portBoxes_numb (q : Port) : (numb f D).portBoxes q = (D.portBoxes q).map (nb f) := by
  have := walk_numb f D (fun b => decide (q ∈ b.ports)) (fun _ => rfl) D.boxes.length
    ((D.nodeBoxes q.node).getLast?.map (·.id))
  unfold portBoxes
  have l : (numb f D).boxes.length = D.boxes.length := by simp [numb]
  rw [nodeBoxes_numb, List.getLast?_map, Option.map_map, l]
  exact this

theorem nodeChain_numb (x : ℕ) : (numb f D).nodeChain x = (D.nodeChain x).map f := by
  simp [nodeChain, nodeBoxes_numb, nb]

theorem partner_numb (q : Port) : (numb f D).partner q = D.partner q := rfl

theorem tail_numb (q : Port) : (numb f D).tail q = (D.tail q).map f := by
  unfold tail
  rw [partner_numb]
  cases D.partner q with
  | none => simp [portBoxes_numb, nb]
  | some r =>
    simp only [nodeChain_numb, List.length_map]
    split_ifs <;> simp

theorem legChain_numb (q : Port) : (numb f D).legChain q = (D.legChain q).map f := by
  simp [legChain, nodeChain_numb, tail_numb]

theorem cidx_map (c : List ℕ) : cidx id (c.map f) = cidx f c := by
  induction c with
  | nil => rfl
  | cons m c ih => simp only [List.map_cons, cidx, ih, id]

theorem rcidx_map (c : List ℕ) : rcidx id (c.map f) = rcidx f c := by
  simp only [rcidx, ← List.map_reverse, cidx_map]

theorem evalD_numb (E : Env) (σ : ℕ → List ℕ → ℕ) : (numb f D).evalD E id σ = D.evalD E f σ := by
  have h1 : (numb f D).dlabs id = D.dlabs f := by
    simp only [dlabs, legChain_numb, cidx_map]; rfl
  have h2 : ∀ ν, (numb f D).pinsD id ν = D.pinsD f ν := fun ν => by
    simp only [pinsD, legChain_numb, cidx_map]; rfl
  have h3 : ∀ n t, (numb f D).dnode id n t = D.dnode f n t := fun n t => by
    simp only [dnode, tail_numb, rcidx_map]
  have h4 : ∀ ν, (numb f D).prodD E id ν = D.prodD E f ν := fun ν => by
    simp only [prodD, h3, nodeChain_numb, cidx_map]; rfl
  unfold evalD
  rw [h1]
  refine congrFun (congrArg (sumOver (fun l => E.dimv (D.portDim (dport l))) (D.dlabs f)) ?_) _
  funext ν
  rw [h4, h2]

theorem closes_numb (i j : ℕ) : (numb f D).closes i j = D.closes i j := by
  have hb : (numb f D).bnd = D.bnd := rfl
  have ho : (numb f D).outs = D.outs := rfl
  have hy : ∀ L : List DBox, ((L.map (nb f)).getD j ⟨0, 0, none, [], []⟩).nodes =
      (L.getD j ⟨0, 0, none, [], []⟩).nodes := fun L => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[j]? <;> rfl
  have he : ∀ L : List DBox, (L.map (nb f)).isEmpty = L.isEmpty := fun L => by cases L <;> rfl
  have hm : ∀ (y y' : DBox) (o : Bool), y.nodes = y'.nodes → (numb f D).mpB y o = D.mpB y' o :=
    fun y y' o h => by unfold mpB; rw [h]; rfl
  have hs : ∀ y y' : DBox, y.nodes = y'.nodes → (numb f D).sole y i = D.sole y' i :=
    fun y y' h => by unfold sole; rw [h]; rfl
  unfold closes
  simp only [nodeBoxes_numb, portBoxes_numb, List.length_map, hb, ho, he]
  rw [hm _ _ _ (hy _), hs _ _ (hy _)]

theorem SL_numb : (numb f D).SL id = D.SL f := by
  have h1 : (numb f D).SDom id = D.SDom f := by
    simp only [SDom, legChain_numb, cidx_map]; rfl
  have h2 : (numb f D).keySig = D.keySig := by
    have : ∀ i, (numb f D).slotSig i = D.slotSig i := fun i => by
      unfold slotSig
      simp only [nodeBoxes_numb, portBoxes_numb, List.length_map, List.map_map, funext (closes_numb f D i)]
      rfl
    exact List.map_congr_left fun i _ => this i
  unfold SL
  rw [h1, h2]

theorem chainOK_numb (p : DBox → Bool) (hp : ∀ b, p (nb f b) = p b) {s : Option ℕ} {L : List DBox}
    (h : ChainOK D p s L) : ChainOK (numb f D) p s (L.map (nb f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : (L.map (nb f)).map (fun b => some b.id) = L.map fun b => some b.id := by
    simp [List.map_map, Function.comp_def, nb]
  refine ⟨?_, ?_, ?_, by rw [e]; exact h4⟩
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact ⟨List.mem_map_of_mem (h1 b hb).1, by rw [hp]; exact (h1 b hb).2⟩
  · intro y hy hy' hpar
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    rw [e] at hpar
    exact List.mem_map_of_mem (h2 b hb (by rw [← hp]; exact hy') hpar)
  · intro i hi
    have hi' : i < L.length := by simpa using hi
    have := h3 i hi'
    simp only [List.getElem_map, e]
    exact this

theorem WF_numb (h : WF D) : WF (numb f D) := by
  have hm : ∀ {P : DBox → Prop}, (∀ y ∈ D.boxes, P (nb f y)) → ∀ y ∈ (numb f D).boxes, P y := by
    intro P h y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact h b hb
  refine ⟨h.ids, ?_, h.perm, hm fun y hy => h.kinds y hy, hm fun y hy => h.nsub y hy, ?_, ?_, ?_, ?_,
    hm fun y hy => h.pbnd y hy, ?_, hm fun y hy => h.ne y hy, h.wdim⟩
  · have := h.bids
    simpa [numb, List.map_map, Function.comp_def, nb] using this
  · intro x hx
    rw [nodeBoxes_numb]
    exact chainOK_numb f D _ (fun _ => rfl) (h.nchain x hx)
  · intro x
    refine hm fun y hy hx => ?_
    rw [nodeBoxes_numb]
    exact List.mem_map_of_mem (h.nall x y hy hx)
  · intro p hp
    rw [portBoxes_numb, nodeBoxes_numb, List.getLast?_map, Option.map_map]
    exact chainOK_numb f D _ (fun _ => rfl) (h.pchain p hp)
  · intro p hp
    refine hm fun y hy hx => ?_
    rw [portBoxes_numb]
    exact List.mem_map_of_mem (h.pall p hp y hy hx)
  · intro w hw
    rw [nodeBoxes_numb, nodeBoxes_numb]
    exact (h.wpre w hw).imp (·.map _) (·.map _)

end

/-! ## The relation -/

theorem nodeR_id {E' E : Env} {m n : DNode} (h : NodeR id E' E m n) : m.id = n.id := h.id

structure Rel (E' E : Env) (X D : Diagram) : Prop where
  nodes : List.Forall₂ (NodeR id E' E) X.nodes D.nodes
  outs : X.outs = D.outs
  ins : X.ins = D.ins
  sub : ∀ w ∈ X.wires, w ∈ D.wires ∨ (w.2, w.1) ∈ D.wires
  sup : ∀ w ∈ D.wires, w ∈ X.wires ∨ (w.2, w.1) ∈ X.wires
  len : X.wires.length = D.wires.length
  boxes : X.boxes = D.boxes

theorem ends_nodup_of_WF {D : Diagram} (h : WF D) : (ends D).Nodup :=
  (perm_ends D.wires D.bnd).nodup_iff.1 (h.perm.nodup_iff.2 (legs_nodup_of D h.ids))

theorem partner_iff {D : Diagram} (h : (ends D).Nodup) (q r : Port) :
    D.partner q = some r ↔ (q, r) ∈ D.wires ∨ (r, q) ∈ D.wires := by
  have key : ∀ w ∈ D.wires, ∀ q, w.1 = q ∨ w.2 = q →
      D.partner q = some (if w.1 = q then w.2 else w.1) := fun w hw q hq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    exact partner_wire D h j hj q hq
  constructor
  · intro e
    have e' := e
    unfold partner at e'
    obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 e'
    have hm := List.mem_of_find?_eq_some hw
    have hq : w.1 = q ∨ w.2 = q := by simpa using List.find?_some hw
    rw [key w hm q hq, Option.some.injEq] at e
    split_ifs at e with h1
    · left; rw [← h1, ← e]; exact hm
    · right; rw [← hq.resolve_left h1, ← e]; exact hm
  · rintro (hm | hm)
    · rw [key _ hm q (.inl rfl)]; simp
    · rw [key _ hm q (.inr rfl)]
      split_ifs with h1
      · exact congrArg some h1.symm
      · rfl

section
variable {E' E : Env} {X D : Diagram} (R : Rel E' E X D) (hW : WF D)
include R

theorem Rel.bnd : X.bnd = D.bnd := by rw [Diagram.bnd, Diagram.bnd, R.outs, R.ins]

theorem Rel.ids : X.nodes.map (·.id) = D.nodes.map (·.id) := by
  have := R.nodes
  generalize X.nodes = a, D.nodes = b at this
  induction this with
  | nil => rfl
  | cons h _ ih => simp [nodeR_id h, ih]

theorem Rel.legs : X.legs = D.legs := by
  unfold Diagram.legs
  have := R.nodes
  generalize X.nodes = a, D.nodes = b at this
  induction this with
  | nil => rfl
  | cons h _ ih =>
    have ho := congrArg List.length h.outs
    have hi := congrArg List.length h.ins
    simp only [List.length_map] at ho hi
    simp only [List.flatMap_cons, ih, DNode.legs, nodeR_id h, ho, hi]

include hW

theorem Rel.perm : (X.wires.map (·.1) ++ (X.wires.map (·.2) ++ X.bnd)).Perm X.legs := by
  have hD := ends_nodup_of_WF hW
  refine (perm_ends _ _).trans (List.Perm.trans ?_ ((perm_ends _ _).symm.trans (R.legs ▸ hW.perm)))
  have hs : ends D ⊆ ends X := by
    intro p hp
    unfold ends at hp ⊢
    rw [R.bnd]
    rcases List.mem_append.1 hp with h | h
    · exact List.mem_append_left _ h
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
      refine List.mem_append_right _ (List.mem_flatMap.2 ?_)
      rcases R.sup w hw with h' | h'
      · exact ⟨_, h', h⟩
      · refine ⟨_, h', ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        exact h.symm
  have hl : ∀ ws : List (Port × Port), (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length :=
    fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  exact ((hD.subperm hs).perm_of_length_le (by simp [ends, hl, R.len, R.bnd])).symm

theorem Rel.endsX : (ends X).Nodup :=
  (perm_ends X.wires X.bnd).nodup_iff.1 ((Rel.perm R hW).nodup_iff.2
    (legs_nodup_of X (R.ids.symm ▸ hW.ids)))

theorem Rel.partner (q : Port) : X.partner q = D.partner q := by
  refine Option.ext fun r => ?_
  rw [partner_iff (Rel.endsX R hW), partner_iff (ends_nodup_of_WF hW)]
  constructor
  · rintro (h | h)
    · exact R.sub _ h
    · exact (R.sub _ h).symm
  · rintro (h | h)
    · exact R.sup _ h
    · exact (R.sup _ h).symm

omit hW in
theorem Rel.nodeBoxes (x : ℕ) : X.nodeBoxes x = D.nodeBoxes x := by
  have : ∀ p f s, X.walk p f s = D.walk p f s := fun p f => by
    induction f with
    | zero => intro s; rfl
    | succ f ih => intro s; simp only [walk, R.boxes, ih]
  simp only [Diagram.nodeBoxes, this, R.boxes]

omit hW in
theorem Rel.portBoxes (x : Port) : X.portBoxes x = D.portBoxes x := by
  have : ∀ p f s, X.walk p f s = D.walk p f s := fun p f => by
    induction f with
    | zero => intro s; rfl
    | succ f ih => intro s; simp only [walk, R.boxes, ih]
  simp only [Diagram.portBoxes, this, R.boxes, R.nodeBoxes]

omit hW in
theorem Rel.nodeChain (x : ℕ) : X.nodeChain x = D.nodeChain x := by
  simp only [Diagram.nodeChain, R.nodeBoxes]

theorem Rel.tail (q : Port) : X.tail q = D.tail q := by
  simp only [Diagram.tail, Rel.partner R hW, R.nodeChain, R.portBoxes]

theorem Rel.legChain (q : Port) : X.legChain q = D.legChain q := by
  simp only [Diagram.legChain, Rel.tail R hW, R.nodeChain]

theorem Rel.portDim {p : Port} (hp : p ∈ D.legs) : E'.dimv (X.portDim p) = E.dimv (D.portDim p) := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
  have hl := R.nodes.length_eq
  have hi' : i < X.nodes.length := by omega
  have hm : NodeR id E' E X.nodes[i] D.nodes[i] := by
    simpa using (List.forall₂_iff_get.1 R.nodes).2 i hi' hi
  have hX := portDim_of X (R.ids.symm ▸ hW.ids) (List.getElem_mem hi')
  have hD := portDim_of D hW.ids hn
  simp only [DNode.legs, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [hD true k, ← nodeR_id hm, hX true k]; exact getD_rel hm.outs hk
  · rw [hD false k, ← nodeR_id hm, hX false k]; exact getD_rel hm.ins hk

theorem Rel.wf (hd : ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2) : WF X := by
  refine ⟨R.ids.symm ▸ hW.ids, R.boxes.symm ▸ hW.bids, Rel.perm R hW, R.boxes.symm ▸ hW.kinds,
    by rw [R.boxes, R.ids]; exact hW.nsub, ?_, ?_, ?_, ?_, by rw [R.boxes, R.bnd]; exact hW.pbnd, ?_,
    R.boxes.symm ▸ hW.ne, ?_⟩
  · intro x hx
    rw [R.ids] at hx
    simpa only [ChainOK, R.boxes, R.nodeBoxes] using hW.nchain x hx
  · intro x; rw [R.boxes, R.nodeBoxes]; exact hW.nall x
  · intro p hp
    rw [R.bnd] at hp
    simpa only [ChainOK, R.boxes, R.nodeBoxes, R.portBoxes] using hW.pchain p hp
  · intro p hp
    rw [R.bnd] at hp
    rw [R.boxes, R.portBoxes]; exact hW.pall p hp
  · intro w hw
    rw [R.nodeBoxes, R.nodeBoxes]
    rcases R.sub w hw with h | h
    · exact hW.wpre _ h
    · exact (hW.wpre _ h).symm
  · exact hd

theorem Rel.evalD (ks : ℕ → ℕ) (σ : ℕ → List ℕ → ℕ) : X.evalD E' ks σ = D.evalD E ks σ := by
  have hc := Rel.legChain R hW
  have h1 : X.dlabs ks = D.dlabs ks := by simp only [dlabs, R.legs, hc]
  have h2 : ∀ ν, X.pinsD ks ν = D.pinsD ks ν := fun ν => propext <| by
    simp only [pinsD, hc, R.bnd]
    refine and_congr_left' ⟨fun h w hw t ht => ?_, fun h w hw t ht => ?_⟩
    · rcases R.sup w hw with h' | h'
      · exact h _ h' t ht
      · exact (h _ h' t (by simpa only [legChain_wire hW hw] using ht)).symm
    · rcases R.sub w hw with h' | h'
      · exact h _ h' t ht
      · exact (h _ h' t (by simpa only [legChain_wire hW h'] using ht)).symm
  have h3 : ∀ ν, X.prodD E' ks ν = D.prodD E ks ν := fun ν => by
    unfold prodD
    have := R.nodes
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => rfl
    | @cons m n _ _ h _ ih =>
      have ho := congrArg List.length h.outs
      have hi := congrArg List.length h.ins
      simp only [List.length_map] at ho hi
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, R.nodeChain, nodeR_id h]
      congr 2
      refine List.map_congr_left fun t _ => ?_
      simp only [dnode, nodeR_id h, ho, hi, Rel.tail R hW]
      exact val_rel h ν _ _
  unfold Diagram.evalD
  rw [h1]
  classical
  have h5 : (fun ν => if X.pinsD ks ν then X.prodD E' ks ν else 0) =
      fun ν => if D.pinsD ks ν then D.prodD E ks ν else 0 := by
    funext ν
    rw [h2, h3]
  refine (congrFun (congrArg (sumOver _ _) h5) _).trans ?_
  refine sumOver_dim_congr _ _ _ (fun x hx => ?_) _ _
  obtain ⟨p, hp, t, -, rfl⟩ := (mem_dlabs D ks x).1 hx
  rw [dport_dlab]
  exact Rel.portDim R hW hp

theorem Rel.SL (ks : ℕ → ℕ) : X.SL ks = D.SL ks := by
  have h1 : X.SDom ks = D.SDom ks := by simp only [SDom, R.bnd, Rel.legChain R hW]
  have h2 : X.keySig = D.keySig := by
    have : ∀ i, X.slotSig i = D.slotSig i := fun i => by
      have : ∀ y o, X.mpB y o = D.mpB y o := fun y o => by simp only [mpB, R.bnd, R.outs]
      have hc : X.closes i = D.closes i := funext fun j => by
        simp only [closes, sole, this, R.bnd, R.outs, R.nodeBoxes, R.portBoxes]
      simp only [slotSig, R.bnd, R.outs, R.nodeBoxes, R.portBoxes, this, hc]
    simp only [keySig, R.bnd]
    exact List.map_congr_left fun i _ => this i
  simp only [Diagram.SL, h1, h2]

theorem Rel.bdims {ks : ℕ → ℕ} (hX : WF X) :
    (X.expandK ks).bdims.map E'.dimv = (D.expandK ks).bdims.map E.dimv := by
  rw [bdims_expandK hX, bdims_expandK hW, Rel.SL R hW, List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨h, -⟩ := (mem_SDom D ks x).1 ((SL_perm ks).mem_iff.1 hx)
  simp only [Function.comp, R.bnd, List.getD_eq_getElem _ _ h]
  refine Rel.portDim R hW ?_
  have := hW.perm.mem_iff (a := D.bnd[x.1])
  exact this.1 (List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem h)))

end

theorem inRange_iff {D D' : Diagram} {E E' : Env} (h : D.bdims.map E.dimv = D'.bdims.map E'.dimv)
    (σ : ℕ → ℕ) : D.InRange E σ ↔ D'.InRange E' σ := by
  have hl : D.bnd.length = D'.bnd.length := by simpa [Diagram.bdims] using congrArg List.length h
  unfold Diagram.InRange
  rw [hl]
  refine forall₂_congr fun i hi => ?_
  have := congrArg (·.getD i 0) h
  have e : ∀ (D : Diagram) (E : Env), i < D.bnd.length →
      (D.bdims.map E.dimv).getD i 0 = E.dimv (D.bdims.getD i 0) := fun D E h => by
    have h' : i < D.bdims.length := by simpa [Diagram.bdims] using h
    rw [List.getD_eq_getElem _ _ (by simpa using h'), List.getD_eq_getElem _ _ h', List.getElem_map]
  simp only [e D E (hl ▸ hi), e D' E' hi] at this
  rw [this]

/-- A text's expansion and an exported diagram's have the same entries and dimensions. -/
theorem expandK_rel {E' E : Env} {X D : Diagram} (R : Rel E' E X (numb E.mult D)) (hW : WF D)
    (hd : ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2) (hm : E'.mult = id) :
    (X.expandK id).bdims.map E'.dimv = (D.expandK E.mult).bdims.map E.dimv ∧
    ∀ σ, (D.expandK E.mult).InRange E σ →
      (X.expandK id).eval E' σ = (D.expandK E.mult).eval E σ := by
  have hN := WF_numb E.mult D hW
  have hX := Rel.wf R hN hd
  have hS : X.SL id = D.SL E.mult := (Rel.SL R hN id).trans (SL_numb _ _)
  have hb : (X.expandK id).bdims.map E'.dimv = (D.expandK E.mult).bdims.map E.dimv := by
    rw [Rel.bdims R hN hX, bdims_expandK hN, bdims_expandK hW, SL_numb]
    rfl
  refine ⟨hb, fun σ hσ => ?_⟩
  have hσ' := (inRange_iff hb σ).2 hσ
  have h1 := eval_expandK_evalD hX E' σ (by rw [hm]; exact hσ')
  rw [hm] at h1
  rw [h1, eval_expandK_evalD hW E σ hσ, Rel.evalD R hN, evalD_numb]
  congr 1
  funext i t
  unfold readK
  rw [hS]

end ArchytasZX.Read
