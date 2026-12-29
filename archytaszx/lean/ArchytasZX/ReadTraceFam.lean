/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamShut
import ArchytasZX.ReadTrace

/-!
# Discards in a box with chain links

`famEntry` is the entry of the copies of a template with links, its slots named by the template's
boundary ports and their copies; `famTraced` sums it times its conjugate over the open ends at the back of
the boundary. `sum_two`: a sum over the pieces of two copies of the links is one sum for each copy.
-/

namespace ArchytasZX

open Finset

namespace Diagram

/-! ## Slot values by ports -/

theorem evalD_ports {D : Diagram} (hW : WF D) {i' : List Port} (hi : i'.Perm D.ins) (E : Env)
    (ks : ℕ → ℕ) {v v' : ℕ → List ℕ → ℕ}
    (h : ∀ i (hi : i < D.bnd.length) (j : ℕ), ({ D with ins := i' } : Diagram).bnd[j]? = some D.bnd[i] →
      ∀ t ∈ cidx ks (D.legChain D.bnd[i]), v' j t = v i t) :
    ({ D with ins := i' } : Diagram).evalD E ks v' = D.evalD E ks v := by
  have := evalD_perm_bnd D D.outs i' (List.Perm.refl _) hi hW E ks v'
  refine Eq.trans this (evalD_slots hW E ks _ _ fun i hi' t ht => ?_)
  unfold bndMap
  rw [List.getD_eq_getElem _ _ hi']
  refine h i hi' _ ?_ t ht
  have hm : D.bnd[i] ∈ ({ D with ins := i' } : Diagram).bnd :=
    (bnd_perm D D.outs i' (List.Perm.refl _) hi).mem_iff.2 (List.getElem_mem hi')
  exact List.getElem?_idxOf hm

/-! ## Values at the ends of links -/

/-- The four legs of a link. -/
def _root_.ArchytasZX.FLink.legs (l : FLink) : List Port := [l.l1, l.l2, l.e1, l.e2]

/-- The value at the leg `s` when the pieces of the links have the values `x`. -/
def legVal (n : ℕ) (L : List FLink) (x : FWire → ℕ) (s : FLeg) : ℕ :=
  match (FamDiagram.pieces n L).find? fun k => decide ((FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s) with
  | some k => x k
  | none => 0

theorem legVal_eq {n : ℕ} {L : List FLink} (x : FWire → ℕ) {s : FLeg} {k : FWire}
    (hk : k ∈ FamDiagram.pieces n L) (he : (FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s)
    (hu : ∀ k' ∈ FamDiagram.pieces n L, ((FWire.ends n k').1 = s ∨ (FWire.ends n k').2 = s) → k' = k) :
    legVal n L x s = x k := by
  unfold legVal
  cases hf : (FamDiagram.pieces n L).find? fun k => decide ((FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s) with
  | some k' =>
    rw [hu k' (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)]
  | none => exact absurd (decide_eq_true he) (List.find?_eq_none.1 hf k hk)

theorem mem_pieces {n : ℕ} {L : List FLink} {k : FWire} :
    k ∈ FamDiagram.pieces n L ↔ ∃ l ∈ L, ∃ t ≤ n, k = .link l t := by
  unfold FamDiagram.pieces
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, hl, t, ht, rfl⟩; exact ⟨l, hl, t, by omega, rfl⟩
  · rintro ⟨l, hl, t, ht, rfl⟩; exact ⟨l, hl, t, by omega, rfl⟩

theorem legs_link {L : List FLink} (hn : (L.flatMap FLink.legs).Nodup) {l l' : FLink} (hl : l ∈ L)
    (hl' : l' ∈ L) {q : Port} (hq : q ∈ l.legs) (hq' : q ∈ l'.legs) : l = l' := by
  induction L with
  | nil => simp at hl
  | cons m L ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨-, h2, h3⟩ := hn
    rcases List.mem_cons.1 hl with rfl | h1 <;> rcases List.mem_cons.1 hl' with rfl | h1'
    · rfl
    · exact absurd rfl (h3 q hq q (List.mem_flatMap.2 ⟨_, h1', hq'⟩))
    · exact absurd rfl (h3 q hq' q (List.mem_flatMap.2 ⟨_, h1, hq⟩))
    · exact ih h2 h1 h1'

theorem legs_ne {L : List FLink} (hn : (L.flatMap FLink.legs).Nodup) {l : FLink} (hl : l ∈ L) :
    l.legs.Nodup := (List.nodup_flatMap.1 hn).1 l hl

/-- The values at the ends of a link. -/
theorem legVal_port {n : ℕ} {L : List FLink} (hn : (L.flatMap FLink.legs).Nodup) (x : FWire → ℕ)
    {l : FLink} (hl : l ∈ L) :
    (∀ j < n, legVal n L x (.at l.l1 j 0) = x (.link l (j + 1))) ∧
      (∀ j < n, legVal n L x (.at l.l2 j 0) = x (.link l j)) ∧
      legVal n L x (.at l.e1 0 0) = x (.link l n) ∧ legVal n L x (.at l.e2 0 0) = x (.link l 0) := by
  have hd := legs_ne hn hl
  simp only [FLink.legs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := hd
  have key : ∀ (q : Port), q ∈ l.legs → ∀ j t, t ≤ n →
      ((FWire.ends n (.link l t)).1 = .at q j 0 ∨ (FWire.ends n (.link l t)).2 = .at q j 0) →
      (∀ t' ≤ n, ((FWire.ends n (.link l t')).1 = .at q j 0 ∨ (FWire.ends n (.link l t')).2 = .at q j 0) →
        t' = t) → legVal n L x (.at q j 0) = x (.link l t) := by
    intro q hq j t ht he hu
    refine legVal_eq x (mem_pieces.2 ⟨l, hl, t, ht, rfl⟩) he fun k' hk' he' => ?_
    obtain ⟨l', hl', t', ht', rfl⟩ := mem_pieces.1 hk'
    have : q ∈ l'.legs := by
      simp only [FWire.ends] at he'
      rcases he' with e | e <;> split_ifs at e <;> cases e <;> simp [FLink.legs]
    obtain rfl := legs_link hn hl hl' hq this
    rw [hu t' ht' he']
  refine ⟨fun j hj => key _ (by simp [FLink.legs]) _ _ (by omega) (.inl (by simp [FWire.ends])) ?_,
    fun j hj => key _ (by simp [FLink.legs]) _ _ (by omega)
      (.inr (by simp [FWire.ends, show ¬ j = n by omega])) ?_,
    key _ (by simp [FLink.legs]) _ _ le_rfl (.inr (by simp [FWire.ends])) ?_,
    key _ (by simp [FLink.legs]) _ _ (by omega) (.inl (by simp [FWire.ends])) ?_⟩
  all_goals
    intro t' ht' e
    simp only [FWire.ends] at e
    rcases e with e | e <;> split_ifs at e <;> simp only [FLeg.at.injEq] at e <;>
      first
        | omega
        | exact absurd e.1 (by assumption)
        | exact absurd e.1.symm (by assumption)

/-! ## The entry with the links open -/

/-- The entry of the copies of `C` with the links `L`, copy `t` of boundary port `i` of `C` at `v i t`. -/
noncomputable def famEntry (C : Diagram) (L : List FLink) (n : ℕ) (E : Env) (v : ℕ → List ℕ → ℕ) : ℂ :=
  ((C.linked L).famExpand n).eval E fun p =>
    v ((C.SL fun _ => n).getD p (0, [])).1 ((C.SL fun _ => n).getD p (0, [])).2

/-- Slot values of `C` with the links open: `v` on the boundary of `C`, the pieces `x` behind it. -/
def openAt (C : Diagram) (L : List FLink) (n : ℕ) (v : ℕ → List ℕ → ℕ) (x : FWire → ℕ) (i : ℕ)
    (t : List ℕ) : ℕ :=
  if i < C.bnd.length then v i t
  else legVal n L x (.at ((C.opn L).bnd.getD i Port.dflt) (t.headD 0) 0)

variable {C : Diagram} {L : List FLink} {b : DBox} {n : ℕ}

theorem opn_bnd : (C.opn L).bnd = C.bnd ++ L.flatMap FLink.legs := (List.append_assoc _ _ _).symm

theorem Shut.nodup (u : Shut C L b) : (C.bnd ++ L.flatMap FLink.legs).Nodup :=
  opn_bnd ▸ (ends_nodup u.wf).2

theorem Shut.famEntry_eq (u : Shut C L b) {d : FWire → ℕ} {E : Env}
    (hd : ∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t, E.dimv (C.portDim q) = d (.link l t))
    (hE : E.mult = fun _ => n) (v : ℕ → List ℕ → ℕ)
    (hv : ∀ i (hi : i < C.bnd.length), ∀ t ∈ cidx E.mult (C.legChain C.bnd[i]),
      v i t < E.dimv (C.portDim C.bnd[i])) :
    C.famEntry L n E v = ∑ x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (d k),
      (C.opn L).evalD E E.mult (openAt C L n v (FamDiagram.onPieces n x)) := by
  have hnd := List.nodup_append.1 u.nodup
  have hlen : ((C.linked L).famExpand n).bnd.length = (C.SL fun _ => n).length := by
    simpa [Diagram.bdims] using congrArg List.length (u.bdims (n := n))
  unfold famEntry
  rw [u.eval hd]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hr := u.lt (E := E) hd (σ := fun p =>
    v ((C.SL fun _ => n).getD p (0, [])).1 ((C.SL fun _ => n).getD p (0, [])).2) ?_ x
  · have := eval_expandK_evalD u.wf E _ (by rw [hE]; exact hr)
    rw [hE] at this ⊢
    refine this.trans (evalD_slots u.wf E _ _ _ fun i hi t ht => ?_)
    have hx : (i, t) ∈ (C.opn L).SL fun _ => n := (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨hi, ht⟩)
    have hk := List.idxOf_lt_length_of_mem hx
    have hm : (C.opn L).bnd[i] ∈ (C.opn L).bnd := List.getElem_mem hi
    have hg : (C.opn L).bnd.getD i Port.dflt = (C.opn L).bnd[i] := List.getD_eq_getElem _ _ hi
    have hs : ((linked (C.opn L) []).slots n).getD (((C.opn L).SL fun _ => n).idxOf (i, t))
        (.at Port.dflt 0 0) = .at (C.opn L).bnd[i] (t.headD 0) 0 := by
      show (((C.opn L).SL fun _ => n).map fun x : ℕ × List ℕ =>
        FLeg.at ((C.opn L).bnd.getD x.1 Port.dflt) (x.2.headD 0) 0).getD _ _ = _
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
        List.getElem_idxOf hk, hg]
    rw [opn_chain, u.chain _ hm] at ht
    obtain ⟨hj, hat⟩ := mem_one ht
    have hin : FLeg.at (C.opn L).bnd[i] (t.headD 0) 0 ∈ (linked (C.opn L) []).slots n := by
      have hl : ((C.opn L).SL fun _ => n).idxOf (i, t) < ((linked (C.opn L) []).slots n).length := by
        unfold FamDiagram.slots
        rw [List.length_map]
        exact hk
      have := List.getElem_mem hl
      rwa [← List.getD_eq_getElem _ (FLeg.at Port.dflt 0 0) hl, hs] at this
    simp only [readK, FamDiagram.openVal, openAt, hs, hg]
    by_cases hlt : i < C.bnd.length
    · have hq : (C.opn L).bnd[i] = C.bnd[i] := by
        simp only [opn_bnd]; exact List.getElem_append_left hlt
      rw [if_pos hlt]
      cases hf : (FamDiagram.pieces n L).find? fun k =>
          decide ((FWire.ends n k).1 = FLeg.at (C.opn L).bnd[i] (t.headD 0) 0 ∨
            (FWire.ends n k).2 = FLeg.at (C.opn L).bnd[i] (t.headD 0) 0) with
      | some k =>
        exfalso
        have he := by simpa using List.find?_some hf
        obtain ⟨l, hl, t', -, rfl⟩ := mem_pieces.1 (List.mem_of_find?_eq_some hf)
        have : (C.opn L).bnd[i] ∈ l.legs := by
          simp only [FWire.ends] at he
          rcases he with e | e <;> split_ifs at e <;> simp only [FLeg.at.injEq] at e <;>
            rw [← e.1] <;> simp [FLink.legs]
        exact hnd.2.2 _ (hq ▸ List.getElem_mem hlt) _ (List.mem_flatMap.2 ⟨l, hl, this⟩) rfl
      | none =>
        simp only
        have hxC : (i, t) ∈ C.SL fun _ => n := (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨hlt, by
          show t ∈ cidx _ (C.legChain C.bnd[i])
          rw [← hq, u.chain _ hm]; exact ht⟩)
        set S := (C.SL fun _ => n).map fun x : ℕ × List ℕ => FLeg.at (C.bnd.getD x.1 Port.dflt) (x.2.headD 0) 0
        have hS : ((linked (C.opn L) []).clo C.ins L).slots n = S := rfl
        have hmS : FLeg.at (C.opn L).bnd[i] (t.headD 0) 0 ∈ S :=
          List.mem_map.2 ⟨(i, t), hxC, by simp only [List.getD_eq_getElem _ _ hlt, hq]⟩
        rw [hS]
        have hp := List.idxOf_lt_length_of_mem hmS
        have hp' : S.idxOf (FLeg.at (C.opn L).bnd[i] (t.headD 0) 0) < (C.SL fun _ => n).length := by
          simpa [S] using hp
        have e := List.getElem_idxOf hp
        simp only [S, List.getElem_map, FLeg.at.injEq] at e
        rw [List.getD_eq_getElem _ _ hp']
        obtain ⟨hy, ht'⟩ := (mem_SDom C _ _).1 ((SL_perm (D := C) _).mem_iff.1 (List.getElem_mem hp'))
        have h1 : ((C.SL fun _ => n)[S.idxOf (FLeg.at (C.opn L).bnd[i] (t.headD 0) 0)]'hp').1 = i := by
          have := e.1
          rw [List.getD_eq_getElem _ _ hy] at this
          exact (List.Nodup.getElem_inj_iff hnd.1).1 (this.trans hq)
        have h2 : ((C.SL fun _ => n)[S.idxOf (FLeg.at (C.opn L).bnd[i] (t.headD 0) 0)]'hp').2 = t := by
          have hc : C.bnd[((C.SL fun _ => n)[S.idxOf (FLeg.at (C.opn L).bnd[i] (t.headD 0) 0)]'hp').1]'hy =
              (C.opn L).bnd[i] := Eq.trans (by simp only [h1]) hq.symm
          rw [hc, u.chain _ hm] at ht'
          rw [← (mem_one ht').2, e.2.1, hat]
        rw [h1, h2]
    · rw [if_neg hlt]
      unfold legVal
      cases hf : (FamDiagram.pieces n L).find? fun k =>
          decide ((FWire.ends n k).1 = FLeg.at (C.opn L).bnd[i] (t.headD 0) 0 ∨
            (FWire.ends n k).2 = FLeg.at (C.opn L).bnd[i] (t.headD 0) 0) with
      | some k => rfl
      | none =>
        exfalso
        rcases u.split hin with ⟨k, hk, h⟩ | h
        · exact List.find?_eq_none.1 hf k hk (decide_eq_true h)
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
          obtain ⟨hy, -⟩ := (mem_SDom C _ _).1 ((SL_perm (D := C) _).mem_iff.1 hy)
          simp only [FLeg.at.injEq] at e
          have e1 : C.bnd.getD y.1 Port.dflt = (C.opn L).bnd[i] := e.1
          rw [List.getD_eq_getElem _ _ hy] at e1
          have : (C.opn L).bnd[y.1]'(by rw [opn_bnd, List.length_append]; omega) = (C.opn L).bnd[i] := by
            rw [← e1]; simp only [opn_bnd]; exact List.getElem_append_left hy
          have := (List.Nodup.getElem_inj_iff (ends_nodup u.wf).2).1 this
          omega
  · intro p hp
    have hp' : p < (C.SL fun _ => n).length := hlen ▸ hp
    rw [u.bdims]
    have hm := List.getElem_mem hp'
    obtain ⟨hi, ht⟩ := (mem_SDom C _ _).1 ((SL_perm (D := C) _).mem_iff.1 hm)
    have := hv _ hi _ (by rw [hE]; exact ht)
    simp only [List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (show p < ((C.SL fun _ => n).map fun x => C.portDim (C.bnd.getD x.1 Port.dflt)).length
        by simpa using hp'), List.getElem_map]
    exact this

/-! ## Two copies of the links -/

/-- A link with its legs moved by `f`. -/
def moveL (f : Port → Port) (l : FLink) : FLink := ⟨f l.l1, f l.l2, f l.e1, f l.e2⟩

/-- A piece with the legs of its link moved by `f`. -/
def moveW (f : Port → Port) : FWire → FWire
  | .link l t => .link (moveL f l) t
  | k => k

/-- The sum over the pieces of two copies of the links is one sum for each copy. -/
theorem sum_two {f g : Port → Port} {M : List FLink} (hM : M.Perm (L.map (moveL f) ++ L.map (moveL g)))
    (hnd : (L.map (moveL f) ++ L.map (moveL g)).Nodup) {d d' : FWire → ℕ}
    (hf : ∀ l ∈ L, ∀ t, d' (.link (moveL f l) t) = d (.link l t))
    (hg : ∀ l ∈ L, ∀ t, d' (.link (moveL g l) t) = d (.link l t)) (F : (FWire → ℕ) → (FWire → ℕ) → ℂ)
    (hF : ∀ x x' y y' : FWire → ℕ, (∀ k ∈ FamDiagram.pieces n L, x k = x' k) →
      (∀ k ∈ FamDiagram.pieces n L, y k = y' k) → F x y = F x' y') :
    (∑ x : (k : {k // k ∈ FamDiagram.pieces n M}) → Fin (d' k),
      F (fun k => FamDiagram.onPieces n x (moveW f k)) fun k => FamDiagram.onPieces n x (moveW g k)) =
      ∑ x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (d k),
        ∑ y : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (d k),
          F (FamDiagram.onPieces n x) (FamDiagram.onPieces n y) := by
  classical
  set P := {k // k ∈ FamDiagram.pieces n L}
  set Q := {k // k ∈ FamDiagram.pieces n M}
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd
  have mf : ∀ k ∈ FamDiagram.pieces n L, moveW f k ∈ FamDiagram.pieces n M := fun k hk => by
    obtain ⟨l, hl, t, ht, rfl⟩ := mem_pieces.1 hk
    exact mem_pieces.2 ⟨_, hM.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem hl)), t, ht, rfl⟩
  have mg : ∀ k ∈ FamDiagram.pieces n L, moveW g k ∈ FamDiagram.pieces n M := fun k hk => by
    obtain ⟨l, hl, t, ht, rfl⟩ := mem_pieces.1 hk
    exact mem_pieces.2 ⟨_, hM.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hl)), t, ht, rfl⟩
  let e : P ⊕ P → Q := Sum.elim (fun k => ⟨_, mf k.1 k.2⟩) fun k => ⟨_, mg k.1 k.2⟩
  have hinj : Function.Injective e := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩) (⟨k', hk'⟩ | ⟨k', hk'⟩) h
    all_goals
      have hv := congrArg Subtype.val h
      obtain ⟨l, hl, t, ht, rfl⟩ := mem_pieces.1 hk
      obtain ⟨l', hl', t', ht', rfl⟩ := mem_pieces.1 hk'
      simp only [e, Sum.elim_inl, Sum.elim_inr, moveW, FWire.link.injEq] at hv
      obtain ⟨hm, rfl⟩ := hv
    · obtain rfl := List.inj_on_of_nodup_map n1 hl hl' hm; rfl
    · exact absurd hm (n3 _ (List.mem_map_of_mem hl) _ (List.mem_map_of_mem hl'))
    · exact absurd hm.symm (n3 _ (List.mem_map_of_mem hl') _ (List.mem_map_of_mem hl))
    · obtain rfl := List.inj_on_of_nodup_map n2 hl hl' hm; rfl
  have hsur : Function.Surjective e := by
    rintro ⟨k, hk⟩
    obtain ⟨m, hm, t, ht, rfl⟩ := mem_pieces.1 hk
    rcases List.mem_append.1 (hM.mem_iff.1 hm) with hm | hm <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
    · exact ⟨.inl ⟨.link l t, mem_pieces.2 ⟨l, hl, t, ht, rfl⟩⟩, rfl⟩
    · exact ⟨.inr ⟨.link l t, mem_pieces.2 ⟨l, hl, t, ht, rfl⟩⟩, rfl⟩
  let eq := Equiv.ofBijective e ⟨hinj, hsur⟩
  let δ : P ⊕ P → ℕ := Sum.elim (fun k => d k.1) fun k => d k.1
  have hδ : ∀ i, d' (e i).1 = δ i := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> obtain ⟨l, hl, t, ht, rfl⟩ := mem_pieces.1 hk
    · exact hf l hl t
    · exact hg l hl t
  rw [← sum_pi_sum (fun k : P => d k.1) (fun k : P => d k.1) fun x y =>
    F (FamDiagram.onPieces n x) (FamDiagram.onPieces n y)]
  let Φ : ((k : Q) → Fin (d' k.1)) → (i : P ⊕ P) → Fin (δ i) := fun x i => ⟨(x (e i)).1, hδ i ▸ (x (e i)).2⟩
  refine Fintype.sum_bijective Φ ⟨fun x x' h => ?_, fun X => ?_⟩ _ _ fun x => ?_
  · funext k
    obtain ⟨i, rfl⟩ := hsur k
    exact Fin.ext (congrArg (fun y : (i : P ⊕ P) → Fin (δ i) => (y i).1) h)
  · refine ⟨fun k => ⟨(X (eq.symm k)).1, ?_⟩, ?_⟩
    · have h1 := (X (eq.symm k)).2
      have h2 := hδ (eq.symm k)
      have h3 : e (eq.symm k) = k := eq.apply_symm_apply k
      rw [h3] at h2
      exact lt_of_lt_of_eq h1 h2.symm
    · funext i
      refine Fin.ext ?_
      have : ∀ i', i' = i → (X i').1 = (X i).1 := by rintro _ rfl; rfl
      exact this _ (eq.symm_apply_apply i)
  · refine hF _ _ _ _ (fun k hk => ?_) fun k hk => ?_
    · simp only [FamDiagram.onPieces, mf k hk, hk, dite_true]; rfl
    · simp only [FamDiagram.onPieces, mg k hk, hk, dite_true]; rfl

/-! ## The doubled template -/

/-- The value of the copies of `C` with the links `L` and the ends `env` behind slot `k` traced out. -/
noncomputable def famTraced (C : Diagram) (L : List FLink) (n : ℕ) (E : Env) (env : List Port) (k : ℕ)
    (s s' : ℕ → List ℕ → ℕ) : ℂ :=
  ∑ e : (q : C.EnvCopy (fun _ => n) env) → Fin (E.dimv (C.portDim env[q.1])),
    C.famEntry L n E (C.join (fun _ => n) env k s e) *
      (starRingEnd ℂ) (C.famEntry L n E (C.join (fun _ => n) env k s' e))

end Diagram

end ArchytasZX
