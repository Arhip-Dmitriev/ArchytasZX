/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamHub
import ArchytasZX.FamFcaExpand
import ArchytasZX.Gather
import ArchytasZX.ReadPlace

/-!
# A box that wires enter, with chain links

`Shut C L b`: `b` is the only box of `C`, a parentless node box, wires from outside may enter it,
and `L` are chain links on it. `Shut.eval`: the entry of `C` with the links at `n` copies is the sum
over one value per piece of each link of the entry of the expansion with the link ports open.
-/

namespace ArchytasZX

open Finset

namespace FamDiagram

/-- `F` with the inputs `I` and the links `L` besides its own. -/
def clo (F : FamDiagram) (I : List Port) (L : List FLink) : FamDiagram :=
  { F with base := { F.base with ins := I }, links := F.links ++ L }

/-- The pieces of the links `L`. -/
def pieces (n : ℕ) (L : List FLink) : List FWire :=
  L.flatMap fun l => (List.range (n + 1)).map (.link l)

/-- Values on the pieces, `0` off them. -/
def onPieces (n : ℕ) {L : List FLink} {d : FWire → ℕ}
    (b : (k : {k // k ∈ pieces n L}) → Fin (d k)) (k : FWire) : ℕ :=
  if h : k ∈ pieces n L then b ⟨k, h⟩ else 0

/-- The slot values of `F` at link values `b`: that of the piece at the leg, else that of
the slot of `F.clo I L`. -/
def openVal (F : FamDiagram) (n : ℕ) (I : List Port) (L : List FLink) (σ : ℕ → ℕ) (b : FWire → ℕ)
    (i : ℕ) : ℕ :=
  match (pieces n L).find? fun k => decide ((FWire.ends n k).1 = (F.slots n).getD i (.at Port.dflt 0 0) ∨
      (FWire.ends n k).2 = (F.slots n).getD i (.at Port.dflt 0 0)) with
  | some k => b k
  | none => σ (((F.clo I L).slots n).idxOf ((F.slots n).getD i (.at Port.dflt 0 0)))

end FamDiagram

namespace Diagram

/-- `C` with the ports of `L` on the boundary. -/
def opn (C : Diagram) (L : List FLink) : Diagram :=
  { C with ins := C.ins ++ L.flatMap fun l => [l.l1, l.l2, l.e1, l.e2] }

/-- `C` with the box links `L`. -/
def linked (C : Diagram) (L : List FLink) : FamDiagram := { base := C, links := L }

/-- The port `p` in copy `j` when the node box `b` is copied `n` times. -/
def conc (D : Diagram) (b : DBox) (n j : ℕ) (p : Port) : Port :=
  if p.node ∈ b.nodes then ⟨D.cpId b j p.node, p.out, p.pos⟩
  else ⟨p.node, p.out, shiftPos (D.crossP b) n p⟩

/-- `b` is the only box, a parentless node box. -/
def Lone (D : Diagram) (b : DBox) : Prop := D.boxes = [b] ∧ b.parent = none ∧ b.ports = []

section lone

variable {D : Diagram} {b : DBox} {n : ℕ}

theorem Lone.boxed (h : Lone D b) (x : ℕ) : D.boxed x = decide (x ∈ b.nodes) := by
  simp [Diagram.boxed, h.1]

theorem Lone.expand (h : Lone D b) : (D.expand fun _ => n) = D.copyNodes b n :=
  expand_one _ D b h.1 h.2.1 h.2.2

theorem Lone.bidx (h : Lone D b) (x : ℕ × List ℕ) :
    D.bidx (fun _ => n) x = D.stepIx (fun _ => n) b x := by
  have hp : D.pick = some b := by simp [pick, h.1, h.2.1]
  have hs : (D.step (fun _ => n) b).pick = none := by
    unfold step
    rw [if_pos h.2.2, expandNode_none _ _ h.2.1]
    simp [pick, copyNodes_boxes_one D b h.1]
  unfold Diagram.bidx
  rw [h.1]
  show bidxFuel (fun _ => n) 2 D x = _
  simp only [bidxFuel, hp, hs]

theorem copy_at {q : Port} {j : ℕ} (hj : j ∈ cps n (decide (q.node ∈ b.nodes)))
    (hx : D.crossP b q = false) :
    (φS (D.nimg b n) (D.gN b) q (at1 (decide (q.node ∈ b.nodes)) j)).1 = conc D b n j q ∧
      conc D b n j q ∈ D.nimg b n q := by
  by_cases hb : q.node ∈ b.nodes
  · have hi : inS b q = true := by simp [inS, hb]
    have hj' : j < n := by simpa [cps, hb] using hj
    have hg : D.gN b q = true := by simp [gN, hi]
    have he : D.nimg b n q = (List.range n).map fun j => ⟨D.cpId b j q.node, q.out, q.pos⟩ := by
      simp [nimg, hi]
    constructor
    · simp [φS, hg, at1, hb, conc, hj', he]
    · rw [he]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj', by simp [conc, hb]⟩
  · have hi : inS b q = false := by simp [inS, hb]
    have hg : D.gN b q = false := by simp [gN, hi, hx]
    have he : D.nimg b n q = [conc D b n j q] := by simp [nimg, hi, growImg, hx, conc, hb]
    constructor
    · simp only [φS, hg, Bool.false_eq_true, ite_false, he, List.headD_cons]
    · rw [he]; exact List.mem_singleton_self _

/-- The slots of the expansion as copies of the template's. -/
theorem Lone.bnd (h : Lone D b) (hx : ∀ p ∈ D.bnd, D.crossP b p = false)
    (hc : ∀ p ∈ D.bnd, D.legChain p = D.one (D.boxed p.node)) :
    (D.expandK fun _ => n).bnd = (D.SL fun _ => n).map fun x =>
      conc D b n (x.2.headD 0) (D.bnd.getD x.1 Port.dflt) := by
  have hbK : (D.expandK fun _ => n).bnd = (D.SL fun _ => n).map fun x =>
      (D.expand fun _ => n).bnd.getD (D.bidx (fun _ => n) x).1 Port.dflt := by
    simp only [expandK, Diagram.bnd]; exact List.take_append_drop _ _
  rw [hbK]
  refine List.map_congr_left fun x hx' => ?_
  obtain ⟨hi, ht⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx')
  have hq : D.bnd.getD x.1 Port.dflt = D.bnd[x.1] := List.getD_eq_getElem _ _ hi
  have hm : D.bnd[x.1] ∈ D.bnd := List.getElem_mem hi
  rw [hc _ hm] at ht
  obtain ⟨hj, hat⟩ := mem_one ht
  rw [h.boxed] at hj hat
  obtain ⟨k1, k2⟩ := copy_at (D := D) hj (hx _ hm)
  rw [hat] at k1
  have at_idx : ∀ {l : List Port} {q : Port}, q ∈ l → l.getD (l.idxOf q) Port.dflt = q := by
    intro l q hq
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hq)]
    exact List.getElem_idxOf _
  have hr : conc D b n (x.2.headD 0) D.bnd[x.1] ∈ (D.copyNodes b n).bnd := by
    show _ ∈ D.spliceN b n D.outs ++ D.spliceN b n D.ins
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ ((spliceN_perm D b n _).mem_iff.2 (List.mem_flatMap.2 ⟨_, hm, k2⟩))
    · exact List.mem_append_right _ ((spliceN_perm D b n _).mem_iff.2 (List.mem_flatMap.2 ⟨_, hm, k2⟩))
  rw [h.bidx, h.expand, hq]
  unfold stepIx
  simp only [h.2.2, ite_true, gather_none D b h.2.1, ite_self, ixMap, hq, at_idx hm, k1]
  exact at_idx hr

end lone

section shut

variable {C : Diagram} {L : List FLink} {b : DBox} {n : ℕ}

/-- A leg of the expansion as a port. -/
def spot (D : Diagram) (b : DBox) (n : ℕ) : FLeg → Port
  | .at q j _ => conc D b n j q
  | .pair _ _ _ _ => Port.dflt

theorem cp_lone (h : Lone C b) (hid : (C.nodes.map (·.id)).Nodup) {x j : ℕ} (hx : x ∈ b.nodes)
    (hx' : x ∈ C.nodes.map (·.id)) (hj : j < n) : (C.linked L).cp n x j = C.cpId b j x := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
  have hX : ((C.linked L).X n).nodes = C.nodes.flatMap fun y =>
      if y.id ∈ b.nodes then (List.range n).map fun j => { y with id := C.cpId b j y.id }
      else [{ y with outs := growSide (C.crossP b) n y.id true y.outs,
                     ins := growSide (C.crossP b) n y.id false y.ins }] := by
    show (C.expand fun _ => n).nodes = _
    rw [h.expand]
    rfl
  have ho : (C.linked L).org n = C.nodes.flatMap fun y =>
      if y.id ∈ b.nodes then (List.range n).map (y.id, ·) else [(y.id, 0)] := by
    unfold FamDiagram.org
    refine List.flatMap_congr fun y _ => ?_
    simp [linked, h.1]
  unfold FamDiagram.cp
  rw [hX, ho, FamFca.zip_flatMap _ _ _ (fun a _ => by split_ifs <;> simp),
    FamFca.find?_unique (e := ({ y with id := C.cpId b j y.id }, (y.id, j))) ?_ (by simp) ?_]
  · rfl
  · refine List.mem_flatMap.2 ⟨y, hy, ?_⟩
    rw [if_pos hx, if_pos hx, List.zip_map']
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  · intro a ha hp
    obtain ⟨y', hy', ha⟩ := List.mem_flatMap.1 ha
    by_cases hb : y'.id ∈ b.nodes
    · rw [if_pos hb, if_pos hb, List.zip_map'] at ha
      obtain ⟨j', -, rfl⟩ := List.mem_map.1 ha
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hp
      obtain ⟨e, rfl⟩ := hp
      rw [List.inj_on_of_nodup_map hid hy' hy e]
    · rw [if_neg hb, if_neg hb] at ha
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at ha
      subst ha
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hp
      exact absurd (hp.1 ▸ hx) hb

theorem endX_lone (h : Lone C b) {q : Port} (hq : q.node ∉ b.nodes) :
    (C.linked L).endX n q = conc C b n 0 q := by
  unfold FamDiagram.endX conc
  rw [if_neg hq]
  have : (fun p => (C.linked L).base.boxes.any fun b =>
      (C.linked L).base.crossP b p || b.ports.contains p) = C.crossP b := by
    funext p
    simp [linked, h.1, h.2.2]
  rw [this]

/-- The ends of the links of `L` in place. -/
def EndsIn (C : Diagram) (L : List FLink) : Prop := ∀ l ∈ L,
  C.boxed l.l1.node = true ∧ C.boxed l.l2.node = true ∧
    C.boxed l.e1.node = false ∧ C.boxed l.e2.node = false

instance : Decidable (EndsIn C L) := by unfold EndsIn; infer_instance

theorem linked_wires (h : Lone C b) (hid : (C.nodes.map (·.id)).Nodup) (hL : EndsIn C L)
    (hn : ∀ l ∈ L, l.l1.node ∈ C.nodes.map (·.id) ∧ l.l2.node ∈ C.nodes.map (·.id)) :
    ((C.linked L).famExpand n).wires = (C.expandK fun _ => n).wires ++
      (FamDiagram.pieces n L).map fun k =>
        (spot C b n (FWire.ends n k).1, spot C b n (FWire.ends n k).2) := by
  have hm : (C.linked L).mv n = id := funext (FamDiagram.mv_plain n rfl)
  have hw : ((C.linked L).famExpand n).wires =
      (C.expandK fun _ => n).wires ++ L.flatMap ((C.linked L).linkWires n) := by
    simp only [FamDiagram.famExpand, hm, id]
    simp only [Prod.mk.eta, List.map_id']
    show _ ++ _ ++ [] = _
    rw [List.append_nil]
    rfl
  rw [hw]
  congr 1
  unfold FamDiagram.pieces
  rw [List.map_flatMap]
  refine List.flatMap_congr fun l hl => ?_
  obtain ⟨b1, b2, b3, b4⟩ := hL l hl
  rw [h.boxed, decide_eq_true_eq] at b1 b2
  rw [h.boxed, decide_eq_false_iff_not] at b3 b4
  obtain ⟨n1, n2⟩ := hn l hl
  have a1 : ∀ j < n, (C.linked L).at_ n j l.l1 = conc C b n j l.l1 := fun j hj => by
    unfold FamDiagram.at_ conc
    rw [cp_lone h hid b1 n1 hj, FamDiagram.cnt_plain n rfl, FamDiagram.posC_one, if_pos b1]
  have a2 : ∀ j < n, (C.linked L).at_ n j l.l2 = conc C b n j l.l2 := fun j hj => by
    unfold FamDiagram.at_ conc
    rw [cp_lone h hid b2 n2 hj, FamDiagram.cnt_plain n rfl, FamDiagram.posC_one, if_pos b2]
  unfold FamDiagram.linkWires
  rw [hm, endX_lone h b3, endX_lone h b4, List.map_map]
  cases n with
  | zero => simp [FWire.ends, spot]
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.range_succ, List.map_append, a1 _ (by omega), a2 _ (by omega)]
    simp only [Nat.add_sub_cancel, List.map_cons, List.map_nil, Function.comp_apply,
      Nat.succ_eq_add_one, id, List.cons_append]
    refine congrArg₂ List.cons ?_ (congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => ?_) ?_)
    · simp [FWire.ends, spot]
    · have hj := List.mem_range.1 hj
      rw [a1 _ (by omega), a2 _ (by omega)]
      simp [FWire.ends, spot, show ¬ j = k by omega]
    · simp [FWire.ends, spot]

theorem len_SDom (D : Diagram) (ks : ℕ → ℕ) :
    (D.SDom ks).length = (D.bnd.map fun p => (cidx ks (D.legChain p)).length).sum := by
  unfold SDom
  rw [List.length_flatMap]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem h1]

theorem opn_chain (p : Port) : (C.opn L).legChain p = C.legChain p :=
  legChain_congr (D := C) (D' := C.opn L) rfl rfl p

/-- What the values of the linked expansion need of `C`, its links and their ports opened. -/
structure Shut (C : Diagram) (L : List FLink) (b : DBox) : Prop where
  lone : Lone C b
  wf : WF (C.opn L)
  chain : ∀ p ∈ (C.opn L).bnd, C.legChain p = C.one (C.boxed p.node)
  ends : EndsIn C L

variable (u : Shut C L b)

include u

theorem Shut.lone' : Lone (C.opn L) b := u.lone

theorem Shut.sub {p : Port} (hp : p ∈ C.bnd) : p ∈ (C.opn L).bnd := by
  show p ∈ C.outs ++ (C.ins ++ _)
  rw [← List.append_assoc]
  exact List.mem_append_left _ hp

theorem Shut.port {l : FLink} (hl : l ∈ L) {q : Port} (hq : q ∈ [l.l1, l.l2, l.e1, l.e2]) :
    q ∈ (C.opn L).bnd :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hq⟩))

theorem Shut.good : ((C.opn L).expandK fun _ => n).Good := good_expandK u.wf _

theorem Shut.slots : ((C.opn L).expandK fun _ => n).bnd =
    ((linked (C.opn L) []).slots n).map (spot C b n) := by
  rw [u.lone'.bnd (fun p hp => crossP_bnd (good_of_WF u.wf).nodup b hp)
    fun p hp => (opn_chain p).trans (u.chain p hp)]
  unfold FamDiagram.slots
  rw [List.map_map]
  rfl

theorem Shut.slots' : ((C.linked L).famExpand n).bnd =
    (((linked (C.opn L) []).clo C.ins L).slots n).map (spot C b n) := by
  have hm : (C.linked L).mv n = id := funext (FamDiagram.mv_plain n rfl)
  have : ((C.linked L).famExpand n).bnd = (C.expandK fun _ => n).bnd := by
    simp only [FamDiagram.famExpand, Diagram.bnd, hm, List.map_id]
    rfl
  rw [this, u.lone.bnd (fun p hp => crossP_bnd (good_of_WF u.wf).nodup b (u.sub hp))
    fun p hp => u.chain p (u.sub hp)]
  unfold FamDiagram.slots
  rw [List.map_map]
  rfl

theorem Shut.slot {s : FLeg} (hs : s ∈ (linked (C.opn L) []).slots n) :
    ∃ q ∈ (C.opn L).bnd, ∃ j ∈ cps n (C.boxed q.node), s = .at q j 0 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hi, ht⟩ := (mem_SDom (C.opn L) _ _).1 ((SL_perm (D := C.opn L) _).mem_iff.1 hx)
  have hq : (C.opn L).bnd.getD x.1 Port.dflt = (C.opn L).bnd[x.1] := List.getD_eq_getElem _ _ hi
  have hm : (C.opn L).bnd[x.1] ∈ (C.opn L).bnd := List.getElem_mem hi
  rw [opn_chain, u.chain _ hm] at ht
  exact ⟨_, hm, _, (mem_one ht).1, congrArg (FLeg.at · _ 0) hq⟩

theorem Shut.has {q : Port} (hq : q ∈ C.bnd) {j : ℕ} (hj : j ∈ cps n (C.boxed q.node)) :
    FLeg.at q j 0 ∈ ((linked (C.opn L) []).clo C.ins L).slots n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  refine List.mem_map.2 ⟨(i, at1 (C.boxed C.bnd[i].node) j), (SL_perm (D := C) _).mem_iff.2
    ((mem_SDom C _ _).2 ⟨hi, ?_⟩), ?_⟩
  · show _ ∈ cidx _ (C.legChain C.bnd[i])
    rw [u.chain _ (u.sub hq)]
    exact at1_mem hj
  · show FLeg.at (C.bnd.getD i Port.dflt) ((at1 (C.boxed C.bnd[i].node) j).headD 0) 0 = _
    rw [List.getD_eq_getElem _ _ hi, headD_at1 hj]

/-- A slot of the opened expansion is an end of a piece or a slot of the linked one. -/
theorem Shut.split {s : FLeg} (hs : s ∈ (linked (C.opn L) []).slots n) :
    (∃ k ∈ FamDiagram.pieces n L, (FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s) ∨
      s ∈ ((linked (C.opn L) []).clo C.ins L).slots n := by
  obtain ⟨q, hq, j, hj, rfl⟩ := u.slot hs
  have hq : q ∈ C.outs ++ (C.ins ++ L.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]) := hq
  rw [← List.append_assoc, List.mem_append] at hq
  rcases hq with hq | hq
  · exact .inr (u.has hq hj)
  · left
    obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨b1, b2, b3, b4⟩ := u.ends l hl
    have mk : ∀ t ≤ n, FWire.link l t ∈ FamDiagram.pieces n L := fun t ht =>
      List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem (List.mem_range.2 (by omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [b1] at hj
      have hj : j < n := by simpa [cps] using hj
      exact ⟨_, mk (j + 1) (by omega), .inl (by simp [FWire.ends])⟩
    · rw [b2] at hj
      have hj : j < n := by simpa [cps] using hj
      exact ⟨_, mk j (by omega), .inr (by simp [FWire.ends, show ¬ j = n by omega])⟩
    · rw [b3] at hj
      obtain rfl : j = 0 := by simpa [cps] using hj
      exact ⟨_, mk n le_rfl, .inr (by simp [FWire.ends])⟩
    · rw [b4] at hj
      obtain rfl : j = 0 := by simpa [cps] using hj
      exact ⟨_, mk 0 (by omega), .inl (by simp [FWire.ends])⟩

theorem Shut.nodes : ((C.linked L).famExpand n).nodes = ((C.opn L).expandK fun _ => n).nodes := by
  have hn : (C.linked L).node n = id := funext (FamDiagram.node_plain n rfl rfl rfl rfl)
  have : ((C.linked L).famExpand n).nodes = (C.expandK fun _ => n).nodes := by
    simp only [FamDiagram.famExpand, hn, List.map_id]
    show _ ++ [] = _
    rw [List.append_nil]
    rfl
  rw [this]
  show (C.expand fun _ => n).nodes = ((C.opn L).expand fun _ => n).nodes
  rw [u.lone.expand, u.lone'.expand]
  rfl

theorem Shut.wires : ((C.linked L).famExpand n).wires = ((C.opn L).expandK fun _ => n).wires ++
    (FamDiagram.pieces n L).map fun k =>
      (spot C b n (FWire.ends n k).1, spot C b n (FWire.ends n k).2) := by
  have hnode : ∀ p ∈ (C.opn L).bnd, p.node ∈ C.nodes.map (·.id) := fun p hp => by
    obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 (bnd_legs u.wf hp)
    have e : p.node = y.id := by
      simp only [DNode.legs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
    rw [e]
    exact List.mem_map_of_mem hy
  rw [linked_wires u.lone u.wf.ids u.ends fun l hl =>
    ⟨hnode _ (u.port hl (by simp)), hnode _ (u.port hl (by simp))⟩]
  congr 1
  show (C.expand fun _ => n).wires = ((C.opn L).expand fun _ => n).wires
  rw [u.lone.expand, u.lone'.expand]
  rfl

theorem Shut.good' : ((C.linked L).famExpand n).Good := by
  have g := u.good (n := n)
  have hl : ((C.linked L).famExpand n).legs = ((C.opn L).expandK fun _ => n).legs := by
    unfold Diagram.legs; rw [u.nodes]
  refine good_of_count (by rw [u.nodes]; exact g.1) (fun p hp => ?_) ?_
  · rw [hl] at hp
    rcases mem_ends.1 (g.2.mem_iff.2 hp) with h | ⟨w, hw, h⟩
    · rw [u.slots] at h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      rcases u.split hs with ⟨k, hk, e⟩ | hs
      · have hw : (spot C b n (FWire.ends n k).1, spot C b n (FWire.ends n k).2) ∈
            ((C.linked L).famExpand n).wires := by
          rw [u.wires]
          exact List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        refine mem_ends.2 (.inr ⟨_, hw, ?_⟩)
        rcases e with rfl | rfl
        exacts [.inl rfl, .inr rfl]
      · exact mem_ends.2 (.inl (by rw [u.slots']; exact List.mem_map_of_mem hs))
    · exact mem_ends.2 (.inr ⟨w, by rw [u.wires]; exact List.mem_append_left _ hw, h⟩)
  · have c1 := g.2.length_eq.symm.trans (length_ends _)
    rw [hl, c1, u.wires, u.slots, u.slots', List.length_map, List.length_map, List.length_append,
      List.length_map]
    have c2 : ((linked (C.opn L) []).slots n).length = ((C.opn L).SDom fun _ => n).length := by
      simp only [FamDiagram.slots, List.length_map]
      exact (SL_perm (D := C.opn L) _).length_eq
    have c3 : (((linked (C.opn L) []).clo C.ins L).slots n).length = (C.SDom fun _ => n).length := by
      simp only [FamDiagram.slots, List.length_map]
      exact (SL_perm (D := C) _).length_eq
    have c4 : ∀ M : List FLink, (∀ l ∈ M, l ∈ L) →
        ((M.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]).map fun p =>
          (cidx (fun _ => n) (C.legChain p)).length).sum = 2 * (FamDiagram.pieces n M).length := by
      intro M
      induction M with
      | nil => intro _; rfl
      | cons l M ih =>
        intro hM
        have hl := hM l List.mem_cons_self
        obtain ⟨b1, b2, b3, b4⟩ := u.ends l hl
        have hs : ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], (cidx (fun _ => n) (C.legChain q)).length =
            (cps n (C.boxed q.node)).length := fun q hq => by
          rw [u.chain q (u.port hl hq), cidx_boxed, List.length_map]
        have hp : (FamDiagram.pieces n (l :: M)).length =
            n + 1 + (FamDiagram.pieces n M).length := by
          simp [FamDiagram.pieces, List.flatMap_cons]
        rw [List.flatMap_cons, List.map_append, List.sum_append,
          ih fun l hl => hM l (List.mem_cons_of_mem _ hl), hp]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          hs l.l1 (by simp), hs l.l2 (by simp), hs l.e1 (by simp), hs l.e2 (by simp), b1, b2, b3, b4]
        simp only [cps, ite_true, Bool.false_eq_true, ite_false, List.length_range,
          List.length_singleton]
        ring
    rw [c2, c3, len_SDom, len_SDom]
    have c5 : ((C.opn L).bnd.map fun p => (cidx (fun _ => n) ((C.opn L).legChain p)).length).sum =
        (C.bnd.map fun p => (cidx (fun _ => n) (C.legChain p)).length).sum +
          2 * (FamDiagram.pieces n L).length := by
      rw [← c4 L fun _ h => h, ← List.sum_append, ← List.map_append]
      simp only [opn_chain]
      unfold Diagram.bnd
      rw [List.append_assoc]
      rfl
    rw [c5]
    omega

theorem Shut.dim {q : Port} (hq : q ∈ (C.opn L).bnd) {j : ℕ} (hj : j ∈ cps n (C.boxed q.node)) :
    ((C.opn L).expandK fun _ => n).portDim (conc C b n j q) = C.portDim q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  have h1 := bdims_expandK u.wf fun _ => n
  unfold Diagram.bdims at h1
  rw [u.slots] at h1
  unfold FamDiagram.slots at h1
  rw [List.map_map, List.map_map] at h1
  have hm : (i, at1 (C.boxed (C.opn L).bnd[i].node) j) ∈ (C.opn L).SL fun _ => n := by
    refine (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨hi, ?_⟩)
    show _ ∈ cidx _ ((C.opn L).legChain (C.opn L).bnd[i])
    rw [opn_chain, u.chain _ hq]
    exact at1_mem hj
  have h2 := List.map_inj_left.1 h1 _ hm
  have e : (linked (C.opn L) []).base.bnd.getD i Port.dflt = (C.opn L).bnd[i] :=
    List.getD_eq_getElem _ _ hi
  have e' : (C.opn L).bnd.getD i Port.dflt = (C.opn L).bnd[i] := List.getD_eq_getElem _ _ hi
  simp only [Function.comp_apply, spot, e, e', headD_at1 hj] at h2
  exact h2

theorem Shut.pdim : ((C.linked L).famExpand n).portDim =
    ((C.opn L).expandK fun _ => n).portDim := by
  unfold portDim; rw [u.nodes]

theorem Shut.bdims : ((C.linked L).famExpand n).bdims =
    (C.SL fun _ => n).map fun x => C.portDim (C.bnd.getD x.1 Port.dflt) := by
  unfold Diagram.bdims
  rw [u.slots', u.pdim]
  unfold FamDiagram.slots
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨hi, ht⟩ := (mem_SDom C _ _).1 ((SL_perm (D := C) _).mem_iff.1 hx)
  have hm : C.bnd[x.1] ∈ C.bnd := List.getElem_mem hi
  rw [u.chain _ (u.sub hm)] at ht
  have e : C.bnd.getD x.1 Port.dflt = C.bnd[x.1] := List.getD_eq_getElem _ _ hi
  show ((C.opn L).expandK fun _ => n).portDim
    (conc C b n (x.2.headD 0) (C.bnd.getD x.1 Port.dflt)) = C.portDim (C.bnd.getD x.1 Port.dflt)
  rw [e]
  exact u.dim (u.sub hm) (mem_one ht).1

theorem Shut.piece {d : FWire → ℕ} {E : Env}
    (hd : ∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t, E.dimv (C.portDim q) = d (.link l t))
    {k : FWire} (hk : k ∈ FamDiagram.pieces n L) :
    E.dimv (((C.opn L).expandK fun _ => n).portDim (spot C b n (FWire.ends n k).1)) = d k ∧
      ∀ q j t, ((FWire.ends n k).1 = .at q j t ∨ (FWire.ends n k).2 = .at q j t) →
        E.dimv (C.portDim q) = d k := by
  obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
  have ht := List.mem_range.1 ht
  obtain ⟨b1, b2, b3, b4⟩ := u.ends l hl
  constructor
  · by_cases h0 : t = 0
    · subst h0
      simp only [FWire.ends, ite_true, spot]
      rw [u.dim (u.port hl (by simp)) (by rw [b4]; simp [cps])]
      exact hd l hl _ (by simp) _
    · simp only [FWire.ends, h0, ite_false, spot]
      rw [u.dim (u.port hl (by simp)) (by rw [b1]; simp [cps]; omega)]
      exact hd l hl _ (by simp) _
  · intro q j t' e
    refine hd l hl q ?_ t
    simp only [FWire.ends] at e
    rcases e with e | e <;> split_ifs at e <;> cases e <;> simp

/-- The slot values at link values in range are in range. -/
theorem Shut.lt {d : FWire → ℕ} {E : Env} {σ : ℕ → ℕ}
    (hd : ∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t, E.dimv (C.portDim q) = d (.link l t))
    (hσ : ((C.linked L).famExpand n).InRange E σ)
    (x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (d k)) :
    ((C.opn L).expandK fun _ => n).InRange E
      ((linked (C.opn L) []).openVal n C.ins L σ (FamDiagram.onPieces n x)) := by
  intro i hi
  have hi1 : i < ((linked (C.opn L) []).slots n).length := by
    have := congrArg List.length (u.slots (n := n))
    rw [List.length_map] at this
    exact this ▸ hi
  have hs := List.getElem_mem hi1
  have hg : ((linked (C.opn L) []).slots n).getD i (.at Port.dflt 0 0) =
    ((linked (C.opn L) []).slots n)[i] := List.getD_eq_getElem _ _ hi1
  obtain ⟨q, hq, j, hj, e⟩ := u.slot hs
  have hD : ((C.opn L).expandK fun _ => n).bdims.getD i 0 = C.portDim q := by
    unfold Diagram.bdims
    rw [u.slots, List.map_map, List.getD_eq_getElem _ _ (by simpa using hi1), List.getElem_map]
    simp only [Function.comp_apply, e, spot]
    exact u.dim hq hj
  rw [hD]
  rw [e] at hs hg
  unfold FamDiagram.openVal
  rw [hg]
  cases hf : (FamDiagram.pieces n L).find? fun k =>
      decide ((FWire.ends n k).1 = FLeg.at q j 0 ∨ (FWire.ends n k).2 = FLeg.at q j 0) with
  | some k =>
    have hm := List.mem_of_find?_eq_some hf
    have e : (FWire.ends n k).1 = FLeg.at q j 0 ∨ (FWire.ends n k).2 = FLeg.at q j 0 := by
      simpa using List.find?_some hf
    simp only [FamDiagram.onPieces, hm, dite_true]
    exact lt_of_lt_of_eq (x ⟨k, hm⟩).2 ((u.piece hd hm).2 q j 0 e).symm
  | none =>
    simp only
    have hs' := (u.split hs).resolve_left fun ⟨k, hk, h⟩ =>
      List.find?_eq_none.1 hf k hk (decide_eq_true h)
    have hi' := List.idxOf_lt_length_iff.2 hs'
    have hi2 : (((linked (C.opn L) []).clo C.ins L).slots n).idxOf (.at q j 0) <
        ((C.linked L).famExpand n).bnd.length := by
      rw [u.slots', List.length_map]; exact hi'
    refine lt_of_lt_of_eq (hσ _ hi2) (congrArg E.dimv ?_)
    unfold Diagram.bdims
    rw [u.slots', u.pdim, List.map_map, List.getD_eq_getElem _ _ (by simpa using hi'),
      List.getElem_map, List.getElem_idxOf]
    exact u.dim hq hj

/-- The entry of `C` with its links as a sum over their values of the entry with them open. -/
theorem Shut.eval {d : FWire → ℕ} {E : Env}
    (hd : ∀ l ∈ L, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t, E.dimv (C.portDim q) = d (.link l t))
    (σ : ℕ → ℕ) : ((C.linked L).famExpand n).eval E σ =
      ∑ x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (d k),
        ((C.opn L).expandK fun _ => n).eval E
          ((linked (C.opn L) []).openVal n C.ins L σ (FamDiagram.onPieces n x)) := by
  have gA := u.good (n := n)
  have gB := u.good' (n := n)
  have hw := u.wires (n := n)
  have hS := u.slots (n := n)
  have hS' := u.slots' (n := n)
  have hP := fun k (hk : k ∈ FamDiagram.pieces n L) => (u.piece hd hk).1
  have hsp := fun s (hs : s ∈ (linked (C.opn L) []).slots n) => u.split hs
  have hp := u.pdim (n := n)
  have hN := u.nodes (n := n)
  generalize (C.linked L).famExpand n = B at *
  generalize ((C.opn L).expandK fun _ => n) = A at *
  have hnd : (FamDiagram.pieces n L).Nodup := by
    have := gB.wires_nodup
    rw [hw] at this
    exact List.Nodup.of_map _ (List.nodup_append.1 this).2.1
  have hcard : Fintype.card {k // k ∈ FamDiagram.pieces n L} = (FamDiagram.pieces n L).length := by
    rw [Fintype.card_of_subtype (FamDiagram.pieces n L).toFinset fun k => by simp,
      List.toFinset_card_of_nodup hnd]
  let τ : ((i : Fin A.wires.length) → Fin (E.dimv (A.portDim (A.wires[i]).1))) → ℕ → ℕ :=
    fun a j => if h : j < A.wires.length then a ⟨j, h⟩ else 0
  have hA : ∀ σ, A.eval E σ = ∑ a : (i : Fin A.wires.length) → Fin (E.dimv (A.portDim (A.wires[i]).1)),
      A.prodAt E σ (τ a) := fun σ =>
    eval_index gA E (fun i : Fin A.wires.length => A.wires[i]) (by simp)
      (fun w => by
        rw [List.mem_iff_getElem]
        exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩) _ (fun _ => rfl) σ _
      fun a g hg hb => prod_eq_prodAt gA E g σ (τ a) hb fun j hj => by
        have := hg ⟨j, hj⟩
        simpa [τ, hj] using this
  simp only [hA]
  let β : Fin A.wires.length ⊕ {k // k ∈ FamDiagram.pieces n L} → ℕ :=
    Sum.elim (fun i => E.dimv (A.portDim (A.wires[i]).1)) fun k => d k
  have h1 : B.eval E σ = ∑ x : (i : Fin A.wires.length ⊕ {k // k ∈ FamDiagram.pieces n L}) →
      Fin (β i), A.prodAt E ((linked (C.opn L) []).openVal n C.ins L σ
        (FamDiagram.onPieces (d := d) n fun k => x (.inr k))) (τ fun i => x (.inl i)) := by
    refine eval_index gB E (Sum.elim (fun i : Fin A.wires.length => A.wires[i])
      fun k : {k // k ∈ FamDiagram.pieces n L} =>
        (spot C b n (FWire.ends n k).1, spot C b n (FWire.ends n k).2)) ?_ (fun w => ?_) β
      (fun i => ?_) σ _ fun x g hg hb => ?_
    · rw [Fintype.card_sum, Fintype.card_fin, hcard, hw, List.length_append, List.length_map]
    · rw [hw, List.mem_append, List.mem_map, List.mem_iff_getElem]
      constructor
      · rintro (⟨i, hi, e⟩ | ⟨k, hk, e⟩)
        exacts [⟨.inl ⟨i, hi⟩, e⟩, ⟨.inr ⟨k, hk⟩, e⟩]
      · rintro ⟨i | k, e⟩
        exacts [.inl ⟨i, i.2, e⟩, .inr ⟨k, k.2, e⟩]
    · rw [hp]
      cases i with
      | inl i => rfl
      | inr k => exact hP k k.2
    · rw [hN]
      refine prod_eq_prodAt gA E g _ _ (fun i hi => ?_) fun j hj => ?_
      · have hi' : i < ((linked (C.opn L) []).slots n).length := by
          have := congrArg List.length hS
          rw [List.length_map] at this
          exact this ▸ hi
        have e1 : A.bnd[i] = spot C b n (((linked (C.opn L) []).slots n)[i]) := by
          have := List.getElem_of_eq hS hi
          rw [this, List.getElem_map]
        have hs := List.getElem_mem hi'
        have hgd : ((linked (C.opn L) []).slots n).getD i (.at Port.dflt 0 0) =
          ((linked (C.opn L) []).slots n)[i] := List.getD_eq_getElem _ _ hi'
        rw [e1]
        unfold FamDiagram.openVal
        rw [hgd]
        generalize ((linked (C.opn L) []).slots n)[i] = s at *
        cases hf : (FamDiagram.pieces n L).find? fun k =>
            decide ((FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s) with
        | some k =>
          have hm := List.mem_of_find?_eq_some hf
          have e : (FWire.ends n k).1 = s ∨ (FWire.ends n k).2 = s := by
            simpa using List.find?_some hf
          have := hg (.inr ⟨k, hm⟩)
          simp only [FamDiagram.onPieces, hm, dite_true]
          rcases e with e | e
          · rw [← e]; exact this.1
          · rw [← e]; exact this.2
        | none =>
          have hs' := (hsp s hs).resolve_left fun ⟨k, hk, h⟩ =>
            List.find?_eq_none.1 hf k hk (decide_eq_true h)
          have hk := List.idxOf_lt_length_iff.2 hs'
          have hk' : (((linked (C.opn L) []).clo C.ins L).slots n).idxOf s < B.bnd.length := by
            rw [hS', List.length_map]; exact hk
          have := hb _ hk'
          rw [List.getElem_of_eq hS' hk', List.getElem_map, List.getElem_idxOf] at this
          exact this
      · have := hg (.inl ⟨j, hj⟩)
        simpa [τ, hj] using this
  rw [h1, ← Fintype.sum_prod_type_right']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi fun i => Fin (β i)) _ _ fun _ => rfl

end shut

end Diagram

end ArchytasZX
