/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainEnds
import ArchytasZX.ChainNode
import ArchytasZX.FamDEqual

/-!
# Chain boxes with links on the boundary

`hold` puts a phaseless Z(1 -> 1) in front of each boundary link port of a chain box, `dropEnd`
takes such a spider away again, its slot going to the port wired to its other leg (a spider with
both legs on the boundary stays), and `expandOpen` expands the held box and drops every held
spider. `dropEnds_toNet`: the diagram before and after the drops has equal networks;
`DEqual_of_heldNet`: an equation of two held expansions' networks as `DEqual` of the
dropped ones.
`ChainNode.cyclic_every_diagrams`: the start and the goal of ChainNode.lean as diagrams.
-/

namespace ArchytasZX

namespace Diagram

open Finset

/-- The spider with the legs `e.1` on the boundary and `e.2` dropped, `e.2`'s partner in its
slot; the diagram itself when `e.2` has no wire. -/
def dropEnd (X : Diagram) (e : Port × Port) : Diagram :=
  match X.partner e.2 with
  | none => X
  | some P =>
    { X with
      nodes := X.nodes.filter fun n => !decide (n.id = e.1.node)
      wires := X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2)
      outs := X.outs.map fun r => if r = e.1 then P else r
      ins := X.ins.map fun r => if r = e.1 then P else r }

/-- `dropEnd` at each entry in turn. -/
def dropEnds (X : Diagram) (es : List (Port × Port)) : Diagram := es.foldl dropEnd X

/-- The boundary link ports of `c`, inputs first. -/
def openPorts (D : Diagram) (c : DChain) : List Port :=
  (D.ins ++ D.outs).filter fun p => c.links.any fun l => decide (l.1 = p ∨ l.2 = p)

/-- The legs of the spider held at the `i`-th boundary link port `p`: on the boundary, and
wired to `p`. -/
def heldLegs (D : Diagram) (i : ℕ) (p : Port) : Port × Port :=
  (⟨D.fresh + i, p.out, 0⟩, ⟨D.fresh + i, !p.out, 0⟩)

/-- The held spiders' legs. -/
def held (D : Diagram) (c : DChain) : List (Port × Port) :=
  (D.openPorts c).zipIdx.map fun q => D.heldLegs q.2 q.1

/-- `D` with a phaseless Z(1 -> 1) in front of each boundary link port of `c`. -/
def hold (D : Diagram) (c : DChain) : Diagram :=
  let ps := (D.openPorts c).zipIdx
  let slot := fun r => match (D.openPorts c).idxOf? r with
    | some i => (D.heldLegs i r).1
    | none => r
  { D with
    nodes := D.nodes ++ ps.map fun q =>
      ⟨D.fresh + q.2, .Z, D.portDim q.1, 0, [D.portDim q.1], [D.portDim q.1]⟩
    wires := D.wires ++ ps.map fun q =>
      if q.1.out then (q.1, (D.heldLegs q.2 q.1).2) else ((D.heldLegs q.2 q.1).2, q.1)
    outs := D.outs.map slot
    ins := D.ins.map slot }

/-- The chain box `c`, its links open on the boundary, instantiated at `k`. -/
def expandOpen (D : Diagram) (c : DChain) (k : ℕ) : Diagram :=
  ((D.hold c).expandChain c k).dropEnds (D.held c)

/-! ## A port labelling -/

/-- `lab` reads slot `i` at boundary port `i`, both ends of a wire alike, distinct wires apart
and above the slots; every leg lies on the boundary or a wire. -/
structure LabOK (X : Diagram) (lab : Port → ℕ) : Prop where
  bnd : ∀ i (hi : i < X.bnd.length), lab X.bnd[i] = i
  wires : ∀ w ∈ X.wires, lab w.1 = lab w.2
  ports : X.portsOK
  nd : (X.wires.map fun w => lab w.1).Nodup
  lo : ∀ w ∈ X.wires, X.bnd.length ≤ lab w.1

theorem LabOK.toNet {X : Diagram} {lab : Port → ℕ} (h : X.LabOK lab) (E : Env)
    (hD : ∀ x y, labDim E x = labDim E y) (o : ℕ) (ho : X.bnd.length ≤ o) :
    Equal E 1 (X.toNet o) 1 (X.netBy lab) :=
  equal_netBy X E o lab ho h.bnd h.wires h.ports h.nd h.lo fun _ _ => hD _ _

/-- `e` is the legs of a phaseless spider or identity `1 -> 1` of `X`, `e.1` on the boundary. -/
structure HeldAt (X : Diagram) (e : Port × Port) : Prop where
  node : X.nodes.filter (fun n => decide (n.id = e.1.node)) = [⟨e.1.node, .Z, 0, 0, [0], [0]⟩] ∨
    X.nodes.filter (fun n => decide (n.id = e.1.node)) = [⟨e.1.node, .I, 0, 0, [0], [0]⟩]
  bnd : e.1 ∈ X.bnd
  legs : e.1 = ⟨e.1.node, e.1.out, 0⟩ ∧ e.2 = ⟨e.1.node, !e.1.out, 0⟩

theorem okPort_mem {X : Diagram} {p : Port} (h : X.okPort p = true) :
    p ∈ X.bnd ∨ ∃ w ∈ X.wires, w.1 = p ∨ w.2 = p := by
  unfold okPort locate at h
  cases hb : X.bnd.idxOf? p with
  | some i =>
    obtain ⟨hi, he, -⟩ := List.idxOf?_eq_some_iff.1 hb
    exact .inl (he ▸ List.getElem_mem hi)
  | none =>
    rw [hb] at h
    cases hf : X.wires.findIdx? (fun w => decide (w.1 = p ∨ w.2 = p)) with
    | none => rw [hf] at h; simp at h
    | some j =>
      obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      exact .inr ⟨_, List.getElem_mem hj, by simpa using hp⟩

theorem partner_mem {X : Diagram} {q P : Port} (h : X.partner q = some P) :
    ∃ w ∈ X.wires, (w.1 = q ∧ w.2 = P) ∨ (w.2 = q ∧ w.1 = P) := by
  unfold partner at h
  obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hw
  have hp : w.1 = q ∨ w.2 = q := by simpa using List.find?_some hw
  refine ⟨w, hm, ?_⟩
  split_ifs at e with h1
  · exact .inl ⟨h1, e⟩
  · exact .inr ⟨hp.resolve_left h1, e⟩

theorem dropEnd_bnd {X : Diagram} {e : Port × Port} {P : Port} (h : X.partner e.2 = some P) :
    (X.dropEnd e).bnd = X.bnd.map fun r => if r = e.1 then P else r := by
  unfold dropEnd
  rw [h]
  simp [bnd]

theorem dropEnd_len (X : Diagram) (e : Port × Port) : (X.dropEnd e).bnd.length = X.bnd.length := by
  cases h : X.partner e.2 with
  | none => unfold dropEnd; rw [h]
  | some P => rw [dropEnd_bnd h, List.length_map]

theorem dropEnd_nodes {X : Diagram} {e : Port × Port} {P : Port} (h : X.partner e.2 = some P) :
    (X.dropEnd e).nodes = X.nodes.filter fun n => !decide (n.id = e.1.node) := by
  unfold dropEnd; rw [h]

theorem dropEnd_wires {X : Diagram} {e : Port × Port} {P : Port} (h : X.partner e.2 = some P) :
    (X.dropEnd e).wires = X.wires.filter fun w => !decide (w.1 = e.2 ∨ w.2 = e.2) := by
  unfold dropEnd; rw [h]

theorem legsZero_dropEnd {X : Diagram} (h : X.legsZero) (e : Port × Port) :
    (X.dropEnd e).legsZero := by
  cases hp : X.partner e.2 with
  | none => unfold dropEnd; rw [hp]; exact h
  | some P =>
    intro n hn
    rw [dropEnd_nodes hp] at hn
    exact h n (List.mem_filter.1 hn).1

theorem HeldAt.dropEnd {X : Diagram} {e e' : Port × Port} (h : X.HeldAt e')
    (hne : e'.1.node ≠ e.1.node) : (X.dropEnd e).HeldAt e' := by
  cases hp : X.partner e.2 with
  | none => unfold Diagram.dropEnd; rw [hp]; exact h
  | some P =>
    have hf : (X.dropEnd e).nodes.filter (fun n => decide (n.id = e'.1.node)) =
        X.nodes.filter (fun n => decide (n.id = e'.1.node)) := by
      rw [dropEnd_nodes hp, List.filter_filter]
      refine List.filter_congr fun n _ => ?_
      by_cases hn : n.id = e'.1.node
      · simp [hn, hne]
      · simp [hn]
    refine ⟨by rw [hf]; exact h.node, ?_, h.legs⟩
    rw [dropEnd_bnd hp]
    exact List.mem_map.2 ⟨e'.1, h.bnd, ite_eq_right fun he => hne (congrArg Port.node he)⟩

/-- A 1 -> 1 spider or identity in a network is the phaseless Z spider there. -/
theorem equal_head (E : Env) (hφ : ∀ j, E.phase 0 j = 0) (n : Node) (o i d : ℕ)
    (hn : n = ⟨.Z, [o], [i], d, 0⟩ ∨ n = ⟨.I, [o], [i], d, 0⟩) (C : List Node) (iC b : List ℕ) :
    Equal E 1 ⟨n :: C, iC, b⟩ 1 ⟨⟨.Z, [o], [i], d, 0⟩ :: C, iC, b⟩ := by
  rcases hn with rfl | rfl
  · exact Equal.refl E 1 _
  · refine ChainNode.Equal.of_prod E _ _ rfl rfl fun σ => ?_
    simp only [prodVal, List.map_cons, List.prod_cons, ChainNode.val_z11 E σ o i d hφ]

/-- One drop keeps a labelling and the network. -/
theorem LabOK.dropEnd {X : Diagram} {lab : Port → ℕ} (h : X.LabOK lab) {e : Port × Port}
    (he : X.HeldAt e) (E : Env) (hD : ∀ x, labDim E x = E.dimv 0) (hφ : ∀ j, E.phase 0 j = 0) :
    ∃ lab', (X.dropEnd e).LabOK lab' ∧
      Equal E 1 (X.netBy lab) 1 ((X.dropEnd e).netBy lab') := by
  cases hp : X.partner e.2 with
  | none =>
    refine ⟨lab, ?_, ?_⟩ <;> unfold Diagram.dropEnd <;> rw [hp]
    · exact h
    · exact Equal.refl E 1 _
  | some P =>
    obtain ⟨w, hw, hwe⟩ := partner_mem hp
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he.bnd
    have li : lab e.1 = i := by rw [← hie]; exact h.bnd i hi
    have lq : lab e.2 = lab w.1 := by
      rcases hwe with ⟨a, -⟩ | ⟨a, -⟩
      · rw [a]
      · rw [h.wires w hw, a]
    have lP : lab P = lab w.1 := by
      rcases hwe with ⟨-, a⟩ | ⟨-, a⟩
      · rw [h.wires w hw, a]
      · rw [a]
    have hlo : X.bnd.length ≤ lab w.1 := h.lo w hw
    have hab : lab w.1 ≠ i := by omega
    set a := lab w.1
    set f : ℕ → ℕ := swapTo a i
    have fa : f a = i := by simp [f, swapTo]
    have fo : ∀ x, x ≠ a → f x = x := fun x hx => by simp [f, swapTo, hx]
    have one : ∀ w' ∈ X.wires, lab w'.1 = a → w' = w := fun w' hw' e' =>
      List.inj_on_of_nodup_map h.nd hw' hw e'
    have hwt : (w.1 = e.2 ∨ w.2 = e.2) := hwe.imp (·.1) (·.1)
    have keep : ∀ w' ∈ X.wires, (!decide (w'.1 = e.2 ∨ w'.2 = e.2)) = !decide (lab w'.1 = a) := by
      intro w' hw'
      congr 1
      refine decide_eq_decide.2 ⟨fun hh => ?_, fun hh => ?_⟩
      · rcases hh with hh | hh
        · rw [hh, lq]
        · rw [h.wires w' hw', hh, lq]
      · rw [one w' hw' hh]; exact hwt
    have hW : (X.dropEnd e).wires = X.wires.filter fun w' => !decide (lab w'.1 = a) := by
      rw [dropEnd_wires hp]
      exact List.filter_congr keep
    have hWl : (X.dropEnd e).wires.map (fun w' => f (lab w'.1)) =
        (X.dropEnd e).wires.map fun w' => lab w'.1 := by
      refine List.map_congr_left fun w' hw' => fo _ ?_
      rw [hW] at hw'
      simpa using (List.mem_filter.1 hw').2
    have hperm : (a :: (X.dropEnd e).wires.map fun w' => lab w'.1).Perm
        (X.wires.map fun w' => lab w'.1) := by
      have hs := (List.filter_append_perm (fun w' : Port × Port => decide (lab w'.1 = a))
        X.wires).map fun w' => lab w'.1
      have h1 : (X.wires.filter fun w' => decide (lab w'.1 = a)).map (fun w' => lab w'.1) = [a] := by
        have hnd : (X.wires.filter fun w' => decide (lab w'.1 = a)).Nodup :=
          (List.Nodup.of_map _ h.nd).filter _
        have hall : ∀ w' ∈ X.wires.filter (fun w' => decide (lab w'.1 = a)), w' = w :=
          fun w' hw' => one w' (List.mem_filter.1 hw').1 (by simpa using (List.mem_filter.1 hw').2)
        have hmem : w ∈ X.wires.filter fun w' => decide (lab w'.1 = a) :=
          List.mem_filter.2 ⟨hw, by simp [a]⟩
        have : X.wires.filter (fun w' => decide (lab w'.1 = a)) = [w] := by
          refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton w)).2
            fun x => ⟨fun hx => List.mem_singleton.2 (hall x hx), fun hx => ?_⟩)
          rw [List.mem_singleton.1 hx]; exact hmem
        rw [this]; rfl
      rw [List.map_append, h1, ← hW] at hs
      exact hs
    have hB := dropEnd_bnd hp
    have hok : (X.dropEnd e).LabOK (fun p => f (lab p)) := by
      refine ⟨fun j hj => ?_, fun w' hw' => ?_, fun n hn => ?_, ?_, fun w' hw' => ?_⟩
      · have hj' : j < X.bnd.length := by rwa [dropEnd_len] at hj
        have hg : (X.dropEnd e).bnd[j] = if X.bnd[j] = e.1 then P else X.bnd[j] := by
          rw [getElem_eq_of hB j hj, List.getElem_map]
        rw [hg]
        split_ifs with hc
        · rw [lP, fa, ← li, ← hc]; exact h.bnd j hj'
        · rw [h.bnd j hj', fo j (by omega)]
      · rw [hW] at hw'
        show f (lab w'.1) = f (lab w'.2)
        rw [h.wires w' (List.mem_filter.1 hw').1]
      · rw [dropEnd_nodes hp] at hn
        obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
        have hid : n.id ≠ e.1.node := by simpa using hn2
        have key : ∀ p : Port, p.node = n.id → X.okPort p = true → (X.dropEnd e).okPort p = true := by
          intro p hpn hpk
          refine okPort_of_mem _ p ?_
          have pe1 : p ≠ e.1 := fun hh => hid (by rw [← hpn, hh])
          have pe2 : p ≠ e.2 := fun hh => hid (by rw [← hpn, hh, he.legs.2])
          rcases okPort_mem hpk with hb | ⟨w', hw', hwp⟩
          · left
            rw [hB]
            exact List.mem_map.2 ⟨p, hb, ite_eq_right pe1⟩
          · by_cases hc : w'.1 = e.2 ∨ w'.2 = e.2
            · left
              have hww : w' = w := one w' hw' (by
                have := keep w' hw'
                simpa [hc] using this.symm)
              have hpP : p = P := by
                rw [hww] at hwp
                rcases hwe with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hwp with b | b
                · exact absurd (b.symm.trans a1) pe2
                · exact b.symm.trans a2
                · exact b.symm.trans a2
                · exact absurd (b.symm.trans a1) pe2
              rw [hB, hpP]
              exact List.mem_map.2 ⟨e.1, he.bnd, ite_eq_left rfl⟩
            · right
              refine ⟨w', ?_, hwp⟩
              rw [dropEnd_wires hp]
              exact List.mem_filter.2 ⟨hw', by simpa using hc⟩
        exact ⟨fun j hj => key _ rfl ((h.ports n hn1).1 j hj),
          fun j hj => key _ rfl ((h.ports n hn1).2 j hj)⟩
      · rw [hWl]
        exact (List.nodup_cons.1 (hperm.nodup_iff.2 h.nd)).2
      · have hm : f (lab w'.1) ∈ (X.dropEnd e).wires.map (fun w' => f (lab w'.1)) :=
          List.mem_map.2 ⟨w', hw', rfl⟩
        rw [hWl] at hm
        obtain ⟨w2, hw2, e2⟩ := List.mem_map.1 hm
        rw [hW] at hw2
        show (X.dropEnd e).bnd.length ≤ f (lab w'.1)
        rw [← e2, dropEnd_len]
        exact h.lo w2 (List.mem_filter.1 hw2).1
    refine ⟨fun p => f (lab p), hok, ?_⟩
    obtain ⟨kd, hkd, hnode⟩ : ∃ kd : Kind, (kd = .Z ∨ kd = .I) ∧
        X.nodes.filter (fun n => decide (n.id = e.1.node)) = [⟨e.1.node, kd, 0, 0, [0], [0]⟩] :=
      he.node.elim (fun hh => ⟨_, .inl rfl, hh⟩) fun hh => ⟨_, .inr rfl, hh⟩
    set C := ((X.dropEnd e).nodes.map (·.node lab))
    set oo := lab ⟨e.1.node, true, 0⟩
    set ii := lab ⟨e.1.node, false, 0⟩
    have hN : (DNode.mk e.1.node kd 0 0 [0] [0]).node lab = ⟨kd, [oo], [ii], 0, 0⟩ := by
      simp [DNode.node, oo, ii]
    have hoi : (oo = i ∧ ii = a) ∨ (oo = a ∧ ii = i) := by
      obtain ⟨l1, l2⟩ := he.legs
      cases hout : e.1.out with
      | true =>
        rw [hout] at l1 l2
        exact .inl ⟨by rw [← li, l1], by rw [← lq, l2]; rfl⟩
      | false =>
        rw [hout] at l1 l2
        exact .inr ⟨by rw [← lq, l2]; rfl, by rw [← li, l1]⟩
    have hnp : ((⟨kd, [oo], [ii], 0, 0⟩ : Node) :: C).Perm (X.nodes.map (·.node lab)) := by
      have hs := (List.filter_append_perm (fun n : DNode => decide (n.id = e.1.node))
        X.nodes).map (·.node lab)
      rw [List.map_append, hnode, List.map_singleton, hN, ← dropEnd_nodes hp] at hs
      exact hs
    have hb : i ∈ List.range X.bnd.length := List.mem_range.2 hi
    have hbC : i ∉ ([] : List ℕ) ++ (X.dropEnd e).wires.map fun w' => lab w'.1 := by
      intro hm
      rw [List.nil_append] at hm
      obtain ⟨w2, hw2, e2⟩ := List.mem_map.1 hm
      rw [hW] at hw2
      have := h.lo w2 (List.mem_filter.1 hw2).1
      omega
    have d1 := equal_head E hφ ⟨kd, [oo], [ii], 0, 0⟩ oo ii 0
      (hkd.imp (fun hh => by rw [hh]) fun hh => by rw [hh]) C
      (a :: (X.dropEnd e).wires.map fun w' => lab w'.1) (List.range X.bnd.length)
    have d2 := Equal.dropSpider E [] C [] ((X.dropEnd e).wires.map fun w' => lab w'.1)
      (List.range X.bnd.length) a i 0 ⟨.Z, [oo], [ii], 0, 0⟩
      (hoi.elim (fun hh => .inr (by rw [hh.1, hh.2])) fun hh => .inl (by rw [hh.1, hh.2]))
      hφ (hD i).le (hD a) hab hb hbC
    have d3 := (d1.trans d2).reorderL E (A' := X.netBy lab) hnp hperm (List.Perm.refl _)
    refine d3.trans ?_
    refine (congrArg (Equal E 1 _ 1) ?_).mp (Equal.refl E 1 _)
    unfold netBy
    rw [hWl, dropEnd_len, List.nil_append, List.nil_append, List.map_map]
    congr 1
    exact List.map_congr_left fun n _ => node_rename n lab f

/-- The drops in turn keep a labelling, the network, the slots and zero legs. -/
theorem LabOK.dropEnds (E : Env) (hD : ∀ x, labDim E x = E.dimv 0) (hφ : ∀ j, E.phase 0 j = 0) :
    ∀ (es : List (Port × Port)) {X : Diagram} {lab : Port → ℕ}, X.LabOK lab →
      (∀ e ∈ es, X.HeldAt e) → (es.map (·.1.node)).Nodup →
      ∃ lab', (X.dropEnds es).LabOK lab' ∧
        Equal E 1 (X.netBy lab) 1 ((X.dropEnds es).netBy lab')
  | [], _, lab, h, _, _ => ⟨lab, h, Equal.refl E 1 _⟩
  | e :: es, X, lab, h, he, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨lab1, h1, e1⟩ := h.dropEnd (he e List.mem_cons_self) E hD hφ
    obtain ⟨lab2, h2, e2⟩ := LabOK.dropEnds E hD hφ es h1 (fun e' he' =>
      (he e' (List.mem_cons_of_mem _ he')).dropEnd fun hh =>
        hn.1 (List.mem_map.2 ⟨e', he', hh⟩)) hn.2
    exact ⟨lab2, h2, e1.trans e2⟩

theorem dropEnds_len : ∀ (es : List (Port × Port)) (X : Diagram),
    (X.dropEnds es).bnd.length = X.bnd.length
  | [], _ => rfl
  | e :: es, X => (dropEnds_len es (X.dropEnd e)).trans (dropEnd_len X e)

theorem legsZero_dropEnds : ∀ (es : List (Port × Port)) {X : Diagram}, X.legsZero →
    (X.dropEnds es).legsZero
  | [], _, h => h
  | e :: es, _, h => legsZero_dropEnds es (legsZero_dropEnd h e)

/-! ## The expansion -/

variable {D : Diagram} {c : DChain} {W : ℕ}

theorem ChainFamOK.labOK (h : ChainFamOK D c W) (k : ℕ) :
    (D.expandChain c k).LabOK (D.chLabK c W k) := by
  have hXb : (D.expandChain c k).bnd = D.bnd := h.closed.bnd_expand k
  have hperm := h.intX k
  refine ⟨fun i hi => ?_, h.hwX k, h.portsX k, hperm.nodup_iff.2 (h.famQ_nodup k), fun w hw => ?_⟩
  · have hi' : i < D.bnd.length := hXb ▸ hi
    rw [getElem_eq_of hXb i hi]
    have hl := h.bndL i hi'
    have hW := h.W_gt
    rw [labK_low k _ (h.bndIds _ (List.getElem_mem _)) (by rw [hl]; omega), hl]
  · rw [hXb]
    exact h.famQ_ge k _ (hperm.mem_iff.1 (List.mem_map.2 ⟨w, hw, rfl⟩))

/-- `es` are the legs of distinct phaseless spiders or identities outside the box. -/
def heldOK (D : Diagram) (c : DChain) (es : List (Port × Port)) : Bool :=
  decide ((es.map (·.1.node)).Nodup) && es.all fun e =>
    (decide (D.nodes.filter (fun n => decide (n.id = e.1.node)) =
        [⟨e.1.node, .Z, 0, 0, [0], [0]⟩]) ||
      decide (D.nodes.filter (fun n => decide (n.id = e.1.node)) =
        [⟨e.1.node, .I, 0, 0, [0], [0]⟩])) &&
    decide (e.1 ∈ D.bnd) && decide (e.1.node ∉ c.box.nodes) && decide (e.1.node < D.fresh) &&
    decide (e.1 = ⟨e.1.node, e.1.out, 0⟩ ∧ e.2 = ⟨e.1.node, !e.1.out, 0⟩)

theorem heldAt_expand (h : ChainFamOK D c W) {es : List (Port × Port)}
    (hs : D.heldOK c es = true) (k : ℕ) :
    (es.map (·.1.node)).Nodup ∧ ∀ e ∈ es, (D.expandChain c k).HeldAt e := by
  simp only [heldOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
  refine ⟨hs.1, fun e he => ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs.2 e he
  have hf : (D.expandChain c k).nodes.filter (fun n => decide (n.id = e.1.node)) =
      D.nodes.filter fun n => decide (n.id = e.1.node) := by
    rw [h.closed.nodes_expand k]
    induction D.nodes with
    | nil => rfl
    | cons n ns ih =>
      rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
      split_ifs with hb hc hc
      · exact absurd (by simpa using hc : n.id = e.1.node) fun hh => h3 (hh ▸ hb)
      · rw [List.filter_eq_nil_iff.2, List.nil_append]
        intro m hm
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm
        have : D.fresh ≤ (D.cpNodeAt c j n).id := by
          show D.fresh ≤ D.cpId c.box j n.id
          unfold cpId; omega
        simp only [decide_eq_true_eq]
        omega
      · simp [hc]
      · simp [hc]
  exact ⟨by rw [hf]; exact h1, by rw [h.closed.bnd_expand k]; exact h2, h5⟩

/-- A closed chain expansion's network before and after the drops of `es`. -/
theorem dropEnds_toNet (h : ChainFamOK D c W) {es : List (Port × Port)}
    (hs : D.heldOK c es = true) (E : Env) (hD : ∀ x, labDim E x = E.dimv 0)
    (hφ : ∀ j, E.phase 0 j = 0) (k o : ℕ) (ho : D.bnd.length ≤ o) :
    ((D.expandChain c k).dropEnds es).portsOK ∧
      ((D.expandChain c k).dropEnds es).bnd.length = D.bnd.length ∧
      Equal E 1 ((D.expandChain c k).toNet o) 1 (((D.expandChain c k).dropEnds es).toNet o) := by
  have hE : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hD, hD]
  have hb : (D.expandChain c k).bnd.length = D.bnd.length := by rw [h.closed.bnd_expand k]
  obtain ⟨h1, h2⟩ := heldAt_expand h hs k
  obtain ⟨lab, l1, l2⟩ := (h.labOK k).dropEnds E hD hφ es h2 h1
  have hl := (dropEnds_len es (D.expandChain c k)).trans hb
  exact ⟨l1.ports, hl, (((h.labOK k).toNet E hE o (hb ▸ ho)).trans l2).trans
    (l1.toNet E hE o (hl ▸ ho)).symm⟩

/-- `DEqual` of two expansions, the spiders `eA` and `eB` dropped, from `Equal` of the networks
of the closed ones. -/
theorem DEqual_of_heldNet {DA DB : Diagram} {cA cB : DChain} {W W' : ℕ}
    (hA : ChainFamOK DA cA W) (hB : ChainFamOK DB cB W') {eA eB : List (Port × Port)}
    (sA : DA.heldOK cA eA = true) (sB : DB.heldOK cB eB = true) (zA : DA.legsZero)
    (zB : DB.legsZero) (hm : DB.bnd.length = DA.bnd.length) {E : Env}
    (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) {o : ℕ}
    (ho : DA.bnd.length ≤ o) (k : ℕ) {s₁ s₂ : ℂ}
    (h : Equal E s₁ ((DA.expandChain cA k).toNet o) s₂ ((DB.expandChain cB k).toNet o)) :
    DEqual E s₁ ((DA.expandChain cA k).dropEnds eA) s₂ ((DB.expandChain cB k).dropEnds eB) := by
  obtain ⟨pA, lA, nA⟩ := dropEnds_toNet hA sA E (fun x => hE x 0) hφ k o ho
  obtain ⟨pB, lB, nB⟩ := dropEnds_toNet hB sB E (fun x => hE x 0) hφ k o (hm ▸ ho)
  exact DEqual_of_toNet hE (legsZero_dropEnds eA (legsZero_expandChain zA cA k))
    (legsZero_dropEnds eB (legsZero_expandChain zB cB k)) (by rw [lA, lB, hm]) (by rw [lA]; exact ho)
    pA pB (h.close nA nB)

/-- A located port is within its boundary or wires. -/
theorem okPort_of_locate {D : Diagram} {p : Port} (h : D.locate p ≠ none) : D.okPort p = true := by
  unfold okPort
  cases hl : D.locate p with
  | none => exact absurd hl h
  | some x =>
    unfold locate at hl
    cases hb : D.bnd.idxOf? p with
    | some i =>
      rw [hb] at hl
      obtain rfl : Sum.inl i = x := by simpa using hl
      have := (List.idxOf?_eq_some_iff).1 hb
      simpa using this.1
    | none =>
      rw [hb] at hl
      cases hw : D.wires.findIdx? (fun w => w.1 = p ∨ w.2 = p) with
      | none => rw [hw] at hl; simp at hl
      | some j =>
        rw [hw] at hl
        obtain rfl : Sum.inr j = x := by simpa using hl
        obtain ⟨hj, -⟩ := (List.findIdx?_eq_some_iff_getElem).1 hw
        simpa using hj

/-- A port of positive label is within its boundary or wires. -/
theorem okPort_of_label {D : Diagram} {p : Port} {o x : ℕ} (h : D.label o p = x) (hx : x ≠ 0) :
    D.okPort p = true :=
  okPort_of_locate fun hn => hx (by rw [← h]; simp [label, hn])

end Diagram

namespace ChainNode

open Diagram

/-- The start: spider `0` on a wire of its own, spider `1` on the carried wire, whose ends are
on the boundary. -/
def L : Diagram :=
  { nodes := [⟨0, .Z, 0, 0, [0], [0]⟩, ⟨1, .Z, 0, 0, [0], [0]⟩],
    wires := [],
    outs := [⟨0, true, 0⟩, ⟨1, true, 0⟩],
    ins := [⟨1, false, 0⟩, ⟨0, false, 0⟩],
    boxes := [⟨0, 0, none, [0, 1], []⟩] }

theorem hold_L : L.hold cL = DL := by decide

theorem held_L : L.held cL =
    [(⟨2, false, 0⟩, ⟨2, true, 0⟩), (⟨3, true, 0⟩, ⟨3, false, 0⟩)] := by decide

theorem portsR (k : ℕ) : (closedR k).portsOK := by
  intro n hn
  simp only [closedR, List.mem_cons, List.mem_map, List.mem_range] at hn
  have h0 : ∀ j < k, (closedR k).okPort ⟨2 + j, true, 0⟩ = true := fun j hj => by
    have := locateR k j (by omega)
    simp only [bR, hj, ↓reduceIte] at this
    exact okPort_of_locate (by rw [this]; simp)
  rcases hn with rfl | ⟨j, hj, rfl⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain rfl : i = 0 := by simpa using hi
    · have := locateR k k (by omega)
      simp only [bR, lt_irrefl, ↓reduceIte] at this
      exact okPort_of_locate (by rw [this]; simp)
    · exact okPort_of_label (labR_h_in k 1) (by omega)
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain rfl : i = 0 := by simpa using hi
    · exact h0 j hj
    · exact okPort_of_label (labR_in k 1 j hj) (by omega)

theorem portsL (k : ℕ) : (closedL k).portsOK := by
  intro n hn
  simp only [closedL, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hn
  rcases hn with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | rfl | rfl <;>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain rfl : i = 0 := by simpa using hi
  · have := locateL k j (by omega)
    simp only [bL, hj, ↓reduceIte] at this
    exact okPort_of_locate (by rw [this]; simp)
  · exact okPort_of_label (labL_w_in k 1 j hj) (by omega)
  · exact okPort_of_label (labL_c_out k 1 j hj) (by omega)
  · exact okPort_of_label (labL_c_in k 1 j hj) (by omega)
  · exact okPort_of_label (labL_h_out k 1) (by omega)
  · exact okPort_of_label (labL_h_in k 1) (by omega)
  · have := locateL k k (by omega)
    simp only [bL, lt_irrefl, ↓reduceIte] at this
    exact okPort_of_locate (by rw [this]; simp)
  · exact okPort_of_label (labL_t_in k 1) (by omega)

theorem zeroR (k : ℕ) : (closedR k).legsZero := by
  intro n hn x hx
  simp only [closedR, List.mem_cons, List.mem_map] at hn
  rcases hn with rfl | ⟨j, -, rfl⟩ <;> simpa using hx

theorem zeroL (k : ℕ) : (closedL k).legsZero := by
  intro n hn x hx
  simp only [closedL, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hn
  rcases hn with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | rfl | rfl <;> simpa using hx

theorem labL_wire (k o i : ℕ) (hi : i < k + 1) :
    (closedL k).label o (wL k i).1 = o + i ∧ (closedL k).label o (wL k i).2 = o + i := by
  constructor
  · by_cases h : i = 0
    · subst h; simp only [wL, ↓reduceIte]; exact labL_h_out k o
    · simp only [wL, h, ↓reduceIte]
      rw [labL_c_out k o (i - 1) (by omega)]; omega
  · by_cases h : i = k
    · subst h; simp only [wL, ↓reduceIte]; exact labL_t_in i o
    · simp only [wL, h, ↓reduceIte]; exact labL_c_in k o i (by omega)

theorem labOK_L (k o : ℕ) (ho : 2 * k + 2 ≤ o) : (closedL k).LabOK ((closedL k).label o) := by
  have hb : (closedL k).bnd.length = 2 * k + 2 := by simp [bnd_closedL]
  refine ⟨fun i hi => ?_, fun w hw => ?_, portsL k, ?_, fun w hw => ?_⟩
  · rw [hb] at hi
    simp only [bnd_closedL, List.getElem_map, List.getElem_range]
    exact labelL k i o hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show w ∈ (List.range (k + 1)).map (wL k) from hw)
    have := labL_wire k o i (List.mem_range.1 hi)
    exact this.1.trans this.2.symm
  · show (((List.range (k + 1)).map (wL k)).map fun w => (closedL k).label o w.1).Nodup
    rw [List.map_map, show (List.range (k + 1)).map ((fun w => (closedL k).label o w.1) ∘ wL k) =
      (List.range (k + 1)).map (o + ·) from List.map_congr_left fun i hi =>
        (labL_wire k o i (List.mem_range.1 hi)).1]
    exact List.nodup_range.map fun a b (h : o + a = o + b) => Nat.add_left_cancel h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show w ∈ (List.range (k + 1)).map (wL k) from hw)
    rw [(labL_wire k o i (List.mem_range.1 hi)).1, hb]
    omega

theorem heldAt_L (k : ℕ) : ∀ e ∈ L.held cL, (closedL k).HeldAt e := by
  have h0 : ∀ x, x = 2 ∨ x = 3 → ((List.range k).map
      (fun j => (⟨4 + 2 * j, .Z, 0, 0, [0], [0]⟩ : DNode)) ++ (List.range k).map
      (fun j => (⟨5 + 2 * j, .Z, 0, 0, [0], [0]⟩ : DNode))).filter
        (fun n => decide (n.id = x)) = [] := fun x hx => by
    refine List.filter_eq_nil_iff.2 fun n hn => ?_
    simp only [List.mem_append, List.mem_map] at hn
    rcases hn with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp <;> omega
  intro e he
  rw [held_L] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.inl ?_, by simp [bnd, closedL], rfl, rfl⟩
    simp only [closedL]
    rw [List.filter_append, h0 2 (.inl rfl)]
    rfl
  · refine ⟨.inl ?_, by simp [bnd, closedL], rfl, rfl⟩
    simp only [closedL]
    rw [List.filter_append, h0 3 (.inr rfl)]
    rfl

/-- The start's and the goal's expansions as diagrams at every copy count. -/
theorem cyclic_every_diagrams (E : Env) (hE : ∀ x y, labDim E x = E.dimv y)
    (hφ : ∀ j, E.phase 0 j = 0) (k : ℕ) :
    DEqual E 1 (L.expandOpen cL k) 1 (DR.expand (ksOf [k])) := by
  have h := cyclic_every E (fun x => hE x 0) hφ k (2 * k + 2) le_rfl
  have bL' : (closedL k).bnd.length = 2 * k + 2 := by simp [bnd_closedL]
  have bR' : (closedR k).bnd.length = 2 * k + 2 := by simp [bnd_closedR]
  unfold expandOpen
  rw [hold_L]
  rw [expandL, expandR] at h ⊢
  have hl := (dropEnds_len (L.held cL) (closedL k)).trans bL'
  obtain ⟨lab, l1, l2⟩ := (labOK_L k (2 * k + 2) le_rfl).dropEnds E (fun x => hE x 0) hφ
    (L.held cL) (heldAt_L k) (by rw [held_L]; decide)
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  have e := (((labOK_L k (2 * k + 2) le_rfl).toNet E hD (2 * k + 2) bL'.le).trans l2).trans
    (l1.toNet E hD (2 * k + 2) hl.le).symm
  exact DEqual_of_toNet hE (legsZero_dropEnds _ (zeroL k)) (zeroR k) (hl.trans bR'.symm) hl.le
    l1.ports (portsR k) (h.close e (Equal.refl E 1 _))

end ChainNode

end ArchytasZX
