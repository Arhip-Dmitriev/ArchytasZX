/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdOpen
import ArchytasZX.FamCheck
import ArchytasZX.Induct
import ArchytasZX.OrderK
import ArchytasZX.BoxedBridge

/-!
# Every leg of an expansion once

`good_expandK`, `good_expandChain`, `good_expandOpen`: at every copy count each node id of the
expansion occurs once and each leg is on one wire or one boundary place (`Diagram.Good`), under
conditions on the template alone (`WF`, `ChainWF`, `OpenWF`). A box may meet the rest of its
template by other wires than its links and may hold boundary legs.
-/

namespace ArchytasZX

namespace Diagram

variable {D X : Diagram} {c : DChain}

/-! ## `repeat` boxes -/

theorem good_of_WF (h : WF D) : D.Good :=
  ⟨h.ids, (BBridge.perm_ends _ _).symm.trans h.perm⟩

theorem good_expandK (h : WF D) (ks : ℕ → ℕ) : (D.expandK ks).Good := by
  obtain ⟨-, hE, -⟩ := evalD_expand D ks ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩ h
    (fun _ _ => 0)
  refine ⟨hE.ids, List.Perm.trans (List.Perm.append_right _ ?_) (good_of_WF hE).2⟩
  refine List.Perm.trans (List.Perm.of_eq ?_) (L_perm h ks)
  exact List.take_append_drop _ _

/-! ## `chain` boxes -/

/-- `D` without its link wires, the link ports and their partners outside the box made outputs. -/
def plus (D : Diagram) (c : DChain) : Diagram :=
  { D.chainBase c with
    outs := D.outs ++ c.links.flatMap fun l => [l.1, l.2, D.linkOut l, D.linkIn l]
    boxes := [c.box] }

/-- Without its links the template is a well formed diagram with one node box, and each link joins
two ports of the box that are wired out of it. -/
def ChainWF (D : Diagram) (c : DChain) : Prop :=
  (D.plus c).WFb ∧ c.box.ports = [] ∧ c.box.parent = none ∧
    ∀ l ∈ c.links, ((D.partner l.1).isSome ∧ (D.partner l.2).isSome) ∧
      (l.1.node ∈ c.box.nodes ∧ l.2.node ∈ c.box.nodes) ∧
      (D.linkOut l).node ∉ c.box.nodes ∧ (D.linkIn l).node ∉ c.box.nodes

instance (D : Diagram) (c : DChain) : Decidable (D.ChainWF c) := by unfold ChainWF; infer_instance

theorem crossP_bnd (h : (DBridge.ends X).Nodup) (b : DBox) {p : Port} (hp : p ∈ X.bnd) :
    X.crossP b p = false := by
  have hd := (List.nodup_append.1 h).2.2 p hp
  have hw : ∀ w ∈ X.wires, w.1 ≠ p ∧ w.2 ≠ p := fun w hw =>
    ⟨fun e => hd _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩) e.symm,
      fun e => hd _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩) e.symm⟩
  unfold crossP
  rw [Bool.and_eq_false_iff]
  refine .inr (List.any_eq_false.2 fun w h => ?_)
  simp [(hw w h).1, (hw w h).2]

theorem link_perm (h : D.ChainWF c) (k : ℕ) {l : Port × Port} (hl : l ∈ c.links) :
    ((D.linkWires c k l).flatMap fun w => [w.1, w.2]).Perm
      ([l.1, l.2, D.linkOut l, D.linkIn l].flatMap ((D.chainBase c).nimg c.box k)) := by
  obtain ⟨⟨h1, h2⟩, ⟨b1, b2⟩, o1, o2⟩ := h.2.2.2 l hl
  have hW := WF_of_WFb h.1
  have hN : (DBridge.ends (D.plus c)).Nodup := (good_of_WF hW).nodup
  have hm : ∀ q ∈ [l.1, l.2, D.linkOut l, D.linkIn l], q ∈ (D.plus c).bnd := fun q hq =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hq⟩))
  have out : ∀ q ∈ [l.1, l.2, D.linkOut l, D.linkIn l], q.node ∉ c.box.nodes →
      (D.chainBase c).nimg c.box k q = [D.chainEnd c k q] := fun q hq hb => by
    have hc : (D.chainBase c).crossP c.box q = false := crossP_bnd hN c.box (hm q hq)
    rw [nimg_out _ _ _ (by simpa [inS] using hb)]
    simp [growImg, hc, chainEnd]
  have inn : ∀ q : Port, q.node ∈ c.box.nodes → (D.chainBase c).nimg c.box k q =
      (List.range k).map fun j => D.cpPort c.box j q := fun q hb => chNimg_in k q hb
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [out (D.linkOut l) (by simp) o1, out (D.linkIn l) (by simp) o2, inn _ b1, inn _ b2]
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 h2
  have e : (D.linkWires c k l).map (·.1) = D.chainEnd c k (D.linkIn l) ::
        ((List.range k).map fun j => D.cpPort c.box j l.1) ∧
      (D.linkWires c k l).map (·.2) = ((List.range k).map fun j => D.cpPort c.box j l.2) ++
        [D.chainEnd c k (D.linkOut l)] := by
    unfold linkWires linkIn linkOut
    simp only [hP, hQ, Option.getD_some]
    cases k with
    | zero => simp
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      constructor
      · rw [List.range_succ]; simp [Function.comp_def]
      · rw [List.range_succ_eq_map]; simp [Function.comp_def]
  refine (BBridge.flatMap_ends_perm _).trans ?_
  rw [e.1, e.2]
  generalize (List.range k).map (fun j => D.cpPort c.box j l.1) = A
  generalize (List.range k).map (fun j => D.cpPort c.box j l.2) = B
  generalize D.chainEnd c k (D.linkOut l) = p
  generalize D.chainEnd c k (D.linkIn l) = q
  have : (q :: A ++ (B ++ [p])).Perm ((A ++ (B ++ [p])) ++ [q]) := by
    rw [List.cons_append]
    exact (List.perm_append_singleton _ _).symm
  refine this.trans (List.Perm.of_eq ?_)
  simp

theorem good_expandChain (h : D.ChainWF c) (k : ℕ) : (D.expandChain c k).Good := by
  have hW := WF_of_WFb h.1
  have hb : c.box ∈ (D.plus c).boxes := List.mem_singleton_self _
  have hi := cn_ids (D := D.plus c) k hW hb
  refine ⟨hi, List.Perm.trans ?_
    ((BBridge.perm_ends _ _).symm.trans (cn_perm (D := D.plus c) k hW hb))⟩
  set N := (D.chainBase c).nimg c.box k
  set W := ((D.chainBase c).copyNodes c.box k).wires
  set e := fun w : Port × Port => [w.1, w.2]
  set L := c.links.flatMap fun l => [l.1, l.2, D.linkOut l, D.linkIn l]
  have z : (D.expandChain c k).bnd.Perm (D.bnd.flatMap N) := cn_bnd_perm (D.chainBase c) c.box k
  have p : ((D.plus c).copyNodes c.box k).bnd.Perm ((D.outs ++ L ++ D.ins).flatMap N) :=
    cn_bnd_perm (D.plus c) c.box k
  have l : ((c.links.flatMap (D.linkWires c k)).flatMap e).Perm (L.flatMap N) := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    exact List.Perm.flatMap_left _ fun l hl => link_perm h k hl
  show ((D.expandChain c k).bnd ++ (W ++ c.links.flatMap (D.linkWires c k)).flatMap e).Perm
    (((D.plus c).copyNodes c.box k).bnd ++ W.flatMap e)
  rw [List.flatMap_append]
  refine (z.append (l.append_left _)).trans (List.Perm.trans ?_ (p.symm.append_right _))
  simp only [bnd, List.flatMap_append]
  generalize D.outs.flatMap N = a, D.ins.flatMap N = b, W.flatMap e = w, L.flatMap N = x
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  have h := List.perm_append_comm (l₁ := b ++ w) (l₂ := x)
  simpa only [List.append_assoc] using h

/-! ## Chains with links on the boundary -/

/-- `X` with every dimension index `0`. -/
def dim0 (X : Diagram) : Diagram :=
  { X with nodes := X.nodes.map fun n =>
      { n with dim := 0, outs := n.outs.map fun _ => 0, ins := n.ins.map fun _ => 0 } }

theorem dim0_good : X.dim0.Good ↔ X.Good := by
  have h1 : X.dim0.nodes.map (·.id) = X.nodes.map (·.id) := by simp [dim0, Function.comp_def]
  have h2 : X.dim0.legs = X.legs := by
    simp only [legs, dim0, List.flatMap_map]
    exact List.flatMap_congr fun n _ => by simp [DNode.legs]
  have h3 : DBridge.ends X.dim0 = DBridge.ends X := rfl
  unfold Good
  rw [h1, h2, h3]

theorem dim0_zero : X.dim0.legsZero := by
  intro n hn x hx
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hn
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl

theorem dim0_dropEnd (e : Port × Port) : (X.dropEnd e).dim0 = X.dim0.dropEnd e := by
  unfold dropEnd
  rw [show X.dim0.partner e.2 = X.partner e.2 from rfl]
  cases X.partner e.2 with
  | none => rfl
  | some P => simp [dim0, List.filter_map, Function.comp_def]

theorem dim0_dropEnds (es : List (Port × Port)) : ∀ {X : Diagram},
    (X.dropEnds es).dim0 = X.dim0.dropEnds es := by
  induction es with
  | nil => intro X; rfl
  | cons e es ih =>
    intro X
    show ((X.dropEnd e).dropEnds es).dim0 = (X.dim0.dropEnd e).dropEnds es
    rw [ih, dim0_dropEnd]

/-- The held box is well formed and each held spider is a `Z(1 -> 1)` off the box and off its
wires. -/
def OpenWF (D : Diagram) (c : DChain) : Prop :=
  (D.hold c).ChainWF c ∧ ((D.held c).map (·.1.node)).Nodup ∧
    ∀ e ∈ D.held c, (D.hold c).dim0.Held e ∧ e.1.node ∉ c.box.nodes ∧
      ((D.hold c).chainBase c).crossP c.box e.1 = false ∧
      ((D.hold c).chainBase c).crossP c.box e.2 = false

instance (D : Diagram) (c : DChain) : Decidable (D.OpenWF c) := by unfold OpenWF; infer_instance

theorem held_expand {e : Port × Port} (he : X.dim0.Held e) (hb : e.1.node ∉ c.box.nodes)
    (h1 : (X.chainBase c).crossP c.box e.1 = false) (h2 : (X.chainBase c).crossP c.box e.2 = false)
    (k : ℕ) : (X.expandChain c k).dim0.Held e := by
  obtain ⟨hn, hm, e1, e2⟩ := he
  have pz : ∀ (Y : Diagram) q, Y.dim0.portDim q = 0 := fun Y q => portDim_of_legsZero dim0_zero q
  set x := e.1.node
  set p := fun n : DNode => decide (n.id = x)
  set z : DNode → DNode := fun n =>
    { n with dim := 0, outs := n.outs.map fun _ => 0, ins := n.ins.map fun _ => 0 }
  have hc : ∀ o, (X.chainBase c).crossP c.box ⟨x, o, 0⟩ = false := fun o => by
    rw [e1] at h1
    rw [e2] at h2
    cases o <;> cases ho : e.1.out <;> rw [ho] at h1 h2 <;> first | exact h1 | exact h2
  have key : ∀ m0 : DNode, m0.outs = [0] → m0.ins = [0] → X.dim0.nodes.filter p = [m0] →
      (X.expandChain c k).dim0.nodes.filter p = [m0] := by
    intro m0 o0 i0 hf
    have hf' : (X.nodes.filter p).map z = [m0] := by
      rw [← hf]
      show _ = (X.nodes.map z).filter p
      rw [List.filter_map]
      rfl
    obtain ⟨m, hm', hz⟩ := List.map_eq_singleton_iff.1 hf'
    have hmem : m ∈ X.nodes.filter p := by rw [hm']; simp
    obtain ⟨hmX, hmx⟩ := List.mem_filter.1 hmem
    have hmx : m.id = x := of_decide_eq_true hmx
    have hlt : x < X.fresh := lt_fresh X (hmx ▸ List.mem_map_of_mem hmX)
    show ((X.nodes.flatMap ((X.chainBase c).cnode c.box k)).map z).filter p = _
    have hflat : (X.nodes.flatMap ((X.chainBase c).cnode c.box k)).filter p =
        (X.nodes.filter p).flatMap ((X.chainBase c).cnode c.box k) := by
      generalize X.nodes = ns
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        rw [List.flatMap_cons, List.filter_append, ih]
        by_cases hx : n.id = x
        · rw [List.filter_cons_of_pos (by simpa [p] using hx), List.flatMap_cons]
          congr 1
          refine List.filter_eq_self.2 fun y hy => ?_
          rw [cnode, if_neg (hx ▸ hb), List.mem_singleton] at hy
          subst hy
          simpa [p, ngrow] using hx
        · rw [List.filter_cons_of_neg (by simpa [p] using hx)]
          rw [List.filter_eq_nil_iff.2 fun y hy => ?_, List.nil_append]
          unfold cnode at hy
          split_ifs at hy with hi
          · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
            have : X.fresh ≤ (X.chainBase c).cpId c.box j n.id := fresh_le_cpId _ _ _ _
            simp only [p, decide_eq_true_eq]
            omega
          · rw [List.mem_singleton] at hy
            subst hy
            simpa [p, ngrow] using hx
    have hl : m.outs.length = 1 ∧ m.ins.length = 1 := by
      have a := congrArg (fun n : DNode => n.outs.length) hz
      have b := congrArg (fun n : DNode => n.ins.length) hz
      simp only [z, List.length_map, o0, i0, List.length_singleton] at a b
      exact ⟨a, b⟩
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl.1
    obtain ⟨b, hb'⟩ := List.length_eq_one_iff.1 hl.2
    have hg : (X.chainBase c).ngrow c.box k m = m := by
      have g1 : growSide ((X.chainBase c).crossP c.box) k m.id true m.outs = m.outs := by
        rw [ha, hmx]; simp [growSide, hc]
      have g2 : growSide ((X.chainBase c).crossP c.box) k m.id false m.ins = m.ins := by
        rw [hb', hmx]; simp [growSide, hc]
      unfold ngrow
      rw [g1, g2]
    rw [List.filter_map, show (p ∘ z) = p from rfl, hflat, hm', List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cnode, if_neg (hmx ▸ hb), hg, List.map_singleton, hz]
  refine ⟨?_, ?_, e1, e2⟩
  · rw [pz] at hn ⊢
    exact hn.imp (key _ rfl rfl) (key _ rfl rfl)
  · show e.1 ∈ (X.expandChain c k).bnd
    refine (cn_bnd_perm (X.chainBase c) c.box k).mem_iff.2 (List.mem_flatMap.2 ⟨e.1, hm, ?_⟩)
    rw [nimg_out _ _ _ (by simpa [inS] using hb)]
    have h0 : e.1.pos = 0 := by rw [e1]
    simp only [growImg, h1, Bool.false_eq_true, ite_false, List.mem_singleton]
    rw [show shiftPos ((X.chainBase c).crossP c.box) k e.1 = e.1.pos by simp [shiftPos, h0]]

theorem good_expandOpen (h : D.OpenWF c) (k : ℕ) : (D.expandOpen c k).Good := by
  refine dim0_good.1 ?_
  unfold expandOpen
  rw [dim0_dropEnds]
  refine (eval_dropEnds ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩ (fun _ => rfl) _
    (dim0_good.2 (good_expandChain h.1 k)) (fun w _ => ?_)
    (fun e he => held_expand (h.2.2 e he).1 (h.2.2 e he).2.1 (h.2.2 e he).2.2.1 (h.2.2 e he).2.2.2 k)
    h.2.1).good
  rw [portDim_of_legsZero dim0_zero, portDim_of_legsZero dim0_zero]

/-- The start of `ChainNode`: a box with a boundary wire of its own and a chain on the boundary. -/
example : ChainNode.L.OpenWF ChainNode.cL := by decide +kernel

/-- A chain that ends on a spider after a leg wired into the box. -/
example : ChainBoxExample.D'.OpenWF ⟨⟨0, 0, none, [0], []⟩, [(⟨0, true, 0⟩, ⟨0, false, 0⟩)]⟩ := by
  decide +kernel

end Diagram

end ArchytasZX
