/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadRel
import ArchytasZX.ReadPlace

/-!
# Chains of a read text

`Sim`: two diagrams with the same wires and boundary whose nodes have the same ids, kinds and
values. `Sim.expandOpen`: their chains instantiated at the same count are again so, hence
(`Sim.eval`) the same tensor.
-/

namespace ArchytasZX.Read

open Diagram DBridge

structure Sim (E' E : Env) (X D : Diagram) : Prop where
  nodes : List.Forall₂ (NodeR id E' E) X.nodes D.nodes
  wires : X.wires = D.wires
  outs : X.outs = D.outs
  ins : X.ins = D.ins

theorem forall₂_map_eq {α β γ : Type*} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : ∀ a b, R a b → f a = g b) {l : List α} {l' : List β} (hl : List.Forall₂ R l l') :
    l.map f = l'.map g := by
  induction hl with
  | nil => rfl
  | cons h' _ ih => rw [List.map_cons, List.map_cons, h _ _ h', ih]

section
variable {E' E : Env} {X D : Diagram} (S : Sim E' E X D)
include S

theorem Sim.ids : X.nodes.map (·.id) = D.nodes.map (·.id) :=
  forall₂_map_eq (fun _ _ h => nodeR_id h) S.nodes

theorem Sim.fresh : X.fresh = D.fresh := by rw [Diagram.fresh, Diagram.fresh, S.ids]

theorem Sim.bnd : X.bnd = D.bnd := by rw [Diagram.bnd, Diagram.bnd, S.outs, S.ins]

theorem Sim.portDim (h0 : E'.dimv 0 = E.dimv 0) (p : Port) :
    E'.dimv (X.portDim p) = E.dimv (D.portDim p) := by
  unfold Diagram.portDim
  have := S.nodes
  generalize X.nodes = a, D.nodes = b at this
  induction this with
  | nil => exact h0
  | @cons m n _ _ h _ ih =>
    simp only [List.find?_cons, nodeR_id h]
    cases decide (n.id = p.node)
    · exact ih
    · have key : ∀ (a b : List ℕ) (k : ℕ), a.map E'.dimv = b.map E.dimv →
          E'.dimv (a.getD k 0) = E.dimv (b.getD k 0) := fun a b k h => by
        by_cases hk : k < b.length
        · exact getD_rel h hk
        · have hl : a.length = b.length := by simpa using congrArg List.length h
          rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), h0]
      cases p.out
      · exact key _ _ _ h.ins
      · exact key _ _ _ h.outs

theorem Sim.eval (h0 : E'.dimv 0 = E.dimv 0) (σ : ℕ → ℕ) : X.eval E' σ = D.eval E σ := by
  have hd : ∀ j, E'.dimv (X.wireDim j) = E.dimv (D.wireDim j) := fun j => by
    unfold Diagram.wireDim
    rw [S.wires]
    cases D.wires[j]? with
    | none => exact h0
    | some w => exact S.portDim h0 w.1
  have hv : ∀ τ, X.value σ τ = D.value σ τ := fun τ => by
    funext p
    simp only [Diagram.value, Diagram.locate, S.bnd, S.wires]
  unfold Diagram.eval
  simp only [hd, hv, S.wires]
  congr 1
  funext τ
  congr 1
  refine forall₂_map_eq (R := NodeR id E' E) (fun m n h => ?_) S.nodes
  exact val_match h _ _ fun o k _ => by rw [nodeR_id h]

theorem Sim.bdims (h0 : E'.dimv 0 = E.dimv 0) : X.bdims.map E'.dimv = D.bdims.map E.dimv := by
  unfold Diagram.bdims
  rw [S.bnd, List.map_map, List.map_map]
  exact List.map_congr_left fun p _ => S.portDim h0 p

theorem Sim.good (h : D.Good) : X.Good := by
  have hl : X.legs = D.legs := by
    unfold Diagram.legs
    have := S.nodes
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => rfl
    | cons h' _ ih =>
      have a := congrArg List.length h'.outs
      have b := congrArg List.length h'.ins
      simp only [List.length_map] at a b
      simp only [List.flatMap_cons, ih, DNode.legs, nodeR_id h', a, b]
  refine ⟨by rw [S.ids]; exact h.1, ?_⟩
  unfold DBridge.ends
  rw [hl, S.bnd, S.wires]
  exact h.2

theorem Sim.partner (q : Port) : X.partner q = D.partner q := by
  unfold Diagram.partner; rw [S.wires]

theorem Sim.dropEnd (e : Port × Port) : Sim E' E (X.dropEnd e) (D.dropEnd e) := by
  unfold Diagram.dropEnd
  rw [S.partner]
  cases D.partner e.2 with
  | none => exact S
  | some P =>
    refine ⟨?_, by simp only [S.wires], by simp only [S.outs], by simp only [S.ins]⟩
    have := S.nodes
    simp only
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => exact .nil
    | cons h _ ih =>
      simp only [List.filter_cons, nodeR_id h]
      split_ifs
      · exact .cons h ih
      · exact ih

omit S in
theorem Sim.dropEnds (es : List (Port × Port)) {X D : Diagram} (S : Sim E' E X D) :
    Sim E' E (X.dropEnds es) (D.dropEnds es) := by
  induction es generalizing X D with
  | nil => exact S
  | cons e es ih => exact ih (S.dropEnd e)

omit S in
theorem growSide_map (f : ℕ → ℕ) (g : Port → Bool) (k x : ℕ) (o : Bool) (ds : List ℕ) :
    (growSide g k x o ds).map f = growSide g k x o (ds.map f) := by
  unfold growSide
  rw [List.zipIdx_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  obtain ⟨d, i⟩ := p
  simp only [Prod.map, id_eq]
  split_ifs <;> simp

theorem Sim.copyNodes {b' b : DBox} (hb : b'.nodes = b.nodes) (k : ℕ) :
    Sim E' E (X.copyNodes b' k) (D.copyNodes b k) := by
  have hi : inS b' = inS b := by funext p; simp only [inS, hb]
  have hc : X.cpId b' = D.cpId b := by funext j x; simp only [Diagram.cpId, S.fresh, hb]
  have hx : X.crossP b' = D.crossP b := by funext p; simp only [Diagram.crossP, hi, S.wires]
  have hn : X.nimg b' k = D.nimg b k := by funext p; simp only [Diagram.nimg, hi, hc, hx]
  have hs : ∀ r, X.spliceN b' k r = D.spliceN b k r := fun r => by
    simp only [Diagram.spliceN, hi, hc, hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Diagram.copyNodes, hb, hc, hx]
    have := S.nodes
    generalize X.nodes = a, D.nodes = c at this
    induction this with
    | nil => exact .nil
    | @cons m n _ _ h _ ih =>
      simp only [List.flatMap_cons]
      refine List.rel_append ?_ ih
      rw [nodeR_id h]
      split_ifs
      · generalize List.range k = l
        induction l with
        | nil => exact .nil
        | cons j l il => exact .cons ⟨rfl, h.kind, h.dim, h.outs, h.ins, h.ph⟩ il
      · refine .cons ⟨rfl, h.kind, h.dim, ?_, ?_, h.ph⟩ .nil
        · rw [growSide_map, growSide_map, h.outs]
        · rw [growSide_map, growSide_map, h.ins]
  · simp only [Diagram.copyNodes, S.wires, hn]
  · simp only [Diagram.copyNodes, S.outs, hs]
  · simp only [Diagram.copyNodes, S.ins, hs]

theorem Sim.expandChain {c' c : DChain} (hb : c'.box.nodes = c.box.nodes) (hl : c'.links = c.links)
    (k : ℕ) : Sim E' E (X.expandChain c' k) (D.expandChain c k) := by
  have ho : onLink c' = onLink c := by funext w; simp only [onLink, hl]
  have hc : ∀ j p, X.cpPort c'.box j p = D.cpPort c.box j p := fun j p => by
    simp only [Diagram.cpPort, Diagram.cpId, S.fresh, hb]
  have he : ∀ p, X.chainEnd c' k p = D.chainEnd c k p := fun p => by
    have hx : (X.chainBase c').crossP c'.box = (D.chainBase c).crossP c.box := by
      funext p; simp only [Diagram.crossP, Diagram.chainBase, inS, hb, S.wires, ho]
    simp only [Diagram.chainEnd, hx]
  have hw : X.linkWires c' k = D.linkWires c k := by
    funext l; simp only [Diagram.linkWires, S.partner, hc, he]
  have T : Sim E' E { X with wires := X.wires.filter fun w => !onLink c' w }
      { D with wires := D.wires.filter fun w => !onLink c w } :=
    ⟨S.nodes, by simp only [S.wires, ho], S.outs, S.ins⟩
  have T' := T.copyNodes hb k
  exact ⟨T'.nodes, by simp only [Diagram.expandChain, T'.wires, hl, hw], T'.outs, T'.ins⟩

theorem Sim.openPorts {c' c : DChain} (hl : c'.links = c.links) :
    X.openPorts c' = D.openPorts c := by
  simp only [Diagram.openPorts, S.outs, S.ins, hl]

theorem Sim.heldLegs (i : ℕ) (p : Port) : X.heldLegs i p = D.heldLegs i p := by
  simp only [Diagram.heldLegs, S.fresh]

theorem Sim.held {c' c : DChain} (hl : c'.links = c.links) : X.held c' = D.held c := by
  simp only [Diagram.held, S.openPorts hl, S.heldLegs]

theorem Sim.hold (h0 : E'.dimv 0 = E.dimv 0) (hp : ∀ k, ex (E'.phase 0 k) = ex (E.phase 0 k))
    {c' c : DChain} (hl : c'.links = c.links) : Sim E' E (X.hold c') (D.hold c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Diagram.hold, S.openPorts hl, S.fresh]
    refine List.rel_append S.nodes ?_
    generalize (D.openPorts c).zipIdx = l
    induction l with
    | nil => exact .nil
    | cons q l il =>
      have := S.portDim h0 q.1
      exact .cons ⟨rfl, rfl, this, by simp [this], by simp [this], fun k _ => hp k⟩ il
  · simp only [Diagram.hold, S.openPorts hl, S.heldLegs, S.wires]
  · simp only [Diagram.hold, S.openPorts hl, S.heldLegs, S.outs]
  · simp only [Diagram.hold, S.openPorts hl, S.heldLegs, S.ins]

theorem Sim.expandOpen (h0 : E'.dimv 0 = E.dimv 0)
    (hp : ∀ k, ex (E'.phase 0 k) = ex (E.phase 0 k)) {c' c : DChain}
    (hb : c'.box.nodes = c.box.nodes) (hl : c'.links = c.links) (k : ℕ) :
    Sim E' E (X.expandOpen c' k) (D.expandOpen c k) := by
  unfold Diagram.expandOpen
  rw [S.held hl]
  exact ((S.hold h0 hp hl).expandChain hb hl k).dropEnds _

end

end ArchytasZX.Read
