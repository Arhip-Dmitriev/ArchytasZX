/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadOpen
import ArchytasZX.ReadOuts
import ArchytasZX.StdWireFam

/-!
# A text with several chain boxes against a family diagram

`Diagram.famOf`, the family diagram that `Src.flat` expands, keeps `Sim`: diagrams with the same nodes
up to numbering of dimensions and phases have expansions that are again so, at every count
(`Sim.expandK`, `Sim.famExpand`), also with the spiders on joins and open ends taken away
(`Sim.thinAll`).
-/

namespace ArchytasZX.Read

open Diagram DBridge

section

variable {E' E : Env} {X D : Diagram}

/-- `Sim` with the same boxes. -/
structure SimB (E' E : Env) (X D : Diagram) : Prop extends Sim E' E X D where
  boxes : X.boxes = D.boxes

/-- `X` is `D` with other nodes. -/
theorem SimB.eq (S : SimB E' E X D) : X = { D with nodes := X.nodes } := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4⟩ := S
  cases X; cases D
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem SimB.gather (S : SimB E' E X D) (b : DBox) : SimB E' E (X.gather b) (D.gather b) := by
  unfold Diagram.gather
  rw [S.boxes]
  generalize D.boxes.length = f, b.parent = a
  induction f generalizing X D a with
  | zero => exact S
  | succ f ih =>
    unfold Diagram.gather.go
    rw [S.boxes]
    cases a.bind fun a => D.boxes.find? (·.id = a) with
    | none => exact S
    | some o =>
      simp only
      split_ifs
      · exact ih S _
      · refine ih ?_ _
        refine ⟨⟨S.nodes, S.wires, ?_, ?_⟩, rfl⟩
        · simp only [Diagram.scopeBnd, S.outs, S.ins]
        · simp only [Diagram.scopeBnd, S.outs, S.ins]

theorem SimB.copyNodes (S : SimB E' E X D) (b : DBox) (k : ℕ) :
    SimB E' E (X.copyNodes b k) (D.copyNodes b k) := by
  refine ⟨S.toSim.copyNodes rfl k, ?_⟩
  have hc : X.cpId b = D.cpId b := by funext j x; simp only [Diagram.cpId, S.toSim.fresh]
  have hx : X.crossP b = D.crossP b := by funext p; simp only [Diagram.crossP, S.wires]
  have hn : X.nimg b k = D.nimg b k := by funext p; simp only [Diagram.nimg, hc, hx]
  simp only [Diagram.copyNodes, S.boxes, hc, hn]

theorem SimB.growPorts (S : SimB E' E X D) (b : DBox) (k : ℕ) :
    SimB E' E (X.growPorts b k) (D.growPorts b k) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Diagram.growPorts]
    have := S.nodes
    generalize X.nodes = a, D.nodes = c at this
    induction this with
    | nil => exact .nil
    | cons h _ ih =>
      refine .cons ⟨h.id, h.kind, h.dim, ?_, ?_, h.ph⟩ ih
      · simp only [growSide_map, h.outs, nodeR_id h]
      · simp only [growSide_map, h.ins, nodeR_id h]
  · simp only [Diagram.growPorts, S.wires]
  · simp only [Diagram.growPorts, S.outs]
  · simp only [Diagram.growPorts, S.ins]
  · simp only [Diagram.growPorts, S.boxes]

theorem SimB.step (S : SimB E' E X D) (ks : ℕ → ℕ) (b : DBox) :
    SimB E' E (X.step ks b) (D.step ks b) := by
  unfold Diagram.step Diagram.expandNode Diagram.expandPort
  split_ifs
  exacts [(S.gather b).copyNodes b _, S.copyNodes b _, (S.gather b).growPorts b _, S.growPorts b _]

theorem SimB.pick (S : SimB E' E X D) : X.pick = D.pick := by
  unfold Diagram.pick; rw [S.boxes]

theorem SimB.expandFuel (ks : ℕ → ℕ) : ∀ (f : ℕ) {X D : Diagram}, SimB E' E X D →
    SimB E' E (expandFuel ks f X) (expandFuel ks f D)
  | 0, _, _, S => S
  | f + 1, X, D, S => by
    rw [expandFuel_succ, expandFuel_succ, S.pick]
    cases D.pick with
    | none => exact S
    | some b => exact SimB.expandFuel ks f (S.step ks b)

theorem SimB.expand (S : SimB E' E X D) (ks : ℕ → ℕ) : SimB E' E (X.expand ks) (D.expand ks) := by
  unfold Diagram.expand
  rw [S.boxes]
  exact SimB.expandFuel ks _ S

theorem ixMap_sim {X' D' : Diagram} (S : SimB E' E X D) (S' : SimB E' E X' D')
    (φ : Port → List ℕ → Port × List ℕ) (x : ℕ × List ℕ) : ixMap X X' φ x = ixMap D D' φ x := by
  unfold ixMap
  rw [S.toSim.bnd, S'.toSim.bnd]

theorem SimB.stepIx (S : SimB E' E X D) (ks : ℕ → ℕ) (b : DBox) (x : ℕ × List ℕ) :
    X.stepIx ks b x = D.stepIx ks b x := by
  have S₀ : SimB E' E (if ks b.mult = 0 then X.gather b else X)
      (if ks b.mult = 0 then D.gather b else D) := by
    split_ifs
    exacts [S.gather b, S]
  unfold Diagram.stepIx
  generalize (if ks b.mult = 0 then X.gather b else X) = X₀ at S₀ ⊢
  generalize (if ks b.mult = 0 then D.gather b else D) = D₀ at S₀ ⊢
  have hx : X₀.crossP b = D₀.crossP b := by funext p; simp only [Diagram.crossP, S₀.wires]
  have hc : X₀.cpId b = D₀.cpId b := by funext j x; simp only [Diagram.cpId, S₀.toSim.fresh]
  have hn : ∀ k, X₀.nimg b k = D₀.nimg b k := fun k => by
    funext p; simp only [Diagram.nimg, hc, hx]
  have hg : X₀.gN b = D₀.gN b := by rw [S₀.eq]; rfl
  simp only
  rw [ixMap_sim S S₀]
  split_ifs
  · rw [ixMap_sim S₀ (S₀.copyNodes b _), hn, hg]
  · rw [ixMap_sim S₀ (S₀.growPorts b _)]

theorem SimB.bidxFuel (ks : ℕ → ℕ) : ∀ (f : ℕ) {X D : Diagram}, SimB E' E X D →
    ∀ x, bidxFuel ks f X x = bidxFuel ks f D x
  | 0, _, _, _, _ => rfl
  | f + 1, X, D, S, x => by
    unfold Diagram.bidxFuel
    rw [S.pick]
    cases D.pick with
    | none => rfl
    | some b =>
      simp only
      rw [S.stepIx]
      exact SimB.bidxFuel ks f (S.step ks b) _

theorem SimB.SL (S : SimB E' E X D) (ks : ℕ → ℕ) : X.SL ks = D.SL ks := by
  have hn := nodeBoxes_congr S.boxes
  have hp : ∀ q, X.portBoxes q = D.portBoxes q := fun q => by
    unfold portBoxes; rw [walk_congr S.boxes, S.boxes, hn]
  have hb := S.toSim.bnd
  have hl : ∀ q, X.legChain q = D.legChain q := fun q => by
    simp only [legChain, tail, nodeChain, S.toSim.partner, hn, hp]
    cases D.partner q <;> rfl
  have h1 : X.SDom ks = D.SDom ks := by simp only [SDom, hb, hl]
  have h2 : X.keySig = D.keySig := by
    have : ∀ i, X.slotSig i = D.slotSig i := fun i => by
      have : ∀ y o, X.mpB y o = D.mpB y o := fun y o => by simp only [mpB, hb, S.outs]
      have hc : X.closes i = D.closes i := funext fun j => by
        simp only [closes, sole, this, hb, S.outs, hn, hp]
      simp only [slotSig, hb, S.outs, hn, hp, this, hc]
    simp only [keySig, hb]
    exact List.map_congr_left fun i _ => this i
  simp only [Diagram.SL, h1, h2]

theorem SimB.expandK (S : SimB E' E X D) (ks : ℕ → ℕ) : SimB E' E (X.expandK ks) (D.expandK ks) := by
  have T := S.expand ks
  have hS := S.SL ks
  have hb : ∀ x, X.bidx ks x = D.bidx ks x := fun x => by
    unfold Diagram.bidx
    rw [S.boxes]
    exact SimB.bidxFuel ks _ S x
  refine ⟨⟨T.nodes, T.wires, ?_, ?_⟩, T.boxes⟩
  · simp only [Diagram.expandK, hS, hb, T.toSim.bnd, T.outs]
  · simp only [Diagram.expandK, hS, hb, T.toSim.bnd, T.outs]

end

/-! ## Family diagrams -/

section

variable {E' E : Env} {X D : FamDiagram} {n : ℕ}

/-- Only links besides the template. -/
def _root_.ArchytasZX.FamDiagram.LinksOnly (F : FamDiagram) : Prop :=
  F.pairs = [] ∧ F.ph = [] ∧ F.dim = [] ∧ F.legs = []

theorem famExpand_links (h : D.LinksOnly) (n : ℕ) : D.famExpand n =
    { D.X n with wires := (D.X n).wires ++ D.links.flatMap (D.linkWires n) } := by
  obtain ⟨hp, h1, h2, h3⟩ := h
  have hm : D.mv n = id := funext (FamDiagram.mv_plain n hp)
  have hn : D.node n = id := funext (FamDiagram.node_plain n hp h1 h2 h3)
  simp only [FamDiagram.famExpand, hp, List.zipIdx_nil, List.flatMap_nil, List.append_nil, hm, hn,
    id, List.map_id]
  simp only [Prod.mk.eta, List.map_id']

theorem cp_ids (F : FamDiagram) (n x j : ℕ) : F.cp n x j =
    (((((F.X n).nodes.map (·.id)).zip (F.org n)).find? (·.2 = (x, j))).map (·.1)).getD 0 := by
  unfold FamDiagram.cp
  rw [List.zip_map_left, List.find?_map, Option.map_map]
  rfl

theorem org_ids (F : FamDiagram) (n : ℕ) : F.org n = (F.base.nodes.map (·.id)).flatMap fun x =>
    if F.base.boxes.any (x ∈ ·.nodes) then (List.range n).map (x, ·) else [(x, 0)] := by
  unfold FamDiagram.org
  rw [List.flatMap_map]

theorem SimB.famExpand (S : SimB E' E X.base D.base) (hX : X.LinksOnly) (hD : D.LinksOnly)
    (hl : X.links = D.links) (n : ℕ) : Sim E' E (X.famExpand n) (D.famExpand n) := by
  have T : SimB E' E (X.X n) (D.X n) := S.expandK _
  have ho : X.org n = D.org n := by rw [org_ids, org_ids, S.toSim.ids, S.boxes]
  have hc : ∀ x j, X.cp n x j = D.cp n x j := fun x j => by
    rw [cp_ids, cp_ids, T.toSim.ids, ho]
  have hm : X.mv n = D.mv n := by
    funext q; rw [FamDiagram.mv_plain n hX.1, FamDiagram.mv_plain n hD.1]
  have ha : ∀ j q, X.at_ n j q = D.at_ n j q := fun j q => by
    simp only [FamDiagram.at_, hc, FamDiagram.cnt_plain n hX.1, FamDiagram.cnt_plain n hD.1]
  have he : ∀ q, X.endX n q = D.endX n q := fun q => by
    have hx : X.base.crossP = D.base.crossP := by
      funext b p; simp only [Diagram.crossP, S.wires]
    simp only [FamDiagram.endX, hx, S.boxes]
  have hw : X.linkWires n = D.linkWires n := by
    funext l; simp only [FamDiagram.linkWires, hm, ha, he]
  rw [famExpand_links hX, famExpand_links hD]
  exact ⟨T.nodes, by simp only [T.wires, hl, hw], T.outs, T.ins⟩

end

/-! ## Spiders taken away -/

section

variable {E' E : Env}

theorem Sim.dropAt {X D : Diagram} (S : Sim E' E X D) (e : Port × Port) :
    Sim E' E (X.dropAt e) (D.dropAt e) := by
  unfold Diagram.dropAt
  rw [S.partner]
  cases D.partner e.2 with
  | none => exact S
  | some P =>
    simp only
    split_ifs
    · exact S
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

theorem Sim.thinAll : ∀ (xs : List ℕ) {X D : Diagram}, Sim E' E X D →
    Sim E' E (X.thinAll xs) (D.thinAll xs)
  | [], _, _, S => S
  | x :: xs, X, D, S => by
    refine Sim.thinAll xs (X := X.thin x) (D := D.thin x) ?_
    unfold Diagram.thin
    rw [S.partner]
    split_ifs
    exacts [S.dropAt _, S.dropAt _]

theorem outs_dropAt (X : Diagram) (e : Port × Port) : (X.dropAt e).outs.length = X.outs.length := by
  unfold Diagram.dropAt
  split
  · rfl
  · split_ifs <;> simp

theorem outs_thinAll : ∀ (xs : List ℕ) (X : Diagram), (X.thinAll xs).outs.length = X.outs.length
  | [], _ => rfl
  | x :: xs, X => by
    refine (outs_thinAll xs (X.thin x)).trans ?_
    unfold Diagram.thin
    split_ifs <;> exact outs_dropAt _ _

/-- Diagrams with the same nodes and boxes have the same family diagram. -/
theorem Sim.famOf {X D : Diagram} (S : Sim E' E X D) (h0 : E'.dimv 0 = E.dimv 0)
    (hp : ∀ k, ex (E'.phase 0 k) = ex (E.phase 0 k))
    (hb : X.boxes.map noMult = D.boxes.map noMult) (L : List (Port × Port)) :
    SimB E' E (X.famOf L).1.base (D.famOf L).1.base ∧ (X.famOf L).1.links = (D.famOf L).1.links ∧
      (X.famOf L).2 = (D.famOf L).2 := by
  have hj : X.joints L = D.joints L := by simp only [Diagram.joints, S.wires]
  have ho : X.opens L = D.opens L := by simp only [Diagram.opens, S.outs, S.ins]
  have hn : X.nearOf L = D.nearOf L := by
    funext p; simp only [Diagram.nearOf, hj, ho, S.fresh, S.partner]
  have hf : X.farOf L = D.farOf L := by
    funext p; simp only [Diagram.farOf, hj, ho, S.fresh]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Diagram.famOf, hj, ho, S.fresh]
    refine List.rel_append S.nodes ?_
    rw [List.zipIdx_map, List.zipIdx_map, List.map_map, List.map_map]
    generalize ((D.joints L).map (·.1) ++ D.opens L).zipIdx = l
    induction l with
    | nil => exact .nil
    | cons q l il =>
      have := S.portDim h0 q.1
      exact .cons ⟨rfl, rfl, this, by simp [this], by simp [this], fun k _ => hp k⟩ il
  · simp only [Diagram.famOf, S.wires]
  · simp only [Diagram.famOf, S.outs, hf]
  · simp only [Diagram.famOf, S.ins, hf]
  · simp only [Diagram.famOf, hb]
  · simp only [Diagram.famOf, hn]
  · simp only [Diagram.famOf, hj, ho, S.fresh]

end

end ArchytasZX.Read
