/-
Copyright (c) 2026 Arkhip A. Dmitriev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchytasZX.ChainMeet
import ArchytasZX.StdFam

/-!
# Several chain boxes of one count as one chain box

* `Diagram.split`: the box of a chain `c` as the boxes `bs`, each with its own links; a link whose
  ports lie on `rv` runs the other way, so copy `j` there is copy `n - 1 - j` of `c`.
* `split_chFam`, `split_fold`: the separate boxes at `n` copies equal the one box at `n` copies.
* `meet_split`: `meet_diagrams` for the separate boxes.
-/

namespace ArchytasZX

namespace Diagram

open FamDiagram

/-- `D` with its chain box `c` as the boxes `bs`: the links on nodes of `rv` run the other way. -/
def split (D : Diagram) (c : DChain) (rv : List ℕ) (bs : List DBox) : FamDiagram :=
  { base := { D.chainBase c with boxes := bs }
    links := c.links.map fun l =>
      if l.1.node ∈ rv then
        ⟨l.2, l.1, (D.partner l.2).getD Port.dflt, (D.partner l.1).getD Port.dflt⟩
      else ⟨l.1, l.2, (D.partner l.1).getD Port.dflt, (D.partner l.2).getD Port.dflt⟩ }

/-- `split` read off its template and its links. -/
theorem split_eq {D : Diagram} {c : DChain} {rv : List ℕ} {bs : List DBox} {B : Diagram}
    {L : List FLink} (hB : (D.split c rv bs).base = B) (hL : (D.split c rv bs).links = L) :
    D.split c rv bs = { base := B, links := L } := by
  subst hB hL
  rfl

/-- The template conditions of `split_chFam`, each decided by the kernel. -/
structure ChainSplitOK (D : Diagram) (c : DChain) (W : ℕ) (rv : List ℕ) (bs : List DBox) : Prop where
  fam : ChainFamOK D c W
  fit : (D.split c rv bs).FamFit
  box : ∀ n ∈ D.nodes, (D.split c rv bs).base.boxed n.id = decide (n.id ∈ c.box.nodes)
  rl : ∀ l ∈ c.links, (l.1.node ∈ rv ↔ l.2.node ∈ rv)
  rw : ∀ w ∈ D.chIn c, (w.1.node ∈ rv ↔ w.2.node ∈ rv)
  ch : ∀ i < D.bnd.length, (D.split c rv bs).base.legChain (D.bnd.getD i Port.dflt) = []
  sl : (D.split c rv bs).base.SL (fun _ => 0) = (List.range D.bnd.length).map (·, [])

/-- The place of copy `j` of the node `x` in the one box at `n` copies. -/
def lvl (rv : List ℕ) (n x j : ℕ) : ℕ := if x ∈ rv then n - 1 - j else j

/-- The label of copy `j` of the template leg `q`. -/
def spLeg (D : Diagram) (c : DChain) (W : ℕ) (rv : List ℕ) (n : ℕ) (q : Port) (j : ℕ) : ℕ :=
  if q.node ∈ c.box.nodes then sh W (lvl rv n q.node j) (D.chLabT c W q)
  else if D.chHd c q.node then sh W n (D.chLab0 c W q) else D.chLab0 c W q

open Classical in
/-- The label of a port of the expansion with its copies named by `f`. -/
noncomputable def spLab (D : Diagram) (c : DChain) (W : ℕ) (rv : List ℕ) (F : FamDiagram) (n : ℕ)
    (f : ℕ → ℕ → ℕ) (p : Port) : ℕ :=
  if h : ∃ a : ℕ × ℕ, a.1 ∈ F.base.nodes.map (·.id) ∧ a.2 ∈ cps n (F.base.boxed a.1) ∧
      f a.1 a.2 = p.node then
    D.spLeg c W rv n ⟨h.choose.1, p.out, p.pos⟩ h.choose.2
  else 0

theorem range_flip (n : ℕ) : ((List.range n).map fun j => n - 1 - j).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range)
    List.nodup_range).2 fun a => ?_
  · have := List.mem_range.1 ha
    have := List.mem_range.1 hb
    omega
  · simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨j, hj, e⟩ => by omega, fun ha => ⟨n - 1 - a, by omega, by omega⟩⟩

theorem lvl_perm {α : Type} (rv : List ℕ) (n x : ℕ) (g : ℕ → α) :
    ((List.range n).map fun j => g (lvl rv n x j)).Perm ((List.range n).map g) := by
  unfold lvl
  split_ifs
  · have := (range_flip n).map g
    rwa [List.map_map] at this
  · exact List.Perm.refl _

section split

variable {D : Diagram} {c : DChain} {W : ℕ} {rv : List ℕ} {bs : List DBox} {n : ℕ} {f : ℕ → ℕ → ℕ}

theorem leg_split (q : Port) (j : ℕ) :
    (D.split c rv bs).leg n f j q 0 = ⟨f q.node j, q.out, q.pos⟩ := by
  simp only [leg, cnt_plain n (show (D.split c rv bs).pairs = [] from rfl), posC_one, Nat.add_zero]

theorem spLab_leg (R : (D.split c rv bs).Read n f) {q : Port}
    (hq : q.node ∈ D.nodes.map (·.id)) {j : ℕ}
    (hj : j ∈ cps n ((D.split c rv bs).base.boxed q.node)) :
    D.spLab c W rv (D.split c rv bs) n f ⟨f q.node j, q.out, q.pos⟩ = D.spLeg c W rv n q j := by
  have h : ∃ a : ℕ × ℕ, a.1 ∈ (D.split c rv bs).base.nodes.map (·.id) ∧
      a.2 ∈ cps n ((D.split c rv bs).base.boxed a.1) ∧ f a.1 a.2 = f q.node j :=
    ⟨(q.node, j), hq, hj, rfl⟩
  unfold spLab
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := R.named.inj _ h1 _ hq _ h2 _ hj h3
  rw [e1, e2]

theorem node_mem (h : ChainSplitOK D c W rv bs) {q : Port} (hq : q ∈ (D.split c rv bs).places) :
    q.node ∈ D.nodes.map (·.id) := by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 (h.fit.2.2.1.mem_iff.1 hq)
  refine List.mem_map.2 ⟨x, hx, ?_⟩
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;> rfl

theorem boxed_iff (h : ChainSplitOK D c W rv bs) {x : ℕ} (hx : x ∈ D.nodes.map (·.id)) :
    (D.split c rv bs).base.boxed x = decide (x ∈ c.box.nodes) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h.box y hy

/-- The label at copy `j` of a template leg. -/
theorem lab_at (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) {q : Port}
    (hq : q ∈ (D.split c rv bs).places) {j : ℕ}
    (hj : j ∈ if q.node ∈ c.box.nodes then List.range n else [0]) :
    D.spLab c W rv (D.split c rv bs) n f ((D.split c rv bs).place n f (.at q j 0)) =
      D.spLeg c W rv n q j := by
  show D.spLab c W rv _ n f ((D.split c rv bs).leg n f j q 0) = _
  rw [leg_split]
  refine spLab_leg R (node_mem h hq) ?_
  rw [boxed_iff h (node_mem h hq)]
  simpa [cps] using hj

theorem spLeg_out {q : Port} (hq : q.node ∉ c.box.nodes) (j : ℕ) (hl : D.chLab0 c W q < W) :
    D.spLeg c W rv n q j = D.chLab0 c W q := by
  simp only [spLeg, hq, ite_false]
  split_ifs <;> simp [sh_lt hl]

theorem spLeg_in {q : Port} (hq : q.node ∈ c.box.nodes) (j : ℕ) :
    D.spLeg c W rv n q j = sh W (lvl rv n q.node j) (D.chLabT c W q) := by
  simp only [spLeg, hq, ite_true]

/-- Link `t` of the separate boxes. -/
theorem link_mem {t : ℕ} (ht : t < c.links.length) {P Q : Port}
    (e1 : D.partner c.links[t].1 = some P) (e2 : D.partner c.links[t].2 = some Q) :
    (if c.links[t].1.node ∈ rv then (⟨c.links[t].2, c.links[t].1, Q, P⟩ : FLink)
      else ⟨c.links[t].1, c.links[t].2, P, Q⟩) ∈ (D.split c rv bs).links := by
  refine List.mem_map.2 ⟨c.links[t], List.getElem_mem ht, ?_⟩
  rw [e1, e2]
  rfl

/-- The labels of the two ends of piece `s` of a link: those of piece `s`, or `n - s` when the link
runs the other way, of the one box. -/
theorem link_labs (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) {t : ℕ}
    (ht : t < c.links.length) {l : FLink}
    (hl : l = if c.links[t].1.node ∈ rv then
        ⟨c.links[t].2, c.links[t].1, (D.partner c.links[t].2).getD Port.dflt,
          (D.partner c.links[t].1).getD Port.dflt⟩
      else ⟨c.links[t].1, c.links[t].2, (D.partner c.links[t].1).getD Port.dflt,
          (D.partner c.links[t].2).getD Port.dflt⟩) {s : ℕ} (hs : s < n + 1) :
    D.spLab c W rv (D.split c rv bs) n f
        ((D.split c rv bs).place n f (FWire.ends n (.link l s)).1) =
      sh W (if c.links[t].1.node ∈ rv then n - s else s) (W + t) ∧
    D.spLab c W rv (D.split c rv bs) n f
        ((D.split c rv bs).place n f (FWire.ends n (.link l s)).2) =
      sh W (if c.links[t].1.node ∈ rv then n - s else s) (W + t) := by
  obtain ⟨P, Q, e1, e2, b1, b2, bP, bQ, dP, dQ, -, -, lP, lQ, l2, l1⟩ := h.fam.link t ht
  have hm := link_mem (rv := rv) (bs := bs) ht e1 e2
  have hr := h.rl _ (List.getElem_mem ht)
  have kP : D.spLeg c W rv n P 0 = sh W n (W + t) := by simp [spLeg, bP, dP, lP]
  have kQ : D.spLeg c W rv n Q 0 = W + t := by simp [spLeg, bQ, dQ, lQ]
  have k1 : ∀ j, D.spLeg c W rv n c.links[t].1 j =
      sh W (lvl rv n c.links[t].1.node j + 1) (W + t) := fun j => by
    rw [spLeg_in b1, l1, sh_ge (show W ≤ 2 * W + t by omega), sh_ge (show W ≤ W + t by omega)]
    ring
  have k2 : ∀ j, D.spLeg c W rv n c.links[t].2 j =
      sh W (lvl rv n c.links[t].2.node j) (W + t) := fun j => by rw [spLeg_in b2, l2]
  rw [e1, e2, Option.getD_some, Option.getD_some] at hl
  by_cases hv : c.links[t].1.node ∈ rv
  · have hv' := hr.1 hv
    rw [ite_eq_left hv] at hm hl ⊢
    subst hl
    constructor
    · simp only [FWire.ends]
      split_ifs with h0
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [bP]), kP, h0, Nat.sub_zero]
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [b2]; omega), k2, lvl, ite_eq_left hv']
        congr 1
        omega
    · simp only [FWire.ends]
      split_ifs with h0
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [bQ]), kQ, h0, Nat.sub_self, sh_zero]
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [b1]; omega), k1, lvl, ite_eq_left hv]
        congr 1
        omega
  · have hv' : c.links[t].2.node ∉ rv := fun e => hv (hr.2 e)
    rw [ite_eq_right hv] at hm hl ⊢
    subst hl
    constructor
    · simp only [FWire.ends]
      split_ifs with h0
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [bQ]), kQ, h0, sh_zero]
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [b1]; omega), k1, lvl, ite_eq_right hv]
        congr 1
        omega
    · simp only [FWire.ends]
      split_ifs with h0
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [bP]), kP, h0]
      · rw [lab_at h R (mem_places_link hm (by simp)) (by simp [b2]; omega), k2, lvl, ite_eq_right hv']

theorem box_wire (h : ChainSplitOK D c W rv bs) {w : Port × Port} (hw : w ∈ (D.chainBase c).wires) :
    cps n ((D.split c rv bs).base.boxed w.1.node) =
      if w.1.node ∈ c.box.nodes then List.range n else [0] := by
  rw [boxed_iff h (node_mem h (mem_places_wire (F := D.split c rv bs) hw (by simp)))]
  simp [cps]

/-- The labels of the two ends of copy `j` of a template wire. -/
theorem wire_labs (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) {w : Port × Port}
    (hw : w ∈ (D.chainBase c).wires) {j : ℕ}
    (hj : j ∈ if w.1.node ∈ c.box.nodes then List.range n else [0]) :
    D.spLab c W rv (D.split c rv bs) n f
        ((D.split c rv bs).place n f (FWire.ends n (.wire w j)).1) = D.spLeg c W rv n w.1 j ∧
    D.spLab c W rv (D.split c rv bs) n f
        ((D.split c rv bs).place n f (FWire.ends n (.wire w j)).2) = D.spLeg c W rv n w.1 j := by
  have hs := h.fam.closed.side w hw
  refine ⟨lab_at h R (mem_places_wire (F := D.split c rv bs) hw (by simp)) hj, ?_⟩
  refine (lab_at h R (mem_places_wire (F := D.split c rv bs) hw (by simp))
    (by simpa only [hs] using hj)).trans ?_
  by_cases hb : w.1.node ∈ c.box.nodes
  · have hin : w ∈ D.chIn c := List.mem_filter.2 ⟨hw, by simpa using hb⟩
    rw [spLeg_in hb, spLeg_in (hs.1 hb), h.fam.inW2 w hin]
    congr 1
    simp only [lvl, h.rw w hin]
  · have hout : w ∈ D.chOut c := List.mem_filter.2 ⟨hw, by simpa using hb⟩
    have l1 := h.fam.out_lt w hout
    rw [spLeg_out hb _ l1, spLeg_out (fun e => hb (hs.2 e)) _ (by rw [h.fam.outW2 w hout]; exact l1),
      h.fam.outW2 w hout]

theorem keys_split (h : ChainSplitOK D c W rv bs) : (D.split c rv bs).wireKeys n =
    (D.chainBase c).wires.flatMap (fun w =>
      (if w.1.node ∈ c.box.nodes then List.range n else [0]).map (FWire.wire w)) ++
    (D.split c rv bs).links.flatMap fun l => (List.range (n + 1)).map (FWire.link l) := by
  unfold wireKeys
  rw [show (D.split c rv bs).pairs = [] from rfl, List.zipIdx_nil, List.flatMap_nil, List.append_nil]
  congr 1
  exact List.flatMap_congr fun w hw => by rw [box_wire h hw]

theorem lab_wires (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    ∀ w ∈ ((D.split c rv bs).famExpand n).wires, D.spLab c W rv (D.split c rv bs) n f w.1 =
      D.spLab c W rv (D.split c rv bs) n f w.2 := by
  intro w hw
  rw [R.wires, keys_split h] at hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨v, hv, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    exact (wire_labs h R hv hj).1.trans (wire_labs h R hv hj).2.symm
  · obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
    obtain ⟨l0, hl0, e⟩ := List.mem_map.1 hl
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hl0
    have := link_labs h R ht e.symm (List.mem_range.1 hs)
    exact this.1.trans this.2.symm

/-- The wires' labels are those of the one box. -/
theorem lab_int (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    (((D.split c rv bs).famExpand n).wires.map fun w =>
      D.spLab c W rv (D.split c rv bs) n f w.1).Perm
      ((D.expandChain c n).wires.map fun w => D.chLabK c W n w.1) := by
  rw [R.wires, keys_split h, h.fam.closed.wires_expand n, List.map_map, List.map_append,
    List.map_append]
  refine List.Perm.append ?_ ?_
  · rw [List.map_flatMap, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun w hw => ?_
    simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := fun j => D.spLeg c W rv n w.1 j)
      fun j hj => (wire_labs h R hw hj).1]
    by_cases hb : w.1.node ∈ c.box.nodes
    · simp only [hb, ite_true, chainWire, List.map_map, Function.comp_def, spLeg_in hb]
      rw [List.map_congr_left (l := List.range n)
        (g := fun j => sh W j (D.chLabT c W w.1)) fun j _ => h.fam.labK_cp n j w.1 hb]
      exact lvl_perm rv n w.1.node fun j => sh W j (D.chLabT c W w.1)
    · have hout : w ∈ D.chOut c := List.mem_filter.2 ⟨hw, by simpa using hb⟩
      have l1 := h.fam.out_lt w hout
      simp only [hb, ite_false, chainWire, List.map_cons, List.map_nil]
      rw [spLeg_out hb _ l1, labK_low n w.1 (h.fam.outIds w hout).1 l1]
  · rw [List.map_flatMap, List.map_flatMap, show (D.split c rv bs).links = c.links.map _ from rfl,
      List.flatMap_map]
    refine List.Perm.flatMap_left _ fun l hl => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hl
    rw [(h.fam.link_labels n t ht).1]
    simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := fun s =>
      sh W (if c.links[t].1.node ∈ rv then n - s else s) (W + t))
      fun s hs => (link_labs h R ht rfl (List.mem_range.1 hs)).1]
    have := lvl_perm rv (n + 1) c.links[t].1.node fun j => sh W j (W + t)
    simpa only [lvl, Nat.add_sub_cancel] using this

theorem copy_split (x : DNode) (j : ℕ) :
    (D.split c rv bs).copyOf n f j x = { x with id := f x.id j } := by
  have hs : ∀ o (ds : List ℕ), (D.split c rv bs).side n x.id j o ds = ds := fun o ds => by
    simp only [FamDiagram.side, cnt_plain n (show (D.split c rv bs).pairs = [] from rfl), growC_one,
      show (D.split c rv bs).legs = [] from rfl, ixAt, List.lookup_nil, map_getD]
  simp only [copyOf, hs, show (D.split c rv bs).ph = [] from rfl,
    show (D.split c rv bs).dim = [] from rfl, ixAt, List.lookup_nil]

theorem nodes_split (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    ((D.split c rv bs).famExpand n).nodes = D.nodes.flatMap fun x =>
      (if x.id ∈ c.box.nodes then List.range n else [0]).map fun j => { x with id := f x.id j } := by
  rw [R.nodes, show (D.split c rv bs).pairs = [] from rfl, List.zipIdx_nil, List.flatMap_nil,
    List.append_nil]
  refine List.flatMap_congr fun x hx => ?_
  rw [h.box x hx]
  simp only [cps, decide_eq_true_eq, copy_split]

/-- The labelled nodes are those of the one box. -/
theorem lab_nodes (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    (((D.split c rv bs).famExpand n).nodes.map
      (·.node (D.spLab c W rv (D.split c rv bs) n f))).Perm
      ((D.expandChain c n).nodes.map (·.node (D.chLabK c W n))) := by
  rw [nodes_split h R, h.fam.closed.nodes_expand n, List.map_flatMap, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun x hx => ?_
  have hid : x.id ∈ D.nodes.map (·.id) := List.mem_map_of_mem hx
  have hl : ∀ j ∈ (if x.id ∈ c.box.nodes then List.range n else [0]), ∀ o i,
      D.spLab c W rv (D.split c rv bs) n f ⟨f x.id j, o, i⟩ = D.spLeg c W rv n ⟨x.id, o, i⟩ j :=
    fun j hj o i => spLab_leg (q := ⟨x.id, o, i⟩) R hid (by
      rw [boxed_iff h hid]; simpa [cps] using hj)
  by_cases hb : x.id ∈ c.box.nodes
  · simp only [hb, ite_true] at hl ⊢
    have e1 : ((List.range n).map fun j => ({ x with id := f x.id j } : DNode)).map
        (·.node (D.spLab c W rv (D.split c rv bs) n f)) =
        (List.range n).map fun j => x.node fun q => sh W (lvl rv n x.id j) (D.chLabT c W q) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp, DNode.node]
      congr 1
      · exact List.map_congr_left fun i _ => (hl j hj true i).trans (spLeg_in hb j)
      · exact List.map_congr_left fun i _ => (hl j hj false i).trans (spLeg_in hb j)
    have e2 : ((List.range n).map fun j => D.cpNodeAt c j x).map (·.node (D.chLabK c W n)) =
        (List.range n).map fun j => x.node fun q => sh W j (D.chLabT c W q) := by
      rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, DNode.node, cpNodeAt]
      congr 1
      · exact List.map_congr_left fun i _ => h.fam.labK_cp n j ⟨x.id, true, i⟩ hb
      · exact List.map_congr_left fun i _ => h.fam.labK_cp n j ⟨x.id, false, i⟩ hb
    rw [e1, e2]
    exact lvl_perm rv n x.id fun j => x.node fun q => sh W j (D.chLabT c W q)
  · simp only [hb, ite_false] at hl ⊢
    refine List.Perm.of_eq ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hk : ∀ o i, D.spLeg c W rv n ⟨x.id, o, i⟩ 0 = D.chLabK c W n ⟨x.id, o, i⟩ := fun o i => by
      rw [labK_out n _ (chLt_fresh x hx)]
      simp only [spLeg, hb, ite_false]
    simp only [DNode.node]
    congr 1
    · exact List.map_congr_left fun i _ => (hl 0 (by simp) _ _).trans (hk _ _)
    · exact List.map_congr_left fun i _ => (hl 0 (by simp) _ _).trans (hk _ _)

theorem bnd_split (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    ((D.split c rv bs).famExpand n).bnd =
      D.bnd.map fun q => (D.split c rv bs).place n f (.at q 0 0) := by
  have hc : ∀ ks : ℕ → ℕ, (D.split c rv bs).base.SDom ks =
      (List.range D.bnd.length).flatMap fun i => [(i, [])] := fun ks => by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    rw [show (D.split c rv bs).base.bnd = D.bnd from rfl, h.ch i (List.mem_range.1 hi)]
    rfl
  have hs : (D.split c rv bs).base.SL (fun _ => n) = (List.range D.bnd.length).map (·, []) := by
    rw [← h.sl]
    unfold SL
    rw [hc, hc]
  rw [R.bnd]
  unfold FamDiagram.slots
  rw [hs, List.map_map, List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < D.bnd.length := by simpa using h1
  simp [List.getElem?_eq_getElem hi, show (D.split c rv bs).base.bnd = D.bnd from rfl]

theorem ports_split (h : ChainSplitOK D c W rv bs) (R : (D.split c rv bs).Read n f) :
    ((D.split c rv bs).famExpand n).portsOK := by
  have key : ∀ y ∈ ((D.split c rv bs).famExpand n).nodes, ∀ p ∈ y.legs,
      ((D.split c rv bs).famExpand n).okPort p = true := by
    intro y hy p hp
    obtain ⟨l, hl, rfl⟩ := R.leg_place h.fit hy hp
    refine okPort_of_mem _ _ ?_
    rcases cover h.fit hl with hs | ⟨k, hk, e⟩
    · exact .inl (by rw [R.bnd]; exact List.mem_map_of_mem hs)
    · refine .inr ⟨_, by rw [R.wires]; exact List.mem_map_of_mem hk, ?_⟩
      rcases e with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  exact fun y hy => ⟨fun k hk => key y hy _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.2 hk))),
    fun k hk => key y hy _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hk)))⟩

/-- The separate boxes at `n` copies have the network of the one box at `n` copies. -/
theorem split_chFam (h : ChainSplitOK D c W rv bs) (E : Env) (hD : ∀ x y, labDim E x = labDim E y)
    (o : ℕ) (ho : D.bnd.length ≤ o) (n : ℕ) :
    ((D.split c rv bs).famExpand n).bnd.length = D.bnd.length ∧
      ((D.split c rv bs).famExpand n).portsOK ∧
      Equal E 1 (((D.split c rv bs).famExpand n).toNet o) 1 (D.chFam c W n) := by
  obtain ⟨f, R⟩ := exists_read h.fit n
  have hB := bnd_split h R
  have hlen : ((D.split c rv bs).famExpand n).bnd.length = D.bnd.length := by
    rw [hB, List.length_map]
  have hp := (lab_int h R).trans (h.fam.intX n)
  refine ⟨hlen, ports_split h R, ?_⟩
  have e1 := equal_netBy _ E o (D.spLab c W rv (D.split c rv bs) n f) (hlen ▸ ho)
    (fun i hi => ?_) (lab_wires h R) (ports_split h R) (hp.nodup_iff.2 (h.fam.famQ_nodup n))
    (fun w hw => by
      rw [hlen]
      exact h.fam.famQ_ge n _ (hp.mem_iff.1 (List.mem_map.2 ⟨w, hw, rfl⟩)))
    (fun j _ => hD _ _)
  · refine e1.trans (Equal.reorder E (Equal.refl E 1 _) ((lab_nodes h R).trans (h.fam.nodesX n))
      (hp.trans (h.fam.famInt n)) ?_)
    show (List.range _).Perm (List.range D.bnd.length)
    rw [hlen]
  · have hi' : i < D.bnd.length := hlen ▸ hi
    have hm : D.bnd[i] ∈ D.bnd := List.getElem_mem hi'
    have hb := h.fam.closed.bnd _ hm
    have hl := h.fam.bndL i hi'
    have hW := h.fam.W_gt
    rw [getElem_eq_of hB i hi, List.getElem_map,
      lab_at h R (mem_places_bnd (F := D.split c rv bs) hm) (by simp [hb]),
      spLeg_out hb _ (by rw [hl]; omega), hl]

theorem legsZero_split (h : ChainSplitOK D c W rv bs) (z : D.legsZero) (n : ℕ) :
    ((D.split c rv bs).famExpand n).legsZero := by
  obtain ⟨f, R⟩ := exists_read h.fit n
  intro y hy
  rw [nodes_split h R] at hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact z x hx

/-- The separate boxes at `n` copies equal the one box at `n` copies, as diagrams. -/
theorem split_fold (h : ChainSplitOK D c W rv bs) (z : D.legsZero) {E : Env}
    (hE : ∀ x y, labDim E x = E.dimv y) (n : ℕ) :
    DEqual E 1 ((D.split c rv bs).famExpand n) 1 (D.expandChain c n) := by
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  obtain ⟨l, p, e⟩ := split_chFam h E hD D.bnd.length le_rfl n
  exact DEqual_of_toNet hE (legsZero_split h z n) (legsZero_expandChain z c n)
    (by rw [l, h.fam.closed.bnd_expand n]) l.le p (h.fam.portsX n)
    (e.trans (expand_chFam h.fam E hD _ le_rfl n).symm)

/-- `meet_diagrams` for the separate boxes of `c`, each at `k * p + r` copies. -/
theorem meet_split {G : Diagram} (p r : ℕ) (h : ChainSplitOK D c W rv bs) (zD : D.legsZero)
    (zG : G.legsZero) (pG : G.portsOK) (hm : G.bnd.length = D.bnd.length) {E : Env}
    (hE : ∀ x y, labDim E x = E.dimv y) {o : ℕ} (ho : D.bnd.length ≤ o)
    (hf : famOK W (chU c W) (D.chTl c W) (D.chCp c W) (D.chHdN c W)
      (List.range D.bnd.length) = true) {ra rb a b : ℂ}
    (st : Equal E ra (blkNet W (chU c W) (D.chCp c W) (D.chHdN c W) p) rb
      (headNet (chU c W) (D.chHdN c W)))
    (b0 : Equal E a (D.chFam c W r) b (G.toNet o)) (k : ℕ) :
    DEqual E (a * ra ^ k) ((D.split c rv bs).famExpand (k * p + r)) (b * rb ^ k) G := by
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  obtain ⟨l, pX, e⟩ := split_chFam h E hD o ho (k * p + r)
  exact DEqual_of_toNet hE (legsZero_split h zD _) zG (by rw [l, hm]) (by rw [l]; exact ho) pX pG
    ((e.mul_trans (meet_chFam p r hD hf st b0 k)).congr_scalar (by ring) (by ring))

end split

end Diagram

end ArchytasZX
