/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdChain
import ArchytasZX.FamExpandEq
import ArchytasZX.OrderK

/-!
# The expansion of side by side node boxes in closed form

`Flat`: the boxes are parentless node boxes, disjoint, with no wire into or out of one.
`flat_expandK`: at `n` copies of each box, every node and wire in a box once per copy, any other
once, under one naming `f x j` of copy `j` of the node `x`, and the slots in the order `SL`.
-/

namespace ArchytasZX

namespace Diagram

/-- Parentless, pairwise disjoint node boxes that no wire enters; a leg may be on no wire. -/
def Flat (B : Diagram) : Prop :=
  (∀ b ∈ B.boxes, (b.parent = none ∧ b.ports = [] ∧ b.nodes ≠ []) ∧
      ∀ x ∈ b.nodes, x ∈ B.nodes.map (·.id)) ∧
    (∀ a ∈ B.boxes, ∀ b ∈ B.boxes, a ≠ b → a.id ≠ b.id ∧ ∀ x ∈ a.nodes, x ∉ b.nodes) ∧
    (∀ w ∈ B.wires, (w.1.node ∈ B.nodes.map (·.id) ∧ w.2.node ∈ B.nodes.map (·.id)) ∧
      ∀ b ∈ B.boxes, (w.1.node ∈ b.nodes ↔ w.2.node ∈ b.nodes)) ∧
    ∀ p ∈ B.bnd, p.node ∈ B.nodes.map (·.id) ∧ ∀ w ∈ B.wires, w.1 ≠ p ∧ w.2 ≠ p

instance (B : Diagram) : Decidable B.Flat := by unfold Flat; infer_instance

/-- The copies of a node: `0 .. n - 1` when `s`, else the one copy `0`. -/
def cps (n : ℕ) (s : Bool) : List ℕ := if s then List.range n else [0]

/-- The port `p` on copy `j` of its node, copies named by `f`. -/
def onCopy (f : ℕ → ℕ → ℕ) (j : ℕ) (p : Port) : Port := ⟨f p.node j, p.out, p.pos⟩

/-- Copy `j` of the node `x`, copies named by `f`. -/
def nodeCopy (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) : DNode := { x with id := f x.id j }

/-- `Y` is `B` with the nodes `S` copied, `g` its slot digits. -/
structure Stage (B Y : Diagram) (n : ℕ) (S : ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (g : ℕ × List ℕ → ℕ × List ℕ) : Prop where
  nodes : Y.nodes = B.nodes.flatMap fun x => (cps n (S x.id)).map fun j => nodeCopy f j x
  wires : Y.wires = B.wires.flatMap fun w => (cps n (S w.1.node)).map fun j =>
    (onCopy f j w.1, onCopy f j w.2)
  boxes : ∀ y ∈ Y.boxes, y ∈ B.boxes ∧ ∀ x ∈ y.nodes, S x = false
  rest : ∀ y ∈ B.boxes, y ∈ Y.boxes ∨ ∀ x ∈ y.nodes, S x = true
  sub : ∀ x, S x = true → ∃ b ∈ B.boxes, x ∈ b.nodes
  side : ∀ w ∈ B.wires, S w.1.node = S w.2.node
  inj : ∀ x ∈ B.nodes.map (·.id), ∀ x' ∈ B.nodes.map (·.id), ∀ j ∈ cps n (S x),
    ∀ j' ∈ cps n (S x'), f x j = f x' j' → x = x' ∧ j = j'
  own : ∀ x, S x = false → f x 0 = x
  mem : ∀ x ∈ B.SDom fun _ => n, Y.bnd.getD (g x).1 Port.dflt ∈ Y.bnd
  slot : ∀ x ∈ B.SDom fun _ => n, Y.bnd.getD (g x).1 Port.dflt =
    onCopy f (if S (B.bnd.getD x.1 Port.dflt).node then x.2.headD 0 else 0)
      (B.bnd.getD x.1 Port.dflt) ∧
    (g x).2 = if S (B.bnd.getD x.1 Port.dflt).node then [] else x.2

variable {B Y : Diagram} {n : ℕ} {S : ℕ → Bool} {f : ℕ → ℕ → ℕ} {g : ℕ × List ℕ → ℕ × List ℕ}
  {b : DBox}

theorem flatMap_singles {α β : Type} (l : List α) (h : α → β) : l.flatMap (fun a => [h a]) = l.map h := by
  induction l <;> simp_all

/-- In a flat diagram the only box around a node of `b` is `b`. -/
theorem Flat.nodeBoxes (h : B.Flat) (hb : b ∈ B.boxes) {x : ℕ} (hx : x ∈ b.nodes) :
    B.nodeBoxes x = [b] := by
  have hn : ∀ (q : DBox → Bool) (fu i : ℕ), B.walk q fu (some i) = [] := by
    intro q fu i
    cases fu with
    | zero => rfl
    | succ fu =>
      unfold walk
      rw [List.find?_eq_none.2 fun y hy => by simp [(h.1 y hy).1.1]]
  unfold Diagram.nodeBoxes
  cases hl : B.boxes.length with
  | zero => rw [List.length_eq_zero_iff.1 hl] at hb; simp at hb
  | succ l =>
    unfold walk
    rw [find?_unique B.boxes _ b hb (by simp [hx, (h.1 b hb).1.1]) fun y hy hq => ?_]
    · simp [hn]
    · by_contra hne
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact (h.2.1 y hy b hb hne).2 x hq.1 hx

theorem Flat.nodeBoxes_out (_ : B.Flat) {x : ℕ} (hx : ∀ b ∈ B.boxes, x ∉ b.nodes) :
    B.nodeBoxes x = [] := by
  unfold Diagram.nodeBoxes
  cases hl : B.boxes.length with
  | zero => rfl
  | succ l =>
    unfold walk
    rw [List.find?_eq_none.2 fun y hy => by simp [hx y hy]]

theorem Flat.legChain_bnd (h : B.Flat) {p : Port} (hp : p ∈ B.bnd) :
    B.legChain p = B.nodeChain p.node := by
  have hn : B.partner p = none := by
    unfold partner
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro w hw
    have := (h.2.2.2 p hp).2 w hw
    simp [this.1, this.2]
  have hq : B.portBoxes p = [] := by
    unfold portBoxes
    cases B.boxes.length with
    | zero => rfl
    | succ l =>
      unfold walk
      rw [List.find?_eq_none.2 fun y hy => by simp [(h.1 y hy).1.2.1]]
  unfold legChain tail
  rw [hn]
  simp [hq]

/-- A slot digit of a flat diagram: the copy of its box, or no index. -/
theorem Flat.digit (h : B.Flat) {x : ℕ × List ℕ} (hx : x ∈ B.SDom fun _ => n) :
    (∀ b ∈ B.boxes, (B.bnd.getD x.1 Port.dflt).node ∈ b.nodes → ∃ j < n, x.2 = [j]) ∧
      ((∀ b ∈ B.boxes, (B.bnd.getD x.1 Port.dflt).node ∉ b.nodes) → x.2 = []) := by
  obtain ⟨hi, ht⟩ := (mem_SDom B _ x).1 hx
  rw [List.getD_eq_getElem _ _ hi]
  rw [h.legChain_bnd (List.getElem_mem hi)] at ht
  constructor
  · intro b hb hp
    rw [nodeChain, h.nodeBoxes hb hp] at ht
    simpa [cidx, eq_comm] using ht
  · intro hp
    rw [nodeChain, h.nodeBoxes_out hp] at ht
    simpa [cidx] using ht

namespace Stage

variable (h : Stage B Y n S f g) (hF : B.Flat)

include h hF

theorem in_box (hb : b ∈ Y.boxes) {x : ℕ} (hx : x ∈ B.nodes.map (·.id)) {j : ℕ}
    (hj : j ∈ cps n (S x)) : f x j ∈ b.nodes ↔ x ∈ b.nodes := by
  obtain ⟨hbB, hbS⟩ := h.boxes b hb
  constructor
  · intro hm
    have h0 := hbS _ hm
    have hid := (hF.1 b hbB).2 _ hm
    have := h.inj x hx _ hid j hj 0 (by simp [cps, h0]) (h.own _ h0).symm
    rw [this.1]
    exact hm
  · intro hm
    have h0 := hbS _ hm
    rw [h0] at hj
    obtain rfl : j = 0 := by simpa [cps] using hj
    rw [h.own _ h0]
    exact hm

theorem wire_side (hb : b ∈ Y.boxes) : ∀ w ∈ Y.wires, (w.1.node ∈ b.nodes ↔ w.2.node ∈ b.nodes) := by
  intro w hw
  rw [h.wires] at hw
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
  obtain ⟨⟨h1, h2⟩, hs⟩ := hF.2.2.1 a ha
  refine (h.in_box hF hb h1 hj).trans ((hs b (h.boxes b hb).1).trans ?_)
  exact (h.in_box hF hb h2 (h.side a ha ▸ hj)).symm

theorem cross (hb : b ∈ Y.boxes) (p : Port) : Y.crossP b p = false := by
  unfold crossP inS
  by_cases hp : p.node ∈ b.nodes
  · simp [hp]
  simp only [hp, decide_false, Bool.not_false, Bool.true_and, List.any_eq_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
  intro w hw
  have hs := h.wire_side hF hb w hw
  exact ⟨fun e h2 => hp (e ▸ hs.2 h2), fun e h1 => hp (e ▸ hs.1 h1)⟩

theorem nimg_out (hb : b ∈ Y.boxes) {p : Port} (hp : p.node ∉ b.nodes) : Y.nimg b n p = [p] := by
  simp only [nimg, inS, hp, decide_false, Bool.false_eq_true, ite_false, growImg,
    h.cross hF hb]
  simp [shiftPos, h.cross hF hb]

omit h hF in
theorem nimg_in {p : Port} (hp : p.node ∈ b.nodes) :
    Y.nimg b n p = (List.range n).map fun j => ⟨Y.cpId b j p.node, p.out, p.pos⟩ := by
  simp [nimg, inS, hp]

/-- The slot digits through one step. -/
theorem track (hb : b ∈ Y.boxes) (x : ℕ × List ℕ) (hx : x ∈ B.SDom fun _ => n) :
    (Y.copyNodes b n).bnd.getD ((Y.stepIx (fun _ => n) b ∘ g) x).1 Port.dflt ∈
        (Y.copyNodes b n).bnd ∧
      (Y.copyNodes b n).bnd.getD ((Y.stepIx (fun _ => n) b ∘ g) x).1 Port.dflt =
        onCopy (fun x j => if x ∈ b.nodes then Y.cpId b j x else f x j)
          (if (S (B.bnd.getD x.1 Port.dflt).node ||
            decide ((B.bnd.getD x.1 Port.dflt).node ∈ b.nodes)) then x.2.headD 0 else 0)
          (B.bnd.getD x.1 Port.dflt) ∧
      ((Y.stepIx (fun _ => n) b ∘ g) x).2 =
        if (S (B.bnd.getD x.1 Port.dflt).node ||
          decide ((B.bnd.getD x.1 Port.dflt).node ∈ b.nodes)) then [] else x.2 := by
  obtain ⟨hbB, hbS⟩ := h.boxes b hb
  obtain ⟨⟨hbp, hbq, -⟩, -⟩ := hF.1 b hbB
  obtain ⟨s1, s2⟩ := h.slot x hx
  have hm := h.mem x hx
  set p := B.bnd.getD x.1 Port.dflt with hp
  have hpb : p ∈ B.bnd := by
    obtain ⟨hi, -⟩ := (mem_SDom B _ x).1 hx
    rw [hp, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hpid : p.node ∈ B.nodes.map (·.id) := (hF.2.2.2 p hpb).1
  have hj : (if S p.node then x.2.headD 0 else 0) ∈ cps n (S p.node) := by
    cases hS : S p.node with
    | false => simp [cps]
    | true =>
      obtain ⟨b', hb', hxb'⟩ := h.sub _ hS
      obtain ⟨j, hj, e⟩ := (hF.digit hx).1 b' hb' hxb'
      simp [cps, e, hj]
  have at_idx : ∀ {l : List Port} {q : Port}, q ∈ l → l.getD (l.idxOf q) Port.dflt = q := by
    intro l q hq
    have hlt := List.idxOf_lt_length_of_mem hq
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  set y := ixMap Y Y (fun p t => (p, t)) (g x)
  have y1 : Y.bnd.getD y.1 Port.dflt = Y.bnd.getD (g x).1 Port.dflt := at_idx hm
  have y2 : y.2 = (g x).2 := rfl
  have hstepIx : Y.stepIx (fun _ => n) b (g x) =
      ixMap Y (Y.copyNodes b n) (φS (Y.nimg b n) (Y.gN b)) y := by
    unfold stepIx
    simp only [hbq, ite_true, gather_none Y b hbp, ite_self]
    rfl
  have hbn : ∀ q ∈ Y.bnd, ∀ r ∈ Y.nimg b n q, r ∈ (Y.copyNodes b n).bnd := by
    intro q hq r hr
    show r ∈ Y.spliceN b n Y.outs ++ Y.spliceN b n Y.ins
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ ((spliceN_perm Y b n _).mem_iff.2 (List.mem_flatMap.2 ⟨q, hq, hr⟩))
    · exact List.mem_append_right _ ((spliceN_perm Y b n _).mem_iff.2 (List.mem_flatMap.2 ⟨q, hq, hr⟩))
  suffices hs : ∃ r ∈ Y.nimg b n (Y.bnd.getD (g x).1 Port.dflt),
      φS (Y.nimg b n) (Y.gN b) (Y.bnd.getD (g x).1 Port.dflt) (g x).2 =
        (r, if (S p.node || decide (p.node ∈ b.nodes)) then [] else x.2) ∧
      r = onCopy (fun x j => if x ∈ b.nodes then Y.cpId b j x else f x j)
        (if (S p.node || decide (p.node ∈ b.nodes)) then x.2.headD 0 else 0) p by
    obtain ⟨r, hr, he, hr'⟩ := hs
    have hrb := hbn _ hm r hr
    have h1 : (Y.copyNodes b n).bnd.getD ((Y.stepIx (fun _ => n) b ∘ g) x).1 Port.dflt = r := by
      simp only [Function.comp_apply, hstepIx, ixMap, y1, y2, he]
      exact at_idx hrb
    refine ⟨h1 ▸ hrb, h1.trans hr', ?_⟩
    simp only [Function.comp_apply, hstepIx, ixMap, y1, y2, he]
  rw [s1, s2]
  by_cases hxb : p.node ∈ b.nodes
  · have h0 := hbS _ hxb
    obtain ⟨j, hj, e⟩ := (hF.digit hx).1 b hbB hxb
    have hpp : onCopy f 0 p = p := by simp [onCopy, h.own _ h0]
    have hg : Y.gN b p = true := by simp [gN, inS, hxb]
    refine ⟨⟨Y.cpId b j p.node, p.out, p.pos⟩, ?_, ?_, ?_⟩
    · simp only [h0, Bool.false_eq_true, ite_false, hpp, nimg_in hxb]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    · simp only [h0, Bool.false_eq_true, ite_false, φS, hpp, hg, ite_true, nimg_in hxb, e,
        hxb, decide_true, Bool.or_true]
      simp [hj]
    · simp [onCopy, hxb, e]
  · have hn : (onCopy f (if S p.node then x.2.headD 0 else 0) p).node ∉ b.nodes := fun hm =>
      hxb ((h.in_box hF hb hpid hj).1 hm)
    have hg : Y.gN b (onCopy f (if S p.node then x.2.headD 0 else 0) p) = false := by
      simp only [gN, inS, hn, decide_false, h.cross hF hb, Bool.or_false]
    refine ⟨onCopy f (if S p.node then x.2.headD 0 else 0) p, ?_, ?_, ?_⟩
    · rw [h.nimg_out hF hb hn]; simp
    · simp only [φS, hg, Bool.false_eq_true, ite_false, h.nimg_out hF hb hn, hxb, decide_false,
        Bool.or_false]
      rfl
    · simp [onCopy, hxb]

/-- One more box copied. -/
theorem step (hb : b ∈ Y.boxes) :
    Stage B (Y.copyNodes b n) n (fun x => S x || decide (x ∈ b.nodes))
      (fun x j => if x ∈ b.nodes then Y.cpId b j x else f x j)
      (Y.stepIx (fun _ => n) b ∘ g) := by
  obtain ⟨hbB, hbS⟩ := h.boxes b hb
  obtain ⟨⟨hbp, hbq, -⟩, -⟩ := hF.1 b hbB
  have disj : ∀ y ∈ B.boxes, y ≠ b → ∀ x ∈ y.nodes, x ∉ b.nodes := fun y hy hne =>
    (hF.2.1 y hy b hbB hne).2
  refine ⟨?_, ?_, fun y' hy' => ?_, fun y hy => ?_, fun x hx => ?_, fun w hw => ?_, ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · unfold copyNodes
    simp only
    rw [h.nodes, List.flatMap_assoc]
    refine List.flatMap_congr fun x hx => ?_
    have hid : x.id ∈ B.nodes.map (·.id) := List.mem_map_of_mem hx
    rw [List.flatMap_map]
    by_cases hxb : x.id ∈ b.nodes
    · have h0 := hbS _ hxb
      simp [cps, h0, hxb, nodeCopy, h.own _ h0]
    · rw [List.flatMap_congr (g := fun j => [nodeCopy f j x]) fun j hj => ?_, flatMap_singles]
      · simp [hxb, nodeCopy]
      · rw [ite_eq_right (show (nodeCopy f j x).id ∉ b.nodes from fun hm =>
          hxb ((h.in_box hF hb hid hj).1 hm))]
        rw [growSide_off _ n _ true _ fun i => h.cross hF hb _,
          growSide_off _ n _ false _ fun i => h.cross hF hb _]
  · unfold copyNodes
    simp only
    rw [h.wires, List.flatMap_assoc]
    refine List.flatMap_congr fun w hw => ?_
    obtain ⟨⟨i1, i2⟩, hs⟩ := hF.2.2.1 w hw
    have hs := hs b hbB
    rw [List.flatMap_map]
    by_cases hxb : w.1.node ∈ b.nodes
    · have h0 := hbS _ hxb
      have h0' := hbS _ (hs.1 hxb)
      simp only [cps, h0, hxb, decide_true, Bool.false_or, ite_true, Bool.false_eq_true, ite_false,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show onCopy f 0 w.1 = w.1 by simp [onCopy, h.own _ h0],
        show onCopy f 0 w.2 = w.2 by simp [onCopy, h.own _ h0'],
        nimg_in hxb, nimg_in (hs.1 hxb), zip_map_range]
      simp [onCopy, hxb, hs.1 hxb]
    · have hxb' : w.2.node ∉ b.nodes := fun hm => hxb (hs.2 hm)
      rw [List.flatMap_congr (g := fun j => [(onCopy f j w.1, onCopy f j w.2)]) fun j hj => ?_,
        flatMap_singles]
      · simp [hxb, hxb', onCopy]
      · rw [h.nimg_out hF hb (p := onCopy f j w.1) fun hm => hxb ((h.in_box hF hb i1 hj).1 hm),
          h.nimg_out hF hb (p := onCopy f j w.2) fun hm =>
            hxb' ((h.in_box hF hb i2 (h.side w hw ▸ hj)).1 hm)]
        rfl
  · obtain ⟨y, hy, hne, rfl, -⟩ := (cn_mem_boxes Y b n y').1 hy'
    obtain ⟨hyB, hyS⟩ := h.boxes y hy
    have hd := disj y hyB fun e => by simp [e] at hne
    have he : Y.nbox b n y = y := by
      have h1 : y.nodes.filter (fun x => decide (x ∉ b.nodes)) = y.nodes :=
        List.filter_eq_self.2 fun x hx => by simpa using hd x hx
      have h2 : y.nodes.any (fun x => decide (x ∈ b.nodes)) = false := by
        simpa using hd
      unfold nbox
      rw [h1, h2, (hF.1 y hyB).1.2.1]
      have h3 := (hF.1 y hyB).1.2.1
      cases y
      simp_all
    rw [he]
    exact ⟨hyB, fun x hx => by simp [hyS x hx, hd x hx]⟩
  · by_cases hyb : y = b
    · subst hyb
      exact .inr fun x hx => by simp [hx]
    · rcases h.rest y hy with h1 | h1
      · refine .inl ((cn_mem_boxes Y b n y).2 ⟨y, h1, ?_, ?_⟩)
        · exact decide_eq_true (hF.2.1 y hy b hbB hyb).1
        · have hd := disj y hy hyb
          have he : Y.nbox b n y = y := by
            have h1 : y.nodes.filter (fun x => decide (x ∉ b.nodes)) = y.nodes :=
              List.filter_eq_self.2 fun x hx => by simpa using hd x hx
            have h2 : y.nodes.any (fun x => decide (x ∈ b.nodes)) = false := by
              simpa using hd
            unfold nbox
            rw [h1, h2, (hF.1 y hy).1.2.1]
            have h3 := (hF.1 y hy).1.2.1
            cases y
            simp_all
          rw [he]
          exact ⟨rfl, .inl (hF.1 y hy).1.2.2⟩
      · exact .inr fun x hx => by simp [h1 x hx]
  · by_cases hxb : x ∈ b.nodes
    · exact ⟨b, hbB, hxb⟩
    · exact h.sub x (by simpa [hxb] using hx)
  · have := (hF.2.2.1 w hw).2 b hbB
    simp only [h.side w hw, this]
  · intro x hx x' hx' j hj j' hj' e
    have low : ∀ z ∈ B.nodes.map (·.id), ∀ i ∈ cps n (S z), f z i < Y.fresh := by
      intro z hz i hi
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
      refine lt_fresh Y ?_
      rw [h.nodes]
      exact List.mem_map.2 ⟨nodeCopy f i m,
        List.mem_flatMap.2 ⟨m, hm, List.mem_map_of_mem hi⟩, rfl⟩
    by_cases h1 : x ∈ b.nodes <;> by_cases h2 : x' ∈ b.nodes <;>
      simp only [h1, h2, ite_true, ite_false, decide_true, decide_false, Bool.or_true,
        Bool.or_false] at e hj hj'
    · exact (cpId_inj Y b h1 h2 e).symm
    · have := low x' hx' j' hj'
      have := fresh_le_cpId Y b j x
      omega
    · have := low x hx j hj
      have := fresh_le_cpId Y b j' x'
      omega
    · exact h.inj x hx x' hx' j hj j' hj' e
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    simp [hx.2, h.own x hx.1]
  · exact (h.track hF hb x hx).1
  · exact (h.track hF hb x hx).2

end Stage

theorem Stage.all (hF : B.Flat) : ∀ (fu : ℕ) {Y : Diagram} {S : ℕ → Bool} {f : ℕ → ℕ → ℕ}
    {g : ℕ × List ℕ → ℕ × List ℕ}, Stage B Y n S f g → Y.boxes.length < fu →
    ∃ S' f', Stage B (expandFuel (fun _ => n) fu Y) n S' f' (bidxFuel (fun _ => n) fu Y ∘ g) ∧
      (expandFuel (fun _ => n) fu Y).boxes = []
  | 0, _, _, _, _, _, hl => by omega
  | fu + 1, Y, S, f, g, h, hl => by
    rw [expandFuel_succ]
    simp only [bidxFuel]
    cases hp : Y.pick with
    | none =>
      refine ⟨S, f, h, ?_⟩
      have := foldr_pick_none _ hp
      rwa [List.filter_eq_self.2 fun y hy => ?_] at this
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      intro z hz
      rw [(hF.1 z (h.boxes z hz).1).1.1]
      simp
    | some b =>
      obtain ⟨hb, -⟩ := pick_some hp
      obtain ⟨⟨hbp, hbq, -⟩, -⟩ := hF.1 b (h.boxes b hb).1
      have hstep : Y.step (fun _ => n) b = Y.copyNodes b n := by
        unfold Diagram.step
        rw [ite_eq_left hbq, expandNode_none Y b hbp]
      have hlt : (Y.copyNodes b n).boxes.length < Y.boxes.length := by
        rw [cn_boxes]
        exact lt_of_le_of_lt ((List.length_filter_le _ _).trans (List.length_map _).le)
          (List.length_filter_lt_length_iff_exists.2 ⟨b, hb, by simp⟩)
      have hs := h.step hF hb
      have := Stage.all hF fu hs (by omega)
      simp only [hstep]
      exact this

/-- Whether the node `x` is in a box. -/
def boxed (B : Diagram) (x : ℕ) : Bool := B.boxes.any fun b => decide (x ∈ b.nodes)

theorem flat_expandK (hF : B.Flat) (n : ℕ) : ∃ f : ℕ → ℕ → ℕ,
    (∀ x, B.boxed x = false → f x 0 = x) ∧
    (∀ x ∈ B.nodes.map (·.id), ∀ x' ∈ B.nodes.map (·.id), ∀ j ∈ cps n (B.boxed x),
      ∀ j' ∈ cps n (B.boxed x'), f x j = f x' j' → x = x' ∧ j = j') ∧
    (B.expandK fun _ => n).nodes = (B.nodes.flatMap fun x => (cps n (B.boxed x.id)).map fun j =>
      nodeCopy f j x) ∧
    (B.expandK fun _ => n).wires = (B.wires.flatMap fun w => (cps n (B.boxed w.1.node)).map fun j =>
      (onCopy f j w.1, onCopy f j w.2)) ∧
    (B.expandK fun _ => n).bnd = (B.SL fun _ => n).map fun x =>
      onCopy f (x.2.headD 0) (B.bnd.getD x.1 Port.dflt) := by
  have h0 : Stage B B n (fun _ => false) (fun x _ => x) id := by
    refine ⟨?_, ?_, fun y hy => ⟨hy, fun _ _ => rfl⟩, fun y hy => .inl hy, fun x hx => by simp at hx,
      fun _ _ => rfl, fun x _ x' _ j hj j' hj' e => ?_, fun _ _ => rfl, fun x hx => ?_,
      fun x _ => ⟨rfl, rfl⟩⟩
    · simp [cps, nodeCopy]
    · simp [cps, onCopy]
    · simp only [cps, Bool.false_eq_true, ite_false, List.mem_singleton] at hj hj'
      exact ⟨e, hj.trans hj'.symm⟩
    · obtain ⟨hi, -⟩ := (mem_SDom B _ x).1 hx
      simp only [id, List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
  obtain ⟨S, f, h, hbx⟩ := Stage.all hF (B.boxes.length + 1) h0 (by omega)
  have hS : ∀ x, S x = B.boxed x := by
    intro x
    rw [Bool.eq_iff_iff]
    unfold boxed
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · exact h.sub x
    · rintro ⟨b, hb, hx⟩
      rcases h.rest b hb with h1 | h1
      · rw [hbx] at h1; simp at h1
      · exact h1 x hx
  obtain rfl : S = B.boxed := funext hS
  refine ⟨f, h.own, h.inj, h.nodes, h.wires, ?_⟩
  have hbK : (B.expandK fun _ => n).bnd = (B.SL fun _ => n).map fun x =>
      (B.expand fun _ => n).bnd.getD (B.bidx (fun _ => n) x).1 Port.dflt := by
    simp only [expandK, bnd]; exact List.take_append_drop _ _
  rw [hbK]
  refine List.map_congr_left fun x hx => ?_
  have hx := (SL_perm _).mem_iff.1 hx
  refine (h.slot x hx).1.trans ?_
  cases hb : B.boxed (B.bnd.getD x.1 Port.dflt).node with
  | true => rfl
  | false =>
    have : x.2 = [] := (hF.digit hx).2 fun b hb' hm => by
      have : B.boxed (B.bnd.getD x.1 Port.dflt).node = true :=
        List.any_eq_true.2 ⟨b, hb', by simpa using hm⟩
      rw [hb] at this
      simp at this
    simp [this]

end Diagram

end ArchytasZX
