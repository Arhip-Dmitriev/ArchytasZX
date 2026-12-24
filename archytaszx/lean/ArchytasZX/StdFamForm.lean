/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdFlat
import ArchytasZX.StdChainPow

/-!
# Family diagrams at every copy count in closed form

`Named`: a naming `f x j` of copy `j` of each template node. `FamFit` is the decidable condition
on a template; `fam_named` gives the nodes, wires and slots of `famExpand F n` under a naming, all
through `F.leg n f j q t`, leg `t` of copy `j` of the template leg `q`.
-/

namespace ArchytasZX

open Finset

namespace FamDiagram

open Diagram

variable (F : FamDiagram) (n : ℕ)

/-- Leg `t` of copy `j` of the template leg `q`, copies named by `f`. -/
def leg (f : ℕ → ℕ → ℕ) (j : ℕ) (q : Port) (t : ℕ) : Port :=
  ⟨f q.node j, q.out, posC (F.cnt n j) q + t⟩

/-- The template's legs: wire ends, slots, link ports, link ends and pair ports. -/
def places : List Port :=
  F.base.wires.flatMap (fun w => [w.1, w.2]) ++ F.base.bnd ++
    F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2]) ++ F.pairs.flatMap fun p => [p.left, p.right]

/-- The condition on a template: side by side boxes, every leg in one place, links and pairs on
boxed legs, link ends off the boxes, pair nodes with one input and one output. -/
def FamFit : Prop :=
  (F.base.nodes.map (·.id)).Nodup ∧ F.base.Flat ∧ F.places.Perm F.base.legs ∧
    (∀ l ∈ F.links, F.base.boxed l.l1.node = true ∧ F.base.boxed l.l2.node = true ∧
      F.base.boxed l.e1.node = false ∧ F.base.boxed l.e2.node = false) ∧
    ∀ p ∈ F.pairs, F.base.boxed p.left.node = true ∧ F.base.boxed p.right.node = true ∧
      p.node.outs.length = 1 ∧ p.node.ins.length = 1

instance : Decidable F.FamFit := by unfold FamFit; infer_instance

/-- `f` names the copies: distinct names, a node outside the boxes keeps its own. -/
structure Named (f : ℕ → ℕ → ℕ) : Prop where
  own : ∀ x, F.base.boxed x = false → f x 0 = x
  inj : ∀ x ∈ F.base.nodes.map (·.id), ∀ x' ∈ F.base.nodes.map (·.id),
    ∀ j ∈ cps n (F.base.boxed x), ∀ j' ∈ cps n (F.base.boxed x'), f x j = f x' j' → x = x' ∧ j = j'
  low : ∀ x ∈ F.base.nodes.map (·.id), ∀ j ∈ cps n (F.base.boxed x), f x j < (F.X n).fresh

/-- Copy `j` of the template node `x` with its indices and grown sides. -/
def copyOf (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) : DNode :=
  { x with id := f x.id j, ph := ixAt n F.ph x.id j x.ph, dim := ixAt n F.dim x.id j x.dim,
           outs := F.side n x.id j true x.outs, ins := F.side n x.id j false x.ins }

/-- Piece `t` of the link `l`. -/
def linkPiece (f : ℕ → ℕ → ℕ) (l : FLink) (t : ℕ) : Port × Port :=
  (if t = 0 then F.leg n f 0 l.e2 0 else F.leg n f (t - 1) l.l1 0,
    if t = n then F.leg n f 0 l.e1 0 else F.leg n f t l.l2 0)

/-- The two wires of the pair `q` of the `a`-th pair box. -/
def pairPiece (f : ℕ → ℕ → ℕ) (a : ℕ) (p : DPair) (q : ℕ × ℕ) : List (Port × Port) :=
  [(F.leg n f q.1 p.left (q.2 - q.1 - 1), ⟨F.pid n a q.1 q.2, false, 0⟩),
    (⟨F.pid n a q.1 q.2, true, 0⟩, F.leg n f q.2 p.right q.1)]

variable {F} {n}

theorem mem_jk {q : ℕ × ℕ} : q ∈ jk n ↔ q.1 < q.2 ∧ q.2 < n := by
  obtain ⟨j, k⟩ := q
  simp only [jk, List.mem_flatMap, List.mem_range, List.mem_map, later, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj, k', hk, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨j, by omega, k, by omega, rfl, rfl⟩

theorem places_node (h : F.FamFit) {q : Port} (hq : q ∈ F.places) :
    q.node ∈ F.base.nodes.map (·.id) := by
  obtain ⟨m, hm, hp⟩ := List.mem_flatMap.1 (h.2.2.1.mem_iff.1 hq)
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;>
    exact List.mem_map_of_mem hm

theorem mem_places_link {l : FLink} (hl : l ∈ F.links) {q : Port}
    (hq : q ∈ [l.l1, l.l2, l.e1, l.e2]) : q ∈ F.places :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hq⟩))

theorem mem_places_pair {p : DPair} (hp : p ∈ F.pairs) {q : Port} (hq : q ∈ [p.left, p.right]) :
    q ∈ F.places := List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, hq⟩)

theorem mem_places_wire {w : Port × Port} (hw : w ∈ F.base.wires) {q : Port} (hq : q ∈ [w.1, w.2]) :
    q ∈ F.places :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨w, hw, hq⟩)))

theorem mem_places_bnd {q : Port} (hq : q ∈ F.base.bnd) : q ∈ F.places :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))

theorem places_nodup (h : F.FamFit) : F.places.Nodup :=
  h.2.2.1.nodup_iff.2 (DBridge.legs_nodup _ h.1)

theorem endX_flat (h : F.base.Flat) (n : ℕ) (q : Port) : F.endX n q = q := by
  have hc : ∀ i, (F.base.boxes.any fun b =>
      F.base.crossP b ⟨q.node, q.out, i⟩ || b.ports.contains ⟨q.node, q.out, i⟩) = false := fun i => by
    refine List.any_eq_false.2 fun b hb => ?_
    have hs := fun w hw => (h.2.2.1 w hw).2 b hb
    rw [(h.1 b hb).1.2.1]
    simp only [crossP, inS, List.contains_nil, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and,
      not_exists]
    rintro h1 w hw (⟨e, h2⟩ | ⟨e, h2⟩)
    · exact h1 (by have := (hs w hw).2 h2; rwa [e] at this)
    · exact h1 (by have := (hs w hw).1 h2; rwa [e] at this)
  simp only [endX, shiftPos, hc]
  simp

/-- The nodes, wires and slots of the family diagram under one naming of the copies. -/
theorem fam_named (h : F.FamFit) (n : ℕ) : ∃ f, F.Named n f ∧
    (F.famExpand n).nodes = (F.base.nodes.flatMap fun x => (cps n (F.base.boxed x.id)).map fun j =>
      F.copyOf n f j x) ++ F.pairs.zipIdx.flatMap (fun q => F.pairNodes n q.2 q.1) ∧
    (F.famExpand n).wires = (F.base.wires.flatMap fun w =>
        (cps n (F.base.boxed w.1.node)).map fun j => (F.leg n f j w.1 0, F.leg n f j w.2 0)) ++
      F.links.flatMap (fun l => (List.range (n + 1)).map (F.linkPiece n f l)) ++
      F.pairs.zipIdx.flatMap (fun q => (jk n).flatMap (F.pairPiece n f q.2 q.1)) ∧
    (F.famExpand n).bnd = (F.base.SL fun _ => n).map fun x =>
      F.leg n f (x.2.headD 0) (F.base.bnd.getD x.1 Port.dflt) 0 := by
  have h' := h
  obtain ⟨hid, hF, -, hlk, hpr⟩ := h
  obtain ⟨f, f1, f2, xN, xW, xB⟩ := flat_expandK hF n
  have hXn : (F.X n).nodes = _ := xN
  have hzip : (F.X n).nodes.zip (F.org n) = F.base.nodes.flatMap fun x =>
      (cps n (F.base.boxed x.id)).map fun j => (nodeCopy f j x, (x.id, j)) := by
    have ho : F.org n = F.base.nodes.flatMap fun x =>
        (cps n (F.base.boxed x.id)).map fun j => (x.id, j) := by
      unfold org cps
      refine List.flatMap_congr fun x _ => ?_
      show (if F.base.boxed x.id = true then _ else _) = _
      split_ifs <;> simp
    rw [hXn, ho, FamFca.zip_flatMap _ _ _ (fun _ _ => by simp)]
    exact List.flatMap_congr fun x _ => List.zip_map'
  have inj' : ∀ x ∈ F.base.nodes, ∀ x' ∈ F.base.nodes, x.id = x'.id → x = x' := fun x hx x' hx' e =>
    List.inj_on_of_nodup_map hid hx hx' e
  have hmz : ∀ {x : DNode} {j : ℕ}, x ∈ F.base.nodes → j ∈ cps n (F.base.boxed x.id) →
      (nodeCopy f j x, (x.id, j)) ∈ (F.X n).nodes.zip (F.org n) := fun hx hj => by
    rw [hzip]
    exact List.mem_flatMap.2 ⟨_, hx, List.mem_map_of_mem hj⟩
  have hun : ∀ a ∈ (F.X n).nodes.zip (F.org n), ∃ x ∈ F.base.nodes,
      ∃ j ∈ cps n (F.base.boxed x.id), a = (nodeCopy f j x, (x.id, j)) := fun a ha => by
    rw [hzip] at ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact ⟨x, hx, j, hj, rfl⟩
  have horg : ∀ x ∈ F.base.nodes.map (·.id), ∀ j ∈ cps n (F.base.boxed x),
      F.orgOf n (f x j) = (x, j) := by
    intro y hy j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    unfold orgOf
    rw [FamFca.find?_unique (hmz hx hj) (by simp [nodeCopy]) fun a ha hp => ?_]
    · rfl
    · obtain ⟨x', hx', j', hj', rfl⟩ := hun a ha
      have hp := of_decide_eq_true hp
      obtain ⟨e1, rfl⟩ := f2 _ (List.mem_map_of_mem hx') _ hy j' hj' j hj hp
      rw [inj' x' hx' x hx e1]
  have hcp : ∀ x ∈ F.base.nodes.map (·.id), ∀ j ∈ cps n (F.base.boxed x), F.cp n x j = f x j := by
    intro y hy j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    unfold cp
    rw [FamFca.find?_unique (hmz hx hj) (by simp) fun a ha hp => ?_]
    · rfl
    · obtain ⟨x', hx', j', -, rfl⟩ := hun a ha
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hp
      obtain ⟨e1, rfl⟩ := hp
      rw [inj' x' hx' x hx e1]
  have hmv : ∀ q : Port, q.node ∈ F.base.nodes.map (·.id) → ∀ j ∈ cps n (F.base.boxed q.node),
      F.mv n (onCopy f j q) = F.leg n f j q 0 := by
    intro q hq j hj
    unfold mv leg onCopy
    simp only [horg _ hq j hj, Nat.add_zero]
  have h0 : ∀ q : Port, q.node ∈ F.base.nodes.map (·.id) → F.base.boxed q.node = false →
      F.mv n q = F.leg n f 0 q 0 := by
    intro q hq hb
    rw [← hmv q hq 0 (by simp [cps, hb])]
    congr 1
    simp [onCopy, f1 _ hb]
  have hat : ∀ q : Port, q.node ∈ F.base.nodes.map (·.id) → F.base.boxed q.node = true →
      ∀ j < n, F.at_ n j q = F.leg n f j q 0 := by
    intro q hq hb j hj
    unfold at_ leg
    rw [hcp _ hq j (by simp [cps, hb, hj])]
    rfl
  have nd : ∀ {q}, q ∈ F.places → q.node ∈ F.base.nodes.map (·.id) := places_node h'
  refine ⟨f, ⟨f1, f2, fun y hy j hj => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine lt_fresh _ ?_
    rw [hXn]
    exact List.mem_map.2 ⟨nodeCopy f j x, List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hj⟩, rfl⟩
  · show (F.X n).nodes.map (F.node n) ++ _ = _
    congr 1
    rw [hXn, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := horg x.id (List.mem_map_of_mem hx) j hj
    simp only [Function.comp_apply, node, nodeCopy, this]
    rfl
  · show (F.X n).wires.map _ ++ _ ++ _ = _
    congr 1
    · congr 1
      · rw [show (F.X n).wires = _ from xW, List.map_flatMap]
        refine List.flatMap_congr fun w hw => ?_
        obtain ⟨⟨i1, i2⟩, hs⟩ := hF.2.2.1 w hw
        have hb : F.base.boxed w.1.node = F.base.boxed w.2.node := by
          unfold boxed
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, decide_eq_true_eq]
          exact exists_congr fun b => and_congr_right fun hb => hs b hb
        rw [List.map_map]
        refine List.map_congr_left fun j hj => ?_
        simp only [Function.comp_apply]
        rw [hmv _ i1 j hj, hmv _ i2 j (hb ▸ hj)]
      · refine List.flatMap_congr fun l hl => ?_
        obtain ⟨b1, b2, b3, b4⟩ := hlk l hl
        have m : ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], q.node ∈ F.base.nodes.map (·.id) := fun q hq =>
          nd (mem_places_link hl hq)
        have e1 := h0 l.e1 (m _ (by simp)) b3
        have e2 := h0 l.e2 (m _ (by simp)) b4
        have a1 := hat l.l1 (m _ (by simp)) b1
        have a2 := hat l.l2 (m _ (by simp)) b2
        unfold linkWires linkPiece
        rw [endX_flat hF, endX_flat hF]
        cases n with
        | zero => simp [e1, e2]
        | succ k =>
          rw [ite_eq_right (Nat.succ_ne_zero k), List.range_succ_eq_map, List.map_cons,
            List.map_map, List.range_succ, List.map_append, e1, e2, a1 _ (by omega), a2 _ (by omega)]
          simp only [Nat.add_sub_cancel, ite_true, List.map_cons, List.map_nil,
            Function.comp_apply, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ite_false]
          rw [ite_eq_right (Nat.succ_ne_zero k).symm]
          simp only [List.cons_append]
          congr 2
          refine List.map_congr_left fun j hj => ?_
          have := List.mem_range.1 hj
          simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
          rw [ite_eq_right (by omega), a1 _ (by omega), a2 _ (by omega)]
    · refine List.flatMap_congr fun q hq => ?_
      have hp : q.1 ∈ F.pairs := List.fst_mem_of_mem_zipIdx hq
      obtain ⟨b1, b2, -⟩ := hpr _ hp
      unfold pairWires
      refine List.flatMap_congr fun r hr => ?_
      obtain ⟨r1, r2⟩ := mem_jk.1 hr
      simp only [pairPiece, hat _ (nd (mem_places_pair hp (by simp))) b1 r.1 (by omega),
        hat _ (nd (mem_places_pair hp (by simp))) b2 r.2 r2, leg, Nat.add_zero]
  · have : (F.famExpand n).bnd = (F.X n).bnd.map (F.mv n) := by simp [bnd, famExpand]
    rw [this, show (F.X n).bnd = _ from xB, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hx := (SL_perm _).mem_iff.1 hx
    obtain ⟨hi, -⟩ := (mem_SDom _ _ x).1 hx
    have hb : F.base.bnd.getD x.1 Port.dflt ∈ F.base.bnd := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    refine hmv _ (nd (mem_places_bnd hb)) _ ?_
    cases hS : F.base.boxed (F.base.bnd.getD x.1 Port.dflt).node with
    | false =>
      have : x.2 = [] := (hF.digit hx).2 fun b hb' hm => by
        have : F.base.boxed (F.base.bnd.getD x.1 Port.dflt).node = true :=
          List.any_eq_true.2 ⟨b, hb', by simpa using hm⟩
        rw [hS] at this
        simp at this
      simp [cps, this]
    | true =>
      obtain ⟨b, hb', hxb⟩ := List.any_eq_true.1 hS
      obtain ⟨j, hj, e⟩ := (hF.digit hx).1 b hb' (by simpa using hxb)
      simp [cps, e, hj]

end FamDiagram

end ArchytasZX
