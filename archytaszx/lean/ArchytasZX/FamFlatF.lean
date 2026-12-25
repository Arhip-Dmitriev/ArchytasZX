/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatK

/-!
# The expansion of a flat diagram with links and pairs

`FlatF F`: `F.base` is `FlatD`, every leg of every node is used once, by the boundary, a wire, a link or
a pair box, links end outside the boxes, pair legs are inside them.

`Leg`: a leg of the expansion by its template leg, copy and place among the legs a pair box grows it
to, or a leg of a pair node. `emb` sends it to the port of `F.famExpand n`. `famExpand_flat`: the nodes,
wires and boundary of `F.famExpand n` through `emb`; `emb_inj`: `emb` is injective on the legs in
use.
-/

namespace ArchytasZX

/-- A leg of the expansion: leg `i` that copy `j` of the template leg `p` grows to, or a leg of the
pair `(j, k)` of the `a`-th pair box. -/
inductive Leg
  | c (p : Port) (j i : ℕ)
  | f (a j k : ℕ) (out : Bool)
  deriving DecidableEq

namespace FamDiagram

open List Diagram

/-- Every template leg in use: boundary, wires, links, pair legs. -/
def used (F : FamDiagram) : List Port :=
  F.base.bnd ++ F.base.wires.flatMap (fun w => [w.1, w.2]) ++
    F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2]) ++ F.pairs.flatMap (fun p => [p.left, p.right])

/-- A flat diagram with links and pairs, every leg used once. -/
structure FlatF (F : FamDiagram) : Prop where
  base : FlatD F.base
  nodup : F.used.Nodup
  valid : ∀ p ∈ F.used, ∃ x ∈ F.base.nodes, x.id = p.node ∧
    p.pos < (if p.out then x.outs.length else x.ins.length)
  cover : ∀ x ∈ F.base.nodes, (∀ k < x.outs.length, (⟨x.id, true, k⟩ : Port) ∈ F.used) ∧
    ∀ k < x.ins.length, (⟨x.id, false, k⟩ : Port) ∈ F.used
  link : ∀ l ∈ F.links, inBoxes F.base.boxes l.l1.node = true ∧
    inBoxes F.base.boxes l.l2.node = true ∧ inBoxes F.base.boxes l.e1.node = false ∧
    inBoxes F.base.boxes l.e2.node = false
  pair : ∀ p ∈ F.pairs, inBoxes F.base.boxes p.left.node = true ∧
    inBoxes F.base.boxes p.right.node = true ∧ p.node.outs.length = 1 ∧ p.node.ins.length = 1

variable (F : FamDiagram) (n : ℕ) (I : ℕ → ℕ → ℕ)

/-- The copies of the template node `x`. -/
def cn (x : ℕ) : ℕ := if inBoxes F.base.boxes x then n else 1

/-- The id of copy `j` of the template node `x`. -/
def J (x j : ℕ) : ℕ := if inBoxes F.base.boxes x then I x j else x

/-- The port of a leg. -/
def emb : Leg → Port
  | .c p j i => ⟨F.J I p.node j, p.out, posC (F.cnt n j) p + i⟩
  | .f a j k out => ⟨F.pid n a j k, out, 0⟩

/-- Copy `j` of the template node `x`. -/
def nodeC (x : DNode) (j : ℕ) : DNode :=
  { x with id := F.J I x.id j, ph := ixAt n F.ph x.id j x.ph, dim := ixAt n F.dim x.id j x.dim,
           outs := F.side n x.id j true x.outs, ins := F.side n x.id j false x.ins }

/-- The wires of the link `l`. -/
def linkL (l : FLink) : List (Leg × Leg) :=
  if n = 0 then [(.c l.e2 0 0, .c l.e1 0 0)]
  else (.c l.e2 0 0, .c l.l2 0 0) ::
    ((range (n - 1)).map fun j => (.c l.l1 j 0, .c l.l2 (j + 1) 0)) ++
    [(.c l.l1 (n - 1) 0, .c l.e1 0 0)]

/-- The wires of the `a`-th pair box `p`. -/
def pairL (a : ℕ) (p : DPair) : List (Leg × Leg) := (jk n).flatMap fun q =>
  [(.c p.left q.1 (q.2 - q.1 - 1), .f a q.1 q.2 false),
   (.f a q.1 q.2 true, .c p.right q.2 q.1)]

/-- The wires of the expansion. -/
def wiresL : List (Leg × Leg) :=
  F.base.wires.flatMap (fun w => (range (F.cn n w.1.node)).map fun j => (.c w.1 j 0, .c w.2 j 0)) ++
    F.links.flatMap (linkL n) ++ F.pairs.zipIdx.flatMap fun q => pairL n q.2 q.1

/-- The boundary of the expansion. -/
def bndL : List Leg := F.base.bnd.flatMap fun p => (range n).map fun t => .c p t 0

theorem fmem_jk {j k : ℕ} : (j, k) ∈ jk n ↔ j < k ∧ k < n := by
  simp only [jk, later, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j, by omega, k, by omega, rfl, rfl⟩

theorem jk_nodup : (jk n).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => (List.nodup_range').map fun a b e => (Prod.mk.inj e).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact hij (Prod.mk.inj e).1.symm

variable {F n I}

theorem J_inj (h : FlatD F.base) (hI : IdOK I (inBoxes F.base.boxes) n F.base) {x y j k : ℕ}
    (hx : x ∈ F.base.nodes.map (·.id)) (hy : y ∈ F.base.nodes.map (·.id)) (hj : j < F.cn n x)
    (hk : k < F.cn n y) (e : F.J I x j = F.J I y k) : x = y ∧ j = k := by
  unfold cn at hj hk
  unfold J at e
  rcases h1 : inBoxes F.base.boxes x with _ | _ <;> rcases h2 : inBoxes F.base.boxes y with _ | _ <;>
    simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true] at hj hk e
  · exact ⟨e, by omega⟩
  · exact absurd e.symm (hI.off y k h2 hk x hx h1)
  · exact absurd e (hI.off x j h1 hj y hy h2)
  · exact hI.inj x y j k h1 h2 hj hk e

theorem St_nodes : (St I (inBoxes F.base.boxes) n F.base []).nodes =
    F.base.nodes.flatMap fun x => (range (F.cn n x.id)).map fun j => { x with id := F.J I x.id j } := by
  refine List.flatMap_congr fun x _ => ?_
  unfold cn J
  split_ifs with h
  · rfl
  · simp

theorem org_eq : F.org n =
    F.base.nodes.flatMap fun x => (range (F.cn n x.id)).map fun j => (x.id, j) := by
  refine List.flatMap_congr fun x _ => ?_
  show (if inBoxes F.base.boxes x.id then _ else _) = _
  unfold cn
  split_ifs
  · rfl
  · simp

section ids

variable (h : FlatD F.base) (hI : IdOK I (inBoxes F.base.boxes) n F.base)
  (hX : F.X n = St I (inBoxes F.base.boxes) n F.base [])

include hX in
theorem zip_eq : (F.X n).nodes.zip (F.org n) = F.base.nodes.flatMap fun x =>
    (range (F.cn n x.id)).map fun j => ({ x with id := F.J I x.id j }, (x.id, j)) := by
  rw [hX, St_nodes, org_eq]
  generalize F.base.nodes = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (by simp), ih, List.zip_map']

include hX in
theorem mem_zip {e : DNode × ℕ × ℕ} (he : e ∈ (F.X n).nodes.zip (F.org n)) :
    ∃ x ∈ F.base.nodes, ∃ j < F.cn n x.id, e = ({ x with id := F.J I x.id j }, (x.id, j)) := by
  rw [zip_eq hX] at he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact ⟨x, hx, j, List.mem_range.1 hj, rfl⟩

include hX in
theorem zip_mem {x : DNode} (hx : x ∈ F.base.nodes) {j : ℕ} (hj : j < F.cn n x.id) :
    (({ x with id := F.J I x.id j }, (x.id, j)) : DNode × ℕ × ℕ) ∈ (F.X n).nodes.zip (F.org n) := by
  rw [zip_eq hX]
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

include h hI hX in
theorem orgOf_eq {x : DNode} (hx : x ∈ F.base.nodes) {j : ℕ} (hj : j < F.cn n x.id) :
    F.orgOf n (F.J I x.id j) = (x.id, j) := by
  unfold orgOf
  rw [find?_unique _ _ _ (zip_mem hX hx hj) (by simp) fun e he hp => ?_]
  · rfl
  · obtain ⟨y, hy, k, hk, rfl⟩ := mem_zip hX he
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, rfl⟩ := J_inj h hI (List.mem_map_of_mem hy) (List.mem_map_of_mem hx) hk hj hp
    have : y = x := List.inj_on_of_nodup_map h.ids hy hx h1
    rw [this]

include h hX in
theorem cp_eq {x : DNode} (hx : x ∈ F.base.nodes) {j : ℕ} (hj : j < F.cn n x.id) :
    F.cp n x.id j = F.J I x.id j := by
  unfold cp
  rw [find?_unique _ _ _ (zip_mem hX hx hj) (by simp) fun e he hp => ?_]
  · rfl
  · obtain ⟨y, hy, k, hk, rfl⟩ := mem_zip hX he
    simp only [decide_eq_true_eq, Prod.mk.injEq] at hp
    obtain ⟨h1, rfl⟩ := hp
    have : y = x := List.inj_on_of_nodup_map h.ids hy hx h1
    rw [this]

include h hI hX in
theorem mv_eq {p : Port} (hp : p.node ∈ F.base.nodes.map (·.id)) {j : ℕ} (hj : j < F.cn n p.node) :
    F.mv n ⟨F.J I p.node j, p.out, p.pos⟩ = F.emb n I (.c p j 0) := by
  obtain ⟨x, hx, hxp⟩ := List.mem_map.1 hp
  have := orgOf_eq h hI hX hx (j := j) (by rw [hxp]; exact hj)
  rw [hxp] at this
  simp only [mv, this, emb, Nat.add_zero]

include h hX in
theorem at_eq {p : Port} (hp : p.node ∈ F.base.nodes.map (·.id)) {j : ℕ} (hj : j < F.cn n p.node)
    (i : ℕ) : (⟨(F.at_ n j p).node, (F.at_ n j p).out, (F.at_ n j p).pos + i⟩ : Port) =
      F.emb n I (.c p j i) := by
  obtain ⟨x, hx, hxp⟩ := List.mem_map.1 hp
  have := cp_eq h hX hx (j := j) (by rw [hxp]; exact hj)
  rw [hxp] at this
  simp only [at_, this, emb]

end ids

theorem inBoxes_iff {bs : List DBox} {x : ℕ} : inBoxes bs x = true ↔ ∃ b ∈ bs, x ∈ b.nodes := by
  simp [inBoxes]

theorem endX_eq (h : FlatD F.base) {p : Port} (hp : inBoxes F.base.boxes p.node = false) :
    F.endX n p = p := by
  have hg : ∀ q : Port, q.node = p.node →
      (F.base.boxes.any fun b => F.base.crossP b q || b.ports.contains q) = false := by
    intro q hq
    rw [List.any_eq_false]
    intro b hb
    have hout : ∀ x, x = p.node → x ∉ b.nodes := fun x hx hm => by
      rw [hx] at hm
      rw [inBoxes_iff.2 ⟨b, hb, hm⟩] at hp; exact absurd hp (by simp)
    rw [h.ports b hb]
    simp only [crossP, List.contains_nil, Bool.or_false, Bool.and_eq_true, List.any_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, not_and, not_exists, inS]
    intro _ w hw
    have hc := h.wire w hw b hb
    rintro (⟨e, h'⟩ | ⟨e, h'⟩)
    · exact hout w.1.node (by rw [e, hq]) (hc.2 h')
    · exact hout w.2.node (by rw [e, hq]) (hc.1 h')
  have hs : ∀ i, (F.base.boxes.any fun b => F.base.crossP b ⟨p.node, p.out, i⟩ ||
      b.ports.contains ⟨p.node, p.out, i⟩) = false := fun i => hg _ rfl
  unfold endX shiftPos
  simp only [hs]
  simp

theorem valid_id (h : FlatF F) {p : Port} (hp : p ∈ F.used) : p.node ∈ F.base.nodes.map (·.id) := by
  obtain ⟨x, hx, e, -⟩ := h.valid p hp
  exact List.mem_map.2 ⟨x, hx, e⟩

theorem bnd_used {p : Port} (hp : p ∈ F.base.bnd) : p ∈ F.used :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))

theorem wire_used {w : Port × Port} (hw : w ∈ F.base.wires) : w.1 ∈ F.used ∧ w.2 ∈ F.used := by
  constructor <;> refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨w, hw, by simp⟩)))

theorem link_used {l : FLink} (hl : l ∈ F.links) :
    l.l1 ∈ F.used ∧ l.l2 ∈ F.used ∧ l.e1 ∈ F.used ∧ l.e2 ∈ F.used := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨l, hl, by simp⟩))

theorem pair_used {p : DPair} (hp : p ∈ F.pairs) : p.left ∈ F.used ∧ p.right ∈ F.used := by
  constructor <;> exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)

theorem cn_wire (h : FlatD F.base) {w : Port × Port} (hw : w ∈ F.base.wires) :
    inBoxes F.base.boxes w.1.node = inBoxes F.base.boxes w.2.node := by
  rw [Bool.eq_iff_iff, inBoxes_iff, inBoxes_iff]
  exact exists_congr fun b => and_congr_right fun hb => h.wire w hw b hb

/-- The expansion of a flat diagram with links and pairs. -/
theorem famExpand_flat (h : FlatF F) (n : ℕ) : ∃ I : ℕ → ℕ → ℕ,
    IdOK I (inBoxes F.base.boxes) n F.base ∧
    (∀ x ∈ F.base.nodes.map (·.id), ∀ j < F.cn n x, ∀ a i k, F.J I x j < F.pid n a i k) ∧
    (F.famExpand n).nodes =
      (F.base.nodes.flatMap fun x => (range (F.cn n x.id)).map (F.nodeC n I x)) ++
        F.pairs.zipIdx.flatMap (fun q => F.pairNodes n q.2 q.1) ∧
    (F.famExpand n).wires = (F.wiresL n).map (fun w => (F.emb n I w.1, F.emb n I w.2)) ∧
    (F.famExpand n).bnd = (F.bndL n).map (F.emb n I) := by
  obtain ⟨I, hI, hX⟩ := expandK_flat h.base n
  have hX : F.X n = St I (inBoxes F.base.boxes) n F.base [] := hX
  have hb := h.base
  have hS1 : ∀ {x : ℕ}, inBoxes F.base.boxes x = true → F.cn n x = n := fun hx => by simp [cn, hx]
  have hS0 : ∀ {x : ℕ}, inBoxes F.base.boxes x = false → F.cn n x = 1 := fun hx => by simp [cn, hx]
  refine ⟨I, hI, fun x hx j hj a i k => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hm : F.J I y.id j ∈ (F.X n).nodes.map (·.id) := by
      rw [hX, St_nodes]
      exact List.mem_map.2 ⟨{ y with id := F.J I y.id j }, List.mem_flatMap.2 ⟨y, hy,
        List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩, rfl⟩
    have := lt_fresh _ hm
    unfold pid; omega
  · unfold famExpand
    simp only
    congr 1
    rw [hX, St_nodes, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, node, orgOf_eq hb hI hX hx (List.mem_range.1 hj), nodeC]
  · unfold famExpand wiresL
    simp only [List.map_append, List.map_flatMap]
    congr 1
    · congr 1
      · rw [hX]
        simp only [St, List.map_flatMap]
        refine List.flatMap_congr fun w hw => ?_
        have hu := wire_used hw
        have hc := cn_wire hb hw
        rcases hS : inBoxes F.base.boxes w.1.node with _ | _
        · have h1 := mv_eq hb hI hX (valid_id h hu.1) (j := 0) (by rw [hS0 hS]; omega)
          have h2 := mv_eq hb hI hX (valid_id h hu.2) (j := 0) (by rw [hS0 (hc ▸ hS)]; omega)
          have hS2 : inBoxes F.base.boxes w.2.node = false := hc ▸ hS
          simp only [J, hS, hS2, Bool.false_eq_true, ite_false] at h1 h2
          simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, hS0 hS,
            List.range_one, h1, h2]
        · have hS2 : inBoxes F.base.boxes w.2.node = true := hc ▸ hS
          simp only [ite_true, List.map_map, hS1 hS]
          refine List.map_congr_left fun j hj => ?_
          have hj := List.mem_range.1 hj
          have h1 := mv_eq hb hI hX (valid_id h hu.1) (j := j) (by rw [hS1 hS]; exact hj)
          have h2 := mv_eq hb hI hX (valid_id h hu.2) (j := j) (by rw [hS1 hS2]; exact hj)
          simp only [J, hS, hS2, ite_true] at h1 h2
          simp only [Function.comp, cpP, h1, h2]
      · refine List.flatMap_congr fun l hl => ?_
        obtain ⟨u1, u2, u3, u4⟩ := link_used hl
        obtain ⟨s1, s2, s3, s4⟩ := h.link l hl
        have e1 := mv_eq hb hI hX (valid_id h u3) (j := 0) (by rw [hS0 s3]; omega)
        have e2 := mv_eq hb hI hX (valid_id h u4) (j := 0) (by rw [hS0 s4]; omega)
        simp only [J, s3, s4, Bool.false_eq_true, ite_false] at e1 e2
        have a1 : ∀ j < n, F.at_ n j l.l1 = F.emb n I (.c l.l1 j 0) := fun j hj =>
          at_eq hb hX (valid_id h u1) (by rw [hS1 s1]; exact hj) 0
        have a2 : ∀ j < n, F.at_ n j l.l2 = F.emb n I (.c l.l2 j 0) := fun j hj =>
          at_eq hb hX (valid_id h u2) (by rw [hS1 s2]; exact hj) 0
        unfold linkWires linkL
        rw [endX_eq hb s3, endX_eq hb s4]
        split_ifs with hn
        · simp only [List.map_cons, List.map_nil]
          rw [← e1, ← e2]
        · simp only [List.map_cons, List.map_append, List.map_nil, List.map_map]
          rw [a2 0 (by omega), a1 (n - 1) (by omega), ← e1, ← e2]
          congr 2
          refine List.map_congr_left fun j hj => ?_
          have hj := List.mem_range.1 hj
          simp only [Function.comp, a1 j (by omega), a2 (j + 1) (by omega)]
    · refine List.flatMap_congr fun q hq => ?_
      have hp : q.1 ∈ F.pairs := by
        have := List.mem_zipIdx hq
        rw [this.2.2]; exact List.getElem_mem _
      obtain ⟨u1, u2⟩ := pair_used hp
      obtain ⟨s1, s2, -, -⟩ := h.pair _ hp
      unfold pairWires pairL
      rw [List.map_flatMap]
      refine List.flatMap_congr fun r hr => ?_
      obtain ⟨h1, h2⟩ := (fmem_jk n).1 (show (r.1, r.2) ∈ jk n from hr)
      have e1 := at_eq (n := n) hb hX (valid_id h u1) (j := r.1) (by rw [hS1 s1]; omega)
        (r.2 - r.1 - 1)
      have e2 := at_eq (n := n) hb hX (valid_id h u2) (j := r.2) (by rw [hS1 s2]; omega) r.1
      simp only [List.map_cons, List.map_nil, e1, e2, emb]
  · have : (F.famExpand n).bnd = (F.X n).bnd.map (F.mv n) := by simp [famExpand, bnd]
    rw [this, hX, bnd_St, bndL, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    have hS := hb.bnd_in p hp
    unfold im
    rw [if_pos hS, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h1 := mv_eq hb hI hX (valid_id h (bnd_used hp)) (j := t)
      (by rw [hS1 hS]; exact List.mem_range.1 ht)
    simp only [J, hS, ite_true] at h1
    simp only [Function.comp, cpP, h1]

/-! ## Legs and ports -/

/-- A leg in use. -/
def Leg.Ok (F : FamDiagram) (n : ℕ) : Leg → Prop
  | .c p j i => p ∈ F.used ∧ j < F.cn n p.node ∧ i < F.cnt n j p
  | .f _ j k _ => j < k ∧ k < n

theorem posC_mono (c : Port → ℕ) (x : ℕ) (o : Bool) {a b : ℕ} (h : a < b) :
    posC c ⟨x, o, a⟩ + c ⟨x, o, a⟩ ≤ posC c ⟨x, o, b⟩ := by
  have : ∀ m, posC c ⟨x, o, a⟩ + c ⟨x, o, a⟩ ≤ posC c ⟨x, o, a + 1 + m⟩ := fun m => by
    induction m with
    | zero => simp [posC, List.range_succ]
    | succ m ih =>
      refine ih.trans ?_
      simp only [posC]
      rw [show a + 1 + (m + 1) = (a + 1 + m) + 1 from rfl, List.range_succ]
      simp
  have := this (b - a - 1)
  rwa [show a + 1 + (b - a - 1) = b by omega] at this

theorem emb_inj (h : FlatF F) (hI : IdOK I (inBoxes F.base.boxes) n F.base)
    (hK : ∀ x ∈ F.base.nodes.map (·.id), ∀ j < F.cn n x, ∀ a i k, F.J I x j < F.pid n a i k)
    {u v : Leg} (hu : Leg.Ok F n u) (hv : Leg.Ok F n v) (e : F.emb n I u = F.emb n I v) : u = v := by
  cases u with
  | c p j i =>
    obtain ⟨p1, p2, p3⟩ := hu
    cases v with
    | c q k m =>
      obtain ⟨q1, q2, q3⟩ := hv
      simp only [emb, Port.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      obtain ⟨h1, rfl⟩ := J_inj h.base hI (valid_id h p1) (valid_id h q1) p2 q2 e1
      obtain ⟨x, o, a⟩ := p
      obtain ⟨y, o', b⟩ := q
      simp only at h1 e2
      subst h1 e2
      rcases Nat.lt_trichotomy a b with hab | rfl | hab
      · have := posC_mono (F.cnt n j) x o hab; omega
      · have : i = m := by omega
        rw [this]
      · have := posC_mono (F.cnt n j) x o hab; omega
    | f a j' k out =>
      simp only [emb, Port.mk.injEq] at e
      have := hK _ (valid_id h p1) j p2 a j' k
      omega
  | f a j k out =>
    cases v with
    | c q j' m =>
      obtain ⟨q1, q2, q3⟩ := hv
      simp only [emb, Port.mk.injEq] at e
      have := hK _ (valid_id h q1) j' q2 a j k
      omega
    | f b j' k' out' =>
      simp only [emb, Port.mk.injEq, pid] at e
      have h1 : Nat.pair a (Nat.pair j k) = Nat.pair b (Nat.pair j' k') := by omega
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      rw [e.2.1]

end FamDiagram

end ArchytasZX
