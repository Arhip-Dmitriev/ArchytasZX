/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdMeaning
import ArchytasZX.StdExpand
import ArchytasZX.NodeBox
import ArchytasZX.PairNet

/-!
# Chain boxes as matrix powers

`body` is one copy of the box, from its input links to its output links; `frame` is the part
outside the box with the links' outside ends as further slots. `eval_expandChain`: the entry of
the chain at `k` copies is the trace of the frame's matrix times the `k`-th power of the body's.
`eval_index` sums a diagram over any indexing of its wires.
-/

namespace ArchytasZX

open Finset

theorem sum_paths {S : Type} [Fintype S] [DecidableEq S] (M : Matrix S S ℂ) (F : S → S → ℂ)
    (k : ℕ) : ∑ s : Fin (k + 1) → S, F (s 0) (s (Fin.last k)) *
      ∏ j : Fin k, M (s j.succ) (s j.castSucc) = ∑ a, ∑ b, F a b * (M ^ k) b a := by
  induction k generalizing F with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := ih fun b c => F a c * M b a
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (h.trans ?_)
    · rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
        ← Fin.succ_last, ← Fin.succ_castSucc]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

namespace Diagram

variable {X D : Diagram}

theorem mem_ends {p : Port} : p ∈ DBridge.ends X ↔ p ∈ X.bnd ∨ ∃ w ∈ X.wires, w.1 = p ∨ w.2 = p := by
  unfold DBridge.ends
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, eq_comm]

theorem length_ends (X : Diagram) :
    (DBridge.ends X).length = X.bnd.length + 2 * X.wires.length := by
  unfold DBridge.ends
  rw [List.length_append, List.length_flatMap]
  simp [Nat.mul_comm]

/-- Distinct ids, each leg on the boundary or a wire, and no more ends than legs. -/
theorem good_of_count (hid : (X.nodes.map (·.id)).Nodup) (hs : ∀ p ∈ X.legs, p ∈ DBridge.ends X)
    (hl : X.bnd.length + 2 * X.wires.length ≤ X.legs.length) : X.Good :=
  ⟨hid, ((List.subperm_of_subset (DBridge.legs_nodup X hid) hs).perm_of_length_le
    ((length_ends X).trans_le hl)).symm⟩

theorem Good.wires_nodup (h : X.Good) : X.wires.Nodup := by
  refine List.nodup_iff_injective_get.2 fun i j e => ?_
  have hi := DBridge.locate_wire X h.nodup i i.2 _ (.inl rfl)
  have hj := DBridge.locate_wire X h.nodup j j.2 _ (.inl rfl)
  simp only [List.get_eq_getElem] at e
  rw [e, hj] at hi
  exact Fin.ext (by simpa using hi.symm)

theorem node_same (n : DNode) {f g : Port → ℕ} (h : ∀ p ∈ n.legs, f p = g p) :
    n.node f = n.node g := by
  unfold DNode.node
  congr 1
  · exact List.map_congr_left fun k hk => h _ (List.mem_append_left _ (List.mem_map_of_mem hk))
  · exact List.map_congr_left fun k hk => h _ (List.mem_append_right _ (List.mem_map_of_mem hk))

/-- The product at port values `g` that read `σ` on the slots and `τ` on the wires. -/
theorem prod_eq_prodAt (hD : D.Good) (E : Env) (g : Port → ℕ) (σ τ : ℕ → ℕ)
    (hb : ∀ i (hi : i < D.bnd.length), g D.bnd[i] = σ i)
    (hw : ∀ j (hj : j < D.wires.length), g D.wires[j].1 = τ j ∧ g D.wires[j].2 = τ j) :
    (D.nodes.map fun n => val E id (n.node g)).prod = D.prodAt E σ τ := by
  unfold prodAt
  congr 1
  refine List.map_congr_left fun n hn => ?_
  rw [node_same n fun p hp => ?_]
  rcases mem_ends.1 (hD.2.mem_iff.2 (List.mem_flatMap.2 ⟨n, hn, hp⟩)) with h | ⟨w, hwm, hp⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    rw [hb i hi, value_bnd_at hD.nodup _ _ (List.getElem?_eq_getElem hi)]
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hwm
    rw [value_wire_at hD.nodup _ _ (List.getElem?_eq_getElem hj) hp]
    rcases hp with rfl | rfl
    exacts [(hw j hj).1, (hw j hj).2]

/-- The entry of `X` as a sum over an indexing `e` of its wires. -/
theorem eval_index (hX : X.Good) (E : Env) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → Port × Port) (hc : Fintype.card ι = X.wires.length)
    (hm : ∀ w, w ∈ X.wires ↔ ∃ i, e i = w) (b : ι → ℕ)
    (hb : ∀ i, E.dimv (X.portDim (e i).1) = b i) (σ : ℕ → ℕ) (F : ((i : ι) → Fin (b i)) → ℂ)
    (hF : ∀ x (g : Port → ℕ), (∀ i, g (e i).1 = x i ∧ g (e i).2 = x i) →
      (∀ j (hj : j < X.bnd.length), g X.bnd[j] = σ j) →
      (X.nodes.map fun n => val E id (n.node g)).prod = F x) :
    X.eval E σ = ∑ x : (i : ι) → Fin (b i), F x := by
  have hlt : ∀ i, X.wires.idxOf (e i) < X.wires.length := fun i =>
    List.idxOf_lt_length_iff.2 ((hm _).2 ⟨i, rfl⟩)
  have hget : ∀ i, X.wires[X.wires.idxOf (e i)]'(hlt i) = e i := fun i => List.getElem_idxOf (hlt i)
  have hsur : Function.Surjective fun i => (⟨X.wires.idxOf (e i), hlt i⟩ : Fin X.wires.length) := by
    intro j
    obtain ⟨i, hi⟩ := (hm X.wires[j]).1 (List.getElem_mem j.2)
    refine ⟨i, Fin.ext ?_⟩
    simp only [hi]
    exact hX.wires_nodup.idxOf_getElem j j.2
  have hbij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, by simpa using hc⟩
  refine sumOver_index _ _ _ List.nodup_range (fun i => X.wires.idxOf (e i))
    (fun i j h => hbij.1 (Fin.ext h)) (fun l => ?_) b (fun i => ?_) _ F fun x τ hx _ => ?_
  · rw [List.mem_range]
    constructor
    · intro hl
      obtain ⟨i, hi⟩ := hsur ⟨l, hl⟩
      exact ⟨i, congrArg Fin.val hi⟩
    · rintro ⟨i, rfl⟩
      exact hlt i
  · rw [← hb i]
    simp only [wireDim, List.getElem?_eq_getElem (hlt i), Option.map_some, Option.getD_some, hget]
  · refine hF x (X.value σ τ) (fun i => ?_) fun j hj =>
      value_bnd_at hX.nodup _ _ (List.getElem?_eq_getElem hj)
    have := List.getElem?_eq_getElem (hlt i)
    rw [hget i] at this
    exact ⟨(value_wire_at hX.nodup _ _ this (.inl rfl)).trans (hx i),
      (value_wire_at hX.nodup _ _ this (.inr rfl)).trans (hx i)⟩

theorem portDim_leg (hid : (X.nodes.map (·.id)).Nodup) {n : DNode} (hn : n ∈ X.nodes) (out : Bool)
    (i : ℕ) : X.portDim ⟨n.id, out, i⟩ = if out then n.outs.getD i 0 else n.ins.getD i 0 := by
  unfold portDim
  rw [show X.nodes.find? (fun m => decide (m.id = n.id)) = some n from find_of_mem _ hid hn]

/-! ## One copy and the outside -/

/-- The part of `D` inside the box: outputs the ports `l.1`, inputs the ports `l.2`. -/
def body (D : Diagram) (c : DChain) : Diagram :=
  { nodes := D.nodes.filter fun n => decide (n.id ∈ c.box.nodes)
    wires := (D.chainBase c).wires.filter fun w => decide (w.1.node ∈ c.box.nodes)
    outs := c.links.map (·.1)
    ins := c.links.map (·.2)
    boxes := [] }

/-- The port outside the box at the start of the link `l`. -/
def linkIn (D : Diagram) (l : Port × Port) : Port := (D.partner l.2).getD Port.dflt

/-- The port outside the box at the end of the link `l`. -/
def linkOut (D : Diagram) (l : Port × Port) : Port := (D.partner l.1).getD Port.dflt

/-- The part of `D` outside the box: `D`'s slots, then the starts, then the ends of the links. -/
def frame (D : Diagram) (c : DChain) : Diagram :=
  { nodes := D.nodes.filter fun n => !decide (n.id ∈ c.box.nodes)
    wires := (D.chainBase c).wires.filter fun w => !decide (w.1.node ∈ c.box.nodes)
    outs := D.outs
    ins := D.ins ++ (c.links.map D.linkIn ++ c.links.map D.linkOut)
    boxes := [] }

/-- `c`'s box is the only box and meets the rest of `D` by links only, every link has both ends
wired outside the box, all four ports of a link have one dimension. -/
def ChainFit (D : Diagram) (c : DChain) : Prop :=
  D.boxes = [c.box] ∧ c.box.ports = [] ∧ (∀ p ∈ D.bnd, p.node ∉ c.box.nodes) ∧
    (∀ w ∈ (D.chainBase c).wires, (w.1.node ∈ c.box.nodes ↔ w.2.node ∈ c.box.nodes)) ∧
    (D.body c).Good ∧ (D.frame c).Good ∧
    ∀ l ∈ c.links, (D.partner l.1).isSome ∧ (D.partner l.2).isSome ∧
      D.portDim l.1 = D.portDim l.2 ∧ D.portDim (D.linkIn l) = D.portDim l.2

instance (D : Diagram) (c : DChain) : Decidable (D.ChainFit c) := by
  unfold ChainFit; infer_instance

variable {c : DChain}

theorem ChainFit.closed (h : D.ChainFit c) : ClosedChain D c := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Piece `t` of the link `l` at `k` copies. -/
def linkAt (D : Diagram) (c : DChain) (k : ℕ) (l : Port × Port) (t : ℕ) : Port × Port :=
  (if t = 0 then D.linkIn l else D.cpPort c.box (t - 1) l.1,
    if t = k then D.linkOut l else D.cpPort c.box t l.2)

theorem linkWires_eq (h : D.ChainFit c) (k : ℕ) {l : Port × Port} (hl : l ∈ c.links) :
    D.linkWires c k l = (List.range (k + 1)).map (D.linkAt c k l) := by
  obtain ⟨h1, h2, -⟩ := h.2.2.2.2.2.2 l hl
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 h2
  unfold linkWires linkAt linkIn linkOut
  simp only [hP, hQ, Option.getD_some, h.closed.chainEnd]
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.range_succ, List.map_append]
    simp only [Nat.add_sub_cancel, ite_true, List.map_cons, List.map_nil, Function.comp_apply,
      Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [ite_eq_right (Nat.succ_ne_zero k).symm]
    simp only [List.cons_append]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false]
    rw [ite_eq_right (by omega)]

/-- A wire of the expansion: outside, inside a copy, or a piece of a link. -/
abbrev ChainWire (D : Diagram) (c : DChain) (k : ℕ) : Type :=
  (Fin (D.frame c).wires.length ⊕ (Σ _ : Fin k, Fin (D.body c).wires.length)) ⊕
    (Σ _ : Fin (k + 1), Fin c.links.length)

/-- The ends of a wire of the expansion. -/
def chainEnds (D : Diagram) (c : DChain) (k : ℕ) : D.ChainWire c k → Port × Port
  | .inl (.inl j) => (D.frame c).wires[j]
  | .inl (.inr ⟨j, w⟩) => (D.cpPort c.box j (D.body c).wires[w].1, D.cpPort c.box j (D.body c).wires[w].2)
  | .inr ⟨t, i⟩ => D.linkAt c k c.links[i] t

theorem mem_chainWires (h : D.ChainFit c) (k : ℕ) (w : Port × Port) :
    w ∈ (D.expandChain c k).wires ↔ ∃ i, D.chainEnds c k i = w := by
  rw [h.closed.wires_expand k, List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨v, hv, hw⟩ | ⟨l, hl, hw⟩)
    · unfold chainWire at hw
      split_ifs at hw with hb
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1
          (show v ∈ (D.body c).wires from List.mem_filter.2 ⟨hv, by simpa using hb⟩)
        exact ⟨.inl (.inr ⟨⟨j, List.mem_range.1 hj⟩, ⟨i, hi⟩⟩), by simp [chainEnds, e]⟩
      · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1
          (show v ∈ (D.frame c).wires from List.mem_filter.2 ⟨hv, by simpa using hb⟩)
        exact ⟨.inl (.inl ⟨i, hi⟩), by simpa [chainEnds, e] using (List.mem_singleton.1 hw).symm⟩
    · rw [linkWires_eq h k hl] at hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      exact ⟨.inr ⟨⟨t, List.mem_range.1 ht⟩, ⟨i, hi⟩⟩, rfl⟩
  · rintro ⟨(j | ⟨j, i⟩) | ⟨t, i⟩, rfl⟩
    · obtain ⟨hv, hb⟩ := List.mem_filter.1 (List.getElem_mem j.2 : (D.frame c).wires[j] ∈ _)
      refine .inl ⟨_, hv, ?_⟩
      unfold chainWire
      rw [ite_eq_right (by simpa using hb)]
      exact List.mem_singleton.2 rfl
    · obtain ⟨hv, hb⟩ := List.mem_filter.1 (List.getElem_mem i.2 : (D.body c).wires[i] ∈ _)
      refine .inl ⟨_, hv, ?_⟩
      unfold chainWire
      rw [ite_eq_left (by simpa using hb)]
      exact List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩
    · refine .inr ⟨_, List.getElem_mem i.2, ?_⟩
      rw [linkWires_eq h k (List.getElem_mem i.2)]
      exact List.mem_map.2 ⟨t, List.mem_range.2 t.2, rfl⟩

/-- The nodes outside once, then the nodes of the box copy by copy. -/
theorem chainNodes_perm (h : ClosedChain D c) (k : ℕ) : (D.expandChain c k).nodes.Perm
    ((D.frame c).nodes ++ (List.range k).flatMap fun j => (D.body c).nodes.map (D.cpNodeAt c j)) := by
  rw [h.nodes_expand k]
  refine List.Perm.trans ?_ (List.Perm.append_left _ (flatMap_swap (D.body c).nodes (List.range k)
    fun n j => D.cpNodeAt c j n))
  show List.Perm _ (D.nodes.filter _ ++ (D.nodes.filter _).flatMap _)
  induction D.nodes with
  | nil => simp
  | cons n l ih =>
    by_cases hn : n.id ∈ c.box.nodes
    · simp only [List.flatMap_cons, hn, ite_true, decide_true, Bool.not_true, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.filter_cons_of_pos]
      refine (ih.append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · simp only [List.flatMap_cons, hn, ite_false, decide_false, Bool.not_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.filter_cons_of_pos, List.cons_append,
        List.nil_append]
      exact ih.cons n

theorem chainWires_length (h : D.ChainFit c) (k : ℕ) : (D.expandChain c k).wires.length =
    (D.frame c).wires.length + k * (D.body c).wires.length + (k + 1) * c.links.length := by
  rw [h.closed.wires_expand k, List.length_append]
  congr 1
  · show _ = ((D.chainBase c).wires.filter _).length + k * ((D.chainBase c).wires.filter _).length
    induction (D.chainBase c).wires with
    | nil => simp
    | cons w l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      by_cases hw : w.1.node ∈ c.box.nodes
      · simp [chainWire, hw, Nat.mul_add]; omega
      · simp [chainWire, hw]; omega
  · rw [List.length_flatMap, List.map_congr_left (g := fun _ => k + 1) fun l hl => by
      rw [linkWires_eq h k hl]; simp]
    simp [Nat.mul_comm]

theorem ids_chain (h : D.ChainFit c) (k : ℕ) : ((D.expandChain c k).nodes.map (·.id)).Nodup := by
  rw [((chainNodes_perm h.closed k).map _).nodup_iff, List.map_append, List.nodup_append]
  refine ⟨h.2.2.2.2.2.1.1, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    have hb : ∀ n ∈ (D.body c).nodes, n.id ∈ c.box.nodes := fun n hn => by
      simpa using (List.mem_filter.1 hn).2
    refine ⟨fun j _ => ?_, List.nodup_range.imp fun {i j} hij => ?_⟩
    · rw [List.map_map]
      have := h.2.2.2.2.1.1
      rw [List.nodup_map_iff_inj_on (List.Nodup.of_map _ this)]
      intro x hx y hy e
      exact List.inj_on_of_nodup_map this hx hy (cpId_inj D c.box (hb x hx) (hb y hy) e).2
    · intro a ha hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hb'
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact hij (cpId_inj D c.box (hb x' hx') (hb y' hy') e.symm).1
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    obtain ⟨j, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
    have h1 : x.id < D.fresh := lt_fresh D (List.mem_map_of_mem (List.mem_filter.1 hx).1)
    have h2 := fresh_le_cpId D c.box j y.id
    exact absurd e (by show x.id ≠ D.cpId c.box j y.id; omega)

theorem frame_bnd : (D.frame c).bnd = D.bnd ++ (c.links.map D.linkIn ++ c.links.map D.linkOut) := by
  simp [bnd, frame]

theorem body_bnd : (D.body c).bnd = c.links.map (·.1) ++ c.links.map (·.2) := rfl

theorem legs_length_append {l₁ l₂ : List DNode} : ((l₁ ++ l₂).flatMap DNode.legs).length =
    (l₁.flatMap DNode.legs).length + (l₂.flatMap DNode.legs).length := by simp

theorem good_chain (h : D.ChainFit c) (k : ℕ) : (D.expandChain c k).Good := by
  have hB := h.2.2.2.2.1
  have hF := h.2.2.2.2.2.1
  have hbn := h.closed.bnd_expand k
  refine good_of_count (ids_chain h k) (fun p hp => ?_) ?_
  · obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
    rw [mem_ends, hbn]
    rcases List.mem_append.1 ((chainNodes_perm h.closed k).mem_iff.1 hn) with hn | hn
    · have := mem_ends.1 (hF.2.mem_iff.2 (List.mem_flatMap.2 ⟨n, hn, hp⟩))
      rw [frame_bnd, List.mem_append, List.mem_append] at this
      rcases this with (h1 | h1 | h1) | ⟨w, hw, h1⟩
      · exact .inl h1
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        exact .inr ⟨_, (mem_chainWires h k _).2 ⟨.inr ⟨0, ⟨i, hi⟩⟩, rfl⟩, .inl (by simp [chainEnds, linkAt])⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        exact .inr ⟨_, (mem_chainWires h k _).2 ⟨.inr ⟨Fin.last k, ⟨i, hi⟩⟩, rfl⟩,
          .inr (by simp [chainEnds, linkAt])⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
        exact .inr ⟨_, (mem_chainWires h k _).2 ⟨.inl (.inl ⟨j, hj⟩), rfl⟩, h1⟩
    · obtain ⟨j, hj, hn⟩ := List.mem_flatMap.1 hn
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
      have hj := List.mem_range.1 hj
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ m.legs, D.cpPort c.box j q = p := by
        rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        exacts [⟨⟨m.id, true, i⟩, List.mem_append_left _ (List.mem_map_of_mem hi), rfl⟩,
          ⟨⟨m.id, false, i⟩, List.mem_append_right _ (List.mem_map_of_mem hi), rfl⟩]
      right
      rcases mem_ends.1 (hB.2.mem_iff.2 (List.mem_flatMap.2 ⟨m, hm, hq⟩)) with h1 | ⟨w, hw, h1⟩
      · rcases List.mem_append.1 h1 with h1 | h1 <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1 <;>
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        · exact ⟨_, (mem_chainWires h k _).2 ⟨.inr ⟨⟨j + 1, by omega⟩, ⟨i, hi⟩⟩, rfl⟩,
            .inl (by simp [chainEnds, linkAt])⟩
        · exact ⟨_, (mem_chainWires h k _).2 ⟨.inr ⟨⟨j, by omega⟩, ⟨i, hi⟩⟩, rfl⟩,
            .inr (by simp [chainEnds, linkAt, hj.ne])⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        refine ⟨_, (mem_chainWires h k _).2 ⟨.inl (.inr ⟨⟨j, hj⟩, ⟨i, hi⟩⟩), rfl⟩, ?_⟩
        rcases h1 with rfl | rfl
        exacts [.inl rfl, .inr rfl]
  · have e : (D.expandChain c k).legs.length =
        (D.frame c).legs.length + k * (D.body c).legs.length := by
      unfold legs
      rw [((chainNodes_perm h.closed k).flatMap_right _).length_eq, legs_length_append]
      congr 1
      clear hbn
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, legs_length_append, ih, Nat.succ_mul]
        congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map,
          List.length_flatMap]
        congr 1
        exact List.map_congr_left fun n _ => by simp [DNode.legs, cpNodeAt]
    rw [e, ← hF.2.length_eq, ← hB.2.length_eq, length_ends, length_ends, frame_bnd, body_bnd, hbn,
      chainWires_length h k]
    simp only [List.length_append, List.length_map]
    apply le_of_eq
    ring

end Diagram

end ArchytasZX
