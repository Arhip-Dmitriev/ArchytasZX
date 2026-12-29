/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.TreeW

/-!
# Diagrams with one cell per node of a tree

`treeD K R b M` puts the state `R` on edge `0` of the heap-ordered tree with `M` nodes and `b` children
a node, and a copy of `K` (outputs the `b` child edges, input the edge above) on every node; the free
edges are the outputs. `treeD_good`: every leg is at one place. `eval_treeD`: its entry is the sum over
the edges above the nodes of the product of the entries of the copies. `tree_dequal`: when a copy is a
weighted W node and the weight is constant on the state, the full tree of depth `n` is one W node with
`b ^ n` outputs, with the scalars of both sides.
-/

namespace ArchytasZX

open Finset

namespace Diagram

/-- Nodes numbered by place, every leg at one slot or wire end and nothing else there, wire ends of one
dimension index, one-input generators with one input. -/
structure Fit (D : Diagram) : Prop where
  ids : D.nodes.map DNode.id = List.range D.nodes.length
  once : D.endsL.Nodup
  used : ∀ x ∈ D.nodes, (∀ k < x.outs.length, (⟨x.id, true, k⟩ : Port) ∈ D.endsL) ∧
    ∀ k < x.ins.length, (⟨x.id, false, k⟩ : Port) ∈ D.endsL
  real : ∀ p ∈ D.endsL, ∃ x ∈ D.nodes, x.id = p.node ∧
    p.pos < (if p.out then x.outs else x.ins).length
  dims : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2
  fits : ∀ x ∈ D.nodes, x.kind.fits x.outs.length x.ins.length

variable {D : Diagram}

theorem Fit.id_at (h : D.Fit) {t : ℕ} {x : DNode} (hx : D.nodes[t]? = some x) : x.id = t := by
  have h1 : (D.nodes.map DNode.id)[t]? = some x.id := by rw [List.getElem?_map, hx]; rfl
  rw [h.ids] at h1
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
  rw [List.getElem_range] at h3
  exact h3.symm

theorem Fit.at_id (h : D.Fit) {x : DNode} (hx : x ∈ D.nodes) : D.nodes[x.id]? = some x := by
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hx
  rw [h.id_at ht]
  exact ht

theorem Fit.node_lt (h : D.Fit) {p : Port} (hp : p ∈ D.endsL) : p.node < D.nodes.length := by
  obtain ⟨x, hx, e, _⟩ := h.real p hp
  rw [← e]
  exact (List.getElem?_eq_some_iff.1 (h.at_id hx)).1

theorem Fit.portDim_at (h : D.Fit) {t : ℕ} {x : DNode} (hx : D.nodes[t]? = some x) (o : Bool) (k : ℕ) :
    D.portDim ⟨t, o, k⟩ = (if o then x.outs else x.ins).getD k 0 := by
  have hf : D.nodes.find? (fun n => n.id = t) = some x := by
    rcases hy : D.nodes.find? (fun n => n.id = t) with _ | y
    · have := List.find?_eq_none.1 hy x (List.mem_of_getElem? hx)
      simp [h.id_at hx] at this
    · have h1 := List.mem_of_find?_eq_some hy
      have h2 : y.id = t := by simpa using List.find?_some hy
      have h3 := h.at_id h1
      rw [h2, hx] at h3
      exact hy.trans (congrArg some (Option.some.inj h3).symm)
  unfold portDim
  simp only [hf]
  cases o <;> rfl

theorem locate_slot (h : D.endsL.Nodup) {i : ℕ} (hi : i < D.bnd.length) :
    D.locate D.bnd[i] = some (.inl i) := by
  have h1 : D.bnd.Nodup := (List.nodup_append.1 h).1
  have : D.bnd.idxOf? D.bnd[i] = some i := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨hi, rfl, fun j hj e => absurd ((List.Nodup.getElem_inj_iff h1).1 e) (by omega)⟩
  simp [locate, this]

theorem locate_link (h : D.endsL.Nodup) {j : ℕ} (hj : j < D.wires.length) {p : Port}
    (hp : D.wires[j].1 = p ∨ D.wires[j].2 = p) : D.locate p = some (.inr j) := by
  have h2 := (List.nodup_append.1 h).2.1
  have hm : p ∈ D.wires.flatMap fun w => [w.1, w.2] :=
    List.mem_flatMap.2 ⟨_, List.getElem_mem hj, by rcases hp with e | e <;> simp [e]⟩
  have hb : p ∉ D.bnd := fun h' => (List.nodup_append.1 h).2.2 _ h' _ hm rfl
  have h3 : D.bnd.idxOf? p = none := List.idxOf?_eq_none_iff.2 hb
  have h4 : D.wires.findIdx? (fun w => decide (w.1 = p ∨ w.2 = p)) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, decide_eq_true hp, fun i hi => ?_⟩
    simp only [decide_eq_true_eq]
    intro hc
    have := flatMap_get D.wires h2 (by omega) hj hc hp
    omega
  unfold locate
  rw [h3, h4]
  rfl

theorem wire_ne (h : D.endsL.Nodup) {j : ℕ} (hj : j < D.wires.length) :
    D.wires[j].1 ≠ D.wires[j].2 := by
  have h2 := List.nodup_flatMap.1 (List.nodup_append.1 h).2.1
  have := h2.1 _ (List.getElem_mem hj)
  simpa using this

theorem ends_iff {p : Port} : p ∈ D.endsL ↔ (∃ i, ∃ hi : i < D.bnd.length, D.bnd[i] = p) ∨
    ∃ j, ∃ hj : j < D.wires.length, D.wires[j].1 = p ∨ D.wires[j].2 = p := by
  unfold endsL
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr List.mem_iff_getElem ⟨?_, ?_⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨j, hj, h.imp Eq.symm Eq.symm⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, List.getElem_mem hj, by rcases h with e | e <;> simp [e]⟩

/-- The values of the wires. -/
def wvals (D : Diagram) (E : Env) : Finset (Fin D.wires.length → ℕ) :=
  Fintype.piFinset fun j => range (E.dimv (D.wireDim j))

theorem lowVals_lt {m : ℕ} (a : Fin m → ℕ) (x : ℕ → ℕ) {j : ℕ} (h : j < m) : lowVals a x j = a ⟨j, h⟩ :=
  dif_pos h

theorem lowVals_ge {m : ℕ} (a : Fin m → ℕ) (x : ℕ → ℕ) {j : ℕ} (h : m ≤ j) : lowVals a x j = x j :=
  dif_neg (by omega)

/-- The entry as a sum over the values of the wires. -/
theorem eval_wvals (E : Env) (σ : ℕ → ℕ) : D.eval E σ = ∑ p ∈ D.wvals E,
    (D.nodes.map fun n => val E id (n.node (D.value σ (lowVals p 0)))).prod := by
  unfold eval
  refine sumOver_param _ (List.range D.wires.length) List.nodup_range _ _ (D.wvals E)
    (fun p => lowVals p 0) ?_ ?_ ?_ ?_
  · intro p _ j hj
    rw [lowVals_ge _ _ (by simpa using hj)]
    rfl
  · intro p hp j hj
    have hj := List.mem_range.1 hj
    rw [lowVals_lt _ _ hj]
    exact mem_range.1 (Fintype.mem_piFinset.1 hp ⟨j, hj⟩)
  · intro τ _ h _
    refine ⟨fun j => τ j, Fintype.mem_piFinset.2 fun j => mem_range.2 (h j (List.mem_range.2 j.2)),
      fun j hj => ?_⟩
    rw [lowVals_lt _ _ (List.mem_range.1 hj)]
  · intro a _ b _ h
    funext j
    have := h j (List.mem_range.2 j.2)
    rwa [lowVals_lt _ _ j.2, lowVals_lt _ _ j.2] at this

end Diagram

open Diagram

/-- The leg of copy `c` of the cell at the port `p`. -/
def kLeg (c : ℕ) (p : Port) : IEnd := ⟨p.node, [c], p.out, p.pos⟩

/-- The leg of the state at the port `p`, after `k` templates. -/
def rLeg (k : ℕ) (p : Port) : IEnd := ⟨k + p.node, [], p.out, p.pos⟩

/-- The upper end of edge `j`. -/
def edgeLeg (K R : Diagram) (b j : ℕ) : IEnd :=
  if j = 0 then rLeg K.nodes.length (R.outs.getD 0 Port.dflt)
  else kLeg ((j - 1) / b) (K.outs.getD ((j - 1) % b) Port.dflt)

/-- The input of copy `c`. -/
def inLeg (K : Diagram) (c : ℕ) : IEnd := kLeg c (K.ins.getD 0 Port.dflt)

/-- The state `R` on a tree of `M` copies of `K`. -/
def treeD (K R : Diagram) (b M : ℕ) : IDiagram where
  nodes := (K.nodes.map fun x => ⟨"cell", fun _ => IDiagram.upto M, x.kind, fun _ _ => x.dim,
      fun _ _ => x.ph, fun _ _ => x.outs, fun _ _ => x.ins⟩) ++
    R.nodes.map fun x => ⟨"state", fun _ => IDiagram.one, x.kind, fun _ _ => x.dim, fun _ _ => x.ph,
      fun _ _ => x.outs, fun _ _ => x.ins⟩
  wires := (K.wires.map fun w => ⟨"cell", fun _ => IDiagram.upto M, fun _ s => kLeg (s.getD 0 0) w.1,
      fun _ s => kLeg (s.getD 0 0) w.2⟩) ++
    ((R.wires.map fun w => ⟨"state", fun _ => IDiagram.one, fun _ _ => rLeg K.nodes.length w.1,
      fun _ _ => rLeg K.nodes.length w.2⟩) ++
    [⟨"edge", fun _ => IDiagram.upto M, fun _ s => edgeLeg K R b (s.getD 0 0),
      fun _ s => inLeg K (s.getD 0 0)⟩])
  outs := [⟨"free", fun _ => IDiagram.upto (b * M + 1 - M), fun _ s => edgeLeg K R b (M + s.getD 0 0)⟩]
  ins := []

/-- A cell with `b` outputs and one input and a state with one output, all of dimension index `δ`. -/
structure TreeFit (K R : Diagram) (b δ : ℕ) : Prop where
  cell : K.Fit
  state : R.Fit
  pos : 0 < b
  kouts : K.outs.length = b
  kins : K.ins.length = 1
  routs : R.outs.length = 1
  rins : R.ins = []
  kdim : ∀ p ∈ K.bnd, K.portDim p = δ
  rdim : ∀ p ∈ R.bnd, R.portDim p = δ

namespace TreeFit

variable {K R : Diagram} {b δ M n : ℕ} (h : TreeFit K R b δ)

include h

theorem kbnd : K.bnd.length = b + 1 := by
  rw [Diagram.bnd, List.length_append, h.kouts, h.kins]

theorem rbnd : R.bnd.length = 1 := by
  rw [Diagram.bnd, List.length_append, h.routs, h.rins]; rfl

theorem out_at {i : ℕ} (hi : i < b) : K.outs.getD i Port.dflt = K.bnd[i]'(by rw [h.kbnd]; omega) := by
  have : i < K.outs.length := by rw [h.kouts]; exact hi
  simp [Diagram.bnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
    List.getElem_append_left this]

theorem in_at : K.ins.getD 0 Port.dflt = K.bnd[b]'(by rw [h.kbnd]; omega) := by
  have h1 : 0 < K.ins.length := by rw [h.kins]; omega
  have : K.bnd[b]? = K.ins[0]? := by
    rw [Diagram.bnd, List.getElem?_append_right (by rw [h.kouts]), h.kouts, Nat.sub_self]
  rw [List.getD_eq_getElem?_getD, ← this, List.getElem?_eq_getElem]
  rfl

theorem root_at : R.outs.getD 0 Port.dflt = R.bnd[0]'(by rw [h.rbnd]; omega) := by
  have : 0 < R.outs.length := by rw [h.routs]; omega
  simp [Diagram.bnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
    List.getElem_append_left this]

theorem edge_kid (t : ℕ) {k : ℕ} (hk : k < b) :
    edgeLeg K R b (b * t + 1 + k) = kLeg t (K.outs.getD k Port.dflt) := by
  unfold edgeLeg
  rw [if_neg (by omega), show b * t + 1 + k - 1 = b * t + k by omega, Nat.mul_add_div h.pos,
    Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem edge_cases (j : ℕ) : j = 0 ∨ ∃ t, ∃ k < b, j = b * t + 1 + k := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · exact Or.inl h0
  · refine Or.inr ⟨(j - 1) / b, (j - 1) % b, Nat.mod_lt _ h.pos, ?_⟩
    have := Nat.div_add_mod (j - 1) b
    omega

theorem kid_node {t j k : ℕ} (e : j = b * t + 1 + k) (hj : j ≤ b * M) : t < M := by
  by_contra hc
  have : b * M ≤ b * t := Nat.mul_le_mul_left b (by omega)
  omega

/-! ### Legs -/

theorem node_k {t : ℕ} (ht : t < K.nodes.length) : (treeD K R b M).nodes[t]? =
    some ⟨"cell", fun _ => IDiagram.upto M, K.nodes[t].kind, fun _ _ => K.nodes[t].dim,
      fun _ _ => K.nodes[t].ph, fun _ _ => K.nodes[t].outs, fun _ _ => K.nodes[t].ins⟩ := by
  unfold treeD
  rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map, List.getElem?_eq_getElem ht]
  rfl

theorem node_r {t : ℕ} (ht : t < R.nodes.length) :
    (treeD K R b M).nodes[K.nodes.length + t]? =
      some ⟨"state", fun _ => IDiagram.one, R.nodes[t].kind, fun _ _ => R.nodes[t].dim,
        fun _ _ => R.nodes[t].ph, fun _ _ => R.nodes[t].outs, fun _ _ => R.nodes[t].ins⟩ := by
  unfold treeD
  rw [List.getElem?_append_right (by simp), List.getElem?_map]
  simp [List.getElem?_eq_getElem ht]

theorem leg_k {c : ℕ} {p : Port} (hp : p ∈ K.endsL) (hc : c < M) :
    (treeD K R b M).Leg n (kLeg c p) := by
  obtain ⟨x, hx, e, hk⟩ := h.cell.real p hp
  have h1 := h.cell.at_id hx
  rw [e] at h1
  obtain ⟨ht, hv⟩ := List.getElem?_eq_some_iff.1 h1
  refine ⟨_, h.node_k ht, IDiagram.mem_upto.2 ⟨c, hc, rfl⟩, ?_⟩
  subst hv
  exact hk

theorem leg_r {p : Port} (hp : p ∈ R.endsL) :
    (treeD K R b M).Leg n (rLeg K.nodes.length p) := by
  obtain ⟨x, hx, e, hk⟩ := h.state.real p hp
  have h1 := h.state.at_id hx
  rw [e] at h1
  obtain ⟨ht, hv⟩ := List.getElem?_eq_some_iff.1 h1
  refine ⟨_, h.node_r ht, IDiagram.mem_one.2 rfl, ?_⟩
  subst hv
  exact hk

theorem leg_cases {e : IEnd} (he : (treeD K R b M).Leg n e) :
    (∃ c < M, ∃ p ∈ K.endsL, e = kLeg c p) ∨ ∃ p ∈ R.endsL, e = rLeg K.nodes.length p := by
  obtain ⟨t, w, o, k⟩ := e
  obtain ⟨x, hx, hw, hk⟩ := he
  simp only at hx hw hk
  have hl : (treeD K R b M).nodes.length = K.nodes.length + R.nodes.length := by simp [treeD]
  have ht := (List.getElem?_eq_some_iff.1 hx).1
  rw [hl] at ht
  by_cases hc : t < K.nodes.length
  · rw [h.node_k hc] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨c, hcM, rfl⟩ := IDiagram.mem_upto.1 hw
    refine Or.inl ⟨c, hcM, ⟨t, o, k⟩, ?_, rfl⟩
    have hu := h.cell.used _ (List.getElem_mem hc)
    rw [h.cell.id_at (List.getElem?_eq_getElem hc)] at hu
    cases o
    · exact hu.2 k hk
    · exact hu.1 k hk
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
    have hs : s < R.nodes.length := by omega
    rw [h.node_r hs] at hx
    obtain rfl := Option.some.inj hx
    obtain rfl := IDiagram.mem_one.1 hw
    refine Or.inr ⟨⟨s, o, k⟩, ?_, rfl⟩
    have hu := h.state.used _ (List.getElem_mem hs)
    rw [h.state.id_at (List.getElem?_eq_getElem hs)] at hu
    cases o
    · exact hu.2 k hk
    · exact hu.1 k hk

theorem dim_k {c : ℕ} {p : Port} (hp : p ∈ K.endsL) :
    (treeD K R b M).legDim n (kLeg c p) = K.portDim p := by
  have ht := h.cell.node_lt hp
  unfold IDiagram.legDim
  have e : (kLeg c p).node = p.node := rfl
  rw [e, h.node_k ht]
  exact (h.cell.portDim_at (List.getElem?_eq_getElem ht) p.out p.pos).symm

theorem dim_r {p : Port} (hp : p ∈ R.endsL) :
    (treeD K R b M).legDim n (rLeg K.nodes.length p) = R.portDim p := by
  have ht := h.state.node_lt hp
  unfold IDiagram.legDim
  have e : (rLeg K.nodes.length p).node = K.nodes.length + p.node := rfl
  rw [e, h.node_r ht]
  exact (h.state.portDim_at (List.getElem?_eq_getElem ht) p.out p.pos).symm

theorem out_mem {i : ℕ} (hi : i < b) : K.outs.getD i Port.dflt ∈ K.endsL := by
  rw [h.out_at hi]
  exact List.mem_append_left _ (List.getElem_mem _)

theorem in_mem : K.ins.getD 0 Port.dflt ∈ K.endsL := by
  rw [h.in_at]
  exact List.mem_append_left _ (List.getElem_mem _)

theorem root_mem : R.outs.getD 0 Port.dflt ∈ R.endsL := by
  rw [h.root_at]
  exact List.mem_append_left _ (List.getElem_mem _)

theorem leg_edge {j : ℕ} (hj : j ≤ b * M) : (treeD K R b M).Leg n (edgeLeg K R b j) := by
  rcases h.edge_cases j with rfl | ⟨t, k, hk, e⟩
  · exact h.leg_r h.root_mem
  · have ht := h.kid_node e hj
    subst e
    rw [h.edge_kid t hk]
    exact h.leg_k (h.out_mem hk) ht

theorem dim_edge (j : ℕ) : (treeD K R b M).legDim n (edgeLeg K R b j) = δ := by
  rcases h.edge_cases j with rfl | ⟨t, k, hk, rfl⟩
  · rw [edgeLeg, if_pos rfl, h.dim_r h.root_mem, h.root_at]
    exact h.rdim _ (List.getElem_mem _)
  · rw [h.edge_kid t hk, h.dim_k (h.out_mem hk), h.out_at hk]
    exact h.kdim _ (List.getElem_mem _)

theorem dim_in (c : ℕ) : (treeD K R b M).legDim n (inLeg K c) = δ := by
  rw [inLeg, h.dim_k h.in_mem, h.in_at]
  exact h.kdim _ (List.getElem_mem _)

/-! ### Places -/

omit h in
/-- The place of the upper end of edge `j`. -/
def edgeAt (K R : Diagram) (M j : ℕ) : IDiagram.Place :=
  if j < M then .fst (K.wires.length + R.wires.length) [j] else .out 0 [j - M]

omit h in
/-- The place of a leg. -/
def legAt (K R : Diagram) (b M : ℕ) (e : IEnd) : IDiagram.Place :=
  if e.node < K.nodes.length then
    match K.locate ⟨e.node, e.out, e.pos⟩ with
    | some (.inl i) => if i < b then edgeAt K R M (b * e.copy.getD 0 0 + 1 + i)
        else .snd (K.wires.length + R.wires.length) [e.copy.getD 0 0]
    | some (.inr j) => if (K.wires.getD j (Port.dflt, Port.dflt)).1 = ⟨e.node, e.out, e.pos⟩
        then .fst j [e.copy.getD 0 0] else .snd j [e.copy.getD 0 0]
    | none => .out 0 []
  else
    match R.locate ⟨e.node - K.nodes.length, e.out, e.pos⟩ with
    | some (.inr j) => if (R.wires.getD j (Port.dflt, Port.dflt)).1 =
          ⟨e.node - K.nodes.length, e.out, e.pos⟩
        then .fst (K.wires.length + j) [] else .snd (K.wires.length + j) []
    | _ => edgeAt K R M 0

theorem legAt_k {c : ℕ} {p : Port} (hp : p ∈ K.endsL) : legAt K R b M (kLeg c p) =
    match K.locate p with
    | some (.inl i) => if i < b then edgeAt K R M (b * c + 1 + i)
        else .snd (K.wires.length + R.wires.length) [c]
    | some (.inr j) => if (K.wires.getD j (Port.dflt, Port.dflt)).1 = p then .fst j [c] else .snd j [c]
    | none => .out 0 [] := by
  have ht : (kLeg c p).node < K.nodes.length := h.cell.node_lt hp
  unfold legAt
  rw [if_pos ht]
  rfl

theorem legAt_r {p : Port} : legAt K R b M (rLeg K.nodes.length p) =
    match R.locate p with
    | some (.inr j) => if (R.wires.getD j (Port.dflt, Port.dflt)).1 = p
        then .fst (K.wires.length + j) [] else .snd (K.wires.length + j) []
    | _ => edgeAt K R M 0 := by
  have ht : ¬(rLeg K.nodes.length p).node < K.nodes.length := by simp [rLeg]
  have e : (⟨(rLeg K.nodes.length p).node - K.nodes.length, (rLeg K.nodes.length p).out,
      (rLeg K.nodes.length p).pos⟩ : Port) = p := by simp [rLeg]
  unfold legAt
  rw [if_neg ht, e]

theorem legAt_edge (j : ℕ) : legAt K R b M (edgeLeg K R b j) = edgeAt K R M j := by
  rcases h.edge_cases j with rfl | ⟨t, k, hk, rfl⟩
  · rw [edgeLeg, if_pos rfl, h.legAt_r, h.root_at, locate_slot h.state.once]
  · rw [h.edge_kid t hk, h.legAt_k (h.out_mem hk), h.out_at hk, locate_slot h.cell.once]
    simp only [if_pos hk]

theorem legAt_in (c : ℕ) :
    legAt K R b M (inLeg K c) = .snd (K.wires.length + R.wires.length) [c] := by
  rw [inLeg, h.legAt_k h.in_mem, h.in_at, locate_slot h.cell.once]
  simp

theorem wire_k {j : ℕ} (hj : j < K.wires.length) : (treeD K R b M).wires[j]? =
    some ⟨"cell", fun _ => IDiagram.upto M, fun _ s => kLeg (s.getD 0 0) K.wires[j].1,
      fun _ s => kLeg (s.getD 0 0) K.wires[j].2⟩ := by
  unfold treeD
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem wire_r {j : ℕ} (hj : j < R.wires.length) : (treeD K R b M).wires[K.wires.length + j]? =
    some ⟨"state", fun _ => IDiagram.one, fun _ _ => rLeg K.nodes.length R.wires[j].1,
      fun _ _ => rLeg K.nodes.length R.wires[j].2⟩ := by
  unfold treeD
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem wire_e : (treeD K R b M).wires[K.wires.length + R.wires.length]? =
    some ⟨"edge", fun _ => IDiagram.upto M, fun _ s => edgeLeg K R b (s.getD 0 0),
      fun _ s => inLeg K (s.getD 0 0)⟩ := by
  unfold treeD
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  rfl

theorem wire_cases {j : ℕ} {w : IWire} (hw : (treeD K R b M).wires[j]? = some w) :
    j < K.wires.length ∨ (∃ i < R.wires.length, j = K.wires.length + i) ∨
      j = K.wires.length + R.wires.length := by
  have hl : (treeD K R b M).wires.length = K.wires.length + (R.wires.length + 1) := by simp [treeD]
  have hj := (List.getElem?_eq_some_iff.1 hw).1
  rw [hl] at hj
  by_cases h1 : j < K.wires.length
  · exact Or.inl h1
  · by_cases h2 : j < K.wires.length + R.wires.length
    · exact Or.inr (Or.inl ⟨j - K.wires.length, by omega, by omega⟩)
    · exact Or.inr (Or.inr (by omega))

theorem kw_mem {j : ℕ} (hj : j < K.wires.length) :
    K.wires[j].1 ∈ K.endsL ∧ K.wires[j].2 ∈ K.endsL :=
  ⟨ends_iff.2 (Or.inr ⟨j, hj, Or.inl rfl⟩), ends_iff.2 (Or.inr ⟨j, hj, Or.inr rfl⟩)⟩

theorem rw_mem {j : ℕ} (hj : j < R.wires.length) :
    R.wires[j].1 ∈ R.endsL ∧ R.wires[j].2 ∈ R.endsL :=
  ⟨ends_iff.2 (Or.inr ⟨j, hj, Or.inl rfl⟩), ends_iff.2 (Or.inr ⟨j, hj, Or.inr rfl⟩)⟩

theorem good : (treeD K R b M).Good n := by
  have hb := h.pos
  have hbM : M ≤ b * M := Nat.le_mul_of_pos_left M hb
  refine IDiagram.Good.of_places (legAt K R b M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [treeD, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
    · exact IDiagram.nodup_upto M
    · exact IDiagram.nodup_one
  · intro x hx
    simp only [treeD, List.mem_singleton] at hx
    subst hx
    exact IDiagram.nodup_upto _
  · intro x hx
    simp [treeD] at hx
  · intro x hx
    simp only [treeD, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ | rfl
    · exact IDiagram.nodup_upto M
    · exact IDiagram.nodup_one
    · exact IDiagram.nodup_upto M
  · intro q hq s hs
    have hq : q = (⟨"free", fun _ => IDiagram.upto (b * M + 1 - M),
        fun _ s => edgeLeg K R b (M + s.getD 0 0)⟩, 0) := by simpa [treeD] using hq
    subst hq
    obtain ⟨j, hj, rfl⟩ := IDiagram.mem_upto.1 hs
    refine ⟨h.leg_edge (by simp only [List.getD_cons_zero]; omega), ?_⟩
    simp only [List.getD_cons_zero]
    rw [h.legAt_edge, edgeAt, if_neg (by omega), Nat.add_sub_cancel_left]
  · intro q hq
    simp [treeD] at hq
  · intro q hq s hs
    obtain ⟨w, j⟩ := q
    have hq := List.mem_zipIdx_iff_getElem?.1 hq
    simp only at hq hs ⊢
    rcases h.wire_cases hq with hj | ⟨i, hi, rfl⟩ | rfl
    · rw [h.wire_k hj] at hq
      obtain rfl := Option.some.inj hq
      obtain ⟨c, hc, rfl⟩ := IDiagram.mem_upto.1 hs
      have hm := h.kw_mem hj
      have hg : K.wires.getD j (Port.dflt, Port.dflt) = K.wires[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp only [List.getD_cons_zero]
      refine ⟨⟨h.leg_k hm.1 hc, ?_⟩, ⟨h.leg_k hm.2 hc, ?_⟩, ?_⟩
      · rw [h.legAt_k hm.1, locate_link h.cell.once hj (Or.inl rfl)]
        simp only [hg, if_true]
      · rw [h.legAt_k hm.2, locate_link h.cell.once hj (Or.inr rfl)]
        simp only [hg, if_neg (wire_ne h.cell.once hj)]
      · rw [h.dim_k hm.1, h.dim_k hm.2]
        exact h.cell.dims _ (List.getElem_mem hj)
    · rw [h.wire_r hi] at hq
      obtain rfl := Option.some.inj hq
      obtain rfl := IDiagram.mem_one.1 hs
      have hm := h.rw_mem hi
      have hg : R.wires.getD i (Port.dflt, Port.dflt) = R.wires[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      refine ⟨⟨h.leg_r hm.1, ?_⟩, ⟨h.leg_r hm.2, ?_⟩, ?_⟩
      · rw [h.legAt_r, locate_link h.state.once hi (Or.inl rfl)]
        simp only [hg, if_true]
      · rw [h.legAt_r, locate_link h.state.once hi (Or.inr rfl)]
        simp only [hg, if_neg (wire_ne h.state.once hi)]
      · rw [h.dim_r hm.1, h.dim_r hm.2]
        exact h.state.dims _ (List.getElem_mem hi)
    · rw [h.wire_e] at hq
      obtain rfl := Option.some.inj hq
      obtain ⟨c, hc, rfl⟩ := IDiagram.mem_upto.1 hs
      simp only [List.getD_cons_zero]
      refine ⟨⟨h.leg_edge (by omega), ?_⟩, ⟨h.leg_k h.in_mem hc, h.legAt_in c⟩, ?_⟩
      · rw [h.legAt_edge, edgeAt, if_pos hc]
      · rw [h.dim_edge, h.dim_in]
  · intro e he
    have hE : ∀ j ≤ b * M, (treeD K R b M).At n (edgeLeg K R b j) (edgeAt K R M j) := by
      intro j hj
      unfold edgeAt
      split_ifs with hc
      · exact ⟨_, h.wire_e, IDiagram.mem_upto.2 ⟨j, hc, rfl⟩, rfl⟩
      · refine ⟨_, rfl, IDiagram.mem_upto.2 ⟨j - M, by omega, rfl⟩, ?_⟩
        simp only [List.getD_cons_zero]
        rw [show M + (j - M) = j by omega]
    rcases h.leg_cases he with ⟨c, hc, p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases ends_iff.1 hp with ⟨i, hi, rfl⟩ | ⟨j, hj, hw⟩
      · have hi' := hi
        rw [h.kbnd] at hi'
        by_cases hib : i < b
        · have e1 : kLeg c K.bnd[i] = edgeLeg K R b (b * c + 1 + i) := by
            rw [h.edge_kid c hib, h.out_at hib]
          rw [e1, h.legAt_edge]
          refine hE _ ?_
          have : b * (c + 1) ≤ b * M := Nat.mul_le_mul_left b hc
          rw [Nat.mul_succ] at this
          omega
        · obtain rfl : i = b := by omega
          have e1 : kLeg c K.bnd[i] = inLeg K c := by rw [inLeg, h.in_at]
          rw [e1, h.legAt_in]
          exact ⟨_, h.wire_e, IDiagram.mem_upto.2 ⟨c, hc, rfl⟩, rfl⟩
      · have hg : K.wires.getD j (Port.dflt, Port.dflt) = K.wires[j] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [h.legAt_k hp, locate_link h.cell.once hj hw]
        simp only [hg]
        split_ifs with h1
        · exact ⟨_, h.wire_k hj, IDiagram.mem_upto.2 ⟨c, hc, rfl⟩, congrArg (kLeg c) h1⟩
        · exact ⟨_, h.wire_k hj, IDiagram.mem_upto.2 ⟨c, hc, rfl⟩,
            congrArg (kLeg c) (hw.resolve_left h1)⟩
    · rcases ends_iff.1 hp with ⟨i, hi, rfl⟩ | ⟨j, hj, hw⟩
      · obtain rfl : i = 0 := by rw [h.rbnd] at hi; omega
        have e1 : rLeg K.nodes.length R.bnd[0] = edgeLeg K R b 0 := by
          rw [edgeLeg, if_pos rfl, h.root_at]
        rw [e1, h.legAt_edge]
        exact hE 0 (Nat.zero_le _)
      · have hg : R.wires.getD j (Port.dflt, Port.dflt) = R.wires[j] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [h.legAt_r, locate_link h.state.once hj hw]
        simp only [hg]
        split_ifs with h1
        · exact ⟨_, h.wire_r hj, IDiagram.mem_one.2 rfl, congrArg (rLeg _) h1⟩
        · exact ⟨_, h.wire_r hj, IDiagram.mem_one.2 rfl, congrArg (rLeg _) (hw.resolve_left h1)⟩
  · intro x hx c _
    simp only [treeD, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact h.cell.fits y hy
    · exact h.state.fits y hy

/-! ### The entry -/

omit h in
/-- The slots of copy `t` under the edge values `x`. -/
def cellVals (b : ℕ) (x : ℕ → ℕ) (t i : ℕ) : ℕ := if i < b then x (b * t + 1 + i) else x t

omit h in
/-- The leg values from those of the edges, the wires in the copies and the wires in the state. -/
def asg (K R : Diagram) (b : ℕ) (x : ℕ → ℕ) (p : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (e : IEnd) : ℕ :=
  if e.node < K.nodes.length then
    K.value (cellVals b x (e.copy.getD 0 0)) (p (e.copy.getD 0 0)) ⟨e.node, e.out, e.pos⟩
  else R.value (fun _ => x 0) q ⟨e.node - K.nodes.length, e.out, e.pos⟩

variable (x : ℕ → ℕ) (p : ℕ → ℕ → ℕ) (q : ℕ → ℕ)

omit h in
theorem asg_k {c : ℕ} {r : Port} (hr : r.node < K.nodes.length) :
    asg K R b x p q (kLeg c r) = K.value (cellVals b x c) (p c) r := by
  have : (kLeg c r).node < K.nodes.length := hr
  unfold asg
  rw [if_pos this]
  rfl

omit h in
theorem asg_r (r : Port) : asg K R b x p q (rLeg K.nodes.length r) = R.value (fun _ => x 0) q r := by
  have ht : ¬(rLeg K.nodes.length r).node < K.nodes.length := by simp [rLeg]
  have e : (⟨(rLeg K.nodes.length r).node - K.nodes.length, (rLeg K.nodes.length r).out,
      (rLeg K.nodes.length r).pos⟩ : Port) = r := by simp [rLeg]
  unfold asg
  rw [if_neg ht, e]

theorem asg_edge (j : ℕ) : asg K R b x p q (edgeLeg K R b j) = x j := by
  rcases h.edge_cases j with rfl | ⟨t, k, hk, rfl⟩
  · rw [edgeLeg, if_pos rfl, asg_r, h.root_at, value_bnd1 h.state.once]
  · rw [h.edge_kid t hk, asg_k _ _ _ (h.cell.node_lt (h.out_mem hk)), h.out_at hk,
      value_bnd1 h.cell.once, cellVals, if_pos hk]

theorem asg_in (c : ℕ) : asg K R b x p q (inLeg K c) = x c := by
  rw [inLeg, asg_k _ _ _ (h.cell.node_lt h.in_mem), h.in_at, value_bnd1 h.cell.once, cellVals,
    if_neg (lt_irrefl b)]

theorem asg_kw {c j : ℕ} (hj : j < K.wires.length) {r : Port}
    (hr : K.wires[j].1 = r ∨ K.wires[j].2 = r) : asg K R b x p q (kLeg c r) = p c j := by
  rw [asg_k _ _ _ (h.cell.node_lt (ends_iff.2 (Or.inr ⟨j, hj, hr⟩))),
    value_wire1 h.cell.once _ _ hj hr]

theorem asg_rw {j : ℕ} (hj : j < R.wires.length) {r : Port}
    (hr : R.wires[j].1 = r ∨ R.wires[j].2 = r) :
    asg K R b x p q (rLeg K.nodes.length r) = q j := by
  rw [asg_r, value_wire1 h.state.once _ _ hj hr]

omit h in
theorem prod_swap {α : Type} (l : List α) (s : Finset ℕ) (F : α → ℕ → ℂ) :
    (l.map fun y => ∏ c ∈ s, F y c).prod = ∏ c ∈ s, (l.map fun y => F y c).prod := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.prod_cons, ih, Finset.prod_mul_distrib]

omit h in
theorem prod_place {l : List DNode} (hl : l.map DNode.id = List.range l.length) (o : ℕ)
    (G : DNode × ℕ → ℂ) (F : DNode → ℂ) (hG : ∀ y ∈ l, G (y, o + y.id) = F y) :
    ((l.zipIdx o).map G).prod = (l.map F).prod := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h2
  have e : l[i].id = i := by
    have := congrArg (fun m => m[i]?) hl
    simpa [List.getElem?_eq_getElem hi, hi] using this
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx]
  have := hG l[i] (List.getElem_mem hi)
  rwa [e] at this

theorem weight_asg (E : Env) : (treeD K R b M).weight n E (asg K R b x p q) =
    (∏ c ∈ range M, (K.nodes.map fun y =>
      val E id (y.node (K.value (cellVals b x c) (p c)))).prod) *
      (R.nodes.map fun y => val E id (y.node (R.value (fun _ => x 0) q))).prod := by
  unfold IDiagram.weight treeD
  simp only
  rw [List.zipIdx_append, List.map_append, List.prod_append, List.zipIdx_map, List.zipIdx_map,
    List.map_map, List.map_map, List.length_map, Nat.zero_add]
  congr 1
  · rw [← prod_swap]
    refine prod_place h.cell.ids 0 _ _ fun y hy => ?_
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Nat.zero_add]
    rw [IDiagram.prod_upto]
    refine Finset.prod_congr rfl fun c _ => ?_
    have ht : y.id < K.nodes.length := (List.getElem?_eq_some_iff.1 (h.cell.at_id hy)).1
    have e : ∀ o k, asg K R b x p q ⟨y.id, [c], o, k⟩ =
        K.value (cellVals b x c) (p c) ⟨y.id, o, k⟩ := fun o k =>
      asg_k (c := c) x p q (r := ⟨y.id, o, k⟩) ht
    simp only [INode.val, DNode.node, e]
  · refine prod_place h.state.ids _ _ _ fun y hy => ?_
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [IDiagram.prod_one]
    have e : ∀ o k, asg K R b x p q ⟨K.nodes.length + y.id, [], o, k⟩ =
        R.value (fun _ => x 0) q ⟨y.id, o, k⟩ := fun o k => asg_r x p q ⟨y.id, o, k⟩
    simp only [INode.val, DNode.node, e]

theorem slots_eq : (treeD K R b M).slots n =
    (List.range (b * M + 1 - M)).map fun s => edgeLeg K R b (M + s) := by
  simp [IDiagram.slots, treeD, IDiagram.upto, List.map_map, Function.comp_def]

theorem wireDim_eq {D : Diagram} {j : ℕ} (hj : j < D.wires.length) :
    D.wireDim j = D.portDim D.wires[j].1 := by
  simp [Diagram.wireDim, List.getElem?_eq_getElem hj]

/-- The entry of the tree: the sum over the edges above the copies. -/
theorem eval_treeD (E : Env) (σ : ℕ → ℕ) : ((treeD K R b M).expand n).eval E σ =
    ∑ a ∈ Fintype.piFinset (fun _ : Fin M => range (E.dimv δ)),
      R.eval E (fun _ => lowVals a (fun j => σ (j - M)) 0) *
        ∏ t ∈ range M, K.eval E (cellVals b (lowVals a fun j => σ (j - M)) t) := by
  have hb := h.pos
  have hbM : M ≤ b * M := Nat.le_mul_of_pos_left M hb
  set S := Fintype.piFinset (fun _ : Fin M => range (E.dimv δ)) ×ˢ
    (Fintype.piFinset (fun _ : Fin M => K.wvals E) ×ˢ R.wvals E) with hS
  set X : (Fin M → ℕ) → ℕ → ℕ := fun a => lowVals a fun j => σ (j - M) with hX
  set P : (Fin M → Fin K.wires.length → ℕ) → ℕ → ℕ → ℕ :=
    fun p c => lowVals (IDiagram.ofCopy 0 p c) 0 with hP
  have hPl : ∀ (p : Fin M → Fin K.wires.length → ℕ) (c j : ℕ) (hc : c < M) (hj : j < K.wires.length),
      P p c j = p ⟨c, hc⟩ ⟨j, hj⟩ := fun p c j hc hj => by
    rw [hP]
    simp only
    rw [lowVals_lt _ _ hj, IDiagram.ofCopy, dif_pos hc]
  rw [IDiagram.idx_eval h.good E σ S
    (fun s => asg K R b (X s.1) (P s.2.1) (lowVals s.2.2 0))]
  · rw [hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]
    simp only [h.weight_asg]
    rw [eval_wvals (D := R)]
    have hK : ∀ t, K.eval E (cellVals b (X a) t) = ∑ p ∈ K.wvals E, (K.nodes.map fun y =>
        val E id (y.node (K.value (cellVals b (X a) t) (lowVals p 0)))).prod := fun t => eval_wvals E _
    rw [Finset.prod_congr rfl fun t _ => hK t]
    rw [← IDiagram.sum_copies M 0 (K.wvals E) fun t p => (K.nodes.map fun y =>
        val E id (y.node (K.value (cellVals b (X a) t) (lowVals p 0)))).prod, mul_comm,
      Finset.sum_mul_sum]
  · rintro ⟨a, p, q⟩ hs
    obtain ⟨ha, hs⟩ := Finset.mem_product.1 hs
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hs
    rw [Fintype.mem_piFinset] at ha hp
    refine ⟨?_, ?_⟩
    · rw [h.slots_eq, List.map_map, List.length_map, List.length_range]
      refine List.map_congr_left fun s _ => ?_
      rw [Function.comp_apply, h.asg_edge, hX]
      simp only
      rw [lowVals_ge _ _ (Nat.le_add_right M s), Nat.add_sub_cancel_left]
    · intro w hw s hs
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
      rcases h.wire_cases hj with hj' | ⟨i, hi, rfl⟩ | rfl
      · rw [h.wire_k hj'] at hj
        obtain rfl := Option.some.inj hj
        obtain ⟨c, hc, rfl⟩ := IDiagram.mem_upto.1 hs
        simp only [List.getD_cons_zero]
        rw [h.asg_kw _ _ _ hj' (Or.inl rfl), h.asg_kw _ _ _ hj' (Or.inr rfl),
          h.dim_k (h.kw_mem hj').1, ← h.wireDim_eq hj', hPl p c j hc hj']
        exact ⟨rfl, mem_range.1 (Fintype.mem_piFinset.1 (hp ⟨c, hc⟩) ⟨j, hj'⟩)⟩
      · rw [h.wire_r hi] at hj
        obtain rfl := Option.some.inj hj
        simp only
        rw [h.asg_rw _ _ _ hi (Or.inl rfl), h.asg_rw _ _ _ hi (Or.inr rfl),
          h.dim_r (h.rw_mem hi).1, ← h.wireDim_eq hi, lowVals_lt _ _ hi]
        exact ⟨rfl, mem_range.1 (Fintype.mem_piFinset.1 hq ⟨i, hi⟩)⟩
      · rw [h.wire_e] at hj
        obtain rfl := Option.some.inj hj
        obtain ⟨c, hc, rfl⟩ := IDiagram.mem_upto.1 hs
        simp only [List.getD_cons_zero]
        rw [h.asg_edge, h.asg_in, h.dim_edge, hX]
        simp only
        rw [lowVals_lt _ _ hc]
        exact ⟨trivial, mem_range.1 (ha ⟨c, hc⟩)⟩
  · intro U hU _
    have hsl : ∀ s < b * M + 1 - M, U (edgeLeg K R b (M + s)) = σ s := fun s hs => by
      have h1 := hU.slot
      rw [h.slots_eq, List.map_map, List.length_map, List.length_range] at h1
      have h2 := congrArg (fun l => l[s]?) h1
      simpa [hs] using h2
    have hkw : ∀ c < M, ∀ j (hj : j < K.wires.length), U (kLeg c K.wires[j].1) = U (kLeg c K.wires[j].2) ∧
        U (kLeg c K.wires[j].1) < E.dimv (K.wireDim j) := fun c hc j hj => by
      have h1 := hU.wire _ (List.mem_of_getElem? (h.wire_k hj)) [c] (IDiagram.mem_upto.2 ⟨c, hc, rfl⟩)
      simp only [List.getD_cons_zero] at h1
      rwa [h.dim_k (h.kw_mem hj).1, ← h.wireDim_eq hj] at h1
    have hrw : ∀ j (hj : j < R.wires.length), U (rLeg K.nodes.length R.wires[j].1) =
        U (rLeg K.nodes.length R.wires[j].2) ∧
        U (rLeg K.nodes.length R.wires[j].1) < E.dimv (R.wireDim j) := fun j hj => by
      have h1 := hU.wire _ (List.mem_of_getElem? (h.wire_r hj)) [] (IDiagram.mem_one.2 rfl)
      simp only at h1
      rwa [h.dim_r (h.rw_mem hj).1, ← h.wireDim_eq hj] at h1
    have hed : ∀ c < M, U (edgeLeg K R b c) = U (inLeg K c) ∧ U (edgeLeg K R b c) < E.dimv δ :=
      fun c hc => by
        have h1 := hU.wire _ (List.mem_of_getElem? h.wire_e) [c] (IDiagram.mem_upto.2 ⟨c, hc, rfl⟩)
        simp only [List.getD_cons_zero] at h1
        rwa [h.dim_edge] at h1
    refine ⟨(fun j => U (edgeLeg K R b j), fun c j => U (kLeg c (K.wires[j.1]'j.2).1),
      fun j => U (rLeg K.nodes.length (R.wires[j.1]'j.2).1)), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 (hed j j.2).2,
        Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun c => Fintype.mem_piFinset.2 fun j =>
          mem_range.2 (hkw c c.2 j j.2).2,
          Fintype.mem_piFinset.2 fun j => mem_range.2 (hrw j j.2).2⟩⟩
    · have hx : ∀ j ≤ b * M, U (edgeLeg K R b j) = X (fun j : Fin M => U (edgeLeg K R b j)) j := by
        intro j hj
        rw [hX]
        simp only
        by_cases hc : j < M
        · rw [lowVals_lt _ _ hc]
        · rw [lowVals_ge _ _ (by omega), ← hsl (j - M) (by omega), show M + (j - M) = j by omega]
      intro e he
      simp only
      rcases h.leg_cases he with ⟨c, hc, r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · rcases ends_iff.1 hr with ⟨i, hi, rfl⟩ | ⟨j, hj, hw⟩
        · have hi' := hi
          rw [h.kbnd] at hi'
          by_cases hib : i < b
          · have e1 : kLeg c K.bnd[i] = edgeLeg K R b (b * c + 1 + i) := by
              rw [h.edge_kid c hib, h.out_at hib]
            rw [e1, h.asg_edge]
            refine hx _ ?_
            have : b * (c + 1) ≤ b * M := Nat.mul_le_mul_left b hc
            rw [Nat.mul_succ] at this
            omega
          · obtain rfl : i = b := by omega
            have e1 : kLeg c K.bnd[i] = inLeg K c := by rw [inLeg, h.in_at]
            rw [e1, h.asg_in, ← (hed c hc).1]
            exact hx c (by omega)
        · rw [h.asg_kw _ _ _ hj hw, hPl _ c j hc hj]
          rcases hw with rfl | rfl
          · rfl
          · exact (hkw c hc j hj).1.symm
      · rcases ends_iff.1 hr with ⟨i, hi, rfl⟩ | ⟨j, hj, hw⟩
        · obtain rfl : i = 0 := by rw [h.rbnd] at hi; omega
          have e1 : rLeg K.nodes.length R.bnd[0] = edgeLeg K R b 0 := by
            rw [edgeLeg, if_pos rfl, h.root_at]
          rw [e1, h.asg_edge]
          exact hx 0 (Nat.zero_le _)
        · rw [h.asg_rw _ _ _ hj hw, lowVals_lt _ _ hj]
          rcases hw with rfl | rfl
          · rfl
          · exact (hrw j hj).1.symm
  · rintro ⟨a, p, q⟩ _ ⟨a', p', q'⟩ _ he
    simp only at he
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      have := he _ (h.leg_edge (n := n) (j := j) (by omega))
      rw [h.asg_edge, h.asg_edge, hX] at this
      simp only at this
      rwa [lowVals_lt _ _ j.2, lowVals_lt _ _ j.2] at this
    · funext c j
      have := he _ (h.leg_k (n := n) (h.kw_mem j.2).1 c.2)
      rwa [h.asg_kw _ _ _ j.2 (Or.inl rfl), h.asg_kw _ _ _ j.2 (Or.inl rfl), hPl p c j c.2 j.2,
        hPl p' c j c.2 j.2] at this
    · funext j
      have := he _ (h.leg_r (n := n) (M := M) (h.rw_mem j.2).1)
      rwa [h.asg_rw _ _ _ j.2 (Or.inl rfl), h.asg_rw _ _ _ j.2 (Or.inl rfl), lowVals_lt _ _ j.2,
        lowVals_lt _ _ j.2] at this

end TreeFit

/-! ### The full tree of weighted W nodes -/

/-- One W node with `N` outputs, of dimension index `δ`. -/
def wNode (δ N : ℕ) : Diagram where
  nodes := [⟨0, .W, δ, 0, List.replicate N δ, [δ]⟩]
  wires := []
  outs := (List.range N).map fun k => ⟨0, true, k⟩
  ins := [⟨0, false, 0⟩]

theorem wNode_ends (δ N : ℕ) : (wNode δ N).endsL =
    ((List.range N).map fun k => (⟨0, true, k⟩ : Port)) ++ [⟨0, false, 0⟩] := by
  simp [Diagram.endsL, Diagram.bnd, wNode]

theorem wNode_fit (δ N : ℕ) : (wNode δ N).Fit where
  ids := rfl
  once := by
    rw [wNode_ends, List.nodup_append]
    refine ⟨List.nodup_range.map fun a b e => by simpa using e, List.nodup_singleton _, ?_⟩
    intro a ha b hb e
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb] at e
    simp at e
  used := by
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    rw [wNode_ends]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · refine List.mem_append_left _ (List.mem_map.2 ⟨k, ?_, rfl⟩)
      simpa using hk
    · obtain rfl : k = 0 := by simpa using hk
      simp
  real := by
    intro p hp
    rw [wNode_ends] at hp
    refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      exact ⟨rfl, by simpa using hk⟩
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨rfl, by simp⟩
  dims := by simp [wNode]
  fits := by
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    simp [Kind.fits]

theorem wNode_tree {δ N : ℕ} {R : Diagram} (hN : 0 < N) (hR : R.Fit) (h1 : R.outs.length = 1)
    (h2 : R.ins = []) (h3 : ∀ p ∈ R.bnd, R.portDim p = δ) : TreeFit (wNode δ N) R N δ where
  cell := wNode_fit δ N
  state := hR
  pos := hN
  kouts := by simp [wNode]
  kins := rfl
  routs := h1
  rins := h2
  kdim := by
    intro p hp
    have hx : (wNode δ N).nodes[0]? = some ⟨0, .W, δ, 0, List.replicate N δ, [δ]⟩ := rfl
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      rw [(wNode_fit δ N).portDim_at hx]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.mem_range.1 hk]
    · obtain rfl := List.mem_singleton.1 h
      rw [(wNode_fit δ N).portDim_at hx]
      rfl
  rdim := h3

theorem wNode_eval (δ N : ℕ) (E : Env) (σ : ℕ → ℕ) :
    (wNode δ N).eval E σ = tW (E.dimv δ) ((List.range N).map σ) (σ N) := by
  have hl : (wNode δ N).bnd.length = N + 1 := by simp [Diagram.bnd, wNode]
  have ho : ∀ k < N, (wNode δ N).value σ (fun _ => 0) ⟨0, true, k⟩ = σ k := fun k hk => by
    have : (⟨0, true, k⟩ : Port) = (wNode δ N).bnd[k]'(by omega) := by
      simp [Diagram.bnd, wNode, List.getElem_append_left, hk]
    rw [this, value_bnd1 (wNode_fit δ N).once]
  have hi : (wNode δ N).value σ (fun _ => 0) ⟨0, false, 0⟩ = σ N := by
    have : (⟨0, false, 0⟩ : Port) = (wNode δ N).bnd[N]'(by omega) := by
      simp [Diagram.bnd, wNode]
    rw [this, value_bnd1 (wNode_fit δ N).once]
  have e : (wNode δ N).eval E σ = val E id ⟨.W, (List.range (List.replicate N δ).length).map fun k =>
      (wNode δ N).value σ (fun _ => 0) ⟨0, true, k⟩,
      [(wNode δ N).value σ (fun _ => 0) ⟨0, false, 0⟩], δ, 0⟩ := by
    simp [Diagram.eval, wNode, sumOver, DNode.node]
  rw [e, hi, List.length_replicate, List.map_congr_left fun k hk => ho k (List.mem_range.1 hk)]
  simp [val]

/-- The full tree of depth `n` of cells that are weighted W nodes, on a state whose values all have the
weight `r`, is one W node with `b ^ n` outputs. -/
theorem tree_dequal {E : Env} {K R R' : Diagram} {b δ : ℕ} (h : TreeFit K R b δ)
    (h' : ∀ N, 0 < N → TreeFit (wNode δ N) R' N δ) (hd : 0 < E.dimv δ) {w : ℕ → ℂ} (hw : w 0 = 1)
    {c r u v s t : ℂ}
    (hK : ∀ y : ℕ → ℕ, (∀ i ≤ b, y i < E.dimv δ) →
      c * K.eval E y = w (y b) * tW (E.dimv δ) ((List.range b).map y) (y b))
    (hR : ∀ a < E.dimv δ, u * R.eval E (fun _ => a) = v * R'.eval E fun _ => a)
    (hr : ∀ a < E.dimv δ, R'.eval E (fun _ => a) ≠ 0 → w a = r) (n : ℕ)
    (hst : ∀ A B : ℂ, u * c ^ heapN b n * A = v * r ^ n * B → s * A = t * B) :
    DEqual E s ((treeD K R b (heapN b n)).expand n) t ((treeD (wNode δ (b ^ n)) R' (b ^ n) 1).expand n) := by
  have hb := h.pos
  have hN : 0 < b ^ n := Nat.pow_pos hb
  have h2 := h' _ hN
  have hl := heapN_free hb n
  have hsm : ∀ m, (treeD (wNode δ (b ^ n)) R' (b ^ n) 1).slots m =
      (List.range (b ^ n)).map fun s => edgeLeg (wNode δ (b ^ n)) R' (b ^ n) (1 + s) := fun m => by
    rw [h2.slots_eq, Nat.mul_one, Nat.add_sub_cancel]
  refine IDiagram.idx_dequal h.good h2.good ?_ ?_
  · rw [h.slots_eq, hsm, hl, List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    rw [Function.comp_apply, Function.comp_apply, h.dim_edge, h2.dim_edge]
  · intro σ hσ
    have hσ' : ∀ i < b ^ n, σ i < E.dimv δ := fun i hi => by
      have := hσ i (by rw [h.slots_eq, List.length_map, List.length_range, hl]; exact hi)
      simp only [h.slots_eq, List.getElem_map, List.getElem_range, h.dim_edge] at this
      exact this
    refine hst _ _ ?_
    set M := heapN b n with hM
    have hbM : M ≤ b * M := Nat.le_mul_of_pos_left M hb
    have hlow : ∀ a ∈ Fintype.piFinset (fun _ : Fin M => range (E.dimv δ)), ∀ j ≤ b * M,
        lowVals a (fun j => σ (j - M)) j < E.dimv δ := fun a ha j hj => by
      by_cases hc : j < M
      · rw [lowVals_lt _ _ hc]
        exact mem_range.1 (Fintype.mem_piFinset.1 ha _)
      · rw [lowVals_ge _ _ (by omega)]
        exact hσ' _ (by omega)
    have hL : u * c ^ M * ((treeD K R b M).expand n).eval E σ =
        v * (r ^ n * ∑ a ∈ range (E.dimv δ), R'.eval E (fun _ => a) *
          tW (E.dimv δ) ((List.range (b ^ n)).map σ) a) := by
      have hx : (freeE b M).map (fun j => σ (j - M)) = (List.range (b ^ n)).map σ := by
        rw [freeE, hl, List.range'_eq_map_range, List.map_map]
        refine List.map_congr_left fun j _ => ?_
        rw [Function.comp_apply, Nat.add_sub_cancel_left]
      rw [← hx, ← tree_full hd hb hw (fun a => R'.eval E fun _ => a) r hr n (fun j => σ (j - M))
        (fun e => by
          subst e
          exact hσ' 0 (by simp)), h.eval_treeD, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlo := hlow a ha
      have hp : c ^ M * ∏ t ∈ range M, K.eval E (TreeFit.cellVals b (lowVals a fun j => σ (j - M)) t) =
          nodesW (E.dimv δ) b w M (lowVals a fun j => σ (j - M)) := by
        have e : c ^ M = ∏ _t ∈ range M, c := by rw [Finset.prod_const, Finset.card_range]
        rw [e, ← Finset.prod_mul_distrib, nodesW]
        refine Finset.prod_congr rfl fun t ht => ?_
        have ht := mem_range.1 ht
        have htb : b * (t + 1) ≤ b * M := Nat.mul_le_mul_left b ht
        rw [Nat.mul_succ] at htb
        rw [hK _ fun i hi => ?_]
        · have e1 : TreeFit.cellVals b (lowVals a fun j => σ (j - M)) t b =
              lowVals a (fun j => σ (j - M)) t := if_neg (lt_irrefl b)
          have e2 : (List.range b).map (TreeFit.cellVals b (lowVals a fun j => σ (j - M)) t) =
              (kids b t).map (lowVals a fun j => σ (j - M)) := by
            rw [kids, List.map_map]
            exact List.map_congr_left fun k hk => if_pos (List.mem_range.1 hk)
          rw [e1, e2]
        · unfold TreeFit.cellVals
          split_ifs with hc
          · exact hlo _ (by omega)
          · exact hlo _ (by omega)
      have h0 := hR _ (hlo 0 (Nat.zero_le _))
      rw [← hp]
      linear_combination (c ^ M * ∏ t ∈ range M,
        K.eval E (TreeFit.cellVals b (lowVals a fun j => σ (j - M)) t)) * h0
    have hRt : ((treeD (wNode δ (b ^ n)) R' (b ^ n) 1).expand n).eval E σ =
        ∑ a ∈ range (E.dimv δ), R'.eval E (fun _ => a) *
          tW (E.dimv δ) ((List.range (b ^ n)).map σ) a := by
      rw [h2.eval_treeD, sum_low (range (E.dimv δ)) 0 (fun j => σ (j - 1)) fun y =>
        R'.eval E (fun _ => y 0) * ∏ t ∈ range 1, (wNode δ (b ^ n)).eval E (TreeFit.cellVals (b ^ n) y t)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e0 : ∀ z : Fin 0 → ℕ, lowVals z (Function.update (fun j => σ (j - 1)) 0 a) =
          Function.update (fun j => σ (j - 1)) 0 a := fun z => funext fun j => by simp [lowVals]
      simp only [e0, Finset.sum_const, Fintype.card_piFinset, Finset.univ_eq_empty, Finset.prod_empty,
        one_smul, Finset.prod_range_one, Function.update_self, wNode_eval]
      congr 2
      · refine List.map_congr_left fun k hk => ?_
        rw [TreeFit.cellVals, if_pos (List.mem_range.1 hk), Function.update_of_ne (by omega)]
        congr 1
        omega
      · rw [TreeFit.cellVals, if_neg (lt_irrefl _), Function.update_self]
    rw [hL, hRt]
    ring

end ArchytasZX
