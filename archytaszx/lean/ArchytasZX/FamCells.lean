/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdFam
import ArchytasZX.StdChainPow
import ArchytasZX.FamDEqual

/-!
# Chain links whose copies hold boundary legs

`cell n j` is copy `j` of the boxes with the link ports open, `rest n` the part outside the boxes
with the link ends open. `eval_cells`: the entry at `n` copies is the trace of the matrix of `rest`
times the product of the matrices of the cells. `cells_exchange`: two families with equal cells and
equal rests are equal at `n` copies.
-/

namespace ArchytasZX

open Finset

/-- `M (k - 1) * … * M 0`. -/
def mats {S : Type} [Fintype S] [DecidableEq S] : ℕ → (ℕ → Matrix S S ℂ) → Matrix S S ℂ
  | 0, _ => 1
  | k + 1, M => mats k (fun j => M (j + 1)) * M 0

theorem sum_mats {S : Type} [Fintype S] [DecidableEq S] (M : ℕ → Matrix S S ℂ) (F : S → S → ℂ)
    (k : ℕ) : ∑ s : Fin (k + 1) → S, F (s 0) (s (Fin.last k)) *
      ∏ j : Fin k, M j (s j.succ) (s j.castSucc) = ∑ a, ∑ b, F a b * mats k M b a := by
  induction k generalizing F M with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.one_apply, mats]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := ih (fun j => M (j + 1)) fun b c => F a c * M 0 b a
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (h.trans ?_)
    · rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
        ← Fin.succ_last, ← Fin.succ_castSucc, Fin.val_zero, Fin.val_succ]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mats, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

/-- A matrix `X` that turns each `N j` into `r • M j` passes through the product. -/
theorem mats_move {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] {r s : ℂ}
    (X : Matrix S T ℂ) (k : ℕ) (M : ℕ → Matrix S S ℂ) (N : ℕ → Matrix T T ℂ)
    (h : ∀ j < k, r • (M j * X) = s • (X * N j)) :
    r ^ k • (mats k M * X) = s ^ k • (X * mats k N) := by
  induction k generalizing M N with
  | zero => simp [mats]
  | succ k ih =>
    have h1 := ih (fun j => M (j + 1)) (fun j => N (j + 1)) fun j hj => h (j + 1) (by omega)
    simp only [mats]
    calc r ^ (k + 1) • (mats k (fun j => M (j + 1)) * M 0 * X)
        = r ^ k • (mats k (fun j => M (j + 1)) * (r • (M 0 * X))) := by
          rw [Matrix.mul_assoc, Matrix.mul_smul, smul_smul, pow_succ]
      _ = s • (r ^ k • (mats k (fun j => M (j + 1)) * X)) * N 0 := by
          rw [h 0 (by omega), Matrix.mul_smul, smul_comm, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = s ^ (k + 1) • (X * (mats k (fun j => N (j + 1)) * N 0)) := by
          rw [h1, smul_smul, Matrix.smul_mul, Matrix.mul_assoc, pow_succ, mul_comm s]

namespace FamDiagram

open Diagram

variable (F : FamDiagram) (n : ℕ)

/-- The slots on boxed nodes, or those off them. -/
def own (s : Bool) : List ℕ :=
  (List.range F.base.bnd.length).filter fun i =>
    F.base.boxed (F.base.bnd.getD i Port.dflt).node == s

/-- The ports of the slots `own s`. -/
def ownP (s : Bool) : List Port := (F.own s).map fun i => F.base.bnd.getD i Port.dflt

/-- The wires inside the boxes, or those outside. -/
def inner (s : Bool) : List (Port × Port) := F.base.wires.filter fun w => F.base.boxed w.1.node == s

/-- The nodes inside the boxes, or those outside, with the phase indices of copy `j`. -/
def part (s : Bool) (j : ℕ) : List DNode :=
  (F.base.nodes.filter fun x => F.base.boxed x.id == s).map fun x =>
    { x with ph := ixAt n F.ph x.id j x.ph }

/-- Copy `j` of the boxes: outputs its slots, then the ports `l1`, then the ports `l2`. -/
def cell (j : ℕ) : Diagram :=
  { nodes := F.part n true j, wires := F.inner true
    outs := F.ownP true ++ (F.links.map (·.l1) ++ F.links.map (·.l2)), ins := [], boxes := [] }

/-- The part outside the boxes: outputs its slots, then the ends `e2`, then the ends `e1`. -/
def rest : Diagram :=
  { nodes := F.part n false 0, wires := F.inner false
    outs := F.ownP false ++ (F.links.map (·.e2) ++ F.links.map (·.e1)), ins := [], boxes := [] }

/-- Link `i`. -/
def lk (i : ℕ) : FLink := F.links.getD i ⟨Port.dflt, Port.dflt, Port.dflt, Port.dflt⟩

/-- A family with links of dimension indices `ds` and phase indices only. -/
def CellFit (ds : List ℕ) : Prop :=
  F.FamFit ∧ F.pairs = [] ∧ F.dim.isEmpty ∧ F.legs.isEmpty ∧
    F.links.map (fun l => F.base.portDim l.l2) = ds ∧
    (∀ l ∈ F.links, F.base.portDim l.l1 = F.base.portDim l.l2 ∧
      F.base.portDim l.e2 = F.base.portDim l.l2 ∧ F.base.portDim l.e1 = F.base.portDim l.l2) ∧
    (F.cell 0 0).Good ∧ (F.rest 0).Good

instance (ds : List ℕ) : Decidable (F.CellFit ds) := by unfold CellFit; infer_instance

/-- One value per link. -/
abbrev Vals (E : Env) (ds : List ℕ) : Type := (i : Fin ds.length) → Fin (E.dimv ds[i])

/-- The value at slot `i` of copy `j` of the boxes, or of the outside. -/
def slotAt (σ : ℕ → ℕ) (s : Bool) (j i : ℕ) : ℕ :=
  σ ((F.base.SL fun _ => n).idxOf ((F.own s).getD i 0, if s then [j] else []))

/-- The matrix of copy `j`: rows the values at the ports `l1`, columns those at `l2`. -/
noncomputable def cellMat (E : Env) (ds : List ℕ) (σ : ℕ → ℕ) (j : ℕ) :
    Matrix (Vals E ds) (Vals E ds) ℂ :=
  Matrix.of fun b a => (F.cell n j).eval E
    (glue (F.own true).length (F.slotAt n σ true j) (Diagram.slots (fun i => b i) (fun i => a i)))

/-- The matrix of the outside: rows the values at the ends `e2`, columns those at `e1`. -/
noncomputable def restMat (E : Env) (ds : List ℕ) (σ : ℕ → ℕ) : Matrix (Vals E ds) (Vals E ds) ℂ :=
  Matrix.of fun a b => (F.rest n).eval E
    (glue (F.own false).length (F.slotAt n σ false 0) (Diagram.slots (fun i => a i) (fun i => b i)))

/-- A wire of the expansion: outside, inside a copy, or a piece of a link. -/
abbrev CWire (ds : List ℕ) : Type :=
  (Fin (F.inner false).length ⊕ (Σ _ : Fin n, Fin (F.inner true).length)) ⊕
    (Σ _ : Fin (n + 1), Fin ds.length)

/-- Its name in `wireKeys`. -/
def cKey (ds : List ℕ) : F.CWire n ds → FWire
  | .inl (.inl i) => .wire (F.inner false)[i] 0
  | .inl (.inr ⟨j, i⟩) => .wire (F.inner true)[i] j
  | .inr ⟨t, i⟩ => .link (F.lk i) t

/-- Its dimension. -/
def cDim (E : Env) (ds : List ℕ) : F.CWire n ds → ℕ
  | .inl (.inl i) => E.dimv (F.base.portDim (F.inner false)[i].1)
  | .inl (.inr ⟨_, i⟩) => E.dimv (F.base.portDim (F.inner true)[i].1)
  | .inr ⟨_, i⟩ => E.dimv ds[i]

/-- The wire values split into link values, outside values and one set of inside values per copy. -/
def cSplit (E : Env) (ds : List ℕ) : ((i : F.CWire n ds) → Fin (F.cDim n E ds i)) ≃
    (Fin (n + 1) → Vals E ds) ×
      ((i : Fin (F.inner false).length) → Fin (E.dimv (F.base.portDim (F.inner false)[i].1))) ×
        (Fin n → (i : Fin (F.inner true).length) →
          Fin (E.dimv (F.base.portDim (F.inner true)[i].1))) where
  toFun x := (fun t i => x (.inr ⟨t, i⟩), fun j => x (.inl (.inl j)), fun j w => x (.inl (.inr ⟨j, w⟩)))
  invFun p
    | .inl (.inl j) => p.2.1 j
    | .inl (.inr ⟨j, w⟩) => p.2.2 j w
    | .inr ⟨t, i⟩ => p.1 t i
  left_inv x := by
    funext i
    rcases i with (_ | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl
  right_inv p := rfl

variable {F} {n} {ds : List ℕ}

theorem part_good {X Y : Diagram} (hn : X.nodes.map (fun x => (x.id, x.outs, x.ins)) =
      Y.nodes.map fun x => (x.id, x.outs, x.ins)) (hw : X.wires = Y.wires) (ho : X.outs = Y.outs)
    (hi : X.ins = Y.ins) (h : X.Good) : Y.Good := by
  have e1 : X.nodes.map (·.id) = Y.nodes.map (·.id) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hn
  have e2 : X.legs = Y.legs := by
    have := congrArg (List.flatMap fun p : ℕ × List ℕ × List ℕ =>
      (List.range p.2.1.length).map (fun i => (⟨p.1, true, i⟩ : Port)) ++
        (List.range p.2.2.length).map (fun i => (⟨p.1, false, i⟩ : Port))) hn
    simp only [List.flatMap_map] at this
    exact this
  have e3 : DBridge.ends X = DBridge.ends Y := by unfold DBridge.ends Diagram.bnd; rw [hw, ho, hi]
  exact ⟨e1 ▸ h.1, by rw [← e2, ← e3]; exact h.2⟩

theorem cell_good (h : F.CellFit ds) (n j : ℕ) : (F.cell n j).Good :=
  part_good (X := F.cell 0 0) (by simp [cell, part, Function.comp_def]) rfl rfl rfl h.2.2.2.2.2.2.1

theorem rest_good (h : F.CellFit ds) (n : ℕ) : (F.rest n).Good :=
  part_good (X := F.rest 0) (by simp [rest, part, Function.comp_def]) rfl rfl rfl h.2.2.2.2.2.2.2

theorem portDim_part {X : Diagram} {s : Bool} {j : ℕ} (hX : X.nodes = F.part n s j) {p : Port}
    (hp : F.base.boxed p.node = s) : X.portDim p = F.base.portDim p := by
  unfold portDim
  rw [hX]
  unfold part
  rw [List.find?_map, List.find?_filter]
  rw [show (fun x : DNode => decide ((F.base.boxed x.id == s) = true ∧
      ((fun n : DNode => decide (n.id = p.node)) ∘ fun x : DNode =>
        { x with ph := ixAt n F.ph x.id j x.ph }) x = true)) = fun x => decide (x.id = p.node) from
    funext fun x => by by_cases e : x.id = p.node <;> simp [e, hp]]
  cases F.base.nodes.find? fun x => decide (x.id = p.node) <;> rfl

theorem inner_mem {s : Bool} {w : Port × Port} : w ∈ F.inner s ↔
    w ∈ F.base.wires ∧ F.base.boxed w.1.node = s := by
  unfold inner
  rw [List.mem_filter, beq_iff_eq]

theorem lk_mem (h : F.CellFit ds) {i : ℕ} (hi : i < ds.length) : F.lk i ∈ F.links := by
  have hl : i < F.links.length := by simpa [← h.2.2.2.2.1] using hi
  unfold lk
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

theorem lk_dim (h : F.CellFit ds) {i : ℕ} (hi : i < ds.length) :
    F.base.portDim (F.lk i).l2 = ds[i] := by
  have e := h.2.2.2.2.1
  subst e
  have hl : i < F.links.length := by simpa using hi
  unfold lk
  rw [List.getD_eq_getElem _ _ hl, List.getElem_map]

theorem mem_cKey (h : F.CellFit ds) (k : FWire) : k ∈ F.wireKeys n ↔ ∃ i, F.cKey n ds i = k := by
  unfold wireKeys
  simp only [h.2.1, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_flatMap]
  constructor
  · rintro (⟨w, hw, hk⟩ | ⟨l, hl, hk⟩) <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    · cases hb : F.base.boxed w.1.node with
      | true =>
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (inner_mem.2 ⟨hw, hb⟩)
        exact ⟨.inl (.inr ⟨⟨j, by simpa [cps, hb] using hj⟩, ⟨i, hi⟩⟩), by simp [cKey, e]⟩
      | false =>
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (inner_mem.2 ⟨hw, hb⟩)
        obtain rfl : j = 0 := by simpa [cps, hb] using hj
        exact ⟨.inl (.inl ⟨i, hi⟩), by simp [cKey, e]⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      have hd : i < ds.length := by simpa [← h.2.2.2.2.1] using hi
      exact ⟨.inr ⟨⟨j, List.mem_range.1 hj⟩, ⟨i, hd⟩⟩, by
        simp only [cKey, lk]
        rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨(i | ⟨j, i⟩) | ⟨t, i⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := inner_mem.1 (List.getElem_mem i.2)
      exact .inl ⟨_, h1, List.mem_map.2 ⟨0, by simp [cps, h2], rfl⟩⟩
    · obtain ⟨h1, h2⟩ := inner_mem.1 (List.getElem_mem i.2)
      exact .inl ⟨_, h1, List.mem_map.2 ⟨j, by simp [cps, h2], rfl⟩⟩
    · exact .inr ⟨_, lk_mem h i.2, List.mem_map.2 ⟨t, List.mem_range.2 t.2, rfl⟩⟩

theorem length_cKey (h : F.CellFit ds) : Fintype.card (F.CWire n ds) = (F.wireKeys n).length := by
  have hl : ds.length = F.links.length := by simp [← h.2.2.2.2.1]
  have hw : (F.base.wires.flatMap fun w =>
      (cps n (F.base.boxed w.1.node)).map (FWire.wire w)).length =
        (F.inner false).length + n * (F.inner true).length := by
    unfold inner
    induction F.base.wires with
    | nil => simp
    | cons w l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      cases hb : F.base.boxed w.1.node <;> simp [cps, hb, Nat.mul_add] <;> omega
  unfold wireKeys
  rw [h.2.1]
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.length_append, hw]
  simp [List.length_flatMap, hl, Nat.mul_comm]

theorem cKey_dim (h : F.CellFit ds) (E : Env) (i : F.CWire n ds) :
    E.dimv (F.keyDim n (F.cKey n ds i)) = F.cDim n E ds i := by
  have hd : ∀ q j, F.legDim n q j = F.base.portDim q := fun q j => by
    unfold legDim ixAt
    rw [List.isEmpty_iff.1 h.2.2.2.1]
    rfl
  rcases i with (i | ⟨j, i⟩) | ⟨t, i⟩
  · simp only [cKey, cDim, keyDim, hd]
  · simp only [cKey, cDim, keyDim, hd]
  · obtain ⟨h1, h2, -⟩ := h.2.2.2.2.2.1 _ (lk_mem h i.2)
    simp only [cKey, cDim, keyDim, hd, h1, h2, ite_self, lk_dim h i.2, Fin.getElem_fin]

theorem node_part (h : F.CellFit ds) (g : Port → ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) :
    (F.copyOf n f j x).node g =
      ({ x with ph := ixAt n F.ph x.id j x.ph } : DNode).node fun q => g (F.leg n f j q 0) := by
  have hs : ∀ out len, F.sideLegs n j x.id out len =
      (List.range len).map fun i => .at ⟨x.id, out, i⟩ j 0 := fun out len => by
    unfold sideLegs cnt
    induction len with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.map_append, ih]; simp [h.2.1]
  rw [node_copy]
  unfold nodeAt DNode.node ixAt
  simp only [hs, List.map_map, List.isEmpty_iff.1 h.2.2.1, List.lookup_nil]
  rfl

theorem slot_mem (h : F.CellFit ds) {s : Bool} {j : ℕ} (hj : j ∈ cps n s) {i : ℕ}
    (hi : i < (F.own s).length) :
    ((F.own s)[i], if s then [j] else []) ∈ F.base.SL fun _ => n := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.getElem_mem hi)
  have h1 := List.mem_range.1 h1
  have h2 := beq_iff_eq.1 h2
  refine (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨h1, ?_⟩)
  have hq := List.getElem_mem h1
  rw [List.getD_eq_getElem _ _ h1] at h2
  simp only
  rw [h.1.2.1.legChain_bnd hq, nodeChain]
  cases s with
  | true =>
    obtain ⟨b, hb', hx⟩ := List.any_eq_true.1 h2
    rw [h.1.2.1.nodeBoxes hb' (of_decide_eq_true hx)]
    have hj : j < n := by simpa [cps] using hj
    simpa [cidx] using hj
  | false =>
    rw [h.1.2.1.nodeBoxes_out fun b hb' hx => by
      have : F.base.boxed F.base.bnd[(F.own false)[i]].node = true :=
        List.any_eq_true.2 ⟨b, hb', decide_eq_true hx⟩
      rw [h2] at this
      simp at this]
    simp [cidx]

/-- The slot values at the ports of `own s` in copy `j`. -/
theorem slot_value (h : F.CellFit ds) {f : ℕ → ℕ → ℕ} (R : F.Read n f) {g : Port → ℕ} {σ : ℕ → ℕ}
    (hb : ∀ j (hj : j < (F.famExpand n).bnd.length), g (F.famExpand n).bnd[j] = σ j) {s : Bool}
    {j : ℕ} (hj : j ∈ cps n s) {i : ℕ} (hi : i < (F.own s).length) :
    g (F.leg n f j ((F.ownP s)[i]'(by simpa [ownP] using hi)) 0) = F.slotAt n σ s j i := by
  have hk := List.idxOf_lt_length_iff.2 (slot_mem h hj hi)
  have := hb _ (by rw [R.bnd]; unfold slots; simpa using hk)
  simp only [R.bnd, slots, List.map_map, List.getElem_map, List.getElem_idxOf, Function.comp_apply,
    place] at this
  unfold slotAt ownP
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, ← this]
  cases s with
  | true => rfl
  | false =>
    obtain rfl : j = 0 := by simpa [cps] using hj
    rfl

theorem cell_bnd (n j : ℕ) :
    (F.cell n j).bnd = F.ownP true ++ (F.links.map (·.l1) ++ F.links.map (·.l2)) := List.append_nil _

theorem rest_bnd (n : ℕ) :
    (F.rest n).bnd = F.ownP false ++ (F.links.map (·.e2) ++ F.links.map (·.e1)) := List.append_nil _

/-- What holds of the values at the slots, the first and the second ports of the links. -/
theorem glue_value {X : Diagram} {s : Bool} {p q : FLink → Port}
    (hX : X.bnd = F.ownP s ++ (F.links.map p ++ F.links.map q)) (hd : ds.length = F.links.length)
    {P : Port → ℕ → Prop} {u : ℕ → ℕ} {a b : Fin ds.length → ℕ}
    (h1 : ∀ i (hi : i < (F.own s).length), P ((F.ownP s)[i]'(by simpa [ownP] using hi)) (u i))
    (h2 : ∀ i : Fin ds.length, P (p (F.lk i)) (a i)) (h3 : ∀ i : Fin ds.length, P (q (F.lk i)) (b i))
    (i : ℕ) (hi : i < X.bnd.length) : P X.bnd[i] (glue (F.own s).length u (Diagram.slots a b) i) := by
  have ho : (F.ownP s).length = (F.own s).length := by simp [ownP]
  have hlen := congrArg List.length hX
  simp only [List.length_append, List.length_map, ho] at hlen
  simp only [hX]
  unfold glue
  split_ifs with c1
  · rw [List.getElem_append_left (by omega)]
    exact h1 i c1
  · rw [List.getElem_append_right (by omega)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c1)
    simp only [ho, Nat.add_sub_cancel_left]
    by_cases c2 : i < ds.length
    · have := h2 ⟨i, c2⟩
      simp only [lk] at this
      rw [List.getD_eq_getElem _ _ (hd ▸ c2)] at this
      rw [List.getElem_append_left (by simpa [← hd] using c2), List.getElem_map, slots_out c2]
      exact this
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c2)
      have c3 : i < ds.length := by omega
      have := h3 ⟨i, c3⟩
      simp only [lk] at this
      rw [List.getD_eq_getElem _ _ (hd ▸ c3)] at this
      rw [List.getElem_append_right (by simp [← hd]), List.getElem_map, slots_in c3]
      simp only [List.length_map, ← hd, Nat.add_sub_cancel_left]
      exact this

theorem sum_dims {N : ℕ} {β γ : Fin N → ℕ} (h : β = γ) (G : (Fin N → ℕ) → ℂ) :
    ∑ x : (i : Fin N) → Fin (β i), G (fun i => x i) = ∑ x : (i : Fin N) → Fin (γ i), G (fun i => x i) := by
  subst h; rfl

theorem sum_part {X : Diagram} {s : Bool} {j : ℕ} (hX : X.nodes = F.part n s j)
    (hw : X.wires = F.inner s) (E : Env) (σ : ℕ → ℕ) : X.eval E σ =
      ∑ x : (i : Fin (F.inner s).length) → Fin (E.dimv (F.base.portDim (F.inner s)[i].1)),
        X.prodAt E σ (ext0 fun i => x i) := by
  obtain ⟨N, W, o, i, b⟩ := X
  have hp := fun p (hp : F.base.boxed p.node = s) => portDim_part (p := p) hX hp
  simp only at hw
  subst hw
  rw [eval_prodAt]
  refine sum_dims (funext fun k => ?_) fun x => prodAt _ E σ (ext0 x)
  rw [wireDim_at k.2]
  exact congrArg E.dimv (hp _ (inner_mem.1 (List.getElem_mem k.2)).2)

/-- The entry at `n` copies: the outside's matrix times the product of the cells', traced. -/
theorem eval_cells (h : F.CellFit ds) (E : Env) (σ : ℕ → ℕ) (n : ℕ) : (F.famExpand n).eval E σ =
    ∑ a, ∑ b, F.restMat n E ds σ a b * mats n (F.cellMat n E ds σ) b a := by
  obtain ⟨f, R⟩ := exists_read h.1 n
  have hd : ds.length = F.links.length := by simp [← h.2.2.2.2.1]
  have hG := R.good h.1
  let A : (Fin (n + 1) → Vals E ds) → ((i : Fin (F.inner false).length) →
      Fin (E.dimv (F.base.portDim (F.inner false)[i].1))) → ℂ := fun s y =>
    (F.rest n).prodAt E (glue (F.own false).length (F.slotAt n σ false 0)
      (Diagram.slots (fun i => s 0 i) (fun i => s (Fin.last n) i))) (ext0 fun i => y i)
  let B : (Fin (n + 1) → Vals E ds) → (j : Fin n) → ((i : Fin (F.inner true).length) →
      Fin (E.dimv (F.base.portDim (F.inner true)[i].1))) → ℂ := fun s j z =>
    (F.cell n j).prodAt E (glue (F.own true).length (F.slotAt n σ true j)
      (Diagram.slots (fun i => s j.succ i) (fun i => s j.castSucc i))) (ext0 fun i => z i)
  have key : (F.famExpand n).eval E σ =
      ∑ x : (i : F.CWire n ds) → Fin (F.cDim n E ds i),
        A (F.cSplit n E ds x).1 (F.cSplit n E ds x).2.1 *
          ∏ j : Fin n, B (F.cSplit n E ds x).1 j ((F.cSplit n E ds x).2.2 j) := by
    refine eval_index hG E (fun i => (F.place n f (FWire.ends n (F.cKey n ds i)).1,
      F.place n f (FWire.ends n (F.cKey n ds i)).2)) ?_ (fun w => ?_) (F.cDim n E ds)
      (fun i => ?_) σ _ fun x g hw hb => ?_
    · rw [R.wires, List.length_map, length_cKey h]
    · rw [R.wires, List.mem_map]
      exact ⟨fun ⟨k, hk, e⟩ => by obtain ⟨i, rfl⟩ := (mem_cKey h k).1 hk; exact ⟨i, e⟩,
        fun ⟨i, e⟩ => ⟨_, (mem_cKey h _).2 ⟨i, rfl⟩, e⟩⟩
    · rw [R.dim_key h.1 ((mem_cKey h _).2 ⟨i, rfl⟩), cKey_dim h]
    · have hs : ∀ (s : Bool) (G : ℕ → DNode → ℂ), ((F.base.nodes.filter fun x =>
          F.base.boxed x.id == s).map fun x => ((cps n s).map fun j => G j x).prod).prod =
            ((cps n s).map fun j => ((F.base.nodes.filter fun x =>
              F.base.boxed x.id == s).map (G j)).prod).prod := by
        intro s G
        induction F.base.nodes.filter fun x => F.base.boxed x.id == s with
        | nil => simp
        | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, List.prod_map_mul]
      have hN : ((F.famExpand n).nodes.map fun x => val E id (x.node g)).prod =
          (((F.rest n).nodes.map fun x => val E id (x.node fun q => g (F.leg n f 0 q 0))).prod) *
            ((List.range n).map fun j => ((F.cell n j).nodes.map fun x =>
              val E id (x.node fun q => g (F.leg n f j q 0))).prod).prod := by
        have h2 := hs true fun j x => val E id ((F.copyOf n f j x).node g)
        simp only [node_part h, cps, Bool.false_eq_true, ite_false, ite_true, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h2
        rw [R.nodes, h.2.1]
        simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, rest, cell, part,
          List.map_map, Function.comp_def]
        rw [← h2, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
        clear h2 hs
        induction F.base.nodes with
        | nil => simp
        | cons x l ih =>
          rw [List.map_cons, List.prod_cons, ih]
          cases hx : F.base.boxed x.id <;>
            simp [hx, cps, node_part h, Function.comp_def] <;> ring
      rw [hN]
      congr 1
      · refine prod_eq_prodAt (rest_good h n) E (fun q => g (F.leg n f 0 q 0)) _ _
          (glue_value (P := fun q v => g (F.leg n f 0 q 0) = v) (rest_bnd n) hd
            (fun i hi => slot_value h R hb (by simp [cps]) hi) (fun i => ?_) fun i => ?_) fun i hi => ?_
        · have := (hw (.inr ⟨0, i⟩)).1
          simp [cKey, FWire.ends, place] at this
          exact this
        · have := (hw (.inr ⟨Fin.last n, i⟩)).2
          simp [cKey, FWire.ends, place] at this
          exact this
        · have := hw (.inl (.inl ⟨i, hi⟩))
          simp only [cKey, FWire.ends, place] at this
          have hi' : i < (F.inner false).length := hi
          simp only [ext0, hi', dite_true]
          exact this
      · rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < n := by simpa using h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        refine prod_eq_prodAt (cell_good h n j) E (fun q => g (F.leg n f j q 0)) _ _
          (glue_value (P := fun q v => g (F.leg n f j q 0) = v) (cell_bnd n j) hd
            (fun i hi => slot_value h R hb (by simpa [cps] using hj) hi) (fun i => ?_) fun i => ?_)
          fun i hi => ?_
        · have := (hw (.inr ⟨⟨j + 1, by omega⟩, i⟩)).1
          simp [cKey, FWire.ends, place] at this
          exact this
        · have := (hw (.inr ⟨⟨j, by omega⟩, i⟩)).2
          simp [cKey, FWire.ends, place, hj.ne] at this
          exact this
        · have := hw (.inl (.inr ⟨⟨j, hj⟩, ⟨i, hi⟩⟩))
          simp only [cKey, FWire.ends, place] at this
          have hi' : i < (F.inner true).length := hi
          simp only [ext0, hi', dite_true]
          exact this
  rw [key, (F.cSplit n E ds).sum_comp fun p => A p.1 p.2.1 * ∏ j : Fin n, B p.1 j (p.2.2 j),
    Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (sum_mats (F.cellMat n E ds σ) (F.restMat n E ds σ) n)
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · exact (sum_part rfl rfl _ _).symm
  · refine Eq.trans ?_ (Finset.prod_congr rfl fun j _ => (sum_part rfl rfl _ _).symm)
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ## The exchange -/

theorem bdims_fam (h : F.CellFit ds) (n : ℕ) : (F.famExpand n).bdims =
    (F.base.SL fun _ => n).map fun x => F.base.portDim (F.base.bnd.getD x.1 Port.dflt) := by
  obtain ⟨f, R⟩ := exists_read h.1 n
  unfold bdims
  rw [R.bnd]
  unfold slots
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨h1, h2⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
  have hq := List.getElem_mem h1
  simp only [Function.comp_apply, place]
  rw [List.getD_eq_getElem _ _ h1]
  refine (R.dim_at h.1 (mem_places_bnd hq) ?_ (by rw [one_bnd h.1 hq]; omega)).trans ?_
  · rw [h.1.2.1.legChain_bnd hq, nodeChain] at h2
    cases hb : F.base.boxed F.base.bnd[x.1].node with
    | true =>
      obtain ⟨b, hb', hx⟩ := List.any_eq_true.1 hb
      rw [h.1.2.1.nodeBoxes hb' (of_decide_eq_true hx)] at h2
      obtain ⟨i, hi, e⟩ : ∃ i < n, x.2 = [i] := by simpa [cidx] using h2
      rw [e]
      simpa [cps] using hi
    | false =>
      rw [h.1.2.1.nodeBoxes_out fun b hb' hx => by
        have : F.base.boxed F.base.bnd[x.1].node = true :=
          List.any_eq_true.2 ⟨b, hb', decide_eq_true hx⟩
        rw [hb] at this
        simp at this] at h2
      have e : x.2 = [] := by simpa [cidx] using h2
      simp [cps, e]
  · unfold legDim ixAt
    rw [List.isEmpty_iff.1 h.2.2.2.1]
    rfl

theorem slot_lt (h : F.CellFit ds) {E : Env} {σ : ℕ → ℕ} (hσ : (F.famExpand n).InRange E σ)
    {s : Bool} {j : ℕ} (hj : j ∈ cps n s) {i : ℕ} (hi : i < (F.own s).length) :
    F.slotAt n σ s j i < E.dimv (F.base.portDim ((F.ownP s)[i]'(by simpa [ownP] using hi))) := by
  have hk := List.idxOf_lt_length_iff.2 (slot_mem h hj hi)
  have hl : (F.famExpand n).bnd.length = (F.base.SL fun _ => n).length := by
    have := congrArg List.length (bdims_fam h n)
    simpa [bdims] using this
  have := hσ _ (hl ▸ hk)
  rw [bdims_fam h, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_idxOf] at this
  unfold slotAt ownP
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  exact this

theorem own_node {s : Bool} {i : ℕ} (hi : i < (F.own s).length) :
    F.base.boxed ((F.ownP s)[i]'(by simpa [ownP] using hi)).node = s := by
  unfold ownP
  rw [List.getElem_map]
  exact beq_iff_eq.1 (List.mem_filter.1 (List.getElem_mem hi)).2

theorem inRange_cell (h : F.CellFit ds) {E : Env} {σ : ℕ → ℕ} (hσ : (F.famExpand n).InRange E σ)
    {j : ℕ} (hj : j < n) (b a : Vals E ds) : (F.cell n j).InRange E
      (glue (F.own true).length (F.slotAt n σ true j) (Diagram.slots (fun i => b i) (fun i => a i))) := by
  have hd : ds.length = F.links.length := by simp [← h.2.2.2.2.1]
  have hp := fun (q : Port) (hq : F.base.boxed q.node = true) => portDim_part (X := F.cell n j) rfl hq
  intro i hi
  unfold bdims
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  refine glue_value (P := fun q v => v < E.dimv ((F.cell n j).portDim q)) (cell_bnd n j) hd
    (fun i hi => ?_) (fun i => ?_) (fun i => ?_) i hi
  · rw [hp _ (own_node hi)]
    exact slot_lt h hσ (by simpa [cps] using hj) hi
  · have hl := lk_mem h i.2
    rw [hp _ (h.1.2.2.2.1 _ hl).1, (h.2.2.2.2.2.1 _ hl).1, lk_dim h i.2]
    exact (b i).2
  · have hl := lk_mem h i.2
    rw [hp _ (h.1.2.2.2.1 _ hl).2.1, lk_dim h i.2]
    exact (a i).2

theorem inRange_rest (h : F.CellFit ds) {E : Env} {σ : ℕ → ℕ} (hσ : (F.famExpand n).InRange E σ)
    (a b : Vals E ds) : (F.rest n).InRange E
      (glue (F.own false).length (F.slotAt n σ false 0) (Diagram.slots (fun i => a i) (fun i => b i))) := by
  have hd : ds.length = F.links.length := by simp [← h.2.2.2.2.1]
  have hp := fun (q : Port) (hq : F.base.boxed q.node = false) => portDim_part (X := F.rest n) rfl hq
  intro i hi
  unfold bdims
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  refine glue_value (P := fun q v => v < E.dimv ((F.rest n).portDim q)) (rest_bnd n) hd
    (fun i hi => ?_) (fun i => ?_) (fun i => ?_) i hi
  · rw [hp _ (own_node hi)]
    exact slot_lt h hσ (by simp [cps]) hi
  · have hl := lk_mem h i.2
    rw [hp _ (h.1.2.2.2.1 _ hl).2.2.2, (h.2.2.2.2.2.1 _ hl).2.1, lk_dim h i.2]
    exact (a i).2
  · have hl := lk_mem h i.2
    rw [hp _ (h.1.2.2.2.1 _ hl).2.2.1, (h.2.2.2.2.2.1 _ hl).2.2, lk_dim h i.2]
    exact (b i).2

/-- The slots of the two families agree. -/
def SameSlots (A B : FamDiagram) : Prop :=
  A.base.bndData = B.base.bndData ∧ A.base.keySig = B.base.keySig ∧
    A.own true = B.own true ∧ A.own false = B.own false

instance (A B : FamDiagram) : Decidable (SameSlots A B) := by unfold SameSlots; infer_instance

/-- Equal cells and equal rests give equal families. -/
theorem cells_exchange {A B : FamDiagram} (hA : A.CellFit ds) (hB : B.CellFit ds)
    (hs : SameSlots A B) {E : Env} {n : ℕ} {r s a b : ℂ}
    (hc : ∀ j < n, DEqual E r (A.cell n j) s (B.cell n j))
    (hr : DEqual E a (A.rest n) b (B.rest n)) :
    DEqual E (a * r ^ n) (A.famExpand n) (b * s ^ n) (B.famExpand n) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hS := SL_congr h1 h2 fun _ => n
  obtain ⟨hl, hq⟩ := bndData_at h1
  have hslot : ∀ σ s, A.slotAt n σ s = B.slotAt n σ s := fun σ s => by
    unfold slotAt
    rw [hS]
    cases s <;> simp only [h3, h4]
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [bdims_fam hA, bdims_fam hB, hS]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨i2, -⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
    rw [List.getD_eq_getElem _ _ (hl ▸ i2), List.getD_eq_getElem _ _ i2, (hq _ (hl ▸ i2) i2).1]
  · have hm := mats_move (r := r) (s := s) (1 : Matrix (Vals E ds) (Vals E ds) ℂ) n
      (A.cellMat n E ds σ) (B.cellMat n E ds σ) fun j hj => by
        rw [Matrix.mul_one, Matrix.one_mul]
        ext u v
        have := (hc j hj).2 _ (inRange_cell hA hσ hj u v)
        simp only [cellMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [this, h3, hslot]
    rw [Matrix.mul_one, Matrix.one_mul] at hm
    rw [eval_cells hA, eval_cells hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 := congrFun (congrFun hm v) u
    simp only [Matrix.smul_apply, smul_eq_mul] at e1
    have e2 := hr.2 _ (inRange_rest hA hσ u v)
    have e3 : a * A.restMat n E ds σ u v = b * B.restMat n E ds σ u v := by
      simp only [restMat, Matrix.of_apply]
      rw [e2, h4, hslot]
    calc _ = (a * A.restMat n E ds σ u v) * (r ^ n * mats n (A.cellMat n E ds σ) v u) := by ring
      _ = _ := by rw [e1, e3]; ring

theorem part_const {s : Bool} (hp : F.ph.isEmpty) (n j : ℕ) : F.part n s j = F.part 0 s 0 := by
  unfold part ixAt
  rw [List.isEmpty_iff.1 hp]
  rfl

/-- `cells_exchange` from the networks of the cells and of the rests, at one dimension. -/
theorem cells_diagrams {A B : FamDiagram} (hA : A.CellFit ds) (hB : B.CellFit ds)
    (hs : SameSlots A B) (pA : A.ph.isEmpty) (pB : B.ph.isEmpty) (zA : A.base.legsZero)
    (zB : B.base.legsZero) {E : Env} (hE : ∀ x y, labDim E x = E.dimv y)
    (qA : (A.cell 0 0).portsOK) (qB : (B.cell 0 0).portsOK) (tA : (A.rest 0).portsOK)
    (tB : (B.rest 0).portsOK) {r s a b : ℂ}
    (hc : Equal E r ((A.cell 0 0).toNet (A.cell 0 0).bnd.length) s
      ((B.cell 0 0).toNet (A.cell 0 0).bnd.length))
    (hr : Equal E a ((A.rest 0).toNet (A.rest 0).bnd.length) b
      ((B.rest 0).toNet (A.rest 0).bnd.length)) (n : ℕ) :
    DEqual E (a * r ^ n) (A.famExpand n) (b * s ^ n) (B.famExpand n) := by
  have hz : ∀ {F : FamDiagram}, F.base.legsZero → ∀ (s : Bool) (X : Diagram),
      X.nodes = F.part 0 s 0 → X.legsZero := fun z s X hX x hx => by
    rw [hX] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact z y (List.mem_filter.1 hy).1
  have hd : A.links.length = B.links.length := by
    simpa using congrArg List.length (hA.2.2.2.2.1.trans hB.2.2.2.2.1.symm)
  have cc : ∀ {F : FamDiagram}, F.ph.isEmpty → ∀ n j, F.cell n j = F.cell 0 0 := fun hp n j => by
    unfold cell; rw [part_const hp]
  have cr : ∀ {F : FamDiagram}, F.ph.isEmpty → ∀ n, F.rest n = F.rest 0 := fun hp n => by
    unfold rest; rw [part_const hp]
  refine cells_exchange hA hB hs (fun j _ => ?_) ?_
  · rw [cc pA, cc pB]
    exact DEqual_of_toNet hE (hz zA true _ rfl) (hz zB true _ rfl)
      (by simp [cell_bnd, ownP, hs.2.2.1, hd]) le_rfl qA qB hc
  · rw [cr pA, cr pB]
    exact DEqual_of_toNet hE (hz zA false _ rfl) (hz zB false _ rfl)
      (by simp [rest_bnd, ownP, hs.2.2.2, hd]) le_rfl tA tB hr

end FamDiagram

end ArchytasZX
