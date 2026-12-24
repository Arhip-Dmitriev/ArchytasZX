/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdMeaning
import ArchytasZX.OrderKS
import ArchytasZX.CopyBridge
import ArchytasZX.ChainForm
import ArchytasZX.FamDraperExpand

/-!
# Boxed diagrams at every copy count as plain sums

`expandKs_sum`: the entry of the expansion is the sum over one value per wire and copy of the
product of the node entries over every node and copy. `SLs` lists the slots, `SL_box` in closed
form for one box holding the whole boundary.
-/

namespace ArchytasZX

open Finset

/-- `sumOver` over labels indexed by `ι` through `lab`. -/
theorem sumOver_index {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ → ℕ) (f : (ℕ → ℕ) → ℂ)
    (ls : List ℕ) (hnd : ls.Nodup) (lab : ι → ℕ) (hinj : Function.Injective lab)
    (hmem : ∀ l, l ∈ ls ↔ ∃ i, lab i = l) (b : ι → ℕ) (hb : ∀ i, d (lab i) = b i) (σ : ℕ → ℕ)
    (F : ((i : ι) → Fin (b i)) → ℂ)
    (hF : ∀ x τ, (∀ i, τ (lab i) = x i) → (∀ l ∉ ls, τ l = σ l) → f τ = F x) :
    sumOver d ls f σ = ∑ x : (i : ι) → Fin (b i), F x := by
  obtain rfl : b = fun i => d (lab i) := funext fun i => (hb i).symm
  have hex : ∀ k : Fin ls.length, ∃ i, lab i = ls[k] := fun k =>
    (hmem _).1 (List.getElem_mem k.2)
  choose e he using hex
  have hidx : ∀ i, ls.idxOf (lab i) < ls.length := fun i =>
    List.idxOf_lt_length_iff.2 ((hmem _).2 ⟨i, rfl⟩)
  let r : ι → Fin ls.length := fun i => ⟨ls.idxOf (lab i), hidx i⟩
  have hr : ∀ i, ls[r i] = lab i := fun i => List.getElem_idxOf (hidx i)
  have her : ∀ i, e (r i) = i := fun i => hinj ((he _).trans (hr i))
  have hre : ∀ k, r (e k) = k := fun k => by
    refine Fin.ext ((List.Nodup.getElem_inj_iff hnd (hi := (r (e k)).2) (hj := k.2)).1 ?_)
    exact (hr (e k)).trans (he k)
  rw [sumOver_labels d f ls hnd σ]
  refine Finset.sum_bij'
    (fun x _ => fun i => (⟨x (r i), (x (r i)).2.trans_eq (congrArg d (hr i))⟩ : Fin (d (lab i))))
    (fun y _ => fun k => (⟨y (e k), (y (e k)).2.trans_eq (congrArg d (he k))⟩ : Fin (d ls[k])))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun y _ => ?_)
    fun x _ => ?_
  · funext k
    have key : ∀ k', k' = k → (x k').val = (x k).val := by rintro k' rfl; rfl
    exact Fin.ext (key _ (hre k))
  · funext i
    have key : ∀ i', i' = i → (y i').val = (y i).val := by rintro i' rfl; rfl
    exact Fin.ext (key _ (her i))
  · refine hF _ _ (fun i => ?_) fun l hl => ?_
    · unfold onLabels
      rw [dite_eq_left (hidx i)]
    · unfold onLabels
      rw [dite_eq_right fun h => hl (List.idxOf_lt_length_iff.1 h)]

/-- One copy number below `ks m` for each `m` in `c`, outermost box first. -/
def Copies (ks : ℕ → ℕ) (c : List ℕ) : Type := {t : List ℕ // t ∈ cidx ks c}

instance (ks : ℕ → ℕ) (c : List ℕ) : Fintype (Copies ks c) :=
  Fintype.subtype (cidx ks c).toFinset fun _ => List.mem_toFinset

instance (ks : ℕ → ℕ) (c : List ℕ) : DecidableEq (Copies ks c) :=
  inferInstanceAs (DecidableEq {t : List ℕ // t ∈ cidx ks c})

theorem prod_map_copies (ks : ℕ → ℕ) (c : List ℕ) (f : List ℕ → ℂ) :
    ((cidx ks c).map f).prod = ∏ t : Copies ks c, f t.1 := by
  rw [← List.prod_toFinset f (cidx_nodup ks c)]
  exact Finset.prod_subtype (cidx ks c).toFinset (fun x => List.mem_toFinset) f

theorem prod_map_fin {α : Type} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ n : Fin l.length, f l[n] := by
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem val_map (E : Env) (ν : ℕ → ℕ) (n : Node) :
    val E ν n = val E id ⟨n.kind, n.outs.map ν, n.ins.map ν, n.dim, n.ph⟩ := by
  simp only [val, List.map_id]

namespace Diagram

variable (D : Diagram)

/-- A wire with a copy index of the boxes around it. -/
abbrev WireCopy (ks : ℕ → ℕ) : Type :=
  Σ j : Fin D.wires.length, Copies ks (D.legChain D.wires[j].1)

/-- The wire values `x` as a function of wire and copy, `0` elsewhere. -/
def wireVals {ks : ℕ → ℕ} {b : D.WireCopy ks → ℕ} (x : (w : D.WireCopy ks) → Fin (b w)) (j : ℕ)
    (t : List ℕ) : ℕ :=
  if h : ∃ hj : j < D.wires.length, t ∈ cidx ks (D.legChain D.wires[j].1) then
    x ⟨⟨j, h.1⟩, ⟨t, h.2⟩⟩ else 0

/-- Copy `t` of the port `p`: copy `t` of its slot or of its wire. -/
def copyVal (σ x : ℕ → List ℕ → ℕ) (p : Port) (t : List ℕ) : ℕ :=
  D.value (fun i => σ i t) (fun j => x j t) p

/-- Copy `t` of the node `n`, its legs at the values `v`. A leg whose wire is in more boxes than
`n` is one leg per further copy `s`. -/
def copyNode (ks : ℕ → ℕ) (n : DNode) (t : List ℕ) (v : Port → List ℕ → ℕ) : Node :=
  let legs := fun (out : Bool) (len : ℕ) => (List.range len).flatMap fun i =>
    (rcidx ks (D.tail ⟨n.id, out, i⟩)).map fun s => v ⟨n.id, out, i⟩ (t ++ s)
  ⟨n.kind, legs true n.outs.length, legs false n.ins.length, n.dim, n.ph⟩

variable {D}

theorem wireVals_at {ks : ℕ → ℕ} {b : D.WireCopy ks → ℕ} (x : (w : D.WireCopy ks) → Fin (b w))
    (j : ℕ) (hj : j < D.wires.length) (t : List ℕ) (ht : t ∈ cidx ks (D.legChain D.wires[j].1)) :
    D.wireVals x j t = x ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := by
  unfold wireVals
  rw [dite_eq_left ⟨hj, ht⟩]

theorem pv_copyVal (hW : WF D) (ks : ℕ → ℕ) {b : D.WireCopy ks → ℕ}
    (x : (w : D.WireCopy ks) → Fin (b w)) (σ : ℕ → List ℕ → ℕ) (τ : ℕ → ℕ)
    (hx : ∀ w : D.WireCopy ks, τ (dlab D.wires[w.1].1 w.2.1) = x w)
    (hσ : ∀ i t, τ (slab i t) = σ i t) {p : Port} (hp : p ∈ D.legs) {t : List ℕ}
    (ht : t ∈ cidx ks (D.legChain p)) :
    D.pv ks τ (dlab p t) = D.copyVal σ (D.wireVals x) p t := by
  have hall := hW.perm.nodup_iff.2 (legs_nodup_of D hW.ids)
  have h12 : (D.wires.map (·.1) ++ D.wires.map (·.2)).Nodup := by
    rw [← List.append_assoc] at hall
    exact (List.nodup_append.1 hall).1
  have h3 : D.bnd.Nodup := (List.nodup_append.1 (List.nodup_append.1 hall).2.1).2.1
  unfold copyVal
  rcases List.mem_append.1 (hW.perm.symm.subset hp) with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    rw [pv_w1 hW ks τ hw ht, value_wire D h12 (wire_not_bnd hW hw).1 _ _ j hj (.inl rfl),
      wireVals_at x j hj t ht]
    exact hx ⟨⟨j, hj⟩, ⟨t, ht⟩⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
      have ht' : t ∈ cidx ks (D.legChain D.wires[j].1) := by rw [legChain_wire hW hw]; exact ht
      rw [pv_w2 hW ks τ hw ht, value_wire D h12 (wire_not_bnd hW hw).2.1 _ _ j hj (.inr rfl),
        wireVals_at x j hj t ht']
      exact hx ⟨⟨j, hj⟩, ⟨t, ht'⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
      rw [pv_bnd hW ks τ hi ht, value_bnd D h3 _ _ i hi]
      exact hσ i t

/-- The digit sum as a sum over one value per wire and copy. -/
theorem evalD_sum (hW : WF D) (E : Env) (ks : ℕ → ℕ) (σ : ℕ → List ℕ → ℕ)
    (hσ : ∀ i (hi : i < D.bnd.length), ∀ t ∈ cidx ks (D.legChain D.bnd[i]),
      σ i t < E.dimv (D.portDim D.bnd[i])) :
    D.evalD E ks σ = ∑ x : (w : D.WireCopy ks) → Fin (E.dimv (D.wireDim w.1)),
      ∏ n : Fin D.nodes.length, ∏ t : Copies ks (D.nodeChain D.nodes[n].id),
        val E id (D.copyNode ks D.nodes[n] t.1 (D.copyVal σ (D.wireVals x))) := by
  have hnd := (dlabs_perm hW ks).nodup_iff.1 (dlabs_nodup D ks (legs_nodup_of D hW.ids))
  have hall := hW.perm.nodup_iff.2 (legs_nodup_of D hW.ids)
  have h1 : (D.wires.map (·.1)).Nodup := (List.nodup_append.1 hall).1
  rw [evalD_pin hW E ks σ hσ]
  refine sumOver_index _ _ _ (List.nodup_append.1 hnd).1
    (fun w : D.WireCopy ks => dlab D.wires[w.1].1 w.2.1) ?_ (fun l => ?_) _ (fun w => ?_) _ _ ?_
  · rintro ⟨j, t, ht⟩ ⟨j', t', ht'⟩ h
    obtain ⟨hp, hte⟩ := dlab_inj h
    simp only at hp hte
    have hj : j = j' := by
      refine Fin.ext ((List.Nodup.getElem_inj_iff h1 (i := j) (j := j') (hi := by simp)
        (hj := by simp)).1 ?_)
      simpa using hp
    subst hj hte
    rfl
  · rw [mem_wdl]
    constructor
    · rintro ⟨w, hw, t, ht, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
      exact ⟨⟨⟨j, hj⟩, ⟨t, ht⟩⟩, rfl⟩
    · rintro ⟨⟨j, t, ht⟩, rfl⟩
      exact ⟨_, List.getElem_mem j.2, t, ht, rfl⟩
  · simp only [dport_dlab]
    congr 1
    simp [wireDim]
  · intro x τ hx hr
    have hs : ∀ i t, τ (slab i t) = σ i t := fun i t => by
      rw [hr _ fun h => ?_, slotsD_slab]
      obtain ⟨w, -, u, -, e⟩ := (D.mem_wdl ks _).1 h
      exact dlab_ne_slab _ u i t e.symm
    show D.prodD E ks (D.pv ks τ) = _
    unfold prodD
    rw [prod_map_fin]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [prod_map_copies]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hn : D.nodes[n] ∈ D.nodes := List.getElem_mem n.2
    have hl : ∀ (out : Bool) (i : ℕ), (⟨D.nodes[n].id, out, i⟩ : Port) ∈ D.nodes[n].legs →
        ((rcidx ks (D.tail ⟨D.nodes[n].id, out, i⟩)).map fun s =>
          dlab ⟨D.nodes[n].id, out, i⟩ (t.1 ++ s)).map (D.pv ks τ) =
        (rcidx ks (D.tail ⟨D.nodes[n].id, out, i⟩)).map fun s =>
          D.copyVal σ (D.wireVals x) ⟨D.nodes[n].id, out, i⟩ (t.1 ++ s) := by
      intro out i hp
      rw [List.map_map]
      refine List.map_congr_left fun s hs' => ?_
      refine pv_copyVal hW ks x σ τ hx hs (List.mem_flatMap.2 ⟨_, hn, hp⟩) ?_
      exact mem_cidx_append ks _ _ _ _ t.2 ((mem_rcidx ks _ _).1 hs')
    rw [val_map]
    unfold dnode copyNode
    simp only [List.map_flatMap]
    congr 2
    · exact List.flatMap_congr fun i hi => hl true i (by
        simpa [DNode.legs] using hi)
    · exact List.flatMap_congr fun i hi => hl false i (by
        simpa [DNode.legs] using hi)

/-- Every slot value within its dimension, at each copy. -/
theorem readKs_lt (hW : WF D) (sg : List (List ℕ × List ℕ)) (E : Env) (σ : ℕ → ℕ)
    (hσ : (D.expandKs sg E.mult).InRange E σ) (i : ℕ) (hi : i < D.bnd.length) (t : List ℕ)
    (ht : t ∈ cidx E.mult (D.legChain D.bnd[i])) :
    D.readKs sg E.mult σ i t < E.dimv (D.portDim D.bnd[i]) := by
  have hm : (i, t) ∈ D.SLs sg E.mult :=
    (SLs_perm sg E.mult).mem_iff.2 ((mem_SDom D E.mult (i, t)).2 ⟨hi, ht⟩)
  have hk := List.idxOf_lt_length_of_mem hm
  have hlen : (D.expandKs sg E.mult).bnd.length = (D.SLs sg E.mult).length := by
    have := congrArg List.length (bdims_expandKs hW sg E.mult)
    simpa [bdims] using this
  have h := hσ _ (hlen ▸ hk)
  rw [bdims_expandKs hW sg E.mult, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_idxOf hk, List.getD_eq_getElem _ _ hi] at h
  exact h

/-- The entry of the expansion in the key order of `sg`. -/
theorem expandKs_sum (hW : WF D) (sg : List (List ℕ × List ℕ)) (E : Env) (σ : ℕ → ℕ)
    (hσ : (D.expandKs sg E.mult).InRange E σ) :
    (D.expandKs sg E.mult).eval E σ =
      ∑ x : (w : D.WireCopy E.mult) → Fin (E.dimv (D.wireDim w.1)),
        ∏ n : Fin D.nodes.length, ∏ t : Copies E.mult (D.nodeChain D.nodes[n].id),
          val E id (D.copyNode E.mult D.nodes[n] t.1
            (D.copyVal (fun i t => σ ((D.SLs sg E.mult).idxOf (i, t))) (D.wireVals x))) :=
  (eval_expandKs_evalD hW sg E σ hσ).trans
    (evalD_sum hW E E.mult _ fun i hi t ht => readKs_lt hW sg E σ hσ i hi t ht)

theorem sorted_SLs (D : Diagram) (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) :
    (D.SLs sg ks).Pairwise fun x y => lexLe (keyOf (sg.getD x.1 ([], [])) x.1 x.2)
      (keyOf (sg.getD y.1 ([], [])) y.1 y.2) = true := by
  let k : ℕ × List ℕ → List ℕ := fun x => keyOf (sg.getD x.1 ([], [])) x.1 x.2
  have : Std.Total (fun a b : ℕ × List ℕ => lexLe (k a) (k b) = true) :=
    ⟨fun a b => FamDraper.lexLe_total (k a) (k b)⟩
  have : IsTrans _ (fun a b : ℕ × List ℕ => lexLe (k a) (k b) = true) :=
    ⟨fun a b c => FamDraper.lexLe_trans (k a) (k b) (k c)⟩
  exact List.pairwise_insertionSort (fun a b : ℕ × List ℕ => lexLe (k a) (k b) = true) _

/-! ## The slot order for one box holding the whole boundary -/

section box

variable {b : DBox}

theorem nodeBoxes_one (hb : D.boxes = [b]) (hp : b.parent = none) {x : ℕ} (hx : x ∈ b.nodes) :
    D.nodeBoxes x = [b] := by
  simp [nodeBoxes, hb, walk, hx, hp]

theorem portBoxes_one (hb : D.boxes = [b]) (hq : b.ports = []) (p : Port) :
    D.portBoxes p = [] := by
  simp [portBoxes, hb, walk, hq]

theorem closes_one (hb : D.boxes = [b]) (hp : b.parent = none) (hq : b.ports = []) (i : ℕ)
    (hi : (D.bnd.getD i Port.dflt).node ∈ b.nodes) :
    D.closes i 0 = decide (D.mpB b (decide (i < D.outs.length)) = i) := by
  unfold closes
  simp only [nodeBoxes_one hb hp hi, portBoxes_one hb hq, List.length_singleton, List.isEmpty_nil,
    List.getD_cons_zero, Nat.zero_add, decide_true, Bool.true_and, Bool.true_or, Bool.and_true]

/-- The key of a slot copy: its side's first slot, the copy, then the slot unless first. -/
theorem key_box (hb : D.boxes = [b]) (hp : b.parent = none) (hq : b.ports = [])
    (hin : ∀ p ∈ D.bnd, p.node ∈ b.nodes) (i j : ℕ) (hi : i < D.bnd.length) :
    keyOf (D.keySig.getD i ([], [])) i [j] =
      let m := if i < D.outs.length then 0 else D.outs.length
      if i = m then [m, j] else [m, j, i] := by
  have hn : ∀ s < D.bnd.length, (D.bnd.getD s Port.dflt).node ∈ b.nodes := fun s hs => by
    rw [List.getD_eq_getElem _ _ hs]; exact hin _ (List.getElem_mem hs)
  have hm : D.mpB b (decide (i < D.outs.length)) =
      if i < D.outs.length then 0 else D.outs.length := by
    have hl : D.bnd.length = D.outs.length + D.ins.length := by simp [bnd]
    unfold mpB
    have hf : (List.range D.bnd.length).filter (fun s =>
        decide (decide (s < D.outs.length) = decide (i < D.outs.length)) &&
          decide ((D.bnd.getD s Port.dflt).node ∈ b.nodes)) =
        (List.range D.bnd.length).filter fun s =>
          decide (decide (s < D.outs.length) = decide (i < D.outs.length)) := by
      refine List.filter_congr fun s hs => ?_
      rw [decide_eq_true (hn s (List.mem_range.1 hs)), Bool.and_true]
    rw [hf]
    split_ifs with h
    · obtain ⟨r, hr⟩ : ∃ r, D.bnd.length = r + 1 := ⟨D.bnd.length - 1, by omega⟩
      rw [hr, List.range_succ_eq_map, List.filter_cons_of_pos (by simp; omega)]
      rfl
    · rw [hl, List.range_add, List.filter_append, List.filter_eq_nil_iff.2 (by simp; omega),
        List.nil_append]
      obtain ⟨r, hr⟩ : ∃ r, D.ins.length = r + 1 := ⟨D.ins.length - 1, by omega⟩
      rw [hr, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp; omega)]
      rfl
  have hs : D.keySig.getD i ([], []) = D.slotSig i := by
    simp [keySig, List.getD_eq_getElem?_getD, hi]
  rw [hs]
  unfold slotSig
  simp only [nodeBoxes_one hb hp (hn i hi), portBoxes_one hb hq, List.map_cons, List.map_nil,
    List.length_singleton, show List.range 1 = [0] from rfl, List.findIdx_cons, List.findIdx_nil,
    closes_one hb hp hq i (hn i hi), hm]
  set m := if i < D.outs.length then 0 else D.outs.length
  by_cases h : i = m
  · rw [← h]
    simp [keyOf]
  · have h' : ¬ m = i := fun e => h e.symm
    simp [keyOf, h, h']

/-- Outputs copy by copy, then inputs copy by copy. -/
theorem SL_box (hb : D.boxes = [b]) (hp : b.parent = none) (hq : b.ports = [])
    (hin : ∀ p ∈ D.bnd, p.node ∈ b.nodes) (ks : ℕ → ℕ) : D.SL ks =
      ((List.range (ks b.mult)).flatMap fun j => (List.range D.outs.length).map fun i => (i, [j])) ++
        (List.range (ks b.mult)).flatMap fun j =>
          (List.range D.ins.length).map fun i => (D.outs.length + i, [j]) := by
  have hl : D.bnd.length = D.outs.length + D.ins.length := by simp [bnd]
  have ht : ∀ p ∈ D.bnd, D.nodeChain p.node = [b.mult] := fun p hp' => by
    simp [nodeChain, nodeBoxes_one hb hp (hin p hp')]
  have ht : ∀ p ∈ D.bnd, D.legChain p = [b.mult] := fun p hp' => by
    unfold legChain tail
    cases h : D.partner p with
    | none => simp [ht p hp', portBoxes_one hb hq]
    | some r =>
      have : (D.nodeChain r.node).length ≤ 1 := by
        unfold nodeChain nodeBoxes
        rw [hb]
        simp only [List.length_singleton, walk, List.length_map]
        split <;> simp
      simp only [ht p hp', List.length_singleton]
      rw [ite_eq_right (by omega), List.append_nil]
  have hS : D.SDom ks = (List.range D.bnd.length).flatMap fun i =>
      (List.range (ks b.mult)).map fun j => (i, [j]) := by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [ht _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
    rw [show cidx ks [b.mult] = (List.range (ks b.mult)).map fun j => [j] by
      rw [List.map_eq_flatMap]; rfl, List.map_map]
    rfl
  unfold SL
  refine FamDraper.sort_eq (fun x : ℕ × List ℕ => keyOf (D.keySig.getD x.1 ([], [])) x.1 x.2) _ _
    ?_ ?_ ?_
  · rw [hS, hl, List.range_add, List.flatMap_append, List.flatMap_map]
    exact (flatMap_swap _ _ _).append (flatMap_swap _ _ _)
  · have hk : ∀ i j, i < D.bnd.length → _ := fun i j hi => key_box hb hp hq hin i j hi
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => ?_, (List.pairwise_lt_range (n := ks b.mult)).imp fun {j j'} hj x hx y hy => ?_⟩
      · rw [List.pairwise_map]
        refine (List.pairwise_lt_range (n := D.outs.length)).imp_of_mem fun {i i'} h h' hi => ?_
        rw [List.mem_range] at h h'
        rw [hk i j (by omega), hk i' j (by omega)]
        simp only [h, h', ite_true]
        split_ifs <;> simp [lexLe] <;> omega
      · obtain ⟨i, h, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i', h', rfl⟩ := List.mem_map.1 hy
        rw [List.mem_range] at h h'
        rw [hk i j (by omega), hk i' j' (by omega)]
        simp only [h, h', ite_true]
        split_ifs <;> simp [lexLe, hj]
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => ?_, (List.pairwise_lt_range (n := ks b.mult)).imp fun {j j'} hj x hx y hy => ?_⟩
      · rw [List.pairwise_map]
        refine (List.pairwise_lt_range (n := D.ins.length)).imp_of_mem fun {i i'} h h' hi => ?_
        rw [List.mem_range] at h h'
        rw [hk _ j (by omega), hk _ j (by omega)]
        have e : ∀ i, ¬ D.outs.length + i < D.outs.length := fun i => by omega
        simp only [e, ite_false]
        split_ifs <;> simp [lexLe] <;> omega
      · obtain ⟨i, h, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i', h', rfl⟩ := List.mem_map.1 hy
        rw [List.mem_range] at h h'
        rw [hk _ j (by omega), hk _ j' (by omega)]
        have e : ∀ i, ¬ D.outs.length + i < D.outs.length := fun i => by omega
        simp only [e, ite_false]
        split_ifs <;> simp [lexLe, hj]
    · intro x hx y hy
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j', -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨i, h, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i', h', rfl⟩ := List.mem_map.1 hy
      rw [List.mem_range] at h h'
      rw [hk _ j (by omega), hk _ j' (by omega)]
      have e : ¬ D.outs.length + i' < D.outs.length := by omega
      have h0 : 0 < D.outs.length := by omega
      simp only [e, h, ite_false, ite_true]
      split_ifs <;> simp [lexLe, h0]
  · intro x hx y hy h
    rw [hS] at hx hy
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i', hi', hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j', -, rfl⟩ := List.mem_map.1 hy
    simp only at h
    rw [key_box hb hp hq hin i j (List.mem_range.1 hi),
      key_box hb hp hq hin i' j' (List.mem_range.1 hi')] at h
    simp only at h
    split_ifs at h <;> simp_all

end box

end Diagram

end ArchytasZX
