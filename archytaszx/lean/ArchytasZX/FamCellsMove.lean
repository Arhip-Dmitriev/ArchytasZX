/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamCells
import ArchytasZX.StdCompose

/-!
# A diagram on the links moved through the copies

`X` goes from the links of `B` to the links of `A`, `Q` back with the outside's slots and the last
link ends. If a cell of `A` after `X` is `X` after a cell of `B`, the outside of `A` is `X` after
`Q` and the outside of `B` is `Q` after `X`, the two families are equal at every count
(`cells_move`). All legs have one dimension.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {X Y D₁ D₂ : Diagram} {E : Env}

/-- The entry read with the slots in another order. -/
theorem eval_rebnd (hX : X.Good) (hY : Y.Good) (hn : Y.nodes = X.nodes) (hw : Y.wires = X.wires)
    {σ σ' : ℕ → ℕ}
    (h : ∀ i (hi : i < X.bnd.length), ∃ j, Y.bnd[j]? = some X.bnd[i] ∧ σ' j = σ i) :
    Y.eval E σ' = X.eval E σ := by
  have hd : (fun j => E.dimv (Y.wireDim j)) = fun j => E.dimv (X.wireDim j) := by
    unfold wireDim portDim
    rw [hn, hw]
  unfold eval
  rw [hd, hw]
  refine sumOver_congr _ _ _ _ _ fun τ _ _ => ?_
  rw [hn]
  refine prod_eq_prodAt hX E (Y.value σ' τ) σ τ (fun i hi => ?_) fun j hj => ?_
  · obtain ⟨k, h1, h2⟩ := h i hi
    exact (value_bnd_at hY.nodup σ' τ h1).trans h2
  · have hj' : Y.wires[j]? = some X.wires[j] := by rw [hw]; exact List.getElem?_eq_getElem hj
    exact ⟨value_wire_at hY.nodup σ' τ hj' (.inl rfl), value_wire_at hY.nodup σ' τ hj' (.inr rfl)⟩

/-- The first two groups of slots exchanged. -/
theorem eval_swap (hX : X.Good) (hY : Y.Good) (hn : Y.nodes = X.nodes) (hw : Y.wires = X.wires)
    {O L K : List Port} (hx : X.bnd = O ++ (L ++ K)) (hy : Y.bnd = L ++ (O ++ K)) {l p : ℕ}
    (hl : L.length = l) (hp : O.length = p) (x u y : ℕ → ℕ) :
    Y.eval E (glue l x (glue p u y)) = X.eval E (glue p u (glue l x y)) := by
  subst hl hp
  refine eval_rebnd hX hY hn hw fun i hi => ?_
  rw [hx, List.length_append, List.length_append] at hi
  simp only [hx, hy]
  by_cases h1 : i < O.length
  · refine ⟨L.length + i, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left h1, List.getElem_append_left h1]
      exact List.getElem?_eq_getElem h1
    · simp [glue, h1]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    by_cases h2 : i < L.length
    · refine ⟨i, ?_, ?_⟩
      · rw [List.getElem?_append_left h2, List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left h2]
        exact List.getElem?_eq_getElem h2
      · simp [glue, h2]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
      have h3 : i < K.length := by omega
      refine ⟨L.length + (O.length + i), ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem h3
      · simp [glue]

theorem legsZero_seq {s : ℕ} (h₁ : D₁.legsZero) (h₂ : D₂.legsZero) : (seq s D₁ D₂).legsZero := by
  intro n hn
  rcases List.mem_append.1 hn with hn | hn
  · exact h₁ n hn
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    exact h₂ m hm

/-- The composite's entry as a sum over the values between. -/
theorem eval_seq_vals {s : ℕ} (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (z₁ : D₁.legsZero) (z₂ : D₂.legsZero) {ds : List ℕ} (hd : ∀ i (hi : i < ds.length), ds[i] = 0)
    (o₁ : D₁.outs.length = ds.length) (i₂ : D₂.ins.length = ds.length) {o : ℕ}
    (o₂ : D₂.outs.length = o) (σ : ℕ → ℕ) : (seq s D₁ D₂).eval E σ =
      ∑ y : (i : Fin ds.length) → Fin (E.dimv ds[i]),
        D₂.eval E (glue o σ (ext0 fun i => y i)) *
          D₁.eval E (glue ds.length (ext0 fun i => y i) fun l => σ (o + l)) := by
  subst o₂
  rw [eval_seq h₁ h₂ hs (by omega), o₁]
  refine sumOver_range_eq' _ (fun i : Fin ds.length => E.dimv ds[i]) (fun j => ?_) _
  have : (seq s D₁ D₂).wireDim j = 0 := by
    unfold wireDim
    cases (seq s D₁ D₂).wires[j.val]? with
    | none => rfl
    | some w => exact portDim_of_legsZero (legsZero_seq z₁ z₂) _
  rw [this]
  exact congrArg E.dimv (hd j j.2).symm

theorem inRange_zero (z : X.legsZero) {σ : ℕ → ℕ} (h : ∀ i < X.bnd.length, σ i < E.dimv 0) :
    X.InRange E σ := by
  intro i hi
  rw [bdims_of_legsZero z, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
  exact h i hi

theorem glue_glue (m p : ℕ) (x u y z : ℕ → ℕ) :
    glue (m + p) (glue m x (glue p u y)) z = glue m x (glue p u z) := by
  funext i
  unfold glue
  by_cases h1 : i < m
  · simp [h1, show i < m + p by omega]
  · by_cases h2 : i - m < p
    · simp [h1, h2, show i < m + p by omega]
    · simp [h1, h2, show ¬ i < m + p by omega, Nat.sub_sub]

theorem glue_left (m : ℕ) (x y z : ℕ → ℕ) : glue m (glue m x y) z = glue m x z := by
  funext i
  unfold glue
  split_ifs <;> rfl

theorem glue_add (m : ℕ) (x y : ℕ → ℕ) : (fun l => glue m x y (m + l)) = y := by
  funext l
  simp [glue]

theorem glue_add2 (m p : ℕ) (x u y : ℕ → ℕ) :
    (fun l => glue m x (glue p u y) (m + p + l)) = y := by
  funext l
  simp [glue, Nat.add_assoc]

end Diagram

namespace FamDiagram

open Diagram

variable (F : FamDiagram) (n : ℕ)

/-- Copy `j` of the boxes with the slots among the outputs. -/
def cellO (j : ℕ) : Diagram :=
  { F.cell n j with outs := F.links.map (·.l1) ++ F.ownP true, ins := F.links.map (·.l2) }

/-- Copy `j` of the boxes with the slots among the inputs. -/
def cellI (j : ℕ) : Diagram :=
  { F.cell n j with outs := F.links.map (·.l1), ins := F.ownP true ++ F.links.map (·.l2) }

/-- The outside with the slots among the inputs. -/
def restI : Diagram :=
  { F.rest n with outs := F.links.map (·.e2), ins := F.ownP false ++ F.links.map (·.e1) }

/-- `Q` with its first `p` inputs among the outputs. -/
def turn (Q : Diagram) (p : ℕ) : Diagram :=
  { Q with outs := Q.outs ++ Q.ins.take p, ins := Q.ins.drop p }

variable {F} {n} {ds : List ℕ}

theorem good_swap {X Y : Diagram} (hX : X.Good) (hn : Y.nodes = X.nodes) (hw : Y.wires = X.wires)
    (hb : Y.bnd.Perm X.bnd) : Y.Good := by
  refine ⟨hn ▸ hX.1, ?_⟩
  have e : Y.legs = X.legs := by unfold Diagram.legs; rw [hn]
  rw [e]
  refine List.Perm.trans ?_ hX.2
  unfold DBridge.ends
  rw [hw]
  exact hb.append_right _

theorem perm_mid (L O K : List Port) : (L ++ (O ++ K)).Perm (O ++ (L ++ K)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem part_zero (z : F.base.legsZero) {s : Bool} {j : ℕ} {X : Diagram}
    (hX : X.nodes = F.part n s j) : X.legsZero := fun x hx => by
  rw [hX] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact z y (List.mem_filter.1 hy).1

theorem ds_zero (h : F.CellFit ds) (z : F.base.legsZero) (i : ℕ) (hi : i < ds.length) :
    ds[i] = 0 := by
  have e := h.2.2.2.2.1
  subst e
  rw [List.getElem_map]
  exact portDim_of_legsZero z _

/-- What a diagram `X` on the links and a diagram `Q` for the outside satisfy. -/
def MoveFit (A B : FamDiagram) (X Q : Diagram) (s : ℕ) : Prop :=
  X.Good ∧ Q.Good ∧ X.legsZero ∧ Q.legsZero ∧ X.outs.length = A.links.length ∧
    X.ins.length = B.links.length ∧ Q.outs.length = B.links.length ∧
    Q.ins.length = (A.own false).length + A.links.length ∧
    (∀ x ∈ X.nodes, x.id < s) ∧ (∀ x ∈ Q.nodes, x.id < s) ∧ ∀ x ∈ B.base.nodes, x.id < s

instance (A B : FamDiagram) (X Q : Diagram) (s : ℕ) : Decidable (MoveFit A B X Q s) := by
  unfold MoveFit; infer_instance

/-- The matrix of `X`: rows the values on the links of `A`, columns those on the links of `B`. -/
noncomputable def moveMat (E : Env) (X : Diagram) (da db : List ℕ) :
    Matrix (Vals E da) (Vals E db) ℂ :=
  Matrix.of fun a c => X.eval E (Diagram.slots (fun i => a i) (fun i => c i))

/-- The matrix of `Q` at the slot values `u`. -/
noncomputable def backMat (E : Env) (Q : Diagram) (da db : List ℕ) (p : ℕ) (u : ℕ → ℕ) :
    Matrix (Vals E db) (Vals E da) ℂ :=
  Matrix.of fun c b => Q.eval E (glue db.length (ext0 fun i => c i) (glue p u (ext0 fun i => b i)))

/-- A diagram on the links that passes through the copies gives equal families. -/
theorem cells_move {A B : FamDiagram} {da db : List ℕ} (hA : A.CellFit da) (hB : B.CellFit db)
    (hs : SameSlots A B) (zA : A.base.legsZero) (zB : B.base.legsZero) {X Q : Diagram} {k : ℕ}
    (hm : MoveFit A B X Q k) {E : Env} {n : ℕ} {r s a b q : ℂ}
    (hc : ∀ j < n, DEqual E r (seq k X (A.cellO n j)) s (seq k (B.cellI n j) X))
    (h1 : DEqual E 1 (A.restI n) q (seq k Q X))
    (h2 : DEqual E (a * q) (seq k X (turn Q (A.own false).length)) b (B.restI n)) :
    DEqual E (a * r ^ n) (A.famExpand n) (b * s ^ n) (B.famExpand n) := by
  obtain ⟨gX, gQ, zX, zQ, xo, xi, qo, qi, sX, sQ, sB⟩ := hm
  obtain ⟨e1, e2, e3, e4⟩ := hs
  have hS := SL_congr e1 e2 fun _ => n
  obtain ⟨hl, hq⟩ := bndData_at e1
  have la : da.length = A.links.length := by simp [← hA.2.2.2.2.1]
  have lb : db.length = B.links.length := by simp [← hB.2.2.2.2.1]
  have za := ds_zero hA zA
  have zb := ds_zero hB zB
  have hslot : ∀ σ s, A.slotAt n σ s = B.slotAt n σ s := fun σ s => by
    unfold slotAt
    rw [hS]
    cases s <;> simp only [e3, e4]
  have oP : ∀ (F : FamDiagram) s, (F.ownP s).length = (F.own s).length := fun F s => by simp [ownP]
  have gO : ∀ j, (A.cellO n j).Good := fun j => good_swap (cell_good hA n j) rfl rfl (by
    rw [cell_bnd]
    simp only [Diagram.bnd, cellO, List.append_assoc]
    exact perm_mid _ _ _)
  have gI : ∀ j, (B.cellI n j).Good := fun j => good_swap (cell_good hB n j) rfl rfl (by
    rw [cell_bnd]
    exact perm_mid _ _ _)
  have gR : ∀ {F : FamDiagram} {ds : List ℕ}, F.CellFit ds → (F.restI n).Good := fun h =>
    good_swap (rest_good h n) rfl rfl (by rw [rest_bnd]; exact perm_mid _ _ _)
  have tb : (turn Q (A.own false).length).bnd = Q.bnd := by
    simp [turn, Diagram.bnd]
  have gT : (turn Q (A.own false).length).Good := good_swap gQ rfl rfl (by rw [tb])
  have zT : (turn Q (A.own false).length).legsZero := zQ
  have vz : ∀ {ds : List ℕ}, (∀ i (hi : i < ds.length), ds[i] = 0) → ∀ (y : Vals E ds) i,
      i < ds.length → ext0 (fun i => (y i : ℕ)) i < E.dimv 0 := fun hz y i hi => by
    unfold ext0
    rw [dif_pos hi]
    have := (y ⟨i, hi⟩).2
    simp only [Fin.getElem_fin, hz i hi] at this
    exact this
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [bdims_fam hA, bdims_fam hB, hS]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨i2, -⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
    rw [List.getD_eq_getElem _ _ (hl ▸ i2), List.getD_eq_getElem _ _ i2, (hq _ (hl ▸ i2) i2).1]
  have sl : ∀ {s : Bool} {j : ℕ}, j ∈ cps n s → ∀ i < (A.own s).length,
      A.slotAt n σ s j i < E.dimv 0 := fun hj i hi => by
    have := slot_lt hA hσ hj hi
    rwa [portDim_of_legsZero zA] at this
  have tri : ∀ {m p l : ℕ} {x u y : ℕ → ℕ}, (∀ i < m, x i < E.dimv 0) → (∀ i < p, u i < E.dimv 0) →
      (∀ i < l, y i < E.dimv 0) → ∀ i < m + (p + l), glue m x (glue p u y) i < E.dimv 0 := by
    intro m p l x u y hx hu hy i hi
    unfold glue
    split_ifs with c1 c2
    · exact hx i c1
    · exact hu _ c2
    · exact hy _ (by omega)
  -- a cell of `A` after `X` against `X` after a cell of `B`
  have hcell : ∀ j < n, r • (A.cellMat n E da σ j * moveMat E X da db) =
      s • (moveMat E X da db * B.cellMat n E db σ j) := by
    intro j hj
    ext b c
    have hj' : j ∈ cps n true := by simpa [cps] using hj
    have hv := (hc j hj).2 (glue da.length (ext0 fun i => b i) (glue (A.own true).length
      (A.slotAt n σ true j) (ext0 fun i => c i))) (inRange_zero
        (legsZero_seq zX (part_zero (F := A) (n := n) (s := true) (j := j) zA rfl)) fun i hi => by
          refine tri (vz za b) (sl hj') (vz zb c) i ?_
          simpa [Diagram.bnd, Diagram.seq, cellO, oP, la, lb, xi, Nat.add_assoc] using hi)
    rw [eval_seq_vals gX (gO j) sX zX (part_zero (F := A) (n := n) (s := true) (j := j) zA rfl) za
        (by omega) (by simp [cellO, la]) (o := da.length + (A.own true).length)
        (by simp [cellO, oP, la]),
      eval_seq_vals (gI j) gX (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact sB y (List.mem_filter.1 hy).1)
        (part_zero (F := B) (n := n) (s := true) (j := j) zB rfl) zX zb
        (by simp [cellI, lb]) (by omega) (o := da.length) (by omega)] at hv
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    refine Eq.trans ?_ (hv.trans ?_)
    · refine congrArg (r * ·) (Finset.sum_congr rfl fun y _ => ?_)
      rw [glue_glue, glue_add2]
      refine congrArg₂ (· * ·) ?_ rfl
      exact (eval_swap (cell_good hA n j) (gO j) rfl rfl (cell_bnd n j)
        (by simp [Diagram.bnd, cellO]) (by simp [la]) (oP _ _) _ _ _).symm
    · refine congrArg (s * ·) (Finset.sum_congr rfl fun y _ => ?_)
      rw [glue_left, glue_add]
      refine congrArg₂ (· * ·) rfl ?_
      rw [e3, hslot]
      exact eval_swap (cell_good hB n j) (gI j) rfl rfl (cell_bnd n j) rfl (by simp [lb]) (oP _ _) _ _ _
  have h0 : 0 ∈ cps n false := by simp [cps]
  let u := A.slotAt n σ false 0
  let p := (A.own false).length
  -- the outside of `A` is `X` after `Q`
  have hr1 : A.restMat n E da σ = q • (moveMat E X da db * backMat E Q da db p u) := by
    ext x y
    have hv := h1.2 (glue da.length (ext0 fun i => x i) (glue p u (ext0 fun i => y i)))
      (inRange_zero (part_zero (F := A) (n := n) (s := false) (j := 0) zA rfl) fun i hi => by
        refine tri (vz za x) (sl h0) (vz za y) i ?_
        simpa [Diagram.bnd, restI, oP, la, p, Nat.add_assoc] using hi)
    rw [eval_seq_vals gQ gX sQ zQ zX zb (by omega) (by omega) (o := da.length) (by omega),
      one_mul] at hv
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    refine Eq.trans ?_ (hv.trans ?_)
    · exact (eval_swap (rest_good hA n) (gR hA) rfl rfl (rest_bnd n) rfl (by simp [la]) (oP _ _)
        _ _ _).symm
    · refine congrArg (q * ·) (Finset.sum_congr rfl fun z _ => ?_)
      rw [glue_left, glue_add]
      rfl
  -- the outside of `B` is `Q` after `X`
  have hr2 : (a * q) • (backMat E Q da db p u * moveMat E X da db) = b • B.restMat n E db σ := by
    ext x y
    have hv := h2.2 (glue db.length (ext0 fun i => x i) (glue p u (ext0 fun i => y i)))
      (inRange_zero (legsZero_seq zX zT) fun i hi => by
        refine tri (vz zb x) (sl h0) (vz zb y) i ?_
        simpa [Diagram.bnd, Diagram.seq, turn, lb, xi, qo, qi, p, Nat.add_assoc] using hi)
    rw [eval_seq_vals gX gT sX zX zT za (by omega) (by simp [turn, qi, la])
      (o := db.length + p) (by simp [turn, qo, qi, lb, p])] at hv
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    refine Eq.trans ?_ (hv.trans ?_)
    · refine congrArg (a * q * ·) (Finset.sum_congr rfl fun z _ => ?_)
      rw [glue_glue, glue_add2]
      refine congrArg₂ (· * ·) ?_ rfl
      refine (eval_rebnd gQ gT rfl rfl fun i hi => ⟨i, ?_, rfl⟩).symm
      rw [tb]
      exact List.getElem?_eq_getElem hi
    · refine congrArg (b * ·) ?_
      show _ = (B.rest n).eval E _
      rw [show p = (B.own false).length from congrArg List.length e4, show u = B.slotAt n σ false 0 from
        congrFun (hslot σ false) 0]
      exact eval_swap (rest_good hB n) (gR hB) rfl rfl (rest_bnd n) rfl (by simp [lb]) (oP _ _) _ _ _
  have hmv := mats_move (moveMat E X da db) n (A.cellMat n E da σ) (B.cellMat n E db σ) hcell
  have tr : ∀ {S : Type} [Fintype S] (M N : Matrix S S ℂ),
      ∑ x, ∑ y, M x y * N y x = Matrix.trace (M * N) := fun M N => by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [eval_cells hA, eval_cells hB, tr, tr]
  calc a * r ^ n * Matrix.trace (A.restMat n E da σ * mats n (A.cellMat n E da σ))
      = a * q * Matrix.trace (backMat E Q da db p u *
          (r ^ n • (mats n (A.cellMat n E da σ) * moveMat E X da db))) := by
        rw [hr1, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm,
          Matrix.mul_assoc, Matrix.mul_smul, Matrix.trace_smul]
        simp only [smul_eq_mul]
        ring
    _ = s ^ n * Matrix.trace (((a * q) • (backMat E Q da db p u * moveMat E X da db)) *
          mats n (B.cellMat n E db σ)) := by
        rw [hmv, Matrix.mul_smul, Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul,
          Matrix.mul_assoc]
        simp only [smul_eq_mul]
        ring
    _ = _ := by
        rw [hr2, Matrix.smul_mul, Matrix.trace_smul]
        simp only [smul_eq_mul]
        ring

/-- `cells_move` from the networks of the three equations, the counts of their slots `o₁`, `o₂`,
`o₃`. -/
theorem move_diagrams {A B : FamDiagram} {da db : List ℕ} (hA : A.CellFit da) (hB : B.CellFit db)
    (hs : SameSlots A B) (pA : A.ph.isEmpty) (pB : B.ph.isEmpty) (zA : A.base.legsZero)
    (zB : B.base.legsZero) {X Q : Diagram} {k p o₁ o₂ o₃ : ℕ} (hm : MoveFit A B X Q k)
    (hp : (A.own false).length = p) {E : Env} (hE : ∀ x y, labDim E x = E.dimv y)
    (l₁ : (seq k X (A.cellO 0 0)).bnd.length = o₁ ∧ (seq k (B.cellI 0 0) X).bnd.length = o₁)
    (l₂ : (A.restI 0).bnd.length = o₂ ∧ (seq k Q X).bnd.length = o₂)
    (l₃ : (seq k X (turn Q p)).bnd.length = o₃ ∧ (B.restI 0).bnd.length = o₃)
    (q₁ : (seq k X (A.cellO 0 0)).portsOK) (q₁' : (seq k (B.cellI 0 0) X).portsOK)
    (q₂ : (A.restI 0).portsOK) (q₂' : (seq k Q X).portsOK)
    (q₃ : (seq k X (turn Q p)).portsOK) (q₃' : (B.restI 0).portsOK) {r s a b : ℂ}
    (h₁ : Equal E r ((seq k X (A.cellO 0 0)).toNet o₁) s ((seq k (B.cellI 0 0) X).toNet o₁))
    (h₂ : Equal E 1 ((A.restI 0).toNet o₂) 1 ((seq k Q X).toNet o₂))
    (h₃ : Equal E a ((seq k X (turn Q p)).toNet o₃) b ((B.restI 0).toNet o₃)) (n : ℕ) :
    DEqual E (a * r ^ n) (A.famExpand n) (b * s ^ n) (B.famExpand n) := by
  subst hp
  have zX := hm.2.2.1
  have zQ := hm.2.2.2.1
  have cO : ∀ j, A.cellO n j = A.cellO 0 0 := fun j => by
    unfold cellO cell; rw [part_const pA]
  have cI : ∀ j, B.cellI n j = B.cellI 0 0 := fun j => by
    unfold cellI cell; rw [part_const pB]
  have rI : ∀ {F : FamDiagram}, F.ph.isEmpty → F.restI n = F.restI 0 := fun hp => by
    unfold restI rest; rw [part_const hp]
  have zO : (A.cellO 0 0).legsZero := part_zero (F := A) (n := 0) (s := true) (j := 0) zA rfl
  have zI : (B.cellI 0 0).legsZero := part_zero (F := B) (n := 0) (s := true) (j := 0) zB rfl
  refine cells_move hA hB hs zA zB (q := 1) hm (fun j _ => ?_) ?_ ?_
  · rw [cO, cI]
    exact DEqual_of_toNet hE (legsZero_seq zX zO) (legsZero_seq zI zX) (l₁.1.trans l₁.2.symm)
      l₁.1.le q₁ q₁' h₁
  · rw [rI pA]
    exact DEqual_of_toNet hE (part_zero (F := A) (n := 0) (s := false) (j := 0) zA rfl)
      (legsZero_seq zQ zX) (l₂.1.trans l₂.2.symm) l₂.1.le q₂ q₂' h₂
  · rw [rI pB, mul_one]
    exact DEqual_of_toNet hE (legsZero_seq zX (show (turn Q _).legsZero from zQ))
      (part_zero (F := B) (n := 0) (s := false) (j := 0) zB rfl) (l₃.1.trans l₃.2.symm)
      l₃.1.le q₃ q₃' h₃

end FamDiagram

end ArchytasZX
