/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamCells
import ArchytasZX.ChainMeet

/-!
# Boxes whose phases read the copy index

The phase rows from `K` on read the copy: row `t` of copy `j` has the index `phx K R j t`, read in
`joinEnv` as row `t` of the environment of copy `j`. `cells_indexed`: two families with equal cells
at every copy index and equal rests are equal at every count.
-/

namespace ArchytasZX

/-- The index of row `i` at copy `j`: `R` rows per copy after the first `K`. -/
def phx (K R j i : ℕ) : ℕ := if i < K then i else i + R * j

/-- The rows below `K` of the environments `e`, then the next `R` rows of each `e j` in turn. -/
noncomputable def joinEnv (K R : ℕ) (e : ℕ → Env) : Env :=
  { e 0 with phase := fun i =>
      if i < K then (e 0).phase i else (e ((i - K) / R)).phase (K + (i - K) % R) }

theorem join_phase {K R : ℕ} {e : ℕ → Env} (hK : ∀ j, ∀ i < K, (e j).phase i = (e 0).phase i)
    (j : ℕ) {i : ℕ} (hi : i < K + R) : (joinEnv K R e).phase (phx K R j i) = (e j).phase i := by
  unfold joinEnv phx
  by_cases h : i < K
  · simp [h, hK j i h]
  · have h1 : ¬ i + R * j < K := fun h' => h (by omega)
    have h2 : i + R * j - K = i - K + R * j := by omega
    have h3 : i - K < R := by omega
    simp only [h, ite_false, h1, h2]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h3, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h3, Nat.zero_add, Nat.add_sub_cancel' (by omega)]

namespace FamDiagram

open Diagram

variable {F : FamDiagram} {ds : List ℕ}

/-- The family with the phase rows as written. -/
def plain (F : FamDiagram) : FamDiagram := { F with ph := [] }

/-- The phase index of each node at copy `j` is that of its row. -/
def Indexed (F : FamDiagram) (K R : ℕ) : Prop :=
  ∀ n j, F.base.nodes.map (fun x => ixAt n F.ph x.id j x.ph) =
    F.base.nodes.map fun x => phx K R j x.ph

theorem part_indexed {K R : ℕ} (h : F.Indexed K R) (n : ℕ) (s : Bool) (j : ℕ) (g : Port → ℕ) :
    (F.part n s j).map (·.node g) =
      ((F.plain.part 0 s 0).map (·.node g)).map (Node.reph (phx K R j)) := by
  have hx := List.map_inj_left.1 (h n j)
  unfold part
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun x hm => ?_
  have := hx x (List.mem_filter.1 hm).1
  simp only [Function.comp_apply, DNode.node, Node.reph, plain, this]
  rfl

theorem cell_reph {K R : ℕ} (h : F.Indexed K R) (n j o : ℕ) :
    (F.cell n j).toNet o = ((F.plain.cell 0 0).toNet o).reph (phx K R j) := by
  unfold toNet Net.reph
  have e : (F.cell n j).label o = (F.plain.cell 0 0).label o := rfl
  rw [e]
  exact congrArg (fun N => (⟨N, _, _⟩ : Net)) (part_indexed h n true j _)

theorem rest_reph {K R : ℕ} (h : F.Indexed K R) (n o : ℕ) :
    (F.rest n).toNet o = ((F.plain.rest 0).toNet o).reph (phx K R 0) := by
  unfold toNet Net.reph
  have e : (F.rest n).label o = (F.plain.rest 0).label o := rfl
  rw [e]
  exact congrArg (fun N => (⟨N, _, _⟩ : Net)) (part_indexed h n false 0 _)

theorem ports_cell (n j : ℕ) (h : (F.cell 0 0).portsOK) : (F.cell n j).portsOK := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h { y with ph := ixAt 0 F.ph y.id 0 y.ph } (List.mem_map_of_mem hy)

theorem ports_rest (n : ℕ) (h : (F.rest 0).portsOK) : (F.rest n).portsOK := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h { y with ph := ixAt 0 F.ph y.id 0 y.ph } (List.mem_map_of_mem hy)

/-- The nodes of the network are Z, X, F or I at one dimension, with phase rows below `P`. -/
def RowsBelow (P : ℕ) (A B : Net) : Prop :=
  (A.nodes ++ B.nodes).all (fun n => n.plainKind && n.dim == 0) = true ∧
    (A.nodes ++ B.nodes).all (fun n => decide (n.ph < P)) = true

instance (P : ℕ) (A B : Net) : Decidable (RowsBelow P A B) := by unfold RowsBelow; infer_instance

/-- `cells_exchange` from the networks of the cells at each copy index and of the rests. -/
theorem cells_indexed {A B : FamDiagram} {K R : ℕ} (hA : A.CellFit ds) (hB : B.CellFit ds)
    (hs : SameSlots A B) (iA : A.Indexed K R) (iB : B.Indexed K R) (zA : A.base.legsZero)
    (zB : B.base.legsZero) {e : ℕ → Env} (hE : ∀ x y, labDim (e 0) x = (e 0).dimv y)
    (hl : ∀ j x, labDim (e j) x = labDim (e 0) x) (hd : ∀ j x, (e j).dimv x = (e 0).dimv x)
    (hK : ∀ j, ∀ i < K, (e j).phase i = (e 0).phase i)
    (qA : (A.cell 0 0).portsOK) (qB : (B.cell 0 0).portsOK) (tA : (A.rest 0).portsOK)
    (tB : (B.rest 0).portsOK) {r s a b : ℂ} {o o' : ℕ} (ho : (A.cell 0 0).bnd.length = o)
    (ho' : (A.rest 0).bnd.length = o')
    (wc : RowsBelow (K + R) ((A.plain.cell 0 0).toNet o) ((B.plain.cell 0 0).toNet o))
    (wr : RowsBelow (K + R) ((A.plain.rest 0).toNet o') ((B.plain.rest 0).toNet o'))
    (hc : ∀ j, Equal (e j) r ((A.plain.cell 0 0).toNet o) s ((B.plain.cell 0 0).toNet o))
    (hr : Equal (e 0) a ((A.plain.rest 0).toNet o') b ((B.plain.rest 0).toNet o')) (n : ℕ) :
    DEqual (joinEnv K R e) (a * r ^ n) (A.famExpand n) (b * s ^ n) (B.famExpand n) := by
  have hz : ∀ {F : FamDiagram}, F.base.legsZero → ∀ (s : Bool) (j : ℕ) (X : Diagram),
      X.nodes = F.part n s j → X.legsZero := fun z s j X hX x hx => by
    rw [hX] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact z y (List.mem_filter.1 hy).1
  have hk : A.links.length = B.links.length := by
    simpa using congrArg List.length (hA.2.2.2.2.1.trans hB.2.2.2.2.1.symm)
  have hJ : ∀ x y, labDim (joinEnv K R e) x = (joinEnv K R e).dimv y := hE
  subst ho ho'
  refine cells_exchange hA hB hs (fun j _ => ?_) ?_
  · refine DEqual_of_toNet (X := A.cell n j) (Y := B.cell n j) hJ (hz zA true j _ rfl) (hz zB true j _ rfl)
      (by simp [cell_bnd, ownP, hs.2.2.1, hk]) (o := (A.cell 0 0).bnd.length) (by exact le_rfl)
      (ports_cell n j qA)
      (ports_cell n j qB) ?_
    rw [cell_reph iA, cell_reph iB]
    exact (hc j).reph _ (fun x => (hl j x).symm) wc.1 (hd j 0).symm (K + R) wc.2
      fun i hi => join_phase hK j hi
  · refine DEqual_of_toNet (X := A.rest n) (Y := B.rest n) hJ (hz zA false 0 _ rfl) (hz zB false 0 _ rfl)
      (by simp [rest_bnd, ownP, hs.2.2.2, hk]) (o := (A.rest 0).bnd.length) (by exact le_rfl)
      (ports_rest n tA)
      (ports_rest n tB) ?_
    rw [rest_reph iA, rest_reph iB]
    exact hr.reph _ (fun x => (hl 0 x).symm) wr.1 rfl (K + R) wr.2 fun i hi => join_phase hK 0 hi

end FamDiagram

end ArchytasZX
