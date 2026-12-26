/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamCells
import ArchytasZX.FuseB

/-!
# Spiders with a leg per copy as chains

`Diagram.cut D c r` is the diagram `D` with one box, each wire that runs into the box taken off its
outside spider: the spider keeps one leg, an end of a link, every copy of the box gets a spider
on the link that holds the wire (`knot`), and the other end is a spider without outputs (`cap`).
`cut_diagrams`: `D` at `n` copies is `D.cut c r` at `n` copies, at every `n`.
-/

namespace ArchytasZX

open Finset

/-! ## One spider -/

/-- Spiders fused one by one along a chain. -/
theorem chain_fold {d : ℕ} {T : List ℕ → ℂ} {S : List ℕ → ℕ → ℂ}
    (hT : ∀ a b : List ℕ, a.Perm b → T a = T b)
    (hS : ∀ C C' : List ℕ, ∑ j : Fin d, T ((j : ℕ) :: C) * S C' j = T (C ++ C')) (n : ℕ) :
    ∀ (v : ℕ → ℕ) (C : List ℕ), ∑ s : Fin (n + 1) → Fin d, T ((s 0 : ℕ) :: C) *
      ((∏ j : Fin n, S [(s j.succ : ℕ), v j] (s j.castSucc)) * S [] (s (Fin.last n))) =
        T ((List.range n).map v ++ C) := by
  induction n with
  | zero =>
    intro v C
    rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
    have := hS C []
    simpa using this
  | succ n ih =>
    intro v C
    rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have h := ih (fun j => v (j + 1)) (v 0 :: C)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (h.trans (hT _ _ ?_))
    · have e := hS C [(s 0 : ℕ), v 0]
      rw [hT (C ++ [(s 0 : ℕ), v 0]) ((s 0 : ℕ) :: v 0 :: C) List.perm_append_comm] at e
      rw [← e, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
        ← Fin.succ_last, ← Fin.succ_castSucc, Fin.val_zero, Fin.val_succ]
      ring
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact List.perm_middle

/-- A Z or X spider with a leg per copy is a chain of spiders from its leg. -/
theorem spider_fold (E : Env) (hφ : ∀ t, E.phase 0 t = 0) {K : Kind} (hK : K = .Z ∨ K = .X)
    (A B I : List ℕ) (dz ph n : ℕ) {d : ℕ} (hd : E.dimv dz = d) (v : ℕ → ℕ) :
    ∑ s : Fin (n + 1) → Fin d, val E id ⟨K, A ++ (s 0 : ℕ) :: B, I, dz, ph⟩ *
      ((∏ j : Fin n, val E id ⟨K, [(s j.succ : ℕ), v j], [(s j.castSucc : ℕ)], dz, 0⟩) *
        val E id ⟨K, [], [(s (Fin.last n) : ℕ)], dz, 0⟩) =
      val E id ⟨K, A ++ ((List.range n).map v ++ B), I, dz, ph⟩ := by
  subst hd
  have h0 : ∀ φ : ℕ → ℝ, ∀ k, ex (φ k) = ex (φ k) * ex (E.phase 0 k) := fun φ k => by
    rw [hφ, ex_zero, mul_one]
  have hp : ∀ (x : ℕ) (C : List ℕ), (A ++ x :: (C ++ B)).Perm (x :: (A ++ C ++ B)) := fun x C => by
    rw [List.append_assoc]; exact List.perm_middle
  rcases hK with rfl | rfl
  · have := chain_fold (d := E.dimv dz) (T := fun C => val E id ⟨.Z, A ++ (C ++ B), I, dz, ph⟩)
      (S := fun C j => val E id ⟨.Z, C, [j], dz, 0⟩) (fun a b h => ?_) (fun C C' => ?_) n v []
    · simpa using this
    · simp only [val, List.map_id]
      exact tZ_perm _ _ _ _ (((h.append_right B).append_left A).append_right I)
    · simp only [val, List.map_id, List.map_cons, List.map_nil, List.cons_append]
      rw [Fin.sum_univ_eq_sum_range (fun j => tZ (E.dimv dz) (E.phase ph) (A ++ j :: (C ++ B) ++ I) *
        tZ (E.dimv dz) (E.phase 0) (C' ++ [id j])) (E.dimv dz)]
      have := tZ_fuse (E.dimv dz) (E.phase ph) (E.phase 0) (E.phase ph) (fun k _ => h0 _ k)
        (A ++ C ++ B ++ I) C'
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (this.trans (tZ_perm _ _ _ _ ?_))
      · exact congrArg₂ (· * ·) (tZ_perm _ _ _ _ ((hp j C).append_right I))
          (tZ_perm _ _ _ _ List.perm_append_comm)
      · refine List.perm_iff_count.2 fun a => ?_
        simp only [List.count_append]
        omega
  · rcases Nat.eq_zero_or_pos (E.dimv dz) with h | hd
    · simp only [val, List.map_id, tX, h, Finset.range_zero, Finset.sum_empty, zero_mul,
        Finset.sum_const_zero]
    have := chain_fold (d := E.dimv dz) (T := fun C => val E id ⟨.X, A ++ (C ++ B), I, dz, ph⟩)
      (S := fun C j => val E id ⟨.X, C, [j], dz, 0⟩) (fun a b h => ?_) (fun C C' => ?_) n v []
    · simpa using this
    · simp only [val, List.map_id]
      exact tX_perm _ _ _ _ _ _ ((h.append_right B).append_left A) (List.Perm.refl _)
    · simp only [val, List.map_id, List.map_cons, List.map_nil, List.cons_append]
      rw [Fin.sum_univ_eq_sum_range (fun j => tX (E.dimv dz) (E.phase ph) (A ++ j :: (C ++ B)) I *
        tX (E.dimv dz) (E.phase 0) C' [id j]) (E.dimv dz)]
      have := tX_fuse (E.dimv dz) hd (E.phase ph) (E.phase 0) (E.phase ph) (fun k _ => h0 _ k)
        (A ++ C ++ B) I C' []
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (this.trans (tX_perm _ _ _ _ _ _ ?_ ?_))
      · exact congrArg₂ (· * ·) (tX_perm _ _ _ _ _ _ (hp j C) (List.Perm.refl _)) rfl
      · refine List.perm_iff_count.2 fun a => ?_
        simp only [List.count_append]
        omega
      · simp

/-- `spider_fold` with the chain from the last copy to the first. -/
theorem spider_fold_rev (E : Env) (hφ : ∀ t, E.phase 0 t = 0) {K : Kind} (hK : K = .Z ∨ K = .X)
    (A B I : List ℕ) (dz ph n : ℕ) {d : ℕ} (hd : E.dimv dz = d) (v : ℕ → ℕ) :
    ∑ s : Fin (n + 1) → Fin d, val E id ⟨K, A ++ (s (Fin.last n) : ℕ) :: B, I, dz, ph⟩ *
      ((∏ j : Fin n, val E id ⟨K, [(s j.castSucc : ℕ), v j], [(s j.succ : ℕ)], dz, 0⟩) *
        val E id ⟨K, [], [(s 0 : ℕ)], dz, 0⟩) =
      val E id ⟨K, A ++ ((List.range n).map v ++ B), I, dz, ph⟩ := by
  have hp : ((List.range n).map fun i => v (n - 1 - i)).Perm ((List.range n).map v) := by
    have : ((List.range n).map fun i => n - 1 - i).Perm (List.range n) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.map_on fun a ha b hb e => ?_)
        List.nodup_range).2 fun a => ?_
      · have := List.mem_range.1 ha
        have := List.mem_range.1 hb
        omega
      · simp only [List.mem_map, List.mem_range]
        exact ⟨fun ⟨i, hi, e⟩ => by omega, fun ha => ⟨n - 1 - a, by omega, by omega⟩⟩
    have := this.map v
    rwa [List.map_map] at this
  have h := spider_fold E hφ hK A B I dz ph n hd fun i => v (n - 1 - i)
  refine Eq.trans ?_ (h.trans ?_)
  · refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl _)) _ _ fun s => ?_
    have e : ∀ i, (Fin.revPerm.arrowCongr (Equiv.refl (Fin d))) s i = s i.rev := fun i => rfl
    simp only [e, Fin.rev_zero, Fin.rev_last, Fin.rev_succ, Fin.rev_castSucc]
    congr 2
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [show n - (j + 1) = n - 1 - j by omega]
  · rcases hK with rfl | rfl
    · simp only [val, List.map_id]
      exact tZ_perm _ _ _ _ (((hp.append_right B).append_left A).append_right I)
    · simp only [val, List.map_id]
      exact tX_perm _ _ _ _ _ _ ((hp.append_right B).append_left A) (List.Perm.refl _)

/-- Sums over the values at the nodes `h k`, one factor each, taken inside the product over all
nodes. -/
theorem fold_nodes {Y κ : Type} [DecidableEq Y] [Fintype κ] [DecidableEq κ] {S : κ → Type}
    [∀ k, Fintype (S k)] {l : List Y} (hl : l.Nodup) {h : κ → Y} (hi : Function.Injective h)
    (hm : ∀ k, h k ∈ l) {φ : Y → ℂ} {ψ : ((k : κ) → S k) → Y → ℂ} {P G : (k : κ) → S k → ℂ}
    (h1 : ∀ y ∈ l, (∀ k, h k ≠ y) → ∀ s, ψ s y = φ y) (h2 : ∀ s k, ψ s (h k) = P k (s k))
    (h3 : ∀ k, ∑ t, P k t * G k t = φ (h k)) :
    ∑ s, (l.map (ψ s)).prod * ∏ k, G k (s k) = (l.map φ).prod := by
  classical
  have hsub : univ.image h ⊆ l.toFinset := fun y hy => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact List.mem_toFinset.2 (hm k)
  have split : ∀ f : Y → ℂ, (l.map f).prod =
      (∏ y ∈ l.toFinset \ univ.image h, f y) * ∏ k, f (h k) := fun f => by
    rw [← List.prod_toFinset f hl, ← Finset.prod_sdiff hsub,
      Finset.prod_image fun a _ b _ e => hi e]
  rw [split φ, ← Finset.prod_congr rfl fun k _ => h3 k, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [split (ψ s), Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ => h2 s k,
    Finset.prod_congr rfl fun y hy => ?_]
  · ring
  · obtain ⟨hy, hn⟩ := Finset.mem_sdiff.1 hy
    exact h1 y (List.mem_toFinset.1 hy) (fun k e => hn (Finset.mem_image.2 ⟨k, mem_univ _, e⟩)) s

/-! ## The kinds of an expansion -/

namespace Diagram

theorem gather_nodes (D : Diagram) (b : DBox) : (D.gather b).nodes = D.nodes := by
  have key : ∀ fuel (D : Diagram) anc, (gather.go D anc fuel).nodes = D.nodes := by
    intro fuel
    induction fuel with
    | zero => intro D anc; rfl
    | succ fuel ih =>
      intro D anc
      unfold gather.go
      split
      · rfl
      · split_ifs
        · exact ih _ _
        · exact ih _ _
  exact key _ _ _

theorem kind_expand (P : Kind → Prop) (ks : ℕ → ℕ) : ∀ fuel (D : Diagram),
    (∀ y ∈ D.nodes, P y.kind) → ∀ y ∈ (expandFuel ks fuel D).nodes, P y.kind := by
  intro fuel
  induction fuel with
  | zero => intro D h; exact h
  | succ fuel ih =>
    intro D h
    unfold expandFuel
    simp only
    split
    · exact h
    · rename_i outer _
      refine ih _ ?_
      have hg : ∀ k b, ∀ y ∈ (if k = 0 then D.gather b else D).nodes, P y.kind := fun k b y hy => by
        split_ifs at hy
        · exact h y (gather_nodes D b ▸ hy)
        · exact h y hy
      split_ifs
      · intro y hy
        obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
        by_cases hb : x.id ∈ outer.nodes
        · rw [if_pos hb] at hy
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
          exact hg _ _ x hx
        · rw [if_neg hb] at hy
          obtain rfl := List.mem_singleton.1 hy
          exact hg _ _ x hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hg _ _ x hx

/-- The kinds that read no multiplicity. -/
def Plain (k : Kind) : Prop := k = .Z ∨ k = .X ∨ k = .F

instance (k : Kind) : Decidable (Plain k) := by unfold Plain; infer_instance

theorem val_mult (E : Env) (m : ℕ → ℕ) {y : Node} (h : Plain y.kind) (σ : ℕ → ℕ) :
    val { E with mult := m } σ y = val E σ y := by
  obtain ⟨k, os, is, d, p⟩ := y
  rcases h with h | h | h <;> simp only at h <;> subst h
  · rfl
  · rfl
  · rcases os with _ | ⟨_, _ | _⟩ <;> rcases is with _ | ⟨_, _ | _⟩ <;> rfl

theorem eval_mult (X : Diagram) (E : Env) (m : ℕ → ℕ) (h : ∀ y ∈ X.nodes, Plain y.kind)
    (σ : ℕ → ℕ) : X.eval { E with mult := m } σ = X.eval E σ := by
  unfold eval
  congr 1
  funext τ
  exact congrArg List.prod (List.map_congr_left fun y hy => val_mult E m (h y hy) id)

/-! ## The cut -/

variable (D : Diagram)

/-- Whether the wire runs from outside the boxes into one. -/
def into (w : Port × Port) : Bool := !D.boxed w.1.node && D.boxed w.2.node

/-- Wire `k`. -/
def wireAt (k : ℕ) : Port × Port := D.wires.getD k (Port.dflt, Port.dflt)

/-- The numbers of the wires into a box. -/
def hubs : List ℕ := (List.range D.wires.length).filter fun k => D.into (D.wireAt k)

/-- The outside spider of wire `k`. -/
def hubNode (k : ℕ) : DNode :=
  (D.nodes.find? fun y => decide (y.id = (D.wireAt k).1.node)).getD ⟨0, .Z, 0, 0, [], []⟩

/-- The spider on the link of wire `k` in each copy. -/
def knot (c k : ℕ) : DNode :=
  let y := D.hubNode k
  ⟨c + 2 * k, y.kind, y.dim, 0, [y.dim, y.dim], [y.dim]⟩

/-- The spider at the end of the link of wire `k`. -/
def cap (c k : ℕ) : DNode :=
  let y := D.hubNode k
  ⟨c + 2 * k + 1, y.kind, y.dim, 0, [], [y.dim]⟩

/-- Wire `k` of the cut diagram. -/
def cutWire (c k : ℕ) : Port × Port :=
  if D.into (D.wireAt k) then (⟨c + 2 * k, true, 1⟩, (D.wireAt k).2) else D.wireAt k

/-- The link of wire `k`, the spider at its start, or at its end for `r`. -/
def hubLink (c : ℕ) (r : Bool) (k : ℕ) : FLink :=
  if r then ⟨⟨c + 2 * k, false, 0⟩, ⟨c + 2 * k, true, 0⟩, (D.wireAt k).1, ⟨c + 2 * k + 1, false, 0⟩⟩
  else ⟨⟨c + 2 * k, true, 0⟩, ⟨c + 2 * k, false, 0⟩, ⟨c + 2 * k + 1, false, 0⟩, (D.wireAt k).1⟩

/-- `D` with each wire into the box on a chain of spiders, the new ids from `c` on, the chain
from the last copy to the first for `r`. -/
def cut (c : ℕ) (r : Bool) : FamDiagram where
  base :=
    { nodes := D.nodes ++ (D.hubs.map (D.knot c) ++ D.hubs.map (D.cap c))
      wires := (List.range D.wires.length).map (D.cutWire c)
      outs := D.outs
      ins := D.ins
      boxes := D.boxes.map fun b => { b with nodes := b.nodes ++ D.hubs.map (c + 2 * ·) } }
  links := D.hubs.map (D.hubLink c r)

/-- The multiplicity index of the box. -/
def mul : ℕ := (D.boxes.map (·.mult)).headD 0

/-- The chain of a port or node, in the box or not. -/
def one (s : Bool) : List ℕ := if s then [D.mul] else []

/-- `D` has one plain box, whose wires to the outside end at output legs of distinct Z or X
spiders, and `D.cut c r` is well formed. -/
def HubFit (c : ℕ) (r : Bool) (ds : List ℕ) : Prop :=
  D.WFb ∧ (∀ y ∈ D.nodes, y.id < c ∧ Plain y.kind ∧ D.nodeChain y.id = D.one (D.boxed y.id) ∧
      (D.cut c r).base.boxed y.id = D.boxed y.id ∧
      ∀ p ∈ y.legs, D.tail p = D.one (decide (p ∈ D.hubs.map fun k => (D.wireAt k).1))) ∧
    (∀ w ∈ D.wires, D.legChain w.1 = D.one (D.boxed w.2.node) ∧
      (D.boxed w.1.node = true → D.boxed w.2.node = true)) ∧
    (∀ p ∈ D.bnd, D.legChain p = D.one (D.boxed p.node) ∧
      (D.cut c r).base.legChain p = D.legChain p ∧
      (D.cut c r).base.portDim p = D.portDim p) ∧
    D.keySig = (D.cut c r).base.keySig ∧
    (∀ k ∈ D.hubs, (D.wireAt k).1.out = true ∧
      ((D.hubNode k).kind = .Z ∨ (D.hubNode k).kind = .X) ∧ D.hubNode k ∈ D.nodes ∧
      (D.hubNode k).id = (D.wireAt k).1.node ∧ (D.wireAt k).1.pos < (D.hubNode k).outs.length ∧
      D.portDim (D.wireAt k).1 = (D.hubNode k).dim ∧
      (D.cut c r).base.boxed (c + 2 * k) = true ∧ (D.cut c r).base.boxed (c + 2 * k + 1) = false ∧
      (D.cut c r).base.portDim (D.hubLink c r k).e2 = (D.hubNode k).dim ∧
      (D.cut c r).base.portDim (D.hubLink c r k).l1 = (D.hubNode k).dim) ∧
    (D.hubs.map fun k => (D.wireAt k).1.node).Nodup ∧
    (∀ k ∈ List.range D.wires.length, (D.cut c r).base.portDim (D.cutWire c k).1 = D.wireDim k) ∧ (D.cut c r).CellFit ds

instance (c : ℕ) (r : Bool) (ds : List ℕ) : Decidable (D.HubFit c r ds) := by unfold HubFit; infer_instance

/-- The copy index of a node or port, in the box or not. -/
def at1 (s : Bool) (j : ℕ) : List ℕ := if s then [j] else []

theorem cidx_boxed (n : ℕ) (s : Bool) :
    cidx (fun _ => n) (D.one s) = (cps n s).map (at1 s) := by
  cases s
  · rfl
  · simp [one, cidx, cps, at1, List.map_eq_flatMap]

theorem rcidx_one (n : ℕ) (s : Bool) :
    rcidx (fun _ => n) (D.one s) = (cps n s).map (at1 s) := by
  have : (D.one s).reverse = D.one s := by cases s <;> rfl
  unfold rcidx
  rw [this, cidx_boxed, List.map_map]
  exact List.map_congr_left fun j _ => by cases s <;> rfl

/-- The value of the port `p` in copy `j`: that of `D`, at a leg of a cut wire that of its
link end. -/
def cutVal (σ x : ℕ → List ℕ → ℕ) (s : ℕ → ℕ) (p : Port) (j : ℕ) : ℕ :=
  D.value (fun i => σ i (at1 (D.boxed p.node) j)) (fun k =>
    if k ∈ D.hubs ∧ (D.wireAt k).1 = p then s k else x k (at1 (D.boxed p.node) j)) p

/-! ## The values of the two expansions -/

variable {D} {c : ℕ} {r : Bool} {ds : List ℕ}

theorem mem_one {n : ℕ} {s : Bool} {t : List ℕ} (h : t ∈ cidx (fun _ => n) (D.one s)) :
    t.headD 0 ∈ cps n s ∧ at1 s (t.headD 0) = t := by
  rw [cidx_boxed] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  cases s with
  | true => exact ⟨hj, rfl⟩
  | false =>
    obtain rfl : j = 0 := by simpa [cps] using hj
    exact ⟨hj, rfl⟩

theorem headD_at1 {n j : ℕ} {s : Bool} (hj : j ∈ cps n s) : (at1 s j).headD 0 = j := by
  cases s with
  | true => rfl
  | false =>
    obtain rfl : j = 0 := by simpa [cps] using hj
    rfl

theorem at1_mem {n j : ℕ} {s : Bool} (hj : j ∈ cps n s) :
    at1 s j ∈ cidx (fun _ => n) (D.one s) := by
  rw [cidx_boxed]; exact List.mem_map_of_mem hj

theorem wireAt_get {k : ℕ} (hk : k < D.wires.length) : D.wireAt k = D.wires[k] :=
  List.getD_eq_getElem _ _ hk

theorem mem_hubs {k : ℕ} : k ∈ D.hubs ↔ k < D.wires.length ∧ D.into (D.wireAt k) = true := by
  unfold hubs
  rw [List.mem_filter, List.mem_range]

theorem hubs_nodup : D.hubs.Nodup := List.nodup_range.filter _

theorem cutWire_snd (c k : ℕ) : (D.cutWire c k).2 = (D.wireAt k).2 := by
  unfold cutWire; split_ifs <;> rfl

theorem node_on {y : DNode} {a b : Port → ℕ} (h : ∀ p ∈ y.legs, a p = b p) :
    y.node a = y.node b := by
  unfold DNode.node
  congr 1
  · exact List.map_congr_left fun i hi => h _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  · exact List.map_congr_left fun i hi => h _ (List.mem_append_right _ (List.mem_map_of_mem hi))

theorem split_side {α : Type} (u : ℕ → List α) (V : ℕ → α) (m : List α) {i len : ℕ} (hi : i < len)
    (h1 : u i = m) (h2 : ∀ j < len, j ≠ i → u j = [V j]) : (List.range len).flatMap u =
      (List.range i).map V ++ (m ++ (List.range (len - i - 1)).map fun j => V (i + 1 + j)) := by
  obtain ⟨r, rfl⟩ : ∃ r, len = i + (r + 1) := ⟨len - i - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map, show i + (r + 1) - i - 1 = r by omega]
  simp only [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map, Nat.add_zero, h1]
  congr 1
  · rw [List.map_eq_flatMap]
    exact List.flatMap_congr fun j hj => h2 j (by have := List.mem_range.1 hj; omega)
      (by have := List.mem_range.1 hj; omega)
  · congr 1
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact h2 _ (by omega) (by omega)

section fit

variable (h : D.HubFit c r ds)

include h

theorem side_wire {k : ℕ} (hk : k < D.wires.length) :
    (D.cut c r).base.boxed (D.cutWire c k).1.node = D.boxed (D.wireAt k).2.node := by
  have hW := WF_of_WFb h.1
  have hm := List.getElem_mem hk
  unfold cutWire
  cases hi : D.into (D.wireAt k) with
  | true =>
    simp only [if_true]
    rw [(h.2.2.2.2.2.1 k (mem_hubs.2 ⟨hk, hi⟩)).2.2.2.2.2.2.1]
    simp only [into, Bool.and_eq_true] at hi
    exact hi.2.symm
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [wireAt_get hk] at hi ⊢
    obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 (wire_not_bnd hW hm).2.2.1
    have e : D.wires[k].1.node = y.id := by
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, e⟩ := List.mem_map.1 hp <;>
        exact (congrArg Port.node e).symm
    rw [e, (h.2.1 y hy).2.2.2.1, ← e]
    have := (h.2.2.1 _ hm).2
    simp only [into, Bool.and_eq_false_iff, Bool.not_eq_false'] at hi
    cases h1 : D.boxed D.wires[k].1.node
    · rcases hi with hi | hi
      · rw [h1] at hi; cases hi
      · exact hi.symm
    · exact (this h1).symm

theorem chain_wire {k : ℕ} (hk : k < D.wires.length) :
    D.legChain D.wires[k].1 = D.one (D.boxed (D.wireAt k).2.node) := by
  rw [wireAt_get hk]; exact (h.2.2.1 _ (List.getElem_mem hk)).1

theorem SL_cut (ks : ℕ → ℕ) : (D.cut c r).base.SL ks = D.SL ks := by
  have e : (D.cut c r).base.SDom ks = D.SDom ks := by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    have hi : i < D.bnd.length := List.mem_range.1 hi
    have := (h.2.2.2.1 _ (List.getElem_mem hi)).2.1
    rw [← List.getD_eq_getElem _ Port.dflt hi] at this
    exact congrArg (fun l => (cidx ks l).map (i, ·)) this
  unfold SL
  rw [e, h.2.2.2.2.1]

end fit

/-- The number of a cut wire. -/
abbrev Hub (D : Diagram) : Type := {k // k ∈ D.hubs}

/-- A wire of `D` with its copy, or a piece of a link. -/
abbrev CutKey (D : Diagram) (n : ℕ) : Type := D.WireCopy (fun _ => n) ⊕ (Σ _ : Hub D, Fin (n + 1))

/-- Its name in the cut. -/
def cutKey (D : Diagram) (c : ℕ) (r : Bool) (n : ℕ) : CutKey D n → FWire
  | .inl w => .wire (D.cutWire c w.1) (w.2.1.headD 0)
  | .inr k => .link (D.hubLink c r k.1) k.2

/-- Its dimension. -/
def cutDim (D : Diagram) (E : Env) (n : ℕ) : CutKey D n → ℕ
  | .inl w => E.dimv (D.wireDim w.1)
  | .inr k => E.dimv (D.hubNode k.1).dim

/-- The values of the wires and those of the links. -/
def cutSplit (D : Diagram) (E : Env) (n : ℕ) : ((i : CutKey D n) → Fin (cutDim D E n i)) ≃
    ((w : D.WireCopy fun _ => n) → Fin (E.dimv (D.wireDim w.1))) ×
      ((k : Hub D) → Fin (n + 1) → Fin (E.dimv (D.hubNode k.1).dim)) where
  toFun z := (fun w => z (.inl w), fun k t => z (.inr ⟨k, t⟩))
  invFun p
    | .inl w => p.1 w
    | .inr ⟨k, t⟩ => p.2 k t
  left_inv z := by funext i; rcases i with _ | ⟨_, _⟩ <;> rfl
  right_inv p := rfl

/-- The piece of a link at its outside spider, and the one at its cap. -/
def hubT (r : Bool) (n : ℕ) : Fin (n + 1) := if r then Fin.last n else 0

/-- The pieces of a link at the output and at the input of copy `j`'s spider. -/
def outT (r : Bool) {n : ℕ} (j : Fin n) : Fin (n + 1) := if r then j.castSucc else j.succ

/-- `spider_fold` in both directions. -/
theorem spider_fold_dir (r : Bool) (E : Env) (hφ : ∀ t, E.phase 0 t = 0) {K : Kind}
    (hK : K = .Z ∨ K = .X) (A B I : List ℕ) (dz ph n : ℕ) {d : ℕ} (hd : E.dimv dz = d)
    (v : ℕ → ℕ) :
    ∑ s : Fin (n + 1) → Fin d, val E id ⟨K, A ++ (s (hubT r n) : ℕ) :: B, I, dz, ph⟩ *
      ((∏ j : Fin n, val E id ⟨K, [(s (outT r j) : ℕ), v j], [(s (outT (!r) j) : ℕ)], dz, 0⟩) *
        val E id ⟨K, [], [(s (hubT (!r) n) : ℕ)], dz, 0⟩) =
      val E id ⟨K, A ++ ((List.range n).map v ++ B), I, dz, ph⟩ := by
  cases r
  · exact spider_fold E hφ hK A B I dz ph n hd v
  · exact spider_fold_rev E hφ hK A B I dz ph n hd v

/-- The link values at the outside spiders. -/
def ext2 (r : Bool) {E : Env} {n : ℕ}
    (s : (k : Hub D) → Fin (n + 1) → Fin (E.dimv (D.hubNode k.1).dim)) (k : ℕ) : ℕ :=
  if h : k ∈ D.hubs then s ⟨k, h⟩ (hubT r n) else 0

theorem card_names {ι α : Type} [Fintype ι] [DecidableEq α] {K : ι → α}
    (hK : Function.Injective K) {l : List α} (hl : l.Nodup) (hm : ∀ a, a ∈ l ↔ ∃ i, K i = a) :
    Fintype.card ι = l.length := by
  rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ,
    ← Finset.card_image_of_injective univ hK]
  congr 1
  ext a
  simp [hm]

section fit

variable (h : D.HubFit c r ds)

include h

theorem cutKey_inj (n : ℕ) : Function.Injective (cutKey D c r n) := by
  have hW := WF_of_WFb h.1
  have hall := hW.perm.nodup_iff.2 (legs_nodup_of D hW.ids)
  have h2 : (D.wires.map (·.2)).Nodup := (List.nodup_append.1 (List.nodup_append.1 hall).2.1).1
  rintro (⟨k, t⟩ | ⟨k, t⟩) (⟨k', t'⟩ | ⟨k', t'⟩) e
  · simp only [cutKey, FWire.wire.injEq] at e
    have e2 := congrArg Prod.snd e.1
    rw [cutWire_snd, cutWire_snd, wireAt_get k.2, wireAt_get k'.2] at e2
    have hk : k = k' := by
      refine Fin.ext ((List.Nodup.getElem_inj_iff h2 (i := k) (j := k') (hi := by simp)
        (hj := by simp)).1 ?_)
      simpa using e2
    subst hk
    have a : t.1 ∈ cidx (fun _ => n) (D.legChain (D.wires[(k : ℕ)]'k.2).1) := t.2
    have b : t'.1 ∈ cidx (fun _ => n) (D.legChain (D.wires[(k : ℕ)]'k.2).1) := t'.2
    rw [chain_wire h k.2] at a b
    have : t = t' := Subtype.ext (by rw [← (mem_one a).2, ← (mem_one b).2, e.2])
    rw [this]
  · simp [cutKey] at e
  · simp [cutKey] at e
  · simp only [cutKey, FWire.link.injEq] at e
    have hk : k = k' := Subtype.ext (by
      have e := e.1
      cases r <;> simp [hubLink] at e <;> omega)
    subst hk
    have : t = t' := Fin.ext e.2
    rw [this]

theorem mem_cutKey (n : ℕ) (a : FWire) : a ∈ (D.cut c r).wireKeys n ↔ ∃ i, cutKey D c r n i = a := by
  have hp : (D.cut c r).pairs = [] := rfl
  unfold FamDiagram.wireKeys
  simp only [hp, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_flatMap]
  constructor
  · rintro (⟨w, hw, ha⟩ | ⟨l, hl, ha⟩) <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
      have hk := List.mem_range.1 hk
      rw [side_wire h hk] at hj
      refine ⟨.inl ⟨⟨k, hk⟩, ⟨at1 (D.boxed (D.wireAt k).2.node) j, ?_⟩⟩, ?_⟩
      · show _ ∈ cidx _ (D.legChain D.wires[k].1)
        rw [chain_wire h hk]; exact at1_mem hj
      · simp only [cutKey, headD_at1 hj]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      exact ⟨.inr ⟨⟨k, hk⟩, ⟨j, List.mem_range.1 hj⟩⟩, rfl⟩
  · rintro ⟨⟨k, t⟩ | ⟨k, t⟩, rfl⟩
    · have ht : t.1 ∈ cidx (fun _ => n) (D.legChain (D.wires[(k : ℕ)]'k.2).1) := t.2
      rw [chain_wire h k.2] at ht
      refine .inl ⟨D.cutWire c k, List.mem_map_of_mem (List.mem_range.2 k.2), ?_⟩
      rw [side_wire h k.2]
      exact List.mem_map_of_mem (mem_one ht).1
    · exact .inr ⟨D.hubLink c r k.1, List.mem_map_of_mem k.2,
        List.mem_map_of_mem (List.mem_range.2 t.2)⟩

theorem cutKey_dim (E : Env) (n : ℕ) (i : CutKey D n) :
    E.dimv ((D.cut c r).keyDim n (cutKey D c r n i)) = cutDim D E n i := by
  have hd : ∀ q j, (D.cut c r).legDim n q j = (D.cut c r).base.portDim q := fun q j => rfl
  rcases i with ⟨k, t⟩ | ⟨k, t⟩
  · simp only [cutKey, cutDim, FamDiagram.keyDim, hd]
    rw [h.2.2.2.2.2.2.2.1 k (List.mem_range.2 k.2)]
  · obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := h.2.2.2.2.2.1 k.1 k.2
    simp only [cutKey, cutDim, FamDiagram.keyDim, hd, h1, h2, ite_self]

/-- The value of the expansion at a leg of a node of `D`. -/
theorem leg_cut {E : Env} {n : ℕ} {f : ℕ → ℕ → ℕ} (R : (D.cut c r).Read n f) {g : Port → ℕ}
    {σ : ℕ → ℕ} (x : (w : D.WireCopy fun _ => n) → Fin (E.dimv (D.wireDim w.1)))
    (s : (k : Hub D) → Fin (n + 1) → Fin (E.dimv (D.hubNode k.1).dim))
    (hx : ∀ w : D.WireCopy fun _ => n,
      g ((D.cut c r).leg n f (w.2.1.headD 0) (D.cutWire c w.1).1 0) = x w ∧
        g ((D.cut c r).leg n f (w.2.1.headD 0) (D.cutWire c w.1).2 0) = x w)
    (hs : ∀ k : Hub D, g ((D.cut c r).leg n f 0 (D.wireAt k.1).1 0) = s k (hubT r n))
    (hb : ∀ j (hj : j < ((D.cut c r).famExpand n).bnd.length),
      g ((D.cut c r).famExpand n).bnd[j] = σ j)
    {y : DNode} (hy : y ∈ D.nodes) {p : Port} (hp : p ∈ y.legs) {j : ℕ}
    (hj : j ∈ cps n (D.boxed y.id)) :
    g ((D.cut c r).leg n f j p 0) =
      D.cutVal (fun i t => σ ((D.SL fun _ => n).idxOf (i, t))) (D.wireVals x) (ext2 r s) p j := by
  have hW := WF_of_WFb h.1
  have hall := hW.perm.nodup_iff.2 (legs_nodup_of D hW.ids)
  have h12 : (D.wires.map (·.1) ++ D.wires.map (·.2)).Nodup := by
    rw [← List.append_assoc] at hall
    exact (List.nodup_append.1 hall).1
  have h3 : D.bnd.Nodup := (List.nodup_append.1 (List.nodup_append.1 hall).2.1).2.1
  have hn : p.node = y.id := by
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;> rfl
  rw [← hn] at hj
  have hpl : p ∈ D.legs := List.mem_flatMap.2 ⟨y, hy, hp⟩
  have wire : ∀ k (hk : k < D.wires.length), (D.boxed p.node = D.boxed (D.wireAt k).2.node) →
      ∃ w : D.WireCopy fun _ => n, w.1 = ⟨k, hk⟩ ∧ w.2.1.headD 0 = j ∧
        D.wireVals x k (at1 (D.boxed p.node) j) = x w := fun k hk e => by
    have hm : at1 (D.boxed p.node) j ∈ cidx (fun _ => n) (D.legChain D.wires[k].1) := by
      rw [chain_wire h hk, ← e]; exact at1_mem hj
    exact ⟨⟨⟨k, hk⟩, ⟨_, hm⟩⟩, rfl, headD_at1 hj, wireVals_at x k hk _ hm⟩
  unfold cutVal
  rcases List.mem_append.1 (hW.perm.symm.subset hpl) with hq | hq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
    rw [value_wire D h12 (wire_not_bnd hW hw).1 _ _ k hk (.inl rfl)]
    have hg := wireAt_get hk
    by_cases hi : D.into (D.wireAt k) = true
    · have hm := mem_hubs.2 ⟨hk, hi⟩
      rw [if_pos ⟨hm, by rw [hg]⟩]
      have hf : D.boxed D.wires[k].1.node = false := by
        rw [← hg]
        simp only [into, Bool.and_eq_true, Bool.not_eq_true'] at hi
        exact hi.1
      obtain rfl : j = 0 := by rw [hf] at hj; simpa [cps] using hj
      have := hs ⟨k, hm⟩
      simp only [hg] at this
      rw [this]
      simp [ext2, hm]
    · rw [if_neg fun e => hi (mem_hubs.1 e.1).2]
      have hc : D.cutWire c k = D.wires[k] := by unfold cutWire; rw [if_neg hi, hg]
      have e : D.boxed D.wires[k].1.node = D.boxed (D.wireAt k).2.node := by
        have h1 := side_wire h hk
        have h2 := (h.2.1 y hy).2.2.2.1
        rw [hc, hn, h2] at h1
        rw [hn]; exact h1
      obtain ⟨w, hw1, hw2, hw3⟩ := wire k hk e
      have := (hx w).1
      simp only [hw1, hw2, hc] at this
      rw [this, hw3]
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
      rw [value_wire D h12 (wire_not_bnd hW hw).2.1 _ _ k hk (.inr rfl)]
      have hg := wireAt_get hk
      rw [if_neg ?_]
      · obtain ⟨w, hw1, hw2, hw3⟩ := wire k hk (by rw [hg])
        have := (hx w).2
        simp only [hw1, hw2, cutWire_snd, hg] at this
        rw [this, hw3]
      · rintro ⟨-, e⟩
        rw [hg] at e
        exact (List.nodup_append.1 h12).2.2 _ (List.mem_map_of_mem hw) _
          (List.mem_map_of_mem hw) e
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
      rw [value_bnd D h3 _ _ i hi]
      have hm : (i, at1 (D.boxed D.bnd[i].node) j) ∈ D.SL fun _ => n := by
        refine (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨hi, ?_⟩)
        show _ ∈ cidx _ (D.legChain D.bnd[i])
        rw [(h.2.2.2.1 _ (List.getElem_mem hi)).1]
        exact at1_mem hj
      have hk := List.idxOf_lt_length_iff.2 hm
      have := hb _ (by rw [R.bnd]; unfold FamDiagram.slots; rw [SL_cut h]; simpa using hk)
      simp only [R.bnd, FamDiagram.slots, SL_cut h, List.map_map, List.getElem_map,
        List.getElem_idxOf, Function.comp_apply, FamDiagram.place, headD_at1 hj] at this
      have e : (D.cut c r).base.bnd.getD i Port.dflt = D.bnd[i] := List.getD_eq_getElem _ _ hi
      rw [e] at this
      exact this

theorem kind_out {n : ℕ} : ∀ y ∈ (D.expandK fun _ => n).nodes, Plain y.kind :=
  kind_expand Plain _ _ D fun y hy => (h.2.1 y hy).2.1

/-- The hub of a leg taken off by the cut is one node. -/
theorem hub_leg {k : ℕ} (hk : k ∈ D.hubs) {p : Port} (hp : p.node = (D.hubNode k).id)
    (hm : p ∈ D.hubs.map fun k => (D.wireAt k).1) : p = (D.wireAt k).1 := by
  obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hm
  have e := hp.trans (h.2.2.2.2.2.1 k hk).2.2.2.1
  rw [List.inj_on_of_nodup_map h.2.2.2.2.2.2.1 hk' hk e]

/-- `D` at `n` copies has the entries of its cut. -/
theorem eval_cut {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ) (σ : ℕ → ℕ)
    (hσ : (D.expandK fun _ => n).InRange E σ) :
    (D.expandK fun _ => n).eval E σ = ((D.cut c r).famExpand n).eval E σ := by
  have hW := WF_of_WFb h.1
  have hF : (D.cut c r).CellFit ds := h.2.2.2.2.2.2.2.2
  obtain ⟨f, R⟩ := FamDiagram.exists_read hF.1 n
  have hG := R.good hF.1
  have hnd : ((D.cut c r).wireKeys n).Nodup := List.Nodup.of_map _ (R.wires ▸ hG.wires_nodup)
  let σ' : ℕ → List ℕ → ℕ := fun i t => σ ((D.SL fun _ => n).idxOf (i, t))
  let φ : ((w : D.WireCopy fun _ => n) → Fin (E.dimv (D.wireDim w.1))) → DNode → ℂ := fun x y =>
    ((cps n (D.boxed y.id)).map fun j => val E id (D.copyNode (fun _ => n) y
      (at1 (D.boxed y.id) j) (D.copyVal σ' (D.wireVals x)))).prod
  let ψ : ((w : D.WireCopy fun _ => n) → Fin (E.dimv (D.wireDim w.1))) →
      ((k : Hub D) → Fin (n + 1) → Fin (E.dimv (D.hubNode k.1).dim)) → DNode → ℂ := fun x s y =>
    ((cps n (D.boxed y.id)).map fun j => val E id (y.node fun p =>
      D.cutVal σ' (D.wireVals x) (ext2 r s) p j)).prod
  let Gk : ((w : D.WireCopy fun _ => n) → Fin (E.dimv (D.wireDim w.1))) → (k : Hub D) →
      (Fin (n + 1) → Fin (E.dimv (D.hubNode k.1).dim)) → ℂ := fun x k t =>
    (∏ j : Fin n, val E id ⟨(D.hubNode k.1).kind, [(t (outT r j) : ℕ), D.wireVals x k.1 [j]],
      [(t (outT (!r) j) : ℕ)], (D.hubNode k.1).dim, 0⟩) *
        val E id ⟨(D.hubNode k.1).kind, [], [(t (hubT (!r) n) : ℕ)], (D.hubNode k.1).dim, 0⟩
  have left : (D.expandK fun _ => n).eval E σ = ∑ x, (D.nodes.map (φ x)).prod := by
    rw [← eval_mult _ E (fun _ => n) (kind_out h)]
    refine (expandKs_sum (E := { E with mult := fun _ => n }) hW D.keySig σ hσ).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_map_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hy : D.nodes[i] ∈ D.nodes := List.getElem_mem i.2
    refine (prod_map_copies (fun _ => n) (D.nodeChain D.nodes[i].id) fun t =>
      val { E with mult := fun _ => n } id (D.copyNode (fun _ => n) D.nodes[i] t
        (D.copyVal σ' (D.wireVals x)))).symm.trans ?_
    rw [(h.2.1 _ hy).2.2.1, cidx_boxed, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ =>
      val_mult E _ (show Plain D.nodes[i].kind from (h.2.1 _ hy).2.1) id)
  have right : ((D.cut c r).famExpand n).eval E σ =
      ∑ z, ((D.nodes.map (ψ (cutSplit D E n z).1 (cutSplit D E n z).2)).prod *
        ∏ k, Gk (cutSplit D E n z).1 k ((cutSplit D E n z).2 k)) := by
    refine eval_index hG E (fun i => ((D.cut c r).place n f (FWire.ends n (cutKey D c r n i)).1,
      (D.cut c r).place n f (FWire.ends n (cutKey D c r n i)).2)) ?_ (fun w => ?_) (cutDim D E n)
      (fun i => ?_) σ _ fun z g hw hb => ?_
    · rw [R.wires, List.length_map]
      exact card_names (cutKey_inj h n) hnd (mem_cutKey h n)
    · rw [R.wires, List.mem_map]
      exact ⟨fun ⟨k, hk, e⟩ => by obtain ⟨i, rfl⟩ := (mem_cutKey h n k).1 hk; exact ⟨i, e⟩,
        fun ⟨i, e⟩ => ⟨_, (mem_cutKey h n _).2 ⟨i, rfl⟩, e⟩⟩
    · rw [R.dim_key hF.1 ((mem_cutKey h n _).2 ⟨i, rfl⟩), cutKey_dim h]
    · have hp : (D.cut c r).pairs = [] := rfl
      have hb1 : (D.cut c r).base.nodes = D.nodes ++ (D.hubs.map (D.knot c) ++ D.hubs.map (D.cap c)) :=
        rfl
      rw [R.nodes, hp, hb1]
      simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.flatMap_append,
        List.map_append, List.prod_append]
      congr 1
      · rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
        simp only [Function.comp_apply, List.map_map, (h.2.1 y hy).2.2.2.1, ψ]
        refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
        simp only [Function.comp_apply, FamDiagram.node_part hF]
        refine congrArg (val E id) ((node_on fun p hp => ?_).trans rfl)
        refine leg_cut h R (cutSplit D E n z).1 (cutSplit D E n z).2 (fun w => hw (.inl w))
          (fun k => ?_) hb hy hp hj
        cases r
        · have := (hw (.inr ⟨k, 0⟩)).1
          simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
          exact this
        · have := (hw (.inr ⟨k, Fin.last n⟩)).2
          simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
          exact this
      · have hub : ∀ F : ℕ → ℂ, (D.hubs.map F).prod = ∏ k : Hub D, F k.1 := fun F => by
          rw [← List.prod_toFinset F hubs_nodup]
          exact Finset.prod_subtype _ (fun _ => List.mem_toFinset) F
        rw [List.map_flatMap, List.map_flatMap, List.flatMap_def, List.flatMap_def,
          List.prod_flatten, List.prod_flatten, List.map_map, List.map_map, List.map_map,
          List.map_map, hub, hub, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        obtain ⟨-, -, -, -, -, -, b1, b2, -⟩ := h.2.2.2.2.2.1 k.1 k.2
        have e1 : (D.cut c r).base.boxed (D.knot c k.1).id = true := b1
        have e2 : (D.cut c r).base.boxed (D.cap c k.1).id = false := b2
        simp only [Function.comp_apply, e1, e2, cps, if_true, Bool.false_eq_true, if_false,
          List.map_map, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          FamDiagram.node_part hF, Gk]
        congr 1
        · rw [← List.prod_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun j h1 h2 => ?_
          have hj : j < n := by simpa using h1
          have hi : D.into (D.wireAt k.1) = true := (mem_hubs.1 k.2).2
          have hk := (mem_hubs.1 k.2).1
          have ht : D.boxed (D.wireAt k.1).2.node = true := by
            simp only [into, Bool.and_eq_true] at hi; exact hi.2
          have hm : [j] ∈ cidx (fun _ => n) (D.legChain D.wires[k.1].1) := by
            rw [chain_wire h hk, ht]; exact at1_mem (s := true) (by simpa [cps] using hj)
          have q0 : g ((D.cut c r).leg n f j ⟨c + 2 * k.1, true, 0⟩ 0) =
              (cutSplit D E n z).2 k (outT r ⟨j, hj⟩) := by
            cases r
            · have := (hw (.inr ⟨k, ⟨j + 1, by omega⟩⟩)).1
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
              exact this
            · have := (hw (.inr ⟨k, ⟨j, by omega⟩⟩)).2
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink, hj.ne] at this
              exact this
          have q1 := (hw (.inl ⟨⟨k.1, hk⟩, ⟨[j], hm⟩⟩)).1
          simp [cutKey, FWire.ends, FamDiagram.place, cutWire, hi] at q1
          have q2 : g ((D.cut c r).leg n f j ⟨c + 2 * k.1, false, 0⟩ 0) =
              (cutSplit D E n z).2 k (outT (!r) ⟨j, hj⟩) := by
            cases r
            · have := (hw (.inr ⟨k, ⟨j, by omega⟩⟩)).2
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink, hj.ne] at this
              exact this
            · have := (hw (.inr ⟨k, ⟨j + 1, by omega⟩⟩)).1
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
              exact this
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
            FamDiagram.node_part hF]
          refine congrArg (val E id) ?_
          change (⟨_, [g ((D.cut c r).leg n f j ⟨c + 2 * k.1, true, 0⟩ 0),
            g ((D.cut c r).leg n f j ⟨c + 2 * k.1, true, 1⟩ 0)],
            [g ((D.cut c r).leg n f j ⟨c + 2 * k.1, false, 0⟩ 0)], _, _⟩ : Node) = _
          rw [q0, q1, q2, wireVals_at _ _ hk _ hm]
          rfl
        · have q : g ((D.cut c r).leg n f 0 ⟨c + 2 * k.1 + 1, false, 0⟩ 0) =
              (cutSplit D E n z).2 k (hubT (!r) n) := by
            cases r
            · have := (hw (.inr ⟨k, Fin.last n⟩)).2
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
              exact this
            · have := (hw (.inr ⟨k, 0⟩)).1
              simp [cutKey, FWire.ends, FamDiagram.place, hubLink] at this
              exact this
          refine congrArg (val E id) ?_
          change (⟨_, [], [g ((D.cut c r).leg n f 0 ⟨c + 2 * k.1 + 1, false, 0⟩ 0)], _, _⟩ : Node) = _
          rw [q]
          rfl
  rw [left, right, ← (cutSplit D E n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.apply_symm_apply]
  have leg_id : ∀ {y : DNode} {p : Port}, p ∈ y.legs → p.node = y.id := fun hp => by
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp <;> rfl
  have plain : ∀ {y : DNode}, y ∈ D.nodes → ∀ {p : Port}, p ∈ y.legs →
      (p ∉ D.hubs.map fun k => (D.wireAt k).1) → ∀ (s : ℕ → ℕ) (j : ℕ),
      D.cutVal σ' (D.wireVals x) s p j =
        D.copyVal σ' (D.wireVals x) p (at1 (D.boxed y.id) j) ∧
      ((rcidx (fun _ => n) (D.tail p)).map fun s =>
        D.copyVal σ' (D.wireVals x) p (at1 (D.boxed y.id) j ++ s)) =
          [D.copyVal σ' (D.wireVals x) p (at1 (D.boxed y.id) j)] := fun {y} hy {p} hp hn s j => by
    constructor
    · unfold cutVal copyVal
      rw [leg_id hp]
      congr 1
      funext k
      rw [if_neg fun e => hn (List.mem_map.2 ⟨k, e⟩)]
    · rw [(h.2.1 y hy).2.2.2.2 p hp, decide_eq_false hn]
      simp [one, rcidx, cidx]
  refine (fold_nodes (l := D.nodes) (h := fun k : Hub D => D.hubNode k.1)
    (List.Nodup.of_map _ hW.ids) (fun a b e => ?_) (fun k => (h.2.2.2.2.2.1 k.1 k.2).2.2.1)
    (φ := φ x) (ψ := ψ x) (G := Gk x) (P := fun k t => val E id ⟨(D.hubNode k.1).kind,
      ((List.range (D.wireAt k.1).1.pos).map fun i =>
        D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, true, i⟩ []) ++ (t (hubT r n) : ℕ) ::
      ((List.range ((D.hubNode k.1).outs.length - (D.wireAt k.1).1.pos - 1)).map fun i =>
        D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, true, (D.wireAt k.1).1.pos + 1 + i⟩ []),
      (List.range (D.hubNode k.1).ins.length).map fun i =>
        D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, false, i⟩ [],
      (D.hubNode k.1).dim, (D.hubNode k.1).ph⟩) ?_ ?_ ?_).symm
  · have e := congrArg DNode.id e
    simp only [(h.2.2.2.2.2.1 a.1 a.2).2.2.2.1, (h.2.2.2.2.2.1 b.1 b.2).2.2.2.1] at e
    exact Subtype.ext (List.inj_on_of_nodup_map h.2.2.2.2.2.2.1 a.2 b.2 e)
  · intro y hy hn s
    have hn' : ∀ p ∈ y.legs, p ∉ D.hubs.map fun k => (D.wireAt k).1 := fun p hp hm => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, -, m, i, -⟩ := h.2.2.2.2.2.1 k hk
      exact hn ⟨k, hk⟩ (List.inj_on_of_nodup_map hW.ids m hy (i.trans (leg_id hp)))
    refine congrArg List.prod (List.map_congr_left fun j _ => congrArg (val E id) ?_)
    rw [node_on fun p hp => (plain hy hp (hn' p hp) (ext2 r s) j).1]
    unfold DNode.node copyNode
    simp only [List.map_eq_flatMap]
    congr 1
    · exact List.flatMap_congr fun i hi => ((plain hy (List.mem_append_left _
        (List.mem_map_of_mem hi)) (hn' _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
          (ext2 r s) j).2.symm.trans (List.map_eq_flatMap ..))
    · exact List.flatMap_congr fun i hi => ((plain hy (List.mem_append_right _
        (List.mem_map_of_mem hi)) (hn' _ (List.mem_append_right _ (List.mem_map_of_mem hi)))
          (ext2 r s) j).2.symm.trans (List.map_eq_flatMap ..))
  all_goals
    have hub : ∀ k : Hub D, D.boxed (D.hubNode k.1).id = false ∧
        (∀ i < (D.hubNode k.1).ins.length, (⟨(D.hubNode k.1).id, false, i⟩ : Port) ∉
          D.hubs.map fun k => (D.wireAt k).1) ∧
        (∀ i < (D.hubNode k.1).outs.length, i ≠ (D.wireAt k.1).1.pos →
          (⟨(D.hubNode k.1).id, true, i⟩ : Port) ∉ D.hubs.map fun k => (D.wireAt k).1) ∧
        (⟨(D.hubNode k.1).id, true, (D.wireAt k.1).1.pos⟩ : Port) = (D.wireAt k.1).1 := fun k => by
      obtain ⟨o, -, -, i, -⟩ := h.2.2.2.2.2.1 k.1 k.2
      have hi := (mem_hubs.1 k.2).2
      simp only [into, Bool.and_eq_true, Bool.not_eq_true'] at hi
      refine ⟨i ▸ hi.1, fun a _ hm => ?_, fun a _ ha hm => ?_, ?_⟩
      · have := congrArg Port.out (hub_leg h k.2 rfl hm)
        rw [o] at this
        cases this
      · exact ha (congrArg Port.pos (hub_leg h k.2 rfl hm))
      · rw [i, ← o]
    have h12 : (D.wires.map (·.1) ++ D.wires.map (·.2)).Nodup := by
      have hall := hW.perm.nodup_iff.2 (legs_nodup_of D hW.ids)
      rw [← List.append_assoc] at hall
      exact (List.nodup_append.1 hall).1
    have at_hub : ∀ (k : Hub D) (σ₁ τ : ℕ → ℕ), D.value σ₁ τ (D.wireAt k.1).1 = τ k.1 :=
      fun k σ₁ τ => by
        have hk := (mem_hubs.1 k.2).1
        exact value_wire D h12 (by
          rw [wireAt_get hk]; exact (wire_not_bnd hW (List.getElem_mem hk)).1) _ _ k.1 hk
          (.inl (congrArg Prod.fst (wireAt_get hk).symm))
  · intro s k
    obtain ⟨b, hI, hO, hp⟩ := hub k
    obtain ⟨-, -, hy, i, hlt, -⟩ := h.2.2.2.2.2.1 k.1 k.2
    simp only [ψ, b, cps, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    refine congrArg (val E id) ?_
    unfold DNode.node
    congr 1
    · rw [List.map_eq_flatMap, split_side _ (fun i =>
        D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, true, i⟩ []) [(s k (hubT r n) : ℕ)] hlt]
      · rfl
      · rw [hp]
        have e : D.cutVal σ' (D.wireVals x) (ext2 r s) (D.wireAt k.1).1 0 = s k (hubT r n) := by
          unfold cutVal
          rw [at_hub, if_pos ⟨k.2, rfl⟩]
          simp [ext2, k.2]
        exact congrArg (fun a => [a]) e
      · intro j hj hne
        have := (plain hy (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj)))
          (hO j hj hne) (ext2 r s) 0).1
        rw [b] at this
        exact congrArg (fun a => [a]) this
    · refine List.map_congr_left fun j hj => ?_
      have := (plain hy (List.mem_append_right _ (List.mem_map_of_mem hj))
        (hI j (List.mem_range.1 hj)) (ext2 r s) 0).1
      rw [b] at this
      exact this
  · intro k
    obtain ⟨b, hI, hO, hp⟩ := hub k
    obtain ⟨-, hK, hy, i, hlt, -⟩ := h.2.2.2.2.2.1 k.1 k.2
    refine (spider_fold_dir r E hφ hK _ _ _ (D.hubNode k.1).dim (D.hubNode k.1).ph n rfl
      fun j => D.wireVals x k.1 [j]).trans ?_
    simp only [φ, b, cps, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    refine congrArg (val E id) ?_
    unfold copyNode
    simp only
    have hy' : ∀ o j, (⟨(D.hubNode k.1).id, o, j⟩ : Port) ∈ (D.hubNode k.1).legs →
        (⟨(D.hubNode k.1).id, o, j⟩ : Port) ∉ (D.hubs.map fun k => (D.wireAt k).1) →
        ((rcidx (fun _ => n) (D.tail ⟨(D.hubNode k.1).id, o, j⟩)).map fun s =>
          D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, o, j⟩ (at1 false 0 ++ s)) =
          [D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, o, j⟩ []] := fun o j a a' => by
      have := (plain hy a a' (fun _ => 0) 0).2
      rw [b] at this
      exact this
    congr 1
    · refine (split_side _ (fun i =>
        D.copyVal σ' (D.wireVals x) ⟨(D.hubNode k.1).id, true, i⟩ []) _ hlt ?_ ?_).symm
      · rw [hp, (h.2.1 _ hy).2.2.2.2 (D.wireAt k.1).1 (hp ▸ List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.2 hlt))),
          decide_eq_true (List.mem_map.2 ⟨k.1, k.2, rfl⟩), rcidx_one, List.map_map]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, copyVal, at_hub]
        rfl
      · intro j hj hne
        exact hy' _ _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj)))
          (hO j hj hne)
    · rw [List.map_eq_flatMap]
      exact List.flatMap_congr fun j hj => (hy' _ _ (List.mem_append_right _
        (List.mem_map_of_mem hj)) (hI j (List.mem_range.1 hj))).symm

/-- `D` at `n` copies is its cut at `n` copies. -/
theorem cut_diagrams {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ) (a : ℂ) :
    DEqual E a ((D.cut c r).famExpand n) a (D.expandK fun _ => n) := by
  have hW := WF_of_WFb h.1
  have hb : ((D.cut c r).famExpand n).bdims = (D.expandK fun _ => n).bdims := by
    rw [FamDiagram.bdims_fam h.2.2.2.2.2.2.2.2, bdims_expandK hW, SL_cut h]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hi, -⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
    have e : (D.cut c r).base.bnd.getD x.1 Port.dflt = D.bnd[x.1] := List.getD_eq_getElem _ _ hi
    rw [e, List.getD_eq_getElem _ _ hi]
    exact (h.2.2.2.1 _ (List.getElem_mem hi)).2.2
  refine ⟨hb, fun σ hσ => ?_⟩
  rw [eval_cut h hφ n σ fun i hi => ?_]
  have hl : ((D.cut c r).famExpand n).bnd.length = (D.expandK fun _ => n).bnd.length := by
    have := congrArg List.length hb
    simpa [bdims] using this
  exact hb ▸ hσ i (hl ▸ hi)

omit h in
theorem inRange_of {X Y : Diagram} (e : X.bdims = Y.bdims) {E : Env} {σ : ℕ → ℕ}
    (hσ : X.InRange E σ) : Y.InRange E σ := by
  have hl : X.bnd.length = Y.bnd.length := by simpa [bdims] using congrArg List.length e
  exact fun i hi => e ▸ hσ i (hl ▸ hi)

/-- An equation of the cut as one of the diagram, on the left. -/
theorem cut_left {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ) {a b : ℂ} {Y : Diagram}
    (e : DEqual E a ((D.cut c r).famExpand n) b Y) : DEqual E a (D.expandK fun _ => n) b Y := by
  have k := cut_diagrams h hφ n a
  exact ⟨k.1.symm.trans e.1, fun σ hσ =>
    (k.2 σ (inRange_of k.1.symm hσ)).symm.trans (e.2 σ (inRange_of k.1.symm hσ))⟩

/-- An equation of the cut as one of the diagram, on the right. -/
theorem cut_right {E : Env} (hφ : ∀ t, E.phase 0 t = 0) (n : ℕ) {a b : ℂ} {Y : Diagram}
    (e : DEqual E a Y b ((D.cut c r).famExpand n)) : DEqual E a Y b (D.expandK fun _ => n) := by
  have k := cut_diagrams h hφ n b
  exact ⟨e.1.trans k.1, fun σ hσ => (e.2 σ hσ).trans (k.2 σ (inRange_of e.1 hσ))⟩

end fit

end Diagram

end ArchytasZX
