/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatNode

/-!
# Circuits of gates and pair gates in one box

`OneBox F cls root par K b m`: a boxed diagram of Z spiders, other gates and pair boxes, every leg
of the one dimension `0`. `cls` names the wire value a leg carries in its copy: `0 … b - 1` the
boundary slots, `b … b + m - 1` the summed ones; `par` steps from a leg to a neighbour that carries
the same value, `root c` is where `K + 1` steps end. `box_eval`: the entry of the expansion as a sum
over the digit lists `Dg d n m`, and `weight_box` the summand as a product over copies.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

/-- The `n`-digit words over `d`. -/
def Word (d n : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range d

/-- A word as a function on `ℕ`, `0` past its end. -/
def ext {n : ℕ} (z : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then z ⟨j, h⟩ else 0

theorem ext_lt {d n : ℕ} {z : Fin n → ℕ} (hz : z ∈ Word d n) {j : ℕ} (hj : j < n) : ext z j < d := by
  simpa [ext, hj] using Finset.mem_range.1 (Fintype.mem_piFinset.1 hz ⟨j, hj⟩)

/-- A word put before a list. -/
def consE (n : ℕ) : (Fin n → ℕ) × List (Fin n → ℕ) ↪ List (Fin n → ℕ) where
  toFun p := p.1 :: p.2
  inj' := fun p q h => by
    have h : p.1 :: p.2 = q.1 :: q.2 := h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem consE_mk {n : ℕ} (z : Fin n → ℕ) (a : List (Fin n → ℕ)) : consE n (z, a) = z :: a := rfl

/-- The lists of `m` words. -/
def Dg (d n : ℕ) : ℕ → Finset (List (Fin n → ℕ))
  | 0 => {[]}
  | m + 1 => (Word d n ×ˢ Dg d n m).map (consE n)

theorem sum_Dg_zero (d n : ℕ) (g : List (Fin n → ℕ) → ℂ) : ∑ a ∈ Dg d n 0, g a = g [] := by simp [Dg]

theorem sum_Dg_succ (d n m : ℕ) (g : List (Fin n → ℕ) → ℂ) :
    ∑ a ∈ Dg d n (m + 1), g a = ∑ z ∈ Word d n, ∑ a ∈ Dg d n m, g (z :: a) := by
  rw [Dg, Finset.sum_map, Finset.sum_product]
  rfl

theorem mem_Dg {d n : ℕ} : ∀ {m : ℕ} {l : List (Fin n → ℕ)},
    l ∈ Dg d n m ↔ l.length = m ∧ ∀ z ∈ l, z ∈ Word d n
  | 0, l => by
    simp only [Dg, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · exact fun h => List.length_eq_zero_iff.1 h.1
  | m + 1, l => by
    simp only [Dg, Finset.mem_map, Finset.mem_product, consE_mk, Prod.exists]
    constructor
    · rintro ⟨z, a, ⟨hz, ha⟩, rfl⟩
      obtain ⟨h1, h2⟩ := mem_Dg.1 ha
      exact ⟨by simp [h1], fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hz
        · exact h2 w hw⟩
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons z a =>
        exact ⟨z, a, ⟨h2 z List.mem_cons_self,
          mem_Dg.2 ⟨by simpa using h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩⟩, rfl⟩

/-- Word `t` of a list, as a function on `ℕ`. -/
def wd {n : ℕ} (a : List (Fin n → ℕ)) (t : ℕ) : ℕ → ℕ := ext (a.getD t fun _ => 0)

/-- The value of class `c` in copy `j`: a boundary digit, or a summed one. -/
def clv (b n : ℕ) (σ : ℕ → ℕ) (a : List (Fin n → ℕ)) (c j : ℕ) : ℕ :=
  if c < b then σ (c * n + j) else wd a (c - b) j

/-- `p` and `q` carry the same value in every copy: one leg, the two ends of a wire, or two legs of
a Z spider. -/
def Near (F : FamDiagram) (p q : Port) : Prop :=
  p = q ∨ (p, q) ∈ F.base.wires ∨ (q, p) ∈ F.base.wires ∨
    ∃ x ∈ F.base.nodes, x.kind = .Z ∧ p.node = x.id ∧ q.node = x.id ∧
      p.pos < (if p.out then x.outs.length else x.ins.length) ∧
      q.pos < (if q.out then x.outs.length else x.ins.length)

instance (F : FamDiagram) (p q : Port) : Decidable (F.Near p q) := by unfold Near; infer_instance

/-- The legs of the pair boxes. -/
def pairLegs (F : FamDiagram) : List Port := F.pairs.flatMap fun q => [q.left, q.right]

/-- A diagram of Z spiders, other gates and pair boxes in one box (see the module text). -/
structure OneBox (F : FamDiagram) (cls : Port → ℕ) (root : ℕ → Port) (par : Port → Port)
    (K b m : ℕ) : Prop where
  flat : FlatF F
  links : F.links = []
  legs : F.legs = []
  bnd : F.base.bnd.length = b
  inbox : ∀ p ∈ F.used, inBoxes F.base.boxes p.node = true
  nbox : ∀ x ∈ F.base.nodes, inBoxes F.base.boxes x.id = true ∧ x.dim = 0 ∧
    F.dim.lookup x.id = none
  pdim : ∀ p ∈ F.used, F.base.portDim p = 0
  pout : ∀ p ∈ F.pairs, p.node.outs.getD 0 0 = 0
  kind : ∀ x ∈ F.base.nodes, (⟨x.id, true, 0⟩ : Port) ∉ F.pairLegs ∧
    ((x.kind = .Z ∧ 0 < x.outs.length) ∨
      (x.kind = .F ∧ x.outs.length = 1 ∧ x.ins.length = 1 ∧ (⟨x.id, false, 0⟩ : Port) ∉ F.pairLegs) ∨
      (x.kind ≠ .Z ∧ x.kind ≠ .F ∧ (∀ a < x.outs.length, (⟨x.id, true, a⟩ : Port) ∉ F.pairLegs) ∧
        ∀ a < x.ins.length, (⟨x.id, false, a⟩ : Port) ∉ F.pairLegs))
  zcls : ∀ x ∈ F.base.nodes, x.kind = .Z →
    (∀ a < x.outs.length, cls ⟨x.id, true, a⟩ = cls ⟨x.id, true, 0⟩) ∧
      ∀ a < x.ins.length, cls ⟨x.id, false, a⟩ = cls ⟨x.id, true, 0⟩
  wcls : ∀ w ∈ F.base.wires, cls w.1 = cls w.2 ∧ w.1 ∉ F.pairLegs ∧ w.2 ∉ F.pairLegs
  bcls : ∀ i < b, cls (F.base.bnd.getD i ⟨0, true, 0⟩) = i
  clt : ∀ p ∈ F.used, cls p < b + m
  near : ∀ p ∈ F.used, F.Near p (par p) ∧ par p ∈ F.used ∧ par p ∉ F.pairLegs
  reach : ∀ p ∈ F.used, par^[K + 1] p = root (cls p)
  broot : ∀ i < b, root i = F.base.bnd.getD i ⟨0, true, 0⟩
  froot : ∀ t < m, root (b + t) ∈ F.used ∧ root (b + t) ∉ F.pairLegs ∧ cls (root (b + t)) = b + t ∧
    root (b + t) ∈ F.base.wires.map (·.1)

/-- `OneBox` of a literal. -/
macro "oneBox" : tactic => `(tactic| exact
  { flat := by flatF, links := rfl, legs := rfl, bnd := rfl, inbox := by decide, nbox := by decide,
    pdim := by decide, pout := by decide, kind := by decide, zcls := by decide, wcls := by decide,
    bcls := by decide, clt := by decide, near := by decide, reach := by decide, broot := by decide,
    froot := by decide })

namespace OneBox

variable {F : FamDiagram} {cls : Port → ℕ} {root : ℕ → Port} {par : Port → Port} {K b m n : ℕ}
  {E : Env} {σ : ℕ → ℕ}

/-- The legs' values at the summed words `a`. -/
def vals (cls : Port → ℕ) (b n : ℕ) (σ : ℕ → ℕ) (a : List (Fin n → ℕ)) (p : Port) (j _ : ℕ) : ℕ :=
  clv b n σ a (cls p) j

theorem cn_eq (h : OneBox F cls root par K b m) {x : DNode} (hx : x ∈ F.base.nodes) :
    F.cn n x.id = n := cn_in (h.nbox x hx).1

theorem one (_h : OneBox F cls root par K b m) {p : Port} (hp : p ∉ F.pairLegs) (j : ℕ) :
    F.cnt n j p = 1 := fcnt_one hp j

theorem dim0 (h : OneBox F cls root par K b m) {p : Port} (hp : p ∈ F.used) (j : ℕ) :
    F.dimC n p j = 0 := by
  unfold dimC ixAt
  rw [h.legs]
  exact h.pdim p hp

theorem nd0 (h : OneBox F cls root par K b m) {x : DNode} (hx : x ∈ F.base.nodes) (j : ℕ) :
    ixAt n F.dim x.id j x.dim = 0 := by
  unfold ixAt
  rw [(h.nbox x hx).2.2]
  exact (h.nbox x hx).2.1

/-- One step keeps the value. -/
theorem step (h : OneBox F cls root par K b m) {u : Port → ℕ → ℕ → ℕ} (hc : F.Cons n E σ u)
    (hw : F.Weight n E u ≠ 0) {p : Port} (hp : p ∈ F.used) {i j : ℕ} (hj : j < n)
    (hi : i < F.cnt n j p) : u p j i = u (par p) j 0 := by
  obtain ⟨hn, -, hq⟩ := h.near p hp
  have cwire : ∀ w ∈ F.base.wires, u w.1 j 0 = u w.2 j 0 := fun w hw' => by
    have hu : w.1 ∈ F.used := by
      unfold used
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨w, hw', by simp⟩)))
    exact (hc.wire w hw' j (by rw [cn_in (h.inbox _ hu)]; exact hj)).1
  rcases hn with e | e | e | ⟨x, hx, hk, h1, h2, h3, h4⟩
  · rw [← e] at hq ⊢
    rw [h.one hq] at hi
    obtain rfl : i = 0 := by omega
    rfl
  · rw [h.one (h.wcls _ e).2.1] at hi
    obtain rfl : i = 0 := by omega
    exact cwire _ e
  · rw [h.one (h.wcls _ e).2.2] at hi
    obtain rfl : i = 0 := by omega
    exact (cwire _ e).symm
  · obtain ⟨k, -, k1, k2⟩ := Z_const hk (Weight_ne hw x hx j (by rw [h.cn_eq hx]; exact hj))
    have key : ∀ (r : Port) (i : ℕ), r.node = x.id →
        r.pos < (if r.out then x.outs.length else x.ins.length) → i < F.cnt n j r → u r j i = k := by
      rintro ⟨r, o, a⟩ i hr ha hi
      simp only at hr ha
      subst hr
      cases o
      · exact k2 a (by simpa using ha) i hi
      · exact k1 a (by simpa using ha) i hi
    rw [key p i h1 h3 hi, key (par p) 0 h2 h4 (by rw [h.one hq]; omega)]

theorem walk (h : OneBox F cls root par K b m) {u : Port → ℕ → ℕ → ℕ} (hc : F.Cons n E σ u)
    (hw : F.Weight n E u ≠ 0) {j : ℕ} (hj : j < n) : ∀ (k : ℕ) {p : Port}, p ∈ F.used → ∀ {i : ℕ},
      i < F.cnt n j p → u p j i = u (par^[k + 1] p) j 0
  | 0, p, hp, i, hi => h.step hc hw hp hj hi
  | k + 1, p, hp, i, hi => by
    rw [h.step hc hw hp hj hi, Function.iterate_succ_apply]
    exact h.walk hc hw hj k (h.near p hp).2.1 (by rw [h.one (h.near p hp).2.2]; omega)

/-- Every leg carries the value at its class's root. -/
theorem val_root (h : OneBox F cls root par K b m) {u : Port → ℕ → ℕ → ℕ} (hc : F.Cons n E σ u)
    (hw : F.Weight n E u ≠ 0) {p : Port} (hp : p ∈ F.used) {i j : ℕ} (hj : j < n)
    (hi : i < F.cnt n j p) : u p j i = u (root (cls p)) j 0 := by
  rw [h.walk hc hw hj K hp hi, h.reach p hp]

theorem clv_lt (hσ : ∀ i < b * n, σ i < E.dimv 0) {a : List (Fin n → ℕ)}
    (ha : a ∈ Dg (E.dimv 0) n m) {c j : ℕ} (hc : c < b + m) (hj : j < n) :
    clv b n σ a c j < E.dimv 0 := by
  unfold clv
  split_ifs with hb
  · refine hσ _ ?_
    calc c * n + j < c * n + n := by omega
      _ = (c + 1) * n := by ring
      _ ≤ b * n := Nat.mul_le_mul_right n hb
  · obtain ⟨h1, h2⟩ := mem_Dg.1 ha
    have ht : c - b < a.length := by omega
    unfold wd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact ext_lt (h2 _ (List.getElem_mem ht)) hj

/-- The entry of the expansion as a sum over the summed words. -/
theorem box_eval (h : OneBox F cls root par K b m) (hσ : ∀ i < b * n, σ i < E.dimv 0) :
    (F.famExpand n).eval E σ = ∑ a ∈ Dg (E.dimv 0) n m, F.Weight n E (vals cls b n σ a) := by
  have hu1 : ∀ w ∈ F.base.wires, w.1 ∈ F.used := fun w hw' => by
    unfold used
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨w, hw', by simp⟩)))
  have hup : ∀ p ∈ F.pairs, p.left ∈ F.used ∧ p.right ∈ F.used := fun p hp => by
    unfold used
    exact ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
      List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩
  refine fam_eval h.flat n E σ _ (vals cls b n σ) (fun a ha => ?_) (fun u hc hw => ?_)
    fun a ha a' ha' he => ?_
  · refine ⟨fun i hi t ht => ?_, fun w hw' j hj => ?_, fun _ l hl => ?_, fun _ l hl => ?_,
      fun p hp j k hjk hk => ⟨?_, ?_⟩⟩
    · have hb := h.bcls i (h.bnd ▸ hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hb
      have hb : cls F.base.bnd[i] = i := hb
      simp [vals, hb, clv, h.bnd ▸ hi]
    · rw [cn_in (h.inbox _ (hu1 w hw'))] at hj
      refine ⟨by simp [vals, (h.wcls w hw').1], ?_⟩
      rw [h.dim0 (hu1 w hw')]
      exact clv_lt hσ ha (h.clt _ (hu1 w hw')) hj
    · rw [h.links] at hl; simp at hl
    · rw [h.links] at hl; simp at hl
    · rw [h.dim0 (hup p hp).1]
      exact clv_lt hσ ha (h.clt _ (hup p hp).1) (by omega)
    · rw [h.pout p hp]
      exact clv_lt hσ ha (h.clt _ (hup p hp).2) hk
  · refine ⟨(List.range m).map fun t (j : Fin n) => u (root (b + t)) j 0, mem_Dg.2 ⟨by simp, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_
      obtain ⟨h1, -, -, h4⟩ := h.froot t (List.mem_range.1 ht)
      obtain ⟨w, hw', e⟩ := List.mem_map.1 h4
      have := (hc.wire w hw' j (by rw [cn_in (h.inbox _ (hu1 w hw'))]; exact j.2)).2
      rw [h.dim0 (hu1 w hw')] at this
      rw [← e]; exact this
    · rintro p j i ⟨hp, hj, hi⟩
      rw [cn_in (h.inbox p hp)] at hj
      rw [h.val_root hc hw hp hj hi]
      unfold vals clv
      split_ifs with hb
      · have hi' : cls p < F.base.bnd.length := h.bnd ▸ hb
        rw [h.broot _ hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        exact hc.bnd _ hi' j hj
      · have ht : cls p - b < m := by have := h.clt p hp; omega
        unfold wd
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
        simp [ext, hj, show b + (cls p - b) = cls p by omega]
  · obtain ⟨l1, -⟩ := mem_Dg.1 ha
    obtain ⟨l2, -⟩ := mem_Dg.1 ha'
    refine List.ext_getElem (by omega) fun t h1 h2 => funext fun j => ?_
    obtain ⟨r1, r2, r3, -⟩ := h.froot t (by omega)
    have := he (root (b + t)) j 0 ⟨r1, by rw [cn_in (h.inbox _ r1)]; exact j.2,
      by rw [h.one r2]; omega⟩
    simpa [vals, r3, clv, wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, ext] using this

/-- The entry of node `x` in copy `j` at the class values `c`. -/
noncomputable def nodeV (F : FamDiagram) (n : ℕ) (E : Env) (cls : Port → ℕ) (c : ℕ → ℕ → ℕ) (x : DNode)
    (j : ℕ) : ℂ :=
  if x.kind = .F then fou (E.dimv 0) (c (cls ⟨x.id, true, 0⟩) j) (c (cls ⟨x.id, false, 0⟩) j)
  else if x.kind = .Z then ex (E.phase (ixAt n F.ph x.id j x.ph) (c (cls ⟨x.id, true, 0⟩) j))
  else val E id ⟨x.kind, (List.range x.outs.length).map fun a => c (cls ⟨x.id, true, a⟩) j,
    (List.range x.ins.length).map fun a => c (cls ⟨x.id, false, a⟩) j, 0, ixAt n F.ph x.id j x.ph⟩

/-- The summand as a product over copies and pairs of copies. -/
theorem weight_box (h : OneBox F cls root par K b m) (hσ : ∀ i < b * n, σ i < E.dimv 0)
    {a : List (Fin n → ℕ)} (ha : a ∈ Dg (E.dimv 0) n m) :
    F.Weight n E (vals cls b n σ a) =
      (F.base.nodes.map fun x => ∏ j ∈ Finset.range n, nodeV F n E cls (clv b n σ a) x j).prod *
        (F.pairs.map fun p => ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          F.pairW n E (vals cls b n σ a) p (j, j + 1 + k)).prod := by
  unfold Weight
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
    rw [h.cn_eq hx, prod_range_list]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    obtain ⟨hq, hk | ⟨hk, h1, h2, h3⟩ | ⟨hz, hf, h1, h2⟩⟩ := h.kind x hx
    · have hpu : (⟨x.id, true, 0⟩ : Port) ∈ F.used := (h.flat.cover x hx).1 0 hk.2
      rw [Z_val (k := clv b n σ a (cls ⟨x.id, true, 0⟩) j) hk.1
        (by rw [h.nd0 hx]; exact clv_lt hσ ha (h.clt _ hpu) hj) true 0 (by simpa using hk.2)
        (by rw [h.one hq]; omega)
        (fun i hi _ _ => by simp [vals, (h.zcls x hx hk.1).1 i hi])
        (fun i hi _ _ => by simp [vals, (h.zcls x hx hk.1).2 i hi])]
      simp [nodeV, hk.1]
    · have hd := h.nd0 (n := n) hx j
      obtain ⟨id, kind, dim, ph, outs, ins⟩ := x
      obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 h1
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 h2
      simp only at hk hd hq h3
      subst hk
      rw [F_val (h.one hq j) (h.one h3 j), hd]
      simp [nodeV, vals]
    · have side : ∀ (o : Bool) (len : ℕ), (∀ a < len, (⟨x.id, o, a⟩ : Port) ∉ F.pairLegs) →
          F.sideV n (vals cls b n σ a) x.id o len j =
            (List.range len).map fun k => clv b n σ a (cls ⟨x.id, o, k⟩) j := fun o len hl => by
        have e : ∀ k ∈ List.range len, (List.range (F.cnt n j ⟨x.id, o, k⟩)).map
            (vals cls b n σ a ⟨x.id, o, k⟩ j) = [clv b n σ a (cls ⟨x.id, o, k⟩) j] := fun k hk => by
          rw [h.one (hl k (List.mem_range.1 hk))]
          rfl
        unfold sideV
        rw [List.flatMap_congr e, List.map_eq_flatMap]
      unfold nodeV nodeW
      rw [if_neg hf, if_neg hz, h.nd0 hx, side true _ h1, side false _ h2]
  · refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    rw [prod_jk]

end OneBox

end FamDiagram

end ArchytasZX
