/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdFam
import ArchytasZX.Cyclo

/-!
# Families of bounded width at every copy count

For a family diagram without pair boxes at fixed dimensions the entry at `n` copies is
`Σ_{a, b} out a b * (T 0 ⋯ T (n - 1)) a b` (`entry`), `a` and `b` the values of the links before
the first and after the last copy, `T j` the entry of copy `j` between two cuts (`stepV`), `out`
that of the nodes outside the boxes (`outV`).

`bounded_width`: two such families are equal at every `n ≥ lo` when the span of finitely many
pairs of matrices, per residue of the copy, holds the pair at `lo`, is mapped into the next by
every copy and is killed by the two sides' `out`. The condition `cert` is decidable: entries are
formal sums of roots of unity times monomials in the phase parameters (`El`), read as complex
numbers by `ev`.
-/

namespace ArchytasZX

open Finset FamDiagram Diagram

namespace BW

/-! ## Sums over chains -/

/-- The product of the steps `T 0`, …, `T (n - 1)`. -/
noncomputable def prodM {C : Type} [Fintype C] [DecidableEq C] (T : ℕ → C → C → ℂ) :
    ℕ → C → C → ℂ
  | 0, a, c => if a = c then 1 else 0
  | n + 1, a, c => ∑ b, prodM T n a b * T n b c

theorem sum_chain {C : Type} [Fintype C] [DecidableEq C] (T : ℕ → C → C → ℂ) (n : ℕ)
    (g : C → C → ℂ) :
    ∑ c : Fin (n + 1) → C, g (c 0) (c (Fin.last n)) * ∏ j : Fin n, T j (c j.castSucc) (c j.succ) =
      ∑ a, ∑ b, g a b * prodM T n a b := by
  induction n generalizing g with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) C).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [prodM, Equiv.funUnique]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => C).sum_comp, Fintype.sum_prod_type_right]
    have h := ih fun a c => ∑ v, g a v * T n c v
    have e : ∀ p : Fin (n + 1) → C, (∑ v, (g ((Fin.snoc p v : Fin (n + 2) → C) 0)
        ((Fin.snoc p v : Fin (n + 2) → C) (Fin.last (n + 1))) *
        ∏ j : Fin (n + 1), T j ((Fin.snoc p v : Fin (n + 2) → C) j.castSucc)
          ((Fin.snoc p v : Fin (n + 2) → C) j.succ))) =
        (∑ v, g (p 0) v * T n (p (Fin.last n)) v) *
          ∏ j : Fin n, T j (p j.castSucc) (p j.succ) := by
      intro p
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fin.prod_univ_castSucc]
      have h0 : (Fin.snoc p v : Fin (n + 2) → C) 0 = p 0 := by
        rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
      have hs : ∀ j : Fin n, (Fin.snoc p v : Fin (n + 2) → C) j.castSucc.succ = p j.succ := by
        intro j
        rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
      have hl : (Fin.snoc p v : Fin (n + 2) → C) (Fin.last n).succ = v := by
        rw [Fin.succ_last, Fin.snoc_last]
      simp only [h0, hs, hl, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      ring
    refine (Finset.sum_congr rfl fun p _ => e p).trans (h.trans ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [prodM, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring

/-! ## Wire values split into outside, cut and inner ones -/

/-- The wires: outside ones, link pieces, inner ones per copy. -/
abbrev Wi (o l i n : ℕ) := Fin o ⊕ ((Σ _ : Fin (n + 1), Fin l) ⊕ (Σ _ : Fin n, Fin i))

/-- Their dimensions. -/
def wdim {o l i : ℕ} (n : ℕ) (a : Fin o → ℕ) (b : Fin l → ℕ) (c : Fin i → ℕ) : Wi o l i n → ℕ :=
  Sum.elim a (Sum.elim (fun s => b s.2) fun s => c s.2)

/-- Values on the wires from those on the three parts. -/
def glue {o l i n : ℕ} {a : Fin o → ℕ} {b : Fin l → ℕ} {c : Fin i → ℕ}
    (x : (k : Fin o) → Fin (a k)) (y : Fin (n + 1) → (k : Fin l) → Fin (b k))
    (z : Fin n → (k : Fin i) → Fin (c k)) : (w : Wi o l i n) → Fin (wdim n a b c w)
  | .inl k => x k
  | .inr (.inl s) => y s.1 s.2
  | .inr (.inr s) => z s.1 s.2

/-- `glue` as an equivalence. -/
def glueE {o l i : ℕ} (n : ℕ) (a : Fin o → ℕ) (b : Fin l → ℕ) (c : Fin i → ℕ) :
    (((k : Fin o) → Fin (a k)) × (Fin (n + 1) → (k : Fin l) → Fin (b k)) ×
      (Fin n → (k : Fin i) → Fin (c k))) ≃ ((w : Wi o l i n) → Fin (wdim n a b c w)) where
  toFun p := glue p.1 p.2.1 p.2.2
  invFun x := (fun k => x (.inl k), fun t k => x (.inr (.inl ⟨t, k⟩)),
    fun j k => x (.inr (.inr ⟨j, k⟩)))
  left_inv _ := rfl
  right_inv x := by
    funext w
    rcases w with k | ⟨t, k⟩ | ⟨j, k⟩ <;> rfl

/-- The values `x` as a list. -/
def lst {k : ℕ} {b : Fin k → ℕ} (x : (i : Fin k) → Fin (b i)) : List ℕ :=
  List.ofFn fun i => (x i : ℕ)

theorem lst_getD {k : ℕ} {b : Fin k → ℕ} (x : (i : Fin k) → Fin (b i)) (i : ℕ) (h : i < k) :
    (lst x).getD i 0 = x ⟨i, h⟩ := by
  simp [lst, h]

theorem lst_inj {k : ℕ} {b : Fin k → ℕ} {x y : (i : Fin k) → Fin (b i)} : lst x = lst y ↔ x = y := by
  constructor
  · intro h
    funext i
    have := congrFun (List.ofFn_injective h) i
    exact Fin.ext this
  · rintro rfl; rfl

/-- A chain family's sum over the wires as a matrix product. -/
theorem sum_wires {o l i : ℕ} (n : ℕ) (a : Fin o → ℕ) (b : Fin l → ℕ) (c : Fin i → ℕ)
    (Φ : List ℕ → List ℕ → List ℕ → ℂ) (Ψ : ℕ → List ℕ → List ℕ → List ℕ → ℂ) :
    ∑ x : (w : Wi o l i n) → Fin (wdim n a b c w),
      Φ (lst fun k => x (.inl k)) (lst fun k => x (.inr (.inl ⟨0, k⟩)))
          (lst fun k => x (.inr (.inl ⟨Fin.last n, k⟩))) *
        ∏ j : Fin n, Ψ j (lst fun k => x (.inr (.inr ⟨j, k⟩)))
          (lst fun k => x (.inr (.inl ⟨j.castSucc, k⟩))) (lst fun k => x (.inr (.inl ⟨j.succ, k⟩))) =
      ∑ p : (k : Fin l) → Fin (b k), ∑ q : (k : Fin l) → Fin (b k),
        (∑ x : (k : Fin o) → Fin (a k), Φ (lst x) (lst p) (lst q)) *
          prodM (fun j (p q : (k : Fin l) → Fin (b k)) =>
            ∑ z : (k : Fin i) → Fin (c k), Ψ j (lst z) (lst p) (lst q)) n p q := by
  rw [← (glueE n a b c).sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [← sum_chain, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rfl

/-- Every list of values below `ds`. -/
def vecs : List ℕ → List (List ℕ)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun v => (vecs ds).map (v :: ·)

theorem sum_flatMap' {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_range_list (d : ℕ) (f : ℕ → ℂ) : ∑ v : Fin d, f v = ((List.range d).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range f d, fsum_list]

theorem sum_vecs : ∀ {k : ℕ} (b : Fin k → ℕ) (f : List ℕ → ℂ),
    ∑ x : (i : Fin k) → Fin (b i), f (lst x) = ((vecs (List.ofFn b)).map f).sum := by
  intro k
  induction k with
  | zero => intro b f; simp [vecs, lst]
  | succ k ih =>
    intro b f
    rw [← (Fin.consEquiv fun i => Fin (b i)).sum_comp, Fintype.sum_prod_type, List.ofFn_succ]
    simp only [vecs, sum_flatMap', List.map_map]
    rw [← sum_range_list (b 0) fun v => ((vecs (List.ofFn fun i => b i.succ)).map (f ∘ (v :: ·))).sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← ih (fun i => b i.succ) (f ∘ ((v : ℕ) :: ·))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [lst, List.ofFn_succ, Fin.consEquiv]

theorem mem_vecs {k : ℕ} (b : Fin k → ℕ) (x : (i : Fin k) → Fin (b i)) :
    lst x ∈ vecs (List.ofFn b) := by
  induction k with
  | zero => simp [vecs, lst]
  | succ k ih =>
    rw [List.ofFn_succ]
    refine List.mem_flatMap.2 ⟨x 0, List.mem_range.2 (x 0).2, List.mem_map.2
      ⟨_, ih (fun i => b i.succ) fun i => x i.succ, ?_⟩⟩
    simp [lst, List.ofFn_succ]

/-- `prodM` over lists of values. -/
noncomputable def prodL (Cs : List (List ℕ)) (T : ℕ → List ℕ → List ℕ → ℂ) :
    ℕ → List ℕ → List ℕ → ℂ
  | 0, a, c => if a = c then 1 else 0
  | n + 1, a, c => (Cs.map fun b => prodL Cs T n a b * T n b c).sum

theorem prodM_lst {k : ℕ} (b : Fin k → ℕ) (T : ℕ → List ℕ → List ℕ → ℂ) (n : ℕ)
    (x y : (i : Fin k) → Fin (b i)) : prodM (fun j x y => T j (lst x) (lst y)) n x y =
      prodL (vecs (List.ofFn b)) T n (lst x) (lst y) := by
  induction n generalizing y with
  | zero => simp [prodM, prodL, lst_inj]
  | succ n ih =>
    simp only [prodM, prodL]
    rw [← sum_vecs b fun z => prodL (vecs (List.ofFn b)) T n (lst x) z * T n z (lst y)]
    exact Finset.sum_congr rfl fun z _ => by rw [ih]

/-! ## The entry of a family diagram -/

variable (F : FamDiagram)

/-- The template wires inside a box, or outside the boxes. -/
def wiresOf (s : Bool) : List (Port × Port) :=
  F.base.wires.filter fun w => F.base.boxed w.1.node == s

/-- The template nodes inside a box, or outside the boxes. -/
def nodesOf (s : Bool) : List DNode := F.base.nodes.filter fun x => F.base.boxed x.id == s

/-- The value at the template leg `q`: that of its wire in `W`, of its place in `A` or `Z`, else
of its slot. -/
def loc (W : List (Port × Port)) (A Z : List Port) (u a z s : List ℕ) (q : Port) : ℕ :=
  match W.findIdx? fun w => decide (w.1 = q ∨ w.2 = q) with
  | some i => u.getD i 0
  | none => match A.findIdx? fun p => decide (p = q) with
    | some i => a.getD i 0
    | none => match Z.findIdx? fun p => decide (p = q) with
      | some i => z.getD i 0
      | none => s.getD (F.base.bnd.findIdx fun p => decide (p = q)) 0

/-- Copy `j` at the count `n` of the template node `x`, its leg values read by `r`. -/
def nodeOf (n j : ℕ) (r : Port → ℕ) (x : DNode) : Node :=
  ⟨x.kind, (List.range x.outs.length).map fun i => r ⟨x.id, true, i⟩,
    (List.range x.ins.length).map fun i => r ⟨x.id, false, i⟩, x.dim, ixAt n F.ph x.id j x.ph⟩

/-- The nodes of one copy between the cuts `c` and `c'`. -/
def stepN (n j : ℕ) (s u c c' : List ℕ) : List Node :=
  (nodesOf F true).map (nodeOf F n j (loc F (wiresOf F true) (F.links.map (·.l2))
    (F.links.map (·.l1)) u c c' s))

/-- The nodes outside the boxes between the first cut `a` and the last one `z`. -/
def outN (n : ℕ) (s u a z : List ℕ) : List Node :=
  (nodesOf F false).map (nodeOf F n 0 (loc F (wiresOf F false) (F.links.map (·.e2))
    (F.links.map (·.e1)) u a z s))

/-- The dimension values of wires, cuts and slots. -/
def wd (E : Env) (s : Bool) : List ℕ := (wiresOf F s).map fun w => E.dimv (F.base.portDim w.1)

/-- The dimension values of a cut. -/
def cd (E : Env) : List ℕ := F.links.map fun l => E.dimv (F.base.portDim l.l1)

/-- The place on the boundary of copy `j` of the template slot `i`. -/
def posn (n i j : ℕ) : ℕ :=
  (F.base.SL fun _ => n).findIdx fun x => decide (x.1 = i ∧ x.2.headD 0 = j)

/-- The boundary values `σ` at copy `j` of the template slots of boxed nodes, or at those of
nodes outside the boxes, `0` elsewhere. -/
def slotV (n : ℕ) (σ : ℕ → ℕ) (s : Bool) (j : ℕ) : List ℕ :=
  (List.range F.base.bnd.length).map fun i =>
    if F.base.boxed (F.base.bnd.getD i Port.dflt).node = s then σ (posn F n i j) else 0

/-- The entry of copy `j`. -/
noncomputable def stepV (E : Env) (n : ℕ) (σ : ℕ → ℕ) (j : ℕ) (c c' : List ℕ) : ℂ :=
  ((vecs (wd F E true)).map fun u =>
    ((stepN F n j (slotV F n σ true j) u c c').map (val E id)).prod).sum

/-- The entry of the nodes outside the boxes. -/
noncomputable def outV (E : Env) (n : ℕ) (σ : ℕ → ℕ) (a z : List ℕ) : ℂ :=
  ((vecs (wd F E false)).map fun u =>
    ((outN F n (slotV F n σ false 0) u a z).map (val E id)).prod).sum

/-- No pair boxes, no dimension that reads a copy, and links of one dimension. -/
def Plain : Prop := F.FamFit ∧ F.pairs = [] ∧ F.dim = [] ∧ F.legs = [] ∧
  ∀ l ∈ F.links, F.base.portDim l.e2 = F.base.portDim l.l1

instance : Decidable (Plain F) := by
  unfold Plain
  have : Decidable (F.pairs = []) := decidable_of_iff (F.pairs.isEmpty = true) (by simp)
  have : Decidable (F.dim = []) := decidable_of_iff (F.dim.isEmpty = true) (by simp)
  have : Decidable (F.legs = []) := decidable_of_iff (F.legs.isEmpty = true) (by simp)
  infer_instance

variable {F}

theorem loc_eq {W : List (Port × Port)} {A Z : List Port} {u a z s : List ℕ} {q : Port} {v : ℕ}
    (hu : ∀ i (h : i < W.length), W[i].1 = q ∨ W[i].2 = q → v = u.getD i 0)
    (ha : ∀ i (h : i < A.length), A[i] = q → v = a.getD i 0)
    (hz : ∀ i (h : i < Z.length), Z[i] = q → v = z.getD i 0)
    (hs : ∀ i (h : i < F.base.bnd.length), F.base.bnd[i] = q → v = s.getD i 0)
    (hq : (∃ w ∈ W, w.1 = q ∨ w.2 = q) ∨ q ∈ A ∨ q ∈ Z ∨ q ∈ F.base.bnd) :
    v = loc F W A Z u a z s q := by
  unfold loc
  split
  · next i h =>
    obtain ⟨hi, h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    exact hu i hi (of_decide_eq_true h)
  · next h =>
    have h1 := List.findIdx?_eq_none_iff.1 h
    split
    · next i h =>
      obtain ⟨hi, h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
      exact ha i hi (of_decide_eq_true h)
    · next h =>
      have h2 := List.findIdx?_eq_none_iff.1 h
      split
      · next i h =>
        obtain ⟨hi, h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
        exact hz i hi (of_decide_eq_true h)
      · next h =>
        have h3 := List.findIdx?_eq_none_iff.1 h
        have hb : q ∈ F.base.bnd := by
          rcases hq with ⟨w, hw, e⟩ | hq | hq | hq
          · exact absurd e (of_decide_eq_false (h1 w hw))
          · exact absurd rfl (of_decide_eq_false (h2 q hq))
          · exact absurd rfl (of_decide_eq_false (h3 q hq))
          · exact hq
        have hlt : F.base.bnd.findIdx (fun p => decide (p = q)) < F.base.bnd.length :=
          List.findIdx_lt_length_of_exists ⟨q, hb, by simp⟩
        exact hs _ hlt (of_decide_eq_true (List.findIdx_getElem (w := hlt)))

theorem prod_range_list' (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).prod = ∏ j : Fin n, f j := by
  rw [Fin.prod_univ_eq_prod_range f n]
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, List.range_succ, List.map_append, List.prod_append, ih]; simp

theorem card_Wi (o l i n : ℕ) : Fintype.card (Wi o l i n) = o + ((n + 1) * l + n * i) := by
  unfold Wi
  simp

theorem prod_split {α : Type} (p : α → Bool) (n : ℕ) (g : ℕ → α → ℂ) (l : List α) :
    ((l.flatMap fun x => (cps n (p x)).map fun j => g j x)).prod =
      ((l.filter fun x => p x == false).map (g 0)).prod *
        ∏ j : Fin n, ((l.filter fun x => p x == true).map (g j)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.prod_append, ih]
    cases h : p x
    · simp [h, cps, mul_assoc]
    · simp only [h, cps, ite_true, List.filter_cons, List.map_cons, List.prod_cons,
        beq_self_eq_true, Finset.prod_mul_distrib, prod_range_list']
      simp only [show (true == false) = false from rfl, Bool.false_eq_true, ite_false]
      ring

section entry

variable {n : ℕ} {f : ℕ → ℕ → ℕ}

theorem node_of (h : Plain F) (g : Port → ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) :
    (F.copyOf n f j x).node g = nodeOf F n j (fun q => g (F.leg n f j q 0)) x := by
  obtain ⟨-, hp, hd, hl, -⟩ := h
  rw [node_copy]
  have hs : ∀ out len, F.sideLegs n j x.id out len =
      (List.range len).map fun i => FLeg.at ⟨x.id, out, i⟩ j 0 := by
    intro out len
    unfold sideLegs
    simp only [cnt_plain n hp, List.range_one, List.map_cons, List.map_nil]
    exact (List.map_eq_flatMap).symm
  simp only [nodeAt, nodeOf, hs, List.map_map, hd, ixAt, List.lookup_nil]
  rfl

theorem nodeOf_congr {r r' : Port → ℕ} {j : ℕ} {x : DNode} (h : ∀ q ∈ x.legs, r q = r' q) :
    nodeOf F n j r x = nodeOf F n j r' x := by
  unfold nodeOf
  congr 1
  · exact List.map_congr_left fun i hi => h _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  · exact List.map_congr_left fun i hi => h _ (List.mem_append_right _ (List.mem_map_of_mem hi))

theorem slot_at (h : Plain F) (R : F.Read n f) {i j : ℕ} (hi : i < F.base.bnd.length)
    (hj : j ∈ cps n (F.base.boxed F.base.bnd[i].node)) :
    ∃ hk : posn F n i j < (F.famExpand n).bnd.length,
      (F.famExpand n).bnd[posn F n i j] = F.leg n f j F.base.bnd[i] 0 := by
  have hm := mem_slots (n := n) h.1 (List.getElem_mem hi) hj
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
  have hx1 : x.1 < F.base.bnd.length := ((mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)).1
  injection e with e1 e2
  have hnd : F.base.bnd.Nodup :=
    (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 (places_nodup h.1)).1).1).2.1
  have e1 : x.1 = i := by
    rw [List.getD_eq_getElem _ _ hx1] at e1
    exact (hnd.getElem_inj_iff).1 e1
  have hlt : posn F n i j < (F.base.SL fun _ => n).length :=
    List.findIdx_lt_length_of_exists ⟨x, hx, decide_eq_true ⟨e1, e2⟩⟩
  have hp := of_decide_eq_true (List.findIdx_getElem (w := hlt))
  have hl : (F.famExpand n).bnd.length = (F.base.SL fun _ => n).length := by
    rw [R.bnd, List.length_map, FamDiagram.slots, List.length_map]
  refine ⟨hl ▸ hlt, ?_⟩
  simp only [R.bnd, FamDiagram.slots, List.getElem_map]
  change F.leg n f _ _ 0 = _
  have h1 : (F.base.SL fun _ => n)[posn F n i j].1 = i := hp.1
  have h2 : (F.base.SL fun _ => n)[posn F n i j].2.headD 0 = j := hp.2
  rw [h1, h2, List.getD_eq_getElem _ _ hi]

theorem mem_wires (h : Plain F) (R : F.Read n f) (w : Port × Port) :
    w ∈ (F.famExpand n).wires ↔
      (∃ v ∈ F.base.wires, ∃ j ∈ cps n (F.base.boxed v.1.node),
        (F.leg n f j v.1 0, F.leg n f j v.2 0) = w) ∨
      ∃ l ∈ F.links, ∃ t < n + 1, (if t = 0 then F.leg n f 0 l.e2 0 else F.leg n f (t - 1) l.l1 0,
        if t = n then F.leg n f 0 l.e1 0 else F.leg n f t l.l2 0) = w := by
  rw [R.wires, wireKeys, h.2.1]
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.map_append, List.mem_append,
    List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map, List.mem_range,
    Function.comp_apply]
  refine or_congr Iff.rfl (exists_congr fun l => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => ?_)
  simp only [FWire.ends]
  split_ifs <;> rfl

theorem card_wires (h : Plain F) (R : F.Read n f) :
    Fintype.card (Wi (wiresOf F false).length F.links.length (wiresOf F true).length n) =
      (F.famExpand n).wires.length := by
  have hw : ∀ l : List (Port × Port), (l.flatMap fun w =>
      (cps n (F.base.boxed w.1.node)).map (FWire.wire w)).length =
      (l.filter fun w => F.base.boxed w.1.node == false).length +
        n * (l.filter fun w => F.base.boxed w.1.node == true).length := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      cases hb : F.base.boxed w.1.node <;> simp [hb, cps] <;> ring
  have hl : ∀ l : List FLink, (l.flatMap fun l => (List.range (n + 1)).map (FWire.link l)).length =
      (n + 1) * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring
  refine (card_Wi _ _ _ _).trans ?_
  rw [R.wires, wireKeys, h.2.1]
  simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.length_map,
    List.length_append, hw, hl, wiresOf]
  ring

theorem dim_leg (h : Plain F) (R : F.Read n f) {q : Port} (hq : q ∈ F.places) {j : ℕ}
    (hj : j ∈ cps n (F.base.boxed q.node)) :
    (F.famExpand n).portDim (F.leg n f j q 0) = F.base.portDim q := by
  rw [R.dim_at h.1 hq hj (by rw [cnt_plain n h.2.1]; exact one_pos), legDim, h.2.2.2.1]
  rfl

theorem mem_wiresOf {s : Bool} {w : Port × Port} :
    w ∈ wiresOf F s ↔ w ∈ F.base.wires ∧ F.base.boxed w.1.node = s := by
  simp [wiresOf]

/-- The entry at `n` copies through the cuts between the copies. -/
theorem entry (h : Plain F) (E : Env) (σ : ℕ → ℕ) (n : ℕ) : (F.famExpand n).eval E σ =
    ((vecs (cd F E)).map fun a => ((vecs (cd F E)).map fun z =>
      outV F E n σ a z * prodL (vecs (cd F E)) (stepV F E n σ) n a z).sum).sum := by
  obtain ⟨f, R⟩ := exists_read h.1 n
  have hF := h.1
  let P : ℕ → Port → Port := fun j q => F.leg n f j q 0
  let a : Fin (wiresOf F false).length → ℕ := fun k => E.dimv (F.base.portDim (wiresOf F false)[k].1)
  let b : Fin F.links.length → ℕ := fun k => E.dimv (F.base.portDim F.links[k].l1)
  let c : Fin (wiresOf F true).length → ℕ := fun k => E.dimv (F.base.portDim (wiresOf F true)[k].1)
  have ea : List.ofFn a = wd F E false :=
    List.ofFn_getElem_eq_map _ fun w : Port × Port => E.dimv (F.base.portDim w.1)
  have eb : List.ofFn b = cd F E :=
    List.ofFn_getElem_eq_map _ fun l : FLink => E.dimv (F.base.portDim l.l1)
  have ec : List.ofFn c = wd F E true :=
    List.ofFn_getElem_eq_map _ fun w : Port × Port => E.dimv (F.base.portDim w.1)
  let e : Wi (wiresOf F false).length F.links.length (wiresOf F true).length n → Port × Port
    | .inl k => (P 0 (wiresOf F false)[k].1, P 0 (wiresOf F false)[k].2)
    | .inr (.inl ⟨t, k⟩) => (if t.val = 0 then P 0 F.links[k].e2 else P (t.val - 1) F.links[k].l1,
        if t.val = n then P 0 F.links[k].e1 else P t F.links[k].l2)
    | .inr (.inr ⟨j, k⟩) => (P j (wiresOf F true)[k].1, P j (wiresOf F true)[k].2)
  have hin : ∀ (s : Bool) k (hk : k < (wiresOf F s).length),
      (wiresOf F s)[k] ∈ F.base.wires ∧ F.base.boxed (wiresOf F s)[k].1.node = s :=
    fun s k hk => mem_wiresOf.1 (List.getElem_mem hk)
  have hc0 : ∀ {x j : ℕ} {s : Bool}, F.base.boxed x = s → j ∈ cps n s →
      j ∈ cps n (F.base.boxed x) := fun hx hj => hx ▸ hj
  have hm : ∀ w, w ∈ (F.famExpand n).wires ↔ ∃ i, e i = w := by
    intro w
    rw [mem_wires h R]
    constructor
    · rintro (⟨v, hv, j, hj, rfl⟩ | ⟨l, hl, t, ht, rfl⟩)
      · cases hs : F.base.boxed v.1.node
        · rw [hs] at hj
          obtain rfl : j = 0 := by simpa [cps] using hj
          obtain ⟨k, hk, e1⟩ := List.mem_iff_getElem.1 (mem_wiresOf.2 ⟨hv, hs⟩)
          exact ⟨.inl ⟨k, hk⟩, by simp only [e, Fin.getElem_fin, e1, P]⟩
        · rw [hs] at hj
          have hj : j < n := by simpa [cps] using hj
          obtain ⟨k, hk, e1⟩ := List.mem_iff_getElem.1 (mem_wiresOf.2 ⟨hv, hs⟩)
          exact ⟨.inr (.inr ⟨⟨j, hj⟩, ⟨k, hk⟩⟩), by simp only [e, Fin.getElem_fin, e1, P]⟩
      · obtain ⟨k, hk, e1⟩ := List.mem_iff_getElem.1 hl
        exact ⟨.inr (.inl ⟨⟨t, ht⟩, ⟨k, hk⟩⟩), by simp only [e, Fin.getElem_fin, e1, P]⟩
    · rintro ⟨k | ⟨t, k⟩ | ⟨j, k⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := hin false k k.2
        exact .inl ⟨_, h1, 0, hc0 h2 (by simp [cps]), rfl⟩
      · exact .inr ⟨_, List.getElem_mem k.2, t, t.2, rfl⟩
      · obtain ⟨h1, h2⟩ := hin true k k.2
        exact .inl ⟨_, h1, j, hc0 h2 (by simp [cps]), rfl⟩
  have hb : ∀ i, E.dimv ((F.famExpand n).portDim (e i).1) = wdim n a b c i := by
    rintro (k | ⟨t, k⟩ | ⟨j, k⟩)
    · obtain ⟨h1, h2⟩ := hin false k k.2
      exact congrArg E.dimv (dim_leg h R (mem_places_wire h1 (by simp)) (hc0 h2 (by simp [cps])))
    · have hl := List.getElem_mem k.2
      obtain ⟨b1, -, -, b4⟩ := hF.2.2.2.1 _ hl
      show E.dimv ((F.famExpand n).portDim (if t.val = 0 then _ else _)) = _
      split_ifs with h0
      · exact congrArg E.dimv ((dim_leg h R (mem_places_link hl (by simp))
          (hc0 b4 (by simp [cps]))).trans (h.2.2.2.2 _ hl))
      · refine congrArg E.dimv (dim_leg h R (mem_places_link hl (by simp)) (hc0 b1 ?_))
        have := t.2
        simp only [cps, ite_true, List.mem_range]
        omega
    · obtain ⟨h1, h2⟩ := hin true k k.2
      exact congrArg E.dimv (dim_leg h R (mem_places_wire h1 (by simp)) (hc0 h2 (by simp [cps])))
  rw [eval_index (R.good hF) E e (card_wires h R) hm (wdim n a b c) hb σ (fun x =>
    ((outN F n (slotV F n σ false 0) (lst fun k => x (.inl k)) (lst fun k => x (.inr (.inl ⟨0, k⟩)))
        (lst fun k => x (.inr (.inl ⟨Fin.last n, k⟩)))).map (val E id)).prod *
      ∏ j : Fin n, ((stepN F n j (slotV F n σ true j) (lst fun k => x (.inr (.inr ⟨j, k⟩)))
          (lst fun k => x (.inr (.inl ⟨j.castSucc, k⟩)))
          (lst fun k => x (.inr (.inl ⟨j.succ, k⟩)))).map (val E id)).prod) ?_,
    sum_wires n a b c (fun u p q => ((outN F n (slotV F n σ false 0) u p q).map (val E id)).prod)
      fun j u p q => ((stepN F n j (slotV F n σ true j) u p q).map (val E id)).prod]
  · have hT : ∀ (p q : (k : Fin F.links.length) → Fin (b k)),
        prodM (fun j (p q : (k : Fin F.links.length) → Fin (b k)) =>
          ∑ z : (k : Fin (wiresOf F true).length) → Fin (c k),
            ((stepN F n j (slotV F n σ true j) (lst z) (lst p) (lst q)).map (val E id)).prod) n p q =
          prodL (vecs (cd F E)) (stepV F E n σ) n (lst p) (lst q) := by
      intro p q
      rw [← eb, ← prodM_lst]
      congr 1
      funext j p q
      rw [stepV, ← ec, ← sum_vecs]
    have hO : ∀ (p q : List ℕ), (∑ x : (k : Fin (wiresOf F false).length) → Fin (a k),
        ((outN F n (slotV F n σ false 0) (lst x) p q).map (val E id)).prod) = outV F E n σ p q := by
      intro p q
      rw [outV, ← ea, ← sum_vecs]
    simp only [hT, hO]
    rw [← eb]
    rw [← sum_vecs b fun p => ((vecs (List.ofFn b)).map fun z =>
      outV F E n σ p z * prodL (vecs (List.ofFn b)) (stepV F E n σ) n p z).sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sum_vecs b fun z => outV F E n σ (lst p) z *
      prodL (vecs (List.ofFn b)) (stepV F E n σ) n (lst p) z]
  · intro x g hw hbd
    have hslot : ∀ (s : Bool) (j : ℕ) i (hi : i < F.base.bnd.length),
        F.base.boxed F.base.bnd[i].node = s → j ∈ cps n s →
        g (P j F.base.bnd[i]) = (slotV F n σ s j).getD i 0 := by
      intro s j i hi hs hj
      obtain ⟨hk, e1⟩ := slot_at h R hi (hs ▸ hj)
      have := hbd _ hk
      rw [e1] at this
      rw [slotV, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi, hs, ite_true]
      exact this
    have hcase : ∀ {y : DNode} (_ : y ∈ F.base.nodes) {q : Port} (_ : q ∈ y.legs),
        q.node = y.id ∧ ((∃ w ∈ F.base.wires, w.1 = q ∨ w.2 = q) ∨ q ∈ F.base.bnd ∨
          ∃ l ∈ F.links, q ∈ [l.l1, l.l2, l.e1, l.e2]) := by
      intro y hy q hq
      constructor
      · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq <;> rfl
      · have := hF.2.2.1.mem_iff.2 (List.mem_flatMap.2 ⟨y, hy, hq⟩)
        rw [places, h.2.1, List.flatMap_nil, List.append_nil] at this
        rcases List.mem_append.1 this with this | this
        · rcases List.mem_append.1 this with this | this
          · obtain ⟨w, hw, hq⟩ := List.mem_flatMap.1 this
            refine .inl ⟨w, hw, ?_⟩
            simpa [eq_comm] using hq
          · exact .inr (.inl this)
        · obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 this
          exact .inr (.inr ⟨l, hl, hq⟩)
    rw [R.nodes, h.2.1]
    simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.map_flatMap, List.map_map]
    refine (prod_split (fun y : DNode => F.base.boxed y.id) n
      (fun j y => val E id ((F.copyOf n f j y).node g)) F.base.nodes).trans ?_
    congr 1
    · rw [outN, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
      obtain ⟨hy, hyb⟩ : y ∈ F.base.nodes ∧ F.base.boxed y.id = false := by
        simpa [nodesOf] using hy
      simp only [Function.comp_apply, node_of h]
      refine congrArg (val E id) (nodeOf_congr fun q hq => ?_)
      obtain ⟨hn, hc⟩ := hcase hy hq
      refine loc_eq (fun i hi hq => ?_) (fun i hi hq => ?_) (fun i hi hq => ?_) (fun i hi hq => ?_) ?_
      · rw [lst_getD _ i hi]
        have := hw (.inl ⟨i, hi⟩)
        rcases hq with rfl | rfl
        · exact this.1
        · exact this.2
      · have hi : i < F.links.length := by simpa using hi
        rw [lst_getD _ i hi]
        simp only [List.getElem_map] at hq
        have := (hw (.inr (.inl ⟨0, ⟨i, hi⟩⟩))).1
        simp only [e, Fin.val_zero, ite_true, Fin.getElem_fin] at this
        rw [← hq]
        exact this
      · have hi : i < F.links.length := by simpa using hi
        rw [lst_getD _ i hi]
        simp only [List.getElem_map] at hq
        have := (hw (.inr (.inl ⟨Fin.last n, ⟨i, hi⟩⟩))).2
        simp only [e, Fin.val_last, ite_true, Fin.getElem_fin] at this
        rw [← hq]
        exact this
      · subst hq
        exact hslot false 0 i hi (by rw [hn, hyb]) (by simp [cps])
      · rcases hc with ⟨w, hw', hq⟩ | hq | ⟨l, hl, hq⟩
        · refine .inl ⟨w, mem_wiresOf.2 ⟨hw', ?_⟩, hq⟩
          rcases hq with rfl | rfl
          · rw [hn, hyb]
          · rw [boxed_wire hF hw', hn, hyb]
        · exact .inr (.inr (.inr hq))
        · obtain ⟨b1, b2, b3, b4⟩ := hF.2.2.2.1 l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hn, hyb] at b1; cases b1
          · rw [hn, hyb] at b2; cases b2
          · exact .inr (.inr (.inl (List.mem_map_of_mem hl)))
          · exact .inr (.inl (List.mem_map_of_mem hl))
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [stepN, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
      obtain ⟨hy, hyb⟩ : y ∈ F.base.nodes ∧ F.base.boxed y.id = true := by
        simpa [nodesOf] using hy
      simp only [Function.comp_apply, node_of h]
      refine congrArg (val E id) (nodeOf_congr fun q hq => ?_)
      obtain ⟨hn, hc⟩ := hcase hy hq
      refine loc_eq (fun i hi hq => ?_) (fun i hi hq => ?_) (fun i hi hq => ?_) (fun i hi hq => ?_) ?_
      · rw [lst_getD _ i hi]
        have := hw (.inr (.inr ⟨j, ⟨i, hi⟩⟩))
        rcases hq with rfl | rfl
        · exact this.1
        · exact this.2
      · have hi : i < F.links.length := by simpa using hi
        rw [lst_getD _ i hi]
        simp only [List.getElem_map] at hq
        have := (hw (.inr (.inl ⟨j.castSucc, ⟨i, hi⟩⟩))).2
        simp only [e, Fin.val_castSucc, j.2.ne, ite_false, Fin.getElem_fin] at this
        rw [← hq]
        exact this
      · have hi : i < F.links.length := by simpa using hi
        rw [lst_getD _ i hi]
        simp only [List.getElem_map] at hq
        have := (hw (.inr (.inl ⟨j.succ, ⟨i, hi⟩⟩))).1
        simp only [e, Fin.val_succ, Nat.succ_ne_zero, ite_false, Fin.getElem_fin,
          Nat.add_sub_cancel] at this
        rw [← hq]
        exact this
      · subst hq
        exact hslot true j i hi (by rw [hn, hyb]) (by simp [cps])
      · rcases hc with ⟨w, hw', hq⟩ | hq | ⟨l, hl, hq⟩
        · refine .inl ⟨w, mem_wiresOf.2 ⟨hw', ?_⟩, hq⟩
          rcases hq with rfl | rfl
          · rw [hn, hyb]
          · rw [boxed_wire hF hw', hn, hyb]
        · exact .inr (.inr (.inr hq))
        · obtain ⟨b1, b2, b3, b4⟩ := hF.2.2.2.1 l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl (List.mem_map_of_mem hl)))
          · exact .inr (.inl (List.mem_map_of_mem hl))
          · rw [hn, hyb] at b3; cases b3
          · rw [hn, hyb] at b4; cases b4

end entry

/-! ## Exact numbers -/

/-- A formal sum: exponents of the phase parameters with a coefficient vector in `ζ`. -/
abbrev El := List (List ℤ × List ℤ)

/-- Its value at `ζ = z` and the parameters' exponentials `xs`. -/
noncomputable def ev (z : ℂ) (xs : List ℂ) (a : El) : ℂ :=
  (a.map fun t => cvz z t.2 * mono xs t.1).sum

/-- A coefficient vector without its zeros at the end. -/
def trm : List ℤ → List ℤ
  | [] => []
  | k :: l => match trm l with
    | [] => if k = 0 then [] else [k]
    | a :: r => k :: a :: r

/-- `x` times a reduced vector, reduced by the monic `phi`. -/
def shft (phi l : List ℤ) : List ℤ :=
  match l with
  | [] => []
  | a :: r =>
    if r.length + 2 < phi.length then 0 :: a :: r
    else trm (kadd (0 :: a :: r) (pscale (-((a :: r).getLastD 0)) phi))

/-- A vector reduced by the monic `phi`. -/
def red (phi : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => trm (kadd [a] (shft phi (red phi l)))

/-- The empty list against an exponent list. -/
def kpos : List ℤ → Ordering
  | [] => .eq
  | b :: bs => if b = 0 then kpos bs else if 0 < b then .lt else .gt

/-- Lexicographic comparison of exponent lists, ends read as zeros. -/
def kcmp : List ℤ → List ℤ → Ordering
  | [], b => kpos b
  | a :: as, [] => if a = 0 then kcmp as [] else if a < 0 then .lt else .gt
  | a :: as, b :: bs => if a = b then kcmp as bs else if a < b then .lt else .gt

/-- `x :: r` and a list merged, `f` the merge with `r`. -/
def mergeAt (x : List ℤ × List ℤ) (r : El) (f : El → El) : El → El
  | [] => x :: r
  | y :: b => match kcmp x.1 y.1 with
    | .eq => match trm (kadd x.2 y.2) with
      | [] => f b
      | v => (x.1, v) :: f b
    | .lt => x :: f (y :: b)
    | .gt => y :: mergeAt x r f b

/-- The sum of two formal sums, both in increasing order of their exponents. -/
def add : El → El → El
  | [] => id
  | x :: r => mergeAt x r (add r)

/-- Their product. -/
def mul (phi : List ℤ) (a b : El) : El :=
  a.foldr (fun s r => add (b.map fun t => (ktrim (kadd s.1 t.1), red phi (pmul s.2 t.2))) r) []

/-- An integer multiple. -/
def scl (c : ℤ) (a : El) : El := a.map fun t => (t.1, pscale c t.2)

/-- The integer `c`. -/
def cst (c : ℤ) : El := if c = 0 then [] else [([], [c])]

/-- The sum of a list. -/
def sumE (l : List El) : El := l.foldr add []

/-- The product of a list. -/
def prodE (phi : List ℤ) (l : List El) : El := l.foldr (mul phi) (cst 1)

/-- Every coefficient vector is zero modulo `phi`. -/
def isZ (phi : List ℤ) (a : El) : Bool := a.all fun t => (red phi t.2).all (· == 0)

section num

variable {z : ℂ} {xs : List ℂ} {phi : List ℤ}

theorem cvz_trm (l : List ℤ) : cvz z (trm l) = cvz z l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    unfold trm
    split
    · next h =>
      rw [h] at ih
      split_ifs with hk
      · simp [cvz, ← ih, hk]
      · simp [cvz, ← ih]
    · next a r h => rw [cvz, ← h, ih, cvz]

theorem cvz_shft (h : cvz z phi = 0) (l : List ℤ) : cvz z (shft phi l) = z * cvz z l := by
  unfold shft
  split
  · simp [cvz]
  · split_ifs
    · rw [cvz]; simp
    · rw [cvz_trm, cvz_kadd, cvz_pscale, h, cvz]; simp

theorem cvz_red (h : cvz z phi = 0) (l : List ℤ) : cvz z (red phi l) = cvz z l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [red, cvz_trm, cvz_kadd, cvz_shft h, ih]; simp [cvz]

theorem ev_nil : ev z xs [] = 0 := rfl

theorem ev_cons (t : List ℤ × List ℤ) (a : El) :
    ev z xs (t :: a) = cvz z t.2 * mono xs t.1 + ev z xs a := by simp [ev]

theorem mono_kpos : ∀ (b : List ℤ) (xs : List ℂ), kpos b = .eq → mono xs b = 1
  | [], xs, _ => mono_nil xs
  | b :: bs, xs, h => by
    unfold kpos at h
    split_ifs at h with hb
    cases xs with
    | nil => simp [mono]
    | cons x xs => simp [mono, hb, mono_kpos bs xs h]

theorem mono_kcmp : ∀ (a b : List ℤ) (xs : List ℂ), kcmp a b = .eq → mono xs a = mono xs b
  | [], b, xs, h => by rw [mono_nil, mono_kpos b xs h]
  | a :: as, [], xs, h => by
    unfold kcmp at h
    split_ifs at h with ha
    cases xs with
    | nil => simp [mono]
    | cons x xs => rw [mono_nil]; simp [mono, ha, mono_kcmp as [] xs h, mono_nil]
  | a :: as, b :: bs, xs, h => by
    unfold kcmp at h
    split_ifs at h with hb
    cases xs with
    | nil => simp [mono]
    | cons x xs => simp [mono, hb, mono_kcmp as bs xs h]

theorem ev_mergeAt (x : List ℤ × List ℤ) (r : El) (f : El → El)
    (hf : ∀ b, ev z xs (f b) = ev z xs r + ev z xs b) (b : El) :
    ev z xs (mergeAt x r f b) = ev z xs (x :: r) + ev z xs b := by
  induction b with
  | nil => simp [mergeAt, ev]
  | cons y b ih =>
    unfold mergeAt
    split
    · next h =>
      have e := cvz_trm (z := z) (kadd x.2 y.2)
      rw [cvz_kadd] at e
      have hm := mono_kcmp _ _ xs h
      split
      · next h0 =>
        rw [h0, cvz] at e
        rw [hf, ev_cons, ev_cons, ← hm]
        linear_combination (mono xs x.1) * e
      · rw [ev_cons, hf, ev_cons, ev_cons, ← hm]
        linear_combination (mono xs x.1) * e
    · rw [ev_cons, hf, ev_cons, ev_cons]; ring
    · rw [ev_cons, ih, ev_cons, ev_cons]; ring

theorem ev_add (a b : El) : ev z xs (add a b) = ev z xs a + ev z xs b := by
  induction a generalizing b with
  | nil => simp [add, ev]
  | cons t r ih => rw [add, ev_mergeAt t r (add r) ih]

theorem ev_mul (h : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) (a b : El) :
    ev z xs (mul phi a b) = ev z xs a * ev z xs b := by
  have inner : ∀ (s : List ℤ × List ℤ) (b : El),
      ev z xs (b.map fun t => (ktrim (kadd s.1 t.1), red phi (pmul s.2 t.2))) =
        cvz z s.2 * mono xs s.1 * ev z xs b := by
    intro s b
    induction b with
    | nil => simp [ev]
    | cons t b ih =>
      rw [List.map_cons, ev_cons, ih, ev_cons, mono_ktrim, mono_kadd xs hx, cvz_red h, cvz_pmul]
      ring
  induction a with
  | nil => simp [mul, ev]
  | cons s a ih =>
    unfold mul at ih ⊢
    rw [List.foldr_cons, ev_add, inner, ih, ev_cons]; ring

theorem ev_scl (c : ℤ) (a : El) : ev z xs (scl c a) = c * ev z xs a := by
  induction a with
  | nil => simp [scl, ev]
  | cons t r ih =>
    unfold scl at ih ⊢
    rw [List.map_cons, ev_cons, ih, ev_cons, cvz_pscale]; ring

theorem ev_cst (c : ℤ) : ev z xs (cst c) = c := by
  unfold cst
  split_ifs with h
  · simp [ev, h]
  · simp [ev, cvz, mono_nil]

theorem ev_sumE (l : List El) : ev z xs (sumE l) = (l.map (ev z xs)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold sumE at ih ⊢; rw [List.foldr_cons, ev_add, ih]; simp

theorem ev_prodE (h : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) (l : List El) :
    ev z xs (prodE phi l) = (l.map (ev z xs)).prod := by
  induction l with
  | nil => simp [prodE, ev_cst]
  | cons a l ih => unfold prodE at ih ⊢; rw [List.foldr_cons, ev_mul h hx, ih]; simp

theorem ev_isZ (h : cvz z phi = 0) {a : El} (ha : isZ phi a = true) : ev z xs a = 0 := by
  induction a with
  | nil => rfl
  | cons t r ih =>
    unfold isZ at ha ih
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [ev_cons, ih ha.2, ← cvz_red h, cvz_zeros z _ ha.1]; simp

end num

/-- `phi` times `q` is `x^M - 1`, and `q` divides the product of the `x^(M / p) - 1`. -/
def phiOK (M : ℕ) (phi q r : List ℤ) (ps : List ℕ) : Bool :=
  let xm := fun n : ℕ => kadd (List.replicate n 0 ++ [1]) [-1]
  decide (0 < M) && decide (trm (pmul phi q) = xm M) && decide (trm (pmul q r) =
    trm (ps.foldr (fun p a => pmul (xm (M / p)) a) [1])) &&
    ps.all fun p => decide (1 < p ∧ p ∣ M)

theorem phi_zero {M : ℕ} {phi q r : List ℤ} {ps : List ℕ} (h : phiOK M phi q r ps = true) :
    0 < M ∧ cvz (om M) phi = 0 := by
  simp only [phiOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hM, h1⟩, h2⟩, h3⟩ := h
  refine ⟨hM, ?_⟩
  have hx : ∀ n, cvz (om M) (kadd (List.replicate n 0 ++ [1]) [-1]) = om M ^ n - 1 := by
    intro n
    rw [cvz_kadd, cvz_append_replicate]
    simp [cvz, sub_eq_add_neg]
  have e1 := congrArg (cvz (om M)) h1
  rw [cvz_trm, cvz_pmul, hx, om_pow_self M hM, sub_self] at e1
  rcases mul_eq_zero.1 e1 with e | e
  · exact e
  · exfalso
    have e2 := congrArg (cvz (om M)) h2
    rw [cvz_trm, cvz_trm, cvz_pmul, e, zero_mul] at e2
    have hp : ∀ l : List ℕ, (∀ p ∈ l, 1 < p ∧ p ∣ M) →
        cvz (om M) (l.foldr (fun p a => pmul (kadd (List.replicate (M / p) 0 ++ [1]) [-1]) a) [1])
          ≠ 0 := by
      intro l hl
      induction l with
      | nil => simp [cvz]
      | cons p l ih =>
        rw [List.foldr_cons, cvz_pmul, hx]
        refine mul_ne_zero ?_ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
        obtain ⟨p1, p2⟩ := hl p List.mem_cons_self
        rw [sub_ne_zero]
        exact (om_prim M hM).pow_ne_one_of_pos_of_lt
          (Nat.div_pos (Nat.le_of_dvd hM p2) (by omega)).ne' (Nat.div_lt_self hM p1)
    exact hp ps h3 e2.symm

/-! ## Node entries as exact numbers -/

/-- Dimensions, and phase vectors as `(e, ks)`: `e / M` turns plus `ks` times the parameters;
`phi` vanishes at `e^{2πi/M}`. -/
structure Cal where
  dims : List ℕ
  tab : List (List (ℕ × List ℤ))
  M : ℕ
  phi : List ℤ

namespace Cal

variable (C : Cal)

/-- Value `v` of the phase vector `i`. -/
def at_ (i v : ℕ) : ℕ × List ℤ := (C.tab.getD i []).getD v (0, [])

/-- The environment at the parameters `gs`. -/
noncomputable def env (gs : List ℝ) : Env where
  dimv i := C.dims.getD i 1
  phase i v := ((C.at_ i v).1 : ℝ) / C.M +
    (List.zipWith (fun (g : ℝ) (k : ℤ) => (k : ℝ) * g) gs (C.at_ i v).2).sum
  labs := []

/-- `ζ^e` times the parameters to `ks`. -/
def pt (e : ℕ) (ks : List ℤ) : El := [(ktrim ks, red C.phi (List.replicate (e % C.M) 0 ++ [1]))]

/-- The entry of a node without its square roots. -/
def cval (n : Node) : El :=
  let d := C.dims.getD n.dim 1
  match n.kind, n.outs, n.ins with
  | .Z, os, is => match os ++ is with
    | [] => sumE ((List.range d).map fun k => C.pt (C.at_ n.ph k).1 (C.at_ n.ph k).2)
    | v :: r => if v < d ∧ ∀ w ∈ r, w = v then C.pt (C.at_ n.ph v).1 (C.at_ n.ph v).2 else []
  | .X, os, is => sumE ((List.range d).map fun k =>
      C.pt ((C.at_ n.ph k).1 + C.M / d * (k * (os.sum + (d - 1) * is.sum))) (C.at_ n.ph k).2)
  | .F, [o], [i] => C.pt (C.M / d * (o * i)) []
  | .W, os, [i] => cst (tWZ d os i)
  | .T, [o], [i] => cst (if o = 0 ∨ o = i then 1 else 0)
  | .Ti, [o], [i] => cst (if o = i then 1 else if o = 0 ∧ 1 ≤ i then -1 else 0)
  | .B, [k], [a, b] => cst (if a < d ∧ b < C.dims.getD n.ph 1 ∧ k = a * C.dims.getD n.ph 1 + b then 1 else 0)
  | .S, [a, b], [k] => cst (if a < d ∧ b < C.dims.getD n.ph 1 ∧ k = a * C.dims.getD n.ph 1 + b then 1 else 0)
  | _, _, _ => []

/-- The number under the square root that divides a template node's entry. -/
def rad (x : DNode) : ℕ :=
  match x.kind with
  | .X => C.dims.getD x.dim 1 ^ (x.outs.length + x.ins.length)
  | .F => C.dims.getD x.dim 1
  | _ => 1

/-- The kinds read, with a dimension that divides `M` where a Fourier entry is read. -/
def okD (x : DNode) : Bool :=
  match x.kind with
  | .Z | .W | .T | .Ti | .B | .S => true
  | .X | .F => decide (0 < C.dims.getD x.dim 1 ∧ C.dims.getD x.dim 1 ∣ C.M)
  | _ => false

end Cal

section cal

variable {C : Cal} {gs : List ℝ}

theorem ev_pt (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (e : ℕ) (ks : List ℤ) :
    ev (om C.M) (gs.map ex) (C.pt e ks) = om C.M ^ e * mono (gs.map ex) ks := by
  rw [Cal.pt, ev_cons, ev_nil, add_zero, cvz_red hphi, cvz_append_replicate, mono_ktrim,
    ← pow_mod_of _ _ _ (om_pow_self _ hM)]
  simp [cvz]

theorem ex_phase (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (i v : ℕ) :
    ex ((C.env gs).phase i v) = ev (om C.M) (gs.map ex) (C.pt (C.at_ i v).1 (C.at_ i v).2) := by
  rw [ev_pt hM hphi]
  exact ex_atoms C.M _ 0 gs _ hM (by simp [Cal.env])

theorem tZ_cons (d : ℕ) (φ : ℕ → ℝ) (v : ℕ) (r : List ℕ) :
    tZ d φ (v :: r) = if v < d ∧ ∀ w ∈ r, w = v then ex (φ v) else 0 := by
  unfold tZ
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem v (mem_range.2 h.1) fun k _ hk => ite_eq_right fun hc =>
      hk (hc v List.mem_cons_self).symm]
    exact ite_eq_left fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · rfl
      · exact h.2 w hw
  · refine Finset.sum_eq_zero fun k hk => ite_eq_right fun hc => h ?_
    obtain rfl := hc v List.mem_cons_self
    exact ⟨mem_range.1 hk, fun w hw => hc w (List.mem_cons_of_mem _ hw)⟩

theorem prod_fou (d k : ℕ) (os : List ℕ) :
    (os.map fun o => fou d o k).prod = om d ^ (k * os.sum) * (rt d)⁻¹ ^ os.length := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons, List.length_cons, fou]
    change om d ^ (o * k) / rt d * _ = _
    rw [div_eq_mul_inv, mul_add, pow_add, pow_succ, Nat.mul_comm o k]; ring

theorem prod_fou' (d k : ℕ) (hd : 0 < d) (is : List ℕ) :
    (is.map fun i => (starRingEnd ℂ) (fou d i k)).prod =
      om d ^ (k * ((d - 1) * is.sum)) * (rt d)⁻¹ ^ is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons, List.length_cons, fou, map_div₀, map_pow,
      conj_om_pow d hd, Complex.conj_ofReal]
    change _ / rt d * _ = _
    rw [div_eq_mul_inv, ← pow_mul, pow_succ,
      show k * ((d - 1) * (i + is.sum)) = (d - 1) * (i * k) + k * ((d - 1) * is.sum) by ring,
      pow_add]
    ring

theorem rt_pow' (a n : ℕ) : rt (a ^ n) = rt a ^ n := by
  induction n with
  | zero => simp [rt_one]
  | succ n ih => rw [rt_prod _ _ _ (pow_succ a n), ih, pow_succ]

theorem om_div {d : ℕ} (hM : 0 < C.M) (hd : d ∣ C.M) (e : ℕ) : om d ^ e = om C.M ^ (C.M / d * e) := by
  rw [om_sub C.M d (C.M / d) hM (Nat.mul_div_cancel' hd).symm, ← pow_mul]

theorem val_cval (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {n : Node} {x : DNode}
    (hk : n.kind = x.kind) (ho : n.outs.length = x.outs.length)
    (hi : n.ins.length = x.ins.length) (hd : n.dim = x.dim) (h : C.okD x = true) :
    val (C.env gs) id n = ev (om C.M) (gs.map ex) (C.cval n) * (rt (C.rad x))⁻¹ := by
  obtain ⟨xi, xk, xd, xp, xo, xs⟩ := x
  obtain ⟨k, os, is, d, ph⟩ := n
  simp only at hk ho hi hd
  subst hk hd
  have hx := ex_phase (gs := gs) hM hphi
  cases k <;> simp only [Cal.okD, decide_eq_true_eq, Bool.false_eq_true] at h
  case Z =>
    simp only [val, Cal.cval, Cal.rad, rt_one, inv_one, mul_one, List.map_id]
    split
    · next e =>
      rw [e, ev_sumE, tZ, fsum_list, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
      simp only [List.not_mem_nil, false_imp_iff, implies_true, ite_true]
      exact hx ph v
    · next v r e =>
      rw [e, tZ_cons]
      by_cases hc : v < C.dims.getD d 1 ∧ ∀ w ∈ r, w = v
      · exact (ite_eq_left hc).trans ((hx ph v).trans (congrArg _ (ite_eq_left hc).symm))
      · exact (ite_eq_right hc).trans (ev_nil.symm.trans (congrArg _ (ite_eq_right hc).symm))
  case X =>
    obtain ⟨h0, h1⟩ := h
    simp only [val, Cal.cval, Cal.rad, List.map_id]
    rw [ev_sumE, tX, fsum_list, List.map_map, ← ho, ← hi, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    change ex _ * (os.map fun o => fou (C.dims.getD d 1) o k).prod *
      (is.map fun i => (starRingEnd ℂ) (fou (C.dims.getD d 1) i k)).prod = _
    rw [prod_fou, prod_fou' _ _ h0, hx, Function.comp_apply, ev_pt hM hphi, ev_pt hM hphi, pow_add,
      ← om_div hM h1, mul_add, pow_add, rt_pow', pow_add, mul_inv, inv_pow, inv_pow]
    ring
  case F =>
    obtain ⟨h0, h1⟩ := h
    rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨i', is⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, zero_mul]
    change fou (C.dims.getD d 1) o i = _
    rw [ev_pt hM hphi, mono_nil, mul_one, ← om_div hM h1, fou, div_eq_mul_inv]
  case T =>
    rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨i', is⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, ev_cst, rt_one, inv_one,
        mul_one]
    simp only [tT]; split_ifs <;> simp
  case Ti =>
    rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨i', is⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, ev_cst, rt_one, inv_one,
        mul_one]
    simp only [tTi]; split_ifs <;> simp
  case W =>
    rcases is with _ | ⟨i, _ | ⟨i', is⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, ev_cst, rt_one, inv_one,
        mul_one]
    exact (tWZ_eq _ _ _).symm
  case B =>
    rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨i', _ | ⟨i2, is⟩⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, ev_cst, rt_one, inv_one,
        mul_one]
    rw [Int.cast_ite, Int.cast_one, Int.cast_zero]; rfl
  case S =>
    rcases os with _ | ⟨o, _ | ⟨o', _ | ⟨o2, os⟩⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨i', is⟩⟩ <;>
      simp only [val, Cal.cval, Cal.rad, List.map_id, ev_nil, ev_cst, rt_one, inv_one,
        mul_one]
    rw [Int.cast_ite, Int.cast_one, Int.cast_zero]; rfl

end cal

/-! ## One copy and the outside as tables of exact numbers -/

/-- The product of the numbers under the square roots of the nodes. -/
def radP (C : Cal) (l : List DNode) : ℕ := (l.map C.rad).prod

/-- The entry of copy `j` without its square roots, the slots of boxed nodes at `s`. -/
def stepC (C : Cal) (F : FamDiagram) (n j : ℕ) (s c c' : List ℕ) : El :=
  sumE ((vecs ((wiresOf F true).map fun w => C.dims.getD (F.base.portDim w.1) 1)).map fun u =>
    prodE C.phi ((stepN F n j s u c c').map C.cval))

/-- The entry of the nodes outside the boxes without its square roots. -/
def outC (C : Cal) (F : FamDiagram) (n : ℕ) (s a z : List ℕ) : El :=
  sumE ((vecs ((wiresOf F false).map fun w => C.dims.getD (F.base.portDim w.1) 1)).map fun u =>
    prodE C.phi ((outN F n s u a z).map C.cval))

/-- The values of a cut. -/
def cuts (C : Cal) (F : FamDiagram) : List (List ℕ) :=
  vecs (F.links.map fun l => C.dims.getD (F.base.portDim l.l1) 1)

/-- Every phase index of `F` has period `q` in the count and `p` in the copy. -/
def Per (F : FamDiagram) (q p : ℕ) : Prop := ∀ e ∈ F.ph, ∀ n c, e.2 n c = e.2 (n % q) (c % p)

/-- The index `t[(n mod q) p + c mod p]`. -/
def perIx (q p : ℕ) (t : List ℕ) : Ix := fun n c => t.getD (n % q * p + c % p) 0

theorem per_of {F : FamDiagram} {q p : ℕ} {P : List (ℕ × List ℕ)}
    (h : F.ph = P.map fun e => (e.1, perIx q p e.2)) : Per F q p := by
  intro e he n c
  rw [h] at he
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  simp [perIx]

section tables

variable {C : Cal} {F : FamDiagram} {gs : List ℝ}

theorem ex_ne' {xs : List ℝ} : ∀ x ∈ xs.map ex, x ≠ 0 := ex_atoms_ne xs

theorem ixAt_per {q p : ℕ} (h : Per F q p) (x n c d : ℕ) :
    ixAt n F.ph x c d = ixAt (n % q) F.ph x (c % p) d := by
  have key : ∀ l : List (ℕ × Ix), (∀ e ∈ l, ∀ n c, e.2 n c = e.2 (n % q) (c % p)) →
      ixAt n l x c d = ixAt (n % q) l x (c % p) d := by
    intro l hl
    induction l with
    | nil => rfl
    | cons e l ih =>
      have ih := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      obtain ⟨y, g⟩ := e
      unfold ixAt at ih ⊢
      rw [List.lookup_cons]
      cases hy : (x == y)
      · exact ih
      · exact hl _ List.mem_cons_self n c
  exact key F.ph h

theorem stepC_per {q p : ℕ} (h : Per F q p) (n j : ℕ) (s c c' : List ℕ) :
    stepC C F n j s c c' = stepC C F (n % q) (j % p) s c c' := by
  unfold stepC stepN nodeOf
  simp only [ixAt_per h _ n j]

theorem outC_per {q p : ℕ} (h : Per F q p) (n : ℕ) (s a z : List ℕ) :
    outC C F n s a z = outC C F (n % q) s a z := by
  unfold outC outN nodeOf
  simp only [ixAt_per h _ n 0, ixAt_per h _ (n % q) 0, Nat.mod_mod]

theorem prod_inv_rt (l : List DNode) (f : DNode → ℂ) :
    (l.map fun x => f x * (rt (C.rad x))⁻¹).prod = (l.map f).prod * (rt (radP C l))⁻¹ := by
  induction l with
  | nil => simp [radP, rt_one]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      show radP C (x :: l) = C.rad x * radP C l by simp [radP], rt_prod _ _ _ rfl, mul_inv]
    ring

theorem nodes_val (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (l : List DNode)
    (hl : ∀ x ∈ l, C.okD x = true) (n j : ℕ) (r : Port → ℕ) :
    ((l.map (nodeOf F n j r)).map (val (C.env gs) id)).prod =
      ev (om C.M) (gs.map ex) (prodE C.phi ((l.map (nodeOf F n j r)).map C.cval)) *
        (rt (radP C l))⁻¹ := by
  rw [ev_prodE hphi ex_ne', List.map_map, List.map_map, List.map_map, ← prod_inv_rt]
  refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
  exact val_cval hM hphi rfl (by simp [nodeOf]) (by simp [nodeOf]) rfl (hl x hx)

theorem stepV_eq (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0)
    (hl : ∀ x ∈ nodesOf F true, C.okD x = true) (n : ℕ) (σ : ℕ → ℕ) (j : ℕ) (c c' : List ℕ) :
    stepV F (C.env gs) n σ j c c' = ev (om C.M) (gs.map ex)
      (stepC C F n j (slotV F n σ true j) c c') * (rt (radP C (nodesOf F true)))⁻¹ := by
  rw [stepV, stepC, ev_sumE, List.map_map, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun u _ => nodes_val hM hphi _ hl n j _)

theorem outV_eq (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0)
    (hl : ∀ x ∈ nodesOf F false, C.okD x = true) (n : ℕ) (σ : ℕ → ℕ) (a z : List ℕ) :
    outV F (C.env gs) n σ a z = ev (om C.M) (gs.map ex)
      (outC C F n (slotV F n σ false 0) a z) * (rt (radP C (nodesOf F false)))⁻¹ := by
  rw [outV, outC, ev_sumE, List.map_map, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun u _ => nodes_val hM hphi _ hl n 0 _)

theorem prodL_smul (Cs : List (List ℕ)) (T T' : ℕ → List ℕ → List ℕ → ℂ) (r : ℂ)
    (h : ∀ j c c', T j c c' = T' j c c' * r) (n : ℕ) (a c : List ℕ) :
    prodL Cs T n a c = prodL Cs T' n a c * r ^ n := by
  induction n generalizing c with
  | zero => simp [prodL]
  | succ n ih =>
    rw [prodL, prodL, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    rw [ih, h, pow_succ]; ring

theorem sum_getD (l : List (List ℕ)) (f : List ℕ → ℂ) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i []) := by
  rw [fsum_list]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < l.length := by simpa using h1
  simp [List.getElem?_eq_getElem this]

end tables

/-! ## Matrices by index -/

/-- A matrix of exact numbers. -/
abbrev Mx := List (List El)

/-- Its entry. -/
def at2 (m : Mx) (i k : ℕ) : El := (m.getD i []).getD k []

/-- The matrix of `g` over the values `Cs`. -/
def tabM (Cs : List (List ℕ)) (g : List ℕ → List ℕ → El) : Mx := Cs.map fun a => Cs.map (g a)

/-- The matrix product. -/
def mulC (phi : List ℤ) (K : ℕ) (m t : Mx) : Mx :=
  (List.range K).map fun i => (List.range K).map fun k =>
    sumE ((List.range K).map fun b => mul phi (at2 m i b) (at2 t b k))

/-- The product with `t` on the right, on matrices below `K`. -/
noncomputable def mulT (K : ℕ) (t : ℕ → ℕ → ℂ) : (ℕ → ℕ → ℂ) →ₗ[ℂ] (ℕ → ℕ → ℂ) where
  toFun m := fun i k => if i < K ∧ k < K then ∑ b ∈ range K, m i b * t b k else 0
  map_add' m m' := by
    funext i k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    split_ifs <;> simp
  map_smul' c m := by
    funext i k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    split_ifs <;> simp

/-- The numbers of a matrix below `K`, `0` elsewhere. -/
noncomputable def emb (z : ℂ) (xs : List ℂ) (K : ℕ) (m : Mx) : ℕ → ℕ → ℂ := fun i k =>
  if i < K ∧ k < K then ev z xs (at2 m i k) else 0

section mats

variable {z : ℂ} {xs : List ℂ} {phi : List ℤ}

theorem at2_tab {Cs : List (List ℕ)} {g : List ℕ → List ℕ → El} {i k : ℕ} (hi : i < Cs.length)
    (hk : k < Cs.length) : at2 (tabM Cs g) i k = g (Cs.getD i []) (Cs.getD k []) := by
  simp [at2, tabM, hi, hk]

theorem at2_range {K : ℕ} {g : ℕ → ℕ → El} {i k : ℕ} (hi : i < K) (hk : k < K) :
    at2 ((List.range K).map fun i => (List.range K).map (g i)) i k = g i k := by
  simp [at2, hi, hk]

theorem emb_mulC (h : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) (K : ℕ) (m t : Mx) :
    emb z xs K (mulC phi K m t) = mulT K (emb z xs K t) (emb z xs K m) := by
  funext i k
  simp only [emb, mulT, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hik
  · rw [mulC, at2_range hik.1 hik.2, ev_sumE, List.map_map, fsum_list]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    have hb := List.mem_range.1 hb
    simp only [Function.comp_apply, ev_mul h hx, hik.1, hik.2, hb, and_self, ite_true]
  · rfl

/-- A row of the certificate: a matrix per side and its pivot, a sum of entries (left or not, row,
column) each times a number; `nxt`, unless empty, gives its image by the next rows. -/
structure Row where
  l : Mx
  r : Mx
  piv : List (El × Bool × ℕ × ℕ) := []
  nxt : List El := []
  deriving DecidableEq

/-- The value of a pivot on a pair of matrices. -/
def pv (phi : List ℤ) (P : Mx × Mx) (p : List (El × Bool × ℕ × ℕ)) : El :=
  sumE (p.map fun t => mul phi t.1 (at2 (if t.2.1 then P.1 else P.2) t.2.2.1 t.2.2.2))

/-- The coefficients `l` over the rows `B`, or, for an empty `l`, the values of the pivots on `P`. -/
def coefs (phi : List ℤ) (B : List Row) (l : List El) (P : Mx × Mx) : List El :=
  if l.isEmpty then B.map fun r => pv phi P r.piv else l

/-- `D P` is the sum of the rows times the coefficients `cs`. -/
def inSp (phi : List ℤ) (D : ℕ) (K K' : ℕ) (B : List Row) (cs : List El) (P : Mx × Mx) : Bool :=
  let ok := fun (m : Mx) (f : Row → Mx) (i k : ℕ) => isZ phi (add (scl (-D) (at2 m i k))
    (sumE (List.zipWith (fun c r => mul phi c (at2 (f r) i k)) cs B)))
  (List.range K).all (fun i => (List.range K).all (ok P.1 Row.l i)) &&
    (List.range K').all (fun i => (List.range K').all (ok P.2 Row.r i))

/-- A pair of matrices as a vector. -/
noncomputable def emP (z : ℂ) (xs : List ℂ) (K K' : ℕ) (P : Mx × Mx) :
    (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ) := (emb z xs K P.1, emb z xs K' P.2)

/-- The span of the rows. -/
noncomputable def spanR (z : ℂ) (xs : List ℂ) (K K' : ℕ) (B : List Row) :
    Submodule ℂ ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) :=
  Submodule.span ℂ {x | ∃ r ∈ B, emP z xs K K' (r.l, r.r) = x}

theorem inSp_mem (h : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) {D K K' : ℕ} (hD : 0 < D)
    {B : List Row} {cs : List El} {P : Mx × Mx} (hB : inSp phi D K K' B cs P = true) :
    emP z xs K K' P ∈ spanR z xs K K' B := by
  simp only [inSp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hB
  obtain ⟨h1, h2⟩ := hB
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have key : ∀ (m : Mx) (f : Row → Mx) i k, isZ phi (add (scl (-D) (at2 m i k))
      (sumE (List.zipWith (fun c r => mul phi c (at2 (f r) i k)) cs B))) =
        true → ev z xs (at2 m i k) =
          ((cs.zip B).map fun t => (D : ℂ)⁻¹ * ev z xs t.1 * ev z xs (at2 (f t.2) i k)).sum := by
    intro m f i k hz
    have e := ev_isZ (xs := xs) h hz
    rw [ev_add, ev_scl, ev_sumE] at e
    have e2 : (List.zipWith (fun c r => mul phi c (at2 (f r) i k)) cs B) =
        (cs.zip B).map fun t => mul phi t.1 (at2 (f t.2) i k) := by
      rw [List.zip, List.map_zipWith]
    rw [e2, List.map_map] at e
    have e3 : ((cs.zip B).map (ev z xs ∘ fun t => mul phi t.1 (at2 (f t.2) i k))).sum =
        ((cs.zip B).map fun t => ev z xs t.1 * ev z xs (at2 (f t.2) i k)).sum :=
      congrArg List.sum (List.map_congr_left fun r _ => ev_mul h hx _ _)
    rw [e3] at e
    simp only [mul_assoc, List.sum_map_mul_left]
    rw [eq_inv_mul_iff_mul_eq₀ hD']
    push_cast at e
    linear_combination -e
  have e : emP z xs K K' P =
      ((cs.zip B).map fun t => ((D : ℂ)⁻¹ * ev z xs t.1) • emP z xs K K' (t.2.l, t.2.r)).sum := by
    have sm : ∀ (l : List (El × Row)) (c : El × Row → ℂ),
        (l.map fun t => c t • emP z xs K K' (t.2.l, t.2.r)).sum =
        (fun i k => (l.map fun t => c t * emb z xs K t.2.l i k).sum,
          fun i k => (l.map fun t => c t * emb z xs K' t.2.r i k).sum) := by
      intro l c
      induction l with
      | nil => rfl
      | cons r l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        refine Prod.ext ?_ ?_ <;> funext i k <;> simp [emP]
    rw [sm]
    refine Prod.ext ?_ ?_ <;> funext i k <;> simp only [emP, emb]
    · split_ifs with hik
      · exact key _ Row.l i k (h1 i hik.1 k hik.2)
      · simp
    · split_ifs with hik
      · exact key _ Row.r i k (h2 i hik.1 k hik.2)
      · simp
  rw [e]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.2, (List.of_mem_zip hr).2, rfl⟩)

/-- `Σ_{i, k} o i k * m i k` below `K`. -/
noncomputable def pair (K : ℕ) (o : ℕ → ℕ → ℂ) : (ℕ → ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun m := ∑ i ∈ range K, ∑ k ∈ range K, o i k * m i k
  map_add' m m' := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `pair` on exact numbers. -/
def pairC (phi : List ℤ) (K : ℕ) (o m : Mx) : El :=
  sumE ((List.range K).map fun i => sumE ((List.range K).map fun k =>
    mul phi (at2 o i k) (at2 m i k)))

theorem ev_pairC (h : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) (K : ℕ) (o m : Mx) :
    ev z xs (pairC phi K o m) = pair K (emb z xs K o) (emb z xs K m) := by
  simp only [pairC, pair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ev_sumE, List.map_map, fsum_list]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [Function.comp_apply, ev_sumE, List.map_map, fsum_list]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.1 hk
  simp only [Function.comp_apply, ev_mul h hx, emb, hi, hk, and_self, ite_true]

end mats

/-! ## Scalars -/

/-- The number `x √r / d`. -/
structure Sc where
  x : El := cst 1
  d : ℕ := 1
  r : ℕ := 1
  deriving DecidableEq

/-- Its value. -/
noncomputable def Sc.val (z : ℂ) (xs : List ℂ) (s : Sc) : ℂ := ev z xs s.x * rt s.r / s.d

/-- The scalar `t[n mod p] * g^(n div p)`, `p` the length of `t`. -/
noncomputable def scal (C : Cal) (gs : List ℝ) (t : List Sc) (g : Sc) (n : ℕ) : ℂ :=
  (t.getD (n % t.length) {}).val (om C.M) (gs.map ex) * g.val (om C.M) (gs.map ex) ^ (n / t.length)

theorem scal_one (C : Cal) (gs : List ℝ) {t : List Sc} {g : Sc} (ht : ∀ s ∈ t, s = {})
    (hg : g = {}) (n : ℕ) : scal C gs t g n = 1 := by
  have h1 : (({} : Sc).val (om C.M) (gs.map ex)) = 1 := by simp [Sc.val, ev_cst, rt_one]
  have h2 : t.getD (n % t.length) {} = {} := by
    rw [List.getD_eq_getElem?_getD]
    cases h : t[n % t.length]? with
    | none => rfl
    | some s => exact ht s (List.mem_of_getElem? h)
  rw [scal, h2, hg, h1]; simp

/-- The square root of `2`, `3` or `5` as a sum of roots of unity. -/
def rootP (C : Cal) (s : ℕ) : El :=
  if s = 2 then add (C.pt (C.M / 8) []) (C.pt (7 * (C.M / 8)) [])
  else if s = 3 then add (C.pt (C.M / 12) []) (C.pt (11 * (C.M / 12)) [])
  else add (cst 1) (add (scl 2 (C.pt (C.M / 5) [])) (scl 2 (C.pt (4 * (C.M / 5)) [])))

/-- The roots that `rootP` gives in `ℚ(ζ_M)`. -/
def okP (C : Cal) (s : ℕ) : Bool :=
  decide (s = 2 ∧ 8 ∣ C.M) || decide (s = 3 ∧ 12 ∣ C.M) || decide (s = 5 ∧ 5 ∣ C.M)

/-- `f = (k, s)` with `(√a / √A) / (√b / √B)` equal to `k √(Π s)` over `b B` up to `B / A`, for the
scalars `a` over `√A` and `b` over `√B`. -/
def okF (C : Cal) (a b : Sc) (A B : ℕ) (f : ℕ × List ℕ) : Bool :=
  decide (0 < a.d ∧ 0 < b.d ∧ 0 < A ∧ 0 < B ∧ 0 < b.r ∧
    a.r * A * (b.r * B) = f.1 * f.1 * f.2.prod) && f.2.all (okP C)

/-- The left scalar without the common factor. -/
def facL (C : Cal) (a b : Sc) (B : ℕ) (f : ℕ × List ℕ) : El :=
  scl ((b.d * B * f.1 : ℕ) : ℤ) (mul C.phi a.x (prodE C.phi (f.2.map (rootP C))))

/-- The right scalar without the common factor. -/
def facR (a b : Sc) (A B : ℕ) : El := scl ((a.d * A * (b.r * B) : ℕ) : ℤ) b.x

section scal

variable {C : Cal} {gs : List ℝ}

theorem ev_rootP (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {s : ℕ} (h : okP C s = true) :
    ev (om C.M) (gs.map ex) (rootP C s) = rt s := by
  simp only [okP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · rw [rootP, ite_eq_left rfl, ev_add, ev_pt hM hphi, ev_pt hM hphi, mono_nil,
      rt_sub2 C.M (C.M / 8) hM (Nat.mul_div_cancel' h).symm]
    ring
  · rw [rootP, ite_eq_right (by decide), ite_eq_left rfl, ev_add, ev_pt hM hphi, ev_pt hM hphi,
      mono_nil, rt_sub3 C.M (C.M / 12) hM (Nat.mul_div_cancel' h).symm]
    ring
  · rw [rootP, ite_eq_right (by decide), ite_eq_right (by decide), ev_add, ev_add, ev_scl, ev_scl,
      ev_cst, ev_pt hM hphi, ev_pt hM hphi, mono_nil,
      rt_sub5 C.M (C.M / 5) hM (Nat.mul_div_cancel' h).symm]
    push_cast; ring

theorem ev_roots (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {s : List ℕ}
    (h : s.all (okP C) = true) :
    ev (om C.M) (gs.map ex) (prodE C.phi (s.map (rootP C))) = rt s.prod := by
  rw [ev_prodE hphi ex_ne', List.map_map]
  induction s with
  | nil => simp [rt_one]
  | cons a s ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.prod_cons, ih h.2, List.prod_cons, rt_prod _ _ _ rfl,
      Function.comp_apply, ev_rootP hM hphi h.1]

theorem fac (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {a b : Sc} {A B : ℕ}
    {f : ℕ × List ℕ} (h : okF C a b A B f = true) :
    ∃ c : ℂ, a.val (om C.M) (gs.map ex) * (rt A)⁻¹ =
        c * ev (om C.M) (gs.map ex) (facL C a b B f) ∧
      b.val (om C.M) (gs.map ex) * (rt B)⁻¹ = c * ev (om C.M) (gs.map ex) (facR a b A B) := by
  simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  have n1 : (a.d : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have n2 : (b.d : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have n3 : (A : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have n4 : (B : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  have n5 : (b.r : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
  have r3 := rt_ne A h3
  have r4 := rt_ne B h4
  have e := congrArg rt h6
  rw [rt_prod _ _ _ rfl, rt_prod (a.r * A) _ _ rfl, rt_prod (b.r * B) _ _ rfl,
    rt_prod (f.1 * f.1 * f.2.prod) _ _ rfl, rt_prod (f.1 * f.1) _ _ rfl, rt_sq] at e
  have q3 := rt_sq A
  have q4 := rt_sq B
  have q5 := rt_sq b.r
  have i3 : (rt A)⁻¹ = rt A / A := by rw [← q3]; field_simp
  have i4 : (rt B)⁻¹ = rt B / B := by rw [← q4]; field_simp
  refine ⟨rt b.r * rt B / (b.r * B * a.d * A * b.d * B), ?_, ?_⟩
  · rw [facL, ev_scl, ev_mul hphi ex_ne', ev_roots hM hphi h7, Sc.val, i3]
    push_cast
    have e2 : rt a.r * rt A * (b.r * B) = f.1 * rt f.2.prod * (rt b.r * rt B) := by
      rw [← q4, ← q5]
      linear_combination (rt b.r * rt B) * e
    field_simp
    linear_combination (ev (om C.M) (gs.map ex) a.x) * e2
  · rw [facR, ev_scl, Sc.val, i4]
    push_cast
    field_simp

end scal

/-! ## The certificate -/

/-- What the check reads: the first count `lo`, the period `q` in the count and `p` in the copy, the
factor `D` of the rows, the scalars per residue and per period with their `okF` data, and the rows per
residue of the count and of the copy; `fst`, unless empty, gives the first pair by its rows. -/
structure Cert where
  lo : ℕ
  q : ℕ
  p : ℕ
  D : ℕ
  sL : List Sc
  gL : Sc
  sR : List Sc
  gR : Sc
  ks : List (ℕ × List ℕ)
  kg : ℕ × List ℕ
  rows : List (List (List Row))
  fst : List El := []

/-- The template's slots: boxed or not, dimension index, boxes. -/
def slotInfo (F : FamDiagram) : List (Bool × ℕ × List ℕ) :=
  (List.range F.base.bnd.length).map fun i =>
    let q := F.base.bnd.getD i Port.dflt
    (F.base.boxed q.node, F.base.portDim q, F.base.legChain q)

/-- The dimensions of the slots of boxed nodes, or of the others, `1` elsewhere. -/
def slotD (C : Cal) (F : FamDiagram) (s : Bool) : List ℕ :=
  (slotInfo F).map fun x => if x.1 = s then C.dims.getD x.2.1 1 else 1

/-- A matrix times a number. -/
def wt (phi : List ℤ) (v : El) (m : Mx) : Mx := m.map (·.map (mul phi v))

namespace Cert

variable (C : Cal) (FL FR : FamDiagram) (c : Cert)

/-- The numbers under the square roots of one copy, and of the outside. -/
def rad (F : FamDiagram) (s : Bool) : ℕ := radP C (nodesOf F s)

/-- The left side's number per period. -/
def vL : El := facL C c.gL c.gR (rad C FR true ^ c.p) c.kg

/-- The right side's number per period. -/
def vR : El := facR c.gL c.gR (rad C FL true ^ c.p) (rad C FR true ^ c.p)

/-- The left side's number at the residue `r`. -/
def uL (r : ℕ) : El := facL C (c.sL.getD r {}) (c.sR.getD r {})
  (rad C FR false * rad C FR true ^ r) (c.ks.getD r (0, []))

/-- The right side's number at the residue `r`. -/
def uR (r : ℕ) : El := facR (c.sL.getD r {}) (c.sR.getD r {})
  (rad C FL false * rad C FL true ^ r) (rad C FR false * rad C FR true ^ r)

/-- One copy as a matrix, its slots at `s`, times `v` at the end of a period. -/
def stepT (F : FamDiagram) (v : El) (run i : ℕ) (s : List ℕ) : Mx :=
  let t := tabM (cuts C F) (stepC C F run i s)
  if i + 1 = c.p then wt C.phi v t else t

/-- The outside as a matrix, its slots at `s`, times `u`. -/
def outT (F : FamDiagram) (u : El) (run : ℕ) (s : List ℕ) : Mx :=
  wt C.phi u (tabM (cuts C F) (outC C F run s))

/-- The identity over the values of a cut. -/
def idT (F : FamDiagram) : Mx := tabM (cuts C F) fun a b => if a = b then cst 1 else []

/-- The rows at the residue `run` of the count and `i` of the copy. -/
def at_ (run i : ℕ) : List Row := (c.rows.getD run []).getD i []

/-- The sizes, kinds, slots and scalars. -/
def shape : Bool :=
  decide (c.lo ≤ 1 ∧ 0 < c.q ∧ 0 < c.p ∧ c.q ∣ c.p ∧ 0 < c.D ∧ c.sL.length = c.p ∧
    c.sR.length = c.p ∧ slotInfo FL = slotInfo FR ∧ FL.base.keySig = FR.base.keySig) &&
  FL.base.nodes.all C.okD && FR.base.nodes.all C.okD &&
  (List.range c.p).all (fun r => okF C (c.sL.getD r {}) (c.sR.getD r {})
    (rad C FL false * rad C FL true ^ r) (rad C FR false * rad C FR true ^ r)
    (c.ks.getD r (0, []))) &&
  okF C c.gL c.gR (rad C FL true ^ c.p) (rad C FR true ^ c.p) c.kg

/-- The span holds the pair at the first count. -/
def base : Bool :=
  let KL := (cuts C FL).length
  let KR := (cuts C FR).length
  let IL := idT C FL
  let IR := idT C FR
  if c.lo = 0 then (List.range c.q).all fun run =>
    inSp C.phi c.D KL KR (c.at_ run 0) (coefs C.phi (c.at_ run 0) c.fst (IL, IR)) (IL, IR)
  else (List.range c.q).all fun run => (vecs (slotD C FL true)).all fun s =>
    let P := (mulC C.phi KL IL (stepT C c FL (vL C FR c) run 0 s),
      mulC C.phi KR IR (stepT C c FR (vR C FL FR c) run 0 s))
    inSp C.phi c.D KL KR (c.at_ run (1 % c.p)) (coefs C.phi (c.at_ run (1 % c.p)) c.fst P) P

/-- Copy `j mod p` at the residue `j / p` maps the span into the next one. -/
def step (j : ℕ) : Bool :=
  let KL := (cuts C FL).length
  let KR := (cuts C FR).length
  let v := vL C FR c
  let w := vR C FL FR c
  let run := j / c.p
  let i := j % c.p
  let B := c.at_ run ((i + 1) % c.p)
  (vecs (slotD C FL true)).all fun s =>
    let tL := stepT C c FL v run i s
    let tR := stepT C c FR w run i s
    (c.at_ run i).all fun r =>
      let P := (mulC C.phi KL r.l tL, mulC C.phi KR r.r tR)
      inSp C.phi c.D KL KR B (coefs C.phi B r.nxt P) P

/-- The outside kills the span at the residue `i`. -/
def stop (i : ℕ) : Bool :=
  let KL := (cuts C FL).length
  let KR := (cuts C FR).length
  (vecs (slotD C FL false)).all fun s =>
    let oL := outT C FL (uL C FR c i) (i % c.q) s
    let oR := outT C FR (uR C FL FR c i) (i % c.q) s
    (c.at_ (i % c.q) i).all fun r =>
      isZ C.phi (add (pairC C.phi KL oL r.l) (scl (-1) (pairC C.phi KR oR r.r)))

end Cert

section slots

variable {C : Cal} {F G : FamDiagram}

theorem mem_vecs' : ∀ (ds l : List ℕ), l.length = ds.length →
    (∀ i < ds.length, l.getD i 0 < ds.getD i 0) → l ∈ vecs ds := by
  intro ds
  induction ds with
  | nil => intro l hl _; simp [vecs, List.length_eq_zero_iff.1 hl]
  | cons d ds ih =>
    intro l hl h
    obtain ⟨v, l, rfl⟩ : ∃ v l', l = v :: l' := by
      cases l with
      | nil => simp at hl
      | cons v l => exact ⟨v, l, rfl⟩
    refine List.mem_flatMap.2 ⟨v, List.mem_range.2 (by simpa using h 0 (by simp)),
      List.mem_map.2 ⟨l, ih l (by simpa using hl) fun i hi => ?_, rfl⟩⟩
    simpa using h (i + 1) (by simpa using hi)

theorem info_len (h : slotInfo F = slotInfo G) : F.base.bnd.length = G.base.bnd.length := by
  simpa [slotInfo] using congrArg List.length h

theorem info_at (h : slotInfo F = slotInfo G) {i : ℕ} (hi : i < F.base.bnd.length) :
    F.base.boxed (F.base.bnd.getD i Port.dflt).node = G.base.boxed (G.base.bnd.getD i Port.dflt).node ∧
      F.base.portDim (F.base.bnd.getD i Port.dflt) = G.base.portDim (G.base.bnd.getD i Port.dflt) ∧
      F.base.legChain (F.base.bnd.getD i Port.dflt) = G.base.legChain (G.base.bnd.getD i Port.dflt) := by
  have e := congrArg (·[i]?) h
  have hi' : i < G.base.bnd.length := info_len h ▸ hi
  simp only [slotInfo, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hi',
    Option.map_some, Option.some_inj, Prod.mk.injEq] at e
  exact e

theorem SL_same (h : slotInfo F = slotInfo G) (hk : F.base.keySig = G.base.keySig) (n : ℕ) :
    (F.base.SL fun _ => n) = G.base.SL fun _ => n := by
  have hD : (F.base.SDom fun _ => n) = G.base.SDom fun _ => n := by
    unfold SDom
    rw [← info_len h]
    exact List.flatMap_congr fun i hi => by rw [(info_at h (List.mem_range.1 hi)).2.2]
  unfold SL
  rw [hD, hk]

theorem slotV_same (h : slotInfo F = slotInfo G) (hk : F.base.keySig = G.base.keySig) (n : ℕ)
    (σ : ℕ → ℕ) (s : Bool) (j : ℕ) : slotV F n σ s j = slotV G n σ s j := by
  unfold slotV posn
  rw [← info_len h, SL_same h hk]
  exact List.map_congr_left fun i hi => by rw [(info_at h (List.mem_range.1 hi)).1]

theorem slot_copy (h : Plain F) {n : ℕ} {x : ℕ × List ℕ} (hx : x ∈ F.base.SL fun _ => n) :
    ∃ hi : x.1 < F.base.bnd.length, x.2.headD 0 ∈ cps n (F.base.boxed F.base.bnd[x.1].node) := by
  obtain ⟨hi, ht⟩ := (mem_SDom _ _ _).1 ((SL_perm _).mem_iff.1 hx)
  refine ⟨hi, ?_⟩
  rw [h.1.2.1.legChain_bnd (List.getElem_mem hi), nodeChain] at ht
  cases hb : F.base.boxed F.base.bnd[x.1].node with
  | true =>
    obtain ⟨b, hb', hm⟩ := List.any_eq_true.1 hb
    rw [h.1.2.1.nodeBoxes hb' (of_decide_eq_true hm)] at ht
    simp only [List.map_cons, List.map_nil, cidx, List.mem_flatMap,
      List.mem_range, List.mem_singleton] at ht
    obtain ⟨j, hj, e⟩ := ht
    rw [e]
    simpa [cps] using hj
  | false =>
    rw [h.1.2.1.nodeBoxes_out fun b hb' hm => by
      have : F.base.boxed F.base.bnd[x.1].node = true :=
        List.any_eq_true.2 ⟨b, hb', decide_eq_true hm⟩
      rw [hb] at this
      simp at this] at ht
    simp only [List.map_nil, cidx, List.mem_singleton] at ht
    simp [ht, cps]

theorem bdims_eq (h : Plain F) (n : ℕ) : (F.famExpand n).bdims =
    (F.base.SL fun _ => n).map fun x => F.base.portDim (F.base.bnd.getD x.1 Port.dflt) := by
  obtain ⟨f, R⟩ := exists_read h.1 n
  rw [bdims, R.bnd, FamDiagram.slots, List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨hi, hj⟩ := slot_copy h hx
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ hi]
  exact dim_leg h R (mem_places_bnd (List.getElem_mem hi)) hj

theorem slotV_mem (h : Plain F) {gs : List ℝ} {n : ℕ} {σ : ℕ → ℕ}
    (hσ : (F.famExpand n).InRange (C.env gs) σ) {s : Bool} {j : ℕ} (hj : j ∈ cps n s) :
    slotV F n σ s j ∈ vecs (slotD C F s) := by
  obtain ⟨f, R⟩ := exists_read h.1 n
  refine mem_vecs' _ _ (by simp [slotV, slotD, slotInfo]) fun i hi => ?_
  have hi : i < F.base.bnd.length := by simpa [slotD, slotInfo] using hi
  have e1 : (slotV F n σ s j).getD i 0 =
      if F.base.boxed F.base.bnd[i].node = s then σ (posn F n i j) else 0 := by
    simp [slotV, hi]
  have e2 : (slotD C F s).getD i 0 =
      if F.base.boxed F.base.bnd[i].node = s then C.dims.getD (F.base.portDim F.base.bnd[i]) 1
      else 1 := by
    simp [slotD, slotInfo, hi]
  rw [e1, e2]
  split_ifs with hs
  · obtain ⟨hk, e3⟩ := slot_at h R hi (hs ▸ hj)
    have := hσ _ hk
    rw [bdims, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, e3,
      dim_leg h R (mem_places_bnd (List.getElem_mem hi)) (hs ▸ hj)] at this
    exact this
  · exact one_pos

end slots

section final

variable {C : Cal} {gs : List ℝ}

theorem mul_nil (phi : List ℤ) (v : El) : mul phi v [] = [] := by
  induction v with
  | nil => rfl
  | cons s v ih => unfold mul at ih ⊢; rw [List.foldr_cons, ih]; rfl

theorem at2_wt (phi : List ℤ) (v : El) (m : Mx) (i k : ℕ) :
    at2 (wt phi v m) i k = mul phi v (at2 m i k) := by
  have h0 := mul_nil phi v
  unfold at2 wt
  by_cases hi : i < m.length
  · have e : (m.map (·.map (mul phi v))).getD i [] = m[i].map (mul phi v) := by
      simp [List.getElem?_eq_getElem hi]
    have e' : m.getD i [] = m[i] := by simp [List.getElem?_eq_getElem hi]
    rw [e, e']
    by_cases hk : k < m[i].length
    · simp [List.getElem?_eq_getElem hk]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hk), h0]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), h0]

/-- The pair of matrices of one side after `m` copies at the count `n`, a factor `v` per period. -/
noncomputable def mats (C : Cal) (gs : List ℝ) (F : FamDiagram) (p : ℕ) (v : El) (n : ℕ)
    (σ : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℂ := fun i k =>
  if i < (cuts C F).length ∧ k < (cuts C F).length then
    ev (om C.M) (gs.map ex) v ^ (m / p) * prodL (cuts C F) (fun j a b => ev (om C.M) (gs.map ex)
      (stepC C F n j (slotV F n σ true j) a b)) m ((cuts C F).getD i []) ((cuts C F).getD k [])
  else 0

theorem mats_zero (F : FamDiagram) (p : ℕ) (v : El) (n : ℕ) (σ : ℕ → ℕ) :
    mats C gs F p v n σ 0 =
      emb (om C.M) (gs.map ex) (cuts C F).length (Cert.idT C F) := by
  funext i k
  simp only [mats, emb, prodL, Nat.zero_div, pow_zero, one_mul]
  split_ifs with h1 h2
  · rw [Cert.idT, at2_tab h1.1 h1.2, ite_eq_left h2, ev_cst]; simp
  · rw [Cert.idT, at2_tab h1.1 h1.2, ite_eq_right h2, ev_nil]
  · rfl

theorem mats_succ (hphi : cvz (om C.M) C.phi = 0) {F : FamDiagram} (c : Cert)
    (hF : Per F c.q c.p) (hp : 0 < c.p) (v : El) (n : ℕ) (σ : ℕ → ℕ) (m : ℕ) :
    mats C gs F c.p v n σ (m + 1) = mulT (cuts C F).length (emb (om C.M) (gs.map ex)
      (cuts C F).length (Cert.stepT C c F v (n % c.q) (m % c.p) (slotV F n σ true m)))
        (mats C gs F c.p v n σ m) := by
  funext i k
  simp only [mats, mulT, LinearMap.coe_mk, AddHom.coe_mk, prodL]
  split_ifs with h
  · rw [sum_getD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    rw [ite_eq_left ⟨h.1, hb⟩, emb, ite_eq_left ⟨hb, h.2⟩, stepC_per hF]
    have hd : (m + 1) / c.p = m / c.p + if m % c.p + 1 = c.p then 1 else 0 := by
      rw [Nat.succ_div]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have hlt := Nat.mod_lt m hp
      constructor
      · intro e
        by_cases h1 : c.p = 1
        · rw [h1, Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < c.p)] at e
          by_contra hne
          rw [Nat.mod_eq_of_lt (by omega)] at e
          omega
      · intro e
        by_cases h1 : c.p = 1
        · rw [h1, Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < c.p), e, Nat.mod_self]
    unfold Cert.stepT
    simp only
    split_ifs with hc
    · rw [at2_wt, at2_tab hb h.2, ev_mul hphi ex_ne', hd, ite_eq_left hc, pow_succ]; ring
    · rw [at2_tab hb h.2, hd, ite_eq_right hc]; ring
  · rfl

/-- One side's entry through its matrix pair. -/
theorem side_eval (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {F : FamDiagram} (h : Plain F)
    (hk : ∀ x ∈ F.base.nodes, C.okD x = true) {q p : ℕ} (hF : Per F q p) (v u : El)
    (n : ℕ) (σ : ℕ → ℕ) :
    ev (om C.M) (gs.map ex) u * ev (om C.M) (gs.map ex) v ^ (n / p) *
        (F.famExpand n).eval (C.env gs) σ =
      pair (cuts C F).length (emb (om C.M) (gs.map ex) (cuts C F).length
        (Cert.outT C F u (n % q) (slotV F n σ false 0))) (mats C gs F p v n σ n) *
          ((rt (Cert.rad C F false))⁻¹ * (rt (Cert.rad C F true))⁻¹ ^ n) := by
  have hk' : ∀ s, ∀ x ∈ nodesOf F s, C.okD x = true := fun s x hx => hk x (List.mem_filter.1 hx).1
  have hc : vecs (cd F (C.env gs)) = cuts C F := rfl
  rw [entry h, hc, sum_getD, Finset.mul_sum]
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [sum_getD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk2 => ?_
  have hk2 := mem_range.1 hk2
  rw [emb, ite_eq_left ⟨hi, hk2⟩, mats, ite_eq_left ⟨hi, hk2⟩, Cert.outT, at2_wt, at2_tab hi hk2,
    ev_mul hphi ex_ne', outV_eq hM hphi (hk' false), outC_per hF,
    prodL_smul _ _ _ _ (stepV_eq hM hphi (hk' true) n σ), Cert.rad, Cert.rad]
  ring

/-- Two families of bounded width are the same tensor at every count from `c.lo` on. -/
theorem bounded_width {FL FR : FamDiagram} (c : Cert) (gs : List ℝ) {f g : List ℤ} {ps : List ℕ}
    (hC : phiOK C.M C.phi f g ps = true) (hL : Plain FL) (hR : Plain FR) (pL : Per FL c.q c.p)
    (pR : Per FR c.q c.p) (h : c.shape C FL FR = true)
    (hb : c.base C FL FR = true) (hs : ∀ j < c.q * c.p, c.step C FL FR j = true)
    (ht : ∀ i < c.p, c.stop C FL FR i = true) (n : ℕ) (hn : c.lo ≤ n) :
    DEqual (C.env gs) (scal C gs c.sL c.gL n) (FL.famExpand n)
      (scal C gs c.sR c.gR n) (FR.famExpand n) := by
  obtain ⟨hM, hphi⟩ := phi_zero hC
  simp only [Cert.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hlo, hq, hp, hqp, hD, lL, lR, hI, hS⟩, kL⟩, kR⟩, hu⟩, hv⟩ := h
  have hx : ∀ x ∈ gs.map ex, x ≠ 0 := ex_ne'
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [bdims_eq hL, bdims_eq hR, SL_same hI hS]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hi, -⟩ := slot_copy hR hx
    exact (info_at hI (info_len hI ▸ hi)).2.1
  set z := om C.M with hz
  set xs := gs.map ex with hxs
  set KL := (cuts C FL).length with hKL
  set KR := (cuts C FR).length with hKR
  set v := Cert.vL C FR c with hvL
  set w := Cert.vR C FL FR c with hwR
  have hrun : n % c.q < c.q := Nat.mod_lt _ hq
  have hlet : ∀ j < n, slotV FL n σ true j ∈ vecs (slotD C FL true) := fun j hj =>
    slotV_mem hL hσ (by simpa [cps] using hj)
  -- the pair of matrices after `m` copies lies in the span
  have hinv : ∀ m, c.lo ≤ m → m ≤ n → (mats C gs FL c.p v n σ m, mats C gs FR c.p w n σ m) ∈
      spanR z xs KL KR (c.at_ (n % c.q) (m % c.p)) := by
    have hstep : ∀ m, (mats C gs FL c.p v n σ (m + 1), mats C gs FR c.p w n σ (m + 1)) =
        ((mulT KL (emb z xs KL (Cert.stepT C c FL v (n % c.q) (m % c.p) (slotV FL n σ true m)))).prodMap
          (mulT KR (emb z xs KR (Cert.stepT C c FR w (n % c.q) (m % c.p) (slotV FL n σ true m)))))
          (mats C gs FL c.p v n σ m, mats C gs FR c.p w n σ m) := by
      intro m
      rw [mats_succ hphi c pL hp, mats_succ hphi c pR hp, slotV_same hI hS]
      rfl
    have h0 : (mats C gs FL c.p v n σ 0, mats C gs FR c.p w n σ 0) =
        emP z xs KL KR (Cert.idT C FL, Cert.idT C FR) := by
      rw [mats_zero, mats_zero]; rfl
    have hb' : c.lo ≤ n → (mats C gs FL c.p v n σ c.lo, mats C gs FR c.p w n σ c.lo) ∈
        spanR z xs KL KR (c.at_ (n % c.q) (c.lo % c.p)) := by
      intro hle
      unfold Cert.base at hb
      by_cases hl : c.lo = 0
      · simp only [hl, ite_true, List.all_eq_true, List.mem_range] at hb
        rw [hl, h0, Nat.zero_mod]
        exact inSp_mem hphi hx hD (hb _ hrun)
      · have hl1 : c.lo = 1 := by omega
        simp only [hl, ite_false, List.all_eq_true, List.mem_range] at hb
        have := inSp_mem hphi hx hD (hb _ hrun _ (hlet 0 (by omega)))
        rw [hl1, hstep 0, h0, Nat.zero_mod]
        unfold emP at this ⊢
        rw [emb_mulC hphi hx, emb_mulC hphi hx] at this
        exact this
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hb'
    | succ m hm ih =>
      intro hle
      rw [hstep m]
      have hin := ih (by omega)
      have hmap : (spanR z xs KL KR (c.at_ (n % c.q) (m % c.p))).map
          ((mulT KL (emb z xs KL (Cert.stepT C c FL v (n % c.q) (m % c.p) (slotV FL n σ true m)))).prodMap
          (mulT KR (emb z xs KR (Cert.stepT C c FR w (n % c.q) (m % c.p) (slotV FL n σ true m))))) ≤
          spanR z xs KL KR (c.at_ (n % c.q) ((m + 1) % c.p)) := by
        rw [spanR, Submodule.map_span_le]
        rintro _ ⟨r, hr, rfl⟩
        have hmp := Nat.mod_lt m hp
        have hs := hs (n % c.q * c.p + m % c.p)
          (by calc _ < n % c.q * c.p + c.p := by omega
                _ = (n % c.q + 1) * c.p := by ring
                _ ≤ _ := Nat.mul_le_mul_right _ hrun)
        unfold Cert.step at hs
        rw [show (n % c.q * c.p + m % c.p) / c.p = n % c.q by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hmp, Nat.zero_add],
          show (n % c.q * c.p + m % c.p) % c.p = m % c.p by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]] at hs
        simp only [List.all_eq_true] at hs
        have := inSp_mem hphi hx hD (hs _ (hlet m (by omega)) r hr)
        rw [Nat.mod_add_mod] at this
        unfold emP at this ⊢
        rw [emb_mulC hphi hx, emb_mulC hphi hx] at this
        exact this
      exact hmap (Submodule.mem_map_of_mem hin)
  -- the outside kills it
  set r := n % c.p with hr
  have hrp : r < c.p := Nat.mod_lt _ hp
  have hrq : r % c.q = n % c.q := Nat.mod_mod_of_dvd n hqp
  have hfix : slotV FL n σ false 0 ∈ vecs (slotD C FL false) := slotV_mem hL hσ (by simp [cps])
  have hkill : pair KL (emb z xs KL (Cert.outT C FL (Cert.uL C FR c r) (n % c.q) (slotV FL n σ false 0)))
        (mats C gs FL c.p v n σ n) =
      pair KR (emb z xs KR (Cert.outT C FR (Cert.uR C FL FR c r) (n % c.q) (slotV FL n σ false 0)))
        (mats C gs FR c.p w n σ n) := by
    let φ := (pair KL (emb z xs KL (Cert.outT C FL (Cert.uL C FR c r) (n % c.q)
      (slotV FL n σ false 0)))).coprod (-pair KR (emb z xs KR (Cert.outT C FR (Cert.uR C FL FR c r)
        (n % c.q) (slotV FL n σ false 0))))
    have hle : spanR z xs KL KR (c.at_ (n % c.q) r) ≤ LinearMap.ker φ := by
      rw [spanR, Submodule.span_le]
      rintro _ ⟨B, hB, rfl⟩
      have ht := ht r hrp
      unfold Cert.stop at ht
      simp only [List.all_eq_true] at ht
      have := ht _ hfix
      rw [hrq] at this
      have := ev_isZ (z := z) (xs := xs) hphi (this B hB)
      rw [ev_add, ev_scl, ev_pairC hphi hx, ev_pairC hphi hx] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [φ, emP, LinearMap.coprod_apply, LinearMap.neg_apply]
      push_cast at this
      linear_combination this
    have := LinearMap.mem_ker.1 (hle (hinv n hn le_rfl))
    simp only [φ, LinearMap.coprod_apply, LinearMap.neg_apply] at this
    linear_combination this
  obtain ⟨a, ha1, ha2⟩ := fac (gs := gs) hM hphi (hu r hrp)
  obtain ⟨b, hb1, hb2⟩ := fac (gs := gs) hM hphi hv
  have eL := side_eval (gs := gs) hM hphi hL kL pL v (Cert.uL C FR c r) n σ
  have eR := side_eval (gs := gs) hM hphi hR kR pR w (Cert.uR C FL FR c r) n σ
  have hsame : slotV FR n σ false 0 = slotV FL n σ false 0 := (slotV_same hI hS n σ false 0).symm
  rw [hsame] at eR
  -- the scalars times the square roots are the two numbers times one factor
  have hn' : n = c.p * (n / c.p) + r := (Nat.div_add_mod n c.p).symm
  have hsc : ∀ (A B : ℕ) (sa ga uu vv : ℂ), 0 < A → 0 < B →
      sa * (rt (B * A ^ r))⁻¹ = a * uu → ga * (rt (A ^ c.p))⁻¹ = b * vv →
      sa * ga ^ (n / c.p) * ((rt B)⁻¹ * (rt A)⁻¹ ^ n) = a * b ^ (n / c.p) * (uu * vv ^ (n / c.p)) := by
    intro A B sa ga uu vv hA hB e1 e2
    rw [rt_prod _ _ _ rfl, rt_pow', mul_inv] at e1
    rw [rt_pow'] at e2
    have e3 : (rt A)⁻¹ ^ n = ((rt A ^ c.p)⁻¹) ^ (n / c.p) * (rt A ^ r)⁻¹ := by
      conv_lhs => rw [hn']
      rw [pow_add, pow_mul, inv_pow (rt A) c.p, inv_pow (rt A) r]
    rw [e3]
    calc _ = (sa * ((rt B)⁻¹ * (rt A ^ r)⁻¹)) * (ga * (rt A ^ c.p)⁻¹) ^ (n / c.p) := by
          rw [mul_pow]; ring
      _ = _ := by rw [e1, e2, mul_pow]; ring
  have hpos : ∀ F : FamDiagram, (∀ x ∈ F.base.nodes, C.okD x = true) → ∀ s, 0 < Cert.rad C F s := by
    intro F hk s
    refine List.prod_pos fun m hm => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have := hk x (List.mem_filter.1 hx).1
    unfold Cal.okD at this
    unfold Cal.rad
    split
    · next e => rw [e] at this; exact Nat.pow_pos (of_decide_eq_true this).1
    · next e => rw [e] at this; exact (of_decide_eq_true this).1
    · exact one_pos
  have sL := hsc _ _ _ _ _ _ (hpos FL kL true) (hpos FL kL false) ha1 hb1
  have sR := hsc _ _ _ _ _ _ (hpos FR kR true) (hpos FR kR false) ha2 hb2
  have nL : (rt (Cert.rad C FL false))⁻¹ * (rt (Cert.rad C FL true))⁻¹ ^ n ≠ 0 :=
    mul_ne_zero (inv_ne_zero (rt_ne _ (hpos FL kL false)))
      (pow_ne_zero _ (inv_ne_zero (rt_ne _ (hpos FL kL true))))
  have nR : (rt (Cert.rad C FR false))⁻¹ * (rt (Cert.rad C FR true))⁻¹ ^ n ≠ 0 :=
    mul_ne_zero (inv_ne_zero (rt_ne _ (hpos FR kR false)))
      (pow_ne_zero _ (inv_ne_zero (rt_ne _ (hpos FR kR true))))
  unfold scal
  rw [lL, lR]
  refine mul_right_cancel₀ nL (mul_right_cancel₀ nR ?_)
  rw [← hr]
  calc _ = ((c.sL.getD r {}).val z xs * c.gL.val z xs ^ (n / c.p) *
        ((rt (Cert.rad C FL false))⁻¹ * (rt (Cert.rad C FL true))⁻¹ ^ n)) *
        (FL.famExpand n).eval (C.env gs) σ *
          ((rt (Cert.rad C FR false))⁻¹ * (rt (Cert.rad C FR true))⁻¹ ^ n) := by ring
    _ = a * b ^ (n / c.p) * (ev z xs (Cert.uL C FR c r) * ev z xs v ^ (n / c.p) *
          (FL.famExpand n).eval (C.env gs) σ) *
          ((rt (Cert.rad C FR false))⁻¹ * (rt (Cert.rad C FR true))⁻¹ ^ n) := by rw [sL]; rw [hvL]; unfold Cert.vL Cert.uL; ring
    _ = a * b ^ (n / c.p) * (ev z xs (Cert.uR C FL FR c r) * ev z xs w ^ (n / c.p) *
          (FR.famExpand n).eval (C.env gs) σ) *
          ((rt (Cert.rad C FL false))⁻¹ * (rt (Cert.rad C FL true))⁻¹ ^ n) := by
        rw [eL, eR, hkill]; ring
    _ = ((c.sR.getD r {}).val z xs * c.gR.val z xs ^ (n / c.p) *
        ((rt (Cert.rad C FR false))⁻¹ * (rt (Cert.rad C FR true))⁻¹ ^ n)) *
        (FR.famExpand n).eval (C.env gs) σ *
          ((rt (Cert.rad C FL false))⁻¹ * (rt (Cert.rad C FL true))⁻¹ ^ n) := by rw [sR]; rw [hwR]; unfold Cert.vR Cert.uR; ring
    _ = _ := by ring

end final

/-! ## Sides of different counts -/

/-- The matrix `m` times those of the copies `c, …, c + k - 1`, their slots 0, the count at the
residue `N` and a copy read mod `P`. -/
def runM (C : Cal) (F : FamDiagram) (P N : ℕ) : ℕ → ℕ → Mx → Mx
  | _, 0, m => m
  | c, k + 1, m => runM C F P N (c + 1) k (mulC C.phi (cuts C F).length m
      (tabM (cuts C F) (stepC C F N (c % P) ((slotInfo F).map fun _ => 0))))

/-- A certificate for `aL n + bL` copies on the left and `aR n + bR` on the right, all closed. -/
structure Cert2 extends Cert where
  aL : ℕ
  bL : ℕ
  aR : ℕ
  bR : ℕ

namespace Cert2

variable (C : Cal) (FL FR : FamDiagram) (c : Cert2)

/-- The left side's number per period. -/
def vL : El := facL C c.gL c.gR (Cert.rad C FR true ^ (c.aR * c.p)) c.kg

/-- The right side's number per period. -/
def vR : El :=
  facR c.gL c.gR (Cert.rad C FL true ^ (c.aL * c.p)) (Cert.rad C FR true ^ (c.aR * c.p))

/-- The number under the square roots at the residue `r`. -/
def radN (F : FamDiagram) (a b r : ℕ) : ℕ := Cert.rad C F false * Cert.rad C F true ^ (b + a * r)

/-- The left side's number at the residue `r`. -/
def uL (r : ℕ) : El :=
  facL C (c.sL.getD r {}) (c.sR.getD r {}) (radN C FR c.aR c.bR r) (c.ks.getD r (0, []))

/-- The right side's number at the residue `r`. -/
def uR (r : ℕ) : El :=
  facR (c.sL.getD r {}) (c.sR.getD r {}) (radN C FL c.aL c.bL r) (radN C FR c.aR c.bR r)

/-- The sizes, kinds, slots and scalars. -/
def shape : Bool :=
  decide (c.lo ≤ 1 ∧ 0 < c.q ∧ 0 < c.p ∧ c.q ∣ c.p ∧ 0 < c.D ∧ c.sL.length = c.p ∧
    c.sR.length = c.p ∧ slotInfo FL = slotInfo FR ∧ FL.base.keySig = FR.base.keySig ∧
    ∀ x ∈ slotInfo FL, x.1 = false ∧ x.2.2 = []) &&
  FL.base.nodes.all C.okD && FR.base.nodes.all C.okD &&
  (List.range c.p).all (fun r => okF C (c.sL.getD r {}) (c.sR.getD r {})
    (radN C FL c.aL c.bL r) (radN C FR c.aR c.bR r) (c.ks.getD r (0, []))) &&
  okF C c.gL c.gR (Cert.rad C FL true ^ (c.aL * c.p)) (Cert.rad C FR true ^ (c.aR * c.p)) c.kg

/-- A side after the block `i` at the residue `run`, `v` at the end of a period. -/
def blk (F : FamDiagram) (a b : ℕ) (v : El) (run i : ℕ) (m : Mx) : Mx :=
  let t := runM C F (a * c.p) ((a * run + b) % (a * c.q)) (b + a * i) a m
  if i + 1 = c.p then wt C.phi v t else t

/-- A side before the first block. -/
def beg (F : FamDiagram) (a b run : ℕ) : Mx :=
  runM C F (a * c.p) ((a * run + b) % (a * c.q)) 0 b (Cert.idT C F)

/-- The span holds the pair at the first count. -/
def base : Bool :=
  (List.range c.q).all fun run =>
    let L := beg C c FL c.aL c.bL run
    let R := beg C c FR c.aR c.bR run
    let P := if c.lo = 0 then (L, R) else
      (blk C c FL c.aL c.bL (vL C FR c) run 0 L, blk C c FR c.aR c.bR (vR C FL FR c) run 0 R)
    let B := c.at_ run (c.lo % c.p)
    inSp C.phi c.D (cuts C FL).length (cuts C FR).length B (coefs C.phi B c.fst P) P

/-- Block `j mod p` at the residue `j / p` maps the span into the next one. -/
def step (j : ℕ) : Bool :=
  let run := j / c.p
  let i := j % c.p
  let B := c.at_ run ((i + 1) % c.p)
  (c.at_ run i).all fun r =>
    let P := (blk C c FL c.aL c.bL (vL C FR c) run i r.l, blk C c FR c.aR c.bR (vR C FL FR c) run i r.r)
    inSp C.phi c.D (cuts C FL).length (cuts C FR).length B (coefs C.phi B r.nxt P) P

/-- The outside kills the span at the residue `i`. -/
def stop (i : ℕ) : Bool :=
  let KL := (cuts C FL).length
  let KR := (cuts C FR).length
  let run := i % c.q
  (vecs (slotD C FL false)).all fun s =>
    let oL := Cert.outT C FL (uL C FR c i) ((c.aL * run + c.bL) % (c.aL * c.q)) s
    let oR := Cert.outT C FR (uR C FL FR c i) ((c.aR * run + c.bR) % (c.aR * c.q)) s
    (c.at_ run i).all fun r =>
      isZ C.phi (add (pairC C.phi KL oL r.l) (scl (-1) (pairC C.phi KR oR r.r)))

end Cert2

section counts

variable {C : Cal} {gs : List ℝ} {F : FamDiagram}

/-- The matrix of the first `m` copies at the count `n`. -/
noncomputable def prods (C : Cal) (gs : List ℝ) (F : FamDiagram) (n : ℕ) (σ : ℕ → ℕ) (m : ℕ) :
    ℕ → ℕ → ℂ := mats C gs F 1 (cst 1) n σ m

/-- `runM` as a linear map. -/
noncomputable def runT (C : Cal) (gs : List ℝ) (F : FamDiagram) (P N : ℕ) :
    ℕ → ℕ → (ℕ → ℕ → ℂ) →ₗ[ℂ] (ℕ → ℕ → ℂ)
  | _, 0 => LinearMap.id
  | c, k + 1 => (runT C gs F P N (c + 1) k).comp (mulT (cuts C F).length (emb (om C.M) (gs.map ex)
      (cuts C F).length (tabM (cuts C F) (stepC C F N (c % P) ((slotInfo F).map fun _ => 0)))))

theorem emb_runM (hphi : cvz (om C.M) C.phi = 0) (P N : ℕ) : ∀ (k c : ℕ) (m : Mx),
    emb (om C.M) (gs.map ex) (cuts C F).length (runM C F P N c k m) =
      runT C gs F P N c k (emb (om C.M) (gs.map ex) (cuts C F).length m)
  | 0, _, _ => rfl
  | k + 1, c, m => by
    rw [runM, emb_runM hphi P N k (c + 1), emb_mulC hphi ex_ne']; rfl

theorem runT_per {a p : ℕ} {N : ℕ} (b m : ℕ) : ∀ k t : ℕ,
    runT C gs F (a * p) N (b + a * m + t) k = runT C gs F (a * p) N (b + a * (m % p) + t) k
  | 0, _ => rfl
  | k + 1, t => by
    have e : (b + a * m + t) % (a * p) = (b + a * (m % p) + t) % (a * p) := by
      conv_lhs => rw [← Nat.div_add_mod m p]
      rw [show b + a * (p * (m / p) + m % p) + t = b + a * (m % p) + t + a * p * (m / p) by ring,
        Nat.add_mul_mod_self_left]
    rw [runT, runT, e, Nat.add_assoc _ t 1, runT_per b m k (t + 1), Nat.add_assoc _ t 1]

theorem closed_slotV (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (n : ℕ) (σ : ℕ → ℕ) (j : ℕ) :
    slotV F n σ true j = (slotInfo F).map fun _ => 0 := by
  unfold slotV slotInfo at *
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have := (hc _ (List.mem_map_of_mem hi)).1
  simp only at this
  rw [this]; rfl

theorem closed_SL (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (n m : ℕ) :
    (F.base.SL fun _ => n) = F.base.SL fun _ => m := by
  have hD : (F.base.SDom fun _ => n) = F.base.SDom fun _ => m := by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    have := (hc _ (List.mem_map_of_mem hi)).2
    simp only at this
    rw [this]; rfl
  unfold SL
  rw [hD]

theorem closed_slotV' (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (n m : ℕ) (σ : ℕ → ℕ)
    (s : Bool) (j : ℕ) : slotV F n σ s j = slotV F m σ s j := by
  unfold slotV posn
  rw [closed_SL hc n m]

theorem prods_run (hphi : cvz (om C.M) C.phi = 0) {Q P : ℕ} (hF : Per F Q P)
    (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (n : ℕ) (σ : ℕ → ℕ) : ∀ k m : ℕ,
    prods C gs F n σ (m + k) = runT C gs F P (n % Q) m k (prods C gs F n σ m)
  | 0, _ => rfl
  | k + 1, m => by
    have h1 : prods C gs F n σ (m + 1) = mulT (cuts C F).length (emb (om C.M) (gs.map ex)
        (cuts C F).length (tabM (cuts C F) (stepC C F (n % Q) (m % P)
          ((slotInfo F).map fun _ => 0)))) (prods C gs F n σ m) := by
      funext i k
      simp only [prods, mats, mulT, LinearMap.coe_mk, AddHom.coe_mk, prodL]
      split_ifs with h
      · rw [sum_getD, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb := mem_range.1 hb
        rw [ite_eq_left ⟨h.1, hb⟩, emb, ite_eq_left ⟨hb, h.2⟩, at2_tab hb h.2, stepC_per hF,
          closed_slotV hc, ev_cst]
        push_cast; ring
      · rfl
    rw [show m + (k + 1) = m + 1 + k by ring, prods_run hphi hF hc n σ k (m + 1), h1]; rfl

theorem emb_wt (hphi : cvz (om C.M) C.phi = 0) (K : ℕ) (v : El) (m : Mx) :
    emb (om C.M) (gs.map ex) K (wt C.phi v m) =
      ev (om C.M) (gs.map ex) v • emb (om C.M) (gs.map ex) K m := by
  funext i k
  simp only [emb, Pi.smul_apply, smul_eq_mul, at2_wt, ev_mul hphi ex_ne']
  split_ifs <;> simp

/-- The pair's part of one side after `m` blocks. -/
noncomputable def part (C : Cal) (gs : List ℝ) (F : FamDiagram) (a b p : ℕ) (v : El) (n : ℕ)
    (σ : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℂ :=
  ev (om C.M) (gs.map ex) v ^ (m / p) • prods C gs F (a * n + b) σ (b + a * m)

/-- One block as a linear map. -/
noncomputable def blkT (C : Cal) (gs : List ℝ) (F : FamDiagram) (a b p q : ℕ) (v : El)
    (run i : ℕ) : (ℕ → ℕ → ℂ) →ₗ[ℂ] (ℕ → ℕ → ℂ) :=
  (if i + 1 = p then ev (om C.M) (gs.map ex) v else 1) •
    runT C gs F (a * p) ((a * run + b) % (a * q)) (b + a * i) a

theorem emb_blk (hphi : cvz (om C.M) C.phi = 0) (c : Cert2) (a b : ℕ) (v : El) (run i : ℕ) (m : Mx) :
    emb (om C.M) (gs.map ex) (cuts C F).length (Cert2.blk C c F a b v run i m) =
      blkT C gs F a b c.p c.q v run i (emb (om C.M) (gs.map ex) (cuts C F).length m) := by
  unfold Cert2.blk blkT
  simp only [LinearMap.smul_apply]
  split_ifs
  · rw [emb_wt hphi, emb_runM hphi]
  · rw [emb_runM hphi, one_smul]

theorem count_mod (a b n q : ℕ) : (a * n + b) % (a * q) = (a * (n % q) + b) % (a * q) := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [show a * (q * (n / q) + n % q) + b = a * (n % q) + b + a * q * (n / q) by ring,
    Nat.add_mul_mod_self_left]

theorem div_succ {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (m + 1) / p = m / p + if m % p + 1 = p then 1 else 0 := by
  rw [Nat.succ_div]
  congr 1
  refine if_congr ?_ rfl rfl
  have hlt := Nat.mod_lt m hp
  have hd := Nat.div_add_mod m p
  constructor
  · rintro ⟨k, hk⟩
    have : p * k = p * (m / p) + (m % p + 1) := by omega
    have h2 : p ∣ m % p + 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (this ▸ Dvd.intro _ rfl)
    exact Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h2)
  · intro h
    exact ⟨m / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

theorem part_succ (hphi : cvz (om C.M) C.phi = 0) {a b p q : ℕ} (hp : 0 < p)
    (hF : Per F (a * q) (a * p)) (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (v : El) (n : ℕ)
    (σ : ℕ → ℕ) (m : ℕ) : part C gs F a b p v n σ (m + 1) =
      blkT C gs F a b p q v (n % q) (m % p) (part C gs F a b p v n σ m) := by
  unfold part blkT
  rw [show b + a * (m + 1) = b + a * m + a by ring, prods_run hphi hF hc, count_mod,
    LinearMap.smul_apply, LinearMap.map_smul, div_succ hp]
  have := runT_per (C := C) (gs := gs) (F := F) (a := a) (p := p)
    (N := (a * (n % q) + b) % (a * q)) b m a 0
  simp only [Nat.add_zero] at this
  rw [this, smul_smul]
  congr 1
  split_ifs
  · rw [pow_succ]; ring
  · rw [Nat.add_zero, one_mul]

theorem part_zero (hphi : cvz (om C.M) C.phi = 0) (c : Cert2) {a b : ℕ}
    (hF : Per F (a * c.q) (a * c.p)) (hc : ∀ x ∈ slotInfo F, x.1 = false ∧ x.2.2 = []) (v : El) (n : ℕ)
    (σ : ℕ → ℕ) : part C gs F a b c.p v n σ 0 =
      emb (om C.M) (gs.map ex) (cuts C F).length (Cert2.beg C c F a b (n % c.q)) := by
  unfold part Cert2.beg
  rw [emb_runM hphi, ← mats_zero F 1 (cst 1) (a * n + b) σ, Nat.zero_div, pow_zero, one_smul,
    Nat.mul_zero, Nat.add_zero, ← count_mod]
  have := prods_run (gs := gs) hphi hF hc (a * n + b) σ b 0
  rw [Nat.zero_add] at this
  exact this

theorem radC_pos (hk : ∀ x ∈ F.base.nodes, C.okD x = true) (s : Bool) : 0 < Cert.rad C F s := by
  refine List.prod_pos fun m hm => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  have := hk x (List.mem_filter.1 hx).1
  unfold Cal.okD at this
  unfold Cal.rad
  split
  · next e => rw [e] at this; exact Nat.pow_pos (of_decide_eq_true this).1
  · next e => rw [e] at this; exact (of_decide_eq_true this).1
  · exact one_pos

/-- One side's entry through its matrix pair. -/
theorem side_count (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (h : Plain F)
    (hk : ∀ x ∈ F.base.nodes, C.okD x = true) {a b p q : ℕ} (hF : Per F (a * q) (a * p)) (v u : El)
    (n : ℕ) (σ : ℕ → ℕ) :
    ev (om C.M) (gs.map ex) u * ev (om C.M) (gs.map ex) v ^ (n / p) *
        (F.famExpand (a * n + b)).eval (C.env gs) σ =
      pair (cuts C F).length (emb (om C.M) (gs.map ex) (cuts C F).length
        (Cert.outT C F u ((a * (n % q) + b) % (a * q)) (slotV F (a * n + b) σ false 0)))
          (part C gs F a b p v n σ n) *
          ((rt (Cert.rad C F false))⁻¹ * (rt (Cert.rad C F true))⁻¹ ^ (a * n + b)) := by
  have e := side_eval (gs := gs) hM hphi h hk hF (cst 1) u (a * n + b) σ
  have e1 : ev (om C.M) (gs.map ex) (cst 1) = 1 := by rw [ev_cst]; simp
  have e2 : mats C gs F (a * p) (cst 1) (a * n + b) σ (a * n + b) =
      prods C gs F (a * n + b) σ (b + a * n) := by
    rw [Nat.add_comm b]
    funext i k
    simp only [prods, mats, e1, one_pow]
  rw [e1, one_pow, mul_one, e2, count_mod] at e
  unfold part
  rw [LinearMap.map_smul, smul_eq_mul]
  linear_combination ev (om C.M) (gs.map ex) v ^ (n / p) * e

/-- The scalar at `n` of `a n + b` copies over its square roots, as the numbers `uu`, `vv` times one
factor. -/
theorem count_scal {A B a b p r n : ℕ} {sa ga uu vv x y : ℂ} (hn : n = p * (n / p) + r)
    (e1 : sa * (rt (B * A ^ (b + a * r)))⁻¹ = x * uu) (e2 : ga * (rt (A ^ (a * p)))⁻¹ = y * vv) :
    sa * ga ^ (n / p) * ((rt B)⁻¹ * (rt A)⁻¹ ^ (a * n + b)) =
      x * y ^ (n / p) * (uu * vv ^ (n / p)) := by
  rw [rt_prod _ _ _ rfl, rt_pow', mul_inv] at e1
  rw [rt_pow'] at e2
  have e3 : (rt A)⁻¹ ^ (a * n + b) = ((rt A ^ (a * p))⁻¹) ^ (n / p) * (rt A ^ (b + a * r))⁻¹ := by
    conv_lhs => rw [hn]
    rw [show a * (p * (n / p) + r) + b = a * p * (n / p) + (b + a * r) by ring, pow_add,
      pow_mul, inv_pow (rt A) (a * p), inv_pow (rt A) (b + a * r)]
  rw [e3]
  calc _ = (sa * ((rt B)⁻¹ * (rt A ^ (b + a * r))⁻¹)) * (ga * (rt A ^ (a * p))⁻¹) ^ (n / p) := by
        rw [mul_pow]; ring
    _ = _ := by rw [e1, e2, mul_pow]; ring

/-- Two families of closed copies, `aL n + bL` on the left and `aR n + bR` on the right, are the
same tensor at every count from `c.lo` on. -/
theorem bounded_counts {FL FR : FamDiagram} (c : Cert2) (gs : List ℝ) {f g : List ℤ} {ps : List ℕ}
    (hC : phiOK C.M C.phi f g ps = true) (hL : Plain FL) (hR : Plain FR)
    (pL : Per FL (c.aL * c.q) (c.aL * c.p)) (pR : Per FR (c.aR * c.q) (c.aR * c.p))
    (h : c.shape C FL FR = true) (hb : c.base C FL FR = true)
    (hs : ∀ j < c.q * c.p, c.step C FL FR j = true) (ht : ∀ i < c.p, c.stop C FL FR i = true)
    (n : ℕ) (hn : c.lo ≤ n) :
    DEqual (C.env gs) (scal C gs c.sL c.gL n) (FL.famExpand (c.aL * n + c.bL))
      (scal C gs c.sR c.gR n) (FR.famExpand (c.aR * n + c.bR)) := by
  obtain ⟨hM, hphi⟩ := phi_zero hC
  simp only [Cert2.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hlo, hq, hp, hqp, hD, lL, lR, hI, hS, cL⟩, kL⟩, kR⟩, hu⟩, hv⟩ := h
  have hx : ∀ x ∈ gs.map ex, x ≠ 0 := ex_ne'
  have cR : ∀ x ∈ slotInfo FR, x.1 = false ∧ x.2.2 = [] := hI ▸ cL
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [bdims_eq hL, bdims_eq hR, closed_SL cL _ (c.aR * n + c.bR), SL_same hI hS]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hi, -⟩ := slot_copy hR hx
    exact (info_at hI (info_len hI ▸ hi)).2.1
  set z := om C.M with hz
  set xs := gs.map ex with hxs
  set KL := (cuts C FL).length with hKL
  set KR := (cuts C FR).length with hKR
  set v := Cert2.vL C FR c with hvL
  set w := Cert2.vR C FL FR c with hwR
  have hrun : n % c.q < c.q := Nat.mod_lt _ hq
  have hstep : ∀ m, (part C gs FL c.aL c.bL c.p v n σ (m + 1), part C gs FR c.aR c.bR c.p w n σ (m + 1)) =
      ((blkT C gs FL c.aL c.bL c.p c.q v (n % c.q) (m % c.p)).prodMap
        (blkT C gs FR c.aR c.bR c.p c.q w (n % c.q) (m % c.p)))
        (part C gs FL c.aL c.bL c.p v n σ m, part C gs FR c.aR c.bR c.p w n σ m) := by
    intro m
    rw [part_succ hphi hp pL cL, part_succ hphi hp pR cR]
    rfl
  have h0 : (part C gs FL c.aL c.bL c.p v n σ 0, part C gs FR c.aR c.bR c.p w n σ 0) =
      emP z xs KL KR (Cert2.beg C c FL c.aL c.bL (n % c.q), Cert2.beg C c FR c.aR c.bR (n % c.q)) := by
    rw [part_zero hphi c pL cL, part_zero hphi c pR cR]; rfl
  have hinv : ∀ m, c.lo ≤ m → (part C gs FL c.aL c.bL c.p v n σ m, part C gs FR c.aR c.bR c.p w n σ m) ∈
      spanR z xs KL KR (c.at_ (n % c.q) (m % c.p)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      unfold Cert2.base at hb
      simp only [List.all_eq_true, List.mem_range] at hb
      have := inSp_mem hphi hx hD (hb _ hrun)
      by_cases hl : c.lo = 0
      · rw [ite_eq_left hl] at this
        rw [hl] at this ⊢
        rw [h0]
        exact this
      · have hl1 : c.lo = 1 := by omega
        rw [ite_eq_right hl] at this
        rw [hl1] at this ⊢
        rw [hstep 0, h0, Nat.zero_mod]
        unfold emP at this ⊢
        rw [emb_blk hphi, emb_blk hphi] at this
        exact this
    | succ m hm ih =>
      rw [hstep m]
      have hmap : (spanR z xs KL KR (c.at_ (n % c.q) (m % c.p))).map
          ((blkT C gs FL c.aL c.bL c.p c.q v (n % c.q) (m % c.p)).prodMap
            (blkT C gs FR c.aR c.bR c.p c.q w (n % c.q) (m % c.p))) ≤
          spanR z xs KL KR (c.at_ (n % c.q) ((m + 1) % c.p)) := by
        rw [spanR, Submodule.map_span_le]
        rintro _ ⟨r, hr, rfl⟩
        have hmp := Nat.mod_lt m hp
        have hs := hs (n % c.q * c.p + m % c.p)
          (by calc _ < n % c.q * c.p + c.p := by omega
                _ = (n % c.q + 1) * c.p := by ring
                _ ≤ _ := Nat.mul_le_mul_right _ hrun)
        unfold Cert2.step at hs
        rw [show (n % c.q * c.p + m % c.p) / c.p = n % c.q by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hmp, Nat.zero_add],
          show (n % c.q * c.p + m % c.p) % c.p = m % c.p by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]] at hs
        simp only [List.all_eq_true] at hs
        have := inSp_mem hphi hx hD (hs r hr)
        rw [Nat.mod_add_mod] at this
        unfold emP at this ⊢
        rw [emb_blk hphi, emb_blk hphi] at this
        exact this
      exact hmap (Submodule.mem_map_of_mem ih)
  set r := n % c.p with hr
  have hrp : r < c.p := Nat.mod_lt _ hp
  have hrq : r % c.q = n % c.q := Nat.mod_mod_of_dvd n hqp
  have hfix : slotV FL (c.aL * n + c.bL) σ false 0 ∈ vecs (slotD C FL false) :=
    slotV_mem hL hσ (by simp [cps])
  have hsame : slotV FR (c.aR * n + c.bR) σ false 0 = slotV FL (c.aL * n + c.bL) σ false 0 := by
    rw [← slotV_same hI hS, closed_slotV' cL]
  set s := slotV FL (c.aL * n + c.bL) σ false 0 with hsdef
  have hkill : pair KL (emb z xs KL (Cert.outT C FL (Cert2.uL C FR c r)
        ((c.aL * (n % c.q) + c.bL) % (c.aL * c.q)) s)) (part C gs FL c.aL c.bL c.p v n σ n) =
      pair KR (emb z xs KR (Cert.outT C FR (Cert2.uR C FL FR c r)
        ((c.aR * (n % c.q) + c.bR) % (c.aR * c.q)) s)) (part C gs FR c.aR c.bR c.p w n σ n) := by
    let φ := (pair KL (emb z xs KL (Cert.outT C FL (Cert2.uL C FR c r)
      ((c.aL * (n % c.q) + c.bL) % (c.aL * c.q)) s))).coprod (-pair KR (emb z xs KR
        (Cert.outT C FR (Cert2.uR C FL FR c r) ((c.aR * (n % c.q) + c.bR) % (c.aR * c.q)) s)))
    have hle : spanR z xs KL KR (c.at_ (n % c.q) r) ≤ LinearMap.ker φ := by
      rw [spanR, Submodule.span_le]
      rintro _ ⟨B, hB, rfl⟩
      have ht := ht r hrp
      unfold Cert2.stop at ht
      simp only [List.all_eq_true] at ht
      have := ht _ hfix
      rw [hrq] at this
      have := ev_isZ (z := z) (xs := xs) hphi (this B hB)
      rw [ev_add, ev_scl, ev_pairC hphi hx, ev_pairC hphi hx] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [φ, emP, LinearMap.coprod_apply, LinearMap.neg_apply]
      push_cast at this
      linear_combination this
    have := LinearMap.mem_ker.1 (hle (hinv n hn))
    simp only [φ, LinearMap.coprod_apply, LinearMap.neg_apply] at this
    linear_combination this
  obtain ⟨a, ha1, ha2⟩ := fac (gs := gs) hM hphi (hu r hrp)
  obtain ⟨b, hb1, hb2⟩ := fac (gs := gs) hM hphi hv
  have eL := side_count (gs := gs) hM hphi hL kL (b := c.bL) (p := c.p) pL v (Cert2.uL C FR c r) n σ
  have eR := side_count (gs := gs) hM hphi hR kR (b := c.bR) (p := c.p) pR w (Cert2.uR C FL FR c r) n σ
  rw [hsame] at eR
  have hn' : n = c.p * (n / c.p) + r := (Nat.div_add_mod n c.p).symm
  have sL := count_scal hn' ha1 hb1
  have sR := count_scal hn' ha2 hb2
  have nz : ∀ F : FamDiagram, (∀ x ∈ F.base.nodes, C.okD x = true) → ∀ k,
      (rt (Cert.rad C F false))⁻¹ * (rt (Cert.rad C F true))⁻¹ ^ k ≠ 0 := fun F hk k =>
    mul_ne_zero (inv_ne_zero (rt_ne _ (radC_pos hk false)))
      (pow_ne_zero _ (inv_ne_zero (rt_ne _ (radC_pos hk true))))
  unfold scal
  rw [lL, lR]
  refine mul_right_cancel₀ (nz FL kL (c.aL * n + c.bL))
    (mul_right_cancel₀ (nz FR kR (c.aR * n + c.bR)) ?_)
  rw [← hr]
  have fin : ∀ {S1 S2 E1 E2 R1 R2 X U1 U2 V1 V2 : ℂ}, S1 * R1 = X * (U1 * V1) → S2 * R2 = X * (U2 * V2) →
      U1 * V1 * E1 * R2 = U2 * V2 * E2 * R1 → S1 * E1 * R1 * R2 = S2 * E2 * R1 * R2 := by
    intro S1 S2 E1 E2 R1 R2 X U1 U2 V1 V2 h1 h2 h3
    linear_combination E1 * R2 * h1 - E2 * R1 * h2 + X * h3
  refine fin sL sR ?_
  change ev z xs (Cert2.uL C FR c r) * ev z xs v ^ (n / c.p) * _ * _ =
    ev z xs (Cert2.uR C FL FR c r) * ev z xs w ^ (n / c.p) * _ * _
  rw [eL, eR, hkill]; ring

theorem per_zero (F : FamDiagram) (q p : ℕ) : Per F (0 * q) (0 * p) := by
  intro e _ n c
  simp

theorem scal_zero (C : Cal) (gs : List ℝ) (t : List Sc) (g : Sc) :
    scal C gs t g 0 = scal C gs [t.getD 0 {}] {} 0 := by simp [scal]

end counts

end BW

end ArchytasZX
