/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdMatrices
import ArchytasZX.DiagramBridge

/-!
# The matrix of a diagram

`Diagram.mat` reads a diagram's entries as a Mathlib matrix, rows the outputs, columns the inputs.
`seq`, `par` and `box` build diagrams from smaller ones; `mat_seq`, `mat_par` and the `mat_box`
lemmas give their matrices. The statements are collected in StdSummary.lean.
-/

namespace ArchytasZX

open Finset

/-! ## Sums over labels as finite sums -/

/-- The assignment `x` on the labels below `n`, `0` elsewhere. -/
def ext0 {n : ℕ} (x : Fin n → ℕ) (l : ℕ) : ℕ := if h : l < n then x ⟨l, h⟩ else 0

theorem sumOver_range_eq (d : ℕ → ℕ) (f : (ℕ → ℕ) → ℂ) (n : ℕ) :
    sumOver d (List.range n) f (fun _ => 0) =
      ∑ x : (j : Fin n) → Fin (d j), f (ext0 fun j => x j) := by
  induction n generalizing f with
  | zero =>
    simp only [List.range_zero, sumOver, Finset.univ_unique, Finset.sum_singleton]
    congr 1
  | succ n ih =>
    rw [List.range_succ, sumOver_append, ih,
      ← (Fin.snocEquiv fun j : Fin (n + 1) => Fin (d j)).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [sumOver]
    rw [← Fin.sum_univ_eq_sum_range (fun j => f (Function.update (ext0 fun j => (x j : ℕ)) n j))]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    funext l
    unfold ext0
    by_cases hl : l = n
    · subst hl
      have : (Fin.snoc x v : (j : Fin (l + 1)) → Fin (d j)) (Fin.last l) = v := Fin.snoc_last _ _
      simp only [Function.update_self, Nat.lt_succ_self, dite_eq_left]
      exact (congrArg Fin.val this).symm
    · rw [Function.update_of_ne hl]
      by_cases h : l < n
      · have : (Fin.snoc x v : (j : Fin (n + 1)) → Fin (d j)) (Fin.castSucc ⟨l, h⟩) = x ⟨l, h⟩ :=
          Fin.snoc_castSucc _ _ _
        rw [dite_eq_left h, dite_eq_left (by omega)]
        exact (congrArg Fin.val this).symm
      · rw [dite_eq_right h, dite_eq_right (by omega)]

theorem sumOver_range_eq' {n : ℕ} (d : ℕ → ℕ) (b : Fin n → ℕ) (hb : ∀ j : Fin n, d j = b j)
    (f : (ℕ → ℕ) → ℂ) : sumOver d (List.range n) f (fun _ => 0) =
      ∑ x : (j : Fin n) → Fin (b j), f (ext0 fun j => x j) := by
  obtain rfl : b = fun j : Fin n => d j := funext fun j => (hb j).symm
  exact sumOver_range_eq d f n

/-- `x` below `a`, `y` shifted by `a` from there. -/
def glue (a : ℕ) (x y : ℕ → ℕ) (l : ℕ) : ℕ := if l < a then x l else y (l - a)

/-- `f` reads only the labels below `n`. -/
def Below (n : ℕ) (f : (ℕ → ℕ) → ℂ) : Prop := ∀ τ τ', (∀ l < n, τ l = τ' l) → f τ = f τ'

theorem sumOver_range_add (d : ℕ → ℕ) (a b : ℕ) (f : (ℕ → ℕ) → ℂ) (hf : Below (a + b) f) :
    sumOver d (List.range (a + b)) f (fun _ => 0) =
      sumOver d (List.range a) (fun x => sumOver (fun j => d (a + j)) (List.range b)
        (fun y => f (glue a x y)) (fun _ => 0)) (fun _ => 0) := by
  rw [List.range_add, sumOver_append]
  refine sumOver_congr _ _ _ _ _ fun x hx _ => ?_
  refine sumOver_shift d (fun j => d (a + j)) a b f (fun y => f (glue a x y)) x
    (fun u v huv hu => hf _ _ fun l hl => ?_) (List.range b) (fun _ _ => rfl) x (fun _ => 0)
    (fun j hj hn => absurd (List.mem_range.2 hj) hn) (fun _ _ => rfl)
  unfold glue
  split_ifs with h
  · exact hu l h
  · rw [← huv (l - a) (by omega)]; congr 1; omega

theorem sumOver_congr_dim (d d' : ℕ → ℕ) (ls : List ℕ) (h : ∀ l ∈ ls, d l = d' l)
    (f : (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ) : sumOver d ls f σ = sumOver d' ls f σ := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih =>
    simp only [sumOver]
    rw [h l List.mem_cons_self]
    exact Finset.sum_congr rfl fun j _ => ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-- The assignment `x` on the labels `ls`, `σ` elsewhere. -/
def onLabels (ls : List ℕ) (σ : ℕ → ℕ) (x : Fin ls.length → ℕ) (l : ℕ) : ℕ :=
  if h : ls.idxOf l < ls.length then x ⟨ls.idxOf l, h⟩ else σ l

theorem sumOver_labels (d : ℕ → ℕ) (f : (ℕ → ℕ) → ℂ) (ls : List ℕ) (hnd : ls.Nodup)
    (σ : ℕ → ℕ) : sumOver d ls f σ =
      ∑ x : (k : Fin ls.length) → Fin (d ls[k]), f (onLabels ls σ fun k => x k) := by
  induction ls generalizing σ with
  | nil =>
    simp only [sumOver, List.length_nil, Finset.univ_unique, Finset.sum_singleton]
    congr 1
  | cons a ls ih =>
    obtain ⟨ha, hls⟩ := List.nodup_cons.1 hnd
    refine Eq.trans ?_ ((Fin.consEquiv fun k : Fin (ls.length + 1) =>
      Fin (d (a :: ls)[k])).sum_comp fun x => f (onLabels (a :: ls) σ fun k => x k))
    rw [Fintype.sum_prod_type]
    simp only [sumOver]
    rw [← Fin.sum_univ_eq_sum_range (fun j => sumOver d ls f (Function.update σ a j))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih hls]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    funext l
    set z := (Fin.consEquiv fun k : Fin (ls.length + 1) => Fin (d (a :: ls)[k])) (v, x) with hz
    have key : ∀ k k' : Fin (ls.length + 1), k = k' → (z k).val = (z k').val := by
      rintro k _ rfl; rfl
    unfold onLabels
    by_cases hl : l = a
    · subst hl
      have h1 : ¬ ls.idxOf l < ls.length := fun h => ha (List.idxOf_lt_length_iff.1 h)
      rw [dite_eq_right h1, Function.update_self, dite_eq_left (by simp)]
      exact (key _ 0 (by ext; simp)).symm
    · have he : (a :: ls).idxOf l = ls.idxOf l + 1 := List.idxOf_cons_ne _ (Ne.symm hl)
      by_cases h : ls.idxOf l < ls.length
      · rw [dite_eq_left h, dite_eq_left (by rw [he]; simpa using h)]
        exact (key _ (Fin.succ ⟨ls.idxOf l, h⟩) (by ext; simp [he])).symm
      · rw [dite_eq_right h, dite_eq_right (by rw [he]; simpa using h), Function.update_of_ne hl]

/-! ## Values at a port -/

/-- Every node id once, and every leg exactly one wire end or boundary port. -/
def Diagram.Good (D : Diagram) : Prop :=
  (D.nodes.map (·.id)).Nodup ∧ (DBridge.ends D).Perm D.legs

instance (D : Diagram) : Decidable D.Good := inferInstanceAs (Decidable (_ ∧ _))

namespace Diagram

variable {D : Diagram}

theorem Good.nodup (h : D.Good) : (DBridge.ends D).Nodup :=
  h.2.nodup_iff.2 (DBridge.legs_nodup D h.1)

theorem value_bnd_at (h : (DBridge.ends D).Nodup) (σ τ : ℕ → ℕ) {i : ℕ} {p : Port}
    (hp : D.bnd[i]? = some p) : D.value σ τ p = σ i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  unfold value
  rw [DBridge.locate_bnd D h i hi]

theorem value_wire_at (h : (DBridge.ends D).Nodup) (σ τ : ℕ → ℕ) {j : ℕ} {w : Port × Port}
    {p : Port} (hw : D.wires[j]? = some w) (hp : w.1 = p ∨ w.2 = p) : D.value σ τ p = τ j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hw
  unfold value
  rw [DBridge.locate_wire D h j hj p hp]

/-- The values at a diagram's ports read `σ` on the slots and `τ` on the wires. -/
theorem value_congr (σ σ' τ τ' : ℕ → ℕ) (hσ : ∀ i < D.bnd.length, σ i = σ' i)
    (hτ : ∀ j < D.wires.length, τ j = τ' j) (p : Port) : D.value σ τ p = D.value σ' τ' p := by
  unfold value locate
  split
  · next i h =>
    refine hσ i ?_
    split at h
    · next i' h' =>
      cases h
      exact (List.idxOf?_eq_some_iff.1 h').1
    · simp at h
  · next j h =>
    refine hτ j ?_
    split at h
    · cases h
    · obtain ⟨j', h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact (List.findIdx?_eq_some_iff_getElem.1 h').1
  · rfl

/-- The product of the node entries at slot values `σ` and wire values `τ`. -/
noncomputable def prodAt (D : Diagram) (E : Env) (σ τ : ℕ → ℕ) : ℂ :=
  (D.nodes.map fun n => val E id (n.node (D.value σ τ))).prod

theorem prodAt_congr (E : Env) (σ σ' τ τ' : ℕ → ℕ) (hσ : ∀ i < D.bnd.length, σ i = σ' i)
    (hτ : ∀ j < D.wires.length, τ j = τ' j) : D.prodAt E σ τ = D.prodAt E σ' τ' := by
  unfold prodAt
  rw [show D.value σ τ = D.value σ' τ' from funext (value_congr σ σ' τ τ' hσ hτ)]

theorem eval_congr (E : Env) (σ σ' : ℕ → ℕ) (hσ : ∀ i < D.bnd.length, σ i = σ' i) :
    D.eval E σ = D.eval E σ' :=
  sumOver_congr _ _ _ _ _ fun τ _ _ => prodAt_congr E σ σ' τ τ hσ fun _ _ => rfl

theorem eval_eq_sum (D : Diagram) (E : Env) (σ : ℕ → ℕ) : D.eval E σ =
    ∑ x : (j : Fin D.wires.length) → Fin (E.dimv (D.wireDim j)),
      ∏ n : Fin D.nodes.length, val E id (D.nodes[n].node (D.value σ (ext0 fun j => x j))) := by
  refine (sumOver_range_eq _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

/-! ## The matrix -/

/-- The slot values: outputs `o`, then inputs `i`. -/
def slots {n m : ℕ} (o : Fin n → ℕ) (i : Fin m → ℕ) : ℕ → ℕ := glue n (ext0 o) (ext0 i)

/-- The matrix of `D`: row `o` the output values, column `i` the input values. -/
noncomputable def mat (E : Env) (D : Diagram) {n m : ℕ} (a : Fin n → ℕ) (b : Fin m → ℕ) :
    Matrix ((l : Fin n) → Fin (a l)) ((l : Fin m) → Fin (b l)) ℂ :=
  Matrix.of fun o i => D.eval E (slots (fun l => o l) (fun l => i l))

/-- `D` has outputs of dimensions `a` and inputs of dimensions `b`. -/
def HasShape (E : Env) (D : Diagram) {n m : ℕ} (a : Fin n → ℕ) (b : Fin m → ℕ) : Prop :=
  D.outs.map (fun p => E.dimv (D.portDim p)) = List.ofFn a ∧
    D.ins.map (fun p => E.dimv (D.portDim p)) = List.ofFn b

variable {E : Env} {n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}

theorem HasShape.lens (h : D.HasShape E a b) : D.outs.length = n ∧ D.ins.length = m :=
  ⟨by simpa using congrArg List.length h.1, by simpa using congrArg List.length h.2⟩

theorem HasShape.out (h : D.HasShape E a b) (k : Fin n) {p : Port} (hp : D.outs[k.val]? = some p) :
    E.dimv (D.portDim p) = a k := by
  have := congrArg (·[k.val]?) h.1
  simpa [hp] using this

theorem HasShape.inp (h : D.HasShape E a b) (k : Fin m) {p : Port} (hp : D.ins[k.val]? = some p) :
    E.dimv (D.portDim p) = b k := by
  have := congrArg (·[k.val]?) h.2
  simpa [hp] using this

theorem slots_out {o : Fin n → ℕ} {i : Fin m → ℕ} {l : ℕ} (h : l < n) :
    slots o i l = o ⟨l, h⟩ := by simp [slots, glue, ext0, h]

theorem slots_in {o : Fin n → ℕ} {i : Fin m → ℕ} {l : ℕ} (h : l < m) :
    slots o i (n + l) = i ⟨l, h⟩ := by simp [slots, glue, ext0, h]

/-- The dimension of a slot. -/
theorem HasShape.slot (h : D.HasShape E a b) (i : ℕ) (hi : i < D.bnd.length) :
    E.dimv (D.bdims.getD i 0) = slots a b i := by
  obtain ⟨ho, hin⟩ := h.lens
  have hi' : i < n + m := by simpa [bnd, ho, hin] using hi
  have hg : D.bdims.getD i 0 = D.portDim D.bnd[i] := by
    simp [bdims, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hg]
  by_cases hn : i < n
  · rw [slots_out hn]
    refine h.out ⟨i, hn⟩ ?_
    simp only [bnd]
    rw [List.getElem_append_left (by omega)]
    exact List.getElem?_eq_getElem _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    have hj : j < m := by omega
    rw [slots_in hj]
    refine h.inp ⟨j, hj⟩ ?_
    simp only [bnd]
    rw [List.getElem_append_right (by omega)]
    simp only [ho, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem _

theorem DEqual_iff_mat {D₁ D₂ : Diagram} {s₁ s₂ : ℂ} (h₁ : D₁.HasShape E a b)
    (h₂ : D₂.HasShape E a b) (hb : D₁.bdims = D₂.bdims) :
    DEqual E s₁ D₁ s₂ D₂ ↔ s₁ • mat E D₁ a b = s₂ • mat E D₂ a b := by
  obtain ⟨ho, hi⟩ := h₁.lens
  obtain ⟨ho', hi'⟩ := h₂.lens
  have hl : D₁.bnd.length = n + m := by simp [bnd, ho, hi]
  have hl' : D₂.bnd.length = n + m := by simp [bnd, ho', hi']
  constructor
  · rintro ⟨-, h⟩
    ext o i
    refine h _ fun l hlt => ?_
    rw [h₁.slot l hlt]
    by_cases hn : l < n
    · rw [slots_out hn, slots_out hn]; exact (o ⟨l, hn⟩).2
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      have hj : j < m := by omega
      rw [slots_in hj, slots_in hj]; exact (i ⟨j, hj⟩).2
  · intro h
    refine ⟨hb, fun σ hσ => ?_⟩
    have hr : ∀ l (hlt : l < n + m), σ l < slots a b l := fun l hlt => by
      rw [← h₁.slot l (by omega)]; exact hσ l (by omega)
    let o : (l : Fin n) → Fin (a l) := fun l =>
      ⟨σ l, by have := hr l (by omega); rwa [slots_out l.2] at this⟩
    let i : (l : Fin m) → Fin (b l) := fun l =>
      ⟨σ (n + l), by have := hr (n + l) (by omega); rwa [slots_in l.2] at this⟩
    have hs : ∀ l < n + m,
        σ l = slots (fun l => (o l : ℕ)) (fun l => (i l : ℕ)) l := fun l hlt => by
      by_cases hn : l < n
      · rw [slots_out hn]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
        rw [slots_in (by omega)]
    have := congrFun (congrFun h o) i
    rw [D₁.eval_congr E σ _ fun l hlt => hs l (by omega),
      D₂.eval_congr E σ _ fun l hlt => hs l (by omega)]
    exact this

end Diagram

end ArchytasZX
