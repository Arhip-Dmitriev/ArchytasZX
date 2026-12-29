/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamInc
import ArchytasZX.TreeDiagram

/-!
# The tree theorem from two equalities of diagrams without boxes

`Diagram.Re`: a diagram whose dimension and phase indices are read through functions; `eval_re`: it has
the entries of the first one. `joinE`: the phase and weight vectors of two environments in one, with
every dimension its own index. `wCell`: a weight on one wire and a W node; `xState`: an X spider with one
output. `tree_pieces`: when the cell is a `wCell` and the states are equal, the tree of depth `n` is one
W node with `b ^ n` outputs, with the scalars of both sides.
-/

namespace ArchytasZX

open Finset

/-- A generator whose tensor reads one dimension and one vector. -/
def Kind.oneDim : Kind → Bool
  | .Z | .X | .F | .T | .Ti | .W | .I | .ZW | .XW => true
  | _ => false

instance (k : Kind) (a b : ℕ) : Decidable (k.fits a b) := by
  unfold Kind.fits; split <;> infer_instance

instance (D : Diagram) : Decidable D.Fit :=
  decidable_of_iff (D.nodes.map DNode.id = List.range D.nodes.length ∧ D.endsL.Nodup ∧
    (∀ x ∈ D.nodes, (∀ k < x.outs.length, (⟨x.id, true, k⟩ : Port) ∈ D.endsL) ∧
      ∀ k < x.ins.length, (⟨x.id, false, k⟩ : Port) ∈ D.endsL) ∧
    (∀ p ∈ D.endsL, ∃ x ∈ D.nodes, x.id = p.node ∧
      p.pos < (if p.out then x.outs else x.ins).length) ∧
    (∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2) ∧
    ∀ x ∈ D.nodes, x.kind.fits x.outs.length x.ins.length)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (K R : Diagram) (b δ : ℕ) : Decidable (TreeFit K R b δ) :=
  decidable_of_iff (K.Fit ∧ R.Fit ∧ 0 < b ∧ K.outs.length = b ∧ K.ins.length = 1 ∧
    R.outs.length = 1 ∧ R.ins = [] ∧ (∀ p ∈ K.bnd, K.portDim p = δ) ∧
    ∀ p ∈ R.bnd, R.portDim p = δ)
    ⟨fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, j⟩,
      fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, j⟩⟩

namespace Diagram

/-- `D'` is `D` with the dimension indices read through `f` and the vector indices through `g`. -/
def Re (D D' : Diagram) (f g : ℕ → ℕ) : Prop :=
  D'.nodes = D.nodes.map (fun x => ⟨x.id, x.kind, f x.dim, g x.ph, x.outs.map f, x.ins.map f⟩) ∧
  D'.wires = D.wires ∧ D'.outs = D.outs ∧ D'.ins = D.ins ∧ D.nodes.all (·.kind.oneDim) = true ∧
  ∀ j < D.wires.length, D'.wireDim j = f (D.wireDim j)

instance (D D' : Diagram) (f g : ℕ → ℕ) : Decidable (D.Re D' f g) := by
  unfold Re; infer_instance

theorem sumOver_same {D D' : ℕ → ℕ} {f g : (ℕ → ℕ) → ℂ} (hf : ∀ τ, f τ = g τ) :
    ∀ (ls : List ℕ) (σ : ℕ → ℕ), (∀ x ∈ ls, D x = D' x) → sumOver D ls f σ = sumOver D' ls g σ
  | [], σ, _ => hf σ
  | l :: ls, σ, h => by
    simp only [sumOver, h l (by simp)]
    exact Finset.sum_congr rfl fun j _ =>
      sumOver_same hf ls _ fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem val_re {k : Kind} (hk : k.oneDim = true) {E E' : Env} {f g : ℕ → ℕ}
    (hd : ∀ k, E'.dimv (f k) = E.dimv k) (hp : ∀ k, E'.phase (g k) = E.phase k)
    (hc : ∀ k, E'.coef (g k) = E.coef k) (os is : List ℕ) (δ p : ℕ) :
    val E' id ⟨k, os, is, f δ, g p⟩ = val E id ⟨k, os, is, δ, p⟩ := by
  rcases os with _ | ⟨a, _ | ⟨a', os⟩⟩ <;> rcases is with _ | ⟨b, _ | ⟨b', is⟩⟩ <;> cases k <;>
    first | (simp [Kind.oneDim] at hk; done) | simp [val, hd, hp, hc]

theorem eval_re {D D' : Diagram} {f g : ℕ → ℕ} (h : D.Re D' f g) {E E' : Env}
    (hd : ∀ k, E'.dimv (f k) = E.dimv k) (hp : ∀ k, E'.phase (g k) = E.phase k)
    (hc : ∀ k, E'.coef (g k) = E.coef k) (σ : ℕ → ℕ) : D'.eval E' σ = D.eval E σ := by
  obtain ⟨hn, hw, ho, hi, hk, hj⟩ := h
  have hb : D'.bnd = D.bnd := by rw [bnd, bnd, ho, hi]
  have hv : ∀ τ, D'.value σ τ = D.value σ τ := fun τ => funext fun p => by
    simp only [value, locate, hb, hw]
  unfold eval
  rw [hw]
  refine sumOver_same (fun τ => ?_) _ _ fun j hj' => ?_
  · rw [hn, List.map_map, hv]
    refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
    have hx := List.all_eq_true.1 hk x hx
    simp only [Function.comp_apply, DNode.node, List.length_map]
    exact val_re hx hd hp hc _ _ _ _
  · rw [hj j (List.mem_range.1 hj'), hd]

end Diagram

/-- The even vectors are those of `E₁`, the odd ones those of `E₂`; a dimension is its own index. -/
noncomputable def joinE (E₁ E₂ : Env) : Env where
  dimv := fun k => k
  phase := fun k => if k % 2 = 0 then E₁.phase (k / 2) else E₂.phase (k / 2)
  labs := []
  coef := fun k => if k % 2 = 0 then E₁.coef (k / 2) else E₂.coef (k / 2)

theorem eval_left {D D' : Diagram} {f : ℕ → ℕ} (E₁ E₂ : Env) (hf : ∀ k, E₁.dimv k = f k)
    (h : D.Re D' f (2 * ·)) (σ : ℕ → ℕ) : D'.eval (joinE E₁ E₂) σ = D.eval E₁ σ := by
  refine Diagram.eval_re h (fun k => (hf k).symm) (fun k => ?_) (fun k => ?_) σ <;>
    simp [joinE]

theorem eval_right {D D' : Diagram} {f : ℕ → ℕ} (E₁ E₂ : Env) (hf : ∀ k, E₂.dimv k = f k)
    (h : D.Re D' f (2 * · + 1)) (σ : ℕ → ℕ) : D'.eval (joinE E₁ E₂) σ = D.eval E₂ σ := by
  have e : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  refine Diagram.eval_re h (fun k => (hf k).symm) (fun k => ?_) (fun k => ?_) σ <;>
    simp [joinE, e, Nat.add_mod]

theorem om_half (q : ℕ) (hq : 0 < q) : om (2 * q) ^ q = -1 := by
  have h : (q : ℝ) / ((2 * q : ℕ) : ℝ) = 1 / 2 := by
    have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  rw [om_eq_ex, h, ex, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-! ### A weight and a W node -/

/-- The weight vector `p` on the input of a W node with `b` outputs, of dimension index `δ`. -/
def wCell (δ p b : ℕ) : Diagram where
  nodes := [⟨0, .ZW, δ, p, [δ], [δ]⟩, ⟨1, .W, δ, 0, List.replicate b δ, [δ]⟩]
  wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩)]
  outs := (List.range b).map fun k => ⟨1, true, k⟩
  ins := [⟨0, false, 0⟩]

theorem wCell_eval (δ p b : ℕ) (E : Env) (σ : ℕ → ℕ) (hσ : σ b < E.dimv δ) :
    (wCell δ p b).eval E σ = E.coef p (σ b) * tW (E.dimv δ) ((List.range b).map σ) (σ b) := by
  have hl : (wCell δ p b).bnd.length = b + 1 := by simp [Diagram.bnd, wCell]
  have he : (wCell δ p b).endsL.Nodup := by
    have : (wCell δ p b).endsL = ((List.range b).map fun k => (⟨1, true, k⟩ : Port)) ++
        [⟨0, false, 0⟩, ⟨0, true, 0⟩, ⟨1, false, 0⟩] := by
      simp [Diagram.endsL, Diagram.bnd, wCell]
    rw [this, List.nodup_append]
    refine ⟨List.nodup_range.map fun a c e => by simpa using e, by simp, ?_⟩
    intro a ha c hc e
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    subst e
    simp at hc
  have ho : ∀ τ, ∀ k < b, (wCell δ p b).value σ τ ⟨1, true, k⟩ = σ k := fun τ k hk => by
    have : (⟨1, true, k⟩ : Port) = (wCell δ p b).bnd[k]'(by omega) := by
      simp [Diagram.bnd, wCell, List.getElem_append_left, hk]
    rw [this, Diagram.value_bnd1 he]
  have hi : ∀ τ, (wCell δ p b).value σ τ ⟨0, false, 0⟩ = σ b := fun τ => by
    have : (⟨0, false, 0⟩ : Port) = (wCell δ p b).bnd[b]'(by omega) := by
      simp [Diagram.bnd, wCell]
    rw [this, Diagram.value_bnd1 he]
  have hw : ∀ τ, (wCell δ p b).value σ τ ⟨0, true, 0⟩ = τ 0 ∧
      (wCell δ p b).value σ τ ⟨1, false, 0⟩ = τ 0 := fun τ => by
    have h0 : (0 : ℕ) < (wCell δ p b).wires.length := by simp [wCell]
    constructor
    · rw [Diagram.value, Diagram.locate_link he h0 (p := ⟨0, true, 0⟩) (Or.inl rfl)]
    · rw [Diagram.value, Diagram.locate_link he h0 (p := ⟨1, false, 0⟩) (Or.inr rfl)]
  have hd : (wCell δ p b).wireDim 0 = δ := by simp [Diagram.wireDim, Diagram.portDim, wCell]
  have e : (wCell δ p b).eval E σ = ∑ j ∈ range (E.dimv δ),
      tZw (E.dimv δ) (E.coef p) [j, σ b] * tW (E.dimv δ) ((List.range b).map σ) j := by
    have hr : (List.range (wCell δ p b).wires.length) = [0] := by simp [wCell]
    unfold Diagram.eval
    rw [hr]
    simp only [sumOver, hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : (List.range b).map (fun k => (wCell δ p b).value σ
        (Function.update (fun _ => 0) 0 j) ⟨1, true, k⟩) = (List.range b).map σ :=
      List.map_congr_left fun k hk => ho _ k (List.mem_range.1 hk)
    have hn : (wCell δ p b).nodes =
      [⟨0, .ZW, δ, p, [δ], [δ]⟩, ⟨1, .W, δ, 0, List.replicate b δ, [δ]⟩] := rfl
    rw [hn]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, DNode.node,
      List.length_replicate, List.length_cons, List.length_nil, hm]
    simp [val, hi, hw]
  have hz : ∀ j < E.dimv δ, tZw (E.dimv δ) (E.coef p) [j, σ b] =
      if j = σ b then E.coef p (σ b) else 0 := fun j hj => by
    unfold tZw
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single (σ b)]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro hh
        exact hk (hh (σ b) (by simp)).symm
      · intro hh
        exact absurd (mem_range.2 hσ) hh
    · refine Finset.sum_eq_zero fun k _ => if_neg fun hh => h ?_
      rw [hh j (by simp), hh (σ b) (by simp)]
  rw [e, Finset.sum_eq_single (σ b)]
  · rw [hz _ hσ, if_pos rfl]
  · intro j hj hne
    rw [hz _ (mem_range.1 hj), if_neg hne, zero_mul]
  · intro hh
    exact absurd (mem_range.2 hσ) hh

/-! ### An X spider with one output -/

/-- The X spider with one output, of dimension index `δ` and phase vector `q`. -/
def xState (δ q : ℕ) : Diagram where
  nodes := [⟨0, .X, δ, q, [δ], []⟩]
  wires := []
  outs := [⟨0, true, 0⟩]
  ins := []

theorem xState_zero (δ q s : ℕ) (E : Env)
    (hq : ∀ k < E.dimv δ, ex (E.phase q k) = ex (-((s : ℝ) * k / (E.dimv δ : ℝ)))) {a : ℕ}
    (ha : a < E.dimv δ) (hs : s < E.dimv δ) (h : (xState δ q).eval E (fun _ => a) ≠ 0) : a = s := by
  by_contra hne
  apply h
  have hD : 0 < E.dimv δ := by omega
  have hr : (rt (E.dimv δ)) ≠ 0 := rt_ne _ hD
  have e : (xState δ q).eval E (fun _ => a) = tX (E.dimv δ) (E.phase q) [a] [] := by
    simp [Diagram.eval, xState, sumOver, DNode.node, val, Diagram.value, Diagram.locate, Diagram.bnd]
  have e1 : tX (E.dimv δ) (E.phase q) [a] [] =
      rt (E.dimv δ) * tX (E.dimv δ) (fun k => -((s : ℝ) * k / (E.dimv δ : ℝ))) [a] [0] := by
    unfold tX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h0 : (starRingEnd ℂ) (fou (E.dimv δ) 0 k) = (rt (E.dimv δ))⁻¹ := by
      have : (starRingEnd ℂ) (rt (E.dimv δ)) = rt (E.dimv δ) := Complex.conj_ofReal _
      simp only [fou, Nat.zero_mul, pow_zero, one_div, map_inv₀]
      exact congrArg _ this
    rw [hq k (mem_range.1 hk)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h0]
    field_simp
  rw [e, e1, FamDiagram.tX_shift_by _ hD, Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hs,
    if_neg hne, mul_zero]

/-! ### The tree from its pieces -/

/-- The full tree of depth `n` of cells `K` on the state `R` is the W node with `b ^ n` outputs on `R'`,
from `c K = weight, W` and `R = v R'` with `R'` the X spider of value `j`. -/
theorem tree_pieces {E₁ E₂ : Env} {f₁ f₂ : ℕ → ℕ} (hf₁ : ∀ k, E₁.dimv k = f₁ k)
    (hf₂ : ∀ k, E₂.dimv k = f₂ k) {K₀ K R₀ R R₀' R' : Diagram} {b d δ p δ' q j : ℕ}
    (rK : K₀.Re K f₁ (2 * ·)) (rR : R₀.Re R f₂ (2 * · + 1)) (rR' : R₀'.Re R' f₂ (2 * · + 1))
    (tK : TreeFit K R b d) (fR : R'.Fit) (oR : R'.outs.length = 1) (iR : R'.ins = [])
    (dR : ∀ x ∈ R'.bnd, R'.portDim x = d)
    (hδ : f₁ δ = d) (hδ' : f₂ δ' = d) (bK : K₀.bdims = List.replicate (b + 1) δ)
    (bR : R₀.bdims = [δ']) (xR : R₀' = xState δ' q) {c v r : ℂ}
    (eK : DEqual E₁ c K₀ 1 (wCell δ p b)) (eR : DEqual E₂ 1 R₀ v R₀') (hj : j < d)
    (hq : ∀ k < d, ex (E₂.phase q k) = ex (-((j : ℝ) * k / (d : ℝ))))
    (w0 : E₁.coef p 0 = 1) (wj : E₁.coef p j = r) (s : ℂ) (n : ℕ) :
    DEqual (joinE E₁ E₂) (s * c ^ heapN b n) ((treeD K R b (heapN b n)).expand n)
      (s * v * r ^ n) ((treeD (wNode d (b ^ n)) R' (b ^ n) 1).expand n) := by
  have hd : (joinE E₁ E₂).dimv d = d := rfl
  have d₁ : E₁.dimv δ = d := (hf₁ δ).trans hδ
  have d₂ : E₂.dimv δ' = d := (hf₂ δ').trans hδ'
  refine tree_dequal (w := E₁.coef p) (c := c) (r := r) (u := 1) (v := v) tK
    (fun N hN => wNode_tree hN fR oR iR dR) (by rw [hd]; omega) w0 ?_ ?_ ?_ n ?_
  · intro y hy
    rw [hd] at hy ⊢
    have hl : K₀.bnd.length = b + 1 := by
      have := congrArg List.length bK
      simpa [Diagram.bdims] using this
    rw [eval_left E₁ E₂ hf₁ rK, eK.2 y ?_, one_mul, wCell_eval _ _ _ _ _ (by rw [d₁]; exact hy b le_rfl),
      d₁]
    intro i hi
    rw [bK, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega), Option.getD_some, d₁]
    exact hy i (by omega)
  · intro a ha
    rw [hd] at ha
    rw [eval_right E₁ E₂ hf₂ rR, eval_right E₁ E₂ hf₂ rR', eR.2 _ ?_]
    intro i hi
    have hl : R₀.bnd.length = 1 := by
      have := congrArg List.length bR
      simpa [Diagram.bdims] using this
    obtain rfl : i = 0 := by omega
    rw [bR]
    exact lt_of_lt_of_eq ha d₂.symm
  · intro a ha hne
    rw [hd] at ha
    rw [eval_right E₁ E₂ hf₂ rR', xR] at hne
    rw [xState_zero δ' q j E₂ (by rw [d₂]; exact hq) (by rw [d₂]; exact ha) (by rw [d₂]; exact hj) hne]
    exact wj
  · intro A B h
    rw [one_mul] at h
    linear_combination s * h

end ArchytasZX
