/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RefuteMod

/-!
# Equality of two networks at every boundary value

`eval_veW` is `eval_ve_new` for networks with weighted spiders: a checked contraction gives
the network's entry as `KW` times its final factors, at every boundary assignment.
`rowOK` checks at one assignment that the scaled difference of two final products reduces to
zero by a polynomial vanishing at `om M`; `equal_of_values` proves `Equal` from `rowOK` at
every assignment.
-/

namespace ArchytasZX

open Complex Finset

/-- `leafOK` over the weighted entries. -/
def leafOKW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (n : Node)
    (F : Fac) : Bool :=
  (n.outs ++ n.ins).all (F.scope.contains ·) &&
    (assigns S.dim F.scope).all fun τ => F.at S.dim τ == compact M (valW S M P C τ n)

theorem leafW_val (S : Shape) (M : ℕ) (hM : 0 < M) (xs : List ℂ) (P : ℕ → ℕ → ℕ × List ℤ)
    (C : ℕ → ℕ → Terms) (n : Node) (F : Fac) (h : leafOKW S M P C n F = true) (σ : ℕ → ℕ)
    (hσ : ∀ l ∈ F.scope, σ l < S.dim l) :
    tv (om M) xs (valW S M P C σ n) = fv (om M) xs S.dim F σ := by
  simp only [leafOKW, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at h
  obtain ⟨τ, hτ, hτσ⟩ := assigns_cover S.dim F.scope σ hσ
  have e1 : fv (om M) xs S.dim F σ = fv (om M) xs S.dim F τ :=
    fv_reads _ _ _ F σ τ fun l hl => (hτσ l hl).symm
  rw [e1, fv, h.2 τ hτ, tv_compact M hM]
  rw [valW_congr S M P C n σ τ fun l hl => (hτσ l (h.1 l hl)).symm]

theorem prodW_leaves (S : Shape) (M : ℕ) (hM : 0 < M) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) :
    ∀ (ns : List Node) (leaves : List Fac), leaves.length = ns.length →
      (ns.zip leaves).all (fun p => leafOKW S M P C p.1 p.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) →
        tv (om M) xs (prodW S M P C ns τ) = fprod (om M) xs S.dim leaves τ := by
  intro ns
  induction ns with
  | nil => intro leaves hlen _ τ _; cases leaves <;> simp_all [prodW, fprod, tv_tc]
  | cons n ns ih =>
    intro leaves hlen hleaf τ hτ
    cases leaves with
    | nil => simp at hlen
    | cons F Fs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hleaf
      have h1 := ih Fs (by simpa using hlen) hleaf.2 τ (fun F hF => hτ F (by simp [hF]))
      simp only [prodW, List.foldr_cons, fprod, List.map_cons, List.prod_cons] at h1 ⊢
      rw [tv_mul _ _ hx, h1, leafW_val S M hM xs P C n F hleaf.1 τ (hτ F (by simp))]

/-- A network's entry by a checked contraction, weighted spiders allowed. -/
theorem eval_veW (E : Env) (M : ℕ) (gs : List ℝ) (P : ℕ → ℕ → ℕ × List ℤ)
    (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ)) (fs : List ℕ) (N : Net)
    (hM : 0 < M) (hok : N.nodes.all (nodeOKW E.shape M keys ckeys fs) = true)
    (hph : PhOK E M gs P keys) (hco : CoefOK E M (gs.map ex) C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono (gs.map ex) (P i k).2)
    (leaves : List Fac) (hlen : leaves.length = N.nodes.length)
    (hleaf : (N.nodes.zip leaves).all (fun p => leafOKW E.shape M P C p.1 p.2) = true)
    (steps : List (ℕ × Fac)) (final : List Fac)
    (hperm : N.int.Perm (steps.map Prod.fst).reverse)
    (hchain : chainNew M E.shape.dim leaves steps final = true)
    (hscope : scopesOK N.bnd leaves (expand leaves steps) = true) (σ : ℕ → ℕ)
    (hσ : ∀ x ∈ N.bnd, σ x < E.shape.dim x) :
    eval E N σ = KW E.shape Q N * fprod (om M) (gs.map ex) E.shape.dim final σ := by
  have hD : labDim E = E.shape.dim := rfl
  have hK : KW E.shape Q N = (N.nodes.map fun n => (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n *
      ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n).prod := by
    simp only [KW, sqLW, List.map_map]; rfl
  have hperm' : N.int.Perm ((expand leaves steps).map Prod.fst).reverse := by
    rw [expand_fst]; exact hperm
  unfold eval
  rw [sumOver_perm _ hperm', hD, hK]
  have := chain_val M hM (gs.map ex) (ex_atoms_ne gs) E.shape.dim N.bnd (expand leaves steps)
    leaves final (chainOK_expand M E.shape.dim steps leaves final hchain) hscope σ hσ
  rw [← this, mul_sumOver]
  apply sumOver_congr
  intro τ hτ hr
  rw [prodVal_W E M gs P C Q keys ckeys fs hM hph hco hf N.nodes hok,
    prodW_leaves E.shape M hM (gs.map ex) (ex_atoms_ne gs) P C N.nodes leaves hlen hleaf τ]
  intro F hF x hxF
  rcases scopesOK_leaves N.bnd leaves (expand leaves steps) hscope F hF x hxF with hb | hs
  · by_cases hm : x ∈ ((expand leaves steps).map Prod.fst).reverse
    · exact hr x hm
    · rw [hτ x hm]; exact hσ x hb
  · exact hr x (by simpa using hs)

/-- At `τ` the difference of `v₀` times the factors `F₀` and `v₁` times the factors `F₁`
reduces to zero by `phi`. -/
def rowOK (M : ℕ) (D : ℕ → ℕ) (phi v₀ v₁ : List ℤ) (F₀ F₁ : List Fac) (τ : ℕ → ℕ) : Bool :=
  (gnorm M (tmul (vterms v₀) (ffold D F₀ τ) ++ tneg (tmul (vterms v₁) (ffold D F₁ τ)))).all
    fun g => (pmod phi M g.2).all (· == 0)

theorem gval_zero (z : ℂ) (xs : List ℂ) (phi : List ℤ) (n : ℕ) (h : cvz z phi = 0) (g : Grp)
    (hg : g.all (fun p => (pmod phi n p.2).all (· == 0)) = true) : gval z xs g = 0 := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hg
    simp only [gval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (by simpa using hg.2), cvz_eq_zero_of_pmod z phi p.2 h n hg.1]
    simp

theorem row_val (M : ℕ) (hM : 0 < M) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0) (D : ℕ → ℕ)
    (phi v₀ v₁ : List ℤ) (hphi : cvz (om M) phi = 0) (F₀ F₁ : List Fac) (τ : ℕ → ℕ)
    (h : rowOK M D phi v₀ v₁ F₀ F₁ τ = true) :
    tv (om M) xs (vterms v₀) * fprod (om M) xs D F₀ τ =
      tv (om M) xs (vterms v₁) * fprod (om M) xs D F₁ τ := by
  have h0 := gval_zero (om M) xs phi M hphi _ h
  rw [gval_gnorm _ _ M hM (om_pow_self M hM), tv_append, tv_tneg, tv_mul _ _ hx, tv_mul _ _ hx,
    tv_ffold _ _ hx, tv_ffold _ _ hx] at h0
  linear_combination h0

theorem tv_vterms_any (z : ℂ) (xs : List ℂ) (f : List ℤ) : tv z xs (vterms f) = cvz z f := by
  rw [vterms, tv_ofCoeffs]; simp [mono_nil]

/-- Two networks whose scaled final factors agree at every boundary assignment are equal. -/
theorem equal_of_values {E : Env} {s₀ s₁ K₀ K₁ : ℂ} {N₀ N₁ : Net} (M : ℕ) (hM : 0 < M)
    (gs : List ℝ) (F₀ F₁ : List Fac) (hb : N₀.bnd.Perm N₁.bnd)
    (e₀ : ∀ σ, (∀ x ∈ N₀.bnd, σ x < E.shape.dim x) →
      eval E N₀ σ = K₀ * fprod (om M) (gs.map ex) E.shape.dim F₀ σ)
    (e₁ : ∀ σ, (∀ x ∈ N₁.bnd, σ x < E.shape.dim x) →
      eval E N₁ σ = K₁ * fprod (om M) (gs.map ex) E.shape.dim F₁ σ)
    (l : ℂ) (hl : l ≠ 0) (phi v₀ v₁ : List ℤ) (hphi : cvz (om M) phi = 0)
    (h₀ : l * s₀ * K₀ = cvz (om M) v₀) (h₁ : l * s₁ * K₁ = cvz (om M) v₁)
    (hs₀ : F₀.all (fun F => F.scope.all (N₀.bnd.contains ·)) = true)
    (hs₁ : F₁.all (fun F => F.scope.all (N₀.bnd.contains ·)) = true)
    (h : (assigns E.shape.dim N₀.bnd).all (rowOK M E.shape.dim phi v₀ v₁ F₀ F₁) = true) :
    Equal E s₀ N₀ s₁ N₁ := by
  refine ⟨hb, fun σ hσ => ?_⟩
  have hσ' : ∀ x ∈ N₀.bnd, σ x < E.shape.dim x := hσ
  rw [e₀ σ hσ', e₁ σ fun x hx => hσ' x (hb.mem_iff.2 hx)]
  obtain ⟨τ, hτ, hτσ⟩ := assigns_cover E.shape.dim N₀.bnd σ hσ'
  simp only [List.all_eq_true, List.contains_iff_mem] at hs₀ hs₁ h
  have hr := row_val M hM (gs.map ex) (ex_atoms_ne gs) E.shape.dim phi v₀ v₁ hphi F₀ F₁ τ
    (h τ hτ)
  rw [tv_vterms_any, tv_vterms_any,
    fprod_reads _ _ _ F₀ τ σ fun F hF x hx => hτσ x (hs₀ F hF x hx),
    fprod_reads _ _ _ F₁ τ σ fun F hF x hx => hτσ x (hs₁ F hF x hx), ← h₀, ← h₁] at hr
  apply mul_left_cancel₀ hl
  linear_combination hr

end ArchytasZX
