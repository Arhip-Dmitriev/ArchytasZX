/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumRefute

/-!
# A path sum with the check `1 = 0`

`zeroS s` finds the constant one among the checks of `s`, whose value is then 0 (`val_zero`).
`side_zero` is `side_res` of a side that reduces to such a sum: no terms, residue 0.
-/

namespace ArchytasZX
namespace PSem

/-- Whether a check of `s` is the constant one. -/
def zeroS (s : Data) : Bool := (s.cons ++ s.rows).any fun q => decide (q = [[]])

theorem val_zero (M : ℕ) (c : ℂ) (s : Data) (τ : ℕ → ZMod 2) (h : zeroS s = true) :
    val M c s τ = 0 := by
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 h
  obtain rfl : q = [[]] := of_decide_eq_true h1
  have hs : ∀ σ, summand M c s σ = 0 := fun σ => by
    unfold summand
    rw [if_neg]
    intro hc
    have := hc _ hq
    simp [fz, mz] at this
  have hb : ∀ (ys : List ℕ) (σ : ℕ → ZMod 2), bsum ys (summand M c s) σ = 0 := fun ys => by
    induction ys with
    | nil => intro σ; simp [bsum, hs]
    | cons y ys ih => intro σ; simp [bsum, ih]
  exact hb _ _

/-- The entry at `σ` of a network whose path sum is `K` times `s` where the boundary `bnd` is
`chi S`, `s` with the check `1 = 0`. -/
theorem side_zero {E : Env} {N : Net} {M p w : ℕ} {own : Own} {labs : List ℕ}
    {dig : ℕ → List ℕ} {ps : List (Node × Frag)} (h : NetPSD E N M own labs dig ps) (σ : ℕ → ℕ)
    (hσ : InRange E N.bnd σ) (K : ℂ) (s : Data) (bnd S : List ℕ)
    (hv : ∀ τ, (∀ x ∈ bnd, τ x = chi S x) →
      val M (joinAll (ps.map Prod.snd)).c (netDataD dig N (ps.map Prod.snd)) τ = val M K s τ)
    (hz : zeroS s = true)
    (hτ : bnd.all (fun x => decide (dbits own (clamp N.bnd σ) x = chi S x)) = true) :
    eval E N σ = K * ArchytasZX.tv (om M) [] [] ∧ tmv p w [] = ((0 : ℕ) : ZMod p) := by
  refine ⟨?_, by simp [tmv]⟩
  rw [h.eval_eq σ hσ, hv _ (by simpa using hτ), val_zero M K s _ hz]
  simp [ArchytasZX.tv]

end PSem
end ArchytasZX
