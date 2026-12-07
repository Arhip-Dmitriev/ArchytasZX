/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainInduct

/-!
# The value of a chain network

* `eval_join`: a network `⟨A ++ B, iA ++ cs ++ iB, bnd⟩` whose two node lists read none of the
  other's summed labels is the sum over `cs` of the two parts' values.
* `eval_chain_succ`: the chain at `k + 1` is the sum over the shifted cut labels of copy `k`
  shifted by `k W` times the chain at `k`.
-/

namespace ArchytasZX

open Finset

/-- A sum over two label lists of a product whose factors each read labels outside the other
list. -/
theorem sumOver_mul_sep {D : ℕ → ℕ} (a b Sf Sg : List ℕ) (f g : (ℕ → ℕ) → ℂ) (hf : Reads Sf f)
    (hg : Reads Sg g) (hfb : ∀ x ∈ Sf, x ∉ b) (hga : ∀ x ∈ Sg, x ∉ a) (σ : ℕ → ℕ) :
    sumOver D (a ++ b) (fun τ => f τ * g τ) σ = sumOver D a f σ * sumOver D b g σ := by
  rw [sumOver_append]
  have h1 : ∀ τ : ℕ → ℕ, sumOver D b (fun τ => f τ * g τ) τ = f τ * sumOver D b g τ :=
    fun τ => sumOver_const_mul D b Sf f g hf hfb τ
  rw [show sumOver D b (fun τ => f τ * g τ) = fun τ => f τ * sumOver D b g τ from funext h1]
  have h2 : ∀ τ : ℕ → ℕ, (∀ x ∉ a, τ x = σ x) → sumOver D b g τ = sumOver D b g σ := by
    intro τ hτ
    exact sumOver_ext D b Sg g hg τ σ fun x hx _ => hτ x (hga x hx)
  rw [show sumOver D a (fun τ => f τ * sumOver D b g τ) σ =
      sumOver D a (fun τ => f τ * sumOver D b g σ) σ from
    sumOver_congr _ _ _ _ _ fun τ hτ _ => by rw [h2 τ hτ]]
  rw [show (fun τ => f τ * sumOver D b g σ) = fun τ => sumOver D b g σ * f τ from
    funext fun τ => mul_comm _ _]
  rw [sumOver_const_mul D a [] (fun _ => sumOver D b g σ) f (fun _ _ _ => rfl) (by simp) σ,
    mul_comm]

/-- Two networks joined over `cs`: the sum over `cs` of their values. -/
theorem eval_join (E : Env) (A B : Net) (cs bnd : List ℕ)
    (hA : ∀ x ∈ labelsOf A.nodes, x ∉ B.int) (hB : ∀ x ∈ labelsOf B.nodes, x ∉ A.int)
    (σ : ℕ → ℕ) :
    eval E ⟨A.nodes ++ B.nodes, A.int ++ cs ++ B.int, bnd⟩ σ =
      sumOver (labDim E) cs (fun τ => eval E A τ * eval E B τ) σ := by
  unfold eval
  simp only
  have hp : (A.int ++ cs ++ B.int).Perm (cs ++ (A.int ++ B.int)) :=
    (List.perm_append_comm.append_right B.int).trans (List.Perm.of_eq (List.append_assoc _ _ _))
  rw [sumOver_perm (labDim E) hp]
  rw [sumOver_append]
  congr 1
  funext τ
  rw [show prodVal E (A.nodes ++ B.nodes) = fun ρ => prodVal E A.nodes ρ * prodVal E B.nodes ρ
    from funext fun ρ => prodVal_append E _ _ ρ]
  exact sumOver_mul_sep _ _ _ _ _ _ (prodVal_reads E A.nodes) (prodVal_reads E B.nodes) hA hB τ

/-- The chain at `k + 1`: copy `k` shifted by `k W` and the chain at `k`, summed over the cut
labels shifted by `k W`. -/
theorem eval_chain_succ (E : Env) (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ)
    (σ : ℕ → ℕ) :
    eval E (chainNet W cut base copy (k + 1)) σ =
      sumOver (labDim E) (cut.map (· + k * W)) (fun τ =>
        eval E ((copy k).mapL (· + k * W)) τ * eval E (chainNet W cut base copy k) τ) σ := by
  have bk := chain_bounds W cut base copy hb hc k
  have hck := hc k
  simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
  exact eval_join E ((copy k).mapL (· + k * W)) (chainNet W cut base copy k) _ _
    (copy_off W k cut _ (copy k) bk.1 bk.2 hck.1) (net_off W k cut _ (copy k) bk.1 hck.2) σ

end ArchytasZX
