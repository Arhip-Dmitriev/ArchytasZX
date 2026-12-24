/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdBundle
import ArchytasZX.StdChainPow
import ArchytasZX.FamDEqual
import ArchytasZX.PairSum

/-!
# Pair boxes at every copy count

`eval_expandPair`: the entry of a pair box's expansion is one template entry per copy times one
Fourier entry per pair of copies.
-/

namespace ArchytasZX

open Finset

theorem prod_range_list (K : ℕ) (f : ℕ → ℂ) : ((List.range K).map f).prod = ∏ j ∈ range K, f j := by
  rw [← List.prod_toFinset f List.nodup_range]
  congr 1
  ext; simp

namespace Diagram

variable {D : Diagram} {p : DPair} {b : DBox}

theorem prod_later (K j : ℕ) (f : ℕ → ℂ) :
    ((later K j).map f).prod = ∏ k ∈ Finset.Ioo j K, f k := by
  unfold later
  rw [← List.prod_toFinset f (List.nodup_range' (step := 1))]
  congr 1
  ext k
  simp
  omega

theorem tmpl_closed (s : PairSpec D p) : (D.tmpl p).Closed := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
  have := tNode_lt s hm x hx
  by_cases h : x < D.outs.length
  · exact .inr (List.mem_range.2 h)
  · exact .inl (List.mem_map.2 ⟨x - D.outs.length, List.mem_range.2 (by omega), by omega⟩)

/-- One template entry per copy times one Fourier entry per pair of copies. -/
theorem eval_expandPair (h : D.PairOK p b = true) (hz : D.legsZero) (E : Env)
    (hE : ∀ x, labDim E x = E.dimv 0) (K : ℕ) (cl cr : List (ℕ × ℕ)) (sL sR : ℕ)
    (hcl : D.pinOK p p.left cl sL = true) (hcr : D.pinOK p p.right cr sR = true) (σ : ℕ → ℕ)
    (hσ : (D.expandPair p K).InRange E σ) : (D.expandPair p K).eval E σ =
      (∏ j ∈ range K, ArchytasZX.eval E (D.tmpl p) fun x => σ (j * D.outs.length + x)) *
        ∏ j ∈ range K, ∏ k ∈ Finset.Ioo j K,
          fou (E.dimv 0) (σ (k * D.outs.length + sR)) (σ (j * D.outs.length + sL)) := by
  have s := PairOK.spec h
  have hE' : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x, hE y]
  have hZ := legsZero_expandPair hz p (by simp [s.fo, s.fi]) K
  have hlen := bnd_len s K
  have hin : ArchytasZX.InRange E ((D.expandPair p K).toNet (K * D.outs.length)).bnd σ :=
    fun l hl => by
      have hl' := List.mem_range.1 hl
      have := hσ l hl'
      rw [bdims_of_legsZero hZ] at this
      rw [hE l]
      simpa [List.getD_eq_getElem?_getD, hl'] using this
  have h1 := (equal_expandPair h E hE' K _ le_rfl).2 σ hin
  rw [one_mul, one_mul, eval_toNet_dim _ E _ hlen.le (ports_ok s K) (fun j hj => by
    rw [hE, wireDim_at hj, portDim_of_legsZero hZ]) σ] at h1
  rw [h1, eval_pairNet h E hE K cl cr sL sR hcl hcr σ, prod_range_list, prod_range_list]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    refine eval_net_congr E _ (tmpl_closed s) _ _ fun x hx => ?_
    have hx : x < D.outs.length := List.mem_range.1 hx
    simp [shJ, hx]
  · exact Finset.prod_congr rfl fun j _ => prod_later K j _

end Diagram

end ArchytasZX
