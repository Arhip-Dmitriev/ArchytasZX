/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.McxFam
import ArchytasZX.McxTof2
import ArchytasZX.ChainMixed

/-!
# The Clifford+T Toffoli on any labels

`tof_eval`: the benchmark's Clifford+T Toffoli `McxTof2.N0`, its labels mapped through an
injective `f`, has entry `tofE / 8` in any environment with its dimension and phases.
-/

namespace ArchytasZX

namespace McxTof

open McxFam Finset

theorem val_congr_zxf (E E' : Env) (σ : ℕ → ℕ) (n : Node)
    (hk : n.kind = .Z ∨ n.kind = .X ∨ n.kind = .F) (hd : E.dimv n.dim = E'.dimv n.dim)
    (hp : E.phase n.ph = E'.phase n.ph) : val E σ n = val E' σ n := by
  obtain ⟨kind, os, is, dim, ph⟩ := n
  simp only at hk hd hp
  rcases hk with rfl | rfl | rfl
  · simp only [val, hd, hp]
  · simp only [val, hd, hp]
  · simp only [val, hd]
    generalize os.map σ = A
    generalize is.map σ = B
    rcases A with _ | ⟨_, _ | _⟩ <;> rcases B with _ | ⟨_, _ | _⟩ <;> rfl

theorem nodes_ok : ∀ n ∈ McxTof2.N0.nodes,
    (n.kind = .Z ∨ n.kind = .X ∨ n.kind = .F) ∧ n.dim = 0 ∧ n.ph ≤ 2 := by decide

theorem int_dim : ∀ l ∈ McxTof2.N0.int, labDim McxTof2.E l = 2 := by
  show ∀ l ∈ McxTof2.N0.int, McxTof2.Δ ((McxTof2.labs.lookup l).getD 0) = 2
  decide

theorem bnd_eq : McxTof2.N0.bnd = [0, 1, 2, 3, 4, 5] := by decide

/-- The controls in. -/
def cI (i : ℕ) : ℕ := if i < 2 then 3 + i else 0

/-- The controls out. -/
def cO (i : ℕ) : ℕ := if i < 2 then i else 0

theorem n1_eq : McxTof2.N1 = mcxNet 2 30 cI cO 5 2 := by decide

theorem eval_N0 (E : Env) (f : ℕ → ℕ) (hf : Function.Injective f) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j)
    (hint : ∀ x ∈ McxTof2.N0.int, labDim E (f x) = 2) (σ : ℕ → ℕ) :
    eval E (McxTof2.N0.mapL f) σ = eval McxTof2.E McxTof2.N0 (σ ∘ f) := by
  simp only [eval, Net.mapL]
  rw [show prodVal E (McxTof2.N0.nodes.map (Node.rename f)) =
      fun τ => prodVal E McxTof2.N0.nodes (τ ∘ f) from funext fun τ => prodVal_rename E f τ _]
  rw [sumOver_dims (labDim E) (fun _ => 2) _ _ (fun l hl => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl; exact hint x hx)]
  rw [sumOver_map (D := fun _ => 2) f hf _ (fun _ _ => rfl)]
  rw [sumOver_dims (fun _ => 2) (labDim McxTof2.E) _ _ (fun l hl => (int_dim l hl).symm)]
  congr 1
  funext τ
  unfold prodVal
  congr 1
  refine List.map_congr_left fun n hn => ?_
  obtain ⟨hk, hd, hp⟩ := nodes_ok n hn
  exact val_congr_zxf E McxTof2.E τ n hk (by rw [hd, h0]; rfl) (hph _ hp)

/-- The Clifford+T Toffoli's entry: `tofE / 8`. -/
theorem tof_eval (E : Env) (f : ℕ → ℕ) (hf : Function.Injective f) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j)
    (hint : ∀ x ∈ McxTof2.N0.int, labDim E (f x) = 2) (σ : ℕ → ℕ)
    (hσ : ∀ i < 6, σ (f i) < 2) :
    8 * eval E (McxTof2.N0.mapL f) σ =
      tofE (σ (f 3)) (σ (f 4)) (σ (f 5)) (σ (f 0)) (σ (f 1)) (σ (f 2)) := by
  rw [eval_N0 E f hf h0 hph hint]
  have hin : InRange McxTof2.E McxTof2.N0.bnd (σ ∘ f) := by
    intro l hl
    rw [bnd_eq] at hl
    have h2 : labDim McxTof2.E l = 2 := by
      show McxTof2.Δ ((McxTof2.labs.lookup l).getD 0) = 2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h2]; exact hσ l (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega)
  rw [McxTof2.main.2 _ hin, one_mul, n1_eq]
  have hd := mcx_den McxTof2.E cI cO 5 2 (k := 2) (b := 30) le_rfl
    (fun j hj => by interval_cases j <;> rfl)
    (fun m => by simp [McxTof2.E, McxTof2.Φ])
    (fun l hl => by
      show McxTof2.Δ ((McxTof2.labs.lookup l).getD 0) = pdim 2 30 l
      simp only [P, List.mem_range'_1] at hl
      obtain ⟨h1, h2⟩ := hl
      interval_cases l <;> decide)
    (by refine ⟨?_, ?_, ?_⟩ <;> decide)
    (fun i => by unfold cI; split_ifs <;> omega) (fun i => by unfold cO; split_ifs <;> omega)
    (by omega) (by omega) (σ ∘ f)
    (fun i hi => by simp only [cI, if_pos hi, Function.comp]; exact hσ _ (by omega))
    (hσ 5 (by omega)) (hσ 2 (by omega))
  rw [hd]
  simp only [Function.comp]
  have hc : ∀ i < 2, cI i = 3 + i ∧ cO i = i := fun i hi => by simp [cI, cO, hi]
  have h2 : (∀ i < 2, σ (f (cI i)) = 1) ↔ (σ (f 3) = 1 ∧ σ (f 4) = 1) := by
    constructor
    · intro h; exact ⟨by simpa [cI] using h 0 (by omega), by simpa [cI] using h 1 (by omega)⟩
    · rintro ⟨a, b⟩ i hi; interval_cases i <;> simpa [cI]
  have h3 : (∀ i < 2, σ (f (cO i)) = σ (f (cI i))) ↔
      (σ (f 0) = σ (f 3) ∧ σ (f 1) = σ (f 4)) := by
    constructor
    · intro h; exact ⟨by simpa [cI, cO] using h 0 (by omega), by simpa [cI, cO] using h 1 (by omega)⟩
    · rintro ⟨a, b⟩ i hi; interval_cases i <;> simpa [cI, cO]
  unfold tofE
  simp only [h3, h2, and_assoc]

end McxTof

end ArchytasZX
