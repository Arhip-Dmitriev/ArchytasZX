/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumSem

/-!
# Values of path sums with no path variable

* `val_final`: a sum with no path variable is its summand: `c ex (pn / M)` where every
  constraint and row vanishes, else `0`.
* `val_final_one`: the same with the phase a multiple of `M` wherever the constraints and rows
  vanish: `c` there, else `0`.
-/

namespace ArchytasZX
namespace PSem

theorem val_final (M : ℕ) (c : ℂ) (s : Data) (τ : ℕ → ZMod 2) (hp : s.path = []) :
    val M c s τ = if ∀ q ∈ s.cons ++ s.rows, fz τ q = 0 then
      c * ex ((pn τ s.phase : ℝ) / M) else 0 := by
  unfold val
  rw [hp]
  rfl

theorem val_final_one (M : ℕ) (hM : 0 < M) (c : ℂ) (s : Data) (τ : ℕ → ZMod 2)
    (hp : s.path = [])
    (hph : (∀ q ∈ s.cons ++ s.rows, fz τ q = 0) → peq M (pn τ s.phase) 0) :
    val M c s τ = if ∀ q ∈ s.cons ++ s.rows, fz τ q = 0 then c else 0 := by
  rw [val_final M c s τ hp]
  split_ifs with h
  · rw [ex_peq hM (hph h)]
    simp [ex]
  · rfl

end PSem
end ArchytasZX
