/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The generators as Mathlib matrices

The usual matrices of the ZX and ZW generators, over Mathlib alone: no import from this library.
A matrix with `n` output legs and `m` input legs of dimension `d` has rows `Fin n → Fin d` and
columns `Fin m → Fin d`, leg `0` first. Phases are in turns: `α` stands for `e^{2πiα}`.
-/

namespace ArchytasZX.Std

open Matrix

/-- `|k k … k⟩` on `n` legs. -/
noncomputable def ketAll (n : ℕ) {d : ℕ} (k : Fin d) : (Fin n → Fin d) → ℂ :=
  Pi.single (fun _ => k) 1

/-- `Σ_k c_k |k…k⟩⟨k…k|`, from `m` inputs to `n` outputs. -/
noncomputable def Z (n m d : ℕ) (c : Fin d → ℂ) : Matrix (Fin n → Fin d) (Fin m → Fin d) ℂ :=
  ∑ k, c k • vecMulVec (ketAll n k) (ketAll m k)

/-- The coefficients `e^{2πi α_k}`. -/
noncomputable def turns {d : ℕ} (α : Fin d → ℝ) : Fin d → ℂ :=
  fun k => Complex.exp (2 * Real.pi * Complex.I * α k)

/-- The unitary Fourier matrix `F_{jk} = e^{2πi jk/d} / √d`. -/
noncomputable def F (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  of fun j k => Complex.exp (2 * Real.pi * Complex.I * (j * k) / d) / (Real.sqrt d : ℂ)

/-- `A ⊗ A ⊗ … ⊗ A`, `n` factors. -/
def tensorPow (n : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  of fun o i => ∏ l, A (o l) (i l)

/-- `F^{⊗n} · Z · (F†)^{⊗m}`. -/
noncomputable def X (n m d : ℕ) (c : Fin d → ℂ) : Matrix (Fin n → Fin d) (Fin m → Fin d) ℂ :=
  tensorPow n (F d) * Z n m d c * (tensorPow m (F d))ᴴ

/-- `Σ_{i ≥ 1} |0⟩⟨i|`. -/
def row0 (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  of fun o i => if o.val = 0 ∧ i.val ≠ 0 then 1 else 0

/-- The triangle `1 + Σ_{i ≥ 1} |0⟩⟨i|`. -/
def T (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := 1 + row0 d

/-- The inverse triangle `1 - Σ_{i ≥ 1} |0⟩⟨i|`. -/
def Ti (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := 1 - row0 d

/-- `|0…0⟩` at `i = 0`, else `Σ_l |0…i…0⟩` with `i` on leg `l`. -/
noncomputable def wKet (n : ℕ) {d : ℕ} (i : Fin d) : (Fin n → Fin d) → ℂ :=
  if i.val = 0 then ketAll n i
  else ∑ l : Fin n, Pi.single (Function.update (fun _ => ⟨0, i.pos⟩) l i) 1

/-- The W node `|0…0⟩⟨0| + Σ_{i ≥ 1} Σ_l |0…i…0⟩⟨i|`, one input, `n` outputs. -/
noncomputable def W (n d : ℕ) : Matrix (Fin n → Fin d) (Fin d) ℂ :=
  ∑ i, vecMulVec (wKet n i) (Pi.single i 1)

/-- The binder `Σ_{a,b} |a t + b⟩⟨a, b|` from dimensions `s`, `t` to `s t`. -/
def B (s t : ℕ) : Matrix (Fin (s * t)) (Fin s × Fin t) ℂ :=
  of fun k p => if k.val = p.1.val * t + p.2.val then 1 else 0

/-- The pair phase `P_{xy} = e^{2πi c x y / M}`. -/
noncomputable def P (M : ℕ) (c : ℤ) (dx dy : ℕ) : Matrix (Fin dx) (Fin dy) ℂ :=
  of fun x y => Complex.exp (2 * Real.pi * Complex.I * (c * x * y / M))

/-- The matrix that exchanges two legs, `|a, b⟩ ↦ |b, a⟩`. -/
def swap (s t : ℕ) : Matrix (Fin t × Fin s) (Fin s × Fin t) ℂ :=
  of fun o i => if o.1 = i.2 ∧ o.2 = i.1 then 1 else 0

end ArchytasZX.Std
