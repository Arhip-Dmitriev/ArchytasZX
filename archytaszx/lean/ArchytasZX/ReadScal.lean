/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck

/-!
# The values of expressions by their parts
-/

namespace ArchytasZX.Read

/-! ## Values -/

theorem Ex.val_pi (ρ : ℕ → ℂ) : (Ex.var 28777).val ρ = Real.pi := ite_eq_left rfl

theorem Ex.val_I (ρ : ℕ → ℂ) : (Ex.var 73).val ρ = Complex.I :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_sqrt (ρ : ℕ → ℂ) (a : Ex) :
    (Ex.call 1936814708 a).val ρ = a.val ρ ^ (1 / 2 : ℂ) := ite_eq_left rfl

theorem Ex.val_exp (ρ : ℕ → ℂ) (a : Ex) : (Ex.call 6649968 a).val ρ = Complex.exp (a.val ρ) :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_num (ρ : ℕ → ℂ) (n : ℕ) : (Ex.num n).val ρ = n := rfl
theorem Ex.val_neg (ρ : ℕ → ℂ) (a : Ex) : (Ex.neg a).val ρ = -a.val ρ := rfl
theorem Ex.val_add (ρ : ℕ → ℂ) (a b : Ex) : (Ex.add a b).val ρ = a.val ρ + b.val ρ := rfl
theorem Ex.val_sub (ρ : ℕ → ℂ) (a b : Ex) : (Ex.sub a b).val ρ = a.val ρ - b.val ρ := rfl
theorem Ex.val_mul (ρ : ℕ → ℂ) (a b : Ex) : (Ex.mul a b).val ρ = a.val ρ * b.val ρ := rfl
theorem Ex.val_div (ρ : ℕ → ℂ) (a b : Ex) : (Ex.div a b).val ρ = a.val ρ / b.val ρ := rfl
theorem Ex.val_pow (ρ : ℕ → ℂ) (a b : Ex) : (Ex.pow a b).val ρ = a.val ρ ^ b.val ρ := rfl

/-- Roots of products of two small primes. -/
theorem rt_products : rt 6 = rt 2 * rt 3 ∧ rt 10 = rt 2 * rt 5 ∧ rt 14 = rt 2 * rt 7 ∧
    rt 15 = rt 3 * rt 5 := ⟨rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl⟩

end ArchytasZX.Read
