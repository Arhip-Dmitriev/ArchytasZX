/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck

/-! # The reader by one recursor a step, equal to `read` -/

namespace ArchytasZX.Read

open KRec

/-- `endw`. -/
noncomputable def endK (c s n : ℕ) (r : List Tok) : List Tok := ifK (Nat.beq c 0) r (.w c s n :: r)

/-- One character `a` after the word `c s n`, the rest read by `ih`. -/
noncomputable def lexS (ih : ℕ → ℕ → ℕ → List Tok) (a c s n : ℕ) : List Tok :=
  ifK (Nat.ble a 47)
    (ifK (Nat.beq a 32) (endK c s n (ih 0 0 0)) (endK c s n (.p a :: ih 0 0 0)))
    (ifK (Nat.ble a 57)
      (ih (Nat.add (Nat.mul c 256) a) s (Nat.add (Nat.mul n 10) (Nat.sub a 48)))
      (ifK (letter? a) (ih (Nat.add (Nat.mul c 256) a) (Nat.add (Nat.mul c 256) a) 0)
        (endK c s n (.p (ifK (Nat.beq a 59) 10 a) :: ih 0 0 0))))

noncomputable def lexK (l : List Char) : ℕ → ℕ → ℕ → List Tok :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List Tok) (fun c s n => endK c s n [])
    (fun a _ ih => lexS ih a.toNat) l

theorem endK_eq (c s n : ℕ) (r : List Tok) : endK c s n r = endw c s n r := by
  unfold endK endw
  rw [ifK_eq]; cases Nat.beq c 0 <;> rfl

theorem lexK_eq : ∀ (l : List Char) (c s n : ℕ), lexK l c s n = lex l c s n
  | [], c, s, n => endK_eq c s n []
  | a :: t, c, s, n => by
    show lexS (lexK t) a.toNat c s n = _
    unfold lexS lex
    have h0 : ∀ m, (Nat.ble a.toNat m = true) = (a.toNat ≤ m) := fun m => by simp [Nat.ble_eq]
    simp only [ifK_eq, endK_eq, lexK_eq t, digit?, Bool.and_eq_true, h0, Nat.ble_eq]
    by_cases h1 : a.toNat ≤ 47
    · have e1 : Nat.ble a.toNat 47 = true := by simpa using h1
      have e2 : ¬ (48 ≤ a.toNat ∧ a.toNat ≤ 57) := by omega
      have e3 : letter? a.toNat = false := by
        rw [← Bool.not_eq_true]; intro h
        simp only [letter?, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
        omega
      simp only [e1, e2, e3, Bool.cond_true, if_false, Bool.false_eq_true]
      have e5 : Nat.beq a.toNat 59 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      simp only [e5]
      cases Nat.beq a.toNat 32 <;> rfl
    · have e1 : Nat.ble a.toNat 47 = false := by
        rw [← Bool.not_eq_true]; simpa using h1
      have e4 : Nat.beq a.toNat 32 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      simp only [e1, e4, Bool.cond_false]
      by_cases h2 : a.toNat ≤ 57
      · have e2 : Nat.ble a.toNat 57 = true := by simpa using h2
        have e3 : 48 ≤ a.toNat ∧ a.toNat ≤ 57 := by omega
        simp only [e2, e3, Bool.cond_true, and_self, if_true]
        rfl
      · have e2 : Nat.ble a.toNat 57 = false := by rw [← Bool.not_eq_true]; simpa using h2
        have e3 : ¬ (48 ≤ a.toNat ∧ a.toNat ≤ 57) := by omega
        simp only [e2, e3, Bool.cond_false, if_false]
        cases letter? a.toNat <;> cases Nat.beq a.toNat 59 <;> rfl

end ArchytasZX.Read
