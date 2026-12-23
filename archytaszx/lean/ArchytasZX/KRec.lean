/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Net

/-!
# Boolean and list functions by one recursor each

Each function applies its recursor directly, so the kernel evaluates a step by one rule. The
equations give the library function it equals.
-/

namespace ArchytasZX
namespace KRec

/-- `a && b`. -/
noncomputable def andK (a b : Bool) : Bool := Bool.rec false b a

/-- `a || b`. -/
noncomputable def orK (a b : Bool) : Bool := Bool.rec b true a

/-- `!a`. -/
noncomputable def notK (a : Bool) : Bool := Bool.rec true false a

/-- `x` where `a`, else `y`. -/
noncomputable def ifK {α : Type} (a : Bool) (x y : α) : α := Bool.rec y x a

/-- `l.all f`. -/
noncomputable def allK {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec true (fun x _ ih => andK (f x) ih) l

/-- `l.any f`. -/
noncomputable def anyK {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec false (fun x _ ih => orK (f x) ih) l

/-- `l ++ m`. -/
noncomputable def appK {α : Type} (l m : List α) : List α := List.rec m (fun x _ ih => x :: ih) l

/-- The first entry, `0` where there is none. -/
noncomputable def hdK (l : List ℕ) : ℕ := List.rec 0 (fun x _ _ => x) l

/-- `l.length`. -/
noncomputable def lenK {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l

/-- `l.getD i 0`. -/
noncomputable def getK (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

/-- The value at a Z spider, an X spider, a Fourier box and any other kind. -/
noncomputable def zxf {α : Type} (k : Kind) (z x f e : α) : α :=
  Kind.rec z x f e e e e e e e (fun _ => e) (fun _ _ => e) (fun _ => e) (fun _ _ _ => e) e
    (fun _ _ _ => e) e k

/-- `a = b`, read off at once for Z, X and F. -/
noncomputable def kindK (a b : Kind) : Bool :=
  zxf a (zxf b true false false false) (zxf b false true false false) (zxf b false false true false)
    (decide (a = b))

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

theorem orK_eq (a b : Bool) : orK a b = (a || b) := by cases a <;> rfl

theorem notK_eq (a : Bool) : notK a = !a := by cases a <;> rfl

theorem ifK_eq {α : Type} (a : Bool) (x y : α) : ifK a x y = bif a then x else y := by
  cases a <;> rfl

theorem allK_eq {α : Type} (f : α → Bool) : ∀ l : List α, allK f l = l.all f
  | [] => rfl
  | x :: l => by rw [List.all_cons, ← allK_eq f l, ← andK_eq]; rfl

theorem anyK_eq {α : Type} (f : α → Bool) : ∀ l : List α, anyK f l = l.any f
  | [] => rfl
  | x :: l => by rw [List.any_cons, ← anyK_eq f l, ← orK_eq]; rfl

theorem appK_eq {α : Type} (m : List α) : ∀ l : List α, appK l m = l ++ m
  | [] => rfl
  | x :: l => by rw [List.cons_append, ← appK_eq m l]; rfl

theorem lenK_eq {α : Type} : ∀ l : List α, lenK l = l.length
  | [] => rfl
  | _ :: l => by rw [List.length_cons, ← lenK_eq l]; rfl

theorem getK_eq : ∀ (l : List ℕ) (i : ℕ), getK l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by rw [List.getD_cons_succ, ← getK_eq l i]; rfl

theorem kindK_ok (a b : Kind) (h : kindK a b = true) : a = b := by
  cases a <;> first
    | exact of_decide_eq_true h
    | (cases b <;> first | rfl | exact absurd h Bool.false_ne_true)

end KRec
end ArchytasZX
