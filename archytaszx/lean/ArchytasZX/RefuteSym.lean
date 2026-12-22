/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RefuteMod
import Mathlib.NumberTheory.LucasPrimality

/-!
# Residues by substitution and geometric sums

A substitution state (`SSt`) binds summed labels to label expressions (`LX`) in the remaining
ones, and carries nodes, divisibility constraints and a constant. A delta step sums out a label
that a binder, splitter, Z spider, wire or constraint fixes; a geometric step sums out a label
shared by exactly two Fourier boxes by `Σ_j u^{j a} = N [N ∣ a]` and adds that constraint.
An X step replaces an X spider with zero phases by its constraint the same way, and a bundled X
step copies of one with one output and no inputs (`.Bun m .X`) by `d ^ mult m ∣ x`; `sym_dstepU`
is a delta step whose bindings read the boundary labels from `σ`. `sym_final` contracts the
remaining labels with residue tables. `prime_lucas` proves the residue prime by Lucas's test.
-/

namespace ArchytasZX

open Finset

/-- Label expressions. -/
inductive LX where
  | v : ℕ → LX
  | c : ℕ → LX
  | add : LX → LX → LX
  | mul : ℕ → LX → LX
  | div : LX → ℕ → LX
  | mod : LX → ℕ → LX
  | neg : LX → ℕ → LX
  deriving DecidableEq, Repr

/-- `(n - a % n) % n`. -/
def negN (n a : ℕ) : ℕ := (n - a % n) % n

/-- An expression's value at an assignment. -/
def LX.eval (τ : ℕ → ℕ) : LX → ℕ
  | .v x => τ x
  | .c k => k
  | .add a b => a.eval τ + b.eval τ
  | .mul k a => k * a.eval τ
  | .div a k => a.eval τ / k
  | .mod a k => a.eval τ % k
  | .neg a n => negN n (a.eval τ)

/-- The labels an expression reads. -/
def LX.vars : LX → List ℕ
  | .v x => [x]
  | .c _ => []
  | .add a b => a.vars ++ b.vars
  | .mul _ a => a.vars
  | .div a _ => a.vars
  | .mod a _ => a.vars
  | .neg a _ => a.vars

/-- `l` replaced by `r`. -/
def LX.subst : LX → ℕ → LX → LX
  | .v x, l, r => if x = l then r else .v x
  | .c k, _, _ => .c k
  | .add a b, l, r => .add (a.subst l r) (b.subst l r)
  | .mul k a, l, r => .mul k (a.subst l r)
  | .div a k, l, r => .div (a.subst l r) k
  | .mod a k, l, r => .mod (a.subst l r) k
  | .neg a n, l, r => .neg (a.subst l r) n

/-- An upper bound of the value when each label `x` is below `D x`. -/
def LX.ub (D : ℕ → ℕ) : LX → ℕ
  | .v x => D x - 1
  | .c k => k
  | .add a b => a.ub D + b.ub D
  | .mul k a => k * a.ub D
  | .div a k => a.ub D / k
  | .mod a k => if k = 0 then a.ub D else k - 1
  | .neg _ n => n - 1

theorem LX.eval_subst (τ : ℕ → ℕ) (l : ℕ) (r : LX) (e : LX) :
    (e.subst l r).eval τ = e.eval (Function.update τ l (r.eval τ)) := by
  induction e with
  | v x =>
    by_cases h : x = l
    · subst h; simp [LX.subst, LX.eval]
    · simp [LX.subst, LX.eval, h, Function.update_apply]
  | c k => rfl
  | add a b iha ihb => simp [LX.subst, LX.eval, iha, ihb]
  | mul k a ih => simp [LX.subst, LX.eval, ih]
  | div a k ih => simp [LX.subst, LX.eval, ih]
  | mod a k ih => simp [LX.subst, LX.eval, ih]
  | neg a n ih => simp [LX.subst, LX.eval, ih]

theorem LX.eval_congr (τ τ' : ℕ → ℕ) (e : LX) (h : ∀ x ∈ e.vars, τ x = τ' x) :
    e.eval τ = e.eval τ' := by
  induction e with
  | v x => exact h x (by simp [LX.vars])
  | c k => rfl
  | add a b iha ihb =>
    simp only [LX.eval]
    rw [iha fun x hx => h x (by simp [LX.vars, hx]), ihb fun x hx => h x (by simp [LX.vars, hx])]
  | mul k a ih => simp only [LX.eval]; rw [ih fun x hx => h x (by simpa [LX.vars] using hx)]
  | div a k ih => simp only [LX.eval]; rw [ih fun x hx => h x (by simpa [LX.vars] using hx)]
  | mod a k ih => simp only [LX.eval]; rw [ih fun x hx => h x (by simpa [LX.vars] using hx)]
  | neg a n ih => simp only [LX.eval]; rw [ih fun x hx => h x (by simpa [LX.vars] using hx)]

theorem LX.eval_update (τ : ℕ → ℕ) (l j : ℕ) (e : LX) (h : l ∉ e.vars) :
    e.eval (Function.update τ l j) = e.eval τ :=
  e.eval_congr _ _ fun x hx => Function.update_of_ne (fun h' => h (by rw [← h']; exact hx)) _ _

theorem LX.eval_le_ub (D : ℕ → ℕ) (τ : ℕ → ℕ) (e : LX) (h : ∀ x ∈ e.vars, τ x < D x) :
    e.eval τ ≤ e.ub D := by
  induction e with
  | v x => have := h x (by simp [LX.vars]); simp only [LX.eval, LX.ub]; omega
  | c k => exact le_refl _
  | add a b iha ihb =>
    exact Nat.add_le_add (iha fun x hx => h x (by simp [LX.vars, hx]))
      (ihb fun x hx => h x (by simp [LX.vars, hx]))
  | mul k a ih => exact Nat.mul_le_mul_left _ (ih fun x hx => h x (by simpa [LX.vars] using hx))
  | div a k ih => exact Nat.div_le_div_right (ih fun x hx => h x (by simpa [LX.vars] using hx))
  | mod a k ih =>
    simp only [LX.eval, LX.ub]
    split_ifs with hk
    · subst hk; rw [Nat.mod_zero]; exact ih fun x hx => h x (by simpa [LX.vars] using hx)
    · have := Nat.mod_lt (a.eval τ) (Nat.pos_of_ne_zero hk); omega
  | neg a n ih =>
    simp only [LX.eval, LX.ub, negN]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have := Nat.mod_lt (n - a.eval τ % n) hn; omega

/-- `e / k` (`q`) or `e % k`, read off when `e` is below `k` or is `k * a + b` with `b` below
`k`. -/
def LX.dmd (D : ℕ → ℕ) (q : Bool) (e : LX) (k : ℕ) : LX :=
  if 0 < k ∧ e.ub D < k then (if q then .c 0 else e)
  else match e with
    | .add (.mul t a) b =>
      if t = k ∧ 0 < k ∧ b.ub D < k then (if q then a else b)
      else if q then .div e k else .mod e k
    | _ => if q then .div e k else .mod e k

/-- Each division and remainder of `e`, inner ones first, through `LX.dmd`. -/
def LX.sdm (D : ℕ → ℕ) : LX → LX
  | .v x => .v x
  | .c k => .c k
  | .add a b => .add (a.sdm D) (b.sdm D)
  | .mul k a => .mul k (a.sdm D)
  | .div a k => LX.dmd D true (a.sdm D) k
  | .mod a k => LX.dmd D false (a.sdm D) k
  | .neg a n => .neg (a.sdm D) n

theorem LX.dmd_vars (D : ℕ → ℕ) (q : Bool) (e : LX) (k x : ℕ)
    (hx : x ∈ (LX.dmd D q e k).vars) : x ∈ e.vars := by
  unfold LX.dmd at hx
  by_cases h1 : 0 < k ∧ e.ub D < k
  · rw [if_pos h1] at hx; cases q <;> simp_all [LX.vars]
  · rw [if_neg h1] at hx
    split at hx
    · rename_i t a b
      by_cases h2 : t = k ∧ 0 < k ∧ b.ub D < k
      · rw [if_pos h2] at hx; cases q <;> simp_all [LX.vars]
      · rw [if_neg h2] at hx; cases q <;> simp_all [LX.vars]
    · cases q <;> simp_all [LX.vars]

theorem LX.sdm_vars (D : ℕ → ℕ) (x : ℕ) : ∀ e : LX, x ∈ (e.sdm D).vars → x ∈ e.vars
  | .v _, h => h
  | .c _, h => h
  | .add a b, h => by
    simp only [LX.sdm, LX.vars, List.mem_append] at h ⊢
    exact h.imp (LX.sdm_vars D x a) (LX.sdm_vars D x b)
  | .mul _ a, h => by simp only [LX.sdm, LX.vars] at h ⊢; exact LX.sdm_vars D x a h
  | .div a _, h => by
    simp only [LX.sdm, LX.vars] at h ⊢; exact LX.sdm_vars D x a (LX.dmd_vars D _ _ _ x h)
  | .mod a _, h => by
    simp only [LX.sdm, LX.vars] at h ⊢; exact LX.sdm_vars D x a (LX.dmd_vars D _ _ _ x h)
  | .neg a _, h => by simp only [LX.sdm, LX.vars] at h ⊢; exact LX.sdm_vars D x a h

theorem LX.dmd_eval (D : ℕ → ℕ) (τ : ℕ → ℕ) (q : Bool) (e : LX) (k : ℕ)
    (h : ∀ x ∈ e.vars, τ x < D x) :
    (LX.dmd D q e k).eval τ = if q then e.eval τ / k else e.eval τ % k := by
  have hle := LX.eval_le_ub D τ e h
  unfold LX.dmd
  by_cases h1 : 0 < k ∧ e.ub D < k
  · rw [if_pos h1]
    obtain ⟨_, hu⟩ := h1
    have hl : e.eval τ < k := by omega
    cases q <;> simp [LX.eval, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
  · rw [if_neg h1]
    split
    · rename_i t a b
      by_cases h2 : t = k ∧ 0 < k ∧ b.ub D < k
      · rw [if_pos h2]
        obtain ⟨rfl, hk, hb⟩ := h2
        have hbl : b.eval τ < t := lt_of_le_of_lt
          (LX.eval_le_ub D τ b fun x hx => h x (by simp [LX.vars, hx])) hb
        cases q
        · simp only [LX.eval, Bool.false_eq_true, if_false]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbl]
        · simp only [LX.eval, if_true]
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hbl, Nat.add_zero]
      · rw [if_neg h2]; cases q <;> rfl
    · cases q <;> rfl

theorem LX.sdm_eval (D : ℕ → ℕ) (τ : ℕ → ℕ) :
    ∀ e : LX, (∀ x ∈ e.vars, τ x < D x) → (e.sdm D).eval τ = e.eval τ
  | .v _, _ => rfl
  | .c _, _ => rfl
  | .add a b, h => by
    simp only [LX.sdm, LX.eval]
    rw [LX.sdm_eval D τ a fun x hx => h x (by simp [LX.vars, hx]),
      LX.sdm_eval D τ b fun x hx => h x (by simp [LX.vars, hx])]
  | .mul _ a, h => by
    simp only [LX.sdm, LX.eval]
    rw [LX.sdm_eval D τ a fun x hx => h x (by simpa [LX.vars] using hx)]
  | .div a k, h => by
    have ha : ∀ x ∈ a.vars, τ x < D x := fun x hx => h x (by simpa [LX.vars] using hx)
    simp only [LX.sdm, LX.eval]
    rw [LX.dmd_eval D τ true _ k fun x hx => ha x (LX.sdm_vars D x a hx), LX.sdm_eval D τ a ha]
    rfl
  | .mod a k, h => by
    have ha : ∀ x ∈ a.vars, τ x < D x := fun x hx => h x (by simpa [LX.vars] using hx)
    simp only [LX.sdm, LX.eval]
    rw [LX.dmd_eval D τ false _ k fun x hx => ha x (LX.sdm_vars D x a hx), LX.sdm_eval D τ a ha]
    rfl
  | .neg a _, h => by
    simp only [LX.sdm, LX.eval]
    rw [LX.sdm_eval D τ a fun x hx => h x (by simpa [LX.vars] using hx)]

theorem negN_lt (n a : ℕ) (hn : 0 < n) : negN n a < n := Nat.mod_lt _ hn

theorem add_negN (n a : ℕ) (hn : 0 < n) : (a + negN n a) % n = 0 := by
  unfold negN
  have ha := Nat.mod_lt a hn
  rw [Nat.add_mod, Nat.mod_mod]
  rcases Nat.eq_zero_or_pos (a % n) with h0 | h0
  · rw [h0]; simp
  · rw [Nat.mod_eq_of_lt (show n - a % n < n by omega), show a % n + (n - a % n) = n by omega,
      Nat.mod_self]

theorem eq_negN (n a x : ℕ) (hx : x < n) (h : (x + a) % n = 0) : x = negN n a := by
  have hn : 0 < n := by omega
  have h1 : (x + a) % n = (negN n a + a) % n := by
    rw [h, add_comm (negN n a), add_negN n a hn]
  have h2 : x % n = negN n a % n := Nat.ModEq.add_right_cancel' a h1
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (negN_lt n a hn)] at h2

theorem negN_negN (n x : ℕ) (hx : x < n) : negN n (negN n x) = x := by
  have hn : 0 < n := by omega
  symm
  exact eq_negN n _ x hx (add_negN n x hn)

/-! ## Normalised expressions -/

/-- `a + b`, constants folded. -/
def LX.sadd (a b : LX) : LX :=
  match a, b with
  | .c x, .c y => .c (x + y)
  | .c 0, b => b
  | a, .c 0 => a
  | a, b => .add a b

/-- `k * a`, constants folded. -/
def LX.smul (k : ℕ) (a : LX) : LX :=
  match a with
  | .c x => .c (k * x)
  | a => .mul k a

/-- `negN n a`, constants folded. -/
def LX.sneg (a : LX) (n : ℕ) : LX :=
  match a with
  | .c x => .c (negN n x)
  | a => .neg a n

/-- `a % k`, constants folded. -/
def LX.smod0 (a : LX) (k : ℕ) : LX :=
  match a with
  | .c x => .c (x % k)
  | a => .mod a k

/-- `a % k`, constants folded and multiples of `k` dropped. -/
def LX.smod (a : LX) (k : ℕ) : LX :=
  match a with
  | .c x => .c (x % k)
  | .mod x k' => if k' = k then .mod x k' else .mod (.mod x k') k
  | .add (.mul m x) r => if m = k then LX.smod0 r k else .mod (.add (.mul m x) r) k
  | .add r (.mul m x) => if m = k then LX.smod0 r k else .mod (.add r (.mul m x)) k
  | a => .mod a k

/-- `a / k`, constants folded and `(x % k) / k` zero. -/
def LX.sdiv0 (a : LX) (k : ℕ) : LX :=
  match a with
  | .c x => .c (x / k)
  | .mod x k' => if k' = k ∧ 0 < k then .c 0 else .div (.mod x k') k
  | a => .div a k

/-- `a / k`, constants folded and multiples of `k` divided out. -/
def LX.sdiv (a : LX) (k : ℕ) : LX :=
  match a with
  | .c x => .c (x / k)
  | .mod x k' => if k' = k ∧ 0 < k then .c 0 else .div (.mod x k') k
  | .add (.mul m x) r =>
    if m = k ∧ 0 < k then LX.sadd x (LX.sdiv0 r k) else .div (.add (.mul m x) r) k
  | .add r (.mul m x) =>
    if m = k ∧ 0 < k then LX.sadd (LX.sdiv0 r k) x else .div (.add r (.mul m x)) k
  | a => .div a k

/-- The expression with each label of `U` replaced by its value in `σ`, simplified bottom up. -/
def LX.norm (U : List ℕ) (σ : ℕ → ℕ) : LX → LX
  | .v x => if U.contains x then .c (σ x) else .v x
  | .c k => .c k
  | .add a b => LX.sadd (a.norm U σ) (b.norm U σ)
  | .mul k a => LX.smul k (a.norm U σ)
  | .div a k => LX.sdiv (a.norm U σ) k
  | .mod a k => LX.smod (a.norm U σ) k
  | .neg a n => LX.sneg (a.norm U σ) n

theorem LX.sadd_eval (τ : ℕ → ℕ) (a b : LX) : (LX.sadd a b).eval τ = a.eval τ + b.eval τ := by
  unfold LX.sadd; split <;> simp [LX.eval]

theorem LX.smul_eval (τ : ℕ → ℕ) (k : ℕ) (a : LX) : (LX.smul k a).eval τ = k * a.eval τ := by
  unfold LX.smul; split <;> simp [LX.eval]

theorem LX.sneg_eval (τ : ℕ → ℕ) (a : LX) (n : ℕ) : (LX.sneg a n).eval τ = negN n (a.eval τ) := by
  unfold LX.sneg; split <;> simp [LX.eval]

theorem LX.smod0_eval (τ : ℕ → ℕ) (a : LX) (k : ℕ) : (LX.smod0 a k).eval τ = a.eval τ % k := by
  unfold LX.smod0; split <;> simp [LX.eval]

theorem LX.smod_eval (τ : ℕ → ℕ) (a : LX) (k : ℕ) : (LX.smod a k).eval τ = a.eval τ % k := by
  unfold LX.smod
  split
  · simp [LX.eval]
  · split_ifs with h
    · subst h; simp [LX.eval, Nat.mod_mod]
    · rfl
  · split_ifs with h
    · subst h; simp [LX.smod0_eval, LX.eval, Nat.mul_add_mod]
    · rfl
  · split_ifs with h
    · subst h; simp [LX.smod0_eval, LX.eval, Nat.add_mul_mod_self_left]
    · rfl
  · rfl

theorem LX.sdiv0_eval (τ : ℕ → ℕ) (a : LX) (k : ℕ) : (LX.sdiv0 a k).eval τ = a.eval τ / k := by
  unfold LX.sdiv0
  split
  · simp [LX.eval]
  · split_ifs with h
    · obtain ⟨rfl, hk⟩ := h
      simp [LX.eval, Nat.div_eq_of_lt (Nat.mod_lt _ hk)]
    · rfl
  · rfl

theorem LX.sdiv_eval (τ : ℕ → ℕ) (a : LX) (k : ℕ) : (LX.sdiv a k).eval τ = a.eval τ / k := by
  unfold LX.sdiv
  split
  · simp [LX.eval]
  · split_ifs with h
    · obtain ⟨rfl, hk⟩ := h
      simp [LX.eval, Nat.div_eq_of_lt (Nat.mod_lt _ hk)]
    · rfl
  · split_ifs with h
    · obtain ⟨rfl, hk⟩ := h
      simp [LX.sadd_eval, LX.sdiv0_eval, LX.eval, Nat.mul_add_div hk]
    · rfl
  · split_ifs with h
    · obtain ⟨rfl, hk⟩ := h
      simp [LX.sadd_eval, LX.sdiv0_eval, LX.eval, Nat.add_mul_div_left _ _ hk]
    · rfl
  · rfl

theorem LX.norm_eval (U : List ℕ) (σ τ : ℕ → ℕ) (e : LX) :
    (e.norm U σ).eval τ = e.eval (pin U σ τ) := by
  induction e with
  | v x =>
    simp only [LX.norm, LX.eval, pin]
    split_ifs <;> rfl
  | c k => rfl
  | add a b iha ihb => simp [LX.norm, LX.sadd_eval, LX.eval, iha, ihb]
  | mul k a ih => simp [LX.norm, LX.smul_eval, LX.eval, ih]
  | div a k ih => simp [LX.norm, LX.sdiv_eval, LX.eval, ih]
  | mod a k ih => simp [LX.norm, LX.smod_eval, LX.eval, ih]
  | neg a n ih => simp [LX.norm, LX.sneg_eval, LX.eval, ih]

theorem LX.norm_agree (U : List ℕ) (σ τ ρ : ℕ → ℕ) (sc : List ℕ) (e : LX)
    (hv : ∀ y ∈ (e.norm U σ).vars, y ∈ sc) (hρ : ∀ y ∈ sc, ρ y = τ y)
    (hU : ∀ y ∈ U, τ y = σ y) : e.eval τ = (e.norm U σ).eval ρ := by
  rw [LX.eval_congr ρ τ _ fun y hy => hρ y (hv y hy), LX.norm_eval]
  apply LX.eval_congr
  intro y _
  unfold pin
  split_ifs with h
  · exact hU y (by simpa using h)
  · rfl

/-! ## Bindings -/

/-- The expression bound to `x`. -/
def blook : List (ℕ × LX) → ℕ → Option LX
  | [], _ => none
  | (a, e) :: t, x => if a = x then some e else blook t x

/-- A label's expression under bindings. -/
def texpr (bs : List (ℕ × LX)) (x : ℕ) : LX := (blook bs x).getD (.v x)

/-- A label's value under bindings. -/
def tval (bs : List (ℕ × LX)) (τ : ℕ → ℕ) (x : ℕ) : ℕ := (texpr bs x).eval τ

/-- Bindings with `l` replaced by `r`. -/
def bsubst (l : ℕ) (r : LX) (bs : List (ℕ × LX)) : List (ℕ × LX) :=
  bs.map fun b => (b.1, b.2.subst l r)

theorem blook_bsubst (l : ℕ) (r : LX) (x : ℕ) :
    ∀ bs : List (ℕ × LX), blook (bsubst l r bs) x = (blook bs x).map (fun e => e.subst l r)
  | [] => rfl
  | (a, e) :: t => by
    simp only [bsubst, List.map_cons, blook]
    split_ifs
    · rfl
    · exact blook_bsubst l r x t

theorem tval_nil (τ : ℕ → ℕ) : tval [] τ = τ := by
  funext x; rfl

theorem tval_step (bs : List (ℕ × LX)) (l : ℕ) (e : LX) (hl : blook bs l = none)
    (τ : ℕ → ℕ) :
    tval ((l, e) :: bsubst l e bs) τ = tval bs (Function.update τ l (e.eval τ)) := by
  funext x
  unfold tval texpr
  simp only [blook]
  by_cases hx : l = x
  · subst hx; simp [hl, LX.eval]
  · rw [if_neg hx, blook_bsubst]
    cases h : blook bs x with
    | none => simp [LX.eval, Function.update_of_ne (Ne.symm hx)]
    | some e' => simp [LX.eval_subst]

/-! ## States -/

/-- Bindings, nodes, divisibility constraints and a constant. -/
structure SSt where
  bs : List (ℕ × LX)
  ns : List Node
  cs : List (ℕ × LX)
  c : ℕ
  deriving DecidableEq, Repr

/-- A constraint's value: `1` when `N` divides the expression. -/
def cval (p : ℕ) (q : ℕ × LX) (τ : ℕ → ℕ) : ZMod p := if q.1 ∣ q.2.eval τ then 1 else 0

/-- A state's value at an assignment of the summed labels. -/
def sval (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ) (st : SSt)
    (τ : ℕ → ℕ) : ZMod p :=
  (st.c : ZMod p) * (st.ns.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod *
    (st.cs.map fun q => cval p q τ).prod

/-- A node's nlegs. -/
def nlegs (n : Node) : List ℕ := n.outs ++ n.ins

/-- Some leg expression of `n` reads `l`. -/
def nmen (bs : List (ℕ × LX)) (l : ℕ) (n : Node) : Bool :=
  (nlegs n).any fun x => (texpr bs x).vars.contains l

theorem node_frame (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (bs : List (ℕ × LX)) (l j : ℕ) (n : Node) (h : nmen bs l n = false) (τ : ℕ → ℕ) :
    valW S M P C (tval bs (Function.update τ l j)) n = valW S M P C (tval bs τ) n := by
  apply valW_congr
  intro x hx
  simp only [nmen, List.any_eq_false, List.contains_iff_mem, Bool.not_eq_true] at h
  have : l ∉ (texpr bs x).vars := by
    have := h x (by simpa [nlegs] using hx); simpa using this
  exact LX.eval_update τ l j _ this

/-- `l` and every label bound to an expression reading `l`. -/
def kmen (bs : List (ℕ × LX)) (l : ℕ) : List ℕ :=
  l :: (bs.filter fun b => b.2.vars.contains l).map Prod.fst

/-- No leg of a node of `ns` is in `kmen bs l`. -/
def nfree (bs : List (ℕ × LX)) (l : ℕ) (ns : List Node) : Bool :=
  ns.all fun n => (nlegs n).all fun x => !(kmen bs l).contains x

theorem texpr_kmen (l x : ℕ) : ∀ bs : List (ℕ × LX), x ∉ kmen bs l → l ∉ (texpr bs x).vars
  | [], h => by
    have hx : x ≠ l := fun e => h (by simp [kmen, e])
    simp only [texpr, blook, Option.getD_none, LX.vars, List.mem_singleton]
    exact fun e => hx e.symm
  | (a, e) :: t, h => by
    have ht : x ∉ kmen t l := by
      intro hx
      apply h
      simp only [kmen, List.mem_cons, List.mem_map, List.mem_filter] at hx ⊢
      rcases hx with hx | ⟨b, ⟨hb, hv⟩, hbx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨b, ⟨Or.inr hb, hv⟩, hbx⟩
    by_cases hax : a = x
    · subst hax
      have hb : texpr ((a, e) :: t) a = e := by simp [texpr, blook]
      rw [hb]
      intro hl
      apply h
      simp only [kmen, List.mem_cons, List.mem_map, List.mem_filter]
      exact Or.inr ⟨(a, e), ⟨by simp, by simpa using hl⟩, rfl⟩
    · have hb : texpr ((a, e) :: t) x = texpr t x := by simp [texpr, blook, hax]
      rw [hb]
      exact texpr_kmen l x t ht

theorem nfree_nmen (bs : List (ℕ × LX)) (l : ℕ) (ns : List Node) (h : nfree bs l ns = true) :
    ∀ n ∈ ns, nmen bs l n = false := by
  intro n hn
  have h1 := List.all_eq_true.1 h n hn
  simp only [nmen, List.any_eq_false]
  intro x hx
  have h2 := List.all_eq_true.1 h1 x hx
  have hk : x ∉ kmen bs l := by simpa using h2
  simpa using texpr_kmen l x bs hk

/-- `K` is `kmen bs l` and no leg of a node of `ns` is in `K`. -/
def nfreeK (bs : List (ℕ × LX)) (l : ℕ) (K : List ℕ) (ns : List Node) : Bool :=
  kmen bs l == K && ns.all fun n => (nlegs n).all fun x => !K.contains x

theorem nfreeK_nmen (bs : List (ℕ × LX)) (l : ℕ) (K : List ℕ) (ns : List Node)
    (h : nfreeK bs l K ns = true) : ∀ n ∈ ns, nmen bs l n = false := by
  simp only [nfreeK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  exact nfree_nmen bs l ns h

theorem cons_frame (p : ℕ) (q : ℕ × LX) (l j : ℕ) (h : q.2.vars.contains l = false)
    (τ : ℕ → ℕ) : cval p q (Function.update τ l j) = cval p q τ := by
  unfold cval
  rw [LX.eval_update τ l j _ (by simpa using h)]

/-! ## Delta steps -/

/-- Where a delta step reads its relation: a Z spider through two of its nlegs, a binder or
splitter through one leg, or a constraint. -/
inductive Src where
  | zz : Node → ℕ → ℕ → Src
  | bs : Node → ℕ → Src
  | cn : ℕ × LX → Src
  deriving DecidableEq, Repr

/-- Two leg expressions of copies of a Z spider in one box, each mod `d ^ mult m`. -/
def spairB (S : Shape) (bs : List (ℕ × LX)) (n : Node) (x y : ℕ) : Option (LX × LX) :=
  match n.kind with
  | .Bun m .Z =>
    if x ∈ nlegs n ∧ y ∈ nlegs n then
      some (.mod (texpr bs x) (S.dimv n.dim ^ S.mult m),
        .mod (texpr bs y) (S.dimv n.dim ^ S.mult m))
    else none
  | _ => none

/-- A source node's leg expression and the expression it equals when the node is nonzero. -/
def spair (S : Shape) (bs : List (ℕ × LX)) : Src → Option (LX × LX)
  | .zz n x y => if n.kind = .Z ∧ x ∈ nlegs n ∧ y ∈ nlegs n then some (texpr bs x, texpr bs y)
      else spairB S bs n x y
  | .bs n pos =>
    match n.kind, n.outs, n.ins, pos with
    | .B, [k], [a, b], 0 =>
      some (texpr bs k, .add (.mul (S.dimv n.ph) (texpr bs a)) (texpr bs b))
    | .B, [k], [a, _], 1 => some (texpr bs a, .div (texpr bs k) (S.dimv n.ph))
    | .B, [k], [_, b], 2 => some (texpr bs b, .mod (texpr bs k) (S.dimv n.ph))
    | .S, [a, b], [k], 2 =>
      some (texpr bs k, .add (.mul (S.dimv n.ph) (texpr bs a)) (texpr bs b))
    | .S, [a, _], [k], 0 => some (texpr bs a, .div (texpr bs k) (S.dimv n.ph))
    | .S, [_, b], [k], 1 => some (texpr bs b, .mod (texpr bs k) (S.dimv n.ph))
    | _, _, _, _ => none
  | .cn _ => none

/-- The value of `l` from a leg expression and the expression it equals. -/
def solveP (D : ℕ → ℕ) (l : ℕ) : Option (LX × LX) → Option LX
  | some (.v x, t) => if x = l then some t else none
  | some (.neg (.v x) n, t) => if x = l ∧ n = D l then some (.neg t n) else none
  | some (.mod (.v x) n, t) => if x = l ∧ n = D l then some t else none
  | _ => none

/-- The value `l` takes where a constraint `N ∣ a + b` holds, `a` reading `l`. -/
def csolve (D : ℕ → ℕ) (l N : ℕ) : LX → LX → Option LX
  | .v x, b => if x = l ∧ N = D l then some (.neg b N) else none
  | .neg (.v x) n, b => if x = l ∧ n = N ∧ N = D l then some (.mod b N) else none
  | _, _ => none

/-- `(c, r)` with `e = c * l + r`, `r` built from the parts of `e` not linear in `l`. -/
def LX.lin (l : ℕ) : LX → ℕ × LX
  | .v x => if x = l then (1, .c 0) else (0, .v x)
  | .add a b => ((a.lin l).1 + (b.lin l).1, LX.sadd (a.lin l).2 (b.lin l).2)
  | .mul k a => (k * (a.lin l).1, LX.smul k (a.lin l).2)
  | e => (0, e)

/-- The extended Euclidean algorithm on `r₀, r₁` with Bézout coefficients mod `N`, `f` steps at
most. -/
def ninvGo (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s₀, _ => s₀
  | f + 1, r₀, r₁, s₀, s₁ =>
    if r₁ = 0 then s₀ else ninvGo N f r₁ (r₀ % r₁) s₁ ((s₀ + r₀ / r₁ * (N - s₁)) % N)

/-- `k` with `c * k + 1 ≡ 0` mod `N` when `c` is a unit mod `N`. -/
def ninv (N c : ℕ) : ℕ := (N - ninvGo N (N + 1) (c % N) N (1 % N) 0) % N

/-- The value `l` takes where `N ∣ e` holds, `e` linear in `l` with a unit coefficient mod
`N`. -/
def gsolve (D : ℕ → ℕ) (l N : ℕ) (e : LX) : Option LX :=
  if N = D l ∧ ((e.lin l).1 * ninv N (e.lin l).1 + 1) % N = 0 then
    some (if ninv N (e.lin l).1 = 1 then .mod (e.lin l).2 N
      else .mod (.mul (ninv N (e.lin l).1) (e.lin l).2) N)
  else none

/-- The value `l` takes where the source is nonzero. -/
def solve (S : Shape) (D : ℕ → ℕ) (bs : List (ℕ × LX)) (l : ℕ) : Src → Option LX
  | .cn (N, .add a b) => ((csolve D l N a b).orElse fun _ => csolve D l N b a).orElse
      fun _ => gsolve D l N (.add a b)
  | .cn (N, .v x) => csolve D l N (.v x) (.c 0)
  | .cn (N, e) => gsolve D l N e
  | .zz n x y => solveP D l (spair S bs (.zz n x y))
  | .bs n pos => solveP D l (spair S bs (.bs n pos))

/-- `solve` with a split or bundle source's value through `LX.sdm`, when it reads only labels of
`V` other than `l`. -/
def solveD (S : Shape) (D : ℕ → ℕ) (V : List ℕ) (bs : List (ℕ × LX)) (l : ℕ) (src : Src) :
    Option LX :=
  match src, solve S D bs l src with
  | .bs _ _, some e =>
    if e.vars.all (fun x => V.contains x) && !e.vars.contains l then some (e.sdm D) else none
  | _, r => r

theorem solveD_eq (S : Shape) (D : ℕ → ℕ) (V : List ℕ) (bs : List (ℕ × LX)) (l : ℕ)
    (src : Src) (e : LX) (h : solveD S D V bs l src = some e) :
    ∃ e₀, solve S D bs l src = some e₀ ∧
      ((∀ x ∈ e₀.vars, x ∈ V ∧ x ≠ l) ∧ e = e₀.sdm D ∨ e = e₀) := by
  unfold solveD at h
  split at h
  · rename_i e₀ h₀
    refine ⟨e₀, h₀, ?_⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.1 hc
    have hV : ∀ x ∈ e₀.vars, x ∈ V := by simpa using hA
    have hl : l ∉ e₀.vars := by simpa using hB
    exact Or.inl ⟨fun x hx => ⟨hV x hx, fun hxl => hl (hxl ▸ hx)⟩, h.symm⟩
  · rename_i r _
    exact ⟨e, h, Or.inr rfl⟩

/-- A source's factor in a state's value. -/
def sfac (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (bs : List (ℕ × LX)) (τ : ℕ → ℕ) : Src → ZMod p
  | .zz n _ _ => tmv p w (valW S M P C (tval bs τ) n)
  | .bs n _ => tmv p w (valW S M P C (tval bs τ) n)
  | .cn q => cval p q τ

theorem tmv_tc_zero (p w : ℕ) : tmv p w (tc 0) = 0 := by simp [tmv, tc]

theorem tZT_eq (Pk : ℕ → ℕ × List ℤ) (d : ℕ) (vs : List ℕ) (p w : ℕ)
    (h : tmv p w (tZT Pk d vs) ≠ 0) : ∃ k, ∀ v ∈ vs, v = k := by
  by_contra hne
  push_neg at hne
  apply h
  unfold tZT
  rw [tmv_flatMap]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, hv, hvk⟩ := hne k
  have : vs.all (· == k) = false := by
    rw [Bool.eq_false_iff]; intro h'
    exact hvk (by simpa using List.all_eq_true.1 h' v hv)
  simp [this, tmv]

theorem bs_rel (k a b t : ℕ) (hb : b < t) (hk : k = a * t + b) :
    k = t * a + b ∧ a = k / t ∧ b = k % t := by
  have ht : 0 < t := by omega
  refine ⟨by rw [hk]; ring, ?_, ?_⟩
  · rw [hk, add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hb, zero_add]
  · rw [hk, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem valB_ne (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (k a b dim ph : ℕ)
    (hv : tmv p w (valW S M P C τ ⟨.B, [k], [a, b], dim, ph⟩) ≠ 0) :
    τ b < S.dimv ph ∧ τ k = τ a * S.dimv ph + τ b := by
  simp only [valW, isBS, valBS, List.map_cons, List.map_nil, beq_self_eq_true, Bool.true_or,
    ite_true] at hv
  split_ifs at hv with hc
  · exact ⟨hc.2.1, hc.2.2⟩
  · exact absurd (tmv_tc_zero p w) hv

theorem valS_ne (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (k a b dim ph : ℕ)
    (hv : tmv p w (valW S M P C τ ⟨.S, [a, b], [k], dim, ph⟩) ≠ 0) :
    τ b < S.dimv ph ∧ τ k = τ a * S.dimv ph + τ b := by
  simp only [valW, isBS, valBS, List.map_cons, List.map_nil, beq_self_eq_true, Bool.or_true,
    ite_true] at hv
  split_ifs at hv with hc
  · exact ⟨hc.2.1, hc.2.2⟩
  · exact absurd (tmv_tc_zero p w) hv

theorem mod_pow_of_digit (d : ℕ) :
    ∀ (m x y : ℕ), (∀ i < m, digit d i x = digit d i y) → x % d ^ m = y % d ^ m
  | 0, x, y, _ => by rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | m + 1, x, y, h => by
    have h0 : x % d = y % d := by simpa [digit] using h 0 (Nat.succ_pos m)
    have hs : x / d % d ^ m = y / d % d ^ m := by
      apply mod_pow_of_digit d m
      intro i hi
      have := h (i + 1) (by omega)
      simpa only [digit, pow_succ', ← Nat.div_div_eq_div_mul] using this
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, h0, hs]

theorem tmv_foldr_ne (p w : ℕ) (f : ℕ → Terms) :
    ∀ (l : List ℕ), tmv p w ((l.map f).foldr tmul (tc 1)) ≠ 0 → ∀ i ∈ l, tmv p w (f i) ≠ 0
  | [], _, i, hi => by simp at hi
  | a :: l, h, i, hi => by
    simp only [List.map_cons, List.foldr_cons, tmv_mul] at h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact left_ne_zero_of_mul h
    · exact tmv_foldr_ne p w f l (right_ne_zero_of_mul h) i hi

theorem copyLegs_flat (mult : ℕ → ℕ) (d i : ℕ) :
    ∀ vs : List ℕ, copyLegs mult d i (List.replicate vs.length []) vs = vs.map (digit d i)
  | [] => rfl
  | v :: vs => by
    have := copyLegs_flat mult d i vs
    simp only [copyLegs, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.map_nil, List.prod_nil, pow_one, List.map_cons] at this ⊢
    rw [this]

theorem spairB_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (bs : List (ℕ × LX)) (n : Node) (x y : ℕ) (a t : LX)
    (h : spairB S bs n x y = some (a, t)) (τ : ℕ → ℕ)
    (hv : tmv p w (valW S M P C (tval bs τ) n) ≠ 0) : a.eval τ = t.eval τ := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  unfold spairB at h
  split at h
  · rename_i m hk
    simp only at hk
    subst hk
    split_ifs at h with hxy
    obtain ⟨hx, hy⟩ := hxy
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [LX.eval]
    apply mod_pow_of_digit
    intro i hi
    have hv' := tmv_foldr_ne p w _ _ hv i (List.mem_range.2 hi)
    have hz : tmv p w (tZT (P ph) (S.dimv dim)
        ((outs.map (tval bs τ)).map (digit (S.dimv dim) i) ++
          (ins.map (tval bs τ)).map (digit (S.dimv dim) i))) ≠ 0 := by
      have e1 := copyLegs_flat S.mult (S.dimv dim) i (outs.map (tval bs τ))
      have e2 := copyLegs_flat S.mult (S.dimv dim) i (ins.map (tval bs τ))
      rw [List.length_map] at e1 e2
      simpa only [tensorW, tensorT, Kind.outCs, Kind.inCs, List.length_map, e1, e2] using hv'
    obtain ⟨k, hk⟩ := tZT_eq _ _ _ p w hz
    have mem : ∀ z ∈ nlegs ⟨.Bun m .Z, outs, ins, dim, ph⟩,
        digit (S.dimv dim) i (tval bs τ z) ∈
          (outs.map (tval bs τ)).map (digit (S.dimv dim) i) ++
            (ins.map (tval bs τ)).map (digit (S.dimv dim) i) := by
      intro z hz'
      rw [← List.map_append, ← List.map_append]
      exact List.mem_map_of_mem (List.mem_map_of_mem (by simpa [nlegs] using hz'))
    show digit (S.dimv dim) i (tval bs τ x) = digit (S.dimv dim) i (tval bs τ y)
    rw [hk _ (mem x hx), hk _ (mem y hy)]
  · simp at h

theorem spair_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (bs : List (ℕ × LX)) (src : Src) (a t : LX) (h : spair S bs src = some (a, t))
    (τ : ℕ → ℕ) (hv : sfac S M P C p w bs τ src ≠ 0) : a.eval τ = t.eval τ := by
  cases src with
  | cn q => simp [spair] at h
  | zz n x y =>
    simp only [spair] at h
    split_ifs at h with hc
    swap
    · exact spairB_sound S M P C p w bs n x y a t h τ hv
    obtain ⟨hk, hx, hy⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨kind, outs, ins, dim, ph⟩ := n
    simp only at hk
    subst hk
    have hv' : tmv p w (tZT (P ph) (S.dimv dim)
        (outs.map (tval bs τ) ++ ins.map (tval bs τ))) ≠ 0 := hv
    obtain ⟨k, hk⟩ := tZT_eq _ _ _ p w hv'
    have hx' := hk (tval bs τ x)
      (by rw [← List.map_append]; exact List.mem_map_of_mem (by simpa [nlegs] using hx))
    have hy' := hk (tval bs τ y)
      (by rw [← List.map_append]; exact List.mem_map_of_mem (by simpa [nlegs] using hy))
    show tval bs τ x = tval bs τ y
    rw [hx', hy']
  | bs n pos =>
    obtain ⟨kind, outs, ins, dim, ph⟩ := n
    simp only [sfac] at hv
    simp only [spair] at h
    split at h
    all_goals
      try (simp only [reduceCtorEq] at h; done)
    all_goals
      first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl⟩ := h
           first
             | (obtain ⟨hb, hk⟩ := valB_ne S M P C p w _ _ _ _ _ _ hv
                have hr := bs_rel _ _ _ _ hb hk
                simp only [tval] at hr
                simp only [LX.eval]
                first | exact hr.1 | exact hr.2.1 | exact hr.2.2)
             | (obtain ⟨hb, hk⟩ := valS_ne S M P C p w _ _ _ _ _ _ hv
                have hr := bs_rel _ _ _ _ hb hk
                simp only [tval] at hr
                simp only [LX.eval]
                first | exact hr.1 | exact hr.2.1 | exact hr.2.2))
        | simp at h

theorem solveP_sound (D : ℕ → ℕ) (l : ℕ) (pr : Option (LX × LX)) (e : LX)
    (h : solveP D l pr = some e) (τ : ℕ → ℕ) (hl : τ l < D l)
    (hpr : ∀ a t, pr = some (a, t) → a.eval τ = t.eval τ) : τ l = e.eval τ := by
  unfold solveP at h
  split at h
  · rename_i x t
    split_ifs at h with hx
    simp only [Option.some.injEq] at h
    subst hx; subst h
    exact hpr _ _ rfl
  · rename_i x n t
    split_ifs at h with hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only [Option.some.injEq] at h
    subst h
    have := hpr _ _ rfl
    simp only [LX.eval] at this ⊢
    rw [← this, negN_negN _ _ hl]
  · rename_i x n t
    split_ifs at h with hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only [Option.some.injEq] at h
    subst h
    have := hpr _ _ rfl
    simp only [LX.eval] at this
    rw [← this, Nat.mod_eq_of_lt hl]
  · simp at h

theorem negN_case (n y b : ℕ) (hl : y < n) (hd : (negN n y + b) % n = 0) : y = b % n := by
  have hpos : 0 < n := by omega
  have h1 := eq_negN _ _ _ (negN_lt n y hpos) hd
  have h2 : negN n b = negN n (b % n) := by simp [negN, Nat.mod_mod]
  rw [← negN_negN n y hl, h1, h2, negN_negN _ _ (Nat.mod_lt _ hpos)]

theorem csolve_sound (D : ℕ → ℕ) (l N : ℕ) (a b e : LX) (h : csolve D l N a b = some e)
    (τ : ℕ → ℕ) (hl : τ l < D l) (hd : N ∣ a.eval τ + b.eval τ) : τ l = e.eval τ := by
  have hd' : (a.eval τ + b.eval τ) % N = 0 := Nat.mod_eq_zero_of_dvd hd
  cases a with
  | v x =>
    simp only [csolve] at h
    split_ifs at h with hc
    obtain ⟨hx, hN⟩ := hc
    simp only [Option.some.injEq] at h
    subst h hx
    simp only [LX.eval] at hd' ⊢
    rw [hN] at hd' ⊢
    exact eq_negN _ _ _ hl hd'
  | neg a' n =>
    cases a' with
    | v x =>
      simp only [csolve] at h
      split_ifs at h with hc
      obtain ⟨hx, hn, hN⟩ := hc
      simp only [Option.some.injEq] at h
      subst h hx hn
      simp only [LX.eval] at hd' ⊢
      rw [hN] at hd' ⊢
      exact negN_case _ _ _ hl hd'
    | _ => simp [csolve] at h
  | _ => simp [csolve] at h

theorem LX.lin_eval (τ : ℕ → ℕ) (l : ℕ) (e : LX) :
    e.eval τ = (e.lin l).1 * τ l + (e.lin l).2.eval τ := by
  induction e with
  | v x =>
    by_cases h : x = l
    · subst h; simp [LX.lin, LX.eval]
    · simp [LX.lin, LX.eval, h]
  | c k => simp [LX.lin, LX.eval]
  | add a b iha ihb =>
    simp only [LX.lin, LX.eval, LX.sadd_eval]
    rw [iha, ihb]; ring
  | mul k a ih =>
    simp only [LX.lin, LX.eval, LX.smul_eval]
    rw [ih]; ring
  | div a k _ => simp [LX.lin]
  | mod a k _ => simp [LX.lin]
  | neg a n _ => simp [LX.lin]

theorem lin_solve (N c k v R : ℕ) (hv : v < N) (hck : (c * k + 1) % N = 0)
    (hd : N ∣ c * v + R) : v = k * R % N := by
  have h1 : ((c * k + 1 : ℕ) : ZMod N) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hck)
  have h2 : ((c * v + R : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h3 : ((v : ℕ) : ZMod N) = ((k * R : ℕ) : ZMod N) := by
    push_cast at h1 h2 ⊢
    linear_combination (v : ZMod N) * h1 - (k : ZMod N) * h2
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
  rwa [Nat.mod_eq_of_lt hv] at h4

theorem gsolve_sound (D : ℕ → ℕ) (l N : ℕ) (e e' : LX) (h : gsolve D l N e = some e')
    (τ : ℕ → ℕ) (hl : τ l < D l) (hd : N ∣ e.eval τ) : τ l = e'.eval τ := by
  unfold gsolve at h
  split_ifs at h with hc h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · obtain ⟨hN, hck⟩ := hc
    rw [LX.lin_eval τ l e] at hd
    have := lin_solve N _ _ _ _ (by rw [hN]; exact hl) hck hd
    rw [h1, one_mul] at this
    simpa only [LX.eval] using this
  · obtain ⟨hN, hck⟩ := hc
    rw [LX.lin_eval τ l e] at hd
    simpa only [LX.eval] using lin_solve N _ _ _ _ (by rw [hN]; exact hl) hck hd

theorem solve_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (D : ℕ → ℕ) (bs : List (ℕ × LX)) (l : ℕ) (src : Src) (e : LX)
    (h : solve S D bs l src = some e) (τ : ℕ → ℕ) (hl : τ l < D l)
    (hv : sfac S M P C p w bs τ src ≠ 0) : τ l = e.eval τ := by
  cases src with
  | zz n x y =>
    exact solveP_sound D l _ e h τ hl fun a t hp =>
      spair_sound S M P C p w bs _ a t hp τ hv
  | bs n pos =>
    exact solveP_sound D l _ e h τ hl fun a t hp =>
      spair_sound S M P C p w bs _ a t hp τ hv
  | cn q =>
    obtain ⟨N, ex⟩ := q
    simp only [sfac, cval] at hv
    split_ifs at hv with hd
    · cases ex with
      | add a b =>
        have hd' : N ∣ a.eval τ + b.eval τ := by simpa only [LX.eval] using hd
        simp only [solve] at h
        cases h1 : csolve D l N a b with
        | some e' =>
          rw [h1] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h
          exact csolve_sound D l N a b _ h1 τ hl hd'
        | none =>
          cases h2 : csolve D l N b a with
          | some e' =>
            rw [h1, h2] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h
            exact csolve_sound D l N b a _ h2 τ hl (by rwa [add_comm])
          | none =>
            rw [h1, h2] at h; simp only [Option.orElse] at h
            exact gsolve_sound D l N _ e h τ hl hd
      | v x =>
        simp only [solve] at h
        exact csolve_sound D l N (.v x) (.c 0) _ h τ hl (by simpa [LX.eval] using hd)
      | c k => exact gsolve_sound D l N _ e (by simpa only [solve] using h) τ hl hd
      | mul k a => exact gsolve_sound D l N _ e (by simpa only [solve] using h) τ hl hd
      | div a k => exact gsolve_sound D l N _ e (by simpa only [solve] using h) τ hl hd
      | mod a k => exact gsolve_sound D l N _ e (by simpa only [solve] using h) τ hl hd
      | neg a n => exact gsolve_sound D l N _ e (by simpa only [solve] using h) τ hl hd
    · exact absurd rfl hv

/-- The source is among the state's factors. -/
def sin (st : SSt) : Src → Bool
  | .zz n _ _ => st.ns.contains n
  | .bs n _ => st.ns.contains n
  | .cn q => st.cs.contains q

theorem sval_zero (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (st : SSt) (src : Src) (h : sin st src = true) (τ : ℕ → ℕ)
    (h0 : sfac S M P C p w st.bs τ src = 0) : sval S M P C p w st τ = 0 := by
  unfold sval
  cases src with
  | zz n x y =>
    simp only [sin, List.contains_iff_mem] at h
    rw [List.prod_eq_zero (List.mem_map.2 ⟨n, h, h0⟩)]; ring
  | bs n pos =>
    simp only [sin, List.contains_iff_mem] at h
    rw [List.prod_eq_zero (List.mem_map.2 ⟨n, h, h0⟩)]; ring
  | cn q =>
    simp only [sin, List.contains_iff_mem] at h
    rw [List.prod_eq_zero (List.mem_map.2 ⟨q, h, h0⟩)]; ring

/-- An expression simplified by `LX.norm` with no label pinned. -/
def LX.nz (e : LX) : LX := e.norm [] fun _ => 0

theorem LX.nz_eval (τ : ℕ → ℕ) (e : LX) : e.nz.eval τ = e.eval τ := by
  rw [LX.nz, LX.norm_eval]
  congr 1

/-- Bindings with each expression simplified. -/
def bnz (bs : List (ℕ × LX)) : List (ℕ × LX) := bs.map fun b => (b.1, b.2.nz)

theorem blook_bnz (x : ℕ) :
    ∀ bs : List (ℕ × LX), blook (bnz bs) x = (blook bs x).map LX.nz
  | [] => rfl
  | (a, e) :: t => by
    simp only [bnz, List.map_cons, blook]
    split_ifs
    · rfl
    · exact blook_bnz x t

theorem tval_bnz (bs : List (ℕ × LX)) (τ : ℕ → ℕ) : tval (bnz bs) τ = tval bs τ := by
  funext x
  unfold tval texpr
  rw [blook_bnz]
  cases blook bs x <;> simp [LX.nz_eval]

/-- The state after binding `l` to `e`, its expressions simplified. -/
def dapply (l : ℕ) (e : LX) (st : SSt) : SSt :=
  ⟨bnz ((l, e) :: bsubst l e st.bs), st.ns, st.cs.map fun q => (q.1, (q.2.subst l e).nz), st.c⟩

/-- A delta step on `l` from `src` giving `e`, with `R` the summed and `U` the boundary
labels. -/
def dOK (S : Shape) (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (src : Src) (e : LX) :
    Bool :=
  R.contains l && blook st.bs l == none && sin st src &&
    solveD S D (R ++ U) st.bs l src == some e &&
    !e.vars.contains l && e.vars.all (fun x => R.contains x || U.contains x) &&
    decide (e.ub D < D l)

theorem dstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (src : Src) (e : LX)
    (h : dOK S D U R st l src e = true) (τ : ℕ → ℕ)
    (hτ : ∀ x, (x ∈ R ∨ x ∈ U) → x ≠ l → τ x < D x) :
    ∑ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      sval S M P C p w (dapply l e st) τ := by
  simp only [dOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hfree⟩, hin⟩, hsolve⟩, hnl⟩, hvars⟩, hub⟩ := h
  have hnl' : l ∉ e.vars := by simpa using hnl
  have hj0lt : e.eval τ < D l := by
    have := LX.eval_le_ub D τ e fun x hx => by
      have hxl : x ≠ l := fun h' => hnl' (h' ▸ hx)
      exact hτ x (hvars x hx) hxl
    omega
  rw [Finset.sum_eq_single (e.eval τ)]
  · have hT := tval_step st.bs l e hfree τ
    simp only [sval, dapply, tval_bnz, List.map_map, Function.comp_def, hT, cval, LX.nz_eval,
      LX.eval_subst]
  · intro j hj hne
    apply sval_zero S M P C p w st src hin
    by_contra hv
    obtain ⟨e₀, h₀, he⟩ := solveD_eq S D (R ++ U) st.bs l src e hsolve
    have := solve_sound S M P C p w D st.bs l src e₀ h₀ (Function.update τ l j)
      (by simpa using Finset.mem_range.1 hj) hv
    have he' : e₀.eval (Function.update τ l j) = e.eval (Function.update τ l j) := by
      rcases he with ⟨hv₀, rfl⟩ | rfl
      · refine (LX.sdm_eval D _ e₀ fun x hx => ?_).symm
        obtain ⟨hxV, hxl⟩ := hv₀ x hx
        rw [Function.update_of_ne hxl]
        exact hτ x (List.mem_append.1 hxV) hxl
      · rfl
    rw [he', Function.update_self, LX.eval_update τ l j e hnl'] at this
    exact hne this
  · intro h; exact absurd (Finset.mem_range.2 hj0lt) h

/-! ## Geometric steps -/

/-- The other leg expression of a Fourier box with one leg reading exactly `l`. -/
def fleg (bs : List (ℕ × LX)) (l : ℕ) (n : Node) : Option LX :=
  match n.kind, n.outs, n.ins with
  | .F, [o], [i] =>
    if texpr bs o = .v l ∧ !(texpr bs i).vars.contains l then some (texpr bs i)
    else if texpr bs i = .v l ∧ !(texpr bs o).vars.contains l then some (texpr bs o)
    else none
  | _, _, _ => none

theorem valF_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (o i dim ph : ℕ) :
    tmv p w (valW S M P C τ ⟨.F, [o], [i], dim, ph⟩) =
      (w : ZMod p) ^ (M / S.dimv dim * (τ o * τ i)) := by
  simp [valW, isBS, tensorW, tensorT, tmv]

theorem fleg_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (bs : List (ℕ × LX)) (l : ℕ) (n : Node) (X : LX) (h : fleg bs l n = some X)
    (τ : ℕ → ℕ) (j : ℕ) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) n) =
      ((w : ZMod p) ^ (M / S.dimv n.dim)) ^ (j * X.eval τ) := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  cases kind <;> try (simp [fleg] at h; done)
  rcases outs with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases ins with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
    try (simp [fleg] at h; done)
  unfold fleg at h
  dsimp only at h
  rw [valF_eq, ← pow_mul]
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h; subst h
    have ho : tval bs (Function.update τ l j) o = j := by
      simp [tval, h1.1, LX.eval]
    have hi : tval bs (Function.update τ l j) i = (texpr bs i).eval τ :=
      LX.eval_update τ l j _ (by simpa using h1.2)
    rw [ho, hi]
  · simp only [Option.some.injEq] at h; subst h
    have hi : tval bs (Function.update τ l j) i = j := by
      simp [tval, h2.1, LX.eval]
    have ho : tval bs (Function.update τ l j) o = (texpr bs o).eval τ :=
      LX.eval_update τ l j _ (by simpa using h2.2)
    rw [ho, hi, mul_comm ((texpr bs o).eval τ) j]

theorem geom_root (p N a : ℕ) [Fact p.Prime] (u : ZMod p) (hu : IsPrimitiveRoot u N)
    (hN : 0 < N) : ∑ j ∈ range N, u ^ (j * a) = if N ∣ a then (N : ZMod p) else 0 := by
  split_ifs with hd
  · have : u ^ a = 1 := (hu.pow_eq_one_iff_dvd a).2 hd
    simp [pow_mul', this]
  · have hne : u ^ a ≠ 1 := fun h => hd ((hu.pow_eq_one_iff_dvd a).1 h)
    have hgeom := geom_sum_mul (u ^ a) N
    have hN1 : (u ^ a) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu.pow_eq_one, one_pow]
    rw [hN1, sub_self] at hgeom
    have hsub : u ^ a - 1 ≠ 0 := sub_ne_zero.2 hne
    have := (mul_eq_zero.1 hgeom).resolve_right hsub
    simpa [pow_mul'] using this

/-- A geometric step on `l` between the Fourier boxes `n₁`, `n₂`, the others `ns'`. -/
def gOK (S : Shape) (M : ℕ) (D : ℕ → ℕ) (R : List ℕ) (st : SSt) (l : ℕ) (n₁ n₂ : Node)
    (ns' : List Node) (X Z : LX) : Bool :=
  R.contains l && blook st.bs l == none && fleg st.bs l n₁ == some X &&
    fleg st.bs l n₂ == some Z && S.dimv n₁.dim == D l && S.dimv n₂.dim == D l &&
    decide (0 < D l) && M % D l == 0 && st.ns.isPerm (n₁ :: n₂ :: ns') &&
    nfree st.bs l ns' && st.cs.all (fun q => !q.2.vars.contains l)

/-- The state after a geometric step. -/
def gapply (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (ns' : List Node) (X Z : LX) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs ++ [(D l, .add X Z)], st.c * D l % p⟩

theorem gstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M) (D : ℕ → ℕ)
    (R : List ℕ) (st : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X Z : LX)
    (h : gOK S M D R st l n₁ n₂ ns' X Z = true) (τ : ℕ → ℕ) :
    ∑ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      sval S M P C p w (gapply p D l ns' X Z st) τ := by
  simp only [gOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, hd1⟩, hd2⟩, hN⟩, hMN⟩, hperm⟩, hns⟩, hcs⟩ := h
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMN
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / D l)) (D l) := by
    have hMr : M / D l = r := by rw [hr, Nat.mul_div_cancel_left _ hN]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have e1 := fun j => fleg_val S M P C p w st.bs l n₁ X h1 τ j
  have e2 := fun j => fleg_val S M P C p w st.bs l n₂ Z h2 τ j
  rw [hd1] at e1
  rw [hd2] at e2
  have hA : ∀ j, (ns'.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
      = (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [node_frame S M P C st.bs l j n (nfree_nmen _ _ _ hns n hn) τ]
  have hB : ∀ j, (st.cs.map fun q => cval p q (Function.update τ l j)).prod =
      (st.cs.map fun q => cval p q τ).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro q hq
    exact cons_frame p q l j (hcs q hq) τ
  have hval : ∀ j, sval S M P C p w st (Function.update τ l j) =
      (st.c : ZMod p) * (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod *
        (st.cs.map fun q => cval p q τ).prod *
        ((w : ZMod p) ^ (M / D l)) ^ (j * (X.eval τ + Z.eval τ)) := by
    intro j
    unfold sval
    rw [(hperm.map _).prod_eq, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      e1, e2, hA, hB, mul_add, pow_add]
    ring
  simp only [hval, ← Finset.mul_sum, geom_root p (D l) _ _ hu hN]
  unfold sval gapply
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, cval, LX.eval, ZMod.natCast_mod, Nat.cast_mul]
  by_cases hd : D l ∣ X.eval τ + Z.eval τ <;>
    simp only [hd, ite_true, ite_false, mul_one, mul_zero] <;> ring

/-! ## Steps over sums -/

theorem sumR_step (D : ℕ → ℕ) (p : ℕ) (f g : (ℕ → ℕ) → ZMod p) (R R' : List ℕ) (l : ℕ)
    (σ : ℕ → ℕ) (hR : R.Perm (R' ++ [l]))
    (hpt : ∀ τ, (∀ x ∉ R', τ x = σ x) → (∀ x ∈ R', τ x < D x) →
      ∑ j ∈ range (D l), f (Function.update τ l j) = g τ) :
    sumR D R f σ = sumR D R' g σ := by
  rw [sumR_perm D hR, sumR_append]
  apply sumR_congr
  intro τ hτ hr
  simp only [sumR]
  exact hpt τ hτ hr

/-- A delta step over sums. -/
theorem sym_dstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (src : Src) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hR : R.Perm (R' ++ [l]))
    (h : dOK S S.dim U R st l src e = true) (hst : dapply l e st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  apply sumR_step S.dim p _ _ R R' l σ hR
  intro τ hτ hr
  apply dstep_pt S M P C p w S.dim U R st l src e h τ
  intro x hx hxl
  by_cases hm : x ∈ R'
  · exact hr x hm
  · rw [hτ x hm]
    rcases hx with hx | hx
    · have := hR.subset hx
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h'
      · exact absurd h' hm
      · exact absurd h' hxl
    · exact hU x hx

/-- `sym_dstep` with `R'` the erasure of `l` from `R`, `l ∈ R` read from the `R.contains l`
conjunct of `dOK`. -/
theorem sym_dstepE (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (src : Src) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hR : R.erase l = R')
    (h : dOK S S.dim U R st l src e = true) (hst : dapply l e st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hR
  have hl : l ∈ R := by
    simp only [dOK, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.1.1.1.1.1.1
  exact sym_dstep S M P C p w U R (R.erase l) st st' l src e σ hU
    ((List.perm_cons_erase hl).trans (List.perm_append_singleton _ _).symm) h hst

theorem LX.subst_free (l : ℕ) (r : LX) (e : LX) (h : l ∉ e.vars) : e.subst l r = e := by
  induction e with
  | v x =>
    have : x ≠ l := fun hx => h (by simp [LX.vars, hx])
    simp [LX.subst, this]
  | c k => rfl
  | add a b iha ihb =>
    simp only [LX.vars, List.mem_append, not_or] at h
    simp [LX.subst, iha h.1, ihb h.2]
  | mul k a ih => simp [LX.subst, ih (by simpa [LX.vars] using h)]
  | div a k ih => simp [LX.subst, ih (by simpa [LX.vars] using h)]
  | mod a k ih => simp [LX.subst, ih (by simpa [LX.vars] using h)]
  | neg a n ih => simp [LX.subst, ih (by simpa [LX.vars] using h)]

/-- `sym_dstepE` with the new state's bindings `(l, e.nz) :: st.bs`, no binding reading `l`. -/
theorem sym_dstepF (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (src : Src) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hR : R.erase l = R')
    (h : dOK S S.dim U R st l src e = true)
    (hfree : st.bs.all (fun b => !b.2.vars.contains l) = true)
    (hst : (⟨(l, e.nz) :: st.bs, st.ns, st.cs.map fun q => (q.1, (q.2.subst l e).nz), st.c⟩ :
      SSt) = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  have hb : bsubst l e st.bs = st.bs := by
    simp only [List.all_eq_true] at hfree
    unfold bsubst
    conv_rhs => rw [← List.map_id st.bs]
    apply List.map_congr_left
    intro b hb
    have hn : l ∉ b.2.vars := by
      intro hm
      have h1 := hfree b hb
      rw [List.contains_iff_mem.2 hm] at h1
      exact Bool.noConfusion h1
    rw [LX.subst_free l e b.2 hn]
    rfl
  have hf : sval S M P C p w (dapply l e st) = sval S M P C p w st' := by
    funext τ
    subst hst
    have ht : tval (bnz ((l, e) :: bsubst l e st.bs)) τ = tval ((l, e.nz) :: st.bs) τ := by
      rw [hb]
      funext x
      simp only [tval, texpr, blook_bnz, blook]
      split_ifs
      · simp [LX.nz_eval]
      · cases blook st.bs x <;> simp [LX.nz_eval]
    simp only [sval, dapply, ht]
  rw [← hf]
  exact sym_dstepE S M P C p w U R R' st _ l src e σ hU hR h rfl

/-- A geometric step over sums. -/
theorem sym_gstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R R' : List ℕ) (st st' : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X Z : LX)
    (σ : ℕ → ℕ) (hR : R.Perm (R' ++ [l])) (h : gOK S M S.dim R st l n₁ n₂ ns' X Z = true)
    (hst : gapply p S.dim l ns' X Z st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  exact sumR_step S.dim p _ _ R R' l σ hR fun τ _ _ =>
    gstep_pt S M P C p w hw hM S.dim R st l n₁ n₂ ns' X Z h τ

/-- A network's formal entry mod `p` as the value of its first substitution state. -/
theorem sym_start (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (N : Net) (σ : ℕ → ℕ) :
    tmv p w (sumLT S.dim N.int (prodW S M P C N.nodes) σ) =
      sumR S.dim N.int (sval S M P C p w ⟨[], N.nodes, [], 1⟩) σ := by
  rw [tmv_sumLT]
  apply sumR_congr
  intro τ _ _
  simp only [sval, tval_nil, tmv_prodW, List.map_nil, List.prod_nil, Nat.cast_one, one_mul,
    mul_one]

/-! ## The remaining labels by residue tables -/

/-- The Z spider's entry as `tZT` gives it, read off the first leg. -/
def tZQ (Pk : ℕ → ℕ × List ℤ) (d : ℕ) : List ℕ → Terms
  | [] => tZT Pk d []
  | v :: rest => if rest.all (· == v) && decide (v < d) then [(1, (Pk v).1, (Pk v).2)] else []

theorem tZQ_eq (Pk : ℕ → ℕ × List ℤ) (d : ℕ) (vs : List ℕ) : tZQ Pk d vs = tZT Pk d vs := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    simp only [tZQ, tZT]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.range_succ, List.flatMap_append, ← ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_cons, beq_iff_eq]
      by_cases hv : v = d
      · subst hv
        by_cases hr : rest.all (· == v) = true
        · simp [hr]
        · simp [hr]
      · by_cases hlt : v < d
        · have : ¬ (v < d + 1) = False := by simp; omega
          simp [hv, hlt, show v < d + 1 by omega]
        · simp [hv, hlt, show ¬ v < d + 1 by omega]

/-! ## X boxes against Fourier boxes -/

theorem zsum_list (p : ℕ) (f : ℕ → ZMod p) (d : ℕ) :
    ∑ k ∈ range d, f k = ((List.range d).map f).sum := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem valX1_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (a dim ph : ℕ) :
    tmv p w (valW S M P C τ ⟨.X, [a], [], dim, ph⟩) =
      ∑ k ∈ range (S.dimv dim),
        (w : ZMod p) ^ (P ph k).1 * ((w : ZMod p) ^ (M / S.dimv dim)) ^ (k * τ a) := by
  have hb : isBS ⟨.X, [a], [], dim, ph⟩ = false := rfl
  rw [zsum_list]
  simp only [valW, hb, Bool.false_eq_true, ite_false, tensorW, tensorT, tXT, tmv, List.map_map,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [pow_add, pow_mul]

theorem valZ1_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (a dim ph : ℕ) (ha : τ a < S.dimv dim) :
    tmv p w (valW S M P C τ ⟨.Z, [a], [], dim, ph⟩) = (w : ZMod p) ^ (P ph (τ a)).1 := by
  have hb : isBS ⟨.Z, [a], [], dim, ph⟩ = false := rfl
  simp only [valW, hb, Bool.false_eq_true, ite_false, tensorW, tensorT, List.map_cons,
    List.map_nil, List.append_nil]
  rw [← tZQ_eq]
  simp [tZQ, ha, tmv]

/-- A step on `l` folding the X box `n₁`, one output leg reading exactly `l`, into the Fourier
box `n₂`, the others `ns'`. -/
def xfOK (S : Shape) (M : ℕ) (D : ℕ → ℕ) (st : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node)
    (X : LX) : Bool :=
  n₁.kind == .X && n₁.ins == [] && n₁.outs.map (texpr st.bs) == [.v l] &&
    fleg st.bs l n₂ == some X && S.dimv n₁.dim == D l && S.dimv n₂.dim == D l &&
    decide (0 < D l) && M % D l == 0 && st.ns.isPerm (n₁ :: n₂ :: ns') &&
    nfree st.bs l ns' && st.cs.all (fun q => !q.2.vars.contains l)

/-- The state after an X-Fourier step: a Z box on `n₁`'s leg and the constraint
`D l ∣ l + X`. -/
def xfapply (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (n₁ : Node) (ns' : List Node) (X : LX) (st : SSt) :
    SSt :=
  ⟨st.bs, ⟨.Z, n₁.outs, [], n₁.dim, n₁.ph⟩ :: ns', st.cs ++ [(D l, .add (.v l) X)],
    st.c * D l % p⟩

theorem xfstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M) (D : ℕ → ℕ)
    (st : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X : LX)
    (h : xfOK S M D st l n₁ n₂ ns' X = true) (τ : ℕ → ℕ) :
    ∑ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      ∑ j ∈ range (D l), sval S M P C p w (xfapply p D l n₁ ns' X st) (Function.update τ l j) := by
  simp only [xfOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hi⟩, ho⟩, h2⟩, hd1⟩, hd2⟩, hN⟩, hMN⟩, hperm⟩, hns⟩, hcs⟩ := h
  obtain ⟨k1, outs, ins, dim, ph⟩ := n₁
  simp only at hk hi ho hd1
  subst hk hi
  obtain ⟨a, ha⟩ : ∃ a, outs = [a] := by
    rcases outs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at ho
    exact ⟨a, rfl⟩
  subst ha
  have hta : texpr st.bs a = .v l := by simpa using ho
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMN
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / D l)) (D l) := by
    have hMr : M / D l = r := by rw [hr, Nat.mul_div_cancel_left _ hN]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have hja : ∀ j, tval st.bs (Function.update τ l j) a = j := fun j => by
    simp [tval, hta, LX.eval]
  have e2 := fun j => fleg_val S M P C p w st.bs l n₂ X h2 τ j
  rw [hd2] at e2
  have hA : ∀ j, (ns'.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
      = (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [node_frame S M P C st.bs l j n (nfree_nmen _ _ _ hns n hn) τ]
  have hB : ∀ j, (st.cs.map fun q => cval p q (Function.update τ l j)).prod =
      (st.cs.map fun q => cval p q τ).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro q hq
    exact cons_frame p q l j (hcs q hq) τ
  have hXl : l ∉ X.vars := by
    unfold fleg at h2
    obtain ⟨kind, os, is, _, _⟩ := n₂
    dsimp only at h2
    split at h2 <;> try simp at h2
    split_ifs at h2 with c1 c2
    · simp only [Option.some.injEq] at h2; subst h2; simpa using c1.2
    · simp only [Option.some.injEq] at h2; subst h2; simpa using c2.2
  obtain ⟨K, hK⟩ : ∃ K, K = (st.c : ZMod p) *
      (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod *
      (st.cs.map fun q => cval p q τ).prod := ⟨_, rfl⟩
  have lhs : ∀ j, sval S M P C p w st (Function.update τ l j) =
      ∑ k ∈ range (D l), K * ((w : ZMod p) ^ (P ph k).1 *
        ((w : ZMod p) ^ (M / D l)) ^ (j * (k + X.eval τ))) := by
    intro j
    unfold sval
    rw [(hperm.map _).prod_eq, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      e2, hA, hB, valX1_eq, hja, hd1, hK]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [show j * (k + X.eval τ) = k * j + j * X.eval τ by ring, pow_add]
    ring
  have rhs : ∀ j ∈ range (D l), sval S M P C p w (xfapply p D l ⟨.X, [a], [], dim, ph⟩ ns' X st)
      (Function.update τ l j) =
      K * ((w : ZMod p) ^ (P ph j).1 * (if D l ∣ j + X.eval τ then (D l : ZMod p) else 0)) := by
    intro j hj
    have hj' : j < S.dimv dim := by rw [hd1]; exact Finset.mem_range.1 hj
    unfold sval xfapply
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil,
      List.prod_nil, hA, ZMod.natCast_mod, Nat.cast_mul]
    rw [valZ1_eq S M P C p w _ a dim ph (by rw [hja]; exact hj'), hja, hB]
    simp only [cval, LX.eval, Function.update_self, LX.eval_update τ l j X hXl]
    rw [hK]
    simp only [cval]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl rhs]
  simp only [lhs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, ← Finset.mul_sum, geom_root p (D l) _ _ hu hN]

/-- An X-Fourier step over sums. -/
theorem sym_xfstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R R' : List ℕ) (st st' : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X : LX)
    (σ : ℕ → ℕ) (hR : R.Perm (R' ++ [l])) (h : xfOK S M S.dim st l n₁ n₂ ns' X = true)
    (hst : xfapply p S.dim l n₁ ns' X st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  subst hst
  rw [sumR_step S.dim p _ (fun τ => ∑ j ∈ range (S.dim l), sval S M P C p w st
      (Function.update τ l j)) R R' l σ hR fun _ _ _ => rfl,
    sumR_step S.dim p _ (fun τ => ∑ j ∈ range (S.dim l), sval S M P C p w
      (xfapply p S.dim l n₁ ns' X st) (Function.update τ l j)) R R' l σ hR fun _ _ _ => rfl]
  apply sumR_congr
  intro τ _ _
  exact xfstep_pt S M P C p w hw hM S.dim st l n₁ n₂ ns' X h τ

/-- A node's entry as `valW` gives it, a Z spider read off its first leg. -/
def valQ (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (τ : ℕ → ℕ)
    (n : Node) : Terms :=
  if n.kind = .Z then tZQ (P n.ph) (S.dimv n.dim) (n.outs.map τ ++ n.ins.map τ)
  else valW S M P C τ n

theorem valQ_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (τ : ℕ → ℕ) (n : Node) : valQ S M P C τ n = valW S M P C τ n := by
  unfold valQ
  split_ifs with h
  · obtain ⟨kind, outs, ins, dim, ph⟩ := n
    simp only at h
    subst h
    rw [tZQ_eq]
    rfl
  · rfl

/-- The residue factor of a group of nodes under bindings, checked at every assignment of the
labels `sc`, its labels in `U` read from `σ`. -/
def leafS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (g : List Node) (sc : List ℕ) (F : RFac) :
    Bool :=
  F.scope.all (sc.contains ·) &&
  g.all (fun n => (nlegs n).all fun x => ((texpr bs x).norm U σ).vars.all (sc.contains ·)) &&
    (assigns S.dim sc).all fun τ =>
      F.at τ == (g.map fun n =>
        tmN p w M (valQ S M P C (fun x => ((texpr bs x).norm U σ).eval τ) n)).foldr
        (fun a b => a * b % p) 1

/-- A binary trie of bindings, keyed by the bits of a label, least significant first. -/
inductive BT where
  | nil : BT
  | node : Option LX → BT → BT → BT
  deriving DecidableEq

/-- The expression the trie binds to `x`. -/
def BT.look : BT → ℕ → Option LX
  | .nil, _ => none
  | .node v l r, x => if x = 0 then v else if x % 2 = 0 then l.look (x / 2) else r.look (x / 2)

/-- The trie with `x ↦ e` added unless `x` is bound, at most `f` levels deep. -/
def BT.insF : ℕ → BT → ℕ → LX → BT
  | 0, t, _, _ => t
  | f + 1, .nil, x, e =>
    if x = 0 then .node (some e) .nil .nil
    else if x % 2 = 0 then .node none (BT.nil.insF f (x / 2) e) .nil
    else .node none .nil (BT.nil.insF f (x / 2) e)
  | f + 1, .node v l r, x, e =>
    if x = 0 then .node (v.orElse fun _ => some e) l r
    else if x % 2 = 0 then .node v (l.insF f (x / 2) e) r else .node v l (r.insF f (x / 2) e)

theorem BT.insF_nil (f x : ℕ) (e : LX) :
    BT.nil.insF (f + 1) x e = (BT.node none .nil .nil).insF (f + 1) x e := by
  simp only [BT.insF]
  split_ifs <;> rfl

theorem BT.look_insF : ∀ (f : ℕ) (t : BT) (x y : ℕ) (e : LX), x < f →
    (t.insF f x e).look y = if x = y then (t.look y).orElse fun _ => some e else t.look y := by
  intro f
  induction f with
  | zero => intro t x y e h; omega
  | succ f ih =>
    intro t x y e h
    have hx2 : x ≠ 0 → x / 2 < f := fun _ => by omega
    have key : ∀ (v : Option LX) (l r : BT),
        ((BT.node v l r).insF (f + 1) x e).look y =
          if x = y then ((BT.node v l r).look y).orElse fun _ => some e
          else (BT.node v l r).look y := by
      intro v l r
      by_cases hx : x = 0
      · subst hx
        simp only [BT.insF, if_true, BT.look]
        by_cases hy : y = 0
        · subst hy; simp
        · simp [hy, Ne.symm hy]
      · by_cases hp : x % 2 = 0
        · simp only [BT.insF, hx, hp, if_false, if_true, BT.look]
          by_cases hy : y = 0
          · subst hy; simp [hx]
          · by_cases hq : y % 2 = 0
            · simp only [hy, hq, if_false, if_true]
              rw [ih l (x / 2) (y / 2) e (hx2 hx)]
              by_cases hxy : x = y
              · subst hxy; simp
              · have : x / 2 ≠ y / 2 := by omega
                simp [hxy, this]
            · have hxy : x ≠ y := by omega
              simp [hy, hq, hxy]
        · simp only [BT.insF, hx, hp, if_false, BT.look]
          by_cases hy : y = 0
          · subst hy; simp [hx]
          · by_cases hq : y % 2 = 0
            · have hxy : x ≠ y := by omega
              simp [hy, hq, hxy]
            · simp only [hy, hq, if_false]
              rw [ih r (x / 2) (y / 2) e (hx2 hx)]
              by_cases hxy : x = y
              · subst hxy; simp
              · have : x / 2 ≠ y / 2 := by omega
                simp [hxy, this]
    cases t with
    | nil =>
      rw [BT.insF_nil, key]
      simp [BT.look]
    | node v l r => exact key v l r

/-- The bindings as a trie, the first binding of each label kept. -/
def toBT (bs : List (ℕ × LX)) : BT :=
  bs.foldl (fun t b => t.insF (b.1 + 1) b.1 b.2) .nil

theorem toBT_look_aux : ∀ (bs : List (ℕ × LX)) (t : BT) (x : ℕ),
    (bs.foldl (fun t b => t.insF (b.1 + 1) b.1 b.2) t).look x =
      (t.look x).orElse fun _ => blook bs x := by
  intro bs
  induction bs with
  | nil => intro t x; cases h : t.look x <;> simp [blook, h]
  | cons b bs ih =>
    intro t x
    obtain ⟨a, e⟩ := b
    simp only [List.foldl_cons]
    rw [ih, BT.look_insF (a + 1) t a x e (Nat.lt_succ_self a)]
    simp only [blook]
    by_cases h : a = x
    · subst h; cases t.look a <;> simp
    · simp [h]

theorem toBT_look (bs : List (ℕ × LX)) (x : ℕ) : (toBT bs).look x = blook bs x := by
  rw [toBT, toBT_look_aux]; rfl

/-- `leafS` with the bindings read from a trie. -/
def leafT (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (t : BT) (g : List Node) (sc : List ℕ) (F : RFac) : Bool :=
  F.scope.all (sc.contains ·) &&
  g.all (fun n => (nlegs n).all fun x => (((t.look x).getD (.v x)).norm U σ).vars.all
    (sc.contains ·)) &&
    (assigns S.dim sc).all fun τ =>
      F.at τ == (g.map fun n =>
        tmN p w M (valQ S M P C (fun x => (((t.look x).getD (.v x)).norm U σ).eval τ) n)).foldr
        (fun a b => a * b % p) 1

theorem leafS_ofT (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (t : BT) (ht : toBT bs = t) (g : List Node)
    (sc : List ℕ) (F : RFac) (h : leafT S M P C p w U σ t g sc F = true) :
    leafS S M P C p w U σ bs g sc F = true := by
  subst ht
  have e : ∀ x, ((toBT bs).look x).getD (.v x) = texpr bs x := fun x => by
    rw [toBT_look]; rfl
  simpa only [leafT, leafS, e] using h

/-- `f j` at the subtables of `T` from value `j` on, `n` of them, read in order. -/
def walkJ (f : ℕ → RT → Bool) : ℕ → ℕ → RT → Bool
  | 0, _, _ => true
  | n + 1, j, T => f j (T.child 0) && walkJ f n (j + 1) T.rest

theorem walkJ_get (f : ℕ → RT → Bool) : ∀ (n j v : ℕ) (T : RT), walkJ f n j T = true →
    v < n → f (j + v) (T.child v) = true := by
  intro n
  induction n with
  | zero => intro j v T _ hv; omega
  | succ n ih =>
    intro j v T h hv
    simp only [walkJ, Bool.and_eq_true] at h
    cases v with
    | zero => simpa using h.1
    | succ v =>
      have := ih (j + 1) v T.rest h.2 (by omega)
      rwa [RT.child_rest, show j + 1 + v = j + (v + 1) by omega] at this

/-- Every entry of the table `T` over the labels `ls` equals `val`, the labels set on `τ`, the
table read in order. -/
def walkT (D : ℕ → ℕ) (val : (ℕ → ℕ) → ℕ) : List ℕ → (ℕ → ℕ) → RT → Bool
  | [], τ, T => RT.get τ [] T == val τ
  | x :: xs, τ, T => walkJ (fun j T' => walkT D val xs (Function.update τ x j) T') (D x) 0 T

theorem walkT_get (D : ℕ → ℕ) (val : (ℕ → ℕ) → ℕ) : ∀ (ls : List ℕ) (τ σ : ℕ → ℕ) (T : RT),
    walkT D val ls τ T = true → (∀ x ∈ ls, σ x < D x) →
    RT.get (fun y => if y ∈ ls then σ y else τ y) ls T =
      val (fun y => if y ∈ ls then σ y else τ y) := by
  intro ls
  induction ls with
  | nil => intro τ σ T h _; simpa [walkT] using h
  | cons x xs ih =>
    intro τ σ T h hσ
    have hx := walkJ_get _ (D x) 0 (σ x) T h (hσ x List.mem_cons_self)
    rw [Nat.zero_add] at hx
    have e := ih (Function.update τ x (σ x)) σ (T.child (σ x)) hx
      (fun y hy => hσ y (List.mem_cons_of_mem _ hy))
    have hf : (fun y => if y ∈ xs then σ y else Function.update τ x (σ x) y) =
        (fun y => if y ∈ x :: xs then σ y else τ y) := by
      funext y
      by_cases h1 : y ∈ xs
      · simp [h1]
      · by_cases h2 : y = x
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hf] at e
    simp only [RT.get]
    rw [show (if x ∈ x :: xs then σ x else τ x) = σ x by simp]
    exact e

theorem assigns_out (D : ℕ → ℕ) : ∀ (ls : List ℕ) (τ : ℕ → ℕ), τ ∈ assigns D ls →
    ∀ y, y ∉ ls → τ y = 0 := by
  intro ls
  induction ls with
  | nil => intro τ h y _; simp [assigns] at h; subst h; rfl
  | cons l ls ih =>
    intro τ h y hy
    simp only [assigns, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨τ1, h1, j, _, rfl⟩ := h
    have hl : y ≠ l := fun e => hy (e ▸ List.mem_cons_self)
    rw [Function.update_of_ne hl]
    exact ih τ1 h1 y fun h' => hy (List.mem_cons_of_mem _ h')

/-- `leafT` with the factor's table over its own scope `sc` read in order by `walkT`. -/
def leafW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (t : BT) (g : List Node) (sc : List ℕ) (F : RFac) : Bool :=
  F.scope == sc &&
  g.all (fun n => (nlegs n).all fun x => (((t.look x).getD (.v x)).norm U σ).vars.all
    (sc.contains ·)) &&
    walkT S.dim (fun τ => (g.map fun n =>
        tmN p w M (valQ S M P C (fun x => (((t.look x).getD (.v x)).norm U σ).eval τ) n)).foldr
        (fun a b => a * b % p) 1) sc (fun _ => 0) F.table

theorem leafT_ofW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (t : BT) (g : List Node) (sc : List ℕ) (F : RFac)
    (h : leafW S M P C p w U σ t g sc F = true) : leafT S M P C p w U σ t g sc F = true := by
  simp only [leafW, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hg⟩, hw⟩ := h
  simp only [leafT, Bool.and_eq_true, hg, and_true, List.all_eq_true, beq_iff_eq]
  refine ⟨fun x hx => by simpa [hs] using hx, fun τ hτ => ?_⟩
  have e := walkT_get S.dim _ sc (fun _ => 0) τ F.table hw (assigns_lt S.dim sc τ hτ)
  have hf : (fun y => if y ∈ sc then τ y else (fun _ => 0) y) = τ := by
    funext y
    by_cases hy : y ∈ sc
    · simp [hy]
    · simp [hy, assigns_out S.dim sc τ hτ y hy]
  rw [hf] at e
  simp only [RFac.at, hs]
  exact e

theorem leafS_ofW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (t : BT) (ht : toBT bs = t) (g : List Node)
    (sc : List ℕ) (F : RFac) (h : leafW S M P C p w U σ t g sc F = true) :
    leafS S M P C p w U σ bs g sc F = true :=
  leafS_ofT S M P C p w U σ bs t ht g sc F (leafT_ofW S M P C p w U σ t g sc F h)

/-- A constraint's residue factor, checked at every assignment of the labels `sc`, its labels
in `U` read from `σ`. -/
def leafQ (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX) (sc : List ℕ) (F : RFac) :
    Bool :=
  F.scope.all (sc.contains ·) && (q.2.norm U σ).vars.all (sc.contains ·) &&
    (assigns D sc).all fun τ =>
      F.at τ == if q.1 ∣ (q.2.norm U σ).eval τ then 1 else 0

theorem pin_agree (U : List ℕ) (σ τ ρ : ℕ → ℕ) (F : RFac) (e : LX)
    (he : ∀ y ∈ e.vars, (F.scope.contains y || U.contains y) = true)
    (hρ : ∀ y ∈ F.scope, ρ y = τ y) (hU : ∀ y ∈ U, τ y = σ y) :
    e.eval τ = e.eval (pin U σ ρ) := by
  apply LX.eval_congr
  intro y hy
  simp only [Bool.or_eq_true, List.contains_iff_mem] at he
  unfold pin
  by_cases hu : y ∈ U
  · simp [hu, hU y hu]
  · have : y ∈ F.scope := (he y hy).resolve_right hu
    simp [hu, hρ y this]

theorem foldr_mod_cast (p : ℕ) (xs : List ℕ) :
    ((xs.foldr (fun a b => a * b % p) 1 : ℕ) : ZMod p) = (xs.map (Nat.cast : ℕ → ZMod p)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [ZMod.natCast_mod, Nat.cast_mul, ih]

theorem leafS_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (g : List Node) (sc : List ℕ) (F : RFac)
    (h : leafS S M P C p w U σ bs g sc F = true) (τ : ℕ → ℕ)
    (hτ : ∀ y ∈ sc, τ y < S.dim y) (hU : ∀ y ∈ U, τ y = σ y) :
    (g.map fun n => tmv p w (valW S M P C (tval bs τ) n)).prod = (F.at τ : ZMod p) := by
  simp only [leafS, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hv⟩, hc⟩ := h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover S.dim sc τ hτ
  have hFs : ∀ y ∈ F.scope, y ∈ sc := fun y hy => by simpa using hs y hy
  rw [F.at_congr τ ρ fun l hl => (hρτ l (hFs l hl)).symm, hc ρ hρ, foldr_mod_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro n hn
  simp only [Function.comp_apply]
  rw [tmN_cast p w M hp hw hM0 hMb, valQ_eq]
  congr 1
  apply valW_congr
  intro x hx
  exact LX.norm_agree U σ τ ρ sc _
    (fun y hy => by simpa using hv n hn x (by simpa [nlegs] using hx) y hy) hρτ hU

/-- `leafS_val` for every `M`. -/
theorem leafS_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (g : List Node) (sc : List ℕ) (F : RFac)
    (h : leafS S M P C p w U σ bs g sc F = true) (τ : ℕ → ℕ)
    (hτ : ∀ y ∈ sc, τ y < S.dim y) (hU : ∀ y ∈ U, τ y = σ y) :
    (g.map fun n => tmv p w (valW S M P C (tval bs τ) n)).prod = (F.at τ : ZMod p) := by
  simp only [leafS, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hv⟩, hc⟩ := h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover S.dim sc τ hτ
  have hFs : ∀ y ∈ F.scope, y ∈ sc := fun y hy => by simpa using hs y hy
  rw [F.at_congr τ ρ fun l hl => (hρτ l (hFs l hl)).symm, hc ρ hρ, foldr_mod_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro n hn
  simp only [Function.comp_apply]
  rw [tmN_castW p w M hp hw hM0, valQ_eq]
  congr 1
  apply valW_congr
  intro x hx
  exact LX.norm_agree U σ τ ρ sc _
    (fun y hy => by simpa using hv n hn x (by simpa [nlegs] using hx) y hy) hρτ hU

theorem leafQ_val (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX) (sc : List ℕ)
    (F : RFac) (h : leafQ p D U σ q sc F = true) (τ : ℕ → ℕ) (hτ : ∀ y ∈ sc, τ y < D y)
    (hU : ∀ y ∈ U, τ y = σ y) : cval p q τ = (F.at τ : ZMod p) := by
  simp only [leafQ, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hv⟩, hc⟩ := h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover D sc τ hτ
  have hFs : ∀ y ∈ F.scope, y ∈ sc := fun y hy => by simpa using hs y hy
  rw [F.at_congr τ ρ fun l hl => (hρτ l (hFs l hl)).symm, hc ρ hρ, cval,
    LX.norm_agree U σ τ ρ sc q.2 (fun y hy => by simpa using hv y hy) hρτ hU]
  split_ifs <;> simp

theorem prod_leavesS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) :
    ∀ (gss : List (List Node)) (scs : List (List ℕ)) (ln : List RFac),
      scs.length = gss.length → ln.length = gss.length →
      (gss.zip (scs.zip ln)).all (fun q => leafS S M P C p w U σ bs q.1 q.2.1 q.2.2) = true →
      ∀ τ, (∀ sc ∈ scs, ∀ y ∈ sc, τ y < S.dim y) → (∀ y ∈ U, τ y = σ y) →
        (gss.flatten.map fun n => tmv p w (valW S M P C (tval bs τ) n)).prod =
          rprod p ln τ := by
  intro gss
  induction gss with
  | nil => intro scs ln _ hlen _ τ _ _; cases ln <;> simp_all [rprod]
  | cons g gss ih =>
    intro scs ln hsl hlen hl τ hτ hU
    cases scs with
    | nil => simp at hsl
    | cons sc scs =>
      cases ln with
      | nil => simp at hlen
      | cons F Fs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hl
        have h1 := ih scs Fs (by simpa using hsl) (by simpa using hlen) hl.2 τ
          (fun s hs => hτ s (by simp [hs])) hU
        simp only [rprod, List.map_cons, List.prod_cons] at h1 ⊢
        rw [List.flatten_cons, List.map_append, List.prod_append, h1,
          leafS_val S M P C p w hp hw hM0 hMb U σ bs g sc F hl.1 τ (hτ sc (by simp)) hU]

/-- `prod_leavesS` for every `M`. -/
theorem prod_leavesSW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) :
    ∀ (gss : List (List Node)) (scs : List (List ℕ)) (ln : List RFac),
      scs.length = gss.length → ln.length = gss.length →
      (gss.zip (scs.zip ln)).all (fun q => leafS S M P C p w U σ bs q.1 q.2.1 q.2.2) = true →
      ∀ τ, (∀ sc ∈ scs, ∀ y ∈ sc, τ y < S.dim y) → (∀ y ∈ U, τ y = σ y) →
        (gss.flatten.map fun n => tmv p w (valW S M P C (tval bs τ) n)).prod =
          rprod p ln τ := by
  intro gss
  induction gss with
  | nil => intro scs ln _ hlen _ τ _ _; cases ln <;> simp_all [rprod]
  | cons g gss ih =>
    intro scs ln hsl hlen hl τ hτ hU
    cases scs with
    | nil => simp at hsl
    | cons sc scs =>
      cases ln with
      | nil => simp at hlen
      | cons F Fs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hl
        have h1 := ih scs Fs (by simpa using hsl) (by simpa using hlen) hl.2 τ
          (fun s hs => hτ s (by simp [hs])) hU
        simp only [rprod, List.map_cons, List.prod_cons] at h1 ⊢
        rw [List.flatten_cons, List.map_append, List.prod_append, h1,
          leafS_valW S M P C p w hp hw hM0 U σ bs g sc F hl.1 τ (hτ sc (by simp)) hU]

theorem prod_leavesQ (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) :
    ∀ (cs : List (ℕ × LX)) (sqs : List (List ℕ)) (lq : List RFac),
      sqs.length = cs.length → lq.length = cs.length →
      (cs.zip (sqs.zip lq)).all (fun q => leafQ p D U σ q.1 q.2.1 q.2.2) = true →
      ∀ τ, (∀ sc ∈ sqs, ∀ y ∈ sc, τ y < D y) → (∀ y ∈ U, τ y = σ y) →
        (cs.map fun q => cval p q τ).prod = rprod p lq τ := by
  intro cs
  induction cs with
  | nil => intro sqs lq _ hlen _ τ _ _; cases lq <;> simp_all [rprod]
  | cons q cs ih =>
    intro sqs lq hsl hlen hl τ hτ hU
    cases sqs with
    | nil => simp at hsl
    | cons sc sqs =>
      cases lq with
      | nil => simp at hlen
      | cons F Fs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hl
        have h1 := ih sqs Fs (by simpa using hsl) (by simpa using hlen) hl.2 τ
          (fun s hs => hτ s (by simp [hs])) hU
        simp only [rprod, List.map_cons, List.prod_cons] at h1 ⊢
        rw [h1, leafQ_val p D U σ q sc F hl.1 τ (hτ sc (by simp)) hU]

/-- The constant's residue factor. -/
def kleaf (p c : ℕ) : RFac := ⟨[], RT.leaf (c % p)⟩

/-- Each step's new factor reads only `U` and labels summed later. -/
def newsOK (U : List ℕ) : List (ℕ × RFac) → Bool
  | [] => true
  | (_, new) :: st =>
    new.scope.all (fun x => U.contains x || (st.map Prod.fst).contains x) && newsOK U st

/-- `scopesR` by the leaves read once against all summed labels and each new factor against
the labels summed after it. -/
def scopesP (U : List ℕ) (Fs : List RFac) (st : List (ℕ × RFac)) : Bool :=
  Fs.all (fun F => F.scope.all fun x => U.contains x || (st.map Prod.fst).contains x) &&
    newsOK U st

theorem trim_scope (F : RFac) (x : ℕ) (h : x ∈ F.trim.scope) : x ∈ F.scope := by
  unfold RFac.trim at h
  split at h
  · simp at h
  · exact h

theorem scopesR_of_P (U : List ℕ) :
    ∀ (st : List (ℕ × RFac)) (Fs : List RFac), scopesP U Fs st = true → scopesR U Fs st = true
  | [], Fs, h => by
    simp only [scopesP, List.map_nil, List.contains_nil, Bool.or_false, newsOK,
      Bool.and_true] at h
    simpa only [scopesR] using h
  | (l, new) :: st, Fs, h => by
    simp only [scopesP, newsOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, List.map_cons, List.mem_cons] at h
    obtain ⟨hF, hn, hst⟩ := h
    simp only [scopesR, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, beq_iff_eq]
    refine ⟨fun F hF' x hx => ?_, scopesR_of_P U st _ ?_⟩
    · rcases hF F hF' x hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · simp only [scopesP, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem, elimStepR, List.mem_append, List.mem_filter, List.mem_singleton,
        Bool.not_eq_true']
      refine ⟨fun F hF' x hx => ?_, hst⟩
      rcases hF' with ⟨hF', hl⟩ | rfl
      · rcases hF F hF' x hx with h | h | h
        · exact Or.inl h
        · rw [h] at hx
          rw [List.contains_iff_mem.2 hx] at hl
          exact Bool.noConfusion hl
        · exact Or.inr h
      · exact hn x (trim_scope new x hx)

/-- The remaining sums of a state by a checked contraction of its residue factors. -/
theorem sym_final (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64)
    (U R : List ℕ) (σ : ℕ → ℕ) (st : SSt) (gss : List (List Node)) (scs : List (List ℕ))
    (ln lq : List RFac)
    (hns : st.ns.isPerm gss.flatten = true) (hsl : scs.length = gss.length)
    (hln : ln.length = gss.length)
    (hl1 : (gss.zip (scs.zip ln)).all (fun q => leafS S M P C p w U σ st.bs q.1 q.2.1 q.2.2) =
      true)
    (sqs : List (List ℕ)) (hsq : sqs.length = st.cs.length) (hlq : lq.length = st.cs.length)
    (hl2 : (st.cs.zip (sqs.zip lq)).all (fun q => leafQ p S.dim U σ q.1 q.2.1 q.2.2) = true)
    (steps : List (ℕ × RFac)) (final : List RFac)
    (hperm : R.Perm (steps.map Prod.fst).reverse)
    (hchain : chainR p S.dim (ln ++ lq ++ [kleaf p st.c]) steps final = true)
    (hscope : scopesR U (ln ++ lq ++ [kleaf p st.c]) steps = true)
    (hdis : U.all (fun x => !(steps.map Prod.fst).contains x) = true)
    (hsc : (scs ++ sqs).all (fun sc => sc.all fun y => (steps.map Prod.fst).contains y) =
      true)
    (hσ : ∀ x ∈ U, σ x < S.dim x) :
    sumR S.dim R (sval S M P C p w st) σ = (rfold p final σ : ZMod p) := by
  rw [List.isPerm_iff] at hns
  rw [sumR_perm _ hperm, rfold_cast]
  simp only [List.all_eq_true, Bool.not_eq_true'] at hdis
  rw [← chainR_val p S.dim U steps _ final hchain hscope σ hσ]
  apply sumR_congr
  intro τ hτ hr
  have hrange : ∀ F ∈ ln ++ lq ++ [kleaf p st.c], ∀ y ∈ F.scope, τ y < S.dim y := by
    intro F hF y hy
    rcases scopesR_leaves U _ steps hscope F hF y hy with hb | hs
    · by_cases hm : y ∈ (steps.map Prod.fst).reverse
      · exact hr y hm
      · rw [hτ y hm]; exact hσ y hb
    · exact hr y (by simpa using hs)
  have hU : ∀ y ∈ U, τ y = σ y := by
    intro y hy
    apply hτ y
    have := hdis y hy
    simpa using this
  simp only [List.all_eq_true, List.contains_iff_mem] at hsc
  have e1 := prod_leavesS S M P C p w hp hw hM0 hMb U σ st.bs gss scs ln hsl hln hl1 τ
    (fun sc hs y hy => hr y (by simpa using hsc sc (by simp [hs]) y hy)) hU
  have e2 := prod_leavesQ p S.dim U σ st.cs sqs lq hsq hlq hl2 τ
    (fun sc hs y hy => hr y (by simpa using hsc sc (by simp [hs]) y hy)) hU
  unfold sval
  rw [(hns.map _).prod_eq, e1, e2]
  simp only [rprod, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, kleaf, RFac.at, RT.get, ZMod.natCast_mod]
  ring

/-- `sym_final` for every `M`. -/
theorem sym_finalW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (U R : List ℕ) (σ : ℕ → ℕ) (st : SSt) (gss : List (List Node)) (scs : List (List ℕ))
    (ln lq : List RFac)
    (hns : st.ns.isPerm gss.flatten = true) (hsl : scs.length = gss.length)
    (hln : ln.length = gss.length)
    (hl1 : (gss.zip (scs.zip ln)).all (fun q => leafS S M P C p w U σ st.bs q.1 q.2.1 q.2.2) =
      true)
    (sqs : List (List ℕ)) (hsq : sqs.length = st.cs.length) (hlq : lq.length = st.cs.length)
    (hl2 : (st.cs.zip (sqs.zip lq)).all (fun q => leafQ p S.dim U σ q.1 q.2.1 q.2.2) = true)
    (steps : List (ℕ × RFac)) (final : List RFac)
    (hperm : R.Perm (steps.map Prod.fst).reverse)
    (hchain : chainR p S.dim (ln ++ lq ++ [kleaf p st.c]) steps final = true)
    (hscope : scopesR U (ln ++ lq ++ [kleaf p st.c]) steps = true)
    (hdis : U.all (fun x => !(steps.map Prod.fst).contains x) = true)
    (hsc : (scs ++ sqs).all (fun sc => sc.all fun y => (steps.map Prod.fst).contains y) =
      true)
    (hσ : ∀ x ∈ U, σ x < S.dim x) :
    sumR S.dim R (sval S M P C p w st) σ = (rfold p final σ : ZMod p) := by
  rw [List.isPerm_iff] at hns
  rw [sumR_perm _ hperm, rfold_cast]
  simp only [List.all_eq_true, Bool.not_eq_true'] at hdis
  rw [← chainR_val p S.dim U steps _ final hchain hscope σ hσ]
  apply sumR_congr
  intro τ hτ hr
  have hrange : ∀ F ∈ ln ++ lq ++ [kleaf p st.c], ∀ y ∈ F.scope, τ y < S.dim y := by
    intro F hF y hy
    rcases scopesR_leaves U _ steps hscope F hF y hy with hb | hs
    · by_cases hm : y ∈ (steps.map Prod.fst).reverse
      · exact hr y hm
      · rw [hτ y hm]; exact hσ y hb
    · exact hr y (by simpa using hs)
  have hU : ∀ y ∈ U, τ y = σ y := by
    intro y hy
    apply hτ y
    have := hdis y hy
    simpa using this
  simp only [List.all_eq_true, List.contains_iff_mem] at hsc
  have e1 := prod_leavesSW S M P C p w hp hw hM0 U σ st.bs gss scs ln hsl hln hl1 τ
    (fun sc hs y hy => hr y (by simpa using hsc sc (by simp [hs]) y hy)) hU
  have e2 := prod_leavesQ p S.dim U σ st.cs sqs lq hsq hlq hl2 τ
    (fun sc hs y hy => hr y (by simpa using hsc sc (by simp [hs]) y hy)) hU
  unfold sval
  rw [(hns.map _).prod_eq, e1, e2]
  simp only [rprod, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, kleaf, RFac.at, RT.get, ZMod.natCast_mod]
  ring

/-! ## Pinned delta steps and X steps -/

theorem pin_of_agree (U : List ℕ) (σ τ : ℕ → ℕ) (h : ∀ y ∈ U, τ y = σ y) : pin U σ τ = τ := by
  funext y
  unfold pin
  split_ifs with hy
  · exact (h y (by simpa using hy)).symm
  · rfl

theorem LX.norm_eval_of (U : List ℕ) (σ τ : ℕ → ℕ) (h : ∀ y ∈ U, τ y = σ y) (e : LX) :
    (e.norm U σ).eval τ = e.eval τ := by
  rw [LX.norm_eval, pin_of_agree U σ τ h]

/-- Bindings with each expression simplified and the labels of `U` read from `σ`. -/
def bnu (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) : List (ℕ × LX) :=
  bs.map fun b => (b.1, b.2.norm U σ)

theorem tval_bnu (U : List ℕ) (σ τ : ℕ → ℕ) (h : ∀ y ∈ U, τ y = σ y) (bs : List (ℕ × LX)) :
    tval (bnu U σ bs) τ = tval bs τ := by
  have hb : ∀ x, blook (bnu U σ bs) x = (blook bs x).map (LX.norm U σ) := by
    intro x
    induction bs with
    | nil => rfl
    | cons b t ih =>
      simp only [bnu, List.map_cons, blook] at ih ⊢
      split_ifs
      · rfl
      · exact ih
  funext x
  unfold tval texpr
  rw [hb]
  cases blook bs x <;> simp [LX.norm_eval_of U σ τ h]

/-- The state after binding `l` to `e`, its expressions simplified with `U` read from `σ`. -/
def dapplyU (U : List ℕ) (σ : ℕ → ℕ) (l : ℕ) (e : LX) (st : SSt) : SSt :=
  ⟨bnu U σ ((l, e) :: bsubst l e st.bs), st.ns,
    st.cs.map fun q => (q.1, (q.2.subst l e).norm U σ), st.c⟩

theorem sval_dapplyU (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U : List ℕ) (σ τ : ℕ → ℕ) (h : ∀ y ∈ U, τ y = σ y) (l : ℕ) (e : LX) (st : SSt) :
    sval S M P C p w (dapplyU U σ l e st) τ = sval S M P C p w (dapply l e st) τ := by
  simp only [sval, dapplyU, dapply, tval_bnu U σ τ h, tval_bnz, List.map_map, Function.comp_def,
    cval, LX.norm_eval_of U σ τ h, LX.nz_eval]

/-- A delta step over sums, the bindings pinned on the labels `U` outside `R`. -/
theorem sym_dstepU (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (src : Src) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hUR : U.all (fun x => !R.contains x) = true)
    (hR : R.Perm (R' ++ [l]))
    (h : dOK S S.dim U R st l src e = true) (hst : dapplyU U σ l e st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  simp only [List.all_eq_true, Bool.not_eq_true'] at hUR
  have hUR' : ∀ y ∈ U, y ∉ R := fun y hy => by simpa using hUR y hy
  apply sumR_step S.dim p _ _ R R' l σ hR
  intro τ hτ hr
  have hUτ : ∀ y ∈ U, τ y = σ y := fun y hy =>
    hτ y fun h' => hUR' y hy (hR.symm.subset (List.mem_append_left _ h'))
  rw [sval_dapplyU S M P C p w U σ τ hUτ]
  apply dstep_pt S M P C p w S.dim U R st l src e h τ
  intro x hx hxl
  by_cases hm : x ∈ R'
  · exact hr x hm
  · rw [hτ x hm]
    rcases hx with hx | hx
    · have := hR.subset hx
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h'
      · exact absurd h' hm
      · exact absurd h' hxl
    · exact hU x hx

/-- The sum of expressions. -/
def LX.lsum : List LX → LX
  | [] => .c 0
  | e :: es => .add e (LX.lsum es)

theorem LX.lsum_eval (τ : ℕ → ℕ) : ∀ es : List LX, (LX.lsum es).eval τ = (es.map (LX.eval τ)).sum
  | [] => rfl
  | e :: es => by simp [LX.lsum, LX.eval, LX.lsum_eval τ es]

/-- An X spider's output legs plus `d - 1` times its input legs under bindings. -/
def xexpr (bs : List (ℕ × LX)) (d : ℕ) (n : Node) : LX :=
  LX.lsum (n.outs.map (texpr bs) ++
    n.ins.map fun x => if d = 2 then texpr bs x else .mul (d - 1) (texpr bs x))

theorem xexpr_eval (bs : List (ℕ × LX)) (d : ℕ) (n : Node) (τ : ℕ → ℕ) :
    (xexpr bs d n).eval τ = (n.outs.map (tval bs τ)).sum + (d - 1) * (n.ins.map (tval bs τ)).sum := by
  rw [xexpr, LX.lsum_eval, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases hd : d = 2
  · subst hd; simp [tval]
  · simp [hd, LX.eval, tval]

/-- An X step on the node `n`, the others `ns'`: its phases are zero. -/
def xOK (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (st : SSt) (n : Node) (ns' : List Node) :
    Bool :=
  n.kind == .X && decide (0 < S.dimv n.dim) && M % S.dimv n.dim == 0 &&
    (List.range (S.dimv n.dim)).all (fun k => (P n.ph k).1 == 0) && st.ns.isPerm (n :: ns')

/-- The state after an X step: the node replaced by its divisibility constraint. -/
def xapply (S : Shape) (p : ℕ) (n : Node) (ns' : List Node) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs ++ [(S.dimv n.dim, xexpr st.bs (S.dimv n.dim) n)], st.c * S.dimv n.dim % p⟩

theorem valX_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (τ : ℕ → ℕ) (outs ins : List ℕ) (dim ph : ℕ) (hd : 0 < S.dimv dim)
    (hMd : M % S.dimv dim = 0) (hP : ∀ k < S.dimv dim, (P ph k).1 = 0) :
    tmv p w (valW S M P C τ ⟨.X, outs, ins, dim, ph⟩) =
      if S.dimv dim ∣ (outs.map τ).sum + (S.dimv dim - 1) * (ins.map τ).sum
      then (S.dimv dim : ZMod p) else 0 := by
  set d := S.dimv dim with hdd
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMd
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / d)) d := by
    have hMr : M / d = r := by rw [hr, Nat.mul_div_cancel_left _ hd]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have hv : tmv p w (valW S M P C τ ⟨.X, outs, ins, dim, ph⟩) =
      ∑ k ∈ range d, ((w : ZMod p) ^ (M / d)) ^ (k * ((outs.map τ).sum +
        (d - 1) * (ins.map τ).sum)) := by
    have hb : isBS ⟨.X, outs, ins, dim, ph⟩ = false := rfl
    simp only [valW, hb, Bool.false_eq_true, ite_false]
    simp only [tensorW, tensorT, tXT, tmv, List.map_map, Function.comp_def]
    rw [fsum_listR]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [hP k (List.mem_range.1 hk), ← pow_mul]
    push_cast
    ring
  rw [hv, geom_root p d _ _ hu hd]

theorem xstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (st : SSt) (n : Node) (ns' : List Node) (h : xOK S M P st n ns' = true) (τ : ℕ → ℕ) :
    sval S M P C p w st τ = sval S M P C p w (xapply S p n ns' st) τ := by
  simp only [xOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hX, hd⟩, hMd⟩, hP⟩, hperm⟩ := h
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only at hX hd hMd hP
  subst hX
  have hval := valX_eq S M P C p w hw hM (tval st.bs τ) outs ins dim ph hd hMd
    (fun k hk => by simpa using hP k (List.mem_range.2 hk))
  unfold sval xapply
  rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons, hval]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, cval, xexpr_eval, ZMod.natCast_mod, Nat.cast_mul]
  split_ifs <;> ring

/-- An X step over sums. -/
theorem sym_xstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R : List ℕ) (st st' : SSt) (n : Node) (ns' : List Node) (σ : ℕ → ℕ)
    (h : xOK S M P st n ns' = true) (hst : xapply S p n ns' st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  subst hst
  exact sumR_congr S.dim R _ _ σ fun τ _ _ => xstep_pt S M P C p w hw hM st n ns' h τ

/-- `xOK` without the phase entries. -/
def xOK0 (S : Shape) (M : ℕ) (st : SSt) (n : Node) (ns' : List Node) : Bool :=
  n.kind == .X && decide (0 < S.dimv n.dim) && M % S.dimv n.dim == 0 && st.ns.isPerm (n :: ns')

/-- An X step whose phase entries are zero by `hP`. -/
theorem sym_xstep0 (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R : List ℕ) (st st' : SSt) (n : Node) (ns' : List Node) (σ : ℕ → ℕ)
    (h : xOK0 S M st n ns' = true) (hP : ∀ k, (P n.ph k).1 = 0)
    (hst : xapply S p n ns' st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  have h' : xOK S M P st n ns' = true := by
    simp only [xOK0, Bool.and_eq_true] at h
    simp only [xOK, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨h.1, fun k _ => by simp [hP k]⟩, h.2⟩
  exact sym_xstep S M P C p w hw hM R st st' n ns' σ h' hst

/-! ## Bundled X steps -/

/-- `d ^ mult m` for a node of kind `.Bun m b`, else its dimension. -/
def xbN (S : Shape) (n : Node) : ℕ :=
  match n.kind with
  | .Bun m _ => S.dimv n.dim ^ S.mult m
  | _ => S.dimv n.dim

/-- A bundled X step on `n`, the others `ns'`: copies of an X spider with one output, no
inputs and zero phases. -/
def xbOK (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (st : SSt) (n : Node) (ns' : List Node) :
    Bool :=
  (match n.kind with | .Bun _ .X => true | _ => false) && n.ins.isEmpty &&
    n.outs.length == 1 && decide (0 < S.dimv n.dim) && M % S.dimv n.dim == 0 &&
    (List.range (S.dimv n.dim)).all (fun k => (P n.ph k).1 == 0) && st.ns.isPerm (n :: ns')

/-- The state after a bundled X step: the node replaced by `d ^ mult m ∣ x`. -/
def xbapply (S : Shape) (p : ℕ) (n : Node) (ns' : List Node) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs ++ [(xbN S n, xexpr st.bs (S.dimv n.dim) n)], st.c * xbN S n % p⟩

theorem tmv_foldr_tmul (p w : ℕ) :
    ∀ l : List Terms, tmv p w (l.foldr tmul (tc 1)) = (l.map (tmv p w)).prod
  | [] => by simp [tmv_tc]
  | a :: l => by simp [tmv_mul, tmv_foldr_tmul p w l]

theorem prod_range_ite (p : ℕ) (a : ZMod p) (c : ℕ → Prop) [DecidablePred c] :
    ∀ m : ℕ, ((List.range m).map fun i => if c i then a else 0).prod =
      if ∀ i < m, c i then a ^ m else 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_ite p a c m]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases h : ∀ i < m, c i
    · by_cases hm : c m
      · have : ∀ i < m + 1, c i := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h i hi
          · exact hm
        rw [if_pos h, if_pos hm, if_pos this, pow_succ]
      · have : ¬ ∀ i < m + 1, c i := fun h' => hm (h' m (Nat.lt_succ_self m))
        rw [if_neg hm, if_neg this, mul_zero]
    · have : ¬ ∀ i < m + 1, c i := fun h' => h fun i hi => h' i (Nat.lt_succ_of_lt hi)
      rw [if_neg h, if_neg this, zero_mul]

theorem digits_zero_iff (d m x : ℕ) (hd : 0 < d) :
    (∀ i < m, d ∣ digit d i x) ↔ d ^ m ∣ x := by
  constructor
  · intro h
    have h0 : ∀ i < m, digit d i x = digit d i 0 := fun i hi => by
      rw [Nat.eq_zero_of_dvd_of_lt (h i hi) (Nat.mod_lt _ hd)]
      simp [digit]
    have := mod_pow_of_digit d m x 0 h0
    rw [Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this
  · rintro ⟨q, rfl⟩ i hi
    unfold digit
    have e : d ^ m = d ^ i * (d * d ^ (m - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hd i), mul_assoc, Nat.mul_mod_right]
    exact dvd_zero d

theorem valXB_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (τ : ℕ → ℕ) (m o dim ph : ℕ) (hd : 0 < S.dimv dim)
    (hMd : M % S.dimv dim = 0) (hP : ∀ k < S.dimv dim, (P ph k).1 = 0) :
    tmv p w (valW S M P C τ ⟨.Bun m .X, [o], [], dim, ph⟩) =
      if S.dimv dim ^ S.mult m ∣ τ o then ((S.dimv dim ^ S.mult m : ℕ) : ZMod p) else 0 := by
  have h1 : ∀ v : ℕ, tmv p w (tXT M (P ph) (S.dimv dim) [v] []) =
      if S.dimv dim ∣ v then (S.dimv dim : ZMod p) else 0 := by
    intro v
    have := valX_eq S M P C p w hw hM (fun _ => v) [0] [] dim ph hd hMd hP
    simpa [valW, isBS, tensorW, tensorT] using this
  have hb : isBS ⟨.Bun m .X, [o], [], dim, ph⟩ = false := rfl
  simp only [valW, hb, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, tensorW,
    tensorT]
  rw [tmv_foldr_tmul, List.map_map]
  simp only [Function.comp_def, Kind.outCs, Kind.inCs, List.length_cons, List.length_nil,
    List.replicate, copyLegs, List.zipWith_cons_cons, List.zipWith_nil_left, List.map_nil,
    List.prod_nil, pow_one, h1]
  rw [prod_range_ite, Nat.cast_pow]
  by_cases h : S.dimv dim ^ S.mult m ∣ τ o
  · rw [if_pos ((digits_zero_iff _ _ _ hd).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((digits_zero_iff _ _ _ hd).1 h')), if_neg h]

theorem xbstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (st : SSt) (n : Node) (ns' : List Node) (h : xbOK S M P st n ns' = true) (τ : ℕ → ℕ) :
    sval S M P C p w st τ = sval S M P C p w (xbapply S p n ns' st) τ := by
  simp only [xbOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hX, hi⟩, ho⟩, hd⟩, hMd⟩, hP⟩, hperm⟩ := h
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only at hX hi ho hd hMd hP
  subst hi
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 ho
  cases kind with
  | Bun m b =>
    cases b <;> try (simp at hX; done)
    have hval := valXB_eq S M P C p w hw hM (tval st.bs τ) m o dim ph hd hMd
      (fun k hk => by simpa using hP k (List.mem_range.2 hk))
    unfold sval xbapply
    rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons, hval]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, cval, xexpr_eval, xbN, ZMod.natCast_mod, Nat.cast_mul, List.sum_cons,
      List.sum_nil, add_zero, mul_zero]
    split_ifs <;> ring
  | _ => simp at hX

/-- A bundled X step over sums. -/
theorem sym_xbstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R : List ℕ) (st st' : SSt) (n : Node) (ns' : List Node) (σ : ℕ → ℕ)
    (h : xbOK S M P st n ns' = true) (hst : xbapply S p n ns' st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  subst hst
  exact sumR_congr S.dim R _ _ σ fun τ _ _ => xbstep_pt S M P C p w hw hM st n ns' h τ

/-! ## Chains of steps -/

/-- A pinned delta step, an X step or a bundled X step. -/
inductive SStep where
  | d : ℕ → Src → LX → SStep
  | x : Node → SStep
  | xb : Node → SStep
  deriving DecidableEq, Repr

/-- The summed labels and state after one step, when it checks. -/
def stepS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p : ℕ) (U : List ℕ) (σ : ℕ → ℕ)
    (R : List ℕ) (st : SSt) : SStep → Option (List ℕ × SSt)
  | .d l src e => if dOK S S.dim U R st l src e then some (R.erase l, dapplyU U σ l e st) else none
  | .x n => if xOK S M P st n (st.ns.erase n) then some (R, xapply S p n (st.ns.erase n) st)
      else none
  | .xb n => if xbOK S M P st n (st.ns.erase n) then
      some (R, xbapply S p n (st.ns.erase n) st) else none

/-- The summed labels and state after the steps, when each checks. -/
def runS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p : ℕ) (U : List ℕ) (σ : ℕ → ℕ) :
    List ℕ → SSt → List SStep → Option (List ℕ × SSt)
  | R, st, [] => some (R, st)
  | R, st, s :: ss =>
    match stepS S M P p U σ R st s with
    | some (R', st') => runS S M P p U σ R' st' ss
    | none => none

theorem stepS_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U : List ℕ) (σ : ℕ → ℕ) (hU : ∀ x ∈ U, σ x < S.dim x) (R R' : List ℕ) (st st' : SSt)
    (s : SStep) (hUR : ∀ x ∈ U, x ∉ R) (h : stepS S M P p U σ R st s = some (R', st')) :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ ∧
      ∀ x ∈ U, x ∉ R' := by
  cases s with
  | d l src e =>
    simp only [stepS] at h
    split_ifs at h with hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : l ∈ R := by
      simp only [dOK, Bool.and_eq_true, List.contains_iff_mem] at hd
      exact hd.1.1.1.1.1.1
    have hR : R.Perm (R.erase l ++ [l]) :=
      (List.perm_cons_erase hl).trans (List.perm_append_singleton _ _).symm
    refine ⟨sym_dstepU S M P C p w U R (R.erase l) st _ l src e σ hU ?_ hR hd rfl, ?_⟩
    · exact List.all_eq_true.2 fun x hx => by simpa using hUR x hx
    · intro x hx hm
      exact hUR x hx (List.mem_of_mem_erase hm)
  | x n =>
    simp only [stepS] at h
    split_ifs at h with hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨sym_xstep S M P C p w hw hM R st _ n _ σ hx rfl, hUR⟩
  | xb n =>
    simp only [stepS] at h
    split_ifs at h with hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨sym_xbstep S M P C p w hw hM R st _ n _ σ hx rfl, hUR⟩

theorem runS_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U : List ℕ) (σ : ℕ → ℕ) (hU : ∀ x ∈ U, σ x < S.dim x) :
    ∀ (ss : List SStep) (R R' : List ℕ) (st st' : SSt), (∀ x ∈ U, x ∉ R) →
      runS S M P p U σ R st ss = some (R', st') →
      sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  intro ss
  induction ss with
  | nil =>
    intro R R' st st' _ h
    simp only [runS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons s ss ih =>
    intro R R' st st' hUR h
    simp only [runS] at h
    cases h1 : stepS S M P p U σ R st s with
    | none => rw [h1] at h; simp at h
    | some q =>
      obtain ⟨R1, st1⟩ := q
      rw [h1] at h
      obtain ⟨e1, hUR1⟩ := stepS_sound S M P C p w hw hM U σ hU R R1 st st1 s hUR h1
      rw [e1]
      exact ih R1 R' st1 st' hUR1 h

/-- A chain of steps over sums, checked at once. -/
theorem sym_run (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U R R' : List ℕ) (st st' : SSt) (ss : List SStep) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hUR : U.all (fun x => !R.contains x) = true)
    (h : runS S M P p U σ R st ss = some (R', st')) :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ :=
  runS_sound S M P C p w hw hM U σ hU ss R R' st st'
    (fun x hx => by simpa using List.all_eq_true.1 hUR x hx) h

/-- `p` is prime by Lucas's test with the witness `g`, the prime factors `ps` of `p - 1` and
powers by `b`-bit square-and-multiply. -/
theorem prime_lucasB (b p g : ℕ) (hp : 1 < p) (hpb : p < 2 ^ b) (ps : List (ℕ × ℕ))
    (hfac : (ps.map fun x => x.1 ^ x.2).prod = p - 1) (hps : ∀ x ∈ ps, x.1.Prime)
    (h1 : pm p b g (p - 1) = 1) (h2 : ps.all (fun x => pm p b g ((p - 1) / x.1) != 1) = true) :
    p.Prime := by
  have key : ∀ l, l < 2 ^ b → ((g : ZMod p) ^ l = 1 ↔ pm p b g l = 1) := by
    intro l hl
    rw [pm_eq p b g l hl, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp]
  have hlt : p - 1 < 2 ^ b := by omega
  refine lucas_primality p (g : ZMod p) ((key _ hlt).2 h1) ?_
  intro q hq hqd
  obtain ⟨x, hx, rfl⟩ := prime_mem_of_dvd q hq ps hps (hfac ▸ hqd)
  have := List.all_eq_true.1 h2 x hx
  simp only [bne_iff_ne, ne_eq] at this
  exact fun h => this ((key _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)).1 h)

/-- `p` is prime by Lucas's test with the witness `g` and the prime factors `ps` of `p - 1`. -/
theorem prime_lucas (p g : ℕ) (hp : 1 < p) (hpb : p < 2 ^ 64) (ps : List (ℕ × ℕ))
    (hfac : (ps.map fun x => x.1 ^ x.2).prod = p - 1) (hps : ∀ x ∈ ps, x.1.Prime)
    (h1 : pm p 64 g (p - 1) = 1) (h2 : ps.all (fun x => pm p 64 g ((p - 1) / x.1) != 1) = true) :
    p.Prime :=
  prime_lucasB 64 p g hp hpb ps hfac hps h1 h2

/-! ## Substituted leaves from closed forms -/

theorem zip_map_nfVal (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (ρ ρ' : ℕ → ℕ) :
    ∀ (g : List Node) (hs : List NF), hs.length = g.length →
      (∀ q ∈ g.zip hs, nfOK S M P p w q.1 q.2 = true) →
      (∀ n ∈ g, ∀ x ∈ n.outs ++ n.ins, ρ x = ρ' x) →
      ((g.zip hs).map fun q => nfVal S M P C p w q.1 ρ q.2) =
        g.map fun n => tmN p w M (valW S M P C ρ' n)
  | [], [], _, _, _ => rfl
  | n :: g, h :: hs, hl, hok, hρ => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [zip_map_nfVal S M P C p w ρ ρ' g hs (by simpa using hl)
      (fun q hq => hok q (by simp [hq])) (fun m hm => hρ m (by simp [hm])),
      nfVal_eq S M P C p w n h (hok (n, h) (by simp)),
      valW_congr S M P C n _ _ (hρ n (by simp))]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- The product mod `p` of the closed-form residues `hs` of `g` at the values `vs` of `sc`, leg
`x` the value of `es`'s entry at `x`. -/
def svGen (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (g : List Node) (hs : List NF) (es : List (ℕ × LX)) (sc vs : List ℕ) : ℕ :=
  ((g.zip hs).map fun q => nfVal S M P C p w q.1
    (fun x => ((es.lookup x).getD (.v x)).eval (fun y => vs.getD (sc.idxOf y) 0)) q.2).foldr
    (fun a b => a * b % p) 1

/-- The checks of `leafS_ofV` besides the table: scopes, closed forms, and `es` the normalised
substituted legs. -/
def leafSVc (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (t : BT) (g : List Node) (sc : List ℕ) (F : RFac)
    (hs : List NF) (es : List (ℕ × LX)) : Bool :=
  F.scope.all (sc.contains ·) && sc.all (F.scope.contains ·) && hs.length == g.length &&
  (g.zip hs).all (fun q => nfOK S M P p w q.1 q.2) &&
  g.all (fun n => (nlegs n).all fun x =>
    es.lookup x == some (((t.look x).getD (.v x)).norm U σ) &&
    (((t.look x).getD (.v x)).norm U σ).vars.all (sc.contains ·))

theorem leafT_ofV (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (t : BT) (g : List Node) (sc : List ℕ) (F : RFac) (hs : List NF)
    (es : List (ℕ × LX)) (h : leafSVc S M P p w U σ t g sc F hs es = true)
    (hF : F.table = vdesc S.dim (svGen S M P C p w g hs es F.scope) F.scope []) :
    leafT S M P C p w U σ t g sc F = true := by
  simp only [leafSVc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hs1, hs2⟩, hl⟩, hok⟩, hv⟩ := h
  have hv' : ∀ n ∈ g, ∀ x ∈ nlegs n, (((t.look x).getD (.v x)).norm U σ).vars.all
      (sc.contains ·) = true := fun n hn x hx => by
    have := (List.all_eq_true.1 (List.all_eq_true.1 hv n hn)) x hx
    simp only [Bool.and_eq_true] at this
    exact this.2
  simp only [leafT, Bool.and_eq_true, hs1, true_and, List.all_eq_true, beq_iff_eq]
  refine ⟨fun n hn x hx => List.all_eq_true.1 (hv' n hn x hx), ?_⟩
  intro τ hτ
  have hlt := assigns_lt S.dim sc τ hτ
  have hsc : ∀ y ∈ sc, y ∈ F.scope := fun y hy => by
    simpa using (List.all_eq_true.1 hs2) y hy
  have hFs : ∀ y ∈ F.scope, y ∈ sc := fun y hy => by
    simpa using (List.all_eq_true.1 hs1) y hy
  rw [RFac.at, hF, vdesc_get _ _ τ _ _ fun y hy => hlt y (hFs y hy), List.nil_append]
  unfold svGen
  congr 1
  simp only [valQ_eq]
  refine zip_map_nfVal S M P C p w _ _ g hs hl (List.all_eq_true.1 hok) ?_
  intro n hn x hx
  have hx' : x ∈ nlegs n := by simpa [nlegs] using hx
  have he := (List.all_eq_true.1 (List.all_eq_true.1 hv n hn)) x hx'
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  rw [he.1, Option.getD_some]
  apply LX.eval_congr
  intro y hy
  have hy' : y ∈ sc := by
    have := (List.all_eq_true.1 (hv' n hn x hx')) y hy
    simpa using this
  exact getD_idxOf τ F.scope y (hsc y hy')

theorem leafS_ofV (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (t : BT) (ht : toBT bs = t) (g : List Node)
    (sc : List ℕ) (F : RFac) (hs : List NF) (es : List (ℕ × LX))
    (h : leafSVc S M P p w U σ t g sc F hs es = true)
    (fs : List ℕ) (hF : F = ⟨fs, vdesc S.dim (svGen S M P C p w g hs es fs) fs []⟩) :
    leafS S M P C p w U σ bs g sc F = true := by
  subst hF
  exact leafS_ofT S M P C p w U σ bs t ht g sc _ (leafT_ofV S M P C p w U σ t g sc _ hs es h rfl)

/-- The checks of `leafQ_ofV` besides the table: scopes and `e` the normalised constraint. -/
def leafQVc (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX) (sc : List ℕ) (F : RFac) (e : LX) : Bool :=
  F.scope.all (sc.contains ·) && sc.all (F.scope.contains ·) && q.2.norm U σ == e &&
    e.vars.all (sc.contains ·)

theorem leafQ_ofV (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX) (sc : List ℕ)
    (F : RFac) (e : LX) (h : leafQVc U σ q sc F e = true)
    (fs : List ℕ) (hF0 : F = ⟨fs, vdesc D (fun vs =>
      if q.1 ∣ e.eval (fun y => vs.getD (fs.idxOf y) 0) then 1 else 0) fs []⟩) :
    leafQ p D U σ q sc F = true := by
  have hF : F.table = vdesc D (fun vs =>
      if q.1 ∣ e.eval (fun y => vs.getD (F.scope.idxOf y) 0) then 1 else 0) F.scope [] := by
    subst hF0
    rfl
  simp only [leafQVc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs1, hs2⟩, he⟩, hv⟩ := h
  subst he
  simp only [leafQ, Bool.and_eq_true, hs1, hv, true_and, List.all_eq_true, beq_iff_eq]
  intro τ hτ
  have hlt := assigns_lt D sc τ hτ
  have hsc : ∀ y ∈ sc, y ∈ F.scope := fun y hy => by
    simpa using (List.all_eq_true.1 hs2) y hy
  have hFs : ∀ y ∈ F.scope, y ∈ sc := fun y hy => by
    simpa using (List.all_eq_true.1 hs1) y hy
  rw [RFac.at, hF, vdesc_get _ _ τ _ _ fun y hy => hlt y (hFs y hy), List.nil_append]
  have he : (q.2.norm U σ).eval (fun y => (F.scope.map τ).getD (F.scope.idxOf y) 0) =
      (q.2.norm U σ).eval τ := by
    apply LX.eval_congr
    intro y hy
    exact getD_idxOf τ F.scope y (hsc y (by simpa using (List.all_eq_true.1 hv) y hy))
  rw [he]

/-! ## Combination leaves -/

/-- The level of subtables `g j, g (j + 1), …`, `n` of them. -/
def RT.gen (g : ℕ → RT) : ℕ → ℕ → RT
  | 0, _ => .nil
  | n + 1, j => .cons (g j) (RT.gen g n (j + 1))

/-- The number whose `w`-bit chunks, lowest first, are `cs`. -/
def natChunks (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + natChunks w cs <<< w

/-- The table over levels of the dimensions `ds` whose entries, `b` bits each, sit in `n`
with the first subtable lowest; a level of equal leaves is that leaf. -/
def RT.unpk (b : ℕ) : List ℕ → ℕ → RT
  | [], n => .leaf (n % 2 ^ b)
  | d :: ds, n =>
    RT.pack (RT.gen (fun j => RT.unpk b ds (n >>> (j * (b * ds.prod)) % 2 ^ (b * ds.prod))) d 0)

theorem RT.gen_child (g : ℕ → RT) :
    ∀ (n j k : ℕ), k < n → (RT.gen g n j).child k = g (j + k) := by
  intro n
  induction n with
  | zero => intro j k h; omega
  | succ n ih =>
    intro j k h
    cases k with
    | zero => rfl
    | succ k =>
      show (RT.gen g n (j + 1)).child k = g (j + (k + 1))
      rw [ih (j + 1) k (by omega), Nat.add_assoc, Nat.add_comm 1 k]

/-- The table with `d` subtables per level over the labels `sc`, its entry `f` of the
assignment, labels outside `sc` read from `ρ`. -/
def fnRT (d : ℕ) (f : (ℕ → ℕ) → ℕ) : List ℕ → (ℕ → ℕ) → RT
  | [], ρ => .leaf (f ρ)
  | x :: xs, ρ => RT.gen (fun j => fnRT d f xs (Function.update ρ x j)) d 0

theorem fnRT_get (d : ℕ) (f : (ℕ → ℕ) → ℕ) :
    ∀ (sc : List ℕ) (ρ τ : ℕ → ℕ), (∀ y ∈ sc, τ y < d) →
      (fnRT d f sc ρ).get τ sc = f (fun y => if y ∈ sc then τ y else ρ y) := by
  intro sc
  induction sc with
  | nil => intro ρ τ _; simp [fnRT, RT.get]
  | cons x xs ih =>
    intro ρ τ h
    show RT.get τ xs ((RT.gen _ d 0).child (τ x)) = _
    rw [RT.gen_child _ d 0 (τ x) (h x (by simp)), Nat.zero_add,
      ih _ τ fun y hy => h y (by simp [hy])]
    congr 1
    funext y
    by_cases hy : y ∈ xs
    · simp [hy]
    · by_cases e : y = x
      · subst e; simp [hy]
      · simp [hy, e]

/-- The table over `sc` whose entry is `tab` at the value of `e` mod `d`. -/
def linRT (sc : List ℕ) (e : LX) (d : ℕ) (tab : List ℕ) : RT :=
  fnRT d (fun ρ => tab.getD (e.eval ρ % d) 0) sc fun _ => 0

theorem linRT_get (sc : List ℕ) (e : LX) (d : ℕ) (tab : List ℕ) (τ : ℕ → ℕ)
    (hv : ∀ y ∈ e.vars, y ∈ sc) (hτ : ∀ y ∈ sc, τ y < d) :
    (RFac.mk sc (linRT sc e d tab)).at τ = tab.getD (e.eval τ % d) 0 := by
  simp only [RFac.at, linRT]
  rw [fnRT_get d _ sc _ τ hτ, LX.eval_congr _ τ e fun y hy => by simp [hv y hy]]

/-! ## Eliminations through a delta factor -/

/-- The coefficient of `l` in an expression of labels, constants, sums and multiples. -/
def LX.ulin (l : ℕ) : LX → Option ℕ
  | .v x => some (if x = l then 1 else 0)
  | .c _ => some 0
  | .add a b => (a.ulin l).bind fun x => (b.ulin l).map (x + ·)
  | .mul k a => (a.ulin l).map (k * ·)
  | _ => none

theorem LX.eval_ulin (l : ℕ) (τ : ℕ → ℕ) (j : ℕ) : ∀ (e : LX) (c : ℕ), e.ulin l = some c →
    e.eval (Function.update τ l j) = c * j + e.eval (Function.update τ l 0) := by
  intro e
  induction e with
  | v x =>
    intro c h
    simp only [LX.ulin, Option.some.injEq] at h
    subst h
    by_cases hx : x = l
    · subst hx; simp [LX.eval]
    · simp [LX.eval, hx, Function.update_apply]
  | c k => intro c h; simp only [LX.ulin, Option.some.injEq] at h; subst h; simp [LX.eval]
  | add a b iha ihb =>
    intro c h
    cases ha : a.ulin l <;> cases hb : b.ulin l <;> simp [LX.ulin, ha, hb] at h
    subst h
    simp only [LX.eval, iha _ ha, ihb _ hb]
    ring
  | mul k a iha =>
    intro c h
    cases ha : a.ulin l <;> simp [LX.ulin, ha] at h
    subst h
    simp only [LX.eval, iha _ ha]
    ring
  | div a k _ => intro c h; simp [LX.ulin] at h
  | mod a k _ => intro c h; simp [LX.ulin] at h
  | neg a n _ => intro c h; simp [LX.ulin] at h

theorem delta_root (d c c' E j : ℕ) (hinv : c * c' % d = 1) (hj : j < d)
    (h : (c * j + E) % d = 0) : j = negN d (E * c') := by
  have hd1 : d ≠ 1 := by intro h1; rw [h1, Nat.mod_one] at hinv; exact absurd hinv (by decide)
  have hd : 1 < d := by omega
  have hc : c * c' ≡ 1 [MOD d] := by
    unfold Nat.ModEq; rw [hinv, Nat.mod_eq_of_lt hd]
  have h0 : c * j + E ≡ 0 [MOD d] := by unfold Nat.ModEq; rw [h, Nat.zero_mod]
  have h1 : c * c' * j ≡ 1 * j [MOD d] := Nat.ModEq.mul_right j hc
  have h2 : c' * (c * j + E) ≡ c' * 0 [MOD d] := Nat.ModEq.mul_left c' h0
  have h3 : j + E * c' ≡ 0 [MOD d] :=
    calc j + E * c' ≡ c * c' * j + E * c' [MOD d] := Nat.ModEq.add_right _ (by simpa using h1.symm)
      _ = c' * (c * j + E) := by ring
      _ ≡ 0 [MOD d] := by simpa using h2
  exact eq_negN d _ j hj (by simpa [Nat.ModEq] using h3)

theorem rfold_zero (p : ℕ) (σ : ℕ → ℕ) (F : RFac) (h0 : F.at σ = 0) :
    ∀ Fs : List RFac, F ∈ Fs → rfold p Fs σ = 0 := by
  intro Fs
  induction Fs with
  | nil => intro h; simp at h
  | cons G Gs ih =>
    intro h
    simp only [rfold, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp [h0]
    · have := ih h
      simp only [rfold] at this
      simp [this]

theorem sum_range_single (f : ℕ → ℕ) (j0 : ℕ) : ∀ d, j0 < d → (∀ j < d, j ≠ j0 → f j = 0) →
    ((List.range d).map f).sum = f j0 := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ n ih =>
    intro h hz
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hn : j0 = n
    · subst hn
      have : ((List.range j0).map f).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          exact hz j (by simp at hj; omega) (by simp at hj; omega)
      simp [this]
    · rw [ih (by omega) fun j hj hne => hz j (by omega) hne]
      simp [hz n (by omega) (Ne.symm hn)]

theorem getD_tail_zero (tab : List ℕ) (h : ∀ x ∈ tab.drop 1, x = 0) (k : ℕ)
    (hk : k ≠ 0) : tab.getD k 0 = 0 := by
  cases tab with
  | nil => simp
  | cons a t =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [List.drop_succ_cons, List.drop_zero] at h
    simp only [List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD]
    cases ht : t[k]? with
    | none => rfl
    | some v => exact h v (List.mem_of_getElem? ht)

/-- `l` and the labels of `e` lie in `sc`, all of dimension `d`, `e` linear in `l` with
coefficient `c` inverse to `c'` mod `d`, and `tab` zero past its first entry. -/
def deltaOK (D : ℕ → ℕ) (l : ℕ) (sc : List ℕ) (e : LX) (d c c' : ℕ) (tab : List ℕ) : Bool :=
  decide (0 < d) && sc.contains l && sc.all (fun y => D y == d) && e.vars.all sc.contains &&
    e.ulin l == some c && c * c' % d == 1 && (tab.drop 1).all (· == 0)

/-- The entry condition of `elimR` at `τ` with `l` read at the root of the delta factor. -/
def elimVD (p : ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (e : LX) (d c' : ℕ) (τ : ℕ → ℕ) :
    Bool :=
  new.at τ == rfold p (Fs.filter fun F => F.scope.contains l)
    (Function.update τ l (negN d (e.eval (Function.update τ l 0) * c'))) % p

theorem elimV_delta (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (sc : List ℕ)
    (e : LX) (d c c' : ℕ) (tab : List ℕ) (hF : RFac.mk sc (linRT sc e d tab) ∈ Fs)
    (hok : deltaOK D l sc e d c c' tab = true) (hS : elimS l Fs new = true) (τ : ℕ → ℕ)
    (hτ : τ ∈ assigns D new.scope) (h : elimVD p l Fs new e d c' τ = true) :
    elimV p D l Fs new τ = true := by
  simp only [deltaOK, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq]
    at hok
  obtain ⟨⟨⟨⟨⟨⟨hd, hl⟩, hD⟩, hv⟩, hlin⟩, hinv⟩, htab⟩ := hok
  simp only [elimS, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_filter] at hS
  have hFi : RFac.mk sc (linRT sc e d tab) ∈ Fs.filter fun F => F.scope.contains l := by
    simp [hF, hl]
  have hsc : ∀ y ∈ sc, y = l ∨ y ∈ new.scope := fun y hy => hS.2 _ ⟨hF, by simpa using hl⟩ y hy
  have hDl : D l = d := hD l hl
  have hlt := assigns_lt D new.scope τ hτ
  have hat : ∀ j < d, (RFac.mk sc (linRT sc e d tab)).at (Function.update τ l j) =
      tab.getD ((c * j + e.eval (Function.update τ l 0)) % d) 0 := by
    intro j hj
    rw [linRT_get sc e d tab _ hv, LX.eval_ulin l τ j e c hlin]
    intro y hy
    by_cases hyl : y = l
    · subst hyl; simpa using hj
    · rw [Function.update_of_ne hyl]
      rcases hsc y hy with h' | h'
      · exact absurd h' hyl
      · rw [← hD y hy]; exact hlt y h'
  unfold elimV
  rw [hDl, sum_range_single _ (negN d (e.eval (Function.update τ l 0) * c')) d
    (negN_lt _ _ hd) fun j hj hne => rfold_zero p _ _ (by
      rw [hat j hj]
      exact getD_tail_zero tab htab _ fun h0 => hne (delta_root d c c' _ j hinv hj h0)) _ hFi]
  exact h

/-- The delta entry conditions at the assignments of `rest` with `pre` set to `vs`. -/
def elimDC (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (e : LX) (d c' : ℕ)
    (pre rest vs : List ℕ) : Bool :=
  (assigns D rest).all fun τ => elimVD p l Fs new e d c' (setL pre vs τ)

theorem elimR_dchunks (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (sc : List ℕ)
    (e : LX) (d c c' : ℕ) (tab : List ℕ) (i : ℕ)
    (hF : Fs[i]? = some (RFac.mk sc (linRT sc e d tab)))
    (hok : deltaOK D l sc e d c c' tab = true) (pre rest : List ℕ) (hs : new.scope = pre ++ rest)
    (h0 : elimS l Fs new = true) (vss : List (List ℕ)) (hv : combos D pre = vss)
    (h : vss.all (fun vs => elimDC p D l Fs new e d c' pre rest vs) = true) :
    elimR p D l Fs new = true := by
  rw [elimR_split, h0, Bool.true_and, List.all_eq_true]
  intro τ' hτ'
  have hm := hτ'
  rw [hs] at hτ'
  obtain ⟨vs, hvs, τ, hτ, rfl⟩ := assigns_append_mem D rest pre τ' hτ'
  rw [hv] at hvs
  exact elimV_delta p D l Fs new sc e d c c' tab (List.mem_of_getElem? hF) hok h0 _ hm
    ((List.all_eq_true.1 ((List.all_eq_true.1 h) vs hvs)) τ hτ)

/-- A formal sum's coefficients and exponents mod `M` at `ζ ↦ w` mod `p`. -/
def tmNg (p w M : ℕ) (u : List (ℤ × ℕ)) : ℕ :=
  u.foldr (fun q acc => ((q.1 % (p : ℤ)).toNat * pm p M w (q.2 % M) + acc) % p) 0

theorem tmN_eq_g (p w M : ℕ) (t : Terms) :
    tmN p w M t = tmNg p w M (t.map fun q => (q.1, q.2.1 % M)) := by
  induction t with
  | nil => rfl
  | cons q t ih =>
    simp only [tmN, tmNg, List.foldr_cons, List.map_cons, Nat.mod_mod] at ih ⊢
    rw [ih]

theorem tXT_comb (p w M : ℕ) (Pk : ℕ → ℕ × List ℤ) (d : ℕ) (os is : List ℕ)
    (hM : M % d = 0) :
    tmN p w M (tXT M Pk d os is) = tmN p w M (tXT M Pk d [(os.sum + (d - 1) * is.sum) % d] []) := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hM
  rw [tmN_eq_g, tmN_eq_g]
  congr 1
  simp only [tXT, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Prod.mk.injEq, true_and, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.mul_zero]
  set A := os.sum + (d - 1) * is.sum
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at hq; subst hq; simp
  have hMd : M / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
  rw [hMd]
  have h1 : (P : ℕ) → P + q * (k * os.sum) + q * ((d - 1) * (k * is.sum)) = P + q * (k * A) := by
    intro P; simp only [A]; ring
  have h2 : q * (k * A) % M = q * (k * (A % d)) % M := by
    rw [hq, Nat.mul_comm d q, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod k A,
      Nat.mul_mod k (A % d), Nat.mod_mod]
  rw [h1, Nat.add_mod, h2, ← Nat.add_mod]

/-- A single X spider `n` of dimension `d`, its labels in `sc`, `F`'s labels `sc'` among them
of dimension `d`, `e` its output legs plus `d - 1` times its input legs under the bindings, and
`tab` its residue at each value of `e` mod `d`. -/
def leafL (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p w : ℕ) (U : List ℕ) (σ : ℕ → ℕ)
    (bs : List (ℕ × LX)) (n : Node) (sc sc' : List ℕ) (e : LX) (d : ℕ) (tab : List ℕ) : Bool :=
  n.kind == .X && S.dimv n.dim == d && decide (0 < d) && M % d == 0 &&
    sc'.all (fun x => sc.contains x && S.dim x == d) &&
    (xexpr bs d n).norm U σ == e && e.vars.all (sc'.contains ·) &&
    (nlegs n).all (fun x => ((texpr bs x).norm U σ).vars.all (sc.contains ·)) &&
    (List.range d).all fun s => tab.getD s 0 == tmN p w M (tXT M (P n.ph) d [s] []) * 1 % p

theorem leafL_leafS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (n : Node) (sc sc' : List ℕ) (e : LX) (d : ℕ)
    (tab : List ℕ) (h : leafL S M P p w U σ bs n sc sc' e d tab = true) :
    leafS S M P C p w U σ bs [n] sc ⟨sc', linRT sc' e d tab⟩ = true := by
  simp only [leafL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hdim⟩, hd⟩, hM⟩, hsc⟩, he⟩, hev⟩, hlv⟩, htab⟩ := h
  simp only [leafS, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq,
    List.mem_singleton, forall_eq]
  refine ⟨⟨fun x hx => (hsc x hx).1, hlv⟩, fun τ hτ => ?_⟩
  have hτd : ∀ y ∈ sc', τ y < d := fun y hy =>
    (hsc y hy).2 ▸ assigns_lt S.dim sc τ hτ y (hsc y hy).1
  rw [linRT_get sc' e d tab τ hev hτd]
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only at hX hdim
  subst hX hdim
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [valQ_eq]
  show _ = tmN p w M (tXT M (P ph) (S.dimv dim) _ _) * 1 % p
  rw [tXT_comb p w M _ _ _ _ hM]
  have hA : ((outs.map fun x => ((texpr bs x).norm U σ).eval τ).sum +
      (S.dimv dim - 1) * (ins.map fun x => ((texpr bs x).norm U σ).eval τ).sum) = e.eval τ := by
    rw [← he, LX.norm_eval, xexpr_eval]
    simp only [LX.norm_eval]
    rfl
  rw [hA]
  exact (htab _ (Nat.mod_lt _ hd)).symm ▸ rfl

/-! ## Z steps -/

/-- The constraints `d ∣ e_i + (d - 1) e_0` of a Z spider's legs `e_0, e_1, …`. -/
def zcons (bs : List (ℕ × LX)) (d : ℕ) (n : Node) : List (ℕ × LX) :=
  match nlegs n with
  | [] => []
  | x :: xs => xs.map fun y => (d, .add (texpr bs y) (.mul (d - 1) (texpr bs x)))

/-- A Z step on the node `n`, the others `ns'`: zero phases, at least one leg, each leg
expression reading labels of `R` or `U` and below the dimension. -/
def zOK (S : Shape) (P : ℕ → ℕ → ℕ × List ℤ) (U R : List ℕ) (st : SSt) (n : Node)
    (ns' : List Node) : Bool :=
  n.kind == .Z && decide (0 < S.dimv n.dim) &&
    (List.range (S.dimv n.dim)).all (fun k => (P n.ph k).1 == 0) && !(nlegs n).isEmpty &&
    (nlegs n).all (fun x => (texpr st.bs x).vars.all (fun y => R.contains y || U.contains y) &&
      decide ((texpr st.bs x).ub S.dim < S.dimv n.dim)) && st.ns.isPerm (n :: ns')

/-- The state after a Z step: the node replaced by its leg constraints. -/
def zapply (S : Shape) (n : Node) (ns' : List Node) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs ++ zcons st.bs (S.dimv n.dim) n, st.c⟩

theorem dvd_zleg (d u v : ℕ) (hu : u < d) (hv : v < d) : d ∣ u + (d - 1) * v ↔ u = v := by
  have hd : 0 < d := by omega
  have key : u + (d - 1) * v + v = u + d * v := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  constructor
  · intro h
    have h1 : (u + (d - 1) * v + v) % d = v % d := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]
    rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
    exact h1
  · rintro rfl
    refine ⟨u, ?_⟩
    have : u + (d - 1) * u + u = d * u + u := by rw [key]; ring
    omega

theorem prod_ite_eq (p : ℕ) (v : ℕ) : ∀ rest : List ℕ,
    (rest.map fun u => if u = v then (1 : ZMod p) else 0).prod =
      if rest.all (· == v) then 1 else 0
  | [] => by simp
  | u :: rest => by
    rw [List.map_cons, List.prod_cons, prod_ite_eq p v rest]
    by_cases h : u = v <;> simp [h]

theorem valZ0_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (outs ins : List ℕ) (dim ph x : ℕ) (xs : List ℕ) (hL : outs ++ ins = x :: xs)
    (hx : τ x < S.dimv dim) (hP : (P ph (τ x)).1 = 0) :
    tmv p w (valW S M P C τ ⟨.Z, outs, ins, dim, ph⟩) =
      (xs.map fun y => if τ y = τ x then (1 : ZMod p) else 0).prod := by
  have hb : isBS ⟨.Z, outs, ins, dim, ph⟩ = false := rfl
  simp only [valW, hb, Bool.false_eq_true, ite_false, tensorW, tensorT]
  rw [← List.map_append, hL, ← tZQ_eq, List.map_cons]
  have := prod_ite_eq p (τ x) (xs.map τ)
  rw [List.map_map] at this
  simp only [Function.comp_def] at this
  rw [this]
  by_cases h : (xs.map τ).all (· == τ x) = true
  · simp [tZQ, h, hx, tmv, hP]
  · simp only [tZQ, Bool.and_eq_true, decide_eq_true_eq]
    rw [ite_eq_right_iff.2 (fun h' => absurd h'.1 h), ite_eq_right_iff.2 (fun h' => absurd h' h)]
    simp [tmv]

/-! ## Geometric steps over several Fourier boxes -/

/-- A Z spider of dimension `D l` whose legs all read exactly `l` and whose phase is zero below
`D l`. -/
def ztriv (S : Shape) (P : ℕ → ℕ → ℕ × List ℤ) (D : ℕ → ℕ) (bs : List (ℕ × LX)) (l : ℕ)
    (n : Node) : Bool :=
  n.kind == .Z && S.dimv n.dim == D l && !(nlegs n).isEmpty &&
    (nlegs n).all (fun x => texpr bs x == .v l) && (List.range (D l)).all fun k => (P n.ph k).1 == 0

theorem ztriv_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (D : ℕ → ℕ) (bs : List (ℕ × LX)) (l : ℕ) (n : Node) (h : ztriv S P D bs l n = true)
    (τ : ℕ → ℕ) (j : ℕ) (hj : j < D l) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) n) = 1 := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only [ztriv, nlegs, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, hd⟩, hne⟩, hl⟩, hP⟩ := h
  subst hk
  have hv : ∀ x ∈ outs ++ ins, tval bs (Function.update τ l j) x = j := by
    intro x hx
    simp [tval, hl x hx, LX.eval]
  obtain ⟨x, xs, hL⟩ := List.exists_cons_of_ne_nil hne
  have hx : x ∈ outs ++ ins := by rw [hL]; simp
  rw [valZ0_eq S M P C p w _ outs ins dim ph x xs hL (by rw [hv x hx, hd]; exact hj)
    (by rw [hv x hx]; exact hP j hj)]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  have hy' : y ∈ outs ++ ins := by rw [hL]; simp [hy]
  simp [hv y hy', hv x hx]

/-- The sum of a list of expressions. -/
def fsum : List LX → LX
  | [] => .c 0
  | X :: Xs => .add X (fsum Xs)

theorem fprod_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (D : ℕ → ℕ) (bs : List (ℕ × LX)) (l : ℕ) (τ : ℕ → ℕ) (j : ℕ) :
    ∀ (fs : List Node) (Xs : List LX), fs.map (fleg bs l) = Xs.map some →
      (∀ n ∈ fs, S.dimv n.dim = D l) →
      (fs.map fun n => tmv p w (valW S M P C (tval bs (Function.update τ l j)) n)).prod =
        ((w : ZMod p) ^ (M / D l)) ^ (j * (fsum Xs).eval τ) := by
  intro fs
  induction fs with
  | nil =>
    intro Xs h _
    cases Xs with
    | nil => simp [fsum, LX.eval]
    | cons _ _ => simp at h
  | cons n fs ih =>
    intro Xs h hd
    cases Xs with
    | nil => simp at h
    | cons X Xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.prod_cons, fleg_val S M P C p w bs l n X h.1 τ j,
        hd n List.mem_cons_self, ih Xs h.2 fun m hm => hd m (List.mem_cons_of_mem _ hm)]
      simp only [fsum, LX.eval, mul_add, pow_add]

/-- A geometric step on `l` over the Fourier boxes `fs` with other legs `Xs`, dropping the Z
spiders `zs`, the others `ns'`. -/
def gOKn (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (D : ℕ → ℕ) (R : List ℕ) (st : SSt)
    (l : ℕ) (fs zs ns' : List Node) (Xs : List LX) : Bool :=
  R.contains l && blook st.bs l == none && fs.map (fleg st.bs l) == Xs.map some &&
    fs.all (fun n => S.dimv n.dim == D l) && decide (0 < D l) && M % D l == 0 &&
    st.ns.isPerm (fs ++ zs ++ ns') && zs.all (ztriv S P D st.bs l) &&
    nfree st.bs l ns' && st.cs.all (fun q => !q.2.vars.contains l)

/-- The state after a geometric step over several Fourier boxes. -/
def gapplyn (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (ns' : List Node) (Xs : List LX) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs ++ [(D l, fsum Xs)], st.c * D l % p⟩

theorem gstepn_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M) (D : ℕ → ℕ)
    (R : List ℕ) (st : SSt) (l : ℕ) (fs zs ns' : List Node) (Xs : List LX)
    (h : gOKn S M P D R st l fs zs ns' Xs = true) (τ : ℕ → ℕ) :
    ∑ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      sval S M P C p w (gapplyn p D l ns' Xs st) τ := by
  simp only [gOKn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hf⟩, hd⟩, hN⟩, hMN⟩, hperm⟩, hz⟩, hns⟩, hcs⟩ := h
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMN
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / D l)) (D l) := by
    have hMr : M / D l = r := by rw [hr, Nat.mul_div_cancel_left _ hN]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have hA : ∀ j, (ns'.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
      = (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [node_frame S M P C st.bs l j n (nfree_nmen _ _ _ hns n hn) τ]
  have hB : ∀ j, (st.cs.map fun q => cval p q (Function.update τ l j)).prod =
      (st.cs.map fun q => cval p q τ).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro q hq
    exact cons_frame p q l j (hcs q hq) τ
  have hval : ∀ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      (st.c : ZMod p) * (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod *
        (st.cs.map fun q => cval p q τ).prod *
        ((w : ZMod p) ^ (M / D l)) ^ (j * (fsum Xs).eval τ) := by
    intro j hj
    have hZ : (zs.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
        = 1 :=
      List.prod_eq_one fun a ha => by
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
        exact ztriv_val S M P C p w D st.bs l n (hz n hn) τ j (Finset.mem_range.1 hj)
    unfold sval
    rw [(hperm.map _).prod_eq, List.map_append, List.map_append, List.prod_append,
      List.prod_append, fprod_val S M P C p w D st.bs l τ j fs Xs hf hd, hZ, hA, hB]
    ring
  rw [Finset.sum_congr rfl hval]
  simp only [← Finset.mul_sum, geom_root p (D l) _ _ hu hN]
  unfold sval gapplyn
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, cval, ZMod.natCast_mod, Nat.cast_mul]
  by_cases hdv : D l ∣ (fsum Xs).eval τ <;>
    simp only [hdv, ite_true, ite_false, mul_one, mul_zero] <;> ring

/-- A geometric step over several Fourier boxes, over sums. -/
theorem sym_gstepn (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R R' : List ℕ) (st st' : SSt) (l : ℕ) (fs zs ns' : List Node) (Xs : List LX)
    (σ : ℕ → ℕ) (hR : R.Perm (R' ++ [l])) (h : gOKn S M P S.dim R st l fs zs ns' Xs = true)
    (hst : gapplyn p S.dim l ns' Xs st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  exact sumR_step S.dim p _ _ R R' l σ hR fun τ _ _ =>
    gstepn_pt S M P C p w hw hM S.dim R st l fs zs ns' Xs h τ

theorem zstep_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R : List ℕ) (st : SSt) (n : Node) (ns' : List Node)
    (h : zOK S P U R st n ns' = true) (τ : ℕ → ℕ)
    (hτ : ∀ x, (x ∈ R ∨ x ∈ U) → τ x < S.dim x) :
    sval S M P C p w st τ = sval S M P C p w (zapply S n ns' st) τ := by
  simp only [zOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.mem_range,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨hZ, hd⟩, hP⟩, hne⟩, hlegs⟩, hperm⟩ := h
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only at hZ hd hP
  subst hZ
  have hlt : ∀ y ∈ outs ++ ins, tval st.bs τ y < S.dimv dim := by
    intro y hy
    obtain ⟨hv, hub⟩ := hlegs y (by simpa [nlegs] using hy)
    have := LX.eval_le_ub S.dim τ (texpr st.bs y) fun z hz => hτ z (hv z hz)
    exact lt_of_le_of_lt this hub
  cases hL : outs ++ ins with
  | nil => exact absurd (by simpa [nlegs] using hL) hne
  | cons x xs =>
    have hx := hlt x (by rw [hL]; simp)
    have hval := valZ0_eq S M P C p w (tval st.bs τ) outs ins dim ph x xs hL hx (hP _ hx)
    unfold sval zapply
    rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons, hval]
    have hz : zcons st.bs (S.dimv dim) ⟨.Z, outs, ins, dim, ph⟩ =
        xs.map fun y => (S.dimv dim, LX.add (texpr st.bs y) (.mul (S.dimv dim - 1) (texpr st.bs x))) := by
      simp only [zcons, nlegs, hL]
    have hc : (xs.map fun y => if tval st.bs τ y = tval st.bs τ x then (1 : ZMod p) else 0).prod =
        ((zcons st.bs (S.dimv dim) ⟨.Z, outs, ins, dim, ph⟩).map fun q => cval p q τ).prod := by
      rw [hz, List.map_map]
      congr 1
      apply List.map_congr_left
      intro y hy
      simp only [Function.comp_apply, cval, LX.eval]
      have hy' := hlt y (by rw [hL]; simp [hy])
      unfold tval at hy' hx ⊢
      by_cases e : (texpr st.bs y).eval τ = (texpr st.bs x).eval τ
      · rw [if_pos e]; exact (if_pos ((dvd_zleg _ _ _ hy' hx).2 e)).symm
      · rw [if_neg e]; exact (if_neg fun h' => e ((dvd_zleg _ _ _ hy' hx).1 h')).symm
    rw [hc]
    simp only [List.map_append, List.prod_append]
    ring

/-- A Z step over sums. -/
theorem sym_zstep (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R : List ℕ) (st st' : SSt) (n : Node) (ns' : List Node) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (h : zOK S P U R st n ns' = true)
    (hst : zapply S n ns' st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  subst hst
  apply sumR_congr
  intro τ hτ hr
  apply zstep_pt S M P C p w U R st n ns' h τ
  intro x hx
  by_cases hm : x ∈ R
  · exact hr x hm
  · rw [hτ x hm]; exact hU x (hx.resolve_left hm)

/-! ## Delta steps from constraints solved mod their modulus -/

/-- `(c, r)` with `e ≡ c * l + r` mod `N`, reading `x % k` as `x` and `negN k x` as
`(k - 1) * x` when `N ∣ k`. -/
def LX.linM (N l : ℕ) : LX → ℕ × LX
  | .v x => if x = l then (1, .c 0) else (0, .v x)
  | .add a b => ((a.linM N l).1 + (b.linM N l).1, .add (a.linM N l).2 (b.linM N l).2)
  | .mul k a => (k * (a.linM N l).1, .mul k (a.linM N l).2)
  | .mod a k => if k % N = 0 then a.linM N l else (0, .mod a k)
  | .neg a k => if k % N = 0 ∧ 0 < k then ((k - 1) * (a.linM N l).1, .mul (k - 1) (a.linM N l).2)
      else (0, .neg a k)
  | e => (0, e)

theorem LX.linM_eval (N l : ℕ) (τ : ℕ → ℕ) (e : LX) :
    ((e.eval τ : ℕ) : ZMod N) = (((e.linM N l).1 * τ l + (e.linM N l).2.eval τ : ℕ) : ZMod N) := by
  induction e with
  | v x =>
    by_cases h : x = l
    · subst h; simp [LX.linM, LX.eval]
    · simp [LX.linM, LX.eval, h]
  | c k => simp [LX.linM, LX.eval]
  | add a b iha ihb =>
    simp only [LX.linM, LX.eval]; push_cast at iha ihb ⊢; rw [iha, ihb]; ring
  | mul k a ih =>
    simp only [LX.linM, LX.eval]; push_cast at ih ⊢; rw [ih]; ring
  | div a k _ => simp [LX.linM]
  | mod a k ih =>
    simp only [LX.linM]
    split_ifs with hk
    · rw [← ih, LX.eval, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hk)]
    · simp
  | neg a k ih =>
    simp only [LX.linM]
    split_ifs with hk
    · obtain ⟨hk, hk0⟩ := hk
      have hNk : ((k : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hk)
      have hm : ∀ x : ℕ, ((x % k : ℕ) : ZMod N) = (x : ZMod N) := fun x => by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hk)]
      have hle : a.eval τ % k ≤ k := (Nat.mod_lt _ hk0).le
      simp only [LX.eval]
      unfold negN
      rw [hm, Nat.cast_sub hle, hm, hNk]
      push_cast at ih ⊢
      rw [ih, Nat.cast_sub (by omega : 1 ≤ k), hNk]
      ring
    · simp

/-- The value `l` takes where `N ∣ e` holds, `e` linear in `l` mod `N` with a unit
coefficient. -/
def gsolveM (D : ℕ → ℕ) (l N : ℕ) (e : LX) : Option LX :=
  if N = D l ∧ ((e.linM N l).1 * ninv N (e.linM N l).1 + 1) % N = 0 then
    some (if ninv N (e.linM N l).1 = 1 then .mod (e.linM N l).2 N
      else .mod (.mul (ninv N (e.linM N l).1) (e.linM N l).2) N)
  else none

theorem gsolveM_sound (D : ℕ → ℕ) (l N : ℕ) (e e' : LX) (h : gsolveM D l N e = some e')
    (τ : ℕ → ℕ) (hl : τ l < D l) (hd : N ∣ e.eval τ) : τ l = e'.eval τ := by
  unfold gsolveM at h
  split_ifs at h with hc h1 <;> simp only [Option.some.injEq] at h <;> subst h
  all_goals
    obtain ⟨hN, hck⟩ := hc
    have hd' : N ∣ (e.linM N l).1 * τ l + (e.linM N l).2.eval τ := by
      rw [← ZMod.natCast_eq_zero_iff, ← LX.linM_eval]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    have := lin_solve N _ _ _ _ (by rw [hN]; exact hl) hck hd'
  · rw [h1, one_mul] at this
    simpa only [LX.eval] using this
  · simpa only [LX.eval] using this

/-- A delta step on `l` from the constraint `q` solved mod its modulus, giving `e`. -/
def dOKM (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (q : ℕ × LX) (e : LX) : Bool :=
  R.contains l && blook st.bs l == none && st.cs.contains q && gsolveM D l q.1 q.2 == some e &&
    !e.vars.contains l && e.vars.all (fun x => R.contains x || U.contains x) &&
    decide (e.ub D < D l)

theorem dstepM_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (q : ℕ × LX) (e : LX)
    (h : dOKM D U R st l q e = true) (τ : ℕ → ℕ)
    (hτ : ∀ x, (x ∈ R ∨ x ∈ U) → x ≠ l → τ x < D x) :
    ∑ j ∈ range (D l), sval S M P C p w st (Function.update τ l j) =
      sval S M P C p w (dapply l e st) τ := by
  simp only [dOKM, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hfree⟩, hin⟩, hsolve⟩, hnl⟩, hvars⟩, hub⟩ := h
  have hnl' : l ∉ e.vars := by simpa using hnl
  have hj0lt : e.eval τ < D l := by
    have := LX.eval_le_ub D τ e fun x hx => by
      have hxl : x ≠ l := fun h' => hnl' (h' ▸ hx)
      exact hτ x (hvars x hx) hxl
    omega
  rw [Finset.sum_eq_single (e.eval τ)]
  · have hT := tval_step st.bs l e hfree τ
    simp only [sval, dapply, tval_bnz, List.map_map, Function.comp_def, hT, cval, LX.nz_eval,
      LX.eval_subst]
  · intro j hj hne
    apply sval_zero S M P C p w st (.cn q) (by simpa [sin] using hin)
    simp only [sfac, cval]
    split_ifs with hd
    · exfalso
      have := gsolveM_sound D l q.1 q.2 e hsolve (Function.update τ l j)
        (by simpa using Finset.mem_range.1 hj) hd
      rw [Function.update_self, LX.eval_update τ l j e hnl'] at this
      exact hne this
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hj0lt) h

/-- A modular delta step over sums. -/
theorem sym_dstepM (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (q : ℕ × LX) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hR : R.Perm (R' ++ [l]))
    (h : dOKM S.dim U R st l q e = true) (hst : dapply l e st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  apply sumR_step S.dim p _ _ R R' l σ hR
  intro τ hτ hr
  apply dstepM_pt S M P C p w S.dim U R st l q e h τ
  intro x hx hxl
  by_cases hm : x ∈ R'
  · exact hr x hm
  · rw [hτ x hm]
    rcases hx with hx | hx
    · have := hR.subset hx
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h'
      · exact absurd h' hm
      · exact absurd h' hxl
    · exact hU x hx

/-- A modular delta step over sums, the bindings pinned on the labels `U` outside `R`. -/
theorem sym_dstepMU (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (q : ℕ × LX) (e : LX) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x) (hUR : U.all (fun x => !R.contains x) = true)
    (hR : R.Perm (R' ++ [l]))
    (h : dOKM S.dim U R st l q e = true) (hst : dapplyU U σ l e st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  simp only [List.all_eq_true, Bool.not_eq_true'] at hUR
  have hUR' : ∀ y ∈ U, y ∉ R := fun y hy => by simpa using hUR y hy
  apply sumR_step S.dim p _ _ R R' l σ hR
  intro τ hτ hr
  have hUτ : ∀ y ∈ U, τ y = σ y := fun y hy =>
    hτ y fun h' => hUR' y hy (hR.symm.subset (List.mem_append_left _ h'))
  rw [sval_dapplyU S M P C p w U σ τ hUτ]
  apply dstepM_pt S M P C p w S.dim U R st l q e h τ
  intro x hx hxl
  by_cases hm : x ∈ R'
  · exact hr x hm
  · rw [hτ x hm]
    rcases hx with hx | hx
    · have := hR.subset hx
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h'
      · exact absurd h' hm
      · exact absurd h' hxl
    · exact hU x hx

/-! ## Combination constraint leaves -/

/-- A constraint `q` whose expression under the bindings is `e`, `F`'s labels `sc'` among `sc` of
dimension `N = q.1`, `tab` one at `0` and zero below `N` elsewhere. -/
def leafQL (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX) (sc sc' : List ℕ) (e : LX)
    (tab : List ℕ) : Bool :=
  decide (0 < q.1) && sc'.all (fun x => sc.contains x && D x == q.1) && q.2.norm U σ == e &&
    e.vars.all (sc'.contains ·) && e.vars.all (sc.contains ·) &&
    (List.range q.1).all fun s => tab.getD s 0 == if s = 0 then 1 else 0

theorem leafQL_leafQ (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (σ : ℕ → ℕ) (q : ℕ × LX)
    (sc sc' : List ℕ) (e : LX) (tab : List ℕ) (h : leafQL D U σ q sc sc' e tab = true) :
    leafQ p D U σ q sc ⟨sc', linRT sc' e q.1 tab⟩ = true := by
  simp only [leafQL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hN, hsc⟩, he⟩, hev⟩, hes⟩, htab⟩ := h
  subst he
  simp only [leafQ, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq]
  refine ⟨⟨fun x hx => (hsc x hx).1, hes⟩, fun τ hτ => ?_⟩
  have hτd : ∀ y ∈ sc', τ y < q.1 := fun y hy =>
    (hsc y hy).2 ▸ assigns_lt D sc τ hτ y (hsc y hy).1
  rw [linRT_get sc' _ q.1 tab τ hev hτd, htab _ (Nat.mod_lt _ hN)]
  by_cases hd : q.1 ∣ (q.2.norm U σ).eval τ
  · rw [if_pos hd, if_pos (Nat.mod_eq_zero_of_dvd hd)]
  · rw [if_neg hd, if_neg fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)]

/-! ## Fourier combination leaves -/

/-- The table over `sc` whose entry is `tab` at `(a mod d) * d + b mod d` for the values `a`, `b`
of `e₁`, `e₂`. -/
def lin2RT (sc : List ℕ) (e₁ e₂ : LX) (d : ℕ) (tab : List ℕ) : RT :=
  fnRT d (fun ρ => tab.getD (e₁.eval ρ % d * d + e₂.eval ρ % d) 0) sc fun _ => 0

theorem lin2RT_get (sc : List ℕ) (e₁ e₂ : LX) (d : ℕ) (tab : List ℕ) (τ : ℕ → ℕ)
    (hv₁ : ∀ y ∈ e₁.vars, y ∈ sc) (hv₂ : ∀ y ∈ e₂.vars, y ∈ sc) (hτ : ∀ y ∈ sc, τ y < d) :
    (RFac.mk sc (lin2RT sc e₁ e₂ d tab)).at τ =
      tab.getD (e₁.eval τ % d * d + e₂.eval τ % d) 0 := by
  simp only [RFac.at, lin2RT]
  rw [fnRT_get d _ sc _ τ hτ, LX.eval_congr _ τ e₁ fun y hy => by simp [hv₁ y hy],
    LX.eval_congr _ τ e₂ fun y hy => by simp [hv₂ y hy]]

theorem tF_comb (p w M d a b : ℕ) (hM : M % d = 0) :
    tmN p w M [(1, M / d * (a * b), [])] = tmN p w M [(1, M / d * (a % d * (b % d)), [])] := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hM
  rw [tmN_eq_g, tmN_eq_g]
  congr 1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at hq; subst hq; simp
  have hMd : M / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
  rw [hMd, hq, Nat.mul_comm d q, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod a b,
    Nat.mul_mod (a % d) (b % d), Nat.mod_mod, Nat.mod_mod]

/-- A single Fourier box `n` of dimension `d`, its labels in `sc`, `F`'s labels `sc'` among them
of dimension `d`, `e₁`, `e₂` its output and input legs under the bindings, and `tab` its
residue at `a * d + b` for each `a, b < d`. -/
def leafF (S : Shape) (M : ℕ) (p w : ℕ) (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX))
    (n : Node) (sc sc' : List ℕ) (e₁ e₂ : LX) (d : ℕ) (tab : List ℕ) : Bool :=
  match n.outs, n.ins with
  | [o], [i] =>
    n.kind == .F && S.dimv n.dim == d && decide (0 < d) && M % d == 0 &&
      sc'.all (fun x => sc.contains x && S.dim x == d) &&
      (texpr bs o).norm U σ == e₁ && (texpr bs i).norm U σ == e₂ &&
      e₁.vars.all (sc'.contains ·) && e₂.vars.all (sc'.contains ·) &&
      (nlegs n).all (fun x => ((texpr bs x).norm U σ).vars.all (sc.contains ·)) &&
      tab == (List.range (d * d)).map (fun k => tmN p w M [(1, M / d * (k / d * (k % d)), [])] * 1 % p)
  | _, _ => false

theorem tabF_get (p w M d : ℕ) (tab : List ℕ)
    (h : tab = (List.range (d * d)).map (fun k => tmN p w M [(1, M / d * (k / d * (k % d)), [])] * 1 % p))
    (a b : ℕ) (ha : a < d) (hb : b < d) :
    tab.getD (a * d + b) 0 = tmN p w M [(1, M / d * (a * b), [])] * 1 % p := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) ha
  have hk : a * d + b < d * d := by
    calc a * d + b < a * d + d := by omega
      _ = (a + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ ha
  have hq : (a * d + b) / d = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hr : (a * d + b) % d = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  subst h
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [hq, hr]

theorem leafF_leafS (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (bs : List (ℕ × LX)) (n : Node) (sc sc' : List ℕ) (e₁ e₂ : LX)
    (d : ℕ) (tab : List ℕ) (h : leafF S M p w U σ bs n sc sc' e₁ e₂ d tab = true) :
    leafS S M P C p w U σ bs [n] sc ⟨sc', lin2RT sc' e₁ e₂ d tab⟩ = true := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  unfold leafF at h
  match outs, ins, h with
  | [o], [i], h =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hF, hdim⟩, hd⟩, hM⟩, hsc⟩, he₁⟩, he₂⟩, hv₁⟩, hv₂⟩, hlv⟩, htab⟩ := h
  have htab := tabF_get p w M _ tab htab
  subst hF hdim he₁ he₂
  simp only [leafS, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq,
    List.mem_singleton, forall_eq]
  refine ⟨⟨fun x hx => (hsc x hx).1, hlv⟩, fun τ hτ => ?_⟩
  have hτd : ∀ y ∈ sc', τ y < S.dimv dim := fun y hy =>
    (hsc y hy).2 ▸ assigns_lt S.dim sc τ hτ y (hsc y hy).1
  rw [lin2RT_get sc' _ _ _ tab τ hv₁ hv₂ hτd]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [valQ_eq]
  show _ = tmN p w M [(1, M / S.dimv dim * (((texpr bs o).norm U σ).eval τ *
    ((texpr bs i).norm U σ).eval τ), [])] * 1 % p
  rw [tF_comb p w M _ _ _ hM, htab _ _ (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)]

/-! ## Shifted X steps -/

/-- An X step on the node `n`, the others `ns'`: its phase at `k` is `M / d * (a * k % d)`. -/
def xOKa (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (st : SSt) (n : Node) (ns' : List Node)
    (a : ℕ) : Bool :=
  n.kind == .X && decide (0 < S.dimv n.dim) && M % S.dimv n.dim == 0 &&
    (List.range (S.dimv n.dim)).all
      (fun k => (P n.ph k).1 == M / S.dimv n.dim * (a * k % S.dimv n.dim)) &&
    st.ns.isPerm (n :: ns')

/-- The state after an `xOKa` step: the node replaced by its shifted divisibility constraint. -/
def xapplyA (S : Shape) (p : ℕ) (n : Node) (ns' : List Node) (st : SSt) (a : ℕ) : SSt :=
  ⟨st.bs, ns', st.cs ++ [(S.dimv n.dim, .add (xexpr st.bs (S.dimv n.dim) n) (.c a))],
    st.c * S.dimv n.dim % p⟩

theorem pow_mod_root {R : Type*} [CommMonoid R] (u : R) (d x : ℕ) (hu : u ^ d = 1) :
    u ^ (x % d) = u ^ x := by
  conv_rhs => rw [← Nat.mod_add_div x d, pow_add, pow_mul, hu, one_pow, mul_one]

theorem valXa_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (τ : ℕ → ℕ) (outs ins : List ℕ) (dim ph a : ℕ) (hd : 0 < S.dimv dim)
    (hMd : M % S.dimv dim = 0)
    (hP : ∀ k < S.dimv dim, (P ph k).1 = M / S.dimv dim * (a * k % S.dimv dim)) :
    tmv p w (valW S M P C τ ⟨.X, outs, ins, dim, ph⟩) =
      if S.dimv dim ∣ (outs.map τ).sum + (S.dimv dim - 1) * (ins.map τ).sum + a
      then (S.dimv dim : ZMod p) else 0 := by
  set d := S.dimv dim with hdd
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMd
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / d)) d := by
    have hMr : M / d = r := by rw [hr, Nat.mul_div_cancel_left _ hd]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have hv : tmv p w (valW S M P C τ ⟨.X, outs, ins, dim, ph⟩) =
      ∑ k ∈ range d, ((w : ZMod p) ^ (M / d)) ^ (k * ((outs.map τ).sum +
        (d - 1) * (ins.map τ).sum + a)) := by
    have hb : isBS ⟨.X, outs, ins, dim, ph⟩ = false := rfl
    simp only [valW, hb, Bool.false_eq_true, ite_false]
    simp only [tensorW, tensorT, tXT, tmv, List.map_map, Function.comp_def]
    rw [fsum_listR]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [hP k (List.mem_range.1 hk)]
    have hm := pow_mod_root ((w : ZMod p) ^ (M / d)) d (a * k) hu.pow_eq_one
    simp only [← pow_mul] at hm
    push_cast
    rw [pow_add, pow_add, hm, ← pow_add, ← pow_add, ← pow_mul]
    ring
  rw [hv, geom_root p d _ _ hu hd]

theorem xstepA_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (st : SSt) (n : Node) (ns' : List Node) (a : ℕ) (h : xOKa S M P st n ns' a = true)
    (τ : ℕ → ℕ) :
    sval S M P C p w st τ = sval S M P C p w (xapplyA S p n ns' st a) τ := by
  simp only [xOKa, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hX, hd⟩, hMd⟩, hP⟩, hperm⟩ := h
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  simp only at hX hd hMd hP
  subst hX
  have hval := valXa_eq S M P C p w hw hM (tval st.bs τ) outs ins dim ph a hd hMd
    (fun k hk => by simpa using hP k (List.mem_range.2 hk))
  unfold sval xapplyA
  rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons, hval]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, cval, LX.eval, xexpr_eval, ZMod.natCast_mod, Nat.cast_mul]
  split_ifs <;> ring

/-- An `xOKa` step over sums. -/
theorem sym_xstepA (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R : List ℕ) (st st' : SSt) (n : Node) (ns' : List Node) (a : ℕ) (σ : ℕ → ℕ)
    (h : xOKa S M P st n ns' a = true) (hst : xapplyA S p n ns' st a = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ := by
  subst hst
  exact sumR_congr S.dim R _ _ σ fun τ _ _ => xstepA_pt S M P C p w hw hM st n ns' a h τ

/-! ## Geometric steps over a register under controlled phases -/

/-- `some false` when the expression reads `l` as `j`, `some true` when as `negN n j`, for
`j < n`. -/
def lread (n l : ℕ) : LX → Option Bool
  | .v x => if x = l then some false else none
  | .mod a k => if k = n then lread n l a else none
  | .neg a k => if k = n then (lread n l a).map (!·) else none
  | _ => none

theorem lread_eval (n l : ℕ) (hn : 0 < n) (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) (a : LX) :
    ∀ b : Bool, lread n l a = some b →
      a.eval (Function.update τ l j) = if b then negN n j else j := by
  induction a with
  | v x =>
    intro b h
    simp only [lread] at h
    split_ifs at h with hx
    subst hx
    simp only [Option.some.injEq] at h
    subst h
    simp [LX.eval]
  | mod a k ih =>
    intro b h
    simp only [lread] at h
    split_ifs at h with hk
    simp only [LX.eval]
    rw [ih b h, hk]
    cases b
    · simpa using Nat.mod_eq_of_lt hj
    · simpa using Nat.mod_eq_of_lt (negN_lt n j hn)
  | neg a k ih =>
    intro b h
    simp only [lread] at h
    split_ifs at h with hk
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [LX.eval]
    rw [ih b' hb', hk]
    cases b' <;> simp [negN_negN n j hj]
  | c _ => intro b h; simp [lread] at h
  | add _ _ _ _ => intro b h; simp [lread] at h
  | mul _ _ _ => intro b h; simp [lread] at h
  | div _ _ _ => intro b h; simp [lread] at h

theorem negN_cast (n a : ℕ) (hn : 0 < n) : ((negN n a : ℕ) : ZMod n) = -(a : ZMod n) := by
  unfold negN
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hn).le, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem pow_modN {G : Type*} [Monoid G] (u : G) (n a : ℕ) (h : u ^ n = 1) :
    u ^ a = u ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem pow_negN {G : Type*} [Monoid G] (u : G) (n j x : ℕ) (hn : 0 < n) (h : u ^ n = 1) :
    u ^ (negN n j * x) = u ^ (j * negN n x) := by
  rw [pow_modN u n _ h, pow_modN u n (j * negN n x) h]
  congr 1
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [negN_cast n j hn, negN_cast n x hn]
  ring

/-- The other leg of a Fourier box leg pair `a`, `b` with `a` reading `l`, negated when `a` reads
it negated. -/
def fside (n l : ℕ) (a b : LX) : Option LX :=
  match lread n l a with
  | some s => if b.vars.contains l then none else some (if s then .neg b n else b)
  | none => none

theorem fside_val {G : Type*} [Monoid G] (u : G) (n l : ℕ) (hn : 0 < n) (hu : u ^ n = 1)
    (a b X : LX) (h : fside n l a b = some X) (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    u ^ (a.eval (Function.update τ l j) * b.eval (Function.update τ l j)) =
      u ^ (j * X.eval τ) := by
  unfold fside at h
  split at h
  · rename_i s hs
    by_cases hv : b.vars.contains l = true
    · rw [if_pos hv] at h
      simp at h
    · rw [if_neg hv] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [lread_eval n l hn τ j hj a s hs, LX.eval_update τ l j b (by simpa using hv)]
      cases s
      · simp
      · simp only [ite_true, LX.eval]
        exact pow_negN u n j _ hn hu
  · simp at h

/-- The other leg expression of a Fourier box with one leg reading `l` as `j` or `negN n j`,
negated in the second case. -/
def flegS (bs : List (ℕ × LX)) (n l : ℕ) (nd : Node) : Option LX :=
  match nd.kind, nd.outs, nd.ins with
  | .F, [o], [i] =>
    (fside n l (texpr bs o) (texpr bs i)).orElse fun _ => fside n l (texpr bs i) (texpr bs o)
  | _, _, _ => none

theorem flegS_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n) (hu : ((w : ZMod p) ^ (M / n)) ^ n = 1)
    (nd : Node) (X : LX) (h : flegS bs n l nd = some X) (hd : S.dimv nd.dim = n)
    (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) nd) =
      ((w : ZMod p) ^ (M / n)) ^ (j * X.eval τ) := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := nd
  cases kind <;> try (simp [flegS] at h; done)
  rcases outs with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases ins with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
    try (simp [flegS] at h; done)
  simp only at hd
  rw [valF_eq, hd, pow_mul]
  simp only [flegS] at h
  cases h1 : fside n l (texpr bs o) (texpr bs i) with
  | some Y =>
    rw [h1] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    exact fside_val _ n l hn hu _ _ _ h1 τ j hj
  | none =>
    rw [h1] at h
    simp only [Option.orElse] at h
    rw [mul_comm (tval bs _ o)]
    exact fside_val _ n l hn hu _ _ _ h τ j hj

theorem valZ11_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (τ : ℕ → ℕ) (a b dim ph : ℕ) :
    tmv p w (valW S M P C τ ⟨.Z, [a], [b], dim, ph⟩) =
      if τ b = τ a ∧ τ a < S.dimv dim then (w : ZMod p) ^ (P ph (τ a)).1 else 0 := by
  have hb : isBS ⟨.Z, [a], [b], dim, ph⟩ = false := rfl
  simp only [valW, hb, Bool.false_eq_true, ite_false, tensorW, tensorT, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  rw [← tZQ_eq]
  simp only [tZQ, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  split_ifs <;> simp [tmv]

/-- The constant `a` of a two-leg Z spider of dimension `n` with both legs reading `l` and phase
`k * a` in units of `M / n`. -/
def zlinA (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (bs : List (ℕ × LX)) (n l : ℕ)
    (nd : Node) : Option LX :=
  match nd.kind, nd.outs, nd.ins with
  | .Z, [x], [y] =>
    if S.dimv nd.dim = n ∧ lread n l (texpr bs x) = some false ∧
        lread n l (texpr bs y) = some false then
      ((List.range n).find? fun a =>
        (List.range n).all fun k => (P nd.ph k).1 % M == M / n * (k * a) % M).map LX.c
    else none
  | _, _, _ => none

/-- The term of a Fourier box or a linear-phase Z spider on `l`. -/
def fterm (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (bs : List (ℕ × LX)) (n l : ℕ)
    (nd : Node) : Option LX :=
  (flegS bs n l nd).orElse fun _ => zlinA S M P bs n l nd

theorem zlinA_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hw1 : (w : ZMod p) ^ M = 1) (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n) (nd : Node)
    (X : LX) (h : zlinA S M P bs n l nd = some X) (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) nd) =
      ((w : ZMod p) ^ (M / n)) ^ (j * X.eval τ) := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := nd
  cases kind <;> try (simp [zlinA] at h; done)
  rcases outs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> rcases ins with _ | ⟨y, _ | ⟨_, _⟩⟩ <;>
    try (simp [zlinA] at h; done)
  simp only [zlinA] at h
  split_ifs at h with hc
  obtain ⟨hd, hx, hy⟩ := hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have hall := List.find?_some ha
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
  have hxj : tval bs (Function.update τ l j) x = j := by
    show (texpr bs x).eval _ = j
    simpa using lread_eval n l hn τ j hj _ false hx
  have hyj : tval bs (Function.update τ l j) y = j := by
    show (texpr bs y).eval _ = j
    simpa using lread_eval n l hn τ j hj _ false hy
  have hd' : S.dimv dim = n := hd
  show _ = ((w : ZMod p) ^ (M / n)) ^ (j * a)
  rw [valZ11_eq, hxj, hyj, hd', if_pos ⟨rfl, hj⟩, pow_modN _ M _ hw1, hall j hj,
    ← pow_modN _ M _ hw1, ← pow_mul]

theorem fterm_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hw1 : (w : ZMod p) ^ M = 1) (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n)
    (hu : ((w : ZMod p) ^ (M / n)) ^ n = 1) (nd : Node) (X : LX)
    (h : fterm S M P bs n l nd = some X) (hd : nd.kind = .F → S.dimv nd.dim = n)
    (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) nd) =
      ((w : ZMod p) ^ (M / n)) ^ (j * X.eval τ) := by
  unfold fterm at h
  cases h1 : flegS bs n l nd with
  | some Y =>
    rw [h1] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    have hF : nd.kind = .F := by
      obtain ⟨kind, outs, ins, dim, ph⟩ := nd
      cases kind <;> simp_all [flegS]
    exact flegS_val S M P C p w bs n l hn hu nd Y h1 (hd hF) τ j hj
  | none =>
    rw [h1] at h
    simp only [Option.orElse] at h
    exact zlinA_val S M P C p w hw1 bs n l hn nd X h τ j hj

theorem fprodS_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hw1 : (w : ZMod p) ^ M = 1) (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n)
    (hu : ((w : ZMod p) ^ (M / n)) ^ n = 1) (τ : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    ∀ (fs : List Node) (Xs : List LX), fs.map (fterm S M P bs n l) = Xs.map some →
      (∀ nd ∈ fs, nd.kind = .F → S.dimv nd.dim = n) →
      (fs.map fun nd => tmv p w (valW S M P C (tval bs (Function.update τ l j)) nd)).prod =
        ((w : ZMod p) ^ (M / n)) ^ (j * (fsum Xs).eval τ) := by
  intro fs
  induction fs with
  | nil =>
    intro Xs h _
    cases Xs with
    | nil => simp [fsum, LX.eval]
    | cons _ _ => simp at h
  | cons nd fs ih =>
    intro Xs h hd
    cases Xs with
    | nil => simp at h
    | cons X Xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.prod_cons,
        fterm_val S M P C p w hw1 bs n l hn hu nd X h.1 (hd nd List.mem_cons_self) τ j hj,
        ih Xs h.2 fun m hm => hd m (List.mem_cons_of_mem _ hm)]
      simp only [fsum, LX.eval, mul_add, pow_add]

/-- A Z spider with one leg whose expression is below its dimension by `ub` over labels in `U`
or `R`, and zero phase below its dimension. -/
def zone (S : Shape) (P : ℕ → ℕ → ℕ × List ℤ) (U R : List ℕ) (bs : List (ℕ × LX))
    (nd : Node) : Bool :=
  nd.kind == .Z &&
    (match nlegs nd with
     | [x] => (texpr bs x).vars.all (fun y => U.contains y || R.contains y) &&
        decide ((texpr bs x).ub S.dim < S.dimv nd.dim)
     | _ => false) &&
    (List.range (S.dimv nd.dim)).all fun k => (P nd.ph k).1 == 0

theorem zone_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U R : List ℕ) (bs : List (ℕ × LX)) (nd : Node) (h : zone S P U R bs nd = true)
    (τ : ℕ → ℕ) (hb : ∀ y, y ∈ U ∨ y ∈ R → τ y < S.dim y) :
    tmv p w (valW S M P C (tval bs τ) nd) = 1 := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := nd
  simp only [zone, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hk, hx⟩, hP⟩ := h
  subst hk
  simp only [nlegs] at hx
  rcases hL : outs ++ ins with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hL] at hx <;> simp at hx
  obtain ⟨hv, hub⟩ := hx
  have hlt : tval bs τ x < S.dimv dim :=
    lt_of_le_of_lt (LX.eval_le_ub S.dim τ _ fun z hz => hb z (by simpa using hv z hz)) hub
  rw [valZ0_eq S M P C p w _ outs ins dim ph x [] hL hlt (hP _ hlt)]
  rfl

/-- A binder, a Z spider and a splitter of one controlled phase on a register, with the sign
of the Z phase. -/
structure GPg where
  b : Node
  z : Node
  s : Node
  sg : Bool
  deriving DecidableEq, Repr

/-- The group's control expression: the binder's first input. -/
def gpC (bs : List (ℕ × LX)) (g : GPg) : LX :=
  match g.b.ins with
  | [c, _] => texpr bs c
  | _ => .c 0

/-- The group's output expression: the splitter's first output. -/
def gpO (bs : List (ℕ × LX)) (g : GPg) : LX :=
  match g.s.outs with
  | [o, _] => texpr bs o
  | _ => .c 0

/-- The group's term of the geometric sum. -/
def gpX (bs : List (ℕ × LX)) (n : ℕ) (g : GPg) : LX :=
  if g.sg then gpC bs g else .neg (gpC bs g) n

/-- The group's constraint: control equals output mod 2. -/
def gpcs (bs : List (ℕ × LX)) (g : GPg) : ℕ × LX := (2, .add (gpC bs g) (.neg (gpO bs g) 2))

/-- A group on `l` of dimension `n`: binder `[n c + r] ← [c, r]`, Z spider of dimension `2 n`
on `n c + r` with phase `k % n * ±(k / n)` in units of `M / n`, splitter `[o, r] ← [n c + r]`,
both `r` legs reading `l`, `c` and `o` below 2 over labels in `U` or `R` other than `l`. -/
def gpg (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (U R : List ℕ) (bs : List (ℕ × LX))
    (n l : ℕ) (g : GPg) : Bool :=
  match g.b, g.z, g.s with
  | ⟨.B, [kb], [cb, rb], db, pb⟩, ⟨.Z, [z1], [z2], dz, pz⟩, ⟨.S, [so, sr], [sk], ds, ps⟩ =>
    S.dimv db == 2 && S.dimv pb == n && S.dimv ds == 2 && S.dimv ps == n &&
      S.dimv dz == 2 * n && texpr bs kb == .add (.mul n (texpr bs cb)) (texpr bs rb) &&
      texpr bs z1 == texpr bs kb && texpr bs z2 == texpr bs kb && texpr bs sk == texpr bs kb &&
      lread n l (texpr bs sr) == some false && lread n l (texpr bs rb) == some false &&
      ((texpr bs cb).vars ++ (texpr bs so).vars).all
        (fun y => y != l && (U.contains y || R.contains y)) &&
      decide ((texpr bs cb).ub S.dim ≤ 1) && decide ((texpr bs so).ub S.dim ≤ 1) &&
      (List.range (2 * n)).all fun k =>
        (P pz k).1 % M == M / n * (k % n * (if g.sg then k / n else negN n (k / n))) % M
  | _, _, _ => false

theorem gpg_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hw1 : (w : ZMod p) ^ M = 1) (U R : List ℕ) (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n)
    (g : GPg) (h : gpg S M P U R bs n l g = true) (τ : ℕ → ℕ)
    (hb : ∀ y, y ≠ l → y ∈ U ∨ y ∈ R → τ y < S.dim y) (j : ℕ) (hj : j < n) :
    tmv p w (valW S M P C (tval bs (Function.update τ l j)) g.b) *
        tmv p w (valW S M P C (tval bs (Function.update τ l j)) g.z) *
        tmv p w (valW S M P C (tval bs (Function.update τ l j)) g.s) =
      cval p (gpcs bs g) τ * ((w : ZMod p) ^ (M / n)) ^ (j * (gpX bs n g).eval τ) := by
  obtain ⟨⟨kb', obs, ibs, db, pb⟩, ⟨kz', ozs, izs, dz, pz⟩, ⟨ks', oss, iss, ds, ps⟩, sg⟩ := g
  cases kb' <;> try (simp [gpg] at h; done)
  cases kz' <;> try (simp [gpg] at h; done)
  cases ks' <;> try (simp [gpg] at h; done)
  rcases obs with _ | ⟨kb, _ | ⟨_, _⟩⟩ <;> try (simp [gpg] at h; done)
  rcases ibs with _ | ⟨cb, _ | ⟨rb, _ | ⟨_, _⟩⟩⟩ <;> try (simp [gpg] at h; done)
  rcases ozs with _ | ⟨z1, _ | ⟨_, _⟩⟩ <;> try (simp [gpg] at h; done)
  rcases izs with _ | ⟨z2, _ | ⟨_, _⟩⟩ <;> try (simp [gpg] at h; done)
  rcases oss with _ | ⟨so, _ | ⟨sr, _ | ⟨_, _⟩⟩⟩ <;> try (simp [gpg] at h; done)
  rcases iss with _ | ⟨sk, _ | ⟨_, _⟩⟩ <;> try (simp [gpg] at h; done)
  simp only [gpg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.mem_append, bne_iff_ne, ne_eq, Bool.or_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdb, hpb⟩, hds⟩, hps⟩, hdz⟩, hkb⟩, hz1⟩, hz2⟩, hsk⟩, hsr⟩, hr⟩, hv⟩,
    hcu⟩, hou⟩, hP⟩ := h
  set τ' := Function.update τ l j with hτ'
  have hvb : ∀ y ∈ (texpr bs cb).vars ++ (texpr bs so).vars, y ≠ l ∧ τ y < S.dim y := by
    intro y hy
    have := hv y (List.mem_append.1 hy)
    exact ⟨this.1, hb y this.1 this.2⟩
  have hcl : l ∉ (texpr bs cb).vars := fun hm => (hvb l (List.mem_append_left _ hm)).1 rfl
  have hol : l ∉ (texpr bs so).vars := fun hm => (hvb l (List.mem_append_right _ hm)).1 rfl
  have hc : tval bs τ' cb = (texpr bs cb).eval τ := LX.eval_update τ l j _ hcl
  have ho : tval bs τ' so = (texpr bs so).eval τ := LX.eval_update τ l j _ hol
  have hc1 : (texpr bs cb).eval τ ≤ 1 :=
    (LX.eval_le_ub S.dim τ _ fun y hy => (hvb y (List.mem_append_left _ hy)).2).trans hcu
  have ho1 : (texpr bs so).eval τ ≤ 1 :=
    (LX.eval_le_ub S.dim τ _ fun y hy => (hvb y (List.mem_append_right _ hy)).2).trans hou
  have hrj : tval bs τ' rb = j := by
    show (texpr bs rb).eval τ' = j
    simpa using lread_eval n l hn τ j hj _ false hr
  have hsj : tval bs τ' sr = j := by
    show (texpr bs sr).eval τ' = j
    simpa using lread_eval n l hn τ j hj _ false hsr
  set c := (texpr bs cb).eval τ
  set o := (texpr bs so).eval τ
  have hk : tval bs τ' kb = n * c + j := by
    rw [tval, hkb]
    simp only [LX.eval]
    rw [show (texpr bs cb).eval τ' = c from hc, show (texpr bs rb).eval τ' = j from hrj]
  have hk1 : tval bs τ' z1 = n * c + j := by rw [tval, hz1]; exact hk
  have hk2 : tval bs τ' z2 = n * c + j := by rw [tval, hz2]; exact hk
  have hks : tval bs τ' sk = n * c + j := by rw [tval, hsk]; exact hk
  have hB : tmv p w (valW S M P C (tval bs τ') ⟨.B, [kb], [cb, rb], db, pb⟩) = 1 := by
    simp only [valW, show isBS ⟨.B, [kb], [cb, rb], db, pb⟩ = true from rfl, ite_true, valBS,
      List.map_cons, List.map_nil, hk, hc, hrj, hdb, hpb]
    split_ifs with hh
    · simp [tmv_tc]
    · exact absurd ⟨by omega, hj, by ring⟩ hh
  have hlt : n * c + j < 2 * n := by
    interval_cases c <;> omega
  have hZ : tmv p w (valW S M P C (tval bs τ') ⟨.Z, [z1], [z2], dz, pz⟩) =
      (w : ZMod p) ^ (P pz (n * c + j)).1 := by
    rw [valZ11_eq, hk1, hk2, hdz, if_pos ⟨rfl, hlt⟩]
  have hS : tmv p w (valW S M P C (tval bs τ') ⟨.S, [so, sr], [sk], ds, ps⟩) =
      if c = o then 1 else 0 := by
    simp only [valW, show isBS ⟨.S, [so, sr], [sk], ds, ps⟩ = true from rfl, ite_true, valBS,
      List.map_cons, List.map_nil, hks, ho, hsj, hds, hps]
    by_cases hco : c = o
    · rw [if_pos hco, if_pos ⟨by omega, hj, by rw [hco, mul_comm]⟩]
      simp [tmv_tc]
    · rw [if_neg hco, if_neg]
      · simp [tmv_tc]
      · rintro ⟨_, _, he⟩
        exact hco (Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel (by rw [he, mul_comm])))
  have hPc := hP (n * c + j) hlt
  have hdiv : (n * c + j) / n = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have hmod : (n * c + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod] at hPc
  have hph : (w : ZMod p) ^ (P pz (n * c + j)).1 =
      ((w : ZMod p) ^ (M / n)) ^ (j * (gpX bs n ⟨⟨.B, [kb], [cb, rb], db, pb⟩,
        ⟨.Z, [z1], [z2], dz, pz⟩, ⟨.S, [so, sr], [sk], ds, ps⟩, sg⟩).eval τ) := by
    rw [← pow_mul, pow_modN _ M _ hw1, hPc, ← pow_modN _ M _ hw1]
    cases sg <;> simp [gpX, gpC, LX.eval, c]
  rw [hB, hZ, hS, hph]
  simp only [cval, gpcs, gpC, gpO, LX.eval]
  have hiff : c = o ↔ 2 ∣ c + negN 2 o := by
    simp only [negN, Nat.dvd_iff_mod_eq_zero]
    interval_cases c <;> interval_cases o <;> simp
  by_cases hco : c = o
  · rw [if_pos hco, if_pos (hiff.1 hco)]; ring
  · rw [if_neg hco, if_neg (mt hiff.2 hco)]; ring

/-- The nodes of a list of groups. -/
def gnodes (gs : List GPg) : List Node := gs.flatMap fun g => [g.b, g.z, g.s]

theorem fsum_append (τ : ℕ → ℕ) : ∀ (a b : List LX),
    (fsum (a ++ b)).eval τ = (fsum a).eval τ + (fsum b).eval τ
  | [], b => by simp [fsum, LX.eval]
  | x :: a, b => by simp only [List.cons_append, fsum, LX.eval, fsum_append τ a b]; ring

theorem gprod_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hw1 : (w : ZMod p) ^ M = 1) (U R : List ℕ) (bs : List (ℕ × LX)) (n l : ℕ) (hn : 0 < n)
    (τ : ℕ → ℕ) (hb : ∀ y, y ≠ l → y ∈ U ∨ y ∈ R → τ y < S.dim y) (j : ℕ) (hj : j < n) :
    ∀ gs : List GPg, gs.all (gpg S M P U R bs n l) = true →
      ((gnodes gs).map fun nd => tmv p w (valW S M P C (tval bs (Function.update τ l j)) nd)).prod
        = (gs.map fun g => cval p (gpcs bs g) τ).prod *
          ((w : ZMod p) ^ (M / n)) ^ (j * (fsum (gs.map (gpX bs n))).eval τ)
  | [], _ => by simp [gnodes, fsum, LX.eval]
  | g :: gs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := gprod_val S M P C p w hw1 U R bs n l hn τ hb j hj gs h.2
    simp only [gnodes, List.flatMap_cons, List.map_append, List.prod_append] at ih ⊢
    rw [ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc, ← mul_assoc, gpg_val S M P C p w hw1 U R bs n l hn g h.1 τ hb j hj]
    simp only [fsum, LX.eval, mul_add, pow_add]
    ring

/-- `negN k y + y` or `y + negN k y` with `N ∣ k` and `0 < k`. -/
def ctautE (N : ℕ) : LX → Bool
  | .add (.neg y k) y' => decide (0 < k) && decide (N ∣ k) && y == y'
  | .add y' (.neg y k) => decide (0 < k) && decide (N ∣ k) && y == y'
  | _ => false

/-- A constraint that holds at every assignment by `ctautE`. -/
def ctaut (q : ℕ × LX) : Bool := ctautE q.1 q.2

theorem ctautE_dvd (N : ℕ) (e : LX) (h : ctautE N e = true) (τ : ℕ → ℕ) : N ∣ e.eval τ := by
  unfold ctautE at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hk, hN⟩, he⟩ := h
    simp only [LX.eval]
    rw [he]
    exact hN.trans (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_comm]; exact add_negN _ _ hk))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hk, hN⟩, he⟩ := h
    simp only [LX.eval]
    rw [he]
    exact hN.trans (Nat.dvd_of_mod_eq_zero (add_negN _ _ hk))
  · simp at h

theorem ctaut_val (p : ℕ) (q : ℕ × LX) (h : ctaut q = true) (τ : ℕ → ℕ) : cval p q τ = 1 := by
  unfold cval
  rw [if_pos (ctautE_dvd q.1 q.2 h τ)]

/-- Node equality by legs, dimension and phase first, then kind. -/
def nbeq (a b : Node) : Bool :=
  a.outs == b.outs && a.ins == b.ins && a.dim == b.dim && a.ph == b.ph && decide (a.kind = b.kind)

theorem nbeq_iff (a b : Node) : nbeq a b = true ↔ a = b := by
  obtain ⟨k, o, i, d, p⟩ := a
  obtain ⟨k', o', i', d', p'⟩ := b
  simp only [nbeq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Node.mk.injEq]
  tauto

/-- `sin` with node membership by `nbeq`. -/
def sinN (st : SSt) : Src → Bool
  | .zz n _ _ => st.ns.any (nbeq n)
  | .bs n _ => st.ns.any (nbeq n)
  | .cn q => st.cs.contains q

theorem sinN_sin (st : SSt) (src : Src) (h : sinN st src = true) : sin st src = true := by
  have key : ∀ n : Node, st.ns.any (nbeq n) = true → st.ns.contains n = true := by
    intro n hn
    obtain ⟨m, hm, he⟩ := List.any_eq_true.1 hn
    rw [(nbeq_iff n m).1 he]
    exact List.contains_iff_mem.2 hm
  cases src with
  | zz n _ _ => exact key n h
  | bs n _ => exact key n h
  | cn q => exact h

/-- `dOK` with `sinN`. -/
def dOKN (S : Shape) (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (src : Src) (e : LX) :
    Bool :=
  R.contains l && blook st.bs l == none && sinN st src &&
    solveD S D (R ++ U) st.bs l src == some e &&
    !e.vars.contains l && e.vars.all (fun x => R.contains x || U.contains x) &&
    decide (e.ub D < D l)

theorem dOKN_dOK (S : Shape) (D : ℕ → ℕ) (U R : List ℕ) (st : SSt) (l : ℕ) (src : Src)
    (e : LX) (h : dOKN S D U R st l src e = true) : dOK S D U R st l src e = true := by
  simp only [dOKN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [dOK, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, sinN_sin st src h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- `l` without its first node equal to `b` by `nbeq`. -/
def eraseN : List Node → Node → List Node
  | [], _ => []
  | a :: l, b => if nbeq a b then l else a :: eraseN l b

/-- List equality by `nbeq`. -/
def lbeq : List Node → List Node → Bool
  | [], [] => true
  | a :: as, b :: bs => nbeq a b && lbeq as bs
  | _, _ => false

theorem lbeq_iff : ∀ as bs : List Node, lbeq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lbeq, Bool.and_eq_true] at h
    rw [(nbeq_iff a b).1 h.1, lbeq_iff as bs h.2]
  | [], _ :: _, h => by simp [lbeq] at h
  | _ :: _, [], h => by simp [lbeq] at h

/-- `l` split into the nodes kept in order as `ns` and the rest, or `none`. -/
def takeOut : List Node → List Node → Option (List Node)
  | [], [] => some []
  | [], _ :: _ => none
  | a :: l, [] => (takeOut l []).map (a :: ·)
  | a :: l, b :: ns => if nbeq a b then takeOut l ns else (takeOut l (b :: ns)).map (a :: ·)

theorem takeOut_perm : ∀ (l ns t : List Node), takeOut l ns = some t → l.Perm (t ++ ns)
  | [], [], t, h => by
    simp only [takeOut, Option.some.injEq] at h
    subst h
    simp
  | [], _ :: _, t, h => by simp [takeOut] at h
  | a :: l, [], t, h => by
    simp only [takeOut] at h
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using (takeOut_perm l [] t' ht').cons a
  | a :: l, b :: ns, t, h => by
    simp only [takeOut] at h
    split_ifs at h with hab
    · rw [(nbeq_iff a b).1 hab]
      exact ((takeOut_perm l ns t h).cons b).trans List.perm_middle.symm
    · obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 h
      exact (takeOut_perm l (b :: ns) t' ht').cons a

/-- `l` is `ns'` in order with the nodes of `rm` taken out. -/
def permRm (l rm ns' : List Node) : Bool :=
  match takeOut l ns' with
  | some t => t.isPerm rm
  | none => false

theorem permRm_perm (l rm ns' : List Node) (h : permRm l rm ns' = true) : l.Perm (rm ++ ns') := by
  unfold permRm at h
  split at h
  · rename_i t ht
    exact (takeOut_perm l ns' t ht).trans (List.Perm.append_right _ (List.isPerm_iff.1 h))
  · exact absurd h Bool.false_ne_true

/-- A geometric step on `l` over Fourier boxes and linear-phase Z spiders `fs` with terms `Xs`,
one-leg Z spiders `zs` and controlled-phase groups `gs`, the others `ns'`. -/
def gOKp (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (U R : List ℕ) (st : SSt) (l : ℕ) (K : List ℕ)
    (fs zs : List Node) (gs : List GPg) (ns' : List Node) (Xs : List LX) : Bool :=
  R.contains l && blook st.bs l == none && fs.map (fterm S M P st.bs (S.dim l) l) == Xs.map some &&
    fs.all (fun n => n.kind != .F || S.dimv n.dim == S.dim l) && decide (0 < S.dim l) && M % S.dim l == 0 &&
    permRm st.ns (fs ++ zs ++ gnodes gs) ns' && zs.all (zone S P U R st.bs) &&
    gs.all (gpg S M P U R st.bs (S.dim l) l) &&
    nfreeK st.bs l K ns' &&
    st.cs.all (fun q => !q.2.vars.contains l || ctaut q)

/-- The state after a geometric step over a register under controlled phases. -/
def gapplyp (p n l : ℕ) (gs : List GPg) (ns' : List Node) (Xs : List LX) (st : SSt) : SSt :=
  ⟨st.bs, ns', st.cs.filter (fun q => !q.2.vars.contains l) ++ gs.map (gpcs st.bs) ++
    [(n, fsum (Xs ++ gs.map (gpX st.bs n)))],
    st.c * n % p⟩

theorem prod_filter_ctaut (p l : ℕ) (τ : ℕ → ℕ) : ∀ cs : List (ℕ × LX),
    (∀ q ∈ cs, (!q.2.vars.contains l || ctaut q) = true) →
    (cs.map fun q => cval p q τ).prod =
      ((cs.filter fun q => !q.2.vars.contains l).map fun q => cval p q τ).prod
  | [], _ => rfl
  | q :: t, h => by
    have ht := prod_filter_ctaut p l τ t (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    by_cases hq : q.2.vars.contains l = true
    · have hc : ctaut q = true := by
        rcases Bool.or_eq_true_iff.1 (h q (List.mem_cons_self ..)) with h1 | h1
        · simp at h1
          exact absurd (by simpa using hq) h1
        · exact h1
      simp only [List.filter_cons, hq, Bool.not_true, Bool.false_eq_true, ite_false,
        List.map_cons, List.prod_cons, ctaut_val p q hc τ, one_mul, ht]
    · simp only [List.filter_cons, hq, Bool.not_false, ite_true, List.map_cons, List.prod_cons, ht]

theorem gstepp_pt (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U R : List ℕ) (st : SSt) (l : ℕ) (K : List ℕ) (fs zs : List Node) (gs : List GPg) (ns' : List Node)
    (Xs : List LX) (h : gOKp S M P U R st l K fs zs gs ns' Xs = true) (τ : ℕ → ℕ)
    (hb : ∀ y, y ≠ l → y ∈ U ∨ y ∈ R → τ y < S.dim y) :
    ∑ j ∈ range (S.dim l), sval S M P C p w st (Function.update τ l j) =
      sval S M P C p w (gapplyp p (S.dim l) l gs ns' Xs st) τ := by
  simp only [gOKp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hf⟩, hd⟩, hN⟩, hMN⟩, hperm'⟩, hz⟩, hg⟩, hns⟩, hcs⟩ := h
  have hperm := permRm_perm _ _ _ hperm'
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hMN
  have hu : IsPrimitiveRoot ((w : ZMod p) ^ (M / S.dim l)) (S.dim l) := by
    have hMr : M / S.dim l = r := by rw [hr, Nat.mul_div_cancel_left _ hN]
    rw [hMr]
    exact hw.pow hM (by rw [hr, mul_comm])
  have hA : ∀ j, (ns'.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
      = (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [node_frame S M P C st.bs l j n (nfreeK_nmen _ _ _ _ hns n hn) τ]
  have hB : ∀ j, (st.cs.map fun q => cval p q (Function.update τ l j)).prod =
      (st.cs.map fun q => cval p q τ).prod := by
    intro j
    congr 1
    apply List.map_congr_left
    intro q hq
    rcases Bool.or_eq_true_iff.1 (hcs q hq) with hq' | hq'
    · exact cons_frame p q l j (by simpa using hq') τ
    · rw [ctaut_val p q hq', ctaut_val p q hq']
  have hval : ∀ j ∈ range (S.dim l), sval S M P C p w st (Function.update τ l j) =
      (st.c : ZMod p) * (ns'.map fun n => tmv p w (valW S M P C (tval st.bs τ) n)).prod *
        (st.cs.map fun q => cval p q τ).prod * (gs.map fun g => cval p (gpcs st.bs g) τ).prod *
        ((w : ZMod p) ^ (M / S.dim l)) ^ (j * (fsum (Xs ++ gs.map (gpX st.bs (S.dim l)))).eval τ)
        := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hb' : ∀ y, y ∈ U ∨ y ∈ R → Function.update τ l j y < S.dim y := by
      intro y hy
      by_cases hyl : y = l
      · subst hyl; simpa using hj'
      · rw [Function.update_of_ne hyl]; exact hb y hyl hy
    have hZ : (zs.map fun n => tmv p w (valW S M P C (tval st.bs (Function.update τ l j)) n)).prod
        = 1 :=
      List.prod_eq_one fun a ha => by
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
        exact zone_val S M P C p w U R st.bs n (hz n hn) _ hb'
    unfold sval
    rw [(hperm.map _).prod_eq, List.map_append, List.map_append, List.map_append,
      List.prod_append, List.prod_append, List.prod_append,
      fprodS_val S M P C p w hw.pow_eq_one st.bs (S.dim l) l hN hu.pow_eq_one τ j hj' fs Xs hf
        (fun nd hnd hF => by simpa [hF] using hd nd hnd), hZ,
      gprod_val S M P C p w (hw.pow_eq_one) U R st.bs (S.dim l) l hN τ hb j hj' gs
        (List.all_eq_true.2 hg), hA, hB,
      fsum_append, mul_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hval, prod_filter_ctaut p l τ st.cs hcs]
  simp only [← Finset.mul_sum, geom_root p (S.dim l) _ _ hu hN]
  unfold sval gapplyp
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, cval, ZMod.natCast_mod, Nat.cast_mul, List.map_map, Function.comp_def]
  by_cases hdv : S.dim l ∣ (fsum (Xs ++ gs.map (gpX st.bs (S.dim l)))).eval τ <;>
    simp only [hdv, ite_true, ite_false, mul_one, mul_zero] <;> ring

/-- A geometric step over a register under controlled phases, over sums. -/
theorem sym_gstepp (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (K : List ℕ) (fs zs : List Node) (gs : List GPg)
    (ns' : List Node) (Xs : List LX) (σ : ℕ → ℕ) (hU : ∀ x ∈ U, σ x < S.dim x)
    (hR : R.Perm (R' ++ [l])) (h : gOKp S M P U R st l K fs zs gs ns' Xs = true)
    (hst : gapplyp p (S.dim l) l gs ns' Xs st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  subst hst
  apply sumR_step S.dim p _ _ R R' l σ hR
  intro τ hτ hr
  apply gstepp_pt S M P C p w hw hM U R st l K fs zs gs ns' Xs h τ
  intro y hyl hy
  by_cases hy' : y ∈ R'
  · exact hr y hy'
  · rw [hτ y hy']
    rcases hy with hy | hy
    · exact hU y hy
    · have := hR.subset hy
      simp only [List.mem_append, List.mem_singleton] at this
      exact absurd (this.resolve_left hy') hyl

/-! ## Tables equal by rows -/

/-- The table is a level of `n` subtables. -/
def RT.spine : RT → ℕ → Bool
  | .nil, 0 => true
  | .cons _ t, n + 1 => RT.spine t n
  | _, _ => false

theorem RT.ext_child : ∀ (n : ℕ) (T U : RT), T.spine n = true → U.spine n = true →
    (∀ k < n, T.child k = U.child k) → T = U
  | 0, .nil, .nil, _, _, _ => rfl
  | n + 1, .cons a t, .cons b u, ht, hu, h => by
    have h0 : a = b := h 0 (Nat.succ_pos n)
    rw [h0, RT.ext_child n t u ht hu fun k hk => h (k + 1) (by omega)]
  | 0, .leaf _, _, ht, _, _ => by simp [RT.spine] at ht
  | 0, .cons _ _, _, ht, _, _ => by simp [RT.spine] at ht
  | 0, .nil, .leaf _, _, hu, _ => by simp [RT.spine] at hu
  | 0, .nil, .cons _ _, _, hu, _ => by simp [RT.spine] at hu
  | _ + 1, .leaf _, _, ht, _, _ => by simp [RT.spine] at ht
  | _ + 1, .nil, _, ht, _, _ => by simp [RT.spine] at ht
  | _ + 1, .cons _ _, .leaf _, _, hu, _ => by simp [RT.spine] at hu
  | _ + 1, .cons _ _, .nil, _, hu, _ => by simp [RT.spine] at hu

/-- The subtables `a, …, a + m - 1` of `T` and `U` are equal. -/
def RT.rowsEq (T U : RT) (a m : ℕ) : Bool := (List.range' a m).all fun k => T.child k == U.child k

theorem RT.rowsEq_add (T U : RT) (a m k : ℕ) (h1 : RT.rowsEq T U a m = true)
    (h2 : RT.rowsEq T U (a + m) k = true) : RT.rowsEq T U a (m + k) = true := by
  simp only [RT.rowsEq, List.all_eq_true, List.mem_range'_1] at h1 h2 ⊢
  intro x hx
  by_cases hm : x < a + m
  · exact h1 x ⟨hx.1, hm⟩
  · exact h2 x ⟨by omega, by omega⟩

theorem RFac.ext_rows (F G : RFac) (n : ℕ) (hs : F.scope = G.scope)
    (hF : F.table.spine n = true) (hG : G.table.spine n = true)
    (h : RT.rowsEq F.table G.table 0 n = true) : F = G := by
  have ht : F.table = G.table := by
    refine RT.ext_child n _ _ hF hG fun k hk => ?_
    simp only [RT.rowsEq, List.all_eq_true, List.mem_range'_1, beq_iff_eq] at h
    exact h k ⟨Nat.zero_le k, by omega⟩
  cases F
  cases G
  simp_all

/-! ## Chunks by descent -/

/-- `elimC` with each entry sum read by descending through the factors with `l`: `l` off
`new.scope`, every such factor's scope read off by `new.scope` then `l`, and at each
assignment `new`'s entry the descent's sum. -/
def elimCD (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (pre rest vs : List ℕ) :
    Bool :=
  let ins := Fs.filter fun F => F.scope.contains l
  let cs := ins.map fun F => (F.scope, F.table)
  !new.scope.contains l && (advSAll (new.scope ++ [l]) (ins.map RFac.scope)).all (· == []) &&
    (assigns D rest).all fun τ =>
      new.at (setL pre vs τ) == botS p l (D l) (advAll (setL pre vs τ) new.scope cs)

theorem elimCD_ok (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (pre rest vs : List ℕ) (h : elimCD p D l Fs new pre rest vs = true) :
    elimC p D l Fs new pre rest vs = true := by
  simp only [elimCD, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hE⟩, hT⟩ := h
  have hl : l ∉ new.scope := by simpa using hl
  simp only [elimC, List.all_eq_true]
  intro τ0 hτ0
  set τ := setL pre vs τ0
  simp only [elimV, beq_iff_eq]
  rw [hT τ0 hτ0, botS_eq]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  set ins := Fs.filter fun F => F.scope.contains l
  set σ := Function.update τ l j
  have hc : advAll τ new.scope (ins.map fun F => (F.scope, F.table)) =
      advAll σ new.scope (ins.map fun F => (F.scope, F.table)) :=
    advAll_congr τ σ _ _ fun x hx =>
      (Function.update_of_ne (show x ≠ l from fun e => hl (by rw [← e]; exact hx)) _ _).symm
  have hfin : (advAll σ new.scope (ins.map fun F => (F.scope, F.table))).map (adv1 l j) =
      advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)) := by
    rw [advAll_append]
    simp [advAll, σ]
  rw [hc, hfin, rfold_eq_foldr]
  have hnil : ∀ c ∈ advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)),
      c.1 = [] := by
    intro c hc'
    have hm : c.1 ∈ (advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table))).map
        Prod.fst := List.mem_map_of_mem hc'
    rw [advAll_fst, List.map_map] at hm
    exact hE _ hm
  rw [rfoldL_eq p σ _ hnil, advAll_get, List.map_map]
  rfl

/-- `len` fields of `w` bits of `n`, lowest first. -/
def unpkL (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 2 ^ w :: unpkL w k (n >>> w)

/-- `len` fields of `w` bits read from chunks holding `per` fields each. -/
def unpkC (w per : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | len, c :: cs => unpkL w (min per len) c ++ unpkC w per (len - per) cs

open Lean Elab Command in
/-- One postfix token `t x` applied to a stack of `LX` expressions: push `v x` or `c x` (`t` 0,
1), or combine the top by `add`, `mul x`, `div · x`, `mod · x`, `neg · x` (`t` 2 to 6). -/
def lxStkE (t x : ℕ) (st : List Expr) : List Expr :=
  let n := mkRawNatLit x
  match t, st with
  | 0, st => mkApp (mkConst ``LX.v) n :: st
  | 1, st => mkApp (mkConst ``LX.c) n :: st
  | 2, b :: a :: st => mkApp2 (mkConst ``LX.add) a b :: st
  | 3, b :: st => mkApp2 (mkConst ``LX.mul) n b :: st
  | 4, b :: st => mkApp2 (mkConst ``LX.div) b n :: st
  | 5, b :: st => mkApp2 (mkConst ``LX.mod) b n :: st
  | 6, b :: st => mkApp2 (mkConst ``LX.neg) b n :: st
  | _, st => st

open Lean Elab Command in
/-- The binding expressions of a postfix token list, newest last in `acc`: token `7 a` pops
`e` and emits `(a, e)`. -/
def lxRpnE : List ℕ → List Expr → Array Expr → Array Expr
  | 7 :: x :: ts, e :: st, acc =>
    lxRpnE ts st (acc.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat)
      (mkConst ``LX) (mkRawNatLit x) e))
  | t :: x :: ts, st, acc => lxRpnE ts (lxStkE t x st) acc
  | _, _, acc => acc

open Lean Elab Command in
/-- The list expression of `xs` over the type `ty`. -/
def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

open Lean Elab Command in
/-- Adds the noncomputable definition `n : ty := v` in the current namespace. -/
def addPk (n : Name) (ty v : Expr) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl <| .defnDecl
    { name, levelParams := [], type := ty, value := v, hints := .regular 1, safety := .safe }
  modifyEnv (addNoncomputable · name)

/-- `pk_ns n w per len [cs]` defines `n : List ℕ` as the `len` fields of `w` bits of the
chunks `cs`, `per` fields each, written out as a list literal. -/
syntax "pk_ns " ident num num num "[" num,* "]" : command

/-- `pk_bs n w per len [cs]` defines `n : List (ℕ × LX)` as the bindings of the postfix
tokens packed as in `pk_ns`. -/
syntax "pk_bs " ident num num num "[" num,* "]" : command

open Lean Elab Command in
elab_rules : command
  | `(pk_ns $n $w $per $len [$cs,*]) => do
    let xs := unpkC w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
    let nat := mkConst ``Nat
    addPk n.getId (mkApp (mkConst ``List [Level.zero]) nat)
      (listE nat (xs.toArray.map mkRawNatLit))
  | `(pk_bs $n $w $per $len [$cs,*]) => do
    let ts := unpkC w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
    let pt := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``LX)
    addPk n.getId (mkApp (mkConst ``List [Level.zero]) pt) (listE pt (lxRpnE ts [] #[]))

/-- Whether `l` is in `R`, by `Nat.beq`. -/
def memB (l : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq x l || memB l xs

theorem memB_mem (l : ℕ) : ∀ R : List ℕ, memB l R = true → l ∈ R
  | [], h => by simp [memB] at h
  | x :: xs, h => by
    simp only [memB, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.beq_eq] at h
      exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memB_mem l xs h)

theorem perm_of_eraseB {R R' : List ℕ} {l : ℕ} (hR : R.erase l = R') (hl : memB l R = true) :
    R.Perm (R' ++ [l]) := by
  subst hR
  exact (List.perm_cons_erase (memB_mem l R hl)).trans (List.perm_append_singleton _ _).symm

/-- `sym_gstep` with `R'` as `R.erase l`. -/
theorem sym_gstepE (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R R' : List ℕ) (st st' : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X Z : LX)
    (σ : ℕ → ℕ) (hR : R.erase l = R') (hl : memB l R = true)
    (h : gOK S M S.dim R st l n₁ n₂ ns' X Z = true)
    (hst : gapply p S.dim l ns' X Z st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ :=
  sym_gstep S M P C p w hw hM R R' st st' l n₁ n₂ ns' X Z σ (perm_of_eraseB hR hl) h hst

/-- `sym_xfstep` with `R'` as `R.erase l`. -/
theorem sym_xfstepE (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (R R' : List ℕ) (st st' : SSt) (l : ℕ) (n₁ n₂ : Node) (ns' : List Node) (X : LX)
    (σ : ℕ → ℕ) (hR : R.erase l = R') (hl : memB l R = true)
    (h : xfOK S M S.dim st l n₁ n₂ ns' X = true)
    (hst : xfapply p S.dim l n₁ ns' X st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R (sval S M P C p w st') σ :=
  sym_xfstep S M P C p w hw hM R R' st st' l n₁ n₂ ns' X σ (perm_of_eraseB hR hl) h hst

/-! ## Leaf checks by relabelling -/

theorem RT.get_map (f : ℕ → ℕ) (σ : ℕ → ℕ) :
    ∀ (ls : List ℕ) (T : RT), RT.get σ (ls.map f) T = RT.get (σ ∘ f) ls T
  | [], T => by cases T <;> rfl
  | l :: ls, T => by simp only [List.map_cons, RT.get, Function.comp]; exact RT.get_map f σ ls _

theorem valW_rename (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (σ f : ℕ → ℕ) (n : Node) : valW S M P C σ (n.rename f) = valW S M P C (σ ∘ f) n := by
  simp only [valW, valBS, Node.rename, isBS, List.map_map]
  rfl

/-- Leaf `q` is template `r.1` of `Ts` with label `x` read as `r.2[x]`, no relabelled scope
label in the mask `m`. -/
def renOK (Ts : List (Node × RFac)) (m : ℕ) (q : Node × RFac) (r : ℕ × List ℕ) : Bool :=
  match Ts[r.1]? with
  | none => false
  | some tG =>
    nbeq q.1 (tG.1.rename fun x => r.2.getD x 0) &&
      q.2.scope == tG.2.scope.map (fun x => r.2.getD x 0) && RT.beq q.2.table tG.2.table &&
      tG.2.scope.all fun x => !m.testBit (r.2.getD x 0)

/-- `renOK` along two lists of equal length. -/
def renL (Ts : List (Node × RFac)) (m : ℕ) : List (Node × RFac) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | q :: qs, r :: rs => renOK Ts m q r && renL Ts m qs rs
  | _, _ => false

theorem leafRM_ren (S : Shape) (c M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w m : ℕ) (σ σ0 f : ℕ → ℕ) (t : Node) (G : RFac) (F : RFac)
    (hT : leafRM S (fun _ => c) M P C p w 0 σ0 t G = true)
    (hs : F.scope = G.scope.map f) (ht : F.table = G.table)
    (hm : G.scope.all (fun x => !m.testBit (f x)) = true) :
    leafRM S (fun _ => c) M P C p w m σ (t.rename f) F = true := by
  simp only [leafRM, Bool.and_eq_true, List.all_eq_true, Nat.zero_testBit, Bool.or_false,
    List.contains_iff_mem, beq_iff_eq] at hT ⊢
  obtain ⟨hA, hB⟩ := hT
  simp only [List.all_eq_true, Bool.not_eq_true'] at hm
  have hsub : ∀ x ∈ t.outs ++ t.ins, x ∈ G.scope := fun x hx => by simpa using hA x hx
  refine ⟨fun y hy => ?_, fun τ hτ => ?_⟩
  · simp only [Node.rename, ← List.map_append, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    left
    rw [hs]
    exact List.mem_map_of_mem (hsub x hx)
  · have hlt : ∀ l ∈ G.scope, (τ ∘ f) l < c := fun l hl =>
      assigns_lt _ F.scope τ hτ (f l) (by rw [hs]; exact List.mem_map_of_mem hl)
    obtain ⟨τ', hτ', hag⟩ := assigns_cover (fun _ => c) G.scope (τ ∘ f) hlt
    have e := hB τ' hτ'
    have hp0 : pinM 0 σ0 τ' = τ' := by funext x; simp [pinM]
    rw [hp0] at e
    have hF : F.at τ = G.at τ' := by
      simp only [RFac.at, hs, ht, RT.get_map]
      exact RT.get_congr _ _ _ _ fun l hl => (hag l hl).symm
    rw [hF, e, valW_rename]
    congr 1
    apply valW_congr
    intro x hx
    have hxs := hsub x hx
    simp only [Function.comp, pinM, hm x hxs, Bool.false_eq_true, ite_false]
    exact hag x hxs

theorem leafRM_renL (S : Shape) (c M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w m : ℕ) (σ σ0 : ℕ → ℕ) (Ts : List (Node × RFac))
    (hT : Ts.all (fun q => leafRM S (fun _ => c) M P C p w 0 σ0 q.1 q.2) = true) :
    ∀ (qs : List (Node × RFac)) (rs : List (ℕ × List ℕ)), renL Ts m qs rs = true →
      qs.all (fun q => leafRM S (fun _ => c) M P C p w m σ q.1 q.2) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [renL] at h
  | _ :: _, [], h => by simp [renL] at h
  | q :: qs, r :: rs, h => by
    simp only [renL, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.all_cons, leafRM_renL S c M P C p w m σ σ0 Ts hT qs rs h2, Bool.and_true]
    unfold renOK at h1
    split at h1
    · exact absurd h1 Bool.false_ne_true
    · next tG htG =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨hn, hs⟩, ht⟩, hm⟩ := h1
      rw [(nbeq_iff _ _).1 hn]
      have hmem : tG ∈ Ts := List.mem_of_getElem? htG
      exact leafRM_ren S c M P C p w m σ σ0 _ tG.1 tG.2 q.2
        (List.all_eq_true.1 hT tG hmem) hs (RT.eq_of_beq _ _ ht) hm

/-! ## Elimination checks by relabelling -/

/-- `G` with its scope relabelled by `f`. -/
def RFac.ren (f : ℕ → ℕ) (G : RFac) : RFac := ⟨G.scope.map f, G.table⟩

theorem RFac.ren_at (f : ℕ → ℕ) (G : RFac) (σ : ℕ → ℕ) : (G.ren f).at σ = G.at (σ ∘ f) := by
  simp only [RFac.at, RFac.ren, RT.get_map]

/-- `F` is `G` relabelled by `f`. -/
def renF (f : ℕ → ℕ) (F G : RFac) : Bool := F.scope == G.scope.map f && RT.beq F.table G.table

theorem renF_eq (f : ℕ → ℕ) (F G : RFac) (h : renF f F G = true) : F = G.ren f := by
  obtain ⟨s, T⟩ := F
  simp only [renF, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [RFac.ren, h1, RT.eq_of_beq _ _ h2]

/-- `renF` along two lists of equal length. -/
def renFs (f : ℕ → ℕ) : List RFac → List RFac → Bool
  | [], [] => true
  | F :: Fs, G :: Gs => renF f F G && renFs f Fs Gs
  | _, _ => false

theorem renFs_eq (f : ℕ → ℕ) : ∀ Fs Gs : List RFac, renFs f Fs Gs = true → Fs = Gs.map (RFac.ren f)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [renFs] at h
  | _ :: _, [], h => by simp [renFs] at h
  | F :: Fs, G :: Gs, h => by
    simp only [renFs, Bool.and_eq_true] at h
    rw [renF_eq f F G h.1, renFs_eq f Fs Gs h.2, List.map_cons]

theorem rfold_ren (p : ℕ) (f : ℕ → ℕ) (σ τ : ℕ → ℕ) : ∀ Gs : List RFac,
    (∀ G ∈ Gs, ∀ x ∈ G.scope, σ (f x) = τ x) →
      rfold p (Gs.map (RFac.ren f)) σ = rfold p Gs τ
  | [], _ => rfl
  | G :: Gs, h => by
    have ih := rfold_ren p f σ τ Gs fun G' h' => h G' (List.mem_cons_of_mem _ h')
    have hG : (G.ren f).at σ = G.at τ := by
      rw [RFac.ren_at]
      exact RFac.at_congr _ _ _ (h G List.mem_cons_self)
    simp only [rfold, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, hG]

theorem elimR_ren (p c l : ℕ) (f : ℕ → ℕ) (Gs : List RFac) (H : RFac)
    (hT : elimR p (fun _ => c) l Gs H = true)
    (hl : (Gs.all fun G => G.scope.contains l) = true)
    (hi : (H.scope.all fun x => f x != f l) = true) :
    elimR p (fun _ => c) (f l) (Gs.map (RFac.ren f)) (H.ren f) = true := by
  have hl' : ∀ G ∈ Gs, l ∈ G.scope := fun G hG => by
    simpa using (List.all_eq_true.1 hl) G hG
  have hi' : ∀ x ∈ H.scope, f x ≠ f l := fun x hx => by
    simpa using (List.all_eq_true.1 hi) x hx
  have e1 : (Gs.filter fun F => F.scope.contains l) = Gs :=
    List.filter_eq_self.2 fun G hG => by simpa using hl' G hG
  have e2 : ((Gs.map (RFac.ren f)).filter fun F => F.scope.contains (f l)) =
      Gs.map (RFac.ren f) := by
    refine List.filter_eq_self.2 fun F hF => ?_
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF
    exact List.contains_iff_mem.2 (List.mem_map_of_mem (hl' G hG))
  rw [elimR_split, Bool.and_eq_true] at hT ⊢
  obtain ⟨hS, hV⟩ := hT
  simp only [elimS, e1, e2, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hS ⊢
  obtain ⟨⟨_, hA⟩, hB⟩ := hS
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨x, hx, hxl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    exact hi' x hx hxl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨G, hG, hxG⟩ := hA x hx
    exact ⟨_, List.mem_map_of_mem hG, List.mem_map_of_mem hxG⟩
  · intro F hF y hy
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rcases hB G hG x hx with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (List.mem_map_of_mem h)
  · intro τ hτ
    have hlt : ∀ x ∈ H.scope, (τ ∘ f) x < c := fun x hx =>
      assigns_lt _ (H.ren f).scope τ hτ (f x) (List.mem_map_of_mem hx)
    obtain ⟨τ', hτ', hag⟩ := assigns_cover (fun _ => c) H.scope (τ ∘ f) hlt
    have e := (List.all_eq_true.1 hV) τ' hτ'
    simp only [elimV, e1, e2, beq_iff_eq] at e ⊢
    have hH : (H.ren f).at τ = H.at τ' := by
      rw [RFac.ren_at]
      exact RFac.at_congr _ _ _ fun x hx => (hag x hx).symm
    rw [hH, e]
    congr 2
    refine List.map_congr_left fun j _ => (rfold_ren p f _ _ Gs fun G hG x hx => ?_).symm
    by_cases hx0 : x = l
    · subst hx0; simp
    · have hxH := (hB G hG x hx).resolve_left hx0
      rw [Function.update_of_ne (hi' x hxH), Function.update_of_ne hx0]
      exact (hag x hxH).symm

/-- Step `s` is step `i` of `Ts` with the new scope and the label renamed by position, the
factors read through `g`. -/
def renE (g : ℕ → RFac) (Ts : List (ℕ × RFac × List ℕ)) (s : ℕ × RFac × List ℕ) (i : ℕ) : Bool :=
  match Ts[i]? with
  | none => false
  | some t =>
    let f := fun x => (s.2.1.scope ++ [s.1]).getD ((t.2.1.scope ++ [t.1]).idxOf x) 0
    s.1 == f t.1 && renFs f (s.2.2.map g) (t.2.2.map g) && renF f s.2.1 t.2.1 &&
      t.2.1.scope.all fun x => f x != f t.1

/-- `renE` along two lists of equal length. -/
def renEL (g : ℕ → RFac) (Ts : List (ℕ × RFac × List ℕ)) :
    List (ℕ × RFac × List ℕ) → List ℕ → Bool
  | [], [] => true
  | s :: ss, i :: is => renE g Ts s i && renEL g Ts ss is
  | _, _ => false

theorem elimR_renL (p c : ℕ) (g : ℕ → RFac) (Ts : List (ℕ × RFac × List ℕ))
    (hT : (Ts.all fun s => elimR p (fun _ => c) s.1 (s.2.2.map g) s.2.1) = true)
    (hl : (Ts.all fun s => (s.2.2.map g).all fun G => G.scope.contains s.1) = true) :
    ∀ (ss : List (ℕ × RFac × List ℕ)) (is : List ℕ), renEL g Ts ss is = true →
      (ss.all fun s => elimR p (fun _ => c) s.1 (s.2.2.map g) s.2.1) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [renEL] at h
  | _ :: _, [], h => by simp [renEL] at h
  | s :: ss, i :: is, h => by
    simp only [renEL, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.all_cons, elimR_renL p c g Ts hT hl ss is h2, Bool.and_true]
    unfold renE at h1
    split at h1
    · exact absurd h1 Bool.false_ne_true
    · next t ht =>
      have hmem : t ∈ Ts := List.mem_of_getElem? ht
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨hs, hF⟩, hn⟩, hi⟩ := h1
      have key : ∀ f : ℕ → ℕ, s.1 = f t.1 → renFs f (s.2.2.map g) (t.2.2.map g) = true →
          renF f s.2.1 t.2.1 = true → (t.2.1.scope.all fun x => f x != f t.1) = true →
          elimR p (fun _ => c) s.1 (s.2.2.map g) s.2.1 = true := by
        intro f hs hF hn hi
        rw [renFs_eq f _ _ hF, renF_eq f _ _ hn, hs]
        exact elimR_ren p c t.1 f _ t.2.1 (List.all_eq_true.1 hT t hmem)
          (List.all_eq_true.1 hl t hmem) hi
      exact key _ hs hF hn hi

end ArchytasZX
