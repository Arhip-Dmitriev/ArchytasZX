/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumPins
import ArchytasZX.PathSumNet

/-!
# Elimination with truth-table coefficients

Chosen free variables `V` of a path sum with coefficients `M / 2` are read as bit masks over their
assignments, so its phase and constraints become polynomials in the other variables with mask
coefficients (`compS`). `mstep` sums path variables and solves constraints on them.
`truth_sound`: the sum equals the constraints `C` alone, up to the factors 2, when `truthOK` holds.
-/

namespace ArchytasZX
namespace PSem

/-- Whether an element of `ZMod 2` is nonzero. -/
def b2 (x : ZMod 2) : Bool := !decide (x = 0)

theorem b2_mul : ∀ x y : ZMod 2, b2 (x * y) = (b2 x && b2 y) := by decide
theorem b2_add : ∀ x y : ZMod 2, b2 (x + y) = (b2 x ^^ b2 y) := by decide
theorem b2_inj : ∀ x y : ZMod 2, b2 x = b2 y → x = y := by decide
theorem b2_false : ∀ x : ZMod 2, b2 x = false → x = 0 := by decide

/-- The position of `τ` among the assignments of `V`, the last variable the lowest bit. -/
def idxV (τ : ℕ → ZMod 2) : List ℕ → ℕ
  | [] => 0
  | v :: vs => idxV τ vs + bif b2 (τ v) then 2 ^ vs.length else 0

theorem idxV_lt (τ : ℕ → ZMod 2) : ∀ V : List ℕ, idxV τ V < 2 ^ V.length
  | [] => by simp [idxV]
  | v :: vs => by
    have := idxV_lt τ vs
    simp only [idxV, List.length_cons, pow_succ]
    cases b2 (τ v) <;> simp <;> omega

theorem idxV_congr (τ ρ : ℕ → ZMod 2) : ∀ V : List ℕ, (∀ v ∈ V, τ v = ρ v) → idxV τ V = idxV ρ V
  | [], _ => rfl
  | v :: vs, h => by
    simp only [idxV]
    rw [h v List.mem_cons_self, idxV_congr τ ρ vs fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- The mask of the variable `x` over the assignments of `V`. -/
def varM (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs =>
    bif x.beq v then 2 ^ 2 ^ vs.length * (2 ^ 2 ^ vs.length - 1)
    else (2 ^ 2 ^ vs.length + 1) * varM x vs

theorem varM_lt (x : ℕ) : ∀ V : List ℕ, varM x V < 2 ^ 2 ^ V.length
  | [] => by simp [varM]
  | v :: vs => by
    have h := varM_lt x vs
    have e : 2 ^ 2 ^ (v :: vs).length = 2 ^ 2 ^ vs.length * 2 ^ 2 ^ vs.length := by
      rw [List.length_cons, pow_succ, mul_two, pow_add]
    have hp : 0 < 2 ^ 2 ^ vs.length := Nat.two_pow_pos _
    rw [e]
    simp only [varM]
    cases x.beq v with
    | true => exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp Nat.one_pos) hp
    | false =>
      simp only [Bool.cond_false]
      generalize 2 ^ 2 ^ vs.length = n at h hp ⊢
      calc (n + 1) * varM x vs ≤ (n + 1) * (n - 1) := Nat.mul_le_mul_left _ (by omega)
        _ < n * n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          nlinarith

theorem varM_bit (τ : ℕ → ZMod 2) (x : ℕ) : ∀ V : List ℕ, x ∈ V →
    (varM x V).testBit (idxV τ V) = b2 (τ x)
  | v :: vs, hx => by
    have hi := idxV_lt τ vs
    cases e : x.beq v with
    | true =>
      have ev := Nat.eq_of_beq_eq_true e
      subst ev
      simp only [varM, idxV, e, Bool.cond_true]
      rw [show 2 ^ 2 ^ vs.length * (2 ^ 2 ^ vs.length - 1) =
        2 ^ 2 ^ vs.length * (2 ^ 2 ^ vs.length - 1) + 0 from rfl,
        Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
      cases b2 (τ x) with
      | true => simp [Nat.testBit_two_pow_sub_one, hi]
      | false => simp [hi]
    | false =>
      have hv : x ∈ vs := by
        rcases List.mem_cons.1 hx with h | h
        · rw [h, Nat.beq_refl] at e; cases e
        · exact h
      have ih := varM_bit τ x vs hv
      simp only [varM, idxV, e, Bool.cond_false]
      rw [show (2 ^ 2 ^ vs.length + 1) * varM x vs = 2 ^ 2 ^ vs.length * varM x vs + varM x vs from
        by ring, Nat.testBit_two_pow_mul_add _ (varM_lt x vs)]
      cases b2 (τ v) with
      | true => simpa using ih
      | false => simpa [hi] using ih

/-! ## Polynomials with mask coefficients -/

/-- Terms (key, mask): the product of the variables at the key's set bits, where the mask has
the bit of the free variables' assignment. -/
abbrev MP := List (ℕ × ℕ)

open Classical in
/-- The product of the variables of `W` at the set bits of `a`. -/
noncomputable def kv (W : List ℕ) (τ : ℕ → ZMod 2) (a : ℕ) : ZMod 2 :=
  if ∀ p, p < W.length → a.testBit p = true → τ (W.getD p 0) = 1 then 1 else 0

/-- The value of a term at the assignment `i` of the free variables. -/
noncomputable def tv (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (t : ℕ × ℕ) : ZMod 2 :=
  bif t.2.testBit i then kv W τ t.1 else 0

/-- The value of a polynomial at the assignment `i` of the free variables. -/
noncomputable def ev (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (Q : MP) : ZMod 2 :=
  (Q.map (tv W i τ)).sum

theorem ev_nil (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) : ev W i τ [] = 0 := rfl

theorem ev_cons (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (t : ℕ × ℕ) (Q : MP) :
    ev W i τ (t :: Q) = tv W i τ t + ev W i τ Q := by simp [ev]

theorem kv_one {W : List ℕ} {τ : ℕ → ZMod 2} {a : ℕ}
    (h : ∀ p, p < W.length → a.testBit p = true → τ (W.getD p 0) = 1) : kv W τ a = 1 :=
  ite_eq_left h

theorem kv_not {W : List ℕ} {τ : ℕ → ZMod 2} {a : ℕ}
    (h : ¬ ∀ p, p < W.length → a.testBit p = true → τ (W.getD p 0) = 1) : kv W τ a = 0 :=
  ite_eq_right h

theorem kv_zero (W : List ℕ) (τ : ℕ → ZMod 2) : kv W τ 0 = 1 :=
  kv_one fun p _ h => by simp at h

theorem kv_or (W : List ℕ) (τ : ℕ → ZMod 2) (a b : ℕ) :
    kv W τ (a ||| b) = kv W τ a * kv W τ b := by
  by_cases ha : ∀ p, p < W.length → a.testBit p = true → τ (W.getD p 0) = 1
  · rw [kv_one ha, one_mul]
    by_cases hb : ∀ p, p < W.length → b.testBit p = true → τ (W.getD p 0) = 1
    · rw [kv_one hb]
      refine kv_one fun p hp h => ?_
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha p hp) (hb p hp)
    · rw [kv_not hb]
      exact kv_not fun H => hb fun p hp h => H p hp (by rw [Nat.testBit_or, h, Bool.or_true])
  · rw [kv_not ha, zero_mul]
    exact kv_not fun H => ha fun p hp h => H p hp (by rw [Nat.testBit_or, h, Bool.true_or])

theorem kv_clear (W : List ℕ) (τ : ℕ → ZMod 2) (a p : ℕ) (hp : p < W.length)
    (h : a.testBit p = true) : kv W τ a = τ (W.getD p 0) * kv W τ (a ^^^ 2 ^ p) := by
  have hb : ∀ r, (a ^^^ 2 ^ p).testBit r = (a.testBit r ^^ decide (p = r)) := fun r => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases z2_cases (τ (W.getD p 0)) with e | e
  · rw [e, zero_mul]
    exact kv_not fun H => by have := H p hp h; rw [e] at this; exact absurd this (by decide)
  · rw [e, one_mul]
    by_cases ha : ∀ r, r < W.length → a.testBit r = true → τ (W.getD r 0) = 1
    · rw [kv_one ha]
      refine (kv_one fun r hr hc => ?_).symm
      by_cases er : p = r
      · rw [← er]; exact e
      · rw [hb, decide_eq_false er, Bool.xor_false] at hc
        exact ha r hr hc
    · rw [kv_not ha]
      refine (kv_not fun H => ha fun r hr hc => ?_).symm
      by_cases er : p = r
      · rw [← er]; exact e
      · exact H r hr (by rw [hb, decide_eq_false er, Bool.xor_false]; exact hc)

theorem kv_bit (W : List ℕ) (τ : ℕ → ZMod 2) (p : ℕ) (hp : p < W.length) :
    kv W τ (2 ^ p) = τ (W.getD p 0) := by
  rw [kv_clear W τ _ p hp (by rw [Nat.testBit_two_pow]; simp), Nat.xor_self, kv_zero, mul_one]

theorem getD_ne {W : List ℕ} (hW : W.Nodup) {p r : ℕ} (hp : p < W.length) (hr : r < W.length)
    (h : r ≠ p) : W.getD r 0 ≠ W.getD p 0 := by
  rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hp]
  exact fun e => h ((List.Nodup.getElem_inj_iff hW).1 e)

theorem kv_upd (W : List ℕ) (hW : W.Nodup) (τ : ℕ → ZMod 2) (a p : ℕ) (b : ZMod 2)
    (hp : p < W.length) (h : a.testBit p = false) :
    kv W (Function.update τ (W.getD p 0) b) a = kv W τ a := by
  have e : (∀ r, r < W.length → a.testBit r = true →
      Function.update τ (W.getD p 0) b (W.getD r 0) = 1) ↔
      ∀ r, r < W.length → a.testBit r = true → τ (W.getD r 0) = 1 := by
    refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun hc => ?_
    rw [Function.update_of_ne (getD_ne hW hp hr fun q => by rw [q, h] at hc; cases hc)]
  unfold kv
  simp only [e]

/-- `t` added to `Q`, sorted by key. -/
def mins (t : ℕ × ℕ) : MP → MP
  | [] => [t]
  | u :: Q =>
    bif t.1.beq u.1 then
      bif (Nat.xor t.2 u.2).beq 0 then Q else (u.1, Nat.xor t.2 u.2) :: Q
    else bif t.1.blt u.1 then t :: u :: Q else u :: mins t Q

/-- `t` added to `Q` unless its mask is `0`. -/
def insT (t : ℕ × ℕ) (Q : MP) : MP := bif t.2.beq 0 then Q else mins t Q

theorem tv_xor (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (a m n : ℕ) :
    tv W i τ (a, Nat.xor m n) = tv W i τ (a, m) + tv W i τ (a, n) := by
  have e : (Nat.xor m n).testBit i = (m.testBit i ^^ n.testBit i) := Nat.testBit_xor m n i
  simp only [tv, e]
  cases m.testBit i <;> cases n.testBit i <;> simp [z2_add_self]

theorem tv_zero (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (a : ℕ) : tv W i τ (a, 0) = 0 := by
  simp [tv]

theorem ev_mins (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (t : ℕ × ℕ) :
    ∀ Q : MP, ev W i τ (mins t Q) = tv W i τ t + ev W i τ Q
  | [] => by rw [mins, ev_cons]
  | u :: Q => by
    simp only [mins]
    cases e : t.1.beq u.1 with
    | true =>
      have ek : t.1 = u.1 := Nat.eq_of_beq_eq_true e
      have hx : tv W i τ (u.1, Nat.xor t.2 u.2) = tv W i τ t + tv W i τ u := by
        rw [tv_xor, ← ek]
        conv_rhs => rw [show u = (t.1, u.2) by rw [ek]]
      simp only [Bool.cond_true]
      cases z : (Nat.xor t.2 u.2).beq 0 with
      | true =>
        rw [Nat.eq_of_beq_eq_true z, tv_zero] at hx
        rw [Bool.cond_true, ev_cons, ← add_assoc, ← hx, zero_add]
      | false => rw [Bool.cond_false, ev_cons, ev_cons, hx, add_assoc]
    | false =>
      simp only [Bool.cond_false]
      cases t.1.blt u.1 with
      | true => rw [Bool.cond_true, ev_cons]
      | false => rw [Bool.cond_false, ev_cons, ev_cons, ev_mins W i τ t Q]; ring

theorem ev_insT (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (t : ℕ × ℕ) (Q : MP) :
    ev W i τ (insT t Q) = tv W i τ t + ev W i τ Q := by
  unfold insT
  cases e : t.2.beq 0 with
  | true =>
    have : t = (t.1, 0) := by rw [← Nat.eq_of_beq_eq_true e]
    rw [Bool.cond_true, this, tv_zero, zero_add]
  | false => rw [Bool.cond_false, ev_mins]

/-- The terms without the variable at `p`. -/
def without (p : ℕ) : MP → MP
  | [] => []
  | t :: Q => bif t.1.testBit p then without p Q else t :: without p Q

/-- The terms with the variable at `p`, divided by it. -/
def coef (p : ℕ) : MP → MP
  | [] => []
  | t :: Q => bif t.1.testBit p then (Nat.xor t.1 (2 ^ p), t.2) :: coef p Q else coef p Q

/-- Whether no term holds the variable at `p`. -/
def freeP (p : ℕ) (Q : MP) : Bool := Q.all fun t => !t.1.testBit p

theorem ev_split (W : List ℕ) (i p : ℕ) (τ : ℕ → ZMod 2) (hp : p < W.length) :
    ∀ Q : MP, ev W i τ Q = τ (W.getD p 0) * ev W i τ (coef p Q) + ev W i τ (without p Q)
  | [] => by simp [coef, without, ev_nil]
  | t :: Q => by
    have ih := ev_split W i p τ hp Q
    simp only [coef, without]
    cases e : t.1.testBit p with
    | true =>
      have : tv W i τ t = τ (W.getD p 0) * tv W i τ (Nat.xor t.1 (2 ^ p), t.2) := by
        simp only [tv]
        cases t.2.testBit i with
        | true => exact kv_clear W τ t.1 p hp e
        | false => simp
      rw [Bool.cond_true, Bool.cond_true, ev_cons, ev_cons, ih, this]
      ring
    | false => rw [Bool.cond_false, Bool.cond_false, ev_cons, ev_cons, ih]; ring

theorem freeP_without (p : ℕ) : ∀ Q : MP, freeP p (without p Q) = true
  | [] => rfl
  | t :: Q => by
    have ih := freeP_without p Q
    simp only [without]
    cases e : t.1.testBit p with
    | true => exact ih
    | false =>
      rw [Bool.cond_false]
      simp only [freeP, List.all_cons, e, Bool.not_false, Bool.true_and]
      exact ih

theorem freeP_coef (p : ℕ) : ∀ Q : MP, freeP p (coef p Q) = true
  | [] => rfl
  | t :: Q => by
    have ih := freeP_coef p Q
    simp only [coef]
    cases e : t.1.testBit p with
    | false => exact ih
    | true =>
      rw [Bool.cond_true]
      have : (Nat.xor t.1 (2 ^ p)).testBit p = false := by
        rw [show Nat.xor t.1 (2 ^ p) = t.1 ^^^ 2 ^ p from rfl, Nat.testBit_xor, e,
          Nat.testBit_two_pow]
        simp
      simp only [freeP, List.all_cons, this, Bool.not_false, Bool.true_and]
      exact ih

theorem ev_upd (W : List ℕ) (hW : W.Nodup) (i p : ℕ) (τ : ℕ → ZMod 2) (b : ZMod 2)
    (hp : p < W.length) : ∀ Q : MP, freeP p Q = true →
      ev W i (Function.update τ (W.getD p 0) b) Q = ev W i τ Q
  | [], _ => rfl
  | t :: Q, h => by
    simp only [freeP, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [ev_cons, ev_cons, ev_upd W hW i p τ b hp Q h.2]
    simp only [tv, kv_upd W hW τ t.1 p b hp h.1]

/-- `t` times `B`, added to `Q`. -/
def mulT (t : ℕ × ℕ) : MP → MP → MP
  | [], Q => Q
  | b :: B, Q => mulT t B (insT (Nat.lor t.1 b.1, Nat.land t.2 b.2) Q)

theorem ev_mulT (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (t : ℕ × ℕ) :
    ∀ B Q : MP, ev W i τ (mulT t B Q) = tv W i τ t * ev W i τ B + ev W i τ Q
  | [], Q => by simp [mulT, ev_nil]
  | b :: B, Q => by
    have e : tv W i τ (Nat.lor t.1 b.1, Nat.land t.2 b.2) = tv W i τ t * tv W i τ b := by
      have h1 : (Nat.land t.2 b.2).testBit i = (t.2.testBit i && b.2.testBit i) :=
        Nat.testBit_and t.2 b.2 i
      have h2 : kv W τ (Nat.lor t.1 b.1) = kv W τ t.1 * kv W τ b.1 := kv_or W τ t.1 b.1
      simp only [tv, h1, h2]
      cases t.2.testBit i <;> cases b.2.testBit i <;> simp
    rw [mulT, ev_mulT W i τ t B, ev_insT, ev_cons, e]
    ring

/-- `B` times each term of the first list, added to `Q`. -/
def mulA (B : MP) : MP → MP → MP
  | [], Q => Q
  | t :: A, Q => mulA B A (mulT t B Q)

theorem ev_mulA (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (B : MP) :
    ∀ A Q : MP, ev W i τ (mulA B A Q) = ev W i τ A * ev W i τ B + ev W i τ Q
  | [], Q => by simp [mulA, ev_nil]
  | t :: A, Q => by rw [mulA, ev_mulA W i τ B A, ev_mulT, ev_cons]; ring

/-- `Q` with the variable at `q` set to `B`. -/
def subP (q : ℕ) (B Q : MP) : MP := mulA B (coef q Q) (without q Q)

theorem ev_subP (W : List ℕ) (hW : W.Nodup) (i q : ℕ) (τ : ℕ → ZMod 2) (B Q : MP)
    (hq : q < W.length) : ev W i τ (subP q B Q) =
      ev W i (Function.update τ (W.getD q 0) (ev W i τ B)) Q := by
  rw [subP, ev_mulA, ev_split W i q (Function.update τ (W.getD q 0) (ev W i τ B)) hq Q,
    Function.update_self, ev_upd W hW i q τ _ hq _ (freeP_coef q Q),
    ev_upd W hW i q τ _ hq _ (freeP_without q Q)]
  ring

theorem ev_subP_eq (W : List ℕ) (hW : W.Nodup) (i q : ℕ) (τ : ℕ → ZMod 2) (B Q : MP)
    (hq : q < W.length) (h : τ (W.getD q 0) = ev W i τ B) :
    ev W i τ (subP q B Q) = ev W i τ Q := by
  rw [ev_subP W hW i q τ B Q hq, ← h, Function.update_eq_self]

/-! ## Elimination steps -/

/-- A sum over path positions of the sign of `phase` where `cons` and `rows` vanish. -/
structure MS where
  path : List ℕ
  phase : MP
  cons : List MP
  rows : List MP
deriving DecidableEq

/-- A step: a path variable summed into a constraint, two summed by a substitution, or a
constraint solved for a variable. -/
inductive MStep where
  | dual (p : ℕ) : MStep
  | piv (p q : ℕ) : MStep
  | solve (q : ℕ) : MStep

/-- The sign of an F_2 value. -/
noncomputable def sg (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

open Classical in
/-- The summand of `S` at the assignment `i` of the free variables. -/
noncomputable def mw (W : List ℕ) (i : ℕ) (S : MS) (τ : ℕ → ZMod 2) : ℂ :=
  if ∀ q ∈ S.cons ++ S.rows, ev W i τ q = 0 then sg (ev W i τ S.phase) else 0

/-- The value of `S` at the assignment `i` of the free variables. -/
noncomputable def mv (W : List ℕ) (i : ℕ) (S : MS) (σ : ℕ → ZMod 2) : ℂ :=
  bsum (S.path.map fun p => W.getD p 0) (mw W i S) σ

/-- Whether the variable at `q` occurs in `Q` as one term with the full mask alone. -/
def unitP (F q : ℕ) (Q : MP) : Bool :=
  match coef q Q with
  | [t] => t.1.beq 0 && t.2.beq F
  | _ => false

theorem unitP_ev {W : List ℕ} {i F q : ℕ} (τ : ℕ → ZMod 2) (hF : F.testBit i = true)
    (hq : q < W.length) {Q : MP} (h : unitP F q Q = true) :
    ev W i τ Q = τ (W.getD q 0) + ev W i τ (without q Q) := by
  unfold unitP at h
  split at h
  · rename_i t e
    rw [Bool.and_eq_true] at h
    have ht : t = (0, F) := Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
    rw [ev_split W i q τ hq Q, e, ht, ev_cons, ev_nil]
    simp [tv, hF, kv_zero]
  · cases h

/-- `S` after a step, when the step applies. -/
def mstep (F n : ℕ) : MStep → MS → Option MS
  | .dual p, S =>
    bif S.path.contains p && S.cons.all (freeP p) && S.rows.all (freeP p) then
      some ⟨S.path.erase p, without p S.phase, coef p S.phase :: S.cons, S.rows⟩
    else none
  | .piv p q, S =>
    bif S.path.contains p && (S.path.erase p).contains q && S.cons.all (freeP p) &&
        S.rows.all (freeP p) && unitP F q (coef p S.phase) then
      some ⟨(S.path.erase p).erase q, subP q (without q (coef p S.phase)) (without p S.phase),
        S.cons.map (subP q (without q (coef p S.phase))),
        S.rows.map (subP q (without q (coef p S.phase)))⟩
    else none
  | .solve q, S =>
    match S.cons.find? (unitP F q) with
    | none => none
    | some c =>
      bif q.blt n then
        some ⟨S.path, subP q (without q c) S.phase,
          ((S.cons.erase c).map (subP q (without q c))).filter fun d => !d.isEmpty,
          S.rows.map (subP q (without q c)) ++ [c]⟩
      else none

/-- The number of factors 2 of a step. -/
def mfac : MStep → ℕ
  | .solve _ => 0
  | _ => 1

theorem sg_pair (b r : ZMod 2) :
    sg (0 * b + r) + sg (1 * b + r) = if b = 0 then 2 * sg r else 0 := by
  rcases z2_cases b with e | e <;> rcases z2_cases r with f | f <;> subst e <;> subst f <;>
    simp [sg, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

/-- The two values of a path variable in no constraint summed. -/
theorem mw_pair (W : List ℕ) (hW : W.Nodup) (i p : ℕ) (S : MS) (τ : ℕ → ZMod 2)
    (hp : p < W.length) (hc : ∀ q ∈ S.cons ++ S.rows, freeP p q = true) :
    mw W i S (Function.update τ (W.getD p 0) 0) + mw W i S (Function.update τ (W.getD p 0) 1) =
      2 * mw W i ⟨[], without p S.phase, coef p S.phase :: S.cons, S.rows⟩ τ := by
  have h1 : ∀ b, (∀ q ∈ S.cons ++ S.rows, ev W i (Function.update τ (W.getD p 0) b) q = 0) ↔
      ∀ q ∈ S.cons ++ S.rows, ev W i τ q = 0 := fun b =>
    forall_congr' fun q => forall_congr' fun hq => by rw [ev_upd W hW i p τ b hp q (hc q hq)]
  have h2 : ∀ b, ev W i (Function.update τ (W.getD p 0) b) S.phase =
      b * ev W i τ (coef p S.phase) + ev W i τ (without p S.phase) := fun b => by
    rw [ev_split W i p _ hp, Function.update_self, ev_upd W hW i p τ b hp _ (freeP_coef p _),
      ev_upd W hW i p τ b hp _ (freeP_without p _)]
  unfold mw
  simp only [h1, h2, List.cons_append, List.forall_mem_cons]
  by_cases H : ∀ q ∈ S.cons ++ S.rows, ev W i τ q = 0
  · simp only [eq_true H, ite_true, and_true]
    rw [sg_pair]
    split_ifs <;> simp
  · simp only [eq_false H, ite_false, and_false, add_zero, mul_zero]

theorem getD_nodup {W : List ℕ} (hW : W.Nodup) {l : List ℕ} (hl : l.Nodup)
    (hb : ∀ p ∈ l, p < W.length) : (l.map fun p => W.getD p 0).Nodup :=
  List.Nodup.map_on (fun x hx y hy e => by
    by_contra h
    exact getD_ne hW (hb y hy) (hb x hx) h e) hl

theorem mem_append_all {p : ℕ} {S : MS} (h1 : S.cons.all (freeP p) = true)
    (h2 : S.rows.all (freeP p) = true) : ∀ q ∈ S.cons ++ S.rows, freeP p q = true := fun q hq =>
  (List.mem_append.1 hq).elim (List.all_eq_true.1 h1 q) (List.all_eq_true.1 h2 q)

theorem mstep_sound (F : ℕ) (W : List ℕ) (hW : W.Nodup) (i : ℕ) (hF : F.testBit i = true)
    (st : MStep) (S S' : MS) (hnd : S.path.Nodup) (hb : ∀ p ∈ S.path, p < W.length)
    (h : mstep F W.length st S = some S') :
    (∀ σ, mv W i S σ = 2 ^ mfac st * mv W i S' σ) ∧ S'.path.Nodup ∧
      ∀ p ∈ S'.path, p < W.length := by
  cases st with
  | dual p =>
    simp only [mstep] at h
    cases hc : S.path.contains p && S.cons.all (freeP p) && S.rows.all (freeP p) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have hm : p ∈ S.path := List.contains_iff_mem.1 h1
      refine ⟨fun σ => ?_, hnd.erase p, fun r hr => hb r (List.mem_of_mem_erase hr)⟩
      have hp := (List.perm_cons_erase hm).map fun p => W.getD p 0
      have hn := getD_nodup hW hnd hb
      rw [hp.nodup_iff, List.map_cons, List.nodup_cons] at hn
      unfold mv
      rw [bsum_perm _ hp, List.map_cons, bsum_head _ _ _ _ hn.1,
        show mfac (.dual p) = 1 from rfl, pow_one,
        ← bsum_mul_left (fun _ => (2 : ℂ)) _ _ (fun _ _ _ _ => rfl)]
      exact bsum_congr _ _ (fun τ => mw_pair W hW i p S τ (hb p hm) (mem_append_all h2 h3)) _ σ
  | piv p q =>
    simp only [mstep] at h
    cases hc : S.path.contains p && (S.path.erase p).contains q && S.cons.all (freeP p) &&
        S.rows.all (freeP p) && unitP F q (coef p S.phase) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, hu⟩ := hc
      have hm : p ∈ S.path := List.contains_iff_mem.1 h1
      have hm' : q ∈ S.path.erase p := List.contains_iff_mem.1 h1'
      have hqW := hb q (List.mem_of_mem_erase hm')
      refine ⟨fun σ => ?_, (hnd.erase p).erase q, fun r hr =>
        hb r (List.mem_of_mem_erase (List.mem_of_mem_erase hr))⟩
      have hp := ((List.perm_cons_erase hm).trans
        ((List.perm_cons_erase hm').cons p)).map fun p => W.getD p 0
      have hn := getD_nodup hW hnd hb
      rw [hp.nodup_iff, List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
      unfold mv
      rw [bsum_perm _ hp, List.map_cons, List.map_cons, bsum_head _ _ _ _ hn.1,
        bsum_head _ _ _ _ hn.2.1, show mfac (.piv p q) = 1 from rfl, pow_one,
        ← bsum_mul_left (fun _ => (2 : ℂ)) _ _ (fun _ _ _ _ => rfl)]
      refine bsum_congr _ _ (fun τ => ?_) _ σ
      set B := without q (coef p S.phase) with hB
      set T : MS := ⟨[], without p S.phase, coef p S.phase :: S.cons, S.rows⟩ with hT
      have hk : ∀ b, ev W i (Function.update τ (W.getD q 0) b) (coef p S.phase) =
          b + ev W i τ B := fun b => by
        rw [unitP_ev _ hF hqW hu, Function.update_self,
          ev_upd W hW i q τ b hqW _ (freeP_without q _)]
      have hbad : ∀ b, b ≠ ev W i τ B → mw W i T (Function.update τ (W.getD q 0) b) = 0 :=
        fun b hne => by
          unfold mw
          refine ite_eq_right fun H => hne ?_
          have := H _ (List.mem_append_left _ List.mem_cons_self)
          rw [hk] at this
          exact z2_eq_of_add _ _ this
      have hgood : mw W i T (Function.update τ (W.getD q 0) (ev W i τ B)) =
          mw W i ⟨(S.path.erase p).erase q, subP q B (without p S.phase),
            S.cons.map (subP q B), S.rows.map (subP q B)⟩ τ := by
        have hz : ev W i (Function.update τ (W.getD q 0) (ev W i τ B)) (coef p S.phase) = 0 := by
          rw [hk, z2_add_self]
        have hiff : (∀ d ∈ coef p S.phase :: S.cons ++ S.rows,
            ev W i (Function.update τ (W.getD q 0) (ev W i τ B)) d = 0) ↔
            ∀ d ∈ S.cons.map (subP q B) ++ S.rows.map (subP q B), ev W i τ d = 0 := by
          rw [← List.map_append]
          simp only [List.cons_append, List.forall_mem_cons, hz, true_and,
            List.forall_mem_map, ev_subP W hW i q τ B _ hqW]
        unfold mw
        simp only [hT]
        simp only [hiff, ev_subP W hW i q τ B _ hqW]
      rw [mw_pair W hW i p S _ (hb p hm) (mem_append_all h2 h3),
        mw_pair W hW i p S _ (hb p hm) (mem_append_all h2 h3), ← mul_add, ← hgood]
      congr 1
      rcases z2_cases (ev W i τ B) with e | e
      · rw [hbad 1 (by rw [e]; decide), add_zero, e]
      · rw [hbad 0 (by rw [e]; decide), zero_add, e]
  | solve q =>
    simp only [mstep] at h
    split at h
    · cases h
    · rename_i c hc
      cases hq : q.blt W.length with
      | false => rw [hq] at h; cases h
      | true =>
        rw [hq, Bool.cond_true, Option.some.injEq] at h
        subst h
        have hqW := of_blt hq
        have hu : unitP F q c = true := List.find?_some hc
        have hcm : c ∈ S.cons := List.mem_of_find?_eq_some hc
        refine ⟨fun σ => ?_, hnd, hb⟩
        rw [show mfac (.solve q) = 0 from rfl, pow_zero, one_mul]
        unfold mv
        refine bsum_congr _ _ (fun τ => ?_) _ σ
        have hs : ev W i τ c = 0 → ∀ d, ev W i τ (subP q (without q c) d) = ev W i τ d :=
          fun h0 d => ev_subP_eq W hW i q τ _ d hqW (by
            rw [unitP_ev τ hF hqW hu] at h0
            exact z2_eq_of_add _ _ h0)
        have hiff : (∀ d ∈ S.cons ++ S.rows, ev W i τ d = 0) ↔
            ∀ d ∈ (((S.cons.erase c).map (subP q (without q c))).filter fun d => !d.isEmpty) ++
              (S.rows.map (subP q (without q c)) ++ [c]), ev W i τ d = 0 := by
          constructor
          · intro H d hd
            have h0 := H c (List.mem_append_left _ hcm)
            rcases List.mem_append.1 hd with hd | hd
            · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hd).1
              rw [hs h0]
              exact H e (List.mem_append_left _ (List.mem_of_mem_erase he))
            · rcases List.mem_append.1 hd with hd | hd
              · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
                rw [hs h0]
                exact H e (List.mem_append_right _ he)
              · rw [List.mem_singleton.1 hd]; exact h0
          · intro H d hd
            have h0 := H c (List.mem_append_right _ (List.mem_append_right _
              (List.mem_singleton.2 rfl)))
            rcases List.mem_append.1 hd with hd | hd
            · rcases List.mem_cons.1 ((List.perm_cons_erase hcm).mem_iff.1 hd) with e | he
              · rw [e]; exact h0
              · rw [← hs h0]
                cases hn : (subP q (without q c) d).isEmpty with
                | true => rw [List.isEmpty_iff.1 hn]; rfl
                | false =>
                  exact H _ (List.mem_append_left _ (List.mem_filter.2
                    ⟨List.mem_map.2 ⟨d, he, rfl⟩, by rw [hn]; rfl⟩))
            · rw [← hs h0]
              exact H _ (List.mem_append_right _ (List.mem_append_left _
                (List.mem_map.2 ⟨d, hd, rfl⟩)))
        unfold mw
        simp only [hiff]
        split_ifs with H
        · have h0 := H c (List.mem_append_right _ (List.mem_append_right _
            (List.mem_singleton.2 rfl)))
          rw [hs h0]
        · rfl

/-- `S` after the steps. -/
def mrun (F n : ℕ) : List MStep → MS → Option MS
  | [], S => some S
  | st :: sts, S => match mstep F n st S with
    | none => none
    | some T => mrun F n sts T

/-- `S` after blocks of steps, each with the stated value after it. -/
def mchain (F n : ℕ) : List (List MStep × MS) → MS → Option MS
  | [], S => some S
  | (sts, T) :: L, S => bif decide (mrun F n sts S = some T) then mchain F n L T else none

/-- The number of factors 2 of the blocks. -/
def nfac (L : List (List MStep × MS)) : ℕ := (L.map fun b => (b.1.map mfac).sum).sum

theorem mrun_sound (F : ℕ) (W : List ℕ) (hW : W.Nodup) (i : ℕ) (hF : F.testBit i = true) :
    ∀ (sts : List MStep) (S S' : MS), S.path.Nodup → (∀ p ∈ S.path, p < W.length) →
      mrun F W.length sts S = some S' →
      (∀ σ, mv W i S σ = 2 ^ (sts.map mfac).sum * mv W i S' σ) ∧ S'.path.Nodup ∧
        ∀ p ∈ S'.path, p < W.length
  | [], S, S', hnd, hb, h => by
    rw [mrun, Option.some.injEq] at h
    subst h
    exact ⟨fun σ => by simp, hnd, hb⟩
  | st :: sts, S, S', hnd, hb, h => by
    rw [mrun] at h
    split at h
    · cases h
    · rename_i T hT
      obtain ⟨a1, a2, a3⟩ := mstep_sound F W hW i hF st S T hnd hb hT
      obtain ⟨b1, b2, b3⟩ := mrun_sound F W hW i hF sts T S' a2 a3 h
      refine ⟨fun σ => ?_, b2, b3⟩
      rw [a1, b1, List.map_cons, List.sum_cons, pow_add]
      ring

theorem mchain_sound (F : ℕ) (W : List ℕ) (hW : W.Nodup) (i : ℕ) (hF : F.testBit i = true) :
    ∀ (L : List (List MStep × MS)) (S S' : MS), S.path.Nodup → (∀ p ∈ S.path, p < W.length) →
      mchain F W.length L S = some S' → ∀ σ, mv W i S σ = 2 ^ nfac L * mv W i S' σ
  | [], S, S', _, _, h, σ => by
    rw [mchain, Option.some.injEq] at h
    subst h
    simp [nfac]
  | (sts, T) :: L, S, S', hnd, hb, h, σ => by
    rw [mchain] at h
    cases e : decide (mrun F W.length sts S = some T) with
    | false => rw [e] at h; cases h
    | true =>
      rw [e, Bool.cond_true] at h
      obtain ⟨a1, a2, a3⟩ := mrun_sound F W hW i hF sts S T hnd hb (of_decide_eq_true e)
      rw [a1, mchain_sound F W hW i hF L T S' a2 a3 h σ]
      simp only [nfac, List.map_cons, List.sum_cons, pow_add]
      ring

/-! ## The final comparison -/

/-- Whether a constraint is a mask alone. -/
def isR : MP → Bool
  | [] => true
  | [t] => t.1.beq 0
  | _ => false

/-- The assignments at which every mask of `C` vanishes. -/
def allow (F : ℕ) : List MP → ℕ
  | [] => F
  | c :: C => c.foldr (fun t a => Nat.land a (Nat.xor F t.2)) (allow F C)

/-- `Q` with its masks cut to `A`. -/
def cutP (A : ℕ) : MP → MP
  | [] => []
  | t :: Q => bif (Nat.land t.2 A).beq 0 then cutP A Q else (t.1, Nat.land t.2 A) :: cutP A Q

theorem allow_bit (F : ℕ) (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (hF : F.testBit i = true) :
    ∀ C : List MP, C.all isR = true →
      ((allow F C).testBit i = true ↔ ∀ q ∈ C, ev W i τ q = 0)
  | [], _ => by simp [allow, hF]
  | c :: C, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := allow_bit F W i τ hF C h.2
    rw [List.forall_mem_cons, ← ih]
    match c, h.1 with
    | [], _ => simp [allow, ev_nil]
    | [t], ht =>
      have h0 : t.1 = 0 := Nat.eq_of_beq_eq_true ht
      have e : (allow F ([t] :: C)).testBit i = ((allow F C).testBit i && !t.2.testBit i) := by
        simp only [allow, List.foldr_cons, List.foldr_nil]
        rw [show Nat.land (allow F C) (Nat.xor F t.2) = allow F C &&& (F ^^^ t.2) from rfl,
          Nat.testBit_and, Nat.testBit_xor, hF, Bool.true_xor]
      rw [e, ev_cons, ev_nil]
      simp only [tv, h0, kv_zero, add_zero]
      cases t.2.testBit i <;> cases (allow F C).testBit i <;> simp

theorem ev_cutP (W : List ℕ) (A i : ℕ) (τ : ℕ → ZMod 2) (hA : A.testBit i = true) :
    ∀ Q : MP, ev W i τ (cutP A Q) = ev W i τ Q
  | [] => rfl
  | t :: Q => by
    have ih := ev_cutP W A i τ hA Q
    have e : (Nat.land t.2 A).testBit i = t.2.testBit i := by
      rw [show Nat.land t.2 A = t.2 &&& A from rfl, Nat.testBit_and, hA, Bool.and_true]
    simp only [cutP]
    cases z : (Nat.land t.2 A).beq 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true z, Nat.zero_testBit] at e
      rw [Bool.cond_true, ih, ev_cons]
      simp [tv, ← e]
    | false =>
      rw [Bool.cond_false, ev_cons, ev_cons, ih]
      simp only [tv, e]

/-- Whether two lists hold the same constraints. -/
def sameR (A B : List MP) : Bool := A.all B.contains && B.all A.contains

theorem sameR_iff {A B : List MP} (h : sameR A B = true) (f : MP → Prop) :
    (∀ q ∈ A, f q) ↔ ∀ q ∈ B, f q := by
  rw [sameR, Bool.and_eq_true] at h
  exact ⟨fun H q hq => H q (List.contains_iff_mem.1 (List.all_eq_true.1 h.2 q hq)),
    fun H q hq => H q (List.contains_iff_mem.1 (List.all_eq_true.1 h.1 q hq))⟩

/-- Whether two summed states agree at every assignment their restrictions allow. -/
def finOK (F : ℕ) (S T : MS) : Bool :=
  S.path.isEmpty && T.path.isEmpty && S.cons.all isR && T.cons.all isR &&
    (allow F S.cons).beq (allow F T.cons) &&
    sameR (S.rows.map (cutP (allow F S.cons))) (T.rows.map (cutP (allow F S.cons))) &&
    (cutP (allow F S.cons) S.phase).isEmpty && (cutP (allow F S.cons) T.phase).isEmpty

theorem fin_sound (F : ℕ) (W : List ℕ) (i : ℕ) (hF : F.testBit i = true) (S T : MS)
    (h : finOK F S T = true) (σ : ℕ → ZMod 2) : mv W i S σ = mv W i T σ := by
  simp only [finOK, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h5 := Nat.eq_of_beq_eq_true h5
  have a1 := allow_bit F W i σ hF S.cons h3
  have a2 := allow_bit F W i σ hF T.cons h4
  rw [← h5] at a2
  unfold mv
  rw [h1, h2]
  simp only [List.map_nil, bsum, mw, List.forall_mem_append, ← a1, ← a2]
  cases hA : (allow F S.cons).testBit i with
  | false => simp
  | true =>
    have hr : ∀ R : List MP, (∀ q ∈ R, ev W i σ q = 0) ↔
        ∀ q ∈ R.map (cutP (allow F S.cons)), ev W i σ q = 0 := fun R => by
      simp only [List.forall_mem_map, ev_cutP W _ i σ hA]
    have hrr : (∀ q ∈ S.rows, ev W i σ q = 0) ↔ ∀ q ∈ T.rows, ev W i σ q = 0 := by
      rw [hr S.rows, hr T.rows]
      exact sameR_iff h6 _
    have hp : ev W i σ S.phase = ev W i σ T.phase := by
      rw [← ev_cutP W _ i σ hA S.phase, h7, ← ev_cutP W _ i σ hA T.phase, h8]
    simp only [hrr, hp]

/-! ## Path sums as sums with mask coefficients -/

/-- The key of a monomial: the positions of its variables of rank other than 1. -/
def keyM (U : RenT) : Mono → ℕ
  | [] => 0
  | v :: m => bif (U.rank v).beq 1 then keyM U m else Nat.lor (2 ^ U.root v) (keyM U m)

/-- The mask of a monomial: that of its variables of rank 1. -/
def mskM (U : RenT) (F : ℕ) : Mono → ℕ
  | [] => F
  | v :: m => bif (U.rank v).beq 1 then Nat.land (U.root v) (mskM U F m) else mskM U F m

/-- A polynomial over keys and masks. -/
def compP (U : RenT) (F : ℕ) : F2 → MP
  | [] => []
  | m :: q => insT (keyM U m, mskM U F m) (compP U F q)

/-- Whether every variable of a polynomial is a key of `U`. -/
def inU (U : RenT) (q : F2) : Bool := q.all fun m => m.all U.has

/-- `v`'s entry in `U`: its mask at `i`, or its position in `W`. -/
def Entry (U : RenT) (W : List ℕ) (i : ℕ) (τ : ℕ → ZMod 2) (v : ℕ) : Prop :=
  ((U.rank v).beq 1 = true ∧ (U.root v).testBit i = b2 (τ v)) ∨
    ((U.rank v).beq 1 = false ∧ U.root v < W.length ∧ W.getD (U.root v) 0 = v)

theorem compM_tv (U : RenT) (F i : ℕ) (W : List ℕ) (τ : ℕ → ZMod 2) (hF : F.testBit i = true) :
    ∀ m : Mono, (∀ v ∈ m, Entry U W i τ v) → tv W i τ (keyM U m, mskM U F m) = mz τ m
  | [], _ => by simp [keyM, mskM, tv, hF, kv_zero, mz]
  | v :: m, h => by
    have ih := compM_tv U F i W τ hF m fun w hw => h w (List.mem_cons_of_mem _ hw)
    have e : mz τ (v :: m) = τ v * mz τ m := by simp [mz]
    rw [e, ← ih]
    rcases h v List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [keyM, mskM, h1, Bool.cond_true, tv]
      rw [show Nat.land (U.root v) (mskM U F m) = U.root v &&& mskM U F m from rfl,
        Nat.testBit_and, h2]
      rcases z2_cases (τ v) with e | e <;> rw [e] <;> simp [b2]
    · simp only [keyM, mskM, h1, Bool.cond_false, tv]
      rw [show Nat.lor (2 ^ U.root v) (keyM U m) = 2 ^ U.root v ||| keyM U m from rfl, kv_or,
        kv_bit W τ _ h2, h3]
      cases (mskM U F m).testBit i <;> simp

theorem comp_ev (U : RenT) (F i : ℕ) (W : List ℕ) (τ : ℕ → ZMod 2) (hF : F.testBit i = true) :
    ∀ q : F2, (∀ m ∈ q, ∀ v ∈ m, Entry U W i τ v) → ev W i τ (compP U F q) = fz τ q
  | [], _ => rfl
  | m :: q, h => by
    rw [compP, ev_insT, comp_ev U F i W τ hF q fun w hw => h w (List.mem_cons_of_mem _ hw),
      compM_tv U F i W τ hF m (h m List.mem_cons_self), fz_cons]

/-- The mask form of a path sum with phase coefficients `M / 2`. -/
def compS (U : RenT) (F : ℕ) (s : Data) : MS :=
  ⟨s.path.map U.root, compP U F (s.phase.map Prod.fst), s.cons.map (compP U F), []⟩

/-- Whether `U` holds the masks of `V` and the positions of `W`, the phase has coefficients
`M / 2` alone, and the blocks `L` from `s` and `L'` from the constraints `C` end on states that
agree. -/
def truthOK (M F : ℕ) (V W : List ℕ) (U : RenT) (L L' : List (List MStep × MS)) (C : List F2)
    (s : Data) : Bool :=
  Nat.blt 0 M && F.beq (2 ^ 2 ^ V.length - 1) && incB W && s.rows.isEmpty &&
    (s.phase.all fun t => (2 * t.2).beq M) &&
    (U.keys.all fun x => bif (U.rank x).beq 1 then V.contains x && (U.root x).beq (varM x V) else
      (U.root x).blt W.length && (W.getD (U.root x) 0).beq x) &&
    decide s.path.Nodup && (s.path.all fun x => U.has x && !(U.rank x).beq 1) &&
    (V.all fun v => (U.rank v).beq 1) &&
    inU U (s.phase.map Prod.fst) && s.cons.all (inU U) && C.all (inU U) && (nfac L').beq 0 &&
    match mchain F W.length L (compS U F s),
      mchain F W.length L' ⟨[], [], C.map (compP U F), []⟩ with
    | some S, some T => finOK F S T
    | _, _ => false

theorem bsum_agree (f g : (ℕ → ZMod 2) → ℂ) : ∀ (ys : List ℕ) (σ : ℕ → ZMod 2),
    (∀ τ, (∀ y, y ∉ ys → τ y = σ y) → f τ = g τ) → bsum ys f σ = bsum ys g σ
  | [], σ, h => h σ fun _ _ => rfl
  | y :: ys, σ, h => by
    have k : ∀ b, bsum ys f (Function.update σ y b) = bsum ys g (Function.update σ y b) :=
      fun b => bsum_agree f g ys _ fun τ hτ => h τ fun w hw => by
        rw [List.mem_cons, not_or] at hw
        rw [hτ w hw.2, Function.update_of_ne hw.1]
    simp only [bsum, k]

theorem ex_half_sg (M : ℕ) (hM : 0 < M) (τ : ℕ → ZMod 2) (P : Poly)
    (h : ∀ t ∈ P, 2 * t.2 = M) : ex ((pn τ P : ℝ) / M) = sg (fz τ (P.map Prod.fst)) := by
  have e : P = (P.map Prod.fst).map fun m => (m, M / 2) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id P]
    refine List.map_congr_left fun t ht => ?_
    have := h t ht
    exact Prod.ext rfl (by simp only [id, Function.comp]; omega)
  by_cases hP : P = []
  · subst hP
    simp [pn, fz, sg, ex_zero]
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil P hP
    have h2 : M = 2 * (M / 2) := by have := h t ht; omega
    have hr : (2 * (M / 2)) % M = 0 := by rw [← h2, Nat.mod_self]
    conv_lhs => rw [e]
    rw [ex_peq hM (pn_linlift τ M (M / 2) hr (P.map Prod.fst))]
    rcases z2_cases (fz τ (P.map Prod.fst)) with z | z
    · rw [z]; simp [zq, sg, ex_zero]
    · rw [z]
      have := ex_half_r M (M / 2) hM h2
      generalize M / 2 = r at this ⊢
      simpa [zq, sg] using this

theorem truth_sound (M : ℕ) (c : ℂ) (F : ℕ) (V W : List ℕ) (U : RenT)
    (L L' : List (List MStep × MS)) (C : List F2) (s : Data) (σ : ℕ → ZMod 2)
    (h : truthOK M F V W U L L' C s = true) :
    val M c s σ =
      val M (2 ^ nfac L * c) { path := [], phase := [], cons := C, rows := [] } σ := by
  simp only [truthOK, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hF⟩, hW⟩, hro⟩, hph⟩, hK⟩, hnd⟩, hpr⟩, hV⟩, hu1⟩, hu2⟩, hu3⟩, hn⟩,
    hm⟩ := h
  have hM := of_blt hM
  have hW := (incB_nodup W hW).1
  have hn := Nat.eq_of_beq_eq_true hn
  set i := idxV σ V with hi
  have hF : F.testBit i = true := by
    rw [Nat.eq_of_beq_eq_true hF, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (idxV_lt σ V)
  have hVp : ∀ v ∈ V, v ∉ s.path := fun v hv hp => by
    have a := List.all_eq_true.1 hV v hv
    have b := List.all_eq_true.1 hpr v hp
    rw [a] at b
    simp at b
  have hpos : ∀ x, U.has x = true → (U.rank x).beq 1 = false →
      U.root x < W.length ∧ W.getD (U.root x) 0 = x := fun x hx h1 => by
    have := List.all_eq_true.1 hK x (RenT.mem_keys x U hx)
    rw [h1, Bool.cond_false, Bool.and_eq_true] at this
    exact ⟨of_blt this.1, Nat.eq_of_beq_eq_true this.2⟩
  have hent : ∀ τ : ℕ → ZMod 2, (∀ y, y ∉ s.path → τ y = σ y) → ∀ v, U.has v = true →
      Entry U W i τ v := fun τ hτ v hv => by
    cases h1 : (U.rank v).beq 1 with
    | false => exact Or.inr ⟨h1, hpos v hv h1⟩
    | true =>
      have := List.all_eq_true.1 hK v (RenT.mem_keys v U hv)
      rw [h1, Bool.cond_true, Bool.and_eq_true] at this
      refine Or.inl ⟨h1, ?_⟩
      rw [Nat.eq_of_beq_eq_true this.2, hi, ← idxV_congr τ σ V fun w hw => hτ w (hVp w hw)]
      exact varM_bit τ v V (List.contains_iff_mem.1 this.1)
  have hcomp : ∀ τ : ℕ → ZMod 2, (∀ y, y ∉ s.path → τ y = σ y) → ∀ q : F2, inU U q = true →
      ev W i τ (compP U F q) = fz τ q := fun τ hτ q hq =>
    comp_ev U F i W τ hF q fun m hm v hv =>
      hent τ hτ v (List.all_eq_true.1 (List.all_eq_true.1 hq m hm) v hv)
  have hpath : ∀ x ∈ s.path, U.has x = true ∧ (U.rank x).beq 1 = false := fun x hx => by
    simpa using List.all_eq_true.1 hpr x hx
  have hmap : (s.path.map U.root).map (fun p => W.getD p 0) = s.path := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id s.path]
    exact List.map_congr_left fun x hx => (hpos x (hpath x hx).1 (hpath x hx).2).2
  have hnd' : (s.path.map U.root).Nodup := by
    have := hmap ▸ hnd
    exact List.Nodup.of_map _ this
  have hb' : ∀ p ∈ s.path.map U.root, p < W.length := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hpos x (hpath x hx).1 (hpath x hx).2).1
  have hL : val M c s σ = c * mv W i (compS U F s) σ := by
    unfold val mv
    rw [show (compS U F s).path = s.path.map U.root from rfl, hmap,
      ← bsum_mul_left (fun _ => c) _ _ (fun _ _ _ _ => rfl)]
    refine bsum_agree _ _ _ σ fun τ hτ => ?_
    have hiff : (∀ q ∈ s.cons ++ s.rows, fz τ q = 0) ↔
        ∀ q ∈ (compS U F s).cons ++ (compS U F s).rows, ev W i τ q = 0 := by
      simp only [compS, hro, List.append_nil, List.forall_mem_map]
      exact forall_congr' fun q => forall_congr' fun hq => by
        rw [hcomp τ hτ q (List.all_eq_true.1 hu2 q hq)]
    unfold summand mw
    simp only [hiff, mul_ite, mul_zero]
    rw [show (compS U F s).phase = compP U F (s.phase.map Prod.fst) from rfl, hcomp τ hτ _ hu1,
      ex_half_sg M hM τ s.phase fun t ht => Nat.eq_of_beq_eq_true (List.all_eq_true.1 hph t ht)]
  have hR : ∀ d : ℂ, val M d { path := [], phase := [], cons := C, rows := [] } σ =
      d * mv W i ⟨[], [], C.map (compP U F), []⟩ σ := fun d => by
    have hiff : (∀ q ∈ C, fz σ q = 0) ↔ ∀ q ∈ C.map (compP U F), ev W i σ q = 0 := by
      simp only [List.forall_mem_map]
      exact forall_congr' fun q => forall_congr' fun hq => by
        rw [hcomp σ (fun _ _ => rfl) q (List.all_eq_true.1 hu3 q hq)]
    simp only [val, mv, List.map_nil, bsum, summand, mw, List.append_nil, hiff, ev_nil, mul_ite,
      mul_zero]
    simp [pn, sg, ex_zero]
  split at hm
  · rename_i S T hS hT
    rw [hL, hR, mchain_sound F W hW i hF L _ S hnd' hb' hS σ,
      mchain_sound F W hW i hF L' _ T List.nodup_nil (fun _ hp => by cases hp) hT σ, hn,
      fin_sound F W i hF S T hm σ]
    ring
  · cases hm

end PSem
end ArchytasZX
