/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadScal

/-!
# The normal form of a scalar without names

`Form.form h` computes a scalar as a sum of terms `c √m ω^k`, `c` rational, `m` without square
factors, `ω = exp(π I / h)` and `k < h`. For `h = 2` the 24th roots of one are written with `√2`, `√3`
and `I`. `scal_form` closes the reading of a scalar by the forms of both sides,
`text_weights_form` that of weights.
-/

namespace ArchytasZX.Read.Form

/-! ## Sums of terms -/

/-- `(c, m, k)` stands for `c √m ω^k`. -/
abbrev Poly := List (ℚ × ℕ × ℕ)

/-- Whether two rational numbers have the same numerator and denominator. -/
def eqR (a b : ℚ) : Bool :=
  (match a.num, b.num with
    | .ofNat m, .ofNat n => Nat.beq m n
    | .negSucc m, .negSucc n => Nat.beq m n
    | _, _ => false) && Nat.beq a.den b.den

theorem eqR_iff (a b : ℚ) : eqR a b = true ↔ a = b := by
  unfold eqR
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    refine Rat.ext ?_ (Nat.eq_of_beq_eq_true h.2)
    have h1 := h.1
    split at h1
    · rename_i x y; rw [x, y, Nat.eq_of_beq_eq_true h1]
    · rename_i x y; rw [x, y, Nat.eq_of_beq_eq_true h1]
    · cases h1
  · rintro rfl
    rw [Bool.and_eq_true]
    refine ⟨?_, Nat.beq_refl _⟩
    cases a.num <;> exact Nat.beq_refl _

/-- Decides an equation of rational numbers by `eqR`. -/
local instance (priority := high) decR : DecidableEq ℚ := fun a b => decidable_of_iff _ (eqR_iff a b)

noncomputable def tval (w : ℂ) (t : ℚ × ℕ × ℕ) : ℂ := (t.1 : ℂ) * rt t.2.1 * w ^ t.2.2

noncomputable def val (w : ℂ) (p : Poly) : ℂ := (p.map (tval w)).sum

theorem val_nil (w : ℂ) : val w [] = 0 := rfl

theorem val_cons (w : ℂ) (t : ℚ × ℕ × ℕ) (p : Poly) : val w (t :: p) = tval w t + val w p := by
  simp [val]

def less (a b : ℕ × ℕ) : Bool := Nat.blt a.1 b.1 || Nat.beq a.1 b.1 && Nat.blt a.2 b.2

/-- `t` added to a sum whose terms are in order. -/
def ins (t : ℚ × ℕ × ℕ) : Poly → Poly
  | [] => if t.1 = 0 then [] else [t]
  | s :: r =>
    if s.2 = t.2 then (if s.1 + t.1 = 0 then r else (s.1 + t.1, t.2) :: r)
    else if less t.2 s.2 then (if t.1 = 0 then s :: r else t :: s :: r) else s :: ins t r

theorem tval_zero (w : ℂ) {t : ℚ × ℕ × ℕ} (h : t.1 = 0) : tval w t = 0 := by simp [tval, h]

theorem ins_val (w : ℂ) (t : ℚ × ℕ × ℕ) : ∀ p, val w (ins t p) = tval w t + val w p
  | [] => by
    unfold ins
    split
    · rename_i h; rw [tval_zero w h, zero_add]
    · rw [val_cons]
  | s :: r => by
    unfold ins
    split
    · rename_i h
      have e : tval w s + tval w t = ((s.1 + t.1 : ℚ) : ℂ) * rt t.2.1 * w ^ t.2.2 := by
        simp only [tval, h]; push_cast; ring
      split
      · rename_i h0
        rw [h0, Rat.cast_zero, zero_mul, zero_mul] at e
        rw [val_cons, ← add_assoc, add_comm (tval w t), e, zero_add]
      · rw [val_cons, val_cons, ← add_assoc, add_comm (tval w t), e]; rfl
    · split
      · split
        · rename_i h; rw [tval_zero w h, zero_add]
        · rw [val_cons]
      · rw [val_cons, ins_val w t r, val_cons]; ring

def add (p q : Poly) : Poly := p.foldr ins q

theorem add_val (w : ℂ) (p q : Poly) : val w (add p q) = val w p + val w q := by
  induction p with
  | nil => simp [add, val_nil]
  | cons t p ih =>
    show val w (ins t (add p q)) = _
    rw [ins_val, ih, val_cons, add_assoc]

def scale (c : ℚ) (p : Poly) : Poly := p.map fun t => (c * t.1, t.2)

theorem scale_val (w : ℂ) (c : ℚ) (p : Poly) : val w (scale c p) = c * val w p := by
  induction p with
  | nil => simp [scale, val_nil]
  | cons t p ih =>
    show val w ((c * t.1, t.2) :: scale c p) = _
    rw [val_cons, ih, val_cons, mul_add]
    simp only [tval]; push_cast; ring

/-- `c √m ω^k` with `k` below `h`. -/
def low (h : ℕ) (c : ℚ) (m k : ℕ) : ℚ × ℕ × ℕ :=
  if k % (2 * h) < h then (c, m, k % (2 * h)) else (-c, m, k % (2 * h) - h)

theorem low_val {h : ℕ} {w : ℂ} (hw : w ^ h = -1) (c : ℚ) (m k : ℕ) :
    tval w (low h c m k) = c * rt m * w ^ k := by
  have e : w ^ k = w ^ (k % (2 * h)) := by
    conv_lhs => rw [← Nat.div_add_mod k (2 * h), pow_add, pow_mul, mul_comm 2 h, pow_mul, hw]
    rw [mul_comm h 2]; norm_num
  unfold low
  split
  · rw [e, tval]
  · rename_i hk
    have : w ^ (k % (2 * h)) = - w ^ (k % (2 * h) - h) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hk), pow_add, hw]
      ring
    rw [e, this, tval]; push_cast; ring

/-- The product of two terms. -/
def times (h : ℕ) (a b : ℚ × ℕ × ℕ) : ℚ × ℕ × ℕ :=
  low h (a.1 * b.1 * (Nat.gcd a.2.1 b.2.1 : ℕ))
    (a.2.1 / Nat.gcd a.2.1 b.2.1 * (b.2.1 / Nat.gcd a.2.1 b.2.1)) (a.2.2 + b.2.2)

theorem times_val {h : ℕ} {w : ℂ} (hw : w ^ h = -1) (a b : ℚ × ℕ × ℕ) :
    tval w (times h a b) = tval w a * tval w b := by
  have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left a.2.1 b.2.1)
  have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_right a.2.1 b.2.1)
  have e : rt a.2.1 * rt b.2.1 = (Nat.gcd a.2.1 b.2.1 : ℕ) *
      rt (a.2.1 / Nat.gcd a.2.1 b.2.1 * (b.2.1 / Nat.gcd a.2.1 b.2.1)) := by
    rw [← rt_prod _ _ _ rfl]
    refine rt_split _ _ _ ?_
    calc a.2.1 * b.2.1 = Nat.gcd a.2.1 b.2.1 * (a.2.1 / Nat.gcd a.2.1 b.2.1) *
          (Nat.gcd a.2.1 b.2.1 * (b.2.1 / Nat.gcd a.2.1 b.2.1)) := by rw [ha, hb]
      _ = _ := by ring
  rw [times, low_val hw]
  simp only [tval]
  push_cast
  rw [pow_add]
  linear_combination -((a.1 : ℂ) * b.1 * w ^ a.2.2 * w ^ b.2.2) * e

def mul (h : ℕ) (p q : Poly) : Poly := p.foldr (fun a r => add (q.map (times h a)) r) []

theorem mul_val {h : ℕ} {w : ℂ} (hw : w ^ h = -1) (p q : Poly) :
    val w (mul h p q) = val w p * val w q := by
  induction p with
  | nil => simp [mul, val_nil]
  | cons a p ih =>
    show val w (add (q.map (times h a)) (mul h p q)) = _
    have e : val w (q.map (times h a)) = tval w a * val w q := by
      clear ih
      induction q with
      | nil => simp [val_nil]
      | cons b q ih => rw [List.map_cons, val_cons, ih, times_val hw, val_cons, mul_add]
    rw [add_val, ih, e, val_cons, add_mul]

def one : Poly := [(1, 1, 0)]

theorem one_val (w : ℂ) : val w one = 1 := by simp [one, val, tval, rt_one]

def npow (h : ℕ) (p : Poly) : ℕ → Poly
  | 0 => one
  | n + 1 => mul h (npow h p n) p

theorem npow_val {h : ℕ} {w : ℂ} (hw : w ^ h = -1) (p : Poly) :
    ∀ n, val w (npow h p n) = val w p ^ n
  | 0 => by rw [npow, one_val, pow_zero]
  | n + 1 => by rw [npow, mul_val hw, npow_val hw p n, pow_succ]

/-- The complex conjugate. -/
def conj (h : ℕ) (p : Poly) : Poly :=
  p.foldr (fun t r => ins (low h t.1 t.2.1 (2 * h - t.2.2 % (2 * h))) r) []

theorem conj_val {h : ℕ} {w : ℂ} (hh : 0 < h) (hw : w ^ h = -1) (hc : (starRingEnd ℂ) w = w⁻¹)
    (p : Poly) : val w (conj h p) = (starRingEnd ℂ) (val w p) := by
  induction p with
  | nil => simp [conj, val_nil]
  | cons t p ih =>
    show val w (ins _ (conj h p)) = _
    have h1 : w ^ (2 * h) = 1 := by rw [mul_comm, pow_mul, hw]; norm_num
    have h0 : w ≠ 0 := by rintro rfl; rw [zero_pow hh.ne'] at hw; norm_num at hw
    have e : w ^ (2 * h - t.2.2 % (2 * h)) = (w⁻¹) ^ t.2.2 := by
      have hl : t.2.2 % (2 * h) ≤ 2 * h := (Nat.mod_lt _ (by omega)).le
      have hm : w ^ t.2.2 = w ^ (t.2.2 % (2 * h)) := by
        conv_lhs => rw [← Nat.div_add_mod t.2.2 (2 * h), pow_add, pow_mul, h1, one_pow, one_mul]
      rw [inv_pow, hm]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel hl, h1]
    rw [ins_val, ih, low_val hw, e, val_cons, map_add]
    simp only [tval, map_mul, map_pow, hc, conjRt, map_ratCast]

/-- `p` with the sign of the terms changed that `f` names. -/
def flip (f : ℕ × ℕ → Bool) (p : Poly) : Poly := p.map fun t => if f t.2 then (-t.1, t.2) else t

/-- The changes of sign of `I`, for `h = 2`, and of the roots of small primes. -/
def signs (h : ℕ) : List (ℕ × ℕ → Bool) :=
  (fun t => Nat.beq h 2 && Nat.beq t.2 1) :: [2, 3, 5, 7, 11, 13].map fun q t => Nat.beq (t.1 % q) 0

/-- `q` made rational by the changes `fs`, `r` being what it was multiplied with. -/
def clear (h : ℕ) : List (ℕ × ℕ → Bool) → Poly → Poly → Option Poly
  | _, [(c, 1, 0)], r => some (scale c⁻¹ r)
  | f :: fs, q, r => if q.any fun t => f t.2 then clear h fs (mul h q (flip f q)) (mul h r (flip f q))
      else clear h fs q r
  | [], _, _ => none

/-- An inverse, tested. -/
def inv (h : ℕ) (p : Poly) : Option Poly :=
  (match p with
    | [(c, m, k)] => some [low h (c * m)⁻¹ m (2 * h - k)]
    | _ => clear h (signs h) p one).filter fun r => mul h p r == one

theorem inv_val {h : ℕ} {w : ℂ} (hw : w ^ h = -1) {p r : Poly} (H : inv h p = some r) :
    val w r = (val w p)⁻¹ := by
  have := (Option.filter_eq_some_iff.1 H).2
  have e := congrArg (val w) (eq_of_beq this)
  rw [mul_val hw, one_val] at e
  exact eq_inv_of_mul_eq_one_right e

/-! ## Phases -/

/-- `r + p π + i I + t π I`. -/
noncomputable def lval (x : ℚ × ℚ × ℚ × ℚ) : ℂ :=
  x.1 + x.2.1 * Real.pi + x.2.2.1 * Complex.I + x.2.2.2 * (Real.pi * Complex.I)

def qpow (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => qpow q n * q

theorem qpow_eq (q : ℚ) : ∀ n, qpow q n = q ^ n
  | 0 => (pow_zero q).symm
  | n + 1 => by rw [qpow, qpow_eq q n, pow_succ]

/-- The value of an exponent as `r + p π + i I + t π I`. -/
def lin : Ex → Option (ℚ × ℚ × ℚ × ℚ)
  | .num n => some (n, 0, 0, 0)
  | .var c => if c = 28777 then some (0, 1, 0, 0) else if c = 73 then some (0, 0, 1, 0) else none
  | .neg a => (lin a).map fun x => (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  | .add a b => (lin a).bind fun x => (lin b).map fun y =>
      (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  | .sub a b => (lin a).bind fun x => (lin b).map fun y =>
      (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)
  | .mul a b => (lin a).bind fun x => (lin b).bind fun y =>
      if x.2.1 = 0 ∧ x.2.2.2 = 0 ∨ y.2.1 = 0 ∧ y.2.2.2 = 0 then
        some (x.1 * y.1 - x.2.2.1 * y.2.2.1,
          x.1 * y.2.1 + x.2.1 * y.1 - x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
          x.1 * y.2.2.1 + x.2.2.1 * y.1,
          x.1 * y.2.2.2 + x.2.2.2 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1) else none
  | .div a b => (lin a).bind fun x => (lin b).bind fun y => if y.2 = (0, 0, 0) then
      some (x.1 / y.1, x.2.1 / y.1, x.2.2.1 / y.1, x.2.2.2 / y.1) else none
  | .pow a (.num n) => (lin a).bind fun x => if x.2 = (0, 0, 0) then
      some (qpow x.1 n, 0, 0, 0) else none
  | _ => none

theorem lin_val (ρ : ℕ → ℂ) : ∀ (e : Ex) {x}, lin e = some x → e.val ρ = lval x
  | .num n, x, h => by
    cases h; simp [lval, Ex.val_num]
  | .var c, x, h => by
    unfold lin at h
    split at h
    · rename_i hc; cases h; subst hc; rw [Ex.val_pi]; simp [lval]
    · split at h
      · rename_i hc; cases h; subst hc; rw [Ex.val_I]; simp [lval]
      · cases h
  | .neg a, x, h => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_neg, lin_val ρ a hy]; simp only [lval]; push_cast; ring
  | .add a b, x, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_add, lin_val ρ a hy, lin_val ρ b hz]; simp only [lval]; push_cast; ring
  | .sub a b, x, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_sub, lin_val ρ a hy, lin_val ρ b hz]; simp only [lval]; push_cast; ring
  | .mul a b, x, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hc
      cases h
      rw [Ex.val_mul, lin_val ρ a hy, lin_val ρ b hz]
      simp only [lval]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1, h2]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    · cases h
  | .div a b, x, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hc
      cases h
      rw [Ex.val_div, lin_val ρ a hy, lin_val ρ b hz]
      simp only [lval, hc]; push_cast; ring
    · cases h
  | .pow a (.num n), x, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hc
      cases h
      rw [Ex.val_pow, lin_val ρ a hy, Ex.val_num, Complex.cpow_natCast, qpow_eq]
      simp only [lval, hc]; push_cast; ring
    · cases h
  | .call _ _, _, h => by cases h
  | .pow _ (.var _), _, h => by cases h
  | .pow _ (.neg _), _, h => by cases h
  | .pow _ (.call _ _), _, h => by cases h
  | .pow _ (.add _ _), _, h => by cases h
  | .pow _ (.sub _ _), _, h => by cases h
  | .pow _ (.mul _ _), _, h => by cases h
  | .pow _ (.div _ _), _, h => by cases h
  | .pow _ (.pow _ _), _, h => by cases h

/-- `exp(π I t)`. -/
noncomputable def ph (t : ℚ) : ℂ := Complex.exp (t * (Real.pi * Complex.I))

theorem ph_add (a b : ℚ) : ph (a + b) = ph a * ph b := by
  rw [ph, ph, ph, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_neg (a : ℚ) : ph (-a) = (ph a)⁻¹ := by
  rw [ph, ph, ← Complex.exp_neg]; congr 1; push_cast; ring

theorem ph_nat (a : ℚ) (n : ℕ) : ph (n * a) = ph a ^ n := by
  rw [ph, ph, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ph_one : ph 1 = -1 := by rw [ph, Rat.cast_one, one_mul, Complex.exp_pi_mul_I]

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem ph_int (z : ℤ) : ph (2 * z) = 1 := by
  rw [ph, Complex.exp_eq_one_iff]; exact ⟨z, by push_cast; ring⟩

theorem ph_conj (t : ℚ) : (starRingEnd ℂ) (ph t) = (ph t)⁻¹ := by
  rw [ph, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ratCast]; ring

theorem ph_half : ph (1 / 2) = Complex.I := by
  rw [I_exp', ph]; congr 1; push_cast; ring
where
  I_exp' : Complex.I = Complex.exp (Real.pi / 2 * Complex.I) := Complex.exp_pi_div_two_mul_I.symm

/-- `t` less whole turns, above -1 and at most 1. -/
def main (t : ℚ) : ℚ := t + 2 * ((1 - t) / 2).floor

theorem ph_main (t : ℚ) : ph (main t) = ph t := by rw [main, ph_add, ph_int, mul_one]

/-- `ph t` to the power `x`. -/
theorem ph_cpow {t : ℚ} (h : -1 < main t ∧ main t ≤ 1) (x : ℚ) :
    ph t ^ (x : ℂ) = ph (main t * x) := by
  rw [← ph_main, ph, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, ph]
  · congr 1; push_cast; ring
  all_goals
    have e : ((main t : ℚ) * ((Real.pi : ℂ) * Complex.I)).im = (main t : ℝ) * Real.pi := by
      rw [← mul_assoc, Complex.mul_I_im, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [e]
  · have : (-1 : ℝ) < (main t : ℚ) := by exact_mod_cast h.1
    nlinarith [Real.pi_pos]
  · have : ((main t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h.2
    nlinarith [Real.pi_pos]

/-- The 24th root of one by its value. -/
def root24 : Poly := [(1 / 4, 2, 0), (-1 / 4, 2, 1), (1 / 4, 6, 0), (1 / 4, 6, 1)]

theorem root24_val : val Complex.I root24 = ph (1 / 12) := by
  have e : ph (1 / 12) = om 24 := by rw [ph, om]; congr 1; push_cast; ring
  rw [e, om_24_1]
  simp only [root24, val, tval, List.map, List.sum_cons, List.sum_nil, rt_products.1]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `exp(π I t)` as a power of `ω`, for `h = 2` also by the value of a 24th root. -/
def phase (h : ℕ) (t : ℚ) : Option Poly :=
  if (t * h).den = 1 then some [low h 1 1 ((t * h).num % (2 * h : ℕ)).toNat]
  else if h = 2 ∧ (t * 12).den = 1 then some (npow 2 root24 ((t * 12).num % 24).toNat)
  else none

theorem ph_step {t s : ℚ} {n : ℕ} (hn : 0 < n) (hs : s * n = 2) (h : (t / s).den = 1) :
    ph t = ph s ^ ((t / s).num % (n : ℤ)).toNat := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : ((t / s).num : ℚ) = t / s := (Rat.den_eq_one_iff _).1 h
  set k := (t / s).num
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hk : (((k % (n : ℤ)).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hd : (k : ℚ) = n * (k / (n : ℤ) : ℤ) + (((k % (n : ℤ)).toNat : ℕ) : ℚ) := by
    have := Int.mul_ediv_add_emod k n
    rw [← hk] at this
    exact_mod_cast this.symm
  have ht : t = 2 * ((k / (n : ℤ) : ℤ) : ℚ) + (((k % (n : ℤ)).toNat : ℕ) : ℚ) * s := by
    have : t = k * s := by rw [h1, div_mul_cancel₀ _ hs0]
    rw [this, hd]
    linear_combination ((k / (n : ℤ) : ℤ) : ℚ) * hs
  conv_lhs => rw [ht]
  rw [ph_add, ph_int, one_mul, ph_nat]

theorem phase_val {h : ℕ} (hh : 0 < h) {t : ℚ} {p : Poly} (H : phase h t = some p) :
    val (ph (1 / h)) p = ph t := by
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
  unfold phase at H
  split at H
  · rename_i hd
    cases H
    have e : t * h = t / (1 / h) := by field_simp
    rw [val_cons, val_nil, low_val hw, rt_one, add_zero, e, Rat.cast_one, one_mul, one_mul]
    rw [e] at hd
    exact (ph_step (by omega) (by push_cast; field_simp) hd).symm
  · split at H
    · rename_i hd
      obtain ⟨rfl, hd⟩ := hd
      cases H
      have hI : ph (1 / (2 : ℕ)) = Complex.I := by rw [← ph_half]; norm_num
      have e : t * 12 = t / (1 / 12) := by field_simp
      rw [hI] at hw ⊢
      rw [npow_val hw, root24_val, e]
      rw [e] at hd
      exact (ph_step (n := 24) (by norm_num) (by norm_num) hd).symm
    · cases H

/-! ## Roots -/

/-- The largest `g`, of the numbers from `p` on, with `g²` dividing `n`. -/
def square : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, g => g
  | f + 1, p, n, g => if n < p * p then g else
      if n % (p * p) = 0 then square f p (n / (p * p)) (g * p) else square f (p + 1) n g

/-- The square root of a positive rational number. -/
def root (c : ℚ) : Option Poly :=
  let n := c.num.toNat * c.den
  let g := square 1000 2 n 1
  if 0 < c ∧ g ^ 2 * (n / g ^ 2) = n then some [((g : ℚ) / c.den, n / g ^ 2, 0)] else none

theorem root_val {c : ℚ} {p : Poly} (w : ℂ) (H : root c = some p) :
    val w p = (c : ℂ) ^ ((1 / 2 : ℚ) : ℂ) := by
  unfold root at H
  simp only at H
  split at H
  · rename_i h
    cases H
    set n := c.num.toNat * c.den with hn
    set g := square 1000 2 n 1
    have hd : (c.den : ℂ) ≠ 0 := by exact_mod_cast c.den_nz
    have hc : c = (n : ℚ) / c.den ^ 2 := by
      have h1 : ((c.num.toNat : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg (Rat.num_pos.2 h.1).le
      have h2 : ((c.num.toNat : ℕ) : ℚ) = c.num := by exact_mod_cast h1
      have h3 : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
      rw [hn]; push_cast; rw [h2]
      field_simp
      rw [Rat.mul_den_eq_num]
    have e : ((c : ℚ) : ℂ) ^ ((1 / 2 : ℚ) : ℂ) = rt n / c.den := by
      have hr : (rt n / (c.den : ℂ)) = ((Real.sqrt c : ℝ) : ℂ) := by
        have hq : (c : ℝ) = (n : ℝ) / (c.den : ℝ) ^ 2 := by
          have := congrArg (fun q : ℚ => (q : ℝ)) hc
          simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using this
        rw [hq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), rt, Complex.ofReal_div,
          Complex.ofReal_natCast]
      rw [hr, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by exact_mod_cast h.1.le)]
      push_cast; rfl
    rw [e, rt_split n g (n / g ^ 2) h.2.symm, val_cons, val_nil, tval]
    push_cast; ring
  · cases H

/-! ## Scalars -/

/-- The half turns of a product of phases. -/
def turn : Ex → Option ℚ
  | .num n => if n = 1 then some 0 else none
  | .var c => if c = 73 then some (1 / 2) else none
  | .neg a => (turn a).map (· + 1)
  | .call f a => if f = 6649968 then (lin a).bind fun x =>
      if (x.1, x.2.1, x.2.2.1) = (0, 0, 0) then some x.2.2.2 else none else none
  | .mul a b => (turn a).bind fun x => (turn b).map (x + ·)
  | .div a b => (turn a).bind fun x => (turn b).map (x - ·)
  | .pow a (.num n) => (turn a).map (n * ·)
  | _ => none

theorem turn_val (ρ : ℕ → ℂ) : ∀ (e : Ex) {t}, turn e = some t → e.val ρ = ph t
  | .num n, t, h => by
    unfold turn at h
    split at h
    · rename_i hn; cases h; subst hn; rw [Ex.val_num, ph_zero, Nat.cast_one]
    · cases h
  | .var c, t, h => by
    unfold turn at h
    split at h
    · rename_i hn; cases h; subst hn; rw [Ex.val_I, ph_half]
    · cases h
  | .neg a, t, h => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_neg, turn_val ρ a hy, ph_add, ph_one]; ring
  | .call f a, t, h => by
    unfold turn at h
    split at h
    · rename_i hf
      subst hf
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i h0
        cases h
        simp only [Prod.mk.injEq] at h0
        rw [Ex.val_exp, lin_val ρ a hy, ph, lval, h0.1, h0.2.1, h0.2.2]
        congr 1; push_cast; ring
      · cases h
    · cases h
  | .mul a b, t, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_mul, turn_val ρ a hy, turn_val ρ b hz, ph_add]
  | .div a b, t, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_div, turn_val ρ a hy, turn_val ρ b hz, sub_eq_add_neg, ph_add, ph_neg, div_eq_mul_inv]
  | .add _ _, _, h => by cases h
  | .sub _ _, _, h => by cases h
  | .pow a (.num n), t, h => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Ex.val_pow, turn_val ρ a hy, Ex.val_num, Complex.cpow_natCast, ph_nat]
  | .pow _ (.var _), _, h => by cases h
  | .pow _ (.neg _), _, h => by cases h
  | .pow _ (.call _ _), _, h => by cases h
  | .pow _ (.add _ _), _, h => by cases h
  | .pow _ (.sub _ _), _, h => by cases h
  | .pow _ (.mul _ _), _, h => by cases h
  | .pow _ (.div _ _), _, h => by cases h
  | .pow _ (.pow _ _), _, h => by cases h

/-- `a ^ (1 / d)`, `p` being the form of `a`. -/
def part (h : ℕ) (a : Ex) (p : Option Poly) (d : ℕ) : Option Poly :=
  match turn a with
  | some t => if -1 < main t ∧ main t ≤ 1 then phase h (main t * (1 / d : ℚ)) else none
  | none => if d = 2 then match p with
      | some [(c, 1, 0)] => root c
      | _ => none else none

theorem part_val {h : ℕ} (hh : 0 < h) (ρ : ℕ → ℂ) {a : Ex} {p : Option Poly} {d : ℕ} {q : Poly}
    (hp : ∀ x, p = some x → a.val ρ = val (ph (1 / h)) x) (H : part h a p d = some q) :
    val (ph (1 / h)) q = a.val ρ ^ ((1 / d : ℚ) : ℂ) := by
  unfold part at H
  split at H
  · rename_i t ht
    split at H
    · rename_i hm; rw [phase_val hh H, turn_val ρ a ht, ph_cpow hm]
    · cases H
  · split at H
    · rename_i hd
      subst hd
      split at H
      · rename_i c
        rw [root_val _ H, hp _ rfl, val_cons, val_nil, tval]
        simp [rt_one]
      · cases H
    · cases H

/-- The form of a scalar. -/
def form (h : ℕ) : Ex → Option Poly
  | .num n => some (ins (n, 1, 0) [])
  | .var c => if c = 73 then phase h (1 / 2) else none
  | .neg a => (form h a).map (scale (-1))
  | .call f a => if f = 6649968 then (turn (.call f a)).bind (phase h) else
      if f = 1936814708 then part h a (form h a) 2 else none
  | .add a b => (form h a).bind fun x => (form h b).map (add x)
  | .sub a b => (form h a).bind fun x => (form h b).map fun y => add x (scale (-1) y)
  | .mul a b => (form h a).bind fun x => (form h b).map (mul h x)
  | .div a b => (form h a).bind fun x => (form h b).bind fun y => (inv h y).map (mul h x)
  | .pow a b => match turn (.pow a b) with
    | some t => phase h t
    | none => (lin b).bind fun x => if x.2 = (0, 0, 0) then
      ((if x.1.den = 1 then form h a else part h a (form h a) x.1.den).map
        (npow h · x.1.num.natAbs)).bind fun p => if x.1 < 0 then inv h p else some p
      else none

theorem form_val {h : ℕ} (hh : 0 < h) (ρ : ℕ → ℂ) :
    ∀ (e : Ex) {p}, form h e = some p → e.val ρ = val (ph (1 / h)) p := by
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
  intro e
  induction e with
  | num n => intro p H; cases H; rw [ins_val, val_nil, tval]; simp [rt_one, Ex.val_num]
  | var c =>
    intro p H
    unfold form at H
    split at H
    · rename_i hc; subst hc; rw [phase_val hh H, Ex.val_I, ph_half]
    · cases H
  | neg a ih =>
    intro p H
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 H
    rw [Ex.val_neg, ih hy, scale_val]; push_cast; ring
  | call f a ih =>
    intro p H
    unfold form at H
    split at H
    · obtain ⟨t, ht, H⟩ := Option.bind_eq_some_iff.1 H
      rw [phase_val hh H, turn_val ρ _ ht]
    · split at H
      · rename_i hf
        subst hf
        rw [part_val hh ρ (fun x hx => ih hx) H, Ex.val_sqrt, ]
        norm_num
      · cases H
  | add a b iha ihb =>
    intro p H
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 H
    rw [Ex.val_add, iha hy, ihb hz, add_val]
  | sub a b iha ihb =>
    intro p H
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 H
    rw [Ex.val_sub, iha hy, ihb hz, add_val, scale_val]; push_cast; ring
  | mul a b iha ihb =>
    intro p H
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 H
    rw [Ex.val_mul, iha hy, ihb hz, mul_val hw]
  | div a b iha ihb =>
    intro p H
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 H
    rw [Ex.val_div, iha hy, ihb hz, mul_val hw, inv_val hw hu, div_eq_mul_inv]
  | pow a b iha _ =>
    intro p H
    unfold form at H
    split at H
    · rename_i t ht; rw [phase_val hh H, turn_val ρ _ ht]
    obtain ⟨x, hx, H⟩ := Option.bind_eq_some_iff.1 H
    split at H
    · rename_i h2
      obtain ⟨q, hq, H⟩ := Option.bind_eq_some_iff.1 H
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hq
      have hb : b.val ρ = (x.1 : ℂ) := by rw [lin_val ρ b hx]; simp [lval, h2]
      have hr' : val (ph (1 / h)) r = a.val ρ ^ ((1 / x.1.den : ℚ) : ℂ) := by
        split at hr
        · rename_i hd; rw [← iha hr, hd]; simp
        · exact part_val hh ρ (fun x hx => iha hx) hr
      have hn : val (ph (1 / h)) (npow h r x.1.num.natAbs) =
          a.val ρ ^ ((x.1.num.natAbs : ℂ) * ((1 / x.1.den : ℚ) : ℂ)) := by
        rw [npow_val hw, hr', Complex.cpow_nat_mul]
      have hd : ((x.1 : ℚ) : ℂ) = (x.1.num : ℂ) / (x.1.den : ℂ) := Rat.cast_def _
      rw [Ex.val_pow, hb]
      split at H
      · rename_i hneg
        have e : (x.1.num.natAbs : ℤ) = -x.1.num :=
          Int.ofNat_natAbs_of_nonpos (Rat.num_neg.2 hneg).le
        have e' : ((x.1.num.natAbs : ℕ) : ℂ) = -(x.1.num : ℂ) := by
          rw [← Int.cast_natCast, e, Int.cast_neg]
        rw [inv_val hw H, hn, ← Complex.cpow_neg, e', hd]; congr 1; push_cast; ring
      · rename_i hpos
        cases H
        have e : (x.1.num.natAbs : ℤ) = x.1.num :=
          Int.natAbs_of_nonneg (Rat.num_nonneg.2 (not_lt.1 hpos))
        have e' : ((x.1.num.natAbs : ℕ) : ℂ) = (x.1.num : ℂ) := by
          rw [← Int.cast_natCast, e]
        rw [hn, e', hd]; congr 1; push_cast; ring
    · cases H

/-- The form of the product of a text's repeated scalars. -/
def copies (h : ℕ) : List (Ex × ℕ) → Option Poly
  | [] => some one
  | a :: m => (form h a.1).bind fun x => (copies h m).map (mul h (npow h x a.2))

/-- The form of the product of a text's scalars. -/
def total (h : ℕ) (m : List (Ex × ℕ)) : List Ex → Option Poly
  | [] => copies h m
  | a :: l => (form h a).bind fun x => (total h m l).map (mul h x)

theorem copies_val {h : ℕ} (hh : 0 < h) : ∀ (m : List (Ex × ℕ)) {p}, copies h m = some p →
    totL [] m = val (ph (1 / h)) p
  | [], p, H => by cases H; simp [totL, one_val]
  | a :: m, p, H => by
    have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 H
    have := copies_val hh m hz
    simp only [totL, List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons] at this ⊢
    rw [this, form_val hh _ _ hy, mul_val hw, npow_val hw]

theorem total_val {h : ℕ} (hh : 0 < h) (m : List (Ex × ℕ)) : ∀ (l : List Ex) {p},
    total h m l = some p → totL l m = val (ph (1 / h)) p
  | [], p, H => copies_val hh m H
  | a :: l, p, H => by
    have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
    obtain ⟨y, hy, H⟩ := Option.bind_eq_some_iff.1 H
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 H
    have := total_val hh m l hz
    simp only [totL, List.map_cons, List.prod_cons] at this ⊢
    rw [mul_assoc, this, form_val hh _ _ hy, mul_val hw]

/-- Whether both sides have one form, the left one times its conjugate for `c`. -/
def same (h : ℕ) (c : Bool) (l : List Ex) (m : List (Ex × ℕ)) (e : Ex) : Bool :=
  Nat.blt 0 h && match total h m l, form h e with
    | some p, some q => (if c then mul h p (conj h p) else p) == q
    | _, _ => false

theorem same_eq {h : ℕ} {l : List Ex} {m : List (Ex × ℕ)} {e : Ex} {z : ℂ}
    (hz : z = e.val fun _ => 0) (H : same h false l m e = true) : totL l m = z := by
  unfold same at H
  rw [Bool.and_eq_true] at H
  have hh := Eq.mp Nat.blt_eq H.1
  have H := H.2
  split at H
  · rename_i p q hp hq
    rw [hz, form_val hh _ _ hq, total_val hh _ _ hp, ← eq_of_beq H]; rfl
  · cases H

theorem same_eq_conj {h : ℕ} {l : List Ex} {m : List (Ex × ℕ)} {e : Ex} {z : ℂ}
    (hz : z = e.val fun _ => 0) (H : same h true l m e = true) :
    totL l m * (starRingEnd ℂ) (totL l m) = z := by
  unfold same at H
  rw [Bool.and_eq_true] at H
  have hh := Eq.mp Nat.blt_eq H.1
  have H := H.2
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
  split at H
  · rename_i p q hp hq
    have H := eq_of_beq H
    rw [if_pos rfl] at H
    rw [hz, form_val hh _ _ hq, total_val hh _ _ hp, ← H, mul_val hw, conj_val hh hw (ph_conj _)]
  · cases H

/-! ## The scalar of a proof as an expression -/

section
variable {z y : ℂ} {a b : Ex}

local notation "val0 " e:max => Ex.val (fun _ => 0) e

theorem of_num (n : ℕ) : (n : ℂ) = val0 (.num n) := rfl
theorem of_lit (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℂ) = val0 (.num (OfNat.ofNat n)) :=
  (Nat.cast_ofNat).symm
theorem of_one : (1 : ℂ) = val0 (.num 1) := Nat.cast_one.symm
theorem of_zero : (0 : ℂ) = val0 (.num 0) := Nat.cast_zero.symm
theorem of_pi : ((Real.pi : ℝ) : ℂ) = val0 (.var 28777) := (Ex.val_pi _).symm
theorem of_I : Complex.I = val0 (.var 73) := (Ex.val_I _).symm
theorem of_neg (h : z = val0 a) : -z = val0 (.neg a) := by rw [h, Ex.val_neg]
theorem of_add (h : z = val0 a) (g : y = val0 b) : z + y = val0 (.add a b) := by rw [h, g, Ex.val_add]
theorem of_sub (h : z = val0 a) (g : y = val0 b) : z - y = val0 (.sub a b) := by rw [h, g, Ex.val_sub]
theorem of_mul (h : z = val0 a) (g : y = val0 b) : z * y = val0 (.mul a b) := by rw [h, g, Ex.val_mul]
theorem of_div (h : z = val0 a) (g : y = val0 b) : z / y = val0 (.div a b) := by rw [h, g, Ex.val_div]
theorem of_inv (h : z = val0 a) : z⁻¹ = val0 (.div (.num 1) a) := by
  rw [h, Ex.val_div, Ex.val_num, Nat.cast_one, one_div]
theorem of_npow (h : z = val0 a) (n : ℕ) : z ^ n = val0 (.pow a (.num n)) := by
  rw [h, Ex.val_pow, Ex.val_num, Complex.cpow_natCast]
theorem of_cpow (h : z = val0 a) (g : y = val0 b) : z ^ y = val0 (.pow a b) := by rw [h, g, Ex.val_pow]
theorem of_exp (h : z = val0 a) : Complex.exp z = val0 (.call 6649968 a) := by rw [h, Ex.val_exp]
theorem of_rt (n : ℕ) : rt n = val0 (.call 1936814708 (.num n)) := by
  rw [Ex.val_sqrt, Ex.val_num, half_one]
theorem of_om (n : ℕ) :
    om n = val0 (.call 6649968 (.div (.mul (.mul (.num 2) (.var 28777)) (.var 73)) (.num n))) := by
  rw [Ex.val_exp, Ex.val_div, Ex.val_mul, Ex.val_mul, Ex.val_num, Ex.val_num, Ex.val_pi, Ex.val_I, om]
  rfl
theorem of_ex (a n : ℕ) : ex ((a : ℝ) / (n : ℝ)) =
    val0 (.call 6649968 (.mul (.mul (.mul (.num 2) (.var 28777)) (.var 73)) (.div (.num a) (.num n)))) := by
  rw [Ex.val_exp, Ex.val_mul, Ex.val_mul, Ex.val_mul, Ex.val_div, Ex.val_num, Ex.val_num, Ex.val_num,
    Ex.val_pi, Ex.val_I, ex]
  push_cast
  rfl
end

/-- Finds the expression that a scalar of a proof is the value of. -/
macro "ex_of" : tactic => `(tactic|
  repeat' with_reducible first
    | exact of_one
    | exact of_zero
    | exact of_lit _
    | exact of_num _
    | exact of_pi
    | exact of_I
    | exact of_rt _
    | exact of_om _
    | exact of_ex _ _
    | apply of_neg
    | apply of_add
    | apply of_sub
    | apply of_mul
    | apply of_div
    | apply of_inv
    | apply of_npow
    | apply of_cpow
    | apply of_exp)

/-- Closes the reading of a scalar by the forms of both sides over `exp(π I / h)`. -/
macro "scal_form " h:num : tactic => `(tactic| (
  rw [one_mul]
  first
    | apply same_eq (h := $h)
    | apply same_eq_conj (h := $h)
  on_goal 1 => ex_of
  decide +kernel))

/-! ## Weights -/

/-- `e` with `k` for the name `c`, `0` for another. -/
def lev (c k : ℕ) : Ex → Ex
  | .num n => .num n
  | .var x => if x = 28777 ∨ x = 73 then .var x else if x = c then .num k else .num 0
  | .neg a => .neg (lev c k a)
  | .call f a => .call f (lev c k a)
  | .add a b => .add (lev c k a) (lev c k b)
  | .sub a b => .sub (lev c k a) (lev c k b)
  | .mul a b => .mul (lev c k a) (lev c k b)
  | .div a b => .div (lev c k a) (lev c k b)
  | .pow a b => .pow (lev c k a) (lev c k b)

theorem lev_val (c k : ℕ) : ∀ e : Ex,
    (lev c k e).val (fun _ => 0) = e.val fun x => if x = c then (k : ℂ) else 0
  | .num n => rfl
  | .var x => by
    unfold lev
    split
    · rename_i h
      rcases h with rfl | rfl
      · rw [Ex.val_pi, Ex.val_pi]
      · rw [Ex.val_I, Ex.val_I]
    · rename_i h
      have h1 : ¬ x = code ['p', 'i'] := fun e => h (Or.inl e)
      have h2 : ¬ x = code ['I'] := fun e => h (Or.inr e)
      have e : (Ex.var x).val (fun x => if x = c then (k : ℂ) else 0) = if x = c then (k : ℂ) else 0 := by
        rw [Ex.val, if_neg h1, if_neg h2]
      rw [e]
      split
      · rfl
      · rw [Ex.val_num, Nat.cast_zero]
  | .neg a => by rw [lev, Ex.val_neg, Ex.val_neg, lev_val c k a]
  | .call f a => by unfold lev Ex.val; rw [lev_val c k a]
  | .add a b => by rw [lev, Ex.val_add, Ex.val_add, lev_val c k a, lev_val c k b]
  | .sub a b => by rw [lev, Ex.val_sub, Ex.val_sub, lev_val c k a, lev_val c k b]
  | .mul a b => by rw [lev, Ex.val_mul, Ex.val_mul, lev_val c k a, lev_val c k b]
  | .div a b => by rw [lev, Ex.val_div, Ex.val_div, lev_val c k a, lev_val c k b]
  | .pow a b => by rw [lev, Ex.val_pow, Ex.val_pow, lev_val c k a, lev_val c k b]

/-- The form of the weight at level `k`. -/
def weight (h : ℕ) (es : List (Tok × Ex)) (k : ℕ) : Option Poly :=
  if k = 0 then some one else match es.find? (isAt k) with
    | some (.w c _ _, e) => form h (lev c k e)
    | _ => some one

theorem weight_val {h : ℕ} (hh : 0 < h) {es : List (Tok × Ex)} {k : ℕ} {p : Poly}
    (H : weight h es k = some p) : weightAt es k = val (ph (1 / h)) p := by
  unfold weight at H
  unfold weightAt at_
  split at H
  · rename_i hk; cases H; rw [if_pos hk, one_val]
  · rename_i hk
    rw [if_neg hk]
    split at H
    · rename_i hf; rw [hf]; exact (lev_val _ _ _).symm.trans (form_val hh _ _ H)
    · rename_i hf
      cases H
      rw [one_val]
      split
      · rename_i hg; exact absurd hg (hf _ _ _ _)
      · rfl

/-- Whether the weight at level `k`, conjugated for `v` other than 0, has the form of `e`. -/
def sameW (h v : ℕ) (es : List (Tok × Ex)) (k : ℕ) (e : Ex) : Bool :=
  Nat.blt 0 h && match weight h es k, form h e with
    | some p, some q => (if v = 0 then p else conj h p) == q
    | _, _ => false

theorem weight_eq {h v : ℕ} {es : List (Tok × Ex)} {k : ℕ} {e : Ex} {z : ℂ}
    (hz : z = e.val fun _ => 0) (H : sameW h v es k e = true) :
    (if v = 0 then weightAt es k else (starRingEnd ℂ) (weightAt es k)) = z := by
  unfold sameW at H
  rw [Bool.and_eq_true] at H
  have hh := Eq.mp Nat.blt_eq H.1
  have H := H.2
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hw : ph (1 / h) ^ h = -1 := by rw [← ph_nat, mul_one_div_cancel h0, ph_one]
  split at H
  · rename_i p q hp hq
    have H := eq_of_beq H
    rw [hz, form_val hh _ _ hq, weight_val hh hp, ← H]
    split
    · rfl
    · rw [conj_val hh hw (ph_conj _)]
  · cases H

/-- Proves a weight class level by level with `ls`. -/
macro "weight_form " h:num " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro k hk
  norm_num [$ls,*] at hk
  interval_cases k <;>
  · conv_rhs => simp only [$ls,*, Nat.reduceEqDiff, reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    apply weight_eq (h := $h)
    on_goal 1 => ex_of
    decide +kernel))

/-- Proves the phase classes as `text_phases` and the weight classes by their forms with `ls`. -/
macro "text_weights_form " h:num q:term:max " [" ps:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => rfl, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_list _ _ rfl (fun _ => rfl) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_of $q rfl (fun k => ?_) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨show PhC.OK _ (true, _) by weight_form $h [$ls,*], ?_⟩)
  all_goals text_phases $q [$ps,*]))

end ArchytasZX.Read.Form
