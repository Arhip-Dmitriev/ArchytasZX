/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BoundedWidth
import Mathlib.Analysis.Fourier.ZMod

/-!
# Operators on one wire of any dimension

Nodes with one output and one input of dimension `d` are combinations (`Op`) of `F^k` and of
`F^f |a⟩⟨b| F^-g` for labels `a`, `b` (`It`, `ri`), matrices over `ZMod d`. Products need
`F^4 = 1`, `F^2 |a⟩ = |-a⟩`, `⟨a|b⟩ = [a = b]` when no two labels agree mod `d`, and
`⟨a|F|b⟩ = w^(ab) s`, `w = e^(2πi/d)` and `s = 1/√d` two variables of the coefficients (`ri_mul`).
`check_sound`: the sides `c0 P^n c1 Q^n c2` of two wires are equal at every `n` when they are at the
first `r` ones and their middles `P^r c1 Q^r` are one combination of those before (`all_powers`).
`large_holds`, `small_holds`: the nodes as operators above the labels, and at one `d` as all
entries.
-/

namespace ArchytasZX

open Finset FamDiagram Diagram

namespace OW

open BW

/-! ## Matrices over `ZMod d` -/

section mat

variable {d : ℕ} [NeZero d]

/-- Matrices of one wire of dimension `d`. -/
abbrev Mt (d : ℕ) := Matrix (ZMod d) (ZMod d) ℂ

/-- `1/√d`. -/
noncomputable def sq (d : ℕ) : ℂ := (Real.sqrt d : ℂ)⁻¹

/-- The Fourier matrix. -/
noncomputable def Fm (d : ℕ) [NeZero d] : Mt d := fun x y => sq d * ZMod.stdAddChar (x * y)

/-- The matrix of `x ↦ -x`. -/
def Nm (d : ℕ) : Mt d := fun x y => if x = -y then 1 else 0

theorem sq_ne : sq d ≠ 0 := by
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  simp [sq, Real.sqrt_ne_zero'.2 this]

theorem sq_sq : sq d * sq d * d = 1 := by
  have h : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h2 : ((Real.sqrt d : ℝ) : ℂ) * (Real.sqrt d : ℝ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.le]; simp
  have h3 : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [sq, ← mul_inv, h2, inv_mul_cancel₀ h3]

theorem Fm_sq : Fm d * Fm d = Nm d := by
  ext x y
  have h : ∀ z : ZMod d, Fm d x z * Fm d z y =
      sq d * sq d * ZMod.stdAddChar (z * (x + y)) := by
    intro z
    rw [Fm, Fm, show z * (x + y) = x * z + z * y by ring, AddChar.map_add_eq_mul]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun z _ => h z, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), Nm]
  by_cases hx : x + y = 0
  · rw [ite_eq_left hx, ite_eq_left (eq_neg_of_add_eq_zero_left hx), ZMod.card, sq_sq]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx (by rw [h]; ring), Nat.cast_zero, mul_zero]

theorem Nm_mul (A : Mt d) (x y : ZMod d) : (Nm d * A) x y = A (-x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-x)]
  · simp [Nm]
  · intro b _ hb
    rw [Nm, ite_eq_right fun h => hb (by rw [h, neg_neg]), zero_mul]
  · simp

theorem mul_Nm (A : Mt d) (x y : ZMod d) : (A * Nm d) x y = A x (-y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-y)]
  · simp [Nm]
  · intro b _ hb
    rw [Nm, ite_eq_right hb, mul_zero]
  · simp

theorem Fm_four : Fm d ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, Fm_sq]
  ext x y
  simp [Nm_mul, Nm, Matrix.one_apply]

theorem Fm_mod (k : ℕ) : Fm d ^ (k % 4) = Fm d ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Fm_four, one_pow, one_mul]

theorem Fm_three (x y : ZMod d) : (Fm d ^ 3) x y = sq d * ZMod.stdAddChar (-(x * y)) := by
  rw [pow_succ', pow_two, Fm_sq, mul_Nm, Fm, mul_neg]

/-- `|a⟩⟨b|`. -/
abbrev E1 (a b : ZMod d) : Mt d := Matrix.single a b 1

theorem Nm_E1 (a b : ZMod d) : Nm d * E1 a b = E1 (-a) b := by
  ext x y
  rw [Nm_mul]
  simp only [E1, Matrix.single, Matrix.of_apply, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero]

theorem E1_Nm (a b : ZMod d) : E1 a b * Nm d = E1 a (-b) := by
  ext x y
  rw [mul_Nm]
  simp only [E1, Matrix.single, Matrix.of_apply, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]

/-- The label of `F^m |a⟩`, `|a⟩` or `F|a⟩` times it. -/
def turn (m : ℕ) (a : ℤ) : ℤ := if m / 2 % 2 = 1 then -a else a

theorem Fm_E1 (m : ℕ) (a : ℤ) (b : ZMod d) :
    Fm d ^ m * E1 (a : ZMod d) b = Fm d ^ (m % 2) * E1 ((turn m a : ℤ) : ZMod d) b := by
  have h4 : m % 4 = m % 2 + 2 * (m / 2 % 2) := by omega
  rw [← Fm_mod m, h4, pow_add, pow_mul, pow_two, Fm_sq, turn]
  rcases Nat.mod_two_eq_zero_or_one (m / 2) with h | h
  · simp [h]
  · rw [h, pow_one, ite_eq_left rfl, mul_assoc, Nm_E1, Int.cast_neg]

theorem E1_Fm (m : ℕ) (a : ZMod d) (b : ℤ) :
    E1 a (b : ZMod d) * Fm d ^ (3 * m) =
      E1 a ((turn m b : ℤ) : ZMod d) * Fm d ^ (3 * (m % 2)) := by
  have h4 : 3 * m % 4 = (2 * (m / 2 % 2) + 3 * (m % 2)) % 4 := by omega
  rw [← Fm_mod (3 * m), h4, Fm_mod, pow_add, pow_mul, pow_two, Fm_sq, turn]
  rcases Nat.mod_two_eq_zero_or_one (m / 2) with h | h
  · simp [h]
  · rw [h, pow_one, ite_eq_left rfl, ← mul_assoc, E1_Nm, Int.cast_neg]

/-! ## Operators -/

/-- `F^k`, or `F^f |a⟩⟨b| F^-g`. -/
inductive It
  | f (k : ℕ)
  | r (a : ℤ) (f : ℕ) (b : ℤ) (g : ℕ)
  deriving DecidableEq, Repr

/-- The matrix of a basis element. -/
noncomputable def ri (d : ℕ) [NeZero d] : It → Mt d
  | .f k => Fm d ^ k
  | .r a f b g => Fm d ^ f * E1 (a : ZMod d) (b : ZMod d) * Fm d ^ (3 * g)

/-- The product of two basis elements: a coefficient in `w`, `s` and the parameters, `[]` for
zero, and an element. -/
def imul : It → It → El × It
  | .f j, .f k => (cst 1, .f ((j + k) % 4))
  | .f j, .r a f b g => (cst 1, .r (turn (j + f) a) ((j + f) % 2) b g)
  | .r a f b g, .f k => (cst 1, .r a f (turn (g + 3 * k) b) ((g + 3 * k) % 2))
  | .r a f b g, .r a' f' b' g' =>
    (if (3 * g + f') % 4 = 0 then if b = a' then cst 1 else []
     else [([if (3 * g + f') % 4 = 1 then b * a' else -(b * a'), 1], [1])], .r a f b' g')

/-- Labels that agree mod `d ≥ B` only when equal, where `imul` compares them. -/
def iok (B : ℕ) : It → It → Bool
  | .r _ _ b g, .r a' f' _ _ =>
    decide ((3 * g + f') % 4 ≠ 2) && (decide ((3 * g + f') % 4 ≠ 0) || decide ((b - a').natAbs < B))
  | _, _ => true

/-- The values of `w`, `s` and the parameters. -/
noncomputable def xs (d : ℕ) (ps : List ℂ) : List ℂ := om d :: sq d :: ps

theorem om_char (k : ℤ) : om d ^ k = ZMod.stdAddChar ((k : ℤ) : ZMod d) := by
  rw [ZMod.stdAddChar_coe, om, ← Complex.exp_int_mul]
  congr 1
  ring

variable {z : ℂ} {phi : List ℤ} {ps : List ℂ}

omit [NeZero d] in
theorem label_eq {B : ℕ} (hB : B ≤ d) {b a : ℤ} (h : (b - a).natAbs < B)
    (e : (b : ZMod d) = (a : ZMod d)) : b = a := by
  have h1 : (d : ℤ) ∣ b - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, e, sub_self]
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; omega)
  omega

theorem ri_mul {B : ℕ} (hB : B ≤ d) {i j : It} (h : iok B i j = true) :
    ri d i * ri d j = ev z (xs d ps) (imul i j).1 • ri d (imul i j).2 := by
  cases i with
  | f j' =>
    cases j with
    | f k => simp only [imul, ri, ev_cst, Int.cast_one, one_smul, Fm_mod, pow_add]
    | r a f b g =>
      simp only [imul, ri, ev_cst, Int.cast_one, one_smul]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Fm_E1]
  | r a f b g =>
    cases j with
    | f k =>
      simp only [imul, ri, ev_cst, Int.cast_one, one_smul]
      rw [mul_assoc, ← pow_add, mul_assoc, mul_assoc, ← E1_Fm]
      congr 2
      rw [← Fm_mod (3 * g + k), ← Fm_mod (3 * (g + 3 * k))]
      congr 1
      omega
    | r a' f' b' g' =>
      have key : ri d (.r a f b g) * ri d (.r a' f' b' g') =
          (Fm d ^ ((3 * g + f') % 4)) (b : ZMod d) (a' : ZMod d) • ri d (.r a f b' g') := by
        simp only [ri]
        rw [show Fm d ^ f * E1 (a : ZMod d) (b : ZMod d) * Fm d ^ (3 * g) *
            (Fm d ^ f' * E1 (a' : ZMod d) (b' : ZMod d) * Fm d ^ (3 * g')) =
            Fm d ^ f * (E1 (a : ZMod d) (b : ZMod d) * (Fm d ^ (3 * g) * Fm d ^ f') *
              E1 (a' : ZMod d) (b' : ZMod d)) * Fm d ^ (3 * g') by simp only [mul_assoc],
          ← pow_add, Matrix.single_mul_mul_single, Fm_mod, one_mul, mul_one]
        rw [show ∀ c : ℂ, Matrix.single (a : ZMod d) (b' : ZMod d) c =
          c • E1 (a : ZMod d) (b' : ZMod d) from fun c => by
            rw [E1, Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
      rw [key]
      simp only [iok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [imul]
      have h4 : (3 * g + f') % 4 < 4 := Nat.mod_lt _ (by norm_num)
      congr 1
      generalize (3 * g + f') % 4 = m at h h4
      interval_cases m
      · simp only [ne_eq, not_true_eq_false, false_or, ite_true] at h ⊢
        rw [pow_zero, Matrix.one_apply]
        by_cases e : b = a'
        · rw [ite_eq_left e, ite_eq_left (by rw [e]), ev_cst]; simp
        · rw [ite_eq_right e, ite_eq_right fun e' => e (label_eq hB h.2 e'), ev_nil]
      · simp only [pow_one, Fm, one_ne_zero, ite_false, ite_true, ev_cons, ev_nil, xs, mono, om_char]
        simp [cvz, mul_comm]
      · simp at h
      · simp only [Fm_three, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, ite_false, ev_cons,
          ev_nil, xs, mono, om_char]
        simp [cvz, mul_comm]

/-- A combination of basis elements over the denominator `D`; `ok` false when a product compared
labels that may agree mod `d`. -/
structure Op where
  ok : Bool := true
  D : ℕ := 1
  t : List (It × El)
  deriving DecidableEq, Repr

/-- What is known of `d`: `lo ≤ d`, and `d = md` when `md` is not 0. -/
structure Bd where
  lo : ℕ
  md : ℕ := 0
  deriving DecidableEq, Repr

/-- Whether `B` holds for `d`. -/
def Bd.Ok (B : Bd) (d : ℕ) : Prop := B.lo ≤ d ∧ (B.md = 0 ∨ B.md = d)

/-- The basis element with its labels below `m`; `m = 0` keeps them. -/
def nr (m : ℕ) : It → It
  | .f j => .f j
  | .r a f b g => if m = 0 then .r a f b g else .r (a % m) f (b % m) g

theorem ri_nr {m : ℕ} (h : m = 0 ∨ m = d) (i : It) : ri d (nr m i) = ri d i := by
  cases i with
  | f j => rfl
  | r a f b g =>
    rw [nr]
    split
    · rfl
    · next h0 =>
      obtain rfl := h.resolve_left h0
      simp only [ri, ZMod.intCast_mod]

/-- `c i` added to a combination. -/
def ins (i : It) (c : El) : List (It × El) → List (It × El)
  | [] => [(i, c)]
  | (j, e) :: r => if j = i then (j, add c e) :: r else (j, e) :: ins i c r

/-- The product of two terms added to `a`. -/
def insM (m : ℕ) (phi : List ℤ) (p q : It × El) (a : List (It × El)) : List (It × El) :=
  if (imul p.1 q.1).1 = [] then a
  else ins (nr m (imul p.1 q.1).2) (BW.mul phi (imul p.1 q.1).1 (BW.mul phi p.2 q.2)) a

/-- The product of two operators. -/
def Op.mul (B : Bd) (phi : List ℤ) (x y : Op) : Op where
  ok := x.ok && y.ok && x.t.all fun p => y.t.all fun q => iok B.lo p.1 q.1
  D := x.D * y.D
  t := x.t.foldr (fun p a => y.t.foldr (fun q a => insM B.md phi p q a) a) []

/-- Whether two operators have the same coefficients. -/
def Op.eqv (phi : List ℤ) (x y : Op) : Bool :=
  x.ok && y.ok && decide (0 < x.D) && decide (0 < y.D) &&
    (x.t.foldr (fun p a => ins p.1 (scl y.D p.2) a)
      (y.t.foldr (fun p a => ins p.1 (scl (-x.D) p.2) a) [])).all fun p => isZ phi p.2

/-- The sum of the terms as a matrix. -/
noncomputable def sm (d : ℕ) [NeZero d] (z : ℂ) (vs : List ℂ) (l : List (It × El)) : Mt d :=
  (l.map fun p => ev z vs p.2 • ri d p.1).sum

/-- The matrix of an operator. -/
noncomputable def Op.rep (d : ℕ) [NeZero d] (z : ℂ) (vs : List ℂ) (x : Op) : Mt d :=
  (x.D : ℂ)⁻¹ • sm d z vs x.t

theorem sm_cons {vs : List ℂ} (p : It × El) (l : List (It × El)) :
    sm d z vs (p :: l) = ev z vs p.2 • ri d p.1 + sm d z vs l := by simp [sm]

theorem sm_ins {vs : List ℂ} (i : It) (c : El) : ∀ l : List (It × El),
    sm d z vs (ins i c l) = ev z vs c • ri d i + sm d z vs l
  | [] => by simp [ins, sm]
  | (j, e) :: r => by
    rw [ins]
    split
    · next h => rw [sm_cons, sm_cons, ev_add, add_smul, h, add_assoc]
    · rw [sm_cons, sm_cons, sm_ins i c r, add_left_comm]

theorem xs_ne (hps : ∀ x ∈ ps, x ≠ 0) : ∀ x ∈ xs d ps, x ≠ 0 := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Complex.exp_ne_zero _
  rcases List.mem_cons.1 hx with rfl | hx
  · exact sq_ne
  · exact hps x hx

section prods

variable (hz : cvz z phi = 0) (hps : ∀ x ∈ ps, x ≠ 0) {B : Bd} (hB : B.Ok d)

include hz hps hB

theorem sm_insM {p q : It × El} (h : iok B.lo p.1 q.1 = true) (a : List (It × El)) :
    sm d z (xs d ps) (insM B.md phi p q a) = (ev z (xs d ps) p.2 • ri d p.1) *
      (ev z (xs d ps) q.2 • ri d q.1) + sm d z (xs d ps) a := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ri_mul (z := z) (ps := ps) hB.1 h, insM]
  split
  · next e => rw [e, ev_nil, zero_smul, smul_zero, smul_zero, zero_add]
  · rw [sm_ins, ri_nr hB.2, ev_mul hz (xs_ne hps), ev_mul hz (xs_ne hps), smul_smul, smul_smul]
    congr 2
    ring

theorem rep_mul {x y : Op} (h : (Op.mul B phi x y).ok = true) :
    (Op.mul B phi x y).rep d z (xs d ps) = x.rep d z (xs d ps) * y.rep d z (xs d ps) := by
  simp only [Op.mul, Bool.and_eq_true, List.all_eq_true] at h
  have inner : ∀ (p : It × El) (l a : List (It × El)), (∀ q ∈ l, iok B.lo p.1 q.1 = true) →
      sm d z (xs d ps) (l.foldr (fun q a => insM B.md phi p q a) a) =
        (ev z (xs d ps) p.2 • ri d p.1) * sm d z (xs d ps) l + sm d z (xs d ps) a := by
    intro p l a hl
    induction l with
    | nil => simp [sm]
    | cons q l ih =>
      rw [List.foldr_cons, sm_insM hz hps hB (hl q List.mem_cons_self),
        ih fun q hq => hl q (List.mem_cons_of_mem _ hq), sm_cons, mul_add, add_assoc]
  have outer : ∀ l : List (It × El), (∀ p ∈ l, ∀ q ∈ y.t, iok B.lo p.1 q.1 = true) →
      sm d z (xs d ps) (l.foldr (fun p a => y.t.foldr (fun q a => insM B.md phi p q a) a) []) =
        sm d z (xs d ps) l * sm d z (xs d ps) y.t := by
    intro l hl
    induction l with
    | nil => simp [sm]
    | cons p l ih =>
      rw [List.foldr_cons, inner p _ _ (hl p List.mem_cons_self),
        ih fun p hp => hl p (List.mem_cons_of_mem _ hp), sm_cons, add_mul]
  rw [Op.rep, Op.rep, Op.rep, Op.mul, outer _ h.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Nat.cast_mul, mul_inv]

omit hps hB in
theorem rep_eqv {vs : List ℂ} {x y : Op} (h : Op.eqv phi x y = true) :
    x.rep d z vs = y.rep d z vs := by
  simp only [Op.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hx⟩, hy⟩, h⟩ := h
  have add : ∀ (c : ℤ) (l a : List (It × El)),
      sm d z vs (l.foldr (fun p a => ins p.1 (scl c p.2) a) a) =
        (c : ℂ) • sm d z vs l + sm d z vs a := by
    intro c l a
    induction l with
    | nil => simp [sm]
    | cons p l ih => rw [List.foldr_cons, sm_ins, ih, sm_cons, ev_scl, smul_add, smul_smul, add_assoc]
  have zero : ∀ l : List (It × El), (l.all fun p => isZ phi p.2) = true → sm d z vs l = 0 := by
    intro l hl
    induction l with
    | nil => simp [sm]
    | cons p l ih =>
      rw [List.all_cons, Bool.and_eq_true] at hl
      rw [sm_cons, ev_isZ hz hl.1, zero_smul, zero_add, ih hl.2]
  have e := zero _ h
  rw [add, add] at e
  have hx' : (x.D : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.D : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e2 : (y.D : ℂ) • sm d z vs x.t = (x.D : ℂ) • sm d z vs y.t := by
    have : sm d z vs ([] : List (It × El)) = 0 := by simp [sm]
    rw [this, add_zero] at e
    push_cast at e
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at e
    exact e
  rw [Op.rep, Op.rep, inv_smul_eq_iff₀ hx', smul_comm, ← e2, inv_smul_smul₀ hy']

end prods

/-! ## Every count from a recurrence -/

/-- `Σ cs_i T^i v`. -/
def com {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) : List ℂ → V → V
  | [], _ => 0
  | c :: cs, v => c • v + com T cs (T v)

theorem com_mem {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) (U : Submodule ℂ V) :
    ∀ (cs : List ℂ) (v : V), (∀ m < cs.length, (T ^ m) v ∈ U) → com T cs v ∈ U
  | [], _, _ => zero_mem _
  | c :: cs, v, h => by
    refine add_mem (U.smul_mem _ (by simpa using h 0 (by simp))) (com_mem T U cs (T v) fun m hm => ?_)
    have := h (m + 1) (by simpa using hm)
    rwa [pow_succ, Module.End.mul_apply] at this

/-- `φ` is zero on every `T^n v` when it is on the first ones and the next is a combination of
these. -/
theorem all_powers {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] W) {D : ℂ} (hD : D ≠ 0) (cs : List ℂ) {v : V}
    (h : ∀ m < cs.length, φ ((T ^ m) v) = 0) (rel : D • (T ^ cs.length) v = com T cs v) (n : ℕ) :
    φ ((T ^ n) v) = 0 := by
  set S : Set V := {x | ∃ m < cs.length, (T ^ m) v = x} with hS
  have top : (T ^ cs.length) v ∈ Submodule.span ℂ S := by
    have := com_mem T (Submodule.span ℂ S) cs v fun m hm => Submodule.subset_span ⟨m, hm, rfl⟩
    rw [← rel] at this
    simpa [smul_smul, inv_mul_cancel₀ hD] using (Submodule.span ℂ S).smul_mem D⁻¹ this
  have closed : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap T := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨m, hm, rfl⟩
    change T ((T ^ m) v) ∈ Submodule.span ℂ S
    rw [← Module.End.mul_apply, ← pow_succ']
    rcases Nat.lt_or_ge (m + 1) cs.length with h1 | h1
    · exact Submodule.subset_span ⟨_, h1, rfl⟩
    · rwa [show m + 1 = cs.length by omega]
  have all : ∀ n, (T ^ n) v ∈ Submodule.span ℂ S := by
    intro n
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos cs.length with h0 | h0
      · rwa [h0] at top
      · exact Submodule.subset_span ⟨0, h0, rfl⟩
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact closed ih
  have zero : Submodule.span ℂ S ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨m, hm, rfl⟩
    exact h m hm
  exact zero (all n)

/-! ## Two sides -/

/-- The side `c0 P^n c1 Q^n c2`. -/
structure Sd where
  c0 : Op
  p : Op
  c1 : Op
  q : Op
  c2 : Op
  deriving DecidableEq, Repr

/-- The side at the count `n`. -/
noncomputable def Sd.rep (d : ℕ) [NeZero d] (z : ℂ) (vs : List ℂ) (x : Sd) (n : ℕ) : Mt d :=
  x.c0.rep d z vs * (x.p.rep d z vs ^ n * x.c1.rep d z vs * x.q.rep d z vs ^ n) * x.c2.rep d z vs

/-- `a + c x`. -/
def Op.axp (phi : List ℤ) (c : El) (x a : Op) : Op where
  ok := a.ok && x.ok && decide (0 < a.D) && decide (0 < x.D)
  D := Nat.lcm a.D x.D
  t := x.t.foldr (fun p s => ins p.1 (scl (Nat.lcm a.D x.D / x.D : ℕ) (BW.mul phi c p.2)) s)
    (a.t.map fun p => (p.1, scl (Nat.lcm a.D x.D / a.D : ℕ) p.2))

/-- Whether the sides with the middles `y` and `y'` are equal, now and after each of the next
copies, one for each of `cs`, and `D` times the last middles are `a` and `a'` plus the
combinations `cs` of those before. -/
def run (B : Bd) (phi : List ℤ) (l r : Sd) (D : ℕ) : List El → Op → Op → Op → Op → Bool
  | [], y, y', a, a' => Op.eqv phi (y.axp phi (cst D) ⟨true, 1, []⟩) a &&
    Op.eqv phi (y'.axp phi (cst D) ⟨true, 1, []⟩) a'
  | c :: cs, y, y', a, a' =>
    Op.eqv phi ((l.c0.mul B phi y).mul B phi l.c2) ((r.c0.mul B phi y').mul B phi r.c2) &&
    ((l.p.mul B phi y).mul B phi l.q).ok && ((r.p.mul B phi y').mul B phi r.q).ok &&
    (y.axp phi c a).ok && (y'.axp phi c a').ok &&
    run B phi l r D cs ((l.p.mul B phi y).mul B phi l.q) ((r.p.mul B phi y').mul B phi r.q)
      (y.axp phi c a) (y'.axp phi c a')

/-- Whether the parts of two sides are equal one by one. -/
def Sd.eqv (phi : List ℤ) (l r : Sd) : Bool :=
  Op.eqv phi l.c0 r.c0 && Op.eqv phi l.p r.p && Op.eqv phi l.c1 r.c1 && Op.eqv phi l.q r.q &&
    Op.eqv phi l.c2 r.c2

/-- The check of two sides by their parts, or by the recurrence `D v_r = Σ cs_i v_i` of their
middles. -/
def check (B : Bd) (phi : List ℤ) (l r : Sd) (D : ℕ) (cs : List El) : Bool :=
  Sd.eqv phi l r || decide (0 < D) && run B phi l r D cs l.c1 r.c1 ⟨true, 1, []⟩ ⟨true, 1, []⟩

section sides

variable (hz : cvz z phi = 0) (hps : ∀ x ∈ ps, x ≠ 0) {B : Bd} (hB : B.Ok d)

/-- One copy on both sides. -/
noncomputable def stp (d : ℕ) [NeZero d] (z : ℂ) (vs : List ℂ) (l r : Sd) :
    (Mt d × Mt d) →ₗ[ℂ] (Mt d × Mt d) :=
  LinearMap.prodMap
    (LinearMap.mulLeft ℂ (l.p.rep d z vs) ∘ₗ LinearMap.mulRight ℂ (l.q.rep d z vs))
    (LinearMap.mulLeft ℂ (r.p.rep d z vs) ∘ₗ LinearMap.mulRight ℂ (r.q.rep d z vs))

/-- The difference of the two sides with given middles. -/
noncomputable def dif (d : ℕ) [NeZero d] (z : ℂ) (vs : List ℂ) (l r : Sd) :
    (Mt d × Mt d) →ₗ[ℂ] Mt d :=
  (LinearMap.mulLeft ℂ (l.c0.rep d z vs) ∘ₗ LinearMap.mulRight ℂ (l.c2.rep d z vs)) ∘ₗ
      LinearMap.fst ℂ _ _ -
    (LinearMap.mulLeft ℂ (r.c0.rep d z vs) ∘ₗ LinearMap.mulRight ℂ (r.c2.rep d z vs)) ∘ₗ
      LinearMap.snd ℂ _ _

theorem stp_apply {vs : List ℂ} (l r : Sd) (y : Mt d × Mt d) : stp d z vs l r y =
    (l.p.rep d z vs * (y.1 * l.q.rep d z vs), r.p.rep d z vs * (y.2 * r.q.rep d z vs)) := rfl

theorem dif_apply {vs : List ℂ} (l r : Sd) (y : Mt d × Mt d) : dif d z vs l r y =
    l.c0.rep d z vs * (y.1 * l.c2.rep d z vs) - r.c0.rep d z vs * (y.2 * r.c2.rep d z vs) := rfl

theorem stp_pow {vs : List ℂ} (l r : Sd) (y : Mt d × Mt d) (n : ℕ) : (stp d z vs l r ^ n) y =
    (l.p.rep d z vs ^ n * y.1 * l.q.rep d z vs ^ n,
      r.p.rep d z vs ^ n * y.2 * r.q.rep d z vs ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, stp_apply]
    simp only [pow_succ' (Op.rep d z vs l.p), pow_succ' (Op.rep d z vs r.p),
      pow_succ (Op.rep d z vs l.q), pow_succ (Op.rep d z vs r.q), mul_assoc]

include hz hps in
theorem rep_axp {c : El} {x a : Op} (h : (x.axp phi c a).ok = true) :
    (x.axp phi c a).rep d z (xs d ps) =
      a.rep d z (xs d ps) + ev z (xs d ps) c • x.rep d z (xs d ps) := by
  simp only [Op.axp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, ha⟩, hx⟩ := h
  have part : ∀ {k : ℕ}, 0 < k → k ∣ Nat.lcm a.D x.D →
      ((Nat.lcm a.D x.D : ℕ) : ℂ)⁻¹ * ((Nat.lcm a.D x.D / k : ℕ) : ℂ) = (k : ℂ)⁻¹ := by
    intro k hk hd
    have hL : ((Nat.lcm a.D x.D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hx).ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have e : ((Nat.lcm a.D x.D / k : ℕ) : ℂ) * (k : ℂ) = ((Nat.lcm a.D x.D : ℕ) : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    rw [inv_mul_eq_iff_eq_mul₀ hL, ← e, mul_assoc, mul_inv_cancel₀ hk', mul_one]
  have first : ∀ (k : ℕ) (l : List (It × El)),
      sm d z (xs d ps) (l.map fun p => (p.1, scl k p.2)) = (k : ℂ) • sm d z (xs d ps) l := by
    intro k l
    induction l with
    | nil => simp [sm]
    | cons p l ih => rw [List.map_cons, sm_cons, sm_cons, ih, ev_scl, smul_add, smul_smul]; simp
  have second : ∀ (k : ℕ) (l s : List (It × El)),
      sm d z (xs d ps) (l.foldr (fun p s => ins p.1 (scl k (BW.mul phi c p.2)) s) s) =
        ((k : ℂ) * ev z (xs d ps) c) • sm d z (xs d ps) l + sm d z (xs d ps) s := by
    intro k l s
    induction l with
    | nil => simp [sm]
    | cons p l ih =>
      rw [List.foldr_cons, sm_ins, ih, sm_cons, ev_scl, ev_mul hz (xs_ne hps), smul_add, smul_smul,
        add_assoc]
      simp [mul_assoc]
  rw [Op.rep, Op.rep, Op.rep, Op.axp, second, first, smul_add, smul_smul, smul_smul, ← mul_assoc,
    part ha (Nat.dvd_lcm_left _ _), part hx (Nat.dvd_lcm_right _ _), add_comm, smul_smul,
    mul_comm (ev z (xs d ps) c)]

include hz hps hB in
theorem run_sound (l r : Sd) (D : ℕ) : ∀ (cs : List El) (y y' a a' : Op),
    run B phi l r D cs y y' a a' = true →
    (∀ m < cs.length, dif d z (xs d ps) l r ((stp d z (xs d ps) l r ^ m)
      (y.rep d z (xs d ps), y'.rep d z (xs d ps))) = 0) ∧
    (D : ℂ) • (stp d z (xs d ps) l r ^ cs.length) (y.rep d z (xs d ps), y'.rep d z (xs d ps)) =
      (a.rep d z (xs d ps), a'.rep d z (xs d ps)) +
        com (stp d z (xs d ps) l r) (cs.map (ev z (xs d ps)))
          (y.rep d z (xs d ps), y'.rep d z (xs d ps))
  | [], y, y', a, a', h => by
    rw [run, Bool.and_eq_true] at h
    have ok : ∀ {x x' : Op}, Op.eqv phi x x' = true → x.ok = true := by
      intro x x' h
      simp only [Op.eqv, Bool.and_eq_true] at h
      exact h.1.1.1.1
    have zero : Op.rep d z (xs d ps) ⟨true, 1, []⟩ = 0 := by simp [Op.rep, sm]
    have e1 := rep_eqv (d := d) hz (vs := xs d ps) h.1
    have e2 := rep_eqv (d := d) hz (vs := xs d ps) h.2
    rw [rep_axp hz hps (ok h.1), zero, zero_add, ev_cst] at e1
    rw [rep_axp hz hps (ok h.2), zero, zero_add, ev_cst] at e2
    refine ⟨fun m hm => absurd hm (Nat.not_lt_zero _), ?_⟩
    rw [← e1, ← e2]
    simp [com]
  | c :: cs, y, y', a, a', h => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, p1⟩, p2⟩, a1⟩, a2⟩, h⟩ := h
    have ok := h0
    simp only [Op.eqv, Bool.and_eq_true] at ok
    have mulok : ∀ {a b : Op}, (Op.mul B phi a b).ok = true → a.ok = true ∧ b.ok = true := by
      intro a b h
      simp only [Op.mul, Bool.and_eq_true] at h
      exact h.1
    have o1 := ok.1.1.1.1
    have o2 := ok.1.1.1.2
    obtain ⟨i1, i2⟩ := run_sound l r D cs _ _ _ _ h
    have next : (((l.p.mul B phi y).mul B phi l.q).rep d z (xs d ps),
        ((r.p.mul B phi y').mul B phi r.q).rep d z (xs d ps)) =
        stp d z (xs d ps) l r (y.rep d z (xs d ps), y'.rep d z (xs d ps)) := by
      rw [rep_mul hz hps hB p1, rep_mul hz hps hB (mulok p1).1, rep_mul hz hps hB p2,
        rep_mul hz hps hB (mulok p2).1, mul_assoc, mul_assoc, stp_apply]
    rw [next] at i1 i2
    constructor
    · intro m hm
      cases m with
      | zero =>
        have e := rep_eqv (d := d) hz (vs := xs d ps) h0
        rw [rep_mul hz hps hB o1, rep_mul hz hps hB (mulok o1).1, rep_mul hz hps hB o2,
          rep_mul hz hps hB (mulok o2).1] at e
        rw [pow_zero, Module.End.one_apply, dif_apply, ← mul_assoc, ← mul_assoc, e, sub_self]
      | succ m =>
        rw [pow_succ, Module.End.mul_apply]
        exact i1 m (by simpa using hm)
    · rw [List.length_cons, pow_succ, Module.End.mul_apply, i2, rep_axp hz hps a1,
        rep_axp hz hps a2, List.map_cons, com, ← add_assoc]
      rfl

include hz hps hB in
/-- Two sides that pass `check` are equal at every count. -/
theorem check_sound {l r : Sd} {D : ℕ} {cs : List El} (h : check B phi l r D cs = true) (n : ℕ) :
    l.rep d z (xs d ps) n = r.rep d z (xs d ps) n := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · simp only [Sd.eqv, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rw [Sd.rep, Sd.rep, rep_eqv hz h0, rep_eqv hz h1, rep_eqv hz h2, rep_eqv hz h3, rep_eqv hz h4]
  obtain ⟨h1, h2⟩ := run_sound hz hps hB l r D cs _ _ _ _ h.2
  have zero : Op.rep d z (xs d ps) ⟨true, 1, []⟩ = 0 := by simp [Op.rep, sm]
  rw [zero, Prod.mk_zero_zero, zero_add] at h2
  have key := all_powers (stp d z (xs d ps) l r) (dif d z (xs d ps) l r)
    (D := (D : ℂ)) (by exact_mod_cast h.1.ne') (cs.map (ev z (xs d ps)))
    (v := (l.c1.rep d z (xs d ps), r.c1.rep d z (xs d ps)))
    (by rwa [List.length_map]) (by rwa [List.length_map]) n
  rw [stp_pow, dif_apply, sub_eq_zero] at key
  simp only [Sd.rep, mul_assoc] at key ⊢
  exact key

end sides

/-! ## Nodes as operators -/

/-- The dimension `d` at index `0`, and the phase vectors of `C` at the parameters `gs`. -/
noncomputable def env (C : Cal) (d : ℕ) (gs : List ℝ) : Env :=
  { C.env gs with dimv := fun i => if i = 0 then d else 1 }

/-- The values of `w`, `s` and the phases of the parameters. -/
noncomputable abbrev vals (d : ℕ) (gs : List ℝ) : List ℂ := xs d (gs.map ex)

/-- `ζ^e` times the parameters to `ks`. -/
def pt (C : Cal) (e : ℕ) (ks : List ℤ) : El :=
  [(ktrim (0 :: 0 :: ks), red C.phi (List.replicate (e % C.M) 0 ++ [1]))]

/-- Value `v` of the phase vector `i`. -/
def phv (C : Cal) (i v : ℕ) : El := pt C (C.at_ i v).1 (C.at_ i v).2

/-- The matrix of a node of kind `x.1` with the phase vector `x.2`. -/
noncomputable def nk (E : Env) (d : ℕ) (x : Kind × ℕ) : Mt d :=
  fun o i => val E id ⟨x.1, [o.val], [i.val], 0, x.2⟩

/-- The diagonal matrix of a phase vector. -/
noncomputable def Dm (d : ℕ) (φ : ℕ → ℝ) : Mt d := Matrix.diagonal fun v => ex (φ v.val)

theorem sum_zmod (f : ℕ → ℂ) : ∑ k ∈ range d, f k = ∑ v : ZMod d, f v.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  exact Finset.sum_range f

theorem om_pow (k : ℕ) : om d ^ k = ZMod.stdAddChar ((k : ℕ) : ZMod d) := by
  have := om_char (d := d) (k : ℤ)
  rwa [zpow_natCast, Int.cast_natCast] at this

theorem fou_eq (o i : ZMod d) : fou d o.val i.val = Fm d o i := by
  rw [fou, Fm, om_pow, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sq,
    div_eq_mul_inv, mul_comm]

theorem fou_conj (i k : ZMod d) : (starRingEnd ℂ) (fou d i.val k.val) = (Fm d ^ 3) k i := by
  have h1 : (starRingEnd ℂ) (sq d) = sq d := by rw [sq, map_inv₀, Complex.conj_ofReal]
  rw [fou_eq, Fm_three, Fm, map_mul, h1, AddChar.map_neg_eq_conj, mul_comm k i]

section nodes

variable (C : Cal) (gs : List ℝ)

theorem nk_F (j : ℕ) : nk (env C d gs) d (.F, j) = Fm d := by
  ext o i
  exact fou_eq o i

theorem nk_Z (j : ℕ) : nk (env C d gs) d (.Z, j) = Dm d ((env C d gs).phase j) := by
  ext o i
  change tZ d _ [o.val, i.val] = _
  rw [tZ, sum_zmod fun k => if ∀ v ∈ [o.val, i.val], v = k then ex ((env C d gs).phase j k) else 0,
    Finset.sum_eq_single o]
  · by_cases h : o = i
    · subst h; simp [Dm]
    · rw [Dm, Matrix.diagonal_apply_ne _ h, ite_eq_right]
      intro h'
      exact h (ZMod.val_injective d (h' i.val (by simp))).symm
  · intro b _ hb
    rw [ite_eq_right]
    intro h'
    exact hb (ZMod.val_injective d (h' o.val (by simp))).symm
  · simp

theorem nk_X (j : ℕ) : nk (env C d gs) d (.X, j) =
    Fm d * Dm d ((env C d gs).phase j) * Fm d ^ 3 := by
  ext o i
  change tX d _ [o.val] [i.val] = _
  rw [tX, sum_zmod fun k => ex ((env C d gs).phase j k) * ([o.val].map fun o => fou d o k).prod *
    ([i.val].map fun i => (starRingEnd ℂ) (fou d i k)).prod, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Dm, Matrix.mul_diagonal, List.map_singleton, List.map_singleton, List.prod_singleton,
    List.prod_singleton, fou_eq, fou_conj, mul_comm (ex _)]

variable {C gs}

omit [NeZero d] in
theorem ev_pt' (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (e : ℕ) (ks : List ℤ) :
    ev (om C.M) (vals d gs) (pt C e ks) = om C.M ^ e * mono (gs.map ex) ks := by
  rw [pt, ev_cons, ev_nil, add_zero, cvz_red hphi, cvz_append_replicate, mono_ktrim,
    ← pow_mod_of _ _ _ (om_pow_self _ hM)]
  simp [cvz, xs, mono]

omit [NeZero d] in
theorem ev_phv (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (i v : ℕ) :
    ev (om C.M) (vals d gs) (phv C i v) = ex ((env C d gs).phase i v) := by
  rw [phv, ev_pt' hM hphi]
  exact (ex_atoms C.M _ 0 gs _ hM (by simp [env, Cal.env])).symm

/-- The identity, `F`, `F⁻¹` and the phase vectors as operators. -/
structure Md where
  one : Op
  fo : Op
  fi : Op
  zo : ℕ → Op

/-- Whether `m` stands for the matrices at `d` and `gs`. -/
def Md.Holds (m : Md) (C : Cal) (d : ℕ) [NeZero d] (gs : List ℝ) : Prop :=
  m.one.rep d (om C.M) (vals d gs) = 1 ∧ m.fo.rep d (om C.M) (vals d gs) = Fm d ∧
    m.fi.rep d (om C.M) (vals d gs) = Fm d ^ 3 ∧
    ∀ i, (m.zo i).rep d (om C.M) (vals d gs) = Dm d ((env C d gs).phase i)

/-- The operators at every `d` above the labels: a phase vector is the identity but at its
labels. -/
def large (C : Cal) : Md where
  one := { t := [(.f 0, cst 1)] }
  fo := { t := [(.f 1, cst 1)] }
  fi := { t := [(.f 3, cst 1)] }
  zo i := { t := (.f 0, cst 1) :: (List.range (C.tab.getD i []).length).flatMap fun v =>
    if C.at_ i v = (0, []) then [] else [(.r v 0 v 0, add (phv C i v) (cst (-1)))] }

/-- The operators at the dimension `d` with `√d = k √(Π l)`: all entries. -/
def small (C : Cal) (d k : ℕ) (l : List ℕ) : Md where
  one := { t := (List.range d).map fun (x : ℕ) => (.r x 0 x 0, cst 1) }
  fo := { D := d, t := (List.range d).flatMap fun (x : ℕ) => (List.range d).map fun (y : ℕ) =>
    (.r x 0 y 0, BW.mul C.phi (scl k (prodE C.phi (l.map (rootP C))))
      (pt C (C.M / d * (x * y)) [])) }
  fi := { D := d, t := (List.range d).flatMap fun (x : ℕ) => (List.range d).map fun (y : ℕ) =>
    (.r x 0 y 0, BW.mul C.phi (scl k (prodE C.phi (l.map (rootP C))))
      (pt C (C.M / d * ((d - 1) * (x * y))) [])) }
  zo i := { t := (List.range d).map fun (x : ℕ) => (.r x 0 x 0, phv C i x) }

theorem sm_append {vs : List ℂ} (l l' : List (It × El)) :
    sm d z vs (l ++ l') = sm d z vs l + sm d z vs l' := by simp [sm]

theorem sm_map {vs : List ℂ} (n : ℕ) (f : ℕ → It × El) :
    sm d z vs ((List.range n).map f) = ∑ k ∈ range n, ev z vs (f k).2 • ri d (f k).1 := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    rw [List.range_succ, List.map_append, sm_append, ih, Finset.sum_range_succ]
    simp [sm]

theorem sm_flatMap {vs : List ℂ} (n : ℕ) (f : ℕ → List (It × El)) :
    sm d z vs ((List.range n).flatMap f) = ∑ k ∈ range n, sm d z vs (f k) := by
  induction n with
  | zero => simp [sm]
  | succ n ih => rw [List.range_succ, List.flatMap_append, sm_append, ih, Finset.sum_range_succ]; simp

theorem ri_E (x y : ℕ) : ri d (.r x 0 y 0) = E1 (x : ZMod d) (y : ZMod d) := by
  simp [ri]

theorem mat_sum (A : Mt d) (f : ℕ → ℕ → ℂ) (h : ∀ x y : ZMod d, f x.val y.val = A x y) :
    ∑ x ∈ range d, ∑ y ∈ range d, f x y • E1 (x : ZMod d) (y : ZMod d) = A := by
  ext o i
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_zmod fun x => ∑ y ∈ range d, f x y * E1 (x : ZMod d) (y : ZMod d) o i,
    Finset.sum_eq_single o]
  · rw [sum_zmod fun y => f o.val y * E1 (o.val : ZMod d) (y : ZMod d) o i,
      Finset.sum_eq_single i]
    · simp [h, E1]
    · intro b _ hb
      simp [E1, Matrix.single, hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [E1, Matrix.single, hb]
  · simp

theorem Dm_sum (φ : ℕ → ℝ) : ∑ k ∈ range d, ex (φ k) • E1 (k : ZMod d) (k : ZMod d) = Dm d φ := by
  rw [← mat_sum (Dm d φ) fun x y => if x = y then ex (φ x) else 0]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), zero_smul]
    · intro h
      exact absurd hx h
  · intro x y
    by_cases h : x = y
    · subst h; simp [Dm]
    · rw [Dm, Matrix.diagonal_apply_ne _ h, ite_eq_right fun h' => h (ZMod.val_injective d h')]

theorem one_sum : ∑ k ∈ range d, E1 (k : ZMod d) (k : ZMod d) = (1 : Mt d) := by
  have h := Dm_sum (d := d) fun _ => 0
  have h0 : ex 0 = 1 := by simp [ex]
  simp only [h0, one_smul] at h
  rw [h, Dm]
  simp [h0]

theorem large_holds (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0)
    (hd : ∀ i, (C.tab.getD i []).length ≤ d) : (large C).Holds C d gs := by
  have one : ∀ k : ℕ, ({ t := [(.f k, cst 1)] } : Op).rep d (om C.M) (vals d gs) = Fm d ^ k := by
    intro k
    simp [Op.rep, sm, ev_cst, ri]
  refine ⟨(one 0).trans (pow_zero _), (one 1).trans (pow_one _), one 3, fun i => ?_⟩
  have triv : ∀ v, C.at_ i v = (0, []) → ex ((env C d gs).phase i v) = 1 := by
    intro v hv
    rw [← ev_phv hM hphi, phv, hv, ev_pt' hM hphi, pow_zero, mono_nil, one_mul]
  have term : ∀ v, sm d (om C.M) (vals d gs) (if C.at_ i v = (0, []) then [] else
      [((.r v 0 v 0 : It), add (phv C i v) (cst (-1)))]) =
        (ex ((env C d gs).phase i v) - 1) • E1 (v : ZMod d) (v : ZMod d) := by
    intro v
    split
    · next h => rw [triv v h, sub_self, zero_smul]; rfl
    · rw [sm_cons, ev_add, ev_phv hM hphi, ev_cst, ri_E]
      simp [sm, sub_eq_add_neg]
  have wide : ∑ v ∈ range (C.tab.getD i []).length,
      (ex ((env C d gs).phase i v) - 1) • E1 (v : ZMod d) (v : ZMod d) =
      ∑ v ∈ range d, (ex ((env C d gs).phase i v) - 1) • E1 (v : ZMod d) (v : ZMod d) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (hd i)) fun v _ hv => ?_
    have hv : (C.tab.getD i []).length ≤ v := by simpa using hv
    rw [triv v (by rw [Cal.at_, List.getD_eq_default _ _ hv]), sub_self, zero_smul]
  have h1 : ((large C).zo i).rep d (om C.M) (vals d gs) = 1 + sm d (om C.M) (vals d gs)
      ((List.range (C.tab.getD i []).length).flatMap fun v => if C.at_ i v = (0, []) then [] else
        [((.r v 0 v 0 : It), add (phv C i v) (cst (-1)))]) := by
    rw [Op.rep, large, sm_cons, ev_cst, ri, pow_zero]
    simp
  rw [h1, sm_flatMap, Finset.sum_congr rfl fun v _ => term v, wide]
  simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
  rw [Dm_sum, one_sum]
  abel

theorem small_holds (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {k : ℕ} {l : List ℕ}
    (h : (decide (k * k * l.prod = d ∧ d ∣ C.M) && l.all (okP C) &&
      (scl k (prodE C.phi (l.map (rootP C)))).all fun t => decide (t.1 = [])) = true) :
    (small C d k l).Holds C d gs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hd⟩, hl⟩, hc⟩ := h
  have hdp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hroot : ev (om C.M) (vals d gs) (scl k (prodE C.phi (l.map (rootP C)))) =
      ((Real.sqrt d : ℝ) : ℂ) := by
    have h1 : ∀ a : El, (a.all fun t => decide (t.1 = [])) = true →
        ev (om C.M) (vals d gs) a = ev (om C.M) (([] : List ℝ).map ex) a := by
      intro a ha
      induction a with
      | nil => rfl
      | cons t a ih =>
        rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
        rw [ev_cons, ev_cons, ih ha.2, ha.1, mono_nil, mono_nil]
    rw [h1 _ hc, ev_scl, ev_roots hM hphi hl, rt, ← hk]
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    push_cast
    rfl
  have hinv : (d : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ) = sq d := by
    have h2 : ((Real.sqrt d : ℝ) : ℂ) * (Real.sqrt d : ℝ) = d := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdp.le]; simp
    have h3 : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
      simpa using (Real.sqrt_ne_zero'.2 hdp)
    rw [sq, ← h2, mul_inv, mul_assoc, inv_mul_cancel₀ h3, mul_one]
  have full : ∀ (g : ℕ → ℕ → ℕ) (A : Mt d), (∀ x y : ZMod d, sq d * om d ^ g x.val y.val = A x y) →
      ({ D := d, t := (List.range d).flatMap fun (x : ℕ) => (List.range d).map fun (y : ℕ) =>
        ((.r x 0 y 0 : It), BW.mul C.phi (scl k (prodE C.phi (l.map (rootP C))))
          (pt C (C.M / d * g x y) [])) } : Op).rep d (om C.M) (vals d gs) = A := by
    intro g A hA
    rw [← mat_sum A (fun x y => sq d * om d ^ g x y) hA, Op.rep, sm_flatMap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sm_map, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ri_E, ev_mul hphi (xs_ne ex_ne'), hroot, ev_pt' hM hphi, mono_nil, mul_one,
      ← om_div hM hd, smul_smul, ← mul_assoc, hinv]
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [Op.rep, small, sm_map]
    simp only [ev_cst, ri_E, Int.cast_one, one_smul, Nat.cast_one, inv_one, one_sum]
  · refine full (fun x y => x * y) _ fun x y => ?_
    rw [om_pow, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Fm]
  · refine full (fun x y => (d - 1) * (x * y)) _ fun x y => ?_
    rw [om_pow, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Fm_three, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)), ZMod.natCast_self]
    congr 2
    push_cast
    ring
  · rw [Op.rep, small, sm_map]
    simp only [ev_phv hM hphi, ri_E, Nat.cast_one, inv_one, one_smul]
    exact Dm_sum _

end nodes

end mat

end OW

end ArchytasZX
