/-
Copyright 2026 Arkhip A. Dmitriev.
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.OpenPattern

/-!
# Integer linear conditions modulo every dimension

A form (`Fr`) over the labels `ρ` has the value `s^e` times 1 where all rows vanish modulo `d`, else
0, times `w^(f g)` for its pairs of rows, `w = e^(2πi/d)` and `s = 1/√d` (`Fr.at`). `elim` sums its
first label out, at every `d` (`elim_spec`): a row with the coefficient 1 or -1 is solved, and a
label that stands only in the exponents, linearly, gives a row.
-/

namespace ArchytasZX

open Finset FamDiagram Diagram

namespace AF

open BW OW

/-- An integer row. -/
abbrev Row := List ℤ

/-- `t + c r`. -/
def axpy (c : ℤ) : Row → Row → Row
  | [], t => t
  | r :: rs, [] => c * r :: axpy c rs []
  | r :: rs, t :: ts => (t + c * r) :: axpy c rs ts

/-- `s^e`, the rows that vanish and the pairs in the exponent. -/
structure Fr where
  e : ℤ
  R : List Row
  Q : List (Row × Row)

section sem

section ring

variable {R : Type} [CommRing R]

/-- The row at the labels `ρ`. -/
def rd : Row → List R → R
  | c :: r, x :: ρ => c * x + rd r ρ
  | _, _ => 0

@[simp] theorem rd_nil (ρ : List R) : rd [] ρ = 0 := by cases ρ <;> rfl

@[simp] theorem rd_nil' (r : Row) : rd r ([] : List R) = 0 := by cases r <;> rfl

theorem rd_cons (r : Row) (x : R) (ρ : List R) :
    rd r (x :: ρ) = (r.headD 0 : ℤ) * x + rd r.tail ρ := by
  cases r <;> simp [rd]

theorem rd_axpy (c : ℤ) : ∀ (r t : Row) (ρ : List R),
    rd (axpy c r t) ρ = rd t ρ + c * rd r ρ
  | [], t, ρ => by simp [axpy]
  | r :: rs, [], [] => by simp
  | r :: rs, [], x :: ρ => by
    rw [axpy, rd, rd_axpy c rs [] ρ, rd]; push_cast; simp; ring
  | r :: rs, t :: ts, [] => by simp
  | r :: rs, t :: ts, x :: ρ => by
    rw [axpy, rd, rd_axpy c rs ts ρ, rd, rd]; push_cast; ring

theorem rd_map {S : Type} [CommRing S] (f : R →+* S) : ∀ (r : Row) (ρ : List R),
    rd r (ρ.map f) = f (rd r ρ)
  | [], ρ => by simp
  | r :: rs, [] => by simp
  | r :: rs, x :: ρ => by rw [List.map_cons, rd, rd, rd_map f rs ρ]; simp

theorem rd_append : ∀ (r r' : Row) (ρ ρ' : List R), r.length = ρ.length →
    rd (r ++ r') (ρ ++ ρ') = rd r ρ + rd r' ρ'
  | [], r', [], ρ', _ => by simp
  | c :: r, r', x :: ρ, ρ', h => by
    simp only [List.cons_append, rd]
    rw [rd_append r r' ρ ρ' (by simpa using h)]; ring
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem rd_all_zero : ∀ {r : Row} (ρ : List R), (r.all (· == 0)) = true → rd r ρ = 0
  | [], ρ, _ => rd_nil ρ
  | _ :: _, [], _ => rd_nil' _
  | c :: r, x :: ρ, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [rd, h.1, rd_all_zero ρ h.2]; simp

/-- The combination of the rows `B` with the coefficients `u`. -/
def comb : Row → List Row → Row
  | c :: u, b :: B => axpy c b (comb u B)
  | _, _ => []

theorem rd_comb : ∀ (u : Row) (B : List Row) (ρ : List R),
    rd (comb u B) ρ = rd u (B.map fun b => rd b ρ)
  | [], B, ρ => by simp [comb]
  | _ :: _, [], ρ => by simp [comb]
  | c :: u, b :: B, ρ => by rw [comb, rd_axpy, rd_comb u B ρ, List.map_cons, rd]; ring

/-- Whether two rows are equal up to zeros at their ends. -/
def eqr (a b : Row) : Bool := (axpy (-1) a b).all (· == 0)

theorem eqr_spec {a b : Row} (h : eqr a b = true) (ρ : List R) : rd a ρ = rd b ρ := by
  have := rd_all_zero ρ h
  rw [rd_axpy] at this
  push_cast at this
  linear_combination -this

/-- Whether the rows `S` are the combinations `U` of the rows `B`. -/
def imp : List Row → List Row → List Row → Bool
  | u :: U, B, s :: S => eqr (comb u B) s && imp U B S
  | _, _, [] => true
  | [], _, _ :: _ => false

theorem imp_spec : ∀ {U B S : List Row}, imp U B S = true → ∀ {ρ : List R},
    (∀ b ∈ B, rd b ρ = 0) → ∀ s ∈ S, rd s ρ = 0
  | u :: U, B, s :: S, h, ρ, hB, x, hx => by
    simp only [imp, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← eqr_spec h.1, rd_comb]
      have : (B.map fun b => rd b ρ) = List.replicate B.length 0 := by
        rw [List.eq_replicate_iff]
        exact ⟨by simp, fun y hy => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact hB b hb⟩
      rw [this]
      have z : ∀ (u : Row) (n : ℕ), rd u (List.replicate n (0 : R)) = 0 := by
        intro u
        induction u with
        | nil => simp
        | cons c u ih => intro n; cases n with
          | zero => simp
          | succ n => rw [List.replicate_succ, rd, ih]; simp
      exact z _ _
    · exact imp_spec h.2 hB x hx
  | _, _, [], _, _, _, x, hx => by simp at hx
  | [], _, _ :: _, h, _, _, _, _ => by simp [imp] at h

/-- The label `i`. -/
def unit (i : ℕ) : Row := List.replicate i 0 ++ [1]

theorem rd_unit : ∀ (i : ℕ) (ρ : List R), rd (unit i) ρ = ρ.getD i 0
  | 0, [] => by simp
  | 0, x :: ρ => by simp [unit, rd]
  | i + 1, [] => by simp
  | i + 1, x :: ρ => by
    have := rd_unit i ρ
    simp only [unit] at this
    simp [unit, List.replicate_succ, rd, this]

end ring

variable {d : ℕ}

/-- The exponent of `w`. -/
def qs (Q : List (Row × Row)) (ρ : List (ZMod d)) : ZMod d :=
  (Q.map fun q => rd q.1 ρ * rd q.2 ρ).sum

/-- The value at the labels `ρ`. -/
noncomputable def Fr.at [NeZero d] (S : Fr) (ρ : List (ZMod d)) : ℂ :=
  OW.sq d ^ S.e * if ∀ r ∈ S.R, rd r ρ = 0 then ZMod.stdAddChar (qs S.Q ρ) else 0

end sem

/-- `t` with its first label replaced by `-ε r`. -/
def put (ε : ℤ) (r t : Row) : Row := axpy (-(t.headD 0 * ε)) r t.tail

/-- The coefficient of the first label in the exponent. -/
def lin (Q : List (Row × Row)) : Row :=
  Q.foldr (fun q l => axpy (q.1.headD 0) q.2.tail (axpy (q.2.headD 0) q.1.tail l)) []

/-- The first label summed. -/
def elim (S : Fr) : Option Fr :=
  match S.R.find? fun r => decide (r.headD 0 = 1 ∨ r.headD 0 = -1) with
  | some r => some ⟨S.e, S.R.map (put (r.headD 0) r.tail),
      S.Q.map fun q => (put (r.headD 0) r.tail q.1, put (r.headD 0) r.tail q.2)⟩
  | none => if (∀ r ∈ S.R, r.headD 0 = 0) ∧ ∀ q ∈ S.Q, q.1.headD 0 * q.2.headD 0 = 0 then
      some ⟨S.e - 2, lin S.Q :: S.R.map List.tail, S.Q.map fun q => (q.1.tail, q.2.tail)⟩
    else none

section sound

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem rd_put {ε : ℤ} (r t : Row) (ρ : List (ZMod d)) :
    rd (put ε r t) ρ = rd t (-((ε : ZMod d) * rd r ρ) :: ρ) := by
  rw [put, rd_axpy, rd_cons]; push_cast; ring

omit [NeZero d] in
theorem qs_cons {Q : List (Row × Row)} (h : ∀ q ∈ Q, q.1.headD 0 * q.2.headD 0 = 0) (x : ZMod d)
    (ρ : List (ZMod d)) :
    qs Q (x :: ρ) = x * rd (lin Q) ρ + qs (Q.map fun q => (q.1.tail, q.2.tail)) ρ := by
  induction Q with
  | nil => simp [qs, lin]
  | cons q Q ih =>
    have h1 := h q List.mem_cons_self
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h3 : ((q.1.headD 0 : ℤ) : ZMod d) * ((q.2.headD 0 : ℤ) : ZMod d) = 0 := by
      rw [← Int.cast_mul, h1, Int.cast_zero]
    simp only [qs, lin, List.map_cons, List.sum_cons, List.foldr_cons] at h2 ⊢
    rw [h2, rd_axpy, rd_axpy, rd_cons, rd_cons q.2]
    linear_combination x * x * h3

theorem sum_char (b : ZMod d) :
    ∑ x : ZMod d, ZMod.stdAddChar (x * b) = if b = 0 then (OW.sq d ^ (-2 : ℤ) : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar d)
  rw [h, ZMod.card]
  split_ifs
  · have := sq_sq (d := d)
    have h0 := sq_ne (d := d)
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
    exact eq_inv_of_mul_eq_one_left (by linear_combination this)
  · simp

/-- `elim` is the sum over the first label. -/
theorem elim_spec {S T : Fr} (h : elim S = some T) (ρ : List (ZMod d)) :
    ∑ x : ZMod d, S.at (x :: ρ) = T.at ρ := by
  unfold elim at h
  split at h
  · rename_i r hr
    have hm := List.mem_of_find?_eq_some hr
    have he : r.headD 0 = 1 ∨ r.headD 0 = -1 := by simpa using List.find?_some hr
    obtain rfl := Option.some.inj h
    set ε := r.headD 0 with hε
    have h2 : ((ε : ℤ) : ZMod d) * ε = 1 := by
      rcases he with e | e <;> rw [e] <;> simp
    rw [Finset.sum_eq_single (-((ε : ZMod d) * rd r.tail ρ))]
    · simp only [Fr.at, List.forall_mem_map, rd_put, qs, List.map_map, Function.comp_def]
    · intro x _ hx
      rw [Fr.at, ite_eq_right, mul_zero]
      intro H
      have := H r hm
      rw [rd_cons] at this
      apply hx
      linear_combination (ε : ZMod d) * this - x * h2
    · intro H; exact absurd (Finset.mem_univ _) H
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    have hR : ∀ x : ZMod d, (∀ r ∈ S.R, rd r (x :: ρ) = 0) ↔ ∀ r ∈ S.R.map List.tail, rd r ρ = 0 := by
      intro x
      rw [List.forall_mem_map]
      refine forall₂_congr fun r hr => ?_
      rw [rd_cons, hc.1 r hr]; simp
    simp only [Fr.at, hR, qs_cons hc.2, List.forall_mem_cons]
    rw [← Finset.mul_sum]
    by_cases H : ∀ r ∈ S.R.map List.tail, rd r ρ = 0
    · simp only [ite_eq_left H, AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, sum_char]
      by_cases L : rd (lin S.Q) ρ = 0
      · rw [ite_eq_left L, ite_eq_left ⟨L, H⟩, sub_eq_add_neg, zpow_add₀ sq_ne, mul_assoc]
      · rw [ite_eq_right L, ite_eq_right fun h => L h.1]; simp
    · simp only [ite_eq_right H, Finset.sum_const_zero]
      rw [ite_eq_right fun h => H h.2, mul_zero, mul_zero]

/-! ## Nodes -/

/-- The product of two forms. -/
def Fr.and (S T : Fr) : Fr := ⟨S.e + T.e, S.R ++ T.R, S.Q ++ T.Q⟩

theorem at_and (S T : Fr) (ρ : List (ZMod d)) : (S.and T).at ρ = S.at ρ * T.at ρ := by
  simp only [Fr.at, Fr.and, List.forall_mem_append, qs, List.map_append, List.sum_append]
  rw [zpow_add₀ sq_ne]
  by_cases h : ∀ r ∈ S.R, rd r ρ = 0 <;> by_cases h' : ∀ r ∈ T.R, rd r ρ = 0
  · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h, ite_eq_left h', AddChar.map_add_eq_mul]; ring
  · rw [ite_eq_right fun H => h' H.2, ite_eq_right h']; ring
  · rw [ite_eq_right fun H => h H.1, ite_eq_right h]; ring
  · rw [ite_eq_right fun H => h H.1, ite_eq_right h]; ring

/-- The product of forms. -/
def prodF (l : List Fr) : Fr := l.foldr Fr.and ⟨0, [], []⟩

theorem at_prodF (l : List Fr) (ρ : List (ZMod d)) : (prodF l).at ρ = (l.map (Fr.at · ρ)).prod := by
  induction l with
  | nil => simp [prodF, Fr.at, qs]
  | cons S l ih => rw [prodF, List.foldr_cons, at_and, List.map_cons, List.prod_cons, ← ih]; rfl

/-- The labels `os` less the labels `is`. -/
def dif (os is : List ℕ) : Row :=
  os.foldr (fun o r => axpy 1 (unit o) r) (is.foldr (fun i r => axpy (-1) (unit i) r) [])

/-- A node without phases on the labels `os` and `is`. -/
def nF (k : Kind) (os is : List ℕ) : Fr :=
  match k, os, is with
  | .Z, os, is => match os ++ is with
    | [] => ⟨-2, [], []⟩
    | h :: t => ⟨0, t.map fun y => axpy (-1) (unit h) (unit y), []⟩
  | .X, os, is => ⟨os.length + is.length - 2, [dif os is], []⟩
  | .F, [o], [i] => ⟨1, [], [(unit o, unit i)]⟩
  | _, _, _ => ⟨0, [], []⟩

/-- The nodes that `nF` reads. -/
def okN (k : Kind) (os is : ℕ) : Bool :=
  match k with
  | .Z | .X => true
  | .F => decide (os = 1 ∧ is = 1)
  | _ => false

/-- The labels as numbers mod `d`. -/
abbrev cs (d : ℕ) (ρ : List ℕ) : List (ZMod d) := List.map (Nat.cast : ℕ → ZMod d) ρ

omit [NeZero d] in
theorem cs_getD (ρ : List ℕ) (i : ℕ) : (cs d ρ).getD i 0 = (ρ.getD i 0 : ZMod d) := by
  simp only [cs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ρ[i]? <;> simp

theorem fou_nat (o k : ℕ) : fou d o k = OW.sq d * ZMod.stdAddChar ((o : ZMod d) * (k : ZMod d)) := by
  rw [fou, om_pow, OW.sq, div_eq_mul_inv, mul_comm, Nat.cast_mul]

theorem fou_conj_nat (i k : ℕ) :
    (starRingEnd ℂ) (fou d i k) = OW.sq d * ZMod.stdAddChar (-(i : ZMod d) * (k : ZMod d)) := by
  have h1 : (starRingEnd ℂ) (OW.sq d) = OW.sq d := by rw [OW.sq, map_inv₀, Complex.conj_ofReal]
  rw [fou_nat, map_mul, h1, neg_mul, AddChar.map_neg_eq_conj]

theorem rd_dif (os is ρ : List ℕ) : rd (dif os is) (cs d ρ) =
    ((os.map fun o => (ρ.getD o 0 : ZMod d)).sum - (is.map fun i => (ρ.getD i 0 : ZMod d)).sum) := by
  have h : rd (is.foldr (fun i r => axpy (-1) (unit i) r) []) (cs d ρ) =
      -(is.map fun i => (ρ.getD i 0 : ZMod d)).sum := by
    induction is with
    | nil => simp
    | cons i is ih => rw [List.foldr_cons, rd_axpy, ih, rd_unit, cs_getD]; push_cast; simp
  induction os with
  | nil => rw [dif, List.foldr_nil, h]; simp
  | cons o os ih =>
    rw [dif, List.foldr_cons, rd_axpy, ← dif, ih, rd_unit, cs_getD]; push_cast; simp; ring

theorem prod_fou (l : List ℕ) (k : ℕ) : (l.map fun o => fou d o k).prod =
    OW.sq d ^ l.length * ZMod.stdAddChar ((l.map fun o : ℕ => (o : ZMod d)).sum * (k : ZMod d)) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.prod_cons, ih, fou_nat, List.map_cons, List.sum_cons, add_mul,
      AddChar.map_add_eq_mul, List.length_cons, pow_succ]; ring

theorem prod_conj (l : List ℕ) (k : ℕ) : (l.map fun i => (starRingEnd ℂ) (fou d i k)).prod =
    OW.sq d ^ l.length * ZMod.stdAddChar (-(l.map fun o : ℕ => (o : ZMod d)).sum * (k : ZMod d)) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.prod_cons, ih, fou_conj_nat, List.map_cons, List.sum_cons, neg_add,
      add_mul, AddChar.map_add_eq_mul, List.length_cons, pow_succ]; ring

variable {gs : List ℝ} {C : Cal}

theorem nF_val (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {k : Kind} {p : ℕ}
    (hp : C.tab.getD p [] = []) {os is : List ℕ} (hk : okN k os.length is.length = true)
    (ρ : List ℕ) (ho : ∀ x ∈ os, ρ.getD x 0 < d) (hi : ∀ x ∈ is, ρ.getD x 0 < d) :
    val (env C d gs) id ⟨k, os.map (ρ.getD · 0), is.map (ρ.getD · 0), 0, p⟩ =
      (nF k os is).at (cs d ρ) := by
  have hd : (env C d gs).dimv 0 = d := rfl
  have one : ∀ a, ex ((env C d gs).phase p a) = 1 := fun a => PW.phase_out hM hphi (by rw [hp]; exact Nat.zero_le _)
  cases k with
  | Z =>
    simp only [val, List.map_id, hd, nF, ← List.map_append]
    have hl : ∀ x ∈ os ++ is, ρ.getD x 0 < d := fun x hx => (List.mem_append.1 hx).elim (ho x) (hi x)
    cases h : os ++ is with
    | nil =>
      have := sq_sq (d := d)
      have h2 : (OW.sq d ^ (-2 : ℤ) : ℂ) = d := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
        exact (eq_inv_of_mul_eq_one_left (by linear_combination this)).symm
      simp [tZ, one, Fr.at, qs, h2]
    | cons a t =>
      rw [h] at hl
      rw [tZ, Finset.sum_eq_single (ρ.getD a 0)]
      · simp only [Fr.at, zpow_zero, one_mul, List.forall_mem_map, qs, List.map_nil, List.sum_nil,
          AddChar.map_zero_eq_one, one, List.map_cons, List.forall_mem_cons, true_and]
        refine if_congr (forall₂_congr fun y hy => ?_) rfl rfl
        rw [rd_axpy, rd_unit, rd_unit, cs_getD, cs_getD]
        have h1 := hl y (List.mem_cons_of_mem _ hy)
        have h2 := hl a List.mem_cons_self
        constructor
        · intro e; rw [e]; push_cast; ring
        · intro e
          have e : ((ρ.getD y 0 : ℕ) : ZMod d) = ((ρ.getD a 0 : ℕ) : ZMod d) := by
            push_cast at e; linear_combination e
          rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
      · intro b _ hb
        rw [ite_eq_right]
        intro H
        exact hb (H _ (by simp)).symm
      · intro H
        exact absurd (Finset.mem_range.2 (hl a List.mem_cons_self)) H
  | X =>
    simp only [val, List.map_id, hd, nF, tX, one, one_mul, prod_fou, prod_conj, List.length_map]
    rw [sum_zmod fun k => OW.sq d ^ os.length * ZMod.stdAddChar
      ((((os.map (ρ.getD · 0)).map fun o : ℕ => (o : ZMod d)).sum) * (k : ZMod d)) *
      (OW.sq d ^ is.length * ZMod.stdAddChar
        (-((is.map (ρ.getD · 0)).map fun o : ℕ => (o : ZMod d)).sum * (k : ZMod d)))]
    have key : ∀ x : ZMod d, OW.sq d ^ os.length * ZMod.stdAddChar
        ((((os.map (ρ.getD · 0)).map fun o : ℕ => (o : ZMod d)).sum) * ((x.val : ℕ) : ZMod d)) *
        (OW.sq d ^ is.length * ZMod.stdAddChar
          (-((is.map (ρ.getD · 0)).map fun o : ℕ => (o : ZMod d)).sum * ((x.val : ℕ) : ZMod d))) =
        OW.sq d ^ (os.length + is.length) * ZMod.stdAddChar (x * rd (dif os is) (cs d ρ)) := by
      intro x
      rw [ZMod.natCast_zmod_val, rd_dif, pow_add]
      simp only [List.map_map, Function.comp_def]
      rw [show ∀ a b : ZMod d, x * (a - b) = a * x + -b * x from fun a b => by ring,
        AddChar.map_add_eq_mul]
      ring
    simp only [key]
    rw [← Finset.mul_sum, sum_char]
    simp only [Fr.at, List.forall_mem_singleton, qs, List.map_nil, List.sum_nil,
      AddChar.map_zero_eq_one]
    by_cases h : rd (dif os is) (cs d ρ) = 0
    · rw [ite_eq_left h, ite_eq_left h, mul_one, sub_eq_add_neg, zpow_add₀ sq_ne]
      congr 1
    · rw [ite_eq_right h, ite_eq_right h]; simp
  | F =>
    match os, is, hk with
    | [o], [i], _ =>
      simp only [val, hd, nF, List.map_cons, List.map_nil, id, fou_nat, Fr.at, qs,
        List.sum_cons, List.sum_nil, rd_unit, cs_getD, add_zero, zpow_one]
      simp
    | [], _, h => simp [okN] at h
    | [_], [], h => simp [okN] at h
    | [_], _ :: _ :: _, h => simp [okN] at h
    | _ :: _ :: _, _, h => simp [okN] at h
  | _ => simp [okN] at hk

/-! ## Nodes with their inner wires summed -/

/-- Without the rows and the pairs that are 0. -/
def tidy (S : Fr) : Fr :=
  ⟨S.e, S.R.filter fun r => !r.all (· == 0),
    S.Q.filter fun q => !(q.1.all (· == 0) || q.2.all (· == 0))⟩

theorem at_tidy (S : Fr) (ρ : List (ZMod d)) : (tidy S).at ρ = S.at ρ := by
  have h1 : (∀ r ∈ (tidy S).R, rd r ρ = 0) ↔ ∀ r ∈ S.R, rd r ρ = 0 := by
    constructor
    · intro H r hr
      by_cases h : (r.all (· == 0)) = true
      · exact rd_all_zero ρ h
      · exact H r (List.mem_filter.2 ⟨hr, by simpa using h⟩)
    · exact fun H r hr => H r (List.mem_filter.1 hr).1
  have h2 : qs (tidy S).Q ρ = qs S.Q ρ := by
    simp only [tidy, qs]
    induction S.Q with
    | nil => rfl
    | cons q Q ih =>
      by_cases h : (q.1.all (· == 0) || q.2.all (· == 0)) = true
      · have h' : ¬ (!(q.1.all (· == 0) || q.2.all (· == 0))) = true := by rw [h]; decide
        rw [List.filter_cons, ite_eq_right h', ih, List.map_cons, List.sum_cons]
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · rw [rd_all_zero ρ h, zero_mul, zero_add]
        · rw [rd_all_zero ρ h, mul_zero, zero_add]
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons]
  simp only [Fr.at, h2]
  exact congrArg _ (if_congr h1 rfl rfl)

/-- The first `k` labels summed out. -/
def elimN : ℕ → Fr → Option Fr
  | 0, S => some (tidy S)
  | k + 1, S => (elim (tidy S)).bind (elimN k)

omit [NeZero d] in
theorem range_sum (f : ℕ → ℂ) : ∀ m : ℕ, ((List.range m).map f).sum = ∑ v ∈ range m, f v
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, range_sum f m, Finset.sum_range_succ]
    simp

omit [NeZero d] in
theorem swap_sum {α ι : Type} (s : Finset ι) (g : ι → α → ℂ) (l : List α) :
    ∑ v ∈ s, (l.map (g v)).sum = (l.map fun u => ∑ v ∈ s, g v u).sum := by
  induction l with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem elimN_spec : ∀ (k : ℕ) {S T : Fr}, elimN k S = some T → ∀ r : List ℕ,
    ((PW.Cs k d).map fun u => S.at (cs d (u ++ r))).sum = T.at (cs d r)
  | 0, S, T, h, r => by
    rw [elimN, Option.some.injEq] at h
    rw [← h, at_tidy]
    simp [PW.Cs, vecs]
  | k + 1, S, T, h, r => by
    obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have e : PW.Cs (k + 1) d = (List.range d).flatMap fun v => (PW.Cs k d).map (v :: ·) := rfl
    rw [e, sum_flatMap', range_sum, ← elimN_spec k h2 r]
    simp only [List.map_map]
    rw [swap_sum]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    rw [← elim_spec h1, sum_zmod]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [at_tidy]
    simp only [Function.comp_apply, List.cons_append, cs, List.map_cons, ZMod.natCast_zmod_val]

/-- The place of a source: the inner wires, the two cuts, the slots. -/
def ixA (w m : ℕ) : Src → ℕ
  | .u i => i
  | .a i => m + i
  | .z i => m + w + i
  | .s i => m + 2 * w + i

omit [NeZero d] in
theorem ixA_rd {w nb : ℕ} {u a z s v : List ℕ} (ha : a.length = w) (hz : z.length = w)
    (e : ∀ i < nb, s.getD i 0 = v.getD i 0) {x : Src} (h : PW.okS w nb u.length x = true) :
    (u ++ (a ++ z ++ v)).getD (ixA w u.length x) 0 = x.rd u a z s := by
  cases x with
  | u i =>
    have : i < u.length := of_decide_eq_true h
    rw [ixA, PW.getD_app, ite_eq_left this]; rfl
  | a i =>
    have : i < w := of_decide_eq_true h
    simp only [ixA, Src.rd, PW.getD_app, List.length_append, ha, hz]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 1; omega
  | z i =>
    have : i < w := of_decide_eq_true h
    simp only [ixA, Src.rd, PW.getD_app, List.length_append, ha, hz]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  | s i =>
    have : i < nb := of_decide_eq_true h
    simp only [ixA, Src.rd, PW.getD_app, List.length_append, ha, hz]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e i this]
    congr 1; omega

/-- The places of the legs of a node. -/
def legA (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w x : ℕ) (o : Bool)
    (n : ℕ) : List ℕ := (List.range n).map fun i => ixA w W.length (src F W A Z ⟨x, o, i⟩)

/-- The nodes `l` as one form. -/
def partF (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w : ℕ) (l : List DNode) :
    Fr := prodF (l.map fun x => nF x.kind (legA F W A Z w x.id true x.outs.length)
      (legA F W A Z w x.id false x.ins.length))

/-- The nodes `l` are read and have no phases, their legs in range. -/
def okA (C : Cal) (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w nb : ℕ)
    (l : List DNode) : Bool :=
  l.all fun x => decide (x.dim = 0) && okN x.kind x.outs.length x.ins.length &&
    decide (C.tab.getD x.ph [] = []) &&
    ((List.range x.outs.length).all fun i =>
      PW.okS w nb W.length (src F W A Z ⟨x.id, true, i⟩)) &&
    ((List.range x.ins.length).all fun i => PW.okS w nb W.length (src F W A Z ⟨x.id, false, i⟩))

theorem part_fr (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {F : FamDiagram} (hph : F.ph = [])
    {W : List (Port × Port)} {A Z : List Port} {w nb : ℕ} {l : List DNode}
    (h : okA C F W A Z w nb l = true) {T : Fr} (hT : elimN W.length (partF F W A Z w l) = some T)
    (n j : ℕ) {a c s v : List ℕ} (ha : a.length = w) (hc : c.length = w)
    (e : ∀ i < nb, s.getD i 0 = v.getD i 0) (hr : ∀ i < 2 * w + nb, (a ++ c ++ v).getD i 0 < d) :
    ((vecs (List.replicate W.length d)).map fun u =>
      ((l.map (nodeOf F n j (loc F W A Z u a c s))).map (val (env C d gs) id)).prod).sum =
      T.at (cs d (a ++ c ++ v)) := by
  rw [← elimN_spec _ hT]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨u1, u2⟩ := PW.vecs_rep hu
  rw [partF, at_prodF, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x hxl => ?_)
  have hn := List.all_eq_true.1 h x hxl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨hdim, hk⟩, hp⟩, ho⟩, hi⟩ := hn
  have rd : ∀ (o : Bool) (m : ℕ), ((List.range m).all fun i =>
      PW.okS w nb W.length (src F W A Z ⟨x.id, o, i⟩)) = true →
      ((List.range m).map fun i => loc F W A Z u a c s ⟨x.id, o, i⟩) =
        (legA F W A Z w x.id o m).map ((u ++ (a ++ c ++ v)).getD · 0) := by
    intro o m hm
    rw [legA, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := ixA_rd (u := u) (v := v) ha hc e (by rw [u1]; exact List.all_eq_true.1 hm i hi)
    rw [Function.comp_apply, ← u1, this, loc_src]
  have low : ∀ (o : Bool) (m : ℕ), ((List.range m).all fun i =>
      PW.okS w nb W.length (src F W A Z ⟨x.id, o, i⟩)) = true →
      ∀ y ∈ legA F W A Z w x.id o m, (u ++ (a ++ c ++ v)).getD y 0 < d := by
    intro o m hm y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have ok := List.all_eq_true.1 hm i hi
    have all : ∀ i < W.length + (2 * w + nb), (u ++ (a ++ c ++ v)).getD i 0 < d := by
      intro i hi
      rw [PW.getD_app]
      split_ifs with h'
      · exact u2 i (by omega)
      · exact hr _ (by omega)
    cases hs : src F W A Z ⟨x.id, o, i⟩ with
    | a k => rw [hs] at ok; have : k < w := of_decide_eq_true ok; exact all _ (by rw [ixA]; omega)
    | z k => rw [hs] at ok; have : k < w := of_decide_eq_true ok; exact all _ (by rw [ixA]; omega)
    | s k => rw [hs] at ok; have : k < nb := of_decide_eq_true ok; exact all _ (by rw [ixA]; omega)
    | u k => rw [hs] at ok; have : k < W.length := of_decide_eq_true ok; exact all _ (by rw [ixA]; omega)
  simp only [Function.comp_apply, nodeOf, hph, hdim, rd _ _ ho, rd _ _ hi]
  exact nF_val hM hphi hp (by simpa [legA] using hk) _ (low _ _ ho) (low _ _ hi)

end sound

/-! ## Integer matrices as rows -/

/-- `T + c A` for rows of rows. -/
def addL (c : ℤ) : List Row → List Row → List Row
  | [], T => T
  | A :: As, [] => axpy c A [] :: addL c As []
  | A :: As, T :: Ts => axpy c A T :: addL c As Ts

/-- The product of two matrices as rows. -/
def mulL (A B : List Row) : List Row := A.map fun r => comb r B

/-- The rows `A` as a matrix with `p` rows and `q` columns. -/
def toM (p q : ℕ) (A : List Row) : Matrix (Fin p) (Fin q) ℤ := fun i j => (A.getD i []).getD j 0

theorem getD_nil (j : ℕ) : ([] : Row).getD j 0 = 0 := by simp

theorem getD_axpy (c : ℤ) : ∀ (r t : Row) (j : ℕ),
    (axpy c r t).getD j 0 = t.getD j 0 + c * r.getD j 0
  | [], t, j => by simp [axpy]
  | r :: rs, [], 0 => by simp [axpy]
  | r :: rs, [], j + 1 => by
    have := getD_axpy c rs [] j
    simpa [axpy] using this
  | r :: rs, t :: ts, 0 => by simp [axpy]
  | r :: rs, t :: ts, j + 1 => by
    have := getD_axpy c rs ts j
    simpa [axpy] using this

theorem getD_addL (c : ℤ) : ∀ (A T : List Row) (i j : ℕ), ((addL c A T).getD i []).getD j 0 =
    (T.getD i []).getD j 0 + c * (A.getD i []).getD j 0
  | [], T, i, j => by simp [addL]
  | A :: As, [], 0, j => (getD_axpy c A [] j).trans (by simp)
  | A :: As, [], i + 1, j => by
    have := getD_addL c As [] i j
    simpa [addL] using this
  | A :: As, T :: Ts, 0, j => getD_axpy c A T j
  | A :: As, T :: Ts, i + 1, j => by
    have := getD_addL c As Ts i j
    simpa [addL] using this

theorem toM_addL (p q : ℕ) (c : ℤ) (A T : List Row) :
    toM p q (addL c A T) = toM p q T + c • toM p q A := by
  ext i j
  simp only [toM, getD_addL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem getD_comb (j : ℕ) : ∀ (u : Row) (B : List Row) (w : ℕ), B.length ≤ w →
    (comb u B).getD j 0 = ∑ k : Fin w, u.getD k 0 * (B.getD k []).getD j 0
  | [], B, w, _ => by simp [comb]
  | _ :: _, [], w, _ => by simp [comb]
  | c :: u, b :: B, 0, h => by simp at h
  | c :: u, b :: B, w + 1, h => by
    rw [comb, getD_axpy, getD_comb j u B w (by simpa using h), Fin.sum_univ_succ]
    simp [add_comm]

theorem toM_mulL {p w q : ℕ} (A : List Row) {B : List Row} (h : B.length ≤ w) :
    toM p q (mulL A B) = toM p w A * toM w q B := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [toM, mulL]
  rw [← getD_comb j _ B w h]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases A[(i : ℕ)]? <;> simp [comb]

/-- The unit matrix. -/
def idL (w : ℕ) : List Row := (List.range w).map unit

theorem getD_unit (i j : ℕ) : (unit i).getD j 0 = if i = j then 1 else 0 := by
  rw [unit, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right (by omega), List.getElem?_append_right (by simpa using h.le)]
    simp only [List.length_replicate]
    obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
    rw [hk]; rfl
  · simp
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simpa using h)]
    simp [h]

theorem toM_idL (w : ℕ) : toM w w (idL w) = 1 := by
  ext i j
  have : (idL w).getD i [] = unit i := by simp [idL, List.getD_eq_getElem?_getD]
  rw [toM, this, getD_unit, Matrix.one_apply]
  exact if_congr (by rw [Fin.ext_iff]) rfl rfl

/-- `N M^k`. -/
def powL (M : List Row) : ℕ → List Row → List Row
  | 0, N => N
  | k + 1, N => powL M k (mulL N M)

theorem toM_powL {w : ℕ} {M : List Row} (h : M.length ≤ w) : ∀ (k : ℕ) (N : List Row),
    toM w w (powL M k N) = toM w w N * toM w w M ^ k
  | 0, N => by simp [powL]
  | k + 1, N => by rw [powL, toM_powL h k, toM_mulL N h, pow_succ', Matrix.mul_assoc]

theorem powL_len (M : List Row) : ∀ (k : ℕ) (N : List Row), (powL M k N).length = N.length
  | 0, N => rfl
  | k + 1, N => by rw [powL, powL_len M k, mulL, List.length_map]

/-- Whether two matrices agree on `p` rows. -/
def eqM (p : ℕ) (A B : List Row) : Bool :=
  (List.range p).all fun i => eqr (A.getD i []) (B.getD i [])

theorem getD_all_zero {r : Row} (h : (r.all (· == 0)) = true) (j : ℕ) : r.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : r[j]? with
  | none => rfl
  | some x => simpa using List.all_eq_true.1 h x (List.mem_of_getElem? e)

theorem eqM_spec {p : ℕ} {A B : List Row} (h : eqM p A B = true) (q : ℕ) :
    toM p q A = toM p q B := by
  ext i j
  have := getD_all_zero (List.all_eq_true.1 h i (List.mem_range.2 i.2)) j
  rw [getD_axpy] at this
  simp only [toM]
  linarith

/-- The sum of the matrices `A` times the numbers `c`. -/
def comboL : List ℤ → List (List Row) → List Row
  | c :: cs, A :: As => addL c A (comboL cs As)
  | _, _ => []

theorem toM_nil (p q : ℕ) : toM p q [] = 0 := by ext i j; simp [toM]

theorem toM_comboL (p q : ℕ) (g : ℕ → List Row) : ∀ (c : List ℤ) (s : ℕ),
    toM p q (comboL c ((List.range' s c.length).map g)) =
      ∑ i ∈ range c.length, c.getD i 0 • toM p q (g (s + i))
  | [], s => by simp [comboL, toM_nil]
  | c :: cs, s => by
    rw [List.length_cons, List.range'_succ, List.map_cons, comboL, toM_addL,
      toM_comboL p q g cs (s + 1), Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show s + 1 + i = s + (i + 1) by omega]

/-! ## A recurrence of the copies -/

/-- A sequence with a recurrence whose first terms are 0. -/
theorem rec_zero {p q : ℕ} {D : ℤ} (hD : D ≠ 0) (c : ℕ → ℤ) (m : ℕ) (f : ℕ → Matrix (Fin p) (Fin q) ℤ)
    (h : ∀ k, D • f (m + k) = ∑ i ∈ range m, c i • f (i + k)) (h0 : ∀ i < m, f i = 0) (n : ℕ) :
    f n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < m
    · exact h0 n hn
    · have := h (n - m)
      rw [show m + (n - m) = n by omega, Finset.sum_eq_zero fun i hi => by
        rw [ih _ (by have := Finset.mem_range.1 hi; omega), smul_zero]] at this
      exact (smul_eq_zero.1 this).resolve_left hD

/-- A side read as matrices: the copies `c = M a` with `s^e`, the outside `a = E c + B x` and
`G c + H x = 0` with `s^o`; `U`, `V`, `X`, `Y` turn the rows into each other. -/
structure Sd where
  w : ℕ
  e : ℤ := 0
  o : ℤ := 0
  M : List Row := []
  E : List Row := []
  B : List Row := []
  G : List Row := []
  H : List Row := []
  U : List Row := []
  V : List Row := []
  X : List Row := []
  Y : List Row := []

/-- `N + N E N`. -/
def Sd.thru (s : Sd) (N : List Row) : List Row := addL 1 (mulL N (mulL s.E N)) N

/-- The rows on the slots when the copies are `N`. -/
def Sd.K (s : Sd) (N : List Row) : List Row := addL 1 (mulL s.G (mulL (s.thru N) s.B)) s.H

/-- The sizes of the matrices. -/
def Sd.fits (s : Sd) : Bool := decide (s.M.length ≤ s.w ∧ s.E.length ≤ s.w ∧ s.B.length ≤ s.w) &&
  s.M.all (fun r => decide (r.length ≤ s.w)) && s.E.all (fun r => decide (r.length ≤ s.w)) &&
  s.G.all (fun r => decide (r.length ≤ s.w))

/-- `M^b`, `M^(a+b)`, ... -/
def Sd.at (s : Sd) (a b i : ℕ) : List Row := powL s.M (a * i + b) (idL s.w)

/-- The recurrence `c` with the leading number `D` for the copies. -/
def Sd.rcr (s : Sd) (a b : ℕ) (D : ℤ) (c : List ℤ) : Bool :=
  let l := (List.range' 0 c.length).map (s.at a b)
  let P := fun N => mulL N (mulL s.E N)
  let z := s.at a b c.length
  eqM s.w (comboL c l) (addL D z []) && eqM s.w (comboL c (l.map P)) (addL D (P z) [])

section powers

variable (s : Sd) (a b : ℕ)

/-- The copies as a matrix. -/
def Sd.N (n : ℕ) : Matrix (Fin s.w) (Fin s.w) ℤ := toM s.w s.w s.M ^ (a * n + b)

/-- The matrix on the slots at the count `n`. -/
def Sd.KM (p nb n : ℕ) : Matrix (Fin p) (Fin nb) ℤ :=
  toM p s.w s.G * ((s.N a b n + s.N a b n * toM s.w s.w s.E * s.N a b n) * toM s.w nb s.B) +
    toM p nb s.H

variable {s a b}

theorem at_len (i : ℕ) : (s.at a b i).length = s.w := by
  rw [Sd.at, powL_len, idL, List.length_map, List.length_range]

theorem toM_at (h : s.fits = true) (i : ℕ) : toM s.w s.w (s.at a b i) = s.N a b i := by
  simp only [Sd.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Sd.at, toM_powL h.1.1.1.1, toM_idL, Matrix.one_mul]; rfl

theorem toM_P (h : s.fits = true) (i : ℕ) :
    toM s.w s.w (mulL (s.at a b i) (mulL s.E (s.at a b i))) =
      s.N a b i * toM s.w s.w s.E * s.N a b i := by
  have h' := h
  simp only [Sd.fits, Bool.and_eq_true, decide_eq_true_eq] at h'
  rw [toM_mulL (w := s.w) _ (by rw [mulL, List.length_map]; exact h'.1.1.1.2.1),
    toM_mulL (w := s.w) _ (at_len i).le, toM_at h, Matrix.mul_assoc]

theorem toM_K (h : s.fits = true) (p nb i : ℕ) :
    toM p nb (s.K (s.at a b i)) = s.KM a b p nb i := by
  have h' := h
  simp only [Sd.fits, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hl : ∀ (A B : List Row), A.length ≤ B.length → (addL 1 A B).length = B.length := by
    intro A
    induction A with
    | nil => intro B _; rfl
    | cons A As ih =>
      intro B hB
      cases B with
      | nil => simp at hB
      | cons B Bs => rw [addL, List.length_cons, ih Bs (by simpa using hB), List.length_cons]
  have e : (s.thru (s.at a b i)).length ≤ s.w := by
    rw [Sd.thru, hl _ _ (by rw [mulL, List.length_map]), at_len]
  rw [Sd.K, toM_addL, one_smul, toM_mulL (w := s.w) _ (by rw [mulL, List.length_map]; exact e),
    toM_mulL (w := s.w) _ h'.1.1.1.2.2, Sd.thru, toM_addL, one_smul, toM_P h, toM_at h, Sd.KM,
    add_comm]

theorem N_add (i k : ℕ) : s.N a b (i + k) = toM s.w s.w s.M ^ (a * k) * s.N a b i := by
  rw [Sd.N, Sd.N, ← pow_add]; congr 1; ring

theorem N_add' (i k : ℕ) : s.N a b (i + k) = s.N a b i * toM s.w s.w s.M ^ (a * k) := by
  rw [Sd.N, Sd.N, ← pow_add]; congr 1; ring

variable {D : ℤ} {c : List ℤ}

theorem rec_N (h : s.fits = true) (hr : s.rcr a b D c = true) (k : ℕ) :
    D • s.N a b (c.length + k) = ∑ i ∈ range c.length, c.getD i 0 • s.N a b (i + k) := by
  rw [Sd.rcr, Bool.and_eq_true] at hr
  have := eqM_spec hr.1 s.w
  rw [toM_comboL, toM_addL, toM_nil, zero_add, toM_at h] at this
  rw [N_add', ← Matrix.smul_mul, ← this, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.zero_add, toM_at h, N_add', Matrix.smul_mul]

theorem rec_P (h : s.fits = true) (hr : s.rcr a b D c = true) (k : ℕ) :
    D • (s.N a b (c.length + k) * toM s.w s.w s.E * s.N a b (c.length + k)) =
      ∑ i ∈ range c.length, c.getD i 0 • (s.N a b (i + k) * toM s.w s.w s.E * s.N a b (i + k)) := by
  rw [Sd.rcr, Bool.and_eq_true] at hr
  have := eqM_spec hr.2 s.w
  rw [List.map_map, toM_comboL, toM_addL, toM_nil, zero_add, toM_P h] at this
  have e : ∀ i, s.N a b (i + k) * toM s.w s.w s.E * s.N a b (i + k) = toM s.w s.w s.M ^ (a * k) *
      (s.N a b i * toM s.w s.w s.E * s.N a b i) * toM s.w s.w s.M ^ (a * k) := by
    intro i
    conv_lhs => lhs; rw [N_add]
    rw [N_add']
    simp only [Matrix.mul_assoc]
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← this, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.zero_add, Function.comp_apply, toM_P h, e, Matrix.mul_smul, Matrix.smul_mul]

theorem rec_K (h : s.fits = true) (hr : s.rcr a b D c = true)
    (hc : ∑ i ∈ range c.length, c.getD i 0 = D) (p nb k : ℕ) :
    D • s.KM a b p nb (c.length + k) = ∑ i ∈ range c.length, c.getD i 0 • s.KM a b p nb (i + k) := by
  simp only [Sd.KM, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc]
  congr 1
  have : D • (s.N a b (c.length + k) + s.N a b (c.length + k) * toM s.w s.w s.E *
      s.N a b (c.length + k)) = ∑ i ∈ range c.length, c.getD i 0 • (s.N a b (i + k) +
        s.N a b (i + k) * toM s.w s.w s.E * s.N a b (i + k)) := by
    simp only [smul_add, Finset.sum_add_distrib, rec_N h hr, rec_P h hr]
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, this, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul]

theorem rec_E (h : s.fits = true) (hr : s.rcr a b D c = true) (k : ℕ) :
    D • (toM s.w s.w s.E * s.N a b (c.length + k) * toM s.w s.w s.E) =
      ∑ i ∈ range c.length, c.getD i 0 • (toM s.w s.w s.E * s.N a b (i + k) * toM s.w s.w s.E) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, rec_N h hr, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

end powers

/-- The two sides at the first counts, and their recurrence. -/
def agreeS (p : ℕ) (l r : Sd) (cl cr : Cn) (D : ℤ) (c : List ℤ) : Bool :=
  l.fits && r.fits && decide (D ≠ 0 ∧ c.sum = D) && l.rcr cl.a cl.b D c && r.rcr cr.a cr.b D c &&
  (List.range c.length).all fun i =>
    let N := l.at cl.a cl.b i
    let N' := r.at cr.a cr.b i
    eqM p (l.K N) (r.K N') && eqM l.w (mulL (mulL l.E N) l.E) [] &&
      eqM r.w (mulL (mulL r.E N') r.E) []

/-- At every count the open legs of a side are not fed back, and the sides have the same rows. -/
theorem agreeS_spec {p nb : ℕ} {l r : Sd} {cl cr : Cn} {D : ℤ} {c : List ℤ}
    (h : agreeS p l r cl cr D c = true) (n : ℕ) :
    toM l.w l.w l.E * l.N cl.a cl.b n * toM l.w l.w l.E = 0 ∧
      toM r.w r.w r.E * r.N cr.a cr.b n * toM r.w r.w r.E = 0 ∧
      l.KM cl.a cl.b p nb n = r.KM cr.a cr.b p nb n := by
  simp only [agreeS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hD, hs⟩, h3⟩, h4⟩, h5⟩ := h
  have hc : ∑ i ∈ range c.length, c.getD i 0 = D := by
    rw [← hs, Finset.sum_range]
    simp
  have lens : ∀ {s : Sd}, s.fits = true → s.E.length ≤ s.w := fun h => by
    simp only [Sd.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2.1
  have at0 := fun i (hi : i < c.length) => List.all_eq_true.1 h5 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at at0
  refine ⟨rec_zero hD _ _ (fun n => toM l.w l.w l.E * l.N cl.a cl.b n * toM l.w l.w l.E)
      (rec_E h1 h3) (fun i hi => ?_) n,
    rec_zero hD _ _ (fun n => toM r.w r.w r.E * r.N cr.a cr.b n * toM r.w r.w r.E)
      (rec_E h2 h4) (fun i hi => ?_) n, sub_eq_zero.1 ?_⟩
  · have := eqM_spec (at0 i hi).1.2 l.w
    rwa [toM_nil, toM_mulL (w := l.w) _ (lens h1), toM_mulL (w := l.w) _ (at_len i).le,
      toM_at h1] at this
  · have := eqM_spec (at0 i hi).2 r.w
    rwa [toM_nil, toM_mulL (w := r.w) _ (lens h2), toM_mulL (w := r.w) _ (at_len i).le,
      toM_at h2] at this
  · refine rec_zero hD (fun i => c.getD i 0) c.length
      (fun n => l.KM cl.a cl.b p nb n - r.KM cr.a cr.b p nb n) (fun k => ?_) (fun i hi => ?_) n
    · simp only [smul_sub, Finset.sum_sub_distrib, rec_K h1 h3 hc, rec_K h2 h4 hc]
    · have := eqM_spec (at0 i hi).1.1 nb
      rw [toM_K h1, toM_K h2] at this
      rw [this, sub_self]

/-! ## The value of a side -/

/-- The rows `c - M a` over the cuts `a`, `c` of `w` wires. -/
def refT (w : ℕ) (M : List Row) : List Row :=
  (List.range w).map fun i => axpy (-1) (M.getD i []) (unit (w + i))

/-- The row `r` after `s` labels. -/
def sh (s : ℕ) (r : Row) : Row := List.replicate s 0 ++ r

/-- The rows `a - E c - B x` and `G c + H x` over `a`, `c` and the slots `x`. -/
def refO (w p : ℕ) (E B G H : List Row) : List Row :=
  ((List.range w).map fun i => axpy (-1) (sh w (E.getD i [])) (axpy (-1) (sh (w + w) (B.getD i []))
    (unit i))) ++
  (List.range p).map fun i => axpy 1 (sh w (G.getD i [])) (sh (w + w) (H.getD i []))

/-- Whether the rows `R` and `R'` are combinations of each other. -/
def same (U V R R' : List Row) : Bool := imp U R R' && imp V R' R

/-- Whether the form of a copy is `s^e` where `c = M a`. -/
def Sd.okT (s : Sd) (T : Fr) : Bool :=
  decide (T.e = s.e ∧ T.Q = []) && same s.U s.V T.R (refT s.w s.M)

/-- Whether the form of the outside is `s^o` where `a = E c + B x` and `G c + H x = 0`. -/
def Sd.okO (s : Sd) (p : ℕ) (T : Fr) : Bool :=
  decide (T.e = s.o ∧ T.Q = []) && same s.X s.Y T.R (refO s.w p s.E s.B s.G s.H)

section sides

variable {d : ℕ}

/-- The labels as a vector. -/
def vec (d w : ℕ) (a : List ℕ) : Fin w → ZMod d := fun i => (a.getD i 0 : ZMod d)

/-- A matrix modulo `d`. -/
abbrev mz (d : ℕ) {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℤ) : Matrix (Fin p) (Fin q) (ZMod d) :=
  A.map (Int.castRingHom (ZMod d))

theorem rd_dot : ∀ (a : List ℕ) (r : Row) (w : ℕ), a.length = w →
    rd r (cs d a) = ∑ j : Fin w, ((r.getD j 0 : ℤ) : ZMod d) * vec d w a j
  | [], r, w, h => by subst h; simp [cs]
  | x :: a, r, 0, h => by simp at h
  | x :: a, r, w + 1, h => by
    rw [cs, List.map_cons, rd_cons, Fin.sum_univ_succ, ← cs, rd_dot a r.tail w (by simpa using h)]
    cases r <;> simp [vec]

theorem rd_row {p w : ℕ} (A : List Row) {a : List ℕ} (h : a.length = w) (i : Fin p) :
    rd (A.getD i []) (cs d a) = (mz d (toM p w A)).mulVec (vec d w a) i := by
  rw [rd_dot a _ w h]; rfl

theorem rd_low {R : Type} [CommRing R] : ∀ (r : Row) (ρ ρ' : List R), r.length ≤ ρ.length →
    rd r (ρ ++ ρ') = rd r ρ
  | [], ρ, ρ', _ => by simp
  | c :: r, [], ρ', h => by simp at h
  | c :: r, x :: ρ, ρ', h => by
    rw [List.cons_append, rd, rd, rd_low r ρ ρ' (by simpa using h)]

theorem rd_sh {R : Type} [CommRing R] (r : Row) (ρ ρ' : List R) :
    rd (sh ρ.length r) (ρ ++ ρ') = rd r ρ' := by
  rw [sh, rd_append _ _ _ _ (by simp), rd_all_zero _ (by simp), zero_add]

theorem cs_append (a b : List ℕ) : cs d (a ++ b) = cs d a ++ cs d b := List.map_append

theorem cs_length (a : List ℕ) : (cs d a).length = a.length := List.length_map ..

theorem getD_len {w : ℕ} {A : List Row} (h : (A.all fun r => decide (r.length ≤ w)) = true)
    (i : ℕ) : (A.getD i []).length ≤ w := by
  rw [List.getD_eq_getElem?_getD]
  cases e : A[i]? with
  | none => simp
  | some r => exact of_decide_eq_true (List.all_eq_true.1 h r (List.mem_of_getElem? e))

theorem rd_at (a : List ℕ) (i : ℕ) (b : List ℕ) (h : i < a.length) :
    rd (unit i) (cs d (a ++ b)) = (a.getD i 0 : ZMod d) := by
  rw [rd_unit, cs_getD, PW.getD_app, ite_eq_left h]

theorem refT_spec {w : ℕ} {M : List Row} (hM : (M.all fun r => decide (r.length ≤ w)) = true)
    {a c : List ℕ} (ha : a.length = w) (hc : c.length = w) :
    (∀ r ∈ refT w M, rd r (cs d (a ++ c)) = 0) ↔
      vec d w c = (mz d (toM w w M)).mulVec (vec d w a) := by
  have key : ∀ i : Fin w, rd (axpy (-1) (M.getD i []) (unit (w + i))) (cs d (a ++ c)) =
      vec d w c i - (mz d (toM w w M)).mulVec (vec d w a) i := by
    intro i
    rw [rd_axpy, cs_append, rd_low (M.getD i []) _ _ (by rw [cs_length, ha]; exact getD_len hM i),
      rd_row M ha, ← cs_append, rd_unit, cs_getD, PW.getD_app, ite_eq_right (by omega), ha,
      Nat.add_sub_cancel_left]
    simp only [vec]; push_cast; ring
  constructor
  · intro H
    funext i
    have := H _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩)
    rw [key] at this
    exact sub_eq_zero.1 this
  · intro H r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have := key ⟨i, List.mem_range.1 hi⟩
    rw [H, sub_self] at this
    exact this

theorem refO_spec {w p nb : ℕ} {E B G H : List Row}
    (hE : (E.all fun r => decide (r.length ≤ w)) = true)
    (hG : (G.all fun r => decide (r.length ≤ w)) = true)
    {a c x : List ℕ} (ha : a.length = w) (hc : c.length = w) (hx : x.length = nb) :
    (∀ r ∈ refO w p E B G H, rd r (cs d (a ++ c ++ x)) = 0) ↔
      vec d w a = (mz d (toM w w E)).mulVec (vec d w c) + (mz d (toM w nb B)).mulVec (vec d nb x) ∧
      (mz d (toM p w G)).mulVec (vec d w c) + (mz d (toM p nb H)).mulVec (vec d nb x) = 0 := by
  have s1 : ∀ r : Row, r.length ≤ w → rd (sh w r) (cs d (a ++ c ++ x)) = rd r (cs d c) := by
    intro r hr
    have := rd_sh r (cs d a) (cs d c ++ cs d x)
    rw [cs_length, ha] at this
    rw [List.append_assoc, cs_append, cs_append, this, rd_low _ _ _ (by rw [cs_length, hc]; exact hr)]
  have s2 : ∀ r : Row, rd (sh (w + w) r) (cs d (a ++ c ++ x)) = rd r (cs d x) := by
    intro r
    have := rd_sh r (cs d (a ++ c)) (cs d x)
    rw [cs_length, List.length_append, ha, hc] at this
    rw [cs_append, this]
  have k1 : ∀ i : Fin w, rd (axpy (-1) (sh w (E.getD i [])) (axpy (-1) (sh (w + w) (B.getD i []))
      (unit i))) (cs d (a ++ c ++ x)) = vec d w a i - ((mz d (toM w w E)).mulVec (vec d w c) +
        (mz d (toM w nb B)).mulVec (vec d nb x)) i := by
    intro i
    rw [rd_axpy, rd_axpy, s1 _ (getD_len hE i), s2, rd_row E hc, rd_row B hx, List.append_assoc,
      rd_at _ _ _ (by omega), Pi.add_apply]
    simp only [vec]; push_cast; ring
  have k2 : ∀ i : Fin p, rd (axpy 1 (sh w (G.getD i [])) (sh (w + w) (H.getD i [])))
      (cs d (a ++ c ++ x)) = ((mz d (toM p w G)).mulVec (vec d w c) +
        (mz d (toM p nb H)).mulVec (vec d nb x)) i := by
    intro i
    rw [rd_axpy, s1 _ (getD_len hG i), s2, rd_row G hc, rd_row H hx, Pi.add_apply]
    push_cast; ring
  rw [refO, List.forall_mem_append]
  refine and_congr ⟨fun K => ?_, fun K r hr => ?_⟩ ⟨fun K => ?_, fun K r hr => ?_⟩
  · funext i
    have := K _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩)
    rw [k1] at this
    exact sub_eq_zero.1 this
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have := k1 ⟨i, List.mem_range.1 hi⟩
    rw [K, sub_self] at this
    exact this
  · funext i
    have := K _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩)
    rw [k2] at this
    exact this
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have := k2 ⟨i, List.mem_range.1 hi⟩
    rw [K] at this
    exact this

theorem same_spec {U V R R' : List Row} (h : same U V R R' = true) (ρ : List (ZMod d)) :
    (∀ r ∈ R, rd r ρ = 0) ↔ ∀ r ∈ R', rd r ρ = 0 := by
  rw [same, Bool.and_eq_true] at h
  exact ⟨imp_spec h.1, imp_spec h.2⟩

variable [NeZero d]

theorem okT_spec {s : Sd} (hf : s.fits = true) {T : Fr} (h : s.okT T = true) {a c : List ℕ}
    (ha : a.length = s.w) (hc : c.length = s.w) : T.at (cs d (a ++ c)) = OW.sq d ^ s.e *
      if vec d s.w c = (mz d (toM s.w s.w s.M)).mulVec (vec d s.w a) then 1 else 0 := by
  simp only [Sd.fits, Bool.and_eq_true] at hf
  simp only [Sd.okT, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Fr.at, h.1.1, h.1.2, qs, List.map_nil, List.sum_nil, AddChar.map_zero_eq_one]
  exact congrArg _ (if_congr ((same_spec h.2 _).trans (refT_spec hf.1.1.2 ha hc)) rfl rfl)

theorem okO_spec {s : Sd} (hf : s.fits = true) {p nb : ℕ} {T : Fr} (h : s.okO p T = true)
    {a c x : List ℕ} (ha : a.length = s.w) (hc : c.length = s.w) (hx : x.length = nb) :
    T.at (cs d (a ++ c ++ x)) = OW.sq d ^ s.o *
      if vec d s.w a = (mz d (toM s.w s.w s.E)).mulVec (vec d s.w c) +
          (mz d (toM s.w nb s.B)).mulVec (vec d nb x) ∧
        (mz d (toM p s.w s.G)).mulVec (vec d s.w c) +
          (mz d (toM p nb s.H)).mulVec (vec d nb x) = 0 then 1 else 0 := by
  simp only [Sd.fits, Bool.and_eq_true] at hf
  simp only [Sd.okO, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Fr.at, h.1.1, h.1.2, qs, List.map_nil, List.sum_nil, AddChar.map_zero_eq_one]
  exact congrArg _ (if_congr ((same_spec h.2 _).trans (refO_spec hf.1.2 hf.2 ha hc hx)) rfl rfl)

theorem vec_sum : ∀ (w : ℕ) (g : (Fin w → ZMod d) → ℂ),
    ((PW.Cs w d).map fun b => g (vec d w b)).sum = ∑ y, g y
  | 0, g => by
    simp only [PW.Cs, List.replicate_zero, vecs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  | w + 1, g => by
    have e : PW.Cs (w + 1) d = (List.range d).flatMap fun v => (PW.Cs w d).map (v :: ·) := rfl
    have c : ∀ (v : ℕ) (b : List ℕ), vec d (w + 1) (v :: b) =
        (Fin.cons (v : ZMod d) (vec d w b) : Fin (w + 1) → ZMod d) := by
      intro v b
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [vec]
    rw [e, sum_flatMap', range_sum, sum_zmod,
      ← (Fin.consEquiv fun _ : Fin (w + 1) => ZMod d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [List.map_map]
    simp only [Function.comp_def, c, ZMod.natCast_zmod_val]
    exact vec_sum w fun y => g (Fin.cons x y)

theorem sum_pick {w : ℕ} (v : Fin w → ZMod d) (g : (Fin w → ZMod d) → ℂ) :
    ((PW.Cs w d).map fun b => (if vec d w b = v then 1 else 0) * g (vec d w b)).sum = g v := by
  rw [vec_sum w fun y => (if y = v then 1 else 0) * g y]
  simp

/-- The copies as a power of the matrix. -/
theorem prodL_lin {w : ℕ} {e : ℤ} {M : Matrix (Fin w) (Fin w) (ZMod d)} {S : ℕ → PW.V}
    (hS : ∀ j, ∀ a ∈ PW.Cs w d, ∀ c ∈ PW.Cs w d, S j a c = OW.sq d ^ e *
      if vec d w c = M.mulVec (vec d w a) then 1 else 0) (n : ℕ) {a c : List ℕ}
    (ha : a ∈ PW.Cs w d) (hc : c ∈ PW.Cs w d) : prodL (PW.Cs w d) S n a c =
      OW.sq d ^ (e * n) * if vec d w c = (M ^ n).mulVec (vec d w a) then 1 else 0 := by
  induction n generalizing c with
  | zero =>
    have : a = c ↔ vec d w c = vec d w a := by
      constructor
      · rintro rfl; rfl
      · intro H
        obtain ⟨a1, a2⟩ := PW.vecs_rep ha
        obtain ⟨c1, c2⟩ := PW.vecs_rep hc
        refine List.ext_getElem (by rw [a1, c1]) fun i h1 h2 => ?_
        have := congrFun H ⟨i, by omega⟩
        simp only [vec] at this
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (c2 i (by omega)),
          Nat.mod_eq_of_lt (a2 i (by omega)), List.getD_eq_getElem _ _ h1,
          List.getD_eq_getElem _ _ h2] at this
        exact this.symm
    rw [prodL, pow_zero, Matrix.one_mulVec]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul]
    exact if_congr this rfl rfl
  | succ n ih =>
    rw [prodL]
    have : ∀ b ∈ PW.Cs w d, prodL (PW.Cs w d) S n a b * S n b c = OW.sq d ^ (e * (n + 1 : ℕ)) *
        ((if vec d w b = (M ^ n).mulVec (vec d w a) then 1 else 0) *
          if vec d w c = M.mulVec (vec d w b) then 1 else 0) := by
      intro b hb
      rw [ih hb, hS n b hb c hc]
      push_cast
      rw [mul_add, mul_one, zpow_add₀ sq_ne]; ring
    rw [List.map_congr_left this, List.sum_map_mul_left,
      sum_pick _ fun y => if vec d w c = M.mulVec y then 1 else 0, Matrix.mulVec_mulVec, ← pow_succ']

omit [NeZero d] in
theorem and_ite (P Q : Prop) [Decidable P] [Decidable Q] : (if P ∧ Q then (1 : ℂ) else 0) =
    (if P then 1 else 0) * if Q then 1 else 0 := by
  by_cases P <;> by_cases Q <;> simp [*]

/-- The outside around the copies `c = N a`. -/
theorem outside {w p nb : ℕ} {N E : Matrix (Fin w) (Fin w) (ZMod d)}
    {B : Matrix (Fin w) (Fin nb) (ZMod d)} {G : Matrix (Fin p) (Fin w) (ZMod d)}
    {H : Matrix (Fin p) (Fin nb) (ZMod d)} (h0 : E * N * E = 0) (x : Fin nb → ZMod d) :
    ((PW.Cs w d).map fun a => ((PW.Cs w d).map fun c =>
      (if vec d w a = E.mulVec (vec d w c) + B.mulVec x ∧ G.mulVec (vec d w c) + H.mulVec x = 0
        then (1 : ℂ) else 0) * if vec d w c = N.mulVec (vec d w a) then 1 else 0).sum).sum =
      if (G * ((N + N * E * N) * B) + H).mulVec x = 0 then 1 else 0 := by
  have h1 : ∀ a : List ℕ, ((PW.Cs w d).map fun c =>
      (if vec d w a = E.mulVec (vec d w c) + B.mulVec x ∧ G.mulVec (vec d w c) + H.mulVec x = 0
        then (1 : ℂ) else 0) * if vec d w c = N.mulVec (vec d w a) then 1 else 0).sum =
      (if vec d w a = (B + E * N * B).mulVec x then 1 else 0) *
        if (G * N).mulVec (vec d w a) + H.mulVec x = 0 then 1 else 0 := by
    intro a
    simp only [mul_comm _ (ite (vec d w _ = N.mulVec (vec d w a)) (1 : ℂ) 0)]
    rw [sum_pick (N.mulVec (vec d w a)) fun y => if vec d w a = E.mulVec y + B.mulVec x ∧
      G.mulVec y + H.mulVec x = 0 then (1 : ℂ) else 0]
    have e : vec d w a = E.mulVec (N.mulVec (vec d w a)) + B.mulVec x ↔
        vec d w a = (B + E * N * B).mulVec x := by
      rw [Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec x (E * N) B]
      constructor <;> intro K
      · have := congrArg (E * N).mulVec K
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h0, Matrix.zero_mul,
          Matrix.zero_mulVec, zero_add] at this
        rw [this] at K
        rw [K, add_comm]
      · have := congrArg (E * N).mulVec K
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec _ (E * N) (E * N), ← Matrix.mul_assoc, h0,
          Matrix.zero_mul, Matrix.zero_mulVec, add_zero] at this
        rw [this, add_comm]
        exact K
    rw [and_ite]
    exact congrArg₂ (· * ·) (if_congr e rfl rfl) (if_congr (by rw [Matrix.mulVec_mulVec]) rfl rfl)
  simp only [h1]
  rw [sum_pick ((B + E * N * B).mulVec x) fun y => if (G * N).mulVec y + H.mulVec x = 0
    then (1 : ℂ) else 0]
  refine if_congr ?_ rfl rfl
  rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
  have : G * N * (B + E * N * B) = G * ((N + N * E * N) * B) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [this]

end sides

/-! ## Families -/

/-- `F` has one dimension, no open leg in a copy and only nodes that are read, and its nodes are the
matrices of `s` over `p` rows. -/
def okFA (C : Cal) (F : FamDiagram) (s : Sd) (p : ℕ) : Bool :=
  okA C F (wiresOf F true) (F.links.map (·.l2)) (F.links.map (·.l1)) F.links.length 0
    (nodesOf F true) &&
  okA C F (wiresOf F false) (F.links.map (·.e2)) (F.links.map (·.e1)) F.links.length
    F.base.bnd.length (nodesOf F false) &&
  (F.base.wires.all fun w => decide (F.base.portDim w.1 = 0)) &&
  (F.links.all fun l => decide (F.base.portDim l.l1 = 0)) &&
  (F.base.bnd.all fun p => decide (F.base.portDim p = 0) && !F.base.boxed p.node) &&
  decide (s.w = F.links.length) && s.fits &&
  ((elimN (wiresOf F true).length (partF F (wiresOf F true) (F.links.map (·.l2))
    (F.links.map (·.l1)) F.links.length (nodesOf F true))).any s.okT) &&
  (elimN (wiresOf F false).length (partF F (wiresOf F false) (F.links.map (·.e2))
    (F.links.map (·.e1)) F.links.length (nodesOf F false))).any (s.okO p)

/-- What a checked family must satisfy. -/
structure FitA (C : Cal) (F : FamDiagram) (s : Sd) (p : ℕ) : Prop where
  plain : Plain F
  ph : F.ph = []
  ok : okFA C F s p = true
  slots : ∀ n, (F.base.SL fun _ => n) = (List.range F.base.bnd.length).map fun i => (i, [])

/-- `s^k`. -/
def sp (k : ℤ) : El := [([0, k], [1])]

/-- Whether the numbers `a / a'` times `s^i` and `b / b'` times `s^j` are equal. -/
def eqs (phi : List ℤ) (a : El × ℕ) (i : ℤ) (b : El × ℕ) (j : ℤ) : Bool :=
  decide (0 < a.2 ∧ 0 < b.2) && isZ phi (add (scl b.2 (mul phi a.1 (sp i)))
    (scl (-(a.2 : ℤ)) (mul phi b.1 (sp j))))

/-- The scalars of the two sides with their powers of `s`: at the count 0 and per count. -/
def agreeC (phi : List ℤ) (l r : Sd) (cl cr : Cn) : Bool :=
  eqs phi cl.g0 (l.o + l.e * cl.b) cr.g0 (r.o + r.e * cr.b) &&
    eqs phi cl.g1 (l.e * cl.a) cr.g1 (r.e * cr.a)

section family

variable {d : ℕ} [NeZero d] {gs : List ℝ} {C : Cal}

omit [NeZero d] in
theorem any_some {o : Option Fr} {q : Fr → Bool} (h : o.any q = true) :
    ∃ T, o = some T ∧ q T = true := by
  cases o with
  | none => simp at h
  | some T => exact ⟨T, rfl, h⟩

theorem ev_sp (k : ℤ) : ev (om C.M) (vals d gs) (sp k) = OW.sq d ^ k := by
  simp [sp, ev, cvz, vals, xs, mono]

theorem eqs_spec (hphi : cvz (om C.M) C.phi = 0) {a b : El × ℕ} {i j : ℤ}
    (h : eqs C.phi a i b j = true) :
    ev (om C.M) (vals d gs) a.1 / a.2 * OW.sq d ^ i =
      ev (om C.M) (vals d gs) b.1 / b.2 * OW.sq d ^ j := by
  rw [eqs, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx : ∀ x ∈ vals d gs, x ≠ 0 := xs_ne ex_ne'
  have := ev_isZ (xs := vals d gs) hphi h.2
  rw [ev_add, ev_scl, ev_scl, ev_mul hphi hx, ev_mul hphi hx, ev_sp, ev_sp] at this
  have ha : (a.2 : ℂ) ≠ 0 := by exact_mod_cast h.1.1.ne'
  have hb : (b.2 : ℂ) ≠ 0 := by exact_mod_cast h.1.2.ne'
  push_cast at this
  field_simp
  linear_combination this

/-- The entry of an expanded family from its matrices. -/
theorem eval_aff (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {F : FamDiagram} {s : Sd} {p : ℕ}
    (hF : FitA C F s p) (n : ℕ) (h0 : toM s.w s.w s.E * toM s.w s.w s.M ^ n * toM s.w s.w s.E = 0)
    {σ : ℕ → ℕ} (hσ : ∀ i < F.base.bnd.length, σ i < d) :
    (F.famExpand n).eval (env C d gs) σ = OW.sq d ^ (s.o + s.e * n) *
      if (mz d (toM p s.w s.G * ((toM s.w s.w s.M ^ n + toM s.w s.w s.M ^ n * toM s.w s.w s.E *
        toM s.w s.w s.M ^ n) * toM s.w F.base.bnd.length s.B) +
          toM p F.base.bnd.length s.H)).mulVec
            (vec d F.base.bnd.length ((List.range F.base.bnd.length).map σ)) = 0
      then 1 else 0 := by
  have ok := hF.ok
  simp only [okFA, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := ok
  obtain ⟨T, t1, t2⟩ := any_some h8
  obtain ⟨O, o1, o2⟩ := any_some h9
  have hd : (env C d gs).dimv 0 = d := rfl
  have hwd : ∀ s, wd F (env C d gs) s = List.replicate (wiresOf F s).length d := fun s =>
    PW.map_rep fun w hw => by
      rw [of_decide_eq_true (List.all_eq_true.1 h3 w (mem_wiresOf.1 hw).1), hd]
  have hcd : cd F (env C d gs) = List.replicate F.links.length d :=
    PW.map_rep fun l hl => by rw [of_decide_eq_true (List.all_eq_true.1 h4 l hl), hd]
  have hb : ∀ i < F.base.bnd.length, F.base.boxed (F.base.bnd.getD i Port.dflt).node = false := by
    intro i hi
    have := List.all_eq_true.1 h5 _ (List.getElem_mem hi)
    rw [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [List.getD_eq_getElem _ _ hi]
    exact this.2
  have xlen : ((List.range F.base.bnd.length).map σ).length = F.base.bnd.length := by simp
  have xat : ∀ i < F.base.bnd.length, ((List.range F.base.bnd.length).map σ).getD i 0 = σ i := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have xmem : (List.range F.base.bnd.length).map σ ∈ PW.Cs F.base.bnd.length d :=
    mem_vecs' _ _ (by simp) fun i hi => by
      rw [List.length_replicate] at hi
      rw [xat i hi]
      simpa [List.getD_eq_getElem?_getD, hi] using hσ i hi
  have pos : ∀ i < F.base.bnd.length, posn F n i 0 = i := by
    intro i hi
    rw [posn, hF.slots, List.findIdx_eq (by simpa using hi)]
    refine ⟨by simp, fun j hj => ?_⟩
    have : ¬ j = i := by omega
    simp [this]
  have slot : ∀ i < F.base.bnd.length, (slotV F n σ false 0).getD i 0 =
      ((List.range F.base.bnd.length).map σ).getD i 0 := by
    intro i hi
    rw [xat i hi, slotV]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    have := hb i hi
    rw [List.getD_eq_getElem?_getD] at this
    rw [ite_eq_left this, pos i hi]
  rw [← h6] at h1 h2 t1 o1 hcd
  have hstep : ∀ j, ∀ a ∈ PW.Cs s.w d, ∀ c ∈ PW.Cs s.w d, stepV F (env C d gs) n σ j a c =
      OW.sq d ^ s.e * if vec d s.w c = (mz d (toM s.w s.w s.M)).mulVec (vec d s.w a)
        then 1 else 0 := by
    intro j a ha c hc
    obtain ⟨l1, l2⟩ := PW.app_low ha hc
    have := part_fr (gs := gs) (d := d) hM hphi hF.ph h1 t1 n j (v := []) (s := slotV F n σ true j)
      (PW.vecs_rep ha).1 (PW.vecs_rep hc).1 (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun i hi => by rw [List.append_nil]; exact l2 i (by omega))
    rw [List.append_nil, okT_spec h7 t2 (PW.vecs_rep ha).1 (PW.vecs_rep hc).1] at this
    rw [stepV, hwd]
    exact this
  have hN : mz d (toM s.w s.w s.E) * mz d (toM s.w s.w s.M) ^ n * mz d (toM s.w s.w s.E) = 0 := by
    have := congrArg (mz d) h0
    simpa only [mz, Matrix.map_mul, Matrix.map_pow, Matrix.map_zero _ (map_zero _)] using this
  rw [entry hF.plain, hcd]
  have term : ∀ a ∈ PW.Cs s.w d, ∀ c ∈ PW.Cs s.w d, outV F (env C d gs) n σ a c *
      prodL (PW.Cs s.w d) (stepV F (env C d gs) n σ) n a c = OW.sq d ^ (s.o + s.e * n) *
      ((if vec d s.w a = (mz d (toM s.w s.w s.E)).mulVec (vec d s.w c) +
          (mz d (toM s.w F.base.bnd.length s.B)).mulVec
            (vec d F.base.bnd.length ((List.range F.base.bnd.length).map σ)) ∧
        (mz d (toM p s.w s.G)).mulVec (vec d s.w c) + (mz d (toM p F.base.bnd.length s.H)).mulVec
          (vec d F.base.bnd.length ((List.range F.base.bnd.length).map σ)) = 0
        then 1 else 0) *
        if vec d s.w c = (mz d (toM s.w s.w s.M) ^ n).mulVec (vec d s.w a) then 1 else 0) := by
    intro a ha c hc
    obtain ⟨l1, l2⟩ := PW.app_low ha hc
    obtain ⟨k1, k2⟩ := PW.app_low (j := s.w + s.w) (a := a ++ c)
      (mem_vecs' _ _ (by simp [l1]) fun i hi => by
        rw [List.length_replicate] at hi
        simpa [List.getD_eq_getElem?_getD, hi] using l2 i hi) xmem
    have := part_fr (gs := gs) (d := d) hM hphi hF.ph h2 o1 n 0 (s := slotV F n σ false 0)
      (PW.vecs_rep ha).1 (PW.vecs_rep hc).1 slot (fun i hi => k2 i (by omega))
    rw [okO_spec h7 o2 (PW.vecs_rep ha).1 (PW.vecs_rep hc).1 xlen] at this
    rw [prodL_lin hstep n ha hc, outV, hwd, zpow_add₀ sq_ne]
    refine (congrArg (· * _) this).trans ?_
    ring
  trans ((PW.Cs s.w d).map fun a => ((PW.Cs s.w d).map fun c => outV F (env C d gs) n σ a c *
      prodL (PW.Cs s.w d) (stepV F (env C d gs) n σ) n a c).sum).sum
  · rfl
  rw [List.map_congr_left fun a ha => congrArg List.sum (List.map_congr_left fun c hc =>
    term a ha c hc)]
  simp only [List.sum_map_mul_left]
  rw [outside hN]
  simp only [mz, Matrix.map_mul, Matrix.map_pow, Matrix.map_add _ (map_add _)]

/-- Two families of integer linear nodes are equal at every dimension and every count when their
matrices pass `agreeS` and their scalars `agreeC`. -/
theorem open_affine {C : Cal} (gs : List ℝ) {f g : List ℤ} {ps : List ℕ}
    (hC : phiOK C.M C.phi f g ps = true) {FL FR : FamDiagram} {l r : Sd} {p : ℕ}
    (hl : FitA C FL l p) (hr : FitA C FR r p) (hn : FL.base.bnd.length = FR.base.bnd.length)
    {cl cr : Cn} {D : ℤ} {c : List ℤ} (h : agreeS p l r cl cr D c = true)
    (hs : agreeC C.phi l r cl cr = true) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  obtain ⟨hM, hphi⟩ := phi_zero hC
  have : NeZero d := ⟨by omega⟩
  have dims : ∀ {F : FamDiagram} {s : Sd}, FitA C F s p → ∀ k,
      (F.famExpand k).bdims = List.replicate F.base.bnd.length 0 := by
    intro F s hF k
    have ok := hF.ok
    simp only [okFA, Bool.and_eq_true] at ok
    rw [bdims_eq hF.plain, hF.slots, List.map_map]
    refine (PW.map_rep (c := 0) fun i hi => ?_).trans (by simp)
    have hi' := List.mem_range.1 hi
    have := List.all_eq_true.1 ok.1.1.1.1.2 _ (List.getElem_mem hi')
    rw [Bool.and_eq_true] at this
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ hi']
    exact of_decide_eq_true this.1
  refine ⟨by rw [dims hl, dims hr, hn], fun σ hσ => ?_⟩
  have low : ∀ i < FL.base.bnd.length, σ i < d := by
    intro i hi
    have hlen : (FL.famExpand (cl.a * n + cl.b)).bnd.length = FL.base.bnd.length := by
      have := congrArg List.length (dims hl (cl.a * n + cl.b))
      simpa [Diagram.bdims] using this
    have := hσ i (by rw [hlen]; exact hi)
    rw [dims hl] at this
    have e : (List.replicate FL.base.bnd.length 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rwa [e] at this
  obtain ⟨z1, z2, k⟩ := agreeS_spec (nb := FL.base.bnd.length) h n
  rw [agreeC, Bool.and_eq_true] at hs
  have g0 := eqs_spec (d := d) (gs := gs) hphi hs.1
  have g1 := eqs_spec (d := d) (gs := gs) hphi hs.2
  rw [eval_aff hM hphi hl _ z1 low, eval_aff hM hphi hr _ z2 (by rw [← hn]; exact low), ← hn]
  have k' := k
  simp only [Sd.KM, Sd.N] at k'
  rw [k', ← mul_assoc, ← mul_assoc]
  congr 1
  have pw : ∀ (s : Sd) (c : Cn), sca C d gs c n * OW.sq d ^ (s.o + s.e * ((c.a * n + c.b : ℕ) : ℤ)) =
      ev (om C.M) (vals d gs) c.g0.1 / c.g0.2 * OW.sq d ^ (s.o + s.e * c.b) *
        (ev (om C.M) (vals d gs) c.g1.1 / c.g1.2 * OW.sq d ^ (s.e * c.a)) ^ n := by
    intro s c
    rw [sca, mul_pow, ← zpow_natCast (OW.sq d ^ (s.e * c.a)), ← zpow_mul,
      show s.o + s.e * ((c.a * n + c.b : ℕ) : ℤ) = (s.o + s.e * c.b) + s.e * c.a * n by
        push_cast; ring, zpow_add₀ sq_ne (s.o + s.e * c.b)]
    ring
  rw [pw, pw, g0, g1]

end family

end AF
