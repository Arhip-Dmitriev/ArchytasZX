/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck

/-!
# Reading with open sizes

The reader asks whether a size is zero, whether a level is below a dimension and whether a divisor is
surely not zero. `readV` answers from the expression and a lower bound of it, `P` the names that are
positive, and asks the reader's own test otherwise. `readC_ofV`: what `readV` reads, `readC` reads.
-/

namespace ArchytasZX.Read

/-! ## Lower bounds -/

/-- A lower bound of the value, the names in `P` being at least 1. -/
def Ex.lb (P : List ℕ) : Ex → ℕ
  | num n => n
  | var c => if P.any (Nat.beq c) then 1 else 0
  | add a b => a.lb P + b.lb P
  | mul a b => a.lb P * b.lb P
  | pow a b => if Nat.blt 0 (a.lb P) then a.lb P ^ b.lb P else 0
  | sub a b => match b with
    | num k => a.lb P - k
    | _ => 0
  | _ => 0

/-- The names in `P` have positive values in `ps`. -/
def Pos (P : List ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ c v, P.any (Nat.beq c) = true → ps.lookup c = some v → 0 < v

theorem Ex.lb_le {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) :
    ∀ (e : Ex) (x : ℕ), e.nat ps = some x → e.lb P ≤ x
  | num n, x, h => by simp only [Ex.nat, Option.some.injEq] at h; exact h.le
  | var c, x, h => by
    simp only [Ex.lb]
    split_ifs with hc
    · exact hP c x hc h
    · exact Nat.zero_le _
  | add a b, z, h => by
    simp only [Ex.nat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact Nat.add_le_add (a.lb_le hP x hx) (b.lb_le hP y hy)
  | mul a b, z, h => by
    simp only [Ex.nat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact Nat.mul_le_mul (a.lb_le hP x hx) (b.lb_le hP y hy)
  | pow a b, z, h => by
    simp only [Ex.nat, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, hz⟩ := h
    split_ifs at hz with h0
    simp only [Option.some.injEq] at hz
    subst hz
    simp only [Ex.lb]
    split_ifs
    · exact (Nat.pow_le_pow_left (a.lb_le hP x hx) _).trans
        (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (b.lb_le hP y hy))
    · exact Nat.zero_le _
  | neg _, _, _ => Nat.zero_le _
  | call _ _, _, _ => Nat.zero_le _
  | sub a b, z, h => by
    cases b with
    | num k =>
      simp only [Ex.nat, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hz⟩ := h
      obtain rfl := Option.some.inj hy
      split_ifs at hz with h0
      obtain rfl := Option.some.inj hz
      exact Nat.sub_le_sub_right (a.lb_le hP x hx) _
    | _ => exact Nat.zero_le _
  | div _ _, _, _ => Nat.zero_le _

/-- `nat` with the base of a power bounded in place of compared with 0. -/
def Ex.natV (P : List ℕ) (ps : List (ℕ × ℕ)) : Ex → Option ℕ
  | num n => some n
  | var c => ps.lookup c
  | add a b => (a.natV P ps).bind fun x => (b.natV P ps).map (x + ·)
  | sub a b => (a.natV P ps).bind fun x => (b.natV P ps).bind fun y => if y ≤ x then some (x - y) else none
  | mul a b => (a.natV P ps).bind fun x => (b.natV P ps).map (x * ·)
  | pow a b => (a.natV P ps).bind fun x => (b.natV P ps).bind fun y =>
      if Nat.blt 0 (a.lb P) then some (x ^ y) else if x = 0 then none else some (x ^ y)
  | _ => none

theorem Ex.natV_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) :
    ∀ e : Ex, e.natV P ps = e.nat ps
  | num _ => rfl
  | var _ => rfl
  | neg _ => rfl
  | call _ _ => rfl
  | div _ _ => rfl
  | add a b => by simp only [Ex.natV, Ex.nat, a.natV_eq hP, b.natV_eq hP]
  | sub a b => by simp only [Ex.natV, Ex.nat, a.natV_eq hP, b.natV_eq hP]
  | mul a b => by simp only [Ex.natV, Ex.nat, a.natV_eq hP, b.natV_eq hP]
  | pow a b => by
    simp only [Ex.natV, Ex.nat, a.natV_eq hP, b.natV_eq hP]
    cases ha : a.nat ps with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      by_cases h0 : Nat.blt 0 (a.lb P) = true
      · have hx : x ≠ 0 := by
          have h1 := a.lb_le hP x ha
          have h2 : 0 < a.lb P := by simpa using h0
          omega
        simp only [if_pos h0, if_neg hx]
      · simp only [if_neg h0]

/-- `c` stays a name when values are put for names, the level being `lv`. -/
def kept (lv c : ℕ) : Bool := Nat.beq c lv || Nat.beq c 28777 || Nat.beq c 73

/-- A whole number once values are put for names. -/
def Ex.arith (P : List ℕ) (lv : ℕ) : Ex → Bool
  | num _ => true
  | var c => !kept lv c
  | add a b | mul a b => a.arith P lv && b.arith P lv
  | pow a b => a.arith P lv && b.arith P lv && Nat.blt 0 (a.lb P)
  | sub a b => a.arith P lv && match b with
    | num k => Nat.ble k (a.lb P)
    | _ => false
  | _ => false

theorem kept_iff (lv c : ℕ) :
    (c = lv ∨ c = code ['p', 'i'] ∨ c = code ['I']) ↔ kept lv c = true := by
  have h1 : code ['p', 'i'] = 28777 := by decide
  have h2 : code ['I'] = 73 := by decide
  simp only [kept, h1, h2, Bool.or_eq_true, Nat.beq_eq, or_assoc]

theorem Ex.put_var {ps : List (ℕ × ℕ)} {lv c : ℕ} {e : Ex} (h : (var c).put ps lv = some e) :
    kept lv c = true ∧ e = var c ∨ kept lv c = false ∧ ∃ v, ps.lookup c = some v ∧ e = num v := by
  simp only [Ex.put, kept_iff] at h
  split_ifs at h with hk
  · exact .inl ⟨hk, (Option.some.inj h).symm⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨by simpa using hk, v, hv, rfl⟩

theorem Ex.arith_nat {P : List ℕ} {ps : List (ℕ × ℕ)} {lv : ℕ} (hP : Pos P ps) :
    ∀ (e e' : Ex), e.arith P lv = true → e.put ps lv = some e' →
      ∃ x, e'.nat [] = some x ∧ e.lb P ≤ x
  | num n, e', _, h => by
    simp only [Ex.put, Option.some.injEq] at h
    subst h
    exact ⟨n, rfl, le_rfl⟩
  | var c, e', ha, h => by
    rcases Ex.put_var h with ⟨hk, _⟩ | ⟨_, v, hv, rfl⟩
    · simp [Ex.arith, hk] at ha
    · exact ⟨v, rfl, Ex.lb_le hP (var c) v hv⟩
  | add a b, e', ha, h => by
    simp only [Ex.arith, Bool.and_eq_true] at ha
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    obtain ⟨x, hx, lx⟩ := a.arith_nat hP a' ha.1 h1
    obtain ⟨y, hy, ly⟩ := b.arith_nat hP b' ha.2 h2
    exact ⟨x + y, by simp [Ex.nat, hx, hy], Nat.add_le_add lx ly⟩
  | mul a b, e', ha, h => by
    simp only [Ex.arith, Bool.and_eq_true] at ha
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    obtain ⟨x, hx, lx⟩ := a.arith_nat hP a' ha.1 h1
    obtain ⟨y, hy, ly⟩ := b.arith_nat hP b' ha.2 h2
    exact ⟨x * y, by simp [Ex.nat, hx, hy], Nat.mul_le_mul lx ly⟩
  | pow a b, e', ha, h => by
    simp only [Ex.arith, Bool.and_eq_true] at ha
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    obtain ⟨x, hx, lx⟩ := a.arith_nat hP a' ha.1.1 h1
    obtain ⟨y, hy, ly⟩ := b.arith_nat hP b' ha.1.2 h2
    have h0 : 0 < a.lb P := by simpa using ha.2
    have hx0 : x ≠ 0 := (h0.trans_le lx).ne'
    refine ⟨x ^ y, by simp [Ex.nat, hx, hy, hx0], ?_⟩
    simp only [Ex.lb, ha.2, if_true]
    exact (Nat.pow_le_pow_left lx _).trans (Nat.pow_le_pow_right (h0.trans_le lx) ly)
  | neg _, _, ha, _ => absurd ha Bool.false_ne_true
  | call _ _, _, ha, _ => absurd ha Bool.false_ne_true
  | sub a b, e', ha, h => by
    cases b with
    | num k =>
      simp only [Ex.arith, Bool.and_eq_true] at ha
      simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', h1, b', h2, rfl⟩ := h
      obtain rfl := Option.some.inj h2
      obtain ⟨x, hx, lx⟩ := a.arith_nat hP a' ha.1 h1
      have hk : k ≤ a.lb P := Nat.le_of_ble_eq_true ha.2
      exact ⟨x - k, by simp [Ex.nat, hx, hk.trans lx], Nat.sub_le_sub_right lx _⟩
    | _ => simp [Ex.arith] at ha
  | div _ _, _, ha, _ => absurd ha Bool.false_ne_true

/-- `nz` once values are put for names. -/
def Ex.nzV (P : List ℕ) (lv : ℕ) : Ex → Bool
  | num n => Nat.blt 0 n
  | var c => Nat.beq c 28777 || Nat.beq c 73 || !Nat.beq c lv && P.any (Nat.beq c)
  | neg a => a.nzV P lv
  | call f a => Nat.beq f (code ['e', 'x', 'p']) || a.nzV P lv
  | add a b => (add a b).arith P lv && Nat.blt 0 ((add a b).lb P)
  | sub a b => (sub a b).arith P lv && Nat.blt 0 ((sub a b).lb P)
  | mul a b | div a b => a.nzV P lv && b.nzV P lv
  | pow a _ => a.nzV P lv

theorem Ex.put_call {ps : List (ℕ × ℕ)} {lv f : ℕ} {a e : Ex}
    (h : (call f a).put ps lv = some e) : ∃ a', a.put ps lv = some a' ∧ e = call f a' := by
  simp only [Ex.put] at h
  split_ifs at h
  obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a', h1, rfl⟩

theorem Ex.nz_put {P : List ℕ} {ps : List (ℕ × ℕ)} {lv : ℕ} (hP : Pos P ps) :
    ∀ (e e' : Ex), e.nzV P lv = true → e.put ps lv = some e' → e'.nz = true
  | num n, e', hz, h => by
    simp only [Ex.put, Option.some.injEq] at h
    subst h
    exact hz
  | var c, e', hz, h => by
    rcases Ex.put_var h with ⟨hk, rfl⟩ | ⟨hk, v, hv, rfl⟩
    · have h1 : code ['p', 'i'] = 28777 := by decide
      have h2 : code ['I'] = 73 := by decide
      simp only [kept, Bool.or_eq_true, Nat.beq_eq] at hk
      simp only [Ex.nzV, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hz
      simp only [Ex.nz, h1, h2, Bool.or_eq_true, Nat.beq_eq]
      rcases hz with (hz | hz) | ⟨hz, _⟩
      · exact .inl hz
      · exact .inr hz
      · have : c ≠ lv := fun h => by simp [h] at hz
        tauto
    · simp only [kept, Bool.or_eq_false_iff] at hk
      simp only [Ex.nzV, hk.1.2, hk.2, Bool.false_or, Bool.and_eq_true] at hz
      have := hP c v hz.2 hv
      simpa [Ex.nz, Ex.nat] using this
  | neg a, e', hz, h => by
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact a.nz_put hP a' hz h1
  | call f a, e', hz, h => by
    obtain ⟨a', h1, rfl⟩ := Ex.put_call h
    simp only [Ex.nzV, Bool.or_eq_true] at hz
    simp only [Ex.nz, Bool.or_eq_true]
    exact hz.imp_right fun hz => a.nz_put hP a' hz h1
  | add a b, e', hz, h => by
    simp only [Ex.nzV, Bool.and_eq_true] at hz
    obtain ⟨x, hx, lx⟩ := (add a b).arith_nat hP e' hz.1 h
    have h0 : 0 < (add a b).lb P := by simpa using hz.2
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.nz, hx]
    simpa using h0.trans_le lx
  | sub a b, e', hz, h => by
    simp only [Ex.nzV, Bool.and_eq_true] at hz
    obtain ⟨x, hx, lx⟩ := (sub a b).arith_nat hP e' hz.1 h
    have h0 : 0 < (sub a b).lb P := by simpa using hz.2
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.nz, hx]
    simpa using h0.trans_le lx
  | mul a b, e', hz, h => by
    simp only [Ex.nzV, Bool.and_eq_true] at hz
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.nz, a.nz_put hP a' hz.1 h1, b.nz_put hP b' hz.2 h2, Bool.and_self]
  | div a b, e', hz, h => by
    simp only [Ex.nzV, Bool.and_eq_true] at hz
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.nz, a.nz_put hP a' hz.1 h1, b.nz_put hP b' hz.2 h2, Bool.and_self]
  | pow a b, e', hz, h => by
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    exact a.nz_put hP a' hz h1

/-- `safe` once values are put for names. -/
def Ex.safeV (P : List ℕ) (lv : ℕ) : Ex → Bool
  | num _ | var _ => true
  | neg a | call _ a => a.safeV P lv
  | add a b | sub a b | mul a b => a.safeV P lv && b.safeV P lv
  | div a b => a.safeV P lv && b.safeV P lv && b.nzV P lv
  | pow a b => a.safeV P lv && b.safeV P lv && (a.nzV P lv || b.arith P lv)

theorem Ex.safe_put {P : List ℕ} {ps : List (ℕ × ℕ)} {lv : ℕ} (hP : Pos P ps) :
    ∀ (e e' : Ex), e.safeV P lv = true → e.put ps lv = some e' → e'.safe = true
  | num n, e', _, h => by
    simp only [Ex.put, Option.some.injEq] at h
    subst h; rfl
  | var c, e', _, h => by
    rcases Ex.put_var h with ⟨_, rfl⟩ | ⟨_, v, _, rfl⟩ <;> rfl
  | neg a, e', hs, h => by
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact a.safe_put hP a' hs h1
  | call f a, e', hs, h => by
    obtain ⟨a', h1, rfl⟩ := Ex.put_call h
    exact a.safe_put hP a' hs h1
  | add a b, e', hs, h | sub a b, e', hs, h | mul a b, e', hs, h => by
    simp only [Ex.safeV, Bool.and_eq_true] at hs
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.safe, a.safe_put hP a' hs.1 h1, b.safe_put hP b' hs.2 h2, Bool.and_self]
  | div a b, e', hs, h => by
    simp only [Ex.safeV, Bool.and_eq_true] at hs
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.safe, a.safe_put hP a' hs.1.1 h1, b.safe_put hP b' hs.1.2 h2,
      b.nz_put hP b' hs.2 h2, Bool.and_self]
  | pow a b, e', hs, h => by
    simp only [Ex.safeV, Bool.and_eq_true, Bool.or_eq_true] at hs
    simp only [Ex.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    simp only [Ex.safe, a.safe_put hP a' hs.1.1 h1, b.safe_put hP b' hs.1.2 h2, Bool.and_self,
      Bool.true_and, Bool.or_eq_true]
    rcases hs.2 with hz | hz
    · exact .inl (a.nz_put hP a' hz h1)
    · obtain ⟨x, hx, _⟩ := b.arith_nat hP b' hz h2
      exact .inr (by simp [hx])

/-- `close` by `safeV`. -/
def closeV (P : List ℕ) (ps : List (ℕ × ℕ)) (lv : ℕ) (e : Ex) : Option Ex :=
  if e.safeV P lv then e.put ps lv else e.close ps lv

theorem closeV_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) :
    closeV P ps = fun lv e => e.close ps lv := by
  funext lv e
  unfold closeV
  split_ifs with h
  · unfold Ex.close
    cases hp : e.put ps lv with
    | none => rfl
    | some e' => simp [Option.filter, Ex.safe_put hP e e' h hp]
  · rfl

/-! ## The reader with its tests as arguments -/

/-- `entries` with `C` for `close`. -/
def entriesG (C : ℕ → Ex → Option Ex) (ps : List (ℕ × ℕ)) (m : ℕ) : ℕ → List Tok → Option (List (Tok × Ex))
  | f + 1, .w c s n :: .p 58 :: r => match expr m 0 none r with
    | some (e, [.p 125]) => if Nat.beq s 0 || name c && (ps.lookup c).isNone then (C c e).map fun e => [(.w c s n, e)] else none
    | some (e, .p 44 :: r) => if Nat.beq s 0 then (C c e).bind fun e =>
      (entriesG C ps m f r).bind fun es => match es with
        | (.w _ 0 k, _) :: _ => if Nat.blt n k then some ((.w c s n, e) :: es) else none
        | _ => none else none
    | _ => none
  | _, _ => none

theorem entriesG_eq : ∀ (ps : List (ℕ × ℕ)) (m : ℕ),
    entriesG (fun lv e => e.close ps lv) ps m = entries ps m := krfl

/-- `spider` with `z` for the test for dimension 0, `t` for that of a level, `C` for `close`. -/
def spiderG (z : Bool) (t : ℕ → Bool) (C : ℕ → Ex → Option Ex) (ps : List (ℕ × ℕ)) (g : ℕ) (k : Kind) (a b d : ℕ) (r : List Tok) : Option Src :=
  if z || Nat.beq (a + b) 0 then none else
  match r with
  | [] => some { nodes := [⟨g, k, d, 0, List.replicate b d, List.replicate a d⟩] }
  | .w c _ _ :: .p 123 :: r => (entriesG C ps (2 * r.length + 2) (r.length + 1) r).bind fun es =>
      if es.any fun e => match e.1 with | .w _ 0 n => Nat.beq n 0 || t n | _ => false
        then none else
      let n (k : Kind) : Src :=
        { nodes := [⟨g, k, d, 4 * g, List.replicate b d, List.replicate a d⟩], phases := [(g, es)],
          dims := [(g, d)] }
      if Nat.beq c (code ['p', 'h', 'a', 's', 'e']) && decide (k = .Z ∨ k = .X) then
        if es.all fun e => e.2.real && match e.1 with | .w c s _ => Nat.beq s 0 || e.2.zero c | _ => false
          then some (n k) else none
      else if Nat.beq c (code ['w', 'e', 'i', 'g', 'h', 't']) && decide (k = .Z) then some (n .ZW)
      else none
  | _ => none

theorem spiderG_eq : ∀ (ps : List (ℕ × ℕ)) (g : ℕ) (k : Kind) (a b d : ℕ) (r : List Tok),
    spiderG (Nat.beq d 0) (Nat.ble d) (fun lv e => e.close ps lv) ps g k a b d r =
      spider ps g k a b d r := krfl

/-- Whether the value `d` of `e` is 0. -/
def zeroV (P : List ℕ) (e : Ex) (d : ℕ) : Bool := if Nat.blt 0 (e.lb P) then false else Nat.beq d 0

/-- `spider` on the dimension `d`, the value of `e`. -/
def spiderV (P : List ℕ) (ps : List (ℕ × ℕ)) (e : Ex) (g : ℕ) (k : Kind) (a b d : ℕ) (r : List Tok) :
    Option Src :=
  spiderG (zeroV P e d) (fun n => if Nat.blt n (e.lb P) then false else Nat.ble d n) (closeV P ps) ps
    g k a b d r

theorem zeroV_eq {P : List ℕ} {e : Ex} {d : ℕ} (h : e.lb P ≤ d) : zeroV P e d = Nat.beq d 0 := by
  unfold zeroV
  split_ifs with h0
  · have : 0 < e.lb P := by simpa using h0
    exact (Bool.eq_false_iff.2 fun hd => by
      have := Nat.beq_eq ▸ hd
      omega).symm
  · rfl

theorem spiderV_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) {e : Ex} {d : ℕ}
    (h : e.nat ps = some d) (g : ℕ) (k : Kind) (a b : ℕ) (r : List Tok) :
    spiderV P ps e g k a b d r = spider ps g k a b d r := by
  have hl := Ex.lb_le hP e d h
  have ht : (fun n => if Nat.blt n (e.lb P) then false else Nat.ble d n) = Nat.ble d := by
    funext n
    split_ifs with h0
    · have h1 : n < e.lb P := by simpa using h0
      exact (Bool.eq_false_iff.2 fun hd => by
        have := Nat.le_of_ble_eq_true hd
        omega).symm
    · rfl
  rw [spiderV, zeroV_eq hl, ht, closeV_eq hP, spiderG_eq]

/-- `whole` with its expression and `natV`. -/
def wholeE (P : List ℕ) (m : Bool) (ps : List (ℕ × ℕ)) (r : List Tok) : Option ((Ex × ℕ) × List Tok) :=
  let r := match r with
    | a :: .w c 0 n :: t => if isLit a then .w c 0 n :: t else r
    | [a] => if isLit a then [] else r
    | a :: b :: t => if isLit a then [] else a :: b :: t
    | [] => r
  (expr (2 * r.length + 2) 0 none r).bind fun (e, r) =>
    if (if m then e.count else e.flat) then (e.natV P ps).map fun x => ((e, x), r) else none

theorem wholeE_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) (m : Bool) (r : List Tok) :
    whole m ps r = (wholeE P m ps r).map fun x => (x.1.2, x.2) := by
  unfold whole wholeE
  simp only [Option.map_bind, Ex.natV_eq hP]
  congr 1
  funext ⟨e, r⟩
  simp only [Function.comp_apply]
  split_ifs <;> simp [Function.comp_def]

theorem wholeE_nat {P : List ℕ} {m : Bool} {ps : List (ℕ × ℕ)} (hP : Pos P ps) {r : List Tok}
    {x : (Ex × ℕ) × List Tok} (h : wholeE P m ps r = some x) : x.1.1.nat ps = some x.1.2 := by
  unfold wholeE at h
  simp only [Option.bind_eq_some_iff, Ex.natV_eq hP] at h
  obtain ⟨⟨e, r⟩, _, h⟩ := h
  simp only at h
  split_ifs at h
  all_goals
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hy

/-- A generator with legs by `A`, another by `B`. -/
def genM (A : ℕ → ℕ → List Tok → Option Src) (B : List Tok → Option Src) : List Tok → Option Src
  | .w _ 0 a :: .p 45 :: .p 62 :: .w _ 0 b :: .p 44 :: r => A a b r
  | r => B r

/-- What follows the dimension of a generator with legs, `S` for `spider`. -/
def genA (S : Kind → ℕ → ℕ → List Tok → Option Src) (k a b : ℕ) : List Tok → Option Src
  | .p 41 :: r =>
    if Nat.beq k (code ['Z']) then S .Z a b r
    else if Nat.beq k (code ['X']) then S .X a b r
    else if Nat.beq k (code ['W']) && Nat.beq a 1 then S .W a b r
    else if Nat.beq k (code ['G']) && Nat.beq (a + b) 1 then S .G a b r
    else none
  | _ => none

/-- What follows the first dimension of another generator, `R` for the second one. -/
def genB (S : Kind → ℕ → ℕ → List Tok → Option Src) (R : List Tok → Option Src) (k : ℕ) :
    List Tok → Option Src
  | [.p 41] => if Nat.beq k (code ['F']) then S .F 1 1 []
    else if Nat.beq k (code ['T']) then S .T 1 1 []
    else if Nat.beq k (code ['T', 'i']) then S .Ti 1 1 [] else none
  | .p 44 :: r => R r
  | _ => none

/-- What follows the second dimension, `z` for the test for 0. -/
def genC (z : Bool) (g k s t : ℕ) : List Tok → Option Src
  | [.p 41] => if z then none
    else if Nat.beq k (code ['B']) then some { nodes := [⟨g, .B, s, t, [s * t], [s, t]⟩] }
    else if Nat.beq k (code ['S']) then some { nodes := [⟨g, .S, s, t, [s, t], [s * t]⟩] }
    else none
  | _ => none

theorem gen_eq : ∀ (ps : List (ℕ × ℕ)) (g k : ℕ) (r : List Tok), gen ps g k r =
    genM (fun a b r => (whole false ps r).bind fun x =>
        genA (fun K a b r => spider ps g K a b x.1 r) k a b x.2)
      (fun r => (whole false ps r).bind fun x => genB (fun K a b r => spider ps g K a b x.1 r)
        (fun r => (whole false ps r).bind fun y => genC (Nat.beq (x.1 * y.1) 0) g k x.1 y.1 y.2)
        k x.2) r := krfl

/-- `gen` with `spiderV`. -/
def genT (P : List ℕ) (ps : List (ℕ × ℕ)) (g k : ℕ) : List Tok → Option Src :=
  genM (fun a b r => (wholeE P false ps r).bind fun x =>
      genA (fun K a b r => spiderV P ps x.1.1 g K a b x.1.2 r) k a b x.2)
    fun r => (wholeE P false ps r).bind fun x =>
      genB (fun K a b r => spiderV P ps x.1.1 g K a b x.1.2 r)
        (fun r => (wholeE P false ps r).bind fun y =>
          genC (zeroV P (.mul x.1.1 y.1.1) (x.1.2 * y.1.2)) g k x.1.2 y.1.2 y.2) k x.2

theorem whole_bind {P : List ℕ} {m : Bool} {ps : List (ℕ × ℕ)} (hP : Pos P ps) {r : List Tok} {α : Type}
    {f : (Ex × ℕ) × List Tok → Option α} {g : ℕ × List Tok → Option α}
    (h : ∀ x : (Ex × ℕ) × List Tok, x.1.1.nat ps = some x.1.2 → f x = g (x.1.2, x.2)) :
    (wholeE P m ps r).bind f = (whole m ps r).bind g := by
  rw [wholeE_eq hP]
  cases hx : wholeE P m ps r with
  | none => rfl
  | some x => exact h x (wholeE_nat hP hx)

theorem genT_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) : genT P ps = gen ps := by
  funext g k r
  rw [gen_eq, genT]
  congr 1
  · funext a b r
    refine whole_bind hP fun x hx => ?_
    simp only [spiderV_eq hP hx]
  · funext r
    refine whole_bind hP fun x hx => ?_
    simp only [spiderV_eq hP hx]
    congr 1
    funext r
    refine whole_bind hP fun y hy => ?_
    have hm : (Ex.mul x.1.1 y.1.1).nat ps = some (x.1.2 * y.1.2) := by
      simp only [Ex.nat, hx, hy, Option.bind_some, Option.map_some]
    simp only [zeroV_eq (Ex.lb_le hP _ _ hm)]

/-- `item` with `G` for `gen`. -/
def itemG (G : ℕ → ℕ → List Tok → Option Src) (b : DBox) : List Tok → Option (DBox × Src)
  | [.w c _ _] => some ({ b with nodes := b.nodes ++ [c] }, {})
  | [.w g _ _, .p 46, .w c s k] => (side c s).map fun o => ({ b with ports := b.ports ++ [⟨g, o, k⟩] }, {})
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r =>
    (G g k r).map ({ b with nodes := b.nodes ++ [g] }, ·)
  | .w k _ _ :: .p 40 :: r => let g := 256 * (b.nodes.length + 1)
    (G g k r).map ({ b with nodes := b.nodes ++ [g] }, ·)
  | _ => none

/-- `items` with `G` for `gen`. -/
def itemsG (G : ℕ → ℕ → List Tok → Option Src) (b : DBox) (s : Src) : List (List Tok) → Option Src
  | [] => if b.nodes = [] ∨ b.ports = [] then some (s.app { boxes := [b] }) else none
  | l :: ls => (itemG G b l).bind fun (b, t) => itemsG G b (s.app t) ls

/-- `steps` with `G` for `gen`. -/
def stepsG (G : ℕ → ℕ → List Tok → Option Src) (i : ℕ) (last : Option ℕ) : List (List Tok) → Option Src
  | [] => some {}
  | l :: ls =>
    let g := match l with
      | .w _ _ _ :: .p 40 :: _ => 256 * (i + 1)
      | .w c _ _ :: _ => c
      | _ => 0
    let l := if ls = [] then l else if l.getLast? = some (.p 45) then l.dropLast else []
    let n : Option Src := match l with
      | [.w _ _ _] => some {}
      | .w k _ _ :: .p 40 :: r => G g k r
      | _ => none
    let w : Src := { wires := (last.map fun a => (⟨a, true, 0⟩, ⟨g, false, 0⟩)).toList }
    n.bind fun n => (stepsG G (i + 1) (some g) ls).map fun s => (n.app w).app s

/-- `line` with `G` for `gen`, `W` for `whole true` and `C` for `close`. -/
def lineG (G : ℕ → ℕ → List Tok → Option Src) (W : List Tok → Option (ℕ × List Tok)) (C : ℕ → Ex → Option Ex) (ps : List (ℕ × ℕ)) : List Tok → Option Src
  | [] => some {}
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r => G g k r
  | .w c s n :: r =>
    if Nat.beq c (code ['w', 'i', 'r', 'e']) then (wires r).map fun ws => { wires := ws }
    else if Nat.beq c (code ['i', 'n', 'p', 'u', 't', 's']) then
      (ports r).map fun ps => { ins := ps, io := [false] }
    else if Nat.beq c (code ['o', 'u', 't', 'p', 'u', 't', 's']) then
      (ports r).map fun ps => { outs := ps, io := [true] }
    else if Nat.beq c (code ['s', 'c', 'a', 'l', 'a', 'r']) then
      match expr (2 * r.length + 2) 0 none r with
      | some (e, []) => (C 0 e).map fun e => { scalar := [e] }
      | _ => none
    else if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then
      (W r).bind fun (k, r) => (head ps ⟨0, k, none, [], []⟩ r).bind fun (b, r) =>
        itemsG G b {} (parts 44 0 r)
    else if Nat.beq c (code ['c', 'h', 'a', 'i', 'n']) then match r with
      | .w b _ _ :: .p 58 :: r =>
        ((arrow (if round r = true then r.dropLast else r)).bind wires).map fun ws =>
          { links := ws.map (b, ·), loops := if round r = true then [b] else [] }
      | _ => none
    else if Nat.beq c (code ['c', 'o', 'p', 'y']) then match r with
      | .w 126870673449330 _ _ :: .w b _ _ :: .p 58 :: r => match expr (2 * r.length + 2) 0 none r with
        | some (e, []) => (C 0 e).map fun e => { each := [(b, e)] }
        | _ => none
      | _ => none
    else if Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['c', 'o', 'u', 'n', 't']) then
      (binds r).bind fun l => if l.all fun e => (ps.lookup e.1).isSome then some {} else none
    else if Nat.beq c (code ['l', 'e', 't']) then
      (binds r).bind fun l => if l.all fun e => e.2.isSome then some {} else none
    else match parts 62 0 (.w c s n :: r) with
      | a :: b :: ls => stepsG G 0 none (a :: b :: ls)
      | _ => none
  | _ => none

/-- `block` with `G` for `gen`, `W` for `whole true` and `C` for `close`. -/
def blockG (G : ℕ → ℕ → List Tok → Option Src) (W : List Tok → Option (ℕ × List Tok)) (C : ℕ → Ex → Option Ex) (ps : List (ℕ × ℕ)) : List (List Tok) → Option Src
  | [] => some {}
  | l :: ls => (lineG G W C ps l).bind fun a => (blockG G W C ps ls).map a.app

theorem blockG_eq : ∀ ps : List (ℕ × ℕ),
    blockG (gen ps) (whole true ps) (fun lv e => e.close ps lv) ps = block ps := krfl

/-- `whole true` by `wholeE`. -/
def countV (P : List ℕ) (ps : List (ℕ × ℕ)) (r : List Tok) : Option (ℕ × List Tok) :=
  (wholeE P true ps r).map fun x => (x.1.2, x.2)

theorem countV_eq {P : List ℕ} {ps : List (ℕ × ℕ)} (hP : Pos P ps) : countV P ps = whole true ps :=
  funext fun r => (wholeE_eq hP true r).symm

/-- The names of `own` with positive values in `cs ++ own`. -/
def ownP (cs own : List (ℕ × ℕ)) : List ℕ :=
  (own.map (·.1)).filter fun n => match (cs ++ own).lookup n with
    | some v => Nat.blt 0 v
    | none => false

/-- `readK` with the tests answered from the expressions, `P` the positive names of `cs`. -/
def readV (P ks : List ℕ) (cs : List (ℕ × ℕ)) (l : List Char) : Option Src :=
  let ls := lines (lex l 0 0 0)
  let own := ls.flatMap param
  let us := ls.flatMap names
  let kk := ks ++ own.map (·.1)
  let Q := P ++ ownP cs own
  if (kk.Nodup ∧ ((gaps l 0).isSome && ls.any stated && own.all (fun e => used us e.1) &&
      kk.all (role us)) = true) then
    (blockG (genT Q (cs ++ own)) (countV Q (cs ++ own)) (closeV Q (cs ++ own)) (cs ++ own) ls).bind fun s =>
      if (s.boxes.isEmpty || (ordered [] ls && known ls)) = true then s.fin else none
  else none

/-- The names in `P` are in `cs`, their values positive. -/
def PosIn (P : List ℕ) (cs : List (ℕ × ℕ)) : Prop := ∀ c ∈ P, ∃ v, cs.lookup c = some v ∧ 0 < v

theorem PosIn.nil (cs : List (ℕ × ℕ)) : PosIn [] cs := fun _ h => absurd h List.not_mem_nil

theorem PosIn.cons {c v : ℕ} {P : List ℕ} {cs : List (ℕ × ℕ)} (h : cs.lookup c = some v) (hv : 0 < v)
    (t : PosIn P cs) : PosIn (c :: P) cs := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨v, h, hv⟩
  · exact t x hx

theorem PosIn.pos {P : List ℕ} {cs own : List (ℕ × ℕ)} (h : PosIn P cs) : Pos P (cs ++ own) := by
  intro c v hc hv
  obtain ⟨x, hx, hb⟩ := List.any_eq_true.1 hc
  obtain rfl : c = x := by simpa using hb
  obtain ⟨w, hw, h0⟩ := h c hx
  rw [List.lookup_append, hw, Option.some_or, Option.some.injEq] at hv
  exact hv ▸ h0

theorem PosIn.pos_own {P : List ℕ} {cs own : List (ℕ × ℕ)} (h : PosIn P cs) :
    Pos (P ++ ownP cs own) (cs ++ own) := by
  intro c v hc hv
  rw [List.any_append, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact h.pos c v hc hv
  · obtain ⟨x, hx, hb⟩ := List.any_eq_true.1 hc
    obtain rfl : c = x := by simpa using hb
    have h1 := (List.mem_filter.1 hx).2
    simp only [hv] at h1
    exact Nat.le_of_ble_eq_true h1

theorem readC_ofV {P ks : List ℕ} {cs : List (ℕ × ℕ)} {l : List Char} {s : Src} (hP : PosIn P cs)
    (hk : cs.map (·.1) = ks) (h : readV P ks cs l = some s) : readC cs l = some s := by
  refine readC_of hk ?_
  simpa only [readV, readK, genT_eq hP.pos_own, countV_eq hP.pos_own, closeV_eq hP.pos_own, blockG_eq] using h

end ArchytasZX.Read
