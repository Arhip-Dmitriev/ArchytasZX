/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BoundedWidth

/-!
# Patterns of equal legs and named labels

A pattern over the legs `0, …, K - 1` names for each leg the least leg equal to it or its label
(`Pat`, `Inv`); it is 1 at the leg values that obey it (`Holds`) and 0 elsewhere. Tables are finite
sums of patterns with exact numbers (`tv`). `mulN` is their product with a table given by equations
and `dropN` the sum over the last legs, at every dimension above the labels.
-/

namespace ArchytasZX

namespace PW

open BW

/-- A leg or a label. -/
inductive Tm
  | v (i : ℕ)
  | c (a : ℕ)
  deriving DecidableEq, Repr

/-- The value of a leg or a label at the leg values `ρ`. -/
def Tm.rd (ρ : List ℕ) : Tm → ℕ
  | .v i => ρ.getD i 0
  | .c a => a

/-- Per leg the least equal leg, or its label. -/
abbrev Pat := List Tm

/-- The leg values `ρ` obey `p`. -/
def Holds (p : Pat) (ρ : List ℕ) : Prop := ∀ i < p.length, ρ.getD i 0 = (p.getD i (.c 0)).rd ρ

instance (p : Pat) (ρ : List ℕ) : Decidable (Holds p ρ) := by unfold Holds; infer_instance

/-- What the pattern says of leg `i`. -/
abbrev Pat.at (p : Pat) (i : ℕ) : Tm := p.getD i (.c 0)

/-- A pattern over `K` legs with least legs and labels below `lo`. -/
def Inv (lo K : ℕ) (p : Pat) : Prop := p.length = K ∧ ∀ i < K, match p.at i with
  | .v j => j ≤ i ∧ p.at j = .v j
  | .c a => a < lo

instance (lo K : ℕ) (p : Pat) : Decidable (Inv lo K p) := by
  unfold Inv
  have : ∀ i, Decidable (match p.at i with
    | .v j => j ≤ i ∧ p.at j = .v j
    | .c a => a < lo) := fun i => by split <;> infer_instance
  infer_instance

theorem Inv.leg {lo K : ℕ} {p : Pat} (h : Inv lo K p) {i j : ℕ} (hi : i < K) (e : p.at i = .v j) :
    j ≤ i ∧ p.at j = .v j := by
  have := h.2 i hi; rw [e] at this; exact this

theorem Inv.lab {lo K : ℕ} {p : Pat} (h : Inv lo K p) {i a : ℕ} (hi : i < K) (e : p.at i = .c a) :
    a < lo := by
  have := h.2 i hi; rw [e] at this; exact this

/-- `p` with `t` for the leg `j`. -/
def sub (j : ℕ) (t : Tm) (p : Pat) : Pat := p.map fun x => if x = .v j then t else x

theorem sub_at {j : ℕ} {t : Tm} {p : Pat} {i : ℕ} (hi : i < p.length) :
    (sub j t p).at i = if p.at i = .v j then t else p.at i := by
  simp [sub, List.getD_eq_getElem?_getD, hi]

/-- A leg or label that may stand for the leg `j`. -/
def Below (lo : ℕ) (p : Pat) (j : ℕ) : Tm → Prop
  | .v i => i < j ∧ p.at i = .v i
  | .c a => a < lo

theorem sub_inv {lo K : ℕ} {p : Pat} (h : Inv lo K p) {j : ℕ} {t : Tm} (ht : Below lo p j t) :
    Inv lo K (sub j t p) := by
  refine ⟨by rw [sub, List.length_map, h.1], fun i hi => ?_⟩
  rw [sub_at (by rw [h.1]; exact hi)]
  by_cases e : p.at i = .v j
  · rw [ite_eq_left e]
    have hj := (h.leg hi e).1
    cases t with
    | c a => exact ht
    | v k =>
      refine ⟨(Nat.le_of_lt ht.1).trans hj, ?_⟩
      rw [sub_at (by rw [h.1]; have := ht.1; omega), ht.2, ite_eq_right]
      intro hk
      have := ht.1
      injection hk with hk
      omega
  · rw [ite_eq_right e]
    cases e' : p.at i with
    | c a => exact h.lab hi e'
    | v k =>
      have hk := h.leg hi e'
      refine ⟨hk.1, ?_⟩
      rw [sub_at (by rw [h.1]; omega), hk.2, ite_eq_right]
      intro h2
      rw [e'] at e
      exact e h2

theorem sub_holds {lo K : ℕ} {p : Pat} (h : Inv lo K p) {j : ℕ} (hj : j < K) (pj : p.at j = .v j)
    {t : Tm} (ρ : List ℕ) :
    Holds (sub j t p) ρ ↔ Holds p ρ ∧ (Tm.v j).rd ρ = t.rd ρ := by
  have hl : (sub j t p).length = p.length := by rw [sub, List.length_map]
  constructor
  · intro H
    have hjt : (Tm.v j).rd ρ = t.rd ρ := by
      have := H j (by rw [hl, h.1]; exact hj)
      rwa [← Pat.at, sub_at (by rw [h.1]; exact hj), ite_eq_left pj] at this
    refine ⟨fun i hi => ?_, hjt⟩
    have := H i (by rw [hl]; exact hi)
    rw [← Pat.at, sub_at hi] at this
    by_cases e : p.at i = .v j
    · rw [ite_eq_left e] at this
      rw [← Pat.at, e, hjt]; exact this
    · rw [ite_eq_right e] at this; exact this
  · rintro ⟨H, hjt⟩ i hi
    rw [hl] at hi
    rw [← Pat.at, sub_at hi]
    by_cases e : p.at i = .v j
    · rw [ite_eq_left e, ← hjt, ← e]; exact H i hi
    · rw [ite_eq_right e]; exact H i hi

/-- The least leg or label of `x`. -/
def Tm.nf (p : Pat) : Tm → Tm
  | .v i => p.at i
  | .c a => .c a

/-- A leg below `K` or a label below `lo`. -/
def Tm.ok (lo K : ℕ) : Tm → Bool
  | .v i => decide (i < K)
  | .c a => decide (a < lo)

/-- `p` with `x = y`, `none` for two labels. -/
def uni (p : Pat) (x y : Tm) : Option Pat :=
  match x.nf p, y.nf p with
  | .c a, .c b => if a = b then some p else none
  | .c a, .v j => some (sub j (.c a) p)
  | .v i, .c b => some (sub i (.c b) p)
  | .v i, .v j => if i = j then some p else if i < j then some (sub j (.v i) p)
      else some (sub i (.v j) p)

/-- `Holds`, false for `none`. -/
def HoldsO (o : Option Pat) (ρ : List ℕ) : Prop := ∃ p, o = some p ∧ Holds p ρ

theorem nf_spec {lo K : ℕ} {p : Pat} (h : Inv lo K p) {x : Tm} (hx : x.ok lo K = true) :
    (∀ ρ, Holds p ρ → x.rd ρ = (x.nf p).rd ρ) ∧
      match x.nf p with
      | .v j => j < K ∧ p.at j = .v j
      | .c a => a < lo := by
  cases x with
  | c a =>
    refine ⟨fun _ _ => rfl, ?_⟩
    change a < lo
    exact of_decide_eq_true hx
  | v i =>
    have hi : i < K := of_decide_eq_true hx
    refine ⟨fun ρ H => H i (by rw [h.1]; exact hi), ?_⟩
    change match p.at i with
      | .v j => j < K ∧ p.at j = .v j
      | .c a => a < lo
    cases e : p.at i with
    | c a => exact h.lab hi e
    | v j =>
      have := h.leg hi e
      exact ⟨by omega, this.2⟩

theorem uni_spec {lo K : ℕ} {p : Pat} (h : Inv lo K p) {x y : Tm} (hx : x.ok lo K = true)
    (hy : y.ok lo K = true) : (∀ q, uni p x y = some q → Inv lo K q) ∧
      ∀ ρ, HoldsO (uni p x y) ρ ↔ Holds p ρ ∧ x.rd ρ = y.rd ρ := by
  obtain ⟨ex, sx⟩ := nf_spec h hx
  obtain ⟨ey, sy⟩ := nf_spec h hy
  have red : ∀ ρ, (Holds p ρ ∧ x.rd ρ = y.rd ρ) ↔ (Holds p ρ ∧ (x.nf p).rd ρ = (y.nf p).rd ρ) :=
    fun ρ => and_congr_right fun H => by rw [ex ρ H, ey ρ H]
  simp only [red]
  unfold uni
  revert sx sy
  cases x.nf p with
  | c a =>
    cases y.nf p with
    | c b =>
      intro _ _
      by_cases e : a = b
      · subst e
        simpa [HoldsO, Tm.rd] using h
      · simp [HoldsO, Tm.rd, e]
    | v j =>
      intro sx sy
      refine ⟨fun q hq => ?_, fun ρ => ?_⟩
      · cases hq; exact sub_inv h (t := .c a) sx
      · simp only [HoldsO, Option.some.injEq, exists_eq_left', sub_holds h sy.1 sy.2]
        exact and_congr_right fun _ => eq_comm
  | v i =>
    cases y.nf p with
    | c b =>
      intro sx sy
      refine ⟨fun q hq => ?_, fun ρ => ?_⟩
      · cases hq; exact sub_inv h (t := .c b) sy
      · simp only [HoldsO, Option.some.injEq, exists_eq_left', sub_holds h sx.1 sx.2]
    | v j =>
      intro sx sy
      dsimp only
      by_cases e : i = j
      · subst e
        simpa [HoldsO] using h
      · rw [ite_eq_right e]
        by_cases l : i < j
        · rw [ite_eq_left l]
          refine ⟨fun q hq => ?_, fun ρ => ?_⟩
          · cases hq; exact sub_inv h (t := .v i) ⟨l, sx.2⟩
          · simp only [HoldsO, Option.some.injEq, exists_eq_left', sub_holds h sy.1 sy.2]
            exact and_congr_right fun _ => eq_comm
        · rw [ite_eq_right l]
          refine ⟨fun q hq => ?_, fun ρ => ?_⟩
          · cases hq; exact sub_inv h (t := .v j) ⟨by omega, sy.2⟩
          · simp only [HoldsO, Option.some.injEq, exists_eq_left', sub_holds h sx.1 sx.2]

/-- An equation of two legs or labels. -/
abbrev Eqn := Tm × Tm

/-- `p` with all the equations. -/
def unis : Pat → List Eqn → Option Pat
  | p, [] => some p
  | p, e :: l => (uni p e.1 e.2).bind fun q => unis q l

/-- The equations hold at `ρ`. -/
def Sat (l : List Eqn) (ρ : List ℕ) : Prop := ∀ e ∈ l, e.1.rd ρ = e.2.rd ρ

instance (l : List Eqn) (ρ : List ℕ) : Decidable (Sat l ρ) := by unfold Sat; infer_instance

/-- Equations of legs below `K` and labels below `lo`. -/
def okE (lo K : ℕ) (l : List Eqn) : Bool := l.all fun e => e.1.ok lo K && e.2.ok lo K

theorem unis_spec {lo K : ℕ} : ∀ {l : List Eqn} {p : Pat}, Inv lo K p → okE lo K l = true →
    (∀ q, unis p l = some q → Inv lo K q) ∧ ∀ ρ, HoldsO (unis p l) ρ ↔ Holds p ρ ∧ Sat l ρ
  | [], p, h, _ => ⟨fun q hq => by cases hq; exact h, fun ρ => by simp [unis, HoldsO, Sat]⟩
  | e :: l, p, h, hl => by
    simp only [okE, List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨i1, i2⟩ := uni_spec h hl.1.1 hl.1.2
    unfold unis
    cases u : uni p e.1 e.2 with
    | none =>
      refine ⟨fun q hq => by simp at hq, fun ρ => ⟨fun ⟨q, hq, _⟩ => by simp at hq, fun H => ?_⟩⟩
      have := (i2 ρ).2 ⟨H.1, H.2 e List.mem_cons_self⟩
      rw [u] at this
      obtain ⟨q, hq, _⟩ := this
      cases hq
    | some q =>
      obtain ⟨j1, j2⟩ := unis_spec (l := l) (i1 q u) hl.2
      refine ⟨j1, fun ρ => ?_⟩
      have := i2 ρ
      rw [u] at this
      simp only [HoldsO, Option.some.injEq, exists_eq_left'] at this
      change HoldsO (unis q l) ρ ↔ _
      rw [j2 ρ, this]
      simp only [Sat, List.forall_mem_cons, and_assoc]

/-! ## Tables -/

/-- A sum of patterns with exact numbers. -/
abbrev Tab := List (El × Pat)

/-- A sum of products of equations with exact numbers. -/
abbrev Nt := List (El × List Eqn)

section val

variable (z : ℂ) (xs : List ℂ)

/-- The value of a table at the leg values `ρ`. -/
noncomputable def tv (T : Tab) (ρ : List ℕ) : ℂ :=
  (T.map fun r => ev z xs r.1 * if Holds r.2 ρ then 1 else 0).sum

/-- The value of a table of equations. -/
noncomputable def nv (T : Nt) (ρ : List ℕ) : ℂ :=
  (T.map fun r => ev z xs r.1 * if Sat r.2 ρ then 1 else 0).sum

end val

/-- `T` with one term more. -/
def ins (r : El × Pat) : Tab → Tab
  | [] => [r]
  | q :: T => if q.2 = r.2 then (add r.1 q.1, q.2) :: T else q :: ins r T

/-- `S` with the terms of a table more. -/
def insA (S : Tab) : Tab → Tab
  | [] => S
  | r :: T => insA (ins r S) T

/-- `T` without its empty numbers. -/
def nonz (T : Tab) : Tab := T.filter fun r => !r.1.isEmpty

/-- `T` with one term per pattern. -/
def norm (T : Tab) : Tab := nonz (insA [] T)

/-- Every pattern of the table over `K` legs. -/
def TInv (lo K : ℕ) (T : Tab) : Prop := ∀ r ∈ T, Inv lo K r.2

variable {z : ℂ} {xs : List ℂ} {phi : List ℤ} {lo K : ℕ}

theorem tv_cons (r : El × Pat) (T : Tab) (ρ : List ℕ) :
    tv z xs (r :: T) ρ = ev z xs r.1 * (if Holds r.2 ρ then 1 else 0) + tv z xs T ρ := by
  simp [tv]

theorem tv_append (S T : Tab) (ρ : List ℕ) :
    tv z xs (S ++ T) ρ = tv z xs S ρ + tv z xs T ρ := by simp [tv]

theorem tv_ins (r : El × Pat) (T : Tab) (ρ : List ℕ) :
    tv z xs (ins r T) ρ = tv z xs (r :: T) ρ := by
  induction T with
  | nil => rfl
  | cons q T ih =>
    unfold ins
    by_cases h : q.2 = r.2
    · rw [ite_eq_left h, tv_cons, tv_cons, tv_cons, ev_add, h]; ring
    · rw [ite_eq_right h, tv_cons, ih, tv_cons, tv_cons, tv_cons]; ring

theorem tv_insA (T : Tab) (ρ : List ℕ) : ∀ S : Tab,
    tv z xs (insA S T) ρ = tv z xs S ρ + tv z xs T ρ := by
  induction T with
  | nil => intro S; simp [insA, tv]
  | cons r T ih => intro S; rw [insA, ih, tv_ins, tv_cons, tv_cons]; ring

theorem tv_nonz (T : Tab) (ρ : List ℕ) : tv z xs (nonz T) ρ = tv z xs T ρ := by
  induction T with
  | nil => rfl
  | cons r T ih =>
    unfold nonz at ih ⊢
    rw [List.filter_cons]
    split_ifs with h
    · rw [tv_cons, tv_cons, ih]
    · have : r.1 = [] := by simpa using h
      rw [tv_cons, ih, this]; simp [ev]

theorem tv_norm (T : Tab) (ρ : List ℕ) : tv z xs (norm T) ρ = tv z xs T ρ := by
  rw [norm, tv_nonz, tv_insA]; simp [tv]

theorem ins_inv {r : El × Pat} {T : Tab} (hr : Inv lo K r.2) (h : TInv lo K T) :
    TInv lo K (ins r T) := by
  induction T with
  | nil => intro q hq; rw [ins, List.mem_singleton] at hq; rw [hq]; exact hr
  | cons q T ih =>
    unfold ins
    by_cases e : q.2 = r.2
    · rw [ite_eq_left e]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h q List.mem_cons_self
      · exact h x (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right e]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ List.mem_cons_self
      · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem insA_inv {T : Tab} (h : TInv lo K T) : ∀ {S : Tab}, TInv lo K S →
    TInv lo K (insA S T) := by
  induction T with
  | nil => exact fun hS => hS
  | cons r T ih =>
    exact fun hS => ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (ins_inv (h r List.mem_cons_self) hS)

theorem norm_inv {T : Tab} (h : TInv lo K T) : TInv lo K (norm T) := fun r hr =>
  insA_inv h (fun _ hx => by simp at hx) r (List.mem_filter.1 hr).1

/-- One term times a table of equations. -/
def mulR (phi : List ℤ) (r : El × Pat) (N : Nt) : Tab :=
  N.filterMap fun q => (unis r.2 q.2).map fun p => (mul phi r.1 q.1, p)

/-- A table times a table of equations. -/
def mulN (phi : List ℤ) (T : Tab) (N : Nt) : Tab := norm (T.flatMap fun r => mulR phi r N)

/-- Equations in range throughout. -/
def okN (lo K : ℕ) (N : Nt) : Bool := N.all fun r => okE lo K r.2

theorem mulR_spec (hz : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) {r : El × Pat} (hr : Inv lo K r.2)
    {N : Nt} (hN : okN lo K N = true) : TInv lo K (mulR phi r N) ∧ ∀ ρ,
      tv z xs (mulR phi r N) ρ = ev z xs r.1 * (if Holds r.2 ρ then 1 else 0) * nv z xs N ρ := by
  induction N with
  | nil => exact ⟨fun _ h => by simp [mulR] at h, fun ρ => by simp [mulR, tv, nv]⟩
  | cons q N ih =>
    simp only [okN, List.all_cons, Bool.and_eq_true] at hN
    obtain ⟨i1, i2⟩ := ih hN.2
    obtain ⟨u1, u2⟩ := unis_spec hr hN.1
    have nvc : ∀ ρ, nv z xs (q :: N) ρ =
        ev z xs q.1 * (if Sat q.2 ρ then 1 else 0) + nv z xs N ρ := fun ρ => by simp [nv]
    cases u : unis r.2 q.2 with
    | none =>
      have e : mulR phi r (q :: N) = mulR phi r N := by simp [mulR, u]
      rw [e]
      refine ⟨i1, fun ρ => ?_⟩
      have : ¬(Holds r.2 ρ ∧ Sat q.2 ρ) := fun H => by
        obtain ⟨p, hp, _⟩ := (u2 ρ).2 H
        rw [u] at hp; cases hp
      rw [i2, nvc]
      by_cases a : Holds r.2 ρ
      · rw [ite_eq_right fun b => this ⟨a, b⟩]; ring
      · rw [ite_eq_right a]; ring
    | some p =>
      have e : mulR phi r (q :: N) = (mul phi r.1 q.1, p) :: mulR phi r N := by simp [mulR, u]
      rw [e]
      refine ⟨fun x hx => ?_, fun ρ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact u1 p u
        · exact i1 x hx
      · have := u2 ρ
        rw [u] at this
        simp only [HoldsO, Option.some.injEq, exists_eq_left'] at this
        rw [tv_cons, i2, nvc, ev_mul hz hx]
        simp only [this]
        by_cases a : Holds r.2 ρ <;> by_cases b : Sat q.2 ρ <;> simp [a, b] <;> ring

theorem mulN_spec (hz : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) {T : Tab} (hT : TInv lo K T)
    {N : Nt} (hN : okN lo K N = true) : TInv lo K (mulN phi T N) ∧ ∀ ρ,
      tv z xs (mulN phi T N) ρ = tv z xs T ρ * nv z xs N ρ := by
  have key : TInv lo K (T.flatMap fun r => mulR phi r N) ∧ ∀ ρ,
      tv z xs (T.flatMap fun r => mulR phi r N) ρ = tv z xs T ρ * nv z xs N ρ := by
    induction T with
    | nil => exact ⟨fun _ h => by simp at h, fun ρ => by simp [tv]⟩
    | cons r T ih =>
      obtain ⟨i1, i2⟩ := ih fun y hy => hT y (List.mem_cons_of_mem _ hy)
      obtain ⟨j1, j2⟩ := mulR_spec hz hx (hT r List.mem_cons_self) hN
      rw [List.flatMap_cons]
      refine ⟨fun x hx => ?_, fun ρ => ?_⟩
      · rcases List.mem_append.1 hx with h | h
        · exact j1 x h
        · exact i1 x h
      · rw [tv_append, i2, j2, tv_cons]; ring
  exact ⟨norm_inv key.1, fun ρ => by rw [mulN, tv_norm, key.2]⟩

/-- No equation between `K` legs. -/
def top (K : ℕ) : Pat := (List.range K).map .v

theorem top_at {i : ℕ} (hi : i < K) : (top K).at i = .v i := by
  simp [top, List.getD_eq_getElem?_getD, hi]

theorem top_inv : Inv lo K (top K) := by
  refine ⟨by simp [top], fun i hi => ?_⟩
  rw [top_at hi]
  exact ⟨le_rfl, top_at hi⟩

theorem top_holds (ρ : List ℕ) : Holds (top K) ρ := fun i hi => by
  rw [← Pat.at, top_at (by simpa [top] using hi)]; rfl

/-! ## Sums over the last legs -/

/-- The sum over the last leg; `dE` is the dimension. -/
def dropL (phi : List ℤ) (dE : El) (T : Tab) : Tab := norm (T.map fun r =>
  (if r.2.at (r.2.length - 1) = .v (r.2.length - 1) then mul phi r.1 dE else r.1, r.2.dropLast))

/-- The sum over the last `k` legs. -/
def dropN (phi : List ℤ) (dE : El) : ℕ → Tab → Tab
  | 0, T => T
  | k + 1, T => dropN phi dE k (dropL phi dE T)

theorem dropLast_at {p : Pat} {i : ℕ} (hi : i < p.length - 1) : Pat.at p.dropLast i = p.at i := by
  rw [Pat.at, Pat.at, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_dropLast, ite_eq_left hi]

theorem app_at {ρ : List ℕ} {x i : ℕ} (hi : i < ρ.length) : (ρ ++ [x]).getD i 0 = ρ.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem app_last {ρ : List ℕ} {x : ℕ} : (ρ ++ [x]).getD ρ.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem last_holds {p : Pat} (h : Inv lo (K + 1) p) {ρ : List ℕ} (hρ : ρ.length = K) (x : ℕ) :
    Holds p (ρ ++ [x]) ↔ Holds p.dropLast ρ ∧ x = (p.at K).rd (ρ ++ [x]) := by
  have hl : p.dropLast.length = K := by rw [List.length_dropLast, h.1]; rfl
  have same : ∀ i < K, (p.at i).rd (ρ ++ [x]) = (p.at i).rd ρ := by
    intro i hi
    cases e : p.at i with
    | c a => rfl
    | v j =>
      have := (h.leg (by omega) e).1
      exact app_at (by omega)
  constructor
  · intro H
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hl] at hi
      have := H i (by rw [h.1]; omega)
      rw [app_at (by omega), ← Pat.at, same i hi] at this
      rw [← Pat.at, dropLast_at (by rw [h.1]; exact hi)]
      exact this
    · have := H K (by rw [h.1]; omega)
      rw [← hρ, app_last, hρ] at this
      exact this
  · rintro ⟨H, hx⟩ i hi
    rw [h.1] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := H i (by rw [hl]; exact hi)
      rw [← Pat.at, dropLast_at (by rw [h.1]; exact hi)] at this
      rw [app_at (by omega), ← Pat.at, same i hi]
      exact this
    · conv_lhs => rw [← hρ, app_last]
      exact hx

theorem dropLast_inv {p : Pat} (h : Inv lo (K + 1) p) : Inv lo K p.dropLast := by
  refine ⟨by rw [List.length_dropLast, h.1]; rfl, fun i hi => ?_⟩
  rw [dropLast_at (by rw [h.1]; exact hi)]
  cases e : p.at i with
  | c a => exact h.lab (by omega) e
  | v j =>
    have := h.leg (by omega) e
    exact ⟨this.1, by rw [dropLast_at (by rw [h.1]; omega)]; exact this.2⟩

theorem sum_ite_range {d a : ℕ} (ha : a < d) (c : ℂ) :
    ((List.range d).map fun x => c * if x = a then (1 : ℂ) else 0).sum = c := by
  rw [← fsum_list, ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.range d) a fun _ => (1 : ℂ)]
  simp [ha]

theorem dropL_spec (hz : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) {d : ℕ} (hd : lo ≤ d) {dE : El}
    (he : ev z xs dE = d) {T : Tab} (hT : TInv lo (K + 1) T) : TInv lo K (dropL phi dE T) ∧
      ∀ ρ : List ℕ, ρ.length = K → (∀ i < K, ρ.getD i 0 < d) →
        ((List.range d).map fun x => tv z xs T (ρ ++ [x])).sum = tv z xs (dropL phi dE T) ρ := by
  constructor
  · refine norm_inv fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact dropLast_inv (hT q hq)
  · intro ρ hρ hv
    rw [dropL, tv_norm]
    induction T with
    | nil => simp [tv]
    | cons r T ih =>
      have hr := hT r List.mem_cons_self
      simp only [tv_cons, List.map_cons, List.sum_map_add]
      rw [ih fun y hy => hT y (List.mem_cons_of_mem _ hy)]
      congr 1
      have hK : r.2.length - 1 = K := by rw [hr.1]; rfl
      simp only [last_holds hr hρ, hK]
      by_cases H : Holds r.2.dropLast ρ
      · simp only [H, true_and, ite_true, mul_one]
        cases e : r.2.at K with
        | c a =>
          have ha := hr.lab (Nat.lt_succ_self K) e
          rw [ite_eq_right (by simp)]
          exact sum_ite_range (ha.trans_le hd) _
        | v j =>
          have hj := hr.leg (Nat.lt_succ_self K) e
          by_cases jK : j = K
          · subst jK
            have : ∀ x, x = (Tm.v j).rd (ρ ++ [x]) := fun x => by
              rw [Tm.rd]; conv_rhs => rw [← hρ, app_last]
            simp only [← this, ite_true, mul_one, ev_mul hz hx, he]
            simp [mul_comm]
          · rw [ite_eq_right fun h => jK (by injection h)]
            have hj' : j < K := by omega
            have : ∀ x, (Tm.v j).rd (ρ ++ [x]) = ρ.getD j 0 := fun x => app_at (by omega)
            simp only [this]
            exact sum_ite_range (hv j hj') _
      · simp [H]

theorem vecs_rep {d : ℕ} : ∀ {k : ℕ} {u : List ℕ}, u ∈ vecs (List.replicate k d) →
    u.length = k ∧ ∀ i < k, u.getD i 0 < d
  | 0, u, h => by simp [vecs] at h; subst h; simp
  | k + 1, u, h => by
    rw [List.replicate_succ, vecs] at h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := vecs_rep hw
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using List.mem_range.1 hv
    | succ i => simpa using h2 i (by omega)

theorem vecs_succ (d k : ℕ) (f : List ℕ → ℂ) :
    ((vecs (List.replicate (k + 1) d)).map f).sum =
      ((vecs (List.replicate k d)).map fun u => ((List.range d).map fun x => f (u ++ [x])).sum).sum := by
  induction k generalizing f with
  | zero => simp [vecs, sum_flatMap']
  | succ k ih =>
    have e : ∀ j, vecs (List.replicate (j + 1) d) =
        (List.range d).flatMap fun v => (vecs (List.replicate j d)).map (v :: ·) := fun _ => rfl
    rw [e (k + 1), sum_flatMap']
    conv_rhs => rw [e k, sum_flatMap']
    congr 1
    refine List.map_congr_left fun v _ => ?_
    rw [List.map_map, List.map_map, ih]
    rfl

theorem dropN_spec (hz : cvz z phi = 0) (hx : ∀ x ∈ xs, x ≠ 0) {d : ℕ} (hd : lo ≤ d) {dE : El}
    (he : ev z xs dE = d) : ∀ (k : ℕ) {T : Tab}, TInv lo (K + k) T →
      TInv lo K (dropN phi dE k T) ∧ ∀ ρ : List ℕ, ρ.length = K → (∀ i < K, ρ.getD i 0 < d) →
        ((vecs (List.replicate k d)).map fun u => tv z xs T (ρ ++ u)).sum =
          tv z xs (dropN phi dE k T) ρ
  | 0, T, hT => ⟨hT, fun ρ _ _ => by simp [vecs, dropN]⟩
  | k + 1, T, hT => by
    obtain ⟨i1, i2⟩ := dropL_spec (K := K + k) hz hx hd he hT
    obtain ⟨j1, j2⟩ := dropN_spec hz hx hd he k i1
    refine ⟨j1, fun ρ hρ hv => ?_⟩
    rw [vecs_succ, dropN, ← j2 ρ hρ hv]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨u1, u2⟩ := vecs_rep hu
    rw [← i2 (ρ ++ u) (by simp [hρ, u1]) ?_]
    · simp [List.append_assoc]
    · intro i hi
      by_cases h : i < K
      · have : (ρ ++ u).getD i 0 = ρ.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hρ ▸ h)]
        rw [this]; exact hv i h
      · have : (ρ ++ u).getD i 0 = u.getD (i - K) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (hρ ▸ Nat.le_of_not_lt h), hρ]
        rw [this]
        exact u2 _ (by omega)

end PW

end ArchytasZX
