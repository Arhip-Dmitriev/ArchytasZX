/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumNetAmp
import ArchytasZX.PathSumChain

/-!
# Sums with leftover variables compared at every boundary value

`chi S` is the assignment that is 1 on `S` and 0 elsewhere, `subs ds S` lists `S` with every
subset of `ds` added. `tally M t S` runs over the subsets of the variables `t` still sums, with
the boundary at `chi S`: each term not killed by a constraint gives its phase exponent over `M`
and its atoms' coefficient indices, equal terms counted (`valA_tally`). `tfinal` compares two
sums whose tallies at every boundary value satisfy one identity between the coefficients.
-/

namespace ArchytasZX
namespace PSem

open Complex

/-- The assignment 1 on `S` and 0 elsewhere. -/
def chi (S : List ℕ) (x : ℕ) : ZMod 2 := if x ∈ S then 1 else 0

/-- `S` with every subset of `ds` added. -/
def subs : List ℕ → List ℕ → List (List ℕ)
  | [], S => [S]
  | x :: ds, S => subs ds S ++ subs ds (x :: S)

theorem chi_zero (S : List ℕ) (x : ℕ) (h : x ∉ S) : Function.update (chi S) x 0 = chi S := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [chi, h]
  · simp [Function.update_of_ne hz]

theorem chi_one (S : List ℕ) (x : ℕ) : Function.update (chi S) x 1 = chi (x :: S) := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [chi]
  · simp [chi, hz]

theorem bsum_subs (G : (ℕ → ZMod 2) → ℂ) : ∀ (ds S : List ℕ), ds.Nodup → (∀ x ∈ ds, x ∉ S) →
    bsum ds G (chi S) = ((subs ds S).map fun T => G (chi T)).sum
  | [], S, _, _ => by simp [bsum, subs]
  | x :: ds, S, hn, hS => by
    obtain ⟨hx, hn'⟩ := List.nodup_cons.1 hn
    have h1 : ∀ z ∈ ds, z ∉ S := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    have h2 : ∀ z ∈ ds, z ∉ x :: S := fun z hz h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact hx hz
      · exact h1 z hz h
    simp only [bsum, subs, List.map_append, List.sum_append]
    rw [chi_zero S x (hS x List.mem_cons_self), chi_one, bsum_subs G ds S hn' h1,
      bsum_subs G ds (x :: S) hn' h2]

/-- Every assignment agrees on `ds` with `chi` of some listed subset. -/
theorem subs_agree (σ : ℕ → ZMod 2) : ∀ (ds S : List ℕ), (∀ x ∈ S, σ x = 1) →
    ∃ T ∈ subs ds S, (∀ x ∈ ds, σ x = chi T x) ∧ (∀ x ∈ S, x ∈ T) ∧
      ∀ x ∈ T, σ x = 1
  | [], S, h => ⟨S, by simp [subs], by simp, fun _ hx => hx, h⟩
  | x :: ds, S, h => by
    rcases z2_cases (σ x) with e | e
    · obtain ⟨T, hT, h1, h2, h3⟩ := subs_agree σ ds S h
      refine ⟨T, List.mem_append_left _ hT, ?_, h2, h3⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · have : z ∉ T := fun hm => by have := h3 z hm; rw [e] at this; exact absurd this (by decide)
        simp [chi, this, e]
      · exact h1 z hz
    · obtain ⟨T, hT, h1, h2, h3⟩ := subs_agree σ ds (x :: S) (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact e
        · exact h z hz)
      refine ⟨T, List.mem_append_right _ hT, ?_, fun z hz => h2 z (List.mem_cons_of_mem _ hz), h3⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · simp [chi, h2 z List.mem_cons_self, e]
      · exact h1 z hz

/-- Whether every variable of `m` is in `S`. -/
def hit (S : List ℕ) (m : Mono) : Bool := m.all fun x => S.any fun y => Nat.beq x y

theorem hit_iff (S : List ℕ) (m : Mono) : hit S m = true ↔ ∀ x ∈ m, x ∈ S := by
  simp [hit, List.all_eq_true, List.any_eq_true, Nat.beq_eq]

theorem mz_chi (S : List ℕ) : ∀ m : Mono, mz (chi S) m = if hit S m = true then 1 else 0
  | [] => by simp [mz, hit]
  | x :: m => by
    have ih := mz_chi S m
    have e : mz (chi S) (x :: m) = chi S x * mz (chi S) m := by simp [mz]
    rw [e, ih]
    simp only [hit_iff, List.mem_cons, forall_eq_or_imp, chi]
    by_cases h1 : x ∈ S <;> by_cases h2 : ∀ a ∈ m, a ∈ S <;> simp [h1, h2]

/-- Whether an odd number of the monomials of `q` are 1 at `chi S`. -/
def odd (S : List ℕ) : F2 → Bool
  | [] => false
  | m :: q => Bool.xor (hit S m) (odd S q)

theorem fz_chi (S : List ℕ) : ∀ q : F2, fz (chi S) q = if odd S q = true then 1 else 0
  | [] => by simp [fz, odd]
  | m :: q => by
    rw [fz_cons, mz_chi, fz_chi S q, odd]
    cases hit S m <;> cases odd S q <;> decide

/-- The phase polynomial's value at `chi S`. -/
def pnat (S : List ℕ) : Poly → ℕ
  | [] => 0
  | t :: P => bif hit S t.1 then t.2 + pnat S P else pnat S P

theorem pn_chi (S : List ℕ) : ∀ P : Poly, pn (chi S) P = (pnat S P : ℤ)
  | [] => by simp [pn, pnat]
  | t :: P => by
    rw [pn_cons, mz_chi, pn_chi S P, pnat]
    cases hit S t.1
    · simp [zq0]
    · simp [zq1]

/-- The coefficient indices of the atoms that are 1 at `chi S`. -/
def hits (S : List ℕ) : Atoms → List ℕ
  | [] => []
  | a :: as => bif odd S a.2 then a.1 :: hits S as else hits S as

theorem aval_chi (A : ℕ → ℂ) (S : List ℕ) :
    ∀ as : Atoms, aval A as (chi S) = ((hits S as).map A).prod
  | [] => by simp [aval, hits]
  | a :: as => by
    rw [aval_cons, aval_chi A S as, fz_chi, hits]
    cases odd S a.2 <;> simp

/-- A term's phase exponent and coefficient indices. -/
abbrev Term := ℕ × List ℕ

/-- The value of a term. -/
noncomputable def termV (M : ℕ) (A : ℕ → ℂ) (p : Term) : ℂ := om M ^ p.1 * (p.2.map A).prod

/-- The term at `chi S`, none where a constraint fails. -/
def term (M : ℕ) (t : AData) (S : List ℕ) : Option Term :=
  bif (t.s.cons ++ t.s.rows).any (odd S) then none else some (pnat S t.s.phase % M, hits S t.atoms)

theorem om_mod (M : ℕ) (hM : 0 < M) (n : ℕ) : om M ^ (n % M) = om M ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, om_pow_self M hM, one_pow, one_mul]

theorem term_val (M : ℕ) (hM : 0 < M) (c : ℂ) (A : ℕ → ℂ) (t : AData) (S : List ℕ) :
    aval A t.atoms (chi S) * summand M c t.s (chi S) =
      c * ((term M t S).elim 0 (termV M A)) := by
  unfold summand term
  by_cases h : (t.s.cons ++ t.s.rows).any (odd S) = true
  · have h' : ¬ ∀ q ∈ t.s.cons ++ t.s.rows, fz (chi S) q = 0 := by
      intro H
      obtain ⟨q, hq, ho⟩ := List.any_eq_true.1 h
      have := H q hq
      rw [fz_chi, ho] at this
      exact absurd this (by decide)
    rw [ite_eq_right h', h]
    simp
  · have h' : ∀ q ∈ t.s.cons ++ t.s.rows, fz (chi S) q = 0 := by
      intro q hq
      rw [fz_chi, ite_eq_right]
      exact fun ho => h (List.any_eq_true.2 ⟨q, hq, ho⟩)
    rw [ite_eq_left h', Bool.eq_false_iff.2 h, aval_chi, pn_chi]
    simp only [Bool.cond_false, Option.elim, termV]
    rw [om_mod M hM, om_eq_ex]
    push_cast
    ring

/-- One more of `p` in a counted list. -/
def tadd (p : Term) : List (ℕ × Term) → List (ℕ × Term)
  | [] => [(1, p)]
  | q :: l => if p = q.2 then (q.1 + 1, q.2) :: l else q :: tadd p l

/-- The value of a counted list of terms. -/
noncomputable def tsumV (M : ℕ) (A : ℕ → ℂ) (l : List (ℕ × Term)) : ℂ :=
  (l.map fun q => (q.1 : ℂ) * termV M A q.2).sum

theorem tsumV_tadd (M : ℕ) (A : ℕ → ℂ) (p : Term) :
    ∀ l, tsumV M A (tadd p l) = termV M A p + tsumV M A l
  | [] => by simp [tadd, tsumV]
  | q :: l => by
    have ih := tsumV_tadd M A p l
    unfold tadd
    split_ifs with h
    · subst h
      simp only [tsumV, List.map_cons, List.sum_cons]
      push_cast
      ring
    · simp only [tsumV, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- The counted terms at the listed subsets. -/
def tallyL (M : ℕ) (t : AData) : List (List ℕ) → List (ℕ × Term)
  | [] => []
  | S :: l => match term M t S with
    | none => tallyL M t l
    | some p => tadd p (tallyL M t l)

theorem tallyL_val (M : ℕ) (hM : 0 < M) (c : ℂ) (A : ℕ → ℂ) (t : AData) :
    ∀ l, (l.map fun S => aval A t.atoms (chi S) * summand M c t.s (chi S)).sum =
      c * tsumV M A (tallyL M t l)
  | [] => by simp [tallyL, tsumV]
  | S :: l => by
    rw [List.map_cons, List.sum_cons, tallyL_val M hM c A t l, term_val M hM, tallyL]
    cases term M t S with
    | none => simp
    | some p => simp only [Option.elim, tsumV_tadd]; ring

/-- The counted terms of `t` with the boundary at `chi S`. -/
def tally (M : ℕ) (t : AData) (S : List ℕ) : List (ℕ × Term) :=
  tallyL M t (subs (t.held ++ t.s.path) S)

/-- Whether the variables still summed are distinct, off `bnd`, the inner path's in no atom, and
every variable read is one of them or in `bnd`. -/
def tabOK (bnd : List ℕ) (t : AData) : Bool :=
  decide (t.held ++ t.s.path).Nodup &&
    (t.held ++ t.s.path).all (fun x => !decide (x ∈ bnd)) &&
    t.s.path.all (fun x => !decide (x ∈ avars t.atoms)) &&
    (avars t.atoms ++ pvars t.s.phase ++ fvars (t.s.cons ++ t.s.rows)).all
      fun x => decide (x ∈ (t.held ++ t.s.path) ++ bnd)

theorem subs_sub : ∀ (ds S T : List ℕ), T ∈ subs ds S → ∀ x ∈ T, x ∈ ds ∨ x ∈ S
  | [], S, T, h, x, hx => by
    simp only [subs, List.mem_singleton] at h
    exact Or.inr (h ▸ hx)
  | d :: ds, S, T, h, x, hx => by
    rcases List.mem_append.1 h with h | h
    · rcases subs_sub ds S T h x hx with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'
    · rcases subs_sub ds (d :: S) T h x hx with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h'

theorem bsum_agree_on (G : (ℕ → ZMod 2) → ℂ) (vs : List ℕ)
    (hG : ∀ τ τ', (∀ x ∈ vs, τ x = τ' x) → G τ = G τ') :
    ∀ (ds : List ℕ) (τ τ' : ℕ → ZMod 2), (∀ x ∈ vs, x ∉ ds → τ x = τ' x) →
      bsum ds G τ = bsum ds G τ'
  | [], τ, τ', h => hG τ τ' fun x hx => h x hx (by simp)
  | d :: ds, τ, τ', h => by
    have key : ∀ b, ∀ x ∈ vs, x ∉ ds →
        Function.update τ d b x = Function.update τ' d b x := by
      intro b x hx hn
      by_cases hd : x = d
      · subst hd; simp
      · rw [Function.update_of_ne hd, Function.update_of_ne hd]
        exact h x hx (by simp [hd, hn])
    simp only [bsum]
    rw [bsum_agree_on G vs hG ds _ _ (key 0), bsum_agree_on G vs hG ds _ _ (key 1)]

/-- A sum with atoms at an assignment that agrees with `chi S` on the boundary. -/
theorem valA_tally (M : ℕ) (hM : 0 < M) (c : ℂ) (A : ℕ → ℂ) (t : AData) (bnd S : List ℕ)
    (σ : ℕ → ZMod 2) (h : tabOK bnd t = true) (hS : ∀ x ∈ S, x ∈ bnd)
    (hσ : ∀ x ∈ bnd, σ x = chi S x) : valA M c A t σ = c * tsumV M A (tally M t S) := by
  simp only [tabOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hn, hb⟩, hp⟩, hv⟩ := h
  rw [valA_flat M c A t σ hp]
  have hG : ∀ τ τ' : ℕ → ZMod 2, (∀ x ∈ (t.held ++ t.s.path) ++ bnd, τ x = τ' x) →
      aval A t.atoms τ * summand M c t.s τ = aval A t.atoms τ' * summand M c t.s τ' := by
    intro τ τ' H
    have hx : ∀ x ∈ avars t.atoms ++ pvars t.s.phase ++ fvars (t.s.cons ++ t.s.rows),
        τ x = τ' x := fun x hx => H x (hv x hx)
    have h1 := aval_agree A τ τ' t.atoms fun x h' =>
      hx x (List.mem_append_left _ (List.mem_append_left _ h'))
    have h2 : val M c { t.s with path := [] } τ = val M c { t.s with path := [] } τ' := by
      refine val_agree M c _ ((t.held ++ t.s.path) ++ bnd) τ τ' rfl ?_ H
      refine List.all_eq_true.2 fun x h' => decide_eq_true (hv x ?_)
      rw [List.append_assoc]
      exact List.mem_append_right _ h'
    have h3 : summand M c t.s τ = summand M c t.s τ' := h2
    rw [h1, h3]
  rw [bsum_agree_on _ _ hG _ σ (chi S), bsum_subs _ _ S hn, tallyL_val M hM]
  · rfl
  · exact fun x hx hxS => hb x hx (hS x hxS)
  · intro x hx hnx
    rcases List.mem_append.1 hx with h' | h'
    · exact absurd h' hnx
    · exact hσ x h'

/-- Two sums, variables possibly left in both, with the tallies `tab` at every boundary value and
one coefficient identity per pair of tallies. -/
theorem tfinal (M : ℕ) (hM : 0 < M) (cL cR : ℂ) (A : ℕ → ℂ) (tL tR : AData) (bnd : List ℕ)
    (σL σR : ℕ → ZMod 2) (tab : List (List (ℕ × Term) × List (ℕ × Term)))
    (hσ : ∀ x ∈ bnd, σL x = σR x) (hL : tabOK bnd tL = true) (hR : tabOK bnd tR = true)
    (ht : (subs bnd []).all (fun S => tab.any fun p =>
      decide (p = (tally M tL S, tally M tR S))) = true)
    (hr : ∀ p ∈ tab, cL * tsumV M A p.1 = cR * tsumV M A p.2) :
    valA M cL A tL σL = valA M cR A tR σR := by
  obtain ⟨T, hT, h1, -, -⟩ := subs_agree σL bnd [] (by simp)
  have hsub : ∀ x ∈ T, x ∈ bnd := fun x hx => (subs_sub bnd [] T hT x hx).resolve_right (by simp)
  rw [valA_tally M hM cL A tL bnd T σL hL hsub h1,
    valA_tally M hM cR A tR bnd T σR hR hsub fun x hx => (hσ x hx) ▸ h1 x hx]
  obtain ⟨p, hp, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 ht T hT)
  have := hr p hp
  rw [of_decide_eq_true he] at this
  exact this

end PSem
end ArchytasZX
