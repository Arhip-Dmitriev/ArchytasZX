/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumTable
import ArchytasZX.RefuteMod

/-!
# Two reduced path sums that differ at one boundary value

`fixS bnd S s` is the sum `s` with its boundary variables `bnd` at `chi S` (`fix_sound`).
`tallyT M s S` lists the counted terms of the sum `s` with the boundary at `chi S` as a formal
sum of powers of `om M`. `side_tally` reads a network's entry at `σ` off its reduced path sum,
`side_res` adds the formal sum's residue modulo a prime, the form `refute_res` takes.
-/

namespace ArchytasZX
namespace PSem

/-- A monomial with the variables `bnd` at `chi S`, none when it is 0 there. -/
def fixM (bnd S : List ℕ) : Mono → Option Mono
  | [] => some []
  | x :: m => if x ∈ bnd then (if x ∈ S then fixM bnd S m else none)
      else (fixM bnd S m).map (x :: ·)

/-- A phase polynomial with the variables `bnd` at `chi S`. -/
def fixP (bnd S : List ℕ) : Poly → Poly
  | [] => []
  | t :: P => (fixM bnd S t.1).elim (fixP bnd S P) fun m => (m, t.2) :: fixP bnd S P

/-- An F_2 polynomial with the variables `bnd` at `chi S`. -/
def fixF (bnd S : List ℕ) : F2 → F2
  | [] => []
  | m :: q => (fixM bnd S m).elim (fixF bnd S q) fun m' => m' :: fixF bnd S q

/-- A path sum with the variables `bnd` at `chi S`. -/
def fixS (bnd S : List ℕ) (s : Data) : Data :=
  ⟨s.path, fixP bnd S s.phase, s.cons.map (fixF bnd S), s.rows.map (fixF bnd S)⟩

section fix

variable {bnd S : List ℕ} {τ : ℕ → ZMod 2}

theorem mz_fixM (hτ : ∀ x ∈ bnd, τ x = chi S x) :
    ∀ m : Mono, (fixM bnd S m).elim 0 (mz τ) = mz τ m
  | [] => by simp [fixM]
  | x :: m => by
    have ih := mz_fixM hτ m
    have e : mz τ (x :: m) = τ x * mz τ m := by simp [mz]
    rw [e, ← ih, fixM]
    by_cases hb : x ∈ bnd
    · by_cases hs : x ∈ S <;> simp [hb, hs, hτ x hb, chi]
    · cases fixM bnd S m <;> simp [hb, mz]

theorem pn_fixP (hτ : ∀ x ∈ bnd, τ x = chi S x) : ∀ P : Poly, pn τ (fixP bnd S P) = pn τ P
  | [] => rfl
  | t :: P => by
    have ih := pn_fixP hτ P
    have h := mz_fixM hτ t.1
    rw [pn_cons, ← h, fixP]
    cases fixM bnd S t.1 with
    | none => simp [ih, zq0]
    | some m => simp [pn_cons, ih]

theorem fz_fixF (hτ : ∀ x ∈ bnd, τ x = chi S x) : ∀ q : F2, fz τ (fixF bnd S q) = fz τ q
  | [] => rfl
  | m :: q => by
    have ih := fz_fixF hτ q
    have h := mz_fixM hτ m
    rw [fz_cons, ← h, fixF]
    cases fixM bnd S m with
    | none => simp [ih]
    | some m' => simp [fz_cons, ih]

theorem bsum_on (f g : (ℕ → ZMod 2) → ℂ)
    (h : ∀ τ : ℕ → ZMod 2, (∀ x ∈ bnd, τ x = chi S x) → f τ = g τ) :
    ∀ (ys : List ℕ) (τ : ℕ → ZMod 2), (∀ y ∈ ys, y ∉ bnd) → (∀ x ∈ bnd, τ x = chi S x) →
      bsum ys f τ = bsum ys g τ
  | [], τ, _, hτ => h τ hτ
  | y :: ys, τ, hy, hτ => by
    have hu : ∀ b : ZMod 2, ∀ x ∈ bnd, Function.update τ y b x = chi S x := fun b x hx => by
      have hne : x ≠ y := fun e => hy y List.mem_cons_self (e ▸ hx)
      rw [Function.update_of_ne hne, hτ x hx]
    have hr : ∀ z ∈ ys, z ∉ bnd := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    simp only [bsum, bsum_on f g h ys _ hr (hu 0), bsum_on f g h ys _ hr (hu 1)]

/-- A path sum's value where the boundary is `chi S`, its boundary variables replaced. -/
theorem fix_sound (M : ℕ) (c : ℂ) (s : Data)
    (hp : s.path.all (fun y => !decide (y ∈ bnd)) = true) (hτ : ∀ x ∈ bnd, τ x = chi S x) :
    val M c s τ = val M c (fixS bnd S s) τ := by
  unfold val
  refine bsum_on _ _ (fun σ hσ => ?_) s.path τ (by simpa using hp) hτ
  have hc : (∀ q ∈ (fixS bnd S s).cons ++ (fixS bnd S s).rows, fz σ q = 0) ↔
      ∀ q ∈ s.cons ++ s.rows, fz σ q = 0 := by
    simp only [fixS, ← List.map_append, List.forall_mem_map, fz_fixF hσ]
  unfold summand
  simp only [hc]
  rw [show (fixS bnd S s).phase = fixP bnd S s.phase from rfl, pn_fixP hσ]

end fix

/-- The counted terms of `s` with the boundary at `chi S`, as a formal sum. -/
def tallyT (M : ℕ) (s : Data) (S : List ℕ) : Terms :=
  (tally M ⟨s, [], []⟩ S).map fun q => ((q.1 : ℤ), q.2.1, [])

theorem tsumV_one (M : ℕ) : ∀ l : List (ℕ × Term),
    tsumV M (fun _ => 1) l = ArchytasZX.tv (om M) [] (l.map fun q => ((q.1 : ℤ), q.2.1, []))
  | [] => by simp [tsumV, ArchytasZX.tv]
  | q :: l => by
    have ih := tsumV_one M l
    have e : tsumV M (fun _ => 1) (q :: l) =
        (q.1 : ℂ) * termV M (fun _ => 1) q.2 + tsumV M (fun _ => 1) l := by simp [tsumV]
    have h1 : (q.2.2.map fun _ : ℕ => (1 : ℂ)).prod = 1 := by simp
    rw [e, ih, List.map_cons, ArchytasZX.tv_cons, termV, h1, mono_nil]
    push_cast
    ring

theorem val_tallyT (M : ℕ) (hM : 0 < M) (c : ℂ) (s : Data) (τ : ℕ → ZMod 2)
    (h : tabOK [] ⟨s, [], []⟩ = true) :
    val M c s τ = c * ArchytasZX.tv (om M) [] (tallyT M s []) := by
  have := valA_tally M hM c (fun _ => 1) ⟨s, [], []⟩ [] [] τ h (by simp) (by simp)
  rw [tsumV_one] at this
  rw [tallyT, ← this]
  simp [valA, bsum, aval_nil]

/-- The entry at `σ` of a network whose path sum is `K` times `s` where the boundary `bnd` is
`chi S`. -/
theorem side_tally {E : Env} {N : Net} {M : ℕ} {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    {ps : List (Node × Frag)} (h : NetPSD E N M own labs dig ps) (hM : 0 < M) (σ : ℕ → ℕ)
    (hσ : InRange E N.bnd σ) (K : ℂ) (s : Data) (bnd S : List ℕ)
    (hv : ∀ τ, (∀ x ∈ bnd, τ x = chi S x) →
      val M (joinAll (ps.map Prod.snd)).c (netDataD dig N (ps.map Prod.snd)) τ = val M K s τ)
    (hok : tabOK [] ⟨s, [], []⟩ = true)
    (hτ : bnd.all (fun x => decide (dbits own (clamp N.bnd σ) x = chi S x)) = true) :
    eval E N σ = K * ArchytasZX.tv (om M) [] (tallyT M s []) := by
  rw [h.eval_eq σ hσ, hv _ (by simpa using hτ)]
  exact val_tallyT M hM K s _ hok

/-- `side_tally` with the formal sum written out and its residue `r` at `om M ↦ w` mod `p`. -/
theorem side_res {E : Env} {N : Net} {M p w r : ℕ} {σ : ℕ → ℕ} {K : ℂ} {s : Data}
    {T : Terms} (h : eval E N σ = K * ArchytasZX.tv (om M) [] (tallyT M s []))
    (hT : tallyT M s [] = T)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM : 0 < M) (hr : tmN p w M T = r) :
    eval E N σ = K * ArchytasZX.tv (om M) [] T ∧ tmv p w T = r :=
  ⟨hT ▸ h, by rw [← hr, tmN_castW p w M hp hw hM]⟩

/-- Two halves of a power of `(rt 2)⁻¹` joined, `n / 2 ^ k` in lowest terms `a / b`. -/
theorem half_pow (k r n a b : ℕ) (hb : b ≠ 0) (h : n * b = a * 2 ^ k) :
    (n : ℂ) * (rt 2)⁻¹ ^ (2 * k + r) = (a : ℂ) / (b : ℂ) * (rt 2)⁻¹ ^ r := by
  have hs : ((rt 2)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, show rt 2 ^ 2 = 2 by simpa [sq] using rt_sq' 2]
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have h' : (n : ℂ) * b = a * 2 ^ k := by exact_mod_cast h
  rw [pow_add, pow_mul, hs, ← mul_assoc, inv_pow]
  congr 1
  field_simp
  linear_combination h'

end PSem
end ArchytasZX
