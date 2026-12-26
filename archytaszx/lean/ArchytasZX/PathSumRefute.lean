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

/-- `fixM` by the bit masks of the two lists. -/
def fixMB (b t : ℕ) : Mono → Option Mono
  | [] => some []
  | x :: m => bif b.testBit x then (bif t.testBit x then fixMB b t m else none)
      else (fixMB b t m).map (x :: ·)

/-- `fixP` by the bit masks of the two lists. -/
def fixPB (b t : ℕ) : Poly → Poly
  | [] => []
  | u :: P => (fixMB b t u.1).elim (fixPB b t P) fun m => (m, u.2) :: fixPB b t P

/-- `fixF` by the bit masks of the two lists. -/
def fixFB (b t : ℕ) : F2 → F2
  | [] => []
  | m :: q => (fixMB b t m).elim (fixFB b t q) fun m' => m' :: fixFB b t q

/-- `fixS` by the bit masks of the two lists. -/
def fixSB (b t : ℕ) (s : Data) : Data :=
  ⟨s.path, fixPB b t s.phase, s.cons.map (fixFB b t), s.rows.map (fixFB b t)⟩

theorem fixMB_eq (bnd S : List ℕ) : ∀ m : Mono, fixMB (maskOf bnd 0) (maskOf S 0) m = fixM bnd S m
  | [] => rfl
  | x :: m => by
    rw [fixMB, fixM, fixMB_eq bnd S m, testBit_maskOf, testBit_maskOf]
    simp only [Nat.zero_testBit, Bool.false_or, Bool.cond_decide]

theorem fixPB_eq (bnd S : List ℕ) : ∀ P : Poly, fixPB (maskOf bnd 0) (maskOf S 0) P = fixP bnd S P
  | [] => rfl
  | u :: P => by rw [fixPB, fixP, fixMB_eq, fixPB_eq bnd S P]

theorem fixFB_eq (bnd S : List ℕ) : ∀ q : F2, fixFB (maskOf bnd 0) (maskOf S 0) q = fixF bnd S q
  | [] => rfl
  | m :: q => by rw [fixFB, fixF, fixMB_eq, fixFB_eq bnd S q]

/-- `fix_sound` by the bit masks `b` and `t` of the two lists. -/
theorem fixB_sound {bnd S : List ℕ} {τ : ℕ → ZMod 2} (M : ℕ) (c : ℂ) (s : Data) (b t : ℕ)
    (hm : ((maskOf bnd 0).beq b && (maskOf S 0).beq t) = true)
    (hp : s.path.all (fun y => !b.testBit y) = true) (hτ : ∀ x ∈ bnd, τ x = chi S x) :
    val M c s τ = val M c (fixSB b t s) τ := by
  rw [Bool.and_eq_true] at hm
  obtain ⟨hb, ht⟩ := hm
  have hb := Nat.eq_of_beq_eq_true hb
  have ht := Nat.eq_of_beq_eq_true ht
  subst hb ht
  have e : fixSB (maskOf bnd 0) (maskOf S 0) s = fixS bnd S s := by
    unfold fixSB fixS
    rw [fixPB_eq, funext (fixFB_eq bnd S)]
  rw [e]
  refine fix_sound M c s ?_ hτ
  simpa only [testBit_maskOf, Nat.zero_testBit, Bool.false_or] using hp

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

/-- Whether the digits of `v` from `i` on are the bits of `t` at `xs`. -/
def rowT (t v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, x :: xs => (digit 2 i v).beq (bif t.testBit x then 1 else 0) && rowT t v (i + 1) xs

theorem rowT_spec (t v : ℕ) : ∀ (xs : List ℕ) (i : ℕ), rowT t v i xs = true →
    ∀ (j : ℕ) (hj : j < xs.length), digit 2 (i + j) v = bif t.testBit xs[j] then 1 else 0
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | x :: xs, i, h, j, hj => by
    simp only [rowT, Bool.and_eq_true] at h
    cases j with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ j =>
      have := rowT_spec t v xs (i + 1) h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

/-- Whether the values `P` of the labels `ls` give their digits `bnd` the bits of `S`, whose mask
is `t`. -/
def bndT (dig : ℕ → List ℕ) (ls bnd S : List ℕ) (P : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ls == P.map Prod.fst && nodupF ls && bnd == P.flatMap (fun e => dig e.1) &&
    (maskOf S 0).beq t &&
    P.all fun e => e.2.blt (2 ^ (dig e.1).length) && rowT t e.2 0 (dig e.1)

/-- The boundary facts of `side_tally` from one pass over the values `P` of `σ`. -/
theorem bnd_tab {E : Env} {N : Net} {M : ℕ} {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    {ps : List (Node × Frag)} (h : NetPSD E N M own labs dig ps) (σ : ℕ → ℕ) (bnd S : List ℕ)
    (P : List (ℕ × ℕ)) (t : ℕ) (hP : ∀ l, σ l = (P.lookup l).getD 0)
    (hc : bndT dig N.bnd bnd S P t = true) :
    InRange E N.bnd σ ∧
      bnd.all (fun x => decide (dbits own (clamp N.bnd σ) x = chi S x)) = true := by
  simp only [bndT, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hl, hn⟩, hb⟩, ht⟩, hr⟩ := hc
  have hn := nodupF_nodup _ hn
  have ht := Nat.eq_of_beq_eq_true ht
  have hv : ∀ e ∈ P, σ e.1 = e.2 := fun e he => by
    rw [hP, lookup_of_mem P e.1 e.2 (hl ▸ hn) he]; rfl
  have hm : ∀ e ∈ P, e.1 ∈ N.bnd := fun e he => hl ▸ List.mem_map.2 ⟨e, he, rfl⟩
  have hs : ∀ e ∈ P, e.1 ∈ labs := fun e he => h.sub _ (List.mem_append_right _ (hm e he))
  constructor
  · intro l hx
    rw [hl] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [hv e he, h.dims _ (hs e he)]
    have := (hr e he).1
    simpa [Nat.blt_eq] using this
  · rw [List.all_eq_true]
    intro x hx
    rw [hb] at hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hd := rowT_spec t e.2 _ 0 (hr e he).2 i hi
    rw [zero_add] at hd
    rw [decide_eq_true_eq, dbits_get h.ownok _ (hs e he) hi, clamp, if_pos (hm e he), hv e he, hd,
      ← ht, testBit_maskOf, chi]
    by_cases hS : (dig e.1)[i] ∈ S <;> simp [hS]

/-- `side_tally` with the formal sum written out and its residue `r` at `om M ↦ w` mod `p`. -/
theorem side_res {E : Env} {N : Net} {M p w r : ℕ} {σ : ℕ → ℕ} {K : ℂ} {s : Data}
    {T : Terms} (h : eval E N σ = K * ArchytasZX.tv (om M) [] (tallyT M s []))
    (hT : tallyT M s [] = T)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM : 0 < M) (hr : tmN p w M T = r) :
    eval E N σ = K * ArchytasZX.tv (om M) [] T ∧ tmv p w T = r :=
  ⟨hT ▸ h, by rw [← hr, tmN_castW p w M hp hw hM]⟩

end PSem
end ArchytasZX
