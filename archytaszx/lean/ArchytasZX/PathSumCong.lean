/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumDigits

/-!
# Digit groups compared as congruences

The sum over `k` binary digits `Y` of `ex (Y S / 2 ^ k)` is `2 ^ k` when `2 ^ k` divides `S`,
else `0`. `congS` replaces `S` by an `S'` with `u S = S'` modulo `2 ^ k`, `u` odd, and the digits
by fresh ones; `finalC_sound` compares two sums whose groups, constraints and other phase terms
are then the same.
-/

namespace ArchytasZX
namespace PSem

open Complex

/-- A digit group `ds` of `S`, the odd factor `u`, `S'` and the fresh digits. -/
structure Grp where
  ds : List ℕ
  S : Poly
  u : ℕ
  S' : Poly
  fs : List ℕ

/-- `S` times `u`. -/
def scaleP (u : ℕ) (S : Poly) : Poly := S.map fun t => (t.1, u * t.2)

theorem pn_scaleP (τ : ℕ → ZMod 2) (u : ℕ) :
    ∀ S : Poly, pn τ (scaleP u S) = u * pn τ S
  | [] => by simp [scaleP, pn]
  | t :: S => by
    have ih := pn_scaleP τ u S
    unfold scaleP at ih ⊢
    rw [List.map_cons, pn_cons, pn_cons, ih]
    push_cast
    ring

/-- The side conditions of `congS`. -/
def congOK (M : ℕ) (g : Grp) (s : Data) : Bool :=
  dyRest M g.ds g.S g.fs [] s && decide (g.u % 2 = 1) && g.S'.all (fun t => !hasAny g.fs t.1) &&
    decide (normP (2 ^ g.ds.length) (scaleP g.u g.S) = normP (2 ^ g.ds.length) g.S')

/-- The group's terms replaced by those of `S'` on the fresh digits, put last. -/
def congS (M : ℕ) (g : Grp) (s : Data) : Data :=
  { path := s.path.drop g.ds.length ++ g.fs,
    phase := normP M (s.phase.filter (fun t => !hasAny g.ds t.1) ++
      dyTerms M (2 ^ g.ds.length) g.S' g.fs 1),
    cons := s.cons, rows := s.rows }

theorem dvd_scaled (k u : ℕ) (hu : u % 2 = 1) (a b : ℤ) (h : peq (2 ^ k) (u * a) b) :
    (((2 ^ k : ℕ) : ℤ) ∣ a ↔ ((2 ^ k : ℕ) : ℤ) ∣ b) := by
  obtain ⟨n, hn⟩ := h
  have hc : IsCoprime (((2 ^ k : ℕ) : ℤ)) ((u : ℕ) : ℤ) := by
    refine Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left k ?_)
    exact Nat.coprime_two_left.2 (Nat.odd_iff.2 hu)
  have hb : b = u * a - n * ((2 ^ k : ℕ) : ℤ) := by linarith
  constructor
  · intro ha
    rw [hb]
    exact dvd_sub (Dvd.dvd.mul_left ha _) (Dvd.intro_left n rfl)
  · intro hb'
    refine hc.dvd_of_dvd_mul_left ?_
    rw [hn]
    exact dvd_add hb' (Dvd.intro_left n rfl)

theorem cong_sound (M : ℕ) (c : ℂ) (g : Grp) (s : Data) (σ : ℕ → ZMod 2)
    (h : congOK M g s = true) : val M c s σ = val M c (congS M g s) σ := by
  obtain ⟨ds, S, u, S', fs⟩ := g
  simp only [congOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h, hu⟩, hSf⟩, hn⟩ := h
  unfold dyRest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h hSf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hKM⟩, _hM2⟩, htake⟩, hnd⟩, hnd2⟩, hfl⟩, hdc⟩, hSd⟩, hfs⟩, hP⟩ := h
  simp only [congS]
  set k := ds.length with hk
  set K := 2 ^ k with hK
  set ys := s.path.drop k with hys
  have hpath : s.path = ds ++ ys := by rw [← htake, List.take_append_drop]
  have hK0 : 0 < K := by positivity
  obtain ⟨q, hq⟩ : ∃ q, M = K * q :=
    ⟨M / K, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hKM)).symm⟩
  have hdsnd : ds.Nodup := by rw [hpath] at hnd; exact (List.nodup_append.1 hnd).1
  have hfsnd : fs.Nodup := (List.nodup_append.1 hnd2).1
  have hSfree : ∀ t ∈ S, ∀ d ∈ ds, d ∉ t.1 := fun t ht => not_hasAny (by simpa using hSd t ht)
  have hSfree' : ∀ t ∈ S', ∀ d ∈ fs, d ∉ t.1 := fun t ht => not_hasAny (by simpa using hSf t ht)
  set R := s.phase.filter (fun t => !hasAny ds t.1) with hR
  set Pd := s.phase.filter (fun t => hasAny ds t.1) with hPd
  have hRfree : ∀ t ∈ R, ∀ d ∈ ds, d ∉ t.1 := by
    intro t ht
    simp only [hR, List.mem_filter, Bool.not_eq_true'] at ht
    exact not_hasAny ht.2
  set G : (ℕ → ZMod 2) → ℂ := fun τ => if ∀ q ∈ s.cons ++ s.rows, fz τ q = 0 then
    c * ex ((pn τ R : ℝ) / M) else 0 with hG
  have hsplitL : ∀ τ, summand M c s τ = G τ * ex ((pn τ Pd : ℝ) / M) := by
    intro τ
    unfold summand
    simp only [hG]
    rw [pn_filter_split τ (fun t => hasAny ds t.1) s.phase]
    split_ifs
    · push_cast; rw [add_div, ex_add]; ring
    · ring
  have hsplitR : ∀ τ, summand M c ⟨ys ++ fs, normP M (R ++ dyTerms M K S' fs 1), s.cons, s.rows⟩ τ
      = G τ * ex ((pn τ (dyTerms M K S' fs 1) : ℝ) / M) := by
    intro τ
    unfold summand
    simp only [hG]
    rw [ex_peq hM (pn_normP τ M _), pn_append]
    split_ifs
    · push_cast; rw [add_div, ex_add]; ring
    · ring
  have hGinv : ∀ (vs : List ℕ), (∀ v ∈ vs, v ∉ fvars (s.cons ++ s.rows)) →
      (∀ t ∈ R, ∀ v ∈ vs, v ∉ t.1) → ∀ τ, ∀ y ∈ vs, ∀ b, G (Function.update τ y b) = G τ := by
    intro vs hc hr τ y hy b
    simp only [hG]
    rw [pn_update_not τ y b R (fun t ht => hr t ht y hy)]
    simp only [holds_update_not τ y b _ (hc y hy)]
  have hGds := hGinv ds hdc hRfree
  have hRfs : ∀ t ∈ R, ∀ f ∈ fs, f ∉ t.1 := by
    intro t ht f hf hft
    apply (hfs f hf).1.1
    simp only [hR, List.mem_filter] at ht
    exact List.mem_flatMap.2 ⟨t, ht.1, hft⟩
  have hGfs := hGinv fs (fun f hf => (hfs f hf).1.2) hRfs
  have hpeq : ∀ τ, peq M (pn τ Pd) (pn τ (dyTerms M K S ds 1)) := by
    intro τ
    have h1 := pn_normP τ M Pd
    rw [hP] at h1
    exact peq_trans (peq_symm h1) (pn_normP τ M _)
  have hdvd : ∀ τ, (((2 ^ k : ℕ) : ℤ) ∣ pn τ S ↔ ((2 ^ k : ℕ) : ℤ) ∣ pn τ S') := by
    intro τ
    apply dvd_scaled k u hu
    rw [← pn_scaleP]
    have h1 := pn_normP τ (2 ^ k) (scaleP u S)
    rw [hn] at h1
    exact peq_trans (peq_symm h1) (pn_normP τ _ _)
  unfold val
  dsimp only
  rw [hpath, bsum_perm _ List.perm_append_comm σ, bsum_append, bsum_append]
  apply bsum_congr
  intro τ
  rw [bsum_congr _ _ hsplitL, bsum_mul_left _ _ ds hGds, bsum_congr _ _ hsplitR,
    bsum_mul_left _ _ fs hGfs]
  congr 1
  have hL : bsum ds (fun τ' => ex ((pn τ' Pd : ℝ) / M)) τ =
      bsum ds (fun τ' => ex ((pn τ' (dyTerms M K S ds 1) : ℝ) / M)) τ :=
    bsum_congr _ _ (fun τ' => ex_peq hM (hpeq τ')) ds τ
  rw [hL, bsum_dy M K q hM hK0 hq S ds 1 hdsnd hSfree τ,
    bsum_dy M K q hM hK0 hq S' fs 1 hfsnd hSfree' τ, hfl, ← hk, hK, dyProd_geom, dyProd_geom]
  exact if_congr (hdvd τ) rfl rfl

/-- `congOK` along a list of groups. -/
def congsOK (M : ℕ) : List Grp → Data → Bool
  | [], _ => true
  | g :: gs, s => congOK M g s && congsOK M gs (congS M g s)

/-- `congS` along a list of groups. -/
def congs (M : ℕ) : List Grp → Data → Data
  | [], s => s
  | g :: gs, s => congs M gs (congS M g s)

theorem congs_sound (M : ℕ) (c : ℂ) (σ : ℕ → ZMod 2) :
    ∀ (gs : List Grp) (s : Data), congsOK M gs s = true →
      val M c s σ = val M c (congs M gs s) σ
  | [], _, _ => rfl
  | g :: gs, s, h => by
    simp only [congsOK, Bool.and_eq_true] at h
    rw [cong_sound M c g s σ h.1, congs_sound M c σ gs _ h.2]
    rfl

theorem bsum_agree_off (f : (ℕ → ZMod 2) → ℂ) (vs : List ℕ)
    (hf : ∀ τ τ', (∀ x ∈ vs, τ x = τ' x) → f τ = f τ') :
    ∀ (ys : List ℕ) (τ τ' : ℕ → ZMod 2), (∀ x ∈ vs, x ∉ ys → τ x = τ' x) →
      bsum ys f τ = bsum ys f τ'
  | [], τ, τ', h => hf τ τ' fun x hx => h x hx (by simp)
  | y :: ys, τ, τ', h => by
    have key : ∀ b : ZMod 2, bsum ys f (Function.update τ y b) =
        bsum ys f (Function.update τ' y b) := by
      intro b
      apply bsum_agree_off f vs hf ys
      intro x hx hxs
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
        exact h x hx (by simp [hxy, hxs])
    simp only [bsum, key]

/-- Whether every variable `s` reads off its path is in `vs`. -/
def freeIn (vs : List ℕ) (s : Data) : Bool := varsIn (s.path ++ vs) s

theorem val_agree_free (M : ℕ) (c : ℂ) (s : Data) (vs : List ℕ) (τ τ' : ℕ → ZMod 2)
    (hv : freeIn vs s = true) (h : ∀ x ∈ vs, τ x = τ' x) : val M c s τ = val M c s τ' := by
  unfold val
  refine bsum_agree_off _ (s.path ++ vs) (fun ρ ρ' hρ => ?_) s.path τ τ' ?_
  · exact val_agree M c { s with path := [] } (s.path ++ vs) ρ ρ' rfl hv hρ
  · intro x hx hp
    rcases List.mem_append.1 hx with h1 | h1
    · exact absurd h1 hp
    · exact h x h1

/-- Whether both sums have one path and, without it, agree by `finalOK`, reading `vs` only. -/
def finalEOK (vs : List ℕ) (sL sR : Data) : Bool :=
  decide (sL.path = sR.path) && freeIn vs sL &&
    finalOK { sL with path := [] } { sR with path := [] }

/-- Two sums equal after `congs` on each side, at assignments that agree on `vs`. -/
theorem finalC_sound (M : ℕ) (hM : 0 < M) (cL cR : ℂ) (gL gR : List Grp) (sL sR : Data)
    (vs : List ℕ) (τ τ' : ℕ → ZMod 2) (kL kR : ℕ) (hL : congsOK M gL sL = true)
    (hR : congsOK M gR sR = true) (h : finalEOK vs (congs M gL sL) (congs M gR sR) = true)
    (hkL : constK (congs M gL sL).phase = kL) (hkR : constK (congs M gR sR).phase = kR)
    (ht : ∀ x ∈ vs, τ x = τ' x) (hc : cL * om M ^ kL = cR * om M ^ kR) :
    val M cL sL τ = val M cR sR τ' := by
  rw [congs_sound M cL τ gL sL hL, congs_sound M cR τ' gR sR hR]
  generalize congs M gL sL = a at *
  generalize congs M gR sR = b at *
  simp only [finalEOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hv⟩, hf⟩ := h
  rw [val_agree_free M cL a vs τ τ' hv ht]
  unfold val
  rw [hp]
  apply bsum_congr
  intro ρ
  exact final_sound M hM cL cR { a with path := [] } { b with path := [] } ρ kL kR hf hkL hkR hc

/-! ## By bit masks -/

/-- `f n`, `n` reduced to a numeral first. -/
def atNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem atNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : atNat n f = f n := by cases n <;> rfl

/-- The bits of the folded `ds`. -/
def fmask (ds : List ℕ) : ℕ := maskOf (ds.map fold) 0

/-- `hasAny`, the variables given by their mask. -/
def hasM (D : ℕ) (m : Mono) : Bool := m.any fun v => D.testBit (fold v)

theorem testBit_fmask (ds : List ℕ) (v : ℕ) : (fmask ds).testBit (fold v) = decide (v ∈ ds) := by
  have h : fold v ∈ ds.map fold ↔ v ∈ ds :=
    ⟨fun h => by
      obtain ⟨w, hw, e⟩ := List.mem_map.1 h
      exact fold_inj e ▸ hw, fun h => List.mem_map_of_mem h⟩
  rw [fmask, testBit_maskOf, Nat.zero_testBit, Bool.false_or]
  exact decide_eq_decide.2 h

theorem hasM_eq (ds : List ℕ) (m : Mono) : hasM (fmask ds) m = hasAny ds m := by
  unfold hasM hasAny
  congr 1
  funext v
  exact testBit_fmask ds v

/-- Whether no variable of `C` has its bit in `D`. -/
def freeM (D : ℕ) (C : List F2) : Bool := C.all fun q => q.all fun t => !hasM D t

theorem freeM_sound {ds : List ℕ} {C : List F2} (h : freeM (fmask ds) C = true) :
    ∀ d ∈ ds, d ∉ fvars C := by
  intro d hd hm
  obtain ⟨q, hq, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
  have := List.all_eq_true.1 (List.all_eq_true.1 h q hq) t ht
  rw [hasM_eq, Bool.not_eq_true'] at this
  exact not_hasAny this d hd hm

/-- `P ++ Q` normalised, `Q` merged into a normal `P`. -/
def addNP (M : ℕ) (P Q : Poly) : Poly :=
  if normalP M P = true then
    let b := normP M Q
    mergeH M (P.length + b.length) P b
  else normP M (P ++ Q)

theorem pn_addNP (σ : ℕ → ZMod 2) (M : ℕ) (P Q : Poly) :
    peq M (pn σ (addNP M P Q)) (pn σ (P ++ Q)) := by
  unfold addNP
  split_ifs
  · refine peq_trans (pn_mergeH σ M _ _ _) ?_
    rw [pn_append]
    obtain ⟨n, hn⟩ := pn_normP σ M Q
    exact ⟨n, by linear_combination hn⟩
  · exact pn_normP σ M _

/-- `congOK` by masks. -/
def congOKB (M : ℕ) (g : Grp) (s : Data) : Bool :=
  atNat (fmask g.ds) fun D => atNat (fmask g.fs) fun F =>
    decide (0 < M) && decide (M % (2 ^ g.ds.length) = 0) && decide (M % 2 = 0) &&
    decide (s.path.take g.ds.length = g.ds) && nodupF (s.path.map fold) &&
    nodupF ((g.fs ++ s.path.drop g.ds.length).map fold) && decide (g.fs.length = g.ds.length) &&
    freeM D (s.cons ++ s.rows) && g.S.all (fun t => !hasM D t.1) &&
    s.phase.all (fun t => !hasM F t.1) && freeM F (s.cons ++ s.rows) &&
    decide (normP M (s.phase.filter fun t => hasM D t.1) =
      normP M (dyTerms M (2 ^ g.ds.length) g.S g.ds 1)) &&
    decide (g.u % 2 = 1) && g.S'.all (fun t => !hasM F t.1) &&
    decide (normP (2 ^ g.ds.length) (scaleP g.u g.S) = normP (2 ^ g.ds.length) g.S')

theorem congOKB_sound (M : ℕ) (g : Grp) (s : Data) (h : congOKB M g s = true) :
    congOK M g s = true := by
  simp only [congOKB, atNat_eq, hasM_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  have n5 := List.Nodup.of_map _ (nodupF_nodup _ h5)
  have n6 := List.Nodup.of_map _ (nodupF_nodup _ h6)
  have f8 := freeM_sound h8
  have f11 := freeM_sound h11
  have f10 : ∀ f ∈ g.fs, f ∉ pvars s.phase := by
    intro f hf hm
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
    have := List.all_eq_true.1 h10 t ht
    rw [Bool.not_eq_true'] at this
    exact not_hasAny this f hf hm
  have a1 : g.ds.all (fun d => !decide (d ∈ fvars (s.cons ++ s.rows))) = true :=
    List.all_eq_true.2 fun d hd => by simpa using f8 d hd
  have a2 : g.fs.all (fun f => !decide (f ∈ pvars s.phase) &&
      !decide (f ∈ fvars (s.cons ++ s.rows)) && !decide (f ∈ fvars [])) = true :=
    List.all_eq_true.2 fun f hf => by
      rw [decide_eq_false (f10 f hf), decide_eq_false (f11 f hf)]
      simp [fvars]
  simp only [congOK, dyRest, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, decide_eq_true n5⟩, decide_eq_true n6⟩, h7⟩, a1⟩, h9⟩,
    a2⟩, h12⟩, h13⟩, h14⟩, h15⟩

/-- `congS` by masks, the new terms merged into the others. -/
def congSB (M : ℕ) (g : Grp) (s : Data) : Data :=
  atNat (fmask g.ds) fun D =>
    { path := s.path.drop g.ds.length ++ g.fs,
      phase := addNP M (s.phase.filter fun t => !hasM D t.1)
        (dyTerms M (2 ^ g.ds.length) g.S' g.fs 1),
      cons := s.cons, rows := s.rows }

theorem congSB_val (M : ℕ) (hM : 0 < M) (c : ℂ) (g : Grp) (s : Data) (σ : ℕ → ZMod 2) :
    val M c (congSB M g s) σ = val M c (congS M g s) σ := by
  simp only [congSB, atNat_eq, hasM_eq]
  unfold val congS
  apply bsum_congr
  intro τ
  unfold summand
  dsimp only
  rw [ex_peq hM (pn_addNP τ M _ _), ex_peq hM (pn_normP τ M _)]

/-- `congOKB` along a list of groups. -/
def congsOKB (M : ℕ) : List Grp → Data → Bool
  | [], _ => true
  | g :: gs, s => congOKB M g s && congsOKB M gs (congSB M g s)

/-- `congSB` along a list of groups. -/
def congsB (M : ℕ) : List Grp → Data → Data
  | [], s => s
  | g :: gs, s => congsB M gs (congSB M g s)

theorem congsB_sound (M : ℕ) (hM : 0 < M) (c : ℂ) (σ : ℕ → ZMod 2) :
    ∀ (gs : List Grp) (s : Data), congsOKB M gs s = true →
      val M c s σ = val M c (congsB M gs s) σ
  | [], _, _ => rfl
  | g :: gs, s, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [cong_sound M c g s σ (congOKB_sound M g s h1), ← congSB_val M hM,
      congsB_sound M hM c σ gs _ h2]
    rfl

/-- `finalEOK`, the variables read checked by a mask. -/
def finalEB (vs : List ℕ) (sL sR : Data) : Bool :=
  decide (sL.path = sR.path) &&
    (atNat (fmask (sL.path ++ vs)) fun V =>
      sL.phase.all (fun t => t.1.all fun x => V.testBit (fold x)) &&
        (sL.cons ++ sL.rows).all fun q => q.all fun t => t.all fun x => V.testBit (fold x)) &&
    finalOK { sL with path := [] } { sR with path := [] }

theorem finalEB_sound (vs : List ℕ) (sL sR : Data) (h : finalEB vs sL sR = true) :
    finalEOK vs sL sR = true := by
  simp only [finalEB, atNat_eq, testBit_fmask, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, List.all_eq_true.2 fun x hx => ?_⟩, h4⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    exact List.all_eq_true.1 (List.all_eq_true.1 h2 t ht) x hx
  · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 q hq) t ht) x hx

/-- `finalC_sound` by masks. -/
theorem finalCB_sound (M : ℕ) (hM : 0 < M) (cL cR : ℂ) (gL gR : List Grp) (sL sR : Data)
    (vs : List ℕ) (τ τ' : ℕ → ZMod 2) (kL kR : ℕ) (hL : congsOKB M gL sL = true)
    (hR : congsOKB M gR sR = true) (h : finalEB vs (congsB M gL sL) (congsB M gR sR) = true)
    (hkL : constK (congsB M gL sL).phase = kL) (hkR : constK (congsB M gR sR).phase = kR)
    (ht : ∀ x ∈ vs, τ x = τ' x) (hc : cL * om M ^ kL = cR * om M ^ kR) :
    val M cL sL τ = val M cR sR τ' := by
  rw [congsB_sound M hM cL τ gL sL hL, congsB_sound M hM cR τ' gR sR hR]
  exact finalC_sound M hM cL cR [] [] _ _ vs τ τ' kL kR rfl rfl (finalEB_sound _ _ _ h) hkL hkR ht hc

end PSem
end ArchytasZX
