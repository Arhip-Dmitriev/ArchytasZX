/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQramEval

/-!
# The entries of the phase form

`evalR`: address and data are unchanged, and the data qubit at the address is added to the target.
`famQram`: `sqrt 2 ^ (2 ^ n)` times the circuit is the phase form, for every `n`.
-/

namespace ArchytasZX

namespace FamQram

open IDiagram FamDiagram FamInc FamWalk

/-! ## Entries of the generators -/

/-- The X spider of dimension `D` with phase `v k / D` adds `D - v`. -/
theorem tX_back {D v : ℕ} (hD : 0 < D) (hv : v ≤ D) {φ : ℕ → ℝ} (hφ : ∀ k, φ k = (v : ℝ) * k / (D : ℝ))
    (o i : ℕ) : tX D φ [o] [i] = if o % D = (i + (D - v)) % D then 1 else 0 := by
  rw [← tX_shift_by D hD (D - v) o i]
  unfold tX
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ex (φ k) = ex (-(((D - v : ℕ) : ℝ) * k / (D : ℝ))) := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have e : φ k = -(((D - v : ℕ) : ℝ) * k / (D : ℝ)) + (k : ℝ) := by
      rw [hφ k, Nat.cast_sub hv]
      field_simp
      ring
    have h1 : ex (k : ℝ) = 1 := by
      have := ex_npow 1 k
      have h0 : ex 1 = 1 := by
        unfold ex
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      rw [h0, one_pow, mul_one] at this
      exact this.symm
    have h2 : ∀ a b : ℝ, ex (a + b) = ex a * ex b := fun a b => by
      unfold ex
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, h2, h1, mul_one]
  rw [h]

theorem ex_half : ex (1 / 2) = -1 := by
  unfold ex
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem tZ_one {D m : ℕ} (hm : m < D) (φ : ℕ → ℝ) : tZ D φ [m] = ex (φ m) := by
  unfold tZ
  rw [Finset.sum_eq_single m (fun j _ hj => if_neg fun h => hj (h m (by simp)).symm)
    (fun h => absurd (Finset.mem_range.2 hm) h), if_pos (by simp)]

theorem fou_two {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    fou 2 a b = if a = 1 ∧ b = 1 then -(rt 2)⁻¹ else (rt 2)⁻¹ := by
  have h : om 2 = -1 := by
    unfold om
    rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have e : fou 2 a b = om 2 ^ (a * b) * (rt 2)⁻¹ := by rw [fou, div_eq_mul_inv]
  rw [e, h]
  interval_cases a <;> interval_cases b <;> simp

/-- Four Fourier gates with a sign between the first two. -/
theorem sum_four {t t' x : ℕ} (ht : t < 2) (ht' : t' < 2) (hx : x < 2) :
    ∑ y ∈ Finset.range 2, ∑ u ∈ Finset.range 2, ∑ w ∈ Finset.range 2,
      fou 2 y t * fou 2 u y * fou 2 w u * fou 2 t' w * (if x = 1 ∧ y = 1 then -1 else 1) =
      if t' % 2 = (t + x) % 2 then 1 else 0 := by
  have h2 : (rt 2)⁻¹ * (rt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, rt_sq]; norm_num
  have h4 : (rt 2)⁻¹ ^ 4 = 1 / 4 := by
    rw [show (rt 2)⁻¹ ^ 4 = ((rt 2)⁻¹ * (rt 2)⁻¹) * ((rt 2)⁻¹ * (rt 2)⁻¹) by ring, h2]; norm_num
  have f00 := fou_two (a := 0) (b := 0) (by omega) (by omega)
  have f01 := fou_two (a := 0) (b := 1) (by omega) (by omega)
  have f10 := fou_two (a := 1) (b := 0) (by omega) (by omega)
  have f11 := fou_two (a := 1) (b := 1) (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  generalize (rt 2)⁻¹ = r at *
  interval_cases t <;> interval_cases t' <;> interval_cases x <;>
    simp only [f00, f01, f10, f11] <;> norm_num <;> ring_nf <;> (try rw [h4]) <;> (try norm_num)

theorem phase3 (n v k : ℕ) : φq n (16 * v + 3) k = (v : ℝ) * k / ((2 ^ n : ℕ) : ℝ) := by
  have h1 : (16 * v + 3) % 16 = 3 := by omega
  have h2 : (16 * v + 3) / 16 = v := by omega
  simp only [φq, h1, h2, if_true]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## The phase form -/

section EvalR

variable {n : ℕ} {σ : ℕ → ℕ}

abbrev P3 := ℕ × ℕ × ℕ

def B3 : Finset P3 := Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2

theorem mem_B3 {p : P3} : p ∈ B3 ↔ p.1 < 2 ∧ p.2.1 < 2 ∧ p.2.2 < 2 := by simp [B3]

/-- The address digits below `m` as a number. -/
def lx (n : ℕ) (σ : ℕ → ℕ) (m : ℕ) : ℕ := lowVal 2 (ai n σ) m

/-- The address in copy `v`, `0` when it is `v`. -/
def sh (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) : ℕ := (ad n σ + (2 ^ n - v)) % 2 ^ n

/-- The values of the legs of `R`: the values between the Fourier gates are free. -/
def VR (n : ℕ) (σ : ℕ → ℕ) (p : P3) (e : IEnd) : ℕ :=
  let j := e.copy.getD 0 0
  match e.node with
  | 0 => 0
  | 1 => bif e.out then lx n σ (j + 1) else if e.pos = 0 then ai n σ j else lx n σ j
  | 2 => ad n σ
  | 3 => bif e.out then sh n σ j else ad n σ
  | 4 => xi n σ j
  | 5 => bif e.out then sh n σ j * 2 + xi n σ j else if e.pos = 0 then sh n σ j else xi n σ j
  | 6 => bif e.out then (sh n σ j * 2 + xi n σ j) * 2 + p.1
      else if e.pos = 0 then sh n σ j * 2 + xi n σ j else p.1
  | 7 => (sh n σ j * 2 + xi n σ j) * 2 + p.1
  | 8 => bif e.out then p.1 else ti n σ
  | 9 => p.1
  | 10 => bif e.out then p.2.1 else p.1
  | 11 => bif e.out then p.2.2 else p.2.1
  | 12 => bif e.out then tO n σ else p.2.2
  | 13 => bif e.out then (if e.pos = 0 then dig (ad n σ) j else ad n σ % 2 ^ j)
      else ad n σ % 2 ^ (j + 1)
  | _ => 0

theorem slotsR (n : ℕ) : R.slots n = six n (2 ^ n) (fun j => ⟨13, [j], true, 0⟩)
    (fun v => ⟨4, [v], true, 0⟩) ⟨12, [], true, 0⟩ (fun j => ⟨1, [j], false, 0⟩)
    (fun v => ⟨4, [v], false, 0⟩) ⟨8, [], false, 0⟩ := by
  simp [IDiagram.slots, R, six, one, upto, List.map_map, Function.comp_def]

theorem ad_lt (ha : ∀ j < n, ai n σ j < 2) : ad n σ < 2 ^ n := lowVal_lt ha

theorem lx_lt (ha : ∀ j < n, ai n σ j < 2) {m : ℕ} (hm : m ≤ n) : lx n σ m < 2 ^ m :=
  lowVal_lt fun j hj => ha j (by omega)

theorem dig_ad (ha : ∀ j < n, ai n σ j < 2) : ∀ j < n, dig (ad n σ) j = ai n σ j :=
  lowVal_inj (fun j _ => dig_lt _ j) ha (by rw [low_dig, Nat.mod_eq_of_lt (ad_lt ha)]; rfl)

theorem sh_lt (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) : sh n σ v < 2 ^ n := Nat.mod_lt _ (by positivity)

theorem sh_zero (ha : ∀ j < n, ai n σ j < 2) {v : ℕ} (hv : v < 2 ^ n) :
    sh n σ v = 0 ↔ v = ad n σ := by
  have hA := ad_lt ha
  unfold sh
  by_cases h : ad n σ < v
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show ad n σ + (2 ^ n - v) = ad n σ - v + 2 ^ n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem weightR (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2) {p : P3}
    (hp : p ∈ B3) : R.weight n (powE 2 (φq n)) (VR n σ p) =
      fou 2 p.1 (ti n σ) * fou 2 p.2.1 p.1 * fou 2 p.2.2 p.2.1 * fou 2 (tO n σ) p.2.2 *
        (if xi n σ (ad n σ) = 1 ∧ p.1 = 1 then -1 else 1) := by
  obtain ⟨hy, hu, hw⟩ := mem_B3.1 hp
  have hN : 0 < 2 ^ n := by positivity
  have hA := ad_lt ha
  set E := powE 2 (φq n) with hE
  set V := VR n σ p with hV
  have c0 : R.col n E V 0 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) (v := 0) Nat.one_pos (by simp) fun o k _ => rfl
  have c1 : R.col n E V 1 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    refine Finset.prod_eq_one fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact if_pos ⟨ha j hj, lx_lt ha (m := j) (by omega), rfl⟩
  have c2 : R.col n E V 2 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) hA (by simp) fun o k _ => rfl
  have c3 : R.col n E V 3 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    refine Finset.prod_eq_one fun v hv => ?_
    have hv := Finset.mem_range.1 hv
    show tX (2 ^ n) (φq n (16 * v + 3)) [sh n σ v] [ad n σ] = 1
    rw [tX_back hN hv.le (phase3 n v), if_pos (by unfold sh; rw [Nat.mod_mod])]
  have c4 : R.col n E V 4 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v hv => z_val rfl (fun _ => rfl) (hx v (Finset.mem_range.1 hv))
      (by simp) fun o k _ => rfl
  have c5 : R.col n E V 5 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v hv => if_pos ⟨sh_lt n σ v, hx v (Finset.mem_range.1 hv), rfl⟩
  have b5 : ∀ v < 2 ^ n, sh n σ v * 2 + xi n σ v < 2 ^ (n + 1) := fun v hv => by
    have := sh_lt n σ v
    have := hx v hv
    rw [pow_succ]; omega
  have c6 : R.col n E V 6 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v hv => if_pos ⟨b5 v (Finset.mem_range.1 hv), hy, rfl⟩
  have c7 : R.col n E V 7 = if xi n σ (ad n σ) = 1 ∧ p.1 = 1 then -1 else 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    have h : ∀ v < 2 ^ n, tZ (2 ^ (n + 2)) (φq n 4) [(sh n σ v * 2 + xi n σ v) * 2 + p.1] =
        if v = ad n σ ∧ xi n σ v = 1 ∧ p.1 = 1 then -1 else 1 := fun v hv => by
      have := b5 v hv
      rw [tZ_one (by rw [pow_succ]; omega)]
      have hz := sh_zero ha hv
      have := hx v hv
      by_cases g : v = ad n σ ∧ xi n σ v = 1 ∧ p.1 = 1
      · have h0 := hz.2 g.1
        rw [if_pos g, h0, g.2.1, g.2.2, ← ex_half]
        simp [φq]
      · have h3 : (sh n σ v * 2 + xi n σ v) * 2 + p.1 ≠ 3 := fun h3 =>
          g ⟨hz.1 (by omega), by omega, by omega⟩
        rw [if_neg g, ← ex_zero]
        simp [φq, h3]
    refine (Finset.prod_congr rfl fun v hv => h v (Finset.mem_range.1 hv)).trans ?_
    rw [Finset.prod_eq_single (ad n σ) (fun v _ hne => if_neg fun g => hne g.1)
      fun g => absurd (Finset.mem_range.2 hA) g]
    simp
  have c8 : R.col n E V 8 = fou 2 p.1 (ti n σ) := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c9 : R.col n E V 9 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) hy (by simp) fun o k _ => rfl
  have c10 : R.col n E V 10 = fou 2 p.2.1 p.1 := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c11 : R.col n E V 11 = fou 2 p.2.2 p.2.1 := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c12 : R.col n E V 12 = fou 2 (tO n σ) p.2.2 := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c13 : R.col n E V 13 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j _ => if_pos ⟨dig_lt _ j, Nat.mod_lt _ (by positivity), dig_step _ j⟩
  have c14 : R.col n E V 14 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) (v := 0) Nat.one_pos (by simp) fun o k _ => rfl
  rw [weight_col, show R.nodes.length = 15 from rfl]
  simp only [Finset.prod_range_succ (fun t => R.col n E V t), Finset.prod_range_zero, one_mul]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]
  ring

theorem consR (hS : Same n σ) (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2)
    {p : P3} (hp : p ∈ B3) : R.Cons n (powE 2 (φq n)) σ (VR n σ p) := by
  obtain ⟨hy, hu, hw⟩ := mem_B3.1 hp
  have hA := ad_lt ha
  have p1 : ∀ {x : ℕ}, x < 2 → x < 2 ^ 1 := fun h => h
  have b5 : ∀ v < 2 ^ n, sh n σ v * 2 + xi n σ v < 2 ^ (n + 1) := fun v hv => by
    have := sh_lt n σ v
    have := hx v hv
    rw [pow_succ]; omega
  refine ⟨?_, fun w hw' s hs => ?_⟩
  · rw [slotsR]
    exact six_map (fun j hj => (dig_ad ha j hj).trans (hS.1 j hj).symm)
      (fun v hv => (hS.2 v hv).symm) rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl
  · obtain ⟨i, hw'⟩ := List.mem_iff_getElem?.1 hw'
    have hi : i < 18 := (List.getElem?_eq_some_iff.1 hw').1
    interval_cases i <;> obtain rfl := Option.some.inj hw'
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs; exact ⟨rfl, Nat.one_pos⟩
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      have e1 : n - 1 + 1 = n := by omega
      refine ⟨?_, lx_lt ha (m := n - 1 + 1) (by omega)⟩
      show lx n σ (n - 1 + 1) = ad n σ
      rw [e1]; rfl
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      refine ⟨?_, hA⟩
      show ad n σ = ad n σ % 2 ^ (n - 1 + 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h), Nat.mod_eq_of_lt hA]
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs
      refine ⟨rfl, ?_⟩
      have e : R.legDim n ⟨2, [], true, v + 1⟩ = n :=
        legDim_all (x := R.nodes[2]) rfl (by simp [R, INode.side]) (by simp [R, INode.side]; omega)
      show ad n σ < 2 ^ R.legDim n ⟨2, [], true, v + 1⟩
      rwa [e]
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, sh_lt n σ v⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, p1 (hx v hv)⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, b5 v hv⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs
      refine ⟨rfl, ?_⟩
      have e : R.legDim n ⟨9, [], true, v + 1⟩ = 1 :=
        legDim_all (x := R.nodes[9]) rfl (by simp [R, INode.side]) (by simp [R, INode.side]; omega)
      show p.1 < 2 ^ R.legDim n ⟨9, [], true, v + 1⟩
      rwa [e]
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs
      refine ⟨rfl, ?_⟩
      have := b5 v hv
      show (sh n σ v * 2 + xi n σ v) * 2 + p.1 < 2 ^ (n + 2)
      rw [pow_succ 2 (n + 1)]; omega
    · rw [mem_one] at hs; subst hs; exact ⟨rfl, p1 hy⟩
    · rw [mem_one] at hs; subst hs; exact ⟨rfl, p1 hy⟩
    · rw [mem_one] at hs; subst hs; exact ⟨rfl, p1 hu⟩
    · rw [mem_one] at hs; subst hs; exact ⟨rfl, p1 hw⟩
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      have e : ad n σ % 2 ^ 0 = 0 := by rw [pow_zero, Nat.mod_one]
      exact ⟨e, Nat.mod_lt _ (by positivity)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, lx_lt ha (m := j + 1) (by omega)⟩
    · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs; subst h; exact ⟨rfl, Nat.one_pos⟩
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, Nat.mod_lt _ (by positivity)⟩
    · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs; subst h; exact ⟨rfl, Nat.one_pos⟩

/-- A nonzero assignment is one of `VR`, and address and data are unchanged. -/
theorem onlyR (ha : ∀ j < n, ai n σ j < 2) {U : IEnd → ℕ} (hU : R.Cons n (powE 2 (φq n)) σ U)
    (hne : R.weight n (powE 2 (φq n)) U ≠ 0) :
    Same n σ ∧ ∃ p ∈ B3, ∀ e, R.Leg n e → U e = VR n σ p e := by
  have hN : 0 < 2 ^ n := by positivity
  have hA := ad_lt ha
  have mu : ∀ {j N}, j < N → [j] ∈ upto N := fun hj => mem_upto.2 ⟨_, hj, rfl⟩
  have ms : n ≠ 0 → [] ∈ ifSome n := fun h => mem_ifSome.2 ⟨h, rfl⟩
  have mn : n = 0 → [] ∈ ifNone n := fun h => mem_ifNone.2 ⟨h, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := six_at (n := n) (N := 2 ^ n) (f := fun j => ⟨13, [j], true, 0⟩)
    (f' := fun v => ⟨4, [v], true, 0⟩) (p := ⟨12, [], true, 0⟩) (g := fun j => ⟨1, [j], false, 0⟩)
    (g' := fun v => ⟨4, [v], false, 0⟩) (q := ⟨8, [], false, 0⟩)
  rw [← slotsR] at s1 s2 s3 s4 s5 s6
  have w0 : n ≠ 0 → U ⟨0, [], true, 0⟩ = U ⟨1, [0], false, 1⟩ := fun h => hU.at (i := 0) rfl (ms h)
  have w1 : n ≠ 0 → U ⟨1, [n - 1], true, 0⟩ = U ⟨2, [], false, 0⟩ :=
    fun h => hU.at (i := 1) rfl (ms h)
  have w2 : n ≠ 0 → U ⟨2, [], true, 0⟩ = U ⟨13, [n - 1], false, 0⟩ :=
    fun h => hU.at (i := 2) rfl (ms h)
  have w3 : ∀ v < 2 ^ n, U ⟨2, [], true, v + 1⟩ = U ⟨3, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 3) rfl (mu hv)
  have w4 : ∀ v < 2 ^ n, U ⟨3, [v], true, 0⟩ = U ⟨5, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 4) rfl (mu hv)
  have w5 : ∀ v < 2 ^ n, U ⟨4, [v], true, 1⟩ = U ⟨5, [v], false, 1⟩ :=
    fun v hv => hU.at (i := 5) rfl (mu hv)
  have w6 : ∀ v < 2 ^ n, U ⟨5, [v], true, 0⟩ = U ⟨6, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 6) rfl (mu hv)
  have w7 : ∀ v < 2 ^ n, U ⟨9, [], true, v + 1⟩ = U ⟨6, [v], false, 1⟩ :=
    fun v hv => hU.at (i := 7) rfl (mu hv)
  have w8 : ∀ v < 2 ^ n, U ⟨6, [v], true, 0⟩ = U ⟨7, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 8) rfl (mu hv)
  have w9 : U ⟨8, [], true, 0⟩ = U ⟨9, [], false, 0⟩ := hU.at (i := 9) rfl m1
  have w10 : U ⟨9, [], true, 0⟩ = U ⟨10, [], false, 0⟩ := hU.at (i := 10) rfl m1
  have w11 : U ⟨10, [], true, 0⟩ = U ⟨11, [], false, 0⟩ := hU.at (i := 11) rfl m1
  have w12 : U ⟨11, [], true, 0⟩ = U ⟨12, [], false, 0⟩ := hU.at (i := 12) rfl m1
  have w13 : n ≠ 0 → U ⟨13, [0], true, 1⟩ = U ⟨14, [], false, 0⟩ := fun h => hU.at (i := 13) rfl (ms h)
  have w14 : ∀ j < n - 1, U ⟨1, [j], true, 0⟩ = U ⟨1, [j + 1], false, 1⟩ :=
    fun j hj => hU.at (i := 14) rfl (mu hj)
  have w15 : n = 0 → U ⟨0, [], true, 0⟩ = U ⟨2, [], false, 0⟩ := fun h => hU.at (i := 15) rfl (mn h)
  have w16 : ∀ j < n - 1, U ⟨13, [j], false, 0⟩ = U ⟨13, [j + 1], true, 1⟩ :=
    fun j hj => hU.at (i := 16) rfl (mu hj)
  have x0 : U ⟨0, [], true, 0⟩ = 0 := by
    by_cases h : n = 0
    · have l : U ⟨0, [], true, 0⟩ < 2 ^ 0 := hU.lt (i := 15) rfl (mn h)
      simpa using l
    · have l : U ⟨0, [], true, 0⟩ < 2 ^ 0 := hU.lt (i := 0) rfl (ms h)
      simpa using l
  have b1 : ∀ j < n, U ⟨1, [j], true, 0⟩ = ai n σ j * 2 ^ j + U ⟨1, [j], false, 1⟩ := fun j hj => by
    have g := col_ne hne (t := 1) rfl (mu hj)
    have e := (tB_all g).2.2
    have h4 : U ⟨1, [j], false, 0⟩ = ai n σ j := slot_val hU (s4 j hj)
    rw [← h4]
    exact e
  have i1 : ∀ j < n, U ⟨1, [j], false, 1⟩ = lx n σ j := by
    intro j
    induction j with
    | zero => intro h; rw [← w0 (by omega), x0]; rfl
    | succ j ih =>
      intro hj
      rw [← w14 j (by omega), b1 j (by omega), ih (by omega)]
      rfl
  have o1 : ∀ j < n, U ⟨1, [j], true, 0⟩ = lx n σ (j + 1) := fun j hj => by
    rw [b1 j hj, i1 j hj]
    rfl
  have i2 : U ⟨2, [], false, 0⟩ = ad n σ := by
    by_cases h : n = 0
    · rw [← w15 h, x0]
      subst h
      rfl
    · rw [← w1 h, o1 _ (by omega), Nat.sub_add_cancel (by omega)]
      rfl
  have z2 : ∀ o k, k < ((R.nodes[2]).side n [] o).length → U ⟨2, [], o, k⟩ = ad n σ := fun o k hk =>
    z_from hne (t := 2) (x := R.nodes[2]) (o' := false) (k' := 0) rfl rfl m1 i2 Nat.one_pos o k hk
  have z4 : ∀ v < 2 ^ n, ∀ o k, k < ((R.nodes[4]).side n [v] o).length → U ⟨4, [v], o, k⟩ = xi n σ v :=
    fun v hv o k hk => z_from hne (t := 4) (x := R.nodes[4]) (o' := false) (k' := 0) rfl rfl (mu hv)
      (slot_val hU (s5 v hv)) Nat.one_pos o k hk
  have i3 : ∀ v < 2 ^ n, U ⟨3, [v], false, 0⟩ = ad n σ := fun v hv => by
    rw [← w3 v hv]
    exact z2 true (v + 1) (by simp [R, INode.side]; omega)
  have o3 : ∀ v < 2 ^ n, U ⟨3, [v], true, 0⟩ = sh n σ v := fun v hv => by
    have l : U ⟨3, [v], true, 0⟩ < 2 ^ n := hU.lt (i := 4) rfl (mu hv)
    have g := col_ne hne (t := 3) rfl (mu hv)
    change tX (2 ^ n) (φq n (16 * v + 3)) [U ⟨3, [v], true, 0⟩] [U ⟨3, [v], false, 0⟩] ≠ 0 at g
    rw [tX_back hN hv.le (phase3 n v), i3 v hv] at g
    by_contra h'
    refine g (if_neg fun e => h' ?_)
    rwa [Nat.mod_eq_of_lt l] at e
  have i5 : ∀ v < 2 ^ n, U ⟨5, [v], false, 0⟩ = sh n σ v ∧ U ⟨5, [v], false, 1⟩ = xi n σ v :=
    fun v hv => ⟨(w4 v hv).symm.trans (o3 v hv), (w5 v hv).symm.trans
      (z4 v hv true 1 (by simp [R, INode.side]))⟩
  have o5 : ∀ v < 2 ^ n, U ⟨5, [v], true, 0⟩ = sh n σ v * 2 + xi n σ v := fun v hv => by
    have g := col_ne hne (t := 5) rfl (mu hv)
    have e : U ⟨5, [v], true, 0⟩ = U ⟨5, [v], false, 0⟩ * 2 + U ⟨5, [v], false, 1⟩ := (tB_all g).2.2
    rwa [(i5 v hv).1, (i5 v hv).2] at e
  have z9 : ∀ o k, k < ((R.nodes[9]).side n [] o).length → U ⟨9, [], o, k⟩ = U ⟨9, [], true, 0⟩ :=
    fun o k hk => z_from hne (t := 9) (x := R.nodes[9]) (o' := true) (k' := 0) rfl rfl m1 rfl
      (by simp [R, INode.side]) o k hk
  have i6 : ∀ v < 2 ^ n, U ⟨6, [v], false, 1⟩ = U ⟨9, [], true, 0⟩ := fun v hv => by
    rw [← w7 v hv]
    exact z9 true (v + 1) (by simp [R, INode.side]; omega)
  have o6 : ∀ v < 2 ^ n, U ⟨6, [v], true, 0⟩ = (sh n σ v * 2 + xi n σ v) * 2 + U ⟨9, [], true, 0⟩ :=
    fun v hv => by
      have g := col_ne hne (t := 6) rfl (mu hv)
      have e : U ⟨6, [v], true, 0⟩ = U ⟨6, [v], false, 0⟩ * 2 + U ⟨6, [v], false, 1⟩ := (tB_all g).2.2
      rwa [← w6 v hv, o5 v hv, i6 v hv] at e
  have b13 : ∀ j < n, U ⟨13, [j], true, 1⟩ < 2 ^ j ∧ U ⟨13, [j], false, 0⟩ =
      U ⟨13, [j], true, 0⟩ * 2 ^ j + U ⟨13, [j], true, 1⟩ := fun j hj => by
    have g := col_ne hne (t := 13) rfl (mu hj)
    exact (tB_all g).2
  have d13 : ∀ i, i < n → U ⟨13, [n - 1 - i], false, 0⟩ = ad n σ % 2 ^ (n - 1 - i + 1) := by
    intro i
    induction i with
    | zero =>
      intro h
      rw [Nat.sub_zero, ← w2 (by omega), z2 true 0 (by simp [R, INode.side]),
        Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hA]
    | succ i ih =>
      intro h
      have ih := ih (by omega)
      obtain ⟨l, e⟩ := b13 (n - 1 - i) (by omega)
      rw [ih] at e
      have := (dig_split e l).2
      rw [w16 _ (by omega), show n - 1 - (i + 1) + 1 = n - 1 - i by omega, this]
  have j13 : ∀ j < n, U ⟨13, [j], false, 0⟩ = ad n σ % 2 ^ (j + 1) := fun j hj => by
    have := d13 (n - 1 - j) (by omega)
    rwa [show n - 1 - (n - 1 - j) = j by omega] at this
  have o13 : ∀ j < n, U ⟨13, [j], true, 0⟩ = dig (ad n σ) j ∧ U ⟨13, [j], true, 1⟩ = ad n σ % 2 ^ j :=
    fun j hj => by
      obtain ⟨l, e⟩ := b13 j hj
      rw [j13 j hj] at e
      exact dig_split e l
  have x14 : U ⟨14, [], false, 0⟩ = 0 := by
    by_cases h : n = 0
    · have l : U ⟨14, [], false, 0⟩ < 2 ^ 0 := hU.lt (i := 17) rfl (mn h)
      simpa using l
    · have l : U ⟨13, [0], true, 1⟩ < 2 ^ 0 := hU.lt (i := 13) rfl (ms h)
      rw [← w13 h]
      simpa using l
  have hS : Same n σ := ⟨fun j hj => ((slot_val hU (s1 j hj)).symm.trans (o13 j hj).1).trans
    (dig_ad ha j hj), fun v hv => (slot_val hU (s2 v hv)).symm.trans
    (z4 v hv true 0 (by simp [R, INode.side]))⟩
  refine ⟨hS, (U ⟨9, [], true, 0⟩, U ⟨10, [], true, 0⟩, U ⟨11, [], true, 0⟩), mem_B3.2
    ⟨hU.lt (i := 10) rfl m1, hU.lt (i := 11) rfl m1, hU.lt (i := 12) rfl m1⟩, ?_⟩
  rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
  have ht : t < 15 := (List.getElem?_eq_some_iff.1 hx).1
  simp only at hx hc hk
  interval_cases t <;> obtain rfl := Option.some.inj hx
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    subst hk; exact x0
  · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact slot_val hU (s4 j hj)
      · exact i1 j hj
    · subst hk; exact o1 j hj
  · rw [mem_one] at hc; subst hc; exact z2 o k hk
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact i3 v hv
    · exact o3 v hv
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc; exact z4 v hv o k hk
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact (i5 v hv).1
      · exact (i5 v hv).2
    · subst hk; exact o5 v hv
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact (w6 v hv).symm.trans (o5 v hv)
      · exact i6 v hv
    · subst hk; exact o6 v hv
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    subst hk; exact (w8 v hv).symm.trans (o6 v hv)
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact slot_val hU s6
    · exact w9.trans (z9 false 0 (by simp [R, INode.side]))
  · rw [mem_one] at hc; subst hc; exact z9 o k hk
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact w10.symm
    · rfl
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact w11.symm
    · rfl
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact w12.symm
    · exact slot_val hU s3
  · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    · subst hk; exact j13 j hj
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact (o13 j hj).1
      · exact (o13 j hj).2
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    subst hk; exact x14

open Classical in
theorem evalR (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2) (hi : ti n σ < 2)
    (ho : tO n σ < 2) : (R.expand n).eval (powE 2 (φq n)) σ =
      if Same n σ ∧ tO n σ % 2 = (ti n σ + xi n σ (ad n σ)) % 2 then 1 else 0 := by
  rw [idx_eval (goodR n) _ σ (if Same n σ then B3 else ∅) fun p => VR n σ p]
  · by_cases h : Same n σ
    · rw [if_pos h, Finset.sum_congr rfl fun p hp => weightR ha hx hp, B3, Finset.sum_product]
      simp only [Finset.sum_product]
      rw [sum_four hi ho (hx _ (ad_lt ha))]
      simp [h]
    · rw [if_neg h, if_neg fun g => h g.1, Finset.sum_empty]
  · intro p hp
    split_ifs at hp with g
    · exact consR g ha hx hp
    · simp at hp
  · intro U hU hne
    obtain ⟨g, p, hp, h⟩ := onlyR ha hU hne
    exact ⟨p, by rwa [if_pos g], h⟩
  · intro p _ q _ h
    have e1 := h ⟨9, [], true, 0⟩ ⟨_, rfl, m1, by simp [INode.side]⟩
    have e2 := h ⟨10, [], true, 0⟩ ⟨_, rfl, m1, by simp [INode.side]⟩
    have e3 := h ⟨11, [], true, 0⟩ ⟨_, rfl, m1, by simp [INode.side]⟩
    exact Prod.ext e1 (Prod.ext e2 e3)

end EvalR

theorem dimL {n : ℕ} {e : IEnd} (he : e ∈ L.slots n) : L.legDim n e = 1 := by
  rw [slotsL] at he
  rcases six_mem he with ⟨j, -, rfl⟩ | ⟨v, -, rfl⟩ | rfl | ⟨j, -, rfl⟩ | ⟨v, -, rfl⟩ | rfl <;> rfl

theorem dimR {n : ℕ} {e : IEnd} (he : e ∈ R.slots n) : R.legDim n e = 1 := by
  rw [slotsR] at he
  rcases six_mem he with ⟨j, -, rfl⟩ | ⟨v, -, rfl⟩ | rfl | ⟨j, -, rfl⟩ | ⟨v, -, rfl⟩ | rfl <;> rfl

/-- `sqrt 2 ^ (2 ^ n)` times the address comparison circuit is the phase form. -/
theorem famQram (n : ℕ) :
    DEqual (powE 2 (φq n)) (rt 2 ^ 2 ^ n) (L.expand n) 1 (R.expand n) := by
  have hl : (L.slots n).length = 2 * (n + 2 ^ n + 1) := by rw [slotsL, six_length]
  have hr : (R.slots n).length = 2 * (n + 2 ^ n + 1) := by rw [slotsR, six_length]
  refine idx_dequal (goodL n) (goodR n) ?_ fun σ hσ => ?_
  · rw [List.map_congr_left fun e he => dimL he, List.map_congr_left fun e he => dimR he]
    simp only [List.map_const', hl, hr]
  have hσ : ∀ i < 2 * (n + 2 ^ n + 1), σ i < 2 := fun i hi => by
    have h := hσ i (by rwa [hl])
    rwa [dimL (List.getElem_mem _)] at h
  have hN : 0 < 2 ^ n := by positivity
  have ha : ∀ j < n, ai n σ j < 2 := fun j hj => hσ _ (by omega)
  have hx : ∀ v < 2 ^ n, xi n σ v < 2 := fun v hv => hσ _ (by omega)
  rw [evalL ha hx, evalR ha hx (hσ _ (by omega)) (hσ _ (by omega)), one_mul]

end FamQram

end ArchytasZX
