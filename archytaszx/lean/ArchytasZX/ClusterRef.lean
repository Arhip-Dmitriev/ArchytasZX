/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ZXRules
import ArchytasZX.Cyclo

/-!
# The cluster stabilizer with an antipode on `q` refuted at every `n` and `d ≥ 3`

* `cfalse n`, `cspec n`: the exported circuit with the antipode and the spec, in the exporter's
  label layout.
* `refute_cluster`: the two differ at `x_0 = x_1 = 1`, all other outputs `0`.
-/

namespace ArchytasZX

namespace ClusterRef

open Finset

/-- A node of dimension index `0`. -/
def nd (k : Kind) (o i : List ℕ) (ph : ℕ := 0) : Node := ⟨k, o, i, 0, ph⟩

/-- Plus state on `a`, `b`, copied to `o`, `e`; `x` merges `w` with `y = F e`. -/
def cp (a b e y o x w : ℕ) : List Node :=
  [nd .X [a] [], nd .F [b] [a], nd .Z [o, e] [b], nd .Z [x] [w, y], nd .F [y] [e]]

/-- The circuit's chain of `k` copies from base label `c`. -/
def chainL : ℕ → ℕ → ℕ → ℕ → ℕ → List Node
  | _, _, _, _, 0 => []
  | c, o, x, lw, 1 => cp c (c + 1) (c + 2) (c + 3) o x lw
  | c, o, x, lw, k + 2 => cp c (c + 1) (c + 2) (c + 4) o x (c + 3) ++ chainL (c + 5) (c + 3) (x + 1) lw (k + 1)

/-- The circuit's nodes outside the chain, from base label `B`. -/
def headF (B : ℕ) : List Node :=
  [nd .X [B] [], nd .F [B + 1] [B]] ++ cp (B + 2) (B + 3) (B + 5) (B + 7) (B + 4) (B + 8) (B + 6) ++
    [nd .X [0] [B + 4] 1, nd .Z [B + 9] [B + 8] 2, nd .F [B + 10] [B + 9], nd .F [1] [B + 10]]

/-- The circuit with the antipode on `q`. -/
def cfalse (n : ℕ) : Net :=
  ⟨headF (n + 2) ++ chainL (n + 13) (n + 8) 2 (n + 3) n, List.range' (n + 2) (5 * n + 10),
    List.range (n + 2)⟩

/-- A spec copy: `x` and `b` copy `vin`, `pin` is `F b`. -/
def cs (vin b e x pin : ℕ) : List Node := [nd .Z [x, b] [vin], nd .F [e] [b], nd .Z [pin] [e]]

/-- The spec's chain of `k` copies from base label `c`. -/
def chainS : ℕ → ℕ → ℕ → ℕ → ℕ → List Node
  | _, _, _, _, 0 => []
  | c, pin, x, lw, 1 => cs lw c (c + 1) x pin
  | c, pin, x, lw, k + 2 => cs c (c + 1) (c + 2) x pin ++ chainS (c + 3) c (x + 1) lw (k + 1)

/-- The spec's nodes outside the chain, from base label `S`. -/
def headS (S : ℕ) : List Node :=
  [nd .Z [S] [], nd .Z [1, S + 2] [S + 1], nd .F [S + 3] [S + 2], nd .Z [0, S + 3] []]

/-- The spec. -/
def cspec (n : ℕ) : Net :=
  ⟨headS (6 * n + 12) ++ chainS (6 * n + 16) (6 * n + 13) 2 (6 * n + 12) n,
    List.range' (6 * n + 12) (3 * n + 3), List.range (n + 2)⟩

/-! ## Entries -/

theorem sum_lt (d : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ range d, (if j < d then f j else 0) = ∑ j ∈ range d, f j :=
  Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)

/-- Collapses sums of spider indicators. -/
macro "crunch" : tactic => `(tactic| simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul,
  mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range, List.forall_mem_cons,
  List.forall_mem_singleton, Finset.sum_const_zero, ite_true, List.not_mem_nil, false_implies,
  implies_true, Finset.sum_ite_irrel, sum_lt])

/-- The environment facts the refutation uses. -/
structure CEnv (E : Env) (d : ℕ) : Prop where
  pos : 0 < d
  dim : ∀ l, labDim E l = d
  dim0 : E.dimv 0 = d
  ph0 : ∀ k < d, ex (E.phase 0 k) = 1
  ph1 : ∀ k < d, ex (E.phase 1 k) = (starRingEnd ℂ) (om d) ^ k
  ph2 : ∀ k < d, ex (E.phase 2 k) = om d ^ k

theorem vX (E : Env) (σ : ℕ → ℕ) (o i : List ℕ) (ph : ℕ) :
    val E σ (nd .X o i ph) = tX (E.dimv 0) (E.phase ph) (o.map σ) (i.map σ) := rfl

theorem vZ (E : Env) (σ : ℕ → ℕ) (o i : List ℕ) (ph : ℕ) :
    val E σ (nd .Z o i ph) = tZ (E.dimv 0) (E.phase ph) (o.map σ ++ i.map σ) := rfl

theorem vF (E : Env) (σ : ℕ → ℕ) (o i : ℕ) :
    val E σ (nd .F [o] [i]) = fou (E.dimv 0) (σ o) (σ i) := rfl

theorem tZ0 {d : ℕ} {φ : ℕ → ℝ} (hφ : ∀ k < d, ex (φ k) = 1) (v : ℕ) (vs : List ℕ) :
    tZ d φ (v :: vs) = if v < d ∧ ∀ u ∈ vs, u = v then 1 else 0 := by
  rw [tZ_at d φ (v :: vs) v List.mem_cons_self]
  simp only [List.forall_mem_cons, true_and]
  split_ifs with h
  · simp [hφ v h.1]
  · rfl

theorem tXp {d : ℕ} {φ : ℕ → ℝ} (hd : 0 < d) (hφ : ∀ k < d, ex (φ k) = 1) (a : ℕ) (ha : a < d) :
    tX d φ [a] [] = if a = 0 then rt d else 0 := by
  rw [tX_flat d hd φ hφ]
  simp only [List.sum_cons, List.sum_nil, add_zero, Nat.zero_mod, Nat.mod_eq_of_lt ha,
    List.length_cons, List.length_nil, zero_add, pow_one]
  split_ifs
  · rw [← rt_sq d, ← mul_assoc, inv_mul_cancel₀ (rt_ne d hd), one_mul]
  · simp

theorem plus {d : ℕ} {φ : ℕ → ℝ} (hd : 0 < d) (hφ : ∀ k < d, ex (φ k) = 1) (b : ℕ) :
    ∑ a ∈ range d, tX d φ [a] [] * fou d b a = 1 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hd)]
  · rw [tXp hd hφ 0 hd, fou_zero]; simp [rt_ne d hd]
  · intro a ha h0
    rw [tXp hd hφ a (Finset.mem_range.1 ha), if_neg h0, zero_mul]

theorem shift {d : ℕ} {φ : ℕ → ℝ} (hd : 0 < d)
    (hφ : ∀ k < d, ex (φ k) = (starRingEnd ℂ) (om d) ^ k) (o i : ℕ) :
    tX d φ [o] [i] = if o % d = (i + 1) % d then 1 else 0 := by
  unfold tX
  have h := char_sum d hd o (i + 1)
  have hr := rt_sq d
  have hn := rt_ne d hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have : ∀ k ∈ range d, ex (φ k) * ([o].map fun o => fou d o k).prod *
      ([i].map fun i => (starRingEnd ℂ) (fou d i k)).prod =
      (om d ^ (k * o) * (starRingEnd ℂ) (om d) ^ (k * (i + 1))) / d := by
    intro k hk
    rw [hφ k (Finset.mem_range.1 hk), prod_fou, prod_conj_fou, ← hr]
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil, zero_add,
      pow_one]
    field_simp
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, h]
  split_ifs <;> simp [hdc]

theorem tZ2 {d : ℕ} {φ : ℕ → ℝ} (hφ : ∀ k < d, ex (φ k) = om d ^ k) (u v : ℕ) :
    tZ d φ [u, v] = if u < d ∧ v = u then om d ^ u else 0 := by
  rw [tZ_at d φ [u, v] u List.mem_cons_self]
  simp only [List.forall_mem_cons, true_and, List.forall_mem_singleton]
  by_cases h : u < d ∧ v = u
  · simp [h, hφ u h.1]
  · simp [h]

/-- A copy with `w` outside. -/
theorem cpL {E : Env} {d : ℕ} (hE : CEnv E d) (a b e y o x w : ℕ)
    (hab : a ≠ b) (hae : a ≠ e) (hay : a ≠ y) (hbe : b ≠ e) (hby : b ≠ y) (hey : e ≠ y)
    (hoa : o ≠ a) (hob : o ≠ b) (hoe : o ≠ e) (hoy : o ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxe : x ≠ e) (hxy : x ≠ y)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwe : w ≠ e) (hwy : w ≠ y) (σ : ℕ → ℕ) :
    sumOver (labDim E) [a, b, e, y] (prodVal E (cp a b e y o x w)) σ =
      if σ o < d ∧ σ x < d ∧ σ w = σ x then fou d (σ x) (σ o) else 0 := by
  simp only [sumOver, hE.dim, prodVal, cp, List.map, vX, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, List.cons_append, List.nil_append,
    hab, hae, hay, hbe, hby, hey, hab.symm, hae.symm, hay.symm, hbe.symm, hby.symm, hey.symm,
    hoa, hob, hoe, hoy, hxa, hxb, hxe, hxy, hwa, hwb, hwe, hwy, ite_false, ite_true]
  have hd := hE.pos
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hd)]
  swap
  · intro j hj h0
    simp [tXp hd hE.ph0 j (Finset.mem_range.1 hj), h0]
  rw [tXp hd hE.ph0 0 hd]
  simp only [fou_zero, tZ0 hE.ph0, ite_and, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range, List.forall_mem_cons,
    List.forall_mem_singleton, Finset.sum_const_zero, ite_true, List.not_mem_nil, false_implies,
    implies_true, Finset.sum_ite_irrel, mul_inv_cancel_left₀ (rt_ne d hd)]
  split_ifs <;> simp_all

/-- A copy with `w` summed. -/
theorem cpS {E : Env} {d : ℕ} (hE : CEnv E d) (a b e w y o x : ℕ)
    (hab : a ≠ b) (hae : a ≠ e) (hay : a ≠ y) (hbe : b ≠ e) (hby : b ≠ y) (hey : e ≠ y)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwe : w ≠ e) (hwy : w ≠ y)
    (hoa : o ≠ a) (hob : o ≠ b) (hoe : o ≠ e) (hoy : o ≠ y) (how : o ≠ w)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxe : x ≠ e) (hxy : x ≠ y) (hxw : x ≠ w) (σ : ℕ → ℕ) :
    sumOver (labDim E) [a, b, e, w, y] (prodVal E (cp a b e y o x w)) σ =
      if σ o < d ∧ σ x < d then fou d (σ x) (σ o) else 0 := by
  simp only [sumOver, hE.dim, prodVal, cp, List.map, vX, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, List.cons_append, List.nil_append,
    hab, hae, hay, hbe, hby, hey, hab.symm, hae.symm, hay.symm, hbe.symm, hby.symm, hey.symm,
    hwa, hwb, hwe, hwy, hwa.symm, hwb.symm, hwe.symm, hwy.symm,
    hoa, hob, hoe, hoy, how, hxa, hxb, hxe, hxy, hxw, ite_false, ite_true]
  have hd := hE.pos
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hd)]
  swap
  · intro j hj h0
    simp [tXp hd hE.ph0 j (Finset.mem_range.1 hj), h0]
  rw [tXp hd hE.ph0 0 hd]
  simp only [fou_zero, tZ0 hE.ph0, mul_inv_cancel_left₀ (rt_ne d hd)]
  crunch
  split_ifs <;> simp_all [mul_inv_cancel_left₀ (rt_ne d hd)]

/-- A spec copy with `vin` outside. -/
theorem csL {E : Env} {d : ℕ} (hE : CEnv E d) (vin b e x pin : ℕ) (hbe : b ≠ e)
    (hvb : vin ≠ b) (hve : vin ≠ e) (hxb : x ≠ b) (hxe : x ≠ e) (hpb : pin ≠ b) (hpe : pin ≠ e)
    (σ : ℕ → ℕ) :
    sumOver (labDim E) [b, e] (prodVal E (cs vin b e x pin)) σ =
      if σ x < d ∧ σ vin = σ x ∧ σ pin < d then fou d (σ pin) (σ x) else 0 := by
  simp only [sumOver, hE.dim, prodVal, cs, List.map, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, List.cons_append, List.nil_append,
    hbe, hbe.symm, hvb, hve, hxb, hxe, hpb, hpe, ite_false, ite_true, tZ0 hE.ph0]
  crunch
  split_ifs <;> simp_all [fou_symm]

/-- A spec copy with `vin` summed. -/
theorem csS {E : Env} {d : ℕ} (hE : CEnv E d) (vin b e x pin : ℕ) (hbe : b ≠ e)
    (hvb : vin ≠ b) (hve : vin ≠ e) (hxb : x ≠ b) (hxe : x ≠ e) (hxv : x ≠ vin) (hpb : pin ≠ b)
    (hpe : pin ≠ e) (hpv : pin ≠ vin) (σ : ℕ → ℕ) :
    sumOver (labDim E) [vin, b, e] (prodVal E (cs vin b e x pin)) σ =
      if σ x < d ∧ σ pin < d then fou d (σ pin) (σ x) else 0 := by
  simp only [sumOver, hE.dim, prodVal, cs, List.map, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, List.cons_append, List.nil_append,
    hbe, hbe.symm, hvb, hve, hvb.symm, hve.symm, hxb, hxe, hxv, hpb, hpe, hpv, ite_false, ite_true,
    tZ0 hE.ph0]
  crunch
  split_ifs <;> simp_all [fou_symm]

/-! ## Chains -/

theorem rt_inv_ne {d : ℕ} (hd : 0 < d) : (rt d)⁻¹ ≠ 0 := inv_ne_zero (rt_ne d hd)

/-- The circuit chain with zero outputs. -/
theorem chainL_eval {E : Env} {d : ℕ} (hE : CEnv E d) (k : ℕ) :
    ∀ (c o x lw : ℕ) (σ : ℕ → ℕ), o < c → lw < c → x + (k + 1) ≤ c →
      (∀ j < k + 1, σ (x + j) = 0) →
      sumOver (labDim E) (List.range' c (5 * (k + 1) - 1)) (prodVal E (chainL c o x lw (k + 1))) σ =
        if σ o < d ∧ σ lw = 0 then (rt d)⁻¹ ^ (k + 1) else 0 := by
  have hd := hE.pos
  induction k with
  | zero =>
    intro c o x lw σ ho hl hx h0
    have hx0 : σ x = 0 := by simpa using h0 0 (by omega)
    show sumOver _ [c, c + 1, c + 2, c + 3] (prodVal E (cp c (c + 1) (c + 2) (c + 3) o x lw)) σ = _
    rw [cpL hE c (c + 1) (c + 2) (c + 3) o x lw (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hx0, fou_zero']
    by_cases h1 : σ o < d <;> by_cases h2 : σ lw = 0 <;> simp [h1, h2, hd]
  | succ k ih =>
    intro c o x lw σ ho hl hx h0
    have hx0 : σ x = 0 := by simpa using h0 0 (by omega)
    have hr : List.range' c (5 * (k + 1 + 1) - 1) =
        [c, c + 1, c + 2, c + 3, c + 4] ++ List.range' (c + 5) (5 * (k + 1) - 1) := by
      rw [show 5 * (k + 1 + 1) - 1 = 5 + (5 * (k + 1) - 1) by omega, ← List.range'_append]; rfl
    show sumOver _ _ (prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3) ++
      chainL (c + 5) (c + 3) (x + 1) lw (k + 1))) σ = _
    rw [hr, sumOver_append]
    have hin : sumOver (labDim E) (List.range' (c + 5) (5 * (k + 1) - 1))
        (prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3) ++
          chainL (c + 5) (c + 3) (x + 1) lw (k + 1))) = fun τ =>
        prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3)) τ *
          sumOver (labDim E) (List.range' (c + 5) (5 * (k + 1) - 1))
            (prodVal E (chainL (c + 5) (c + 3) (x + 1) lw (k + 1))) τ := by
      funext τ
      have hp : prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3) ++
          chainL (c + 5) (c + 3) (x + 1) lw (k + 1)) = fun ρ =>
          prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3)) ρ *
            prodVal E (chainL (c + 5) (c + 3) (x + 1) lw (k + 1)) ρ :=
        funext fun ρ => prodVal_append E _ _ ρ
      rw [hp]
      refine sumOver_const_mul _ _ _ _ _ (prodVal_reads E _) ?_ τ
      intro l hl'
      simp only [labelsOf, List.mem_flatMap, cp, nd, Node.labels, List.mem_append, List.mem_cons,
        List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false] at hl'
      simp only [List.mem_range'_1]
      omega
    rw [hin, sumOver_congr _ _ _ (fun τ => (if σ lw = 0 then (rt d)⁻¹ ^ (k + 1) else 0) *
      prodVal E (cp c (c + 1) (c + 2) (c + 4) o x (c + 3)) τ) σ ?_]
    · rw [← mul_sumOver, cpS hE c (c + 1) (c + 2) (c + 3) (c + 4) o x (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), hx0, fou_zero']
      by_cases h1 : σ o < d <;> by_cases h2 : σ lw = 0 <;> simp [h1, h2, hd, pow_succ]
    · intro τ hτ hrng
      rw [ih (c + 5) (c + 3) (x + 1) lw τ (by omega) (by omega) (by omega) ?_]
      · have h3 : τ (c + 3) < d := by
          have := hrng (c + 3) (by simp); rwa [hE.dim] at this
        have hl' : τ lw = σ lw := hτ lw (by simp; omega)
        rw [hl']
        by_cases h2 : σ lw = 0 <;> simp [h2, h3, mul_comm]
      · intro j hj
        rw [hτ (x + 1 + j) (by simp; omega)]
        simpa [add_assoc] using h0 (1 + j) (by omega)

/-- The spec chain with zero outputs. -/
theorem chainS_eval {E : Env} {d : ℕ} (hE : CEnv E d) (k : ℕ) :
    ∀ (c pin x lw : ℕ) (σ : ℕ → ℕ), pin < c → lw < c → x + (k + 1) ≤ c →
      (∀ j < k + 1, σ (x + j) = 0) →
      sumOver (labDim E) (List.range' c (3 * (k + 1) - 1)) (prodVal E (chainS c pin x lw (k + 1)))
        σ = if σ pin < d ∧ σ lw = 0 then (rt d)⁻¹ ^ (k + 1) else 0 := by
  have hd := hE.pos
  induction k with
  | zero =>
    intro c pin x lw σ hp hl hx h0
    have hx0 : σ x = 0 := by simpa using h0 0 (by omega)
    show sumOver _ [c, c + 1] (prodVal E (cs lw c (c + 1) x pin)) σ = _
    rw [csL hE lw c (c + 1) x pin (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hx0, fou_zero]
    by_cases h1 : σ pin < d <;> by_cases h2 : σ lw = 0 <;> simp [h1, h2, hd]
  | succ k ih =>
    intro c pin x lw σ hp hl hx h0
    have hx0 : σ x = 0 := by simpa using h0 0 (by omega)
    have hr : List.range' c (3 * (k + 1 + 1) - 1) =
        [c, c + 1, c + 2] ++ List.range' (c + 3) (3 * (k + 1) - 1) := by
      rw [show 3 * (k + 1 + 1) - 1 = 3 + (3 * (k + 1) - 1) by omega, ← List.range'_append]; rfl
    show sumOver _ _ (prodVal E (cs c (c + 1) (c + 2) x pin ++
      chainS (c + 3) c (x + 1) lw (k + 1))) σ = _
    rw [hr, sumOver_append]
    have hin : sumOver (labDim E) (List.range' (c + 3) (3 * (k + 1) - 1))
        (prodVal E (cs c (c + 1) (c + 2) x pin ++ chainS (c + 3) c (x + 1) lw (k + 1))) = fun τ =>
        prodVal E (cs c (c + 1) (c + 2) x pin) τ *
          sumOver (labDim E) (List.range' (c + 3) (3 * (k + 1) - 1))
            (prodVal E (chainS (c + 3) c (x + 1) lw (k + 1))) τ := by
      funext τ
      have hp : prodVal E (cs c (c + 1) (c + 2) x pin ++ chainS (c + 3) c (x + 1) lw (k + 1)) =
          fun ρ => prodVal E (cs c (c + 1) (c + 2) x pin) ρ *
            prodVal E (chainS (c + 3) c (x + 1) lw (k + 1)) ρ :=
        funext fun ρ => prodVal_append E _ _ ρ
      rw [hp]
      refine sumOver_const_mul _ _ _ _ _ (prodVal_reads E _) ?_ τ
      intro l hl'
      simp only [labelsOf, List.mem_flatMap, cs, nd, Node.labels, List.mem_append, List.mem_cons,
        List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false] at hl'
      simp only [List.mem_range'_1]
      omega
    rw [hin, sumOver_congr _ _ _ (fun τ => (if σ lw = 0 then (rt d)⁻¹ ^ (k + 1) else 0) *
      prodVal E (cs c (c + 1) (c + 2) x pin) τ) σ ?_]
    · rw [← mul_sumOver, csS hE c (c + 1) (c + 2) x pin (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hx0, fou_zero]
      by_cases h1 : σ pin < d <;> by_cases h2 : σ lw = 0 <;> simp [h1, h2, hd, pow_succ]
    · intro τ hτ hrng
      rw [ih (c + 3) c (x + 1) lw τ (by omega) (by omega) (by omega) ?_]
      · have h3 : τ c < d := by
          have := hrng c (by simp); rwa [hE.dim] at this
        have hl' : τ lw = σ lw := hτ lw (by simp; omega)
        rw [hl']
        by_cases h2 : σ lw = 0 <;> simp [h2, h3, mul_comm]
      · intro j hj
        rw [hτ (x + 1 + j) (by simp; omega)]
        simpa [add_assoc] using h0 (1 + j) (by omega)

/-! ## Heads -/

theorem tXm {d : ℕ} {φ : ℕ → ℝ} (hd : 0 < d) (hφ : ∀ k < d, ex (φ k) = 1) (a : ℕ) :
    tX d φ [a] [] = if a % d = 0 then rt d else 0 := by
  rw [tX_flat d hd φ hφ]
  simp only [List.sum_cons, List.sum_nil, add_zero, Nat.zero_mod, List.length_cons,
    List.length_nil, zero_add, pow_one]
  split_ifs
  · exact rt_inv_mul d hd
  · simp

theorem sum_shift {d : ℕ} (hd : 2 ≤ d) (f : ℕ → ℂ) :
    ∑ z ∈ range d, (if 1 % d = (z + 1) % d then f z else 0) = f 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
  · simp
  · intro z hz h0
    have hz' := Finset.mem_range.1 hz
    rw [if_neg]
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)]
    rcases Nat.lt_or_ge (z + 1) d with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show z + 1 = d by omega, Nat.mod_self]; omega

theorem sum_anti {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ u ∈ range d, (if (1 + u) % d = 0 then f u else 0) = f (d - 1) := by
  rw [Finset.sum_eq_single_of_mem (d - 1) (Finset.mem_range.2 (by omega))]
  · rw [show 1 + (d - 1) = d by omega, Nat.mod_self, if_pos rfl]
  · intro u hu h0
    have hu' := Finset.mem_range.1 hu
    rw [if_neg]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem reads_mul {S T : List ℕ} {f g : (ℕ → ℕ) → ℂ} (hf : Reads S f) (hg : Reads T g) :
    Reads (S ++ T) (fun τ => f τ * g τ) := fun τ τ' h => by
  dsimp only
  rw [hf τ τ' fun x hx => h x (List.mem_append_left _ hx),
    hg τ τ' fun x hx => h x (List.mem_append_right _ hx)]

theorem reads_ite2 (a b : ℕ) (P : ℕ → ℕ → Prop) [∀ u v, Decidable (P u v)] (r : ℂ) :
    Reads [a, b] (fun τ => if P (τ a) (τ b) then r else 0) := fun τ τ' h => by
  dsimp only; rw [h a (by simp), h b (by simp)]

/-- The plus state into the chain's end. -/
theorem plus01 {E : Env} {d : ℕ} (hE : CEnv E d) (B : ℕ) (σ : ℕ → ℕ) (r : ℂ) :
    sumOver (labDim E) [B, B + 1] (fun τ => prodVal E [nd .X [B] [], nd .F [B + 1] [B]] τ *
      (if τ (B + 6) < d ∧ τ (B + 1) = 0 then r else 0)) σ = if σ (B + 6) < d then r else 0 := by
  have hd := hE.pos
  simp only [sumOver, hE.dim, prodVal, List.map, vX, vF, hE.dim0, List.prod_cons, List.prod_nil,
    mul_one, Function.update_apply, eq_false (by omega : B + 6 ≠ B),
    eq_false (by omega : B + 6 ≠ B + 1), eq_false (by omega : B ≠ B + 1), ite_true, ite_false,
    tXm hd hE.ph0]
  crunch
  simp only [fou_zero', sum_mod0 d hd, mul_inv_cancel_left₀ (rt_ne d hd)]
  simp [hd, rt_ne d hd]

set_option maxHeartbeats 1000000 in
/-- The circuit's head, the chain contributing `r` at `x_{B+6} < d`, `x_{B+1} = 0`. -/
theorem headF_eval {E : Env} {d : ℕ} (hE : CEnv E d) (hd3 : 3 ≤ d) (B : ℕ) (hB : 2 ≤ B)
    (σ : ℕ → ℕ) (h0 : σ 0 = 1) (h1 : σ 1 = 1) (r : ℂ) :
    sumOver (labDim E) (List.range' B 11)
      (fun τ => prodVal E (headF B) τ * (if τ (B + 6) < d ∧ τ (B + 1) = 0 then r else 0)) σ =
      r * ((rt d)⁻¹ * om d ^ (d - 1)) := by
  have hd : 0 < d := hE.pos
  have hp : (List.range' B 11).Perm
      ([B + 4, B + 9, B + 8, B + 6] ++ ([B, B + 1] ++ ([B + 2, B + 3, B + 5, B + 7] ++ [B + 10]))) := by
    have e1 : List.range' B 11 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).map (B + ·) := by
      simp [List.range'_eq_map_range, List.range_succ]
    have e2 : [B + 4, B + 9, B + 8, B + 6] ++ ([B, B + 1] ++ ([B + 2, B + 3, B + 5, B + 7] ++
        [B + 10])) = ([4, 9, 8, 6, 0, 1, 2, 3, 5, 7, 10] : List ℕ).map (B + ·) := by simp
    rw [e1, e2]
    exact List.Perm.map _ (by decide)
  have sa : ∀ (a b : List ℕ) (f : (ℕ → ℕ) → ℂ),
      sumOver (labDim E) (a ++ b) f = sumOver (labDim E) a (sumOver (labDim E) b f) :=
    fun a b f => funext fun τ => sumOver_append _ a b f τ
  rw [sumOver_perm _ hp, sa, sa, sa]
  set P : List Node := [nd .X [B] [], nd .F [B + 1] [B]] with hP
  set Q : List Node := cp (B + 2) (B + 3) (B + 5) (B + 7) (B + 4) (B + 8) (B + 6) with hQ
  set T : List Node := [nd .X [0] [B + 4] 1, nd .Z [B + 9] [B + 8] 2] with hT
  set K : (ℕ → ℕ) → ℂ := fun τ => if τ (B + 6) < d ∧ τ (B + 1) = 0 then r else 0 with hK
  set M : (ℕ → ℕ) → ℂ := fun τ => if (τ 1 + τ (B + 9)) % d = 0 then 1 else 0 with hM
  have hKr : Reads [B + 6, B + 1] K := reads_ite2 (B + 6) (B + 1) (fun u v => u < d ∧ v = 0) r
  have hMr : Reads [1, B + 9] M := reads_ite2 1 (B + 9) (fun u v => (u + v) % d = 0) 1
  have hlab : ∀ l, l ∈ labelsOf P ++ labelsOf T ++ [B + 6, B + 1] ++ [1, B + 9] →
      l = 0 ∨ l = 1 ∨ l = B ∨ l = B + 1 ∨ l = B + 4 ∨ l = B + 6 ∨ l = B + 8 ∨ l = B + 9 := by
    intro l hl
    simp only [hP, hT, labelsOf, List.mem_flatMap, nd, Node.labels, List.mem_append,
      List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false,
      List.nil_append, List.cons_append] at hl
    omega
  have hin : sumOver (labDim E) [B + 10]
      (fun τ => prodVal E (headF B) τ * K τ) =
      fun τ => ((prodVal E P τ * prodVal E T τ * K τ) * M τ) * prodVal E Q τ := by
    funext τ
    have hf : (fun τ => prodVal E (headF B) τ * K τ) = fun τ =>
        (prodVal E P τ * prodVal E Q τ * prodVal E T τ * K τ) *
          prodVal E [nd .F [B + 10] [B + 9], nd .F [1] [B + 10]] τ := by
      funext ρ
      rw [show headF B = P ++ Q ++ T ++ [nd .F [B + 10] [B + 9], nd .F [1] [B + 10]] by
        simp [headF, hP, hQ, hT]]
      simp only [prodVal_append]
      ring
    rw [hf, sumOver_const_mul _ _ (labelsOf P ++ labelsOf Q ++ labelsOf T ++ [B + 6, B + 1])]
    · have hs : sumOver (labDim E) [B + 10]
          (prodVal E [nd .F [B + 10] [B + 9], nd .F [1] [B + 10]]) τ = M τ := by
        simp only [sumOver, hE.dim, prodVal, List.map, vF, hE.dim0, List.prod_cons,
          List.prod_nil, mul_one, Function.update_apply, ite_true, hM]
        rw [← fou_sq d hd (τ 1) (τ (B + 9))]
        exact Finset.sum_congr rfl fun t _ => by
          rw [if_neg (by omega : ¬ B + 9 = B + 10), if_neg (by omega : ¬ (1 : ℕ) = B + 10)]
          exact mul_comm _ _
      rw [hs]; ring
    · exact reads_mul (reads_mul (reads_mul (prodVal_reads E P) (prodVal_reads E Q))
        (prodVal_reads E T)) hKr
    · intro l hl
      simp only [hP, hQ, hT, cp, labelsOf, List.mem_flatMap, nd, Node.labels, List.mem_append,
        List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false,
        List.nil_append, List.cons_append] at hl ⊢
      omega
  have hcp : sumOver (labDim E) [B + 2, B + 3, B + 5, B + 7]
      (sumOver (labDim E) [B + 10] (fun τ => prodVal E (headF B) τ * K τ)) =
      fun τ => (prodVal E T τ * M τ *
        (if τ (B + 4) < d ∧ τ (B + 8) < d ∧ τ (B + 6) = τ (B + 8) then
          fou d (τ (B + 8)) (τ (B + 4)) else 0)) * (prodVal E P τ * K τ) := by
    funext τ
    rw [hin, sumOver_const_mul _ _ (labelsOf P ++ labelsOf T ++ [B + 6, B + 1] ++ [1, B + 9])]
    · rw [hQ, cpL hE (B + 2) (B + 3) (B + 5) (B + 7) (B + 4) (B + 8) (B + 6) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      ring
    · intro ρ ρ' h
      have := reads_mul (reads_mul (reads_mul (prodVal_reads E P) (prodVal_reads E T)) hKr) hMr
        ρ ρ' h
      dsimp only at this ⊢
      rw [show prodVal E P ρ * prodVal E T ρ * K ρ * M ρ =
        prodVal E P ρ' * prodVal E T ρ' * K ρ' * M ρ' from this]
    · intro l hl
      have := hlab l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  rw [hcp]
  have h01 : sumOver (labDim E) [B, B + 1] (fun τ => (prodVal E T τ * M τ *
      (if τ (B + 4) < d ∧ τ (B + 8) < d ∧ τ (B + 6) = τ (B + 8) then
        fou d (τ (B + 8)) (τ (B + 4)) else 0)) * (prodVal E P τ * K τ)) =
      fun τ => (prodVal E T τ * M τ *
        (if τ (B + 4) < d ∧ τ (B + 8) < d ∧ τ (B + 6) = τ (B + 8) then
          fou d (τ (B + 8)) (τ (B + 4)) else 0)) * (if τ (B + 6) < d then r else 0) := by
    funext τ
    rw [sumOver_const_mul _ _ (labelsOf T ++ [1, B + 9] ++ [B + 4, B + 8, B + 6, B + 8])]
    · rw [hP, hK, plus01 hE B τ r]
    · intro ρ ρ' h
      have hT' := prodVal_reads E T ρ ρ' fun x hx => h x (by simp [hx])
      simp only [hM]
      rw [hT', h 1 (by simp), h (B + 9) (by simp), h (B + 4) (by simp), h (B + 8) (by simp),
        h (B + 6) (by simp)]
    · intro l hl
      simp only [hT, labelsOf, List.mem_flatMap, nd, Node.labels, List.mem_append,
        List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false,
        List.nil_append, List.cons_append] at hl ⊢
      omega
  rw [h01]
  simp only [sumOver, hE.dim, prodVal, hT, hM, List.map, vX, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, h0, h1, List.cons_append, List.nil_append,
    eq_false (by omega : (0 : ℕ) ≠ B + 4), eq_false (by omega : (0 : ℕ) ≠ B + 9), eq_false (by omega : (0 : ℕ) ≠ B + 8),
    eq_false (by omega : (0 : ℕ) ≠ B + 6), eq_false (by omega : (1 : ℕ) ≠ B + 4), eq_false (by omega : (1 : ℕ) ≠ B + 9),
    eq_false (by omega : (1 : ℕ) ≠ B + 8), eq_false (by omega : (1 : ℕ) ≠ B + 6), ite_true, ite_false]
  simp only [eq_false (by omega : B + 4 ≠ B + 6), eq_false (by omega : B + 4 ≠ B + 8), eq_false (by omega : B + 4 ≠ B + 9), eq_false (by omega : B + 9 ≠ B + 6), eq_false (by omega : B + 9 ≠ B + 8), eq_false (by omega : B + 8 ≠ B + 6), ite_false]
  simp only [shift hd hE.ph1, tZ2 hE.ph2]
  crunch
  simp only [sum_shift (by omega : 2 ≤ d), sum_anti hd]
  simp only [if_pos (show d - 1 < d by omega), sum_shift (by omega : 2 ≤ d), fou_zero]
  ring

/-- The spec's head, the chain contributing `r` at `x_{S+1} < d`, `x_S = 0`. -/
theorem headS_eval {E : Env} {d : ℕ} (hE : CEnv E d) (hd2 : 2 ≤ d) (S : ℕ) (hS : 2 ≤ S)
    (σ : ℕ → ℕ) (h0 : σ 0 = 1) (h1 : σ 1 = 1) (r : ℂ) :
    sumOver (labDim E) (List.range' S 4)
      (fun τ => prodVal E (headS S) τ * (if τ (S + 1) < d ∧ τ S = 0 then r else 0)) σ =
      r * fou d 1 1 := by
  have hd : 0 < d := hE.pos
  show sumOver (labDim E) [S, S + 1, S + 2, S + 3] _ σ = _
  simp only [sumOver, hE.dim, prodVal, headS, List.map, vZ, vF, hE.dim0, List.prod_cons,
    List.prod_nil, mul_one, Function.update_apply, h0, h1, List.cons_append, List.nil_append,
    eq_false (by omega : (0 : ℕ) ≠ S), eq_false (by omega : (0 : ℕ) ≠ S + 1), eq_false (by omega : (0 : ℕ) ≠ S + 2),
    eq_false (by omega : (0 : ℕ) ≠ S + 3), eq_false (by omega : (1 : ℕ) ≠ S), eq_false (by omega : (1 : ℕ) ≠ S + 1),
    eq_false (by omega : (1 : ℕ) ≠ S + 2), eq_false (by omega : (1 : ℕ) ≠ S + 3), eq_false (by omega : S ≠ 0),
    eq_false (by omega : S ≠ 1), ite_true, ite_false]
  simp only [tZ0 hE.ph0]
  crunch
  have h1d : 1 < d := by omega
  simp only [eq_false (by omega : S + 1 ≠ S + 3), eq_false (by omega : S + 1 ≠ S + 2), eq_false (by omega : S ≠ S + 3), eq_false (by omega : S ≠ S + 2), eq_false (by omega : S ≠ S + 1), eq_false (by omega : S + 2 ≠ S + 3), eq_false (by omega : S + 3 ≠ S + 2), eq_false (by omega : S + 2 ≠ S + 1), eq_false (by omega : S + 3 ≠ S + 1), eq_false (by omega : S + 3 ≠ S), eq_false (by omega : S + 2 ≠ S), eq_false (by omega : S + 1 ≠ S), ite_false, ite_true]
  crunch
  simp [h1d, hd, mul_comm]

/-- The spec's entry at zero chain outputs and `x_0 = x_1 = 1`. -/
theorem eval_cspec {E : Env} {d : ℕ} (hE : CEnv E d) (hd2 : 2 ≤ d) (m : ℕ) (σ : ℕ → ℕ)
    (h0 : σ 0 = 1) (h1 : σ 1 = 1) (hz : ∀ j < m + 1, σ (2 + j) = 0) :
    eval E (cspec (m + 1)) σ = (rt d)⁻¹ ^ (m + 1) * fou d 1 1 := by
  have hd : 0 < d := hE.pos
  unfold eval cspec
  dsimp only
  have hr : List.range' (6 * (m + 1) + 12) (3 * (m + 1) + 3) =
      List.range' (6 * (m + 1) + 12) 4 ++ List.range' (6 * (m + 1) + 16) (3 * (m + 1) - 1) := by
    rw [show 3 * (m + 1) + 3 = 4 + (3 * (m + 1) - 1) by omega, ← List.range'_append]
  rw [hr, sumOver_append]
  have hin : sumOver (labDim E) (List.range' (6 * (m + 1) + 16) (3 * (m + 1) - 1))
      (prodVal E (headS (6 * (m + 1) + 12) ++
        chainS (6 * (m + 1) + 16) (6 * (m + 1) + 13) 2 (6 * (m + 1) + 12) (m + 1))) = fun τ =>
      prodVal E (headS (6 * (m + 1) + 12)) τ *
        sumOver (labDim E) (List.range' (6 * (m + 1) + 16) (3 * (m + 1) - 1))
          (prodVal E (chainS (6 * (m + 1) + 16) (6 * (m + 1) + 13) 2 (6 * (m + 1) + 12) (m + 1)))
          τ := by
    funext τ
    rw [show prodVal E (headS (6 * (m + 1) + 12) ++
        chainS (6 * (m + 1) + 16) (6 * (m + 1) + 13) 2 (6 * (m + 1) + 12) (m + 1)) = fun ρ =>
        prodVal E (headS (6 * (m + 1) + 12)) ρ *
          prodVal E (chainS (6 * (m + 1) + 16) (6 * (m + 1) + 13) 2 (6 * (m + 1) + 12) (m + 1)) ρ
      from funext fun ρ => prodVal_append E _ _ ρ]
    refine sumOver_const_mul _ _ _ _ _ (prodVal_reads E _) ?_ τ
    intro l hl
    simp only [labelsOf, List.mem_flatMap, headS, nd, Node.labels, List.mem_append,
      List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false,
      List.nil_append, List.cons_append] at hl
    simp only [List.mem_range'_1]
    omega
  rw [hin, sumOver_congr _ _ _ (fun τ => prodVal E (headS (6 * (m + 1) + 12)) τ *
    (if τ (6 * (m + 1) + 12 + 1) < d ∧ τ (6 * (m + 1) + 12) = 0 then (rt d)⁻¹ ^ (m + 1) else 0))
    σ ?_]
  · exact headS_eval hE hd2 _ (by omega) σ h0 h1 _
  · intro τ hτ _
    rw [chainS_eval hE m _ _ 2 _ τ (by omega) (by omega) (by omega) ?_]
    intro j hj
    rw [hτ (2 + j) (by simp only [List.mem_range'_1]; omega)]
    exact hz j hj

/-- The circuit's entry at zero chain outputs and `x_0 = x_1 = 1`. -/
theorem eval_cfalse {E : Env} {d : ℕ} (hE : CEnv E d) (hd3 : 3 ≤ d) (m : ℕ) (σ : ℕ → ℕ)
    (h0 : σ 0 = 1) (h1 : σ 1 = 1) (hz : ∀ j < m + 1, σ (2 + j) = 0) :
    eval E (cfalse (m + 1)) σ = (rt d)⁻¹ ^ (m + 1) * ((rt d)⁻¹ * om d ^ (d - 1)) := by
  have hd : 0 < d := hE.pos
  unfold eval cfalse
  dsimp only
  have hr : List.range' (m + 1 + 2) (5 * (m + 1) + 10) =
      List.range' (m + 1 + 2) 11 ++ List.range' (m + 1 + 13) (5 * (m + 1) - 1) := by
    rw [show 5 * (m + 1) + 10 = 11 + (5 * (m + 1) - 1) by omega, ← List.range'_append]
  rw [hr, sumOver_append]
  have hin : sumOver (labDim E) (List.range' (m + 1 + 13) (5 * (m + 1) - 1))
      (prodVal E (headF (m + 1 + 2) ++ chainL (m + 1 + 13) (m + 1 + 8) 2 (m + 1 + 3) (m + 1))) =
      fun τ => prodVal E (headF (m + 1 + 2)) τ *
        sumOver (labDim E) (List.range' (m + 1 + 13) (5 * (m + 1) - 1))
          (prodVal E (chainL (m + 1 + 13) (m + 1 + 8) 2 (m + 1 + 3) (m + 1))) τ := by
    funext τ
    rw [show prodVal E (headF (m + 1 + 2) ++ chainL (m + 1 + 13) (m + 1 + 8) 2 (m + 1 + 3) (m + 1)) =
        fun ρ => prodVal E (headF (m + 1 + 2)) ρ *
          prodVal E (chainL (m + 1 + 13) (m + 1 + 8) 2 (m + 1 + 3) (m + 1)) ρ
      from funext fun ρ => prodVal_append E _ _ ρ]
    refine sumOver_const_mul _ _ _ _ _ (prodVal_reads E _) ?_ τ
    intro l hl
    simp only [labelsOf, List.mem_flatMap, headF, cp, nd, Node.labels, List.mem_append,
      List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false,
      List.nil_append, List.cons_append] at hl
    simp only [List.mem_range'_1]
    omega
  rw [hin, sumOver_congr _ _ _ (fun τ => prodVal E (headF (m + 1 + 2)) τ *
    (if τ (m + 1 + 2 + 6) < d ∧ τ (m + 1 + 2 + 1) = 0 then (rt d)⁻¹ ^ (m + 1) else 0)) σ ?_]
  · exact headF_eval hE hd3 _ (by omega) σ h0 h1 _
  · intro τ hτ _
    rw [chainL_eval hE m _ _ 2 _ τ (by omega) (by omega) (by omega) ?_]
    intro j hj
    rw [hτ (2 + j) (by simp only [List.mem_range'_1]; omega)]
    exact hz j hj

/-! ## The refutation -/

/-- The test assignment: `1` on outputs `0` and `1`, `0` elsewhere. -/
def tσ (l : ℕ) : ℕ := if l = 0 ∨ l = 1 then 1 else 0

/-- The circuit with the antipode on `q` is not the spec for `d ≥ 3`. -/
theorem refute_cluster {E : Env} {d : ℕ} (hE : CEnv E d) (hd3 : 3 ≤ d) (n : ℕ) (hn : 1 ≤ n)
    {s₁ s₂ : ℂ} (hs : s₁ ≠ 0) (hss : s₁ = s₂) {N₀ N₁ : Net} (h₀ : N₀ = cfalse n)
    (h₁ : N₁ = cspec n) : ¬ Equal E s₁ N₀ s₂ N₁ := by
  rintro ⟨-, h⟩
  subst h₀ h₁ hss
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : 0 < d := hE.pos
  have hin : InRange E (cfalse (m + 1)).bnd tσ := by
    intro l _
    rw [hE.dim]; unfold tσ; split_ifs <;> omega
  have e := h tσ hin
  have hz : ∀ j < m + 1, tσ (2 + j) = 0 := fun j _ => by unfold tσ; split_ifs <;> omega
  rw [eval_cfalse hE hd3 m tσ (by simp [tσ]) (by simp [tσ]) hz,
    eval_cspec hE (by omega) m tσ (by simp [tσ]) (by simp [tσ]) hz] at e
  have hr := rt_ne d hd
  have hp : (rt d)⁻¹ ^ (m + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hr)
  have e1 : (rt d)⁻¹ * om d ^ (d - 1) = fou d 1 1 := mul_left_cancel₀ hp (mul_left_cancel₀ hs e)
  have e2 : om d ^ (d - 1) = om d ^ 1 := by
    calc om d ^ (d - 1) = rt d * ((rt d)⁻¹ * om d ^ (d - 1)) := by rw [mul_inv_cancel_left₀ hr]
      _ = rt d * fou d 1 1 := by rw [e1]
      _ = om d ^ 1 := by rw [fou, mul_div_cancel₀ _ hr]
  rw [om_pow_eq_iff d hd, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
  omega

/-! ## Environment facts -/

/-- The phase `-k/d` in turns. -/
noncomputable def cph1 (d : ℕ) (k : ℕ) : ℝ := if k = 0 then 0 else ((d - k : ℕ) : ℝ) / d

/-- The phase `k/d` in turns. -/
noncomputable def cph2 (d : ℕ) (k : ℕ) : ℝ := (k : ℝ) / d

theorem ex_cph1 (d : ℕ) (hd : 0 < d) (k : ℕ) (hk : k < d) :
    ex (cph1 d k) = (starRingEnd ℂ) (om d) ^ k := by
  unfold cph1
  split_ifs with h
  · subst h; simp [ex_zero]
  · rw [ex_of d (d - k) 0 hd (by simp), conj_om, inv_pow]
    have h1 : om d ^ (d - k) * om d ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk.le, om_pow_self d hd]
    exact eq_inv_of_mul_eq_one_left h1

theorem ex_cph2 (d : ℕ) (hd : 0 < d) (k : ℕ) : ex (cph2 d k) = om d ^ k :=
  ex_of d k 0 hd (by simp [cph2])

theorem labDim_zero (E : Env) (h : E.labs.all (fun p => p.2 == 0) = true) (l : ℕ) :
    labDim E l = E.dimv 0 := by
  unfold labDim
  suffices ∀ L : List (ℕ × ℕ), L.all (fun p => p.2 == 0) = true → (L.lookup l).getD 0 = 0 by
    rw [this _ h]
  intro L hL
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
    simp only [List.lookup]
    split
    · simp [hL.1]
    · exact ih hL.2

end ClusterRef

end ArchytasZX
