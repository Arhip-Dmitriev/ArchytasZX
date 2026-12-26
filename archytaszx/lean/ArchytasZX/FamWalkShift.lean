/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamWalkEval

/-!
# The coined walk step is the shift by `2 c - 1`

`evalR`: the entry of the reference: the register is `x - 1 + 2 c` mod `2 ^ n`. `famWalk`: `2 ^ n` times
the circuit is `2` times the reference, for every `n ≥ 1`.
-/

namespace ArchytasZX

namespace FamWalk

open IDiagram FamDiagram FamInc

theorem tB_ne {s t k a b : ℕ} (h : tB s t k a b ≠ 0) : k = a * t + b := by
  unfold tB at h
  by_contra h'
  exact h (if_neg fun g => h' g.2.2)

/-- The sum of two numbers mod `D`, scaled. -/
theorem add_val {D : ℕ} (hD : 0 < D) {φ : ℕ → ℝ} (hφ : ∀ k, φ k = 0) (o i j : ℕ) :
    rt D * tX D φ [o] [i, j] = if o % D = (i + j) % D then 1 else 0 := by
  have h0 : rt D ≠ 0 := rt_ne D hD
  have e : [o].sum % D = [i, j].sum % D ↔ o % D = (i + j) % D := by simp
  rw [tX_flat D hD φ (fun k _ => by rw [hφ, ex_zero])]
  by_cases h : o % D = (i + j) % D
  · rw [if_pos h, if_pos (e.2 h), ← rt_sq D]
    rw [show [o].length + [i, j].length = 3 from rfl]
    field_simp
  · rw [if_neg h, if_neg fun g => h (e.1 g)]; simp

/-- The digits of the input and of the output, low first, as numbers. -/
def lx (n : ℕ) (σ : ℕ → ℕ) (m : ℕ) : ℕ := lowVal 2 (fun t => σ (n + 2 + t)) m

def ly (σ : ℕ → ℕ) (m : ℕ) : ℕ := lowVal 2 (fun t => σ (1 + t)) m

/-- The register after the first shift, and after the first addition of the coin. -/
def a0 (n : ℕ) (σ : ℕ → ℕ) : ℕ := (lx n σ n + (2 ^ n - 1)) % 2 ^ n

def a1 (n : ℕ) (σ : ℕ → ℕ) : ℕ := (a0 n σ + σ 0) % 2 ^ n

theorem φw2 (n : ℕ) : φw n 2 = fun k : ℕ => (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  funext k; simp [φw]

/-- The values of the legs of `R`. -/
def VR (n : ℕ) (σ : ℕ → ℕ) (e : IEnd) : ℕ :=
  let j := e.copy.getD 0 0
  match e.node with
  | 0 => 0
  | 1 => bif e.out then lx n σ (j + 1) else bif e.pos == 0 then σ (n + 2 + j) else lx n σ j
  | 2 => bif e.out then σ 0 else σ (n + 1)
  | 3 => bif e.out then a0 n σ else lx n σ n
  | 4 => σ 0
  | 5 => bif e.out then σ 0 else bif e.pos == 0 then 0 else σ 0
  | 6 => 0
  | 7 => bif e.out then σ 0 else bif e.pos == 0 then 0 else σ 0
  | 8 => 0
  | 9 => bif e.out then a1 n σ else bif e.pos == 0 then a0 n σ else σ 0
  | 10 => bif e.out then ly σ n else bif e.pos == 0 then a1 n σ else σ 0
  | 11 => bif e.out then (bif e.pos == 0 then σ (1 + j) else ly σ j) else ly σ (j + 1)
  | _ => 0

theorem slotsR (n : ℕ) : R.slots n =
    ((⟨4, [], true, 0⟩ : IEnd) :: (List.range n).map fun j => ⟨11, [j], true, 0⟩) ++
      ((⟨2, [], false, 0⟩ : IEnd) :: (List.range n).map fun j => ⟨1, [j], false, 0⟩) := by
  simp [IDiagram.slots, R, one, upto, List.map_map, Function.comp_def]

section EvalR

variable {n : ℕ} {σ : ℕ → ℕ}

theorem lx_lt (hσ : ∀ i < 2 * n + 2, σ i < 2) {m : ℕ} (hm : m ≤ n) : lx n σ m < 2 ^ m :=
  lowVal_lt fun j hj => hσ _ (by omega)

theorem ly_lt (hσ : ∀ i < 2 * n + 2, σ i < 2) {m : ℕ} (hm : m ≤ n) : ly σ m < 2 ^ m :=
  lowVal_lt fun j hj => hσ _ (by omega)

theorem two_le_pow (j : ℕ) : 2 ≤ 2 ^ (j + 1) := by
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ]; omega

theorem weightR (hn : 0 < n) (hσ : ∀ i < 2 * n + 2, σ i < 2) :
    2 * R.weight n (powE 2 (φw n)) (VR n σ) = fou 2 (σ 0) (σ (n + 1)) *
      if ly σ n % 2 ^ n = (a1 n σ + σ 0) % 2 ^ n then 1 else 0 := by
  have hc := hσ 0 (by omega)
  have hD : 0 < 2 ^ n := by positivity
  set E := powE 2 (φw n) with hE
  set V := VR n σ with hV
  have c0 : R.col n E V 0 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) (v := 0) Nat.one_pos (by simp) fun o k _ => rfl
  have c1 : R.col n E V 1 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    refine Finset.prod_eq_one fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact if_pos ⟨hσ (n + 2 + j) (by omega), lx_lt hσ (m := j) (by omega), rfl⟩
  have c2 : R.col n E V 2 = fou 2 (σ 0) (σ (n + 1)) := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c3 : R.col n E V 3 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    show tX (2 ^ n) (φw n 2) [a0 n σ] [lx n σ n] = 1
    rw [φw2, tX_pred hD fun k _ => rfl, if_pos (by unfold a0; rw [Nat.mod_mod])]
  have c4 : R.col n E V 4 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) hc (by simp) fun o k _ => rfl
  have cB : ∀ j ∈ Finset.range (n - 1), tB 2 (2 ^ (j + 1)) (σ 0) 0 (σ 0) = 1 := fun j _ =>
    if_pos ⟨by omega, by have := two_le_pow j; omega, by omega⟩
  have c5 : R.col n E V 5 = 1 := by
    show ((upto (n - 1)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one cB
  have cX : tX 2 (φw n 0) [0] [] = rt 2 := by
    have h0 : rt 2 ≠ 0 := rt_ne 2 (by omega)
    rw [tX_flat 2 (by omega) _ (fun k _ => by rw [show φw n 0 k = 0 from rfl, ex_zero])]
    have h2 : rt 2 * rt 2 = 2 := by simpa using rt_sq 2
    simp only [List.length_cons, List.length_nil, if_true, List.sum_cons, List.sum_nil]
    push_cast
    rw [← h2]
    field_simp
  have c6 : R.col n E V 6 = rt 2 ^ (n - 1) := by
    show ((upto (n - 1)).map _).prod = _; rw [prod_upto]
    refine (Finset.prod_congr rfl fun j _ => cX).trans ?_
    rw [Finset.prod_const, Finset.card_range]
  have c7 : R.col n E V 7 = 1 := by
    show ((upto (n - 1)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one cB
  have c8 : R.col n E V 8 = rt 2 ^ (n - 1) := by
    show ((upto (n - 1)).map _).prod = _; rw [prod_upto]
    refine (Finset.prod_congr rfl fun j _ => cX).trans ?_
    rw [Finset.prod_const, Finset.card_range]
  have c9 : R.col n E V 9 = tX (2 ^ n) (φw n 0) [a1 n σ] [a0 n σ, σ 0] := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c10 : R.col n E V 10 = tX (2 ^ n) (φw n 0) [ly σ n] [a1 n σ, σ 0] := by
    show (one.map _).prod = _; rw [prod_one]; rfl
  have c11 : R.col n E V 11 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    refine Finset.prod_eq_one fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact if_pos ⟨hσ (1 + j) (by omega), ly_lt hσ (m := j) (by omega), rfl⟩
  have c12 : R.col n E V 12 = 1 := by
    show (one.map _).prod = _; rw [prod_one]
    exact z_val rfl (fun _ => rfl) (v := 0) Nat.one_pos (by simp) fun o k _ => rfl
  have x9 := add_val hD (φ := φw n 0) (fun _ => rfl) (a1 n σ) (a0 n σ) (σ 0)
  have x10 := add_val hD (φ := φw n 0) (fun _ => rfl) (ly σ n) (a1 n σ) (σ 0)
  rw [if_pos (by unfold a1; rw [Nat.mod_mod])] at x9
  have h2 : rt 2 * rt 2 = 2 := by simpa using rt_sq 2
  have hs : 2 * (rt 2 ^ (n - 1) * rt 2 ^ (n - 1)) = rt (2 ^ n) * rt (2 ^ n) := by
    rw [← mul_pow, h2, rt_sq, ← pow_succ', Nat.sub_add_cancel hn]
    push_cast
    rfl
  rw [weight_col, show R.nodes.length = 13 from rfl]
  simp only [Finset.prod_range_succ (fun t => R.col n E V t), Finset.prod_range_zero, one_mul]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ← x10]
  linear_combination (fou 2 (σ 0) (σ (n + 1)) * tX (2 ^ n) (φw n 0) [a1 n σ] [a0 n σ, σ 0] *
    tX (2 ^ n) (φw n 0) [ly σ n] [a1 n σ, σ 0]) * hs + (fou 2 (σ 0) (σ (n + 1)) * rt (2 ^ n) *
    tX (2 ^ n) (φw n 0) [ly σ n] [a1 n σ, σ 0]) * x9

theorem consR (hn : 0 < n) (hσ : ∀ i < 2 * n + 2, σ i < 2) :
    R.Cons n (powE 2 (φw n)) σ (VR n σ) := by
  have hc := hσ 0 (by omega)
  have hD : 0 < 2 ^ n := by positivity
  have hD2 : 2 ≤ 2 ^ n := by have := two_le_pow (n - 1); rwa [Nat.sub_add_cancel hn] at this
  have e1 : n - 1 + 1 = n := by omega
  refine ⟨?_, fun w hw s hs => ?_⟩
  · have hl : (R.slots n).length = 2 * n + 2 := by rw [slotsR]; simp; omega
    rw [hl, slotsR, four_range]
    simp only [List.map_append, List.map_cons, List.map_map]
    rfl
  · obtain ⟨i, hw⟩ := List.mem_iff_getElem?.1 hw
    have hi : i < 19 := (List.getElem?_eq_some_iff.1 hw).1
    interval_cases i <;> obtain rfl := Option.some.inj hw <;> word hs <;>
      simp only [VR, IDiagram.legDim, R, INode.side, powE, cond_true, cond_false, List.getD_cons_zero,
        List.getD_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero, if_true, if_false,
        Bool.false_eq_true, beq_self_eq_true, e1] <;>
      refine ⟨by first | trivial | rfl, ?_⟩ <;>
      first
        | exact Nat.one_pos
        | exact hc
        | exact lx_lt hσ (by omega)
        | exact ly_lt hσ (by omega)
        | exact Nat.mod_lt _ hD
        | exact lt_of_lt_of_le hc (two_le_pow _)
        | (simp; done)
        | omega
        | (simp; omega)

/-- A nonzero assignment is `VR`. -/
theorem onlyR (hn : 0 < n) (hσ : ∀ i < 2 * n + 2, σ i < 2) {U : IEnd → ℕ}
    (hU : R.Cons n (powE 2 (φw n)) σ U) (hne : R.weight n (powE 2 (φw n)) U ≠ 0) :
    ∀ e, R.Leg n e → U e = VR n σ e := by
  have hD : 0 < 2 ^ n := by positivity
  have e1 : n - 1 + 1 = n := by omega
  have mu : ∀ {j N}, j < N → [j] ∈ upto N := fun hj => mem_upto.2 ⟨_, hj, rfl⟩
  have m1 : [] ∈ one := mem_one.2 rfl
  have ms : ∀ {N}, N ≠ 0 → [] ∈ ifSome N := fun h => mem_ifSome.2 ⟨h, rfl⟩
  have mn : ∀ {N}, N = 0 → [] ∈ ifNone N := fun h => mem_ifNone.2 ⟨h, rfl⟩
  obtain ⟨t0, t1, t2, t3⟩ := four_slots n (⟨4, [], true, 0⟩ : IEnd) ⟨2, [], false, 0⟩
    (fun j => ⟨11, [j], true, 0⟩) (fun j => ⟨1, [j], false, 0⟩)
  rw [← slotsR] at t0 t1 t2 t3
  have w0 : U ⟨0, [], true, 0⟩ = U ⟨1, [0], false, 1⟩ := hU.at (i := 0) rfl m1
  have w1 : U ⟨1, [n - 1], true, 0⟩ = U ⟨3, [], false, 0⟩ := hU.at (i := 1) rfl m1
  have w2 : U ⟨2, [], true, 0⟩ = U ⟨4, [], false, 0⟩ := hU.at (i := 2) rfl m1
  have w3 : U ⟨3, [], true, 0⟩ = U ⟨9, [], false, 0⟩ := hU.at (i := 3) rfl m1
  have w4 : n - 1 ≠ 0 → U ⟨4, [], true, 1⟩ = U ⟨5, [0], false, 1⟩ := fun h => hU.at (i := 4) rfl (ms h)
  have w5 : n - 1 ≠ 0 → U ⟨4, [], true, 2⟩ = U ⟨7, [0], false, 1⟩ := fun h => hU.at (i := 5) rfl (ms h)
  have w6 : ∀ j < n - 1, U ⟨6, [j], true, 0⟩ = U ⟨5, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 6) rfl (mu hj)
  have w7 : n - 1 ≠ 0 → U ⟨5, [n - 2], true, 0⟩ = U ⟨9, [], false, 1⟩ :=
    fun h => hU.at (i := 7) rfl (ms h)
  have w8 : ∀ j < n - 1, U ⟨8, [j], true, 0⟩ = U ⟨7, [j], false, 0⟩ :=
    fun j hj => hU.at (i := 8) rfl (mu hj)
  have w9 : n - 1 ≠ 0 → U ⟨7, [n - 2], true, 0⟩ = U ⟨10, [], false, 1⟩ :=
    fun h => hU.at (i := 9) rfl (ms h)
  have w10 : U ⟨9, [], true, 0⟩ = U ⟨10, [], false, 0⟩ := hU.at (i := 10) rfl m1
  have w11 : U ⟨10, [], true, 0⟩ = U ⟨11, [n - 1], false, 0⟩ := hU.at (i := 11) rfl m1
  have w12 : U ⟨11, [0], true, 1⟩ = U ⟨12, [], false, 0⟩ := hU.at (i := 12) rfl m1
  have w13 : ∀ j < n - 1, U ⟨1, [j], true, 0⟩ = U ⟨1, [j + 1], false, 1⟩ :=
    fun j hj => hU.at (i := 13) rfl (mu hj)
  have w14 : ∀ j < n - 2, U ⟨5, [j], true, 0⟩ = U ⟨5, [j + 1], false, 1⟩ :=
    fun j hj => hU.at (i := 14) rfl (mu hj)
  have w15 : n - 1 = 0 → U ⟨4, [], true, 1⟩ = U ⟨9, [], false, 1⟩ :=
    fun h => hU.at (i := 15) rfl (mn h)
  have w16 : ∀ j < n - 2, U ⟨7, [j], true, 0⟩ = U ⟨7, [j + 1], false, 1⟩ :=
    fun j hj => hU.at (i := 16) rfl (mu hj)
  have w17 : n - 1 = 0 → U ⟨4, [], true, 2⟩ = U ⟨10, [], false, 1⟩ :=
    fun h => hU.at (i := 17) rfl (mn h)
  have w18 : ∀ j < n - 1, U ⟨11, [j], false, 0⟩ = U ⟨11, [j + 1], true, 1⟩ :=
    fun j hj => hU.at (i := 18) rfl (mu hj)
  have z4 := z_from hne (t := 4) rfl rfl m1 (slot_val hU t0) (by simp [INode.side])
  have b1 : ∀ j < n, U ⟨1, [j], true, 0⟩ = U ⟨1, [j], false, 0⟩ * 2 ^ j + U ⟨1, [j], false, 1⟩ :=
    fun j hj => by
      have h := col_ne hne (t := 1) rfl (mu hj)
      exact tB_ne h
  have b5 : ∀ j < n - 1, U ⟨5, [j], true, 0⟩ =
      U ⟨5, [j], false, 0⟩ * 2 ^ (j + 1) + U ⟨5, [j], false, 1⟩ :=
    fun j hj => by
      have h := col_ne hne (t := 5) rfl (mu hj)
      exact tB_ne h
  have b7 : ∀ j < n - 1, U ⟨7, [j], true, 0⟩ =
      U ⟨7, [j], false, 0⟩ * 2 ^ (j + 1) + U ⟨7, [j], false, 1⟩ :=
    fun j hj => by
      have h := col_ne hne (t := 7) rfl (mu hj)
      exact tB_ne h
  have b11 : ∀ j < n, U ⟨11, [j], false, 0⟩ = U ⟨11, [j], true, 0⟩ * 2 ^ j + U ⟨11, [j], true, 1⟩ :=
    fun j hj => by
      have h := col_ne hne (t := 11) rfl (mu hj)
      exact tB_ne h
  have l0 : U ⟨0, [], true, 0⟩ < 2 ^ 0 := hU.lt (i := 0) rfl m1
  have l3 : U ⟨3, [], true, 0⟩ < 2 ^ n := hU.lt (i := 3) rfl m1
  have l6 : ∀ j < n - 1, U ⟨6, [j], true, 0⟩ < 2 ^ 1 := fun j hj => hU.lt (i := 6) rfl (mu hj)
  have l8 : ∀ j < n - 1, U ⟨8, [j], true, 0⟩ < 2 ^ 1 := fun j hj => hU.lt (i := 8) rfl (mu hj)
  have l10 : U ⟨9, [], true, 0⟩ < 2 ^ n := hU.lt (i := 10) rfl m1
  have l12 : U ⟨11, [0], true, 1⟩ < 2 ^ 0 := hU.lt (i := 12) rfl m1
  have i1 : ∀ j < n, U ⟨1, [j], false, 1⟩ = lx n σ j := by
    intro j
    induction j with
    | zero => intro _; rw [← w0]; simpa [lx, lowVal] using l0
    | succ j ih =>
      intro hj
      rw [← w13 j (by omega), b1 j (by omega), ih (by omega), slot_val hU (t3 j (by omega))]
      rfl
  have o1 : ∀ j < n, U ⟨1, [j], true, 0⟩ = lx n σ (j + 1) := fun j hj => by
    rw [b1 j hj, i1 j hj, slot_val hU (t3 j hj)]
    rfl
  have x6 : ∀ j < n - 1, U ⟨6, [j], true, 0⟩ = 0 := fun j hj => by
    have h := col_ne hne (t := 6) rfl (mu hj)
    change tX 2 (φw n 0) [U ⟨6, [j], true, 0⟩] [] ≠ 0 at h
    have h := tX_ne (by omega) (fun _ => rfl) h
    have := l6 j hj
    simp only [List.sum_cons, List.sum_nil] at h
    omega
  have x8 : ∀ j < n - 1, U ⟨8, [j], true, 0⟩ = 0 := fun j hj => by
    have h := col_ne hne (t := 8) rfl (mu hj)
    change tX 2 (φw n 0) [U ⟨8, [j], true, 0⟩] [] ≠ 0 at h
    have h := tX_ne (by omega) (fun _ => rfl) h
    have := l8 j hj
    simp only [List.sum_cons, List.sum_nil] at h
    omega
  have i5 : ∀ j < n - 1, U ⟨5, [j], false, 1⟩ = σ 0 := by
    intro j
    induction j with
    | zero => intro h; rw [← w4 (by omega)]; exact z4 true 1 (by simp [INode.side])
    | succ j ih =>
      intro hj
      rw [← w14 j (by omega), b5 j (by omega), ih (by omega), ← w6 j (by omega), x6 j (by omega)]
      omega
  have o5 : ∀ j < n - 1, U ⟨5, [j], true, 0⟩ = σ 0 := fun j hj => by
    rw [b5 j hj, i5 j hj, ← w6 j hj, x6 j hj]; omega
  have i7 : ∀ j < n - 1, U ⟨7, [j], false, 1⟩ = σ 0 := by
    intro j
    induction j with
    | zero => intro h; rw [← w5 (by omega)]; exact z4 true 2 (by simp [INode.side])
    | succ j ih =>
      intro hj
      rw [← w16 j (by omega), b7 j (by omega), ih (by omega), ← w8 j (by omega), x8 j (by omega)]
      omega
  have o7 : ∀ j < n - 1, U ⟨7, [j], true, 0⟩ = σ 0 := fun j hj => by
    rw [b7 j hj, i7 j hj, ← w8 j hj, x8 j hj]; omega
  have i3 : U ⟨3, [], false, 0⟩ = lx n σ n := by rw [← w1, o1 _ (by omega), e1]
  have o3 : U ⟨3, [], true, 0⟩ = a0 n σ := by
    have h := col_ne hne (t := 3) rfl m1
    change tX (2 ^ n) (φw n 2) [U ⟨3, [], true, 0⟩] [U ⟨3, [], false, 0⟩] ≠ 0 at h
    rw [φw2, tX_pred hD fun k _ => rfl, i3] at h
    by_contra h'
    refine h (if_neg fun g => h' ?_)
    rwa [Nat.mod_eq_of_lt l3] at g
  have i9 : U ⟨9, [], false, 1⟩ = σ 0 := by
    by_cases h : n - 1 = 0
    · rw [← w15 h]; exact z4 true 1 (by simp [INode.side])
    · rw [← w7 h]; exact o5 _ (by omega)
  have i10 : U ⟨10, [], false, 1⟩ = σ 0 := by
    by_cases h : n - 1 = 0
    · rw [← w17 h]; exact z4 true 2 (by simp [INode.side])
    · rw [← w9 h]; exact o7 _ (by omega)
  have o9 : U ⟨9, [], true, 0⟩ = a1 n σ := by
    have h := col_ne hne (t := 9) rfl m1
    change tX (2 ^ n) (φw n 0) [U ⟨9, [], true, 0⟩] [U ⟨9, [], false, 0⟩, U ⟨9, [], false, 1⟩] ≠ 0 at h
    have h := tX_ne hD (fun _ => rfl) h
    rw [← w3, o3, i9] at h
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h
    rwa [Nat.mod_eq_of_lt l10] at h
  have p11 : ∀ j < n, U ⟨11, [j], true, 1⟩ = ly σ j := by
    intro j
    induction j with
    | zero => intro _; simpa [ly, lowVal] using l12
    | succ j ih =>
      intro hj
      rw [← w18 j (by omega), b11 j (by omega), ih (by omega), slot_val hU (t1 j (by omega))]
      rfl
  have i11 : ∀ j < n, U ⟨11, [j], false, 0⟩ = ly σ (j + 1) := fun j hj => by
    rw [b11 j hj, p11 j hj, slot_val hU (t1 j hj)]
    rfl
  have o10 : U ⟨10, [], true, 0⟩ = ly σ n := by rw [w11, i11 _ (by omega), e1]
  have key : ∀ {p q : IEnd} {v : ℕ}, U p = U q → U p = v → v = VR n σ p → v = VR n σ q →
      U p = VR n σ p ∧ U q = VR n σ q := fun h h1 h2 h3 =>
    ⟨h1.trans h2, h.symm.trans (h1.trans h3)⟩
  refine (goodR hn).leg_ind (fun x hx s hs => ?_) (fun x hx s hs => ?_) fun x hx s hs => ?_
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs; exact slot_val hU t0
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact slot_val hU (t1 j hj)
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs; exact slot_val hU t2
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact slot_val hU (t3 j hj)
  · obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hx
    have hi : i < 19 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases i <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hs; subst hs
      exact key w0 (by omega : U ⟨0, [], true, 0⟩ = 0) rfl rfl
    · rw [mem_one] at hs; subst hs
      exact key w1 (o1 _ (by omega)) rfl (by show lx n σ (n - 1 + 1) = lx n σ n; rw [e1])
    · rw [mem_one] at hs; subst hs
      exact key w2 (w2.trans (z4 false 0 (by simp [INode.side]))) rfl rfl
    · rw [mem_one] at hs; subst hs; exact key w3 o3 rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      exact key (w4 h) (z4 true 1 (by simp [INode.side])) rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      exact key (w5 h) (z4 true 2 (by simp [INode.side])) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w6 j hj) (x6 j hj) rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs; exact key (w7 h) (o5 _ (by omega)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w8 j hj) (x8 j hj) rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs; exact key (w9 h) (o7 _ (by omega)) rfl rfl
    · rw [mem_one] at hs; subst hs; exact key w10 o9 rfl rfl
    · rw [mem_one] at hs; subst hs
      exact key w11 o10 rfl (by show ly σ n = ly σ (n - 1 + 1); rw [e1])
    · rw [mem_one] at hs; subst hs; exact key w12 (p11 0 hn) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w13 j hj) (o1 j (by omega)) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w14 j hj) (o5 j (by omega)) rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs
      exact key (w15 h) (z4 true 1 (by simp [INode.side])) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w16 j hj) (o7 j (by omega)) rfl rfl
    · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs
      exact key (w17 h) (z4 true 2 (by simp [INode.side])) rfl rfl
    · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs; exact key (w18 j hj) (i11 j (by omega)) rfl rfl

/-- The entry of the reference. -/
theorem evalR (hn : 0 < n) (hσ : ∀ i < 2 * n + 2, σ i < 2) :
    2 * (R.expand n).eval (powE 2 (φw n)) σ = fou 2 (σ 0) (σ (n + 1)) *
      if ly σ n % 2 ^ n = (a1 n σ + σ 0) % 2 ^ n then 1 else 0 := by
  rw [idx_eval (goodR hn) _ σ ({()} : Finset Unit) fun _ => VR n σ, Finset.sum_singleton, weightR hn hσ]
  · exact fun _ _ => consR hn hσ
  · exact fun U hU hne => ⟨(), Finset.mem_singleton_self _, onlyR hn hσ hU hne⟩
  · exact fun _ _ _ _ _ => rfl

end EvalR

/-! ## The digits and the number -/

theorem pred_iff {D X Y : ℕ} (hX : X < D) (hY : Y < D) :
    X % D = (Y + 1) % D ↔ Y % D = (X + (D - 1)) % D := by
  rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hY]
  have h1 : (Y + 1) % D = if Y + 1 = D then 0 else Y + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (X + (D - 1)) % D = if X = 0 then D - 1 else X - 1 := by
    split_ifs with h
    · subst h; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show X + (D - 1) = X - 1 + D by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  split_ifs <;> omega

/-- The digits with both carries are those of `x - 1 + 2 c`. -/
theorem step_iff {n : ℕ} {σ : ℕ → ℕ} (hσ : ∀ i < 2 * n + 2, σ i < 2) :
    (∀ j < n, σ (1 + j) = ((σ (n + 2 + j) + cc (σ 0) (fun t => σ (n + 2 + t)) j) % 2 +
      cc (1 - σ 0) (fun t => σ (1 + t)) j) % 2) ↔ ly σ n % 2 ^ n = (a1 n σ + σ 0) % 2 ^ n := by
  have hD : 0 < 2 ^ n := by positivity
  have hx : ∀ j < n, σ (n + 2 + j) < 2 := fun j hj => hσ _ (by omega)
  have hy : ∀ j < n, σ (1 + j) < 2 := fun j hj => hσ _ (by omega)
  have hc := hσ 0 (by omega)
  have ha : (a1 n σ + σ 0) % 2 ^ n = (lx n σ n + (2 ^ n - 1) + 2 * σ 0) % 2 ^ n := by
    unfold a1 a0
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    omega
  rw [ha]
  rcases (show σ 0 = 0 ∨ σ 0 = 1 by omega) with h | h
  · have e := carry_iff (x := fun t => σ (1 + t)) (y := fun t => σ (n + 2 + t)) hy hx
    have e' := pred_iff (lx_lt hσ (le_refl n)) (ly_lt hσ (le_refl n))
    rw [h, show lx n σ n + (2 ^ n - 1) + 2 * 0 = lx n σ n + (2 ^ n - 1) from rfl, ← e']
    refine Iff.trans (forall₂_congr fun j hj => ?_) e
    have h1 := hx j hj
    have h2 := hy j hj
    simp only [cc, Nat.zero_ne_one, if_false, Nat.sub_zero, if_true, Nat.add_zero]
    rcases carry_or (fun t => σ (1 + t)) j with h3 | h3 <;> rw [h3] <;> omega
  · have e := carry_iff (x := fun t => σ (n + 2 + t)) (y := fun t => σ (1 + t)) hx hy
    rw [h, show lx n σ n + (2 ^ n - 1) + 2 * 1 = lx n σ n + 1 + 2 ^ n by omega, Nat.add_mod_right]
    refine Iff.trans (forall₂_congr fun j hj => ?_) e
    simp only [cc, Nat.sub_self, Nat.zero_ne_one, if_false, if_true, Nat.add_zero, Nat.mod_mod]

theorem dimR {n : ℕ} {e : IEnd} (he : e ∈ R.slots n) : R.legDim n e = 1 := by
  rw [slotsR] at he
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at he
  rcases he with (rfl | ⟨j, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩) <;> rfl

theorem dimSL {n : ℕ} {e : IEnd} (he : e ∈ L.slots n) : L.legDim n e = 1 :=
  dimL (((goodL n).legs e).1 (List.mem_append_left _ he))

/-- `2 ^ n` times the coined walk step is `2` times the gate on the coin and the shift of the register
by `2 c - 1`. -/
theorem famWalk (n : ℕ) (hn : 0 < n) :
    DEqual (powE 2 (φw n)) (2 ^ n) (L.expand n) 2 (R.expand n) := by
  refine idx_dequal (goodL n) (goodR hn) ?_ fun σ hσ => ?_
  · rw [List.map_congr_left fun e he => dimSL he, List.map_congr_left fun e he => dimR he, slotsL,
      slotsR]
    simp
  have hl : (L.slots n).length = 2 * n + 2 := by rw [slotsL]; simp; omega
  have hσ : ∀ i < 2 * n + 2, σ i < 2 := fun i hi => by
    have := hσ i (by omega)
    rwa [dimSL (List.getElem_mem _)] at this
  rw [evalL hσ, evalR hn hσ]
  congr 1
  exact if_congr (step_iff hσ) rfl rfl

end FamWalk

end ArchytasZX
