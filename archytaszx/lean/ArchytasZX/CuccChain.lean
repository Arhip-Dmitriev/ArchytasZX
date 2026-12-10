/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.CuccCell
import ArchytasZX.ChainEval
import ArchytasZX.ChainPair
import ArchytasZX.AdderCarry

/-!
# The cuccaro chain at every copy count

The chain of `k` cuccaro cells (`ch k`): the base an identity on the carry pair, copy `j` the
cell `NL` relabelled by `g` and shifted by `68 j`, its inner carry wire (`r`) on the previous
open pair, its outer carry wire (`c`) the new open pair. Copy `j` holds digit `j` (MSB first)
of the registers `a` (labels `ai j`, `ao j`) and `b` (`bi j`, `bo j`).

`ch_closed`: `eval (ch k) σ = K ^ k · [zout = zin ∧ a out = a in] · ∑ₑ carrySum`, the carry
chain over the digit sums `a j + b j` with output digits `bo j` and carry-in `zin`.
-/

namespace ArchytasZX.CuccChain

open ArchytasZX ArchytasZX.PSem ArchytasZX.CuccCell Finset

/-- A phase table entry in eighths of a turn. -/
noncomputable def phF (t : List ℕ) : ℕ → ℝ := fun v => ((t.getD v 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)

/-- The cell's phase tables by index. -/
def cellT (p : ℕ) : List ℕ := ([[], [0, 7], [0, 1], [0, 7], [0, 1], [0, 1], [0, 1], [0, 7], [0, 7], [0, 1], [0, 7], [0, 1], [0, 1], [0, 1], [0, 7], [0, 7], [0, 1], [0, 7], [0, 1], [0, 1], [0, 1], [0, 7], [0, 7], [0, 1], [0, 7], [0, 1], [0, 1], [0, 1], [0, 7]] : List (List ℕ)).getD p []

theorem phF_of (k : ℕ) (hk : 0 < k) (t t' : List ℕ) (h : t'.map (· * k) = t) :
    (fun v => ((t.getD v 0 : ℕ) : ℝ) / ((8 * k : ℕ) : ℝ)) = phF t' := by
  funext v
  subst h
  simp only [phF, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t'[v]? <;> simp; field_simp

theorem cellT_phi (p : ℕ) (hp : p ≤ 28) : phF (cellT p) = Φ p := by
  interval_cases p <;> rfl

/-- The chain environment: every label of dimension `2`. -/
noncomputable def E2 : Env :=
  { dimv := fun k => if k = 0 then 2 else Δ k, phase := fun p => phF (cellT p), labs := [] }

theorem labDim_E2 (x : ℕ) : labDim E2 x = 2 := rfl

/-- The cell label map: inner carry pair to `0, 1`, outer carry pair to `68, 69`, register
bits to `70 … 73`, summed labels to `74 …`. -/
def g (x : ℕ) : ℕ :=
  if x = 3 then 0 else if x = 7 then 1 else if x = 4 then 68 else if x = 0 then 69
  else if x = 6 then 70 else if x = 2 then 71 else if x = 5 then 72 else if x = 1 then 73
  else if 65536 ≤ x ∧ x < 65598 then x - 65536 + 74 else x + 200000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g_inj : Function.Injective g := by
  intro x y h
  simp only [g] at h
  split_ifs at h <;> omega

/-- The identity on the carry pair. -/
def base : Net := ⟨[⟨.I, [1], [0], 1, 0⟩], [], [0, 1]⟩

/-- Copy `j`: the cell relabelled. -/
def copy (_ : ℕ) : Net := NL.mapL g

/-- The chain of `k` cells. -/
def ch (k : ℕ) : Net := chainNet 68 [0, 1] base copy k

theorem baseOK' : baseOK 68 [0, 1] base = true := by decide

theorem copyOK' (i : ℕ) : copyOK 68 [0, 1] (copy i) = true := by
  simp only [copy]; decide +kernel

/-- Labels of copy `j`. -/
def ai (j : ℕ) : ℕ := j * 68 + 70
def ao (j : ℕ) : ℕ := j * 68 + 71
def bi (j : ℕ) : ℕ := j * 68 + 72
def bo (j : ℕ) : ℕ := j * 68 + 73

/-- The cell constant. -/
noncomputable def K : ℂ := (262144 : ℂ) * ((rt 2)⁻¹ ^ 52)

theorem sumOver_congrD (D D' : ℕ → ℕ) (ls : List ℕ) (hD : ∀ x ∈ ls, D x = D' x)
    (f : (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ) : sumOver D ls f σ = sumOver D' ls f σ := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih =>
    simp only [sumOver]
    rw [hD l List.mem_cons_self]
    exact Finset.sum_congr rfl fun j _ => ih (fun x hx => hD x (List.mem_cons_of_mem _ hx)) _

theorem NL_ok : NL.nodes.all (fun n => n.plainKind && n.dim == 1 && decide (n.ph ≤ 28)) = true := by
  decide +kernel

theorem NL_int : NL.int.all (fun x => labDim E x == 2) = true := by decide +kernel

theorem eval_NL (ρ : ℕ → ℕ) : eval E2 NL ρ = eval E NL ρ := by
  unfold eval
  rw [sumOver_congrD (labDim E2) (labDim E) NL.int fun x hx => by
    rw [labDim_E2]; exact (beq_iff_eq.1 (List.all_eq_true.1 NL_int x hx)).symm]
  congr 1

/-- The cell's reduced constraints as bit equations. -/
theorem cellBits : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ZMod 2,
    (∀ q ∈ runL.cons ++ runL.rows, fz (gb v0 v1 v2 v3 v4 v5 v6 v7) q = 0) ↔
      (v3 = v4 * v5 + v4 * v6 + v5 * v6 ∧ v2 = v3 + v6 + v7 ∧ v0 = v2 + v4 + v6 ∧
        v1 = v0 + v5 + v6) := by
  decide +kernel

/-- One cell summed against the inner chain, at bit values. -/
theorem bitStep (z z' a a' b b' : ℕ) (hz : z < 2) (hz' : z' < 2) (ha : a < 2) (ha' : a' < 2)
    (hb : b < 2) (hb' : b' < 2) (R : ℕ → ℂ) :
    (∑ i ∈ range 2, ∑ j ∈ range 2,
      (if ((i : ℕ) : ZMod 2) = (z : ZMod 2) * b + (z : ZMod 2) * a + (b : ZMod 2) * a ∧
          (a' : ZMod 2) = (i : ZMod 2) + a + j ∧ (z' : ZMod 2) = (a' : ZMod 2) + z + a ∧
          (b' : ZMod 2) = (z' : ZMod 2) + b + a then (1 : ℂ) else 0) *
        ((if j = i then 1 else 0) * R i)) =
      (if z' = z ∧ a' = a then 1 else 0) * ∑ c ∈ range 2, cell 2 (a + b) z b' c * R c := by
  interval_cases z <;> interval_cases z' <;> interval_cases a <;> interval_cases a' <;>
    interval_cases b <;> interval_cases b' <;>
    simp [Finset.sum_range_succ, cell, show (1 : ZMod 2) + 1 = 0 from rfl,
      show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]

/-- Copy `k` shifted by `68 k`, at bit values on its eight boundary labels. -/
theorem copy_eval (k : ℕ) (τ : ℕ → ℕ) (h0 : τ (k * 68) < 2) (h1 : τ (k * 68 + 1) < 2)
    (h2 : τ (k * 68 + 68) < 2) (h3 : τ (k * 68 + 69) < 2) (h4 : τ (ai k) < 2)
    (h5 : τ (ao k) < 2) (h6 : τ (bi k) < 2) (h7 : τ (bo k) < 2) :
    eval E2 ((copy k).mapL (· + k * 68)) τ = K *
      (if ((τ (k * 68) : ℕ) : ZMod 2) = (τ (k * 68 + 68) : ZMod 2) * τ (bi k) +
          (τ (k * 68 + 68) : ZMod 2) * τ (ai k) + (τ (bi k) : ZMod 2) * τ (ai k) ∧
          (τ (ao k) : ZMod 2) = (τ (k * 68) : ZMod 2) + τ (ai k) + τ (k * 68 + 1) ∧
          (τ (k * 68 + 69) : ZMod 2) = (τ (ao k) : ZMod 2) + τ (k * 68 + 68) + τ (ai k) ∧
          (τ (bo k) : ZMod 2) = (τ (k * 68 + 69) : ZMod 2) + τ (bi k) + τ (ai k)
        then 1 else 0) := by
  have hs : Function.Injective (· + k * 68) := fun x y h => by simpa using h
  rw [copy, eval_mapL E2 _ hs (fun _ => rfl), eval_mapL E2 g g_inj (fun _ => rfl), eval_NL]
  have hv : ∀ i, (τ ∘ (· + k * 68) ∘ g) i = τ (g i + k * 68) := fun _ => rfl
  rw [show (τ ∘ (· + k * 68)) ∘ g = τ ∘ (· + k * 68) ∘ g from rfl]
  have hr : InRange E NL.bnd (τ ∘ (· + k * 68) ∘ g) := by
    intro l hl
    simp only [NL, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hd : labDim E l = 2 := by
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hd]
    simp only [ai, ao, bi, bo] at h4 h5 h6 h7
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.comp_apply, g] <;> norm_num
    all_goals (try rw [Nat.add_comm]); omega
  rw [cellEval _ hr]
  simp only [Function.comp_apply, show g 0 = 69 by decide, show g 1 = 73 by decide,
    show g 2 = 71 by decide, show g 3 = 0 by decide, show g 4 = 68 by decide,
    show g 5 = 72 by decide, show g 6 = 70 by decide, show g 7 = 1 by decide,
    Nat.add_comm _ (k * 68), ai, ao, bi, bo, cellBits, add_zero, K]
  exact congrArg _ (if_congr Iff.rfl rfl rfl)

/-- The chain of `k` cells in closed form. -/
theorem ch_closed (k : ℕ) (σ : ℕ → ℕ) (hz : σ (k * 68) < 2) (hz' : σ (k * 68 + 1) < 2)
    (hd : ∀ j < k, σ (ai j) < 2 ∧ σ (ao j) < 2 ∧ σ (bi j) < 2 ∧ σ (bo j) < 2) :
    eval E2 (ch k) σ = K ^ k * ((if σ (k * 68 + 1) = σ (k * 68) ∧ ∀ j < k, σ (ao j) = σ (ai j)
      then 1 else 0) * ∑ e ∈ range 2,
        carrySum 2 2 (fun j => σ (ai j) + σ (bi j)) (fun j => σ (bo j)) k (σ (k * 68)) e) := by
  induction k generalizing σ with
  | zero =>
    simp only [ch, chainNet, eval, base, sumOver, prodVal, List.map, List.prod_cons,
      List.prod_nil, mul_one, val, tI, carrySum, pow_zero, one_mul]
    simp only [zero_mul, zero_add] at hz hz' ⊢
    have h2 : E2.dimv 1 = 2 := rfl
    rw [h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    interval_cases (σ 0) <;> interval_cases (σ 1) <;> simp
  | succ k ih =>
    rw [ch, eval_chain_succ E2 68 [0, 1] base copy baseOK' copyOK' k σ,
      show chainNet 68 [0, 1] base copy k = ch k from rfl]
    simp only [List.map_cons, List.map_nil, sumOver, labDim_E2, zero_add]
    set A : Prop := ∀ j < k, σ (ao j) = σ (ai j) with hAdef
    set R : ℕ → ℂ := fun c => ∑ e ∈ range 2,
      carrySum 2 2 (fun j => σ (ai j) + σ (bi j)) (fun j => σ (bo j)) k c e with hR
    have hoff : ∀ i j x, x ≠ k * 68 → x ≠ 1 + k * 68 →
        Function.update (Function.update σ (k * 68) i) (1 + k * 68) j x = σ x := by
      intro i j x h1 h2
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hm : ∀ i j j', Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (ai j') =
          σ (ai j') ∧
        Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (ao j') = σ (ao j') ∧
        Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (bi j') = σ (bi j') ∧
        Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (bo j') = σ (bo j') := by
      intro i j j'
      simp only [ai, ao, bi, bo]
      exact ⟨hoff _ _ _ (by omega) (by omega), hoff _ _ _ (by omega) (by omega),
        hoff _ _ _ (by omega) (by omega), hoff _ _ _ (by omega) (by omega)⟩
    have key : ∀ i ∈ range 2, ∀ j ∈ range 2,
        eval E2 ((copy k).mapL (· + k * 68))
            (Function.update (Function.update σ (k * 68) i) (1 + k * 68) j) *
          eval E2 (ch k) (Function.update (Function.update σ (k * 68) i) (1 + k * 68) j) =
        K ^ (k + 1) * (if A then 1 else 0) *
          ((if ((i : ℕ) : ZMod 2) = (σ (k * 68 + 68) : ZMod 2) * σ (bi k) +
              (σ (k * 68 + 68) : ZMod 2) * σ (ai k) + (σ (bi k) : ZMod 2) * σ (ai k) ∧
              (σ (ao k) : ZMod 2) = (i : ZMod 2) + σ (ai k) + j ∧
              (σ (k * 68 + 69) : ZMod 2) = (σ (ao k) : ZMod 2) + σ (k * 68 + 68) + σ (ai k) ∧
              (σ (bo k) : ZMod 2) = (σ (k * 68 + 69) : ZMod 2) + σ (bi k) + σ (ai k)
            then (1 : ℂ) else 0) * ((if j = i then 1 else 0) * R i)) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi hj
      have u0 : Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (k * 68) = i := by
        rw [Function.update_of_ne (by omega), Function.update_self]
      have u1 : Function.update (Function.update σ (k * 68) i) (1 + k * 68) j (k * 68 + 1) = j := by
        rw [Nat.add_comm, Function.update_self]
      have u2 := hoff i j (k * 68 + 68) (by omega) (by omega)
      have u3 := hoff i j (k * 68 + 69) (by omega) (by omega)
      have hk := hd k (Nat.lt_succ_self k)
      simp only [Nat.succ_mul] at hz hz'
      rw [copy_eval k _ (by rw [u0]; exact hi) (by rw [u1]; exact hj) (by rw [u2]; exact hz)
        (by rw [u3]; rw [show k * 68 + 69 = k * 68 + 68 + 1 by ring]; exact hz')
        (by rw [(hm i j k).1]; exact hk.1) (by rw [(hm i j k).2.1]; exact hk.2.1)
        (by rw [(hm i j k).2.2.1]; exact hk.2.2.1)
        (by rw [(hm i j k).2.2.2]; exact hk.2.2.2)]
      rw [ih _ (by rw [u0]; exact hi) (by rw [u1]; exact hj) fun j' hj' => by
        simp only [(hm i j j').1, (hm i j j').2.1, (hm i j j').2.2.1,
          (hm i j j').2.2.2]
        exact hd j' (Nat.lt_succ_of_lt hj')]
      simp only [u0, u1, u2, u3, (hm i j k).1, (hm i j k).2.1,
        (hm i j k).2.2.1, (hm i j k).2.2.2, (hm i j _).1,
        (hm i j _).2.1, (hm i j _).2.2.1, (hm i j _).2.2.2]
      simp only [ite_and, hR, hAdef]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (key i hi)]
    simp only [← Finset.mul_sum]
    have hk := hd k (Nat.lt_succ_self k)
    simp only [Nat.succ_mul] at hz hz'
    rw [show k * 68 + 69 = k * 68 + 68 + 1 by ring] at *
    rw [show ∑ i ∈ range 2, ∑ j ∈ range 2, _ = _ from
      bitStep _ _ _ _ _ _ hz hz' hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 R]
    have hsplit : (∀ j < k + 1, σ (ao j) = σ (ai j)) ↔ A ∧ σ (ao k) = σ (ai k) := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · exact h2
    simp only [Nat.succ_mul, hsplit, carrySum, R]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    by_cases hA : A <;> by_cases hc : σ (k * 68 + 68 + 1) = σ (k * 68 + 68) ∧ σ (ao k) = σ (ai k) <;>
      simp only [hA, hc, true_and, and_true, false_and, and_false, ↓reduceIte] <;>
      ring_nf

theorem carrySum_congr (d C : ℕ) {x x' s s' : ℕ → ℕ} :
    ∀ n, (∀ j < n, x j = x' j) → (∀ j < n, s j = s' j) →
      ∀ ein eout, carrySum d C x s n ein eout = carrySum d C x' s' n ein eout
  | 0, _, _, _, _ => rfl
  | n + 1, hx, hs, ein, eout => by
    simp only [carrySum, hx n (by omega), hs n (by omega),
      carrySum_congr d C n (fun j hj => hx j (by omega)) (fun j hj => hs j (by omega))]

theorem digVal_congr (d : ℕ) {x x' : ℕ → ℕ} :
    ∀ n, (∀ j < n, x j = x' j) → digVal d x n = digVal d x' n
  | 0, _ => rfl
  | n + 1, hx => by
    simp only [digVal, hx n (by omega), digVal_congr d n (fun j hj => hx j (by omega))]

theorem digVal_lt2 {x : ℕ → ℕ} (hx : ∀ j, x j < 2) : ∀ n, digVal 2 x n < 2 ^ n
  | 0 => by simp [digVal]
  | n + 1 => by
    have := digVal_lt2 hx n
    have := hx n
    rw [digVal, pow_succ]
    omega

theorem two_sum (A B S P : ℕ) (hA : A < P) (hB : B < P) (hS : S < P) :
    (∑ e ∈ range 2, if A + B + 0 = e * P + S then (1 : ℂ) else 0) =
      if S = (A + B) % P then 1 else 0 := by
  have hm : (A + B) % P = if A + B < P then A + B else A + B - P := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, hm]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem ite01_mul (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : ℂ) else 0) * if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The chain of `k` cells at carry-in `0`: `zout = 0`, `a` kept, `bo = (a + b) mod 2 ^ k`. -/
theorem ch_add (k : ℕ) (σ : ℕ → ℕ) (hz : σ (k * 68) = 0) (hz' : σ (k * 68 + 1) < 2)
    (hd : ∀ j < k, σ (ai j) < 2 ∧ σ (ao j) < 2 ∧ σ (bi j) < 2 ∧ σ (bo j) < 2) :
    eval E2 (ch k) σ = K ^ k * (if σ (k * 68 + 1) = 0 ∧ (∀ j < k, σ (ao j) = σ (ai j)) ∧
      digVal 2 (fun j => σ (bo j)) k =
        (digVal 2 (fun j => σ (ai j)) k + digVal 2 (fun j => σ (bi j)) k) % 2 ^ k
      then 1 else 0) := by
  rw [ch_closed k σ (by omega) hz' hd, hz]
  have hc : ∀ e, carrySum 2 2 (fun j => σ (ai j) + σ (bi j)) (fun j => σ (bo j)) k 0 e =
      carrySum 2 2 (fun j => σ (ai j) % 2 + σ (bi j) % 2) (fun j => σ (bo j) % 2) k 0 e :=
    fun e => carrySum_congr 2 2 k
      (fun j hj => by rw [Nat.mod_eq_of_lt (hd j hj).1, Nat.mod_eq_of_lt (hd j hj).2.2.1])
      (fun j hj => by rw [Nat.mod_eq_of_lt (hd j hj).2.2.2]) 0 e
  simp only [hc]
  simp only [carrySum_add 2 2 (by norm_num) le_rfl (fun j => σ (ai j) % 2) (fun j => σ (bi j) % 2)
    (fun j => σ (bo j) % 2) (fun j => Nat.mod_lt _ (by norm_num))
    (fun j => Nat.mod_lt _ (by norm_num)) (fun j => Nat.mod_lt _ (by norm_num)) k 0 _ (by norm_num)]
  rw [two_sum _ _ _ _ (digVal_lt2 (fun j => Nat.mod_lt _ (by norm_num)) k)
    (digVal_lt2 (fun j => Nat.mod_lt _ (by norm_num)) k)
    (digVal_lt2 (fun j => Nat.mod_lt _ (by norm_num)) k)]
  have ea := digVal_congr 2 k (x := fun j => σ (ai j) % 2) (x' := fun j => σ (ai j))
    (fun j hj => Nat.mod_eq_of_lt (hd j hj).1)
  have eb := digVal_congr 2 k (x := fun j => σ (bi j) % 2) (x' := fun j => σ (bi j))
    (fun j hj => Nat.mod_eq_of_lt (hd j hj).2.2.1)
  have es := digVal_congr 2 k (x := fun j => σ (bo j) % 2) (x' := fun j => σ (bo j))
    (fun j hj => Nat.mod_eq_of_lt (hd j hj).2.2.2)
  rw [ea, eb, es, ite01_mul]
  exact congrArg _ (if_congr and_assoc rfl rfl)

end ArchytasZX.CuccChain
