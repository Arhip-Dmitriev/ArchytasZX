/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RadixNet
import ArchytasZX.FamFlatNode

/-!
# Low digit chains as equations of networks

`low_split`, `low_bind`: the engine's library lemmas of the same names, both sides as networks, for
every `d` and every number `p` of digits. Dimension index `k` is `d ^ k`. Label `0` is the register
of size `d ^ (p + 1)`, `1` its low digit, `2 + j` digit `j` of the rest.
-/

namespace ArchytasZX

namespace LowChain

open RadixNet FamDiagram

/-- `S` from `k` to `a, b` for `t`, else `B` from `a, b` to `k`. -/
def bs (t : Bool) (k a b s u : ℕ) : Node :=
  if t then ⟨.S, [a, b], [k], s, u⟩ else ⟨.B, [k], [a, b], s, u⟩

/-- The Z spider of dimension `1` on `z`, an input for `t`, else an output. -/
def stub (t : Bool) (z : ℕ) : Node := if t then ⟨.Z, [], [z], 0, 0⟩ else ⟨.Z, [z], [], 0, 0⟩

/-- The dimension index of a label. -/
def ix (p x : ℕ) : ℕ :=
  if x = 0 then p + 1 else if x < p + 2 then 1 else if x = p + 2 then 0
  else if x < 2 * p + 4 then x - (p + 3) else x - (2 * p + 4) + 1

/-- Dimension `d ^ k` at index `k`, no phases. -/
def powE (d p : ℕ) : Env :=
  { dimv := fun k => d ^ k, phase := fun _ _ => 0,
    labs := (List.range (3 * p + 4)).map fun x => (x, ix p x) }

/-- The register that digit `j` is split from or bound to, low digit included. -/
def reg (p j : ℕ) : ℕ := if j = p then 0 else 2 * p + 4 + j

/-- The low digit at the end of the chain. -/
def leftN (t : Bool) (p : ℕ) : Net :=
  ⟨stub t (p + 2) :: bs t (reg p 0) 1 (p + 2) 1 0 ::
      (List.range p).map fun j => bs t (reg p (j + 1)) (2 + j) (reg p j) 1 (j + 1),
    (p + 2) :: (List.range p).map (2 * p + 4 + ·), List.range (p + 2)⟩

/-- The low digit next to the whole register. -/
def rightN (t : Bool) (p : ℕ) : Net :=
  ⟨stub t (p + 3) :: bs t 0 (p + 3 + p) 1 p 1 ::
      (List.range p).map fun j => bs t (p + 3 + (j + 1)) (2 + j) (p + 3 + j) 1 j,
    (List.range (p + 1)).map (p + 3 + ·), List.range (p + 2)⟩

theorem lookup_map (f : ℕ → ℕ) (x : ℕ) : ∀ l : List ℕ, x ∈ l →
    (l.map fun y => (y, f y)).lookup x = some (f x)
  | [], h => absurd h (by simp)
  | y :: l, h => by
    by_cases e : x = y
    · subst e; simp [List.lookup]
    · have : (x == y) = false := by simpa using e
      simp only [List.map_cons, List.lookup, this]
      exact lookup_map f x l ((List.mem_cons.1 h).resolve_left e)

theorem labDim_ix {d p x : ℕ} (hx : x < 3 * p + 4) : labDim (powE d p) x = d ^ ix p x := by
  simp only [labDim, powE]
  rw [lookup_map (ix p) x _ (List.mem_range.2 hx)]
  rfl

variable {d p : ℕ} {t : Bool} {σ τ : ℕ → ℕ}

theorem val_bs (k a b s u : ℕ) :
    val (powE d p) τ (bs t k a b s u) = tB (d ^ s) (d ^ u) (τ k) (τ a) (τ b) := by
  cases t <;> rfl

theorem val_stub (z : ℕ) : val (powE d p) τ (stub t z) = tZ 1 (fun _ => 0) [τ z] := by
  cases t <;> simp [val, stub, powE]

theorem tB_all {s u k a b : ℕ} (h : tB s u k a b ≠ 0) : a < s ∧ b < u ∧ k = a * u + b := by
  unfold tB at h; split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem tB_one {s u k a b : ℕ} (ha : a < s) (hb : b < u) (hk : k = a * u + b) : tB s u k a b = 1 :=
  if_pos ⟨ha, hb, hk⟩

/-- The digits of the rest, digit `0` first. -/
def dig (σ : ℕ → ℕ) (j : ℕ) : ℕ := σ (2 + j)

/-- Every factor of a nonzero product of node entries is nonzero. -/
theorem fac_ne {E : Env} {ns : List Node} (h : prodVal E ns τ ≠ 0) :
    ∀ n ∈ ns, val E τ n ≠ 0 := fun n hn h0 =>
  h (List.prod_eq_zero (List.mem_map.2 ⟨n, hn, h0⟩))

theorem forceL (h : prodVal (powE d p) (leftN t p).nodes τ ≠ 0) :
    τ (p + 2) = 0 ∧ ∀ j ≤ p, τ (reg p j) = lowVal d (dig τ) j * d + τ 1 := by
  have h1 := fac_ne h (bs t (reg p 0) 1 (p + 2) 1 0) (by simp [leftN])
  rw [val_bs] at h1
  obtain ⟨-, b, c⟩ := tB_all h1
  have hz : τ (p + 2) = 0 := by simpa using b
  refine ⟨hz, fun j => ?_⟩
  induction j with
  | zero => intro _; simpa [hz, lowVal] using c
  | succ j ih =>
    intro hj
    have h2 := fac_ne h (bs t (reg p (j + 1)) (2 + j) (reg p j) 1 (j + 1))
      (by simp only [leftN, List.mem_cons, List.mem_map, List.mem_range]
          exact .inr (.inr ⟨j, by omega, rfl⟩))
    rw [val_bs] at h2
    rw [(tB_all h2).2.2, ih (by omega)]
    simp only [lowVal, dig]
    ring

theorem forceR (h : prodVal (powE d p) (rightN t p).nodes τ ≠ 0) :
    (∀ j ≤ p, τ (p + 3 + j) = lowVal d (dig τ) j) ∧ τ 0 = lowVal d (dig τ) p * d + τ 1 := by
  have h0 := fac_ne h (stub t (p + 3)) (by simp [rightN])
  rw [val_stub] at h0
  have hz : τ (p + 3) = 0 := by
    unfold tZ at h0
    by_contra hc
    exact h0 (by simp [hc])
  have key : ∀ j ≤ p, τ (p + 3 + j) = lowVal d (dig τ) j := by
    intro j
    induction j with
    | zero => intro _; simpa [lowVal] using hz
    | succ j ih =>
      intro hj
      have h2 := fac_ne h (bs t (p + 3 + (j + 1)) (2 + j) (p + 3 + j) 1 j)
        (by simp only [rightN, List.mem_cons, List.mem_map, List.mem_range]
            exact .inr (.inr ⟨j, by omega, rfl⟩))
      rw [val_bs] at h2
      rw [(tB_all h2).2.2, ih (by omega)]
      simp only [lowVal, dig]
  refine ⟨key, ?_⟩
  have h1 := fac_ne h (bs t 0 (p + 3 + p) 1 p 1) (by simp [rightN])
  rw [val_bs] at h1
  rw [(tB_all h1).2.2, key p le_rfl, pow_one]

/-- The entry of both sides. -/
noncomputable def entry (d p : ℕ) (σ : ℕ → ℕ) : ℂ :=
  if σ 0 = lowVal d (dig σ) p * d + σ 1 then 1 else 0

theorem lowVal_congr {y y' : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, y j = y' j) →
    lowVal d y n = lowVal d y' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [lowVal]
    rw [h n (by omega), lowVal_congr fun j hj => h j (by omega)]

theorem dig_lt (hσ : InRange (powE d p) (List.range (p + 2)) σ) {j : ℕ} (hj : j < p) :
    dig σ j < d := by
  have := hσ (2 + j) (List.mem_range.2 (by omega))
  rw [labDim_ix (by omega)] at this
  have e : ix p (2 + j) = 1 := by unfold ix; rw [if_neg (by omega), if_pos (by omega)]
  simpa [dig, e] using this

theorem low_lt (hσ : InRange (powE d p) (List.range (p + 2)) σ) : σ 1 < d := by
  have := hσ 1 (List.mem_range.2 (by omega))
  rw [labDim_ix (by omega)] at this
  simpa [ix] using this

theorem evalL (hσ : InRange (powE d p) (List.range (p + 2)) σ) :
    eval (powE d p) (leftN t p) σ = entry d p σ := by
  have hl := low_lt hσ
  have hy : ∀ j ≤ p, lowVal d (dig σ) j < d ^ j := fun j hj =>
    lowVal_lt fun i hi => dig_lt hσ (by omega)
  have hw : ∀ j ≤ p, lowVal d (dig σ) j * d + σ 1 < d ^ (j + 1) := fun j hj => by
    rw [pow_succ]; exact bind_lt (hy j hj) hl
  let v : ℕ → ℕ := fun x => if x = p + 2 then 0 else if 2 * p + 4 ≤ x ∧ x < 3 * p + 4 then
    lowVal d (dig σ) (x - (2 * p + 4)) * d + σ 1 else σ x
  have hv : ∀ x < p + 2, v x = σ x := fun x hx => by
    simp only [v]; rw [if_neg (by omega), if_neg (by omega)]
  have hvi : ∀ j < p, v (2 * p + 4 + j) = lowVal d (dig σ) j * d + σ 1 := fun j hj => by
    simp only [v]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hdv : lowVal d (dig v) p = lowVal d (dig σ) p := lowVal_congr fun i hi => hv _ (by omega)
  unfold eval
  rw [sum_at _ _ _ v]
  · unfold entry
    split_ifs with h
    · have hr : ∀ j ≤ p, v (reg p j) = lowVal d (dig σ) j * d + σ 1 := fun j hj => by
        unfold reg
        split_ifs with e
        · rw [hv 0 (by omega), h, e]
        · exact hvi j (by omega)
      have hz : v (p + 2) = 0 := by simp [v]
      refine List.prod_eq_one fun x hx => ?_
      simp only [leftN, List.map_cons, List.map_map, List.mem_cons, List.mem_map, List.mem_range,
        Function.comp] at hx
      obtain rfl | rfl | ⟨j, hj, rfl⟩ := hx
      · rw [val_stub, hz]; exact RadixNet.tZ_at (k := 0) one_pos (fun _ => rfl) (by simp) (by simp)
      · rw [val_bs, hz, hr 0 (by omega), hv 1 (by omega)]
        exact tB_one (by simpa using hl) (by simp) (by simp [lowVal])
      · rw [val_bs, hr _ (by omega), hr j (by omega), hv (2 + j) (by omega)]
        refine tB_one (by rw [pow_one]; exact dig_lt hσ hj) (hw j (by omega)) ?_
        simp only [lowVal, dig]; ring
    · by_contra hc
      have := (forceL hc).2 p le_rfl
      rw [hdv, hv 1 (by omega), reg, if_pos rfl, hv 0 (by omega)] at this
      exact h this
  · refine List.nodup_cons.2 ⟨by simp only [List.mem_map, List.mem_range]; omega, ?_⟩
    exact List.nodup_range.map fun a b h => by simpa using h
  · intro l hl'
    simp only [leftN, List.mem_cons, List.mem_map, List.mem_range] at hl'
    obtain rfl | ⟨j, hj, rfl⟩ := hl'
    · rw [labDim_ix (by omega)]; simp [v, ix]
    · rw [labDim_ix (by omega), hvi j hj]
      have e : ix p (2 * p + 4 + j) = j + 1 := by
        unfold ix; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        omega
      rw [e]; exact hw j (by omega)
  · intro x hx
    simp only [leftN, List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists,
      not_and] at hx
    simp only [v]
    rw [if_neg hx.1, if_neg fun h => hx.2 (x - (2 * p + 4)) (by omega) (by omega)]
  · intro τ ho _ hne l hl'
    have hτ : ∀ x < p + 2, τ x = σ x := fun x hx => ho x (by
      simp only [leftN, List.mem_cons, List.mem_map, List.mem_range]; omega)
    obtain ⟨hz, hf⟩ := forceL hne
    simp only [leftN, List.mem_cons, List.mem_map, List.mem_range] at hl'
    obtain rfl | ⟨j, hj, rfl⟩ := hl'
    · simp [v, hz]
    · have := hf j (by omega)
      rw [reg, if_neg (by omega)] at this
      rw [this, hvi j hj, hτ 1 (by omega),
        lowVal_congr (y := dig τ) (y' := dig σ) fun i hi => hτ (2 + i) (by omega)]

theorem evalR (hσ : InRange (powE d p) (List.range (p + 2)) σ) :
    eval (powE d p) (rightN t p) σ = entry d p σ := by
  have hl := low_lt hσ
  have hy : ∀ j ≤ p, lowVal d (dig σ) j < d ^ j := fun j hj =>
    lowVal_lt fun i hi => dig_lt hσ (by omega)
  let v : ℕ → ℕ := fun x =>
    if p + 3 ≤ x ∧ x < 2 * p + 4 then lowVal d (dig σ) (x - (p + 3)) else σ x
  have hv : ∀ x < p + 2, v x = σ x := fun x hx => by simp only [v]; rw [if_neg (by omega)]
  have hvi : ∀ j ≤ p, v (p + 3 + j) = lowVal d (dig σ) j := fun j hj => by
    simp only [v]; rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have hdv : lowVal d (dig v) p = lowVal d (dig σ) p := lowVal_congr fun i hi => hv _ (by omega)
  unfold eval
  rw [sum_at _ _ _ v]
  · unfold entry
    split_ifs with h
    · refine List.prod_eq_one fun x hx => ?_
      simp only [rightN, List.map_cons, List.map_map, List.mem_cons, List.mem_map, List.mem_range,
        Function.comp] at hx
      obtain rfl | rfl | ⟨j, hj, rfl⟩ := hx
      · rw [val_stub, show p + 3 = p + 3 + 0 from rfl, hvi 0 (by omega)]
        exact RadixNet.tZ_at (k := 0) one_pos (fun _ => rfl) (by simp) (by simp [lowVal])
      · rw [val_bs, hvi p le_rfl, hv 0 (by omega), hv 1 (by omega)]
        exact tB_one (hy p le_rfl) (by simpa using hl) (by simpa using h)
      · rw [val_bs, hvi _ (by omega), hvi j (by omega), hv (2 + j) (by omega)]
        refine tB_one (by rw [pow_one]; exact dig_lt hσ hj) (hy j (by omega)) ?_
        simp only [lowVal, dig]
    · by_contra hc
      have := (forceR hc).2
      rw [hdv, hv 1 (by omega), hv 0 (by omega)] at this
      exact h this
  · exact List.nodup_range.map fun a b h => by simpa using h
  · intro l hl'
    simp only [rightN, List.mem_map, List.mem_range] at hl'
    obtain ⟨j, hj, rfl⟩ := hl'
    rw [labDim_ix (by omega), hvi j (by omega)]
    have e : ix p (p + 3 + j) = j := by
      unfold ix; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
    rw [e]; exact hy j (by omega)
  · intro x hx
    simp only [rightN, List.mem_map, List.mem_range, not_exists, not_and] at hx
    simp only [v]
    rw [if_neg fun h => hx (x - (p + 3)) (by omega) (by omega)]
  · intro τ ho _ hne l hl'
    have hτ : ∀ x < p + 2, τ x = σ x := fun x hx => ho x (by
      simp only [rightN, List.mem_map, List.mem_range]; omega)
    simp only [rightN, List.mem_map, List.mem_range] at hl'
    obtain ⟨j, hj, rfl⟩ := hl'
    rw [(forceR hne).1 j (by omega), hvi j (by omega)]
    exact lowVal_congr fun i hi => hτ (2 + i) (by omega)

/-- The engine's lemma `low_split`, for every `d` and `p`. -/
theorem low_split (d p : ℕ) : Equal (powE d p) 1 (leftN true p) 1 (rightN true p) :=
  ⟨List.Perm.refl _, fun σ hσ => by rw [evalL hσ, evalR hσ]⟩

/-- The engine's lemma `low_bind`, for every `d` and `p`. -/
theorem low_bind (d p : ℕ) : Equal (powE d p) 1 (leftN false p) 1 (rightN false p) :=
  ⟨List.Perm.refl _, fun σ hσ => by rw [evalL hσ, evalR hσ]⟩

end LowChain

end ArchytasZX
