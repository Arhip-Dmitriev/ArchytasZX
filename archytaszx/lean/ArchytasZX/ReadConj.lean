/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.

The complex conjugate of each node entry as an entry of the same kind.
-/
import ArchytasZX.StdExpand
import ArchytasZX.Weights

namespace ArchytasZX

open Finset

/-- The index of the conjugate Fourier column. -/
def flip (d k : ℕ) : ℕ := (d - k) % d

theorem flip_lt {d k : ℕ} (hd : 0 < d) : flip d k < d := Nat.mod_lt _ hd

theorem flip_flip {d k : ℕ} (hk : k < d) : flip d (flip d k) = k := by
  unfold flip
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · rw [Nat.mod_eq_of_lt (show d - k < d by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem om_unit (d m : ℕ) : (starRingEnd ℂ) (om d ^ m) * om d ^ m = 1 := by
  rw [om_eq_ex, mul_comm]
  unfold ex
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, map_ofNat]

theorem conj_fou_flip {d : ℕ} (j : ℕ) {k : ℕ} (hk : k < d) :
    (starRingEnd ℂ) (fou d j k) = fou d j (flip d k) := by
  have hd : 0 < d := by omega
  unfold fou
  rw [map_div₀, Complex.conj_ofReal]
  congr 1
  have h1 := om_unit d (j * k)
  have h2 : om d ^ (j * flip d k) * om d ^ (j * k) = 1 := by
    rw [← pow_add, ← Nat.mul_add]
    have : ∃ c, flip d k + k = d * c := by
      unfold flip
      rcases Nat.eq_zero_or_pos k with rfl | h
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [Nat.mod_eq_of_lt (show d - k < d by omega)]; omega⟩
    obtain ⟨c, hc⟩ := this
    have hu : om d ^ d = 1 := by
      unfold om
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨1, by
        have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        push_cast; field_simp⟩
    rw [hc, show j * (d * c) = d * (c * j) by ring, pow_mul, hu, one_pow]
  exact mul_right_cancel₀ (fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1) (h1.trans h2.symm)

theorem conj_tZ (d : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ k < d, ex (ψ k) = (starRingEnd ℂ) (ex (φ k))) (vs : List ℕ) :
    tZ d ψ vs = (starRingEnd ℂ) (tZ d φ vs) := by
  unfold tZ
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  split_ifs
  · exact h k (mem_range.1 hk)
  · simp

theorem conj_tZw (d : ℕ) {c e : ℕ → ℂ} (h : ∀ k < d, e k = (starRingEnd ℂ) (c k)) (vs : List ℕ) :
    tZw d e vs = (starRingEnd ℂ) (tZw d c vs) := by
  unfold tZw
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  split_ifs
  · exact h k (mem_range.1 hk)
  · simp

/-- A weighted X spider's conjugate has the conjugate weights in the order `flip`. -/
theorem conj_tXw (d : ℕ) {c e : ℕ → ℂ} (h : ∀ k < d, e (flip d k) = (starRingEnd ℂ) (c k))
    (os is : List ℕ) : tXw d e os is = (starRingEnd ℂ) (tXw d c os is) := by
  unfold tXw
  rw [map_sum]
  refine sum_nbij' (flip d) (flip d) (fun k hk => mem_range.2 (flip_lt (by have := mem_range.1 hk; omega)))
    (fun k hk => mem_range.2 (flip_lt (by have := mem_range.1 hk; omega)))
    (fun k hk => flip_flip (mem_range.1 hk)) (fun k hk => flip_flip (mem_range.1 hk)) fun k hk => ?_
  have hk := mem_range.1 hk
  have hf : flip d k < d := flip_lt (by omega)
  have h' := h _ hf
  rw [flip_flip hk] at h'
  have co : ∀ o, fou d o k = (starRingEnd ℂ) (fou d o (flip d k)) := fun o => by
    rw [conj_fou_flip o hf, flip_flip hk]
  rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map, h']
  simp only [Function.comp_def, co]

theorem conj_tX (d : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ k < d, ex (ψ (flip d k)) = (starRingEnd ℂ) (ex (φ k)))
    (os is : List ℕ) : tX d ψ os is = (starRingEnd ℂ) (tX d φ os is) :=
  conj_tXw d (c := fun k => ex (φ k)) (e := fun k => ex (ψ k)) h os is

theorem conj_tW (d : ℕ) (os : List ℕ) (i : ℕ) : (starRingEnd ℂ) (tW d os i) = tW d os i := by
  unfold tW; split_ifs <;> simp

theorem conj_tB (s t k a b : ℕ) : (starRingEnd ℂ) (tB s t k a b) = tB s t k a b := by
  unfold tB; split_ifs <;> simp

/-- What the phase row `q` of the conjugate of a node with row `p` must be. -/
def ConjRow (E : Env) (kind : Kind) (dim p q : ℕ) : Prop :=
  match kind with
  | .Z => ∀ k < E.dimv dim, ex (E.phase q k) = (starRingEnd ℂ) (ex (E.phase p k))
  | .X => ∀ k < E.dimv dim, ex (E.phase q (flip (E.dimv dim) k)) = (starRingEnd ℂ) (ex (E.phase p k))
  | .ZW => ∀ k < E.dimv dim, E.coef q k = (starRingEnd ℂ) (E.coef p k)
  | .XW => ∀ k < E.dimv dim, E.coef q (flip (E.dimv dim) k) = (starRingEnd ℂ) (E.coef p k)
  | .W => True
  | .B => q = p
  | .S => q = p
  | _ => False

/-- A phaseless spider is its own conjugate. -/
theorem ConjRow.zero {E : Env} {kind : Kind} (hk : kind = .Z ∨ kind = .X) (dim : ℕ)
    (h0 : ∀ j, ex (E.phase 0 j) = 1) : ConjRow E kind dim 0 0 := by
  rcases hk with rfl | rfl <;> intro k _ <;> simp [h0]

theorem val_conj {E : Env} {kind : Kind} {dim p q : ℕ} (h : ConjRow E kind dim p q) (os is : List ℕ) :
    val E id ⟨kind, os, is, dim, q⟩ = (starRingEnd ℂ) (val E id ⟨kind, os, is, dim, p⟩) := by
  cases kind <;> simp only [ConjRow] at h
  case Z => simpa only [val, List.map_id] using conj_tZ _ h _
  case X => simpa only [val, List.map_id] using conj_tX _ h _ _
  case ZW => simpa only [val, List.map_id] using conj_tZw _ h _
  case XW => simpa only [val, List.map_id] using conj_tXw _ h _ _
  case W =>
    rcases is with _ | ⟨i, _ | ⟨j, is⟩⟩ <;> simp [val, conj_tW]
  case B =>
    subst h
    rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨l, is⟩⟩⟩ <;> simp [val, conj_tB]
  case S =>
    subst h
    rcases is with _ | ⟨i, _ | ⟨j, is⟩⟩ <;> rcases os with _ | ⟨o, _ | ⟨o', _ | ⟨l, os⟩⟩⟩ <;> simp [val, conj_tB]

end ArchytasZX
