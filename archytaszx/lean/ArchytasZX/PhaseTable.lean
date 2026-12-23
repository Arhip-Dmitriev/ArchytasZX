/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Connective

/-!
# Bilinear phase tables

A binder `B(s, t)`, a `Z(1 → 1)` on the joint dimension `s t` whose phase at `a t + b` is
`c b a / m` turns modulo one, and a splitter `S(s, t)` equal a copy of the first digit, the pair
phase `e^{2πi c y x / m}` and a merge of the second digit.
-/

namespace ArchytasZX

open Complex Finset

theorem tZ_head_val (d : ℕ) (φ : ℕ → ℝ) (v : ℕ) (vs : List ℕ) (hv : v < d) :
    tZ d φ (v :: vs) = if ∀ x ∈ vs, x = v then ex (φ v) else 0 := by
  unfold tZ
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_range.2 hv) h

theorem tZ_head_one (d : ℕ) (φ : ℕ → ℝ) (hφ : ∀ j < d, ex (φ j) = 1) (v : ℕ) (vs : List ℕ)
    (hv : v < d) : tZ d φ (v :: vs) = if ∀ x ∈ vs, x = v then 1 else 0 := by
  rw [tZ_head_val d φ v vs hv, hφ v hv]

theorem tB_val (s t K a b : ℕ) (ha : a < s) (hb : b < t) :
    tB s t K a b = if K = a * t + b then 1 else 0 := by
  unfold tB
  simp [ha, hb]

theorem phaseTablePair (E : Env) (ds dt dk dm ph z₁ z₂ : ℕ) (c : ℤ) (s t m D : ℕ)
    (f : ℕ → ℤ) (k k' a₁ b₁ a₂ b₂ u v : ℕ) (iface : List ℕ)
    (hs : E.dimv ds = s) (ht : E.dimv dt = t) (hm : E.dimv dm = m) (hdk : E.dimv dk = s * t)
    (hD : 0 < D) (hm0 : 0 < m)
    (hΦ : ∀ j < s * t, E.phase ph j = (f j : ℝ) / D)
    (hc : ∀ a < s, ∀ b < t, (f (a * t + b) * m - c * b * a * D) % (D * m) = 0)
    (hz₁ : ∀ j < s, ex (E.phase z₁ j) = 1) (hz₂ : ∀ j < t, ex (E.phase z₂ j) = 1)
    (hk : labIdx E.labs k = dk) (hk' : labIdx E.labs k' = dk)
    (hu : labIdx E.labs u = ds) (hv : labIdx E.labs v = dt)
    (hnd : [k, k', a₁, b₁, a₂, b₂].Nodup) (hnd' : [u, v, a₁, b₁, a₂, b₂].Nodup)
    (ha₁ : a₁ ∈ iface ∧ labIdx E.labs a₁ = ds) (ha₂ : a₂ ∈ iface ∧ labIdx E.labs a₂ = ds)
    (hb₁ : b₁ ∈ iface ∧ labIdx E.labs b₁ = dt) (hb₂ : b₂ ∈ iface ∧ labIdx E.labs b₂ = dt) :
    LocalEq E [⟨.B, [k], [a₁, b₁], ds, dt⟩, ⟨.Z, [k'], [k], dk, ph⟩, ⟨.S, [a₂, b₂], [k'], ds, dt⟩]
      [k, k'] [⟨.Z, [a₂, u], [a₁], ds, z₁⟩, ⟨.ZP dt ds c, [v], [u], dm, 0⟩,
        ⟨.Z, [b₂], [b₁, v], dt, z₂⟩] [u, v] iface 1 1 := by
  intro τ hτ
  have r₁ := hτ a₁ ha₁.1
  have r₂ := hτ a₂ ha₂.1
  have r₃ := hτ b₁ hb₁.1
  have r₄ := hτ b₂ hb₂.1
  rw [labDim_of E _ ds ha₁.2, hs] at r₁
  rw [labDim_of E _ ds ha₂.2, hs] at r₂
  rw [labDim_of E _ dt hb₁.2, ht] at r₃
  rw [labDim_of E _ dt hb₂.2, ht] at r₄
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd hnd'
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, -, -, -⟩ := hnd
  obtain ⟨⟨m1, m2, m3, m4, m5⟩, ⟨m6, m7, m8, m9⟩, -, -, -⟩ := hnd'
  have ht0 : 0 < t := by omega
  have hlt : τ a₁ * t + τ b₁ < s * t := by
    calc τ a₁ * t + τ b₁ < τ a₁ * t + t := by omega
      _ = (τ a₁ + 1) * t := by ring
      _ ≤ s * t := Nat.mul_le_mul_right _ r₁
  simp only [one_mul, sumOver, prodVal, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, val, labDim_of E k dk hk, labDim_of E k' dk hk',
    labDim_of E u ds hu, labDim_of E v dt hv, hs, ht, hm, hdk, Function.update_apply,
    Function.update_self, if_true, eq_self_iff_true, List.cons_append, List.nil_append,
    Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
    Ne.symm n8, Ne.symm n9, Ne.symm m1, Ne.symm m2, Ne.symm m3, Ne.symm m4, Ne.symm m5,
    Ne.symm m6, Ne.symm m7, Ne.symm m8, Ne.symm m9, if_false, n1, m1]
  rw [Finset.sum_eq_single (τ a₁ * t + τ b₁)]
  rotate_left
  · intro j _ hj
    simp [tB_val s t j _ _ r₁ r₃, hj]
  · intro h
    exact absurd (Finset.mem_range.2 hlt) h
  rw [Finset.sum_eq_single (τ a₁ * t + τ b₁)]
  rotate_left
  · intro j hj hne
    rw [tZ_head_val _ _ j _ (Finset.mem_range.1 hj)]
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_range.2 hlt) h
  rw [Finset.sum_eq_single (τ a₁)]
  rotate_left
  · intro x hx hne
    apply Finset.sum_eq_zero
    intro y _
    rw [tZ_head_one _ _ hz₁ _ _ r₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hx : ¬ (x = τ a₂ ∧ τ a₁ = τ a₂) := fun h => hne (h.1.trans h.2.symm)
    simp [hx]
  · intro h
    exact absurd (Finset.mem_range.2 r₁) h
  rw [Finset.sum_eq_single (τ b₁)]
  rotate_left
  · intro y _ hne
    rw [tZ_head_one _ _ hz₂ _ _ r₄]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [ite_eq_right_iff, mul_eq_zero]
    refine Or.inr (Or.inr fun h => absurd (h.2.trans h.1.symm) hne)
  · intro h
    exact absurd (Finset.mem_range.2 r₃) h
  rw [tB_val s t _ _ _ r₁ r₃, if_pos rfl, tB_val s t _ _ _ r₂ r₄,
    tZ_head_val _ _ _ _ hlt, tZ_head_one _ _ hz₁ _ _ r₂, tZ_head_one _ _ hz₂ _ _ r₄]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_mul,
    true_and, tP]
  have key : ex (E.phase ph (τ a₁ * t + τ b₁)) = ex ((c : ℝ) * (τ b₁ : ℕ) * (τ a₁ : ℕ) / m) := by
    rw [hΦ _ hlt]
    apply ex_congr_int
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (hc _ r₁ _ r₃)
    refine ⟨q, ?_⟩
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hq' : ((f (τ a₁ * t + τ b₁) : ℤ) : ℝ) * m - c * (τ b₁ : ℕ) * (τ a₁ : ℕ) * D =
        (D : ℝ) * m * q := by exact_mod_cast hq
    field_simp
    linear_combination hq'
  have inj : τ a₁ * t + τ b₁ = τ a₂ * t + τ b₂ → τ a₁ = τ a₂ ∧ τ b₁ = τ b₂ := by
    intro h
    have h1 := (pair_iff t (τ a₁) (τ b₁) _ r₃).1 rfl
    have h2 := (pair_iff t (τ a₂) (τ b₂) _ r₄).1 h
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  by_cases e : τ a₁ = τ a₂ ∧ τ b₁ = τ b₂
  · have h12 : τ a₁ * t + τ b₁ = τ a₂ * t + τ b₂ := by rw [e.1, e.2]
    simp [e.1, e.2, key, ← h12]
  · have h12 : ¬ τ a₁ * t + τ b₁ = τ a₂ * t + τ b₂ := fun h => e (inj h)
    simp only [h12, if_false, mul_zero, and_self]
    by_cases e1 : τ a₁ = τ a₂
    · have e2 : ¬ τ b₁ = τ b₂ := fun h2 => e ⟨e1, h2⟩
      simp [e2]
    · simp [e1]

theorem phaseTablePair_digits (E : Env) (ds dt dk dm ph z₁ z₂ : ℕ) (c e : ℤ) (s t m D : ℕ)
    (k k' a₁ b₁ a₂ b₂ u v : ℕ) (iface : List ℕ)
    (hs : E.dimv ds = s) (ht : E.dimv dt = t) (hm : E.dimv dm = m) (hdk : E.dimv dk = s * t)
    (hD : 0 < D) (hm0 : 0 < m)
    (hΦ : ∀ j < s * t, E.phase ph j =
      ((e * ((j / t : ℕ) : ℤ) * ((j % t : ℕ) : ℤ) % (D : ℤ) : ℤ) : ℝ) / D)
    (hc : (e * m - c * D) % (D * m) = 0)
    (hz₁ : ∀ j < s, ex (E.phase z₁ j) = 1) (hz₂ : ∀ j < t, ex (E.phase z₂ j) = 1)
    (hk : labIdx E.labs k = dk) (hk' : labIdx E.labs k' = dk)
    (hu : labIdx E.labs u = ds) (hv : labIdx E.labs v = dt)
    (hnd : [k, k', a₁, b₁, a₂, b₂].Nodup) (hnd' : [u, v, a₁, b₁, a₂, b₂].Nodup)
    (ha₁ : a₁ ∈ iface ∧ labIdx E.labs a₁ = ds) (ha₂ : a₂ ∈ iface ∧ labIdx E.labs a₂ = ds)
    (hb₁ : b₁ ∈ iface ∧ labIdx E.labs b₁ = dt) (hb₂ : b₂ ∈ iface ∧ labIdx E.labs b₂ = dt) :
    LocalEq E [⟨.B, [k], [a₁, b₁], ds, dt⟩, ⟨.Z, [k'], [k], dk, ph⟩, ⟨.S, [a₂, b₂], [k'], ds, dt⟩]
      [k, k'] [⟨.Z, [a₂, u], [a₁], ds, z₁⟩, ⟨.ZP dt ds c, [v], [u], dm, 0⟩,
        ⟨.Z, [b₂], [b₁, v], dt, z₂⟩] [u, v] iface 1 1 := by
  refine phaseTablePair E ds dt dk dm ph z₁ z₂ c s t m D
    (fun j => e * ((j / t : ℕ) : ℤ) * ((j % t : ℕ) : ℤ) % (D : ℤ)) k k' a₁ b₁ a₂ b₂ u v iface
    hs ht hm hdk hD hm0 hΦ ?_ hz₁ hz₂ hk hk' hu hv hnd hnd' ha₁ ha₂ hb₁ hb₂
  intro a _ b hb
  have ht0 : 0 < t := by omega
  have h1 : (a * t + b) / t = a := by
    rw [Nat.mul_comm, Nat.mul_add_div ht0, Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (a * t + b) % t = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hc
  have hr := Int.emod_add_mul_ediv (e * (a : ℤ) * (b : ℤ)) (D : ℤ)
  apply Int.emod_eq_zero_of_dvd
  refine ⟨q * a * b - (e * (a : ℤ) * (b : ℤ)) / (D : ℤ), ?_⟩
  simp only [h1, h2]
  linear_combination (m : ℤ) * hr + (a : ℤ) * b * hq

end ArchytasZX
