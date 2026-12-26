/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQft
import ArchytasZX.FamReg
import ArchytasZX.FamWord

/-!
# The QFT circuit with the final swaps

`DS`: the QFT circuit, a binder in every copy that collects the output digits with digit `0` least
significant, a phaseless spider on the register, and a chain of splitters that gives the digits back
with digit `0` most significant. `evalS`: its entry is the QFT circuit's at the output digits in
reverse order. `famSwap`: it is the Fourier box of size `d ^ n`, wire `0` most significant on both
sides, for every `n` and `d > 0`.
-/

namespace ArchytasZX

namespace FamSwap

open List Diagram FamDiagram

/-- The QFT circuit and the final swaps. -/
def DS : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], [0, 0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩,
          ⟨4, .B, 0, 0, [0], [0, 0]⟩, ⟨5, .S, 0, 0, [0, 0], [0]⟩, ⟨6, .Z, 0, 0, [0], []⟩,
          ⟨7, .Z, 0, 0, [], [0]⟩, ⟨8, .Z, 0, 0, [0], [0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩),
          (⟨2, true, 0⟩, ⟨4, false, 0⟩)],
        outs := [⟨5, true, 1⟩], ins := [⟨0, false, 0⟩],
        boxes := [⟨0, 0, none, [0, 1, 2, 4], []⟩, ⟨2, 0, none, [5], []⟩] },
    links := [⟨⟨4, true, 0⟩, ⟨4, false, 1⟩, ⟨8, false, 0⟩, ⟨6, true, 0⟩⟩,
              ⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨8, true, 0⟩, ⟨7, false, 0⟩⟩],
    pairs := [⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩],
    ph := [(4, fun n j => if j = 0 then n else j - 1)],
    dim := [(3, fun _ c => c), (5, fun n j => if j = 0 then n else j - 1), (6, fun n _ => n),
      (7, fun n _ => n), (8, fun n _ => if n = 0 then n else n - 1)],
    legs := [(⟨4, true, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
      (⟨4, false, 1⟩, fun n j => if j = 0 then n else j - 1),
      (⟨5, true, 0⟩, fun n j => if j = 0 then n else j - 1),
      (⟨5, false, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1), (⟨6, true, 0⟩, fun n _ => n),
      (⟨7, false, 0⟩, fun n _ => n), (⟨8, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
      (⟨8, false, 0⟩, fun n _ => if n = 0 then n else n - 1)] }

theorem flatS : FlatF DS := by flatF

variable {d n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The first `n` digits in reverse order. -/
def rev (n : ℕ) (y : ℕ → ℕ) (t : ℕ) : ℕ := y (n - 1 - t)

theorem digVal_front (d : ℕ) (y : ℕ → ℕ) : ∀ n,
    digVal d y (n + 1) = y 0 * d ^ n + digVal d (fun t => y (t + 1)) n
  | 0 => by simp [digVal]
  | n + 1 => by
    rw [digVal, digVal_front d y n, digVal]
    ring

theorem lowVal_rev (d : ℕ) : ∀ (n : ℕ) (y : ℕ → ℕ), lowVal d (rev n y) n = digVal d y n
  | 0, _ => rfl
  | n + 1, y => by
    rw [digVal_front, lowVal, ← lowVal_rev d n fun t => y (t + 1)]
    congr 1
    · simp [rev]
    · rw [lowVal_sum, lowVal_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      simp only [rev]
      rw [show n + 1 - 1 - j = n - 1 - j + 1 by omega]

/-- The legs' values: `x` the input digits, `w` the digits after the QFT, `y` the output digits. -/
def vS (d n : ℕ) (y w x : ℕ → ℕ) (p : Port) (j _ : ℕ) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then x j
  else if p.node = 1 ∨ p.node = 2 ∨ p = ⟨4, false, 0⟩ then w j
  else if p = ⟨4, true, 0⟩ then lowVal d w (j + 1)
  else if p = ⟨4, false, 1⟩ then lowVal d w j
  else if p.node = 8 then lowVal d w n
  else if p = ⟨5, false, 0⟩ then digVal d y (j + 1)
  else if p = ⟨5, true, 0⟩ then digVal d y j
  else if p = ⟨5, true, 1⟩ then y j
  else 0

theorem evalS (hφ : ∀ k, φ 0 k = 0) (hy : ∀ t < n, σ t < d) (hx : ∀ t < n, σ (n + t) < d) :
    (DS.famExpand n).eval (radE d n φ) σ = qftProd d n (rev n σ) (fun t => σ (n + t)) := by
  set y := σ with hyd
  set x := fun t => σ (n + t) with hxd
  set w := rev n y with hwd
  have hx : ∀ t < n, x t < d := hx
  have hw' : ∀ t < n, w t < d := fun t ht => hy _ (by omega)
  have c1 : ∀ p, p ≠ (⟨2, true, 1⟩ : Port) → p ≠ ⟨0, false, 1⟩ → ∀ j, DS.cnt n j p = 1 :=
    fun p h1 h2 j => fcnt_one (by simp [DS, h1, h2]) j
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have i0 : DS.cn n 0 = n := cn_in (by decide)
  have i1 : DS.cn n 1 = n := cn_in (by decide)
  have i2 : DS.cn n 2 = n := cn_in (by decide)
  have i4 : DS.cn n 4 = n := cn_in (by decide)
  have i5 : DS.cn n 5 = n := cn_in (by decide)
  have i6 : DS.cn n 6 = 1 := cn_out (by decide)
  have i7 : DS.cn n 7 = 1 := cn_out (by decide)
  have i8 : DS.cn n 8 = 1 := cn_out (by decide)
  have dn : (radE d n φ).dimv (if n = 0 then n else n - 1) = d ^ n := dv φ le_rfl
  have zz : ∀ v : ℕ, ex (φ 0 v) = 1 := fun v => by rw [hφ]; exact ex_zero
  have hB : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      DS.nodeW n (radE d n φ) u ⟨4, .B, 0, 0, [0], [0, 0]⟩ j =
        tB d (d ^ j) (u ⟨4, true, 0⟩ j 0) (u ⟨4, false, 0⟩ j 0) (u ⟨4, false, 1⟩ j 0) := by
    intro u j hj
    rw [B_val (c1 _ (by decide) (by decide) j) (c1 _ (by decide) (by decide) j)
      (c1 _ (by decide) (by decide) j)]
    show tB ((radE d n φ).dimv 0) ((radE d n φ).dimv (if j = 0 then n else j - 1)) _ _ _ = _
    rw [dv φ hj.le, h0 (by omega)]
  have hS : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      DS.nodeW n (radE d n φ) u ⟨5, .S, 0, 0, [0, 0], [0]⟩ j =
        tB (d ^ j) d (u ⟨5, false, 0⟩ j 0) (u ⟨5, true, 0⟩ j 0) (u ⟨5, true, 1⟩ j 0) := by
    intro u j hj
    rw [S_val (c1 _ (by decide) (by decide) j) (c1 _ (by decide) (by decide) j)
      (c1 _ (by decide) (by decide) j)]
    show tB ((radE d n φ).dimv (if j = 0 then n else j - 1)) ((radE d n φ).dimv 0) _ _ _ = _
    rw [dv φ hj.le, h0 (by omega)]
  have hF : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      DS.nodeW n (radE d n φ) u ⟨1, .F, 0, 0, [0], [0]⟩ j =
        fou d (u ⟨1, true, 0⟩ j 0) (u ⟨1, false, 0⟩ j 0) := by
    intro u j hj
    rw [F_val (c1 _ (by decide) (by decide) j) (c1 _ (by decide) (by decide) j)]
    show fou ((radE d n φ).dimv 0) _ _ = _
    rw [h0 (by omega)]
  have m0 : (⟨0, .Z, 0, 0, [0], [0, 0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m2 : (⟨2, .Z, 0, 0, [0, 0], [0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m4 : (⟨4, .B, 0, 0, [0], [0, 0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m5 : (⟨5, .S, 0, 0, [0, 0], [0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m6 : (⟨6, .Z, 0, 0, [0], []⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m7 : (⟨7, .Z, 0, 0, [], [0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have m8 : (⟨8, .Z, 0, 0, [0], [0]⟩ : DNode) ∈ DS.base.nodes := by simp [DS]
  have l1 : (⟨⟨4, true, 0⟩, ⟨4, false, 1⟩, ⟨8, false, 0⟩, ⟨6, true, 0⟩⟩ : FLink) ∈ DS.links := by
    simp [DS]
  have l2 : (⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨8, true, 0⟩, ⟨7, false, 0⟩⟩ : FLink) ∈ DS.links := by
    simp [DS]
  have hkey : ∀ u, DS.Cons n (radE d n φ) σ u → DS.Weight n (radE d n φ) u ≠ 0 →
      ∀ p j i, Leg.Ok DS n (.c p j i) → u p j i = vS d n y w x p j i := by
    intro u hc hw p j i hok
    have hn := Weight_ne hw
    have b0 : ∀ t < n, u ⟨5, true, 1⟩ t 0 = y t := fun t ht => by
      have := hc.bnd 0 (by decide) t ht
      simpa [DS, bnd, hyd] using this
    have b1 : ∀ t < n, u ⟨0, false, 0⟩ t 0 = x t := fun t ht => by
      have := hc.bnd 1 (by decide) t ht
      simpa [DS, bnd, hxd] using this
    have w0 := fun t (ht : t < n) => hc.wire (⟨0, true, 0⟩, ⟨1, false, 0⟩) (by simp [DS]) t
      (by rw [i0]; exact ht)
    have w1 := fun t (ht : t < n) => hc.wire (⟨1, true, 0⟩, ⟨2, false, 0⟩) (by simp [DS]) t
      (by rw [i1]; exact ht)
    have w2 := fun t (ht : t < n) => hc.wire (⟨2, true, 0⟩, ⟨4, false, 0⟩) (by simp [DS]) t
      (by rw [i2]; exact ht)
    have nB : ∀ t < n, u ⟨4, true, 0⟩ t 0 = u ⟨4, false, 0⟩ t 0 * d ^ t + u ⟨4, false, 1⟩ t 0 :=
      fun t ht => by
        have := hn _ m4 t (by rw [i4]; exact ht)
        rw [hB u t ht] at this
        exact RadixNet.tB_ne this
    have nS : ∀ t < n, u ⟨5, false, 0⟩ t 0 = u ⟨5, true, 0⟩ t 0 * d + u ⟨5, true, 1⟩ t 0 :=
      fun t ht => by
        have := hn _ m5 t (by rw [i5]; exact ht)
        rw [hS u t ht] at this
        exact RadixNet.tB_ne this
    have z6 : u ⟨6, true, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, k1, -⟩ := Z_const rfl (hn _ m6 0 (by rw [i6]; omega))
      have hk : k < (radE d n φ).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega)]; omega
    have z7 : u ⟨7, false, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, -, k1⟩ := Z_const rfl (hn _ m7 0 (by rw [i7]; omega))
      have hk : k < (radE d n φ).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega)]; omega
    have z8 : u ⟨8, true, 0⟩ 0 0 = u ⟨8, false, 0⟩ 0 0 := by
      obtain ⟨k, -, k1, k2⟩ := Z_const rfl (hn _ m8 0 (by rw [i8]; omega))
      rw [k1 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega),
        k2 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega)]
    set v := fun t => u ⟨4, false, 0⟩ t 0 with hv
    have hvd : ∀ t < n, v t < d := fun t ht => by
      have h := (w2 t ht).2
      rw [(w2 t ht).1] at h
      have h : v t < (radE d n φ).dimv 0 := h
      rwa [h0 (by omega)] at h
    have B1 : ∀ t < n, u ⟨4, false, 1⟩ t 0 = lowVal d v t := by
      intro t
      induction t with
      | zero =>
        intro ht
        exact ((hc.link ht _ l1).1).1.symm.trans z6
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l1).2.1) t ht).1
        rw [← this, nB t (by omega), ih (by omega), lowVal]
    have B2 : ∀ t < n, u ⟨4, true, 0⟩ t 0 = lowVal d v (t + 1) := fun t ht => by
      rw [nB t ht, B1 t ht, lowVal]
    have S1 : ∀ t < n, u ⟨5, true, 0⟩ t 0 = digVal d y t := by
      intro t
      induction t with
      | zero =>
        intro ht
        exact ((hc.link ht _ l2).1).1.symm.trans z7
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l2).2.1) t ht).1
        rw [← this, nS t (by omega), ih (by omega), b0 t (by omega), digVal, mul_comm]
    have S2 : ∀ t < n, u ⟨5, false, 0⟩ t 0 = digVal d y (t + 1) := fun t ht => by
      rw [nS t ht, S1 t ht, b0 t ht, digVal, mul_comm]
    have F1 : u ⟨8, false, 0⟩ 0 0 = lowVal d v n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l1).1
        rw [← this.trans rfl, z6, hz]; rfl
      · have := ((hc.link hz _ l1).2.2).1
        rw [← this.trans rfl, B2 _ (by omega), show n - 1 + 1 = n by omega]
    have F2 : u ⟨8, true, 0⟩ 0 0 = digVal d y n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l2).1
        rw [← this.trans rfl, z7, hz]; rfl
      · have := ((hc.link hz _ l2).2.2).1
        rw [← this.trans rfl, S2 _ (by omega), show n - 1 + 1 = n by omega]
    have hvw : ∀ t < n, v t = w t := lowVal_inj hvd hw'
      (by rw [← F1, ← z8, F2, hwd, lowVal_rev])
    have hlv : ∀ t ≤ n, lowVal d v t = lowVal d w t := fun t ht => by
      rw [lowVal_sum, lowVal_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [hvw j (by have := Finset.mem_range.1 hj; omega)]
    have z0 : ∀ t < n, u ⟨0, true, 0⟩ t 0 = x t ∧ ∀ i < DS.cnt n t ⟨0, false, 1⟩,
        u ⟨0, false, 1⟩ t i = x t := fun t ht => by
      obtain ⟨k, -, k1, k2⟩ := Z_const rfl (hn _ m0 t (by rw [i0]; exact ht))
      have ek : k = x t :=
        (k2 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega)).symm.trans (b1 t ht)
      rw [ek] at k1 k2
      exact ⟨k1 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega), k2 1 (by simp)⟩
    have z2 : ∀ t < n, u ⟨2, true, 0⟩ t 0 = w t ∧ u ⟨2, false, 0⟩ t 0 = w t ∧
        ∀ i < DS.cnt n t ⟨2, true, 1⟩, u ⟨2, true, 1⟩ t i = w t := fun t ht => by
      obtain ⟨k, -, k1, k2⟩ := Z_const rfl (hn _ m2 t (by rw [i2]; exact ht))
      have a := k1 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega)
      have ek : k = w t := a.symm.trans ((w2 t ht).1.trans (hvw t ht))
      rw [ek] at k1 k2 a
      exact ⟨a, k2 0 (by simp) 0 (by rw [c1 _ (by decide) (by decide)]; omega), k1 1 (by simp)⟩
    obtain ⟨hp, hj, hi⟩ := hok
    have hp : p ∈ [(⟨5, true, 1⟩ : Port), ⟨0, false, 0⟩, ⟨0, true, 0⟩, ⟨1, false, 0⟩, ⟨1, true, 0⟩,
        ⟨2, false, 0⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩, ⟨4, true, 0⟩, ⟨4, false, 1⟩, ⟨8, false, 0⟩,
        ⟨6, true, 0⟩, ⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨8, true, 0⟩, ⟨7, false, 0⟩, ⟨2, true, 1⟩,
        ⟨0, false, 1⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first
      | (rw [c1 _ (by decide) (by decide)] at hi; obtain rfl : i = 0 := by omega)
      | skip
    · rw [i5] at hj; simpa [vS] using b0 j hj
    · rw [i0] at hj; simpa [vS] using b1 j hj
    · rw [i0] at hj; simpa [vS] using (z0 j hj).1
    · rw [i1] at hj; simpa [vS] using (w0 j hj).1.symm.trans (z0 j hj).1
    · rw [i1] at hj; simpa [vS] using (w1 j hj).1.trans (z2 j hj).2.1
    · rw [i2] at hj; simpa [vS] using (z2 j hj).2.1
    · rw [i2] at hj; simpa [vS] using (z2 j hj).1
    · rw [i4] at hj; simpa [vS] using hvw j hj
    · rw [i4] at hj; simpa [vS] using (B2 j hj).trans (hlv (j + 1) (by omega))
    · rw [i4] at hj; simpa [vS] using (B1 j hj).trans (hlv j (by omega))
    · rw [i8] at hj; obtain rfl : j = 0 := by omega
      simpa [vS] using F1.trans (hlv n le_rfl)
    · rw [i6] at hj; obtain rfl : j = 0 := by omega
      simpa [vS] using z6
    · rw [i5] at hj; simpa [vS] using S2 j hj
    · rw [i5] at hj; simpa [vS] using S1 j hj
    · rw [i8] at hj; obtain rfl : j = 0 := by omega
      simpa [vS] using z8.trans (F1.trans (hlv n le_rfl))
    · rw [i7] at hj; obtain rfl : j = 0 := by omega
      simpa [vS] using z7
    · rw [i2] at hj; simpa [vS] using (z2 j hj).2.2 i hi
    · rw [i0] at hj; simpa [vS] using (z0 j hj).2 i hi
  have lw : ∀ t ≤ n, lowVal d w t < d ^ t := fun t ht => lowVal_lt fun j hj => hw' j (by omega)
  have ly : ∀ t ≤ n, digVal d y t < d ^ t := fun t ht => digVal_lt' fun j hj => hy j (by omega)
  have hyw : lowVal d w n = digVal d y n := lowVal_rev d n y
  rw [fam_eval flatS n _ σ {()} (fun _ => vS d n y w x)]
  · rw [Finset.sum_singleton]
    unfold Weight
    have e : ∀ f : DNode → ℂ, (DS.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], [0, 0]⟩ * f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .Z, 0, 0, [0, 0], [0]⟩ *
        f ⟨4, .B, 0, 0, [0], [0, 0]⟩ * f ⟨5, .S, 0, 0, [0, 0], [0]⟩ * f ⟨6, .Z, 0, 0, [0], []⟩ *
        f ⟨7, .Z, 0, 0, [], [0]⟩ * f ⟨8, .Z, 0, 0, [0], [0]⟩ := fun f => by simp [DS, mul_assoc]
    have e' : ∀ f : DPair → ℂ, (DS.pairs.map f).prod =
        f ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [DS]
    rw [e, e']
    simp only [i0, i1, i2, i4, i5, i6, i7, i8, prod_range_list, prod_jk, Finset.prod_range_one]
    have a0 : ∏ j ∈ Finset.range n, DS.nodeW n (radE d n φ) (vS d n y w x)
        ⟨0, .Z, 0, 0, [0], [0, 0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [Z_val (k := x j) rfl (by show x j < (radE d n φ).dimv 0; rw [h0 (by omega)]; exact hx j hj)
        true 0 (by simp) (by rw [c1 _ (by decide) (by decide)]; omega) (fun a _ i _ => by simp [vS])
        (fun a _ i _ => by simp [vS])]
      exact zz _
    have a2 : ∏ j ∈ Finset.range n, DS.nodeW n (radE d n φ) (vS d n y w x)
        ⟨2, .Z, 0, 0, [0, 0], [0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [Z_val (k := w j) rfl (by show w j < (radE d n φ).dimv 0; rw [h0 (by omega)]; exact hw' j hj)
        true 0 (by simp) (by rw [c1 _ (by decide) (by decide)]; omega) (fun a _ i _ => by simp [vS])
        (fun a _ i _ => by simp [vS])]
      exact zz _
    have a4 : ∏ j ∈ Finset.range n, DS.nodeW n (radE d n φ) (vS d n y w x)
        ⟨4, .B, 0, 0, [0], [0, 0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [hB _ j hj]
      have := RadixNet.tB_at (hw' j hj) (lw j hj.le)
      simpa [vS, lowVal] using this
    have a5 : ∏ j ∈ Finset.range n, DS.nodeW n (radE d n φ) (vS d n y w x)
        ⟨5, .S, 0, 0, [0, 0], [0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [hS _ j hj]
      have := RadixNet.tB_at (ly j hj.le) (hy j hj)
      simpa [vS, digVal, mul_comm] using this
    have a6 : DS.nodeW n (radE d n φ) (vS d n y w x) ⟨6, .Z, 0, 0, [0], []⟩ 0 = 1 := by
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ).dimv n; rw [dv_top]; omega)
        true 0 (by simp) (by rw [c1 _ (by decide) (by decide)]; omega) (fun a _ i _ => by simp [vS])
        (fun a ha i _ => by simp at ha)]
      exact zz _
    have a7 : DS.nodeW n (radE d n φ) (vS d n y w x) ⟨7, .Z, 0, 0, [], [0]⟩ 0 = 1 := by
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ).dimv n; rw [dv_top]; omega)
        false 0 (by simp) (by rw [c1 _ (by decide) (by decide)]; omega) (fun a ha i _ => by simp at ha)
        (fun a _ i _ => by simp [vS])]
      exact zz _
    have a8 : DS.nodeW n (radE d n φ) (vS d n y w x) ⟨8, .Z, 0, 0, [0], [0]⟩ 0 = 1 := by
      rw [Z_val (k := lowVal d w n) rfl
        (by show lowVal d w n < (radE d n φ).dimv (if n = 0 then n else n - 1)
            rw [dn]; exact lw n le_rfl)
        true 0 (by simp) (by rw [c1 _ (by decide) (by decide)]; omega) (fun a _ i _ => by simp [vS])
        (fun a _ i _ => by simp [vS])]
      exact zz _
    rw [a0, a2, a4, a5, a6, a7, a8]
    simp only [one_mul, mul_one]
    unfold qftProd
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [hF _ j (Finset.mem_range.1 hj)]
      simp [vS]
    · refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      rw [ZP_val _ (j, j + 1 + k) rfl]
      congr 1
      have hd : (radE d n φ).dimv (ixAt n DS.dim 3 (j + 1 + k - j) 0) = d ^ (k + 2) := by
        show (radE d n φ).dimv (j + 1 + k - j) = _
        rw [dv_at φ (by omega)]
        congr 1; omega
      simp only [hd, vS]
      simp
      ring
  · intro _ _
    have g0 : 0 < (radE d n φ).dimv n := by rw [dv_top]; omega
    have dj : ∀ j < n, (radE d n φ).dimv (if j + 1 = 0 then n else j + 1 - 1) = d ^ (j + 1) :=
      fun j hj => dv φ (by omega)
    have hn1 : 0 < n → n - 1 + 1 = n := by omega
    refine ⟨fun i hi t ht => ?_, fun w' hw j hj => ?_, fun hz l hl => ?_, fun hz l hl => ?_,
      fun p hp j k hjk hk => ?_⟩
    · have hi : i < 2 := hi
      interval_cases i
      · simp [DS, bnd, vS, hyd]
      · simp [DS, bnd, vS, hxd]
    · have hw : w' ∈ [((⟨0, true, 0⟩, ⟨1, false, 0⟩) : Port × Port), (⟨1, true, 0⟩, ⟨2, false, 0⟩),
        (⟨2, true, 0⟩, ⟨4, false, 0⟩)] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · rw [i0] at hj
        refine ⟨by simp [vS], ?_⟩
        show vS d n y w x ⟨0, true, 0⟩ j 0 < (radE d n φ).dimv 0
        rw [h0 (by omega)]; simpa [vS] using hx j hj
      · rw [i1] at hj
        refine ⟨by simp [vS], ?_⟩
        show vS d n y w x ⟨1, true, 0⟩ j 0 < (radE d n φ).dimv 0
        rw [h0 (by omega)]; simpa [vS] using hw' j hj
      · rw [i2] at hj
        refine ⟨by simp [vS], ?_⟩
        show vS d n y w x ⟨2, true, 0⟩ j 0 < (radE d n φ).dimv 0
        rw [h0 (by omega)]; simpa [vS] using hw' j hj
    · subst hz
      have hl : l ∈ [(⟨⟨4, true, 0⟩, ⟨4, false, 1⟩, ⟨8, false, 0⟩, ⟨6, true, 0⟩⟩ : FLink),
        ⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨8, true, 0⟩, ⟨7, false, 0⟩⟩] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [vS, lowVal], g0⟩
      · exact ⟨by simp [vS, lowVal], g0⟩
    · have hl : l ∈ [(⟨⟨4, true, 0⟩, ⟨4, false, 1⟩, ⟨8, false, 0⟩, ⟨6, true, 0⟩⟩ : FLink),
        ⟨⟨5, false, 0⟩, ⟨5, true, 0⟩, ⟨8, true, 0⟩, ⟨7, false, 0⟩⟩] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · refine ⟨⟨by simp [vS, lowVal], g0⟩, fun j hj => ⟨by simp [vS], ?_⟩, by simp [vS, hn1 hz], ?_⟩
        · exact lt_of_lt_of_eq (lw (j + 1) (by omega)) (dj j (by omega)).symm
        · exact lt_of_lt_of_eq (lw (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
      · refine ⟨⟨by simp [vS, digVal], g0⟩, fun j hj => ⟨by simp [vS], ?_⟩,
          by simp [vS, hn1 hz, hyw], ?_⟩
        · exact lt_of_lt_of_eq (ly (j + 1) (by omega)) (dj j (by omega)).symm
        · exact lt_of_lt_of_eq (ly (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
    · have hp : p ∈ [(⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ : DPair)] := hp
      rw [List.mem_singleton] at hp
      subst hp
      constructor
      · show vS d n y w x ⟨2, true, 1⟩ j _ < (radE d n φ).dimv 0
        rw [h0 (by omega)]; simpa [vS] using hw' j (by omega)
      · show vS d n y w x ⟨0, false, 1⟩ k _ < (radE d n φ).dimv 0
        rw [h0 (by omega)]; simpa [vS] using hx k hk
  · exact fun u hc hw => ⟨(), by simp, hkey u hc hw⟩
  · exact fun _ _ _ _ _ => rfl

/-- The QFT circuit with the final swaps on `n` wires is the Fourier matrix of size `d ^ n`, wire `0`
most significant on both sides. -/
theorem famSwap {d : ℕ} (hd : 0 < d) (n : ℕ) :
    DEqual (radE d n FamQft.φ0) 1 (DS.famExpand n) 1
      ((FamReg.DR false false false).famExpand n) := by
  refine dequal_flat flatS (FamReg.flatR _ _ _) rfl (fun p hp j => ?_) (FamReg.bnd0 _ _ _)
    fun σ hσ => ?_
  · have hp : p ∈ [(⟨5, true, 1⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hσ : ∀ i < 2 * n, σ i < (radE d n FamQft.φ0).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) FamQft.φ0 (show 0 < n by omega)]; exact hσ i hi
  rw [evalS (fun _ => rfl) (fun t ht => hσ' t (by omega)) (fun t ht => hσ' (n + t) (by omega)),
    FamReg.evalReg false false false (fun _ => rfl) (fun t ht => hσ' t (by omega))
      (fun t ht => hσ' (n + t) (by omega)), qftProd_eq hd, ← lowVal_lo, ← digVal_hi, lowVal_rev]
  rfl

end FamSwap

end ArchytasZX
