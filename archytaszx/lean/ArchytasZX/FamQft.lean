/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatNode

/-!
# The QFT circuit is the Fourier matrix of size `d ^ n`

`D0`: the QFT circuit without final swaps as a boxed diagram: `F` on every digit, then the pair phase
`x y / d ^ (k - j + 1)` from output digit `j` to input digit `k > j`. `D1`: one Fourier box of dimension
`d ^ n` between a binder chain, input wire `0` most significant, and a splitter chain, output wire `0`
least significant.

`famQft`: for every `n` and every `d > 0` both expansions at `n` copies are the same tensor: `evalQ0`
and `evalQ1` give the two entries, `qftProd_eq` (one radix step per layer) their equality.
-/

namespace ArchytasZX

namespace FamQft

open List Diagram FamDiagram

/-- The QFT circuit. -/
def D0 : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], [0, 0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩],
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩)],
        outs := [⟨2, true, 0⟩], ins := [⟨0, false, 0⟩], boxes := [⟨0, 0, none, [0, 1, 2], []⟩] },
    links := [],
    pairs := [⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩],
    ph := [], dim := [(3, fun _ c => c)], legs := [] }

/-- The Fourier box of dimension `d ^ n` between the digit chains. -/
def D1 : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], []⟩, ⟨1, .B, 0, 0, [0], [0, 0]⟩, ⟨2, .F, 0, 0, [0], [0]⟩,
          ⟨3, .S, 0, 0, [0, 0], [0]⟩, ⟨4, .Z, 0, 0, [], [0]⟩],
        wires := [], outs := [⟨3, true, 0⟩], ins := [⟨1, false, 1⟩],
        boxes := [⟨0, 0, none, [1], []⟩, ⟨1, 0, none, [3], []⟩] },
    links := [⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩,
              ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩],
    pairs := [], ph := [(3, fun n j => if j = 0 then n else j - 1)],
    dim := [(0, fun n _ => n), (1, fun n j => if j = 0 then n else j - 1),
            (2, fun n _ => if n = 0 then n else n - 1), (4, fun n _ => n)],
    legs := [(⟨0, true, 0⟩, fun n _ => n), (⟨1, true, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
             (⟨1, false, 0⟩, fun n j => if j = 0 then n else j - 1),
             (⟨2, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
             (⟨2, false, 0⟩, fun n _ => if n = 0 then n else n - 1),
             (⟨3, true, 1⟩, fun n j => if j = 0 then n else j - 1),
             (⟨3, false, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
             (⟨4, false, 0⟩, fun n _ => n)] }

theorem flat0 : FlatF D0 := by flatF

theorem flat1 : FlatF D1 := by flatF

/-- Zero phases. -/
def φ0 : ℕ → ℕ → ℝ := fun _ _ => 0

/-- The output digit `t` in slot order. -/
def digO (σ : ℕ → ℕ) (t : ℕ) : ℕ := σ t

/-- The input digit `t` in slot order. -/
def digI (n : ℕ) (σ : ℕ → ℕ) (t : ℕ) : ℕ := σ (n + t)

variable {d n : ℕ} {σ : ℕ → ℕ}

/-- The legs' values of the QFT circuit: copy `j`'s input digit before `F`, its output digit after. -/
def v0 (y x : ℕ → ℕ) (p : Port) (j _ : ℕ) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then x j else y j

/-! ## The circuit -/

theorem evalQ0 (hy : ∀ t < n, digO σ t < d) (hx : ∀ t < n, digI n σ t < d) :
    (D0.famExpand n).eval (radE d n φ0) σ = qftProd d n (digO σ) (digI n σ) := by
  set y := digO σ with hyd
  set x := digI n σ with hxd
  have c1 : ∀ p ∈ [(⟨0, true, 0⟩ : Port), ⟨0, false, 0⟩, ⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, true, 0⟩,
      ⟨2, false, 0⟩], ∀ j, D0.cnt n j p = 1 := fun p hp j => fcnt_one (by revert p; decide) j
  have h0 : 0 < n → (radE d n φ0).dimv 0 = d := dv_zero φ0
  have hkey : ∀ u, D0.Cons n (radE d n φ0) σ u → D0.Weight n (radE d n φ0) u ≠ 0 →
      ∀ p j i, Leg.Ok D0 n (.c p j i) → u p j i = v0 y x p j i := by
    intro u hc hw p j i hok
    have hn := Weight_ne hw
    have hj : j < n := by
      obtain ⟨hp, hj, -⟩ := hok
      have : ∀ p ∈ D0.used, D0.cn n p.node = n := by
        intro p hp; refine cn_in ?_; revert p; decide
      rwa [this p hp] at hj
    have b0 : u ⟨2, true, 0⟩ j 0 = y j := by
      have := hc.bnd 0 (by decide) j hj
      simpa [D0, bnd, digO, hyd] using this
    have b1 : u ⟨0, false, 0⟩ j 0 = x j := by
      have := hc.bnd 1 (by decide) j hj
      simpa [D0, bnd, digI, hxd] using this
    have w0 := (hc.wire (⟨0, true, 0⟩, ⟨1, false, 0⟩) (by simp [D0]) j
      (by rw [cn_in (by decide)]; exact hj)).1
    have w1 := (hc.wire (⟨1, true, 0⟩, ⟨2, false, 0⟩) (by simp [D0]) j
      (by rw [cn_in (by decide)]; exact hj)).1
    obtain ⟨k, -, k1, k2⟩ := Z_const (x := ⟨0, .Z, 0, 0, [0], [0, 0]⟩) rfl
      (hn _ (by simp [D0]) j (by rw [cn_in (by decide)]; exact hj))
    obtain ⟨m, -, m1, m2⟩ := Z_const (x := ⟨2, .Z, 0, 0, [0, 0], [0]⟩) rfl
      (hn _ (by simp [D0]) j (by rw [cn_in (by decide)]; exact hj))
    have ek : k = x j := (k2 0 (by simp) 0 (by rw [c1 _ (by simp)]; omega)).symm.trans b1
    have em : m = y j := (m1 0 (by simp) 0 (by rw [c1 _ (by simp)]; omega)).symm.trans b0
    have a0 := k1 0 (by simp) 0 (by rw [c1 _ (by simp)]; omega)
    have a2 := m2 0 (by simp) 0 (by rw [c1 _ (by simp)]; omega)
    obtain ⟨hp, -, hi⟩ := hok
    have hp : p ∈ [(⟨2, true, 0⟩ : Port), ⟨0, false, 0⟩, ⟨0, true, 0⟩, ⟨1, false, 0⟩, ⟨1, true, 0⟩,
      ⟨2, false, 0⟩, ⟨2, true, 1⟩, ⟨0, false, 1⟩] :=
      (by decide : ∀ p ∈ D0.used, p ∈ [(⟨2, true, 0⟩ : Port), ⟨0, false, 0⟩, ⟨0, true, 0⟩,
        ⟨1, false, 0⟩, ⟨1, true, 0⟩, ⟨2, false, 0⟩, ⟨2, true, 1⟩, ⟨0, false, 1⟩]) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simpa [v0] using b0
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simpa [v0] using b1
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simpa [v0, ek] using a0
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simp only [v0, or_true, ite_true]
      exact w0.symm.trans (a0.trans ek)
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simpa [v0] using w1.trans (a2.trans em)
    · rw [c1 _ (by simp)] at hi; obtain rfl : i = 0 := by omega
      simpa [v0, em] using a2
    · simpa [v0, em] using m1 1 (by simp) i hi
    · simpa [v0, ek] using k2 1 (by simp) i hi
  rw [fam_eval flat0 n _ σ {()} (fun _ => v0 y x)]
  · rw [Finset.sum_singleton]
    unfold Weight
    have e : ∀ f : DNode → ℂ, (D0.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], [0, 0]⟩ * (f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .Z, 0, 0, [0, 0], [0]⟩) :=
      fun f => by simp [D0]
    have e' : ∀ f : DPair → ℂ, (D0.pairs.map f).prod =
        f ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [D0]
    rw [e, e']
    simp only [cn_in (F := D0) (n := n) (show inBoxes D0.base.boxes 0 = true by decide),
      cn_in (F := D0) (n := n) (show inBoxes D0.base.boxes 1 = true by decide),
      cn_in (F := D0) (n := n) (show inBoxes D0.base.boxes 2 = true by decide), prod_range_list,
      prod_jk]
    have z0 : ∏ j ∈ Finset.range n, D0.nodeW n (radE d n φ0) (v0 y x) ⟨0, .Z, 0, 0, [0], [0, 0]⟩ j =
        1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [Z_val (k := x j) rfl (by show x j < (radE d n φ0).dimv 0; rw [h0 (by omega)]; exact hx j hj)
        true 0 (by simp) (by rw [c1 _ (by simp)]; omega) (fun a _ i _ => by simp [v0])
        (fun a _ i _ => by simp [v0])]
      exact ex_zero
    have z2 : ∏ j ∈ Finset.range n, D0.nodeW n (radE d n φ0) (v0 y x) ⟨2, .Z, 0, 0, [0, 0], [0]⟩ j =
        1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [Z_val (k := y j) rfl (by show y j < (radE d n φ0).dimv 0; rw [h0 (by omega)]; exact hy j hj)
        true 0 (by simp) (by rw [c1 _ (by simp)]; omega) (fun a _ i _ => by simp [v0])
        (fun a _ i _ => by simp [v0])]
      exact ex_zero
    rw [z0, z2, one_mul, mul_one]
    unfold qftProd
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [F_val (c1 _ (by simp) j) (c1 _ (by simp) j)]
      show fou ((radE d n φ0).dimv 0) _ _ = _
      rw [h0 (by omega)]
      simp [v0]
    · refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      rw [ZP_val _ (j, j + 1 + k) rfl]
      congr 1
      have hd : (radE d n φ0).dimv (ixAt n D0.dim 3 (j + 1 + k - j) 0) = d ^ (k + 2) := by
        show (radE d n φ0).dimv (j + 1 + k - j) = _
        rw [dv_at φ0 (by omega)]
        congr 1; omega
      simp only [hd, v0]
      simp
      ring
  · intro _ _
    refine ⟨fun i hi t ht => ?_, fun w hw j hj => ?_, fun _ l hl => by simp [D0] at hl,
      fun _ l hl => by simp [D0] at hl, fun p hp j k hjk hk => ?_⟩
    · have hi : i < 2 := hi
      interval_cases i
      · simp [D0, bnd, v0, hyd, digO]
      · simp [D0, bnd, v0, hxd, digI]
    · have hj : j < n := by
        have : ∀ w ∈ D0.base.wires, D0.cn n w.1.node = n := by
          intro w hw; refine cn_in ?_; revert w; decide
        rwa [this w hw] at hj
      have hw : w ∈ [((⟨0, true, 0⟩, ⟨1, false, 0⟩) : Port × Port), (⟨1, true, 0⟩, ⟨2, false, 0⟩)] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨by simp [v0], ?_⟩
        show v0 y x ⟨0, true, 0⟩ j 0 < (radE d n φ0).dimv 0
        rw [h0 (by omega)]; simpa [v0] using hx j hj
      · refine ⟨by simp [v0], ?_⟩
        show v0 y x ⟨1, true, 0⟩ j 0 < (radE d n φ0).dimv 0
        rw [h0 (by omega)]; simpa [v0] using hy j hj
    · have hp : p ∈ [(⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ : DPair)] := hp
      rw [List.mem_singleton] at hp
      subst hp
      constructor
      · show v0 y x ⟨2, true, 1⟩ j _ < (radE d n φ0).dimv 0
        rw [h0 (by omega)]; simpa [v0] using hy j (by omega)
      · show v0 y x ⟨0, false, 1⟩ k _ < (radE d n φ0).dimv 0
        rw [h0 (by omega)]; simpa [v0] using hx k hk
  · exact fun u hc hw => ⟨(), by simp, hkey u hc hw⟩
  · exact fun _ _ _ _ _ => rfl

/-! ## The Fourier box -/

/-- The legs' values of the Fourier side: partial binds and splits. -/
def v1 (d n : ℕ) (y x : ℕ → ℕ) (p : Port) (j _ : ℕ) : ℕ :=
  if p = ⟨1, true, 0⟩ then digVal d x (j + 1)
  else if p = ⟨1, false, 0⟩ then digVal d x j
  else if p = ⟨1, false, 1⟩ then x j
  else if p = ⟨2, false, 0⟩ then digVal d x n
  else if p = ⟨2, true, 0⟩ then lowVal d y n
  else if p = ⟨3, false, 0⟩ then lowVal d y (j + 1)
  else if p = ⟨3, true, 0⟩ then y j
  else if p = ⟨3, true, 1⟩ then lowVal d y j
  else 0

theorem evalQ1 (hy : ∀ t < n, digO σ t < d) (hx : ∀ t < n, digI n σ t < d) :
    (D1.famExpand n).eval (radE d n φ0) σ =
      fou (d ^ n) (lowVal d (digO σ) n) (digVal d (digI n σ) n) := by
  set y := digO σ with hyd
  set x := digI n σ with hxd
  have c1 : ∀ p j, D1.cnt n j p = 1 := fun p j => fcnt_one (by simp [D1]) j
  have h0 : 0 < n → (radE d n φ0).dimv 0 = d := dv_zero φ0
  have i1 : D1.cn n 1 = n := cn_in (by decide)
  have i3 : D1.cn n 3 = n := cn_in (by decide)
  have i0 : D1.cn n 0 = 1 := cn_out (by decide)
  have i2 : D1.cn n 2 = 1 := cn_out (by decide)
  have i4 : D1.cn n 4 = 1 := cn_out (by decide)
  have dn : (radE d n φ0).dimv (if n = 0 then n else n - 1) = d ^ n := dv φ0 le_rfl
  have hB : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      D1.nodeW n (radE d n φ0) u ⟨1, .B, 0, 0, [0], [0, 0]⟩ j =
        tB (d ^ j) d (u ⟨1, true, 0⟩ j 0) (u ⟨1, false, 0⟩ j 0) (u ⟨1, false, 1⟩ j 0) := by
    intro u j hj
    rw [B_val (c1 _ j) (c1 _ j) (c1 _ j)]
    show tB ((radE d n φ0).dimv (if j = 0 then n else j - 1)) ((radE d n φ0).dimv 0) _ _ _ = _
    rw [dv φ0 hj.le, h0 (by omega)]
  have hS : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      D1.nodeW n (radE d n φ0) u ⟨3, .S, 0, 0, [0, 0], [0]⟩ j =
        tB d (d ^ j) (u ⟨3, false, 0⟩ j 0) (u ⟨3, true, 0⟩ j 0) (u ⟨3, true, 1⟩ j 0) := by
    intro u j hj
    rw [S_val (c1 _ j) (c1 _ j) (c1 _ j)]
    show tB ((radE d n φ0).dimv 0) ((radE d n φ0).dimv (if j = 0 then n else j - 1)) _ _ _ = _
    rw [dv φ0 hj.le, h0 (by omega)]
  have hF : ∀ u : Port → ℕ → ℕ → ℕ,
      D1.nodeW n (radE d n φ0) u ⟨2, .F, 0, 0, [0], [0]⟩ 0 =
        fou (d ^ n) (u ⟨2, true, 0⟩ 0 0) (u ⟨2, false, 0⟩ 0 0) := by
    intro u
    rw [F_val (c1 _ 0) (c1 _ 0)]
    show fou ((radE d n φ0).dimv (if n = 0 then n else n - 1)) _ _ = _
    rw [dn]
  have hkey : ∀ u, D1.Cons n (radE d n φ0) σ u → D1.Weight n (radE d n φ0) u ≠ 0 →
      ∀ p j i, Leg.Ok D1 n (.c p j i) → u p j i = v1 d n y x p j i := by
    intro u hc hw p j i hok
    have hn := Weight_ne hw
    have b0 : ∀ t < n, u ⟨3, true, 0⟩ t 0 = y t := fun t ht => by
      have := hc.bnd 0 (by decide) t ht
      simpa [D1, bnd, digO, hyd] using this
    have b1 : ∀ t < n, u ⟨1, false, 1⟩ t 0 = x t := fun t ht => by
      have := hc.bnd 1 (by decide) t ht
      simpa [D1, bnd, digI, hxd] using this
    have nB : ∀ t < n, u ⟨1, true, 0⟩ t 0 = u ⟨1, false, 0⟩ t 0 * d + u ⟨1, false, 1⟩ t 0 :=
      fun t ht => by
        have := hn ⟨1, .B, 0, 0, [0], [0, 0]⟩ (by simp [D1]) t (by rw [i1]; exact ht)
        rw [hB u t ht] at this
        exact RadixNet.tB_ne this
    have nS : ∀ t < n, u ⟨3, false, 0⟩ t 0 = u ⟨3, true, 0⟩ t 0 * d ^ t + u ⟨3, true, 1⟩ t 0 :=
      fun t ht => by
        have := hn ⟨3, .S, 0, 0, [0, 0], [0]⟩ (by simp [D1]) t (by rw [i3]; exact ht)
        rw [hS u t ht] at this
        exact RadixNet.tB_ne this
    have z0 : u ⟨0, true, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, k1, -⟩ := Z_const (x := ⟨0, .Z, 0, 0, [0], []⟩) rfl
        (hn _ (by simp [D1]) 0 (by rw [i0]; omega))
      have hk : k < (radE d n φ0).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have z4 : u ⟨4, false, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, -, k1⟩ := Z_const (x := ⟨4, .Z, 0, 0, [], [0]⟩) rfl
        (hn _ (by simp [D1]) 0 (by rw [i4]; omega))
      have hk : k < (radE d n φ0).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have B1 : ∀ t < n, u ⟨1, false, 0⟩ t 0 = digVal d x t := by
      intro t
      induction t with
      | zero =>
        intro ht
        have := ((hc.link ht ⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩
          (by simp [D1])).1).1
        exact this.symm.trans z0
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) ⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩
          (by simp [D1])).2.1) t ht).1
        rw [← this, nB t (by omega), ih (by omega), b1 t (by omega), digVal, mul_comm]
    have B2 : ∀ t < n, u ⟨1, true, 0⟩ t 0 = digVal d x (t + 1) := fun t ht => by
      rw [nB t ht, B1 t ht, b1 t ht, digVal, mul_comm]
    have S1 : ∀ t < n, u ⟨3, true, 1⟩ t 0 = lowVal d y t := by
      intro t
      induction t with
      | zero =>
        intro ht
        have := ((hc.link ht ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩
          (by simp [D1])).1).1
        exact this.symm.trans z4
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩
          (by simp [D1])).2.1) t ht).1
        rw [← this, nS t (by omega), ih (by omega), b0 t (by omega), lowVal]
    have S2 : ∀ t < n, u ⟨3, false, 0⟩ t 0 = lowVal d y (t + 1) := fun t ht => by
      rw [nS t ht, S1 t ht, b0 t ht, lowVal]
    have F1 : u ⟨2, false, 0⟩ 0 0 = digVal d x n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz ⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩
          (by simp [D1])).1
        rw [← this.trans rfl, z0, hz]; rfl
      · have := ((hc.link hz ⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩
          (by simp [D1])).2.2).1
        rw [← this.trans rfl, B2 _ (by omega), show n - 1 + 1 = n by omega]
    have F2 : u ⟨2, true, 0⟩ 0 0 = lowVal d y n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩
          (by simp [D1])).1
        rw [← this.trans rfl, z4, hz]; rfl
      · have := ((hc.link hz ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩
          (by simp [D1])).2.2).1
        rw [← this.trans rfl, S2 _ (by omega), show n - 1 + 1 = n by omega]
    obtain ⟨hp, hj, hi⟩ := hok
    rw [c1] at hi
    obtain rfl : i = 0 := by omega
    have hp := (by decide : ∀ p ∈ D1.used, p ∈ [(⟨3, true, 0⟩ : Port), ⟨1, false, 1⟩, ⟨1, true, 0⟩,
      ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩, ⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩,
      ⟨4, false, 0⟩]) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [i3] at hj; simpa [v1] using b0 j hj
    · rw [i1] at hj; simpa [v1] using b1 j hj
    · rw [i1] at hj; simpa [v1] using B2 j hj
    · rw [i1] at hj; simpa [v1] using B1 j hj
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simpa [v1] using F1
    · rw [i0] at hj; obtain rfl : j = 0 := by omega
      simpa [v1] using z0
    · rw [i3] at hj; simpa [v1] using S2 j hj
    · rw [i3] at hj; simpa [v1] using S1 j hj
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simpa [v1] using F2
    · rw [i4] at hj; obtain rfl : j = 0 := by omega
      simpa [v1] using z4
  have lx : ∀ t ≤ n, digVal d x t < d ^ t := fun t ht => digVal_lt' fun j hj => hx j (by omega)
  have ly : ∀ t ≤ n, lowVal d y t < d ^ t := fun t ht => lowVal_lt fun j hj => hy j (by omega)
  rw [fam_eval flat1 n _ σ {()} (fun _ => v1 d n y x)]
  · rw [Finset.sum_singleton]
    unfold Weight
    have e : ∀ f : DNode → ℂ, (D1.base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], []⟩ * (f ⟨1, .B, 0, 0, [0], [0, 0]⟩ * (f ⟨2, .F, 0, 0, [0], [0]⟩ *
          (f ⟨3, .S, 0, 0, [0, 0], [0]⟩ * f ⟨4, .Z, 0, 0, [], [0]⟩))) :=
      fun f => by simp [D1]
    have e' : ∀ f : DPair → ℂ, (D1.pairs.map f).prod = 1 := fun f => by simp [D1]
    rw [e, e']
    simp only [i0, i1, i2, i3, i4, prod_range_list, Finset.prod_range_one]
    have w0 : D1.nodeW n (radE d n φ0) (v1 d n y x) ⟨0, .Z, 0, 0, [0], []⟩ 0 = 1 := by
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ0).dimv n; rw [dv_top]; omega)
        true 0 (by simp) (by rw [c1]; omega) (fun a _ i _ => by simp [v1])
        (fun a ha i _ => by simp at ha)]
      exact ex_zero
    have w4 : D1.nodeW n (radE d n φ0) (v1 d n y x) ⟨4, .Z, 0, 0, [], [0]⟩ 0 = 1 := by
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ0).dimv n; rw [dv_top]; omega)
        false 0 (by simp) (by rw [c1]; omega) (fun a ha i _ => by simp at ha)
        (fun a _ i _ => by simp [v1])]
      exact ex_zero
    have w1 : ∏ j ∈ Finset.range n, D1.nodeW n (radE d n φ0) (v1 d n y x)
        ⟨1, .B, 0, 0, [0], [0, 0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [hB _ j hj]
      have := RadixNet.tB_at (lx j hj.le) (hx j hj)
      simpa [v1, digVal, mul_comm] using this
    have w3 : ∏ j ∈ Finset.range n, D1.nodeW n (radE d n φ0) (v1 d n y x)
        ⟨3, .S, 0, 0, [0, 0], [0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [hS _ j hj]
      have := RadixNet.tB_at (hy j hj) (ly j hj.le)
      simpa [v1, lowVal] using this
    rw [w0, w1, w3, w4, hF]
    simp [v1]
  · intro _ _
    have g0 : 0 < (radE d n φ0).dimv n := by rw [dv_top]; omega
    refine ⟨fun i hi t ht => ?_, fun w hw j hj => by simp [D1] at hw, fun hz l hl => ?_,
      fun hz l hl => ?_, fun p hp j k hjk hk => by simp [D1] at hp⟩
    · have hi : i < 2 := hi
      interval_cases i
      · simp [D1, bnd, v1, hyd, digO]
      · simp [D1, bnd, v1, hxd, digI]
    · subst hz
      have hl : l ∈ [(⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink),
        ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [v1, digVal], g0⟩
      · exact ⟨by simp [v1, lowVal], g0⟩
    · have hl : l ∈ [(⟨⟨1, true, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink),
        ⟨⟨3, false, 0⟩, ⟨3, true, 1⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩] := hl
      have dj : ∀ j < n, (radE d n φ0).dimv (if j + 1 = 0 then n else j + 1 - 1) = d ^ (j + 1) :=
        fun j hj => dv φ0 (by omega)
      have hn1 : n - 1 + 1 = n := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · refine ⟨⟨by simp [v1, digVal], g0⟩, fun j hj => ⟨by simp [v1], ?_⟩, by simp [v1, hn1], ?_⟩
        · exact lt_of_lt_of_eq (lx (j + 1) (by omega)) (dj j (by omega)).symm
        · exact lt_of_lt_of_eq (lx (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
      · refine ⟨⟨by simp [v1, lowVal], g0⟩, fun j hj => ⟨by simp [v1], ?_⟩, by simp [v1, hn1], ?_⟩
        · exact lt_of_lt_of_eq (ly (j + 1) (by omega)) (dj j (by omega)).symm
        · exact lt_of_lt_of_eq (ly (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
  · exact fun u hc hw => ⟨(), by simp, hkey u hc hw⟩
  · exact fun _ _ _ _ _ => rfl

/-! ## Equality -/

/-- The QFT circuit on `n` wires is the Fourier matrix of size `d ^ n`, for every `n` and `d > 0`. -/
theorem famQft {d : ℕ} (hd : 0 < d) (n : ℕ) :
    DEqual (radE d n φ0) 1 (D0.famExpand n) 1 (D1.famExpand n) := by
  refine dequal_flat flat0 flat1 rfl
    (fun p hp j => ?_) (fun p hp j => ?_) fun σ hσ => ?_
  · have hp : p ∈ [(⟨2, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · have hp : p ∈ [(⟨3, true, 0⟩ : Port), ⟨1, false, 1⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hσ : ∀ i < 2 * n, σ i < (radE d n φ0).dimv 0 := hσ
  have hy : ∀ t < n, digO σ t < d := fun t ht => by
    rw [← dv_zero (d := d) φ0 (show 0 < n by omega)]; exact hσ t (by omega)
  have hx : ∀ t < n, digI n σ t < d := fun t ht => by
    rw [← dv_zero (d := d) φ0 (show 0 < n by omega)]; exact hσ (n + t) (by omega)
  rw [evalQ0 hy hx, evalQ1 hy hx, qftProd_eq hd, digVal_hi, lowVal_lo]

end FamQft

end ArchytasZX
