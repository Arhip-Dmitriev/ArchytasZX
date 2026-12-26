/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatNode

/-!
# One node on a register between digit chains

`DR lb ls mid`: `n` wires bound to a register of dimension `d ^ n` by a chain of binders, one node on
it (a Fourier box, or an X spider with the phase of index `n + 1` for `mid`), and the register split
into `n` wires by a chain of splitters. The first wire is the most significant digit, or the least
significant one of the inputs for `lb` and of the outputs for `ls`. `evalReg`: the entry of the
expansion is the node's entry at the two register values.
-/

namespace ArchytasZX

namespace FamReg

open List Diagram FamDiagram

/-- The register node. -/
def midN (mid : Bool) : DNode := ⟨2, if mid then .X else .F, 0, 0, [0], [0]⟩

/-- The boxed diagram. -/
def DR (lb ls mid : Bool) : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], []⟩, ⟨1, .B, 0, 0, [0], [0, 0]⟩, midN mid,
          ⟨3, .S, 0, 0, [0, 0], [0]⟩, ⟨4, .Z, 0, 0, [], [0]⟩],
        wires := [], outs := [⟨3, true, (!ls).toNat⟩], ins := [⟨1, false, (!lb).toNat⟩],
        boxes := [⟨0, 0, none, [1], []⟩, ⟨1, 0, none, [3], []⟩] },
    links := [⟨⟨1, true, 0⟩, ⟨1, false, lb.toNat⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩,
              ⟨⟨3, false, 0⟩, ⟨3, true, ls.toNat⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩],
    pairs := [],
    ph := (if lb then [(1, fun n j => if j = 0 then n else j - 1)] else []) ++
      (if mid then [(2, fun n _ => n + 1)] else []) ++
      (if ls then [(3, fun n j => if j = 0 then n else j - 1)] else []),
    dim := [(0, fun n _ => n)] ++
      (if lb then [] else [(1, fun n j => if j = 0 then n else j - 1)]) ++
      [(2, fun n _ => if n = 0 then n else n - 1)] ++
      (if ls then [] else [(3, fun n j => if j = 0 then n else j - 1)]) ++ [(4, fun n _ => n)],
    legs := [(⟨0, true, 0⟩, fun n _ => n), (⟨1, true, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
             (⟨1, false, lb.toNat⟩, fun n j => if j = 0 then n else j - 1),
             (⟨2, true, 0⟩, fun n _ => if n = 0 then n else n - 1),
             (⟨2, false, 0⟩, fun n _ => if n = 0 then n else n - 1),
             (⟨3, true, ls.toNat⟩, fun n j => if j = 0 then n else j - 1),
             (⟨3, false, 0⟩, fun n j => if j + 1 = 0 then n else j + 1 - 1),
             (⟨4, false, 0⟩, fun n _ => n)] }

theorem flatR (lb ls mid : Bool) : FlatF (DR lb ls mid) := by
  cases lb <;> cases ls <;> cases mid <;> flatF

/-- The value of the first digits, digit `0` least significant for `b`, else most significant. -/
def acc (b : Bool) (d : ℕ) (x : ℕ → ℕ) (n : ℕ) : ℕ := if b then lowVal d x n else digVal d x n

/-- One more digit `x` after `t` digits of value `p`. -/
def stp (b : Bool) (d t p x : ℕ) : ℕ := if b then x * d ^ t + p else p * d + x

theorem acc_zero (b : Bool) (d : ℕ) (x : ℕ → ℕ) : acc b d x 0 = 0 := by cases b <;> rfl

theorem acc_succ (b : Bool) (d : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    acc b d x (t + 1) = stp b d t (acc b d x t) (x t) := by
  cases b
  · simp [acc, stp, digVal, mul_comm]
  · simp [acc, stp, lowVal]

theorem acc_lt (b : Bool) {d : ℕ} {x : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, x j < d) : acc b d x n < d ^ n := by
  cases b
  · exact digVal_lt' h
  · exact lowVal_lt h

/-- The register node's entry. -/
noncomputable def midV (mid : Bool) (D : ℕ) (φ : ℕ → ℝ) (o i : ℕ) : ℂ :=
  if mid then tX D φ [o] [i] else fou D o i

variable {d n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The legs' values: partial binds and splits. -/
def vR (lb ls : Bool) (d n : ℕ) (y x : ℕ → ℕ) (p : Port) (j _ : ℕ) : ℕ :=
  if p = ⟨1, true, 0⟩ then acc lb d x (j + 1)
  else if p = ⟨1, false, lb.toNat⟩ then acc lb d x j
  else if p = ⟨1, false, (!lb).toNat⟩ then x j
  else if p = ⟨2, false, 0⟩ then acc lb d x n
  else if p = ⟨2, true, 0⟩ then acc ls d y n
  else if p = ⟨3, false, 0⟩ then acc ls d y (j + 1)
  else if p = ⟨3, true, (!ls).toNat⟩ then y j
  else if p = ⟨3, true, ls.toNat⟩ then acc ls d y j
  else 0

theorem evalReg (lb ls mid : Bool) (hφ : ∀ k, φ 0 k = 0) (hy : ∀ t < n, σ t < d)
    (hx : ∀ t < n, σ (n + t) < d) :
    ((DR lb ls mid).famExpand n).eval (radE d n φ) σ =
      midV mid (d ^ n) (φ (n + 1)) (acc ls d σ n) (acc lb d (fun t => σ (n + t)) n) := by
  set y := σ with hyd
  set x := fun t => σ (n + t) with hxd
  have hx : ∀ t < n, x t < d := hx
  have c1 : ∀ p j, (DR lb ls mid).cnt n j p = 1 := fun p j => fcnt_one (by simp [DR]) j
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have i1 : (DR lb ls mid).cn n 1 = n := cn_in (by simp [DR, inBoxes])
  have i3 : (DR lb ls mid).cn n 3 = n := cn_in (by simp [DR, inBoxes])
  have i0 : (DR lb ls mid).cn n 0 = 1 := cn_out (by simp [DR, inBoxes])
  have i2 : (DR lb ls mid).cn n 2 = 1 := cn_out (by simp [DR, inBoxes])
  have i4 : (DR lb ls mid).cn n 4 = 1 := cn_out (by simp [DR, inBoxes])
  have dn : (radE d n φ).dimv (if n = 0 then n else n - 1) = d ^ n := dv φ le_rfl
  have hB : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      ((DR lb ls mid).nodeW n (radE d n φ) u ⟨1, .B, 0, 0, [0], [0, 0]⟩ j ≠ 0 →
        u ⟨1, true, 0⟩ j 0 = stp lb d j (u ⟨1, false, lb.toNat⟩ j 0) (u ⟨1, false, (!lb).toNat⟩ j 0)) ∧
      (u ⟨1, false, lb.toNat⟩ j 0 < d ^ j → u ⟨1, false, (!lb).toNat⟩ j 0 < d →
        u ⟨1, true, 0⟩ j 0 = stp lb d j (u ⟨1, false, lb.toNat⟩ j 0) (u ⟨1, false, (!lb).toNat⟩ j 0) →
        (DR lb ls mid).nodeW n (radE d n φ) u ⟨1, .B, 0, 0, [0], [0, 0]⟩ j = 1) := by
    intro u j hj
    rw [B_val (c1 _ j) (c1 _ j) (c1 _ j)]
    cases lb
    · have e : tB ((radE d n φ).dimv (ixAt n (DR false ls mid).dim 1 j 0))
          ((radE d n φ).dimv (ixAt n (DR false ls mid).ph 1 j 0)) = tB (d ^ j) d := by
        have e1 : ixAt n (DR false ls mid).dim 1 j 0 = if j = 0 then n else j - 1 := by
          cases ls <;> rfl
        have e2 : ixAt n (DR false ls mid).ph 1 j 0 = 0 := by cases ls <;> cases mid <;> rfl
        rw [e1, e2, dv φ hj.le, h0 (by omega)]
      rw [e]
      exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
        rw [he]; exact RadixNet.tB_at ha hb⟩
    · have e : tB ((radE d n φ).dimv (ixAt n (DR true ls mid).dim 1 j 0))
          ((radE d n φ).dimv (ixAt n (DR true ls mid).ph 1 j 0)) = tB d (d ^ j) := by
        have e1 : ixAt n (DR true ls mid).ph 1 j 0 = if j = 0 then n else j - 1 := by
          cases ls <;> cases mid <;> rfl
        have e2 : ixAt n (DR true ls mid).dim 1 j 0 = 0 := by cases ls <;> rfl
        rw [e1, e2, dv φ hj.le, h0 (by omega)]
      rw [e]
      exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
        rw [he]; exact RadixNet.tB_at hb ha⟩
  have hS : ∀ u : Port → ℕ → ℕ → ℕ, ∀ j < n,
      ((DR lb ls mid).nodeW n (radE d n φ) u ⟨3, .S, 0, 0, [0, 0], [0]⟩ j ≠ 0 →
        u ⟨3, false, 0⟩ j 0 = stp ls d j (u ⟨3, true, ls.toNat⟩ j 0) (u ⟨3, true, (!ls).toNat⟩ j 0)) ∧
      (u ⟨3, true, ls.toNat⟩ j 0 < d ^ j → u ⟨3, true, (!ls).toNat⟩ j 0 < d →
        u ⟨3, false, 0⟩ j 0 = stp ls d j (u ⟨3, true, ls.toNat⟩ j 0) (u ⟨3, true, (!ls).toNat⟩ j 0) →
        (DR lb ls mid).nodeW n (radE d n φ) u ⟨3, .S, 0, 0, [0, 0], [0]⟩ j = 1) := by
    intro u j hj
    rw [S_val (c1 _ j) (c1 _ j) (c1 _ j)]
    cases ls
    · have e : tB ((radE d n φ).dimv (ixAt n (DR lb false mid).dim 3 j 0))
          ((radE d n φ).dimv (ixAt n (DR lb false mid).ph 3 j 0)) = tB (d ^ j) d := by
        have e1 : ixAt n (DR lb false mid).dim 3 j 0 = if j = 0 then n else j - 1 := by
          cases lb <;> rfl
        have e2 : ixAt n (DR lb false mid).ph 3 j 0 = 0 := by cases lb <;> cases mid <;> rfl
        rw [e1, e2, dv φ hj.le, h0 (by omega)]
      rw [e]
      exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
        rw [he]; exact RadixNet.tB_at ha hb⟩
    · have e : tB ((radE d n φ).dimv (ixAt n (DR lb true mid).dim 3 j 0))
          ((radE d n φ).dimv (ixAt n (DR lb true mid).ph 3 j 0)) = tB d (d ^ j) := by
        have e1 : ixAt n (DR lb true mid).ph 3 j 0 = if j = 0 then n else j - 1 := by
          cases lb <;> cases mid <;> rfl
        have e2 : ixAt n (DR lb true mid).dim 3 j 0 = 0 := by cases lb <;> rfl
        rw [e1, e2, dv φ hj.le, h0 (by omega)]
      rw [e]
      exact ⟨fun h => RadixNet.tB_ne h, fun ha hb he => by
        rw [he]; exact RadixNet.tB_at hb ha⟩
  have hF : ∀ u : Port → ℕ → ℕ → ℕ, (DR lb ls mid).nodeW n (radE d n φ) u (midN mid) 0 =
      midV mid (d ^ n) (φ (n + 1)) (u ⟨2, true, 0⟩ 0 0) (u ⟨2, false, 0⟩ 0 0) := by
    intro u
    have e1 : ixAt n (DR lb ls mid).dim 2 0 0 = if n = 0 then n else n - 1 := by
      cases lb <;> cases ls <;> rfl
    cases mid
    · show (DR lb ls false).nodeW n (radE d n φ) u ⟨2, .F, 0, 0, [0], [0]⟩ 0 = _
      rw [F_val (c1 _ 0) (c1 _ 0), e1, dn]; rfl
    · have e2 : ixAt n (DR lb ls true).ph 2 0 0 = n + 1 := by cases lb <;> cases ls <;> rfl
      show (DR lb ls true).nodeW n (radE d n φ) u ⟨2, .X, 0, 0, [0], [0]⟩ 0 = _
      rw [X_val (c1 _ 0) (c1 _ 0), e1, dn, e2]; rfl
  have m0 : (⟨0, .Z, 0, 0, [0], []⟩ : DNode) ∈ (DR lb ls mid).base.nodes := by simp [DR]
  have m1 : (⟨1, .B, 0, 0, [0], [0, 0]⟩ : DNode) ∈ (DR lb ls mid).base.nodes := by simp [DR]
  have m3 : (⟨3, .S, 0, 0, [0, 0], [0]⟩ : DNode) ∈ (DR lb ls mid).base.nodes := by simp [DR]
  have m4 : (⟨4, .Z, 0, 0, [], [0]⟩ : DNode) ∈ (DR lb ls mid).base.nodes := by simp [DR]
  have l1 : (⟨⟨1, true, 0⟩, ⟨1, false, lb.toNat⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink) ∈
      (DR lb ls mid).links := by simp [DR]
  have l2 : (⟨⟨3, false, 0⟩, ⟨3, true, ls.toNat⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩ : FLink) ∈
      (DR lb ls mid).links := by simp [DR]
  have z4d : ∀ j, ixAt n (DR lb ls mid).dim 4 j 0 = n := fun j => by cases lb <;> cases ls <;> rfl
  have hkey : ∀ u, (DR lb ls mid).Cons n (radE d n φ) σ u → (DR lb ls mid).Weight n (radE d n φ) u ≠ 0 →
      ∀ p j i, Leg.Ok (DR lb ls mid) n (.c p j i) → u p j i = vR lb ls d n y x p j i := by
    intro u hc hw p j i hok
    have hn := Weight_ne hw
    have b0 : ∀ t < n, u ⟨3, true, (!ls).toNat⟩ t 0 = y t := fun t ht => by
      have := hc.bnd 0 (by simp [DR, Diagram.bnd]) t ht
      simpa [DR, Diagram.bnd, hyd] using this
    have b1 : ∀ t < n, u ⟨1, false, (!lb).toNat⟩ t 0 = x t := fun t ht => by
      have := hc.bnd 1 (by simp [DR, Diagram.bnd]) t ht
      simpa [DR, Diagram.bnd, hxd] using this
    have nB := fun t (ht : t < n) => (hB u t ht).1 (hn _ m1 t (by rw [i1]; exact ht))
    have nS := fun t (ht : t < n) => (hS u t ht).1 (hn _ m3 t (by rw [i3]; exact ht))
    have z0 : u ⟨0, true, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, k1, -⟩ := Z_const rfl (hn _ m0 0 (by rw [i0]; omega))
      have hk : k < (radE d n φ).dimv n := hk
      rw [dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have z4 : u ⟨4, false, 0⟩ 0 0 = 0 := by
      obtain ⟨k, hk, -, k1⟩ := Z_const rfl (hn _ m4 0 (by rw [i4]; omega))
      simp only [z4d, dv_top] at hk
      rw [k1 0 (by simp) 0 (by rw [c1]; omega)]; omega
    have B1 : ∀ t < n, u ⟨1, false, lb.toNat⟩ t 0 = acc lb d x t := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [acc_zero]
        exact ((hc.link ht _ l1).1).1.symm.trans z0
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l1).2.1) t ht).1
        rw [← this, nB t (by omega), ih (by omega), b1 t (by omega), acc_succ]
    have B2 : ∀ t < n, u ⟨1, true, 0⟩ t 0 = acc lb d x (t + 1) := fun t ht => by
      rw [nB t ht, B1 t ht, b1 t ht, acc_succ]
    have S1 : ∀ t < n, u ⟨3, true, ls.toNat⟩ t 0 = acc ls d y t := by
      intro t
      induction t with
      | zero =>
        intro ht
        rw [acc_zero]
        exact ((hc.link ht _ l2).1).1.symm.trans z4
      | succ t ih =>
        intro ht
        have := (((hc.link (by omega) _ l2).2.1) t ht).1
        rw [← this, nS t (by omega), ih (by omega), b0 t (by omega), acc_succ]
    have S2 : ∀ t < n, u ⟨3, false, 0⟩ t 0 = acc ls d y (t + 1) := fun t ht => by
      rw [nS t ht, S1 t ht, b0 t ht, acc_succ]
    have F1 : u ⟨2, false, 0⟩ 0 0 = acc lb d x n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l1).1
        rw [← this.trans rfl, z0, hz, acc_zero]
      · have := ((hc.link hz _ l1).2.2).1
        rw [← this.trans rfl, B2 _ (by omega), show n - 1 + 1 = n by omega]
    have F2 : u ⟨2, true, 0⟩ 0 0 = acc ls d y n := by
      rcases Nat.eq_zero_or_pos n with hz | hz
      · have := (hc.link0 hz _ l2).1
        rw [← this.trans rfl, z4, hz, acc_zero]
      · have := ((hc.link hz _ l2).2.2).1
        rw [← this.trans rfl, S2 _ (by omega), show n - 1 + 1 = n by omega]
    obtain ⟨hp, hj, hi⟩ := hok
    rw [c1] at hi
    obtain rfl : i = 0 := by omega
    have hp : p ∈ [(⟨3, true, (!ls).toNat⟩ : Port), ⟨1, false, (!lb).toNat⟩, ⟨1, true, 0⟩,
        ⟨1, false, lb.toNat⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩, ⟨3, false, 0⟩, ⟨3, true, ls.toNat⟩,
        ⟨2, true, 0⟩, ⟨4, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [i3] at hj; rw [b0 j hj]; cases ls <;> simp [vR]
    · rw [i1] at hj; rw [b1 j hj]; cases lb <;> simp [vR]
    · rw [i1] at hj; simpa [vR] using B2 j hj
    · rw [i1] at hj; simpa [vR] using B1 j hj
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simpa [vR] using F1
    · rw [i0] at hj; obtain rfl : j = 0 := by omega
      simpa [vR] using z0
    · rw [i3] at hj; simpa [vR] using S2 j hj
    · rw [i3] at hj; rw [S1 j hj]; cases ls <;> simp [vR]
    · rw [i2] at hj; obtain rfl : j = 0 := by omega
      simpa [vR] using F2
    · rw [i4] at hj; obtain rfl : j = 0 := by omega
      simpa [vR] using z4
  have lx : ∀ t ≤ n, acc lb d x t < d ^ t := fun t ht => acc_lt lb fun j hj => hx j (by omega)
  have ly : ∀ t ≤ n, acc ls d y t < d ^ t := fun t ht => acc_lt ls fun j hj => hy j (by omega)
  have p1 : ∀ j i, vR lb ls d n y x ⟨1, false, (!lb).toNat⟩ j i = x j := fun j i => by
    cases lb <;> simp [vR]
  have p3 : ∀ j i, vR lb ls d n y x ⟨3, true, (!ls).toNat⟩ j i = y j := fun j i => by
    cases ls <;> simp [vR]
  have q3 : ∀ j i, vR lb ls d n y x ⟨3, true, ls.toNat⟩ j i = acc ls d y j := fun j i => by
    cases ls <;> simp [vR]
  have q1 : ∀ j i, vR lb ls d n y x ⟨1, false, lb.toNat⟩ j i = acc lb d x j := fun j i => by simp [vR]
  have r1 : ∀ j i, vR lb ls d n y x ⟨1, true, 0⟩ j i = acc lb d x (j + 1) := fun j i => by simp [vR]
  have r3 : ∀ j i, vR lb ls d n y x ⟨3, false, 0⟩ j i = acc ls d y (j + 1) := fun j i => by simp [vR]
  rw [fam_eval (flatR lb ls mid) n _ σ {()} (fun _ => vR lb ls d n y x)]
  · rw [Finset.sum_singleton]
    unfold Weight
    have e : ∀ f : DNode → ℂ, ((DR lb ls mid).base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], []⟩ * (f ⟨1, .B, 0, 0, [0], [0, 0]⟩ * (f (midN mid) *
          (f ⟨3, .S, 0, 0, [0, 0], [0]⟩ * f ⟨4, .Z, 0, 0, [], [0]⟩))) :=
      fun f => by simp [DR]
    have e' : ∀ f : DPair → ℂ, ((DR lb ls mid).pairs.map f).prod = 1 := fun f => by simp [DR]
    rw [e, e']
    simp only [i0, i1, i3, i4, show (DR lb ls mid).cn n (midN mid).id = 1 from i2, prod_range_list,
      Finset.prod_range_one]
    have w0 : (DR lb ls mid).nodeW n (radE d n φ) (vR lb ls d n y x) ⟨0, .Z, 0, 0, [0], []⟩ 0 = 1 := by
      have e2 : ixAt n (DR lb ls mid).ph 0 0 0 = 0 := by cases lb <;> cases ls <;> cases mid <;> rfl
      rw [Z_val (k := 0) rfl (by show 0 < (radE d n φ).dimv n; rw [dv_top]; omega)
        true 0 (by simp) (by rw [c1]; omega) (fun a _ i _ => by simp [vR])
        (fun a ha i _ => by simp at ha), e2]
      exact (congrArg ex (hφ 0)).trans ex_zero
    have w4 : (DR lb ls mid).nodeW n (radE d n φ) (vR lb ls d n y x) ⟨4, .Z, 0, 0, [], [0]⟩ 0 = 1 := by
      have e2 : ixAt n (DR lb ls mid).ph 4 0 0 = 0 := by cases lb <;> cases ls <;> cases mid <;> rfl
      rw [Z_val (k := 0) rfl (by simp only [z4d, dv_top]; omega)
        false 0 (by simp) (by rw [c1]; omega) (fun a ha i _ => by simp at ha)
        (fun a _ i _ => by simp [vR]), e2]
      exact (congrArg ex (hφ 0)).trans ex_zero
    have w1 : ∏ j ∈ Finset.range n, (DR lb ls mid).nodeW n (radE d n φ) (vR lb ls d n y x)
        ⟨1, .B, 0, 0, [0], [0, 0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      refine (hB _ j hj).2 ?_ ?_ ?_
      · rw [q1]; exact lx j hj.le
      · rw [p1]; exact hx j hj
      · rw [q1, p1, r1, acc_succ]
    have w3 : ∏ j ∈ Finset.range n, (DR lb ls mid).nodeW n (radE d n φ) (vR lb ls d n y x)
        ⟨3, .S, 0, 0, [0, 0], [0]⟩ j = 1 := Finset.prod_eq_one fun j hj => by
      have hj := Finset.mem_range.1 hj
      refine (hS _ j hj).2 ?_ ?_ ?_
      · rw [q3]; exact ly j hj.le
      · rw [p3]; exact hy j hj
      · rw [q3, p3, r3, acc_succ]
    rw [w0, w1, w3, w4, hF]
    simp [vR]
  · intro _ _
    have g0 : 0 < (radE d n φ).dimv n := by rw [dv_top]; omega
    refine ⟨fun i hi t ht => ?_, fun w hw j hj => by simp [DR] at hw, fun hz l hl => ?_,
      fun hz l hl => ?_, fun p hp j k hjk hk => by simp [DR] at hp⟩
    · have hi : i < 2 := hi
      interval_cases i
      · simpa [DR, Diagram.bnd, hyd] using p3 t 0
      · simpa [DR, Diagram.bnd, hxd] using p1 t 0
    · subst hz
      simp only [DR, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [vR, acc_zero], g0⟩
      · exact ⟨by simp [vR, acc_zero], g0⟩
    · have dj : ∀ j < n, (radE d n φ).dimv (if j + 1 = 0 then n else j + 1 - 1) = d ^ (j + 1) :=
        fun j hj => dv φ (by omega)
      have hn1 : n - 1 + 1 = n := by omega
      have k3 : ∀ j, (DR lb ls mid).dimC n ⟨3, false, 0⟩ j = if j + 1 = 0 then n else j + 1 - 1 :=
        fun j => by cases lb <;> cases ls <;> rfl
      have k4 : ∀ j, (DR lb ls mid).dimC n ⟨4, false, 0⟩ j = n :=
        fun j => by cases lb <;> cases ls <;> rfl
      have hl : l ∈ [(⟨⟨1, true, 0⟩, ⟨1, false, lb.toNat⟩, ⟨2, false, 0⟩, ⟨0, true, 0⟩⟩ : FLink),
        ⟨⟨3, false, 0⟩, ⟨3, true, ls.toNat⟩, ⟨2, true, 0⟩, ⟨4, false, 0⟩⟩] := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · refine ⟨⟨by simp [vR, acc_zero], g0⟩, fun j hj => ⟨by rw [r1, q1], ?_⟩,
          by simp [vR, hn1], ?_⟩
        · rw [r1]; exact lt_of_lt_of_eq (lx (j + 1) (by omega)) (dj j (by omega)).symm
        · rw [r1]; exact lt_of_lt_of_eq (lx (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
      · refine ⟨⟨by rw [q3]; simp [vR, acc_zero], ?_⟩, fun j hj => ⟨by rw [r3, q3], ?_⟩,
          by simp [vR, hn1], ?_⟩
        · rw [k4]; simpa [vR] using g0
        · rw [r3, k3]; exact lt_of_lt_of_eq (ly (j + 1) (by omega)) (dj j (by omega)).symm
        · rw [r3, k3]; exact lt_of_lt_of_eq (ly (n - 1 + 1) (by omega)) (dj (n - 1) (by omega)).symm
  · exact fun u hc hw => ⟨(), by simp, hkey u hc hw⟩
  · exact fun _ _ _ _ _ => rfl

/-- The boundary legs have the dimension `0`. -/
theorem bnd0 (lb ls mid : Bool) : ∀ p ∈ (DR lb ls mid).base.bnd, ∀ j, (DR lb ls mid).dimC n p j = 0 := by
  intro p hp j
  have hp : p ∈ [(⟨3, true, (!ls).toNat⟩ : Port), ⟨1, false, (!lb).toNat⟩] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> cases lb <;> cases ls <;> rfl

end FamReg

end ArchytasZX
