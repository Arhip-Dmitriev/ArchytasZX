/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQft
import ArchytasZX.FamReg
import ArchytasZX.FamWord

/-!
# The QFT circuit followed by its inverse

`DC w`: the QFT circuit, a phase of index `j + 1` on digit `j` for `w`, and the inverse circuit, in
one box. `evalC`: its entry as a sum over the Fourier digits. `famInverse`: without phases it is `n`
wires. `famShift`: with the phases `s k d ^ j / d ^ n` it is the X spider with phase `- s k / d ^ n`
on the register, digit `0` most significant, for every integer `s`. Both for every `n` and `d > 0`.
-/

namespace ArchytasZX

namespace FamQftInv

open List Diagram FamDiagram

/-- The QFT circuit, the digit phases for `w`, the inverse circuit. -/
def DC (w : Bool) : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], [0, 0]⟩, ⟨1, .F, 0, 0, [0], [0]⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩,
          ⟨4, .Z, 0, 0, [0, 0], [0]⟩, ⟨5, .F, 0, 0, [0], [0]⟩, ⟨6, .F, 0, 0, [0], [0]⟩,
          ⟨7, .F, 0, 0, [0], [0]⟩, ⟨8, .Z, 0, 0, [0], [0, 0]⟩] ++
          (if w then [⟨10, .Z, 0, 0, [0], [0]⟩] else []),
        wires := [(⟨0, true, 0⟩, ⟨1, false, 0⟩), (⟨1, true, 0⟩, ⟨2, false, 0⟩)] ++
          (if w then [(⟨2, true, 0⟩, ⟨10, false, 0⟩), (⟨10, true, 0⟩, ⟨4, false, 0⟩)]
            else [(⟨2, true, 0⟩, ⟨4, false, 0⟩)]) ++
          [(⟨4, true, 0⟩, ⟨5, false, 0⟩), (⟨5, true, 0⟩, ⟨6, false, 0⟩),
           (⟨6, true, 0⟩, ⟨7, false, 0⟩), (⟨7, true, 0⟩, ⟨8, false, 0⟩)],
        outs := [⟨8, true, 0⟩], ins := [⟨0, false, 0⟩],
        boxes := [⟨0, 0, none, [0, 1, 2, 4, 5, 6, 7, 8] ++ (if w then [10] else []), []⟩] },
    links := [],
    pairs := [⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩,
      ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩],
    ph := if w then [(10, fun _ j => j + 1)] else [],
    dim := [(3, fun _ c => c), (9, fun _ c => c)], legs := [] }

/-- The wire value a leg carries: `0` the output digit, `1` the input digit, `2` the Fourier digit,
`3` and `4` the values between the inverse's boxes. -/
def cls (p : Port) : ℕ :=
  if p.node = 0 ∨ p = ⟨1, false, 0⟩ then 1
  else if p.node = 1 ∨ p.node = 2 ∨ p.node = 10 ∨ p.node = 4 ∨ p = ⟨5, false, 0⟩ then 2
  else if p.node = 5 ∨ p = ⟨6, false, 0⟩ then 3
  else if p.node = 6 ∨ p = ⟨7, false, 0⟩ then 4 else 0

/-- The leg every leg of a value is led to. -/
def root (c : ℕ) : Port :=
  if c = 0 then ⟨8, true, 0⟩ else if c = 1 then ⟨0, false, 0⟩ else if c = 2 then ⟨1, true, 0⟩
  else if c = 3 then ⟨5, true, 0⟩ else ⟨6, true, 0⟩

/-- The next leg on the way to the root. -/
def par (w : Bool) (p : Port) : Port :=
  if p.node = 0 then ⟨0, false, 0⟩ else if p = ⟨1, false, 0⟩ then ⟨0, true, 0⟩
  else if p.node = 1 ∨ p = ⟨2, false, 0⟩ then ⟨1, true, 0⟩
  else if p.node = 2 then ⟨2, false, 0⟩
  else if p = ⟨10, false, 0⟩ then ⟨2, true, 0⟩ else if p.node = 10 then ⟨10, false, 0⟩
  else if p = ⟨4, false, 0⟩ then (if w then ⟨10, true, 0⟩ else ⟨2, true, 0⟩)
  else if p.node = 4 then ⟨4, false, 0⟩ else if p = ⟨5, false, 0⟩ then ⟨4, true, 0⟩
  else if p.node = 5 ∨ p = ⟨6, false, 0⟩ then ⟨5, true, 0⟩
  else if p.node = 6 ∨ p = ⟨7, false, 0⟩ then ⟨6, true, 0⟩
  else if p.node = 7 then ⟨8, false, 0⟩ else ⟨8, true, 0⟩

theorem boxC (w : Bool) : OneBox (DC w) cls root (par w) 7 2 3 := by cases w <;> oneBox

variable {d n : ℕ} {σ : ℕ → ℕ} {φ : ℕ → ℕ → ℝ}

/-- The circuit's entry at input `x`, output `y`: the sum over the digits after the QFT. -/
theorem evalC (w : Bool) (hd : 0 < d) (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < d) :
    ((DC w).famExpand n).eval (radE d n φ) σ =
      ∑ z ∈ Word d n, qftProd d n (ext z) (fun t => σ (n + t)) *
        (if w then ∏ j ∈ Finset.range n, ex (φ (j + 1) (ext z j)) else 1) *
        (starRingEnd ℂ) (qftProd d n (ext z) σ) := by
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have hσ' : ∀ i < 2 * n, σ i < (radE d n φ).dimv 0 := fun i hi => by rw [h0 (by omega)]; exact hσ i hi
  rw [(boxC w).box_eval hσ', sum_Dg_succ]
  have hW : Word ((radE d n φ).dimv 0) n = Word d n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Word_zero _ _
    · rw [h0 hn]
  have hF : ∀ f g : ℕ → ℕ, ∏ j ∈ Finset.range n, fou ((radE d n φ).dimv 0) (f j) (g j) =
      ∏ j ∈ Finset.range n, fou d (f j) (g j) := fun f g => Finset.prod_congr rfl fun j hj => by
    rw [h0 (by have := Finset.mem_range.1 hj; omega)]
  have hP : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range (n - 1 - j), ∀ i, ixAt n (DC w).dim i (j + 1 + k - j) 0 =
      j + 1 + k - j → (radE d n φ).dimv (ixAt n (DC w).dim i (j + 1 + k - j) 0) = d ^ (k + 2) :=
    fun j hj k hk i hi => by
      have hj := Finset.mem_range.1 hj
      have hk := Finset.mem_range.1 hk
      rw [hi, dv_at φ (by omega)]
      congr 1; omega
  refine Finset.sum_congr hW fun z hz => ?_
  have hz' : z ∈ Word ((radE d n φ).dimv 0) n := by rw [hW]; exact hz
  rw [sum_Dg_succ]
  have hterm : ∀ a ∈ Word d n, ∀ b ∈ Word d n,
      (DC w).Weight n (radE d n φ) (OneBox.vals cls 2 n σ [z, a, b]) =
      ((∏ j ∈ Finset.range n, fou d (ext a j) (ext z j)) *
        (∏ j ∈ Finset.range n, fou d (ext b j) (ext a j)) *
        ∏ j ∈ Finset.range n, fou d (σ j) (ext b j)) *
      (qftProd d n (ext z) (fun t => σ (n + t)) *
        (if w then ∏ j ∈ Finset.range n, ex (φ (j + 1) (ext z j)) else 1) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2)))) := by
    intro a ha b hb
    have hm : [z, a, b] ∈ Dg ((radE d n φ).dimv 0) n 3 := mem_Dg.2 ⟨rfl, fun t ht => by
      rw [hW]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hz
      · exact ha
      · exact hb⟩
    have c0 : ∀ j, clv 2 n σ [z, a, b] 0 j = σ j := fun j => by simp [clv]
    have c1 : ∀ j, clv 2 n σ [z, a, b] 1 j = σ (n + j) := fun j => by simp [clv]
    have c2 : ∀ j, clv 2 n σ [z, a, b] 2 j = ext z j := fun j => by simp [clv, wd]
    have c3 : ∀ j, clv 2 n σ [z, a, b] 3 j = ext a j := fun j => by simp [clv, wd]
    have c4 : ∀ j, clv 2 n σ [z, a, b] 4 j = ext b j := fun j => by simp [clv, wd]
    rw [(boxC w).weight_box hσ' hm]
    have e' : ∀ f : DPair → ℂ, ((DC w).pairs.map f).prod =
        f ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ *
        f ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ :=
      fun f => by simp [DC]
    rw [e']
    have p1 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), (DC w).pairW n (radE d n φ)
        (OneBox.vals cls 2 n σ [z, a, b])
        ⟨1, 0, ⟨2, true, 1⟩, ⟨0, false, 1⟩, ⟨3, .ZP 0 0 (1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex ((ext z j * σ (n + (j + 1 + k)) : ℕ) / (d : ℝ) ^ (k + 2)) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 3 rfl]
      have v1 : OneBox.vals cls 2 n σ [z, a, b] ⟨0, false, 1⟩ (j + 1 + k) j = σ (n + (j + 1 + k)) := c1 _
      have v2 : ∀ i, OneBox.vals cls 2 n σ [z, a, b] ⟨2, true, 1⟩ j i = ext z j := fun i => c2 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    have p2 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j), (DC w).pairW n (radE d n φ)
        (OneBox.vals cls 2 n σ [z, a, b])
        ⟨2, 0, ⟨4, true, 1⟩, ⟨8, false, 1⟩, ⟨9, .ZP 0 0 (-1), 0, 0, [0], [0]⟩⟩ (j, j + 1 + k) =
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
      refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => ?_
      rw [ZP_val _ (j, j + 1 + k) rfl]
      simp only
      rw [hP j hj k hk 9 rfl]
      have v1 : OneBox.vals cls 2 n σ [z, a, b] ⟨8, false, 1⟩ (j + 1 + k) j = σ (j + 1 + k) := c0 _
      have v2 : ∀ i, OneBox.vals cls 2 n σ [z, a, b] ⟨4, true, 1⟩ j i = ext z j := fun i => c2 _
      rw [v1, v2]
      congr 1
      push_cast; ring
    rw [p1, p2]
    have zz : ∀ v : ℕ, ex (φ 0 v) = 1 := fun v => by rw [hφ]; exact ex_zero
    have nZ : ∀ i outs ins, i ≠ 10 → ∏ j ∈ Finset.range n,
        OneBox.nodeV (DC w) n (radE d n φ) cls (clv 2 n σ [z, a, b]) ⟨i, .Z, 0, 0, outs, ins⟩ j = 1 :=
      fun i outs ins hi => Finset.prod_eq_one fun j _ => by
        have : ixAt n (DC w).ph i j 0 = 0 := by
          cases w
          · rfl
          · simp [ixAt, DC, List.lookup, show (i == 10) = false by simpa using hi]
        simp only [OneBox.nodeV, reduceCtorEq, ite_false, ite_true, this]
        exact zz _
    have nF : ∀ i c e, cls ⟨i, true, 0⟩ = c → cls ⟨i, false, 0⟩ = e → ∏ j ∈ Finset.range n,
        OneBox.nodeV (DC w) n (radE d n φ) cls (clv 2 n σ [z, a, b]) ⟨i, .F, 0, 0, [0], [0]⟩ j =
        ∏ j ∈ Finset.range n, fou d (clv 2 n σ [z, a, b] c j) (clv 2 n σ [z, a, b] e j) :=
      fun i c e hc he => by
        rw [← hF]
        exact Finset.prod_congr rfl fun j _ => by simp only [OneBox.nodeV, ite_true, hc, he]
    have nP : ∀ f : DNode → ℂ, ((DC w).base.nodes.map f).prod =
        f ⟨0, .Z, 0, 0, [0], [0, 0]⟩ * f ⟨1, .F, 0, 0, [0], [0]⟩ * f ⟨2, .Z, 0, 0, [0, 0], [0]⟩ *
        f ⟨4, .Z, 0, 0, [0, 0], [0]⟩ * f ⟨5, .F, 0, 0, [0], [0]⟩ * f ⟨6, .F, 0, 0, [0], [0]⟩ *
        f ⟨7, .F, 0, 0, [0], [0]⟩ * f ⟨8, .Z, 0, 0, [0], [0, 0]⟩ *
        (if w then f ⟨10, .Z, 0, 0, [0], [0]⟩ else 1) := fun f => by
      cases w <;> simp [DC, mul_assoc]
    rw [nP, nZ 0 _ _ (by decide), nZ 2 _ _ (by decide), nZ 4 _ _ (by decide), nZ 8 _ _ (by decide),
      nF 1 2 1 rfl rfl, nF 5 3 2 rfl rfl, nF 6 4 3 rfl rfl, nF 7 0 4 rfl rfl]
    have n10 : (if w then ∏ j ∈ Finset.range n, OneBox.nodeV (DC w) n (radE d n φ) cls
        (clv 2 n σ [z, a, b]) ⟨10, .Z, 0, 0, [0], [0]⟩ j else 1) =
        if w then ∏ j ∈ Finset.range n, ex (φ (j + 1) (ext z j)) else 1 := by
      cases w
      · rfl
      · simp only [ite_true]
        exact Finset.prod_congr rfl fun j _ => congrArg (fun v => ex (φ (j + 1) v)) (c2 j)
    rw [n10]
    simp only [c0, c1, c2, c3, c4, qftProd]
    ring
  have hin : ∀ a ∈ Word d n, ∑ l ∈ Dg ((radE d n φ).dimv 0) n 1,
      (DC w).Weight n (radE d n φ) (OneBox.vals cls 2 n σ (z :: a :: l)) =
      ∑ b ∈ Word d n, (DC w).Weight n (radE d n φ) (OneBox.vals cls 2 n σ [z, a, b]) := fun a _ => by
    rw [sum_Dg_succ, hW]
    exact Finset.sum_congr rfl fun b _ => by rw [sum_Dg_zero]
  rw [hW, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp only [← Finset.sum_mul]
  rw [cube_word hd]
  have hc : (starRingEnd ℂ) (qftProd d n (ext z) σ) =
      (∏ j ∈ Finset.range n, (starRingEnd ℂ) (fou d (ext z j) (σ j))) *
        ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (n - 1 - j),
          ex (-((ext z j * σ (j + 1 + k) : ℕ) / (d : ℝ) ^ (k + 2))) := by
    simp only [qftProd, map_mul, map_prod, conj_ex]
  rw [hc]
  ring

theorem bndC (w : Bool) : ∀ p ∈ (DC w).base.bnd, ∀ j, (DC w).dimC n p j = 0 := by
  intro p hp j
  have hp : p ∈ [(⟨8, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> cases w <;> rfl

/-! ## The shift -/

/-- The phases `s k d ^ j / d ^ n` at index `j + 1` and `- s k / d ^ n` at index `n + 1`. -/
noncomputable def φs (s : ℤ) (d n i k : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ n then s * k * (d : ℝ) ^ (i - 1) / (d : ℝ) ^ n
  else -(s * k / (d : ℝ) ^ n)

/-- The QFT circuit, the digit phases of `s` and the inverse circuit are the shift by `s`. -/
theorem famShift {d : ℕ} (hd : 0 < d) (s : ℤ) (n : ℕ) :
    DEqual (radE d n (φs s d n)) 1 ((DC true).famExpand n) 1
      ((FamReg.DR false false true).famExpand n) := by
  refine dequal_flat (boxC true).flat (FamReg.flatR _ _ _) rfl (bndC true) (FamReg.bnd0 _ _ _)
    fun σ hσ => ?_
  have hσ : ∀ i < 2 * n, σ i < (radE d n (φs s d n)).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) (φs s d n) (show 0 < n by omega)]; exact hσ i hi
  have hφ : ∀ k, φs s d n 0 k = 0 := fun k => by simp [φs]
  rw [evalC true hd hφ hσ', FamReg.evalReg false false true hφ (fun t ht => hσ' t (by omega))
    (fun t ht => hσ' (n + t) (by omega))]
  have hD : 0 < d ^ n := by positivity
  have h1 : (φs s d n (n + 1)) = fun k : ℕ => -((s : ℝ) * k / ((d ^ n : ℕ) : ℝ)) := by
    funext k; simp [φs]
  show _ = tX (d ^ n) (φs s d n (n + 1)) [digVal d σ n] [digVal d (fun t => σ (n + t)) n]
  rw [h1, ← turn_flip hD s, ← sum_word_low]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [qftProd_eq hd, qftProd_eq hd, ← lowVal_lo, ← digVal_hi, ← digVal_hi]
  congr 2
  simp only [ite_true]
  rw [← ex_sum]
  congr 1
  rw [lowVal_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  simp only [φs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    if_pos (show j + 1 ≤ n by omega), Nat.add_sub_cancel]
  ring

/-! ## The identity -/

/-- `n` wires. -/
def DW : FamDiagram :=
  { base :=
      { nodes := [⟨0, .Z, 0, 0, [0], [0]⟩], wires := [], outs := [⟨0, true, 0⟩],
        ins := [⟨0, false, 0⟩], boxes := [⟨0, 0, none, [0], []⟩] },
    links := [], pairs := [], ph := [], dim := [], legs := [] }

theorem flatW : FlatF DW := by flatF

theorem evalW (hφ : ∀ k, φ 0 k = 0) (hσ : ∀ i < 2 * n, σ i < d) :
    (DW.famExpand n).eval (radE d n φ) σ = if ∀ j < n, σ j = σ (n + j) then 1 else 0 := by
  have c1 : ∀ p j, DW.cnt n j p = 1 := fun p j => fcnt_one (by simp [DW]) j
  have i0 : DW.cn n 0 = n := cn_in (by decide)
  have h0 : 0 < n → (radE d n φ).dimv 0 = d := dv_zero φ
  have b0 : ∀ u, DW.Cons n (radE d n φ) σ u → ∀ j < n, u ⟨0, true, 0⟩ j 0 = σ j := fun u hc j hj => by
    have := hc.bnd 0 (by decide) j hj
    simpa [DW, bnd] using this
  have b1 : ∀ u, DW.Cons n (radE d n φ) σ u → ∀ j < n, u ⟨0, false, 0⟩ j 0 = σ (n + j) :=
    fun u hc j hj => by
      have := hc.bnd 1 (by decide) j hj
      simpa [DW, bnd] using this
  have key : ∀ u, DW.Cons n (radE d n φ) σ u → DW.Weight n (radE d n φ) u ≠ 0 →
      ∀ j < n, σ j = σ (n + j) := fun u hc hw j hj => by
    obtain ⟨k, -, k1, k2⟩ := Z_const (x := ⟨0, .Z, 0, 0, [0], [0]⟩) rfl
      (Weight_ne hw _ (by simp [DW]) j (by rw [i0]; exact hj))
    rw [← b0 u hc j hj, ← b1 u hc j hj, k1 0 (by simp) 0 (by rw [c1]; omega),
      k2 0 (by simp) 0 (by rw [c1]; omega)]
  have hcons : ∀ h : ∀ j < n, σ j = σ (n + j), DW.Cons n (radE d n φ) σ fun _ j _ => σ j := fun h =>
    ⟨fun i hi t ht => by
      have hi : i < 2 := hi
      interval_cases i
      · simp
      · simpa using h t ht, fun w hw => by simp [DW] at hw, fun _ l hl => by simp [DW] at hl,
      fun _ l hl => by simp [DW] at hl, fun p hp => by simp [DW] at hp⟩
  rw [fam_eval flatW n _ σ (if ∀ j < n, σ j = σ (n + j) then {()} else ∅) (fun _ _ j _ => σ j)]
  · split_ifs with h
    · rw [Finset.sum_singleton]
      unfold Weight
      have e : ∀ f : DNode → ℂ, (DW.base.nodes.map f).prod = f ⟨0, .Z, 0, 0, [0], [0]⟩ :=
        fun f => by simp [DW]
      have e' : ∀ f : DPair → ℂ, (DW.pairs.map f).prod = 1 := fun f => by simp [DW]
      rw [e, e', mul_one, i0, prod_range_list]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [Z_val (k := σ j) rfl (by
        show σ j < (radE d n φ).dimv 0
        rw [h0 (by omega)]; exact hσ j (by omega)) true 0 (by simp) (by rw [c1]; omega)
        (fun a _ i _ => rfl) (fun a _ i _ => rfl)]
      exact (congrArg ex (hφ _)).trans ex_zero
    · simp
  · intro a ha
    split_ifs at ha with h
    · exact hcons h
    · simp at ha
  · intro u hc hw
    have h := key u hc hw
    refine ⟨(), by rw [if_pos h]; simp, ?_⟩
    rintro p j i ⟨hp, hj, hi⟩
    rw [c1] at hi
    obtain rfl : i = 0 := by omega
    have hp : p ∈ [(⟨0, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact b0 u hc j (by simpa [i0] using hj)
    · have hj : j < n := by simpa [i0] using hj
      rw [b1 u hc j hj, h j hj]
  · exact fun _ _ _ _ _ => rfl

/-- The rows of the QFT circuit's matrix are orthonormal: the sum over its output digits. -/
theorem wires_sum {d n : ℕ} (hd : 0 < d) {x y : ℕ → ℕ} (hx : ∀ t < n, x t < d) (hy : ∀ t < n, y t < d) :
    ∑ z ∈ Word d n, qftProd d n (ext z) x * (starRingEnd ℂ) (qftProd d n (ext z) y) =
      if ∀ j < n, y j = x j then 1 else 0 := by
  have hD : 0 < d ^ n := by positivity
  have e : ∀ z ∈ Word d n, qftProd d n (ext z) x * (starRingEnd ℂ) (qftProd d n (ext z) y) =
      (fun k => (starRingEnd ℂ) (fou (d ^ n) (digVal d y n) k) *
        om (d ^ n) ^ (k * 0) * fou (d ^ n) k (digVal d x n)) (lowVal d (ext z) n) :=
    fun z _ => by
      rw [qftProd_eq hd, qftProd_eq hd, ← lowVal_lo, ← digVal_hi, ← digVal_hi]
      simp only [mul_one, mul_zero, pow_zero]
      rw [fou_symm _ (digVal d y n)]
      ring
  rw [Finset.sum_congr rfl e, sum_word_low d n fun k => (starRingEnd ℂ) (fou (d ^ n) (digVal d y n) k) *
    om (d ^ n) ^ (k * 0) * fou (d ^ n) k (digVal d x n), fourier_shift _ _ _ _ hD, zero_add,
    Nat.mod_eq_of_lt (digVal_lt' hx), Nat.mod_eq_of_lt (digVal_lt' hy)]
  refine if_congr ⟨fun h j hj => (digVal_inj hx hy h j hj).symm, fun h => ?_⟩ rfl rfl
  have : ∀ m ≤ n, digVal d x m = digVal d y m := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; rw [digVal, digVal, ih (by omega), h m (by omega)]
  exact this n le_rfl

/-- The QFT circuit followed by its inverse is `n` wires. -/
theorem famInverse {d : ℕ} (hd : 0 < d) (n : ℕ) :
    DEqual (radE d n FamQft.φ0) 1 ((DC false).famExpand n) 1 (DW.famExpand n) := by
  refine dequal_flat (boxC false).flat flatW rfl (bndC false) (fun p hp j => ?_) fun σ hσ => ?_
  · have hp : p ∈ [(⟨0, true, 0⟩ : Port), ⟨0, false, 0⟩] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hσ : ∀ i < 2 * n, σ i < (radE d n FamQft.φ0).dimv 0 := hσ
  have hσ' : ∀ i < 2 * n, σ i < d := fun i hi => by
    rw [← dv_zero (d := d) FamQft.φ0 (show 0 < n by omega)]; exact hσ i hi
  rw [evalC false hd (fun _ => rfl) hσ', evalW (fun _ => rfl) hσ']
  simp only [Bool.false_eq_true, ite_false, mul_one]
  exact wires_sum hd (fun t ht => hσ' (n + t) (by omega)) fun t ht => hσ' t (by omega)

end FamQftInv

end ArchytasZX
