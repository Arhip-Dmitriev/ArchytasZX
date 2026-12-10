/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.CuccChain
import ArchytasZX.AdderFamDraper

/-!
# The two-register adder spec at `n` bits, in closed form

`spec n`: `|0⟩` on label `0`; the binder chains of `a` and `b` (bits MSB first), a Z copy of
`a` and an X sum `a + b mod 2 ^ n` on dimension `2 ^ n`, and the splitter chains onto the output
bits. Bit `j` of register `r` (`0` a out, `1` b out, `2` a in, `3` b in) is label `reg n r j`.

`eval_spec`: `eval E (spec n) σ = √2 · (√(2 ^ n))⁻¹ · [σ 0 = 0 ∧ a out = a in ∧
b out = (a + b) mod 2 ^ n]` at bit values, for `2 ≤ n` and `specOK n`.
-/

namespace ArchytasZX.CuccSpec

open ArchytasZX Finset

/-- A chain of binders: link `t` binds `p (t - 1)` and bit `x t` into `p t`. -/
def bChain (p x : ℕ → ℕ) : ℕ → List Node
  | 0 => []
  | m + 1 => bChain p x m ++ [⟨.B, [p (m + 1)], [p m, x (m + 1)], m + 1, 1⟩]

/-- A chain of splitters, top link first: link `t` splits `p t` into `p (t - 1)` and bit `x t`. -/
def sChain (p x : ℕ → ℕ) : ℕ → List Node
  | 0 => []
  | m + 1 => ⟨.S, [p m, x (m + 1)], [p (m + 1)], m + 1, 1⟩ :: sChain p x m

/-- First summed label. -/
def base : ℕ := 131072

/-- Bit `j` of register `r`. -/
def reg (n r j : ℕ) : ℕ := 1 + n * r + j

def pA (n t : ℕ) : ℕ := if t = 0 then reg n 2 0 else base + t - 1
def pB (n t : ℕ) : ℕ := if t = 0 then reg n 3 0 else base + (n - 1) + t - 1
def za (n : ℕ) : ℕ := base + 2 * (n - 1)
def zc (n : ℕ) : ℕ := za n + 1
def sO (n : ℕ) : ℕ := za n + 2
def qa (n t : ℕ) : ℕ :=
  if t = 0 then reg n 0 0 else if t = n - 1 then za n else base + 2 * (n - 1) + 3 + (n - 2 - t)
def qb (n t : ℕ) : ℕ :=
  if t = 0 then reg n 1 0 else if t = n - 1 then sO n
  else base + 2 * (n - 1) + 3 + (n - 2) + (n - 2 - t)

/-- The spec at `n` bits. -/
def spec (n : ℕ) : Net :=
  ⟨[⟨.X, [0], [], 1, 0⟩] ++ bChain (pA n) (reg n 2) (n - 1) ++ bChain (pB n) (reg n 3) (n - 1) ++
    [⟨.Z, [za n, zc n], [pA n (n - 1)], n, 0⟩, ⟨.X, [sO n], [pB n (n - 1), zc n], n, 0⟩] ++
    sChain (qa n) (reg n 0) (n - 1) ++ sChain (qb n) (reg n 1) (n - 1),
    List.range' base (4 * n - 3), List.range (4 * n + 1)⟩

/-- The value of the first `m` bits of register `r`. -/
def dv (σ : ℕ → ℕ) (n r m : ℕ) : ℕ := digVal 2 (fun j => σ (reg n r j)) m

/-- The summed labels with the register and digit count of their value. -/
def pins (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n - 1)).map (fun u => (pA n (u + 1), 2, u + 2)) ++
  (List.range (n - 1)).map (fun u => (pB n (u + 1), 3, u + 2)) ++
  [(za n, 0, n), (zc n, 2, n), (sO n, 1, n)] ++
  (List.range (n - 2)).map (fun u => (qa n (u + 1), 0, u + 2)) ++
  (List.range (n - 2)).map (fun u => (qb n (u + 1), 1, u + 2))

/-- The finite side conditions at `n`. -/
def specOK (n : ℕ) : Bool :=
  decide (2 ≤ n) && ((pins n).map Prod.fst).isPerm (List.range' base (4 * n - 3)) &&
    (List.range 4).all (fun r => (List.range n).all fun j =>
      decide (reg n r j ∉ List.range' base (4 * n - 3))) &&
    decide (0 ∉ List.range' base (4 * n - 3)) && decide (4 * n + 1 ≤ base)

theorem digVal_lt' {x : ℕ → ℕ} : ∀ n, (∀ j < n, x j < 2) → digVal 2 x n < 2 ^ n
  | 0, _ => by simp [digVal]
  | n + 1, hx => by
    have := digVal_lt' n (fun j hj => hx j (by omega))
    have := hx n (by omega)
    rw [digVal, pow_succ]
    omega

theorem link_val (E : Env) (τ : ℕ → ℕ) (o a b m : ℕ) :
    val E τ ⟨.B, [o], [a, b], m, 1⟩ = tB (E.dimv m) (E.dimv 1) (τ o) (τ a) (τ b) := rfl

theorem slink_val (E : Env) (τ : ℕ → ℕ) (o a b m : ℕ) :
    val E τ ⟨.S, [a, b], [o], m, 1⟩ = tB (E.dimv m) (E.dimv 1) (τ o) (τ a) (τ b) := rfl

/-- The links' product. -/
noncomputable def links (p x : ℕ → ℕ) (τ : ℕ → ℕ) (m : ℕ) : ℂ :=
  ∏ u ∈ range m, tB (2 ^ (u + 1)) 2 (τ (p (u + 1))) (τ (p u)) (τ (x (u + 1)))

theorem bChain_val (E : Env) (n : ℕ) (hd : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k)
    (p x τ : ℕ → ℕ) : ∀ m, m ≤ n → prodVal E (bChain p x m) τ = links p x τ m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [bChain, prodVal_append, bChain_val E n hd p x τ m (by omega)]
    simp only [links, Finset.prod_range_succ, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      link_val, hd (m + 1) (by omega) hm, hd 1 le_rfl (by omega), pow_one]

theorem sChain_val (E : Env) (n : ℕ) (hd : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k)
    (p x τ : ℕ → ℕ) : ∀ m, m ≤ n → prodVal E (sChain p x m) τ = links p x τ m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [sChain, show (⟨.S, [p m, x (m + 1)], [p (m + 1)], m + 1, 1⟩ :: sChain p x m) =
      [⟨.S, [p m, x (m + 1)], [p (m + 1)], m + 1, 1⟩] ++ sChain p x m from rfl, prodVal_append,
      sChain_val E n hd p x τ m (by omega)]
    simp only [links, Finset.prod_range_succ, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      slink_val, hd (m + 1) (by omega) hm, hd 1 le_rfl (by omega), pow_one]
    ring

/-- Nonzero links pin every chain value to the bits' value. -/
theorem links_support (p x τ : ℕ → ℕ) (h0 : τ (p 0) = τ (x 0)) :
    ∀ m, links p x τ m ≠ 0 → ∀ t ≤ m, τ (p t) = digVal 2 (fun j => τ (x j)) (t + 1)
  | 0, _, t, ht => by
    obtain rfl : t = 0 := by omega
    simp [h0, digVal]
  | m + 1, h, t, ht => by
    rw [links, Finset.prod_range_succ] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := Fca.tB_eq (right_ne_zero_of_mul h)
    have ih := links_support p x τ h0 m h1
    rcases Nat.lt_or_ge t (m + 1) with ht' | ht'
    · exact ih t (by omega)
    · obtain rfl : t = m + 1 := by omega
      rw [h2, ih m le_rfl]
      simp only [digVal]
      ring

/-- Links at the bits' values are `1`. -/
theorem links_one (p x τ : ℕ → ℕ) (m : ℕ) (hx : ∀ j ≤ m, τ (x j) < 2)
    (hp : ∀ t ≤ m, τ (p t) = digVal 2 (fun j => τ (x j)) (t + 1)) : links p x τ m = 1 := by
  unfold links
  refine Finset.prod_eq_one fun u hu => ?_
  rw [Finset.mem_range] at hu
  have key : τ (p (u + 1)) = τ (p u) * 2 + τ (x (u + 1)) := by
    rw [hp (u + 1) (by omega), hp u (by omega)]; simp only [digVal]; ring
  unfold tB
  rw [if_pos ⟨by rw [hp u (by omega)]; exact digVal_lt' (u + 1) fun j hj => hx j (by omega),
    hx (u + 1) (by omega), key⟩]

theorem tZ_ne {d : ℕ} {φ : ℕ → ℝ} {vs : List ℕ} (h : tZ d φ vs ≠ 0) :
    ∃ k, ∀ v ∈ vs, v = k := by
  unfold tZ at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hv : ∀ v ∈ vs, v = k
  · exact ⟨k, hv⟩
  · exact absurd (if_neg hv) hk

theorem tZ_three (D a b c : ℕ) (φ : ℕ → ℝ) (hφ : ∀ k, φ k = 0) (hc : c < D) :
    tZ D φ [a, b, c] = if a = c ∧ b = c then 1 else 0 := by
  unfold tZ
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hφ, ex_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single c (fun k _ hk => if_neg fun h' => hk h'.2.2.symm)
      (fun h' => absurd (Finset.mem_range.2 hc) h')]
    simp [h.1, h.2]
  · exact Finset.sum_eq_zero fun k _ => if_neg fun h' => h ⟨h'.1.trans h'.2.2.symm,
      h'.2.1.trans h'.2.2.symm⟩

theorem lookup_of_mem {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) {a b : ℕ}
    (h : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [List.lookup]
    · have hne : p.1 ≠ a := fun (e : p.1 = a) => hnd.1 ⟨(a, b), h, e.symm⟩
      have hb : (a == p.1) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.lookup, hb]
      exact ih hnd.2 h

theorem lookup_none {l : List (ℕ × ℕ)} {a : ℕ} (h : a ∉ l.map Prod.fst) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (a == p.1) = false := beq_false_of_ne h.1
    simp only [List.lookup, hb]
    exact ih h.2

/-- The pinned values of the summed labels. -/
def pv (σ : ℕ → ℕ) (n : ℕ) : List (ℕ × ℕ) := (pins n).map fun e => (e.1, dv σ n e.2.1 e.2.2)

/-- `σ` with every summed label at its pinned value. -/
def tau0 (σ : ℕ → ℕ) (n x : ℕ) : ℕ := ((pv σ n).lookup x).getD (σ x)

/-- Extra finite side conditions: every pin's digit count at most `n`, its register below `4`. -/
def pinsOK (n : ℕ) : Bool := (pins n).all fun e => decide (e.2.2 ≤ n ∧ e.2.1 < 4)

theorem dv_congr {σ τ : ℕ → ℕ} {n r m : ℕ} (h : ∀ j < m, τ (reg n r j) = σ (reg n r j)) :
    dv τ n r m = dv σ n r m := CuccChain.digVal_congr 2 m h

theorem mem_pins_pA {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n - 1) : (pA n t, 2, t + 1) ∈ pins n := by
  unfold pins
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t - 1, by omega, by
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]⟩)))

theorem mem_pins_pB {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n - 1) : (pB n t, 3, t + 1) ∈ pins n := by
  unfold pins
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t - 1, by omega, by
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]⟩)))

theorem mem_pins_qa {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n - 2) : (qa n t, 0, t + 1) ∈ pins n := by
  unfold pins
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons]
  exact Or.inl (Or.inr ⟨t - 1, by omega, by
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]⟩)

theorem mem_pins_qb {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n - 2) : (qb n t, 1, t + 1) ∈ pins n := by
  unfold pins
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons]
  exact Or.inr ⟨t - 1, by omega, by
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]⟩

theorem mem_pins_z {n : ℕ} : (za n, 0, n) ∈ pins n ∧ (zc n, 2, n) ∈ pins n ∧
    (sO n, 1, n) ∈ pins n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pins]

/-- Every chain label at a state agreeing with the pins: `p t` the value of the first `t + 1`
bits of its register. -/
theorem chains_of_pins (n : ℕ) (hn : 2 ≤ n) (τ : ℕ → ℕ)
    (hpin : ∀ e ∈ pins n, τ e.1 = dv τ n e.2.1 e.2.2) :
    (∀ t ≤ n - 1, τ (pA n t) = dv τ n 2 (t + 1)) ∧ (∀ t ≤ n - 1, τ (pB n t) = dv τ n 3 (t + 1)) ∧
    (∀ t ≤ n - 1, τ (qa n t) = dv τ n 0 (t + 1)) ∧ (∀ t ≤ n - 1, τ (qb n t) = dv τ n 1 (t + 1)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [pA, dv, digVal]
    · exact hpin _ (mem_pins_pA h ht)
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [pB, dv, digVal]
    · exact hpin _ (mem_pins_pB h ht)
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [qa, dv, digVal]
    · rcases Nat.lt_or_ge t (n - 1) with h' | h'
      · exact hpin _ (mem_pins_qa h (by omega))
      · obtain rfl : t = n - 1 := by omega
        rw [show qa n (n - 1) = za n by simp [qa]; omega, show n - 1 + 1 = n by omega]
        exact hpin _ mem_pins_z.1
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [qb, dv, digVal]
    · rcases Nat.lt_or_ge t (n - 1) with h' | h'
      · exact hpin _ (mem_pins_qb h (by omega))
      · obtain rfl : t = n - 1 := by omega
        rw [show qb n (n - 1) = sO n by simp [qb]; omega, show n - 1 + 1 = n by omega]
        exact hpin _ mem_pins_z.2.2

theorem spec_nodes (n : ℕ) (E : Env) (hd : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k)
    (hn : 2 ≤ n) (τ : ℕ → ℕ) :
    prodVal E (spec n).nodes τ = tX (E.dimv 1) (E.phase 0) [τ 0] [] *
      links (pA n) (reg n 2) τ (n - 1) * links (pB n) (reg n 3) τ (n - 1) *
      (tZ (E.dimv n) (E.phase 0) [τ (za n), τ (zc n), τ (pA n (n - 1))] *
        tX (E.dimv n) (E.phase 0) [τ (sO n)] [τ (pB n (n - 1)), τ (zc n)]) *
      links (qa n) (reg n 0) τ (n - 1) * links (qb n) (reg n 1) τ (n - 1) := by
  simp only [spec, prodVal_append, bChain_val E n hd _ _ τ (n - 1) (by omega),
    sChain_val E n hd _ _ τ (n - 1) (by omega)]
  simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

set_option maxHeartbeats 2000000 in
/-- The spec in closed form. -/
theorem eval_spec (E : Env) (n : ℕ) (hok : specOK n = true) (hpk : pinsOK n = true)
    (hd : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k) (hp : ∀ k, E.phase 0 k = 0)
    (hl : ∀ e ∈ pins n, labDim E e.1 = 2 ^ e.2.2) (σ : ℕ → ℕ) (h0 : σ 0 < 2)
    (hb : ∀ r < 4, ∀ j < n, σ (reg n r j) < 2) :
    eval E (spec n) σ = rt 2 * (rt (2 ^ n))⁻¹ *
      (if σ 0 = 0 ∧ dv σ n 0 n = dv σ n 2 n ∧ dv σ n 1 n = (dv σ n 2 n + dv σ n 3 n) % 2 ^ n
        then 1 else 0) := by
  simp only [specOK, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨hn, hperm⟩, hreg⟩, hz⟩, -⟩ := hok
  have hpk' := List.all_eq_true.1 hpk
  simp only [decide_eq_true_eq] at hpk'
  set ws := List.range' base (4 * n - 3) with hws
  have hnd : ws.Nodup := List.nodup_range' ..
  have hkeys : ((pv σ n).map Prod.fst).Perm ws := by
    simpa [pv, List.map_map, Function.comp_def] using hperm
  have hknd : ((pv σ n).map Prod.fst).Nodup := hkeys.nodup_iff.2 hnd
  have F1 : ∀ x ∉ ws, tau0 σ n x = σ x := fun x hx => by
    rw [tau0, lookup_none (fun h => hx (hkeys.mem_iff.1 h))]; rfl
  have F2 : ∀ e ∈ pins n, tau0 σ n e.1 = dv σ n e.2.1 e.2.2 := fun e he => by
    rw [tau0, lookup_of_mem hknd (List.mem_map.2 ⟨e, he, rfl⟩)]; rfl
  have hmem : ∀ l ∈ ws, ∃ e ∈ pins n, e.1 = l := fun l hl => by
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.1 (hkeys.mem_iff.2 hl)
    obtain ⟨e, he, he'⟩ := List.mem_map.1 hm
    exact ⟨e, he, by simp only [Prod.mk.injEq] at he'; exact he'.1⟩
  have hregw : ∀ r < 4, ∀ j < n, reg n r j ∉ ws := fun r hr j hj => hreg r hr j hj
  have dvT : ∀ τ : ℕ → ℕ, (∀ x ∉ ws, τ x = σ x) → ∀ r < 4, ∀ m ≤ n, dv τ n r m = dv σ n r m :=
    fun τ hτ r hr m hm => dv_congr fun j hj => hτ _ (hregw r hr j (by omega))
  have hφ : ∀ k, (E.phase 0) k = 0 := hp
  unfold eval
  rw [show (spec n).int = ws from rfl, Fca.sumOver_single _ _ hnd _ σ (tau0 σ n) F1 ?hr ?hs]
  case hr =>
    intro l hlw
    obtain ⟨e, he, rfl⟩ := hmem l hlw
    rw [F2 e he, hl e he]
    exact digVal_lt' _ fun j hj => hb _ (hpk' e he).2 j (by have := (hpk' e he).1; omega)
  case hs =>
    intro τ hτ _ hne l hl
    obtain ⟨e, he, rfl⟩ := hmem l hl
    rw [F2 e he, ← dvT τ hτ e.2.1 (hpk' e he).2 e.2.2 (hpk' e he).1]
    rw [spec_nodes n E hd hn] at hne
    simp only [ne_eq, mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨⟨⟨-, hA0⟩, hB0⟩, hZ0, -⟩, hQa0⟩, hQb0⟩ := hne
    have hA := links_support (pA n) (reg n 2) τ (by rw [show pA n 0 = reg n 2 0 from if_pos rfl])
      (n - 1) hA0
    have hB := links_support (pB n) (reg n 3) τ (by rw [show pB n 0 = reg n 3 0 from if_pos rfl])
      (n - 1) hB0
    have hZ := tZ_ne hZ0
    have hQa := links_support (qa n) (reg n 0) τ (by rw [show qa n 0 = reg n 0 0 from if_pos rfl])
      (n - 1) hQa0
    have hQb := links_support (qb n) (reg n 1) τ (by rw [show qb n 0 = reg n 1 0 from if_pos rfl])
      (n - 1) hQb0
    obtain ⟨k, hk⟩ := hZ
    have hzc : τ (zc n) = τ (pA n (n - 1)) := by
      rw [hk (τ (zc n)) (by simp), hk (τ (pA n (n - 1))) (by simp)]
    unfold pins at he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ((((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | (rfl | rfl | rfl)) | ⟨u, hu, rfl⟩) |
      ⟨u, hu, rfl⟩)
    · exact hA (u + 1) (by omega)
    · exact hB (u + 1) (by omega)
    · have := hQa (n - 1) le_rfl
      have hq : qa n (n - 1) = za n := by unfold qa; rw [if_neg (by omega), if_pos rfl]
      rwa [hq, show n - 1 + 1 = n by omega] at this
    · rw [hzc, hA (n - 1) le_rfl, show n - 1 + 1 = n by omega]; rfl
    · have := hQb (n - 1) le_rfl
      have hq : qb n (n - 1) = sO n := by unfold qb; rw [if_neg (by omega), if_pos rfl]
      rwa [hq, show n - 1 + 1 = n by omega] at this
    · exact hQa (u + 1) (by omega)
    · exact hQb (u + 1) (by omega)
  have hpin0 : ∀ e ∈ pins n, tau0 σ n e.1 = dv (tau0 σ n) n e.2.1 e.2.2 := fun e he => by
    rw [F2 e he, dvT _ F1 e.2.1 (hpk' e he).2 e.2.2 (hpk' e he).1]
  obtain ⟨cA, cB, cQa, cQb⟩ := chains_of_pins n hn (tau0 σ n) hpin0
  have hbits : ∀ r < 4, ∀ j < n, tau0 σ n (reg n r j) < 2 := fun r hr j hj => by
    rw [F1 _ (hregw r hr j hj)]; exact hb r hr j hj
  have lone : ∀ (p : ℕ → ℕ) (r : ℕ), r < 4 → (∀ t ≤ n - 1, tau0 σ n (p t) = dv (tau0 σ n) n r (t + 1)) →
      links p (reg n r) (tau0 σ n) (n - 1) = 1 := fun p r hr hc =>
    links_one _ _ _ _ (fun j hj => hbits r hr j (by omega)) hc
  rw [spec_nodes n E hd hn, lone _ 2 (by norm_num) cA, lone _ 3 (by norm_num) cB,
    lone _ 0 (by norm_num) cQa, lone _ 1 (by norm_num) cQb]
  have e0 : tau0 σ n 0 = σ 0 := F1 0 hz
  have ezA : tau0 σ n (za n) = dv σ n 0 n := F2 _ mem_pins_z.1
  have ezC : tau0 σ n (zc n) = dv σ n 2 n := F2 _ mem_pins_z.2.1
  have esO : tau0 σ n (sO n) = dv σ n 1 n := F2 _ mem_pins_z.2.2
  have epA : tau0 σ n (pA n (n - 1)) = dv σ n 2 n := by
    rw [cA (n - 1) le_rfl, show n - 1 + 1 = n by omega, dvT _ F1 2 (by norm_num) n le_rfl]
  have epB : tau0 σ n (pB n (n - 1)) = dv σ n 3 n := by
    rw [cB (n - 1) le_rfl, show n - 1 + 1 = n by omega, dvT _ F1 3 (by norm_num) n le_rfl]
  have lt2 : ∀ r < 4, dv σ n r n < 2 ^ n := fun r hr =>
    digVal_lt' n fun j hj => hb r hr j hj
  rw [e0, ezA, ezC, esO, epA, epB, hd 1 le_rfl (by omega), hd n (by omega) le_rfl,
    tZ_three _ _ _ _ _ hφ (lt2 2 (by norm_num)),
    Draper.tX_add _ (by positivity) _ hφ, pow_one, tX_flat 2 (by norm_num) _ (fun k _ => by rw [hφ, ex_zero]),
    Nat.mod_eq_of_lt (lt2 1 (by norm_num))]
  have hr2 : (rt 2)⁻¹ * 2 = rt 2 := by
    rw [show (2 : ℂ) = rt 2 * rt 2 by rw [rt_sq]; norm_num, ← mul_assoc,
      inv_mul_cancel₀ (rt_ne 2 (by norm_num)), one_mul]
  by_cases h1 : σ 0 = 0 <;> by_cases h2 : dv σ n 0 n = dv σ n 2 n <;>
    by_cases h3 : dv σ n 1 n = (dv σ n 2 n + dv σ n 3 n) % 2 ^ n <;>
    simp only [h1, h2, h3, add_comm (dv σ n 3 n), and_true, and_false, false_and,
      ↓reduceIte, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      Nat.zero_mod, pow_one, zero_add, add_zero] <;>
    first
    | (have : σ 0 % 2 = 0 ↔ σ 0 = 0 := by omega
       simp only [this, h1, ↓reduceIte]; rw [← hr2]; ring)
    | (have : ¬ σ 0 % 2 = 0 := by omega
       simp only [this, ↓reduceIte]; ring)
    | simp
    | ring
  all_goals exact hr2

end ArchytasZX.CuccSpec
