/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymCanon

/-!
# Networks as symbolic sums

`trNode` writes a generator's entry as an expression over its leg labels and one bound
variable, `trNet` a network's entry as an expression over its boundary labels. `equal_sym`
proves `Equal` from the normal form of the difference of the two scaled networks being empty,
for every value of the dimension symbols and coefficient atoms. A spider whose rule marks a
compact table (`cpData`) is one term (`spiderC`, `spiderC_den`).
-/

namespace ArchytasZX.Sym

open Complex Finset

/-- The first node-bound variable; labels lie below it. -/
def OFF : ℕ := 1000000

/-- The sum of the variables `ls`. -/
def sumL (ls : List ℕ) : IPoly := ls.foldr (fun l acc => ipAdd acc (ipV l)) []

/-- Every leg equal to `s`. -/
def zLegs (D : DMon) (s : ℕ) (ls : List ℕ) : List Fac := ls.map fun l => (D, ipSub (ipV l) (ipV s))

/-- The phase corrections of a spider: per stored phase `(j, A)`, `(A - 1) [s = j]`. -/
def phTerms (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon)) (ds ps : List Fac) : List STm :=
  pt.flatMap fun p =>
    [⟨CMon.mul k p.2, [(s, D)], (D, ipSub (ipV s) (ipC p.1)) :: ds, ps⟩,
     ⟨CMon.mul k (CMon.ofQ (-1)), [(s, D)], (D, ipSub (ipV s) (ipC p.1)) :: ds, ps⟩]

/-- `k Σ_s ex(φ s) Π ds Π ps`. -/
def spider (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon)) (ds ps : List Fac) : List STm :=
  ⟨k, [(s, D)], ds, ps⟩ :: phTerms k D s pt ds ps

/-- The value of a phase vector entry from its stored phases. -/
noncomputable def phF (ρ : Val) (pt : List (ℕ × CMon)) (j : ℕ) : ℂ :=
  1 + (pt.map fun p => if j = p.1 then p.2.den ρ - 1 else 0).sum

/-- `Σ_i c_i x^i` by Horner's rule. -/
def rEv (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + x * rEv x cs

/-- `Σ_i c_i s^i` as an index polynomial. -/
def rPoly (s : ℕ) : List ℤ → IPoly
  | [] => []
  | c :: cs => ipAdd (ipC c) (ipMul (ipV s) (rPoly s cs))

theorem ipDen_rPoly (ν : ℕ → ℤ) (s : ℕ) (cs : List ℤ) : ipDen ν (rPoly s cs) = rEv (ν s) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [rPoly, rEv, ipDen_add, ipDen_C, ipDen_mul, ipDen_V, ih]

/-- A phase rule's value `ω_D^(Σ_i c_i j^i)` at index `j`. -/
noncomputable def rV (ρ : Val) (r : DMon × List ℤ) (j : ℕ) : ℂ :=
  om (r.1.den ρ.dv) ^ rEv (j : ℤ) r.2

/-- A phase rule as root-of-unity factors at the bound variable `s`. -/
def rF (s : ℕ) (r : DMon × List ℤ) : List Fac := if r.2 = [] then [] else [(r.1, rPoly s r.2)]

theorem rF_body (dv : ℕ → ℕ) (ρ : Val) (hdv : ρ.dv = dv) (s : ℕ) (r : DMon × List ℤ)
    (ν : ℕ → ℤ) (j : ℕ) :
    ((rF s r).map (phV dv (Function.update ν s j))).prod = rV ρ r j := by
  unfold rF rV
  split_ifs with h
  · simp [h, rEv]
  · simp [phV, ipDen_rPoly, hdv]

theorem dvd_iff_eq_lt (d v k : ℕ) (hv : v < d) (hk : k < d) :
    ((d : ℕ) : ℤ) ∣ (v : ℤ) - k ↔ v = k := by
  constructor
  · intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simp; omega)
    omega
  · intro h; subst h; simp

theorem exDen_cons (ρ : Val) (ν : ℕ → ℤ) (t : STm) (e : List STm) :
    exDen ρ ν (t :: e) = t.den ρ ν + exDen ρ ν e := by simp [exDen]

theorem exDen_append (ρ : Val) (ν : ℕ → ℤ) (a b : List STm) :
    exDen ρ ν (a ++ b) = exDen ρ ν a + exDen ρ ν b := by simp [exDen]

theorem exDen_nil (ρ : Val) (ν : ℕ → ℤ) : exDen ρ ν [] = 0 := rfl

theorem den_one (ρ : Val) (ν : ℕ → ℤ) (c : CMon) (s : ℕ) (D : DMon) (ds ps : List Fac) :
    STm.den ρ ν ⟨c, [(s, D)], ds, ps⟩ =
      c.den ρ * ∑ j ∈ range (D.den ρ.dv), bodyOf ρ.dv ds ps (Function.update ν s j) := by
  unfold STm.den; simp only [sumsV]; rfl

theorem den_zero (ρ : Val) (ν : ℕ → ℤ) (c : CMon) (ds ps : List Fac) :
    STm.den ρ ν ⟨c, [], ds, ps⟩ = c.den ρ * bodyOf ρ.dv ds ps ν := rfl

theorem phTerms_den (ρ : Val) (hρ : ρ.OK) (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon))
    (ds ps : List Fac) (ν : ℕ → ℤ) (hsupp : ∀ p ∈ pt, p.1 < D.den ρ.dv) :
    exDen ρ ν (phTerms k D s pt ds ps) = k.den ρ *
      (pt.map fun p => (p.2.den ρ - 1) * bodyOf ρ.dv ds ps (Function.update ν s p.1)).sum := by
  induction pt with
  | nil => simp [phTerms, exDen]
  | cons p pt ih =>
    have hp := hsupp p List.mem_cons_self
    have ih' := ih fun q hq => hsupp q (List.mem_cons_of_mem _ hq)
    have hδ : ∀ j ∈ range (D.den ρ.dv), bodyOf ρ.dv ((D, ipSub (ipV s) (ipC p.1)) :: ds) ps
        (Function.update ν s j) = if j = p.1 then bodyOf ρ.dv ds ps (Function.update ν s j)
        else 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [bodyOf, List.map_cons, List.prod_cons, delV, ipDen_sub, ipDen_V, ipDen_C,
        Function.update_self, dvd_iff_eq_lt _ _ _ hj' hp]
      split_ifs <;> ring
    have e : phTerms k D s (p :: pt) ds ps =
        ⟨CMon.mul k p.2, [(s, D)], (D, ipSub (ipV s) (ipC p.1)) :: ds, ps⟩ ::
        ⟨CMon.mul k (CMon.ofQ (-1)), [(s, D)], (D, ipSub (ipV s) (ipC p.1)) :: ds, ps⟩ ::
        phTerms k D s pt ds ps := rfl
    rw [e, exDen_cons, exDen_cons, ih', den_one, den_one, CMon.den_mul ρ hρ, CMon.den_mul ρ hρ,
      ofQ_den, Finset.sum_congr rfl hδ, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hp)]
    simp only [List.map_cons, List.sum_cons]
    push_cast; ring

theorem sum_ite_list (d : ℕ) (pt : List (ℕ × CMon)) (a : ℕ × CMon → ℂ) (B : ℕ → ℂ)
    (hsupp : ∀ p ∈ pt, p.1 < d) :
    ∑ j ∈ range d, (pt.map fun p => if j = p.1 then a p else 0).sum * B j =
      (pt.map fun p => a p * B p.1).sum := by
  induction pt with
  | nil => simp
  | cons p pt ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih fun q hq => hsupp q (List.mem_cons_of_mem _ hq)]
    congr 1
    rw [Finset.sum_congr rfl fun j _ => by rw [ite_mul, zero_mul], Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 (hsupp p List.mem_cons_self))]

theorem spider_denA (ρ : Val) (hρ : ρ.OK) (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon))
    (ds ps : List Fac) (ν : ℕ → ℤ) (hsupp : ∀ p ∈ pt, p.1 < D.den ρ.dv) (A : ℕ → ℂ)
    (hA : ∀ j, A j = phF ρ pt j) :
    exDen ρ ν (spider k D s pt ds ps) = k.den ρ * ∑ j ∈ range (D.den ρ.dv),
      A j * bodyOf ρ.dv ds ps (Function.update ν s j) := by
  rw [spider, exDen_cons, phTerms_den ρ hρ _ _ _ _ _ _ _ hsupp, den_one]
  have := sum_ite_list (D.den ρ.dv) pt (fun p => p.2.den ρ - 1)
    (fun j => bodyOf ρ.dv ds ps (Function.update ν s j)) hsupp
  simp only [hA, phF, add_mul, one_mul, Finset.sum_add_distrib, this]
  ring

theorem spider_den (ρ : Val) (hρ : ρ.OK) (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon))
    (ds ps : List Fac) (ν : ℕ → ℤ) (hsupp : ∀ p ∈ pt, p.1 < D.den ρ.dv) (φ : ℕ → ℝ)
    (hφ : ∀ j, ex (φ j) = phF ρ pt j) :
    exDen ρ ν (spider k D s pt ds ps) = k.den ρ * ∑ j ∈ range (D.den ρ.dv),
      ex (φ j) * bodyOf ρ.dv ds ps (Function.update ν s j) :=
  spider_denA ρ hρ k D s pt ds ps ν hsupp _ hφ

/-- A spider whose phases carry a rule: the rule's factors at the bound variable. -/
theorem spider_den_rule (ρ : Val) (hρ : ρ.OK) (k : CMon) (D : DMon) (s : ℕ)
    (pt : List (ℕ × CMon)) (ds ps : List Fac) (r : DMon × List ℤ) (ν : ℕ → ℤ)
    (hsupp : ∀ p ∈ pt, p.1 < D.den ρ.dv) (φ : ℕ → ℝ) (hφ : ∀ j, ex (φ j) = phF ρ pt j * rV ρ r j) :
    exDen ρ ν (spider k D s pt ds (ps ++ rF s r)) = k.den ρ * ∑ j ∈ range (D.den ρ.dv),
      ex (φ j) * bodyOf ρ.dv ds ps (Function.update ν s j) := by
  rw [spider_denA ρ hρ k D s pt ds _ ν hsupp (phF ρ pt) fun _ => rfl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bodyOf, List.map_append, List.prod_append, rF_body ρ.dv ρ rfl, hφ]
  ring

theorem ipDen_sumL (ν : ℕ → ℤ) (ls : List ℕ) : ipDen ν (sumL ls) = (ls.map ν).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [sumL, List.foldr_cons] at ih ⊢; rw [ipDen_add, ih, ipDen_V]; simp; ring

/-- Each leg of `ls` has a value below `d` under `σ` and the same value under `ν`. -/
def LegsAt (d : ℕ) (σ : ℕ → ℕ) (ν : ℕ → ℤ) (ls : List ℕ) : Prop := ∀ l ∈ ls, σ l < d ∧ ν l = σ l

theorem zLegs_body (dv : ℕ → ℕ) (D : DMon) (s : ℕ) (ls : List ℕ) (σ : ℕ → ℕ) (ν : ℕ → ℤ)
    (hs : s ∉ ls) (h : LegsAt (D.den dv) σ ν ls) (j : ℕ) (hj : j < D.den dv) :
    bodyOf dv (zLegs D s ls) [] (Function.update ν s j) =
      if ∀ v ∈ ls.map σ, v = j then 1 else 0 := by
  induction ls with
  | nil => simp [bodyOf, zLegs]
  | cons l ls ih =>
    have hl := h l List.mem_cons_self
    have hsl : l ≠ s := fun e => hs (e ▸ List.mem_cons_self)
    have ih' := ih (fun e => hs (List.mem_cons_of_mem _ e)) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [bodyOf, zLegs, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      mul_one] at ih' ⊢
    rw [ih']
    simp only [delV, ipDen_sub, ipDen_V, Function.update_self, Function.update_of_ne hsl, hl.2,
      dvd_iff_eq_lt _ _ _ hl.1 hj, List.mem_cons, forall_eq_or_imp]
    by_cases h1 : σ l = j <;> simp [h1]

/-! ## Generators -/

/-- `[v = 0]` for each leg. -/
def wZeros (D : DMon) (os : List ℕ) : List Fac := os.map fun o => (D, ipV o)

/-- `Π acc · Σ_p [o_p = i] Π_{q ≠ p} [o_q = 0]`. -/
def wS (D : DMon) (i : ℕ) : List Fac → List ℕ → List STm
  | _, [] => []
  | acc, o :: os => ⟨CMon.ofQ 1, [], acc ++ (D, ipSub (ipV o) (ipV i)) :: wZeros D os, []⟩ ::
      wS D i (acc ++ [(D, ipV o)]) os

/-- The binder's or splitter's entry `[k = a t + b]` as a delta over `s t`, the dimension `t`
a constant `Dt.c`. -/
def bsTerm (Ds Dt : DMon) (k a b s : ℕ) : Option (List STm) :=
  if Dt.e = [] then
    some [⟨CMon.ofQ 1, [], [(DMon.mul Ds Dt,
      ipSub (ipSub (ipV k) (ipMul (ipC (Dt.c : ℤ)) (ipV a))) (ipV b))], []⟩]
  else
    some [⟨CMon.rtD (DMon.mul Ds Dt) (-2), [(s, DMon.mul Ds Dt)], [],
      [(DMon.mul Ds Dt, ipMul (ipV s) (ipSub (ipV k) (ipV b))),
        (Ds, ipMul (ipC (-1)) (ipMul (ipV s) (ipV a)))]⟩]

/-! ## Compact phase tables -/

/-- `ex (q + Σ_j ks_j g_j)` over the atoms `ex g_j`. -/
def phC (q : ℚ) (ks : List ℤ) : CMon := ⟨(CMon.rnorm 1 q).1, (CMon.rnorm 1 q).2, [], [], ztrim ks, []⟩

theorem phC_den0 (ρ : Val) (q : ℚ) : (phC q []).den ρ = ex (q : ℝ) := by
  have hr := rnorm_den 1 q
  simp only [phC, CMon.den, zpw, ztrim, List.map_nil, List.prod_nil, mul_one]
  rw [hr]; push_cast; ring

/-- Distinct keys, each entry `phC (l_i / c) []`, and every `l_i` off the keys a multiple of `c`. -/
def ptOK (l : List ℤ) (c : ℕ) (pt : List (ℕ × CMon)) : Bool :=
  decide (0 < c) && decide (pt.map Prod.fst).Nodup &&
    pt.all (fun p => p.2 == phC ((l.getD p.1 0 : ℚ) / c) []) &&
    (List.range l.length).all (fun i => l.getD i 0 % c == 0 || (pt.map Prod.fst).contains i)

theorem sum_key (pt : List (ℕ × CMon)) (f : CMon → ℂ) (hnd : (pt.map Prod.fst).Nodup) (j : ℕ)
    (p : ℕ × CMon) (hp : p ∈ pt) (hj : p.1 = j) :
    (pt.map fun p => if j = p.1 then f p.2 else 0).sum = f p.2 := by
  induction pt with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    have hz : ∀ k, k ∉ rest.map Prod.fst →
        (rest.map fun p => if k = p.1 then f p.2 else 0).sum = 0 := by
      intro k hk
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have : k ≠ b.1 := fun h => hk (h ▸ List.mem_map_of_mem hb)
      simp [this]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [ite_cond_eq_true _ _ (eq_true hj.symm), hz _ (hj ▸ hnd.1), add_zero]
    · have hne : j ≠ a.1 := by
        intro h; apply hnd.1; rw [← h, ← hj]; exact List.mem_map_of_mem hp'
      rw [ite_cond_eq_false _ _ (eq_false hne), ih hnd.2 hp', zero_add]

theorem sum_nokey (pt : List (ℕ × CMon)) (f : CMon → ℂ) (j : ℕ) (hj : j ∉ pt.map Prod.fst) :
    (pt.map fun p => if j = p.1 then f p.2 else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  have : j ≠ b.1 := fun h => hj (h ▸ List.mem_map_of_mem hb)
  simp [this]

/-- A rational phase table `l / c` against its stored phases. -/
theorem tab_ph (ρ : Val) (l : List ℤ) (c : ℕ) (cr : ℝ) (hc : cr = c) (pt : List (ℕ × CMon))
    (h : ptOK l c pt = true) (j : ℕ) : ex (((l.getD j 0 : ℤ) : ℝ) / cr) = phF ρ pt j := by
  simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hc0, hnd⟩, hall⟩, hcov⟩ := h
  subst hc
  unfold phF
  by_cases hk : j ∈ pt.map Prod.fst
  · obtain ⟨p, hp, hpj⟩ := List.mem_map.1 hk
    rw [sum_key pt (fun m => m.den ρ - 1) hnd j p hp hpj]
    have he := hall p hp
    simp only [beq_iff_eq] at he
    rw [he, phC_den0, hpj]; push_cast; ring
  · rw [sum_nokey pt (fun m => m.den ρ - 1) j hk, add_zero]
    have hm : (c : ℤ) ∣ l.getD j 0 := by
      by_cases hlt : j < l.length
      · have := hcov j (List.mem_range.2 hlt)
        simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
        rcases this with h | h
        · exact Int.dvd_of_emod_eq_zero h
        · exact absurd h hk
      · rw [List.getD_eq_default _ _ (by omega)]; exact dvd_zero _
    obtain ⟨z, hz⟩ := hm
    rw [hz]
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
    have : (((c : ℤ) * z : ℤ) : ℝ) / (c : ℝ) = 0 + (z : ℝ) := by
      push_cast; field_simp; ring
    rw [this, ex_int, ex_zero]

/-- Every chunk but the last of length `C`, the last at most `C`. -/
def chunkOK (C : ℕ) : List (List ℤ) → Bool
  | [] => true
  | [c] => decide (c.length ≤ C)
  | c :: d :: l => decide (c.length = C) && chunkOK C (d :: l)

theorem getD_chunks (C : ℕ) (hC : 0 < C) : ∀ (L : List (List ℤ)) (j : ℕ), chunkOK C L = true →
    (L.getD (j / C) []).getD (j % C) 0 = L.flatten.getD j 0
  | [], j, _ => by simp
  | [c], j, h => by
    simp only [chunkOK, decide_eq_true_eq] at h
    by_cases hj : j < C
    · rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; simp
    · have h1 : 1 ≤ j / C := (Nat.one_le_div_iff hC).2 (by omega)
      have h2 : [c].getD (j / C) [] = [] := by
        rw [List.getD_eq_default _ _ (by simpa using h1)]
      rw [h2]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have h3 : c[j]? = none := List.getElem?_eq_none (by omega)
      simp [h3]
  | c :: d :: l, j, h => by
    simp only [chunkOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    by_cases hj : j < C
    · rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      show c.getD j 0 = (c ++ (d :: l).flatten).getD j 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, j = C + k := ⟨j - C, by omega⟩
      have e1 : (C + k) / C = k / C + 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ hC]
      have e2 : (C + k) % C = k % C := by rw [Nat.add_comm, Nat.add_mod_right]
      have e3 : (c ++ (d :: l).flatten).getD (C + k) 0 = (d :: l).flatten.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left]
      rw [e1, e2, List.getD_cons_succ, getD_chunks C hC (d :: l) k h]
      exact e3.symm

/-- `tab_ph` for a table read in chunks of `C`. -/
theorem tab_phC (ρ : Val) (L : List (List ℤ)) (C : ℕ) (hC : 0 < C) (c : ℕ) (cr : ℝ) (hc : cr = c)
    (pt : List (ℕ × CMon)) (hk : chunkOK C L = true) (h : ptOK L.flatten c pt = true) (j : ℕ) :
    ex ((((L.getD (j / C) []).getD (j % C) 0 : ℤ) : ℝ) / cr) = phF ρ pt j := by
  rw [getD_chunks C hC L j hk]
  exact tab_ph ρ _ c cr hc pt h j

/-- A rule of modulus `0` has value `1`. -/
theorem rV_mark (ρ : Val) (l : List ℤ) (j : ℕ) : rV ρ (⟨0, []⟩, l) j = 1 := by
  simp [rV, DMon.den, om]

/-- The kind, modulus, coefficient and digit range `[k, M, c, d]` of a rule of modulus `0`. -/
def cpData (r : DMon × List ℤ) : Option (ℕ × ℕ × ℤ × ℕ) :=
  if r.1.c = 0 ∧ r.1.e = [] then
    match r.2 with
    | [k, M, c, d] => some (k.toNat, M.toNat, c, d.toNat)
    | _ => none
  else none

/-- The numerator of a compact table at `j`: `c j` for kind `1`, else `c (j / d) (j % d)`. -/
def cpNum (q : ℕ × ℕ × ℤ × ℕ) (j : ℕ) : ℤ :=
  if q.1 = 1 then q.2.2.1 * j else q.2.2.1 * ((j / q.2.2.2 : ℕ) : ℤ) * ((j % q.2.2.2 : ℕ) : ℤ)

/-- The stored phases of a compact table on `D` indices: each index whose numerator is no multiple of the modulus, with `phC` of its phase. -/
def cpRow (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) : List (ℕ × CMon) :=
  ((List.range D).filter fun j => cpNum q j % (q.2.1 : ℤ) != 0).map fun j =>
    (j, phC ((cpNum q j : ℚ) / q.2.1) [])

/-- The first digit variable of a compact table at the bound variable `s`; the second is the
next. -/
def cpX (s : ℕ) : ℕ := 3000000 + 2 * s

/-- The compact spider of a table `q`: kind `1` the root of unity `ω_M^(c s)`; else the digits
`x, y < d` of `s` summed, the delta `[D ∣ s - d x - y]` and the root of unity `ω_M^(c x y)`. -/
def cpTerms (k : CMon) (D : DMon) (s : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (ds ps : List Fac) : List STm :=
  if q.1 = 1 then [⟨k, [(s, D)], ds, ps ++ [(⟨q.2.1, []⟩, ipSmul q.2.2.1 (ipV s))]⟩]
  else [⟨k, [(s, D), (cpX s, ⟨q.2.2.2, []⟩), (cpX s + 1, ⟨q.2.2.2, []⟩)],
    ds ++ [(D, ipSub (ipSub (ipV s) (ipSmul q.2.2.2 (ipV (cpX s)))) (ipV (cpX s + 1)))],
    ps ++ [(⟨q.2.1, []⟩, ipSmul q.2.2.1 (ipMul (ipV (cpX s)) (ipV (cpX s + 1))))]⟩]

theorem getD_map_range (D : ℕ) (f : ℕ → ℤ) (j : ℕ) (hj : j < D) :
    ((List.range D).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- `cpRow D q` holds the table `q` on `D` indices. -/
theorem ptOK_cpRow (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (hM : 0 < q.2.1) :
    ptOK ((List.range D).map (cpNum q)) q.2.1 (cpRow D q) = true := by
  have hfst : (cpRow D q).map Prod.fst =
      (List.range D).filter fun j => cpNum q j % (q.2.1 : ℤ) != 0 := by
    unfold cpRow
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  unfold ptOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.length_map, List.length_range, hfst]
  refine ⟨⟨⟨hM, (List.nodup_range).filter _⟩, ?_⟩, ?_⟩
  · intro p hp
    unfold cpRow at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have hj' : j < D := List.mem_range.1 (List.mem_filter.1 hj).1
    simp only [getD_map_range D (cpNum q) j hj']
  · intro i hi
    have hi' : i < D := List.mem_range.1 hi
    rw [getD_map_range D (cpNum q) i hi']
    by_cases h : cpNum q i % (q.2.1 : ℤ) = 0
    · exact Or.inl h
    · refine Or.inr ?_
      simp [List.mem_filter, hi', h]

/-- The stored phases are the table `q` on `D` indices: `cpRow D q` itself (one comparison),
else `ptOK`. -/
def cpTab (D : ℕ) (pt : List (ℕ × CMon)) (q : ℕ × ℕ × ℤ × ℕ) : Bool :=
  (pt == cpRow D q && decide (0 < q.2.1)) || ptOK ((List.range D).map (cpNum q)) q.2.1 pt

theorem cpTab_ptOK (D : ℕ) (pt : List (ℕ × CMon)) (q : ℕ × ℕ × ℤ × ℕ) (h : cpTab D pt q = true) :
    ptOK ((List.range D).map (cpNum q)) q.2.1 pt = true := by
  unfold cpTab at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨rfl, hM⟩ | h
  · exact ptOK_cpRow D q hM
  · exact h

theorem phC_emod (a : ℤ) (M : ℕ) (hM : 0 < M) (ks : List ℤ) :
    phC (((a % (M : ℤ) : ℤ) : ℚ) / M) ks = phC ((a : ℚ) / M) ks := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a : ℚ) = ((a % (M : ℤ) : ℤ) : ℚ) + ((a / (M : ℤ) : ℤ) : ℚ) * M := by
    have e' : a = a % (M : ℤ) + a / (M : ℤ) * (M : ℤ) := (Int.emod_add_ediv_mul a M).symm
    exact_mod_cast e'
  have h : (a : ℚ) / M = ((a % (M : ℤ) : ℤ) : ℚ) / M + ((a / (M : ℤ) : ℤ) : ℚ) := by
    rw [e]; field_simp; try ring
  rw [h]
  set x : ℚ := ((a % (M : ℤ) : ℤ) : ℚ) / M
  set k : ℤ := a / (M : ℤ)
  have key : x + (k : ℚ) - ((⌊x + (k : ℚ)⌋ : ℤ) : ℚ) = x - ((⌊x⌋ : ℤ) : ℚ) := by
    simp
  unfold phC CMon.rnorm
  simp only [key]

/-- `cpRow D q` holds the table `q` reduced mod `M` on `D` indices. -/
theorem ptOK_cpRow_mod (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (hM : 0 < q.2.1) :
    ptOK ((List.range D).map fun j => cpNum q j % (q.2.1 : ℤ)) q.2.1 (cpRow D q) = true := by
  have hg : ∀ j, j < D →
      ((List.range D).map fun j => cpNum q j % (q.2.1 : ℤ)).getD j 0 = cpNum q j % (q.2.1 : ℤ) :=
    fun j hj => by simp [List.getD_eq_getElem?_getD, hj]
  have hfst : (cpRow D q).map Prod.fst =
      (List.range D).filter fun j => cpNum q j % (q.2.1 : ℤ) != 0 := by
    unfold cpRow
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  unfold ptOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.length_map, List.length_range, hfst]
  refine ⟨⟨⟨hM, (List.nodup_range).filter _⟩, ?_⟩, ?_⟩
  · intro p hp
    unfold cpRow at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have hj' : j < D := List.mem_range.1 (List.mem_filter.1 hj).1
    rw [hg j hj', phC_emod _ _ hM]
  · intro i hi
    have hi' : i < D := List.mem_range.1 hi
    rw [hg i hi', Int.emod_emod_of_dvd _ (dvd_refl _)]
    by_cases h : cpNum q i % (q.2.1 : ℤ) = 0
    · exact Or.inl h
    · refine Or.inr ?_
      simp [List.mem_filter, hi', h]

/-- `ptOK` of a stored `cpRow D q` against its numerators reduced mod `M`, each by one
comparison. -/
theorem ptOK_cpRow_of (L : List ℤ) (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (pt : List (ℕ × CMon))
    (hM : 0 < q.2.1) (hL : (L == (List.range D).map fun j => cpNum q j % (q.2.1 : ℤ)) = true)
    (hp : (pt == cpRow D q) = true) : ptOK L q.2.1 pt = true := by
  rw [beq_iff_eq] at hL hp
  subst hL hp
  exact ptOK_cpRow_mod D q hM

/-- `tab_ph` for the closed form `g j = cpNum q j % M` below `D`, `0` from `D` on, of a compact
table against `cpRow D q`. -/
theorem cp_phT (ρ : Val) (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (hM : 0 < q.2.1) (cr : ℝ) (hc : cr = q.2.1)
    (g : ℕ → ℤ) (hg : ∀ j, g j = if j < D then cpNum q j % (q.2.1 : ℤ) else 0) (j : ℕ) :
    ex (((g j : ℤ) : ℝ) / cr) = phF ρ (cpRow D q) j := by
  have hl : g j = ((List.range D).map fun j => cpNum q j % (q.2.1 : ℤ)).getD j 0 := by
    rw [hg j]
    by_cases h : j < D
    · rw [if_pos h, getD_map_range D _ j h]
    · rw [if_neg h, List.getD_eq_default _ _ (by simpa using h)]
  rw [hl]
  exact tab_ph ρ _ q.2.1 cr hc (cpRow D q) (ptOK_cpRow_mod D q hM) j

/-- The index count of a compact table: `d` for kind `1`, `d²` else. -/
def cpN (q : ℕ × ℕ × ℤ × ℕ) : ℕ := if q.1 = 1 then q.2.2.2 else q.2.2.2 * q.2.2.2

/-- Each phase vector whose rule marks a compact table `q` stores `cpRow (cpN q) q`. -/
def CpOK (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) : Prop :=
  ∀ ph q, cpData (rl ph) = some q → pt ph = cpRow (cpN q) q

theorem cpRow_fst_lt (D : ℕ) (q : ℕ × ℕ × ℤ × ℕ) (p : ℕ × CMon) (hp : p ∈ cpRow D q) :
    p.1 < D := by
  unfold cpRow at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact List.mem_range.1 (List.mem_filter.1 hj).1

/-- Whether the table `q` fits the constant dimension `D` (`cpN q = D`, positive modulus); for
kind `2`, the digits free in `ds`, `ps`. -/
def cpChk (D : DMon) (q : ℕ × ℕ × ℤ × ℕ) (s : ℕ) (ds ps : List Fac) : Bool :=
  D.isConst && decide (0 < D.c) && decide (0 < q.2.1) && cpN q == D.c &&
    (q.1 == 1 || (ds ++ ps).all fun f => !facHas (cpX s) f && !facHas (cpX s + 1) f)

/-- A spider, compact when its rule marks a table `cpChk` accepts. -/
def spiderC (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon)) (r : DMon × List ℤ)
    (ds ps : List Fac) : List STm :=
  match cpData r with
  | some q => if cpChk D q s ds ps then cpTerms k D s q ds ps
    else spider k D s pt ds (ps ++ rF s r)
  | none => spider k D s pt ds (ps ++ rF s r)

theorem cpData_mark (r : DMon × List ℤ) (q : ℕ × ℕ × ℤ × ℕ) (h : cpData r = some q) :
    r.1 = ⟨0, []⟩ := by
  unfold cpData at h
  split_ifs at h with hc
  obtain ⟨⟨c, e⟩, l⟩ := r
  simp only at hc ⊢
  rw [hc.1, hc.2]

/-- A compact table's phases below `D`. -/
theorem cp_ph (ρ : Val) (D : DMon) (pt : List (ℕ × CMon)) (r : DMon × List ℤ)
    (q : ℕ × ℕ × ℤ × ℕ) (hq : cpData r = some q)
    (hk : ptOK ((List.range D.c).map (cpNum q)) q.2.1 pt = true)
    (φ : ℕ → ℝ) (hφ : ∀ j, ex (φ j) = phF ρ pt j * rV ρ r j) (j : ℕ) (hj : j < D.c) :
    ex (φ j) = om q.2.1 ^ cpNum q j := by
  obtain ⟨r1, l⟩ := r
  have h1 : r1 = ⟨0, []⟩ := cpData_mark _ q hq
  subst h1
  rw [hφ, rV_mark, mul_one, ← tab_ph ρ _ q.2.1 _ rfl pt hk j, om_zpow_ex]
  have hg : ((List.range D.c).map (cpNum q)).getD j 0 = cpNum q j := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hg]
  congr 1
  push_cast
  ring

/-- The digits `j / d`, `j % d` of `j < d²` as the only pair `a, b < d` with
`d² ∣ j - d a - b`. -/
theorem digit_sum (d j : ℕ) (hj : j < d * d) (F : ℕ → ℕ → ℂ) :
    ∑ a ∈ range d, ∑ b ∈ range d,
      (if ((d * d : ℕ) : ℤ) ∣ (j : ℤ) - d * a - b then F a b else 0) = F (j / d) (j % d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have key : ∀ a ∈ range d, ∀ b ∈ range d,
      (if ((d * d : ℕ) : ℤ) ∣ (j : ℤ) - d * a - b then F a b else 0) =
        if b = j % d then (if a = j / d then F a b else 0) else 0 := by
    intro a ha b hb
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have hm : d * a + b < d * d := by nlinarith
    have e : (j : ℤ) - d * a - b = (j : ℤ) - ((d * a + b : ℕ) : ℤ) := by push_cast; ring
    have hiff : j = d * a + b ↔ a = j / d ∧ b = j % d := by
      constructor
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hb', add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
      · rintro ⟨rfl, rfl⟩; exact (Nat.div_add_mod j d).symm
    have hc : (((d * d : ℕ) : ℤ) ∣ (j : ℤ) - d * a - b) ↔ (a = j / d ∧ b = j % d) := by
      rw [e, dvd_iff_eq_lt _ _ _ hj hm, hiff]
    simp only [hc]
    by_cases h1 : a = j / d <;> by_cases h2 : b = j % d <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (key a ha)]
  have h1 : j / d < d := Nat.div_lt_of_lt_mul hj
  have h2 : j % d < d := Nat.mod_lt _ hd
  simp [Finset.sum_ite_eq', h1, h2]

theorem cp_body2 (dv : ℕ → ℕ) (ds ps : List Fac) (ν : ℕ → ℤ) (s x y d M : ℕ) (c : ℤ)
    (D : DMon) (hD : D.den dv = d * d) (hxs : x ≠ s) (hys : y ≠ s) (hxy : y ≠ x)
    (hfx : ((ds ++ ps).all fun f => !facHas x f) = true)
    (hfy : ((ds ++ ps).all fun f => !facHas y f) = true) (j a b : ℕ) :
    bodyOf dv (ds ++ [(D, ipSub (ipSub (ipV s) (ipSmul d (ipV x))) (ipV y))])
      (ps ++ [(⟨M, []⟩, ipSmul c (ipMul (ipV x) (ipV y)))])
      (Function.update (Function.update (Function.update ν s j) x a) y b) =
    if ((d * d : ℕ) : ℤ) ∣ (j : ℤ) - d * a - b then
      om M ^ (c * ((a : ℤ) * b)) * bodyOf dv ds ps (Function.update ν s j) else 0 := by
  have hb1 : bodyOf dv ds ps (Function.update (Function.update (Function.update ν s j) x a) y b) =
      bodyOf dv ds ps (Function.update ν s j) := by
    rw [bodyOf_upd dv _ ds ps hfy, bodyOf_upd dv _ ds ps hfx]
  have hsplit : ∀ (μ : ℕ → ℤ) (f g : Fac), bodyOf dv (ds ++ [f]) (ps ++ [g]) μ =
      bodyOf dv ds ps μ * (delV dv μ f * phV dv μ g) := by
    intro μ f g
    simp only [bodyOf, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hsplit, hb1]
  simp only [delV, phV]
  rw [hD]
  simp only [ipDen_sub, ipDen_smul, ipDen_mul, ipDen_V, Function.update_self,
    Function.update_of_ne hxy.symm, Function.update_of_ne hxs.symm, Function.update_of_ne hys.symm,
    DMon.den, npow, mul_one]
  split_ifs <;> (try simp only [mul_assoc]) <;> ring

theorem cpTerms_den (ρ : Val) (k : CMon) (D : DMon) (s : ℕ) (q : ℕ × ℕ × ℤ × ℕ)
    (ds ps : List Fac) (ν : ℕ → ℤ) (hD : D.isConst = true)
    (h2 : q.1 ≠ 1 → q.2.2.2 * q.2.2.2 = D.c ∧
      ((ds ++ ps).all fun f => !facHas (cpX s) f && !facHas (cpX s + 1) f) = true) :
    exDen ρ ν (cpTerms k D s q ds ps) = k.den ρ * ∑ j ∈ range D.c,
      om q.2.1 ^ cpNum q j * bodyOf ρ.dv ds ps (Function.update ν s j) := by
  have hDc : D.den ρ.dv = D.c := DMon.den_isConst _ _ hD
  unfold cpTerms
  split_ifs with h1
  · rw [exDen_cons, exDen_nil, add_zero, den_one, hDc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bodyOf, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, phV, ipDen_smul, ipDen_V, Function.update_self,
      cpNum, if_pos h1]
    simp only [DMon.den, npow, mul_one]
    ring
  · obtain ⟨hdd, hfree⟩ := h2 h1
    have hxs : cpX s ≠ s := by unfold cpX; omega
    have hys : cpX s + 1 ≠ s := by unfold cpX; omega
    have hxy : cpX s + 1 ≠ cpX s := by omega
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfree
    have hfx : ((ds ++ ps).all fun f => !facHas (cpX s) f) = true :=
      List.all_eq_true.2 fun f hf => by simp [(hfree f hf).1]
    have hfy : ((ds ++ ps).all fun f => !facHas (cpX s + 1) f) = true :=
      List.all_eq_true.2 fun f hf => by simp [(hfree f hf).2]
    rw [exDen_cons, exDen_nil, add_zero]
    simp only [STm.den, sumsV, body_eq]
    rw [hDc]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < q.2.2.2 * q.2.2.2 := by rw [hdd]; exact Finset.mem_range.1 hj
    have hd := digit_sum q.2.2.2 j hj' (fun a b => om q.2.1 ^ (q.2.2.1 * ((a : ℤ) * b)) *
      bodyOf ρ.dv ds ps (Function.update ν s j))
    have hc : cpNum q j = q.2.2.1 * (((j / q.2.2.2 : ℕ) : ℤ) * ((j % q.2.2.2 : ℕ) : ℤ)) := by
      simp only [cpNum, if_neg h1]; ring
    rw [hc, ← hd]
    simp only [DMon.den, npow, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact cp_body2 ρ.dv ds ps ν s (cpX s) (cpX s + 1) q.2.2.2 q.2.1 q.2.2.1 D
      (by rw [hDc, hdd]) hxs hys hxy hfx hfy j a b

theorem spiderC_den (ρ : Val) (hρ : ρ.OK) (k : CMon) (D : DMon) (s : ℕ) (pt : List (ℕ × CMon))
    (r : DMon × List ℤ) (ds ps : List Fac) (ν : ℕ → ℤ) (hsupp : ∀ p ∈ pt, p.1 < D.den ρ.dv)
    (hcp : ∀ q, cpData r = some q → pt = cpRow (cpN q) q)
    (φ : ℕ → ℝ) (hφ : ∀ j, ex (φ j) = phF ρ pt j * rV ρ r j) :
    exDen ρ ν (spiderC k D s pt r ds ps) = k.den ρ * ∑ j ∈ range (D.den ρ.dv),
      ex (φ j) * bodyOf ρ.dv ds ps (Function.update ν s j) := by
  unfold spiderC
  split
  · next q hq =>
    split_ifs with hc
    · simp only [cpChk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hD, _⟩, hM⟩, hN⟩, h2⟩ := hc
      have hk : ptOK ((List.range D.c).map (cpNum q)) q.2.1 pt = true := by
        rw [hcp q hq, hN]; exact ptOK_cpRow D.c q hM
      have hDc : D.den ρ.dv = D.c := DMon.den_isConst _ _ hD
      rw [cpTerms_den ρ k D s q ds ps ν hD (fun hne => by
        rcases h2 with h | h
        · exact absurd h hne
        · refine ⟨?_, h⟩
          rw [← hN]; unfold cpN; rw [if_neg hne]), hDc]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [cp_ph ρ D pt r q hq hk φ hφ j (Finset.mem_range.1 hj)]
    · exact spider_den_rule ρ hρ k D s pt ds ps r ν hsupp φ hφ
  · exact spider_den_rule ρ hρ k D s pt ds ps r ν hsupp φ hφ

/-- The pair phase `ω_D^{c x y}` on the legs `[x, y]`. -/
def zpTerm (D : DMon) (c : ℤ) : List ℕ → Option (List STm)
  | [x, y] => some [⟨CMon.ofQ 1, [], [], [(D, ipMul (ipC c) (ipMul (ipV x) (ipV y)))]⟩]
  | _ => none

/-- A generator's entry over its legs, `s` its bound variable. -/
def trNode (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (s : ℕ) (n : Node) : Option (List STm) :=
  let D := dt n.dim
  match n.kind, n.outs, n.ins with
  | .Z, os, is => some (spiderC (CMon.ofQ 1) D s (pt n.ph) (rl n.ph) (zLegs D s (os ++ is)) [])
  | .X, os, is => some (spiderC (CMon.rtD D (-((os.length + is.length : ℕ) : ℤ))) D s (pt n.ph)
      (rl n.ph) [] [(D, ipMul (ipV s) (ipSub (sumL os) (sumL is)))])
  | .F, [o], [i] => some [⟨CMon.rtD D (-1), [], [], [(D, ipMul (ipV o) (ipV i))]⟩]
  | .T, [o], [i] => some [⟨CMon.ofQ 1, [], [(D, ipV o)], []⟩,
      ⟨CMon.ofQ 1, [], [(D, ipSub (ipV o) (ipV i))], []⟩,
      ⟨CMon.ofQ (-1), [], [(D, ipV o), (D, ipV i)], []⟩]
  | .Ti, [o], [i] => some [⟨CMon.ofQ 1, [], [(D, ipSub (ipV o) (ipV i))], []⟩,
      ⟨CMon.ofQ (-1), [], [(D, ipV o)], []⟩,
      ⟨CMon.ofQ 1, [], [(D, ipV o), (D, ipV i)], []⟩]
  | .W, os, [i] => some (wS D i [] os ++
      [⟨CMon.ofQ (1 - os.length), [], (D, ipV i) :: wZeros D os, []⟩])
  | .I, [a], [b] => some [⟨CMon.ofQ 1, [], [(D, ipSub (ipV a) (ipV b))], []⟩]
  | .B, [k], [a, b] => bsTerm D (dt n.ph) k a b s
  | .S, [a, b], [k] => bsTerm D (dt n.ph) k a b s
  | .ZP _ _ c, os, is => zpTerm D c (os ++ is)
  | _, _, _ => none

/-- A node's dimension and phases agree with the tables. -/
structure NodeOK (E : Env) (ρ : Val) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (n : Node) :
    Prop where
  dim : E.dimv n.dim = (dt n.dim).den ρ.dv
  pos : 0 < (dt n.dim).c
  ph : ∀ j, ex (E.phase n.ph j) = phF ρ (pt n.ph) j * rV ρ (rl n.ph) j
  supp : ∀ p ∈ pt n.ph, p.1 < (dt n.dim).den ρ.dv
  cp : ∀ q, cpData (rl n.ph) = some q → pt n.ph = cpRow (cpN q) q

theorem delV_lt (dv : ℕ → ℕ) (ν : ℕ → ℤ) (D : DMon) (σ : ℕ → ℕ) (a b : ℕ)
    (ha : σ a < D.den dv ∧ ν a = σ a) (hb : σ b < D.den dv ∧ ν b = σ b) :
    delV dv ν (D, ipSub (ipV a) (ipV b)) = if σ a = σ b then 1 else 0 := by
  simp only [delV, ipDen_sub, ipDen_V, ha.2, hb.2, dvd_iff_eq_lt _ _ _ ha.1 hb.1]

theorem delV_zero (dv : ℕ → ℕ) (ν : ℕ → ℤ) (D : DMon) (σ : ℕ → ℕ) (a : ℕ)
    (ha : σ a < D.den dv ∧ ν a = σ a) : delV dv ν (D, ipV a) = if σ a = 0 then 1 else 0 := by
  have h0 : 0 < D.den dv := by omega
  have := dvd_iff_eq_lt _ _ _ ha.1 h0
  simp only [Nat.cast_zero, sub_zero] at this
  simp only [delV, ipDen_V, ha.2, this]

/-- All legs zero. -/
def zF (vs : List ℕ) : ℂ := if ∀ v ∈ vs, v = 0 then 1 else 0

/-- One leg equal to `I`, the others zero. -/
def sF : List ℕ → ℕ → ℂ
  | [], _ => 0
  | o :: os, I => (if o = I then zF os else 0) + (if o = 0 then sF os I else 0)

theorem tW_sF (d : ℕ) (vs : List ℕ) (I : ℕ) (hI : I < d) :
    tW d vs I = sF vs I - ((vs.length : ℂ) - 1) * (if I = 0 then zF vs else 0) := by
  by_cases h0 : I = 0
  · subst h0
    have : sF vs 0 = vs.length * zF vs := by
      induction vs with
      | nil => simp [sF]
      | cons o os ih =>
        simp only [sF, ih, zF, List.mem_cons, forall_eq_or_imp, List.length_cons]
        by_cases ho : o = 0
        · simp only [ho, if_true, true_and]; push_cast; split_ifs <;> ring
        · simp [ho]
    simp only [tW, if_true, this, zF]; ring
  · have : sF vs I = if vs.filter (· ≠ 0) = [I] then 1 else 0 := by
      induction vs with
      | nil => simp [sF]
      | cons o os ih =>
        simp only [sF, ih, List.filter_cons]
        by_cases ho : o = 0
        · subst ho; simp [Ne.symm h0]
        · have hf : (os.filter (· ≠ 0) = []) ↔ ∀ v ∈ os, v = 0 := by
            rw [List.filter_eq_nil_iff]; simp
          simp only [ho, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false, add_zero,
            List.cons.injEq, zF, ← hf]
          by_cases hoI : o = I <;> simp [hoI]
    simp only [tW, h0, if_false, hI, true_and, this, mul_zero, sub_zero]

theorem wZeros_den (ρ : Val) (ν : ℕ → ℤ) (D : DMon) (σ : ℕ → ℕ) (os : List ℕ)
    (ho : ∀ o ∈ os, σ o < D.den ρ.dv ∧ ν o = σ o) :
    ((wZeros D os).map (delV ρ.dv ν)).prod = zF (os.map σ) := by
  induction os with
  | nil => simp [wZeros, zF]
  | cons o os ih =>
    have ih2 := ih fun x hx => ho x (List.mem_cons_of_mem _ hx)
    simp only [wZeros, List.map_cons, List.prod_cons] at ih2 ⊢
    rw [ih2, delV_zero _ _ _ _ _ (ho o List.mem_cons_self)]
    by_cases h : σ o = 0 <;> simp [zF, h]

theorem wS_den (ρ : Val) (ν : ℕ → ℤ) (D : DMon) (σ : ℕ → ℕ) (i : ℕ) (acc : List Fac)
    (os : List ℕ) (hi : σ i < D.den ρ.dv ∧ ν i = σ i)
    (ho : ∀ o ∈ os, σ o < D.den ρ.dv ∧ ν o = σ o) :
    exDen ρ ν (wS D i acc os) = (acc.map (delV ρ.dv ν)).prod * sF (os.map σ) (σ i) := by
  induction os generalizing acc with
  | nil => simp [wS, exDen, sF]
  | cons o os ih =>
    have hoo := ho o List.mem_cons_self
    have hos : ∀ x ∈ os, σ x < D.den ρ.dv ∧ ν x = σ x := fun x hx => ho x (List.mem_cons_of_mem _ hx)
    rw [wS, exDen_cons, ih _ hos, den_zero, ofQ_den]
    simp only [bodyOf, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one, wZeros_den ρ ν D σ os hos, delV_lt _ _ _ _ _ _ hoo hi,
      delV_zero _ _ _ _ _ hoo, sF]
    push_cast
    split_ifs <;> ring

theorem legs_cons {d : ℕ} {σ : ℕ → ℕ} {ν : ℕ → ℤ} {l : ℕ} {ls : List ℕ}
    (h : LegsAt d σ ν (l :: ls)) : (σ l < d ∧ ν l = σ l) ∧ LegsAt d σ ν ls :=
  ⟨h l List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- A binder or splitter. -/
def bsKind : Kind → Bool
  | .B => true
  | .S => true
  | _ => false

/-- Each leg's dimension monomial, the legs `outs ++ ins` in order. -/
def legDMs (dt : ℕ → DMon) (n : Node) : List DMon :=
  match n.kind, n.outs, n.ins with
  | .B, [_], [_, _] => [DMon.mul (dt n.dim) (dt n.ph), dt n.dim, dt n.ph]
  | .S, [_, _], [_] => [dt n.dim, dt n.ph, DMon.mul (dt n.dim) (dt n.ph)]
  | .ZP dx dy _, _, _ => [dt dx, dt dy]
  | _, os, is => (os ++ is).map fun _ => dt n.dim

theorem om_zpow_exR (M : ℕ) (k : ℤ) : om M ^ k = ex ((k : ℝ) / M) := by
  unfold om ex
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- A pair phase. -/
def zpKind : Kind → Bool
  | .ZP _ _ _ => true
  | _ => false

theorem val_trP (E : Env) (ρ : Val) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon))
    (rl : ℕ → DMon × List ℤ) (s : ℕ) (n : Node) (e : List STm) (hn : NodeOK E ρ dt pt rl n)
    (hk : zpKind n.kind = true) (σ : ℕ → ℕ) (ν : ℕ → ℤ)
    (hl : ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), ν p.1 = σ p.1)
    (h : trNode dt pt rl s n = some e) : val E σ n = exDen ρ ν e := by
  obtain ⟨kind, os, is, dim, ph⟩ := n
  have hdim := hn.dim
  simp only at hdim hl ⊢
  cases kind <;> simp [zpKind] at hk
  rename_i dx dy c
  simp only [trNode] at h
  have hv : val E σ ⟨.ZP dx dy c, os, is, dim, ph⟩ = tP (E.dimv dim) c ((os ++ is).map σ) := by
    simp only [val, List.map_append]
  rw [hv]
  simp only [legDMs] at hl
  generalize hL : os ++ is = L at h hl
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [zpTerm, reduceCtorEq] at h
  simp only [Option.some.injEq] at h
  subst h
  simp only [exDen, STm.den, sumsV, body, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, add_zero, mul_one, one_mul, ofQ_den, phV,
    ipDen_mul, ipDen_C, ipDen_V, hl (x, dt dx) (by simp), hl (y, dt dy) (by simp), tP, hdim,
    om_zpow_exR]
  congr 1
  push_cast
  ring

theorem val_tr (E : Env) (ρ : Val) (hρ : ρ.OK) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ)
    (s : ℕ) (n : Node) (e : List STm) (hn : NodeOK E ρ dt pt rl n) (hk : bsKind n.kind = false)
    (σ : ℕ → ℕ) (ν : ℕ → ℤ)
    (hs : s ∉ n.outs ++ n.ins) (hl : LegsAt (E.dimv n.dim) σ ν (n.outs ++ n.ins))
    (h : trNode dt pt rl s n = some e) : val E σ n = exDen ρ ν e := by
  obtain ⟨kind, os, is, dim, ph⟩ := n
  obtain ⟨hdim, hpos, hph, hsupp, hcp⟩ := hn
  simp only at hdim hpos hph hsupp hcp hs hl ⊢
  rw [hdim] at hl
  have hD : 0 < (dt dim).den ρ.dv := DMon.den_pos _ hρ.dpos _ hpos
  cases kind with
  | Z =>
    simp only [trNode, Option.some.injEq] at h
    subst h
    have hsp := spiderC_den ρ hρ (CMon.ofQ 1) (dt dim) (s : ℕ) (pt ph) (rl ph)
      (zLegs (dt dim) s (os ++ is)) [] ν hsupp hcp (E.phase ph) hph
    rw [hsp, ofQ_den]
    simp only [val, tZ, hdim, Rat.cast_one, one_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [zLegs_body _ _ _ _ σ ν hs hl j (Finset.mem_range.1 hj), List.map_append]
    split_ifs <;> simp
  | X =>
    simp only [trNode, Option.some.injEq] at h
    subst h
    have hsp := spiderC_den ρ hρ (CMon.rtD (dt dim) (-((os.length + is.length : ℕ) : ℤ)))
      (dt dim) s (pt ph) (rl ph) [] [((dt dim), ipMul (ipV s) (ipSub (sumL os) (sumL is)))] ν
      hsupp hcp (E.phase ph) hph
    rw [hsp, rtD_den ρ _ hpos]
    simp only [val, tX, hdim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hso : ∀ x ∈ os, ν x = σ x := fun x hx => (hl x (List.mem_append_left _ hx)).2
    have hsi : ∀ x ∈ is, ν x = σ x := fun x hx => (hl x (List.mem_append_right _ hx)).2
    have hsno : s ∉ os := fun h' => hs (List.mem_append_left _ h')
    have hsni : s ∉ is := fun h' => hs (List.mem_append_right _ h')
    have e1 : ipDen (Function.update ν s j) (sumL os) = ((os.map σ).sum : ℕ) := by
      rw [ipDen_sumL]; push_cast
      rw [List.map_map]; congr 1; refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp]
      rw [Function.update_of_ne (fun (e : x = s) => hsno (e ▸ hx)), hso x hx]
    have e2 : ipDen (Function.update ν s j) (sumL is) = ((is.map σ).sum : ℕ) := by
      rw [ipDen_sumL]; push_cast
      rw [List.map_map]; congr 1; refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp]
      rw [Function.update_of_ne (fun (e : x = s) => hsni (e ▸ hx)), hsi x hx]
    simp only [bodyOf, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, one_mul,
      mul_one, phV, ipDen_mul, ipDen_V, ipDen_sub, Function.update_self, e1, e2]
    rw [prod_fou, prod_conj_fou, conj_om]
    have hz : om ((dt dim).den ρ.dv) ≠ 0 := om_ne_zero _ hD
    have hr : rt ((dt dim).den ρ.dv) ≠ 0 := rt_ne _ hD
    simp only [List.length_map, ← zpow_natCast]
    rw [show ((j : ℤ) * (((os.map σ).sum : ℕ) - ((is.map σ).sum : ℕ))) =
      (((j * (os.map σ).sum : ℕ) : ℤ) + -(((j * (is.map σ).sum : ℕ) : ℤ))) by push_cast; ring,
      zpow_add₀ hz]
    simp only [zpow_neg, zpow_natCast, pow_add, mul_inv]
    ring
  | F =>
    rcases os with _ | ⟨o, _ | _⟩ <;> rcases is with _ | ⟨i, _ | _⟩ <;>
      simp only [trNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨ho, hl'⟩ := legs_cons hl
    obtain ⟨hi, -⟩ := legs_cons hl'
    rw [exDen_cons, exDen_nil, add_zero, den_zero, rtD_den ρ _ hpos]
    simp only [val, List.map_cons, List.map_nil, fou, hdim, bodyOf, List.prod_nil, phV,
      List.prod_cons, mul_one, one_mul, ipDen_mul, ipDen_V, ho.2, hi.2, zpow_neg, zpow_one]
    rw [← zpow_natCast]; push_cast; ring
  | T =>
    rcases os with _ | ⟨o, _ | _⟩ <;> rcases is with _ | ⟨i, _ | _⟩ <;>
      simp only [trNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨ho, hl'⟩ := legs_cons hl
    obtain ⟨hi, -⟩ := legs_cons hl'
    simp only [exDen_cons, exDen_nil, add_zero, den_zero, ofQ_den, bodyOf, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, delV_zero _ _ _ _ _ ho,
      delV_zero _ _ _ _ _ hi, delV_lt _ _ _ _ _ _ ho hi, val, tT]
    by_cases h1 : σ o = 0 <;> by_cases h2 : σ o = σ i <;> by_cases h3 : σ i = 0 <;>
      simp [h1, h2, h3] <;> omega
  | Ti =>
    rcases os with _ | ⟨o, _ | _⟩ <;> rcases is with _ | ⟨i, _ | _⟩ <;>
      simp only [trNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨ho, hl'⟩ := legs_cons hl
    obtain ⟨hi, -⟩ := legs_cons hl'
    simp only [exDen_cons, exDen_nil, add_zero, den_zero, ofQ_den, bodyOf, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, delV_zero _ _ _ _ _ ho,
      delV_zero _ _ _ _ _ hi, delV_lt _ _ _ _ _ _ ho hi, val, tTi]
    by_cases h1 : σ o = 0 <;> by_cases h2 : σ o = σ i <;> by_cases h3 : σ i = 0 <;>
      simp [h1, h2, h3] <;> first | omega | (exfalso; omega) | simp_all
  | W =>
    rcases is with _ | ⟨i, _ | _⟩ <;> simp only [trNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hi := hl i (List.mem_append_right _ List.mem_cons_self)
    have ho : ∀ o ∈ os, σ o < (dt dim).den ρ.dv ∧ ν o = σ o :=
      fun o h' => hl o (List.mem_append_left _ h')
    rw [exDen_append, wS_den ρ ν _ σ i [] os hi ho, exDen_cons, exDen_nil, den_zero, ofQ_den]
    simp only [val, List.map_cons, List.map_nil, bodyOf, List.prod_cons, List.prod_nil, mul_one,
      wZeros_den ρ ν _ σ os ho, delV_zero _ _ _ _ _ hi, hdim, tW_sF _ _ _ hi.1, List.length_map]
    push_cast
    split_ifs <;> ring
  | I =>
    rcases os with _ | ⟨o, _ | _⟩ <;> rcases is with _ | ⟨i, _ | _⟩ <;>
      simp only [trNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨ho, hl'⟩ := legs_cons hl
    obtain ⟨hi, -⟩ := legs_cons hl'
    simp only [exDen_cons, exDen_nil, add_zero, den_zero, ofQ_den, bodyOf, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, delV_lt _ _ _ _ _ _ ho hi, val, tI,
      hdim]
    by_cases h2 : σ o = σ i <;> simp [h2, ho.1, hi.1]
  | B => simp [bsKind] at hk
  | S => simp [bsKind] at hk
  | ZP dx dy c =>
    exact val_trP E ρ dt pt rl s ⟨.ZP dx dy c, os, is, dim, ph⟩ e ⟨hdim, hpos, hph, hsupp, hcp⟩
      rfl σ ν (fun p hp => (hl p.1 (List.of_mem_zip hp).1).2) h
  | _ => simp [trNode] at h

theorem mem_zip_map {α β : Type} (f : α → β) : ∀ (ls : List α) (x : α), x ∈ ls →
    (x, f x) ∈ ls.zip (ls.map f)
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · exact List.mem_cons_of_mem _ (mem_zip_map f ys x h')

theorem bs_delta (s t k a b : ℕ) (hk : k < s * t) (ha : a < s) (hb : b < t) :
    (((s * t : ℕ) : ℤ) ∣ (k : ℤ) - (t : ℤ) * a - b) ↔ k = a * t + b := by
  constructor
  · intro h
    have h1 : t * a + b < s * t := by nlinarith
    have hz : (k : ℤ) - (t : ℤ) * a - b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h
      rw [abs_lt]; push_cast; constructor <;> nlinarith
    have : (k : ℤ) = (a * t + b : ℕ) := by push_cast; linarith
    exact_mod_cast this
  · intro h; subst h; push_cast; simp [mul_comm]

theorem om_eq_pow (S T : ℕ) (hT : 0 < T) : om S = om (S * T) ^ T := by
  unfold om
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp

/-- The binder over a symbolic second dimension as a character sum. -/
theorem bsSym_den (ρ : Val) (Ds Dt : DMon) (k a b s : ℕ) (ν : ℕ → ℤ) (K A B : ℕ)
    (hK : K < (DMon.mul Ds Dt).den ρ.dv) (hA : A < Ds.den ρ.dv) (hB : B < Dt.den ρ.dv)
    (hk : ν k = K) (ha : ν a = A) (hb : ν b = B) (hsk : k ≠ s) (hsa : a ≠ s) (hsb : b ≠ s) :
    exDen ρ ν [⟨CMon.rtD (DMon.mul Ds Dt) (-2), [(s, DMon.mul Ds Dt)], [],
      [(DMon.mul Ds Dt, ipMul (ipV s) (ipSub (ipV k) (ipV b))),
        (Ds, ipMul (ipC (-1)) (ipMul (ipV s) (ipV a)))]⟩] =
      tB (Ds.den ρ.dv) (Dt.den ρ.dv) K A B := by
  have hN : (DMon.mul Ds Dt).den ρ.dv = Ds.den ρ.dv * Dt.den ρ.dv := DMon.den_mul _ _ _
  set S := Ds.den ρ.dv
  set T := Dt.den ρ.dv
  have hS : 0 < S := by omega
  have hT : 0 < T := by omega
  have hST : 0 < S * T := Nat.mul_pos hS hT
  have hc : 0 < (DMon.mul Ds Dt).c := by
    rcases Nat.eq_zero_or_pos (DMon.mul Ds Dt).c with h0 | h0
    · have : (DMon.mul Ds Dt).den ρ.dv = 0 := by simp [DMon.den, h0]
      omega
    · exact h0
  rw [exDen_cons, exDen_nil, add_zero]
  unfold STm.den
  simp only [sumsV, body, List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons,
    mul_one, phV, ipDen_mul, ipDen_sub, ipDen_V, ipDen_C, Function.update_apply, hsk, hsa, hsb,
    if_false, if_true, hk, ha, hb, rtD_den ρ _ hc, hN]
  have hz : om (S * T) ≠ 0 := om_ne_zero _ hST
  have hconv : ∀ j ∈ range (S * T), om (S * T) ^ ((j : ℤ) * ((K : ℤ) - B)) *
      om S ^ (-1 * ((j : ℤ) * A)) =
      om (S * T) ^ ((j : ℤ) * ((K : ℤ) - T * A - B) + 0) := by
    intro j _
    rw [om_eq_pow S T hT, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hz]
    congr 1
    ring
  rw [Finset.sum_congr rfl hconv, sum_om_lin _ hST, zpow_zero, one_mul]
  have hr : rt (S * T) ^ (-2 : ℤ) * ((S * T : ℕ) : ℂ) = 1 := by
    rw [zpow_neg, ← rt_sq' (S * T), zpow_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero _ (rt_ne _ hST))
  have hd := bs_delta S T K A B (by omega) hA hB
  unfold tB
  split_ifs with h1 h2 h2
  · rw [hr]
  · exact absurd ⟨hA, hB, hd.1 h1⟩ h2
  · exact absurd (hd.2 h2.2.2) h1
  · simp

theorem val_trB (E : Env) (ρ : Val) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon))
    (rl : ℕ → DMon × List ℤ) (s : ℕ) (n : Node) (e : List STm) (hn : NodeOK E ρ dt pt rl n)
    (hk : bsKind n.kind = true) (hph : E.dimv n.ph = (dt n.ph).den ρ.dv) (σ : ℕ → ℕ) (ν : ℕ → ℤ)
    (hl : ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), σ p.1 < p.2.den ρ.dv ∧ ν p.1 = σ p.1)
    (hs : s ∉ n.outs ++ n.ins) (h : trNode dt pt rl s n = some e) : val E σ n = exDen ρ ν e := by
  obtain ⟨kind, os, is, dim, ph⟩ := n
  obtain ⟨hdim, -, -, -, -⟩ := hn
  simp only at hdim hph hl hk hs ⊢
  have key : ∀ k a b : ℕ, bsTerm (dt dim) (dt ph) k a b s = some e →
      σ k < (DMon.mul (dt dim) (dt ph)).den ρ.dv ∧ ν k = σ k →
      σ a < (dt dim).den ρ.dv ∧ ν a = σ a → σ b < (dt ph).den ρ.dv ∧ ν b = σ b →
      k ≠ s → a ≠ s → b ≠ s →
      tB (E.dimv dim) (E.dimv ph) (σ k) (σ a) (σ b) = exDen ρ ν e := by
    intro k a b hb hk' ha' hb' hks has hbs
    unfold bsTerm at hb
    split_ifs at hb with he
    swap
    · simp only [Option.some.injEq] at hb
      subst hb
      rw [bsSym_den ρ _ _ k a b s ν _ _ _ hk'.1 ha'.1 hb'.1 hk'.2 ha'.2 hb'.2 hks has hbs, hdim, hph]
    simp only [Option.some.injEq] at hb
    subst hb
    have hc : (dt ph).den ρ.dv = (dt ph).c := by simp [DMon.den, he, npow]
    rw [DMon.den_mul] at hk'
    rw [exDen_cons, exDen_nil, add_zero, den_zero, ofQ_den]
    simp only [bodyOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      delV, DMon.den_mul, ipDen_sub, ipDen_mul, ipDen_C, ipDen_V, hk'.2, ha'.2, hb'.2, tB, hdim,
      hph, Rat.cast_one, one_mul]
    rw [← hc]
    by_cases hx : σ k = σ a * (dt ph).den ρ.dv + σ b
    · rw [if_pos ((bs_delta _ _ _ _ _ hk'.1 ha'.1 hb'.1).2 hx), if_pos ⟨ha'.1, hb'.1, hx⟩]
    · rw [if_neg (fun h' => hx ((bs_delta _ _ _ _ _ hk'.1 ha'.1 hb'.1).1 h')),
        if_neg (fun h' => hx h'.2.2)]
  cases kind <;> simp [bsKind] at hk
  · rcases os with _ | ⟨k, _ | _⟩ <;> rcases is with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [trNode, reduceCtorEq] at h
    simp only [val, List.map_cons, List.map_nil]
    exact key k a b h (hl (k, DMon.mul (dt dim) (dt ph)) (by simp [legDMs]))
      (hl (a, dt dim) (by simp [legDMs])) (hl (b, dt ph) (by simp [legDMs]))
      (fun e => hs (by simp [e])) (fun e => hs (by simp [e])) (fun e => hs (by simp [e]))
  · rcases os with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rcases is with _ | ⟨k, _ | _⟩ <;>
      simp only [trNode, reduceCtorEq] at h
    simp only [val, List.map_cons, List.map_nil]
    exact key k a b h (hl (k, DMon.mul (dt dim) (dt ph)) (by simp [legDMs]))
      (hl (a, dt dim) (by simp [legDMs])) (hl (b, dt ph) (by simp [legDMs]))
      (fun e => hs (by simp [e])) (fun e => hs (by simp [e])) (fun e => hs (by simp [e]))

theorem val_trG (E : Env) (ρ : Val) (hρ : ρ.OK) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon))
    (rl : ℕ → DMon × List ℤ) (s : ℕ) (n : Node) (e : List STm) (hn : NodeOK E ρ dt pt rl n)
    (hph : bsKind n.kind = true → E.dimv n.ph = (dt n.ph).den ρ.dv) (σ : ℕ → ℕ) (ν : ℕ → ℤ)
    (hs : s ∉ n.outs ++ n.ins)
    (hl : ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), σ p.1 < p.2.den ρ.dv ∧ ν p.1 = σ p.1)
    (h : trNode dt pt rl s n = some e) : val E σ n = exDen ρ ν e := by
  cases hk : bsKind n.kind
  · cases hz : zpKind n.kind
    · refine val_tr E ρ hρ dt pt rl s n e hn hk σ ν hs (fun l hl' => ?_) h
      have hd : legDMs dt n = (n.outs ++ n.ins).map fun _ => dt n.dim := by
        obtain ⟨kind, os, is, dim, ph⟩ := n
        cases kind <;> simp [bsKind, zpKind] at hk hz <;> simp [legDMs]
      have := hl _ (hd ▸ mem_zip_map (fun _ => dt n.dim) _ l hl')
      rw [hn.dim]
      exact this
    · exact val_trP E ρ dt pt rl s n e hn hz σ ν (fun p hp => (hl p hp).2) h
  · exact val_trB E ρ dt pt rl s n e hn hk (hph hk) σ ν hl hs h

/-! ## Networks -/

/-- The product of two expressions. -/
def exMul (a b : List STm) : List STm := a.flatMap fun s => b.map fun t => STm.mul s t

/-- Every pair of terms multiplies without capture. -/
def exMulOK (a b : List STm) : Bool := a.all fun s => b.all fun t => mulOK s t

theorem exDen_mul (ρ : Val) (hρ : ρ.OK) (a b : List STm) (h : exMulOK a b = true) (ν : ℕ → ℤ) :
    exDen ρ ν (exMul a b) = exDen ρ ν a * exDen ρ ν b := by
  induction a with
  | nil => simp [exMul, exDen]
  | cons s a ih =>
    simp only [exMulOK, List.all_cons, Bool.and_eq_true] at h
    simp only [exMul, List.flatMap_cons] at ih ⊢
    rw [exDen_append, ih h.2, exDen_cons, add_mul]
    congr 1
    have hb := h.1
    clear ih h
    induction b with
    | nil => simp [exDen]
    | cons t b ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hb
      rw [List.map_cons, exDen_cons, exDen_cons, ih hb.2, STm.den_mul ρ hρ s t hb.1 ν]; ring

/-- A label's dimension monomial. -/
def labDM (dt : ℕ → DMon) (labs : List (ℕ × ℕ)) (l : ℕ) : DMon := dt ((labs.lookup l).getD 0)

/-- The sums over the labels `ls`. -/
def labSums (dt : ℕ → DMon) (labs : List (ℕ × ℕ)) (ls : List ℕ) : List (ℕ × DMon) :=
  ls.map fun l => (l, labDM dt labs l)

/-- Every term summed over `S` first. -/
def exSums (S : List (ℕ × DMon)) (e : List STm) : List STm :=
  e.map fun t => { t with sums := S ++ t.sums }

theorem exDen_sums (ρ : Val) (S : List (ℕ × DMon)) (e : List STm) (ν : ℕ → ℤ) :
    exDen ρ ν (exSums S e) = sumsV ρ.dv S (fun ν' => exDen ρ ν' e) ν := by
  have h1 : ∀ t : STm, STm.den ρ ν { t with sums := S ++ t.sums } =
      sumsV ρ.dv S (fun ν' => t.den ρ ν') ν := by
    intro t
    unfold STm.den
    rw [show body ρ.dv { t with sums := S ++ t.sums } = body ρ.dv t from rfl, sumsV_append,
      ← sumsV_mul_left]
  unfold exDen exSums
  rw [List.map_map]
  simp only [Function.comp_def, h1]
  have := sumsV_lsum ρ.dv S (e.map fun t => fun ν' => t.den ρ ν') ν
  simp only [List.map_map, Function.comp_def] at this
  rw [← this]

theorem sumOver_sumsV (ρ : Val) (D : ℕ → ℕ) (dm : ℕ → DMon) (ls : List ℕ)
    (hD : ∀ l ∈ ls, D l = (dm l).den ρ.dv) (f : (ℕ → ℕ) → ℂ) (g : (ℕ → ℤ) → ℂ) (σ : ℕ → ℕ)
    (hfg : ∀ τ : ℕ → ℕ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) →
      f τ = g (fun x => (τ x : ℤ))) :
    sumOver D ls f σ = sumsV ρ.dv (ls.map fun l => (l, dm l)) g (fun x => (σ x : ℤ)) := by
  induction ls generalizing σ with
  | nil => exact hfg σ (fun _ _ => rfl) (by simp)
  | cons l ls ih =>
    simp only [sumOver, List.map_cons, sumsV]
    rw [← hD l List.mem_cons_self]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcast : Function.update (fun x => (σ x : ℤ)) l (j : ℤ) =
        fun x => ((Function.update σ l j x : ℕ) : ℤ) := by
      funext x; by_cases hx : x = l
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    rw [hcast]
    refine ih (fun x hx => hD x (List.mem_cons_of_mem _ hx)) _ fun τ hτ hr => hfg τ ?_ ?_
    · intro x hx
      rw [hτ x (fun h' => hx (List.mem_cons_of_mem _ h'))]
      exact Function.update_of_ne (fun (h' : x = l) => hx (h' ▸ List.mem_cons_self)) _ _
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · by_cases hm : x ∈ ls
        · exact hr x hm
        · rw [hτ x hm, Function.update_self]; exact Finset.mem_range.1 hj
      · exact hr x hx'

/-- A node's tables are usable: positive constant, stored phases below the floors (a compact
table `q`: `cpN q` at most the floor). -/
def nodeChk (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (n : Node) : Bool :=
  (dt n.dim).c != 0 && match cpData (rl n.ph) with
    | some q => decide (cpN q ≤ (dt n.dim).den (flv fl))
    | none => (pt n.ph).all fun p => decide (p.1 < (dt n.dim).den (flv fl))

theorem nodeChk_supp (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon))
    (rl : ℕ → DMon × List ℤ) (hT : CpOK pt rl) (n : Node) (h : nodeChk fl dt pt rl n = true) :
    (dt n.dim).c ≠ 0 ∧ ∀ p ∈ pt n.ph, p.1 < (dt n.dim).den (flv fl) := by
  unfold nodeChk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun p hp => ?_⟩
  have h2 := h.2
  split at h2
  · next q hq =>
    rw [hT n.ph q hq] at hp
    exact lt_of_lt_of_le (cpRow_fst_lt _ q p hp) (of_decide_eq_true h2)
  · exact of_decide_eq_true (List.all_eq_true.1 h2 p hp)

/-- The network's labels fit the translation. -/
def netChk (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (N : Net) : Bool :=
  (N.nodes.all fun n => nodeChk fl dt pt rl n && IX.contains n.dim &&
    (!bsKind n.kind || IX.contains n.ph) &&
    ((n.outs ++ n.ins).all fun l => decide (l < OFF) && (N.bnd.contains l || N.int.contains l) &&
      IX.contains ((labs.lookup l).getD 0)) &&
    ((n.outs ++ n.ins).zip (legDMs dt n)).all fun p => labDM dt labs p.1 == p.2) &&
  N.int.all fun l => IX.contains ((labs.lookup l).getD 0)

theorem netChk_ok (E : Env) (ρ : Val) (fl : List ℕ) (hfl : FloorOK fl ρ) (dt : ℕ → DMon)
    (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ)) (IX : List ℕ)
    (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N : Net) (hc : netChk fl dt pt rl labs IX N = true) :
    (∀ n ∈ N.nodes, NodeOK E ρ dt pt rl n ∧
      (bsKind n.kind = true → E.dimv n.ph = (dt n.ph).den ρ.dv) ∧
      (∀ l ∈ n.outs ++ n.ins, l < OFF ∧ (l ∈ N.bnd ∨ l ∈ N.int)) ∧
      ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), labDim E p.1 = p.2.den ρ.dv) ∧
    ∀ l ∈ N.int, labDim E l = (labDM dt labs l).den ρ.dv := by
  have hlab : ∀ l, (labs.lookup l).getD 0 ∈ IX → labDim E l = (labDM dt labs l).den ρ.dv :=
    fun l hl => by simp only [labDim, labDM, hL]; exact hE _ hl
  simp only [netChk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
  obtain ⟨hc, hci⟩ := hc
  refine ⟨fun n hn => ?_, fun l hl => hlab l (hci l hl)⟩
  obtain ⟨⟨⟨⟨hnc, hnix⟩, hbs⟩, hlegs⟩, hz⟩ := hc n hn
  replace hnc := nodeChk_supp fl dt pt rl hT n hnc
  refine ⟨⟨hE _ hnix, Nat.pos_of_ne_zero hnc.1, hP _, fun p hp => ?_, hT n.ph⟩, fun hk => ?_,
    fun l hl => ⟨(hlegs l hl).1.1, (hlegs l hl).1.2⟩, fun p hp => ?_⟩
  · exact lt_of_lt_of_le (hnc.2 p hp) (DMon.den_mono _ _ hfl _)
  · rcases hbs with h | h
    · rw [hk] at h; exact absurd h (by decide)
    · exact hE _ h
  · rw [hlab _ (hlegs _ (List.of_mem_zip hp).1).2, hz p hp]

/-- The bit mask with bit `l` set for each label `l` of `ls`. -/
def maskOf (ls : List ℕ) : ℕ := ls.foldr (fun l m => m ||| 2 ^ l) 0

theorem testBit_maskOf : ∀ (ls : List ℕ) (l : ℕ), (maskOf ls).testBit l = ls.contains l
  | [], l => by simp [maskOf]
  | a :: ls, l => by
    show (maskOf ls ||| 2 ^ a).testBit l = _
    rw [Nat.testBit_or, testBit_maskOf ls l, Nat.testBit_two_pow, List.contains_cons]
    by_cases h : a = l
    · subst h; simp
    · simp [h, Ne.symm h]

theorem filter_free (int ls : List ℕ) (m : ℕ) (h : maskOf ls = m) :
    int.filter (fun l => !ls.contains l) = int.filter fun l => !m.testBit l := by
  subst h; simp only [testBit_maskOf]

theorem lookup_getD_zero : ∀ (labs : List (ℕ × ℕ)), (∀ p ∈ labs, p.2 = 0) →
    ∀ l, (labs.lookup l).getD 0 = 0
  | [], _, _ => rfl
  | (a, b) :: t, h, l => by
    have hb : b = 0 := h (a, b) List.mem_cons_self
    have ht := lookup_getD_zero t (fun p hp => h p (List.mem_cons_of_mem _ hp)) l
    unfold List.lookup
    split <;> simp_all

/-- `netChk` for label tables of dimension index `0` throughout, the network's labels read from
the bit mask `mk`. -/
def netChkF (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ)
    (labs : List (ℕ × ℕ)) (IX : List ℕ) (mk : ℕ) (N : Net) : Bool :=
  (labs.all fun p => p.2 == 0) && IX.contains 0 && maskOf (N.bnd ++ N.int) == mk &&
  N.nodes.all fun n => nodeChk fl dt pt rl n && IX.contains n.dim &&
    (!bsKind n.kind || IX.contains n.ph) &&
    ((n.outs ++ n.ins).all fun l => decide (l < OFF) && mk.testBit l) &&
    ((n.outs ++ n.ins).zip (legDMs dt n)).all fun p => dt 0 == p.2

theorem netChkF_ok (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon))
    (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ)) (IX : List ℕ) (mk : ℕ) (N : Net)
    (h : netChkF fl dt pt rl labs IX mk N = true) : netChk fl dt pt rl labs IX N = true := by
  simp only [netChkF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hl, h0⟩, hm⟩, hn⟩ := h
  have hlk := lookup_getD_zero labs hl
  subst hm
  simp only [netChk, labDM, hlk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
  refine ⟨fun n hn' => ?_, fun _ _ => h0⟩
  obtain ⟨⟨⟨⟨hc, hd⟩, hb⟩, hlegs⟩, hz⟩ := hn n hn'
  refine ⟨⟨⟨⟨hc, hd⟩, hb⟩, fun l hl => ⟨⟨(hlegs l hl).1, ?_⟩, h0⟩⟩, hz⟩
  have := (hlegs l hl).2
  rw [testBit_maskOf, List.contains_iff_mem, List.mem_append] at this
  simpa using this

/-- The internal labels `n` reads first, after the labels `pre`. -/
def firstAt (int pre : List ℕ) (n : Node) : List ℕ :=
  int.filter fun l => (n.outs ++ n.ins).contains l && !pre.contains l

/-- The internal labels `ns` reads, after the labels `pre`. -/
def firstOf (int pre : List ℕ) (ns : List Node) : List ℕ :=
  int.filter fun l => (labelsOf ns).contains l && !pre.contains l

/-- The nodes' product, each internal label summed, and the terms normalised, at the first node
reading it; node `i`'s bound variable `OFF + i`. -/
def trNodesB (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (int : List ℕ) : List ℕ → ℕ → List Node → Option (List STm)
  | _, _, [] => some [⟨CMon.ofQ 1, [], [], []⟩]
  | pre, i, n :: ns =>
    match trNode dt pt rl (OFF + i) n,
      trNodesB fl dt pt rl labs int (pre ++ (n.outs ++ n.ins)) (i + 1) ns with
    | some a, some b =>
      if exMulOK a b then
        some (nfEx fl (exSums (labSums dt labs (firstAt int pre n)) (exMul a b)))
      else none
    | _, _ => none

theorem firstOf_perm (int pre : List ℕ) (n : Node) (ns : List Node) :
    (firstOf int pre (n :: ns)).Perm
      (firstAt int pre n ++ firstOf int (pre ++ (n.outs ++ n.ins)) ns) := by
  unfold firstOf firstAt
  have h := List.filter_append_perm (fun l => (n.outs ++ n.ins).contains l && !pre.contains l)
    (int.filter fun l => (labelsOf (n :: ns)).contains l && !pre.contains l)
  rw [List.filter_filter, List.filter_filter] at h
  have hc : ∀ l, (labelsOf (n :: ns)).contains l =
      ((n.outs ++ n.ins).contains l || (labelsOf ns).contains l) := fun l => by
    simp only [labelsOf, List.flatMap_cons, Node.labels]; exact List.contains_append
  refine h.symm.trans (List.Perm.append (List.Perm.of_eq (List.filter_congr fun l _ => ?_))
    (List.Perm.of_eq (List.filter_congr fun l _ => ?_)))
  · rw [hc l]
    generalize (n.outs ++ n.ins).contains l = A
    generalize pre.contains l = B
    generalize (labelsOf ns).contains l = C
    cases A <;> cases B <;> cases C <;> rfl
  · have h2 : (pre ++ (n.outs ++ n.ins)).contains l =
        (pre.contains l || (n.outs ++ n.ins).contains l) := List.contains_append
    rw [hc l, h2]
    generalize (n.outs ++ n.ins).contains l = A
    generalize pre.contains l = B
    generalize (labelsOf ns).contains l = C
    cases A <;> cases B <;> cases C <;> rfl

theorem trNodesB_ok (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ)) (int : List ℕ)
    (hD : ∀ l ∈ int, labDim E l = (labDM dt labs l).den ρ.dv) (ns : List Node)
    (hn : ∀ n ∈ ns, NodeOK E ρ dt pt rl n ∧
      (bsKind n.kind = true → E.dimv n.ph = (dt n.ph).den ρ.dv) ∧ (∀ l ∈ n.outs ++ n.ins, l < OFF) ∧
      ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), labDim E p.1 = p.2.den ρ.dv)
    (pre : List ℕ) (i : ℕ) (e : List STm)
    (h : trNodesB fl dt pt rl labs int pre i ns = some e) (σ : ℕ → ℕ)
    (hσ : ∀ l ∈ labelsOf ns, l ∉ firstOf int pre ns → σ l < labDim E l) :
    sumOver (labDim E) (firstOf int pre ns) (prodVal E ns) σ = exDen ρ (fun x => (σ x : ℤ)) e := by
  induction ns generalizing pre i e σ with
  | nil =>
    simp only [trNodesB, Option.some.injEq] at h
    subst h
    simp [firstOf, labelsOf, sumOver, prodVal, exDen_cons, exDen_nil, den_zero, ofQ_den, bodyOf]
  | cons n ns ih =>
    simp only [trNodesB] at h
    split at h
    · next a b ha hb =>
      split_ifs at h with hok
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hnode, hph, hlt, hdl⟩ := hn n List.mem_cons_self
      have hperm := firstOf_perm int pre n ns
      have hmem : ∀ l, l ∈ firstOf int pre (n :: ns) →
          l ∈ firstAt int pre n ∨ l ∈ firstOf int (pre ++ (n.outs ++ n.ins)) ns := by
        intro l hl; rw [← List.mem_append]; exact hperm.subset hl
      have hS : ∀ x ∈ n.outs ++ n.ins, x ∉ firstOf int (pre ++ (n.outs ++ n.ins)) ns := by
        intro x hx hx'
        have h1 := (List.mem_filter.1 hx').2
        have h2 : (pre ++ (n.outs ++ n.ins)).contains x = true := by simp [hx]
        rw [h2] at h1; simp at h1
      rw [sumOver_perm _ hperm, sumOver_append, nfEx_den ρ hρ fl hfl, exDen_sums]
      unfold labSums
      refine sumOver_sumsV ρ _ _ _ (fun l hl => hD l (List.mem_filter.1 hl).1) _ _ σ
        fun τ hτ hr => ?_
      have hlab : ∀ l ∈ labelsOf (n :: ns), l ∉ firstOf int pre (n :: ns) →
          l ∉ firstAt int pre n → τ l < labDim E l := by
        intro l hl hn' hF
        rw [hτ l hF]; exact hσ l hl hn'
      have hprod : ∀ τ', prodVal E (n :: ns) τ' = val E τ' n * prodVal E ns τ' := fun τ' => by
        simp [prodVal]
      rw [sumOver_congr _ _ _ (fun τ' => val E τ' n * prodVal E ns τ') τ (fun τ' _ _ => hprod τ'),
        sumOver_const_mul _ _ (n.outs ++ n.ins) _ _ (val_reads E n) hS τ]
      rw [ih (fun m hm => hn m (List.mem_cons_of_mem _ hm)) _ _ _ hb τ (fun l hl hl' => by
        by_cases hF : l ∈ firstAt int pre n
        · exact hr l hF
        · refine hlab l (by simp [labelsOf] at hl ⊢; tauto) (fun h' => ?_) hF
          rcases hmem l h' with h1 | h1
          · exact hF h1
          · exact hl' h1)]
      rw [exDen_mul ρ hρ a b hok, ← val_trG E ρ hρ dt pt rl (OFF + i) n a hnode hph τ _
        (fun h' => by have := hlt _ h'; omega) (fun p hp => ⟨?_, rfl⟩) ha]
      have hl : p.1 ∈ n.outs ++ n.ins := (List.of_mem_zip hp).1
      rw [← hdl p hp]
      by_cases hF : p.1 ∈ firstAt int pre n
      · exact hr _ hF
      · refine hlab _ (by simp [labelsOf]; tauto) (fun h' => ?_) hF
        rcases hmem _ h' with h1 | h1
        · exact hF h1
        · exact hS _ hl h1
    · simp at h

/-- The network's entry over its boundary labels. -/
def trNet (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (N : Net) : Option (List STm) :=
  (trNodesB fl dt pt rl labs N.int [] 0 N.nodes).map
    (exSums (labSums dt labs (N.int.filter fun l => !(labelsOf N.nodes).contains l)))

theorem eval_tr (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N : Net) (e : List STm) (hc : netChk fl dt pt rl labs IX N = true)
    (ht : trNet fl dt pt rl labs N = some e) (σ : ℕ → ℕ) (hσ : InRange E N.bnd σ) :
    eval E N σ = exDen ρ (fun x => (σ x : ℤ)) e := by
  unfold trNet at ht
  cases h0 : trNodesB fl dt pt rl labs N.int [] 0 N.nodes with
  | none => rw [h0] at ht; simp at ht
  | some e0 =>
    rw [h0] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [exDen_sums]
    obtain ⟨hc, hci⟩ := netChk_ok E ρ fl hfl dt pt rl labs IX hE hP hT hL N hc
    set rest := N.int.filter fun l => !(labelsOf N.nodes).contains l
    have hfirst : firstOf N.int [] N.nodes = N.int.filter fun l => (labelsOf N.nodes).contains l := by
      unfold firstOf; exact List.filter_congr fun l _ => by simp
    have hperm : N.int.Perm (rest ++ firstOf N.int [] N.nodes) := by
      rw [hfirst]
      exact (List.filter_append_perm _ N.int).symm.trans List.perm_append_comm
    unfold eval labSums
    rw [sumOver_perm _ hperm, sumOver_append]
    refine sumOver_sumsV ρ _ _ _ (fun l hl => hci l (List.mem_filter.1 hl).1) _ _ σ
      fun τ hτ hr => ?_
    refine trNodesB_ok E ρ hρ fl hfl dt pt rl labs N.int hci N.nodes
      (fun n hn => ⟨(hc n hn).1, (hc n hn).2.1, fun l hl => ((hc n hn).2.2.1 l hl).1,
        (hc n hn).2.2.2⟩) [] 0 e0 h0 τ fun l hl hl' => ?_
    obtain ⟨n, hnm, hln⟩ := List.mem_flatMap.1 hl
    have hbi := ((hc n hnm).2.2.1 l hln).2
    have hni : l ∉ N.int := fun hi => hl' (by
      rw [hfirst]; exact List.mem_filter.2 ⟨hi, by simpa using hl⟩)
    have hnr : l ∉ rest := fun h' => hni (List.mem_filter.1 h').1
    rcases hbi with hb | hi
    · rw [hτ l hnr]; exact hσ l hb
    · exact absurd hi hni

/-! ## The equality -/

/-- Every term negated. -/
def exNeg (e : List STm) : List STm := e.map fun t => withQ t (-t.c.q)

theorem exDen_neg (ρ : Val) (ν : ℕ → ℤ) (e : List STm) : exDen ρ ν (exNeg e) = -exDen ρ ν e := by
  induction e with
  | nil => simp [exNeg, exDen]
  | cons t e ih =>
    simp only [exNeg, List.map_cons] at ih ⊢
    rw [exDen_cons, exDen_cons, ih, den_withQ, den_self ρ ν t]; push_cast; ring

/-- Every term a constant: no sums, no deltas, roots of unity of constant exponent. -/
def exConst (e : List STm) : Bool := e.all fun t => t.sums.isEmpty && t.dels.isEmpty && (tmVars t).isEmpty

theorem exDen_const (ρ : Val) (e : List STm) (h : exConst e = true) (ν ν' : ℕ → ℤ) :
    exDen ρ ν e = exDen ρ ν' e := by
  induction e with
  | nil => rfl
  | cons t e ih =>
    simp only [exConst, List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h ih
    rw [exDen_cons, exDen_cons, ih h.2]
    obtain ⟨⟨h1, _⟩, h3⟩ := h.1
    unfold STm.den
    rw [h1]
    simp only [sumsV]
    rw [body_reads ρ.dv t ν ν' fun x hx => by simp [h3] at hx]

/-- The product of the nodes' entries, node `i`'s bound variable `OFF + i`, unnormalised. -/
def trNodesF (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) : ℕ → List Node → Option (List STm)
  | _, [] => some [⟨CMon.ofQ 1, [], [], []⟩]
  | i, n :: ns =>
    match trNode dt pt rl (OFF + i) n, trNodesF dt pt rl (i + 1) ns with
    | some a, some b => if exMulOK a b then some (exMul a b) else none
    | _, _ => none

theorem trNodesF_ok (E : Env) (ρ : Val) (hρ : ρ.OK) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ)
    (σ : ℕ → ℕ) (ν : ℕ → ℤ) (ns : List Node) (i : ℕ) (e : List STm)
    (hn : ∀ n ∈ ns, NodeOK E ρ dt pt rl n ∧
      (bsKind n.kind = true → E.dimv n.ph = (dt n.ph).den ρ.dv) ∧ (∀ l ∈ n.outs ++ n.ins, l < OFF) ∧
      ∀ p ∈ (n.outs ++ n.ins).zip (legDMs dt n), σ p.1 < p.2.den ρ.dv ∧ ν p.1 = σ p.1)
    (h : trNodesF dt pt rl i ns = some e) : prodVal E ns σ = exDen ρ ν e := by
  induction ns generalizing i e with
  | nil =>
    simp only [trNodesF, Option.some.injEq] at h
    subst h
    simp [prodVal, exDen_cons, exDen_nil, den_zero, ofQ_den, bodyOf]
  | cons n ns ih =>
    simp only [trNodesF] at h
    split at h
    · next a b ha hb =>
      split_ifs at h with hok
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hnode, hph, hlt, hlegs⟩ := hn n List.mem_cons_self
      rw [exDen_mul ρ hρ a b hok, ← ih (i + 1) b (fun m hm => hn m (List.mem_cons_of_mem _ hm)) hb,
        ← val_trG E ρ hρ dt pt rl (OFF + i) n a hnode hph σ ν (fun h' => by
          have := hlt _ h'; omega) hlegs ha]
      simp [prodVal]
    · simp at h

/-- The network's entry over its boundary labels, every label summed last. -/
def trNetF (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ)) (N : Net) :
    Option (List STm) :=
  (trNodesF dt pt rl 0 N.nodes).map (exSums (labSums dt labs N.int))

theorem eval_trF (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N : Net) (e : List STm) (hc : netChk fl dt pt rl labs IX N = true)
    (ht : trNetF dt pt rl labs N = some e) (σ : ℕ → ℕ) (hσ : InRange E N.bnd σ) :
    eval E N σ = exDen ρ (fun x => (σ x : ℤ)) e := by
  unfold trNetF at ht
  cases h0 : trNodesF dt pt rl 0 N.nodes with
  | none => rw [h0] at ht; simp at ht
  | some e0 =>
    rw [h0] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [exDen_sums]
    obtain ⟨hc, hci⟩ := netChk_ok E ρ fl hfl dt pt rl labs IX hE hP hT hL N hc
    unfold eval labSums
    refine sumOver_sumsV ρ _ _ _ hci _ _ σ fun τ hτ hr => ?_
    refine trNodesF_ok E ρ hρ dt pt rl τ _ N.nodes 0 e0 (fun n hn => ?_) h0
    obtain ⟨hnode, hph, hlegs, hdl⟩ := hc n hn
    refine ⟨hnode, hph, fun l hl => (hlegs l hl).1, fun p hp => ⟨?_, rfl⟩⟩
    rw [← hdl p hp]
    rcases (hlegs _ (List.of_mem_zip hp).1).2 with hb | hi
    · by_cases hm : p.1 ∈ N.int
      · exact hr _ hm
      · rw [hτ _ hm]; exact hσ _ hb
    · exact hr _ hi

/-- Both networks translate by `tr` and the scaled difference normalises to nothing. -/
def checkWith (tr : Net → Option (List STm)) (fl : List ℕ) (N0 N1 : Net) (S0 S1 : List STm) :
    Bool :=
  match tr N0, tr N1 with
  | some e0, some e1 => exMulOK S0 e0 && exMulOK (exNeg S1) e1 &&
      (nfEx fl (exMul S0 e0 ++ exMul (exNeg S1) e1)).isEmpty
  | _, _ => false

/-- The check `equal_sym` reads: the labels fit, and the normal form of the scaled difference,
labels summed where first read or else summed last, is empty. -/
def symCheck (fl : List ℕ) (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (N0 N1 : Net) (S0 S1 : List STm) : Bool :=
  N0.bnd.isPerm N1.bnd && netChk fl dt pt rl labs IX N0 && netChk fl dt pt rl labs IX N1 && exConst S0 &&
    exConst S1 && (checkWith (trNet fl dt pt rl labs) fl N0 N1 S0 S1 ||
      checkWith (trNetF dt pt rl labs) fl N0 N1 S0 S1)

theorem equal_of_check (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (tr : Net → Option (List STm)) (N0 N1 : Net) (S0 S1 : List STm) (s0 s1 : ℂ)
    (htr0 : ∀ e, tr N0 = some e → ∀ σ, InRange E N0.bnd σ → eval E N0 σ = exDen ρ (fun x => (σ x : ℤ)) e)
    (htr1 : ∀ e, tr N1 = some e → ∀ σ, InRange E N1.bnd σ → eval E N1 σ = exDen ρ (fun x => (σ x : ℤ)) e)
    (hp : N0.bnd.Perm N1.bnd) (hk0 : exConst S0 = true) (hk1 : exConst S1 = true)
    (hs0 : s0 = exDen ρ (fun _ => 0) S0) (hs1 : s1 = exDen ρ (fun _ => 0) S1)
    (h : checkWith tr fl N0 N1 S0 S1 = true) : Equal E s0 N0 s1 N1 := by
  unfold checkWith at h
  split at h
  · next e0 e1 ht0 ht1 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hm0, hm1⟩, hnf⟩ := h
    refine ⟨hp, fun σ hσ => ?_⟩
    set ν : ℕ → ℤ := fun x => (σ x : ℤ)
    have hz := nfEx_zero ρ hρ fl hfl _ hnf ν
    rw [exDen_append, exDen_mul ρ hρ _ _ hm0, exDen_mul ρ hρ _ _ hm1, exDen_neg,
      ← htr0 e0 ht0 σ hσ, ← htr1 e1 ht1 σ (hσ.perm hp),
      exDen_const ρ S0 hk0 ν (fun _ => 0), exDen_const ρ S1 hk1 ν (fun _ => 0), ← hs0,
      ← hs1] at hz
    linear_combination hz
  · simp at h

theorem equal_sym (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N0 N1 : Net) (S0 S1 : List STm) (s0 s1 : ℂ)
    (hs0 : s0 = exDen ρ (fun _ => 0) S0) (hs1 : s1 = exDen ρ (fun _ => 0) S1)
    (h : symCheck fl dt pt rl labs IX N0 N1 S0 S1 = true) : Equal E s0 N0 s1 N1 := by
  unfold symCheck at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hperm, hc0⟩, hc1⟩, hk0⟩, hk1⟩, hrest⟩ := h
  have hp : N0.bnd.Perm N1.bnd := List.isPerm_iff.1 hperm
  rcases hrest with hb | hf
  · exact equal_of_check E ρ hρ fl hfl _ N0 N1 S0 S1 s0 s1
      (fun e ht σ hσ => eval_tr E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N0 e hc0 ht σ hσ)
      (fun e ht σ hσ => eval_tr E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N1 e hc1 ht σ hσ)
      hp hk0 hk1 hs0 hs1 hb
  · exact equal_of_check E ρ hρ fl hfl _ N0 N1 S0 S1 s0 s1
      (fun e ht σ hσ => eval_trF E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N0 e hc0 ht σ hσ)
      (fun e ht σ hσ => eval_trF E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N1 e hc1 ht σ hσ)
      hp hk0 hk1 hs0 hs1 hf

/-! ## Phases and atoms -/

theorem ex_zpow' (g : ℝ) (z : ℤ) : ex g ^ z = ex (z * g) := by
  unfold ex; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

/-- `Σ_j ks_j g_j`. -/
noncomputable def lin (ks : List ℤ) (gs : List ℝ) : ℝ :=
  (List.zipWith (fun (z : ℤ) (g : ℝ) => (z : ℝ) * g) ks gs).sum

theorem zpw_ex (gs : List ℝ) (ks : List ℤ) (k : ℕ) :
    zpw (fun j => ex (gs.getD j 0)) k ks = ex (lin ks (gs.drop k)) := by
  induction ks generalizing k with
  | nil => simp [zpw, ex_zero, lin]
  | cons z ks ih =>
    simp only [zpw, ih]
    cases h : gs.drop k with
    | nil =>
      have : gs.length ≤ k := by simpa using h
      have h2 : gs.drop (k + 1) = [] := by simp; omega
      rw [h2, List.getD_eq_default _ _ (by omega)]
      simp [ex_zero, lin]
    | cons g rest =>
      have hg : gs.getD k 0 = g := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
      have h2 : gs.drop (k + 1) = rest := by
        rw [← List.drop_drop, h]; rfl
      rw [hg, h2, ex_zpow', ← ex_add]
      simp [lin]

theorem phC_den (ρ : Val) (gs : List ℝ) (hg : ∀ j, ρ.atom j = ex (gs.getD j 0)) (q : ℚ)
    (ks : List ℤ) (θ : ℝ) (hθ : θ = q + lin ks gs) :
    (phC q ks).den ρ = ex θ := by
  have hr := rnorm_den 1 q
  have hz : zpw ρ.atom 0 (ztrim ks) = zpw (fun j => ex (gs.getD j 0)) 0 ks := by
    rw [zpw_ztrim]; congr 1; funext j; exact hg j
  simp only [phC, CMon.den, zpw, List.map_nil, List.prod_nil, mul_one, hz, zpw_ex, List.drop_zero]
  rw [hr, hθ, ex_add]; push_cast; ring

theorem phC_den_int (ρ : Val) (gs : List ℝ) (hg : ∀ j, ρ.atom j = ex (gs.getD j 0)) (q : ℚ)
    (ks : List ℤ) (θ : ℝ) (hθ : ∃ z : ℤ, θ = q + lin ks gs + z) :
    (phC q ks).den ρ = ex θ := by
  obtain ⟨z, hz⟩ := hθ
  rw [phC_den ρ gs hg q ks (q + lin ks gs) rfl, hz, ex_int]

/-- A phase rule `θ k = p(k) / D`, zero at index `0`, as root-of-unity factors. -/
theorem rule_ex (ρ : Val) (D : DMon) (cs : List ℤ) (θ : ℕ → ℝ)
    (hθ : ∀ k : ℕ, θ k = (rEv (k : ℤ) cs : ℝ) / (D.den ρ.dv : ℝ)) (h0 : rEv 0 cs = 0) (j : ℕ) :
    ex (if j = 0 then 0 else θ j) = rV ρ (D, cs) j := by
  unfold rV
  split_ifs with hj
  · subst hj; simp [h0, ex_zero]
  · rw [hθ, om_zpow_ex]; congr 1; push_cast; ring

/-- `D ^ k`. -/
def dP (D : DMon) (k : ℤ) : CMon := CMon.rtD D (2 * k)

theorem dP_den (ρ : Val) (D : DMon) (hc : 0 < D.c) (k : ℤ) :
    (dP D k).den ρ = ((D.den ρ.dv : ℕ) : ℂ) ^ k := by
  rw [dP, rtD_den ρ D hc, zpow_mul, zpow_ofNat, rt_sq']

end ArchytasZX.Sym
