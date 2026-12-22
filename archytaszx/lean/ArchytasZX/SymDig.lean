/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymCarry
import ArchytasZX.Cyclo

/-!
# Dimension variables and symbolic-modulus steps

The index variable `dvar i` holds the value of dimension symbol `i`, so a polynomial may carry
dimension-monomial coefficients. Each step of `dgRun` keeps an expression's value wherever the
dimension variables hold their symbols and the labels of `R` lie in range: `pin` sums a bound
variable out at the delta `[D ∣ ±x + b]` with `∓b` a variable of range `D`; `comb` adds a
multiple of one delta to another of the same modulus; `merge` writes `ω_M^p` as
`ω_{M d_i}^(d_i p)`; `pchar` sums `x < M` out of roots of unity `ω_{M d_i}^(x A + B)` when a
delta `[d_i ∣ R]` has `d_i ∣ A - R` (`Σ_x ω_{M d_i}^(x A) = M [M d_i ∣ A]`); `dsplit` writes
`[M d_i ∣ d_i A + B]` with `|B| < d_i` as `[d_i ∣ B] [M ∣ A]`; `impl` adds `[d_i ∣ B]` beside
`[M d_i ∣ d_i A + B]`; `par` sums a bit `x` out at `[2 ∣ ±x + c + Σ ±y]` over bits `y` by
`x := c ⊕ y₁ ⊕ ⋯` (`parP`); `bpin` sums `x < D` out at `[D ∣ ±x + b]` by `x := ∓b` when `∓b`
lies in `[0, D)` (`posB`); `idem` writes `y²` as `y` for bits; `lower` writes the monomials
reading `x` of `ω_M^p`, multiples of `g ∣ M`, as `ω_{M/g}`; `raise` moves `ω_A^p` into
`ω_B^q` for constant `A ∣ B`; `dsub` substitutes a bit `u` of `[2 ∣ ±u + c + Σ ±y]` by
`c ⊕ y₁ ⊕ ⋯` in every factor, the delta kept; `bsum` sums a bit out of roots of unity of
modulus `2`, `4`, `8` (`bsumTm`); `rad` writes the constant square roots of the coefficient as
`s √m`; `nf` is `nfEx`.
-/

namespace ArchytasZX.Sym

open Complex Finset

/-! ## Dimension variables -/

/-- The first dimension variable. -/
def DV0 : ℕ := 3000000

/-- The index variable of dimension symbol `i`. -/
def dvar (i : ℕ) : ℕ := DV0 + i

/-- The monomial `d_i`. -/
def unitD (i : ℕ) : DMon := ⟨1, List.replicate i 0 ++ [1]⟩

theorem npow_unit (f : ℕ → ℕ) (k i : ℕ) : npow f k (List.replicate i 0 ++ [1]) = f (k + i) := by
  induction i generalizing k with
  | zero => simp [npow]
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, npow, ih]
    simp only [pow_zero, one_mul]
    congr 1; omega

theorem unitD_den (dv : ℕ → ℕ) (i : ℕ) : (unitD i).den dv = dv i := by
  simp [DMon.den, unitD, npow_unit]

/-- Each dimension variable holds its symbol. -/
def DimsOK (dv : ℕ → ℕ) (ν : ℕ → ℤ) : Prop := ∀ i, ν (dvar i) = dv i

/-- The valuation `ν` below `DV0`, the symbols from `DV0` on. -/
def withDims (dv : ℕ → ℕ) (ν : ℕ → ℤ) : ℕ → ℤ := fun x => if x < DV0 then ν x else dv (x - DV0)

theorem withDims_ok (dv : ℕ → ℕ) (ν : ℕ → ℤ) : DimsOK dv (withDims dv ν) := by
  intro i
  simp [withDims, dvar]

/-! ## Products over lists -/

theorem prodSet_mul (l : List ℂ) (j : ℕ) (hj : j < l.length) (a w : ℂ) (h : l[j] = a * w) :
    (l.set j a).prod * w = l.prod := by
  have h1 := List.prod_set l j a
  have h2 := List.prod_set l j l[j]
  rw [List.set_getElem_self] at h2
  rw [h1, if_pos hj]
  conv_rhs => rw [h2, if_pos hj, h]
  ring

theorem map_set_prod (v : Fac → ℂ) (l : List Fac) (j : ℕ) (hj : j < l.length) (a : Fac) (w : ℂ)
    (h : v l[j] = v a * w) : ((l.set j a).map v).prod * w = (l.map v).prod := by
  rw [List.map_set]
  exact prodSet_mul _ j (by simpa using hj) _ _ (by simpa using h)

/-! ## Sums under an invariant -/

theorem sumsV_congr_P (dv : ℕ → ℕ) (P : (ℕ → ℤ) → Prop) : ∀ (s R : List (ℕ × DMon))
    (f g : (ℕ → ℤ) → ℂ) (ν : ℕ → ℤ),
    (∀ p ∈ R, p.1 ∈ s.map (·.1) → p ∈ s ∧ (s.map (·.1)).count p.1 = 1) →
    (∀ p ∈ R, p.1 ∉ s.map (·.1) → 0 ≤ ν p.1 ∧ ν p.1 < ((p.2.den dv : ℕ) : ℤ)) →
    (∀ q ∈ s, ∀ ν' (j : ℤ), P ν' → P (Function.update ν' q.1 j)) → P ν →
    (∀ ν', P ν' → InR dv R ν' → f ν' = g ν') → sumsV dv s f ν = sumsV dv s g ν
  | [], R, f, g, ν, _, hout, _, hν, hfg => hfg ν hν fun p hp => hout p hp (by simp)
  | q :: s, R, f, g, ν, hin, hout, hP, hν, hfg => by
    simp only [sumsV]
    refine Finset.sum_congr rfl fun j hj => sumsV_congr_P dv P s R f g _ ?_ ?_
      (fun q' hq' => hP q' (List.mem_cons_of_mem _ hq')) (hP q List.mem_cons_self _ _ hν) hfg
    · intro p hp hps
      obtain ⟨hmem, hc⟩ := hin p hp (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hps)
      have hpos : 0 < (s.map (·.1)).count p.1 := List.count_pos_iff.2 hps
      have hne : p.1 ≠ q.1 := by
        intro e
        rw [List.map_cons, List.count_cons, e] at hc
        simp only [beq_self_eq_true, ite_true] at hc
        rw [e] at hpos
        omega
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.1 hmem with e | h
        · exact absurd (by rw [e]) hne
        · exact h
      · rw [List.map_cons, List.count_cons] at hc
        simpa [Ne.symm hne] using hc
    · intro p hp hps
      by_cases e : p.1 = q.1
      · have hq : p.1 ∈ (q :: s).map (·.1) := by simp [e]
        obtain ⟨hmem, hc⟩ := hin p hp hq
        have hpq : p = q := by
          rcases List.mem_cons.1 hmem with h | h
          · exact h
          · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hps
        subst hpq
        rw [Function.update_self]
        have := List.mem_range.1 hj
        exact ⟨by positivity, by exact_mod_cast this⟩
      · rw [Function.update_of_ne e]
        exact hout p hp (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, hps⟩)

/-- The bound variables are distinct, below `DV0` and apart from the labels of `R`. -/
def sumsOK (R s : List (ℕ × DMon)) : Bool :=
  decide (s.map (·.1)).Nodup && s.all (fun p => decide (p.1 < DV0)) &&
    R.all (fun p => !(s.map (·.1)).contains p.1)

theorem sumsOK_spec (R s : List (ℕ × DMon)) (h : sumsOK R s = true) :
    (s.map (·.1)).Nodup ∧ (∀ p ∈ s, p.1 < DV0) ∧ ∀ p ∈ R, p.1 ∉ s.map (·.1) := by
  simp only [sumsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `sumsV_congr_P` at `DimsOK` with the ranges of `R` and of the sums. -/
theorem sumsV_congr_D (dv : ℕ → ℕ) (R s : List (ℕ × DMon)) (h : sumsOK R s = true)
    (f g : (ℕ → ℤ) → ℂ) (ν : ℕ → ℤ) (hν : DimsOK dv ν) (hR : InR dv R ν)
    (hfg : ∀ ν', DimsOK dv ν' → InR dv (R ++ s) ν' → f ν' = g ν') :
    sumsV dv s f ν = sumsV dv s g ν := by
  obtain ⟨hnd, hlt, hap⟩ := sumsOK_spec R s h
  refine sumsV_congr_P dv (DimsOK dv) s (R ++ s) f g ν ?_ ?_ ?_ hν hfg
  · intro p hp hps
    rcases List.mem_append.1 hp with hp | hp
    · exact absurd hps (hap p hp)
    · exact ⟨hp, List.count_eq_one_of_mem hnd hps⟩
  · intro p hp hps
    rcases List.mem_append.1 hp with hp | hp
    · exact hR p hp
    · exact absurd (List.mem_map_of_mem (f := (·.1)) hp) hps
  · intro q hq ν' j hν' i
    have : dvar i ≠ q.1 := by have := hlt q hq; simp only [dvar]; omega
    rw [Function.update_of_ne this]; exact hν' i

/-! ## Polynomials divisible by a variable -/

/-- The monomials without `v`. -/
def ipDropV (v : ℕ) (p : IPoly) : IPoly := p.filter fun t => !t.1.contains v

/-- The monomials with `v`, `v` taken out once. -/
def ipTakeV (v : ℕ) (p : IPoly) : IPoly :=
  (p.filter fun t => t.1.contains v).map fun t => (t.1.erase v, t.2)

theorem ipDen_takeV (ν : ℕ → ℤ) (v : ℕ) (p : IPoly) :
    ipDen ν (p.filter fun t => t.1.contains v) = ν v * ipDen ν (ipTakeV v p) := by
  induction p with
  | nil => simp [ipTakeV, ipDen]
  | cons t p ih =>
    by_cases h : t.1.contains v = true
    · simp only [ipTakeV, List.filter_cons, h, ite_true, List.map_cons, ipDen, List.sum_cons] at ih ⊢
      rw [ih, imDen_erase ν v t.1 h]; ring
    · simp only [Bool.not_eq_true] at h
      simp only [ipTakeV, List.filter_cons, h, Bool.false_eq_true, ite_false] at ih ⊢
      exact ih

theorem ipDen_splitV (ν : ℕ → ℤ) (v : ℕ) (p : IPoly) :
    ipDen ν p = ν v * ipDen ν (ipTakeV v p) + ipDen ν (ipDropV v p) := by
  rw [ipDen_filter ν (fun t => t.1.contains v) p, ipDen_takeV]; rfl

theorem dvd_of_allV (ν : ℕ → ℤ) (v : ℕ) (p : IPoly) (h : p.all (fun t => t.1.contains v) = true) :
    ν v ∣ ipDen ν p := by
  have : ipDropV v p = [] := by
    simp only [ipDropV, List.filter_eq_nil_iff, Bool.not_eq_true']
    intro t ht; simpa using List.all_eq_true.1 h t ht
  rw [ipDen_splitV ν v p, this]
  simp [ipDen]

/-! ## Steps on a term -/

/-- A step on one term. -/
inductive DgOp where
  | pin (p j : ℕ)
  | comb (j k : ℕ) (c : ℤ)
  | merge (j i : ℕ)
  | pchar (p i k : ℕ)
  | dsplit (j i : ℕ)
  | impl (j i : ℕ)
  | par (p j : ℕ)
  | bpin (p j : ℕ)
  | idem
  | lower (j x g : ℕ)
  | raise (j k : ℕ)
  | dsub (j u : ℕ)
  | csplit (j : ℕ) (q : IPoly)
  | prod1 (j : ℕ)
  | rad (s m : ℕ)
  deriving DecidableEq, Repr

/-- The pin of the sum at `p` by the delta at `j`. -/
def opPin (R : List (ℕ × DMon)) (p j : ℕ) (t : STm) : Option STm :=
  match t.sums[p]?, t.dels[j]? with
  | some (x, D), some f =>
    match ipLin x f.2 with
    | some (a, b) =>
      match ipConst a with
      | some s =>
        match pinVal s b with
        | [([y], 1)] =>
          if (s == 1 || s == -1) && f.1 == D && y != x && D.c != 0 &&
              (R ++ t.sums).lookup y == some D then
            some ⟨t.c, t.sums.eraseIdx p, t.dels.map (facSub x (ipV y)),
              t.phs.map (facSub x (ipV y))⟩
          else none
        | _ => none
      | none => none
    | none => none
  | _, _ => none

/-- The delta at `j` plus `c` times the delta at `k`. -/
def opComb (j k : ℕ) (c : ℤ) (t : STm) : Option STm :=
  match t.dels[j]?, t.dels[k]? with
  | some f, some g =>
    if j != k && f.1 == g.1 then
      some ⟨t.c, t.sums, t.dels.set j (f.1, ipAdd f.2 (ipSmul c g.2)), t.phs⟩
    else none
  | _, _ => none

/-- The root of unity at `j` over the modulus times `d_i`. -/
def opMerge (j i : ℕ) (t : STm) : Option STm :=
  match t.phs[j]? with
  | some f =>
    if f.1.c != 0 then
      some ⟨t.c, t.sums, t.dels, t.phs.set j (f.1.mul (unitD i), ipMul (ipV (dvar i)) f.2)⟩
    else none
  | none => none

/-- The partial character sum of the sum at `p` against the delta at `k`. -/
def opPchar (p i k : ℕ) (t : STm) : Option STm :=
  match t.sums[p]?, t.dels[k]? with
  | some (x, M), some g =>
    if M.c != 0 && g.1 == unitD i && t.dels.all (fun f => !facHas x f) then
      match charData x (M.mul (unitD i)) t.phs with
      | some (A, B) =>
        if (ipSub A g.2).all (fun u => u.1.contains (dvar i)) then
          some ⟨CMon.mul t.c (CMon.rtD M 2), t.sums.eraseIdx p,
            t.dels ++ [(M.mul (unitD i), A)],
            t.phs.filter (fun f => !facHas x f) ++ [(M.mul (unitD i), B)]⟩
        else none
      | none => none
    else none
  | _, _ => none

/-- Whether `p` is `0`, `±a` or `±(a - b)` with `a`, `b` of range `Q` in `rg`. -/
def smallB (rg : List (ℕ × DMon)) (Q : DMon) : IPoly → Bool
  | [] => true
  | [([a], c)] => (c == 1 || c == -1) && rg.lookup a == some Q
  | [([a], c), ([b], e)] =>
    (c == 1 || c == -1) && c + e == 0 && rg.lookup a == some Q && rg.lookup b == some Q
  | _ => false

/-- The delta at `j`, `[M d_i ∣ d_i A + B]`, as `[d_i ∣ B] [M ∣ A]`. -/
def opSplit (R : List (ℕ × DMon)) (j i : ℕ) (t : STm) : Option STm :=
  match t.dels[j]? with
  | some f =>
    if f.1.c != 0 && (unitD i).dvd f.1 && smallB (R ++ t.sums) (unitD i) (ipDropV (dvar i) f.2) then
      some ⟨t.c, t.sums, t.dels.set j (unitD i, ipDropV (dvar i) f.2) ++
        [(f.1.div (unitD i), ipTakeV (dvar i) f.2)], t.phs⟩
    else none
  | none => none

/-- `[d_i ∣ B]` added beside the delta at `j`, `[M ∣ d_i A + B]` with `d_i ∣ M`. -/
def opImpl (j i : ℕ) (t : STm) : Option STm :=
  match t.dels[j]? with
  | some f =>
    if (unitD i).dvd f.1 then
      some ⟨t.c, t.sums, t.dels ++ [(unitD i, ipDropV (dvar i) f.2)], t.phs⟩
    else none
  | none => none

/-- One parity step `r ⊕ y` on bits: `r + y - 2 r y`. -/
def parStep (r : IPoly) (y : ℕ) : IPoly := ipSub (ipAdd r (ipV y)) (ipSmul 2 (ipMul r (ipV y)))

/-- The parity `c ⊕ y₁ ⊕ ⋯` of bit variables. -/
def parP (c : ℤ) (ys : List ℕ) : IPoly := ys.foldl parStep (ipC (c % 2))

/-- The constant and the variables of a sum `c + Σ ±y`. -/
def bitsOf : IPoly → Option (ℤ × List ℕ)
  | [] => some (0, [])
  | ([], k) :: p => (bitsOf p).map fun q => (q.1 + k, q.2)
  | ([y], k) :: p => if k = 1 ∨ k = -1 then (bitsOf p).map fun q => (q.1, y :: q.2) else none
  | _ :: _ => none

/-- An upper bound of a polynomial with nonnegative coefficients over variables of constant
range in `L`. -/
def posB (L : List (ℕ × DMon)) : IPoly → Option ℤ
  | [] => some 0
  | ([], k) :: p => if 0 ≤ k then (posB L p).map (· + k) else none
  | ([y], k) :: p =>
    match L.lookup y with
    | some Q => if 0 ≤ k ∧ Q.e = [] then (posB L p).map (· + k * ((Q.c : ℤ) - 1)) else none
    | none => none
  | _ :: _ => none

/-- The sum at `p` out at the delta `[2 ∣ ±x + c + Σ ±y]` at `j`, `x` and every `y` bits, by
`x := c ⊕ y₁ ⊕ ⋯` (`parP`). -/
def opPar (R : List (ℕ × DMon)) (p j : ℕ) (t : STm) : Option STm :=
  match t.sums[p]?, t.dels[j]? with
  | some (x, D), some f =>
    match ipLin x f.2 with
    | some (a, b) =>
      match ipConst a, bitsOf b with
      | some s, some (c, ys) =>
        if (s = 1 ∨ s = -1) ∧ D = ⟨2, []⟩ ∧ f.1 = D ∧
            ys.all (fun y => (R ++ t.sums.eraseIdx p).lookup y == some ⟨2, []⟩) then
          some ⟨t.c, t.sums.eraseIdx p, t.dels.map (facSub x (parP c ys)),
            t.phs.map (facSub x (parP c ys))⟩
        else none
      | _, _ => none
    | none => none
  | _, _ => none

/-- The sum at `p` out at the delta `[D ∣ ±x + b]` at `j`, `D` constant, by `x := ∓b` when
`∓b` has nonnegative coefficients over variables of constant range and its bound (`posB`)
lies below `D`. -/
def opBpin (R : List (ℕ × DMon)) (p j : ℕ) (t : STm) : Option STm :=
  match t.sums[p]?, t.dels[j]? with
  | some (x, D), some f =>
    match ipLin x f.2 with
    | some (a, b) =>
      match ipConst a with
      | some s =>
        match posB (R ++ t.sums.eraseIdx p) (pinVal s b) with
        | some h =>
          if (s = 1 ∨ s = -1) ∧ f.1 = D ∧ D.e = [] ∧ h < D.c then
            some ⟨t.c, t.sums.eraseIdx p, t.dels.map (facSub x (pinVal s b)),
              t.phs.map (facSub x (pinVal s b))⟩
          else none
        | none => none
      | none => none
    | none => none
  | _, _ => none

/-- `imIdem` on `x :: m`. -/
def imIdemA (B : ℕ → Bool) (x : ℕ) : IMon → IMon
  | [] => [x]
  | y :: m => if x = y ∧ B x = true then imIdemA B y m else x :: imIdemA B y m

/-- A monomial with each repeated bit variable once. -/
def imIdem (B : ℕ → Bool) : IMon → IMon
  | [] => []
  | x :: m => imIdemA B x m

/-- `ipIdem` on every monomial, reinserted by `ipIns`. -/
def ipIdem (B : ℕ → Bool) (p : IPoly) : IPoly :=
  p.foldr (fun t acc => ipIns (imIdem B t.1) t.2 acc) []

/-- Whether `x` has range `2` in `L`. -/
def bitB (L : List (ℕ × DMon)) (x : ℕ) : Bool := L.lookup x == some ⟨2, []⟩

/-- Every repeated bit variable of `R` and the sums once. -/
def opIdem (R : List (ℕ × DMon)) (t : STm) : Option STm :=
  some ⟨t.c, t.sums, t.dels.map (fun f => (f.1, ipIdem (bitB (R ++ t.sums)) f.2)),
    t.phs.map (fun f => (f.1, ipIdem (bitB (R ++ t.sums)) f.2))⟩

/-- The monomials reading `x` of the root of unity at `j`, all multiples of `g ∣ M`, as a root
of unity of modulus `M / g`. -/
def opLower (j x g : ℕ) (t : STm) : Option STm :=
  match t.phs[j]? with
  | some f =>
    if f.1.e = [] ∧ 0 < g ∧ f.1.c % g = 0 ∧ 0 < f.1.c ∧
        (f.2.filter (fun u => u.1.contains x)).all (fun u => u.2 % (g : ℤ) == 0) then
      some ⟨t.c, t.sums, t.dels, t.phs.set j (f.1, f.2.filter (fun u => !u.1.contains x)) ++
        [(⟨f.1.c / g, []⟩, (f.2.filter (fun u => u.1.contains x)).map
          fun u => (u.1, u.2 / (g : ℤ)))]⟩
    else none
  | none => none

/-- The root of unity at `j` of constant modulus `A` moved into the one at `k` of constant
modulus `B`, `A ∣ B`. -/
def opRaise (j k : ℕ) (t : STm) : Option STm :=
  match t.phs[j]?, t.phs[k]? with
  | some f, some g =>
    if j ≠ k ∧ f.1.e = [] ∧ g.1.e = [] ∧ 0 < f.1.c ∧ 0 < g.1.c ∧ g.1.c % f.1.c = 0 then
      some ⟨t.c, t.sums, t.dels, (t.phs.set j (f.1, [])).set k
        (g.1, ipAdd g.2 (ipSmul ((g.1.c / f.1.c : ℕ) : ℤ) f.2))⟩
    else none
  | _, _ => none

/-- The bit `u` of `[2 ∣ ±u + c + Σ ±y]` at `j` substituted by `c ⊕ y₁ ⊕ ⋯` in every factor,
the delta kept in front. -/
def opDsub (R : List (ℕ × DMon)) (j u : ℕ) (t : STm) : Option STm :=
  match t.dels[j]? with
  | some f =>
    match ipLin u f.2 with
    | some (a, b) =>
      match ipConst a, bitsOf b with
      | some s, some (c, ys) =>
        if (s = 1 ∨ s = -1) ∧ f.1 = ⟨2, []⟩ ∧ (R ++ t.sums).lookup u = some ⟨2, []⟩ ∧
            ys.all (fun y => (R ++ t.sums).lookup y == some ⟨2, []⟩) then
          some ⟨t.c, t.sums, f :: t.dels.map (facSub u (parP c ys)),
            t.phs.map (facSub u (parP c ys))⟩
        else none
      | _, _ => none
    | none => none
  | none => none

/-- Affine bounds `(lo, hi)` of a polynomial over variables of constant range in `L`. -/
def sBnd (L : List (ℕ × DMon)) : IPoly → Option (ℤ × ℤ)
  | [] => some (0, 0)
  | ([], k) :: p => (sBnd L p).map fun b => (b.1 + k, b.2 + k)
  | ([y], k) :: p =>
    match L.lookup y with
    | some Q =>
      if Q.e = [] then
        (sBnd L p).map fun b => (b.1 + min 0 (k * ((Q.c : ℤ) - 1)), b.2 + max 0 (k * ((Q.c : ℤ) - 1)))
      else none
    | none => none
  | _ :: _ => none

/-- The delta `[M ∣ P]` at `j`, `M` constant and even, as `[2 ∣ Q] [M/2 ∣ (P - Q)/2]`, with
`P - Q` even and `Q` in `(-2, 2)` (`sBnd`). -/
def opCsplit (R : List (ℕ × DMon)) (j : ℕ) (q : IPoly) (t : STm) : Option STm :=
  match t.dels[j]?, sBnd (R ++ t.sums) q with
  | some f, some b =>
    if f.1.e = [] ∧ 2 ≤ f.1.c ∧ f.1.c % 2 = 0 ∧ -2 < b.1 ∧ b.2 < 2 ∧
        (ipSub f.2 q).all (fun u => u.2 % 2 == 0) then
      some ⟨t.c, t.sums, t.dels.set j (⟨2, []⟩, q) ++
        [(⟨f.1.c / 2, []⟩, (ipSub f.2 q).map fun u => (u.1, u.2 / 2))], t.phs⟩
    else none
  | _, _ => none

/-- The delta `[2 ∣ c ± y₁⋯yₙ]` at `j`, `c` odd and every `y` a bit, as `[2 ∣ y₁ - 1] ⋯`. -/
def opProd1 (R : List (ℕ × DMon)) (j : ℕ) (t : STm) : Option STm :=
  match t.dels[j]? with
  | some (D, [([], c), (ys, k)]) =>
    if D = ⟨2, []⟩ ∧ c % 2 = 1 ∧ (k = 1 ∨ k = -1) ∧ 2 ≤ ys.length ∧
        ys.all (fun y => (R ++ t.sums).lookup y == some ⟨2, []⟩) then
      some ⟨t.c, t.sums, t.dels.set j (⟨2, []⟩, []) ++
        ys.map (fun y => (⟨2, []⟩, ipSub (ipV y) (ipC 1))), t.phs⟩
    else none
  | _ => none

/-- A term with `[2 ∣ q]` and with `[2 ∣ q + 1]`. -/
def splitTm (q : IPoly) (t : STm) : STm × STm :=
  (⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, q)], t.phs⟩,
    ⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, ipAdd q (ipC 1))], t.phs⟩)

/-- The sign `ω₂^p` at `j` as `[2 ∣ p]` and `-[2 ∣ p + 1]`. -/
def phsplitTm (j : ℕ) (t : STm) : Option (STm × STm) :=
  match t.phs[j]? with
  | some f =>
    if f.1 = ⟨2, []⟩ then
      some (⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, f.2)], t.phs.set j (⟨2, []⟩, [])⟩,
        withQ ⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, ipAdd f.2 (ipC 1))], t.phs.set j (⟨2, []⟩, [])⟩
          (-t.c.q))
    else none
  | none => none

/-- The exponent of `i` that a phase in `x` adds when `x` is `1`. -/
def bsF (x : ℕ) (f : Fac) : Option IPoly :=
  if f.1.e = [] ∧ ipHas x (ipTakeV x f.2) = false then
    if f.1.c = 2 then some (ipSmul 2 (ipTakeV x f.2))
    else if f.1.c = 4 then some (ipSmul 1 (ipTakeV x f.2))
    else if f.1.c = 8 ∧ (ipTakeV x f.2).all (fun u => u.2 % 2 == 0) then
      some ((ipTakeV x f.2).map fun u => (u.1, u.2 / 2))
    else none
  else none

/-- The phases without `x`, and `F` plus the exponents of `i` of the phases in `x`. -/
def bsPhs (x : ℕ) : IPoly → List Fac → Option (IPoly × List Fac)
  | F, [] => some (F, [])
  | F, f :: ps =>
    if facHas x f then
      match bsF x f with
      | some b =>
        match bsPhs x (ipAdd F b) ps with
        | some (G, r) => some (G, (f.1, ipDropV x f.2) :: r)
        | none => none
      | none => none
    else
      match bsPhs x F ps with
      | some (G, r) => some (G, f :: r)
      | none => none

/-- The bit sum at `p` with phases of modulus `2`, `4`, `8`, by
`1 + i^F = √2 ω₈ [4 ∣ F - 1] + √2 ω₈⁻¹ [4 ∣ F + 1] + 2 [4 ∣ F]`. -/
def bsumTm (p : ℕ) (t : STm) : Option (STm × STm × STm) :=
  match t.sums[p]? with
  | some (x, M) =>
    if M = ⟨2, []⟩ ∧ t.dels.all (fun f => !facHas x f) = true then
      match bsPhs x [] t.phs with
      | some (G, ps) =>
        some (⟨CMon.mul (CMon.mul t.c (CMon.rtC 2 1)) (CMon.exQ (1 / 8)), t.sums.eraseIdx p,
            t.dels ++ [(⟨4, []⟩, ipSub G (ipC 1))], ps⟩,
          ⟨CMon.mul (CMon.mul t.c (CMon.rtC 2 1)) (CMon.exQ (-1 / 8)), t.sums.eraseIdx p,
            t.dels ++ [(⟨4, []⟩, ipAdd G (ipC 1))], ps⟩,
          ⟨CMon.mul t.c (CMon.ofQ 2), t.sums.eraseIdx p, t.dels ++ [(⟨4, []⟩, G)], ps⟩)
      | none => none
    else none
  | none => none

/-- The constant square roots of the coefficient as `s √m`. -/
def opRad (s m : ℕ) (t : STm) : Option STm :=
  if t.c.rc.prod = s * s * m then
    some { t with c := { t.c with q := t.c.q * s, rc := if m = 1 then [] else [m] } }
  else none

/-- One step on a term. -/
def dgOp (R : List (ℕ × DMon)) : DgOp → STm → Option STm
  | .pin p j => opPin R p j
  | .comb j k c => opComb j k c
  | .merge j i => opMerge j i
  | .pchar p i k => opPchar p i k
  | .dsplit j i => opSplit R j i
  | .impl j i => opImpl j i
  | .par p j => opPar R p j
  | .bpin p j => opBpin R p j
  | .idem => opIdem R
  | .lower j x g => opLower j x g
  | .raise j k => opRaise j k
  | .dsub j u => opDsub R j u
  | .csplit j q => opCsplit R j q
  | .prod1 j => opProd1 R j
  | .rad s m => opRad s m

/-- A term's value is kept wherever the dimension variables hold and `R` lies in range. -/
def KeepsD (ρ : Val) (R : List (ℕ × DMon)) (t t' : STm) : Prop :=
  ∀ ν, DimsOK ρ.dv ν → InR ρ.dv R ν → t'.den ρ ν = t.den ρ ν

/-- A step that changes only the summand. -/
theorem keeps_body (ρ : Val) (R : List (ℕ × DMon)) (t t' : STm) (hc : t'.c = t.c)
    (hs : t'.sums = t.sums) (hok : sumsOK R t.sums = true)
    (hb : ∀ ν', DimsOK ρ.dv ν' → InR ρ.dv (R ++ t.sums) ν' → body ρ.dv t' ν' = body ρ.dv t ν') :
    KeepsD ρ R t t' := by
  intro ν hν hR
  unfold STm.den
  rw [hc, hs, sumsV_congr_D ρ.dv R t.sums hok _ _ ν hν hR hb]

theorem lookupD_mem (rg : List (ℕ × DMon)) (a : ℕ) (Q : DMon) (h : rg.lookup a = some Q) :
    (a, Q) ∈ rg := by
  induction rg with
  | nil => simp at h
  | cons q rg ih =>
    obtain ⟨b, D⟩ := q
    by_cases e : a = b
    · subst e; simp [List.lookup] at h; simp [h]
    · simp only [List.lookup, show (a == b) = false from by simpa using e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem inR_lookup (dv : ℕ → ℕ) (rg : List (ℕ × DMon)) (ν : ℕ → ℤ) (h : InR dv rg ν) (a : ℕ)
    (Q : DMon) (hl : rg.lookup a = some Q) : 0 ≤ ν a ∧ ν a < ((Q.den dv : ℕ) : ℤ) :=
  h _ (lookupD_mem rg a Q hl)

/-! ### comb -/

theorem opComb_ok (ρ : Val) (R : List (ℕ × DMon)) (j k : ℕ) (c : ℤ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opComb j k c t = some t') : KeepsD ρ R t t' := by
  unfold opComb at h
  split at h
  · next f g hf hg =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨hjk, hm⟩ := hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    refine keeps_body ρ R _ _ rfl rfl hok fun ν _ _ => ?_
    simp only [body_eq, bodyOf]
    congr 1
    have hmem : t.dels[k] ∈ t.dels.set j (t.dels[j].1, ipAdd t.dels[j].2 (ipSmul c t.dels[k].2)) := by
      have hk' : k < (t.dels.set j (t.dels[j].1, ipAdd t.dels[j].2 (ipSmul c t.dels[k].2))).length := by
        simpa using hk
      have := List.getElem_mem hk'
      rwa [List.getElem_set_ne hjk] at this
    rcases delV_cases ρ.dv ν t.dels[k] with h0 | h1
    · rw [List.prod_eq_zero (List.mem_map.2 ⟨_, hmem, h0⟩),
        List.prod_eq_zero (List.mem_map.2 ⟨_, List.getElem_mem hk, h0⟩)]
    · have hd := delV_one ρ.dv ν _ h1
      have e := map_set_prod (delV ρ.dv ν) t.dels j hj
        (t.dels[j].1, ipAdd t.dels[j].2 (ipSmul c t.dels[k].2)) 1 (by
          rw [mul_one]
          refine (delV_congr ρ.dv ν (t.dels[j].1, ipAdd t.dels[j].2 (ipSmul c t.dels[k].2))
            t.dels[j] rfl ?_)
          simp only
          rw [ipDen_add, ipDen_smul]
          rw [← hm] at hd
          constructor
          · intro h'; have := dvd_sub h' (Dvd.dvd.mul_left hd c); simpa using this
          · intro h'; exact dvd_add h' (Dvd.dvd.mul_left hd _))
      rw [mul_one] at e
      exact e
  · simp at h

/-! ### impl -/

theorem opImpl_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (j i : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opImpl j i t = some t') : KeepsD ρ R t t' := by
  unfold opImpl at h
  split at h
  · next f hf =>
    split_ifs at h with hd
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν hν _ => ?_
    simp only [body_eq]
    rw [bodyOf, bodyOf, List.map_append, List.prod_append]
    rcases delV_cases ρ.dv ν t.dels[j] with h0 | h1
    · rw [List.prod_eq_zero (List.mem_map.2 ⟨_, List.getElem_mem hj, h0⟩)]; ring
    · have hdv := delV_one ρ.dv ν _ h1
      have hq : ((ρ.dv i : ℕ) : ℤ) ∣ ipDen ν t.dels[j].2 := by
        have := (Int.natCast_dvd_natCast.2 (DMon.dvd_den ρ.dv _ _ hd)).trans hdv
        rwa [unitD_den] at this
      have hnew : delV ρ.dv ν (unitD i, ipDropV (dvar i) t.dels[j].2) = 1 := by
        unfold delV
        rw [if_pos]
        simp only [unitD_den]
        rw [ipDen_splitV ν (dvar i), hν i] at hq
        have := (Int.dvd_add_right (Dvd.intro _ rfl)).1 hq
        exact this
      simp [hnew]
  · simp at h

/-! ### merge -/

theorem opMerge_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (j i : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opMerge j i t = some t') : KeepsD ρ R t t' := by
  unfold opMerge at h
  split at h
  · next f hf =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [bne_iff_ne, ne_eq] at hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν hν _ => ?_
    simp only [body_eq, bodyOf]
    congr 1
    have e := map_set_prod (phV ρ.dv ν) t.phs j hj
      (t.phs[j].1.mul (unitD i), ipMul (ipV (dvar i)) t.phs[j].2) 1 (by
        rw [mul_one]
        unfold phV
        simp only
        rw [DMon.den_mul, unitD_den, ipDen_mul, ipDen_V, hν i]
        have hM := DMon.den_pos ρ.dv hρ.dpos _ (Nat.pos_of_ne_zero hc)
        have hd := hρ.dpos i
        rw [om_sub (t.phs[j].1.den ρ.dv * ρ.dv i) (t.phs[j].1.den ρ.dv) (ρ.dv i)
          (Nat.mul_pos hM hd) rfl, ← zpow_natCast, ← zpow_mul])
    rw [mul_one] at e
    exact e
  · simp at h

/-! ### dsplit -/

theorem dvd_small (q m A B : ℤ) (hq : 0 < q) (hm : m ≠ 0) (hB : -q < B ∧ B < q) :
    q * m ∣ q * A + B ↔ q ∣ B ∧ m ∣ A := by
  have key : q ∣ B → B = 0 := by
    intro h
    obtain ⟨k, rfl⟩ := h
    have : -1 < k ∧ k < 1 := by
      constructor
      · by_contra hk; push_neg at hk; nlinarith
      · by_contra hk; push_neg at hk; nlinarith
    have : k = 0 := by omega
    simp [this]
  constructor
  · intro h
    have hqB : q ∣ B := (Int.dvd_add_right (Dvd.intro A rfl)).1 ((Dvd.intro m rfl).trans h)
    have hB0 := key hqB
    rw [hB0, add_zero] at h
    exact ⟨hqB, (mul_dvd_mul_iff_left hq.ne').1 h⟩
  · rintro ⟨hqB, hmA⟩
    rw [key hqB, add_zero]
    exact mul_dvd_mul_left q hmA

theorem smallB_spec (dv : ℕ → ℕ) (rg : List (ℕ × DMon)) (Q : DMon) (p : IPoly) (ν : ℕ → ℤ)
    (hr : InR dv rg ν) (hQ : 0 < Q.den dv) (h : smallB rg Q p = true) :
    -((Q.den dv : ℕ) : ℤ) < ipDen ν p ∧ ipDen ν p < ((Q.den dv : ℕ) : ℤ) := by
  have hq : 0 < ((Q.den dv : ℕ) : ℤ) := by exact_mod_cast hQ
  match p, h with
  | [], _ => simp only [ipDen, List.map_nil, List.sum_nil]; constructor <;> omega
  | [([a], c)], h =>
    simp only [smallB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hc, hl⟩ := h
    have ha := inR_lookup dv rg ν hr a Q hl
    simp only [ipDen, imDen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.sum_cons, List.sum_nil, add_zero]
    rcases hc with rfl | rfl <;> constructor <;> omega
  | [([a], c), ([b], e)], h =>
    simp only [smallB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hc, hce⟩, hla⟩, hlb⟩ := h
    have ha := inR_lookup dv rg ν hr a Q hla
    have hb := inR_lookup dv rg ν hr b Q hlb
    simp only [ipDen, imDen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.sum_cons, List.sum_nil, add_zero]
    have he : e = -c := by omega
    subst he
    rcases hc with rfl | rfl <;> constructor <;> omega

theorem opSplit_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (j i : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opSplit R j i t = some t') : KeepsD ρ R t t' := by
  unfold opSplit at h
  split at h
  · next f hf =>
    split_ifs at h with hd
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨hc0, hdv⟩, hsm⟩ := hd
    simp only [bne_iff_ne, ne_eq] at hc0
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν hν hR => ?_
    simp only [body_eq]
    rw [bodyOf, bodyOf, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have hsm' := smallB_spec ρ.dv _ _ _ ν hR (by rw [unitD_den]; exact hρ.dpos i) hsm
    rw [unitD_den] at hsm'
    have hm : 0 < (t.dels[j].1.div (unitD i)).den ρ.dv :=
      DMon.den_pos ρ.dv hρ.dpos _ (by simp [DMon.div, unitD]; omega)
    have hiff : ((t.dels[j].1.den ρ.dv : ℕ) : ℤ) ∣ ipDen ν t.dels[j].2 ↔
        (((unitD i).den ρ.dv : ℕ) : ℤ) ∣ ipDen ν (ipDropV (dvar i) t.dels[j].2) ∧
          (((t.dels[j].1.div (unitD i)).den ρ.dv : ℕ) : ℤ) ∣
            ipDen ν (ipTakeV (dvar i) t.dels[j].2) := by
      rw [DMon.den_div ρ.dv _ _ hdv, unitD_den, ipDen_splitV ν (dvar i), hν i]
      push_cast
      exact dvd_small _ _ _ _ (by exact_mod_cast hρ.dpos i) (by exact_mod_cast hm.ne') hsm'
    have e := map_set_prod (delV ρ.dv ν) t.dels j hj (unitD i, ipDropV (dvar i) t.dels[j].2)
      (delV ρ.dv ν (t.dels[j].1.div (unitD i), ipTakeV (dvar i) t.dels[j].2)) (by
        unfold delV
        simp only [hiff]
        by_cases hA : (((unitD i).den ρ.dv : ℕ) : ℤ) ∣ ipDen ν (ipDropV (dvar i) t.dels[j].2) <;>
          by_cases hB : (((t.dels[j].1.div (unitD i)).den ρ.dv : ℕ) : ℤ) ∣
            ipDen ν (ipTakeV (dvar i) t.dels[j].2) <;> simp [hA, hB])
    rw [← e]
  · simp at h


/-! ### pin -/

theorem eq_zero_of_dvd_small (q B : ℤ) (hB : -q < B ∧ B < q) (h : q ∣ B) : B = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hq : 0 < q := by linarith
  have : -1 < k ∧ k < 1 := by
    constructor
    · by_contra hk; push_neg at hk; nlinarith
    · by_contra hk; push_neg at hk; nlinarith
  have : k = 0 := by omega
  simp [this]

theorem sumsOK_sub (R s s' : List (ℕ × DMon)) (h : sumsOK R s = true) (hs : s'.Sublist s) :
    sumsOK R s' = true := by
  obtain ⟨hnd, hlt, hap⟩ := sumsOK_spec R s h
  simp only [sumsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨⟨hnd.sublist (hs.map _), fun p hp => hlt p (hs.subset hp)⟩, fun p hp hm => hap p hp ?_⟩
  exact (hs.map _).subset hm

theorem sums_split (s : List (ℕ × DMon)) (p : ℕ) (hp : p < s.length) :
    s = s.take p ++ s[p] :: s.drop (p + 1) ∧ s.eraseIdx p = s.take p ++ s.drop (p + 1) := by
  refine ⟨?_, List.eraseIdx_eq_take_drop_succ _ _⟩
  conv_lhs => rw [← List.take_append_drop p s, List.drop_eq_getElem_cons hp]

theorem not_mem_split (s : List (ℕ × DMon)) (p : ℕ) (hp : p < s.length)
    (hnd : (s.map (·.1)).Nodup) : s[p].1 ∉ (s.take p ++ s.drop (p + 1)).map (·.1) := by
  have hs := (sums_split s p hp).1
  rw [hs, List.map_append, List.map_cons] at hnd
  have := List.nodup_middle.1 hnd
  rw [List.nodup_cons] at this
  simpa using this.1

theorem opPin_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (p j : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opPin R p j t = some t') : KeepsD ρ R t t' := by
  unfold opPin at h
  split at h
  · next x D f hx hf =>
    split at h
    · next a b hlin =>
      split at h
      · next s hs =>
        split at h
        · next y hy =>
          split_ifs at h with hc
          simp only [Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨⟨⟨hs1, hfD⟩, hyx⟩, hDc⟩, hly⟩ := hc
          obtain ⟨hp, hpx⟩ := List.getElem?_eq_some_iff.1 hx
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
          obtain ⟨hnd, _, _⟩ := sumsOK_spec R t.sums hok
          obtain ⟨hsp, her⟩ := sums_split t.sums p hp
          have hxn := not_mem_split t.sums p hp hnd
          rw [hpx] at hxn
          have hok' : sumsOK R (t.sums.eraseIdx p) = true :=
            sumsOK_sub R _ _ hok (List.eraseIdx_sublist _ _)
          obtain ⟨ha, hb, hpe⟩ := ipLin_spec x _ a b hlin
          intro ν hν hR
          unfold STm.den
          simp only
          conv_rhs => rw [hsp, hpx, sumsV_pull ρ.dv _ _ x D hxn]
          rw [← her]
          congr 1
          refine (sumsV_congr_D ρ.dv R _ hok' _ _ ν hν hR fun ν' _ hR' => ?_).symm
          have hyr : (y, D) ∈ R ++ t.sums.eraseIdx p := by
            have hm := lookupD_mem _ y D hly
            rw [her]
            rw [hsp, hpx] at hm
            simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hm ⊢
            rcases hm with hm | hm | ⟨hm, _⟩ | hm
            · exact Or.inl hm
            · exact Or.inr (Or.inl hm)
            · exact absurd hm hyx
            · exact Or.inr (Or.inr hm)
          obtain ⟨hw0, hw1⟩ := hR' _ hyr
          simp only at hw0 hw1
          have hD := DMon.den_pos ρ.dv hρ.dpos D (Nat.pos_of_ne_zero hDc)
          simp only [body_eq]
          rw [bodyOf_sub, ipDen_V]
          have hwn : (ν' y).toNat < D.den ρ.dv := by omega
          rw [Finset.sum_eq_single_of_mem (ν' y).toNat (Finset.mem_range.2 hwn)]
          · rw [Int.toNat_of_nonneg hw0]
          · intro k hk hne
            apply bodyOf_zero ρ.dv _ _ _ _ (List.getElem_mem hj)
            unfold delV
            rw [if_neg]
            rw [hpe, ipConst_spec a s hs, ipDen_upd_of _ _ _ _ hb, Function.update_self, hfD]
            intro hdv
            have hs' : s = 1 ∨ s = -1 := hs1
            rw [pin_dvd s hs' _ _ _] at hdv
            have hv : -s * ipDen ν' b = ν' y := by
              have := congrArg (ipDen ν') hy
              simp only [pinVal, ipDen_smul] at this
              rw [this]; simp [ipDen, imDen]
            rw [hv] at hdv
            have hk' := Finset.mem_range.1 hk
            have := eq_zero_of_dvd_small _ _ (by constructor <;> omega) hdv
            omega
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ### pchar -/

theorem sum_om_part (M q : ℕ) (hM : 0 < M) (hq : 0 < q) (A B : ℤ) (hA : (q : ℤ) ∣ A) :
    ∑ j ∈ range M, om (M * q) ^ ((j : ℤ) * A + B) =
      om (M * q) ^ B * (if (((M * q : ℕ) : ℕ) : ℤ) ∣ A then (M : ℂ) else 0) := by
  obtain ⟨m, rfl⟩ := hA
  have hMq : 0 < M * q := Nat.mul_pos hM hq
  have hz := om_ne_zero _ hMq
  have hterm : ∀ j : ℕ, om (M * q) ^ ((j : ℤ) * (q * m) + B) =
      om (M * q) ^ B * om M ^ ((j : ℤ) * m + 0) := by
    intro j
    rw [om_sub (M * q) M q hMq rfl, ← zpow_natCast (om (M * q)) q, ← zpow_mul, ← zpow_add₀ hz]
    congr 1; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, sum_om_lin M hM m 0]
  congr 1
  have : (((M * q : ℕ) : ℕ) : ℤ) ∣ (q : ℤ) * m ↔ (M : ℤ) ∣ m := by
    push_cast
    rw [mul_comm (q : ℤ) m]
    exact mul_dvd_mul_iff_right (by exact_mod_cast hq.ne')
  simp only [this, zpow_zero, one_mul]

theorem opPchar_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (p i k : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opPchar p i k t = some t') : KeepsD ρ R t t' := by
  unfold opPchar at h
  split at h
  · next x M g hx hg =>
    split_ifs at h with hc
    split at h
    · next A B hcd =>
      split_ifs at h with hdiv
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      obtain ⟨⟨hMc, hgQ⟩, hfree⟩ := hc
      obtain ⟨hp, hpx⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hg
      obtain ⟨hnd, _, _⟩ := sumsOK_spec R t.sums hok
      obtain ⟨hsp, her⟩ := sums_split t.sums p hp
      have hxn := not_mem_split t.sums p hp hnd
      rw [hpx] at hxn
      have hok' : sumsOK R (t.sums.eraseIdx p) = true :=
        sumsOK_sub R _ _ hok (List.eraseIdx_sublist _ _)
      have hMp := DMon.den_pos ρ.dv hρ.dpos M (Nat.pos_of_ne_zero hMc)
      have hMQc : 0 < (M.mul (unitD i)).c := by simp [DMon.mul, unitD]; omega
      obtain ⟨hA, hB, hrec⟩ := charData_spec ρ.dv hρ.dpos x _ hMQc t.phs A B hcd
      intro ν hν hR
      unfold STm.den
      simp only
      conv_rhs => rw [hsp, hpx, sumsV_pull ρ.dv _ _ x M hxn]
      rw [← her, CMon.den_mul ρ hρ, rtD_two ρ M (Nat.pos_of_ne_zero hMc), mul_assoc,
        ← sumsV_mul_left]
      congr 1
      refine (sumsV_congr_D ρ.dv R _ hok' _ _ ν hν hR fun ν' hν' _ => ?_).symm
      simp only [body_eq, bodyOf]
      have hds : ∀ j : ℤ, (t.dels.map (delV ρ.dv (Function.update ν' x j))).prod =
          (t.dels.map (delV ρ.dv ν')).prod := by
        intro j
        have := bodyOf_upd ρ.dv x t.dels [] (by simpa using hfree) ν' j
        simpa [bodyOf] using this
      simp only [hds, hrec]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rcases delV_cases ρ.dv ν' t.dels[k] with h0 | h1
      · have hz : (t.dels.map (delV ρ.dv ν')).prod = 0 :=
          List.prod_eq_zero (List.mem_map.2 ⟨_, List.getElem_mem hk, h0⟩)
        simp only [List.map_append, List.prod_append, hz, zero_mul, mul_zero]
      · have hdk := delV_one ρ.dv ν' _ h1
        rw [hgQ, unitD_den] at hdk
        have hdA : ((ρ.dv i : ℕ) : ℤ) ∣ ipDen ν' A := by
          have h2 := dvd_of_allV ν' (dvar i) _ hdiv
          rw [hν' i, ipDen_sub] at h2
          have := dvd_add h2 hdk
          simpa using this
        rw [DMon.den_mul, unitD_den, sum_om_part _ _ hMp (hρ.dpos i) _ _ hdA]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, delV, phV, DMon.den_mul, unitD_den]
        split_ifs <;> ring
    · simp at h
  · simp at h

/-! ### par, bpin -/

theorem parStep_den (ν : ℕ → ℤ) (r : IPoly) (y : ℕ) :
    ipDen ν (parStep r y) = ipDen ν r + ν y - 2 * (ipDen ν r * ν y) := by
  simp only [parStep, ipDen_sub, ipDen_add, ipDen_smul, ipDen_mul, ipDen_V]

theorem parFold_den (ν : ℕ → ℤ) : ∀ (ys : List ℕ) (r : IPoly),
    (ipDen ν r = 0 ∨ ipDen ν r = 1) → (∀ y ∈ ys, ν y = 0 ∨ ν y = 1) →
    (ipDen ν (ys.foldl parStep r) = 0 ∨ ipDen ν (ys.foldl parStep r) = 1) ∧
      (2 : ℤ) ∣ ipDen ν (ys.foldl parStep r) - (ipDen ν r + (ys.map ν).sum)
  | [], r, hr, _ => by
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, sub_self]
    exact ⟨hr, dvd_zero _⟩
  | y :: ys, r, hr, hy => by
    have hy0 := hy y List.mem_cons_self
    have e := parStep_den ν r y
    have hs : ipDen ν (parStep r y) = 0 ∨ ipDen ν (parStep r y) = 1 := by
      rw [e]; rcases hr with h | h <;> rcases hy0 with h' | h' <;> simp [h, h']
    obtain ⟨h1, k, hk⟩ :=
      parFold_den ν ys (parStep r y) hs fun z hz => hy z (List.mem_cons_of_mem _ hz)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact ⟨h1, k - ipDen ν r * ν y, by linear_combination hk + e⟩

theorem parP_den (ν : ℕ → ℤ) (c : ℤ) (ys : List ℕ) (hy : ∀ y ∈ ys, ν y = 0 ∨ ν y = 1) :
    (ipDen ν (parP c ys) = 0 ∨ ipDen ν (parP c ys) = 1) ∧
      (2 : ℤ) ∣ ipDen ν (parP c ys) - (c + (ys.map ν).sum) := by
  have h0 : ipDen ν (ipC (c % 2)) = 0 ∨ ipDen ν (ipC (c % 2)) = 1 := by rw [ipDen_C]; omega
  obtain ⟨h1, h2⟩ := parFold_den ν ys _ h0 hy
  refine ⟨h1, ?_⟩
  unfold parP
  rw [ipDen_C] at h2
  omega

theorem bitsOf_spec (ν : ℕ → ℤ) : ∀ (b : IPoly) (c : ℤ) (ys : List ℕ), bitsOf b = some (c, ys) →
    (2 : ℤ) ∣ ipDen ν b - (c + (ys.map ν).sum)
  | [], c, ys, h => by
    simp only [bitsOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ipDen]
  | ([], k) :: p, c, ys, h => by
    simp only [bitsOf, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨c', ys'⟩, hp, rfl, rfl⟩ := h
    obtain ⟨q, hq⟩ := bitsOf_spec ν p c' ys' hp
    rw [ipDen_cons]
    exact ⟨q, by simp only [imDen, List.map_nil, List.prod_nil]; linarith⟩
  | ([y], k) :: p, c, ys, h => by
    simp only [bitsOf] at h
    split_ifs at h with hk
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨c', ys'⟩, hp, rfl, rfl⟩ := h
    obtain ⟨q, hq⟩ := bitsOf_spec ν p c' ys' hp
    rw [ipDen_cons]
    simp only [imDen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons]
    rcases hk with rfl | rfl
    · exact ⟨q, by linarith⟩
    · exact ⟨q - ν y, by linarith⟩
  | (_ :: _ :: _, _) :: _, c, ys, h => by simp [bitsOf] at h

theorem posB_spec (dv : ℕ → ℕ) (L : List (ℕ × DMon)) (ν : ℕ → ℤ) (hL : InR dv L ν) :
    ∀ (p : IPoly) (h : ℤ), posB L p = some h → 0 ≤ ipDen ν p ∧ ipDen ν p ≤ h
  | [], h, hp => by
    simp only [posB, Option.some.injEq] at hp
    subst hp; simp [ipDen]
  | ([], k) :: p, h, hp => by
    simp only [posB] at hp
    split_ifs at hp with hk
    simp only [Option.map_eq_some_iff] at hp
    obtain ⟨h', hq, rfl⟩ := hp
    obtain ⟨a, b⟩ := posB_spec dv L ν hL p h' hq
    rw [ipDen_cons]
    simp only [imDen, List.map_nil, List.prod_nil, mul_one]
    constructor <;> linarith
  | ([y], k) :: p, h, hp => by
    simp only [posB] at hp
    split at hp
    · next Q hQ =>
      split_ifs at hp with hk
      simp only [Option.map_eq_some_iff] at hp
      obtain ⟨h', hq, rfl⟩ := hp
      obtain ⟨a, b⟩ := posB_spec dv L ν hL p h' hq
      obtain ⟨hy0, hy1⟩ := inR_lookup dv L ν hL y Q hQ
      have hQd : ((Q.den dv : ℕ) : ℤ) = Q.c := by
        obtain ⟨c, e⟩ := Q
        simp only at hk ⊢
        rw [hk.2]; simp [DMon.den, npow]
      rw [hQd] at hy1
      rw [ipDen_cons]
      simp only [imDen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have : k * ν y ≤ k * ((Q.c : ℤ) - 1) := mul_le_mul_of_nonneg_left (by linarith) hk.1
      constructor <;> nlinarith
    · simp at hp
  | (_ :: _ :: _, _) :: _, h, hp => by simp [posB] at hp

/-- Summing `x < D` out at `[D ∣ s x + b]` (`s = ±1`) by `x := r`, `r` in `[0, D)` with
`D ∣ r + s b` wherever the remaining sums and `R` lie in range. -/
theorem keeps_pinP (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (t : STm) (p j x : ℕ) (D : DMon)
    (f : Fac) (a b r : IPoly) (s : ℤ) (hok : sumsOK R t.sums = true)
    (hx : t.sums[p]? = some (x, D)) (hf : t.dels[j]? = some f) (hfD : f.1 = D)
    (hlin : ipLin x f.2 = some (a, b)) (hs : ipConst a = some s) (hs1 : s = 1 ∨ s = -1)
    (hr : ∀ ν', InR ρ.dv (R ++ t.sums.eraseIdx p) ν' → 0 ≤ ipDen ν' r ∧
      ipDen ν' r < ((D.den ρ.dv : ℕ) : ℤ) ∧
      ((D.den ρ.dv : ℕ) : ℤ) ∣ ipDen ν' r - (-s * ipDen ν' b)) :
    KeepsD ρ R t ⟨t.c, t.sums.eraseIdx p, t.dels.map (facSub x r), t.phs.map (facSub x r)⟩ := by
  obtain ⟨hp, hpx⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  obtain ⟨hnd, _, _⟩ := sumsOK_spec R t.sums hok
  obtain ⟨hsp, her⟩ := sums_split t.sums p hp
  have hxn := not_mem_split t.sums p hp hnd
  rw [hpx] at hxn
  have hok' : sumsOK R (t.sums.eraseIdx p) = true :=
    sumsOK_sub R _ _ hok (List.eraseIdx_sublist _ _)
  obtain ⟨_, hb, hpe⟩ := ipLin_spec x _ a b hlin
  intro ν hν hR
  unfold STm.den
  simp only
  conv_rhs => rw [hsp, hpx, sumsV_pull ρ.dv _ _ x D hxn]
  rw [← her]
  congr 1
  refine (sumsV_congr_D ρ.dv R _ hok' _ _ ν hν hR fun ν' _ hR' => ?_).symm
  obtain ⟨hr0, hr1, hrd⟩ := hr ν' hR'
  simp only [body_eq]
  rw [bodyOf_sub]
  have hwn : (ipDen ν' r).toNat < D.den ρ.dv := by omega
  rw [Finset.sum_eq_single_of_mem (ipDen ν' r).toNat (Finset.mem_range.2 hwn)]
  · rw [Int.toNat_of_nonneg hr0]
  · intro k hk hne
    apply bodyOf_zero ρ.dv _ _ _ _ (List.getElem_mem hj)
    unfold delV
    rw [if_neg]
    rw [hpe, ipConst_spec a s hs, ipDen_upd_of _ _ _ _ hb, Function.update_self, hfD]
    intro hdv
    rw [pin_dvd s hs1 _ _ _] at hdv
    have hd := dvd_sub hdv hrd
    have e : (k : ℤ) - -s * ipDen ν' b - (ipDen ν' r - -s * ipDen ν' b) = (k : ℤ) - ipDen ν' r := by
      ring
    rw [e] at hd
    have hk' := Finset.mem_range.1 hk
    have := eq_zero_of_dvd_small _ _ (by constructor <;> omega) hd
    omega

theorem den_two (dv : ℕ → ℕ) : (((⟨2, []⟩ : DMon).den dv : ℕ) : ℤ) = 2 := by
  simp [DMon.den, npow]

theorem opPar_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (p j : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opPar R p j t = some t') : KeepsD ρ R t t' := by
  unfold opPar at h
  split at h
  · next x D f hx hf =>
    split at h
    · next a b hlin =>
      split at h
      · next s c ys hs hbits =>
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hs1, rfl, hfD, hys⟩ := hc
        refine keeps_pinP ρ hρ R t p j x _ f a b _ s hok hx hf hfD hlin hs hs1 fun ν' hR' => ?_
        have hbit : ∀ y ∈ ys, ν' y = 0 ∨ ν' y = 1 := by
          intro y hy
          have hl := List.all_eq_true.1 hys y hy
          simp only [beq_iff_eq] at hl
          have := inR_lookup ρ.dv _ ν' hR' y _ hl
          rw [den_two] at this
          omega
        obtain ⟨hv, hvd⟩ := parP_den ν' c ys hbit
        have hb2 := bitsOf_spec ν' b c ys hbits
        rw [den_two]
        rcases hs1 with rfl | rfl <;> omega
      · simp at h
    · simp at h
  · simp at h

theorem opBpin_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (p j : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opBpin R p j t = some t') : KeepsD ρ R t t' := by
  unfold opBpin at h
  split at h
  · next x D f hx hf =>
    split at h
    · next a b hlin =>
      split at h
      · next s hs =>
        split at h
        · next hb hpos =>
          split_ifs at h with hc
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hs1, hfD, hDe, hlt⟩ := hc
          refine keeps_pinP ρ hρ R t p j x _ f a b _ s hok hx hf hfD hlin hs hs1 fun ν' hR' => ?_
          obtain ⟨h0, h1⟩ := posB_spec ρ.dv _ ν' hR' _ hb hpos
          have hD : ((D.den ρ.dv : ℕ) : ℤ) = D.c := by
            obtain ⟨c, e⟩ := D
            simp only at hDe ⊢
            rw [hDe]; simp [DMon.den, npow]
          have hv : ipDen ν' (pinVal s b) = -s * ipDen ν' b := by simp [pinVal, ipDen_smul]
          rw [hD]
          refine ⟨h0, by omega, ?_⟩
          rw [hv, sub_self]; exact dvd_zero _
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ### idem, lower, raise, dsub -/

theorem imDen_idem (B : ℕ → Bool) (ν : ℕ → ℤ) (hB : ∀ x, B x = true → ν x = 0 ∨ ν x = 1) :
    ∀ m, imDen ν (imIdem B m) = imDen ν m := by
  have hA : ∀ m x, imDen ν (imIdemA B x m) = imDen ν (x :: m) := by
    intro m
    induction m with
    | nil => intro x; rfl
    | cons y m ih =>
      intro x
      unfold imIdemA
      split_ifs with h
      · obtain ⟨rfl, hb⟩ := h
        rw [ih, imDen_cons, imDen_cons, imDen_cons]
        rcases hB x hb with h | h <;> simp [h]
      · rw [imDen_cons, ih, imDen_cons ν x (y :: m)]
  intro m
  cases m with
  | nil => rfl
  | cons x m => exact hA m x

theorem ipDen_idem (B : ℕ → Bool) (ν : ℕ → ℤ) (hB : ∀ x, B x = true → ν x = 0 ∨ ν x = 1)
    (p : IPoly) : ipDen ν (ipIdem B p) = ipDen ν p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [ipIdem, List.foldr_cons] at ih ⊢
    rw [ipDen_ins, ih, imDen_idem B ν hB, ipDen_cons]

theorem bitB_ok (dv : ℕ → ℕ) (L : List (ℕ × DMon)) (ν : ℕ → ℤ) (hL : InR dv L ν) :
    ∀ x, bitB L x = true → ν x = 0 ∨ ν x = 1 := by
  intro x hx
  simp only [bitB, beq_iff_eq] at hx
  have := inR_lookup dv L ν hL x _ hx
  rw [den_two] at this
  omega

theorem opIdem_ok (ρ : Val) (R : List (ℕ × DMon)) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opIdem R t = some t') : KeepsD ρ R t t' := by
  simp only [opIdem, Option.some.injEq] at h
  subst h
  refine keeps_body ρ R _ _ rfl rfl hok fun ν _ hR => ?_
  have hB := bitB_ok ρ.dv _ ν hR
  simp only [body_eq, bodyOf, List.map_map]
  congr 2
  · refine List.map_congr_left fun f _ => ?_
    simp [delV, ipDen_idem _ ν hB]
  · refine List.map_congr_left fun f _ => ?_
    simp [phV, ipDen_idem _ ν hB]

theorem ipDen_filterP (ν : ℕ → ℤ) (P : IMon × ℤ → Bool) (p : IPoly) :
    ipDen ν p = ipDen ν (p.filter P) + ipDen ν (p.filter fun u => !P u) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    by_cases hP : P (m, c) = true
    · simp only [List.filter_cons, hP, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        ipDen_cons, ih]; ring
    · simp only [Bool.not_eq_true] at hP
      simp only [List.filter_cons, hP, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        ipDen_cons, ih]; ring

theorem ipDen_divG (ν : ℕ → ℤ) (g : ℤ) (q : IPoly) (h : q.all (fun u => u.2 % g == 0) = true) :
    ipDen ν (q.map fun u => (u.1, u.2 / g)) * g = ipDen ν q := by
  induction q with
  | nil => simp [ipDen]
  | cons t q ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, ipDen_cons]
    rw [← ih h.2, add_mul]
    congr 1
    have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)
    linear_combination imDen ν m * this

theorem den_nil (dv : ℕ → ℕ) (c : ℕ) : (⟨c, []⟩ : DMon).den dv = c := by simp [DMon.den, npow]

theorem den_of_e (dv : ℕ → ℕ) (M : DMon) (h : M.e = []) : M.den dv = M.c := by
  obtain ⟨c, e⟩ := M
  simp only at h
  subst h
  exact den_nil _ _

theorem opLower_ok (ρ : Val) (R : List (ℕ × DMon)) (j x g : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opLower j x g t = some t') : KeepsD ρ R t t' := by
  unfold opLower at h
  split at h
  · next f hf =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨he, hg, hmod, hpos, hall⟩ := hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν _ _ => ?_
    simp only [body_eq, bodyOf]
    congr 1
    have hsplit : ipDen ν t.phs[j].2 =
        ipDen ν (t.phs[j].2.filter (fun u => u.1.contains x)) +
          ipDen ν (t.phs[j].2.filter (fun u => !u.1.contains x)) := ipDen_filterP ν _ _
    have hdiv := ipDen_divG ν g _ hall
    have hcg : t.phs[j].1.c = t.phs[j].1.c / g * g :=
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    refine map_set_prod (phV ρ.dv ν) t.phs j hj _ _ ?_
    simp only [phV, den_nil, den_of_e _ _ he]
    rw [om_sub _ (t.phs[j].1.c / g) g hpos hcg, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (om_ne_zero _ hpos), hsplit, ← hdiv]
    congr 1
    ring
  · simp at h

theorem opRaise_ok (ρ : Val) (R : List (ℕ × DMon)) (j k : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opRaise j k t = some t') : KeepsD ρ R t t' := by
  unfold opRaise at h
  split at h
  · next f g hf hg =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hjk, hfe, hge, hfp, hgp, hmod⟩ := hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    refine keeps_body ρ R _ _ rfl rfl hok fun ν _ _ => ?_
    simp only [body_eq, bodyOf]
    congr 1
    have hA := den_of_e ρ.dv _ hfe
    have hB := den_of_e ρ.dv _ hge
    have hvf : phV ρ.dv ν t.phs[j] ≠ 0 := by
      simp only [phV, hA]; exact zpow_ne_zero _ (om_ne_zero _ hfp)
    have e1 := map_set_prod (phV ρ.dv ν) t.phs j hj (t.phs[j].1, []) (phV ρ.dv ν t.phs[j]) (by
      simp [phV, ipDen])
    have hk1 : k < (t.phs.set j (t.phs[j].1, [])).length := by simpa using hk
    have hl1 : (t.phs.set j (t.phs[j].1, []))[k] = t.phs[k] := by
      simp [List.getElem_set, hjk]
    have hn : t.phs[k].1.c = t.phs[j].1.c * (t.phs[k].1.c / t.phs[j].1.c) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
    have e2 := map_set_prod (phV ρ.dv ν) (t.phs.set j (t.phs[j].1, [])) k hk1
      (t.phs[k].1, ipAdd t.phs[k].2 (ipSmul ((t.phs[k].1.c / t.phs[j].1.c : ℕ) : ℤ) t.phs[j].2))
      (phV ρ.dv ν t.phs[j])⁻¹ (by
        rw [hl1]
        simp only [phV, hA, hB]
        rw [ipDen_add, ipDen_smul, zpow_add₀ (om_ne_zero _ hgp), om_sub _ _ _ hgp hn,
          ← zpow_natCast, ← zpow_mul, mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero _ (om_ne_zero _ hgp)), mul_one])
    rw [← e1, ← e2, mul_assoc, inv_mul_cancel₀ hvf, mul_one]
  · simp at h

theorem opDsub_ok (ρ : Val) (R : List (ℕ × DMon)) (j u : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opDsub R j u t = some t') : KeepsD ρ R t t' := by
  unfold opDsub at h
  split at h
  · next f hf =>
    split at h
    · next a b hlin =>
      split at h
      · next s c ys hs hbits =>
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hs1, hf2, hu, hys⟩ := hc
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
        refine keeps_body ρ R _ _ rfl rfl hok fun ν _ hR => ?_
        have hbit : ∀ y ∈ ys, ν y = 0 ∨ ν y = 1 := by
          intro y hy
          have hl := List.all_eq_true.1 hys y hy
          simp only [beq_iff_eq] at hl
          have := inR_lookup ρ.dv _ ν hR y _ hl
          rw [den_two] at this
          omega
        have hu01 : ν u = 0 ∨ ν u = 1 := by
          have := inR_lookup ρ.dv _ ν hR u _ hu
          rw [den_two] at this
          omega
        obtain ⟨hv, hvd⟩ := parP_den ν c ys hbit
        have hb2 := bitsOf_spec ν b c ys hbits
        obtain ⟨_, _, hpe⟩ := ipLin_spec u _ a b hlin
        simp only [body_eq]
        show bodyOf ρ.dv (t.dels[j] :: t.dels.map (facSub u (parP c ys)))
            (t.phs.map (facSub u (parP c ys))) ν = bodyOf ρ.dv t.dels t.phs ν
        rw [show bodyOf ρ.dv (t.dels[j] :: t.dels.map (facSub u (parP c ys)))
            (t.phs.map (facSub u (parP c ys))) ν = delV ρ.dv ν t.dels[j] *
            bodyOf ρ.dv (t.dels.map (facSub u (parP c ys))) (t.phs.map (facSub u (parP c ys))) ν
          by simp only [bodyOf, List.map_cons, List.prod_cons]; ring, bodyOf_sub]
        rcases delV_cases ρ.dv ν t.dels[j] with h0 | h1
        · rw [h0, zero_mul, bodyOf_zero ρ.dv _ _ ν _ (List.getElem_mem hj) h0]
        · have hd := delV_one ρ.dv ν _ h1
          rw [hf2, den_two, hpe, ipConst_spec a s hs] at hd
          have heq : ipDen ν (parP c ys) = ν u := by
            rcases hs1 with rfl | rfl <;> omega
          rw [h1, one_mul, heq, Function.update_eq_self]
      · simp at h
    · simp at h
  · simp at h

/-! ### csplit, prod1, split, phsplit -/

theorem sBnd_spec (dv : ℕ → ℕ) (L : List (ℕ × DMon)) (ν : ℕ → ℤ) (hL : InR dv L ν) :
    ∀ (p : IPoly) (b : ℤ × ℤ), sBnd L p = some b → b.1 ≤ ipDen ν p ∧ ipDen ν p ≤ b.2
  | [], b, hp => by
    simp only [sBnd, Option.some.injEq] at hp
    subst hp; simp [ipDen]
  | ([], k) :: p, b, hp => by
    simp only [sBnd, Option.map_eq_some_iff] at hp
    obtain ⟨b', hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := sBnd_spec dv L ν hL p b' hq
    rw [ipDen_cons]
    simp only [imDen, List.map_nil, List.prod_nil, mul_one]
    constructor <;> linarith
  | ([y], k) :: p, b, hp => by
    simp only [sBnd] at hp
    split at hp
    · next Q hQ =>
      split_ifs at hp with he
      simp only [Option.map_eq_some_iff] at hp
      obtain ⟨b', hq, rfl⟩ := hp
      obtain ⟨h1, h2⟩ := sBnd_spec dv L ν hL p b' hq
      obtain ⟨hy0, hy1⟩ := inR_lookup dv L ν hL y Q hQ
      rw [den_of_e dv Q he] at hy1
      rw [ipDen_cons]
      simp only [imDen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hlo : min 0 (k * ((Q.c : ℤ) - 1)) ≤ k * ν y := by
        rcases le_total 0 k with hk | hk
        · exact (min_le_left _ _).trans (mul_nonneg hk hy0)
        · exact (min_le_right _ _).trans (by nlinarith)
      have hhi : k * ν y ≤ max 0 (k * ((Q.c : ℤ) - 1)) := by
        rcases le_total 0 k with hk | hk
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · exact le_trans (by nlinarith) (le_max_left _ _)
      constructor <;> (try dsimp only) <;> linarith
    · simp at hp
  | (_ :: _ :: _, _) :: _, b, hp => by simp [sBnd] at hp

theorem opCsplit_ok (ρ : Val) (R : List (ℕ × DMon)) (j : ℕ) (q : IPoly) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opCsplit R j q t = some t') : KeepsD ρ R t t' := by
  unfold opCsplit at h
  split at h
  · next f b hf hb =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨he, h2, hev, hlo, hhi, hall⟩ := hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν _ hR => ?_
    obtain ⟨hq1, hq2⟩ := sBnd_spec ρ.dv _ ν hR q b hb
    simp only [body_eq, bodyOf]
    congr 1
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    refine map_set_prod (delV ρ.dv ν) t.dels j hj _ _ ?_
    have hdiv := ipDen_divG ν 2 _ hall
    rw [ipDen_sub] at hdiv
    have hc2 : ((t.dels[j].1.c : ℕ) : ℤ) = 2 * ((t.dels[j].1.c / 2 : ℕ) : ℤ) := by omega
    have hm : ((t.dels[j].1.c / 2 : ℕ) : ℤ) ≠ 0 := by omega
    have key := dvd_small 2 ((t.dels[j].1.c / 2 : ℕ) : ℤ)
      (ipDen ν ((ipSub t.dels[j].2 q).map fun u => (u.1, u.2 / 2))) (ipDen ν q) (by norm_num) hm
      (by constructor <;> omega)
    have hP : ipDen ν t.dels[j].2 =
        2 * ipDen ν ((ipSub t.dels[j].2 q).map fun u => (u.1, u.2 / 2)) + ipDen ν q := by
      linarith
    have hiff : ((t.dels[j].1.c : ℕ) : ℤ) ∣ ipDen ν t.dels[j].2 ↔ (2 : ℤ) ∣ ipDen ν q ∧
        ((t.dels[j].1.c / 2 : ℕ) : ℤ) ∣
          ipDen ν ((ipSub t.dels[j].2 q).map fun u => (u.1, u.2 / 2)) := by
      rw [hP, hc2]; exact key
    simp only [delV, den_of_e _ _ he, den_two, den_nil]
    by_cases ha : (2 : ℤ) ∣ ipDen ν q <;>
      by_cases hb' : ((t.dels[j].1.c / 2 : ℕ) : ℤ) ∣
        ipDen ν ((ipSub t.dels[j].2 q).map fun u => (u.1, u.2 / 2)) <;> simp [hiff, ha, hb']
  · simp at h

theorem prod1_aux (dv : ℕ → ℕ) (ν : ℕ → ℤ) :
    ∀ (ys : List ℕ), (∀ y ∈ ys, ν y = 0 ∨ ν y = 1) →
      (ys.map fun y => delV dv ν (⟨2, []⟩, ipSub (ipV y) (ipC 1))).prod = ((imDen ν ys : ℤ) : ℂ)
        ∧ (imDen ν ys = 0 ∨ imDen ν ys = 1)
  | [], _ => by simp [imDen]
  | y :: ys, hb => by
    obtain ⟨h1, h2⟩ := prod1_aux dv ν ys fun z hz => hb z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, List.prod_cons, h1, imDen_cons]
    have hdv : delV dv ν (⟨2, []⟩, ipSub (ipV y) (ipC 1)) = ((ν y : ℤ) : ℂ) := by
      simp only [delV, den_two, ipDen_sub, ipDen_V, ipDen_C]
      rcases hb y List.mem_cons_self with h | h <;> simp [h]
    rw [hdv]
    refine ⟨by push_cast; ring, ?_⟩
    rcases hb y List.mem_cons_self with h | h <;> rcases h2 with h' | h' <;> simp [h, h']

theorem opProd1_ok (ρ : Val) (R : List (ℕ × DMon)) (j : ℕ) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : opProd1 R j t = some t') : KeepsD ρ R t t' := by
  unfold opProd1 at h
  split at h
  · next D c ys k hf =>
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨rfl, hodd, hk, _, hys⟩ := hc
    obtain ⟨hj, hjf⟩ := List.getElem?_eq_some_iff.1 hf
    refine keeps_body ρ R _ _ rfl rfl hok fun ν _ hR => ?_
    have hbit : ∀ y ∈ ys, ν y = 0 ∨ ν y = 1 := by
      intro y hy
      have hl := List.all_eq_true.1 hys y hy
      simp only [beq_iff_eq] at hl
      have := inR_lookup ρ.dv _ ν hR y _ hl
      rw [den_two] at this
      omega
    obtain ⟨hp, hm⟩ := prod1_aux ρ.dv ν ys hbit
    simp only [body_eq, bodyOf]
    congr 1
    rw [List.map_append, List.prod_append, List.map_map]
    rw [show (delV ρ.dv ν ∘ fun y => ((⟨2, []⟩ : DMon), ipSub (ipV y) (ipC 1))) =
      (fun y => delV ρ.dv ν (⟨2, []⟩, ipSub (ipV y) (ipC 1))) from rfl, hp]
    refine map_set_prod (delV ρ.dv ν) t.dels j hj _ _ ?_
    rw [hjf]
    have h0' : imDen ν [] = 1 := rfl
    have hc : (2 : ℤ) ∣ c * imDen ν [] + (k * imDen ν ys + ipDen ν []) ↔ imDen ν ys = 1 := by
      rw [h0', ipDen_nil]
      rcases hm with h0 | h0 <;> rcases hk with rfl | rfl <;> rw [h0] <;> omega
    simp only [delV, den_two, ipDen_cons]
    rw [if_pos (by simp [ipDen_nil] : (2 : ℤ) ∣ ipDen ν []), one_mul]
    by_cases hd : (2 : ℤ) ∣ c * imDen ν [] + (k * imDen ν ys + ipDen ν [])
    · rw [if_pos hd, hc.1 hd]; simp
    · rw [if_neg hd]
      rcases hm with h0 | h0
      · rw [h0]; simp
      · exact absurd (hc.2 h0) hd
  · simp at h

theorem omTwoD : om 2 = -1 := by
  unfold om
  rw [show (2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem split_den (ρ : Val) (ν : ℕ → ℤ) (q : IPoly) (t : STm) :
    (splitTm q t).1.den ρ ν + (splitTm q t).2.den ρ ν = t.den ρ ν := by
  unfold STm.den splitTm
  simp only
  rw [← mul_add, ← sumsV_add]
  congr 1
  refine sumsV_congr ρ.dv t.sums _ _ (fun ν' => ?_) ν
  simp only [body_eq, bodyOf, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  have : delV ρ.dv ν' (⟨2, []⟩, q) + delV ρ.dv ν' (⟨2, []⟩, ipAdd q (ipC 1)) = 1 := by
    simp only [delV, den_two, ipDen_add, ipDen_C]
    by_cases h : (2 : ℤ) ∣ ipDen ν' q
    · have : ¬ (2 : ℤ) ∣ ipDen ν' q + 1 := by omega
      simp [h, this]
    · have : (2 : ℤ) ∣ ipDen ν' q + 1 := by omega
      simp [h, this]
  linear_combination ((t.dels.map (delV ρ.dv ν')).prod * (t.phs.map (phV ρ.dv ν')).prod) * this

theorem phsplit_den (ρ : Val) (ν : ℕ → ℤ) (j : ℕ) (t a b : STm) (h : phsplitTm j t = some (a, b)) :
    a.den ρ ν + b.den ρ ν = t.den ρ ν := by
  unfold phsplitTm at h
  split at h
  · next f hf =>
    split_ifs at h with hB
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    set t2 : STm := ⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, ipAdd t.phs[j].2 (ipC 1))],
      t.phs.set j (⟨2, []⟩, [])⟩ with ht2
    have hb : (withQ t2 (-t.c.q)).den ρ ν = -t2.den ρ ν := by
      rw [den_withQ, den_self ρ ν t2]; push_cast; ring
    rw [hb]
    unfold STm.den
    simp only [ht2]
    have hs := sumsV_add ρ.dv t.sums (body ρ.dv ⟨t.c, t.sums, t.dels ++ [(⟨2, []⟩, t.phs[j].2)],
      t.phs.set j (⟨2, []⟩, [])⟩) (fun ν' => -1 * body ρ.dv t2 ν') ν
    rw [sumsV_mul_left] at hs
    rw [show ∀ x y : ℂ, t.c.den ρ * x + -(t.c.den ρ * y) = t.c.den ρ * (x + -1 * y) from
      fun x y => by ring, ← hs]
    congr 1
    refine sumsV_congr ρ.dv t.sums _ _ (fun ν' => ?_) ν
    have e := map_set_prod (phV ρ.dv ν') t.phs j hj (⟨2, []⟩, []) (phV ρ.dv ν' t.phs[j])
      (by simp [phV, ipDen])
    simp only [ht2, body_eq, bodyOf, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rw [← e]
    generalize (List.map (phV ρ.dv ν') (t.phs.set j (⟨2, []⟩, []))).prod = P
    generalize (List.map (delV ρ.dv ν') t.dels).prod = Q
    simp only [phV, hB, den_nil, omTwoD, delV, den_two, ipDen_add, ipDen_C]
    rcases Int.even_or_odd (ipDen ν' t.phs[j].2) with hp | hp
    · have h1 : (2 : ℤ) ∣ ipDen ν' t.phs[j].2 := even_iff_two_dvd.1 hp
      have h2 : ¬ (2 : ℤ) ∣ ipDen ν' t.phs[j].2 + 1 := by omega
      simp [h1, h2, hp.neg_one_zpow]
    · have h1 : ¬ (2 : ℤ) ∣ ipDen ν' t.phs[j].2 := by
        obtain ⟨m, hm⟩ := hp; omega
      have h2 : (2 : ℤ) ∣ ipDen ν' t.phs[j].2 + 1 := by obtain ⟨m, hm⟩ := hp; omega
      simp [h1, h2, hp.neg_one_zpow]
  · simp at h

theorem ipHas_dropV (x : ℕ) (p : IPoly) : ipHas x (ipDropV x p) = false := by
  rw [ipHas_iff]
  intro t ht
  simp only [ipDropV, List.mem_filter, Bool.not_eq_true'] at ht
  exact ht.2

theorem ipDen_half (ν : ℕ → ℤ) (b : IPoly) (h : b.all (fun u => u.2 % 2 == 0) = true) :
    ipDen ν b = 2 * ipDen ν (b.map fun u => (u.1, u.2 / 2)) := by
  induction b with
  | nil => simp [ipDen]
  | cons t b ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, ipDen_cons]
    have e : c = 2 * (c / 2) := by omega
    linear_combination imDen ν m * e + ih h.2

theorem I_eq_om8 : Complex.I = om 8 ^ 2 := I_sub 8 2 (by norm_num) rfl

theorem om4_eq : om 4 = Complex.I := by
  rw [I_sub 4 1 (by norm_num) rfl, pow_one]

theorem om2_eq : om 2 = Complex.I ^ 2 := by
  rw [om_sub 4 2 2 (by norm_num) rfl, om4_eq]

theorem bsF_spec (dv : ℕ → ℕ) (x : ℕ) (f : Fac) (b : IPoly) (h : bsF x f = some b)
    (ν : ℕ → ℤ) (j : ℤ) :
    phV dv (Function.update ν x j) f = phV dv ν (f.1, ipDropV x f.2) * Complex.I ^ (j * ipDen ν b) := by
  obtain ⟨⟨c, e⟩, q⟩ := f
  unfold bsF at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq] at h
  all_goals
    obtain ⟨rfl, hb⟩ := h1
    subst h
    simp only [phV, den_nil]
    rw [ipDen_splitV _ x q, Function.update_self, ipDen_upd_of _ _ _ _ hb,
      ipDen_upd_of _ _ _ _ (ipHas_dropV x q)]
  · subst h2
    rw [ipDen_smul, om2_eq]
    simp only [← zpow_natCast, ← zpow_mul]
    rw [← zpow_add₀ Complex.I_ne_zero]
    congr 1; push_cast; ring
  · subst h3
    rw [ipDen_smul, om4_eq, ← zpow_add₀ Complex.I_ne_zero]
    congr 1; ring
  · obtain ⟨rfl, hev⟩ := h4
    rw [ipDen_half ν _ hev, I_eq_om8]
    simp only [← zpow_natCast, ← zpow_mul]
    rw [← zpow_add₀ (om_ne_zero 8 (by norm_num))]
    congr 1; push_cast; ring

theorem bsPhs_spec (dv : ℕ → ℕ) (x : ℕ) : ∀ (ps : List Fac) (F G : IPoly) (ps' : List Fac),
    bsPhs x F ps = some (G, ps') → ∀ (ν : ℕ → ℤ) (j : ℤ),
      (ps.map (phV dv (Function.update ν x j))).prod * Complex.I ^ (j * ipDen ν F) =
        (ps'.map (phV dv ν)).prod * Complex.I ^ (j * ipDen ν G)
  | [], F, G, ps', h, ν, j => by
    simp only [bsPhs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | f :: ps, F, G, ps', h, ν, j => by
    simp only [bsPhs] at h
    split_ifs at h with hx
    · split at h
      · next b hb =>
        split at h
        · next G' r hr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := bsPhs_spec dv x ps _ _ _ hr ν j
          rw [ipDen_add, mul_add, zpow_add₀ Complex.I_ne_zero] at ih
          simp only [List.map_cons, List.prod_cons, bsF_spec dv x f b hb ν j]
          linear_combination phV dv ν (f.1, ipDropV x f.2) * ih
        · simp at h
      · simp at h
    · split at h
      · next G' r hr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := bsPhs_spec dv x ps _ _ _ hr ν j
        simp only [List.map_cons, List.prod_cons]
        have : phV dv (Function.update ν x j) f = phV dv ν f := by
          simp only [Bool.not_eq_true] at hx
          simp only [phV, ipDen_upd_of _ _ _ _ hx]
        rw [this, mul_assoc, ih, mul_assoc]
      · simp at h

theorem rt2_om8 : rt 2 * om 8 = 1 + Complex.I := by
  rw [rt_sub2 8 1 (by norm_num) rfl, I_eq_om8]
  have := om_pow_self 8 (by norm_num)
  linear_combination this

theorem rt2_om8' : rt 2 * om 8 ^ 7 = 1 - Complex.I := by
  rw [rt_sub2 8 1 (by norm_num) rfl, I_eq_om8]
  have := om_pow_self 8 (by norm_num)
  have h6 : om 8 ^ 6 = -(om 8 ^ 2) := by
    have h4 : om 8 ^ 4 = -1 := by
      have : (om 8 ^ 2) ^ 2 = -1 := by rw [← I_eq_om8, Complex.I_sq]
      rw [← this]; ring
    linear_combination (om 8 ^ 2) * h4
  linear_combination (1 + om 8 ^ 6) * this + h6

theorem bsum_one (F : ℤ) :
    1 + Complex.I ^ F = rt 2 * om 8 * (if (4 : ℤ) ∣ F - 1 then 1 else 0) +
      rt 2 * om 8 ^ 7 * (if (4 : ℤ) ∣ F + 1 then 1 else 0) + 2 * (if (4 : ℤ) ∣ F then 1 else 0) := by
  rw [rt2_om8, rt2_om8']
  have hI : Complex.I ^ F = Complex.I ^ (F % 4) := by
    have hF : F = F % 4 + 4 * (F / 4) := by omega
    conv_lhs => rw [hF, zpow_add₀ Complex.I_ne_zero, zpow_mul]
    simp [Complex.I_pow_four]
  rw [hI]
  have h4 := Int.emod_nonneg F (by norm_num : (4 : ℤ) ≠ 0)
  have h4' := Int.emod_lt_of_pos F (by norm_num : (0 : ℤ) < 4)
  interval_cases hr : F % 4
  · have a : ¬ (4 : ℤ) ∣ F - 1 := by omega
    have b : ¬ (4 : ℤ) ∣ F + 1 := by omega
    have c : (4 : ℤ) ∣ F := by omega
    simp [a, b, c]; norm_num
  · have a : (4 : ℤ) ∣ F - 1 := by omega
    have b : ¬ (4 : ℤ) ∣ F + 1 := by omega
    have c : ¬ (4 : ℤ) ∣ F := by omega
    simp [a, b, c]
  · have a : ¬ (4 : ℤ) ∣ F - 1 := by omega
    have b : ¬ (4 : ℤ) ∣ F + 1 := by omega
    have c : ¬ (4 : ℤ) ∣ F := by omega
    simp [a, b, c]
  · have a : ¬ (4 : ℤ) ∣ F - 1 := by omega
    have b : (4 : ℤ) ∣ F + 1 := by omega
    have c : ¬ (4 : ℤ) ∣ F := by omega
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_three]
    simp [a, b, c]; try ring

theorem bsum_den (ρ : Val) (hρ : ρ.OK) (ν : ℕ → ℤ) (p : ℕ) (t a b c : STm)
    (hnd : (t.sums.map (·.1)).Nodup) (h : bsumTm p t = some (a, b, c)) :
    a.den ρ ν + b.den ρ ν + c.den ρ ν = t.den ρ ν := by
  unfold bsumTm at h
  split at h
  · next x M hx =>
    split_ifs at h with hc
    split at h
    · next G ps hb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, hfree⟩ := hc
      obtain ⟨hp, hpx⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hsp, her⟩ := sums_split t.sums p hp
      have hxn := not_mem_split t.sums p hp hnd
      rw [hpx] at hxn
      have key : ∀ ν', ∑ j ∈ Finset.range ((⟨2, []⟩ : DMon).den ρ.dv),
          body ρ.dv t (Function.update ν' x j) =
          rt 2 * om 8 * body ρ.dv ⟨t.c, t.sums.eraseIdx p,
            t.dels ++ [(⟨4, []⟩, ipSub G (ipC 1))], ps⟩ ν' +
          rt 2 * om 8 ^ 7 * body ρ.dv ⟨t.c, t.sums.eraseIdx p,
            t.dels ++ [(⟨4, []⟩, ipAdd G (ipC 1))], ps⟩ ν' +
          2 * body ρ.dv ⟨t.c, t.sums.eraseIdx p, t.dels ++ [(⟨4, []⟩, G)], ps⟩ ν' := by
        intro ν'
        have hds : ∀ j : ℤ, (t.dels.map (delV ρ.dv (Function.update ν' x j))).prod =
            (t.dels.map (delV ρ.dv ν')).prod := by
          intro j
          have := bodyOf_upd ρ.dv x t.dels [] (by simpa using hfree) ν' j
          simpa [bodyOf] using this
        have hph := bsPhs_spec ρ.dv x t.phs [] G ps hb ν'
        simp only [show ipDen ν' [] = 0 from rfl, mul_zero, zpow_zero, mul_one] at hph
        simp only [body_eq, bodyOf, hds, hph, den_nil, Finset.sum_range_succ,
          Finset.sum_range_zero, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, delV, ipDen_sub, ipDen_add, ipDen_C]
        have e := bsum_one (ipDen ν' G)
        push_cast
        simp only [zero_mul, zpow_zero, one_mul, zero_add]
        linear_combination ((t.dels.map (delV ρ.dv ν')).prod * (ps.map (phV ρ.dv ν')).prod) * e
      unfold STm.den
      simp only
      conv_rhs => rw [hsp, hpx, sumsV_pull ρ.dv _ _ x _ hxn, ← her,
        sumsV_congr ρ.dv _ _ _ key, sumsV_add, sumsV_add, sumsV_mul_left, sumsV_mul_left,
        sumsV_mul_left]
      have r2 : (CMon.rtC 2 1).den ρ = rt 2 := by
        rw [rtC_den ρ 2 (by norm_num)]; simp
      have e1 : (CMon.exQ (1 / 8)).den ρ = om 8 := by
        rw [exQ_den, ex_of 8 1 0 (θ := ((1 / 8 : ℚ) : ℝ)) (by norm_num) (by push_cast; ring), pow_one]
      have e2 : (CMon.exQ (-1 / 8)).den ρ = om 8 ^ 7 := by
        rw [exQ_den]; exact ex_of 8 7 (-1) (θ := ((-1 / 8 : ℚ) : ℝ)) (by norm_num) (by push_cast; ring)
      simp only [CMon.den_mul ρ hρ, r2, e1, e2, ofQ_den]
      unfold body
      push_cast
      ring
    · simp at h
  · simp at h

/-! ### rad -/

theorem rt_list (l : List ℕ) : (l.map rt).prod = rt l.prod := by
  induction l with
  | nil => simp [rt]
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, rt_mul, ih]

theorem opRad_ok (ρ : Val) (R : List (ℕ × DMon)) (s m : ℕ) (t t' : STm)
    (h : opRad s m t = some t') : KeepsD ρ R t t' := by
  have h1 : rt 1 = 1 := by simp [rt]
  unfold opRad at h
  split_ifs at h with hc hm <;> simp only [Option.some.injEq] at h <;> subst h <;>
    intro ν _ _ <;> unfold STm.den body <;> congr 1 <;>
    simp only [CMon.den, rt_list, hc, rt_mul, rt_sq, Rat.cast_mul, Rat.cast_natCast]
  · subst hm
    simp only [List.prod_nil, h1]
    ring
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    ring

/-! ## Runs -/

theorem dgOp_ok (ρ : Val) (hρ : ρ.OK) (R : List (ℕ × DMon)) (o : DgOp) (t t' : STm)
    (hok : sumsOK R t.sums = true) (h : dgOp R o t = some t') : KeepsD ρ R t t' := by
  cases o with
  | pin p j => exact opPin_ok ρ hρ R p j t t' hok h
  | comb j k c => exact opComb_ok ρ R j k c t t' hok h
  | merge j i => exact opMerge_ok ρ hρ R j i t t' hok h
  | pchar p i k => exact opPchar_ok ρ hρ R p i k t t' hok h
  | dsplit j i => exact opSplit_ok ρ hρ R j i t t' hok h
  | impl j i => exact opImpl_ok ρ hρ R j i t t' hok h
  | par p j => exact opPar_ok ρ hρ R p j t t' hok h
  | bpin p j => exact opBpin_ok ρ hρ R p j t t' hok h
  | idem => exact opIdem_ok ρ R t t' hok h
  | lower j x g => exact opLower_ok ρ R j x g t t' hok h
  | raise j k => exact opRaise_ok ρ R j k t t' hok h
  | dsub j u => exact opDsub_ok ρ R j u t t' hok h
  | csplit j q => exact opCsplit_ok ρ R j q t t' hok h
  | prod1 j => exact opProd1_ok ρ R j t t' hok h
  | rad s m => exact opRad_ok ρ R s m t t' h

/-- A step on the expression: `nfEx`, or a step on one term. -/
inductive DgStep where
  | nf
  | op (k : ℕ) (o : DgOp)
  | split (k : ℕ) (q : IPoly)
  | phsplit (k j : ℕ)
  | bsum (k p : ℕ)
  deriving DecidableEq, Repr

/-- The steps in turn. -/
def dgRun (fl : List ℕ) (R : List (ℕ × DMon)) : List DgStep → List STm → Option (List STm)
  | [], e => some e
  | .nf :: s, e => dgRun fl R s (nfEx fl e)
  | .op k o :: s, e =>
    match e[k]? with
    | some t =>
      if sumsOK R t.sums then
        match dgOp R o t with
        | some t' => dgRun fl R s (e.set k t')
        | none => none
      else none
    | none => none
  | .split k q :: s, e =>
    match e[k]? with
    | some t => dgRun fl R s (e.set k (splitTm q t).1 ++ [(splitTm q t).2])
    | none => none
  | .phsplit k j :: s, e =>
    match e[k]? with
    | some t =>
      match phsplitTm j t with
      | some (a, b) => dgRun fl R s (e.set k a ++ [b])
      | none => none
    | none => none
  | .bsum k p :: s, e =>
    match e[k]? with
    | some t =>
      if sumsOK R t.sums then
        match bsumTm p t with
        | some (a, b, c) => dgRun fl R s (e.set k a ++ [b, c])
        | none => none
      else none
    | none => none

theorem exDen_set (ρ : Val) (ν : ℕ → ℤ) (e : List STm) (k : ℕ) (hk : k < e.length) (t' : STm)
    (h : t'.den ρ ν = e[k].den ρ ν) : exDen ρ ν (e.set k t') = exDen ρ ν e := by
  unfold exDen
  rw [List.map_set]
  congr 1
  have : STm.den ρ ν t' = (e.map (STm.den ρ ν))[k]'(by simpa using hk) := by simpa using h
  rw [this, List.set_getElem_self]

theorem exDen_setApp (ρ : Val) (ν : ℕ → ℤ) (e : List STm) (k : ℕ) (hk : k < e.length)
    (a b : STm) (h : a.den ρ ν + b.den ρ ν = e[k].den ρ ν) :
    exDen ρ ν (e.set k a ++ [b]) = exDen ρ ν e := by
  rw [exDen_append, exDen_cons, exDen_nil, add_zero]
  have e1 := exDen_set ρ ν e k hk e[k] rfl
  unfold exDen at e1 ⊢
  rw [List.map_set] at e1 ⊢
  have h1 := List.sum_set (e.map (STm.den ρ ν)) k (a.den ρ ν)
  have h2 := List.sum_set (e.map (STm.den ρ ν)) k (e[k].den ρ ν)
  rw [e1] at h2
  simp only [List.length_map, hk, if_true] at h1 h2
  rw [h1, h2, ← h]
  ring
theorem exDen_setApp2 (ρ : Val) (ν : ℕ → ℤ) (e : List STm) (k : ℕ) (hk : k < e.length)
    (a b c : STm) (h : a.den ρ ν + b.den ρ ν + c.den ρ ν = e[k].den ρ ν) :
    exDen ρ ν (e.set k a ++ [b, c]) = exDen ρ ν e := by
  rw [exDen_append, exDen_cons, exDen_cons, exDen_nil, add_zero]
  have e1 := exDen_set ρ ν e k hk e[k] rfl
  unfold exDen at e1 ⊢
  rw [List.map_set] at e1 ⊢
  have h1 := List.sum_set (e.map (STm.den ρ ν)) k (a.den ρ ν)
  have h2 := List.sum_set (e.map (STm.den ρ ν)) k (e[k].den ρ ν)
  rw [e1] at h2
  simp only [List.length_map, hk, ite_true] at h1 h2
  rw [h1, h2, ← h]
  ring

theorem dgRun_ok (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ) (R : List (ℕ × DMon)) :
    ∀ (s : List DgStep) (e e' : List STm), dgRun fl R s e = some e' → ∀ ν, DimsOK ρ.dv ν →
      InR ρ.dv R ν → exDen ρ ν e' = exDen ρ ν e
  | [], e, e', h, ν, _, _ => by simp only [dgRun, Option.some.injEq] at h; rw [h]
  | .nf :: s, e, e', h, ν, hν, hR => by
    rw [dgRun_ok ρ hρ fl hfl R s _ e' h ν hν hR, nfEx_den ρ hρ fl hfl]
  | .op k o :: s, e, e', h, ν, hν, hR => by
    simp only [dgRun] at h
    split at h
    · next t ht =>
      split_ifs at h with hok
      split at h
      · next t' ho =>
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        rw [dgRun_ok ρ hρ fl hfl R s _ e' h ν hν hR,
          exDen_set ρ ν e k hk t' (dgOp_ok ρ hρ R o _ t' hok ho ν hν hR)]
      · simp at h
    · simp at h
  | .split k q :: s, e, e', h, ν, hν, hR => by
    simp only [dgRun] at h
    split at h
    · next t ht =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ht
      rw [dgRun_ok ρ hρ fl hfl R s _ e' h ν hν hR,
        exDen_setApp ρ ν e k hk _ _ (split_den ρ ν q e[k])]
    · simp at h
  | .phsplit k j :: s, e, e', h, ν, hν, hR => by
    simp only [dgRun] at h
    split at h
    · next t ht =>
      split at h
      · next a b hp =>
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        rw [dgRun_ok ρ hρ fl hfl R s _ e' h ν hν hR,
          exDen_setApp ρ ν e k hk _ _ (phsplit_den ρ ν j e[k] a b hp)]
      · simp at h
    · simp at h
  | .bsum k p :: s, e, e', h, ν, hν, hR => by
    simp only [dgRun] at h
    split at h
    · next t ht =>
      split_ifs at h with hok
      split at h
      · next a b c hb =>
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        rw [dgRun_ok ρ hρ fl hfl R s _ e' h ν hν hR, exDen_setApp2 ρ ν e k hk _ _ _
          (bsum_den ρ hρ ν p e[k] a b c (sumsOK_spec R _ hok).1 hb)]
      · simp at h
    · simp at h

/-! ## Equality -/

/-- The labels of `R` below `DV0`, boundary labels of dimension `p.2`; the steps of the
certificate. -/
abbrev DgCert := List (ℕ × DMon) × List DgStep

/-- Every label below `DV0`, and the steps leave nothing. -/
def dgOK (fl : List ℕ) (dc : DgCert) (e : List STm) : Bool :=
  e.all (fun t => (tmVars t).all (· < DV0)) &&
    match dgRun fl dc.1 dc.2 e with
    | some e' => e'.isEmpty
    | none => false

theorem exDen_reads (ρ : Val) (e : List STm) (ν ν' : ℕ → ℤ)
    (h : ∀ t ∈ e, ∀ x ∈ tmVars t, ν x = ν' x) : exDen ρ ν e = exDen ρ ν' e := by
  induction e with
  | nil => rfl
  | cons t e ih =>
    rw [exDen_cons, exDen_cons, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
    congr 1
    unfold STm.den
    rw [sumsV_reads ρ.dv (tmVars t) (body ρ.dv t) (body_reads ρ.dv t) t.sums ν ν'
      (h t List.mem_cons_self)]

theorem dgOK_zero (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ) (dc : DgCert)
    (e : List STm) (h : dgOK fl dc e = true) (ν : ℕ → ℤ) (hR : InR ρ.dv dc.1 ν)
    (hRl : ∀ p ∈ dc.1, p.1 < DV0) : exDen ρ ν e = 0 := by
  unfold dgOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hr⟩ := h
  split at hr
  · next e' he =>
    have hR' : InR ρ.dv dc.1 (withDims ρ.dv ν) := by
      intro p hp
      have := hR p hp
      simp only [withDims, if_pos (hRl p hp)]
      exact this
    have := dgRun_ok ρ hρ fl hfl dc.1 dc.2 e e' he _ (withDims_ok ρ.dv ν) hR'
    rw [List.isEmpty_iff.1 hr] at this
    rw [exDen_reads ρ e ν (withDims ρ.dv ν) fun t ht x hx => by
      simp only [withDims, if_pos (hv t ht x hx)], ← this]
    rfl
  · simp at hr

theorem dgRun_append (fl : List ℕ) (R : List (ℕ × DMon)) (s2 : List DgStep) :
    ∀ (s1 : List DgStep) (e : List STm),
      dgRun fl R (s1 ++ s2) e = (dgRun fl R s1 e).bind (dgRun fl R s2)
  | [], _ => rfl
  | .nf :: s1, e => dgRun_append fl R s2 s1 _
  | .op k o :: s1, e => by
    simp only [List.cons_append, dgRun]
    cases e[k]? with
    | none => rfl
    | some t =>
      simp only
      split_ifs
      · cases dgOp R o t with
        | none => rfl
        | some t' => exact dgRun_append fl R s2 s1 _
      · rfl
  | .split k q :: s1, e => by
    simp only [List.cons_append, dgRun]
    cases e[k]? with
    | none => rfl
    | some t => exact dgRun_append fl R s2 s1 _
  | .phsplit k j :: s1, e => by
    simp only [List.cons_append, dgRun]
    cases e[k]? with
    | none => rfl
    | some t =>
      simp only
      cases phsplitTm j t with
      | none => rfl
      | some ab => exact dgRun_append fl R s2 s1 _
  | .bsum k p :: s1, e => by
    simp only [List.cons_append, dgRun]
    cases e[k]? with
    | none => rfl
    | some t =>
      simp only
      split_ifs
      · cases bsumTm p t with
        | none => rfl
        | some abc => exact dgRun_append fl R s2 s1 _
      · rfl

/-- `dgRun` through `s1` then `s2`. -/
theorem dgRun_step (fl : List ℕ) (R : List (ℕ × DMon)) (s1 s2 : List DgStep) (e e1 e2 : List STm)
    (h1 : dgRun fl R s1 e = some e1) (h2 : dgRun fl R s2 e1 = some e2) :
    dgRun fl R (s1 ++ s2) e = some e2 := by
  rw [dgRun_append, h1]; exact h2

theorem dgOK_of (fl : List ℕ) (dc : DgCert) (e : List STm)
    (hv : e.all (fun t => (tmVars t).all (· < DV0)) = true) (h : dgRun fl dc.1 dc.2 e = some []) :
    dgOK fl dc e = true := by
  unfold dgOK
  rw [hv, h]
  rfl

/-- Each pair `(l, D)` of `R`: `l` below `DV0`, a boundary label of dimension `D`. -/
def labOKD (labs : List (ℕ × ℕ)) (IX : List ℕ) (dt : ℕ → DMon) (bnd : List ℕ)
    (R : List (ℕ × DMon)) : Bool :=
  R.all fun p => decide (p.1 < DV0) && bnd.contains p.1 &&
    IX.contains ((labs.lookup p.1).getD 0) && dt ((labs.lookup p.1).getD 0) == p.2

theorem labOKD_in (E : Env) (ρ : Val) (dt : ℕ → DMon) (labs : List (ℕ × ℕ)) (IX : List ℕ)
    (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv) (hL : E.labs = labs) (bnd : List ℕ)
    (R : List (ℕ × DMon)) (h : labOKD labs IX dt bnd R = true) (σ : ℕ → ℕ)
    (hσ : InRange E bnd σ) : InR ρ.dv R (fun x => (σ x : ℤ)) ∧ ∀ p ∈ R, p.1 < DV0 := by
  unfold labOKD at h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hq := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hq
    obtain ⟨⟨⟨_, hb⟩, hi⟩, hk⟩ := hq
    refine ⟨by positivity, ?_⟩
    have hlt := hσ p.1 hb
    unfold labDim at hlt
    rw [hL, hE _ hi, hk] at hlt
    show (σ p.1 : ℤ) < _
    exact_mod_cast hlt
  · have hq := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.1.1.1

/-- `symCheck` with the steps of `dc` on the difference and the labels' ranges by `labOKD`. -/
def symCheckD (dc : DgCert) (fl : List ℕ) (dt : ℕ → DMon)
    (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (N0 N1 : Net) (S0 S1 : List STm) : Bool :=
  N0.bnd.isPerm N1.bnd && labOKD labs IX dt N0.bnd dc.1 && netChk fl dt pt rl labs IX N0 &&
    netChk fl dt pt rl labs IX N1 && exConst S0 && exConst S1 &&
    match trNet fl dt pt rl labs N0, trNet fl dt pt rl labs N1 with
    | some e0, some e1 => exMulOK S0 e0 && exMulOK (exNeg S1) e1 &&
        dgOK fl dc (exMul S0 e0 ++ exMul (exNeg S1) e1)
    | _, _ => false

theorem equal_symD (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dc : DgCert)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N0 N1 : Net) (S0 S1 : List STm) (s0 s1 : ℂ)
    (hs0 : s0 = exDen ρ (fun _ => 0) S0) (hs1 : s1 = exDen ρ (fun _ => 0) S1)
    (h : symCheckD dc fl dt pt rl labs IX N0 N1 S0 S1 = true) : Equal E s0 N0 s1 N1 := by
  unfold symCheckD at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hperm, hlab⟩, hc0⟩, hc1⟩, hk0⟩, hk1⟩, hrest⟩ := h
  have hp : N0.bnd.Perm N1.bnd := List.isPerm_iff.1 hperm
  split at hrest
  · next e0 e1 ht0 ht1 =>
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨hm0, hm1⟩, hdg⟩ := hrest
    refine ⟨hp, fun σ hσ => ?_⟩
    set ν : ℕ → ℤ := fun x => (σ x : ℤ)
    obtain ⟨hin, hlt⟩ := labOKD_in E ρ dt labs IX hE hL N0.bnd dc.1 hlab σ hσ
    have hz := dgOK_zero ρ hρ fl hfl dc _ hdg ν hin hlt
    rw [exDen_append, exDen_mul ρ hρ _ _ hm0, exDen_mul ρ hρ _ _ hm1, exDen_neg,
      ← eval_tr E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N0 e0 hc0 ht0 σ hσ,
      ← eval_tr E ρ hρ fl hfl dt pt rl labs IX hE hP hT hL N1 e1 hc1 ht1 σ (hσ.perm hp),
      exDen_const ρ S0 hk0 ν (fun _ => 0), exDen_const ρ S1 hk1 ν (fun _ => 0), ← hs0,
      ← hs1] at hz
    linear_combination hz
  · simp at hrest

/-- `equal_symS` with the steps of `dc` on the difference and the labels' ranges by `labOKD`. -/
theorem equal_symSD (E : Env) (ρ : Val) (hρ : ρ.OK) (fl : List ℕ) (hfl : FloorOK fl ρ)
    (dt : ℕ → DMon) (pt : ℕ → List (ℕ × CMon)) (rl : ℕ → DMon × List ℤ) (labs : List (ℕ × ℕ))
    (IX : List ℕ) (hE : ∀ i ∈ IX, E.dimv i = (dt i).den ρ.dv)
    (hP : ∀ ph j, ex (E.phase ph j) = phF ρ (pt ph) j * rV ρ (rl ph) j) (hT : CpOK pt rl)
    (hL : E.labs = labs) (N0 N1 : Net) (S0 S1 : List STm) (s0 s1 : ℂ)
    (hs0 : s0 = exDen ρ (fun _ => 0) S0) (hs1 : s1 = exDen ρ (fun _ => 0) S1)
    (nf0 nf1 : ℕ → List STm → List STm) (hnf0 : ∀ i e ν, exDen ρ ν (nf0 i e) = exDen ρ ν e)
    (hnf1 : ∀ i e ν, exDen ρ ν (nf1 i e) = exDen ρ ν e) (e0 e1 : List STm)
    (h0 : trNetG nf0 dt pt rl labs N0 = some e0) (h1 : trNetG nf1 dt pt rl labs N1 = some e1)
    (hp : N0.bnd.isPerm N1.bnd = true) (hc0 : netChk fl dt pt rl labs IX N0 = true)
    (hc1 : netChk fl dt pt rl labs IX N1 = true) (hk : (exConst S0 && exConst S1) = true)
    (hm : (exMulOK S0 e0 && exMulOK (exNeg S1) e1) = true) (dc : DgCert)
    (hz : dgOK fl dc (exMul S0 e0 ++ exMul (exNeg S1) e1) = true)
    (hR : labOKD labs IX dt N0.bnd dc.1 = true) :
    Equal E s0 N0 s1 N1 := by
  simp only [Bool.and_eq_true] at hk hm
  obtain ⟨hk0, hk1⟩ := hk
  obtain ⟨hm0, hm1⟩ := hm
  have hp' : N0.bnd.Perm N1.bnd := List.isPerm_iff.1 hp
  refine ⟨hp', fun σ hσ => ?_⟩
  set ν : ℕ → ℤ := fun x => (σ x : ℤ)
  obtain ⟨hin, hlt⟩ := labOKD_in E ρ dt labs IX hE hL N0.bnd dc.1 hR σ hσ
  have hz' := dgOK_zero ρ hρ fl hfl dc _ hz ν hin hlt
  rw [exDen_append, exDen_mul ρ hρ _ _ hm0, exDen_mul ρ hρ _ _ hm1, exDen_neg,
    ← eval_trG E ρ hρ fl hfl nf0 hnf0 dt pt rl labs IX hE hP hT hL N0 e0 hc0 h0 σ hσ,
    ← eval_trG E ρ hρ fl hfl nf1 hnf1 dt pt rl labs IX hE hP hT hL N1 e1 hc1 h1 σ (hσ.perm hp'),
    exDen_const ρ S0 hk0 ν (fun _ => 0), exDen_const ρ S1 hk1 ν (fun _ => 0), ← hs0,
    ← hs1] at hz'
  linear_combination hz'

end ArchytasZX.Sym
