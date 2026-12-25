/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck

/-!
# Equalities of scalars

`scal_any` closes the reading of a scalar: by `scal`, with roots of small squares and products, by the
values of the eighth roots (`scal_eighth`), as a number and a phase (`scal_turn`), or with each phase
written as a power of one root of one (`scal_roots`).
-/

namespace ArchytasZX.Read

/-! ## Values -/

theorem Ex.val_pi (ρ : ℕ → ℂ) : (Ex.var 28777).val ρ = Real.pi := ite_eq_left rfl

theorem Ex.val_I (ρ : ℕ → ℂ) : (Ex.var 73).val ρ = Complex.I :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_sqrt (ρ : ℕ → ℂ) (a : Ex) :
    (Ex.call 1936814708 a).val ρ = a.val ρ ^ (1 / 2 : ℂ) := ite_eq_left rfl

theorem Ex.val_exp (ρ : ℕ → ℂ) (a : Ex) : (Ex.call 6649968 a).val ρ = Complex.exp (a.val ρ) :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem Ex.val_num (ρ : ℕ → ℂ) (n : ℕ) : (Ex.num n).val ρ = n := rfl
theorem Ex.val_neg (ρ : ℕ → ℂ) (a : Ex) : (Ex.neg a).val ρ = -a.val ρ := rfl
theorem Ex.val_add (ρ : ℕ → ℂ) (a b : Ex) : (Ex.add a b).val ρ = a.val ρ + b.val ρ := rfl
theorem Ex.val_sub (ρ : ℕ → ℂ) (a b : Ex) : (Ex.sub a b).val ρ = a.val ρ - b.val ρ := rfl
theorem Ex.val_mul (ρ : ℕ → ℂ) (a b : Ex) : (Ex.mul a b).val ρ = a.val ρ * b.val ρ := rfl
theorem Ex.val_div (ρ : ℕ → ℂ) (a b : Ex) : (Ex.div a b).val ρ = a.val ρ / b.val ρ := rfl
theorem Ex.val_pow (ρ : ℕ → ℂ) (a b : Ex) : (Ex.pow a b).val ρ = a.val ρ ^ b.val ρ := rfl

/-! ## A number and a phase -/

theorem turn_pow (x : ℂ) : (-1 : ℂ) ^ x = 1 * Complex.exp (Real.pi * Complex.I * x) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, one_mul]

theorem turn_exp (x : ℂ) : Complex.exp x = 1 * Complex.exp x := (one_mul _).symm

theorem turn_om (d : ℕ) : om d = 1 * Complex.exp (2 * Real.pi * Complex.I / d) := (one_mul _).symm

theorem turn_I : Complex.I = 1 * Complex.exp (Real.pi / 2 * Complex.I) := by
  rw [Complex.exp_pi_div_two_mul_I, one_mul]

theorem turn_num (z : ℂ) : z = z * Complex.exp 0 := by simp

theorem turn_neg {z c a : ℂ} (h : z = c * Complex.exp a) : -z = -c * Complex.exp a := by
  rw [h, neg_mul]

theorem turn_mul {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b) :
    z * w = c * e * Complex.exp (a + b) := by rw [hz, hw, Complex.exp_add]; ring

theorem turn_div {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b) :
    z / w = c / e * Complex.exp (a - b) := by
  rw [hz, hw, Complex.exp_sub, mul_div_mul_comm]

theorem turn_inv {z c a : ℂ} (h : z = c * Complex.exp a) : z⁻¹ = c⁻¹ * Complex.exp (-a) := by
  rw [h, mul_inv, Complex.exp_neg]

theorem turn_npow {z c a : ℂ} (h : z = c * Complex.exp a) (n : ℕ) :
    z ^ n = c ^ n * Complex.exp (n * a) := by rw [h, mul_pow, Complex.exp_nat_mul]

theorem turn_conj {z c a : ℂ} (h : z = c * Complex.exp a) :
    (starRingEnd ℂ) z = (starRingEnd ℂ) c * Complex.exp ((starRingEnd ℂ) a) := by
  rw [h, map_mul, Complex.exp_conj]

/-- Two phases `m` half turns apart. -/
theorem eq_of_turn {z w c e a b : ℂ} (hz : z = c * Complex.exp a) (hw : w = e * Complex.exp b)
    (H : ∃ m : ℤ, a = b + m * (Real.pi * Complex.I) ∧ totL [] [] * (c * (-1) ^ m) = e) :
    z = w := by
  obtain ⟨m, h, hc⟩ := H
  rw [hz, hw, h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← hc]
  simp only [totL, List.map, List.prod_nil, mul_one, one_mul]
  ring

/-- Closes an equality of phases. -/
macro "same_turn" : tactic => `(tactic| (
  try simp only [map_mul, map_div₀, map_neg, map_zero, map_one, map_add, map_sub, map_natCast,
    map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring1))

open Lean Meta in
/-- `r + p π + i I + t π I`. -/
structure TurnVal where
  r : Rat := 0
  p : Rat := 0
  i : Rat := 0
  t : Rat := 0

open Lean Meta in
/-- The value of a term over π and I without a square of π. -/
partial def turnVal (e : Expr) : MetaM (Option TurnVal) := do
  let e := e.consumeMData
  let two (a b : Expr) (f : TurnVal → TurnVal → Option TurnVal) : MetaM (Option TurnVal) := do
    let some x ← turnVal a | return none
    let some y ← turnVal b | return none
    return f x y
  let mul (x y : TurnVal) : Option TurnVal :=
    if (x.p != 0 || x.t != 0) && (y.p != 0 || y.t != 0) then none else
      some ⟨x.r * y.r - x.i * y.i, x.r * y.p + x.p * y.r - x.i * y.t - x.t * y.i,
        x.r * y.i + x.i * y.r, x.r * y.t + x.t * y.r + x.p * y.i + x.i * y.p⟩
  let inv (x : TurnVal) : Option TurnVal :=
    if x.r == 0 || x.p != 0 || x.i != 0 || x.t != 0 then none else some { r := 1 / x.r }
  let nat (n : Expr) : MetaM (Option ℕ) := do
    match n.consumeMData.rawNatLit? with
    | some k => return some k
    | none => getNatValue? n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return (← nat n).map fun k => { r := k }
  | (``Nat.cast, #[_, _, n]) => return (← nat n).map fun k => { r := k }
  | (``Real.pi, #[]) => return some { p := 1 }
  | (``Complex.I, #[]) => return some { i := 1 }
  | (``Complex.ofReal, #[x]) => turnVal x
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    two a b fun x y => some ⟨x.r + y.r, x.p + y.p, x.i + y.i, x.t + y.t⟩
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    two a b fun x y => some ⟨x.r - y.r, x.p - y.p, x.i - y.i, x.t - y.t⟩
  | (``HMul.hMul, #[_, _, _, _, a, b]) => two a b mul
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => two a b fun x y => (inv y).bind (mul x)
  | (``Neg.neg, #[_, _, a]) => return (← turnVal a).map fun x => ⟨-x.r, -x.p, -x.i, -x.t⟩
  | (``Inv.inv, #[_, _, a]) => return (← turnVal a).bind inv
  | (``DFunLike.coe, #[_, _, _, _, f, a]) =>
    if f.isAppOf ``starRingEnd then return (← turnVal a).map fun x => ⟨x.r, x.p, -x.i, -x.t⟩
    else return none
  | _ => return none

open Lean Elab Tactic Meta in
/-- Gives the number of half turns between the two phases of `eq_of_turn` and closes their equation. -/
elab "half_turns" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let (``Exists, #[_, .lam _ _ body _]) := t.getAppFnArgs | throwError "no half turns"
  let (``And, #[h, _]) := body.getAppFnArgs | throwError "no half turns"
  let (``Eq, #[_, a, r]) := h.getAppFnArgs | throwError "no half turns"
  let (``HAdd.hAdd, #[_, _, _, _, b, _]) := r.getAppFnArgs | throwError "no half turns"
  let some x ← turnVal a | throwError "no phase {a}"
  let some y ← turnVal b | throwError "no phase {b}"
  let q := x.t - y.t
  unless x.r == y.r && x.p == y.p && x.i == y.i && q.den == 1 do
    throwError "the phases are no half turns apart"
  let n := Syntax.mkNumLit (toString q.num.natAbs)
  let m : Term ← if q.num < 0 then `((-$n : ℤ)) else `(($n : ℤ))
  evalTactic (← `(tactic| refine ⟨$m, by same_turn, ?_⟩))
  if q.num % 2 == 0 then
    evalTactic (← `(tactic| simp only [Even.neg_one_zpow (by decide : Even $m), mul_one]))
  else
    evalTactic (← `(tactic| simp only [Odd.neg_one_zpow (by decide : Odd $m)]))

/-- Closes an equation of two products of numbers and phases. -/
macro "turn_eq" : tactic => `(tactic| (
  apply eq_of_turn
  iterate 2
    on_goal 1 =>
      repeat' first
        | exact turn_pow _
        | exact turn_exp _
        | exact turn_om _
        | with_reducible exact turn_I
        | apply turn_neg
        | with_reducible apply turn_inv
        | apply turn_mul
        | apply turn_div
        | apply turn_npow
        | apply turn_conj
        | exact turn_num _
  half_turns
  scal
  done))

/-- Closes the reading of a scalar with a phase. -/
macro "scal_turn" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    Complex.cpow_natCast, Nat.cast_one]
  turn_eq))

/-! ## Phases as powers of roots of one -/

theorem eq_tot {z w : ℂ} (h : totL [] [] * z = w) : z = w := by
  simpa only [totL, List.map, List.prod_nil, mul_one, one_mul] using h

open Lean Meta in
/-- The number of half turns of a product of phases. -/
partial def phaseOf (e : Expr) : MetaM (Option Rat) := do
  let e := e.consumeMData
  let two (a b : Expr) (f : Rat → Rat → Rat) : MetaM (Option Rat) := do
    let some x ← phaseOf a | return none
    let some y ← phaseOf b | return none
    return some (f x y)
  match e.getAppFnArgs with
  | (``Complex.exp, #[a]) =>
    let some x ← turnVal a | return none
    return if x.r == 0 && x.p == 0 && x.i == 0 then some x.t else none
  | (``om, #[d]) =>
    match ← getNatValue? d with
    | some (k + 1) => return some (2 / (k + 1 : ℕ))
    | _ => return none
  | (``HMul.hMul, #[_, _, _, _, a, b]) => two a b (· + ·)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => two a b (· - ·)
  | (``Inv.inv, #[_, _, a]) => return (← phaseOf a).map (- ·)
  | (``HPow.hPow, #[_, k, _, _, a, n]) =>
    if k.isConstOf ``Nat then
      let some n ← getNatValue? n | return none
      return (← phaseOf a).map (· * n)
    let (``Neg.neg, #[_, _, b]) := a.getAppFnArgs | return none
    let some x ← turnVal b | return none
    let some y ← turnVal n | return none
    return if x.r == 1 && x.p == 0 && x.i == 0 && x.t == 0 && y.p == 0 && y.i == 0 && y.t == 0
      then some y.r else none
  | (``DFunLike.coe, #[_, _, _, _, f, a]) =>
    if f.isAppOf ``starRingEnd then return (← phaseOf a).map (- ·) else return none
  | _ => return none

open Lean Meta in
/-- The largest phases in a term with their half turns. -/
partial def phasesIn (e : Expr) : StateT (Array (Expr × Rat)) MetaM Unit := do
  if let some q ← phaseOf e then
    unless (← get).any (·.1 == e) do modify (·.push (e, q))
    return
  if e.isApp then e.getAppArgs.forM phasesIn

open Lean Elab Tactic Meta in
/-- Writes each phase as a power of `om n` in lowest terms, below half a turn when `n` has no table. -/
elab "phases_low" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let (_, ps) ← (phasesIn t).run #[]
  for (e, q) in ps do
    let whole (q : Rat) : ℕ × ℕ := let x := q / 2; let x := x - x.floor; (x.den, x.num.toNat)
    let (n, k) := whole q
    let (n, k, neg) := if 24 % n == 0 || 2 * k < n then (n, k, false) else
      let (n, k) := whole (q - 1); (n, k, true)
    let nq := Syntax.mkNumLit (toString n)
    let kq := Syntax.mkNumLit (toString k)
    let r : Term ← if k == 0 then `((1 : ℂ)) else if k == 1 then `(om $nq) else `(om $nq ^ $kq)
    let r : Term ← if neg then `(-$r) else pure r
    let x ← Term.elabTermEnsuringType r (Lean.mkConst ``Complex)
    Term.synthesizeSyntheticMVarsNoPostponing
    if ← withReducible (isDefEq (← instantiateMVars x) e) then continue
    let y ← Term.exprToSyntax e
    evalTactic (← `(tactic| rw [show $y = $r by turn_eq]))

/-- Roots of products of two small primes. -/
theorem rt_products : rt 6 = rt 2 * rt 3 ∧ rt 10 = rt 2 * rt 5 ∧ rt 14 = rt 2 * rt 7 ∧
    rt 15 = rt 3 * rt 5 := ⟨rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl, rt_prod _ _ _ rfl⟩

/-- Closes an equation of sums of numbers times phases. -/
macro "root_eq" : tactic => `(tactic| (
  phases_low
  refine eq_tot ?_
  first
    | (scal; done)
    | (simp only [rt_products]; scal; done)))

/-- Closes the reading of a scalar with phases in sums. -/
macro "scal_roots" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    Complex.cpow_natCast, Nat.cast_one]
  root_eq))

open Lean Elab Tactic Meta in
/-- Writes each phase as a power of one `om n`, below half a turn, or its negative. -/
elab "phases_one" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let (_, ps) ← (phasesIn t).run #[]
  let n : ℕ := ps.foldl (fun (n : ℕ) (p : Expr × Rat) => Nat.lcm n (p.2 / 2).den) 2
  let m := n / 2
  let nq := Syntax.mkNumLit (toString n)
  for (e, q) in ps do
    let k : ℕ := ((q / 2 * (n : Rat)).num % (n : ℤ)).toNat
    let kq := Syntax.mkNumLit (toString (k % m))
    let r : Term ← if k % m == 0 then `((1 : ℂ)) else if k % m == 1 then `(om $nq) else `(om $nq ^ $kq)
    let r : Term ← if k < m then pure r else `(-$r)
    let x ← Term.elabTermEnsuringType r (Lean.mkConst ``Complex)
    Term.synthesizeSyntheticMVarsNoPostponing
    if ← withReducible (isDefEq (← instantiateMVars x) e) then continue
    let y ← Term.exprToSyntax e
    evalTactic (← `(tactic| rw [show $y = $r by turn_eq]))

/-- Closes the reading of a scalar with phases in products of sums. -/
macro "scal_power" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    Complex.cpow_natCast, Nat.cast_one]
  phases_one
  try ring_nf
  all_goals phases_one
  all_goals first
    | ring1
    | roots))

/-- Roots of the small squares. -/
theorem rt_square : rt 4 = 2 ∧ rt 9 = 3 ∧ rt 16 = 4 ∧ rt 25 = 5 ∧ rt 36 = 6 ∧ rt 49 = 7 ∧ rt 64 = 8 ∧
    rt 81 = 9 ∧ rt 100 = 10 := by
  have h (x k : ℕ) (e : x = k ^ 2 * 1) : rt x = k := by rw [rt_split x k 1 e, rt_one, mul_one]
  exact ⟨h 4 2 rfl, h 9 3 rfl, h 16 4 rfl, h 25 5 rfl, h 36 6 rfl, h 49 7 rfl, h 64 8 rfl, h 81 9 rfl,
    h 100 10 rfl⟩

/-! ## Eighth roots by their values -/

theorem exp_5 : Complex.exp ((Real.pi : ℂ) * Complex.I * (5 / 4)) =
    -(rt 2 / 2) - rt 2 / 2 * Complex.I := by rw [exp_pi 8 5 _ (by norm_num), om_8_5]

theorem exp_7 : Complex.exp ((Real.pi : ℂ) * Complex.I * (7 / 4)) =
    rt 2 / 2 - rt 2 / 2 * Complex.I := by rw [exp_pi 8 7 _ (by norm_num), om_8_7]

theorem exp_turn {a b : ℂ} (h : a + 2 = b) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * a) = Complex.exp ((Real.pi : ℂ) * Complex.I * b) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by rw [← h]; push_cast; ring⟩

theorem exp_m5 : Complex.exp ((Real.pi : ℂ) * Complex.I * (-5 / 4)) =
    -(rt 2 / 2) + rt 2 / 2 * Complex.I := by rw [exp_turn (b := 3 / 4) (by norm_num), exp_q3a]

theorem exp_m7 : Complex.exp ((Real.pi : ℂ) * Complex.I * (-7 / 4)) =
    rt 2 / 2 + rt 2 / 2 * Complex.I := by rw [exp_turn (b := 1 / 4) (by norm_num), exp_q1a]

/-- Closes the reading of a scalar with eighth roots of one in sums. -/
macro "scal_eighth" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    turn_pow, Nat.cast_one, Nat.cast_ofNat, half_lit1]
  ring_nf
  try simp only [exp_q1a, exp_q3a, exp_5, exp_7, exp_m1a, exp_m3a, exp_m5, exp_m7]
  roots))

/-- Closes the reading of a scalar. -/
macro "scal_any" : tactic => `(tactic| (
  first
    | (scal; done)
    | (scal
       all_goals try norm_num [rt_one, rt_square, rt_products]
       all_goals try ring1
       done)
    | (scal_eighth; done)
    | (scal_turn; done)
    | (scal_roots; done)
    | (scal_power; done)))

/-- Proves a weight class with exponentials level by level with `ls`. -/
macro "text_weight_exp " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro k hk
  norm_num [$ls,*] at hk
  interval_cases k <;>
    simp [$ls,*, weightAt, at_, List.find?, isAt, Ex.val, code, ex_none, -Complex.ofReal_div] <;>
    first
      | done
      | (try simp only [sqrt_lit, half_lit, half_lit1, half_lit2, Nat.reduceDiv, Nat.reduceMod,
           pow_one, pow_zero, one_mul, Nat.cast_ofNat, conjRt, rtInv, map_ofNat]
         all_goals roots
         done)
      | turn_eq
      | root_eq))

/-- `text_weights` for weights with exponentials. -/
macro "text_weights_exp " q:term:max " [" ps:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨PhC.ok_list _ _ rfl (fun _ => rfl) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_of $q rfl (fun k => ?_) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨show PhC.OK _ (true, _) by text_weight_exp [$ls,*], ?_⟩)
  all_goals text_phases $q [$ps,*]))

end ArchytasZX.Read
