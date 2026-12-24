/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymF2

/-!
# Checkpoints for `runQ`

`qchain n IM R ks` runs `runQ IM` over the steps `R` with compiled code, states the value after
each block of steps (the blocks' sizes the list `ks`) as a literal definition of raw numerals,
`n_s<i+1>` after block `i`, proves block `i` by `Eq.refl` in its own declaration `n_h<i>`, and
composes the blocks into `n : runQ IM R st0 = some n_fin`.
`qscal` proves a scalar `a / b * √2^K` equal to its stated form.
-/

namespace ArchytasZX
namespace SymF2

theorem runQ_app (IM : ℕ) (a b : List (Node × List ℕ)) (s s' : St)
    (h : runQ IM a s = some s') : runQ IM (a ++ b) s = runQ IM b s' := by
  rw [runQ_append, h]; rfl

section Chain

open Lean Meta Elab Command

/-- A list literal of element type `ty`. -/
def qListE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- An integer literal. -/
def qIntE : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- A state literal of raw numerals. -/
def qStE (s : St) : Expr :=
  let nat := mkConst ``Nat
  let pairT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat nat
  let pair := fun (p : ℕ × ℕ) =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat nat (mkRawNatLit p.1) (mkRawNatLit p.2)
  let qT := mkConst ``QTm
  let oT := mkApp (mkConst ``Option [Level.zero]) qT
  let t := match s.2 with
    | none => mkApp (mkConst ``Option.none [Level.zero]) qT
    | some t => mkApp2 (mkConst ``Option.some [Level.zero]) qT
        (mkApp4 (mkConst ``QTm.mk) (qIntE t.q) (qIntE t.k)
          (qListE nat (t.dels.map mkRawNatLit)) (qListE pairT (t.phs.map pair)))
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat oT (mkRawNatLit s.1) t

/-- A literal of kind `Z`, `X` or `F`. -/
def qKindE : Kind → Option Expr
  | .Z => some (mkConst ``Kind.Z)
  | .X => some (mkConst ``Kind.X)
  | .F => some (mkConst ``Kind.F)
  | _ => none

/-- A step literal of raw numerals. -/
def qStepE (p : Node × List ℕ) : Option Expr := do
  let nat := mkConst ``Nat
  let nats := fun (xs : List ℕ) => qListE nat (xs.map mkRawNatLit)
  let n := p.1
  let nE := mkAppN (mkConst ``Node.mk) #[← qKindE n.kind, nats n.outs, nats n.ins,
    mkRawNatLit n.dim, mkRawNatLit n.ph]
  return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Node)
    (mkApp (mkConst ``List [Level.zero]) nat) nE (nats p.2)

/-- A term with definitions unfolded and `let` values put in, down to its first constructor. -/
partial def rVal (e : Expr) : MetaM Expr := do
  if let .mdata _ e := e then return ← rVal e
  if let .letE _ _ v b _ := e then return ← rVal (b.instantiate1 v)
  let .const n _ := e | return e
  let some (.defnInfo d) := (← getEnv).find? n | return e
  rVal d.value

/-- A numeral's value. -/
def rNat (e : Expr) : MetaM ℕ := do
  match e with
  | .lit (.natVal n) => return n
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return n
    | _ => throwError "qchain: not a numeral"

/-- The entries of a list written out in full, or joined from such lists. -/
partial def rList {α : Type} (f : Expr → MetaM α) (e : Expr) (acc : Array α := #[]) :
    MetaM (Array α) := do
  let e ← rVal e
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, x, t]) => rList f t (acc.push (← f x))
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => rList f b (← rList f a acc)
  | _ => throwError "qchain: not a list literal"

/-- A node literal's value. -/
def rNode (e : Expr) : MetaM Node := do
  match (← rVal e).getAppFnArgs with
  | (``Node.mk, #[k, o, i, d, p]) =>
    let k ← match k.constName? with
      | some ``Kind.Z => pure Kind.Z
      | some ``Kind.X => pure Kind.X
      | some ``Kind.F => pure Kind.F
      | _ => throwError "qchain: a node of kind not Z, X or F"
    return ⟨k, (← rList rNat o).toList, (← rList rNat i).toList, ← rNat d, ← rNat p⟩
  | _ => throwError "qchain: not a node literal"

/-- The steps `(ordQ r N).zip H` of literals `N` and `H`. -/
def rSteps (R : Expr) : MetaM (List (Node × List ℕ)) := do
  match (← rVal R).getAppFnArgs with
  | (``List.zip, #[_, _, l, H]) =>
    let (``ordQ, #[r, N]) := l.getAppFnArgs | throwError "qchain: not an order of nodes"
    let (``Net.mk, #[ns, _, _]) := (← rVal N).getAppFnArgs | throwError "qchain: not a network"
    let ns := (← rList rNode ns).toList
    let H ← rList (fun x => return (← rList rNat x).toList) H
    return (ordQ (r.isConstOf ``Bool.true) ⟨ns, [], []⟩).zip H.toList
  | _ => throwError "qchain: not a list of steps"

/-- The states after each block of `runQ IM` over `R` from `st0`, the blocks' sizes `ks`, with
each block's steps. -/
unsafe def qStatesImpl (IM : ℕ) (ks : List ℕ) (R : Expr) :
    MetaM (Array (St × List (Node × List ℕ))) := do
  let stepT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Node)
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
  let l ← try rSteps R catch _ =>
    evalExpr (List (Node × List ℕ)) (mkApp (mkConst ``List [Level.zero]) stepT) R
  let mut out := #[]
  let mut cur := st0
  let mut rest := l
  for k in ks do
    match runQ IM (rest.take k) cur with
    | some s => cur := s
    | none => throwError "qchain: a block of steps fails"
    out := out.push (cur, rest.take k)
    rest := rest.drop k
  unless rest.isEmpty do throwError "qchain: the blocks do not cover the steps"
  return out

@[implemented_by qStatesImpl]
def qStates (_IM : ℕ) (_ks : List ℕ) (_R : Expr) :
    MetaM (Array (St × List (Node × List ℕ))) := pure #[]

/-- A number's value. -/
unsafe def qNatImpl (e : Expr) : MetaM ℕ := evalExpr ℕ (mkConst ``Nat) e

@[implemented_by qNatImpl]
def qNat (_e : Expr) : MetaM ℕ := pure 0

/-- A list of numbers' value. -/
unsafe def qNatsImpl (e : Expr) : MetaM (List ℕ) :=
  try return (← rList rNat e).toList catch _ =>
    evalExpr (List ℕ) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) e

@[implemented_by qNatsImpl]
def qNats (_e : Expr) : MetaM (List ℕ) := pure []

/-- `type` added as a theorem with proof `value`, checked by the kernel at once. -/
def qAddThm (n : Name) (type value : Expr) : MetaM Unit :=
  withOptions (fun o => o.setBool `Elab.async false) do
    addDecl (.thmDecl { name := n, levelParams := [], type, value })

/-- `n : runQ IM R st0 = some n_fin`, through the literal steps `n_b<i>` of block `i`, with
`n_r : R = n_b0 ++ (n_b1 ++ ...)`, and a literal state `n_s<i+1>` after block `i`, the blocks'
sizes the list `ks`, block `i` a theorem `n_h<i>` proved by `Eq.refl`. -/
elab "qchain " n:ident im:ident r:ident ks:ident : command =>
  liftTermElabM do
    let imE := mkConst (← resolveGlobalConstNoOverload im)
    let rE := mkConst (← resolveGlobalConstNoOverload r)
    let base := (← getCurrNamespace) ++ n.getId
    let name := fun (s : String) => base.appendAfter s
    let IM ← qNat imE
    let sizes ← qNats (mkConst (← resolveGlobalConstNoOverload ks))
    let vals ← qStates IM sizes rE
    let stT := mkConst ``St
    let someE := fun e => mkApp2 (mkConst ``Option.some [Level.zero]) stT e
    let runE := fun R s => mkApp3 (mkConst ``runQ) imE R s
    let stepT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Node)
      (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
    let lT := mkApp (mkConst ``List [Level.zero]) stepT
    let appE := fun a b => mkApp3 (mkConst ``List.append [Level.zero]) stepT a b
    let mut bs : Array Expr := #[]
    for j in [0:vals.size] do
      let bn := name s!"_b{j}"
      let some steps := vals[j]!.2.mapM qStepE | throwError "qchain: a node of kind not Z, X or F"
      addDecl (.defnDecl (mkDefinitionValEx bn [] lT (qListE stepT steps) .abbrev .safe [bn]))
      bs := bs.push (mkConst bn)
    let rests := bs.foldr (fun b acc => appE b acc.head! :: acc)
      [mkApp (mkConst ``List.nil [Level.zero]) stepT]
    let rn := name "_r"
    let rT ← mkEq rE rests.head!
    qAddThm rn rT (← mkDecideProof rT)
    let mut pf ← mkCongrArg (.lam `R lT (runE (.bvar 0) (mkConst ``st0)) .default) (mkConst rn)
    let mut prev := mkConst ``st0
    for j in [0:vals.size] do
      let sn := name s!"_s{j + 1}"
      addDecl (.defnDecl (mkDefinitionValEx sn [] stT (qStE vals[j]!.1) .abbrev .safe [sn]))
      let cur := mkConst sn
      let hT ← mkEq (runE bs[j]! prev) (someE cur)
      let hn := name s!"_h{j}"
      qAddThm hn hT (← mkEqRefl (someE cur))
      let seg := mkAppN (mkConst ``runQ_app) #[imE, bs[j]!, rests[j + 1]!, prev, cur, mkConst hn]
      pf ← mkEqTrans pf seg
      prev := cur
    pf ← mkEqTrans pf (← mkEqRefl (someE prev))
    let fin := name "_fin"
    addDecl (.defnDecl (mkDefinitionValEx fin [] stT prev .abbrev .safe [fin]))
    qAddThm base (← mkEq (runE rE (mkConst ``st0)) (someE (mkConst fin))) pf

end Chain

/-- A scalar `a / b * √2^K` equals its stated form. -/
macro "qscal" : tactic =>
  `(tactic| (norm_num [zpow_one, zpow_zero, rt_sq, rt_sq'] <;> (try field_simp) <;>
    (try norm_num [rt_sq, rt_sq']) <;> (try ring_nf)))

end SymF2
end ArchytasZX
