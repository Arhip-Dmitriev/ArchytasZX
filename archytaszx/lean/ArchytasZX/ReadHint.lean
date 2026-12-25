/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import Lean
import ArchytasZX.ReadSide

/-!
# Hints for the match

`tab%`, `cls%`, `scs%` and `ecs%` compute the tables, phase classes, scalars and copy scalars that
the checks of a text against a diagram take. The kernel checks every one of them.
-/

namespace ArchytasZX.Read

deriving instance Lean.ToExpr for Tr
deriving instance Lean.ToExpr for Tab
deriving instance Lean.ToExpr for Tok
deriving instance Lean.ToExpr for Ex
deriving instance Lean.ToExpr for Kind
deriving instance Lean.ToExpr for DNode
deriving instance Lean.ToExpr for Port
deriving instance Lean.ToExpr for DBox
deriving instance Lean.ToExpr for Src

/-- `vals` packed at width `w`, 64 a leaf, the leaf index read low bit first. -/
def packT (vals : Array ℕ) (w : ℕ) : Tr :=
  let m := (vals.size + 63) / 64
  let leaf (i : ℕ) : ℕ := (List.range 64).foldr (fun j a => (a <<< w) + vals.getD (64 * i + j) 0) 0
  let rec go : ℕ → ℕ → ℕ → Tr
    | 0, i, _ => .l (if i < m then leaf i else 0)
    | f + 1, i, s => .n (go f i (2 * s)) (go f (i + s) (2 * s))
  go (Nat.clog 2 (max m 1)) 0 1

/-- The tables that match `X` with `D`, whose ids agree. -/
def mkTab (X D : Diagram) : Tab :=
  let ar := D.nodes.foldl (fun a n => max a (max n.outs.length n.ins.length)) 1
  let P := 2 ^ Nat.clog 2 ar
  let ids := D.nodes.foldl (fun a n => max a (n.id + 1)) 1
  let K := Nat.log2 (2 * ids * P) + 1
  let key (p : Port) : ℕ := (2 * p.node + if p.out then 0 else 1) * P + p.pos
  let W := D.wires.length
  let pos : Std.HashMap (ℕ × ℕ) (ℕ × Bool) := D.wires.zipIdx.foldl (fun h w =>
    (h.insert (key w.1.1, key w.1.2) (w.2, false)).insert (key w.1.2, key w.1.1) (w.2, true)) {}
  let tw := (X.wires.map fun w => pos.getD (key w.1, key w.2) (0, false)).toArray
  let J := Nat.log2 (max 1 W) + 1
  let nw := Nat.log2 ids + 1
  { nm := packT (Array.range ids) nw, nw := nw
    wk := packT (D.wires.map fun w => key w.1 + key w.2 <<< K).toArray (2 * K)
    pi := packT (tw.map (·.1)) J
    ro := packT (tw.zipIdx.foldl (fun a t => a.setIfInBounds t.1.1 t.2) (Array.replicate W 0)) J
    sw := tw.zipIdx.foldl (fun a t => if t.1.2 then a + 1 <<< t.2 else a) 0
    P := P, K := K, W := W, J := J
    c := (D.nodes.map fun n => n.outs.length + n.ins.length).sum }

/-- The phase classes met when `X` is matched with `D`. -/
def mkCls (S : Src) (X D : Diagram) : List PhC :=
  ((X.nodes.zip D.nodes).filterMap fun q =>
    let e := (S.phases.lookup (q.1.ph / 4)).getD []
    match q.2.kind with
    | .Z | .X => some (false, e, q.1.ph % 4, q.2.dim, q.2.ph)
    | .ZW => some (true, e, q.1.ph % 4, q.2.dim, q.2.ph)
    | _ => none).eraseDups

open Lean Elab Term Meta

unsafe def strOfU (n : Ident) : TermElabM String := do evalConst String (← resolveGlobalConstNoOverload n)
@[implemented_by strOfU] opaque strOf (n : Ident) : TermElabM String
/-- The value of a constant with the constants of its namespace unfolded. -/
def valueOf (n : Ident) : TermElabM Expr := do
  let c ← resolveGlobalConstNoOverload n
  let env ← getEnv
  let some (.defnInfo d) := env.find? c | throwError "{n} is not a definition"
  Core.transform d.value (pre := fun e => do
    let .const a _ := e | return .continue
    unless a.getPrefix == c.getPrefix do return .continue
    let some (.defnInfo d) := env.find? a | return .continue
    return .visit d.value)

unsafe def diaOfU (n : Ident) : TermElabM Diagram := do
  let c ← resolveGlobalConstNoOverload n
  if isNoncomputable (← getEnv) c then Meta.evalExpr Diagram (Lean.mkConst ``Diagram) (← valueOf n)
  else evalConst Diagram c
@[implemented_by diaOfU] opaque diaOf (n : Ident) : TermElabM Diagram

unsafe def chnOfU (n : Ident) : TermElabM DChain := do evalConst DChain (← resolveGlobalConstNoOverload n)
@[implemented_by chnOfU] opaque chnOf (n : Ident) : TermElabM DChain

unsafe def valsOfU (c : Name) : TermElabM (List (String × ℕ)) := evalConst _ c
@[implemented_by valsOfU] opaque valsOf (c : Name) : TermElabM (List (String × ℕ))

/-- What the text `n` says, its open names at the values `n_at` if that is defined. -/
def srcOf (n : Ident) : TermElabM Src := do
  let at_ := (← resolveGlobalConstNoOverload n).appendAfter "_at"
  let vs ← if (← getEnv).contains at_ then valsOf at_ else pure []
  let some s := readAt vs (← strOf n) | throwError "the text {n} is not read"
  return s

elab "tab% " m:ident t:ident d:ident : term => do
  let S ← srcOf t
  return toExpr (mkTab (S.up (m.getId == `true)).dia (← diaOf d))

elab "cls% " m:ident t:ident d:ident : term => do
  let S ← srcOf t
  return toExpr (mkCls S (S.up (m.getId == `true)).dia (← diaOf d))

/-- What the text says, written out. -/
elab "src% " t:ident : term => do return toExpr (← srcOf t)

elab "scs% " t:ident : term => do return toExpr (← srcOf t).scalar
elab "ecs% " t:ident : term => do return toExpr (← srcOf t).eachC
elab "legs% " d:ident : term => do
  return toExpr ((← diaOf d).nodes.map fun n => n.outs.length + n.ins.length).sum
elab "outs% " m:ident t:ident : term => do
  return toExpr (((← srcOf t).up (m.getId == `true)).dia.expand id).outs.length

elab "outc% " d:ident c:ident k:term : term => do
  let k ← instantiateMVars (← elabTermEnsuringType k (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let some k ← (Meta.evalNat (← instantiateMVars k)).run | throwError "no count"
  return toExpr ((← diaOf d).expandOpen (← chnOf c) k).outs.length

end ArchytasZX.Read
