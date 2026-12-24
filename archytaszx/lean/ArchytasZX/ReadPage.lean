/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadHint
import ArchytasZX.ReadPieces

/-!
# Hints for a text in pieces

`num%`, `tm%`, `ws%`, `toks%`, `scz%` and `ioz%` compute the packed numbers, the kinds of node lines
and wires, the words, the scalar and the boundary lines that `side_page` takes. The kernel checks
every one of them.
-/

namespace ArchytasZX.Read

/-- The phases of a line kind from a class of the text's phases. -/
theorem TPh.zx {E : Env} {t : Tm} (hk : t.n.kind = .Z ∨ t.n.kind = .X) (h0 : t.es = none → t.m.ph = 0)
    (h : PhC.OK E (false, t.es.getD [], 0, t.n.dim, t.n.ph)) : TPh E t := by
  unfold TPh
  rcases hk with hk | hk <;> rw [hk] <;> exact ⟨h0, h⟩

theorem param_nil {g s n : ℕ} {r : List Tok} (h : (binds r).getD [] = []) : param (.w g s n :: r) = [] := by
  simp [param, h]

deriving instance Lean.ToExpr for Tm
deriving instance Lean.ToExpr for Wt
deriving instance Lean.ToExpr for Ws

/-- The characters as one number in base 256. -/
def packStr (s : String) : ℕ := s.toList.foldl (fun a c => 256 * a + c.toNat) 0

def mkTm (ps : List (ℕ × ℕ)) (s : String) (n : DNode) : Option Tm :=
  let ts := (lex s.toList 0 0 0).dropLast
  (line ps (.w 103 103 0 :: ts)).bind fun a => a.nodes.head?.map fun m =>
    let es := a.phases.head?.map (·.2)
    { len := s.length, val := packStr s, toks := ts, n := n, es := es,
      m := { m with id := 0, ph := if es.isSome then 0 else m.ph } }

def mkWt (s : String) : Wt :=
  match lex s.toList 0 0 0 with
  | .p 46 :: .w c st k :: _ => ⟨s.length, packStr s, c, st, side c st == some true, k⟩
  | _ => ⟨0, 0, 0, 0, true, 0⟩

open Lean Elab Term Meta


unsafe def psOfU (n : Ident) : TermElabM (List (ℕ × ℕ)) := do evalConst _ (← resolveGlobalConstNoOverload n)
@[implemented_by psOfU] opaque psOf (n : Ident) : TermElabM (List (ℕ × ℕ))
unsafe def strsOfU (n : Ident) : TermElabM (List String) := do evalConst _ (← resolveGlobalConstNoOverload n)
@[implemented_by strsOfU] opaque strsOf (n : Ident) : TermElabM (List String)
unsafe def nodesOfU (n : Ident) : TermElabM (List DNode) := do evalConst _ (← resolveGlobalConstNoOverload n)
@[implemented_by nodesOfU] opaque nodesOf (n : Ident) : TermElabM (List DNode)

elab "num% " t:ident : term => do return mkRawNatLit (packStr ("\x01" ++ (← strOf t)))

/-- The number of line kind `j` of the tails `t` and the nodes `n`. -/
elab "tm% " ps:ident t:ident n:ident j:num : term => do
  let some s := (← strsOf t)[j.getNat]? | throwError "no tail"
  let some n := (← nodesOf n)[j.getNat]? | throwError "no node"
  let some m := mkTm (← psOf ps) s n | throwError "the line {s} is not read"
  return toExpr m

elab "ws% " la:num a:str lb:num b:str : term =>
  return toExpr (⟨la.getNat, mkWt a.getString, lb.getNat, mkWt b.getString⟩ : Ws)

elab "toks% " t:ident : term => do return toExpr (lex (← strOf t).toList 0 0 0).dropLast

def postOf (ps t : Ident) : TermElabM Src := do
  let some s := block (← psOf ps) (lines (lex (← strOf t).toList 0 0 0)) | throwError "{t} is not read"
  return s

elab "scz% " ps:ident t:ident : term => do return toExpr (← postOf ps t).scalar
elab "usz% " t:ident : term => do
  return toExpr (((lines (lex (← strOf t).toList 0 0 0)).flatMap names).map (·.2))
elab "ioz% " ps:ident t:ident : term => do return toExpr (← postOf ps t).io

end ArchytasZX.Read
