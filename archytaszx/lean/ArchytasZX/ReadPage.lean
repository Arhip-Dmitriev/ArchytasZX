/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadHint
import ArchytasZX.ReadNames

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

/-- `a = b` checked by the kernel alone, as a lemma of its own. -/
def kernelEq (a b : Expr) : MetaM Expr := do
  let n ← mkAuxDeclName `krfl
  addDecl (.thmDecl { name := n, levelParams := [], type := ← mkEq a b, value := ← mkEqRefl b })
  return mkConst n

/-- `a` as a constant. -/
def auxSrc (a : Src) : MetaM Expr := do
  let n ← mkAuxDeclName `said
  addDecl <| .defnDecl
    { name := n, levelParams := [], type := mkConst ``Src, value := toExpr a, hints := .abbrev, safety := .safe }
  return mkConst n

/-- `f` applied to proofs of its first `n` hypotheses, each an equation checked by the kernel. -/
def kernelArgs (f : Expr) : ℕ → MetaM Expr
  | 0 => return f
  | n + 1 => do
    let .forallE _ h _ _ ← inferType f | throwError "no hypothesis"
    let some (_, a, b) := h.eq? | throwError "no equation"
    kernelArgs (mkApp f (← kernelEq a b)) n

/-- Whether `ns`, the names of nodes, differ and none is 0. -/
def tabled (ns : Array ℕ) : Bool :=
  let so := ns.qsort (· < ·)
  !ns.contains 0 && (List.range (ns.size - 1)).all fun i => so[i]! < so[i + 1]!

/-- The proof that the reader reads the text `t` as its `src%`: by tables of the names when the text is
long, has no box and names every node. -/
elab "kread% " t:ident : term <= ty => do
  let some (_, lhs, rhs) := (← instantiateMVars ty).eq? | throwError "no equation"
  let s ← strOf t
  let S ← srcOf t
  let at_ := (← resolveGlobalConstNoOverload t).appendAfter "_at"
  let vs ← if (← getEnv).contains at_ then valsOf at_ else pure []
  let some cs := codes vs | throwError "no codes"
  let TT := lex s.toList 0 0 0
  let ls := lines TT
  let own := ls.flatMap param
  let some a := block (cs ++ own) ls | throwError "a line is not read"
  let ns := (a.nodes.map (·.id)).toArray
  if s.length < 3000 || !S.boxes.isEmpty || !tabled ns then return ← kernelEq lhs rhs
  let #[csE, l] := (← whnfR lhs).getAppArgs | throwError "no reading"
  let aE ← auxSrc a
  let SE := rhs.appArg!
  let nw := ns.foldl (fun m c => max m (Nat.log2 c + 1)) 1
  let n := ns.size
  let w := Nat.log2 n + 1
  let σ := (Array.range n).qsort fun i j => ns[i]! < ns[j]!
  let ρ := σ.zipIdx.foldl (fun r x => r.set! x.1 x.2) (Array.replicate n 0)
  let P := S.nodes.foldl (fun m x => max m (max x.outs.length x.ins.length)) 1
  let c := (S.nodes.map fun x => x.outs.length + x.ins.length).sum
  let O := if true ∈ S.io then S.outs else []
  let I := if false ∈ S.io then S.ins else []
  let U := mask P (O ++ I ++ S.wires.flatMap fun w => [w.1, w.2])
  let G := (S.nodes.filter (·.kind = .G)).foldl (fun g x => g + 2 ^ x.id) 0
  let fin ← kernelArgs (mkAppN (mkConst ``fin_by) #[toExpr (packT ns nw), toExpr nw, toExpr w,
    toExpr (packT σ w), toExpr (packT ρ w), toExpr P, toExpr c, toExpr U, toExpr G, aE, SE, toExpr O,
    toExpr I]) 7
  let e ← kernelArgs (mkAppN (mkConst ``readC_by) #[csE, l, toExpr TT, toExpr own, aE, SE]) 4
  return mkApp e fin

/-- The proof of `chkP` for the text `t` doubled, the doubled text written out. -/
elab "kdbl% " t:ident : term <= ty => do
  let some (_, lhs, _) := (← instantiateMVars ty).eq? | throwError "no equation"
  let #[T, dv, PL, sc, ec, _, g, D, o] := lhs.getAppArgs | throwError "no check"
  let X ← auxSrc (← srcOf t).dblK
  kernelArgs (mkAppN (mkConst ``chkP_dbl) #[T, dv, PL, sc, ec, g, D, o.appArg!, X]) 2

end ArchytasZX.Read
