/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Diagram
import ArchytasZX.Batch

/-!
# Long literals

`lit_def n : T := v` is `noncomputable def n : T := v` for a literal `v` written out in full:
numbers, truth values, constructors, and lists, pairs and structures of these. The
term is read off the syntax directly, each number a raw literal, and checked by the kernel like
any definition. A part of any other form is elaborated as usual. `lit% v` is the term alone.
-/

namespace ArchytasZX

open Lean Elab Meta

/-- The type of a literal: number, integer, rational, truth value, list, structure with its constructor and the names
and types of its fields, a name for one of these, or another type. -/
inductive LitTy where
  | nat
  | int
  | rat
  | bool
  | list (a : LitTy)
  | mk (ty ctor : Expr) (names : List Name) (fields : List LitTy)
  | alias (ty : Expr) (t : LitTy)
  | other (ty : Expr)
  deriving Inhabited

/-- The expression of a literal's type. -/
def LitTy.expr : LitTy → Expr
  | .nat => mkConst ``Nat
  | .int => mkConst ``Int
  | .rat => mkConst ``Rat
  | .bool => mkConst ``Bool
  | .list a => mkApp (mkConst ``List [Level.zero]) a.expr
  | .mk ty .. => ty
  | .alias ty _ => ty
  | .other ty => ty

/-- The type `ty` as a literal's type. -/
partial def LitTy.of (env : Environment) (ty : Expr) : LitTy := Id.run do
  match ty.getAppFn, ty.getAppArgs with
  | .const ``Nat _, #[] => .nat
  | .const ``Int _, #[] => .int
  | .const ``Rat _, #[] => .rat
  | .const ``Bool _, #[] => .bool
  | .const ``List [.zero], #[a] => .list (of env a)
  | .const n us, ps =>
    if let some (.defnInfo d) := env.find? n then
      if ps.isEmpty && us.isEmpty then return .alias ty (of env d.value)
    let t : Option LitTy := do
      guard (isStructure env n && us.all (· == Level.zero))
      let c := getStructureCtor env n
      let mut t := c.type.instantiateLevelParams c.levelParams us
      for p in ps do
        let .forallE _ _ b _ := t | none
        t := b.instantiate1 p
      let mut fs := []
      for _ in [0:c.numFields] do
        let .forallE _ a b _ := t | none
        guard !b.hasLooseBVars
        fs := of env a :: fs
        t := b
      return LitTy.mk ty (mkAppN (mkConst c.name us) ps) (getStructureFields env n).toList fs.reverse
    t.getD (.other ty)
  | _, _ => .other ty

/-- The literal `s` of the type `t`. -/
partial def litE (t : LitTy) (s : Syntax) : TermElabM Expr := do
  if let `(($x)) := s then return ← litE t x
  if let `(($x : $_)) := s then return ← litE t x
  match t with
  | .nat => match s with
    | `($n:num) => return mkRawNatLit n.getNat
    | `(nat_lit $n:num) => return mkRawNatLit n.getNat
    | _ => usual
  | .int => match s with
    | `(Int.ofNat $x) => return mkApp (mkConst ``Int.ofNat) (← litE .nat x)
    | `(Int.negSucc $x) => return mkApp (mkConst ``Int.negSucc) (← litE .nat x)
    | `($n:num) => return mkApp (mkConst ``Int.ofNat) (mkRawNatLit n.getNat)
    | `(-$n:num) =>
      if n.getNat == 0 then usual
      else return mkApp (mkConst ``Int.negSucc) (mkRawNatLit (n.getNat - 1))
    | _ => usual
  | .rat => match s with
    | `(mkRat $x $y) => return mkApp2 (mkConst ``mkRat) (← litE .int x) (← litE .nat y)
    | _ => usual
  | .bool => match s with
    | `(true) => return mkConst ``Bool.true
    | `(false) => return mkConst ``Bool.false
    | _ => usual
  | .list a => match s with
    | `([$xs,*]) =>
      let ty := a.expr
      let es ← xs.getElems.mapM fun x => litE a x
      return es.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
        (mkApp (mkConst ``List.nil [Level.zero]) ty)
    | _ => usual
  | .mk _ _ names _ => match s with
    | `(⟨$xs,*⟩) => fields t (xs.getElems.toList.map (·.raw))
    | `(($x, $xs,*)) => fields t (x.raw :: xs.getElems.toList.map (·.raw))
    | `({ $[$ns:ident := $vs],* }) =>
      if ns.toList.map (·.getId) == names then fields t (vs.toList.map (·.raw)) else usual
    | _ => usual
  | .alias _ t => litE t s
  | .other ty => match s with
    | `(.$i:ident) =>
      match (← getEnv).find? (ty.getAppFn.constName ++ i.getId) with
      | some (.ctorInfo { numFields := 0, numParams := 0, levelParams := [], name, .. }) =>
        return mkConst name
      | _ => usual
    | `($f $xs*) =>
      let `(.$i:ident) := f | usual
      let env ← getEnv
      match env.find? (ty.getAppFn.constName ++ i.getId) with
      | some (.ctorInfo { numFields, numParams := 0, levelParams := [], name, type, .. }) =>
        unless numFields == xs.size do return ← usual
        let mut e := mkConst name
        let mut rest := type
        for x in xs do
          let .forallE _ a b _ := rest | return ← usual
          if b.hasLooseBVars then return ← usual
          e := mkApp e (← litE (.of env a) x)
          rest := b
        return e
      | _ => usual
    | _ => usual
where
  /-- `s` by the ordinary elaborator. -/
  usual : TermElabM Expr := do
    let e ← Term.withSynthesize <| Term.elabTermEnsuringType s t.expr
    instantiateMVars e
  /-- The constructor of `u` on the fields `xs`, the last one built from all that are left. -/
  fields (u : LitTy) (xs : List Syntax) : TermElabM Expr := do
    if let .alias _ u := u then return ← fields u xs
    let .mk _ ctor _ fs := u | usual
    unless 0 < fs.length && fs.length ≤ xs.length do return ← usual
    let k := fs.length - 1
    let es ← (fs.zip (xs.take k)).mapM fun (f, x) => litE f x
    let last := fs.getLast!
    let e ← match xs.drop k with
      | [x] => litE last x
      | ys => fields last ys
    return mkApp (mkAppN ctor es.toArray) e

/-- `v`, a literal read off the syntax. -/
elab "lit% " v:term : term <= ty => do
  litE (.of (← getEnv) (← instantiateMVars ty)) v

/-- A long literal as a definition. -/
elab (docComment)? "lit_def " n:ident " : " ty:term " := " v:term : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let ty ← instantiateMVars (← Term.elabType ty)
    let v ← litE (.of (← getEnv) ty) v
    addDecl <| .defnDecl
      { name, levelParams := [], type := ty, value := v, hints := .regular 1, safety := .safe }
    modifyEnv (addNoncomputable · name)
    enableRealizationsForConst name

end ArchytasZX
