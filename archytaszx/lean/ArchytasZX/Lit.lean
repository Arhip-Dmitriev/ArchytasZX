/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Diagram
import ArchytasZX.Batch

/-!
# Long literals

`lit_def n : List T := [..]` is `noncomputable def n : List T := [..]` for a list of nodes
(`DNode`) or wires (`Port × Port`) written out in full: the term is read off the syntax directly,
each number a raw literal, and checked by the kernel like any definition.
-/

namespace ArchytasZX

open Lean Elab Command

/-- The type of a literal: number, truth value, generator kind, or a list or structure of these. -/
inductive LitTy where
  | nat
  | bool
  | kind
  | list (a : LitTy)
  | mk (ty ctor : Expr) (fields : List LitTy)

/-- The expression of a literal's type. -/
def LitTy.expr : LitTy → Expr
  | .nat => mkConst ``Nat
  | .bool => mkConst ``Bool
  | .kind => mkConst ``Kind
  | .list a => mkApp (mkConst ``List [Level.zero]) a.expr
  | .mk ty _ _ => ty

/-- A port. -/
def LitTy.port : LitTy := .mk (mkConst ``Port) (mkConst ``Port.mk) [.nat, .bool, .nat]

/-- A wire. -/
def LitTy.wire : LitTy :=
  let p := mkConst ``Port
  .mk (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) p p)
    (mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) p p) [.port, .port]

/-- A diagram node. -/
def LitTy.dnode : LitTy :=
  .mk (mkConst ``DNode) (mkConst ``DNode.mk) [.nat, .kind, .nat, .nat, .list .nat, .list .nat]

/-- The literal `s` of the type `t`. -/
partial def litE (t : LitTy) (s : Syntax) : CommandElabM Expr := do
  match t with
  | .nat => match s with
    | `($n:num) => return mkRawNatLit n.getNat
    | _ => throwErrorAt s "not a number"
  | .bool => match s with
    | `(true) => return mkConst ``Bool.true
    | `(false) => return mkConst ``Bool.false
    | _ => throwErrorAt s "not a truth value"
  | .kind => match s with
    | `(.$i:ident) =>
      let c := ``Kind ++ i.getId
      match (← getEnv).find? c with
      | some (.ctorInfo { numFields := 0, .. }) => return mkConst c
      | _ => throwErrorAt s "not a generator kind without parameters"
    | _ => throwErrorAt s "not a generator kind"
  | .list a => match s with
    | `([$xs,*]) =>
      let ty := a.expr
      let es ← xs.getElems.mapM fun x => litE a x
      return es.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
        (mkApp (mkConst ``List.nil [Level.zero]) ty)
    | _ => throwErrorAt s "not a list"
  | .mk _ ctor fs => match s with
    | `(⟨$xs,*⟩) => fields s ctor fs (xs.getElems.toList.map (·.raw))
    | `(($x, $y)) => fields s ctor fs [x, y]
    | _ => throwErrorAt s "not a structure literal"
where
  /-- The constructor on its fields. -/
  fields (s : Syntax) (ctor : Expr) (fs : List LitTy) (xs : List Syntax) : CommandElabM Expr := do
    unless fs.length == xs.length do throwErrorAt s "wrong number of fields"
    let es ← (fs.zip xs).mapM fun (f, x) => litE f x
    return mkAppN ctor es.toArray

/-- A long list of nodes or wires as a definition. -/
elab (docComment)? "lit_def " n:ident " : " ty:term " := " v:term : command => do
  let t ← match ty with
    | `(List DNode) => pure LitTy.dnode
    | `(List (Port × Port)) => pure LitTy.wire
    | _ => throwErrorAt ty "lit_def reads lists of DNode or Port × Port"
  let t := LitTy.list t
  let v ← litE t v
  let name := (← getCurrNamespace) ++ n.getId
  liftCoreM <| addDecl <| .defnDecl
    { name, levelParams := [], type := t.expr, value := v, hints := .regular 1, safety := .safe }
  modifyEnv (addNoncomputable · name)

end ArchytasZX
