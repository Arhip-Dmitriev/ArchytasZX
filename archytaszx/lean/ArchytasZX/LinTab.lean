/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymLin

/-!
# Tables of a linear-form certificate

`lin_labs`, `lin_free`, `lin_rows` and `lin_nodes` define the certificate's tables as binary tries
from packed numbers and from a network's node list. The tables are data: a wrong one fails the
checks of `Cert.OK`.
-/

namespace ArchytasZX
namespace SymLin

/-- A trie on the bits of its keys, lowest first. -/
inductive Tr (α : Type) where
  | e : Tr α
  | l (a : α) : Tr α
  | n (x y : Tr α) : Tr α

/-- The entry met on the bits of `i`, `z` where there is none. -/
def Tr.lk {α : Type} (z : α) : Tr α → ℕ → α
  | .e, _ => z
  | .l a, _ => a
  | .n x y, i => bif Nat.beq (i % 2) 0 then x.lk z (i / 2) else y.lk z (i / 2)

/-- A label's kind, rank, defining node and form. -/
structure LabE where
  kd : ℕ
  rk : ℕ
  df : ℕ
  V : LF

/-- A free z-label's rank, row and form over the boundary. -/
structure FreeE where
  rk : ℕ
  du : ℕ
  C : LF

/-- A free x-label's Fourier boxes and row. -/
structure RowE where
  tu : LF
  R : LF

/-- The certificate of the tables. -/
def mkCert (m nb off W : ℕ) (nt : Tr Node) (lt : Tr LabE) (ft : Tr FreeE) (rt : Tr RowE) : Cert where
  m := m
  nb := nb
  off := off
  W := W
  nd := nt.lk ⟨.Z, [], [], 0, 0⟩
  kd l := (lt.lk ⟨4, 0, 0, []⟩ l).kd
  rk l := (lt.lk ⟨4, 0, 0, []⟩ l).rk
  df l := (lt.lk ⟨4, 0, 0, []⟩ l).df
  V l := (lt.lk ⟨4, 0, 0, []⟩ l).V
  rk2 l := (ft.lk ⟨0, 0, []⟩ l).rk
  du l := (ft.lk ⟨0, 0, []⟩ l).du
  C l := (ft.lk ⟨0, 0, []⟩ l).C
  tu l := (rt.lk ⟨[], []⟩ l).tu
  R l := (rt.lk ⟨[], []⟩ l).R

/-- `map nd` on consecutive indices from its parts. -/
theorem nodes_cat (nd : ℕ → Node) (xs ys : List Node) (a b c j k : ℕ) (hb : a + j = b)
    (hc : j + k = c) (h1 : xs = (List.range' a j).map nd) (h2 : ys = (List.range' b k).map nd) :
    xs ++ ys = (List.range' a c).map nd := by
  subst hb hc h1 h2
  rw [← List.map_append, List.range'_append_1]

/-- Every label has dimension index `0`. -/
theorem lookup_zero : ∀ (L : List (ℕ × ℕ)), (L.all fun p => Nat.beq p.2 0) = true →
    ∀ l, (L.lookup l).getD 0 = 0
  | [], _, _ => rfl
  | (a, b) :: L, h, l => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
    rw [List.lookup_cons]
    split
    · simpa using h.1
    · exact lookup_zero L h.2 l

/-- `len` fields of `w` bits of `n`, lowest first. -/
def unpkL (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 2 ^ w :: unpkL w k (n >>> w)

/-- `len` fields of `w` bits read from chunks holding `per` fields each. -/
def unpkC (w per : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | len, c :: cs => unpkL w (min per len) c ++ unpkC w per (len - per) cs

open Lean Elab Command in
/-- The list expression of `xs` over the type `ty`. -/
def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

open Lean Elab Command in
/-- Adds the noncomputable definition `n : ty := v` in the current namespace. -/
def addPk (n : Name) (ty v : Expr) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl <| .defnDecl
    { name, levelParams := [], type := ty, value := v, hints := .regular 1, safety := .safe }
  modifyEnv (addNoncomputable · name)

open Lean Elab Command in
/-- The trie expression of the keyed entries over the type `ty`. -/
def trE (ty : Expr) : ℕ → List (ℕ × Expr) → Expr
  | _, [] => mkApp (mkConst ``Tr.e) ty
  | _, [(_, x)] => mkApp2 (mkConst ``Tr.l) ty x
  | 0, _ => mkApp (mkConst ``Tr.e) ty
  | k + 1, xs =>
    let half (b : ℕ) := xs.filterMap fun (i, x) => if i % 2 == b then some (i / 2, x) else none
    mkApp3 (mkConst ``Tr.n) ty (trE ty k (half 0)) (trE ty k (half 1))

open Lean in
/-- The integer expression of the code `2 a` for `a` and `2 a + 1` for `-a - 1`. -/
def intE (z : ℕ) : Expr :=
  mkApp (mkConst (if z % 2 == 0 then ``Int.ofNat else ``Int.negSucc)) (mkRawNatLit (z / 2))

open Lean in
/-- `k` pairs read as a form, and the rest. -/
def formE (k : ℕ) (xs : List ℕ) : Expr × List ℕ := Id.run do
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  let pty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat int
  let mut ps := #[]
  let mut xs := xs
  for _ in [0:k] do
    match xs with
    | i :: z :: r =>
      ps := ps.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat int (mkRawNatLit i) (intE z))
      xs := r
    | _ => pure ()
  return (listE pty ps, xs)

/-- `lin_labs n w per len [cs]` defines `n : Tr LabE` from the fields `l kd rk df k (i z)ᵏ` of `w`
bits. -/
syntax "lin_labs " ident num num num "[" num,* "]" : command

/-- `lin_free n w per len [cs]` defines `n : Tr FreeE` from the fields `l rk du k (i z)ᵏ`. -/
syntax "lin_free " ident num num num "[" num,* "]" : command

/-- `lin_rows n w per len [cs]` defines `n : Tr RowE` from the fields `l k (i z)ᵏ j (i z)ʲ`. -/
syntax "lin_rows " ident num num num "[" num,* "]" : command

/-- `lin_nodes n N` defines `n : Tr Node` as the nodes of the network `N` by position. -/
syntax "lin_nodes " ident ident : command

open Lean Elab Command in
/-- Defines `n : Tr ty` from the entries that `f` reads off the packed fields. -/
def addTr (n : Name) (ty : Name) (w per len : ℕ) (cs : List ℕ)
    (f : List ℕ → Option ((ℕ × Expr) × List ℕ)) : CommandElabM Unit := do
  let mut xs := unpkC w per len cs
  let mut es := #[]
  while !xs.isEmpty do
    match f xs with
    | some (e, r) => es := es.push e; xs := r
    | none => throwError "malformed table"
  let t := mkConst ty
  addPk n (mkApp (mkConst ``Tr) t) (trE t 64 es.toList)

open Lean Meta in
/-- The entries of a closed list expression of literals, constants and `++`. -/
partial def itemsE (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, x, r]) => itemsE r (acc.push x)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => itemsE b (← itemsE a acc)
  | _ =>
    match e with
    | .letE _ _ v b _ => itemsE (b.instantiate1 v) acc
    | .mdata _ b => itemsE b acc
    | _ =>
      match ← unfoldDefinition? e with
      | some e' => itemsE e' acc
      | none => throwError "not a list literal"

open Lean Elab Command in
elab_rules : command
  | `(lin_labs $n $w $per $len [$cs,*]) =>
    addTr n.getId ``LabE w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
      fun
      | l :: kd :: rk :: df :: k :: r =>
        let (f, r) := formE k r
        some ((l, mkApp4 (mkConst ``LabE.mk) (mkRawNatLit kd) (mkRawNatLit rk) (mkRawNatLit df) f), r)
      | _ => none
  | `(lin_free $n $w $per $len [$cs,*]) =>
    addTr n.getId ``FreeE w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
      fun
      | l :: rk :: du :: k :: r =>
        let (f, r) := formE k r
        some ((l, mkApp3 (mkConst ``FreeE.mk) (mkRawNatLit rk) (mkRawNatLit du) f), r)
      | _ => none
  | `(lin_rows $n $w $per $len [$cs,*]) =>
    addTr n.getId ``RowE w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
      fun
      | l :: k :: r =>
        let (f, r) := formE k r
        match r with
        | j :: r =>
          let (g, r) := formE j r
          some ((l, mkApp2 (mkConst ``RowE.mk) f g), r)
        | _ => none
      | _ => none
  | `(lin_nodes $n $N) => do
    let xs ← liftTermElabM do
      let c ← realizeGlobalConstNoOverloadWithInfo N
      let some v := (← getConstInfo c).value? | throwError "no value"
      match v.getAppFnArgs with
      | (``Net.mk, #[ns, _, _]) => itemsE ns #[]
      | _ => throwError "not a network literal"
    let t := mkConst ``Node
    addPk n.getId (mkApp (mkConst ``Tr) t)
      (trE t 64 ((List.range xs.size).zip xs.toList))

end SymLin
end ArchytasZX
