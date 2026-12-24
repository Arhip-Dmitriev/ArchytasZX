/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymLin
import ArchytasZX.BridgeChunk

/-!
# Tables of a linear-form certificate

`lin_labs`, `lin_free`, `lin_rows` and `lin_net` define the certificate's tables as binary tries
from packed numbers. The tables are data: a wrong one fails the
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
noncomputable def Tr.lk {α : Type} (z : α) (t : Tr α) : ℕ → α :=
  Tr.rec (fun _ => z) (fun a _ => a)
    (fun _ _ f g i => Bool.rec (g (Nat.div i 2)) (f (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0)) t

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
noncomputable def mkCert (m nb off W : ℕ) (nt : Tr Node) (lt : Tr LabE) (ft : Tr FreeE) (rt : Tr RowE) : Cert where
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

/-- `mkCert` with the rows checked modulo `md`. -/
noncomputable def mkCertM (md m nb off W : ℕ) (nt : Tr Node) (lt : Tr LabE) (ft : Tr FreeE)
    (rt : Tr RowE) : Cert := { mkCert m nb off W nt lt ft rt with md := md }

/-- The entry of `l`, empty where the trie has none. -/
noncomputable def Tr.comb (t : Tr CombE) (l : ℕ) : CombE :=
  (fun e : CombE => KRec.ifK (Nat.beq e.key l) e ⟨l, 0, 0, [], [], []⟩) (t.lk ⟨0, 0, 0, [], [], []⟩ l)

/-- `mkCertM` with labels `c1` and free z-labels `c2` defined by combinations of rows. -/
noncomputable def mkCertC (md m nb off W : ℕ) (nt : Tr Node) (lt : Tr LabE) (ft : Tr FreeE)
    (rt : Tr RowE) (c1 c2 : Tr CombE) : Cert :=
  { mkCertM md m nb off W nt lt ft rt with
    cf := 1
    c1 := c1.comb
    c2 := c2.comb }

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

/-- `lin_net n w per len [cs]` defines `n : Tr Node` from the fields `i k a b lᵃ⁺ᵇ`: node `i` of
kind `k` (Z, X, F) with `a` outputs and `b` inputs, of dimension and phase index `0`. -/
syntax "lin_net " ident num num num "[" num,* "]" : command

/-- `lin_comb n w per len [cs]` defines `n : Tr CombE` from the fields
`l cb ly k (i z)ᵏ j (i z)ʲ h (i z)ʰ`. -/
syntax "lin_comb " ident num num num "[" num,* "]" : command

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
  | `(lin_comb $n $w $per $len [$cs,*]) =>
    addTr n.getId ``CombE w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
      fun
      | l :: cb :: ly :: k :: r => do
        let (a, r) := formE k r
        let j :: r := r | none
        let (p, r) := formE j r
        let h :: r := r | none
        let (q, r) := formE h r
        let nat := mkRawNatLit
        some ((l, mkApp6 (mkConst ``CombE.mk) (nat l) (nat cb) (nat ly) a p q), r)
      | _ => none
  | `(lin_net $n $w $per $len [$cs,*]) =>
    addTr n.getId ``Node w.getNat per.getNat len.getNat (cs.getElems.toList.map (·.getNat))
      fun
      | i :: k :: a :: b :: r =>
        let ns (xs : List ℕ) := listE (mkConst ``Nat) (xs.toArray.map mkRawNatLit)
        let kind := mkConst (if k == 0 then ``Kind.Z else if k == 1 then ``Kind.X else ``Kind.F)
        let z := mkRawNatLit 0
        some ((i, mkApp5 (mkConst ``Node.mk) kind (ns (r.take a)) (ns ((r.drop a).take b)) z z),
          r.drop (a + b))
      | _ => none

end SymLin
end ArchytasZX
