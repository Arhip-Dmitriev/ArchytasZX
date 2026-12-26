/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumPins
import ArchytasZX.PathSumNodes

/-!
# The side conditions of `pinsS` in blocks

`PinsB T s` is what `pinsS T s` needs; `pins_chain T s k` proves it from one theorem for each `k`
path variables and each `k` constraints, by bit masks over folded variables, and one theorem over
the tree.
-/

namespace ArchytasZX
namespace PSem

/-- The root and the rank of `x`. -/
def RenT.find (x : ℕ) : RenT → ℕ × ℕ
  | .leaf => (x, 0)
  | .node l k v n r => bif x.blt k then l.find x else bif k.blt x then r.find x else (v, n)

theorem RenT.find_eq (x : ℕ) : ∀ T : RenT, T.find x = (T.root x, T.rank x)
  | .leaf => rfl
  | .node l k v n r => by
    simp only [RenT.find, RenT.root, RenT.rank]
    cases x.blt k with
    | true => exact RenT.find_eq x l
    | false =>
      cases k.blt x with
      | true => exact RenT.find_eq x r
      | false => rfl

/-- Whether the keys increase strictly from `a` and stay below `b`. -/
def RenT.ord : ℕ → ℕ → RenT → Bool
  | _, _, .leaf => true
  | a, b, .node l k _ _ r => a.ble k && k.blt b && l.ord a k && r.ord (k + 1) b

/-- The number of keys. -/
def RenT.size : RenT → ℕ
  | .leaf => 0
  | .node l _ _ _ r => l.size + (r.size + 1)

/-- The bit mask of the folded keys. -/
def RenT.mask : RenT → ℕ
  | .leaf => 0
  | .node l k _ _ r => l.mask ||| (2 ^ fold k ||| r.mask)

/-- The bit mask of the folded keys of `T` in a list. -/
def pathMask (T : RenT) : List ℕ → ℕ
  | [] => 0
  | x :: l => (bif T.has x then 2 ^ fold x else 0) ||| pathMask T l

/-- The number of entries of a list that are keys of `T`. -/
def pathCount (T : RenT) : List ℕ → ℕ
  | [] => 0
  | x :: l => (bif T.has x then 1 else 0) + pathCount T l

/-- The bit of the folded key a constraint gives, `0` when it gives none. -/
def pinBit (T : RenT) : F2 → ℕ
  | [[a], [b]] =>
    match T.find a, T.find b with
    | (u, m), (v, n) =>
      bif u.beq v then bif n.blt m then 2 ^ fold a else bif m.blt n then 2 ^ fold b else 0 else 0
  | _ => 0

/-- The bit mask of the folded keys given by a list of constraints. -/
def consMask (T : RenT) : List F2 → ℕ
  | [] => 0
  | q :: l => pinBit T q ||| consMask T l

/-- Every bit of `m` is a folded entry of `l`. -/
def Bits (m : ℕ) (l : List ℕ) : Prop := ∀ i, m.testBit i = true → ∃ x ∈ l, fold x = i

theorem Bits.zero (l : List ℕ) : Bits 0 l := fun i h => by simp at h

theorem Bits.one (x : ℕ) : Bits (2 ^ fold x) [x] := fun i h => by
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact ⟨x, List.mem_singleton.2 rfl, h⟩

theorem Bits.append {m n : ℕ} {a b : List ℕ} (h1 : Bits m a) (h2 : Bits n b) :
    Bits (m ||| n) (a ++ b) := fun i h => by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, hx, e⟩ := h1 i h
    exact ⟨x, List.mem_append_left _ hx, e⟩
  · obtain ⟨x, hx, e⟩ := h2 i h
    exact ⟨x, List.mem_append_right _ hx, e⟩

theorem mask_mem (x : ℕ) : ∀ T : RenT, x ∈ T.keys → T.mask.testBit (fold x) = true
  | .leaf, h => by simp [RenT.keys] at h
  | .node l k _ _ r, h => by
    simp only [RenT.keys, List.mem_append, List.mem_cons] at h
    simp only [RenT.mask, Nat.testBit_or, Bool.or_eq_true]
    rcases h with h | h | h
    · exact Or.inl (mask_mem x l h)
    · subst h; exact Or.inr (Or.inl (by rw [Nat.testBit_two_pow]; simp))
    · exact Or.inr (Or.inr (mask_mem x r h))

theorem size_keys : ∀ T : RenT, T.size = T.keys.length
  | .leaf => rfl
  | .node l _ _ _ r => by simp [RenT.size, RenT.keys, size_keys l, size_keys r]

theorem ord_keys : ∀ (T : RenT) (a b : ℕ), T.ord a b = true →
    T.keys.Nodup ∧ ∀ x ∈ T.keys, a ≤ x ∧ x < b
  | .leaf, _, _, _ => by simp [RenT.keys]
  | .node l k _ _ r, a, b, h => by
    simp only [RenT.ord, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h2 := of_blt h2
    obtain ⟨nl, bl⟩ := ord_keys l a k h3
    obtain ⟨nr, br⟩ := ord_keys r (k + 1) b h4
    constructor
    · refine List.nodup_append.2 ⟨nl, List.nodup_cons.2 ⟨fun q => ?_, nr⟩, ?_⟩
      · have := (br k q).1; omega
      · intro x hx y hy e
        subst e
        have := (bl x hx).2
        rcases List.mem_cons.1 hy with hy | hy
        · omega
        · have := (br x hy).1; omega
    · intro x hx
      simp only [RenT.keys, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · have := bl x hx; omega
      · omega
      · have := br x hx; omega

/-- A stretch of the path: the mask and the number of its keys of `T`. -/
def PathB (T : RenT) (l : List ℕ) (m n : ℕ) : Prop :=
  Bits m (l.filter T.has) ∧ (l.filter T.has).length = n

/-- A stretch of the constraints: the mask of the keys they give. -/
def ConsB (T : RenT) (l : List F2) (m : ℕ) : Prop := Bits m (l.flatMap (pinKey T))

theorem PathB.nil (T : RenT) : PathB T [] 0 0 := ⟨Bits.zero _, rfl⟩

theorem ConsB.nil (T : RenT) : ConsB T [] 0 := Bits.zero _

theorem PathB.append {T : RenT} {a b : List ℕ} {m n u v : ℕ} (h1 : PathB T a m u)
    (h2 : PathB T b n v) : PathB T (a ++ b) (m ||| n) (u + v) := by
  unfold PathB
  rw [List.filter_append, List.length_append, h1.2, h2.2]
  exact ⟨h1.1.append h2.1, rfl⟩

theorem ConsB.append {T : RenT} {a b : List F2} {m n : ℕ} (h1 : ConsB T a m)
    (h2 : ConsB T b n) : ConsB T (a ++ b) (m ||| n) := by
  unfold ConsB
  rw [List.flatMap_append]
  exact Bits.append h1 h2

theorem pathB_self (T : RenT) : ∀ l : List ℕ, PathB T l (pathMask T l) (pathCount T l)
  | [] => PathB.nil T
  | x :: l => by
    refine PathB.append (a := [x]) ?_ (pathB_self T l)
    unfold PathB
    cases h : T.has x with
    | true => simpa [h] using Bits.one x
    | false => simpa [h] using Bits.zero _

theorem pinBit_bits (T : RenT) (q : F2) : Bits (pinBit T q) (pinKey T q) := by
  unfold pinBit pinKey
  split
  · rename_i a b
    simp only [RenT.find_eq]
    cases (T.root a).beq (T.root b) with
    | false => exact Bits.zero _
    | true =>
      cases (T.rank b).blt (T.rank a) with
      | true => exact Bits.one a
      | false =>
        cases (T.rank a).blt (T.rank b) with
        | true => exact Bits.one b
        | false => exact Bits.zero _
  · exact Bits.zero _

theorem consB_self (T : RenT) : ∀ l : List F2, ConsB T l (consMask T l)
  | [] => ConsB.nil T
  | q :: l => by
    have h := Bits.append (pinBit_bits T q) (consB_self T l)
    unfold ConsB
    rwa [List.flatMap_cons]

theorem PathB.of (T : RenT) (l : List ℕ) (m n : ℕ)
    (h : ((pathMask T l).beq m && (pathCount T l).beq n) = true) : PathB T l m n := by
  rw [Bool.and_eq_true] at h
  rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
  exact pathB_self T l

theorem ConsB.of (T : RenT) (l : List F2) (m : ℕ) (h : (consMask T l).beq m = true) :
    ConsB T l m := by
  rw [← Nat.eq_of_beq_eq_true h]
  exact consB_self T l

theorem PinsB.of {T : RenT} {s : Data} {m n k : ℕ} (b : ℕ) (hp : PathB T s.path m n)
    (hc : ConsB T s.cons k)
    (h : (T.ord 0 b && T.mask.beq m && T.mask.beq k && T.size.beq n) = true) : PinsB T s := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have hn := (ord_keys T 0 b h1).1
  have hin : ∀ {l : List ℕ} {j : ℕ}, Bits j l → T.mask = j → ∀ x ∈ T.keys, x ∈ l := by
    intro l j hb e x hx
    obtain ⟨y, hy, q⟩ := hb _ (e ▸ mask_mem x T hx)
    exact fold_inj q ▸ hy
  have hperm : T.keys.Perm (s.path.filter T.has) :=
    (List.subperm_of_subset hn (hin hp.1 h2)).perm_of_length_le
      (by rw [hp.2, ← h4, size_keys])
  exact ⟨hperm.nodup_iff.1 hn, fun x => hperm.mem_iff.symm, hin hc h3⟩

open Lean Meta Elab Command

/-- The value a `RenT` term of numerals denotes. -/
partial def decRen (e : Expr) : MetaM RenT := do
  if e.isAppOfArity ``RenT.node 5 then
    return .node (← decRen (e.getArg! 0)) (← decNat (e.getArg! 1)) (← decNat (e.getArg! 2))
      (← decNat (e.getArg! 3)) (← decRen (e.getArg! 4))
  unless e.isConstOf ``RenT.leaf do throwError "decRen: not a tree{indentExpr e}"
  return .leaf

/-- The elements of a list term in stretches of `k`. -/
def slices (k : ℕ) (e : Expr) : MetaM (List (List Expr)) :=
  return (← decList pure e).toChunks k

/-- `n : PinsB T s` through one theorem for each `k` path variables and constraints of `s`. -/
def pinBlocks (n : Name) (T s : Expr) (k : ℕ) : MetaM Unit := do
  let some tv := (← getConstInfo T.constName!).value? | throwError "pins_chain: no table"
  let t ← decRen tv
  let some d := (← getConstInfo s.constName!).value? | throwError "pins_chain: no path sum"
  let bool := mkConst ``Bool.true
  let list := mkApp (mkConst ``List [Level.zero])
  let f2T := list (list (mkConst ``Nat))
  let nat := mkConst ``Nat
  let mut ps : Array Expr := #[]
  for xs in ← slices k (d.getArg! 0) do
    let l := listE nat xs
    let v ← decList decNat l
    let (m, c) := (mkRawNatLit (pathMask t v), mkRawNatLit (pathCount t v))
    let name := n.appendAfter s!"_p{ps.size}"
    let ok := mkApp2 (mkConst ``and)
      (mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``pathMask) T l) m)
      (mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``pathCount) T l) c)
    addThm (name.appendAfter "h") (← mkEq ok bool) (← mkEqRefl bool)
    addThm name (mkApp4 (mkConst ``PathB) T l m c)
      (mkApp5 (mkConst ``PathB.of) T l m c (mkConst (name.appendAfter "h")))
    ps := ps.push (mkConst name)
  let mut cs : Array Expr := #[]
  for xs in ← slices k (d.getArg! 2) do
    let l := listE f2T xs
    let m := mkRawNatLit (consMask t (← decList (decList (decList decNat)) l))
    let name := n.appendAfter s!"_c{cs.size}"
    addThm (name.appendAfter "h")
      (← mkEq (mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``consMask) T l) m) bool)
      (← mkEqRefl bool)
    addThm name (mkApp3 (mkConst ``ConsB) T l m)
      (mkApp4 (mkConst ``ConsB.of) T l m (mkConst (name.appendAfter "h")))
    cs := cs.push (mkConst name)
  let hp ← ps.foldrM (fun a b => mkAppM ``PathB.append #[a, b]) (mkApp (mkConst ``PathB.nil) T)
  let hc ← cs.foldrM (fun a b => mkAppM ``ConsB.append #[a, b]) (mkApp (mkConst ``ConsB.nil) T)
  let pT ← inferType hp
  let cT ← inferType hc
  let (m, c, j) := (pT.getArg! 2, pT.getArg! 3, cT.getArg! 2)
  let top := mkRawNatLit (t.keys.foldl max 0 + 1)
  let beq := fun a b => mkApp2 (mkConst ``Nat.beq) a b
  let conj := fun a b => mkApp2 (mkConst ``and) a b
  let mask := mkApp (mkConst ``RenT.mask) T
  let ok := conj (conj (conj (mkApp3 (mkConst ``RenT.ord) (mkRawNatLit 0) top T) (beq mask m))
    (beq mask j)) (beq (mkApp (mkConst ``RenT.size) T) c)
  addThm (n.appendAfter "_t") (← mkEq ok bool) (← mkEqRefl bool)
  addThm (n.appendAfter "_p") (mkApp4 (mkConst ``PathB) T (mkApp (mkConst ``Data.path) s) m c) hp
  addThm (n.appendAfter "_c") (mkApp3 (mkConst ``ConsB) T (mkApp (mkConst ``Data.cons) s) j) hc
  addThm n (mkApp2 (mkConst ``PinsB) T s)
    (mkAppN (mkConst ``PinsB.of) #[T, s, m, c, j, top, mkConst (n.appendAfter "_p"),
      mkConst (n.appendAfter "_c"), mkConst (n.appendAfter "_t")])

/-- `T_ok : PinsB T s` for a literal table `T` and path sum `s` (see `pinBlocks`). -/
elab "pins_chain " T:ident s:ident k:num : command =>
  liftTermElabM do
    let te ← Term.elabTerm T none
    let se ← Term.elabTerm s none
    pinBlocks (te.constName!.appendAfter "_ok") te se k.getNat

/-- The folded fragments of a list of nodes. -/
noncomputable def foldFs (M : ℕ) (dig : ℕ → List ℕ) (ss : List NS) : List Frag :=
  ((ss.map (NS.pair M dig)).map Prod.snd).map foldF

/-- `A` with the bits of every fragment's variables. -/
def maskV : List Frag → ℕ → ℕ
  | [], A => A
  | f :: fs, A => maskV fs (A ||| maskOf (fragVars f) 0)

/-- `B` with the bits of every fragment's path. -/
def maskP : List Frag → ℕ → ℕ
  | [], B => B
  | f :: fs, B => maskP fs (B ||| maskOf f.path 0)

/-- `disjB` over a stretch of fragments, the masks after it being `C` and `D`. -/
def disjTo : List Frag → ℕ → ℕ → ℕ → ℕ → Bool
  | [], A, B, C, D => A.beq C && B.beq D
  | f :: fs, A, B, C, D =>
    maskOf f.path 0 &&& A == 0 && maskOf (fragVars f) 0 &&& B == 0 &&
      disjTo fs (A ||| maskOf (fragVars f) 0) (B ||| maskOf f.path 0) C D

theorem disjTo_append {b : List Frag} {C D : ℕ} (hb : disjB b C D = true) :
    ∀ (a : List Frag) (A B : ℕ), disjTo a A B C D = true → disjB (a ++ b) A B = true
  | [], A, B, h => by
    simp only [disjTo, Bool.and_eq_true] at h
    rw [List.nil_append, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
    exact hb
  | f :: fs, A, B, h => by
    simp only [disjTo, Bool.and_eq_true] at h
    simp only [List.cons_append, disjB, Bool.and_eq_true]
    exact ⟨h.1, disjTo_append hb fs _ _ h.2⟩

theorem disj_nil (M : ℕ) (dig : ℕ → List ℕ) (A B : ℕ) : disjB (foldFs M dig []) A B = true := rfl

theorem disj_append (M : ℕ) (dig : ℕ → List ℕ) (a b : List NS) (A B C D : ℕ)
    (h1 : disjTo (foldFs M dig a) A B C D = true) (h2 : disjB (foldFs M dig b) C D = true) :
    disjB (foldFs M dig (a ++ b)) A B = true := by
  unfold foldFs at *
  simp only [List.map_append]
  exact disjTo_append h2 _ _ _ h1

theorem disj_last (M : ℕ) (dig : ℕ → List ℕ) (a : List NS) (A B C D : ℕ)
    (h : disjTo (foldFs M dig a) A B C D = true) : disjB (foldFs M dig a) A B = true := by
  rw [← List.append_nil a]
  exact disj_append M dig a [] A B C D h (disj_nil M dig C D)

/-- The numeral the kernel reduces `e` to. -/
def kernelNat (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => return mkRawNatLit n
  | _ => throwError "kernelNat: no numeral"

/-- `n : disjB (foldFs M dig s) 0 0 = true` for `s` the concatenation of the lists `ns`, through
one theorem for each of them. -/
def disjBlocks (n : Name) (M dig s : Expr) (ns : Array Expr) : MetaM Unit := do
  let bool := mkConst ``Bool.true
  let mut A := mkRawNatLit 0
  let mut B := A
  let mut hs : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  for a in ns do
    let fs := mkApp3 (mkConst ``foldFs) M dig a
    let C ← kernelNat (mkApp2 (mkConst ``maskV) fs A)
    let D ← kernelNat (mkApp2 (mkConst ``maskP) fs B)
    let name := n.appendAfter s!"_{hs.size}"
    addThm name (← mkEq (mkAppN (mkConst ``disjTo) #[fs, A, B, C, D]) bool) (← mkEqRefl bool)
    hs := hs.push (a, A, B, C, D, mkConst name)
    (A, B) := (C, D)
  let (a0, v, w, v', w', h0) := hs.back!
  let mut l := a0
  let mut p := mkAppN (mkConst ``disj_last) #[M, dig, a0, v, w, v', w', h0]
  for (a, v, w, v', w', h) in hs.pop.reverse do
    p := mkAppN (mkConst ``disj_append) #[M, dig, a, l, v, w, v', w', h, p]
    l ← mkAppM ``HAppend.hAppend #[a, l]
  let zero := mkRawNatLit 0
  addThm n (← mkEq (mkApp3 (mkConst ``disjB) (mkApp3 (mkConst ``foldFs) M dig s) zero zero) bool) p

/-- `n : disjB (foldFs M dig s) 0 0 = true` over the lists `ns` that make up `s`. -/
elab "disj_chain " n:ident M:num dig:ident s:ident ns:ident+ : command =>
  liftTermElabM do
    let M := mkRawNatLit M.getNat
    let dig ← Term.elabTerm dig none
    let s ← Term.elabTerm s none
    disjBlocks ((← getCurrNamespace) ++ n.getId) M dig s (← ns.mapM (Term.elabTerm · none))

end PSem
end ArchytasZX
