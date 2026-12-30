/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Read
import ArchytasZX.RangeFam

/-!
# Texts with general boxes

`readG ns t` reads a text of the diagram language with ranges, `link`, `when` and `[..]`, where `ns`
are the names that have a value from outside. `GSrc.Means ρ A` states that `A` is the diagram of
the text when each such name `c` has the value `ρ c`. `SameG vs L R` states
that the texts `L` and `R` are read and mean the same tensor, `DifferG vs L R` that they differ.

A port copy is the label `(i, xs, [])`: `i` counts the legs of the nodes in the order of the text,
the inputs of a node before its outputs, and `xs` are the indices of its box. A node copy is
`(i, xs, [])` for the `i`-th node. A boundary place is `(i, xs, [])`: `i` counts the items of the
`inputs` lines and then those of the `outputs` lines, and `xs` are the indices that the item names.

Indices are whole numbers from 0. A text outside this syntax is not read.
-/

namespace ArchytasZX.ReadG

open Read

/-! ## Numbers and conditions -/

/-- A condition on whole numbers. -/
inductive Cd
  | tt
  | le (a b : Ex) | lt (a b : Ex) | eq (a b : Ex)
  | no (a : Cd) | and (a b : Cd) | or (a b : Cd)
  deriving DecidableEq, Repr

/-- The whole number, a name `c` read as `ρ c`; `.div` is the quotient without its remainder. -/
def int (ρ : ℕ → ℤ) : Ex → ℤ
  | .num n => n
  | .var c => ρ c
  | .neg a => -int ρ a
  | .add a b => int ρ a + int ρ b
  | .sub a b => int ρ a - int ρ b
  | .mul a b => int ρ a * int ρ b
  | .div a b => int ρ a / int ρ b
  | .pow a b => int ρ a ^ (int ρ b).toNat
  | _ => 0

/-- The real number, a name `c` read as `ρ c`; exponents are whole numbers. -/
noncomputable def real (ρ : ℕ → ℤ) : Ex → ℝ
  | .num n => n
  | .var c => ρ c
  | .neg a => -real ρ a
  | .add a b => real ρ a + real ρ b
  | .sub a b => real ρ a - real ρ b
  | .mul a b => real ρ a * real ρ b
  | .div a b => real ρ a / real ρ b
  | .pow a b => real ρ a ^ int ρ b
  | _ => 0

/-- Both conditions. -/
def Cd.both : Cd → Cd → Cd
  | .tt, b => b
  | a, .tt => a
  | a, b => .and a b

def Cd.holds (ρ : ℕ → ℤ) : Cd → Prop
  | .tt => True
  | .le a b => int ρ a ≤ int ρ b
  | .lt a b => int ρ a < int ρ b
  | .eq a b => int ρ a = int ρ b
  | .no a => ¬a.holds ρ
  | .and a b => a.holds ρ ∧ b.holds ρ
  | .or a b => a.holds ρ ∨ b.holds ρ

/-- `e` with the names of `s` replaced. -/
def put (s : List (ℕ × Ex)) : Ex → Ex
  | .num n => .num n
  | .var c => (s.lookup c).getD (.var c)
  | .neg a => .neg (put s a)
  | .call f a => .call f (put s a)
  | .add a b => .add (put s a) (put s b)
  | .sub a b => .sub (put s a) (put s b)
  | .mul a b => .mul (put s a) (put s b)
  | .div a b => .div (put s a) (put s b)
  | .pow a b => .pow (put s a) (put s b)

def Cd.put (s : List (ℕ × Ex)) : Cd → Cd
  | .tt => .tt
  | .le a b => .le (ReadG.put s a) (ReadG.put s b)
  | .lt a b => .lt (ReadG.put s a) (ReadG.put s b)
  | .eq a b => .eq (ReadG.put s a) (ReadG.put s b)
  | .no a => .no (a.put s)
  | .and a b => .and (a.put s) (b.put s)
  | .or a b => .or (a.put s) (b.put s)

/-- The names. -/
def vars : Ex → List ℕ
  | .num _ => []
  | .var c => [c]
  | .neg a | .call _ a => vars a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => vars a ++ vars b

/-- Sums, differences, products with a part without names, and quotients by a number, over the names
`ks`. -/
def lin (ks : List ℕ) : Ex → Bool
  | .num _ => true
  | .var c => ks.any (Nat.beq c)
  | .neg a => lin ks a
  | .add a b | .sub a b => lin ks a && lin ks b
  | .mul a b => lin ks a && lin ks b && ((vars a).isEmpty || (vars b).isEmpty)
  | .div a (.num n) => lin ks a && Nat.blt 0 n
  | _ => false

/-- Surely positive, for the names `ds` positive. -/
def pos (ds : List ℕ) : Ex → Bool
  | .num n => Nat.blt 0 n
  | .var c => ds.any (Nat.beq c)
  | .add a b | .mul a b | .div a b => pos ds a && pos ds b
  | .pow a _ => pos ds a
  | _ => false

/-- A real number over the names `ks`: divisors, and bases under an exponent that is not a number
written out, are surely positive. -/
def fine (ks ds : List ℕ) : Ex → Bool
  | .num _ => true
  | .var c => ks.any (Nat.beq c)
  | .neg a => fine ks ds a
  | .add a b | .sub a b | .mul a b => fine ks ds a && fine ks ds b
  | .div a b => fine ks ds a && fine ks ds b && pos ds b
  | .pow a b => fine ks ds a && lin ks b && (pos ds a || match b with | .num n => Nat.blt 0 n | _ => false)
  | .call _ _ => false

/-- A dimension: a product of powers of numbers and of names of `ds`. -/
def size (ks ds : List ℕ) : Ex → Bool
  | .num n => Nat.blt 0 n
  | .var c => ds.any (Nat.beq c)
  | .mul a b => size ks ds a && size ks ds b
  | .pow a (.num _) => size ks ds a
  | _ => false

/-! ## Conditions of a text -/

/-- The comparison that `r` begins with. -/
def rel : List Tok → Option ((Ex → Ex → Cd) × List Tok)
  | .p 60 :: .p 61 :: r => some (.le, r)
  | .p 60 :: r => some (.lt, r)
  | .p 62 :: .p 61 :: r => some (fun a b => .le b a, r)
  | .p 62 :: r => some (fun a b => .lt b a, r)
  | .p 33 :: .p 61 :: r => some (fun a b => .no (.eq a b), r)
  | .p 61 :: .p 61 :: r => some (.eq, r)
  | .p 61 :: r => some (.eq, r)
  | _ => none

/-- Reads a whole number with `+`, `-`, `*`, `% NUMBER` and `// NUMBER`, where operators stronger than
`m` bind; `a` is the part before the next operator. A sign goes before a whole product, and `a % n` is
`a - a // n * n`. `f` bounds the steps. -/
def number : ℕ → ℕ → Option Ex → List Tok → Option (Ex × List Tok)
  | 0, _, _, _ => none
  | f + 1, m, none, .p 45 :: r => (number f 1 none r).bind fun (a, r) => number f m (some (.neg a)) r
  | f + 1, m, none, .p 40 :: r => (number f 0 none r).bind fun
    | (a, .p 41 :: r) => number f m (some a) r
    | _ => none
  | f + 1, m, none, .w c s n :: r => number f m (some (if s = 0 then .num n else .var c)) r
  | _ + 1, _, none, _ => none
  | f + 1, m, some a, .p 37 :: .w c 0 n :: r =>
    if m < 2 then number f m (some (.sub a (.mul (.div a (.num n)) (.num n)))) r
    else some (a, .p 37 :: .w c 0 n :: r)
  | f + 1, m, some a, .p 47 :: .p 47 :: .w c 0 n :: r =>
    if m < 2 then number f m (some (.div a (.num n))) r
    else some (a, .p 47 :: .p 47 :: .w c 0 n :: r)
  | f + 1, m, some a, .p 42 :: r =>
    if m < 2 then (number f 2 none r).bind fun (b, r) => number f m (some (.mul a b)) r
    else some (a, .p 42 :: r)
  | f + 1, m, some a, .p 43 :: r =>
    if m < 1 then (number f 1 none r).bind fun (b, r) => number f m (some (.add a b)) r
    else some (a, .p 43 :: r)
  | f + 1, m, some a, .p 45 :: r =>
    if m < 1 then (number f 1 none r).bind fun (b, r) => number f m (some (.sub a b)) r
    else some (a, .p 45 :: r)
  | _ + 1, _, some a, r => some (a, r)

/-- A linear number at the start of `r`. -/
def term (ks : List ℕ) (r : List Tok) : Option (Ex × List Tok) :=
  (number (2 * r.length + 2) 0 none r).filter fun e => lin ks e.1

/-- `a < b <= c …` after its first number `a`. -/
def chain (ks : List ℕ) : ℕ → Ex → List Tok → Option (Cd × List Tok)
  | 0, _, _ => none
  | f + 1, a, r => (rel r).bind fun (o, r) => (term ks r).bind fun (b, r) => match rel r with
    | none => some (o a b, r)
    | some _ => (chain ks f b r).map fun (c, r) => (.and (o a b) c, r)

def isW (s : List Char) : Tok → Bool
  | .w a _ _ => Nat.beq a (code s)
  | _ => false

/-- A condition at the start of `r`: `m` is 0 for one with `or`, 1 with `and`, 2 for a single one. -/
def cond (ks : List ℕ) : ℕ → ℕ → List Tok → Option (Cd × List Tok)
  | 0, _, _ => none
  | f + 1, 0, r => (cond ks f 1 r).bind fun (a, r) => match r with
    | t :: r' => if isW ['o', 'r'] t then (cond ks f 0 r').map fun (b, r) => (.or a b, r) else some (a, r)
    | [] => some (a, r)
  | f + 1, 1, r => (cond ks f 2 r).bind fun (a, r) => match r with
    | t :: r' => if isW ['a', 'n', 'd'] t then (cond ks f 1 r').map fun (b, r) => (.and a b, r) else some (a, r)
    | [] => some (a, r)
  | f + 1, _, r =>
    let plain := (term ks r).bind fun (a, r) => chain ks (r.length + 1) a r
    match r with
    | t :: r' => if isW ['n', 'o', 't'] t then (cond ks f 2 r').map fun (a, r) => (.no a, r)
      else if t = .p 40 then match cond ks f 0 r' with
        | some (a, .p 41 :: r) => if (rel r).isNone && match r with
            | [] => true
            | t :: _ => isW ['o', 'r'] t || isW ['a', 'n', 'd'] t || t = .p 41 then some (a, r) else plain
        | _ => plain
      else plain
    | [] => none

/-- A condition and nothing else. -/
def whole (ks : List ℕ) (r : List Tok) : Option Cd :=
  (cond ks (3 * r.length + 3) 0 r).bind fun (a, r) => if r.isEmpty then some a else none

/-- `r` before and after the word `when`. -/
def cut (r : List Tok) : List Tok × Option (List Tok) :=
  match r.span (!isW ['w', 'h', 'e', 'n'] ·) with
  | (a, _ :: b) => (a, some b)
  | (a, []) => (a, none)

/-- The parts of a list between the marks `c` outside brackets of each kind. -/
def split (c : ℕ) : ℕ → List Tok → List (List Tok)
  | _, [] => [[]]
  | k, a :: t =>
    if k = 0 ∧ a = .p c then [] :: split c 0 t
    else match split c (if a = .p 40 ∨ a = .p 91 ∨ a = .p 123 then k + 1
        else if a = .p 41 ∨ a = .p 93 ∨ a = .p 125 then k - 1 else k) t with
      | [] => [[a]]
      | l :: ls => (a :: l) :: ls

/-! ## What a text says -/

/-- The indices of a box with the condition on them, those of the boxes around it before its own. -/
structure Rg where
  xs : List ℕ := []
  cd : Cd := .tt
  deriving DecidableEq, Repr

/-- A node: its name, kind, numbers of inputs and outputs, dimension, and phases by level. -/
structure GN where
  id : ℕ
  kind : Kind
  a : ℕ
  b : ℕ
  dim : Ex
  ph : List (Tok × Ex) := []
  deriving DecidableEq, Repr

/-- Port copies joined, or put on the boundary: for all values of `xs` with `cd`, the copies of the
ports `ends` with the given indices. -/
structure Fam where
  xs : List ℕ
  cd : Cd
  ends : List (Port × List Ex)
  deriving DecidableEq, Repr

/-- A box as written: its name, indices, nodes or ports, and the box around it; `num` is its number of
copies where the text has one, `ruled` says that it has ranges, `pair` that it holds pairs or their
legs, `twin` is the pair box whose second partners the ports face, and `base` the one whose first
partners they are. -/
structure BoxT where
  id : ℕ
  rg : Rg
  nodes : List ℕ := []
  ports : List Port := []
  up : Option ℕ := none
  num : Option Ex := none
  ruled : Bool := false
  pair : Bool := false
  twin : Option ℕ := none
  base : Option ℕ := none
  deriving DecidableEq, Repr

/-- The statements of a text; `links`, `outs` and `ins` hold unread items. -/
structure Txt where
  nodes : List GN := []
  wires : List (Port × Port) := []
  boxes : List BoxT := []
  links : List (List Tok) := []
  outs : List (List Tok × Option (List Tok)) := []
  ins : List (List Tok × Option (List Tok)) := []
  io : List Bool := []
  given : List Cd := []
  vals : List (ℕ × ℕ) := []
  scal : List Ex := []
  cops : List (ℕ × Ex) := []
  deriving DecidableEq, Repr

def Txt.app (a b : Txt) : Txt :=
  ⟨a.nodes ++ b.nodes, a.wires ++ b.wires, a.boxes ++ b.boxes, a.links ++ b.links, a.outs ++ b.outs,
    a.ins ++ b.ins, a.io ++ b.io, a.given ++ b.given, a.vals ++ b.vals,
    a.scal ++ b.scal, a.cops ++ b.cops⟩

/-- The scalar `e` of each copy of a box of `num` copies, or of each pair of them. -/
structure Cop where
  e : Ex
  num : Ex
  pair : Bool
  deriving DecidableEq, Repr

/-- A text read: `rg` holds the indices of each leg, legs in the order of `legs`; `home` those of each
node; names of nodes are places. -/
structure GSrc where
  nodes : List GN
  home : List Rg
  legs : List (Port × Rg)
  links : List Fam
  slots : List Fam
  given : List Cd
  vals : List (ℕ × ℕ)
  dims : List ℕ
  scal : List Ex := []
  cops : List Cop := []
  deriving DecidableEq, Repr

/-! ## Statements -/

/-- Words that no index is. -/
def reserved : List (List Char) :=
  [['a', 'n', 'd'], ['o', 'r'], ['n', 'o', 't'], ['i', 'n'], ['w', 'h', 'e', 'n'], ['a', 's'],
    ['r', 'e', 'v'], ['i', 'n', 'i', 't'], ['t', 'a', 'i', 'l'], ['v', 'a', 'l']]

/-- The names that `r` uses and that are not in `ks` nor reserved, each once, in order. -/
def fresh (ks : List ℕ) : List Tok → List ℕ
  | [] => []
  | .w c s _ :: r => if Nat.beq s 0 || ks.any (Nat.beq c) || !name c ||
        reserved.any (fun w => Nat.beq c (code w)) then fresh ks r
      else c :: fresh (c :: ks) r
  | _ :: r => fresh ks r

/-- `k: value, …}`, each entry a level, the levels rising, or, alone, a name for the level. -/
def entries (ks ds : List ℕ) (m : ℕ) : ℕ → List Tok → Option (List (Tok × Ex))
  | f + 1, .w c s n :: .p 58 :: r => match expr m 0 none r with
    | some (e, [.p 125]) =>
      if Nat.beq s 0 then if fine ks ds e then some [(.w c s n, e)] else none
      else if name c && fine ks ds e then some [(.w c s n, e)] else none
    | some (e, .p 44 :: r) => if Nat.beq s 0 && fine ks ds e then (entries ks ds m f r).bind fun es =>
        match es with
        | (.w _ 0 k, _) :: _ => if Nat.blt n k then some ((.w c s n, e) :: es) else none
        | _ => none
      else none
    | _ => none
  | _, _ => none

/-- The arguments `r` with the first dimension of `ds` where they name none. -/
def sized (ds : List ℕ) (r : List Tok) : List Tok := match ds, r with
  | d :: _, .p 41 :: r => .w d d 0 :: .p 41 :: r
  | d :: _, .w a s n :: .p 45 :: .p 62 :: .w b t m :: .p 41 :: r =>
    .w a s n :: .p 45 :: .p 62 :: .w b t m :: .p 44 :: .w d d 0 :: .p 41 :: r
  | _, r => r

/-- The generator called `k` with its arguments, as the node `g`; the names in its phases are
checked by `fin`. -/
def gen (ks ds : List ℕ) (g k : ℕ) (r : List Tok) : Option GN :=
  let sz (r : List Tok) := (expr (2 * r.length + 2) 0 none r).filter fun e => size ks ds e.1
  match sized ds r with
  | .w _ 0 a :: .p 45 :: .p 62 :: .w _ 0 b :: .p 44 :: r => (sz r).bind fun
    | (d, [.p 41]) => if Nat.beq (a + b) 0 then none
      else if Nat.beq k (code ['Z']) then some ⟨g, .Z, a, b, d, []⟩
      else if Nat.beq k (code ['X']) then some ⟨g, .X, a, b, d, []⟩
      else if Nat.beq k (code ['W']) && Nat.beq a 1 then some ⟨g, .W, a, b, d, []⟩
      else none
    | (d, .p 41 :: t :: .p 123 :: r) =>
      if isW ['p', 'h', 'a', 's', 'e'] t && !Nat.beq (a + b) 0 then
        (entries (fresh ks r ++ ks) ds (2 * r.length + 2) (r.length + 1) r).bind fun es =>
          if Nat.beq k (code ['Z']) then some ⟨g, .Z, a, b, d, es⟩
          else if Nat.beq k (code ['X']) then some ⟨g, .X, a, b, d, es⟩ else none
      else none
    | _ => none
  | r => (sz r).bind fun
    | (d, [.p 41]) => if Nat.beq k (code ['F']) then some ⟨g, .F, 1, 1, d, []⟩
      else if Nat.beq k (code ['T']) then some ⟨g, .T, 1, 1, d, []⟩
      else if Nat.beq k (code ['T', 'i']) then some ⟨g, .Ti, 1, 1, d, []⟩ else none
    | _ => none

/-- `j<n, 0<l<=j, …` after the indices `g`: a name that a range begins with is at least 0. -/
def ranges (ks : List ℕ) : Rg → List (List Tok) → Option Rg
  | g, [] => some g
  | g, l :: ls =>
    let new := fresh (g.xs ++ ks) l
    (whole (g.xs ++ new ++ ks) l).bind fun c =>
      let low := match l with
        | .w a _ _ :: .p 60 :: _ => if new.any (Nat.beq a) then Cd.and (.le (.num 0) (.var a)) c else c
        | _ => c
      ranges ks ⟨g.xs ++ new, g.cd.both low⟩ ls

/-- The word after `s` in the head of a box, if `s` is there, and the head without them. -/
def after (s : List Char) : List Tok → Option ℕ × List Tok
  | [] => (none, [])
  | t :: r => if isW s t then match r with
      | .w c _ _ :: r => (some c, r)
      | _ => (none, t :: r)
    else let (o, r) := after s r; (o, t :: r)

/-- What a box holds: names of nodes, ports, and nodes declared in place. -/
def item (ks ds : List ℕ) (b : BoxT) (s : Txt) : List Tok → Option (BoxT × Txt)
  | [.w c _ _] => some ({ b with nodes := b.nodes ++ [c] }, s)
  | [.w g _ _, .p 46, .w c t k] => (side c t).map fun o => ({ b with ports := b.ports ++ [⟨g, o, k⟩] }, s)
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r => (gen ks ds g k r).map fun n =>
      ({ b with nodes := b.nodes ++ [g] }, { s with nodes := s.nodes ++ [n] })
  | _ => none

def items (ks ds : List ℕ) (b : BoxT) (s : Txt) : List (List Tok) → Option Txt
  | [] => if b.nodes = [] ∨ b.ports = [] then some { s with boxes := s.boxes ++ [b] } else none
  | l :: ls => (item ks ds b s l).bind fun (b, s) => items ks ds b s ls

/-- `repeat RANGES [when COND] [as NAME] [index NAME] [in NAME]: …` with the boxes `bs` before it. A
number of copies alone, outside of other boxes, is kept as `num`. -/
def box (ks ds : List ℕ) (bs : List BoxT) (r : List Tok) : Option Txt :=
  let (h, t) := r.span (· ≠ .p 58)
  let (up, h) := after ['i', 'n'] h
  let (ix, h) := after ['i', 'n', 'd', 'e', 'x'] h
  let (nm, h) := after ['a', 's'] h
  let (h, w) := cut h
  let up? : Option (Option BoxT) := match up with
    | none => some none
    | some u => (bs.find? (·.id = u)).map some
  up?.bind fun u =>
  let g : Rg := (u.map (·.rg)).getD {}
  let ruled := h.any (· = .p 60)
  let rg : Option Rg := if ruled then if ix.isSome then none else ranges ks g (split 44 0 h)
    else let j := ix.getD (256 * (bs.length + 1))
      (term ks h).bind fun (e, r) => if r.isEmpty && !(g.xs ++ ks).any (Nat.beq j) then
        some ⟨g.xs ++ [j], g.cd.both (.and (.le (.num 0) (.var j)) (.lt (.var j) e))⟩ else none
  (rg.bind fun g => match w with
    | none => some g
    | some w => (whole (g.xs ++ ks) w).map fun c => ⟨g.xs, g.cd.both c⟩).bind fun g =>
  if t.isEmpty || g.xs.any fun x => reserved.any fun w => Nat.beq x (code w) then none else
    items ks ds
      { id := nm.getD (256 * (bs.length + 1)), rg := g, up := up, ruled := ruled,
        num := if ruled || w.isSome || up.isSome then none else (term ks h).map (·.1) }
      {} (split 44 0 (t.drop 1))

/-- `pairs NAME of NAME index NAME: …`: a copy for the copies `j < m` of a box of the text. -/
def pairs (ks ds : List ℕ) (bs : List BoxT) : List Tok → Option Txt
  | .w p _ _ :: o :: .w v _ _ :: i :: .w m _ _ :: .p 58 :: r =>
    if isW ['o', 'f'] o && isW ['i', 'n', 'd', 'e', 'x'] i &&
        !(reserved.any fun w => Nat.beq m (code w)) then
      (bs.find? (·.id = v)).bind fun b => match b.num, b.rg.xs, b.nodes with
        | some n, [j], _ :: _ => if !(j :: ks).any (Nat.beq m) then
            let cd := (b.rg.cd.both (b.rg.cd.put [(j, .var m)])).both (.lt (.var j) (.var m))
            items ks ds { id := p, rg := ⟨[j, m], cd⟩, num := some n, pair := true } {} (split 44 0 r)
          else none
        | _, _, _ => none
    else none
  | _ => none

/-- `left NAME: PORTS`, `right NAME: PORTS`: each copy of a port has a leg for each later copy of its
box, or for each earlier one. -/
def side2 (bs : List BoxT) (right : Bool) : List Tok → Option Txt
  | .w p _ _ :: .p 58 :: r => (bs.find? (·.id = p)).bind fun q =>
    (all (fun l => match l with
      | [.w g _ _, .p 46, .w c t k] => (side c t).map fun o => (⟨g, o, k⟩ : Port)
      | _ => none) (split 44 0 r)).bind fun ps => match q.pair, q.rg.xs, ps with
      | true, [j, m], a :: _ => (bs.find? fun b => b.nodes.contains a.node).bind fun b =>
        if b.rg.xs = [j] then
          let cd := (b.rg.cd.both (b.rg.cd.put [(j, .var m)])).both
            (if right then .lt (.var m) (.var j) else .lt (.var j) (.var m))
          some { boxes := [{ id := 256 * (bs.length + 1), rg := ⟨[j, m], cd⟩, ports := ps,
                             up := some b.id, pair := true, twin := if right then some q.id else none,
                             base := if right then none else some q.id }] }
        else none
      | _, _, _ => none
  | _ => none

/-- `dim d, e = 3` and `count n >= 1, m`: names of `ks`, with values or conditions. -/
def bind1 (ks : List ℕ) : List Tok → Option Txt
  | [.w x _ _] => if ks.any (Nat.beq x) then some {} else none
  | [.w x _ _, .p 61, .w _ 0 n] => if name x then some { vals := [(x, n)] } else none
  | r => (whole ks r).map fun c => { given := [c] }

def binds (ks : List ℕ) : List (List Tok) → Option Txt
  | [] => some {}
  | l :: ls => (bind1 ks l).bind fun a => (binds ks ls).map a.app

/-- One statement; `s` holds those before it. The first word of a line is a keyword, a declared name,
or a node of a chain `a -> b`. -/
def line (ks ds : List ℕ) (s : Txt) : List Tok → Option Txt
  | [] => some {}
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r =>
    (gen ks ds g k r).map fun n => { nodes := [n] }
  | .w c _ _ :: r =>
    if Nat.beq c (code ['w', 'i', 'r', 'e']) then (Read.wires r).map fun ws => { wires := ws }
    else if Nat.beq c (code ['l', 'i', 'n', 'k']) then some { links := [r] }
    else if Nat.beq c (code ['i', 'n', 'p', 'u', 't', 's']) then
      let (a, w) := cut r
      some { ins := (split 44 0 a).map (·, w), io := [false] }
    else if Nat.beq c (code ['o', 'u', 't', 'p', 'u', 't', 's']) then
      let (a, w) := cut r
      some { outs := (split 44 0 a).map (·, w), io := [true] }
    else if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then box ks ds s.boxes r
    else if Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['c', 'o', 'u', 'n', 't']) ||
      Nat.beq c (code ['l', 'e', 't']) then binds ks (split 44 0 r)
    else if Nat.beq c (code ['p', 'a', 'i', 'r', 's']) then pairs ks ds s.boxes r
    else if Nat.beq c (code ['l', 'e', 'f', 't']) then side2 s.boxes false r
    else if Nat.beq c (code ['r', 'i', 'g', 'h', 't']) then side2 s.boxes true r
    else if Nat.beq c (code ['c', 'o', 'p', 'y']) then match r with
      | t :: .w b _ _ :: .p 58 :: r =>
        if isW ['s', 'c', 'a', 'l', 'a', 'r'] t then match expr (2 * r.length + 2) 0 none r with
          | some (e, []) => some { cops := [(b, e)] }
          | _ => none
        else none
      | _ => none
    else if Nat.beq c (code ['s', 'c', 'a', 'l', 'a', 'r']) then
      match expr (2 * r.length + 2) 0 none r with
      | some (e, []) => some { scal := [e] }
      | _ => none
    else none
  | _ => none

/-- The statements together. -/
def block (ks ds : List ℕ) (s : Txt) : List (List Tok) → Option Txt
  | [] => some s
  | l :: ls => (line ks ds s l).bind fun a => block ks ds (s.app a) ls

/-! ## Names to places -/

/-- One end `P` or `P[t, …]`: a new name on its own as an index is bound, and the end is then in the
range `g` of its port. An end without brackets has the indices of its box. -/
def endAt (ks : List ℕ) (g : Rg) (xs : List ℕ) (ts : Option (List (List Tok))) :
    Option (List ℕ × Cd × List Ex) :=
  let known := xs ++ ks
  let new := match ts with
    | none => g.xs.filter fun x => !known.any (Nat.beq x)
    | some ts => fresh known (ts.filterMap fun t => match t with
      | [t] => some t
      | _ => none)
  let xs := xs ++ new
  let ts : List (List Tok) := ts.getD (g.xs.map fun x => [.w x x 0])
  if ts.length = g.xs.length then
    (all (fun t => (term (xs ++ ks) t).bind fun (e, r) => if r.isEmpty then some e else none) ts).map
      fun es => (xs, if new.isEmpty then .tt else g.cd.put (g.xs.zip es), es)
  else none

/-- The end `g.out0[..]` with the place of its port. -/
def portOf (r : List Tok) : Option (Port × Option (List (List Tok))) := match r with
  | .w g _ _ :: .p 46 :: .w c s k :: r => (side c s).bind fun o => match r with
    | [] => some (⟨g, o, k⟩, none)
    | .p 91 :: r => if r.getLast? = some (.p 93) then
        some (⟨g, o, k⟩, some (if r.length = 1 then [] else split 44 0 r.dropLast)) else none
    | _ => none
  | _ => none

/-- The ends in order. -/
def endsAt (ks : List ℕ) (legs : List (Port × Rg)) : List ℕ → Cd → List (List Tok) → Option Fam
  | xs, c, [] => some ⟨xs, c, []⟩
  | xs, c, l :: ls => (portOf l).bind fun (p, ts) => (legs.lookup p).bind fun g =>
    (endAt ks g xs ts).bind fun (xs, c', es) =>
      (endsAt ks legs xs (c.both c') ls).map fun f => { f with ends := (p, es) :: f.ends }

/-- A family with its condition after `when`. -/
def famOf (ks : List ℕ) (legs : List (Port × Rg)) (es : List (List Tok)) (w : Option (List Tok)) :
    Option Fam :=
  (endsAt ks legs [] .tt es).bind fun f => match w with
    | none => some f
    | some w => (whole (f.xs ++ ks) w).map fun c => { f with cd := f.cd.both c }

/-- `r` before and after its first `->`. -/
def arrow : List Tok → Option (List Tok × List Tok)
  | [] => none
  | t :: r => if t = .p 45 ∧ r.head? = some (.p 62) then some ([], r.drop 1)
      else (arrow r).map fun (a, b) => (t :: a, b)

/-- `P[..] -> Q[..] when COND`; the names are bound by the first end, else by the second. -/
def linkOf (ks : List ℕ) (legs : List (Port × Rg)) (r : List Tok) : Option Fam :=
  let (a, w) := cut r
  (arrow a).bind fun (a, b) => (famOf ks legs [a, b] w).orElse fun _ =>
    (famOf ks legs [b, a] w).map fun f => { f with ends := f.ends.reverse }

/-- The box `b` lies in the box `a`, `none` for no box. -/
def under (bs : List BoxT) (a : Option BoxT) : ℕ → BoxT → Bool
  | 0, _ => false
  | f + 1, b => match a, b.up with
    | none, _ => true
    | some _, none => false
    | some a, some u => Nat.beq a.id u || ((bs.find? (·.id = u)).any (under bs (some a) f))

/-- A leg on a wire into a box from outside gets one copy for each copy of the inner end. -/
def grow (bs : List BoxT) (own : Port → Option BoxT) (ws : List (Port × Port)) (p : Port) : Rg :=
  let far := ws.flatMap fun w => (if w.1 = p then [w.2] else []) ++ if w.2 = p then [w.1] else []
  match far.head?.bind own with
  | some b => if own p ≠ some b ∧ under bs (own p) (bs.length + 1) b = true then b.rg
      else ((own p).map (·.rg)).getD {}
  | none => ((own p).map (·.rg)).getD {}

/-- Names replaced by places. Each name is declared once, a node lies in one box or in none, and a
port repeated on its own in a box around or beside no other. There is one scalar at most, one for
each box, and with one no name is `pi` or `I`. Free legs are on the boundary when no line gives that
side of it. In a text without ranges and links the copies of a box follow each other on the boundary:
two legs of one box there, and legs of pairs, are not read. -/
def fin (ks ds : List ℕ) (s : Txt) : Option GSrc :=
  let ns := s.nodes.map (·.id)
  let bs := s.boxes
  let inBox (n : ℕ) : List BoxT := bs.filter fun b => b.nodes.any (Nat.beq n)
  let home (n : ℕ) : Option BoxT := (inBox n).head?
  let near (n : ℕ) : Rg := ((home n).map fun b => b.rg).getD {}
  let own (p : Port) : Option BoxT := match bs.find? fun b => b.ports.contains p with
    | some b => some b
    | none => home p.node
  let ports := s.nodes.flatMap fun n =>
    (List.range n.a).map (⟨n.id, false, ·⟩) ++ (List.range n.b).map (⟨n.id, true, ·⟩)
  let legs : List (Port × Rg) := ports.map fun p => (p, grow bs own s.wires p)
  let twin (p : Port) : Option ℕ := (bs.find? fun b => b.ports.contains p).bind (·.twin)
  let together (p q : Port) : Bool := match own p, own q with
    | some a, some b => under bs (some a) (bs.length + 1) b || under bs (some b) (bs.length + 1) a ||
        Nat.beq (a.base.getD a.id) (b.base.getD b.id) || (a.ruled && b.ruled)
    | _, _ => true
  let facing (p q : Port) : Bool := (twin q).isSome && decide ((home p.node).map (·.id) = twin q)
  let plain := s.links.isEmpty && bs.all (!·.ruled) &&
    (s.ins ++ s.outs).all fun i => i.2.isNone && !i.1.any (· = .p 91)
  if (s.scal.isEmpty && s.cops.isEmpty || Nat.ble s.scal.length 1 && (s.cops.map (·.1)).Nodup &&
        (s.cops.all fun c => bs.any fun b => Nat.beq b.id c.1 && b.num.isSome) &&
        !(ks.any fun c => Nat.beq c (code ['p', 'i']) || Nat.beq c (code ['I']))) = true ∧
      ns.Nodup ∧ (bs.map (·.id)).Nodup ∧ (ns.all name && ns.all fun n => Nat.ble (inBox n).length 1) = true ∧
      (bs.all fun b => b.nodes.all (ns.contains ·) && b.ports.all fun p => ports.contains p &&
        decide ((home p.node).map (·.id) = b.up) && Nat.beq (bs.countP fun c => c.ports.contains p) 1) = true ∧
      (s.nodes.all fun n => n.ph.all fun e =>
        (vars e.2).all fun c => ((near n.id).xs ++ ks).any (Nat.beq c) || match e.1 with | .w l _ _ => Nat.beq l c | _ => false) = true ∧
      (s.nodes.all fun n => n.ph.all fun e => match e.1 with
        | .w l s _ => Nat.beq s 0 || !ks.any (Nat.beq l)
        | _ => false) = true then
    let whole (p : Port) : Option Fam := (legs.lookup p).map fun g => ⟨g.xs, g.cd, [(p, g.xs.map .var)]⟩
    (all (fun w : Port × Port => (legs.lookup w.1).bind fun g => (legs.lookup w.2).bind fun h =>
      if g = h ∧ together w.1 w.2 = true then
        some (⟨g.xs, g.cd, [(w.1, g.xs.map .var), (w.2, g.xs.map .var)]⟩ : Fam)
      else if facing w.1 w.2 then
        some ⟨g.xs, g.cd, [(w.1, g.xs.map .var), (w.2, g.xs.reverse.map .var)]⟩
      else if facing w.2 w.1 then
        some ⟨h.xs, h.cd, [(w.1, h.xs.reverse.map .var), (w.2, h.xs.map .var)]⟩
      else none)
        s.wires).bind fun W =>
    (all (linkOf ks legs) s.links).bind fun K =>
    (all (fun i => famOf ks legs [i.1] i.2) s.outs).bind fun O =>
    (all (fun i => famOf ks legs [i.1] i.2) s.ins).bind fun I =>
    let met := (W ++ K ++ O ++ I).flatMap fun f => f.ends.map (·.1)
    let free (o : Bool) := (all whole (ports.filter fun p => p.out = o ∧ p ∉ met)).getD []
    let I := if false ∈ s.io then I else free false
    let O := if true ∈ s.io then O else free true
    let apart (l : List Fam) : Bool :=
      let ps := l.flatMap fun f => f.ends.map (·.1)
      ((ps.filterMap fun p => legs.lookup p).filter (!·.xs.isEmpty)).Nodup &&
        bs.all fun b => !b.pair || ps.all fun p => !b.ports.contains p && !b.nodes.contains p.node
    if (O.all fun f => f.ends.all (·.1.out)) && (I.all fun f => f.ends.all (!·.1.out)) &&
        (!plain || apart I && apart O) then
      some {
        nodes := s.nodes
        home := ns.map near
        legs := legs
        links := W ++ K
        slots := I ++ O
        given := s.given
        vals := s.vals
        dims := ds
        scal := s.scal
        cops := bs.filterMap fun b => (s.cops.lookup b.id).bind fun e => b.num.map (⟨e, ·, b.pair⟩) }
    else none
  else none

/-- The names that lines give a value. -/
def valued (ls : List (List Tok)) : List ℕ := ls.flatMap fun l => match l with
  | .w c _ _ :: r => if [code ['d', 'i', 'm'], code ['c', 'o', 'u', 'n', 't'], code ['l', 'e', 't']].any (Nat.beq c) then
      (split 44 0 r).filterMap fun b => match b with
        | [.w x _ _, .p 61, .w _ 0 _] => some x
        | _ => none
      else []
  | _ => []

/-- The names on `dim` lines. -/
def dimsOf (ls : List (List Tok)) : List ℕ := ls.flatMap fun l => match l with
  | .w c _ _ :: r => if Nat.beq c (code ['d', 'i', 'm']) then (split 44 0 r).filterMap fun b => match b with
        | .w x _ _ :: _ => some x
        | _ => none
      else []
  | _ => []

/-- A text read, the names `ns` with a value from outside. -/
def readG (ns : List ℕ) (t : List Char) : Option GSrc :=
  let ls := lines (lex t 0 0 0)
  let ks := valued ls ++ ns
  let ds := dimsOf ls
  if (gaps t 0).isSome && decide ks.Nodup && ks.all name then (block ks ds {} ls).bind (fin ks ds)
  else none

/-! ## Meaning -/

/-- `P` at some list of `k` numbers. -/
def some_ : ℕ → (List ℕ → Prop) → Prop
  | 0, P => P []
  | k + 1, P => ∃ v, some_ k fun l => P (v :: l)

/-- `P` at every list of `k` whole numbers. -/
def every : ℕ → (List ℤ → Prop) → Prop
  | 0, P => P []
  | k + 1, P => ∀ v, every k fun l => P (v :: l)

/-- `ρ` with the values `vs` for the names `xs`. -/
def up (ρ : ℕ → ℤ) : List ℕ → List ℤ → ℕ → ℤ
  | x :: xs, v :: vs, c => if c = x then v else up ρ xs vs c
  | _, _, c => ρ c

/-- `up` at numbers. -/
def at_ (ρ : ℕ → ℤ) (xs vs : List ℕ) : ℕ → ℤ := up ρ xs (vs.map fun v : ℕ => (v : ℤ))

/-- The phase at level `k`, in turns; 0 where none is given. -/
noncomputable def phase (ρ : ℕ → ℤ) : List (Tok × Ex) → ℕ → ℝ
  | [], _ => 0
  | (.w c s n, e) :: es, k => if s = 0 then if k = n then real ρ e else phase ρ es k
      else real (fun x => if x = c then (k : ℤ) else ρ x) e
  | _ :: es, k => phase ρ es k

/-- The kind of a copy of the node `n`, names read as `ρ`. -/
noncomputable def kindOf (ρ : ℕ → ℤ) (n : GN) : NK :=
  let d := (int ρ n.dim).toNat
  match n.kind with
  | .Z => .Z d fun k => ex (phase ρ n.ph k)
  | .X => .X d fun k => ex (phase ρ n.ph k)
  | .W => .C (GFam.gW d)
  | .F => .C fun a b _ => fou d a b
  | .T => .C fun a b _ => tT a b
  | .Ti => .C fun a b _ => tTi a b
  | _ => .L [] fun _ => 0

/-- Kinds with the same entries. -/
def Like : NK → NK → Prop
  | .Z d c, .Z e b => d = e ∧ ∀ k < d, c k = b k
  | .X d c, .X e b => d = e ∧ ∀ k < d, c k = b k
  | .C f, .C g => f = g
  | _, _ => False

variable (G : GSrc) (ρ : ℕ → ℤ)

/-- The copy of a port at given indices. -/
def GSrc.lab (ρ : ℕ → ℤ) (e : Port × List Ex) : Lab :=
  (G.legs.findIdx (·.1 = e.1), e.2.map fun t => (int ρ t).toNat, [])

/-- `p` is a copy of a leg from the `i`-th on, of dimension `d`, on the node copy `n` and the side
`o`. -/
def GSrc.leg : ℕ → List (Port × Rg) → Lab → ℕ → Lab → Bool → Prop
  | _, [], _, _, _, _ => False
  | i, (q, g) :: t, p, d, n, o =>
    (some_ g.xs.length fun vs => p = (i, vs, []) ∧ g.cd.holds (at_ ρ g.xs vs) ∧
      (let j := G.nodes.findIdx (·.id = q.node)
       d = ((G.nodes[j]?).map fun n => (int ρ n.dim).toNat).getD 0 ∧
       n = (j, vs.take ((G.home[j]?).getD {}).xs.length, []) ∧ o = q.out)) ∨ leg (i + 1) t p d n o

/-- `n` is a copy of a node from the `i`-th on, of the kind `k`. -/
def nodeAt (ρ : ℕ → ℤ) : ℕ → List (GN × Rg) → Lab → NK → Prop
  | _, [], _, _ => False
  | i, (m, g) :: t, n, k =>
    (some_ g.xs.length fun vs => n = (i, vs, []) ∧ g.cd.holds (at_ ρ g.xs vs) ∧
      k = kindOf (at_ ρ g.xs vs) m) ∨ nodeAt ρ (i + 1) t n k

/-- `k` is a pair of port copies that a family joins. -/
def GSrc.link : List Fam → Lab × Lab → Prop
  | [], _ => False
  | f :: t, k => (some_ f.xs.length fun vs => f.cd.holds (at_ ρ f.xs vs) ∧ match f.ends with
      | [a, b] => k = (G.lab (at_ ρ f.xs vs) a, G.lab (at_ ρ f.xs vs) b)
      | _ => False) ∨ link t k

/-- `b` is a boundary place from the `i`-th item on, with the port copy `p`. -/
def GSrc.slot : ℕ → List Fam → Lab → Lab → Prop
  | _, [], _, _ => False
  | i, f :: t, b, p => (some_ f.xs.length fun vs => b = (i, vs, []) ∧ f.cd.holds (at_ ρ f.xs vs) ∧
      match f.ends with
      | [a] => p = G.lab (at_ ρ f.xs vs) a
      | _ => False) ∨ slot (i + 1) t b p

/-- The port copy `p` is met by the family `z.1`, from the `i`-th on, at the indices `z.2.1`, as its
end `z.2.2`. -/
def GSrc.met : ℕ → List Fam → ℕ × List ℕ × ℕ → Lab → Prop
  | _, [], _, _ => False
  | i, f :: t, z, p => (some_ f.xs.length fun vs => f.cd.holds (at_ ρ f.xs vs) ∧
      ends i vs (at_ ρ f.xs vs) 0 f.ends z p) ∨ met (i + 1) t z p
where
  ends (i : ℕ) (vs : List ℕ) (ρ : ℕ → ℤ) : ℕ → List (Port × List Ex) → ℕ × List ℕ × ℕ → Lab → Prop
    | _, [], _, _ => False
    | j, e :: es, z, p => (z = (i, vs, j) ∧ p = G.lab ρ e) ∨ ends i vs ρ (j + 1) es z p

/-- The indices are at least 0 wherever the condition holds. -/
def Rg.sound (ρ : ℕ → ℤ) (g : Rg) : Prop :=
  every g.xs.length fun vs => g.cd.holds (up ρ g.xs vs) → ∀ v ∈ vs, 0 ≤ v

/-- The names and the indices of the ends are at least 0 wherever the condition holds. -/
def Fam.sound (ρ : ℕ → ℤ) (f : Fam) : Prop :=
  every f.xs.length fun vs => f.cd.holds (up ρ f.xs vs) →
    (∀ v ∈ vs, 0 ≤ v) ∧ ∀ e ∈ f.ends, ∀ t ∈ e.2, 0 ≤ int (up ρ f.xs vs) t

/-- The level that an entry of a phase names by its number, 0 for a name. -/
def level : Tok → ℕ
  | .w _ 0 k => k
  | _ => 0

/-- `A` is the diagram of the text at the values `ρ`: the names have the values and meet the
conditions that the text gives, dimensions are positive and above the levels written, no index is
negative, `A` has the port copies, links, boundary places and nodes of the text, and every port copy is met once. -/
structure GSrc.Means (A : GFam) : Prop where
  given : ∀ c ∈ G.given, c.holds ρ
  vals : ∀ v ∈ G.vals, ρ v.1 = v.2
  dims : ∀ c ∈ G.dims, 1 ≤ ρ c
  levels : ∀ n ∈ G.nodes, ∀ e ∈ n.ph, level e.1 = 0 ∨ (level e.1 : ℤ) < int ρ n.dim
  legs : ∀ g ∈ G.legs, g.2.sound ρ
  fams : ∀ f ∈ G.links ++ G.slots, f.sound ρ
  port : ∀ p d n o, G.leg ρ 0 G.legs p d n o ↔ A.S p ∧ A.dim p = d ∧ A.own p = n ∧ A.out p = o
  link : ∀ k, G.link ρ G.links k ↔ A.K k
  slot : ∀ b p, G.slot ρ 0 G.slots b p ↔ A.B b ∧ A.slot b = p
  node : ∀ n k, nodeAt ρ 0 (G.nodes.zip G.home) n k → A.N n ∧ Like k (A.kind n)
  node_onto : ∀ n, A.N n → ∃ k, nodeAt ρ 0 (G.nodes.zip G.home) n k
  met : ∀ p, A.S p → ∃ z, G.met ρ 0 (G.links ++ G.slots) z p
  once : ∀ p y z, G.met ρ 0 (G.links ++ G.slots) y p → G.met ρ 0 (G.links ++ G.slots) z p → y = z

/-- The values of names by their codes. -/
def env (cs : List (ℕ × ℕ)) (c : ℕ) : ℤ := ((cs.lookup c).getD 0 : ℕ)

/-- The number of copies, or of pairs of copies. -/
def Cop.copies (ρ : ℕ → ℤ) (c : Cop) : ℕ :=
  if c.pair then (int ρ c.num).toNat.choose 2 else (int ρ c.num).toNat

/-- `u` is the product of the scalars of the copies when the names have the values `ps`, with no
divisor 0. -/
def Copied (ps : List (ℕ × ℕ)) : List Cop → ℂ → Prop
  | [], u => u = 1
  | c :: r, u => ∃ e v, c.e.close ps 0 = some e ∧ Copied ps r v ∧
      u = e.val (fun _ => 0) ^ c.copies (env ps) * v

/-- `s` is the value of the line `scalar` when the names have the values `ps`, with no divisor 0; it
is 1 without one. -/
def GSrc.Line (G : GSrc) (ps : List (ℕ × ℕ)) (s : ℂ) : Prop :=
  ∃ es, all (fun e => e.close ps 0) G.scal = some es ∧ s = (es.map (·.val fun _ => 0)).prod

/-- `s` is the scalar of the text: that of its line `scalar` times those of all copies. -/
def GSrc.Scaled (G : GSrc) (ps : List (ℕ × ℕ)) (s : ℂ) : Prop :=
  ∃ a u, G.Line ps a ∧ Copied ps G.cops u ∧ s = a * u

/-- The word `c` is in the text `t`. -/
def uses (t : String) (c : ℕ) : Bool := (lex t.toList 0 0 0).any fun a => match a with
  | .w b _ _ => Nat.beq b c
  | _ => false

/-- At the values `vs` of the names left open, each in one of the texts, both texts are read, their
diagrams have the same boundary places, on the same sides, with the same dimensions, and `P` holds of
the scalar and the tensor of `L` and those of `R`. -/
def Meant (vs : List (String × ℕ)) (L R : String) (P : ℂ → GFam → ℂ → GFam → Prop) : Prop :=
  ∃ cs, codes vs = some cs ∧ (∀ c ∈ cs, (uses L c.1 || uses R c.1) = true) ∧
    ∃ a b : GSrc, readG (cs.map (·.1)) L.toList = some a ∧ readG (cs.map (·.1)) R.toList = some b ∧
      ∃ A C : GFam, a.Means (env (cs ++ a.vals)) A ∧ b.Means (env (cs ++ b.vals)) C ∧
        (∀ x, A.B x ↔ C.B x) ∧ (∀ x, A.B x → A.dim (A.slot x) = C.dim (C.slot x)) ∧
        (∀ x, A.B x → A.out (A.slot x) = C.out (C.slot x)) ∧
        ∃ s t : ℂ, a.Scaled (cs ++ a.vals) s ∧ b.Scaled (cs ++ b.vals) t ∧ P s A t C

/-- Both texts are read, and with their scalars they mean the same tensor. -/
def SameG (vs : List (String × ℕ)) (L R : String) : Prop :=
  Meant vs L R fun s A t C => ∀ σ, s * A.ev σ = t * C.ev σ

/-- Both texts are read, and with their scalars their tensors differ in an entry. -/
def DifferG (vs : List (String × ℕ)) (L R : String) : Prop :=
  Meant vs L R fun s A t C => ∃ σ, s * A.ev σ ≠ t * C.ev σ

/-! ## The meaning is one tensor -/

theorem Like.val {k l : NK} (h : Like k l) (O I : Set Lab) (ν : Lab → ℕ) :
    k.val O I ν = l.val O I ν := by
  cases k <;> cases l <;> simp only [Like] at h
  · obtain ⟨rfl, h⟩ := h
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Finset.mem_range.1 hj)]
  · obtain ⟨rfl, h⟩ := h
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Finset.mem_range.1 hj)]
  · rw [h]

/-- The codes of a list of names, one name at a time. -/
theorem codes_cons {s : String} {n c : ℕ} {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)}
    (h : isName s = true) (e : code s.toList = c) (k : codes vs = some cs) :
    codes ((s, n) :: vs) = some ((c, n) :: cs) := by
  unfold codes at k ⊢
  split at k
  · next q => rw [ite_eq_left (by simp [h, List.all_cons, q]), List.map_cons, e]; simpa using k
  · cases k

/-- Phases that differ by the whole turns `z`. -/
theorem ex_turn {a b : ℝ} (z : ℤ) (h : a = b + z) : ex a = ex b := by rw [h, ex_int]

end ArchytasZX.ReadG
