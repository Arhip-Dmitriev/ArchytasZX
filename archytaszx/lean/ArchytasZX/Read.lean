/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainOpen
import ArchytasZX.FamDiagram
import ArchytasZX.StdWire
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Reading a diagram from its text

`read` turns the text of a diagram block into a `Src`: nodes, wires and boxes whose ids are their
places in the text, dimensions written as themselves, phases, weights and scalars. `Same L R`
states that the texts `L` and `R` are read and mean the same tensor, `Differ L R` that they are
read and mean different ones; `SameAt` and `DifferAt` give values to the names the texts leave open.
A `repeat` box means
`Diagram.expandK`, a `chain` box `Diagram.expandOpen`, a text with discards its doubled diagram; boxes
and discards together are not read. A text has no comments.

The meaning rests on the definitions of `Net`, `Diagram`, `Expand`, `Order`, `OrderK` and `ChainOpen`:
the tensor of a diagram, the copies of a box, the order of their legs, and the chain.
A text outside this syntax is not read.
-/

namespace ArchytasZX.Read

/-! ## Words -/

/-- A word: its code (the characters as digits in base 256), the code of the part up to its last
letter, and the number written by the digits after it. A mark: one other character. -/
inductive Tok
  | w (code stem num : ℕ)
  | p (c : ℕ)
  deriving DecidableEq, Repr

def digit? (a : ℕ) : Bool := Nat.ble 48 a && Nat.ble a 57

def letter? (a : ℕ) : Bool :=
  Nat.ble 65 a && Nat.ble a 90 || Nat.ble 97 a && Nat.ble a 122 || Nat.beq a 95

/-- The word read so far, if any, before `r`. -/
def endw (c s n : ℕ) (r : List Tok) : List Tok := if Nat.beq c 0 then r else .w c s n :: r

/-- The words and marks of a text, blanks dropped, `;` a new line; `c s n` is the word read so
far. -/
def lex : List Char → ℕ → ℕ → ℕ → List Tok
  | [], c, s, n => endw c s n []
  | a :: t, c, s, n =>
    if digit? a.toNat then lex t (c * 256 + a.toNat) s (n * 10 + (a.toNat - 48))
    else if letter? a.toNat then lex t (c * 256 + a.toNat) (c * 256 + a.toNat) 0
    else endw c s n (if Nat.beq a.toNat 32 then lex t 0 0 0
      else .p (if Nat.beq a.toNat 59 then 10 else a.toNat) :: lex t 0 0 0)

/-- The code of a word. -/
def code (s : List Char) : ℕ := s.foldl (fun c a => c * 256 + a.toNat) 0

/-- The words that are no names: keywords, constants and functions. -/
def taken : List ℕ :=
  [code ['d', 'i', 'm'], code ['c', 'o', 'u', 'n', 't'], code ['l', 'e', 't'], code ['w', 'i', 'r', 'e'],
    code ['i', 'n', 'p', 'u', 't', 's'], code ['o', 'u', 't', 'p', 'u', 't', 's'],
    code ['s', 'c', 'a', 'l', 'a', 'r'], code ['b', 'o', 'x'], code ['r', 'e', 'p', 'e', 'a', 't'],
    code ['l', 'i', 't', 'e', 'r', 'a', 'l'], code ['a', 'p', 'p', 'l', 'y'], code ['E'], code ['I'],
    code ['p', 'i'], code ['e', 'x', 'p'], code ['s', 'q', 'r', 't'], code ['s', 'i', 'n'], code ['c', 'o', 's'],
    code ['c', 'h', 'a', 'i', 'n'], code ['c', 'o', 'p', 'y'], code ['a', 's'],
    code ['i', 'n', 'd', 'e', 'x']]

/-- The word with code `c` can be a name: its first character is a letter, and it is not taken. -/
def name (c : ℕ) : Bool :=
  letter? (c / 2 ^ (8 * (Nat.log2 c / 8))) && !taken.any (Nat.beq c)

/-- The lines of a text. -/
def lines : List Tok → List (List Tok)
  | [] => [[]]
  | .p 10 :: t => [] :: lines t
  | a :: t => match lines t with
    | [] => [[a]]
    | l :: ls => (a :: l) :: ls

/-! ## Expressions -/

/-- Scalars and phases. -/
inductive Ex
  | num (n : ℕ) | var (c : ℕ) | neg (a : Ex) | call (f : ℕ) (a : Ex)
  | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex) | div (a b : Ex) | pow (a b : Ex)
  deriving DecidableEq, Repr

/-- The operator of a mark, with its strength. -/
def op? (c : ℕ) : Option (ℕ × (Ex → Ex → Ex)) :=
  if c = 43 then some (1, .add) else if c = 45 then some (1, .sub)
  else if c = 42 then some (2, .mul) else if c = 47 then some (2, .div)
  else if c = 94 then some (4, .pow) else none

/-- Reads an expression whose operators are stronger than `m`; `a` is the part before the next
operator. `f` bounds the steps. -/
def expr : ℕ → ℕ → Option Ex → List Tok → Option (Ex × List Tok)
  | 0, _, _, _ => none
  | f + 1, m, none, .p 45 :: r => (expr f 2 none r).bind fun (a, r) => expr f m (some (.neg a)) r
  | f + 1, m, none, .p 40 :: r => (expr f 0 none r).bind fun
    | (a, .p 41 :: r) => expr f m (some a) r
    | _ => none
  | f + 1, m, none, .w c _ _ :: .p 40 :: r => (expr f 0 none r).bind fun
    | (a, .p 41 :: r) => expr f m (some (.call c a)) r
    | _ => none
  | f + 1, m, none, .w c s n :: r => expr f m (some (if s = 0 then .num n else .var c)) r
  | _ + 1, _, none, _ => none
  | f + 1, m, some a, .p c :: r => match op? c with
    | some (k, o) => if m < k then (expr f (if k = 4 then 3 else k) none r).bind fun (b, r) =>
        expr f m (some (o a b)) r else some (a, .p c :: r)
    | none => some (a, .p c :: r)
  | _ + 1, _, some a, r => some (a, r)

/-- The value of a whole number, a name read in `ps`; no power of zero. -/
def Ex.nat (ps : List (ℕ × ℕ)) : Ex → Option ℕ
  | num n => some n
  | var c => ps.lookup c
  | add a b => (a.nat ps).bind fun x => (b.nat ps).map (x + ·)
  | sub a b => (a.nat ps).bind fun x => (b.nat ps).bind fun y => if y ≤ x then some (x - y) else none
  | mul a b => (a.nat ps).bind fun x => (b.nat ps).map (x * ·)
  | pow a b => (a.nat ps).bind fun x => (b.nat ps).bind fun y => if x = 0 then none else some (x ^ y)
  | _ => none

/-- The value, a name `c` read as `ρ c`. -/
noncomputable def Ex.val (ρ : ℕ → ℂ) : Ex → ℂ
  | num n => n
  | var c => if c = code ['p', 'i'] then Real.pi else if c = code ['I'] then Complex.I else ρ c
  | neg a => -a.val ρ
  | call f a => if f = code ['s', 'q', 'r', 't'] then a.val ρ ^ (1 / 2 : ℂ)
      else if f = code ['e', 'x', 'p'] then Complex.exp (a.val ρ) else 0
  | add a b => a.val ρ + b.val ρ
  | sub a b => a.val ρ - b.val ρ
  | mul a b => a.val ρ * b.val ρ
  | div a b => a.val ρ / b.val ρ
  | pow a b => a.val ρ ^ b.val ρ

/-- Names of `ps` replaced by their values; no other name than `pi`, `I` and `lv`, and no other
function than `sqrt` and `exp`, is read. -/
def Ex.put (ps : List (ℕ × ℕ)) (lv : ℕ) : Ex → Option Ex
  | num n => some (num n)
  | var c => if c = lv ∨ c = code ['p', 'i'] ∨ c = code ['I'] then some (var c)
      else (ps.lookup c).map num
  | neg a => (a.put ps lv).map neg
  | call f a => if f = code ['s', 'q', 'r', 't'] ∨ f = code ['e', 'x', 'p'] then
      (a.put ps lv).map (call f) else none
  | add a b => (a.put ps lv).bind fun a => (b.put ps lv).map (add a)
  | sub a b => (a.put ps lv).bind fun a => (b.put ps lv).map (sub a)
  | mul a b => (a.put ps lv).bind fun a => (b.put ps lv).map (mul a)
  | div a b => (a.put ps lv).bind fun a => (b.put ps lv).map (div a)
  | pow a b => (a.put ps lv).bind fun a => (b.put ps lv).map (pow a)

/-- Surely not zero, names in place. -/
def Ex.nz : Ex → Bool
  | var c => Nat.beq c (code ['p', 'i']) || Nat.beq c (code ['I'])
  | neg a => a.nz
  | call f a => Nat.beq f (code ['e', 'x', 'p']) || a.nz
  | mul a b => a.nz && b.nz
  | div a b => a.nz && b.nz
  | pow a _ => a.nz
  | e => match e.nat [] with | some n => Nat.blt 0 n | none => false

/-- Every divisor, and every base under an exponent that is not a whole number, is surely not zero. -/
def Ex.safe : Ex → Bool
  | num _ => true
  | var _ => true
  | neg a => a.safe
  | call _ a => a.safe
  | add a b => a.safe && b.safe
  | sub a b => a.safe && b.safe
  | mul a b => a.safe && b.safe
  | div a b => a.safe && b.safe && b.nz
  | pow a b => a.safe && b.safe && (a.nz || (b.nat []).isSome)

/-- Surely real, for a whole number in place of the level. -/
def Ex.real : Ex → Bool
  | num _ => true
  | var c => !Nat.beq c (code ['I'])
  | neg a => a.real
  | call f a => if Nat.beq f (code ['e', 'x', 'p']) then a.real else (a.nat []).isSome
  | add a b => a.real && b.real
  | sub a b => a.real && b.real
  | mul a b => a.real && b.real
  | div a b => a.real && b.real
  | pow a b => a.real && (b.nat []).isSome || (a.nat []).isSome && b.real

/-- Surely zero at level 0 by the level alone, no number looked at but in an exponent. -/
def Ex.lead (lv : ℕ) : Ex → Bool
  | var c => Nat.beq c lv
  | neg a => a.lead lv
  | add a b => a.lead lv && b.lead lv
  | sub a b => a.lead lv && b.lead lv
  | mul a b => a.lead lv || b.lead lv
  | div a _ => a.lead lv
  | pow a b => a.lead lv && b.nz
  | _ => false

/-- Surely zero at level 0, the level being the name `lv`. -/
def Ex.zero (lv : ℕ) : Ex → Bool
  | num n => Nat.beq n 0
  | var c => Nat.beq c lv
  | neg a => a.zero lv
  | add a b => a.zero lv && b.zero lv
  | sub a b => a.zero lv && b.zero lv
  | mul a b => a.lead lv || b.lead lv || a.zero lv || b.zero lv
  | div a _ => a.zero lv
  | pow a b => a.zero lv && b.nz
  | call _ _ => false

/-- `Ex.put`, for a safe value. -/
def Ex.close (ps : List (ℕ × ℕ)) (lv : ℕ) (e : Ex) : Option Ex := (e.put ps lv).filter Ex.safe

/-! ## Statements -/

/-- What a text says. `phases` holds entries by node name, each a level or a name with its value, and
`dims` the dimension of each node that has some;
`io` which of `outputs` and `inputs` are given; `links` and `each` the chain links and copy scalars
by box, `loops` the boxes whose chain closes to a ring. Until `Src.fin` the ids are names. -/
structure Src where
  nodes : List DNode := []
  phases : List (ℕ × List (Tok × Ex)) := []
  wires : List (Port × Port) := []
  outs : List Port := []
  ins : List Port := []
  scalar : List Ex := []
  io : List Bool := []
  boxes : List DBox := []
  links : List (ℕ × Port × Port) := []
  each : List (ℕ × Ex) := []
  dims : List (ℕ × ℕ) := []
  loops : List ℕ := []
  deriving DecidableEq, Repr

def Src.app (a b : Src) : Src :=
  ⟨a.nodes ++ b.nodes, a.phases ++ b.phases, a.wires ++ b.wires, a.outs ++ b.outs, a.ins ++ b.ins,
    a.scalar ++ b.scalar, a.io ++ b.io, a.boxes ++ b.boxes, a.links ++ b.links, a.each ++ b.each,
    a.dims ++ b.dims, a.loops ++ b.loops⟩

/-- `f` at every entry, if it is defined at all of them. -/
def all {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: t => (f a).bind fun b => (all f t).map (b :: ·)

/-- The side of a leg, `out` or `in`, from its word `c`, which has a number after the stem `s`. -/
def side (c s : ℕ) : Option Bool :=
  if Nat.beq c s then none
  else if Nat.beq s (code ['o', 'u', 't']) then some true
  else if Nat.beq s (code ['i', 'n']) then some false else none

/-- `g.out0, h.in1, …` -/
def ports : List Tok → Option (List Port)
  | [.w g _ _, .p 46, .w c s k] => (side c s).map fun o => [⟨g, o, k⟩]
  | .w g _ _ :: .p 46 :: .w c s k :: .p 44 :: r => (side c s).bind fun o =>
    (ports r).map (⟨g, o, k⟩ :: ·)
  | _ => none

/-- `g.out0 -- h.in1, …` -/
def wires : List Tok → Option (List (Port × Port))
  | [.w g _ _, .p 46, .w c s k, .p 45, .p 45, .w h _ _, .p 46, .w e t l] =>
    (side c s).bind fun o => (side e t).map fun q => [(⟨g, o, k⟩, ⟨h, q, l⟩)]
  | .w g _ _ :: .p 46 :: .w c s k :: .p 45 :: .p 45 :: .w h _ _ :: .p 46 :: .w e t l :: .p 44 :: r =>
    (side c s).bind fun o => (side e t).bind fun q => (wires r).map ((⟨g, o, k⟩, ⟨h, q, l⟩) :: ·)
  | _ => none

/-- No difference. -/
def Ex.sums : Ex → Bool
  | add a b | mul a b | pow a b => a.sums && b.sums
  | sub _ _ => false
  | _ => true

/-- No difference, and no sum but in an exponent. -/
def Ex.flat : Ex → Bool
  | add _ _ => false
  | sub _ _ => false
  | mul a b => a.flat && b.flat
  | pow a b => a.flat && b.sums
  | _ => true

/-- A count: sums, differences with a number written out, products with at most one part that has
names, powers of a number written out. -/
def Ex.count : Ex → Bool
  | num _ => true
  | var _ => true
  | add a b => a.count && b.count
  | sub a (num _) => a.count
  | mul a b => a.count && b.count && ((a.nat []).isSome || (b.nat []).isSome)
  | pow (num _) b => b.count
  | _ => false

def isLit : Tok → Bool
  | .w c _ _ => Nat.beq c (code ['l', 'i', 't', 'e', 'r', 'a', 'l'])
  | _ => false

/-- A whole number: a count, or, for `m` false, a dimension, which has no sums. The word `literal`
before a number written out changes no value. -/
def whole (m : Bool) (ps : List (ℕ × ℕ)) (r : List Tok) : Option (ℕ × List Tok) :=
  let r := match r with
    | a :: .w c 0 n :: t => if isLit a then .w c 0 n :: t else r
    | [a] => if isLit a then [] else r
    | a :: b :: t => if isLit a then [] else a :: b :: t
    | [] => r
  (expr (2 * r.length + 2) 0 none r).bind fun (e, r) =>
    if (if m then e.count else e.flat) then (e.nat ps).map (·, r) else none

/-- `k: value, …}`, each entry a level, the levels rising, or, alone, a name for the level that is no
other name for a value. `m` bounds the steps of a value. -/
def entries (ps : List (ℕ × ℕ)) (m : ℕ) : ℕ → List Tok → Option (List (Tok × Ex))
  | f + 1, .w c s n :: .p 58 :: r => match expr m 0 none r with
    | some (e, [.p 125]) => if Nat.beq s 0 || name c && (ps.lookup c).isNone then (e.close ps c).map fun e => [(.w c s n, e)] else none
    | some (e, .p 44 :: r) => if Nat.beq s 0 then (e.close ps c).bind fun e =>
      (entries ps m f r).bind fun es => match es with
        | (.w _ 0 k, _) :: _ => if Nat.blt n k then some ((.w c s n, e) :: es) else none
        | _ => none else none
    | _ => none
  | _, _ => none

/-- The node `g` of kind `k` on dimension `d` with `a` inputs, `b` outputs and phases or weights
`r`, given at levels from 1 to `d - 1`; phases are real, and zero at level 0. -/
def spider (ps : List (ℕ × ℕ)) (g : ℕ) (k : Kind) (a b d : ℕ) (r : List Tok) : Option Src :=
  if Nat.beq d 0 || Nat.beq (a + b) 0 then none else
  match r with
  | [] => some { nodes := [⟨g, k, d, 0, List.replicate b d, List.replicate a d⟩] }
  | .w c _ _ :: .p 123 :: r => (entries ps (2 * r.length + 2) (r.length + 1) r).bind fun es =>
      if es.any fun e => match e.1 with | .w _ 0 n => Nat.beq n 0 || Nat.ble d n | _ => false
        then none else
      let n (k : Kind) : Src :=
        { nodes := [⟨g, k, d, 4 * g, List.replicate b d, List.replicate a d⟩], phases := [(g, es)],
          dims := [(g, d)] }
      if Nat.beq c (code ['p', 'h', 'a', 's', 'e']) && decide (k = .Z ∨ k = .X) then
        if es.all fun e => e.2.real && match e.1 with | .w c s _ => Nat.beq s 0 || e.2.zero c | _ => false
          then some (n k) else none
      else if Nat.beq c (code ['w', 'e', 'i', 'g', 'h', 't']) && decide (k = .Z) then some (n .ZW)
      else none
  | _ => none

/-- The generator called `k` with its arguments, as the node `g`. -/
def gen (ps : List (ℕ × ℕ)) (g k : ℕ) : List Tok → Option Src
  | .w _ 0 a :: .p 45 :: .p 62 :: .w _ 0 b :: .p 44 :: r => (whole false ps r).bind fun
    | (d, .p 41 :: r) =>
      if Nat.beq k (code ['Z']) then spider ps g .Z a b d r
      else if Nat.beq k (code ['X']) then spider ps g .X a b d r
      else if Nat.beq k (code ['W']) && Nat.beq a 1 then spider ps g .W a b d r
      else if Nat.beq k (code ['G']) && Nat.beq (a + b) 1 then spider ps g .G a b d r
      else none
    | _ => none
  | r => (whole false ps r).bind fun
    | (d, [.p 41]) => if Nat.beq k (code ['F']) then spider ps g .F 1 1 d []
      else if Nat.beq k (code ['T']) then spider ps g .T 1 1 d []
      else if Nat.beq k (code ['T', 'i']) then spider ps g .Ti 1 1 d [] else none
    | (s, .p 44 :: r) => (whole false ps r).bind fun
      | (t, [.p 41]) => if Nat.beq (s * t) 0 then none
        else if Nat.beq k (code ['B']) then some { nodes := [⟨g, .B, s, t, [s * t], [s, t]⟩] }
        else if Nat.beq k (code ['S']) then some { nodes := [⟨g, .S, s, t, [s, t], [s * t]⟩] }
        else none
      | _ => none
    | _ => none

/-- `… as NAME index j:`, the box so far `b`; an index that no value may use is dropped. A box in
another one is not read. -/
def head (ps : List (ℕ × ℕ)) (b : DBox) : List Tok → Option (DBox × List Tok)
  | .p 58 :: r => some (b, r)
  | .w a _ _ :: .w c _ _ :: .p 58 :: r =>
    if Nat.beq a (code ['a', 's']) then some ({ b with id := c }, r)
    else if Nat.beq a (code ['i', 'n', 'd', 'e', 'x']) && name c && (ps.lookup c).isNone then some (b, r)
    else none
  | .w a _ _ :: .w c _ _ :: .w i _ _ :: .w j _ _ :: .p 58 :: r =>
    if Nat.beq a (code ['a', 's']) && Nat.beq i (code ['i', 'n', 'd', 'e', 'x']) && name j &&
      (ps.lookup j).isNone then some ({ b with id := c }, r) else none
  | _ => none

/-- The parts of a list between the marks `c` outside brackets, `k` the brackets open. -/
def parts (c : ℕ) : ℕ → List Tok → List (List Tok)
  | _, [] => [[]]
  | k, a :: t =>
    if k = 0 ∧ a = .p c then [] :: parts c 0 t
    else match parts c (if a = .p 40 ∨ a = .p 123 then k + 1
        else if a = .p 41 ∨ a = .p 125 then k - 1 else k) t with
      | [] => [[a]]
      | l :: ls => (a :: l) :: ls

/-- What a box repeats: a node, a leg, or a node declared in place; one without a name gets a number
that writes no word. -/
def item (ps : List (ℕ × ℕ)) (b : DBox) : List Tok → Option (DBox × Src)
  | [.w c _ _] => some ({ b with nodes := b.nodes ++ [c] }, {})
  | [.w g _ _, .p 46, .w c s k] => (side c s).map fun o => ({ b with ports := b.ports ++ [⟨g, o, k⟩] }, {})
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r =>
    (gen ps g k r).map ({ b with nodes := b.nodes ++ [g] }, ·)
  | .w k _ _ :: .p 40 :: r => let g := 256 * (b.nodes.length + 1)
    (gen ps g k r).map ({ b with nodes := b.nodes ++ [g] }, ·)
  | _ => none

def items (ps : List (ℕ × ℕ)) (b : DBox) (s : Src) : List (List Tok) → Option Src
  | [] => if b.nodes = [] ∨ b.ports = [] then some (s.app { boxes := [b] }) else none
  | l :: ls => (item ps b l).bind fun (b, t) => items ps b (s.app t) ls

/-- `a -> b -> …`, cut at `>`: each a node or one declared in place, output 0 wired to the next one's
input 0; `i` steps came before, the last the node `last`. -/
def steps (ps : List (ℕ × ℕ)) (i : ℕ) (last : Option ℕ) : List (List Tok) → Option Src
  | [] => some {}
  | l :: ls =>
    let g := match l with
      | .w _ _ _ :: .p 40 :: _ => 256 * (i + 1)
      | .w c _ _ :: _ => c
      | _ => 0
    let l := if ls = [] then l else if l.getLast? = some (.p 45) then l.dropLast else []
    let n : Option Src := match l with
      | [.w _ _ _] => some {}
      | .w k _ _ :: .p 40 :: r => gen ps g k r
      | _ => none
    let w : Src := { wires := (last.map fun a => (⟨a, true, 0⟩, ⟨g, false, 0⟩)).toList }
    n.bind fun n => (steps ps (i + 1) (some g) ls).map fun s => (n.app w).app s

/-- `->` as `--`; the two marks nowhere else. -/
def arrow : List Tok → Option (List Tok)
  | [] => some []
  | .p 45 :: .p 62 :: r => (arrow r).map (.p 45 :: .p 45 :: ·)
  | .p 45 :: _ => none
  | .p 62 :: _ => none
  | a :: r => (arrow r).map (a :: ·)

/-- Whether the last word is `cyclic`. -/
def round (l : List Tok) : Bool := match l.getLast? with
  | some (.w c _ _) => Nat.beq c (code ['c', 'y', 'c', 'l', 'i', 'c'])
  | _ => false

/-- `d = 3, n, …`, names, each with a whole number or left open, and nothing else. -/
def binds : List Tok → Option (List (ℕ × Option ℕ))
  | [.w x _ _] => if name x then some [(x, none)] else none
  | [.w x _ _, .p 61, .w _ 0 n] => if name x then some [(x, some n)] else none
  | .w x _ _ :: .p 44 :: r => if name x then (binds r).map ((x, none) :: ·) else none
  | .w x _ _ :: .p 61 :: .w _ 0 n :: .p 44 :: r =>
    if name x then (binds r).map ((x, some n) :: ·) else none
  | _ => none

/-- One statement; `dim`, `count` and `let` lines are read by `params`. -/
def line (ps : List (ℕ × ℕ)) : List Tok → Option Src
  | [] => some {}
  | .w g _ _ :: .p 61 :: .w k _ _ :: .p 40 :: r => gen ps g k r
  | .w c s n :: r =>
    if Nat.beq c (code ['w', 'i', 'r', 'e']) then (wires r).map fun ws => { wires := ws }
    else if Nat.beq c (code ['i', 'n', 'p', 'u', 't', 's']) then
      (ports r).map fun ps => { ins := ps, io := [false] }
    else if Nat.beq c (code ['o', 'u', 't', 'p', 'u', 't', 's']) then
      (ports r).map fun ps => { outs := ps, io := [true] }
    else if Nat.beq c (code ['s', 'c', 'a', 'l', 'a', 'r']) then
      match expr (2 * r.length + 2) 0 none r with
      | some (e, []) => (e.close ps 0).map fun e => { scalar := [e] }
      | _ => none
    else if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then
      (whole true ps r).bind fun (k, r) => (head ps ⟨0, k, none, [], []⟩ r).bind fun (b, r) =>
        items ps b {} (parts 44 0 r)
    else if Nat.beq c (code ['c', 'h', 'a', 'i', 'n']) then match r with
      | .w b _ _ :: .p 58 :: r =>
        ((arrow (if round r = true then r.dropLast else r)).bind wires).map fun ws =>
          { links := ws.map (b, ·), loops := if round r = true then [b] else [] }
      | _ => none
    else if Nat.beq c (code ['c', 'o', 'p', 'y']) then match r with
      | .w 126870673449330 _ _ :: .w b _ _ :: .p 58 :: r => match expr (2 * r.length + 2) 0 none r with
        | some (e, []) => (e.close ps 0).map fun e => { each := [(b, e)] }
        | _ => none
      | _ => none
    else if Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['c', 'o', 'u', 'n', 't']) then
      (binds r).bind fun l => if l.all fun e => (ps.lookup e.1).isSome then some {} else none
    else if Nat.beq c (code ['l', 'e', 't']) then
      (binds r).bind fun l => if l.all fun e => e.2.isSome then some {} else none
    else match parts 62 0 (.w c s n :: r) with
      | a :: b :: ls => steps ps 0 none (a :: b :: ls)
      | _ => none
  | _ => none

/-- The values a line gives. -/
def param : List Tok → List (ℕ × ℕ)
  | .w c _ _ :: r => if Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['c', 'o', 'u', 'n', 't']) ||
      Nat.beq c (code ['l', 'e', 't']) then
      ((binds r).getD []).filterMap fun e => e.2.map (e.1, ·) else []
  | [] => []
  | _ => []

/-- The statements of the lines together. -/
def block (ps : List (ℕ × ℕ)) : List (List Tok) → Option Src
  | [] => some {}
  | l :: ls => (line ps l).bind fun a => (block ps ls).map a.app

/-- The legs of `n` on the side `o`. -/
def legsOn (o : Bool) (n : DNode) : List Port :=
  (List.range (if o then n.outs else n.ins).length).map (⟨n.id, o, ·⟩)

/-- `c` is a name, or stands for a node or a box without one: it is then a multiple of 256, and the
code of no word. -/
def named (c : ℕ) : Bool := Nat.beq (c % 256) 0 || name c

/-- Names replaced by places, each name declared once; without an `outputs` line the free output
legs are the outputs, in node order, and the same for inputs. No wire joins two discards. -/
def Src.fin (s : Src) : Option Src :=
  let ns := s.nodes.map (·.id)
  let bs := s.boxes.map (·.id)
  let pt (p : Port) : Option Port := (ns.idxOf? p.node).map ({ p with node := · })
  let pr (w : Port × Port) := (pt w.1).bind fun a => (pt w.2).map (a, ·)
  let bx (q : DBox × ℕ) : Option DBox := (all (ns.idxOf? ·) q.1.nodes).bind fun N =>
    (all pt q.1.ports).map fun P => ⟨q.2, q.1.mult, none, N.insertionSort (· ≤ ·), P⟩
  if ns.Nodup ∧ (bs.filter (· ≠ 0)).Nodup ∧ s.io.Nodup ∧ s.scalar.length ≤ 1 ∧
      (ns.all named && bs.all named) = true then
    (all pr s.wires).bind fun W => (all pt s.outs).bind fun O => (all pt s.ins).bind fun I =>
    if W.any fun w => [w.1, w.2].all fun p => (s.nodes[p.node]?.map (·.kind)) = some .G then none else
    (all bx s.boxes.zipIdx).bind fun B =>
    (all (fun l => (bs.idxOf? l.1).bind fun b => (pr l.2).map (b, ·)) s.links).bind fun K =>
    (all (fun e => (bs.idxOf? e.1).map (·, e.2)) s.each).map fun e =>
    let N := s.nodes.zipIdx.map fun q => { q.1 with id := q.2 }
    let used := O ++ I ++ W.flatMap fun w => [w.1, w.2]
    let free (o : Bool) := (N.flatMap (legsOn o)).filter (· ∉ used)
    { s with nodes := N, wires := W, boxes := B, links := K, each := e,
             loops := if s.boxes = [] then s.loops else s.loops.filterMap (bs.idxOf? ·),
             outs := if true ∈ s.io then O else free true,
             ins := if false ∈ s.io then I else free false }
  else none

/-! ## Refusals over a whole text -/

/-- No blank inside `--` or `->` and none beside a dot. The state is `1` after `-`, `2` after `-` and
blanks, `3` after a dot, `4` after other blanks, else `0`. -/
def gaps : List Char → ℕ → Option ℕ
  | [], s => some s
  | a :: t, s =>
    if a.toNat = 32 then if s = 3 then none else gaps t (if s = 1 ∨ s = 2 then 2 else 4)
    else if a.toNat = 46 then if s = 2 ∨ s = 4 then none else gaps t 3
    else if a.toNat = 45 then if s = 2 then none else gaps t 1
    else if a.toNat = 62 then if s = 2 then none else gaps t 0
    else gaps t 0

/-- The names in brackets, each with its use: `0` between braces, so in a phase or a weight, `1` in a
dimension, `2` in the exponent of one. `k` brackets are open, `z` a brace, and an exponent in
brackets began at the `j`-th. -/
def uses (z : Bool) (k j : ℕ) : List Tok → List (ℕ × ℕ)
  | [] => []
  | .p 94 :: .w c s _ :: r =>
    (if s = 0 ∨ k = 0 then [] else [(if z then 0 else 2, c)]) ++ uses z k j r
  | .p 94 :: .p 40 :: r => uses z (k + 1) (if j = 0 then k + 1 else j) r
  | .w c s _ :: r =>
    (if s = 0 ∨ k = 0 then [] else [(if z then 0 else if j = 0 then 1 else 2, c)]) ++ uses z k j r
  | .p c :: r =>
    if c = 123 then uses true (k + 1) j r else if c = 125 then uses false (k - 1) j r
    else if c = 40 then uses z (k + 1) j r
    else if c = 41 then uses z (k - 1) (if j = k then 0 else j) r
    else uses z k j r

/-- The names among the words, with the use `i`. -/
def words (i : ℕ) (r : List Tok) : List (ℕ × ℕ) :=
  r.filterMap fun t => match t with
    | .w c s _ => if s = 0 then none else some (i, c)
    | _ => none

def isWord? (c : ℕ) : Tok → Bool
  | .w a _ _ => Nat.beq a c
  | _ => false

/-- The names of a line, with their uses: those of `uses`, `0` also in a scalar, `3` in a count, `4`
given by `dim` or `let`. -/
def names : List Tok → List (ℕ × ℕ)
  | .w _ _ _ :: .p 61 :: r => uses false 0 0 r
  | .w c _ _ :: r =>
    if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then
      let h := r.takeWhile fun t =>
        !(isWord? (code ['a', 's']) t || isWord? (code ['i', 'n', 'd', 'e', 'x']) t || t = .p 58)
      words 3 h ++ uses false 0 0 (r.drop h.length)
    else if Nat.beq c (code ['s', 'c', 'a', 'l', 'a', 'r']) then words 0 r
    else if Nat.beq c (code ['c', 'o', 'p', 'y']) then words 0 (r.drop 3)
    else if Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['l', 'e', 't']) then
      ((binds r).getD []).map fun e => (4, e.1)
    else if [code ['c', 'o', 'u', 'n', 't'], code ['w', 'i', 'r', 'e'], code ['i', 'n', 'p', 'u', 't', 's'],
      code ['o', 'u', 't', 'p', 'u', 't', 's'], code ['c', 'h', 'a', 'i', 'n']].any (Nat.beq c) then []
    else uses false 0 0 r
  | _ => []

/-- The name `c` has a use. -/
def used (us : List (ℕ × ℕ)) (c : ℕ) : Bool := us.any fun u => Nat.blt u.1 4 && Nat.beq u.2 c

/-- The name `c` is not a dimension as well as an exponent or a count, and no count that `dim` or
`let` gives. -/
def role (us : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  let has (i : ℕ) : Bool := us.any fun u => Nat.beq u.1 i && Nat.beq u.2 c
  !(has 1 && (has 2 || has 3)) && !(has 3 && has 4)

/-- A line that is more than names with their values. -/
def stated : List Tok → Bool
  | [] => false
  | .w _ _ _ :: .p 61 :: _ => true
  | .w c _ _ :: _ => !(Nat.beq c (code ['d', 'i', 'm']) || Nat.beq c (code ['c', 'o', 'u', 'n', 't']) ||
      Nat.beq c (code ['l', 'e', 't']))
  | _ => true

/-- Each `chain` and `copy` line comes after the `repeat` line with its box, `bs` the boxes so far, and
no `repeat` line gives legs an index. -/
def ordered (bs : List ℕ) : List (List Tok) → Bool
  | [] => true
  | (.w _ _ _ :: .p 61 :: _) :: ls => ordered bs ls
  | (.w c _ _ :: r) :: ls =>
    if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then
      !(r.any (isWord? (code ['i', 'n', 'd', 'e', 'x'])) && r.any (· = .p 46)) &&
        ordered (match r.dropWhile (!isWord? (code ['a', 's']) ·) with
          | _ :: .w b _ _ :: _ => b :: bs
          | _ => bs) ls
    else (match r with
      | .w b _ _ :: .w e _ _ :: _ => !Nat.beq c (code ['c', 'o', 'p', 'y']) || bs.any (Nat.beq e) ||
          !Nat.beq b (code ['s', 'c', 'a', 'l', 'a', 'r'])
      | .w b _ _ :: _ => !Nat.beq c (code ['c', 'h', 'a', 'i', 'n']) || bs.any (Nat.beq b)
      | _ => true) && ordered bs ls
  | _ :: ls => ordered bs ls

/-- What a `repeat` line repeats, part by part. -/
def body : List Tok → List (List Tok)
  | .w c _ _ :: r =>
    if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then parts 44 0 ((r.dropWhile (· ≠ .p 58)).drop 1) else []
  | _ => []

/-- The node that `g = K(…` declares. -/
def decl : List Tok → Option ℕ
  | .w g _ _ :: .p 61 :: .w _ _ _ :: .p 40 :: _ => some g
  | _ => none

/-- Every node that a step or a `repeat` line names by its name alone is declared on a line of its own or
as the first part of a `repeat` line. -/
def known (ls : List (List Tok)) : Bool :=
  let ds := ls.filterMap fun l => (decl l).orElse fun _ => (body l).head?.bind decl
  ls.all fun l => (parts 62 0 l ++ body l).all fun p => match p with
    | [.w c _ _] => ds.any (Nat.beq c)
    | [.w c _ _, .p 45] => ds.any (Nat.beq c)
    | _ => true

/-- Refused: a text that says nothing; blanks inside `--`, `->` or beside a dot; a name with a value
`own` that is not used; a name used as a dimension and as a count or exponent. -/
def clear (l : List Char) (ls : List (List Tok)) (ps own : List (ℕ × ℕ)) : Bool :=
  let us := ls.flatMap names
  (gaps l 0).isSome && ls.any stated && own.all (fun e => used us e.1) && ps.all fun e => role us e.1

/-- `s` is one word that can be a name. -/
def isName (s : String) : Bool := match lex s.toList 0 0 0 with
  | [.w c _ _] => name c
  | _ => false

/-- Values given to names, by the codes of the names; `none` if one is no name. -/
def codes (vs : List (String × ℕ)) : Option (List (ℕ × ℕ)) :=
  if vs.all fun v => isName v.1 then some (vs.map fun v => (code v.1.toList, v.2)) else none

/-- A text read, the names it leaves open at the values `vs`. A name has one value. -/
def readAt (vs : List (String × ℕ)) (t : String) : Option Src :=
  let ls := lines (lex t.toList 0 0 0)
  (codes vs).bind fun cs =>
    let ps := cs ++ ls.flatMap param
    if (ps.map (·.1)).Nodup ∧ clear t.toList ls ps (ls.flatMap param) = true then
      (block ps ls).bind fun s => if (s.boxes.isEmpty || (ordered [] ls && known ls)) = true then s.fin else none
    else none

/-- The text `t` uses the name `n`. -/
def usesIn (t n : String) : Bool :=
  used ((lines (lex t.toList 0 0 0)).flatMap names) (code n.toList)

/-- A text read, no name left open. -/
def read : String → Option Src := readAt []

/-! ## Discards -/

/-- The doubled text of a text with discards and without boxes: the text and its conjugate side by
side, the two legs at each discard joined, by a wire or, on the boundary, by a Z spider. Conjugation
turns `F` into three `F` in a row, the phase index `i` into `i + 1` and, for an X spider, into
`i + 2`. The nodes are those of the text, of its conjugate, the further `F` and the Z spiders. -/
def Src.dbl (s : Src) : Src :=
  let N := s.nodes.filter (·.kind ≠ .G)
  let fs := N.filter (·.kind = .F)
  let gs := s.nodes.filter fun n => n.kind = .G ∧ (s.outs ++ s.ins).any (·.node = n.id)
  let has (l : List DNode) (i : ℕ) : Bool := l.any (·.id = i)
  let at_ (l : List DNode) (i : ℕ) : ℕ := l.findIdx (·.id = i)
  let F (i j : ℕ) : ℕ := 2 * N.length + 2 * at_ fs i + j
  let C (i : ℕ) : ℕ := 2 * N.length + 2 * fs.length + at_ gs i
  let c0 (p : Port) : Port := if has gs p.node then ⟨C p.node, p.out, 0⟩
    else { p with node := at_ N p.node }
  let c1 (p : Port) : Port := if has gs p.node then ⟨C p.node, p.out, 1⟩
    else if p.out && has fs p.node then ⟨F p.node 1, true, 0⟩
    else { p with node := N.length + at_ N p.node }
  { s with
    nodes := N.map (fun n => { n with id := at_ N n.id }) ++
      N.map (fun n => { n with id := N.length + at_ N n.id, ph := match n.kind with
        | .Z | .ZW => n.ph + 1
        | .X => n.ph + 2
        | _ => n.ph }) ++
      fs.flatMap (fun n => [{ n with id := F n.id 0 }, { n with id := F n.id 1 }]) ++
      gs.map fun n =>
        ⟨C n.id, .Z, n.dim, 0, n.outs.flatMap fun d => [d, d], n.ins.flatMap fun d => [d, d]⟩
    wires := s.wires.flatMap (fun w =>
        if s.nodes.any fun n => n.id = w.1.node ∧ n.kind = .G then [(c0 w.2, c1 w.2)]
        else if s.nodes.any fun n => n.id = w.2.node ∧ n.kind = .G then [(c0 w.1, c1 w.1)]
        else [(c0 w.1, c0 w.2), (c1 w.1, c1 w.2)]) ++
      fs.flatMap fun n => [(⟨N.length + at_ N n.id, true, 0⟩, ⟨F n.id 0, false, 0⟩),
        (⟨F n.id 0, true, 0⟩, ⟨F n.id 1, false, 0⟩)]
    outs := s.outs.map c0 ++ s.outs.map c1
    ins := s.ins.map c0 ++ s.ins.map c1 }

/-! ## Meaning -/

/-- The entry `e` is for level `j`. -/
def isAt (j : ℕ) (e : Tok × Ex) : Bool := match e.1 with
  | .w _ s n => s ≠ 0 || n = j
  | _ => false

/-- The entry at level `j`, if there is one. -/
noncomputable def at_ (es : List (Tok × Ex)) (j : ℕ) : Option ℂ :=
  match es.find? (isAt j) with
  | some (.w c _ _, e) => some (e.val fun x => if x = c then j else 0)
  | _ => none

/-- The phase at level `j`, in turns; `0` where none is given. -/
noncomputable def phaseAt (es : List (Tok × Ex)) (j : ℕ) : ℝ := ((at_ es j).getD 0).re

/-- The weight at level `j`; `1` at level 0 and where none is given. -/
noncomputable def weightAt (es : List (Tok × Ex)) (j : ℕ) : ℂ :=
  if j = 0 then 1 else (at_ es j).getD 1

/-- Dimension indices are dimensions, `0` standing for the first node's. The phase index `4 g + v`
is node `g`'s phases, conjugated for `v = 1`, conjugated and read at `-j` for `v = 2`. -/
noncomputable def Src.env (s : Src) : Env where
  dimv i := if i = 0 then (s.nodes.map (·.dim)).headD 1 else i
  phase i j :=
    let es := (s.phases.lookup (i / 4)).getD []
    let d := (s.dims.lookup (i / 4)).getD 1
    if i % 4 = 0 then phaseAt es j else if i % 4 = 1 then -phaseAt es j
    else -phaseAt es ((d - j) % d)
  labs := []
  mult k := k
  coef i j :=
    let w := weightAt ((s.phases.lookup (i / 4)).getD []) j
    if i % 4 = 0 then w else (starRingEnd ℂ) w

def Src.dia (s : Src) : Diagram := ⟨s.nodes, s.wires, s.outs, s.ins, s.boxes⟩

/-- A wire's place in the engine's order. -/
def wireLe (v w : Port × Port) : Bool :=
  let lo (w : Port × Port) := if Diagram.keyLe w.1 w.2 then w.1 else w.2
  Diagram.keyLe (lo v) (lo w)

end Read

namespace Diagram

variable (D : Diagram) (L : List (Port × Port))

/-- The wires that join two ports of the links `L`. -/
def joints : List (Port × Port) :=
  let on (p : Port) := L.any fun l => decide (l.1 = p ∨ l.2 = p)
  D.wires.filter fun w => on w.1 && on w.2

/-- The ports of the links `L` on the boundary, inputs first. -/
def opens : List Port := (D.ins ++ D.outs).filter fun p => L.any fun l => decide (l.1 = p ∨ l.2 = p)

/-- What the end of a chain at `p` is wired to outside the box: the spider on its joint or its open end,
else its partner. -/
def nearOf (p : Port) : Port :=
  match (D.joints L).findIdx? fun w => decide (w.1 = p ∨ w.2 = p) with
  | some i => ⟨D.fresh + i, !p.out, 0⟩
  | none => match (D.opens L).idxOf? p with
    | some i => ⟨D.fresh + ((D.joints L).length + i), !p.out, 0⟩
    | none => (D.partner p).getD Port.dflt

/-- The boundary port `p`, that of its spider if a link has `p`. -/
def farOf (p : Port) : Port :=
  match (D.opens L).idxOf? p with
  | some i => ⟨D.fresh + ((D.joints L).length + i), p.out, 0⟩
  | none => p

/-- A box with its count left to `FamDiagram.famExpand`. -/
def noMult (b : DBox) : DBox := { b with mult := 0 }

/-- `D` with a phaseless Z(1 -> 1) on each joint and each open end of the links `L`, copy `j`'s first
port of a link wired to copy `j + 1`'s second, and the ids of these spiders. -/
def famOf : FamDiagram × List ℕ :=
  let on (p : Port) := L.any fun l => decide (l.1 = p ∨ l.2 = p)
  let N := ((D.joints L).map (·.1) ++ D.opens L).map D.portDim
  ({ base := {
      nodes := D.nodes ++ N.zipIdx.map fun q => ⟨D.fresh + q.2, .Z, q.1, 0, [q.1], [q.1]⟩
      wires := D.wires.filter fun w => !(on w.1 || on w.2)
      outs := D.outs.map (D.farOf L)
      ins := D.ins.map (D.farOf L)
      boxes := D.boxes.map noMult }
     links := L.map fun l => ⟨l.1, l.2, D.nearOf L l.1, D.nearOf L l.2⟩ },
    (List.range ((D.joints L).length + (D.opens L).length)).map (D.fresh + ·))

end Diagram

namespace Read

open Diagram

/-- The text's diagram with its wires in the engine's order. -/
def Src.srt (s : Src) : Diagram := { s.dia with wires := s.wires.insertionSort (wireLe · ·) }

/-- Whether a leg of the nodes `xs` other than an end of the links `L` is on the boundary. -/
def _root_.ArchytasZX.Diagram.legged (X : Diagram) (L : List (Port × Port)) (xs : List ℕ) : Bool :=
  X.bnd.any fun p => xs.contains p.node && !L.any fun l => l.1 = p || l.2 = p

/-- The diagram without boxes: every box copied as often as it says. Several boxes with links have one
count; for them, and for one box with a leg per copy, the spiders that `famOf` adds are taken away from
the copies. A ring of no copies is nothing. -/
def Src.flat (s : Src) : Option Diagram :=
  if s.boxes = [] then some s.dia
  else if s.links = [] then some (s.dia.expandK id)
  else if s.loops ≠ [] then match s.boxes with
    | b :: bs => if (bs.all fun c => Nat.beq c.mult b.mult) && s.links.all (s.loops.contains ·.1) then
        if b.mult = 0 then some (s.dia.expandK id) else
        let F := s.srt.famOf (s.links.map (·.2))
        some ((F.1.famExpand b.mult).thinAll F.2) else none
    | [] => none
  else match s.boxes with
    | [b] => if s.dia.legged (s.links.map (·.2)) b.nodes then
        let F := s.srt.famOf (s.links.map (·.2))
        some ((F.1.famExpand b.mult).thinAll F.2) else
      some (({ s.dia with wires := s.wires.insertionSort (wireLe · ·) } : Diagram).expandOpen
        ⟨b, s.links.map (·.2)⟩ b.mult)
    | b :: bs => if bs.all (fun c => Nat.beq c.mult b.mult) = true then
        let F := s.srt.famOf (s.links.map (·.2))
        some ((F.1.famExpand b.mult).thinAll F.2) else none
    | [] => none

/-- The diagram the text means, for `m` the doubled one; a text with boxes is not doubled. -/
def Src.meant (m : Bool) (s : Src) : Option Diagram :=
  if m then if s.boxes = [] then some s.dbl.dia else none else s.flat

/-- The scalar, a copy scalar once for each copy of its box. -/
noncomputable def Src.tot (s : Src) : ℂ :=
  (s.scalar.map (·.val fun _ => 0)).prod * (s.each.map fun e =>
    (e.2.val fun _ => 0) ^ (((s.boxes.find? (·.id = e.1)).map (·.mult)).getD 0)).prod

/-- The boxes share no node and no leg and have one copy scalar each, a box of legs none. A leg that a
box copies alone is on no wire. A leg that a box copies, alone or by a wire that leaves the box, is on a spider or is an output of `W`, except at the ends of the
links. A link joins an output and an input of the same dimension, both on nodes of its box, wired to
each other in a ring and else not wired inside the box, and no leg is on two links. -/
def Src.fit (s : Src) : Bool :=
  let copies (p : Port) : Bool := match (s.nodes.find? (·.id = p.node)).map (fun n : DNode => n.kind) with
    | some .Z | some .X | some .ZW => true
    | some .W => p.out
    | _ => false
  let within (b : DBox) (p : Port) : Bool := b.nodes.contains p.node
  let link (p : Port) : Bool := s.links.any fun l => l.2.1 = p ∨ l.2.2 = p
  let leaves (b : DBox) (p q : Port) : Bool := !within b p || within b q || copies q || link p
  let legs := s.nodes.flatMap fun n => legsOn true n ++ legsOn false n
  decide (s.each.map (·.1)).Nodup && (s.each.all fun e => (s.boxes[e.1]?).any (·.ports.isEmpty)) &&
    decide (s.links.flatMap fun l => [l.2.1, l.2.2]).Nodup && decide (s.boxes.flatMap (·.nodes)).Nodup &&
    decide (s.boxes.flatMap (·.ports)).Nodup &&
    (s.boxes.all fun b => b.ports.all fun p => copies p && (s.boxes.all fun c => !within c p) &&
      s.wires.all fun w => w.1 ≠ p ∧ w.2 ≠ p) &&
    (s.boxes.all fun b => s.wires.all fun w => leaves b w.1 w.2 && leaves b w.2 w.1) &&
    s.links.all fun l => (l.2.1.out != l.2.2.out) && legs.contains l.2.1 && legs.contains l.2.2 &&
      Nat.beq (s.dia.portDim l.2.1) (s.dia.portDim l.2.2) && match s.boxes[l.1]? with
      | some b => within b l.2.1 && within b l.2.2 && if s.loops.contains l.1 then
          s.wires.contains l.2 || s.wires.contains l.2.swap
        else s.wires.all fun w =>
          !(within b w.1 && within b w.2) || [w.1, w.2].all fun p => p ≠ l.2.1 ∧ p ≠ l.2.2
      | none => false

/-- Wires join legs of one dimension, outputs and inputs are such legs, and the boxes are in order. -/
def Src.good (s : Src) : Prop :=
  (∀ w ∈ s.wires, s.env.dimv (s.dia.portDim w.1) = s.env.dimv (s.dia.portDim w.2)) ∧
  (∀ p ∈ s.outs, p.out = true) ∧ (∀ p ∈ s.ins, p.out = false) ∧ s.fit = true

/-- Every leg is on one wire or one boundary place, once. -/
def Src.Once (s : Src) : Prop :=
  (s.outs ++ s.ins ++ s.wires.flatMap fun w => [w.1, w.2]).Perm
    (s.nodes.flatMap fun n => legsOn true n ++ legsOn false n)

def Src.mixed (s : Src) : Bool := s.nodes.any (·.kind = .G)

/-- Every node of the diagram once, and every leg on one wire or one boundary place, once. -/
def Placed (D : Diagram) : Prop :=
  (D.nodes.map (·.id)).Nodup ∧ (D.outs ++ D.ins ++ D.wires.flatMap fun w => [w.1, w.2]).Perm
    (D.nodes.flatMap fun n => legsOn true n ++ legsOn false n)

/-- At the values `vs` of the names left open, each used in a text, both texts are read, every leg is placed once, in the
texts and in the diagrams they mean, and `P` holds of: the boundaries agree and the tensors are the
same, those of the doubled texts if either has a discard. -/
def Compare (P : Prop → Prop) (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧ ∃ a b : Src, readAt vs L = some a ∧ readAt vs R = some b ∧ a.Once ∧ b.Once ∧ a.good ∧ b.good ∧
    let m := a.mixed || b.mixed
    let t (s : Src) : ℂ := if m then s.tot * (starRingEnd ℂ) s.tot else s.tot
    ∃ x y : Diagram, a.meant m = some x ∧ b.meant m = some y ∧ Placed x ∧ Placed y ∧
      P (x.outs.length = y.outs.length ∧ x.bdims.map a.env.dimv = y.bdims.map b.env.dimv ∧
        ∀ σ, x.InRange a.env σ → t a * x.eval a.env σ = t b * y.eval b.env σ)

/-- The texts are the same tensor when the names they leave open have the values `vs`. -/
def SameAt : List (String × ℕ) → String → String → Prop := Compare fun p => p

/-- The texts are read and are different tensors at the values `vs`. -/
def DifferAt : List (String × ℕ) → String → String → Prop := Compare Not

/-- The texts, which leave no name open, are the same tensor. -/
def Same : String → String → Prop := SameAt []

/-- The texts, which leave no name open, are read and are different tensors. -/
def Differ : String → String → Prop := DifferAt []

end ArchytasZX.Read
