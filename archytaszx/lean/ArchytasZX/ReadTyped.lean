/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadPieces

/-!
# The text as typed

`full`: a text without its comments, each generator with its dimension. A generator that omits it is
on the dimension that the first `dim` line names, else on `d`.
-/

namespace ArchytasZX.Read

/-- `l` without comments, a `#` up to the end of its line, and without blanks at the ends of lines and
empty lines at the end; `c` inside a comment. -/
def bare : Bool → List Char → List Char
  | _, [] => []
  | c, a :: t =>
    if Nat.beq a.toNat 10 then match bare false t with
      | [] => []
      | r => a :: r
    else if c || Nat.beq a.toNat 35 then bare true t
    else match bare false t with
      | [] => if Nat.beq a.toNat 32 then [] else [a]
      | b :: r => if Nat.beq a.toNat 32 && Nat.beq b.toNat 10 then b :: r else a :: b :: r

/-- The characters of the word with the code `c`, before `r`. -/
def letters : ℕ → ℕ → List Char → List Char
  | 0, _, r => r
  | f + 1, c, r => if Nat.beq c 0 then r else letters f (c / 256) (Char.ofNat (c % 256) :: r)

/-- The first name on the first `dim` line. -/
def dimOf : List (List Tok) → Option ℕ
  | [] => none
  | (.w a _ _ :: .w c _ _ :: _) :: ls => if Nat.beq a (code ['d', 'i', 'm']) then some c else dimOf ls
  | _ :: ls => dimOf ls

/-- What the brackets that `t` begins with lack after the word `c`: `1` a last argument, `2` their only
one, `0` nothing. -/
def lacks (c : ℕ) (t : List Char) : ℕ :=
  match lex (t.takeWhile fun a => !Nat.beq a.toNat 41) 0 0 0 with
  | [.w _ 0 _, .p 45, .p 62, .w _ 0 _] => if [90, 88, 87, 71].any (Nat.beq c) then 1 else 0
  | [] => if [70, 84, 21609, 71].any (Nat.beq c) then 2 else 0
  | _ => 0

/-- `F`, `T`, `Ti` or `G` before `t` without brackets, and no name that a line declares. -/
def alone (c : ℕ) (t : List Char) : Bool :=
  [70, 84, 21609, 71].any (Nat.beq c) &&
    match t.dropWhile fun a => Nat.beq a.toNat 32 with
    | [] => true
    | a :: _ => !Nat.beq a.toNat 61 && !Nat.beq a.toNat 46 && !Nat.beq a.toNat 40

/-- `l` with the dimension `D` at each generator that omits it; `c` the word read so far, `m` what the
open brackets lack. -/
def fill (D : List Char) (c m : ℕ) : List Char → List Char
  | [] => if alone c [] then '(' :: (D ++ [')']) else []
  | a :: t =>
    if digit? a.toNat || letter? a.toNat then a :: fill D (c * 256 + a.toNat) m t
    else if Nat.beq a.toNat 40 then a :: fill D 0 (lacks c t) t
    else if Nat.beq a.toNat 41 then
      (if Nat.beq m 1 then ',' :: ' ' :: D else if Nat.beq m 2 then D else []) ++ a :: fill D 0 0 t
    else if alone c (a :: t) then '(' :: (D ++ ')' :: a :: fill D 0 m t)
    else a :: fill D (if Nat.beq a.toNat 46 then 1 else 0) m t

/-- The characters of a typed text with its omitted dimensions, without comments. -/
def fullL (l : List Char) : List Char :=
  let b := bare false l ++ ['\n']
  match dimOf (lines (lex b 0 0 0)) with
  | some c => fill (letters (c.log2 + 1) c []) 0 0 b
  | none =>
    let r := fill ['d'] 0 0 b
    if Nat.beq r.length b.length then b else ['d', 'i', 'm', ' ', 'd', '\n'] ++ r

/-- A typed text with its omitted dimensions, without comments. -/
def full (t : String) : String := String.ofList (fullL t.toList)

theorem full_eq {u t : String} {a b : List Char} (hu : u = String.ofList a)
    (ht : t = String.ofList b) (h : fullL a = b) : full u = t := by
  rw [full, hu, String.toList_ofList, h, ht]

/-- `full_eq` for a text in pieces. -/
theorem full_join {u : String} {a : List Char} {L : List String} {cs : List (List Char)}
    (hu : u = String.ofList a) (hL : L = cs.map String.ofList) (h : fullL a = cs.flatten) :
    full u = String.join L := by
  rw [full, hu, String.toList_ofList, h, ← String.toList_inj, String.toList_ofList, toList_join, hL,
    List.flatMap_map, List.flatMap_def]
  simp [String.toList_ofList]

end ArchytasZX.Read
