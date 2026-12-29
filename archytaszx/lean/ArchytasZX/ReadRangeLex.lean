/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadRange
import ArchytasZX.ReadSym

/-!
# A text with general boxes read by its words

`lexed%` computes the words of a text, and the kernel checks them once; `readG_of` and `uses_words` read
the text by them.
-/

namespace ArchytasZX.ReadG

open Read

/-- The words of the text `t`. -/
elab "lexed% " t:ident : term => do return Lean.toExpr (lex (← strOf t).toList 0 0 0)

/-- `readG` of a text without gaps, by its words. -/
def readT (ns : List ℕ) (T : List Tok) : Option GSrc :=
  let ls := lines T
  let ks := valued ls ++ ns
  let ds := dimsOf ls
  if decide ks.Nodup && ks.all name then (block ks ds {} ls).bind (fin ks ds) else none

/-- The word `c` is in `T`. -/
def usesT (T : List Tok) (c : ℕ) : Bool := T.any fun a => match a with
  | .w b _ _ => Nat.beq b c
  | _ => false

theorem readG_of {ns : List ℕ} {t : String} {l : List Char} {T : List Tok} {G : GSrc}
    (h : t = String.ofList l) (hl : lex l 0 0 0 = T) (hg : (gaps l 0).isSome = true)
    (hr : readT ns T = some G) : readG ns t.toList = some G := by
  rw [h, String.toList_ofList]
  simp only [readG, hl, hg, Bool.true_and]
  exact hr

theorem uses_words {t : String} {l : List Char} {T : List Tok} {c : ℕ}
    (h : t = String.ofList l) (hl : lex l 0 0 0 = T) (hu : usesT T c = true) : uses t c = true := by
  rw [h]
  simp only [uses, String.toList_ofList, hl]
  exact hu

theorem uses_left {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem uses_right {a b : Bool} (h : b = true) : (a || b) = true := by rw [h, Bool.or_true]

end ArchytasZX.ReadG
