/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadPage

/-!
# Readings the reader must give

`clash` has a node `b` whose second dimension is 4 times the code of the name `a`. The other texts
are refused, or read as the engine's parser reads them.
-/

namespace ArchytasZX.Read

private def clash : String :=
  "    b = B(literal 2, literal 388)\n    a = X(0 -> 1, literal 3) phase{1: 1/3}\n" ++
  "    g = G(1 -> 0, literal 3)\n    wire a.out0 -- g.in0\n"

/-- The conjugated phase of `a` is read on its own dimension 3. -/
example : (read clash).map (fun s => (s.dimOf 390, s.nodes.map (·.ph))) =
    some (3, [388, 388, 0]) := by decide +kernel

/-- The phase of `a` at 1 is, conjugated and read at `-j`, at `j = 2`. -/
example (s : Src) (h : read clash = some s) (hd : s.dimOf 390 = 3) (j : ℕ) :
    s.env.phase 390 j = -phaseAt ((s.phases.lookup 97).getD []) ((3 - j) % 3) := by
  have h3 : (s.dims.lookup 97).getD 1 = 3 := hd
  show -phaseAt ((s.phases.lookup 97).getD []) (((s.dims.lookup 97).getD 1 - j) %
    (s.dims.lookup 97).getD 1) = _
  rw [h3]

/-- A text with a discard and a box means no diagram, so it is the same as no text. -/
theorem not_same {L : String} (R : String)
    (h : (read L).map (fun s => (s.mixed, s.boxes.length)) = some (true, 1)) : ¬ Same L R := by
  unfold Same SameAt Compare
  rintro ⟨-, a, b, ha, -, -, -, -, -, x, y, hx, -⟩
  rw [show read L = some a from ha] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  have hb : a.boxes ≠ [] := fun e => by simp [e] at h
  rw [h.1, Bool.true_or] at hx
  exact absurd (((if_neg hb).symm.trans hx : (none : Option Diagram) = some x)) (by simp)

/-- The boundary of a repeated discard is not in the engine's order. -/
example : ¬ Same "D = G(0 -> 1, 2)\nrepeat 2: D" "c = Z(0 -> 2, 2)" :=
  not_same _ (by decide +kernel)

/-- No discard is left without copies. -/
example (R : String) : ¬ Same "D = G(1 -> 0, 2)\nrepeat 0: D\na = Z(0 -> 1, 2) phase {1: 1/2}" R :=
  not_same _ (by decide +kernel)

example (R : String) : ¬ Same ("D = G(0 -> 1, 2); h = Z(1 -> 0, 2) phase {1: 1/3}\n" ++
    "s = Z(0 -> 1, 2); z = Z(1 -> 0, 2); wire s.out0 -- h.in0, D.out0 -- z.in0\n" ++
    "repeat 2 as b: h, D\nchain b: D.out0 -> h.in0") R :=
  not_same _ (by decide +kernel)

/-- The boundary of a box in a box is not in the engine's order. -/
example : read ("dim d = 2\nG = S(d, d)\nin = Z(0 -> 1, d)\nrepeat 2 as c in b: G\n" ++
    "repeat 2 as b: G, in") = none := by decide +kernel

example : read "dim d = 3 # x; scalar 2\na = Z(0 -> 1, d)" = none := by decide +kernel

example : read "a = Z(0 -> 1, 3) # x" = none := by decide +kernel

example : read "dim d = 3\rscalar 2\na = Z(0 -> 1, d)" = none := by decide +kernel

example : read "dim d = 3\x0cscalar 2\na = Z(0 -> 1, d)" = none := by decide +kernel

example : read "dim d = 3\u2028scalar 2\na = Z(0 -> 1, d)" = none := by decide +kernel

example : read "dim E = 3\na = Z(0 -> 1, E)\nscalar E" = none := by decide +kernel

example : read "a = Z(0 -> 1, 3) phase {E: E/3}" = none := by decide +kernel

example : read "a = Z(0 -> 1, 3) phase {0: 1/3}" = none := by decide +kernel

example : read "a = Z(0 -> 1, 3) phase {3: 1/3}" = none := by decide +kernel

example : (read "a = Z(0 -> 1, 3) weight {k: k}").map (·.phases) =
    some [(97, [(.w 107 107 0, .var 107)])] := by decide +kernel

example : ["a = Z(0 -> 1, 3)\nscalar 1/0", "a = Z(0 -> 1, 3)\nscalar 1/(2 - 2)", "a = Z(0 -> 0, 3)",
    "a = Z(0 -> 1, 3); b = Z(1 -> 0, 3)\nwire a.out -- b.in0", "a = Z(0 -> 1, 3) phase {k: (k+1)/3}",
    "a = Z(0 -> 1, 3) phase {1: (-1)^(1/3)}", "a = Z(0 -> 1, 3) phase {1: I}",
    "a = Z(0 -> 1, 3) weight {0: 5}"].all (fun t => (read t).isNone) = true := by decide +kernel

/-- Names that are no names, a level named as a value, sums in a dimension, `literal` in another
place, and `index` before `as`. -/
example : ["3a = Z(0 -> 1, 3)", "5 = Z(0 -> 1, 3)", "wire = Z(0 -> 1, 3)", "I = Z(0 -> 1, 3)",
    "dim 3a = 2\na = Z(0 -> 1, 3)", "dim literal = 2\na = Z(0 -> 1, 3)",
    "a = Z(0 -> 1, 3) phase {3k: 3k/3}", "let k = 2\na = Z(0 -> 1, 3) phase {k: k/3}\nscalar k",
    "a = Z(0 -> 1, 2 + 1)", "a = Z(0 -> 1, 3 literal)", "a = Z(0 -> 1, literal literal 3)",
    "a = Z(0 -> 1, 3)\nrepeat 2 as 3: a", "a = Z(0 -> 1, 3)\nrepeat 2 as I: a",
    "a = Z(0 -> 1, 3)\nrepeat 2 as b as c: a", "a = Z(0 -> 1, 3)\nrepeat 2 index j as b: a"].all
    (fun t => (read t).isNone) = true := by decide +kernel

example : ["_a = Z(0 -> 1, 3)", "a = Z(0 -> 1, literal 3)", "dim d = 3\na = Z(0 -> 1, d*d)",
    "a = Z(0 -> 1, 3) phase {k: k/3}", "a = Z(0 -> 1, 3)\nrepeat 1 + 1 as b index j: a",
    "a = Z(0 -> 1, 3)\nrepeat 2: a, Z(1 -> 1, 3), Z(1 -> 1, 2)"].all
    (fun t => (read t).any (·.goodb)) = true := by decide +kernel

/-- Values for the names a text leaves open. -/
example : codes [("d", 3), ("n1", 2)] = some [(100, 3), (28209, 2)] := by decide +kernel

example : ["pi", "d x", "3", "3d", "", "dim"].all (fun s => (codes [(s, 3)]).isNone) = true := by
  decide +kernel

example : readAt [("d", 3)] "dim d = 3\na = Z(0 -> 1, d)" = none := by decide +kernel

example : readAt [("d", 3), ("d", 3)] "dim d\na = Z(0 -> 1, d)" = none := by decide +kernel

example : readAt [("n", 3)] "dim d = 2\nlet n\na = Z(0 -> 1, d)" = none := by decide +kernel

example : ["dim d\na = Z(0 -> 1, 3)", "a = Z(0 -> 1, d)"].all (fun t => (read t).isNone) = true := by
  decide +kernel

example : (readAt [("d", 3)] "dim d\na = Z(0 -> 1, d)").isSome ∧
    readAt [("d", 3)] "dim d\na = Z(0 -> 1, d)" = read "dim d = 3\na = Z(0 -> 1, d)" := by decide +kernel

/-- Texts that are read but have no meaning: wires between two dimensions, an input among the
outputs, boxes that share a node, a box at a leg of `F`, a copied leg
on a wire, two copy scalars for a box, a link at a leg
wired in the box. -/
example : ["a = Z(0 -> 1, 3); b = Z(1 -> 0, 2)\nwire a.out0 -- b.in0",
    "a = Z(1 -> 1, 3)\noutputs a.in0, a.out0",
    "a = Z(0 -> 1, 3); b = Z(0 -> 1, 3)\nrepeat 2: a, b\nrepeat 2: b",
    "a = Z(0 -> 1, 3); f = F(3)\nwire a.out0 -- f.in0\nrepeat 2: a",
    "a = Z(0 -> 1, 3); b = Z(1 -> 0, 3)\nwire a.out0 -- b.in0\nrepeat 2: a.out0",
    "a = Z(0 -> 1, 3)\nrepeat 2 as c: a\ncopy scalar c: 2\ncopy scalar c: 3",
    "a = Z(1 -> 2, 3); b = Z(1 -> 1, 3)\nwire a.out0 -- b.in0\nrepeat 2 as c: a, b\nchain c: a.out0 -> a.in0"].all
    (fun t => (read t).any fun s => !s.goodb) = true := by decide +kernel

/-- A text that says nothing. -/
example : [
    "", "dim d = 3", ";"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- Blanks inside the marks of a wire and beside a dot. -/
example : [
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a.out0 - - b.in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a . out0 -- b.in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\nwire a.out0 -- b. in0",
    "a = Z(1 -> 1, 3); b = Z(1 -> 1, 3)\na - > b", "a = Z(1 - > 1, 3)",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a\nchain c: a.out0 -  > a.in0"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- `literal` before a name or a bracket, and `scalar7`. -/
example : [
    "dim d = 3\na = Z(1 -> 1, literal d)", "a = Z(1 -> 1, literal (3))", "a = Z(1 -> 1, literal)",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a\ncopy scalar7 c: 2"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- Counts of another form, and powers of zero. -/
example : [
    "a = Z(1 -> 1, 3)\nrepeat 2-(1-1): a", "count n = 2, m = 1\na = Z(1 -> 1, 3)\nrepeat n-m: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n*n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n^2: a", "a = Z(1 -> 1, 0^0)",
    "dim d = 0\na = Z(1 -> 1, d^0)", "a = Z(1 -> 1, 3)\nrepeat 0^0: a"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- Names with a value and no use, or with two roles. -/
example : [
    "count n = 2\na = Z(1 -> 1, 3)", "let n = 2\na = Z(1 -> 1, 3)", "dim a = 2\na = Z(1 -> 1, 3)",
    "dim d = 3\na = Z(1 -> 1, d)\nrepeat d: a", "count n = 3\na = Z(1 -> 1, n)\nrepeat n: a",
    "dim d = 2\na = Z(1 -> 1, d^d)", "dim d = 2\na = Z(1 -> 1, 3)\nrepeat d: a",
    "let n = 2\na = Z(1 -> 1, 3)\nrepeat n: a"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- A chain or a copy scalar before its box, an index on legs, and words of the syntax as names. -/
example : [
    "a = Z(1 -> 1, 3)\nchain c: a.out0 -> a.in0\nrepeat 2 as c: a",
    "a = Z(1 -> 1, 3)\ncopy scalar c: 2\nrepeat 2 as c: a",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c index j: a.out0", "chain = Z(1 -> 1, 3)",
    "copy = Z(1 -> 1, 3)", "as = Z(1 -> 1, 3)", "index = Z(1 -> 1, 3)"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- Links between two dimensions, one leg in two links, two outputs, two inputs, legs that do not exist, and
a copy scalar on legs. -/
example : [
    "s = S(2, 3); b = B(3, 2)\nrepeat 2 as c: s, b\nchain c: s.out0 -> b.in0",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out0 -> a.in0, a.out0 -> a.in1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out0 -> a.out1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.in0 -> a.in1",
    "a = Z(2 -> 2, 3)\nrepeat 2 as c: a\nchain c: a.out5 -> a.in7",
    "a = Z(1 -> 1, 3)\nrepeat 2 as c: a.out0\ncopy scalar c: 2"].all
    (fun t => (read t).any fun s => !s.goodb) = true := by decide +kernel

example : [
    "dim d = 2\ncount n = 2\na = Z(1 -> 1, d^n)\nrepeat n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat 2^n: a",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat 2*(n + 1) - 1: a",
    "dim d = 3\na = Z(1 -> 1, 3) phase {k: k/d}",
    "count n = 2\na = Z(1 -> 1, 3)\nrepeat n as c: a\nchain c: a.in0 -> a.out0\ncopy scalar c: 1/n",
    "a = Z(1->1, literal 3^2); b = Z(1->1, 9)\na->b"].all
    (fun t => (read t).any (·.goodb)) = true := by decide +kernel

/-- A step or a part that names a node declared as a later part of a `repeat` line. -/
example : [
    "dim d = 2\nx = Z(1 -> 1, d)\nx -> F\nrepeat 1 as q: c = Z(1 -> 1, d), F = Z(1 -> 1, d)",
    "dim d = 2\nx = Z(1 -> 1, d)\nx -> e\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)",
    "dim d = 2\nx = Z(1 -> 1, d)\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\nx -> e",
    "dim d = 2\nx = Z(1 -> 1, d)\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\ne -> x",
    "dim d = 2\nx = Z(1 -> 1, d)\nrepeat 1 as p: e\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)"].all
    (fun t => (read t).isNone) = true := by decide +kernel

/-- No statement over a text that is not read, whatever the other text is. -/
example : ¬ Same "dim d = 2\nx = Z(1 -> 1, d)\nx -> F\nrepeat 1 as q: c = Z(1 -> 1, d), F = Z(1 -> 1, d)"
    "dim d = 2\nx = Z(1 -> 1, d)\nx -> F\nc = Z(1 -> 1, d)\nF = Z(1 -> 1, d)\nrepeat 1 as q: c, F" := by
  rintro ⟨-, a, b, ha, -⟩
  rw [show readAt [] _ = none by decide +kernel] at ha
  cases ha

/-- The same nodes declared on lines of their own, or as the first part, or named with a leg. -/
example : [
    "dim d = 2\nx = Z(1 -> 1, d)\nx -> e\nc = Z(1 -> 1, d)\ne = Z(1 -> 1, d)\nrepeat 1 as q: c, e",
    "dim d = 2\nx = Z(1 -> 1, d)\nx -> e\nrepeat 1 as q: e = Z(1 -> 1, d), c = Z(1 -> 1, d)",
    "dim d = 2\nx = Z(1 -> 1, d)\nrepeat 1 as q: c = Z(1 -> 1, d), e = Z(1 -> 1, d)\nwire x.out0 -- e.in0"].all
    (fun t => (read t).any (·.goodb)) = true := by decide +kernel

/-- A dimension `d ^ 0` is not read at `d = 0`. -/
example : (readAt [("d", 0)] "dim d\na = Z(1 -> 1, d^0)").isNone ∧
    (readAt [("d", 2)] "dim d\na = Z(1 -> 1, d^0)").isSome := by decide +kernel

/-- A value for a name that neither text uses. -/
example : ¬ SameAt [("d", 3), ("n", 2)] "dim d\na = Z(0 -> 1, d)" "dim d\na = Z(0 -> 1, d)" := fun h =>
  absurd (h.1 ("n", 2) (by simp)) (by decide +kernel)

/-- The weight at level 0 is 1 whatever the entries are. -/
example (s : Src) (g : ℕ) : s.env.coef (4 * g) 0 = 1 := by
  show (if 4 * g % 4 = 0 then weightAt _ 0 else (starRingEnd ℂ) (weightAt _ 0)) = 1
  simp [weightAt]

end ArchytasZX.Read
