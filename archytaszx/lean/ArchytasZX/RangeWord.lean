/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Words as indices

A word is a list of digits. `rd w i` is its digit at `i`, 0 outside, and `GBelow b w` bounds the
digits. The tactic `gwords` adds what is known of every digit and length that occurs, for `omega`;
`gbelow` and `gwext` prove a bound and an equality of words.
-/

namespace ArchytasZX

/-- The digit of a word at a position, 0 outside. -/
def rd (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0

/-- The digit at an integer position, 0 below 0. -/
def rdz (w : List ℕ) (i : ℤ) : ℕ := if 0 ≤ i then rd w i.toNat else 0

/-- Every digit is below `b`. -/
def GBelow (b : ℕ) (w : List ℕ) : Prop := ∀ x ∈ w, x < b

theorem rdz_eq (w : List ℕ) (i : ℤ) :
    (0 ≤ i → rdz w i = rd w i.toNat) ∧ (i < 0 → rdz w i = 0) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (by omega)⟩

theorem rd_nil (i : ℕ) : rd [] i = 0 := by simp [rd]

theorem rd_congr (w : List ℕ) (i j : ℕ) : i = j → rd w i = rd w j := fun h => by rw [h]

theorem rd_lt {b : ℕ} {w : List ℕ} (h : GBelow b w) (i : ℕ) :
    (i < w.length → rd w i < b) ∧ (w.length ≤ i → rd w i = 0) := by
  constructor
  · intro hi
    have e : rd w i = w[i] := by simp [rd, hi]
    rw [e]
    exact h _ (List.getElem_mem hi)
  · intro hi
    simp [rd, hi]

theorem rd_set (w : List ℕ) (j x i : ℕ) :
    (i = j ∧ j < w.length → rd (w.set j x) i = x) ∧
      (¬(i = j ∧ j < w.length) → rd (w.set j x) i = rd w i) := by
  constructor
  · rintro ⟨rfl, h⟩
    simp [rd, List.getD, h]
  · intro h
    by_cases e : i = j
    · subst e
      have h1 : w.length ≤ i := by omega
      simp [rd, List.getD, h1]
    · simp [rd, List.getD, Ne.symm e]

theorem rd_cons (x : ℕ) (w : List ℕ) (i : ℕ) :
    (i = 0 → rd (x :: w) i = x) ∧ (0 < i → rd (x :: w) i = rd w (i - 1)) := by
  cases i with
  | zero => simp [rd]
  | succ i => simp [rd]

theorem rd_snoc (w : List ℕ) (x i : ℕ) :
    (i = w.length → rd (w ++ [x]) i = x) ∧ (i < w.length → rd (w ++ [x]) i = rd w i) ∧
      (w.length < i → rd (w ++ [x]) i = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    simp [rd, List.getD]
  · simp [rd, List.getD, List.getElem?_append_left h]
  · have h1 : (w ++ [x]).length ≤ i := by simp; omega
    simp only [rd, List.getD, List.getElem?_eq_none h1, Option.getD_none]

theorem rd_dropLast (w : List ℕ) (i : ℕ) :
    (i + 1 < w.length → rd w.dropLast i = rd w i) ∧ (w.length ≤ i + 1 → rd w.dropLast i = 0) := by
  constructor
  · intro h
    have h1 : i < w.length - 1 := by omega
    simp only [rd, List.getD, List.getElem?_dropLast, h1, ite_true]
  · intro h
    have h1 : w.dropLast.length ≤ i := by simp; omega
    simp only [rd, List.getD, List.getElem?_eq_none h1, Option.getD_none]

theorem rd_tail (w : List ℕ) (i : ℕ) : rd w.tail i = rd w (i + 1) := by
  cases w with
  | nil => simp [rd]
  | cons x w => simp [rd]

theorem rd_reverse (w : List ℕ) (i : ℕ) :
    (i < w.length → rd w.reverse i = rd w (w.length - 1 - i)) ∧
      (w.length ≤ i → rd w.reverse i = 0) := by
  constructor
  · intro h
    simp only [rd, List.getD, List.getElem?_reverse h]
  · intro h
    have h1 : w.reverse.length ≤ i := by simpa using h
    simp only [rd, List.getD, List.getElem?_eq_none h1, Option.getD_none]

theorem len_snoc (w : List ℕ) (x : ℕ) : (w ++ [x]).length = w.length + 1 := by simp

theorem len_nil : ([] : List ℕ).length = 0 := rfl

theorem w_ext {a b : List ℕ} (h : a.length = b.length) (e : ∀ i, i < a.length → rd a i = rd b i) :
    a = b := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  have := e i h1
  simpa [rd, h1, h2] using this

theorem snoc_last {w : List ℕ} {x : ℕ} (hn : 0 < w.length) (hx : rd w (w.length - 1) = x) :
    w.dropLast ++ [x] = w := by
  have h1 : w ≠ [] := List.length_pos_iff.1 hn
  have h2 : rd w (w.length - 1) = w.getLast h1 := by
    have h3 : w.length - 1 < w.length := by omega
    simp [rd, List.getLast_eq_getElem, List.getD, List.getElem?_eq_getElem h3]
  rw [← hx, h2, List.dropLast_append_getLast]

theorem cons_tail {w : List ℕ} {x : ℕ} (hn : 0 < w.length) (hx : rd w 0 = x) :
    x :: w.tail = w := by
  cases w with
  | nil => exact absurd hn (Nat.lt_irrefl 0)
  | cons y w =>
    have h : y = x := hx
    rw [h, List.tail_cons]

namespace GBelow

variable {b x i : ℕ} {w : List ℕ}

theorem nil : GBelow b [] := fun _ h => absurd h List.not_mem_nil

theorem set (h : GBelow b w) (hx : x < b) : GBelow b (w.set i x) := fun y hy => by
  rcases List.mem_or_eq_of_mem_set hy with h1 | rfl
  · exact h _ h1
  · exact hx

theorem cons (h : GBelow b w) (hx : x < b) : GBelow b (x :: w) := fun y hy => by
  rcases List.mem_cons.1 hy with rfl | h1
  · exact hx
  · exact h _ h1

theorem snoc (h : GBelow b w) (hx : x < b) : GBelow b (w ++ [x]) := fun y hy => by
  rcases List.mem_append.1 hy with h1 | h1
  · exact h _ h1
  · rw [List.mem_singleton.1 h1]
    exact hx

theorem dropLast (h : GBelow b w) : GBelow b w.dropLast := fun _ hy =>
  h _ (List.dropLast_subset _ hy)

theorem tail (h : GBelow b w) : GBelow b w.tail := fun _ hy => h _ (List.mem_of_mem_tail hy)

theorem reverse (h : GBelow b w) : GBelow b w.reverse := fun _ hy => h _ (List.mem_reverse.1 hy)

theorem within {l t : ℕ} (h : GBelow b w) (hl : w.length ≤ l) (hb : b ≤ t) :
    w.length ≤ l ∧ ∀ x ∈ w, x < t := ⟨hl, fun x hx => (h x hx).trans_le hb⟩

end GBelow

open Lean Meta Elab Tactic

/-- The parts of the conjunctions among the hypotheses, with their proofs. -/
partial def hypParts : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    out := out ++ (← go d.toExpr ty)
  return out
where
  go (pf ty : Expr) : MetaM (Array (Expr × Expr)) := do
    match (← whnfR ty).getAppFnArgs with
    | (``And, #[a, b]) => return (← go (← mkAppM ``And.left #[pf]) a) ++
        (← go (← mkAppM ``And.right #[pf]) b)
    | _ => return #[(← whnfR ty, pf)]

/-- What is known of the digit or length `e`. -/
def wordFacts (parts : Array (Expr × Expr)) (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  match e.getAppFnArgs with
  | (``rdz, #[w, i]) => out := out.push (← mkAppM ``rdz_eq #[w, i])
  | (``rd, #[w, i]) =>
    match w.getAppFnArgs with
    | (``List.set, #[_, v, j, x]) => out := out.push (← mkAppM ``rd_set #[v, j, x, i])
    | (``List.cons, #[_, x, v]) => out := out.push (← mkAppM ``rd_cons #[x, v, i])
    | (``HAppend.hAppend, #[_, _, _, _, v, l]) =>
      if let (``List.cons, #[_, x, _]) := l.getAppFnArgs then
        out := out.push (← mkAppM ``rd_snoc #[v, x, i])
    | (``List.dropLast, #[_, v]) => out := out.push (← mkAppM ``rd_dropLast #[v, i])
    | (``List.tail, #[_, v]) => out := out.push (← mkAppM ``rd_tail #[v, i])
    | (``List.reverse, #[_, v]) => out := out.push (← mkAppM ``rd_reverse #[v, i])
    | (``List.nil, _) => out := out.push (← mkAppM ``rd_nil #[i])
    | _ =>
      for (ty, pf) in parts do
        match ty.getAppFnArgs with
        | (``GBelow, #[_, v]) => if v == w then out := out.push (← mkAppM ``rd_lt #[pf, i])
        | (``Eq, #[_, a, b]) =>
          if a == w || b == w then
            out := out.push (← mkCongrFun (← mkAppM ``congrArg #[mkConst ``rd, pf]) i)
        | _ => pure ()
  | (``List.length, #[t, w]) =>
    match w.getAppFnArgs with
    | (``List.set, #[_, v, j, x]) => out := out.push (← mkAppOptM ``List.length_set #[t, v, j, x])
    | (``List.cons, #[_, x, v]) => out := out.push (← mkAppOptM ``List.length_cons #[t, x, v])
    | (``HAppend.hAppend, #[_, _, _, _, v, l]) =>
      if let (``List.cons, #[_, x, _]) := l.getAppFnArgs then
        out := out.push (← mkAppM ``len_snoc #[v, x])
    | (``List.dropLast, #[_, v]) => out := out.push (← mkAppOptM ``List.length_dropLast #[t, v])
    | (``List.tail, #[_, v]) => out := out.push (← mkAppOptM ``List.length_tail #[t, v])
    | (``List.reverse, #[_, v]) => out := out.push (← mkAppOptM ``List.length_reverse #[t, v])
    | (``List.nil, _) => out := out.push (mkConst ``len_nil)
    | _ =>
      for (ty, pf) in parts do
        if let (``Eq, #[_, a, b]) := ty.getAppFnArgs then
          if a == w || b == w then
            out := out.push (← mkAppM ``congrArg #[← mkAppOptM ``List.length #[t], pf])
  | _ => pure ()
  return out

/-- The digits and lengths in the hypotheses and the goal. -/
def wordTerms (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let found ← IO.mkRef (#[] : Array Expr)
  let look (e : Expr) : MetaM Unit := do
    let e ← Core.betaReduce (← instantiateMVars e)
    for f in [``rd, ``rdz, ``List.length] do
      let mut todo := #[e]
      while !todo.isEmpty do
        let x := todo.back!
        todo := todo.pop
        if x.isAppOf f && !x.hasLooseBVars then
          unless (← found.get).contains x do found.modify (·.push x)
        match x with
        | .app a b => todo := (todo.push a).push b
        | .lam _ t b _ => todo := (todo.push t).push b
        | .forallE _ t b _ => todo := (todo.push t).push b
        | .mdata _ b => todo := todo.push b
        | .proj _ _ b => todo := todo.push b
        | _ => pure ()
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then look d.type
  look (← g.getType)
  found.get

/-- Adds what is known of every digit and length of a word that occurs. -/
elab "gwords" : tactic => do
  let mut seen : Array Expr := #[]
  for _ in [0:30] do
    let g ← getMainGoal
    let terms ← wordTerms g
    let new := terms.filter fun t => !seen.contains t
    if new.isEmpty then break
    let facts ← g.withContext do
      let parts ← hypParts
      let mut out := #[]
      let mut before := seen
      for t in new do
        out := out ++ (← wordFacts parts t)
        if let (``rd, #[w, i]) := t.getAppFnArgs then
          if w.isFVar then
            for s in before do
              if let (``rd, #[v, j]) := s.getAppFnArgs then
                if v == w then out := out.push (← mkAppM ``rd_congr #[w, i, j])
        before := before.push t
      out.mapM fun pf => return (← inferType pf, pf)
    seen := seen ++ new
    let mut g := g
    for (ty, pf) in facts do
      g ← g.assert `fact (← g.withContext (Core.betaReduce ty)) pf
      g := (← g.intro1).2
    replaceMainGoal [g]

/-- Closes a bound that is among the hypotheses. -/
elab "gbelow_hyp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    for (ty, pf) in ← hypParts do
      if ty.isAppOf ``GBelow then
        if ← isDefEq ty goal then
          g.assign pf
          return
    throwError "no such bound"

/-- Proves that every digit of a word is below a base. -/
syntax "gbelow" : tactic

macro_rules
  | `(tactic| gbelow) => `(tactic| first
    | gbelow_hyp
    | exact GBelow.nil
    | (refine GBelow.set ?_ ?_ <;> [gbelow; (gwords; omega)])
    | (refine GBelow.cons ?_ ?_ <;> [gbelow; (gwords; omega)])
    | (refine GBelow.snoc ?_ ?_ <;> [gbelow; (gwords; omega)])
    | (refine GBelow.dropLast ?_; gbelow)
    | (refine GBelow.tail ?_; gbelow)
    | (refine GBelow.reverse ?_; gbelow))

/-- Puts the last digit of a word back. -/
macro "gsnoc" : tactic =>
  `(tactic| first
    | exact snoc_last (by gwords; omega) (by gwords; omega)
    | exact Eq.symm (snoc_last (by gwords; omega) (by gwords; omega)))

/-- Puts the first digit of a word back. -/
macro "gcons" : tactic =>
  `(tactic| first
    | exact cons_tail (by gwords; omega) (by gwords; omega)
    | exact Eq.symm (cons_tail (by gwords; omega) (by gwords; omega)))

/-- Proves that two words are equal: as they are, by the last or first digit, or digit by digit. -/
macro "gwext" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [List.dropLast_concat]; done)
    | (simp only [List.dropLast_concat]; gsnoc)
    | gsnoc
    | gcons
    | (simp only [List.tail_cons]; gcons)
    | (refine w_ext ?_ ?_ <;> [skip; intro i hi] <;> (gwords; omega)))

/-- Linear arithmetic, with what is known of the words when it is needed. -/
macro "gom" : tactic => `(tactic| first | omega | (gwords; omega))

/-- Bounds the lengths and digits of a list of words. -/
macro "gwithin" : tactic =>
  `(tactic| repeat (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨GBelow.within (by gbelow_hyp) (by omega) (by omega), ?_⟩))

/-- Proves a conjunction of bounds and conditions on digits. -/
macro "gwd" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> first | trivial | gbelow | (gwords; omega)))

example (w : List ℕ) (l n : ℕ) (h : w.length = n ∧ GBelow 2 w ∧ l + 1 < n ∧ rd w l = 0) :
    w = (w.set l 1).set l 0 := by gwext

example (w : List ℕ) (l n : ℕ) (h : w.length = n ∧ GBelow 2 w ∧ l + 1 < n ∧ ¬rd w l = 0) :
    (w.set l 0).length = n ∧ GBelow 2 (w.set l 0) ∧ rd (w.set l 0) (l + 1) = rd w (l + 1) ∧
      rd w l = 1 := by gwd

example (w u : List ℕ) (x n : ℕ) (h : w.length = n ∧ GBelow 3 w ∧ x < 3) (e : 2 = 2 ∧ u = w ++ [x]) :
    u.dropLast = w ∧ rd u n = x := ⟨by gwext, by gwords; omega⟩

end ArchytasZX
