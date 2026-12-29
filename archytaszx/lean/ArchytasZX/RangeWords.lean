/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeWord

/-!
# The words of one length

`wordsOf b k` lists the words of `k` digits below `b`; `mem_wordsOf` splits a word index at a
number into its values.
-/

namespace ArchytasZX

/-- The words of `k` digits below `b`, in lexicographic order. -/
def wordsOf (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range b).flatMap fun x => (wordsOf b k).map (x :: ·)

theorem mem_wordsOf {b : ℕ} : ∀ {k : ℕ} {w : List ℕ}, w.length = k → GBelow b w → w ∈ wordsOf b k
  | 0, w, h, _ => by
    rw [List.length_eq_zero_iff.1 h]
    exact List.mem_singleton.2 rfl
  | k + 1, [], h, _ => by simp at h
  | k + 1, x :: w, h, hb => by
    refine List.mem_flatMap.2 ⟨x, List.mem_range.2 (hb x (List.mem_cons_self ..)), ?_⟩
    exact List.mem_map.2 ⟨w, mem_wordsOf (Nat.succ.inj h) hb.tail, rfl⟩

example (y : List ℕ) (h : y.length = 1 ∧ GBelow 2 y) : y = [0] ∨ y = [1] := by
  have e := mem_wordsOf (b := 2) (k := 1) (w := y) (by gom) (by gwd)
  rw [show wordsOf 2 1 = [[0], [1]] from rfl] at e
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using e

end ArchytasZX
