/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadRange
import ArchytasZX.ReadSym

/-!
# Scalars of texts with general boxes

`GSrc.Scaled` from a test on the scalar as written: `P` holds the names that are at least 1.
-/

namespace ArchytasZX.ReadG

open Read

theorem pos_of {P : List ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ p ∈ ps, P.any (Nat.beq p.1) = true → 0 < p.2) : Pos P ps := by
  intro c v hc hv
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.1 hv
  exact h (c, v) (by simp) hc

theorem scaled_one {G : GSrc} {P : List ℕ} {ps : List (ℕ × ℕ)} {e f : Ex} {s : ℂ}
    (h : G.scal = [e]) (hP : Pos P ps) (hs : e.safeV P 0 = true) (hf : e.put ps 0 = some f)
    (hv : totL [f] [] = 1 * s) : G.Line ps s := by
  refine ⟨[f], ?_, ?_⟩
  · rw [h]
    simp only [all, Ex.close, hf, Option.filter, Ex.safe_put hP e f hs hf, ite_true, Option.bind_some,
      Option.map_some]
  · simpa [totL] using hv.symm

theorem scaled_none {G : GSrc} {ps : List (ℕ × ℕ)} (h : G.scal = []) : G.Line ps 1 :=
  ⟨[], by rw [h]; rfl, by simp⟩

theorem GSrc.Line.scaled {G : GSrc} {ps : List (ℕ × ℕ)} {s : ℂ} (h : G.Line ps s)
    (hc : G.cops = []) : G.Scaled ps s :=
  ⟨s, 1, h, by rw [hc]; rfl, (mul_one s).symm⟩

theorem copied_nil {ps : List (ℕ × ℕ)} : Copied ps [] 1 := rfl

theorem copied_cons {P : List ℕ} {ps : List (ℕ × ℕ)} {c : Cop} {r : List Cop} {f : Ex} {s v : ℂ}
    {n : ℕ} (hP : Pos P ps) (hs : c.e.safeV P 0 = true) (hf : c.e.put ps 0 = some f)
    (hv : totL [f] [] = 1 * s) (hn : c.copies (env ps) = n) (hr : Copied ps r v) :
    Copied ps (c :: r) (s ^ n * v) := by
  refine ⟨f, v, ?_, hr, ?_⟩
  · simp only [Ex.close, hf, Option.filter, Ex.safe_put hP c.e f hs hf, ite_true]
  · rw [hn, show s = f.val (fun _ => 0) by simpa [totL] using hv.symm]

end ArchytasZX.ReadG
