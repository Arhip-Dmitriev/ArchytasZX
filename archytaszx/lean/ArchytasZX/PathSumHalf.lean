/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumPins

/-!
# Half-coefficient variables of a path sum summed together

`hhsS U s` drops the keys of `U` from the path and their terms from the phase, and adds each
key's quotient as a constraint; `hhs_sound`: the value is that with the constant times
`2 ^ U.keys.length` when `hhsOK M U s` holds.
-/

namespace ArchytasZX
namespace PSem

/-- The terms with a key of `U`. -/
def hhsE (U : RenT) (s : Data) : Poly := s.phase.filter fun t => t.1.any U.has

/-- The keys of `U` summed, each one's quotient a constraint. -/
def hhsS (U : RenT) (s : Data) : Data :=
  { path := s.path.filter fun v => !U.has v
    phase := s.phase.filter fun t => !t.1.any U.has
    cons := (U.keys.map fun y => quot y (hhsE U s)) ++ s.cons
    rows := s.rows }

/-- Whether every key of `U` is one path variable in no constraint or row, and every term with a
key has one key and coefficient `M / 2`. -/
def hhsOK (M : ℕ) (U : RenT) (s : Data) : Bool :=
  decide (0 < M) && incB U.keys && decide (sortB Nat.ble (s.path.filter U.has) = U.keys) &&
    ((hhsE U s).all fun t => (2 * t.2).beq M && (t.1.filter U.has).length.beq 1) &&
    ((s.cons ++ s.rows).all fun q => q.all fun m => m.all fun v => !U.has v)

/-- `s` with the variables `ys` summed. -/
def hhF (ys : List ℕ) (s : Data) : Data :=
  { path := s.path
    phase := s.phase.filter fun t => decide (∀ y ∈ ys, y ∉ t.1)
    cons := (ys.map fun y => quot y s.phase) ++ s.cons
    rows := s.rows }

theorem quot_filter_mem (y : ℕ) (p : Mono × ℕ → Bool) (P : Poly)
    (h : ∀ t ∈ P, y ∈ t.1 → p t = true) : quot y (P.filter p) = quot y P := by
  unfold quot yTerms
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro t ht
  by_cases hy : y ∈ t.1
  · simp [hy, h t ht hy]
  · simp [hy]

theorem hhF_sound (M : ℕ) (hM : 0 < M) (s : Data) : ∀ (ys : List ℕ) (c : ℂ) (τ : ℕ → ZMod 2),
    ys.Nodup →
    (∀ t ∈ s.phase, ∀ y ∈ ys, y ∈ t.1 → 2 * t.2 = M ∧ ∀ z ∈ ys, z ∈ t.1 → z = y) →
    (∀ y ∈ ys, y ∉ fvars (s.cons ++ s.rows)) →
    bsum ys (summand M c s) τ = summand M (2 ^ ys.length * c) (hhF ys s) τ
  | [], c, τ, _, _, _ => by
    have h : hhF [] s = s := by cases s; simp [hhF]
    rw [h]; simp [bsum]
  | y :: ys, c, τ, hnd, hP, hC => by
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.1 hnd
    have ih := fun ρ => hhF_sound M hM s ys c ρ hnd'
      (fun t ht z hz hzt => ⟨(hP t ht z (List.mem_cons_of_mem _ hz) hzt).1,
        fun w hw hwt => (hP t ht z (List.mem_cons_of_mem _ hz) hzt).2 w
          (List.mem_cons_of_mem _ hw) hwt⟩)
      (fun z hz => hC z (List.mem_cons_of_mem _ hz))
    have hq : quot y (hhF ys s).phase = quot y s.phase := by
      apply quot_filter_mem
      intro t ht hyt
      refine decide_eq_true fun z hz hzt => ?_
      have := (hP t ht y List.mem_cons_self hyt).2 z (List.mem_cons_of_mem _ hz) hzt
      exact hy (this ▸ hz)
    have hok : hhConsOK M { hhF ys s with path := [y] } = true := by
      simp only [hhConsOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      refine ⟨⟨⟨hM, by simp⟩, ?_⟩, ?_⟩
      · refine List.all_eq_true.2 fun t ht => decide_eq_true ?_
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        exact (hP t (List.mem_filter.1 h1).1 y List.mem_cons_self (of_decide_eq_true h2)).1
      · intro hm
        obtain ⟨q, hq1, hq2⟩ := List.mem_flatMap.1 hm
        obtain ⟨m, hm1, hm2⟩ := List.mem_flatMap.1 hq2
        rcases List.mem_append.1 hq1 with h | h
        · rcases List.mem_append.1 h with h | h
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
            obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm1
            obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
            have hyt : y ∈ t.1 := (List.mem_filter.1 hm2).1
            have := (hP t ht1 y List.mem_cons_self hyt).2 z (List.mem_cons_of_mem _ hz)
              (of_decide_eq_true ht2)
            exact hy (this ▸ hz)
          · exact hC y List.mem_cons_self (List.mem_flatMap.2
              ⟨q, List.mem_append_left _ h, List.mem_flatMap.2 ⟨m, hm1, hm2⟩⟩)
        · exact hC y List.mem_cons_self (List.mem_flatMap.2
            ⟨q, List.mem_append_right _ h, List.mem_flatMap.2 ⟨m, hm1, hm2⟩⟩)
    have key := hhCons_sound M (2 ^ ys.length * c) { hhF ys s with path := [y] } τ hok
    have hr : rest y (hhF ys s).phase = (hhF (y :: ys) s).phase := by
      simp only [rest, hhF]
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      by_cases h : y ∈ t.1 <;> simp [h]
    calc bsum (y :: ys) (summand M c s) τ
        = val M (2 ^ ys.length * c) { hhF ys s with path := [y] } τ := by
          simp only [bsum, val, ih]; rfl
      _ = summand M (2 * (2 ^ ys.length * c)) (hhConsS { hhF ys s with path := [y] }) τ := key
      _ = summand M (2 ^ (y :: ys).length * c) (hhF (y :: ys) s) τ := by
          have e : 2 * (2 ^ ys.length * c) = 2 ^ (y :: ys).length * c := by
            rw [List.length_cons, pow_succ]; ring
          rw [e]
          unfold summand
          simp only [hhConsS, hr, hq]
          rfl

theorem hhs_sound (M : ℕ) (c : ℂ) (U : RenT) (s : Data) (σ : ℕ → ZMod 2)
    (h : hhsOK M U s = true) : val M c s σ = val M (2 ^ U.keys.length * c) (hhsS U s) σ := by
  simp only [hhsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hM, hinc⟩, hpath⟩, hE⟩, hC⟩ := h
  have hperm : (s.path.filter U.has).Perm U.keys := by
    rw [← hpath]; exact (sortB_perm _ _).symm
  have hhas : ∀ x, U.has x = true ↔ x ∈ U.keys := fun x =>
    ⟨RenT.mem_keys x U, fun hx => (List.mem_filter.1 (hperm.mem_iff.2 hx)).2⟩
  have hany : ∀ t : Mono × ℕ, t.1.any U.has = true ↔ ∃ y ∈ U.keys, y ∈ t.1 := fun t => by
    rw [List.any_eq_true]
    exact ⟨fun ⟨y, a, b⟩ => ⟨y, (hhas y).1 b, a⟩, fun ⟨y, a, b⟩ => ⟨y, b, (hhas y).2 a⟩⟩
  have hP : ∀ t ∈ s.phase, ∀ y ∈ U.keys, y ∈ t.1 →
      2 * t.2 = M ∧ ∀ z ∈ U.keys, z ∈ t.1 → z = y := by
    intro t ht y hy hyt
    have := List.all_eq_true.1 hE t (List.mem_filter.2 ⟨ht, (hany t).2 ⟨y, hy, hyt⟩⟩)
    simp only [Bool.and_eq_true] at this
    refine ⟨Nat.eq_of_beq_eq_true this.1, fun z hz hzt => ?_⟩
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true this.2)
    have h1 : z ∈ t.1.filter U.has := List.mem_filter.2 ⟨hzt, (hhas z).2 hz⟩
    have h2 : y ∈ t.1.filter U.has := List.mem_filter.2 ⟨hyt, (hhas y).2 hy⟩
    rw [ha, List.mem_singleton] at h1 h2
    rw [h1, h2]
  have hC' : ∀ y ∈ U.keys, y ∉ fvars (s.cons ++ s.rows) := by
    intro y hy hm
    obtain ⟨q, hq, hq2⟩ := List.mem_flatMap.1 hm
    obtain ⟨m, hm1, hm2⟩ := List.mem_flatMap.1 hq2
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hC q hq) m hm1) y hm2
    rw [(hhas y).2 hy] at this
    cases this
  unfold val
  have hp : s.path.Perm ((s.path.filter fun v => !U.has v) ++ U.keys) :=
    ((List.perm_append_comm).trans (List.filter_append_perm _ _)).symm.trans
      (hperm.append_left _)
  rw [bsum_perm _ hp, bsum_append]
  apply bsum_congr
  intro τ
  rw [hhF_sound M hM s U.keys c τ (incB_nodup _ hinc).1 hP hC']
  have e1 : (hhF U.keys s).phase = (hhsS U s).phase := by
    simp only [hhF, hhsS]
    apply List.filter_congr
    intro t _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, hany]
    exact ⟨fun H ⟨y, a, b⟩ => H y a b, fun H y a b => H ⟨y, a, b⟩⟩
  have e2 : (hhF U.keys s).cons = (hhsS U s).cons := by
    simp only [hhF, hhsS]
    congr 1
    apply List.map_congr_left
    intro y hy
    exact (quot_filter_mem y _ _ fun t _ hyt => (hany t).2 ⟨y, hy, hyt⟩).symm
  unfold summand
  rw [e1, e2]
  rfl

end PSem
end ArchytasZX
