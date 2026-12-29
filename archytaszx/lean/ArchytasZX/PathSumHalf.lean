/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumPinBlocks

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

/-! ## The quotients by one sort -/

/-- The terms with a key of `U`, each as its key and its other variables, sorted by key. -/
def keyed (U : RenT) (s : Data) : List (ℕ × Mono) :=
  sortB (fun a b => a.1.ble b.1)
    ((hhsE U s).map fun t => ((t.1.filter U.has).headD 0, t.1.filter fun v => !U.has v))

/-- For each of `ys` in turn the leading run of `P` with that key. -/
def runsOf : List ℕ → List (ℕ × Mono) → List F2
  | [], _ => []
  | y :: ys, P => (P.takeWhile fun a => a.1.beq y).map Prod.snd ::
      runsOf ys (P.dropWhile fun a => a.1.beq y)

/-- What `runsOf ys` leaves of `P`. -/
def runsEnd : List ℕ → List (ℕ × Mono) → List (ℕ × Mono)
  | [], P => P
  | _ :: _, [] => []
  | y :: ys, P => runsEnd ys (P.dropWhile fun a => a.1.beq y)

/-- `hhsS` with the quotients read off `keyed`. -/
def hhsF (U : RenT) (s : Data) : Data :=
  { path := s.path.filter fun v => !U.has v
    phase := s.phase.filter fun t => !t.1.any U.has
    cons := runsOf U.keys (keyed U s) ++ s.cons
    rows := s.rows }

/-- The key check of `hhsOK`. -/
def hhsK (M : ℕ) (U : RenT) (s : Data) : Bool :=
  decide (0 < M) && incB U.keys && decide (sortB Nat.ble (s.path.filter U.has) = U.keys)

/-- The phase check of `hhsOK`. -/
def hhsP (M : ℕ) (U : RenT) (s : Data) : Bool :=
  (hhsE U s).all fun t => (2 * t.2).beq M && (t.1.filter U.has).length.beq 1

/-- The constraint check of `hhsOK`. -/
def hhsC (U : RenT) (s : Data) : Bool :=
  (s.cons ++ s.rows).all fun q => q.all fun m => m.all fun v => !U.has v

/-- `hhsOK`, and every term of `keyed` is in the run of a key. -/
def hhsFOK (M : ℕ) (U : RenT) (s : Data) : Bool :=
  hhsOK M U s && (runsEnd U.keys (keyed U s)).isEmpty

/-- `hhsFOK` in four checks. -/
theorem hhsFOK_of {M : ℕ} {U : RenT} {s : Data} (h1 : hhsK M U s = true)
    (h2 : hhsP M U s = true) (h3 : hhsC U s = true)
    (h4 : (runsEnd U.keys (keyed U s)).isEmpty = true) : hhsFOK M U s = true :=
  Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, h2⟩, h3⟩, h4⟩

/-- `PinsB` by the masks of the whole path and of all constraints. -/
theorem PinsB.of_masks {T : RenT} {s : Data} (b : ℕ) (h1 : T.ord 0 b = true)
    (h2 : ((pathMask T s.path).beq T.mask && (pathCount T s.path).beq T.size) = true)
    (h3 : (consMask T s.cons).beq T.mask = true) : PinsB T s := by
  rw [Bool.and_eq_true] at h2
  refine .of b (pathB_self T s.path) (consB_self T s.cons) ?_
  rw [h1, Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2, Nat.eq_of_beq_eq_true h3]
  simp

theorem runsEnd_cons (y : ℕ) (ys : List ℕ) (P : List (ℕ × Mono)) :
    runsEnd (y :: ys) P = [] → runsEnd ys (P.dropWhile fun a => a.1.beq y) = [] := by
  cases P with
  | nil => intro _; cases ys <;> rfl
  | cons a P => exact id

theorem mem_takeWhile_key {α : Type} {p : α → Bool} {a : α} : ∀ {l : List α},
    a ∈ l.takeWhile p → p a = true
  | b :: l, h => by
    rw [List.takeWhile_cons] at h
    split_ifs at h with hb
    · rcases List.mem_cons.1 h with rfl | h
      · exact hb
      · exact mem_takeWhile_key h
    · cases h

theorem runsEnd_mem : ∀ (ys : List ℕ) (P : List (ℕ × Mono)), runsEnd ys P = [] →
    ∀ a ∈ P, a.1 ∈ ys
  | [], P, h, a, ha => by
    rw [runsEnd] at h
    rw [h] at ha; cases ha
  | y :: ys, P, h, a, ha => by
    have ih := runsEnd_mem ys _ (runsEnd_cons y ys P h)
    rw [← List.takeWhile_append_dropWhile (p := fun a : ℕ × Mono => a.1.beq y) (l := P)] at ha
    rcases List.mem_append.1 ha with h1 | h1
    · have h2 := mem_takeWhile_key h1
      rw [Nat.eq_of_beq_eq_true h2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih a h1)

theorem runsOf_eq : ∀ (ys : List ℕ) (P : List (ℕ × Mono)), ys.Nodup → runsEnd ys P = [] →
    runsOf ys P = ys.map fun y => (P.filter fun a => a.1.beq y).map Prod.snd
  | [], _, _, _ => rfl
  | y :: ys, P, hnd, h => by
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.1 hnd
    have h' := runsEnd_cons y ys P h
    have hB := runsEnd_mem ys _ h'
    have e := List.takeWhile_append_dropWhile (p := fun a : ℕ × Mono => a.1.beq y) (l := P)
    have hA : ∀ a ∈ P.takeWhile (fun a => a.1.beq y), a.1 = y := fun a ha =>
      Nat.eq_of_beq_eq_true (mem_takeWhile_key (p := fun a : ℕ × Mono => a.1.beq y) ha)
    rw [runsOf, runsOf_eq ys _ hnd' h', List.map_cons]
    congr 1
    · conv_rhs => rw [← e, List.filter_append]
      rw [List.filter_eq_self.2 fun a ha => by rw [hA a ha]; exact Nat.beq_refl y,
        List.filter_eq_nil_iff.2 fun a ha hb => hy (by
          have h1 : a.1 = y := Nat.eq_of_beq_eq_true hb
          rw [← h1]; exact hB a ha),
        List.append_nil]
    · apply List.map_congr_left
      intro z hz
      have hz0 : (P.takeWhile fun a => a.1.beq y).filter (fun a => a.1.beq z) = [] :=
        List.filter_eq_nil_iff.2 fun a ha hb => hy (by
          have h1 : a.1 = z := Nat.eq_of_beq_eq_true hb
          rw [← hA a ha, h1]; exact hz)
      conv_rhs => rw [← e, List.filter_append, hz0, List.nil_append]

theorem hhsF_sound (M : ℕ) (c : ℂ) (U : RenT) (s : Data) (σ : ℕ → ZMod 2)
    (h : hhsFOK M U s = true) : val M c s σ = val M (2 ^ U.keys.length * c) (hhsF U s) σ := by
  obtain ⟨h, hend⟩ := Bool.and_eq_true_iff.1 h
  rw [hhs_sound M c U s σ h]
  simp only [hhsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hinc⟩, hpath⟩, hE⟩, _⟩ := h
  have hperm : (s.path.filter U.has).Perm U.keys := by
    rw [← hpath]; exact (sortB_perm _ _).symm
  have hkey : ∀ y ∈ U.keys, U.has y = true := fun y hy =>
    (List.mem_filter.1 (hperm.mem_iff.2 hy)).2
  have one : ∀ t ∈ hhsE U s, ∃ a, t.1.filter U.has = [a] := fun t ht => by
    have := List.all_eq_true.1 hE t ht
    simp only [Bool.and_eq_true] at this
    exact List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true this.2)
  have hq : ∀ y ∈ U.keys, (((keyed U s).filter fun a => a.1.beq y).map Prod.snd).Perm
      (quot y (hhsE U s)) := by
    intro y hy
    have hp := ((sortB_perm (fun a b : ℕ × Mono => a.1.ble b.1) ((hhsE U s).map fun t =>
      ((t.1.filter U.has).headD 0, t.1.filter fun v => !U.has v))).filter
        fun a => a.1.beq y).map Prod.snd
    refine hp.trans (List.Perm.of_eq ?_)
    rw [List.filter_map, List.map_map]
    unfold quot yTerms
    have e1 : (hhsE U s).filter ((fun a : ℕ × Mono => a.1.beq y) ∘ fun t =>
        ((t.1.filter U.has).headD 0, t.1.filter fun v => !U.has v)) =
        (hhsE U s).filter fun t => decide (y ∈ t.1) := by
      apply List.filter_congr
      intro t ht
      obtain ⟨a, ha⟩ := one t ht
      have hm : y ∈ t.1 ↔ y = a := by
        rw [← List.mem_singleton, ← ha, List.mem_filter]
        exact ⟨fun h => ⟨h, hkey y hy⟩, fun h => h.1⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hm]
      simp only [Function.comp, ha, List.headD_cons, Nat.beq_eq]
      exact eq_comm
    rw [e1]
    apply List.map_congr_left
    intro t ht
    obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
    obtain ⟨a, ha⟩ := one t ht1
    have hya : y = a := by
      rw [← List.mem_singleton, ← ha, List.mem_filter]
      exact ⟨of_decide_eq_true ht2, hkey y hy⟩
    apply List.filter_congr
    intro v hv
    have hva : U.has v = true ↔ v = y := by
      have hm : v ∈ t.1.filter U.has ↔ v = a := by rw [ha, List.mem_singleton]
      rw [hya, ← hm, List.mem_filter]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, hva, bne_iff_ne]
  have hc := runsOf_eq U.keys (keyed U s) (incB_nodup _ hinc).1 (List.isEmpty_iff.1 hend)
  unfold val
  apply bsum_congr
  intro τ
  have key : (∀ q ∈ (hhsS U s).cons ++ (hhsS U s).rows, fz τ q = 0) ↔
      ∀ q ∈ (hhsF U s).cons ++ (hhsF U s).rows, fz τ q = 0 := by
    simp only [hhsS, hhsF, hc, List.mem_append, List.mem_map, or_imp, forall_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr_left fun _ => and_congr_left fun _ => forall₂_congr fun y hy => ?_
    rw [fz_perm τ (hq y hy)]
  unfold summand
  rw [if_congr key rfl rfl]
  rfl

end PSem
end ArchytasZX
