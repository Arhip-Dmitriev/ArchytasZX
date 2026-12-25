/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumChain

/-!
# Constraints `x + p` of a path sum substituted together

`pinsS T s` renames each key of the table `T` to its root in one pass and drops the keys from the
path and the constraints that become `[v] + [v]`; `pins_sound`: the value is unchanged when
`pinsOK T s` holds.
-/

namespace ArchytasZX
namespace PSem

/-- A search tree of renamed variables: key, root and positive rank. -/
inductive RenT where
  | leaf : RenT
  | node (l : RenT) (k v n : ℕ) (r : RenT) : RenT

/-- The root of `x`, `x` itself when it is no key. -/
def RenT.root (x : ℕ) : RenT → ℕ
  | .leaf => x
  | .node l k v _ r => bif x.blt k then l.root x else bif k.blt x then r.root x else v

/-- The rank of `x`, `0` when it is no key. -/
def RenT.rank (x : ℕ) : RenT → ℕ
  | .leaf => 0
  | .node l k _ n r => bif x.blt k then l.rank x else bif k.blt x then r.rank x else n

/-- The keys in order. -/
def RenT.keys : RenT → List ℕ
  | .leaf => []
  | .node l k _ _ r => l.keys ++ k :: r.keys

/-- Whether `x` has a positive rank. -/
def RenT.has (T : RenT) (x : ℕ) : Bool := Nat.blt 0 (T.rank x)

theorem blt_of {a b : ℕ} (h : a < b) : a.blt b = true := by rw [Nat.blt_eq]; exact h

theorem of_blt {a b : ℕ} (h : a.blt b = true) : a < b := by rwa [Nat.blt_eq] at h

theorem RenT.mem_keys (x : ℕ) : ∀ T : RenT, T.has x = true → x ∈ T.keys
  | .leaf, h => by simp [RenT.has, RenT.rank] at h
  | .node l k v n r, h => by
    simp only [RenT.keys, List.mem_append, List.mem_cons]
    simp only [RenT.has, RenT.rank] at h
    cases h1 : x.blt k with
    | true => rw [h1] at h; exact Or.inl (RenT.mem_keys x l h)
    | false =>
      cases h2 : k.blt x with
      | true => rw [h1, h2] at h; exact Or.inr (Or.inr (RenT.mem_keys x r h))
      | false =>
        have a1 : ¬ x < k := fun q => by rw [blt_of q] at h1; cases h1
        have a2 : ¬ k < x := fun q => by rw [blt_of q] at h2; cases h2
        exact Or.inr (Or.inl (by omega))

/-- The key a constraint `[a] + [b]` holds to a variable of the same root and lower rank. -/
def pinKey (T : RenT) : F2 → List ℕ
  | [[a], [b]] =>
    bif (T.root a).beq (T.root b) then
      bif (T.rank b).blt (T.rank a) then [a] else bif (T.rank a).blt (T.rank b) then [b] else []
    else []
  | _ => []

/-- Whether a constraint is `[a] + [a]`. -/
def pinTriv : F2 → Bool
  | [[a], [b]] => a.beq b
  | _ => false

/-- Whether a list increases strictly. -/
def incB : List ℕ → Bool
  | a :: b :: l => a.blt b && incB (b :: l)
  | _ => true

/-- Whether every key of `T` is one path variable, is held by a constraint to a variable of the
same root and lower rank, and every root is its own root when it is no key. -/
def pinsOK (T : RenT) (s : Data) : Bool :=
  incB T.keys && decide (sortB Nat.ble (s.path.filter T.has) = T.keys) &&
    decide (squash (sortB Nat.ble (s.cons.flatMap (pinKey T))) = T.keys)

/-- The keys of `T` renamed to their roots throughout and dropped from the path. -/
def pinsS (T : RenT) (s : Data) : Data :=
  { path := s.path.filter fun v => !T.has v,
    phase := s.phase.map fun t => (t.1.map fun v => T.root v, t.2),
    cons := (s.cons.map fun q => q.map fun m => m.map fun v => T.root v).filter fun q => !pinTriv q,
    rows := s.rows.map fun q => q.map fun m => m.map fun v => T.root v }

theorem incB_nodup : ∀ l : List ℕ, incB l = true → l.Nodup ∧ ∀ a ∈ l.head?, ∀ x ∈ l.tail, a < x
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    simp only [incB, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hn, hb⟩ := incB_nodup (b :: l) h.2
    have hlt : ∀ x ∈ b :: l, a < x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact lt_trans h.1 (hb b (by simp) x (by simpa using hx))
    refine ⟨List.nodup_cons.2 ⟨fun q => lt_irrefl _ (hlt a q), hn⟩, ?_⟩
    intro y hy x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hlt x (by simpa using hx)

theorem mem_squash (x : ℕ) : ∀ l : List ℕ, x ∈ squash l → x ∈ l
  | [], h => h
  | [_], h => h
  | a :: b :: l, h => by
    rw [squash] at h
    split_ifs at h with e
    · exact List.mem_cons_of_mem _ (mem_squash x (b :: l) h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_squash x (b :: l) h)

theorem root_of_not_has (x : ℕ) : ∀ T : RenT, x ∉ T.keys → T.root x = x
  | .leaf, _ => rfl
  | .node l k v n r, h => by
    simp only [RenT.keys, List.mem_append, List.mem_cons, not_or] at h
    simp only [RenT.root]
    cases h1 : x.blt k with
    | true => exact root_of_not_has x l h.1
    | false =>
      cases h2 : k.blt x with
      | true => exact root_of_not_has x r h.2.2
      | false =>
        have a1 : ¬ x < k := fun q => by rw [blt_of q] at h1; cases h1
        have a2 : ¬ k < x := fun q => by rw [blt_of q] at h2; cases h2
        exact absurd (by omega) h.2.1

/-- A sum over `K` whose summand vanishes unless the variables of `K` take the values `v`. -/
theorem bsum_collapse (f : (ℕ → ZMod 2) → ℂ) (v : ℕ → ZMod 2) :
    ∀ (K : List ℕ) (τ : ℕ → ZMod 2), K.Nodup →
      (∀ ρ, f ρ ≠ 0 → (∀ y, y ∉ K → ρ y = τ y) → ∀ x ∈ K, ρ x = v x) →
      bsum K f τ = f fun y => if y ∈ K then v y else τ y
  | [], τ, _, _ => by simp [bsum]
  | k :: K, τ, hn, h => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.1 hn
    have ih : ∀ w, bsum K f (Function.update τ k w) =
        f fun y => if y ∈ K then v y else Function.update τ k w y := by
      intro w
      refine bsum_collapse f v K _ hn fun ρ h0 ho x hx => ?_
      refine h ρ h0 (fun y hy => ?_) x (List.mem_cons_of_mem _ hx)
      rw [List.mem_cons, not_or] at hy
      rw [ho y hy.2, Function.update_of_ne hy.1]
    have good : (fun y => if y ∈ K then v y else Function.update τ k (v k) y) =
        fun y => if y ∈ k :: K then v y else τ y := by
      funext y
      by_cases hy : y ∈ K
      · rw [ite_eq_left hy, ite_eq_left (List.mem_cons_of_mem _ hy)]
      · rw [ite_eq_right hy]
        by_cases e : y = k
        · subst e; rw [Function.update_self, ite_eq_left List.mem_cons_self]
        · rw [Function.update_of_ne e, ite_eq_right (by simp [e, hy])]
    have bad : ∀ w, w ≠ v k → f (fun y => if y ∈ K then v y else Function.update τ k w y) = 0 := by
      intro w hw
      by_contra h0
      have := h _ h0 (fun y hy => ?_) k List.mem_cons_self
      · simp only [ite_eq_right hk, Function.update_self] at this
        exact hw this
      · rw [List.mem_cons, not_or] at hy
        simp only [ite_eq_right hy.2, Function.update_of_ne hy.1]
    simp only [bsum]
    rw [ih 0, ih 1, ← good]
    rcases z2_cases (v k) with e | e
    · rw [bad 1 (by rw [e]; decide), add_zero, e]
    · rw [bad 0 (by rw [e]; decide), zero_add, e]

theorem mz_ren (g : ℕ → ℕ) (τ : ℕ → ZMod 2) (m : Mono) :
    mz τ (m.map g) = mz (fun y => τ (g y)) m := by
  simp [mz, List.map_map, Function.comp_def]

theorem fz_ren (g : ℕ → ℕ) (τ : ℕ → ZMod 2) (q : F2) :
    fz τ (q.map fun m => m.map g) = fz (fun y => τ (g y)) q := by
  simp [fz, List.map_map, Function.comp_def, mz_ren]

theorem pn_ren (g : ℕ → ℕ) (τ : ℕ → ZMod 2) (P : Poly) :
    pn τ (P.map fun t => (t.1.map g, t.2)) = pn (fun y => τ (g y)) P := by
  simp [pn, List.map_map, Function.comp_def, mz_ren]

theorem fz_pinTriv (τ : ℕ → ZMod 2) (q : F2) (h : pinTriv q = true) : fz τ q = 0 := by
  unfold pinTriv at h
  split at h
  · rename_i a b
    have e : a = b := Nat.eq_of_beq_eq_true h
    subst e
    simpa [fz, mz] using z2_add_self (τ a)
  · cases h

/-- A key given by `pinKey`: its partner in the constraint. -/
theorem pinKey_spec (T : RenT) (q : F2) (x : ℕ) (h : x ∈ pinKey T q) :
    ∃ p, T.rank p < T.rank x ∧ T.root x = T.root p ∧
      ∀ τ : ℕ → ZMod 2, fz τ q = 0 → τ x = τ p := by
  unfold pinKey at h
  split at h
  · rename_i a b
    cases e : (T.root a).beq (T.root b) with
    | false => rw [e] at h; simp at h
    | true =>
      have er := Nat.eq_of_beq_eq_true e
      rw [e] at h
      cases h1 : (T.rank b).blt (T.rank a) with
      | true =>
        rw [h1] at h
        simp only [Bool.cond_true, List.mem_singleton] at h
        subst h
        refine ⟨b, of_blt h1, er, fun τ h0 => ?_⟩
        exact z2_eq_of_add _ _ (by simpa [fz, mz] using h0)
      | false =>
        cases h2 : (T.rank a).blt (T.rank b) with
        | false => rw [h1, h2] at h; simp at h
        | true =>
          rw [h1, h2] at h
          simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton] at h
          subst h
          refine ⟨a, of_blt h2, er.symm, fun τ h0 => ?_⟩
          exact z2_eq_of_add _ _ (by simpa [fz, mz, add_comm] using h0)
  · simp at h

/-- The keys of `T` are the path's variables of positive rank, without repeats, and each is held
by a constraint. -/
structure PinsB (T : RenT) (s : Data) : Prop where
  nodup : (s.path.filter T.has).Nodup
  mem : ∀ x, x ∈ s.path.filter T.has ↔ x ∈ T.keys
  held : ∀ x ∈ T.keys, x ∈ s.cons.flatMap (pinKey T)

theorem PinsB.of_ok {T : RenT} {s : Data} (h : pinsOK T s = true) : PinsB T s := by
  simp only [pinsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hpath⟩, hcons⟩ := h
  refine ⟨(sortB_perm Nat.ble _).nodup_iff.1 (by rw [hpath]; exact (incB_nodup _ hinc).1),
    fun x => by rw [← hpath]; exact (sortB_perm _ _).mem_iff.symm, fun x hx => ?_⟩
  rw [← hcons] at hx
  exact (sortB_perm Nat.ble _).mem_iff.1 (mem_squash x _ hx)

theorem pinsB_sound (M : ℕ) (c : ℂ) (T : RenT) (s : Data) (σ : ℕ → ZMod 2)
    (h : PinsB T s) : val M c s σ = val M c (pinsS T s) σ := by
  obtain ⟨hnd, hK, hheld⟩ := h
  have hedge : ∀ x ∈ T.keys, ∃ p, T.rank p < T.rank x ∧ T.root x = T.root p ∧
      ∀ τ : ℕ → ZMod 2, (∀ q ∈ s.cons, fz τ q = 0) → τ x = τ p := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 (hheld x hx)
    obtain ⟨p, h1, h2, h3⟩ := pinKey_spec T q x hxq
    exact ⟨p, h1, h2, fun τ h0 => h3 τ (h0 q hq)⟩
  have hroot : ∀ n x, T.rank x = n → x ∈ T.keys → T.root x ∉ T.keys ∧
      ∀ τ : ℕ → ZMod 2, (∀ q ∈ s.cons, fz τ q = 0) → τ x = τ (T.root x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn hx
      obtain ⟨p, h1, h2, h3⟩ := hedge x hx
      by_cases hp : p ∈ T.keys
      · obtain ⟨a, b⟩ := ih _ (hn ▸ h1) p rfl hp
        rw [h2]
        exact ⟨a, fun τ h0 => (h3 τ h0).trans (b τ h0)⟩
      · rw [h2, root_of_not_has p T hp]
        exact ⟨hp, h3⟩
  unfold val
  have hp : s.path.Perm ((s.path.filter fun v => !T.has v) ++ s.path.filter T.has) :=
    ((List.perm_append_comm).trans (List.filter_append_perm _ _)).symm
  rw [bsum_perm _ hp, bsum_append]
  apply bsum_congr
  intro τ
  rw [bsum_collapse (summand M c s) (fun x => τ (T.root x)) _ τ hnd]
  · have hg : (fun y => if y ∈ s.path.filter T.has then τ (T.root y) else τ y) =
        fun y => τ (T.root y) := by
      funext y
      by_cases hy : y ∈ s.path.filter T.has
      · rw [ite_eq_left hy]
      · rw [ite_eq_right hy, root_of_not_has y T fun q => hy ((hK y).2 q)]
    rw [hg]
    unfold summand pinsS
    dsimp only
    rw [pn_ren]
    have hc : (∀ q ∈ s.cons ++ s.rows, fz (fun y => τ (T.root y)) q = 0) ↔
        (∀ q ∈ ((s.cons.map fun q => q.map fun m => m.map fun v => T.root v).filter
          fun q => !pinTriv q) ++ (s.rows.map fun q => q.map fun m => m.map fun v => T.root v),
          fz τ q = 0) := by
      simp only [List.mem_append, List.mem_filter, List.mem_map]
      constructor
      · rintro H q (⟨⟨r, hr, rfl⟩, _⟩ | ⟨r, hr, rfl⟩)
        · rw [fz_ren]; exact H r (Or.inl hr)
        · rw [fz_ren]; exact H r (Or.inr hr)
      · rintro H r (hr | hr)
        · rw [← fz_ren]
          by_cases ht : pinTriv (r.map fun m => m.map fun v => T.root v) = true
          · exact fz_pinTriv τ _ ht
          · exact H _ (Or.inl ⟨⟨r, hr, rfl⟩, by simpa using ht⟩)
        · rw [← fz_ren]; exact H _ (Or.inr ⟨r, hr, rfl⟩)
    simp only [hc]
  · intro ρ h0 ho x hx
    have hz : ∀ q ∈ s.cons, fz ρ q = 0 := by
      by_contra hne
      apply h0
      unfold summand
      rw [ite_eq_right fun H => hne fun q hq => H q (List.mem_append_left _ hq)]
    obtain ⟨a, b⟩ := hroot _ x rfl ((hK x).1 hx)
    rw [b ρ hz]
    exact ho _ fun q => a ((hK _).1 q)

theorem pins_sound (M : ℕ) (c : ℂ) (T : RenT) (s : Data) (σ : ℕ → ZMod 2)
    (h : pinsOK T s = true) : val M c s σ = val M c (pinsS T s) σ :=
  pinsB_sound M c T s σ (.of_ok h)

end PSem
end ArchytasZX
