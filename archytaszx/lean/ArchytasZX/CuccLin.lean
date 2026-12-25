/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.CuccFast
import ArchytasZX.BridgeRead

/-!
# Cuccaro instances from one pass over the labels

The labels of `cb n` are `68 k + r` for copy `k`, so that they are distinct, their number and the
place of each are facts for every `n` (`chI_mem`, `chI_nodup`, `intF_nodup`). `inst_lin`:
`inst_eval` with the relabelling `labF` read by one function and undone by another, checked at
each label once.
-/

namespace ArchytasZX.CuccInst

open ArchytasZX ArchytasZX.CuccChain ArchytasZX.CuccSpec ArchytasZX.DBridge ArchytasZX.KRec

theorem cellI_rng : ∀ c ∈ cellI, 74 ≤ c ∧ c < 136 := by decide

theorem cellI_nodup : cellI.Nodup := by decide

theorem chI_mem : ∀ (k x : ℕ), x ∈ chI k →
    (x % 68 < 2 ∧ x < 68 * k) ∨ (6 ≤ x % 68 ∧ 74 ≤ x ∧ x < 68 * k + 68)
  | 0, _, h => absurd h (by simp [chI])
  | k + 1, x, h => by
    simp only [chI, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (⟨c, hc, rfl⟩ | rfl | rfl) | h
    · have := cellI_rng c hc
      omega
    · omega
    · omega
    · have := chI_mem k x h
      omega

theorem chI_nodup : ∀ k, (chI k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [chI]
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨cellI_nodup.map fun _ _ h => by omega,
      by simp, fun x hx y hy e => ?_⟩, chI_nodup k, fun x hx y hy e => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have := cellI_rng c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega
    · subst e
      have h := chI_mem k x hy
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨c, hc, rfl⟩ | rfl | rfl
      · have := cellI_rng c hc
        omega
      · omega
      · omega

theorem chI_length : ∀ k, (chI k).length = 64 * k
  | 0 => rfl
  | k + 1 => by
    rw [chI, List.length_append, chI_length k, List.length_append, List.length_map]
    show 62 + 2 + 64 * k = _
    omega

theorem chI_low : ∀ k, 1 ≤ k → 0 ∈ chI k ∧ 1 ∈ chI k
  | 1, _ => by decide
  | k + 2, _ => by
    have := chI_low (k + 1) (by omega)
    rw [chI]
    exact ⟨List.mem_append_right _ this.1, List.mem_append_right _ this.2⟩

/-- The side conditions of `cb n` hold at every `n`. -/
theorem cbOK_all {n : ℕ} (hn : 1 ≤ n) : cbOK n = true := by
  simp only [cbOK, Bool.and_eq_true, decide_eq_true_eq, ch_int]
  refine ⟨⟨⟨⟨by rw [ch_nodes]; simp, (chI_low n hn).1⟩, (chI_low n hn).2⟩, chI_nodup n⟩, fun h => ?_⟩
  have := chI_mem n _ h
  omega

theorem intF_nodup (n : ℕ) : (intF n).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, (chI_nodup n).erase 1⟩
  have := chI_mem n _ (List.mem_of_mem_erase h)
  omega

theorem intF_length {n : ℕ} (hn : 1 ≤ n) : (intF n).length = 64 * n := by
  rw [intF, List.length_cons, List.length_erase_of_mem (chI_low n hn).2, chI_length]
  omega

/-- A label of `cb n`. -/
noncomputable def keyB (n x : ℕ) : Bool :=
  orK (Nat.beq x 0) (andK (Nat.ble 68 x) (Nat.blt x (Nat.add (Nat.mul 68 n) 68)))

/-- A summed label of `cb n`, among its labels. -/
noncomputable def intB (n x : ℕ) : Bool :=
  andK (notK (Nat.beq x (Nat.add (Nat.mul 68 n) 1)))
    (orK (Nat.blt (Nat.mod x 68) 2) (Nat.ble 6 (Nat.mod x 68)))

theorem keyB_iff {n x : ℕ} : keyB n x = true ↔ x = 0 ∨ 68 ≤ x ∧ x < 68 * n + 68 := by
  simp only [keyB, orK_eq, andK_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq]
  rfl

theorem intB_iff {n x : ℕ} : intB n x = true ↔ x ≠ 68 * n + 1 ∧ (x % 68 < 2 ∨ 6 ≤ x % 68) := by
  simp only [intB, orK_eq, andK_eq, notK_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.blt_eq, ← Bool.not_eq_true, Nat.beq_eq]
  rfl

theorem intF_mem {n x : ℕ} (hn : 1 ≤ n) (h : x ∈ intF n) : keyB n x = true ∧ intB n x = true := by
  rw [keyB_iff, intB_iff]
  rcases List.mem_cons.1 h with rfl | h
  · omega
  · have h1 : x ≠ 1 := fun e => (chI_nodup n).not_mem_erase (e ▸ h)
    have := chI_mem n x (List.mem_of_mem_erase h)
    omega

/-- The relabelling: `rd` at the labels of `cb n`, past `B` elsewhere. -/
noncomputable def labF (n B : ℕ) (rd : ℕ → ℕ) (x : ℕ) : ℕ := ifK (keyB n x) (rd x) (Nat.add x B)

/-- At a label `x`: `rd x` below `B`, taken back by `bk`, a wire label where `x` is summed. -/
noncomputable def labOK (n B o : ℕ) (rd bk : ℕ → ℕ) (x : ℕ) : Bool :=
  orK (notK (keyB n x)) (frc (rd x) fun y => andK (Nat.blt y B) (andK (Nat.beq (bk y) x)
    (orK (notK (intB n x)) (andK (Nat.ble o y) (Nat.blt y (Nat.add o (Nat.mul 64 n)))))))

theorem labOK_ok {n B o x : ℕ} {rd bk : ℕ → ℕ} (h : labOK n B o rd bk x = true)
    (hx : keyB n x = true) : rd x < B ∧ bk (rd x) = x ∧
      (intB n x = true → o ≤ rd x ∧ rd x < o + 64 * n) := by
  simp only [labOK, orK_eq, andK_eq, notK_eq, frc_eq, hx, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  refine ⟨h.1, h.2.1, fun hi => ?_⟩
  rcases h.2.2 with h' | h'
  · rw [hi] at h'; exact absurd h' (by simp)
  · exact h'

theorem labF_inj {n B o : ℕ} {rd bk : ℕ → ℕ}
    (h : allB (68 * n + 68) (labOK n B o rd bk) = true) : Function.Injective (labF n B rd) := by
  have ok : ∀ x, keyB n x = true → rd x < B ∧ bk (rd x) = x := fun x hx =>
    have := labOK_ok (allB_ok h x (by have := keyB_iff.1 hx; omega)) hx
    ⟨this.1, this.2.1⟩
  intro x y e
  simp only [labF, ifK_eq] at e
  by_cases hx : keyB n x = true <;> by_cases hy : keyB n y = true
  · rw [hx, hy, Bool.cond_true, Bool.cond_true] at e
    rw [← (ok x hx).2, ← (ok y hy).2, e]
  · rw [hx, Bool.eq_false_iff.2 hy, Bool.cond_true, Bool.cond_false] at e
    have := (ok x hx).1
    rw [e] at this
    exact absurd this (by show ¬ y + B < B; omega)
  · rw [hy, Bool.eq_false_iff.2 hx, Bool.cond_true, Bool.cond_false] at e
    have := (ok y hy).1
    rw [← e] at this
    exact absurd this (by show ¬ x + B < B; omega)
  · rw [Bool.eq_false_iff.2 hx, Bool.eq_false_iff.2 hy, Bool.cond_false, Bool.cond_false] at e
    exact Nat.add_right_cancel e

theorem labF_int {n B o : ℕ} {rd bk : ℕ → ℕ} (hn : 1 ≤ n)
    (h : allB (68 * n + 68) (labOK n B o rd bk) = true) :
    ((List.range (64 * n)).map (o + ·)).Perm ((intF n).map (labF n B rd)) := by
  refine List.Perm.symm (List.Subperm.perm_of_length_le (List.Nodup.subperm
    ((intF_nodup n).map (labF_inj h)) fun y hy => ?_) (by simp [intF_length hn]))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hk, hi⟩ := intF_mem hn hx
  obtain ⟨-, -, h3⟩ := labOK_ok (allB_ok h x (by have := keyB_iff.1 hk; omega)) hk
  obtain ⟨h4, h5⟩ := h3 hi
  rw [labF, ifK_eq, hk, Bool.cond_true]
  exact List.mem_map.2 ⟨rd x - o, List.mem_range.2 (by omega), by omega⟩

/-- The summed labels of `spec n` in order, with their digit counts. -/
def wideL (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).map (fun u => (CuccSpec.base + u, u + 2)) ++
  (List.range (n - 1)).map (fun u => (CuccSpec.base + (n - 1) + u, u + 2)) ++
  [(za n, n), (CuccSpec.zc n, n), (sO n, n)] ++
  (List.range (n - 2)).map (fun u => (CuccSpec.base + 2 * (n - 1) + 3 + u, n - 1 - u)) ++
  (List.range (n - 2)).map (fun u => (CuccSpec.base + 2 * (n - 1) + 3 + (n - 2) + u, n - 1 - u))

theorem pins_wide {n : ℕ} {e : ℕ × ℕ × ℕ} (h : e ∈ pins n) : (e.1, e.2.2) ∈ wideL n := by
  simp only [pins, wideL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  rcases h with (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl | rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · exact .inl (.inl (.inl (.inl ⟨u, hu, by simp [pA]⟩)))
  · exact .inl (.inl (.inl (.inr ⟨u, hu, by simp [pB]⟩)))
  · exact .inl (.inl (.inr (.inl rfl)))
  · exact .inl (.inl (.inr (.inr (.inl rfl))))
  · exact .inl (.inl (.inr (.inr (.inr rfl))))
  · refine .inl (.inr ⟨n - 3 - u, by omega, ?_⟩)
    have : u + 1 ≠ n - 1 := by omega
    simp only [qa, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, this, Prod.mk.injEq]
    omega
  · refine .inr ⟨n - 3 - u, by omega, ?_⟩
    have : u + 1 ≠ n - 1 := by omega
    simp only [qb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, this, Prod.mk.injEq]
    omega

/-- The labels increase and end in those of `spec n`. -/
def pinsL (n j : ℕ) (L : List (ℕ × ℕ)) : Bool := incrL (L.map Prod.fst) && L.drop j == wideL n

theorem pinsL_ok {E : Env} {n j : ℕ} (hE : ∀ k, E.dimv k = 2 ^ k)
    (h : pinsL n j E.labs = true) : ∀ e ∈ pins n, labDim E e.1 = 2 ^ e.2.2 := by
  intro e he
  simp only [pinsL, Bool.and_eq_true, beq_iff_eq] at h
  have hm : (e.1, e.2.2) ∈ E.labs := List.mem_of_mem_drop (h.2 ▸ pins_wide he)
  rw [labDim, DBridge.lookup_of_mem _ (incrL_ok _ h.1) _ _ hm, Option.getD_some, hE]

/-- The boundary labels of the chain under `f`. -/
noncomputable def bndG (n : ℕ) (f : ℕ → ℕ) : Bool :=
  andK (Nat.beq (f (n * 68 + 1)) 0) (allB n fun j => andK (Nat.beq (f (ai j)) (reg n 2 j))
    (andK (Nat.beq (f (ao j)) (reg n 0 j)) (andK (Nat.beq (f (bi j)) (reg n 3 j))
      (Nat.beq (f (bo j)) (reg n 1 j)))))

theorem bndG_ok {n : ℕ} {f : ℕ → ℕ} (h : bndG n f = true) : f (n * 68 + 1) = 0 ∧
    ∀ j < n, f (ai j) = reg n 2 j ∧ f (ao j) = reg n 0 j ∧ f (bi j) = reg n 3 j ∧
      f (bo j) = reg n 1 j := by
  rw [bndG, andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have := allB_ok h.2 j hj
  simpa only [andK_eq, Bool.and_eq_true, Nat.beq_eq] using this

/-- `inst_main` with the relabelling read by `rd` and undone by `bk`. -/
theorem inst_lin (n m j C B o : ℕ) (rd bk : ℕ → ℕ) (hn : 2 ≤ n) (E : Env) (T : ℕ → List ℕ)
    (NL NR : Net) (hNR : NR = spec n) (hsp : specF n = true) (hpk : pinsOK n = true)
    (hE : ∀ k, E.dimv k = 2 ^ k) (hp0 : ∀ k, E.phase 0 k = 0) (hl : pinsL n j E.labs = true)
    (hr : allB (68 * n + 68) (labOK n B o rd bk) = true)
    (hA : ∀ a ∈ NL.nodes, E.phase a.ph = phF (T a.ph))
    (hpl : NL.nodes.all Node.plainKind = true)
    (hnodes : NL.nodes.map (nrm E.dimv T) = (ordN m n).map
      fun a => nrm E2.dimv cellT (a.rename (labF n B rd)))
    (hint : NL.int = (List.range (64 * n)).map (o + ·))
    (hi2 : onesF C E.labs NL.int = true) (hbnd : NL.bnd = List.range (4 * n + 1))
    (hb2 : onesF C E.labs NL.bnd = true) (hf : bndG n (labF n B rd) = true) :
    Equal E ((2 : ℂ) ^ (8 * n - 1) * rt 2) NL (rt (2 ^ (n - 1))) NR := by
  have h2 : E.dimv 1 = 2 := hE 1
  have hi : NL.int.Perm ((intF n).map (labF n B rd)) := hint ▸ labF_int (by omega) hr
  obtain ⟨hf0, hf⟩ := bndG_ok hf
  refine inst_eval n hn E NL NR (labF n B rd) hNR (cbOK_all (by omega)) (specF_ok hsp) hpk
    (fun k _ _ => hE k) hp0 (pinsL_ok hE hl)
    (eval_perm E E2 T cellT NL (cb n) _ (labF_inj hr) (ordN m n) (ordN_perm m n) hA (fun _ => rfl)
      hpl (by rw [hnodes, List.map_map]; rfl) (by rw [cb_int]; exact hi) fun x hx => ?_)
    (by rw [hbnd, hNR]; rfl) (onesF_ok h2 hb2) (fun r hr i hi => ?_) ?_ hf0 hf
  · rw [cb_int] at hx
    rw [onesF_ok h2 hi2 _ (hi.mem_iff.2 (List.mem_map_of_mem hx))]
    rfl
  · rw [hbnd, List.mem_range]; exact reg_lt hr hi
  · rw [hbnd, List.mem_range]; omega

end ArchytasZX.CuccInst
