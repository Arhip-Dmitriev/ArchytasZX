/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatF
import ArchytasZX.EvalParam

/-!
# The entry of a flat diagram's expansion

`u p j i` is the value of leg `i` that copy `j` of the template leg `p` grows to. `Cons`: `u` reads
the boundary, agrees along the wires, links and pairs of `F` at `n` copies, in range. `Weight`: the
product of the template nodes' entries over their copies and of the pair nodes' entries.
`fam_eval`: when the assignments with nonzero weight are `v a`, `a ∈ S`, the entry of `F.famExpand n`
is the sum of their weights.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

/-- The template leg or pair box a leg belongs to. -/
def _root_.ArchytasZX.Leg.key : Leg → Port ⊕ ℕ
  | .c p _ _ => .inl p
  | .f a _ _ _ => .inr a

variable (F : FamDiagram) (n : ℕ)

/-- Both ends of a wire. -/
def ends2 (w : Leg × Leg) : List Leg := [w.1, w.2]

theorem ends2_mk (a b : Leg) : ends2 (a, b) = [a, b] := rfl

theorem ends2_map (m : ℕ) (f g : ℕ → Leg) :
    ((range m).map fun j => (f j, g j)).flatMap ends2 = (range m).flatMap fun j => [f j, g j] := by
  rw [List.flatMap_map]; rfl

/-- Every leg of the boundary and the wires of the expansion. -/
def endsF : List Leg := F.bndL n ++ (F.wiresL n).flatMap ends2

variable {F n}

theorem nodup_groups {ι : Type} (l : List ι) (g : ι → List Leg) (K : ι → List Port)
    (hk : ∀ i ∈ l, ∀ u ∈ g i, ∃ p ∈ K i, u.key = .inl p) (hg : ∀ i ∈ l, (g i).Nodup)
    (hK : (l.flatMap K).Nodup) : (l.flatMap g).Nodup := by
  rw [List.nodup_flatMap] at hK ⊢
  refine ⟨hg, hK.2.imp_of_mem fun {a b} ha hb hd => ?_⟩
  simp only [Function.onFun, List.disjoint_left] at hd ⊢
  intro u h1 h2
  obtain ⟨p, hp, e⟩ := hk a ha u h1
  obtain ⟨q, hq, e'⟩ := hk b hb u h2
  rw [e, Sum.inl.injEq] at e'
  subst e'
  exact hd hp hq

theorem key_disj {A B : List Leg} {K L : List Port} (hA : ∀ u ∈ A, ∃ p ∈ K, u.key = .inl p)
    (hB : ∀ u ∈ B, (∃ p ∈ L, u.key = .inl p) ∨ ∃ a, u.key = .inr a)
    (hd : ∀ p ∈ K, p ∉ L) : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := by
  rintro u h1 v h2 rfl
  obtain ⟨p, hp, e⟩ := hA u h1
  rcases hB u h2 with ⟨q, hq, e'⟩ | ⟨a, e'⟩
  · rw [e, Sum.inl.injEq] at e'
    subst e'
    exact hd p hp hq
  · rw [e] at e'; exact absurd e' (by simp)

theorem link_mem {l : FLink} {u : Leg} (hu : u ∈ (linkL n l).flatMap ends2) :
    (∃ j < n, u = .c l.l1 j 0) ∨ (∃ j < n, u = .c l.l2 j 0) ∨ u = .c l.e1 0 0 ∨ u = .c l.e2 0 0 := by
  unfold linkL at hu
  split_ifs at hu with hn
  · simp only [ends2, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp
  · simp only [ends2_mk, ends2_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hu
    rcases hu with ((rfl | rfl) | ⟨j, hj, rfl | rfl⟩) | rfl | rfl
    · simp
    · exact Or.inr (Or.inl ⟨0, by omega, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨j + 1, by omega, rfl⟩)
    · exact Or.inl ⟨n - 1, by omega, rfl⟩
    · simp

theorem mem_link (l : FLink) : (∀ j < n, Leg.c l.l1 j 0 ∈ (linkL n l).flatMap ends2) ∧
    (∀ j < n, Leg.c l.l2 j 0 ∈ (linkL n l).flatMap ends2) ∧
    Leg.c l.e1 0 0 ∈ (linkL n l).flatMap ends2 ∧ Leg.c l.e2 0 0 ∈ (linkL n l).flatMap ends2 := by
  unfold linkL
  split_ifs with hn
  · subst hn
    simp [ends2]
  · simp only [ends2_mk, ends2_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range]
    refine ⟨fun j hj => ?_, fun j hj => ?_, by simp, by simp⟩
    · by_cases h : j + 1 < n
      · exact Or.inl (Or.inr ⟨j, by omega, Or.inl rfl⟩)
      · have : j = n - 1 := by omega
        subst this; simp
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · simp
      · exact Or.inl (Or.inr ⟨j - 1, by omega, Or.inr (by simp; omega)⟩)

theorem link_nodup {l : FLink} (h : [l.l1, l.l2, l.e1, l.e2].Nodup) :
    ((linkL n l).flatMap ends2).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  unfold linkL
  split_ifs with hn
  · simp [ends2, Ne.symm h6]
  · simp only [ends2_mk, ends2_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [Ne.symm h5]
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => by simp [h1], ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
      rintro u (rfl | rfl) (e | e) <;> simp only [Leg.c.injEq] at e
      · exact hij e.2.1
      · exact h1 e.1
      · exact h1 e.1.symm
      · omega
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hu hv
      obtain ⟨j, hj, hv⟩ := hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> intro e <;>
        simp only [Leg.c.injEq] at e
      · exact h3 e.1.symm
      · exact h5 e.1.symm
      · exact h1 e.1.symm
      · omega
    · simp [h2]
    · intro u hu v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hu hv
      rcases hu with (rfl | rfl) | ⟨j, hj, rfl | rfl⟩ <;> rcases hv with rfl | rfl <;>
        intro e <;> simp only [Leg.c.injEq] at e
      · exact h3 e.1.symm
      · exact h6 e.1.symm
      · exact h1 e.1.symm
      · exact h4 e.1
      · omega
      · exact h2 e.1
      · exact h1 e.1.symm
      · exact h4 e.1

/-- The legs of the pair `(j, k)`. -/
theorem pair_mem {a : ℕ} {p : DPair} {u : Leg} :
    u ∈ (pairL n a p).flatMap ends2 ↔ ∃ j k, j < k ∧ k < n ∧
      (u = .c p.left j (k - j - 1) ∨ u = .f a j k false ∨ u = .f a j k true ∨ u = .c p.right k j) := by
  simp only [pairL, List.flatMap_assoc, List.mem_flatMap, ends2, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨j, k⟩, hjk, h⟩
    obtain ⟨h1, h2⟩ := (fmem_jk n).1 hjk
    exact ⟨j, k, h1, h2, by tauto⟩
  · rintro ⟨j, k, h1, h2, h⟩
    exact ⟨(j, k), (fmem_jk n).2 ⟨h1, h2⟩, by tauto⟩

theorem pair_nodup {a : ℕ} {p : DPair} (h : p.left ≠ p.right) :
    ((pairL n a p).flatMap ends2).Nodup := by
  simp only [pairL, List.flatMap_assoc, ends2, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => by simp [h], ?_⟩
  refine (jk_nodup n).pairwise_of_forall_ne fun q hq r hr hqr => ?_
  obtain ⟨j, k⟩ := q
  obtain ⟨j', k'⟩ := r
  obtain ⟨h1, h2⟩ := (fmem_jk n).1 hq
  obtain ⟨h3, h4⟩ := (fmem_jk n).1 hr
  have hne : ¬ (j = j' ∧ k = k') := fun e => hqr (by rw [e.1, e.2])
  simp only [Function.onFun, List.disjoint_left, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro u ((rfl | rfl) | rfl | rfl) ((e | e) | e | e) <;>
    simp only [Leg.c.injEq, Leg.f.injEq, reduceCtorEq] at e
  · omega
  · exact h e.1
  · omega
  · exact absurd e.2.2.2 (by simp)
  · exact absurd e.2.2.2 (by simp)
  · omega
  · exact h e.1.symm
  · omega

/-- The disjoint parts of the template legs in use. -/
theorem used_parts (h : F.used.Nodup) :
    F.base.bnd.Nodup ∧ (F.base.wires.flatMap fun w => [w.1, w.2]).Nodup ∧
    (F.links.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]).Nodup ∧
    (F.pairs.flatMap fun p => [p.left, p.right]).Nodup ∧
    (∀ p ∈ F.base.bnd, p ∉ F.base.wires.flatMap fun w => [w.1, w.2]) ∧
    (∀ p ∈ F.base.bnd ++ F.base.wires.flatMap (fun w => [w.1, w.2]),
      p ∉ F.links.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]) ∧
    (∀ p ∈ F.base.bnd ++ F.base.wires.flatMap (fun w => [w.1, w.2]) ++
        F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2]),
      p ∉ F.pairs.flatMap fun p => [p.left, p.right]) := by
  unfold used at h
  rw [List.nodup_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.nodup_append] at h1
  obtain ⟨h4, h5, h6⟩ := h1
  rw [List.nodup_append] at h4
  obtain ⟨h7, h8, h9⟩ := h4
  exact ⟨h7, h8, h5, h2, fun p hp hq => h9 p hp p hq rfl, fun p hp hq => h6 p hp p hq rfl,
    fun p hp hq => h3 p hp p hq rfl⟩

theorem endsF_parts : F.endsF n = F.bndL n ++
    ((F.base.wires.flatMap fun w => (range (F.cn n w.1.node)).flatMap fun j =>
        [Leg.c w.1 j 0, Leg.c w.2 j 0]) ++
      (F.links.flatMap fun l => (linkL n l).flatMap ends2) ++
      F.pairs.zipIdx.flatMap fun q => (pairL n q.2 q.1).flatMap ends2) := by
  simp [endsF, wiresL, List.flatMap_append, List.flatMap_assoc, List.flatMap_map, ends2]

theorem bnd_key {u : Leg} (hu : u ∈ F.bndL n) : ∃ p ∈ F.base.bnd, u.key = .inl p := by
  simp only [bndL, List.mem_flatMap, List.mem_map] at hu
  obtain ⟨p, hp, t, -, rfl⟩ := hu
  exact ⟨p, hp, rfl⟩

theorem endsF_nodup (h : FlatF F) : (F.endsF n).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := used_parts h.nodup
  have k2 : ∀ w ∈ F.base.wires, ∀ u ∈ ((range (F.cn n w.1.node)).flatMap fun j =>
      [Leg.c w.1 j 0, Leg.c w.2 j 0]), ∃ p ∈ [w.1, w.2], u.key = .inl p := by
    intro w _ u hu
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨j, -, rfl | rfl⟩ := hu
    · exact ⟨w.1, by simp, rfl⟩
    · exact ⟨w.2, by simp, rfl⟩
  have k3 : ∀ l ∈ F.links, ∀ u ∈ (linkL n l).flatMap ends2,
      ∃ p ∈ [l.l1, l.l2, l.e1, l.e2], u.key = .inl p := by
    intro l _ u hu
    rcases link_mem hu with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ | rfl | rfl
    · exact ⟨l.l1, by simp, rfl⟩
    · exact ⟨l.l2, by simp, rfl⟩
    · exact ⟨l.e1, by simp, rfl⟩
    · exact ⟨l.e2, by simp, rfl⟩
  have k4 : ∀ u ∈ F.pairs.zipIdx.flatMap (fun q => (pairL n q.2 q.1).flatMap ends2),
      (∃ p ∈ F.pairs.flatMap fun p => [p.left, p.right], u.key = .inl p) ∨ ∃ a, u.key = .inr a := by
    intro u hu
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
    have hp : q.1 ∈ F.pairs := by
      have := List.mem_zipIdx hq
      rw [this.2.2]; exact List.getElem_mem _
    obtain ⟨j, k, -, -, rfl | rfl | rfl | rfl⟩ := pair_mem.1 hu
    · exact Or.inl ⟨_, List.mem_flatMap.2 ⟨_, hp, by simp⟩, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, List.mem_flatMap.2 ⟨_, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩
  have K2 : ∀ u ∈ (F.base.wires.flatMap fun w => (range (F.cn n w.1.node)).flatMap fun j =>
      [Leg.c w.1 j 0, Leg.c w.2 j 0]), ∃ p ∈ F.base.wires.flatMap (fun w => [w.1, w.2]),
        u.key = .inl p := by
    intro u hu
    obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨p, hp, e⟩ := k2 w hw u hu
    exact ⟨p, List.mem_flatMap.2 ⟨w, hw, hp⟩, e⟩
  have K3 : ∀ u ∈ (F.links.flatMap fun l => (linkL n l).flatMap ends2),
      ∃ p ∈ F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2]), u.key = .inl p := by
    intro u hu
    obtain ⟨l, hl, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨p, hp, e⟩ := k3 l hl u hu
    exact ⟨p, List.mem_flatMap.2 ⟨l, hl, hp⟩, e⟩
  rw [endsF_parts, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨?_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine nodup_groups F.base.bnd _ (fun p => [p]) (fun p _ u hu => ?_) (fun p _ => ?_) (by simpa)
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
      exact ⟨p, by simp, rfl⟩
    · exact List.nodup_range.map fun a b e => by simpa using e
  · refine nodup_groups _ _ (fun w => [w.1, w.2]) k2 (fun w hw => ?_) h2
    have hne : w.1 ≠ w.2 := by
      have := (List.nodup_flatMap.1 h2).1 w hw
      simpa using this
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [hne], ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) (e | e) <;> simp only [Leg.c.injEq] at e
    · exact hij e.2.1
    · exact hne e.1
    · exact hne e.1.symm
    · exact hij e.2.1
  · exact nodup_groups _ _ _ k3 (fun l hl => link_nodup ((List.nodup_flatMap.1 h3).1 l hl)) h3
  · exact key_disj K2 (fun u hu => Or.inl (K3 u hu)) fun p hp =>
      h6 p (List.mem_append_right _ hp)
  · rw [List.nodup_flatMap]
    have hne : ∀ p ∈ F.pairs, p.left ≠ p.right := fun p hp => by
      have := (List.nodup_flatMap.1 h4).1 p hp
      simpa using this
    refine ⟨fun q hq => pair_nodup (hne _ ?_), ?_⟩
    · have := List.mem_zipIdx hq
      rw [this.2.2]; exact List.getElem_mem _
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < F.pairs.length := by simpa using hi
      have hj' : j < F.pairs.length := by simpa using hj
      have hd := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h4).2 i j
        (by simpa using hi) (by simpa using hj) hij
      simp only [List.getElem_zipIdx, Function.onFun, List.disjoint_left] at hd ⊢
      intro u hu hv
      obtain ⟨a, b, -, -, hu⟩ := pair_mem.1 hu
      obtain ⟨a', b', -, -, hv⟩ := pair_mem.1 hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with e | e | e | e <;>
        simp only [Leg.c.injEq, Leg.f.injEq, reduceCtorEq] at e
      · exact hd (a := F.pairs[i].left) (by simp) (by simp [e.1])
      · exact hd (a := F.pairs[i].left) (by simp) (by simp [e.1])
      · omega
      · omega
      · omega
      · omega
      · exact hd (a := F.pairs[i].right) (by simp) (by simp [e.1])
      · exact hd (a := F.pairs[i].right) (by simp) (by simp [e.1])
  · refine key_disj (K := F.base.wires.flatMap (fun w => [w.1, w.2]) ++
        F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2])) (fun u hu => ?_) k4 fun p hp => ?_
    · rcases List.mem_append.1 hu with h | h
      · obtain ⟨p, hp, e⟩ := K2 u h
        exact ⟨p, List.mem_append_left _ hp, e⟩
      · obtain ⟨p, hp, e⟩ := K3 u h
        exact ⟨p, List.mem_append_right _ hp, e⟩
    · refine h7 p ?_
      rcases List.mem_append.1 hp with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h
  · refine key_disj (L := F.base.wires.flatMap (fun w => [w.1, w.2]) ++
        F.links.flatMap (fun l => [l.l1, l.l2, l.e1, l.e2]) ++
        F.pairs.flatMap (fun p => [p.left, p.right])) (fun u hu => bnd_key hu) (fun u hu => ?_)
        fun p hp hq => ?_
    · rcases List.mem_append.1 hu with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨p, hp, e⟩ := K2 u h
          exact Or.inl ⟨p, by simp only [List.mem_append]; exact Or.inl (Or.inl hp), e⟩
        · obtain ⟨p, hp, e⟩ := K3 u h
          exact Or.inl ⟨p, by simp only [List.mem_append]; exact Or.inl (Or.inr hp), e⟩
      · rcases k4 u h with ⟨p, hp, e⟩ | h
        · exact Or.inl ⟨p, List.mem_append_right _ hp, e⟩
        · exact Or.inr h
    · rcases List.mem_append.1 hq with h | h
      · rcases List.mem_append.1 h with h | h
        · exact h5 p hp h
        · exact h6 p (List.mem_append_left _ hp) h
      · exact h7 p (List.mem_append_left _ (List.mem_append_left _ hp)) h

/-! ## The legs a template leg grows to -/

theorem fcnt_left (p : DPair) (hp : p ∈ F.pairs) (j : ℕ) : F.cnt n j p.left = n - 1 - j := by
  unfold cnt
  rw [if_pos]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨p, hp, rfl⟩

theorem pair_lr (h : FlatF F) {p q : DPair} (hp : p ∈ F.pairs) (hq : q ∈ F.pairs) :
    q.left ≠ p.right := by
  obtain ⟨-, -, -, h4, -⟩ := used_parts h.nodup
  intro e
  rw [List.nodup_flatMap] at h4
  by_cases hpq : p = q
  · subst hpq
    have := h4.1 p hp
    simp only [List.nodup_cons, List.mem_singleton] at this
    exact this.1 e
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
    have hP := List.pairwise_iff_getElem.1 h4.2
    rcases Nat.lt_trichotomy i j with h' | rfl | h'
    · exact hP i j hi hj h' (a := F.pairs[i].right) (by simp) (by simp [e])
    · exact hpq rfl
    · exact hP j i hj hi h' (a := F.pairs[i].right) (by simp [← e]) (by simp)

theorem fcnt_right (h : FlatF F) (p : DPair) (hp : p ∈ F.pairs) (j : ℕ) : F.cnt n j p.right = j := by
  unfold cnt
  rw [if_neg, if_pos]
  · simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨p, hp, rfl⟩
  · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact fun q hq => pair_lr h hp hq

theorem fcnt_one {p : Port} (hp : p ∉ F.pairs.flatMap fun q => [q.left, q.right]) (j : ℕ) :
    F.cnt n j p = 1 := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and,
    not_or] at hp
  unfold cnt
  rw [if_neg, if_neg]
  · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact fun q hq e => (hp q hq).2 e.symm
  · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact fun q hq e => (hp q hq).1 e.symm

theorem cn_in {x : ℕ} (h : inBoxes F.base.boxes x = true) : F.cn n x = n := by simp [cn, h]

theorem cn_out {x : ℕ} (h : inBoxes F.base.boxes x = false) : F.cn n x = 1 := by simp [cn, h]

/-- Every leg in use of a template leg is on the boundary or a wire of the expansion. -/
theorem ok_mem (h : FlatF F) {p : Port} {j i : ℕ} (hu : Leg.Ok F n (.c p j i)) :
    Leg.c p j i ∈ F.endsF n := by
  obtain ⟨-, -, -, -, -, -, h7⟩ := used_parts h.nodup
  obtain ⟨hp, hj, hi⟩ := hu
  rw [endsF_parts]
  unfold used at hp
  rcases List.mem_append.1 hp with hp | hp
  · rw [fcnt_one (h7 p hp)] at hi
    obtain rfl : i = 0 := by omega
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · rw [cn_in (h.base.bnd_in p hp)] at hj
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp,
          List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
      · obtain ⟨w, hw, hp⟩ := List.mem_flatMap.1 hp
        refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨w, hw, ?_⟩)))
        have hc : F.cn n w.1.node = F.cn n w.2.node := by unfold cn; rw [cn_wire h.base hw]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩
        · exact List.mem_flatMap.2 ⟨j, List.mem_range.2 (by rw [hc]; exact hj), by simp⟩
    · obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 hp
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨l, hl, ?_⟩)))
      obtain ⟨s1, s2, s3, s4⟩ := h.link l hl
      obtain ⟨m1, m2, m3, m4⟩ := mem_link (n := n) l
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [cn_in s1] at hj; exact m1 j hj
      · rw [cn_in s2] at hj; exact m2 j hj
      · rw [cn_out s3] at hj; obtain rfl : j = 0 := by omega
        exact m3
      · rw [cn_out s4] at hj; obtain rfl : j = 0 := by omega
        exact m4
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hq
    obtain ⟨s1, s2, -, -⟩ := h.pair _ hq
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(F.pairs[a], a), ?_, ?_⟩))
    · rw [List.mem_iff_getElem]
      exact ⟨a, by simpa using ha, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [pair_mem]
      rcases hp with rfl | rfl
      · rw [fcnt_left _ hq] at hi
        exact ⟨j, j + 1 + i, by omega, by omega, Or.inl (by congr 1; omega)⟩
      · rw [fcnt_right h _ hq] at hi
        rw [cn_in s2] at hj
        exact ⟨i, j, hi, hj, Or.inr (Or.inr (Or.inr rfl))⟩

theorem mem_ok (h : FlatF F) {u : Leg} (hu : u ∈ F.endsF n) : Leg.Ok F n u := by
  obtain ⟨-, -, -, -, -, -, h7⟩ := used_parts h.nodup
  rw [endsF_parts] at hu
  rcases List.mem_append.1 hu with hu | hu
  · simp only [bndL, List.mem_flatMap, List.mem_map, List.mem_range] at hu
    obtain ⟨p, hp, t, ht, rfl⟩ := hu
    exact ⟨bnd_used hp, by rw [cn_in (h.base.bnd_in p hp)]; exact ht, by
      rw [fcnt_one (h7 p (List.mem_append_left _ (List.mem_append_left _ hp)))]; omega⟩
  rcases List.mem_append.1 hu with hu | hu
  · rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
      have hj := List.mem_range.1 hj
      have hc : F.cn n w.1.node = F.cn n w.2.node := by unfold cn; rw [cn_wire h.base hw]
      have hm : ∀ p ∈ [w.1, w.2], F.cnt n j p = 1 := fun p hp =>
        fcnt_one (h7 p (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨w, hw, hp⟩)))) j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨(wire_used hw).1, hj, by rw [hm _ (by simp)]; omega⟩
      · exact ⟨(wire_used hw).2, hc ▸ hj, by rw [hm _ (by simp)]; omega⟩
    · obtain ⟨l, hl, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨s1, s2, s3, s4⟩ := h.link l hl
      obtain ⟨u1, u2, u3, u4⟩ := link_used hl
      have hm : ∀ p ∈ [l.l1, l.l2, l.e1, l.e2], ∀ j, F.cnt n j p = 1 := fun p hp j =>
        fcnt_one (h7 p (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hp⟩))) j
      rcases link_mem hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
      · exact ⟨u1, by rw [cn_in s1]; exact hj, by rw [hm _ (by simp)]; omega⟩
      · exact ⟨u2, by rw [cn_in s2]; exact hj, by rw [hm _ (by simp)]; omega⟩
      · exact ⟨u3, by rw [cn_out s3]; omega, by rw [hm _ (by simp)]; omega⟩
      · exact ⟨u4, by rw [cn_out s4]; omega, by rw [hm _ (by simp)]; omega⟩
  · obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
    have hp : q.1 ∈ F.pairs := by
      have := List.mem_zipIdx hq
      rw [this.2.2]; exact List.getElem_mem _
    obtain ⟨s1, s2, -, -⟩ := h.pair _ hp
    obtain ⟨j, k, h1, h2, rfl | rfl | rfl | rfl⟩ := pair_mem.1 hu
    · exact ⟨(pair_used hp).1, by rw [cn_in s1]; omega, by rw [fcnt_left _ hp]; omega⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨(pair_used hp).2, by rw [cn_in s2]; omega, by rw [fcnt_right h _ hp]; omega⟩

end FamDiagram

end ArchytasZX
