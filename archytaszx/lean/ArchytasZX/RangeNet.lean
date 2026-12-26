/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Net

/-!
# Networks over finite types of port copies

`rval` is the value of a network whose port copies `P`, links `L`, boundary slots `B` and node
copies `N` are finite types: the sum over a digit per port copy, the two ends of every link
equal and every slot the digit of `σ`, of the product of the node weights.

`rval_reindex` renames the port copies, `rval_cut` opens links, `rval_parts` splits a network no
link joins, `rval_copies` a network that is a family of networks over `X`.
-/

namespace ArchytasZX

open Finset

variable {P P1 P2 L L1 L2 B B1 B2 N N1 N2 : Type}

/-- Both ends of every link agree and every slot has its digit. -/
def Pinned (lnk : L → P × P) (slot : B → P) (σ : B → ℕ) (ν : P → ℕ) : Prop :=
  (∀ l, ν (lnk l).1 = ν (lnk l).2) ∧ ∀ b, ν (slot b) = σ b

/-- One digit below its dimension per port copy. -/
def digitsOver [Fintype P] [DecidableEq P] (dim : P → ℕ) : Finset (P → ℕ) :=
  Fintype.piFinset fun p => range (dim p)

theorem mem_digitsOver [Fintype P] [DecidableEq P] {dim : P → ℕ} {ν : P → ℕ} :
    ν ∈ digitsOver dim ↔ ∀ p, ν p < dim p := by
  simp [digitsOver]

open Classical in
/-- The value of the network at the slot digits `σ`. -/
noncomputable def rval [Fintype P] [DecidableEq P] [Fintype N] (dim : P → ℕ) (lnk : L → P × P)
    (slot : B → P) (w : N → (P → ℕ) → ℂ) (σ : B → ℕ) : ℂ :=
  ∑ ν ∈ digitsOver dim, if Pinned lnk slot σ ν then ∏ n, w n ν else 0

/-- Port copies renamed by a bijection, node copies too; every link of one side is one of the
other. -/
theorem rval_reindex [Fintype P1] [DecidableEq P1] [Fintype P2] [DecidableEq P2] [Fintype N1]
    [Fintype N2] {dim1 : P1 → ℕ} {dim2 : P2 → ℕ} {lnk1 : L1 → P1 × P1} {lnk2 : L2 → P2 × P2}
    {slot1 : B → P1} {slot2 : B → P2} {w1 : N1 → (P1 → ℕ) → ℂ} {w2 : N2 → (P2 → ℕ) → ℂ}
    (e : P1 ≃ P2) (eN : N1 ≃ N2) (hd : ∀ p, dim2 (e p) = dim1 p)
    (h12 : ∀ l, ∃ m, lnk2 m = (e (lnk1 l).1, e (lnk1 l).2) ∨ lnk2 m = (e (lnk1 l).2, e (lnk1 l).1))
    (h21 : ∀ m, ∃ l, lnk2 m = (e (lnk1 l).1, e (lnk1 l).2) ∨ lnk2 m = (e (lnk1 l).2, e (lnk1 l).1))
    (hs : ∀ b, slot2 b = e (slot1 b)) (hw : ∀ n ν, w2 (eN n) ν = w1 n (ν ∘ e)) (σ : B → ℕ) :
    rval dim1 lnk1 slot1 w1 σ = rval dim2 lnk2 slot2 w2 σ := by
  classical
  unfold rval
  refine Finset.sum_bij (fun ν _ => ν ∘ e.symm) ?_ ?_ ?_ ?_
  · intro ν h
    rw [mem_digitsOver] at h ⊢
    intro p
    have := h (e.symm p)
    rw [← hd, e.apply_symm_apply] at this
    exact this
  · intro a _ b _ h
    funext p
    have := congrFun h (e p)
    simpa using this
  · intro ν h
    refine ⟨ν ∘ e, ?_, ?_⟩
    · rw [mem_digitsOver] at h ⊢
      intro p
      rw [← hd]
      exact h _
    · funext p
      simp
  · intro ν _
    have hp : Pinned lnk1 slot1 σ ν ↔ Pinned lnk2 slot2 σ (ν ∘ e.symm) := by
      constructor
      · rintro ⟨hl, hb⟩
        refine ⟨fun m => ?_, fun b => ?_⟩
        · obtain ⟨l, h | h⟩ := h21 m <;> rw [h] <;> simp [hl l]
        · rw [hs]
          simpa using hb b
      · rintro ⟨hl, hb⟩
        refine ⟨fun l => ?_, fun b => ?_⟩
        · obtain ⟨m, h | h⟩ := h12 l
          · have := hl m
            rw [h] at this
            simpa using this
          · have := hl m
            rw [h] at this
            simpa using this.symm
        · have := hb b
          rw [hs] at this
          simpa using this
    have hq : ∏ n, w1 n ν = ∏ n, w2 n (ν ∘ e.symm) := by
      rw [← Equiv.prod_comp eN]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [hw]
      congr 1
      funext p
      simp
    simp only [hp, hq]

/-- The links `lc` cut open: the sum over a digit per cut link, both its ends slots. -/
theorem rval_cut [Fintype P] [DecidableEq P] [Fintype N] [Fintype L2] [DecidableEq L2]
    (dim : P → ℕ) (lnk : L1 → P × P) (lc : L2 → P × P) (slot : B → P) (w : N → (P → ℕ) → ℂ)
    (σ : B → ℕ) :
    rval dim (Sum.elim lnk lc) slot w σ =
      ∑ τ ∈ digitsOver (fun l => dim (lc l).1),
        rval dim lnk (Sum.elim slot (Sum.elim (fun l => (lc l).1) fun l => (lc l).2)) w
          (Sum.elim σ (Sum.elim τ τ)) := by
  classical
  unfold rval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [mem_digitsOver] at hν
  have key : ∀ τ : L2 → ℕ,
      Pinned lnk (Sum.elim slot (Sum.elim (fun l => (lc l).1) fun l => (lc l).2))
        (Sum.elim σ (Sum.elim τ τ)) ν ↔
      Pinned (Sum.elim lnk lc) slot σ ν ∧ τ = fun l => ν (lc l).1 := by
    intro τ
    constructor
    · rintro ⟨hl, hb⟩
      have h1 : ∀ l, ν (lc l).1 = τ l := fun l => hb (.inr (.inl l))
      have h2 : ∀ l, ν (lc l).2 = τ l := fun l => hb (.inr (.inr l))
      refine ⟨⟨?_, fun b => hb (.inl b)⟩, funext fun l => (h1 l).symm⟩
      rintro (l | l)
      · exact hl l
      · exact (h1 l).trans (h2 l).symm
    · rintro ⟨⟨hl, hb⟩, rfl⟩
      refine ⟨fun l => hl (.inl l), ?_⟩
      rintro (b | l | l)
      · exact hb b
      · rfl
      · exact (hl (.inr l)).symm
  simp only [key]
  by_cases h : Pinned (Sum.elim lnk lc) slot σ ν
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    rw [ite_eq_left (mem_digitsOver.2 fun l => hν _)]
  · simp [h]

/-- Two sides whose cut forms agree at all slot digits agree. -/
theorem rval_cut_congr [Fintype P1] [DecidableEq P1] [Fintype P2] [DecidableEq P2] [Fintype N1]
    [Fintype N2] {C : Type} [Fintype C] [DecidableEq C] {dim1 : P1 → ℕ} {dim2 : P2 → ℕ}
    {lnk1 : L1 → P1 × P1} {lnk2 : L2 → P2 × P2} {lc1 : C → P1 × P1} {lc2 : C → P2 × P2}
    {slot1 : B → P1} {slot2 : B → P2} {w1 : N1 → (P1 → ℕ) → ℂ} {w2 : N2 → (P2 → ℕ) → ℂ}
    (hd : ∀ l, dim1 (lc1 l).1 = dim2 (lc2 l).1)
    (h : ∀ σ, rval dim1 lnk1 (Sum.elim slot1 (Sum.elim (fun l => (lc1 l).1) fun l => (lc1 l).2)) w1 σ =
      rval dim2 lnk2 (Sum.elim slot2 (Sum.elim (fun l => (lc2 l).1) fun l => (lc2 l).2)) w2 σ)
    (σ : B → ℕ) :
    rval dim1 (Sum.elim lnk1 lc1) slot1 w1 σ = rval dim2 (Sum.elim lnk2 lc2) slot2 w2 σ := by
  rw [rval_cut, rval_cut, show (fun l => dim1 (lc1 l).1) = fun l => dim2 (lc2 l).1 from funext hd]
  exact Finset.sum_congr rfl fun τ _ => h _

/-- A family of networks over `X`, as one network, is the product of its members. -/
theorem rval_copies {X : Type} [Fintype X] [DecidableEq X] {Q M K S : X → Type}
    [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)] [∀ x, Fintype (M x)]
    (dim : ∀ x, Q x → ℕ) (lnk : ∀ x, K x → Q x × Q x) (slot : ∀ x, S x → Q x)
    (w : ∀ x, M x → (Q x → ℕ) → ℂ) (σ : (Σ x, S x) → ℕ) :
    rval (P := Σ x, Q x) (N := Σ x, M x) (fun p => dim p.1 p.2)
        (fun l : Σ x, K x => (⟨l.1, (lnk l.1 l.2).1⟩, ⟨l.1, (lnk l.1 l.2).2⟩))
        (fun b => ⟨b.1, slot b.1 b.2⟩) (fun n ν => w n.1 n.2 fun q => ν ⟨n.1, q⟩) σ =
      ∏ x, rval (dim x) (lnk x) (slot x) (w x) fun s => σ ⟨x, s⟩ := by
  classical
  unfold rval
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun ν _ x q => ν ⟨x, q⟩) ?_ ?_ ?_ ?_
  · intro ν h
    rw [mem_digitsOver] at h
    simp only [Fintype.mem_piFinset, mem_digitsOver]
    exact fun x q => h ⟨x, q⟩
  · intro a _ b _ h
    funext ⟨x, q⟩
    exact congrFun (congrFun h x) q
  · intro ν h
    simp only [Fintype.mem_piFinset, mem_digitsOver] at h
    exact ⟨fun p => ν p.1 p.2, mem_digitsOver.2 fun p => h p.1 p.2, rfl⟩
  · intro ν _
    rw [Fintype.prod_sigma]
    by_cases hp : ∀ x, Pinned (lnk x) (slot x) (fun s => σ ⟨x, s⟩) fun q => ν ⟨x, q⟩
    · rw [ite_eq_left ⟨fun l => (hp l.1).1 l.2, fun b => (hp b.1).2 b.2⟩]
      exact Finset.prod_congr rfl fun x _ => (ite_eq_left (hp x)).symm
    · rw [ite_eq_right fun h => hp fun x => ⟨fun l => h.1 ⟨x, l⟩, fun s => h.2 ⟨x, s⟩⟩]
      obtain ⟨x, hx⟩ := not_forall.1 hp
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

/-- Two networks side by side are the product of the two. -/
theorem rval_parts [Fintype P1] [DecidableEq P1] [Fintype P2] [DecidableEq P2] [Fintype N1]
    [Fintype N2] (dim1 : P1 → ℕ) (dim2 : P2 → ℕ) (lnk1 : L1 → P1 × P1) (lnk2 : L2 → P2 × P2)
    (slot1 : B1 → P1) (slot2 : B2 → P2) (w1 : N1 → (P1 → ℕ) → ℂ) (w2 : N2 → (P2 → ℕ) → ℂ)
    (σ : B1 ⊕ B2 → ℕ) :
    rval (Sum.elim dim1 dim2)
        (Sum.elim (fun l => (Sum.inl (lnk1 l).1, Sum.inl (lnk1 l).2))
          fun l => (Sum.inr (lnk2 l).1, Sum.inr (lnk2 l).2))
        (Sum.map slot1 slot2)
        (Sum.elim (fun n ν => w1 n (ν ∘ Sum.inl)) fun n ν => w2 n (ν ∘ Sum.inr)) σ =
      rval dim1 lnk1 slot1 w1 (σ ∘ Sum.inl) * rval dim2 lnk2 slot2 w2 (σ ∘ Sum.inr) := by
  classical
  unfold rval
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun ν _ => (ν ∘ Sum.inl, ν ∘ Sum.inr)) ?_ ?_ ?_ ?_
  · intro ν h
    rw [mem_digitsOver] at h
    exact Finset.mem_product.2
      ⟨mem_digitsOver.2 fun p => h (.inl p), mem_digitsOver.2 fun p => h (.inr p)⟩
  · intro a _ b _ h
    funext p
    rcases p with p | p
    · exact congrFun (congrArg Prod.fst h) p
    · exact congrFun (congrArg Prod.snd h) p
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 h
    rw [mem_digitsOver] at ha hb
    refine ⟨Sum.elim a b, mem_digitsOver.2 ?_, rfl⟩
    rintro (p | p)
    · exact ha p
    · exact hb p
  · intro ν _
    rw [Fintype.prod_sum_type]
    by_cases h1 : Pinned lnk1 slot1 (σ ∘ Sum.inl) (ν ∘ Sum.inl) <;>
      by_cases h2 : Pinned lnk2 slot2 (σ ∘ Sum.inr) (ν ∘ Sum.inr)
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left]
      · rfl
      · refine ⟨?_, ?_⟩
        · rintro (l | l)
          · exact h1.1 l
          · exact h2.1 l
        · rintro (b | b)
          · exact h1.2 b
          · exact h2.2 b
    all_goals
      rw [ite_eq_right]
      · simp [h1, h2]
      · intro h
        first
          | exact h1 ⟨fun l => h.1 (.inl l), fun b => h.2 (.inl b)⟩
          | exact h2 ⟨fun l => h.1 (.inr l), fun b => h.2 (.inr b)⟩

end ArchytasZX
