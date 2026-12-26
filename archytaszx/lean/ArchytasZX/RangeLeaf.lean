/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeSet

/-!
# Diagrams without indices as networks

`Leaf` states that an `RSet` is the network `N` under a wire label per port copy, and `ev_leaf`
that its value is `eval N`; `leaf_congr` carries an equation of networks over.
-/

namespace ArchytasZX

open Finset

/-! ## Sums over labels as sums over assignments -/

/-- The assignments that differ from `σ` on `ls` only, each label of `ls` below its dimension. -/
def spread (D : ℕ → ℕ) : List ℕ → (ℕ → ℕ) → Set (ℕ → ℕ)
  | ls, σ => {τ | (∀ x ∉ ls, τ x = σ x) ∧ ∀ x ∈ ls, τ x < D x}

theorem spread_cons {D : ℕ → ℕ} {l : ℕ} {ls : List ℕ} (h : l ∉ ls) (σ τ : ℕ → ℕ) :
    τ ∈ spread D (l :: ls) σ ↔ τ l < D l ∧ τ ∈ spread D ls (Function.update σ l (τ l)) := by
  simp only [spread, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2 l List.mem_cons_self, fun x hx => ?_, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩
    by_cases hl : x = l
    · subst hl
      rw [Function.update_self]
    · rw [Function.update_of_ne hl]
      exact h1 x (by simp [hl, hx])
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hl : x ≠ l := fun e => hx (e ▸ List.mem_cons_self)
      have := h1 x fun hx' => hx (List.mem_cons_of_mem _ hx')
      rwa [Function.update_of_ne hl] at this
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h0
      · exact h2 x hx

/-- `sumOver` is the sum over any finite set of the assignments of `spread`. -/
theorem sumOver_eq {D : ℕ → ℕ} {ls : List ℕ} (hn : ls.Nodup) (f : (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ)
    (T : Finset (ℕ → ℕ)) (hT : ∀ τ, τ ∈ T ↔ τ ∈ spread D ls σ) :
    sumOver D ls f σ = ∑ τ ∈ T, f τ := by
  classical
  induction ls generalizing σ T with
  | nil =>
    have : T = {σ} := by
      ext τ
      rw [hT, Finset.mem_singleton]
      simp [spread, funext_iff]
    rw [this, Finset.sum_singleton]
    rfl
  | cons l ls ih =>
    obtain ⟨hl, hn⟩ := List.nodup_cons.1 hn
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (D l)) (g := fun τ => τ l) fun τ h =>
      Finset.mem_range.2 ((spread_cons hl σ τ).1 ((hT τ).1 h)).1]
    refine Finset.sum_congr rfl fun j hj => ih hn _ _ fun τ => ?_
    rw [Finset.mem_filter, hT, spread_cons hl]
    constructor
    · rintro ⟨⟨_, h⟩, rfl⟩
      exact h
    · intro h
      have : τ l = j := by
        have := h.1 l hl
        rwa [Function.update_self] at this
      subst this
      exact ⟨⟨Finset.mem_range.1 hj, h⟩, rfl⟩

/-! ## Diagrams without indices -/

namespace RSet

variable {G H : RSet}

/-- `G` is the network `N`: `lab` is the wire label of each port copy, `nd` the node of each node
copy. -/
structure Leaf (G : RSet) (E : Env) (N : Net) (lab : Lab → ℕ) (nd : Lab → Node) : Prop where
  port : ∀ p ∈ G.S, (lab p ∈ N.int ∨ lab p ∈ N.bnd) ∧ G.dim p = labDim E (lab p)
  onto : ∀ l ∈ N.int, ∃ p ∈ G.S, lab p = l
  link : ∀ k ∈ G.K, lab k.1 = lab k.2
  joined : ∀ p ∈ G.S, ∀ q ∈ G.S, lab p = lab q → p = q ∨ (p, q) ∈ G.K ∨ (q, p) ∈ G.K
  slot : ∀ b ∈ G.B, lab (G.slot b) ∈ N.bnd
  open_ : ∀ p ∈ G.S, lab p ∈ N.bnd → ∃ b ∈ G.B, lab (G.slot b) = lab p
  int : N.int.Nodup
  apart : ∀ l ∈ N.int, l ∉ N.bnd
  nodes : (G.N.val.map nd) = (N.nodes : Multiset Node)
  weight : ∀ n ∈ G.N, ∀ τ : ℕ → ℕ, G.w n (fun p => τ (lab p)) = val E τ (nd n)

theorem ev_leaf (hG : G.Ok) {E : Env} {N : Net} {lab : Lab → ℕ} {nd : Lab → Node}
    (h : Leaf G E N lab nd) (τ : ℕ → ℕ) (hτ : InRange E N.bnd τ) :
    G.ev (fun b => τ (lab (G.slot b))) = eval E N τ := by
  classical
  unfold ev eval
  rw [← Finset.sum_filter]
  set A := (digitsOver fun p : G.S => G.dim p).filter fun ν =>
    G.Pins (fun b => τ (lab (G.slot b))) (ext G.S ν) with hA
  let put : (G.S → ℕ) → ℕ → ℕ := fun ν l =>
    if e : l ∈ N.int ∧ ∃ p ∈ G.S, lab p = l then ext G.S ν e.2.choose else τ l
  have same : ∀ ν ∈ A, ∀ p ∈ G.S, put ν (lab p) = ext G.S ν p := by
    intro ν hν p hp
    obtain ⟨_, hl, hb⟩ := Finset.mem_filter.1 hν
    have tie : ∀ q ∈ G.S, ∀ r ∈ G.S, lab q = lab r → ext G.S ν q = ext G.S ν r := by
      intro q hq r hr e
      rcases h.joined q hq r hr e with rfl | e | e
      · rfl
      · exact hl _ e
      · exact (hl _ e).symm
    by_cases hi : lab p ∈ N.int
    · have e : lab p ∈ N.int ∧ ∃ q ∈ G.S, lab q = lab p := ⟨hi, p, hp, rfl⟩
      simp only [put, dite_eq_left e]
      exact tie _ e.2.choose_spec.1 _ hp e.2.choose_spec.2
    · have e : ¬(lab p ∈ N.int ∧ ∃ q ∈ G.S, lab q = lab p) := fun e => hi e.1
      simp only [put, dite_eq_right e]
      obtain ⟨b, hb', e'⟩ := h.open_ p hp (((h.port p hp).1).resolve_left hi)
      rw [← tie _ (hG.slot b hb') _ hp e', hb b hb']
      exact congrArg τ e'.symm
  have inj : ∀ ν ∈ A, ∀ ν' ∈ A, put ν = put ν' → ν = ν' := by
    intro ν hν ν' hν' e
    funext ⟨p, hp⟩
    rw [← ext_mem ν hp, ← ext_mem ν' hp, ← same ν hν p hp, ← same ν' hν' p hp, e]
  rw [sumOver_eq h.int _ τ (A.image put)]
  · rw [Finset.sum_image fun ν hν ν' hν' e => inj ν hν ν' hν' e]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have e1 : ∀ n ∈ G.N, G.w n (ext G.S ν) = val E (put ν) (nd n) := by
      intro n hn
      rw [← h.weight n hn]
      exact hG.node n hn _ _ fun p hp => (same ν hν p hp).symm
    rw [Finset.prod_congr rfl e1]
    unfold prodVal
    rw [← Multiset.prod_coe, ← Multiset.map_coe, ← h.nodes, Multiset.map_map]
    rfl
  · intro μ
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨fun x hx => dite_eq_right fun e => hx e.1, fun x hx => ?_⟩
      obtain ⟨p, hp, rfl⟩ := h.onto x hx
      rw [same ν hν p hp, ← (h.port p hp).2, ext_mem ν hp]
      exact mem_digitsOver.1 (Finset.mem_filter.1 hν).1 ⟨p, hp⟩
    · rintro ⟨h1, h2⟩
      have hm : (fun p : G.S => μ (lab p)) ∈ A := by
        have ex : ∀ p ∈ G.S, ext G.S (fun p : G.S => μ (lab p)) p = μ (lab p) :=
          fun p hp => ext_mem _ hp
        refine Finset.mem_filter.2 ⟨mem_digitsOver.2 ?_, fun k hk => ?_, fun b hb => ?_⟩
        · rintro ⟨p, hp⟩
          obtain ⟨hc, hd⟩ := h.port p hp
          simp only [hd]
          by_cases hi : lab p ∈ N.int
          · exact h2 _ hi
          · rw [h1 _ hi]
            exact hτ _ (hc.resolve_left hi)
        · rw [ex _ (hG.link k hk).1, ex _ (hG.link k hk).2, h.link k hk]
        · rw [ex _ (hG.slot b hb)]
          exact h1 _ fun hi => h.apart _ hi (h.slot b hb)
      refine ⟨_, hm, funext fun x => ?_⟩
      by_cases hx : x ∈ N.int
      · obtain ⟨p, hp, rfl⟩ := h.onto x hx
        rw [same _ hm p hp]
        exact ext_mem _ hp
      · rw [h1 x hx]
        exact dite_eq_right fun e => hx e.1

/-- The value is 0 when a slot digit is not below its dimension. -/
theorem ev_out (hG : G.Ok) {σ : Lab → ℕ} {b : Lab} (hb : b ∈ G.B) (h : G.dim (G.slot b) ≤ σ b) :
    G.ev σ = 0 := by
  classical
  refine Finset.sum_eq_zero fun ν hν => ite_eq_right fun hp => ?_
  have h1 := mem_digitsOver.1 hν ⟨_, hG.slot b hb⟩
  rw [← ext_mem ν (hG.slot b hb), hp.2 b hb] at h1
  exact absurd h1 (Nat.not_lt.2 h)

theorem ev_congr {σ σ' : Lab → ℕ} (h : ∀ b ∈ G.B, σ b = σ' b) : G.ev σ = G.ev σ' := by
  classical
  unfold ev
  have : ∀ ν, G.Pins σ ν ↔ G.Pins σ' ν := fun ν =>
    and_congr_right fun _ => forall₂_congr fun b hb => by rw [h b hb]
  simp only [this]

/-- The networks of two diagrams without indices are equal when the diagrams are. -/
theorem leaf_equal (hG : G.Ok) (hH : H.Ok) {E : Env} {M N : Net} {lab lab' : Lab → ℕ}
    {nd nd' : Lab → Node} {s t : ℂ} (h : Leaf G E M lab nd) (h' : Leaf H E N lab' nd')
    (hB : G.B = H.B) (hs : ∀ b ∈ G.B, lab (G.slot b) = lab' (H.slot b))
    (hp : M.bnd.Perm N.bnd) (e : ∀ σ, s * G.ev σ = t * H.ev σ) : Equal E s M t N := by
  refine ⟨hp, fun τ hτ => ?_⟩
  have e1 := e fun b => τ (lab (G.slot b))
  have e2 : H.ev (fun b => τ (lab (G.slot b))) = eval E N τ := by
    rw [← ev_leaf hH h' τ (hτ.perm hp)]
    refine ev_congr fun b hb => ?_
    rw [← hB] at hb
    exact congrArg τ (hs b hb)
  rwa [ev_leaf hG h τ hτ, e2] at e1

/-- Two diagrams without indices are equal when their networks are. -/
theorem leaf_congr (hG : G.Ok) (hH : H.Ok) {E : Env} {M N : Net} {lab lab' : Lab → ℕ}
    {nd nd' : Lab → Node} {s t : ℂ} (h : Leaf G E M lab nd) (h' : Leaf H E N lab' nd')
    (hB : G.B = H.B) (hs : ∀ b ∈ G.B, lab (G.slot b) = lab' (H.slot b))
    (hi : ∀ b ∈ G.B, ∀ c ∈ G.B, lab (G.slot b) = lab (G.slot c) → b = c)
    (ho : ∀ l ∈ M.bnd, ∃ b ∈ G.B, lab (G.slot b) = l) (e : Equal E s M t N) (σ : Lab → ℕ) :
    s * G.ev σ = t * H.ev σ := by
  classical
  by_cases hr : ∀ b ∈ G.B, σ b < G.dim (G.slot b)
  · let τ : ℕ → ℕ := fun l => if e : ∃ b ∈ G.B, lab (G.slot b) = l then σ e.choose else 0
    have ht : ∀ b ∈ G.B, τ (lab (G.slot b)) = σ b := by
      intro b hb
      have e : ∃ c ∈ G.B, lab (G.slot c) = lab (G.slot b) := ⟨b, hb, rfl⟩
      simp only [τ, dite_eq_left e]
      rw [hi _ e.choose_spec.1 b hb e.choose_spec.2]
    have hτ : InRange E M.bnd τ := by
      intro l hl
      obtain ⟨b, hb, rfl⟩ := ho l hl
      rw [ht b hb, ← (h.port _ (hG.slot b hb)).2]
      exact hr b hb
    have e1 : G.ev σ = eval E M τ := by
      rw [← ev_leaf hG h τ hτ]
      exact ev_congr fun b hb => (ht b hb).symm
    have e2 : H.ev σ = eval E N τ := by
      rw [← ev_leaf hH h' τ (hτ.perm e.1)]
      refine ev_congr fun b hb => ?_
      rw [← hB] at hb
      rw [← hs b hb, ht b hb]
    rw [e1, e2]
    exact e.2 τ hτ
  · push Not at hr
    obtain ⟨b, hb, h1⟩ := hr
    have h2 : H.dim (H.slot b) ≤ σ b := by
      rw [(h'.port _ (hH.slot b (hB ▸ hb))).2, ← hs b hb, ← (h.port _ (hG.slot b hb)).2]
      exact h1
    rw [ev_out hG hb h1, ev_out hH (hB ▸ hb) h2, mul_zero, mul_zero]

end RSet

end ArchytasZX
