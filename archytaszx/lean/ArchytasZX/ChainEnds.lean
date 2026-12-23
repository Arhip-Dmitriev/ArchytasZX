/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainEval
import ArchytasZX.Bundle
import ArchytasZX.ChainLink

/-!
# Two-ended chains

* `endsNet`: the chain at `k` whose base also reads the top level's cut labels, through an
  identity from each top cut label `c + k W` to the base's tail label `tl[i]`, both summed.
* `Equal.join`: two equal networks, each joined over `cs` with the same context.
* `Equal.dropLink`: an identity between two summed labels dropped, the first read as the second.
* `Equal.dropSpider`: a phaseless Z spider between a summed and a boundary label dropped.
* `Equal.close`: an equation carried along unit-scalar equations of both sides.
* `ends_equal`: two two-ended chain families agree at every `k` from the base pair and the copy
  pairs.
-/

namespace ArchytasZX

open Finset

/-- `A` and `B` equal, each joined over `cs` with the context `C`. -/
theorem Equal.join (E : Env) {s t : ℂ} {A B : Net} (h : Equal E s A t B) (C : List Node)
    (cs bnd : List ℕ) (hA : ∀ x ∈ labelsOf C, x ∉ A.int) (hB : ∀ x ∈ labelsOf C, x ∉ B.int)
    (hface : ∀ x ∈ A.bnd, x ∈ cs ∨ x ∈ bnd) :
    Equal E s ⟨C ++ A.nodes, cs ++ A.int, bnd⟩ t ⟨C ++ B.nodes, cs ++ B.int, bnd⟩ :=
  plug E C A.nodes B.nodes cs A.int B.int bnd A.bnd s t (Equal.toLocal E A B h) hA hB hface

/-- The identities from the top cut labels `top` to the tail labels `tl`. -/
def endLinks (dz : ℕ) : List ℕ → List ℕ → List Node
  | a :: top, b :: tl => ⟨.I, [a], [b], dz, 0⟩ :: endLinks dz top tl
  | _, _ => []

theorem mem_endLinks (dz : ℕ) (top tl : List ℕ) (x : ℕ) (hx : x ∈ labelsOf (endLinks dz top tl)) :
    x ∈ top ∨ x ∈ tl := by
  induction top generalizing tl with
  | nil => cases tl <;> simp [endLinks, labelsOf] at hx
  | cons a top ih =>
    cases tl with
    | nil => simp [endLinks, labelsOf] at hx
    | cons b tl =>
      simp only [endLinks, labelsOf, List.flatMap_cons, Node.labels, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · exact Or.inl List.mem_cons_self
      · exact Or.inr List.mem_cons_self
      · rcases ih tl hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The two-ended chain at `k`: `chainNet` at `k` with the top cut labels joined to `tl`. -/
def endsNet (W : ℕ) (cut tl : List ℕ) (dz : ℕ) (base : Net) (copy : ℕ → Net) (k : ℕ) : Net :=
  ⟨endLinks dz (cut.map (· + k * W)) tl ++ (chainNet W cut base copy k).nodes,
    (cut.map (· + k * W) ++ tl) ++ (chainNet W cut base copy k).int,
    (chainNet W cut base copy k).bnd.filter (· ∉ cut.map (· + k * W) ++ tl)⟩

/-- A summed label of the chain below `W` is summed in the base or a cut label. -/
theorem chain_int_low (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hc : ∀ i, copyOK W cut (copy i) = true) (k x : ℕ)
    (hx : x ∈ (chainNet W cut base copy k).int) (hxW : x < W) : x ∈ base.int ∨ x ∈ cut := by
  induction k with
  | zero => exact Or.inl hx
  | succ k ih =>
    simp only [chainNet, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ (copy k).int.map (· + k * W) from hx)
      have hck := hc k
      simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
      have := (hck.2 y hy).1
      omega
    · obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Or.inr (by simpa using hcm)
      · exfalso
        have : W ≤ k * W := Nat.le_mul_of_pos_left W hk
        omega
    · exact ih hx

theorem ends_off (W : ℕ) (cut tl : List ℕ) (dz : ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true)
    (htl : ∀ x ∈ tl, x < W ∧ x ∉ cut ∧ x ∉ base.int) (k : ℕ) :
    ∀ x ∈ labelsOf (endLinks dz (cut.map (· + k * W)) tl), x ∉ (chainNet W cut base copy k).int := by
  intro x hx hxi
  rcases mem_endLinks dz _ tl x hx with h | h
  · obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 h
    exact (chain_bounds W cut base copy hb hc k).2 _ hxi c hcm rfl
  · obtain ⟨h1, h2, h3⟩ := htl x h
    rcases chain_int_low W cut base copy hc k x hxi h1 with h' | h'
    · exact h3 h'
    · exact h2 h'

/-- Two two-ended chain families agree at every `k` from the base case and the equation of each
copy pair. -/
theorem ends_equal (E : Env) (W : ℕ) (cut tl : List ℕ) (dz : ℕ) (bO : Net) (cO : ℕ → Net)
    (bX : Net) (cX : ℕ → Net) (hD : ∀ x y, labDim E x = labDim E y)
    (hbO : baseOK W cut bO = true) (hcO : ∀ i, copyOK W cut (cO i) = true)
    (hbX : baseOK W cut bX = true) (hcX : ∀ i, copyOK W cut (cX i) = true)
    (htO : ∀ x ∈ tl, x < W ∧ x ∉ cut ∧ x ∉ bO.int) (htX : ∀ x ∈ tl, x < W ∧ x ∉ cut ∧ x ∉ bX.int)
    (s t : ℂ) (a b : ℕ → ℂ) (h0 : Equal E s bO t bX) (h1 : ∀ i, Equal E (a i) (cO i) (b i) (cX i)) :
    ∀ k, Equal E (s * ∏ i ∈ range k, a i) (endsNet W cut tl dz bO cO k)
      (t * ∏ i ∈ range k, b i) (endsNet W cut tl dz bX cX k) := by
  intro k
  have h := chain_equal E W cut bO cO bX cX hD hbO hcO hbX hcX s t a b h0 h1 k
  have hj := Equal.join E h (endLinks dz (cut.map (· + k * W)) tl) (cut.map (· + k * W) ++ tl)
    ((chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W) ++ tl))
    (ends_off W cut tl dz bO cO hbO hcO htO k) (ends_off W cut tl dz bX cX hbX hcX htX k)
    (fun x hx => by
      by_cases hm : x ∈ cut.map (· + k * W) ++ tl
      · exact Or.inl hm
      · exact Or.inr (List.mem_filter.2 ⟨hx, by simpa using hm⟩))
  exact hj.reorder E (B' := endsNet W cut tl dz bX cX k) (List.Perm.refl _) (List.Perm.refl _)
    (h.1.filter _)

/-- The identity from the summed label `a` to the summed label `b` dropped, `a` read as `b` in the
rest. -/
theorem Equal.dropLink (E : Env) (C : List Node) (iC bnd : List ℕ) (a b d : ℕ)
    (hda : labDim E a = E.dimv d) (hdb : labDim E b ≤ E.dimv d) (hab : a ≠ b) :
    Equal E 1 ⟨⟨.I, [a], [b], d, 0⟩ :: C, a :: b :: iC, bnd⟩ 1
      ⟨C.map (Node.rename (swapTo a b)), b :: iC, bnd⟩ := by
  refine ⟨List.Perm.refl _, fun σ _ => ?_⟩
  simp only [one_mul, eval]
  rw [sumOver_perm (labDim E) (List.perm_append_singleton a (b :: iC)).symm, sumOver_append]
  apply sumOver_congr
  intro τ _ hr
  have hτb : τ b < E.dimv d := lt_of_lt_of_le (hr b List.mem_cons_self) hdb
  simp only [sumOver, hda, prodVal, List.map_cons, List.prod_cons, val_ident]
  rw [Finset.sum_eq_single (τ b)]
  · have hf : Function.update τ a (τ b) = τ ∘ swapTo a b := by
      funext x
      by_cases hx : x = a
      · subst hx; simp [swapTo]
      · simp [swapTo, hx]
    have hupd : Function.update τ a (τ b) b = τ b := Function.update_of_ne (Ne.symm hab) _ _
    rw [hupd, Function.update_self, hf, List.map_map]
    simp only [tI, hτb, and_self, ↓reduceIte, one_mul]
    congr 1
    refine List.map_congr_left fun n _ => ?_
    simp [val_rename]
  · intro j _ hj
    have hupd : Function.update τ a j b = τ b := Function.update_of_ne (Ne.symm hab) _ _
    simp only [hupd, Function.update_self, tI]
    rw [if_neg (fun h => hj h.1), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 hτb) h

/-- A phaseless Z spider `n` between the summed label `a` and the boundary label `b` dropped, `a`
read as `b` in the rest. -/
theorem Equal.dropSpider (E : Env) (C C' : List Node) (iC iC' bnd : List ℕ) (a b d : ℕ)
    (n : Node) (hn : n = ⟨.Z, [a], [b], d, 0⟩ ∨ n = ⟨.Z, [b], [a], d, 0⟩)
    (hφ : ∀ k, E.phase 0 k = 0) (hd : labDim E b ≤ E.dimv d) (hda : labDim E a = E.dimv d)
    (hab : a ≠ b) (hb : b ∈ bnd) (hbC : b ∉ iC ++ iC') :
    Equal E 1 ⟨C ++ n :: C', iC ++ a :: iC', bnd⟩ 1
      ⟨(C ++ C').map (Node.rename (swapTo a b)), iC ++ iC', bnd⟩ := by
  have hv : ∀ σ : ℕ → ℕ, σ a < E.dimv d →
      val E σ n = val E σ ⟨.I, [b], [a], d, 0⟩ := by
    intro σ ha
    have hz : ∀ u v : ℕ, u < E.dimv d ∨ v < E.dimv d →
        tZ (E.dimv d) (E.phase 0) [u, v] = if u = v then 1 else 0 := by
      intro u v huv
      unfold tZ
      by_cases h : u = v
      · subst h
        have hu : u < E.dimv d := huv.elim id id
        rw [Finset.sum_eq_single u (fun k _ hk => if_neg fun h' => hk (h' u (by simp)).symm)
          (fun h' => absurd (Finset.mem_range.2 hu) h')]
        simp [hφ, ex]
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun k _ =>
          if_neg fun h' => h ((h' u (by simp)).trans (h' v (by simp)).symm)
    rw [val_ident]
    rcases hn with rfl | rfl
    · simp only [val, List.map_cons, List.map_nil, List.cons_append, List.nil_append, tI]
      rw [hz _ _ (Or.inl ha)]
      by_cases h : σ a = σ b
      · rw [if_pos h, if_pos ⟨h.symm, h ▸ ha⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.1.symm)]
    · simp only [val, List.map_cons, List.map_nil, List.cons_append, List.nil_append, tI]
      rw [hz _ _ (Or.inr ha)]
      by_cases h : σ b = σ a
      · rw [if_pos h, if_pos ⟨h, h ▸ ha⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.1)]
  have h1 : Equal E 1 ⟨C ++ n :: C', iC ++ a :: iC', bnd⟩ 1
      ⟨C ++ ⟨.I, [b], [a], d, 0⟩ :: C', iC ++ a :: iC', bnd⟩ := by
    refine ⟨List.Perm.refl _, fun σ _ => ?_⟩
    simp only [one_mul, eval]
    refine sumOver_congr _ _ _ _ _ fun τ _ hr => ?_
    have ha : τ a < E.dimv d := hda ▸ hr a (by simp)
    simp only [prodVal, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [hv τ ha]
  have h2 := Equal.dropIdentity E (C ++ C') (iC ++ iC') bnd a b d hd hda hab hb hbC
  refine h1.trans ((Equal.reorderL E h2 ?_ ?_ (List.Perm.refl _)))
  · exact (List.perm_append_singleton _ _).trans List.perm_middle.symm
  · exact (List.perm_append_singleton _ _).trans List.perm_middle.symm

/-- `X = Y` carried to `X' = Y'` along `X = X'` and `Y = Y'` under unit scalars. -/
theorem Equal.close {E : Env} {s t : ℂ} {X Y X' Y' : Net} (h : Equal E s X t Y)
    (hX : Equal E 1 X 1 X') (hY : Equal E 1 Y 1 Y') : Equal E s X' t Y' := by
  have h1 := (hX.symm.mul_trans h).mul_trans hY
  simpa using h1

/-- `endsNet` with its boundary by `chainBnd`. -/
def endsFast (W : ℕ) (cut tl : List ℕ) (dz : ℕ) (base : Net) (copy : ℕ → Net) (k : ℕ) : Net :=
  ⟨endLinks dz (cut.map (· + k * W)) tl ++ (chainNet W cut base copy k).nodes,
    (cut.map (· + k * W) ++ tl) ++ (chainNet W cut base copy k).int,
    (chainBnd W cut base copy k []).filter (· ∉ tl)⟩

theorem endsNet_eq_fast (W : ℕ) (cut tl : List ℕ) (dz : ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ) :
    endsNet W cut tl dz base copy k = endsFast W cut tl dz base copy k := by
  unfold endsNet endsFast
  rw [chainBnd_eq W cut base copy hb hc, List.append_nil, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [List.mem_append, not_or, Bool.decide_and, Bool.and_comm]

end ArchytasZX
