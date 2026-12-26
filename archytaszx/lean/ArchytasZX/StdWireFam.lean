/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainMeet
import ArchytasZX.StdFam
import ArchytasZX.StdWire

/-!
# Phaseless `1 -> 1` spiders beside the boxes of a family diagram

`fam_thin`: such spiders of the template, outside the boxes, taken away from the expansion keep its
entry at every count.
-/

namespace ArchytasZX

open Finset

namespace FamDiagram

open Diagram

variable {F : FamDiagram} {n : ℕ} {f : ℕ → ℕ → ℕ}

/-- Every leg has one dimension index in all copies, the same at both ends of a wire. -/
def FamTyped (F : FamDiagram) : Prop :=
  F.legs = [] ∧ F.base.Typed ∧
  (∀ l ∈ F.links, F.base.portDim l.l1 = F.base.portDim l.l2 ∧
    F.base.portDim l.e1 = F.base.portDim l.l2 ∧ F.base.portDim l.e2 = F.base.portDim l.l2) ∧
  ∀ p ∈ F.pairs, p.node.ins = [F.base.portDim p.left] ∧ p.node.outs = [F.base.portDim p.right]

instance : Decidable F.FamTyped := by unfold FamTyped; infer_instance

/-- `xs` are phaseless `1 -> 1` spiders of the template outside the boxes, without an index. -/
def ThinIds (F : FamDiagram) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, F.base.IsThin x ∧ F.base.boxed x = false ∧ (F.ph.lookup x).isNone ∧
    (F.dim.lookup x).isNone

instance (xs : List ℕ) : Decidable (F.ThinIds xs) := by unfold ThinIds; infer_instance

theorem legDim_one (h : F.legs = []) (q : Port) (j : ℕ) : F.legDim n q j = F.base.portDim q := by
  simp [legDim, ixAt, h]

theorem filter_id {ns : List DNode} (h : (ns.map (·.id)).Nodup) {y : DNode} (hy : y ∈ ns) :
    ns.filter (fun m => decide (m.id = y.id)) = [y] := by
  induction ns with
  | nil => simp at hy
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [List.filter_cons_of_pos (by simp)]
      refine congrArg _ (List.filter_eq_nil_iff.2 fun m hm => ?_)
      simp only [decide_eq_true_eq]
      exact fun e => h.1 (e ▸ List.mem_map_of_mem hm)
    · rw [List.filter_cons_of_neg (by
        simp only [decide_eq_true_eq]
        exact fun e => h.1 (e ▸ List.mem_map_of_mem hy))]
      exact ih h.2 hy

namespace Read

variable (R : F.Read n f) (h : F.FamFit)

include R h

theorem typed (t : F.FamTyped) : (F.famExpand n).Typed := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  intro w hw
  rw [R.wires] at hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
  refine (R.dim_key h hk).trans ?_
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨v, hv, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
      refine Eq.trans ?_ (R.dim_at h (q := v.2) (j := j) (t := 0) (mem_places_wire hv (by simp))
        (by rw [← boxed_wire h hv]; exact hj) (by rw [one_wire h hv (by simp)]; omega)).symm
      simp only [keyDim, legDim_one t0]
      exact t1 v hv
    · obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
      have hs := List.mem_range.1 hs
      obtain ⟨-, b2, b3, -⟩ := h.2.2.2.1 l hl
      obtain ⟨d1, d2, d3⟩ := t2 l hl
      have e : F.keyDim n (.link l s) = F.base.portDim l.l2 := by
        simp only [keyDim, legDim_one t0]
        split_ifs
        exacts [d3, d1]
      rw [e]
      simp only [FWire.ends]
      split_ifs with h0
      · refine ((R.dim_at h (q := l.e1) (j := 0) (t := 0) (mem_places_link hl (by simp))
          (by simp [cps, b3]) (by rw [one_link h hl (by simp)]; omega)).trans ?_).symm
        rw [legDim_one t0, d2]
      · refine ((R.dim_at h (q := l.l2) (j := s) (t := 0) (mem_places_link hl (by simp))
          (by simp [cps, b2]; omega) (by rw [one_link h hl (by simp)]; omega)).trans ?_).symm
        rw [legDim_one t0]
  · obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk
    have hp := List.fst_mem_of_mem_zipIdx hq
    obtain ⟨-, b2, -, -⟩ := h.2.2.2.2 _ hp
    obtain ⟨p1, p2⟩ := t3 _ hp
    obtain ⟨r1, r2⟩ := mem_jk.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · obtain ⟨y, hy, e1, e2⟩ : ∃ y ∈ F.pairNodes n q.2 q.1, y.id = F.pid n q.2 r.1 r.2 ∧
          y.ins = q.1.node.ins := ⟨_, List.mem_map_of_mem hr, rfl, rfl⟩
      have hX : y ∈ (F.famExpand n).nodes := by
        rw [R.nodes]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, hy⟩)
      have := portDim_leg (R.ids h) hX false 0
      rw [e1, e2, p1] at this
      simp only [keyDim, legDim_one t0]
      exact this.symm
    · refine Eq.trans ?_ (R.dim_at h (mem_places_pair hp (by simp)) (by simp [cps, b2]; omega)
        (by rw [cnt_right h hp]; omega)).symm
      simp only [keyDim, legDim_one t0, p2]
      rfl

theorem thin {x : ℕ} (hx : F.base.IsThin x) (hb : F.base.boxed x = false)
    (h1 : (F.ph.lookup x).isNone) (h2 : (F.dim.lookup x).isNone) (h3 : F.legs = []) :
    (F.famExpand n).IsThin x := by
  obtain ⟨⟨hn, -⟩, -⟩ := hx
  obtain ⟨kd, d, hk, hf⟩ : ∃ (kd : Kind) (d : ℕ), (kd = .Z ∨ kd = .I) ∧
      F.base.nodes.filter (fun m => decide (m.id = x)) = [⟨x, kd, d, 0, [d], [d]⟩] :=
    hn.elim (fun h => ⟨_, _, .inl rfl, h⟩) fun h => ⟨_, _, .inr rfl, h⟩
  set y : DNode := ⟨x, kd, d, 0, [d], [d]⟩
  have hy : y ∈ F.base.nodes := by
    have : y ∈ F.base.nodes.filter fun m => decide (m.id = x) := by rw [hf]; simp
    exact (List.mem_filter.1 this).1
  have c1 : ∀ o i, F.cnt n 0 ⟨x, o, i⟩ = 1 := by
    intro o i
    have hp : ∀ p ∈ F.pairs, p.left ≠ ⟨x, o, i⟩ ∧ p.right ≠ ⟨x, o, i⟩ := by
      intro p hp
      obtain ⟨b1, b2, -⟩ := h.2.2.2.2 _ hp
      constructor <;> intro e
      · rw [e] at b1; simp [hb] at b1
      · rw [e] at b2; simp [hb] at b2
    have a1 : F.pairs.any (fun p => decide (p.left = ⟨x, o, i⟩)) = false :=
      List.any_eq_false.2 fun p hp' => by simpa using (hp p hp').1
    have a2 : F.pairs.any (fun p => decide (p.right = ⟨x, o, i⟩)) = false :=
      List.any_eq_false.2 fun p hp' => by simpa using (hp p hp').2
    simp [cnt, a1, a2]
  have cy : F.copyOf n f 0 y = y := by
    have s1 : ∀ o, F.side n x 0 o [d] = [d] := fun o => by
      simp [side, growC, ixAt, h3, c1]
    have p1 : ixAt n F.ph x 0 0 = 0 := by simp [ixAt, Option.isNone_iff_eq_none.1 h1]
    have p2 : ixAt n F.dim x 0 d = d := by simp [ixAt, Option.isNone_iff_eq_none.1 h2]
    unfold copyOf
    simp only [y, s1, p1, p2, R.named.own x hb]
  have hX : y ∈ (F.famExpand n).nodes := by
    rw [R.nodes]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨0, ?_, cy⟩⟩)
    show 0 ∈ cps n (F.base.boxed x)
    simp [cps, hb]
  have hd : ∀ o, (F.famExpand n).portDim ⟨x, o, 0⟩ = d := fun o => by
    refine (portDim_leg (R.ids h) hX o 0).trans ?_
    split_ifs <;> rfl
  have hff : (F.famExpand n).nodes.filter (fun m => decide (m.id = x)) = [y] :=
    filter_id (R.ids h) hX
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩⟩
  · show _ = [(⟨x, .Z, (F.famExpand n).portDim ⟨x, true, 0⟩, 0,
        [(F.famExpand n).portDim ⟨x, true, 0⟩], [(F.famExpand n).portDim ⟨x, true, 0⟩]⟩ : DNode)] ∨
      _ = [(⟨x, .I, (F.famExpand n).portDim ⟨x, true, 0⟩, 0,
        [(F.famExpand n).portDim ⟨x, true, 0⟩], [(F.famExpand n).portDim ⟨x, true, 0⟩]⟩ : DNode)]
    rw [hd]
    rcases hk with rfl | rfl
    exacts [.inl hff, .inr hff]
  · show _ = [(⟨x, .Z, (F.famExpand n).portDim ⟨x, false, 0⟩, 0,
        [(F.famExpand n).portDim ⟨x, false, 0⟩], [(F.famExpand n).portDim ⟨x, false, 0⟩]⟩ : DNode)] ∨
      _ = [(⟨x, .I, (F.famExpand n).portDim ⟨x, false, 0⟩, 0,
        [(F.famExpand n).portDim ⟨x, false, 0⟩], [(F.famExpand n).portDim ⟨x, false, 0⟩]⟩ : DNode)]
    rw [hd]
    rcases hk with rfl | rfl
    exacts [.inl hff, .inr hff]

end Read

/-- Phaseless `1 -> 1` spiders outside the boxes taken away from the expansion keep its entry, at
every count. -/
theorem fam_thin (h : F.FamFit) (t : F.FamTyped) {xs : List ℕ} (hx : F.ThinIds xs) (E : Env)
    (hφ : ∀ j, E.phase 0 j = 0) (n : ℕ) :
    Drop E (F.famExpand n) ((F.famExpand n).thinAll xs) := by
  obtain ⟨f, R⟩ := exists_read h n
  exact eval_thinAll E hφ xs (R.good h) (R.typed h t)
    (fun x hm => let ⟨a, b, c, d⟩ := hx.2 x hm; R.thin h a b c d t.1) hx.1

theorem inRange_of {E : Env} {X Y : Diagram} (d : Drop E X Y) {σ : ℕ → ℕ} (h : Y.InRange E σ) :
    X.InRange E σ := fun i hi => by
  have := congrArg List.length d.bdims
  simp only [bdims, List.length_map] at this
  rw [← d.bdims]
  exact h i (by omega)

/-- An equation of the expansion as one of the expansion without the spiders `xs`. -/
theorem thin_left {E : Env} {n : ℕ} {s t : ℂ} {G : Diagram} {xs : List ℕ} (h : F.FamFit)
    (ht : F.FamTyped) (hx : F.ThinIds xs) (hφ : ∀ j, E.phase 0 j = 0)
    (e : DEqual E s (F.famExpand n) t G) : DEqual E s ((F.famExpand n).thinAll xs) t G := by
  have d := fam_thin h ht hx E hφ n
  exact ⟨d.bdims.trans e.1, fun σ hσ => by rw [d.eval σ (inRange_of d hσ)]; exact e.2 σ (inRange_of d hσ)⟩

theorem thin_right {E : Env} {n : ℕ} {s t : ℂ} {G : Diagram} {xs : List ℕ} (h : F.FamFit)
    (ht : F.FamTyped) (hx : F.ThinIds xs) (hφ : ∀ j, E.phase 0 j = 0)
    (e : DEqual E s G t (F.famExpand n)) : DEqual E s G t ((F.famExpand n).thinAll xs) :=
  DEqual_symm (thin_left h ht hx hφ (DEqual_symm e))

end FamDiagram

end ArchytasZX
