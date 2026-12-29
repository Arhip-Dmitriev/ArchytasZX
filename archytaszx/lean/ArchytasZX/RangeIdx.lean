/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.IdxCount

/-!
# Diagrams with boxes read as families over ranges

`cells Ns`: the words with digit `i` below `Ns[i]`, the copies of nested boxes. `X.Reads n E A leg num`:
the family `A` has the legs, links, slots and node copies of the diagram `X` at `n`, `leg` the leg of a
port, `num j` the slot family of the boundary template `j`. `reads_equal`: an equation between two such
families is one between the expansions.
-/

namespace ArchytasZX

theorem GFam.ev_congr {A : GFam} {σ τ : Lab → ℕ} (h : ∀ b, A.B b → σ b = τ b) : A.ev σ = A.ev τ := by
  classical
  unfold GFam.ev RSet.ev
  refine Finset.sum_congr rfl fun ν _ => ?_
  have : A.r.Pins σ (ext A.r.S ν) ↔ A.r.Pins τ (ext A.r.S ν) := by
    unfold RSet.Pins
    refine and_congr Iff.rfl (forall₂_congr fun b hb => ?_)
    rw [h b (GFam.mem_B.1 hb)]
  simp only [this]

/-- A linear fact about the length of a list of legs. -/
macro "glen" : tactic => `(tactic|
  (simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] <;> omega))

/-- The legs of a node have one dimension index. -/
macro "gside" : tactic => `(tactic|
  (simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false,
    false_or] at * <;> omega))

/-- Two words with equal digits. -/
macro "gword" : tactic => `(tactic|
  ((repeat (first
    | rfl
    | (refine congrArg₂ List.cons ?_ ?_ <;> [omega; skip]))); done))

namespace IDiagram

/-- The words with digit `i` below `Ns[i]`. -/
def cells : List ℕ → List (List ℕ)
  | [] => [[]]
  | N :: Ns => (List.range N).flatMap fun j => (cells Ns).map fun s => j :: s

theorem mem_cons_cells {c : List ℕ} {N : ℕ} {Ns : List ℕ} :
    c ∈ cells (N :: Ns) ↔ ∃ j < N, ∃ s ∈ cells Ns, c = j :: s := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm]

theorem mem_cells0 {c : List ℕ} : c ∈ cells [] ↔ True ∧ c = [] := by simp [cells]

theorem mem_cells1 {c : List ℕ} {N : ℕ} : c ∈ cells [N] ↔ ∃ j, j < N ∧ c = [j] := by
  simp [mem_cons_cells, cells]

theorem mem_cells2 {c : List ℕ} {N M : ℕ} :
    c ∈ cells [N, M] ↔ ∃ j k, (j < N ∧ k < M) ∧ c = [j, k] := by
  simp only [mem_cons_cells (Ns := [M]), mem_cells1]
  constructor
  · rintro ⟨j, hj, _, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨j, k, ⟨hj, hk⟩, rfl⟩
  · rintro ⟨j, k, ⟨hj, hk⟩, rfl⟩
    exact ⟨j, hj, _, ⟨k, hk, rfl⟩, rfl⟩

theorem mem_cells3 {c : List ℕ} {N M L : ℕ} :
    c ∈ cells [N, M, L] ↔ ∃ j k l, (j < N ∧ k < M ∧ l < L) ∧ c = [j, k, l] := by
  simp only [mem_cons_cells (Ns := [M, L]), mem_cells2]
  constructor
  · rintro ⟨j, hj, _, ⟨k, l, ⟨hk, hl⟩, rfl⟩, rfl⟩
    exact ⟨j, k, l, ⟨hj, hk, hl⟩, rfl⟩
  · rintro ⟨j, k, l, ⟨hj, hk, hl⟩, rfl⟩
    exact ⟨j, hj, _, ⟨k, l, ⟨hk, hl⟩, rfl⟩, rfl⟩

theorem mem_pairs {c : List ℕ} {N : ℕ} :
    c ∈ pairsTo N ↔ ∃ j k, (j < k ∧ k < N) ∧ c = [j, k] := by
  simp only [mem_pairsTo, and_assoc]

theorem nodup_cells : ∀ Ns : List ℕ, (cells Ns).Nodup
  | [] => by simp [cells]
  | N :: Ns => by
    refine List.nodup_flatMap.2 ⟨fun j _ => (nodup_cells Ns).map fun a b h => by simpa using h, ?_⟩
    refine (List.nodup_range (n := N)).imp fun {a b} h c hc hc' => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨s', -, e⟩ := List.mem_map.1 hc'
    exact h (List.cons.inj e).1.symm

variable {X Y : IDiagram} {n m : ℕ} {E : Env}

/-- Equal legs of one node template. -/
theorem iend_congr {t : ℕ} {o : Bool} {c c' : List ℕ} {k k' : ℕ} (h : c = c') (e : k = k') :
    (⟨t, c, o, k⟩ : IEnd) = ⟨t, c', o, k'⟩ := by rw [h, e]

/-- What holds for every leg of every template holds for every leg. -/
theorem legs_by {P : IEnd → Prop} (h : ∀ q ∈ X.nodes.zipIdx, ∀ c ∈ q.1.idx n,
    (∀ k < (q.1.outs n c).length, P ⟨q.2, c, true, k⟩) ∧
      ∀ k < (q.1.ins n c).length, P ⟨q.2, c, false, k⟩) : ∀ e, X.Leg n e → P e := by
  rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
  have := h (x, t) (mem_zip.2 hx) c hc
  cases o
  · exact this.2 k hk
  · exact this.1 k hk

/-- The slot labels in slot order. -/
def slotL (X : IDiagram) (n : ℕ) (num : ℕ → ℕ) : List Lab :=
  (X.outs ++ X.ins).zipIdx.flatMap fun q => (q.1.idx n).map fun c => (num q.2, c, [])

theorem mem_slotL {num : ℕ → ℕ} (j : ℕ) {b : ISlot} (h : (X.outs ++ X.ins)[j]? = some b) {c : List ℕ}
    (hc : c ∈ b.idx n) : ((num j, c, []) : Lab) ∈ X.slotL n num :=
  List.mem_flatMap.2 ⟨(b, j), List.mem_zipIdx_iff_getElem?.2 h, List.mem_map.2 ⟨c, hc, rfl⟩⟩

/-- `A` is the diagram `X` at `n`. -/
structure Reads (X : IDiagram) (n : ℕ) (E : Env) (A : GFam) (leg : Lab → IEnd) (num : ℕ → ℕ) :
    Prop where
  port : ∀ p, A.S p → X.Leg n (leg p) ∧ E.dimv (X.legDim n (leg p)) = A.dim p ∧
    (((leg p).node, (leg p).copy, []) : Lab) = A.own p ∧ (leg p).out = A.out p
  inj : ∀ p, A.S p → ∀ q, A.S q → leg p = leg q → p = q
  onto : ∀ e, X.Leg n e → ∃ p, A.S p ∧ leg p = e
  link : ∀ k, A.K k → ∃ w ∈ X.wires, ∃ s ∈ w.idx n, w.a n s = leg k.1 ∧ w.b n s = leg k.2
  link_onto : ∀ w ∈ X.wires, ∀ s ∈ w.idx n, ∃ k, A.K k ∧ leg k.1 = w.a n s ∧ leg k.2 = w.b n s
  slot : ∀ q ∈ (X.outs ++ X.ins).zipIdx, ∀ c ∈ q.1.idx n,
    A.B (num q.2, c, []) ∧ leg (A.slot (num q.2, c, [])) = q.1.leg n c
  slot_onto : ∀ b, A.B b → b ∈ X.slotL n num
  copy : ∀ x, A.N x → (X.fam E n).N x ∧
    (X.fam E n).kind x = (A.kind x).map fun p => (leg p).lab
  copy_onto : ∀ q ∈ X.nodes.zipIdx, ∀ c ∈ q.1.idx n, A.N (q.2, c, [])

variable {A C : GFam} {leg leg' : Lab → IEnd} {num num' : ℕ → ℕ}

/-- A function with a left inverse is injective. -/
theorem inj_of (g : IEnd → Lab) (h : ∀ p, A.S p → g (leg p) = p) :
    ∀ p, A.S p → ∀ q, A.S q → leg p = leg q → p = q := fun p hp q hq e => by
  rw [← h p hp, ← h q hq, e]

section At

variable {l : Place} {e : IEnd} {t : ℕ} {s : List ℕ}

theorem at_out {b : ISlot} (h : l = .out t s) (hb : X.outs[t]? = some b) (hs : s ∈ b.idx n)
    (he : b.leg n s = e) : X.At n e l := by
  subst h
  show ∃ b, X.outs[t]? = some b ∧ s ∈ b.idx n ∧ b.leg n s = e
  exact ⟨b, hb, hs, he⟩

theorem at_inp {b : ISlot} (h : l = .inp t s) (hb : X.ins[t]? = some b) (hs : s ∈ b.idx n)
    (he : b.leg n s = e) : X.At n e l := by
  subst h
  show ∃ b, X.ins[t]? = some b ∧ s ∈ b.idx n ∧ b.leg n s = e
  exact ⟨b, hb, hs, he⟩

theorem at_fst {w : IWire} (h : l = .fst t s) (hb : X.wires[t]? = some w) (hs : s ∈ w.idx n)
    (he : w.a n s = e) : X.At n e l := by
  subst h
  show ∃ w, X.wires[t]? = some w ∧ s ∈ w.idx n ∧ w.a n s = e
  exact ⟨w, hb, hs, he⟩

theorem at_snd {w : IWire} (h : l = .snd t s) (hb : X.wires[t]? = some w) (hs : s ∈ w.idx n)
    (he : w.b n s = e) : X.At n e l := by
  subst h
  show ∃ w, X.wires[t]? = some w ∧ s ∈ w.idx n ∧ w.b n s = e
  exact ⟨w, hb, hs, he⟩

end At

theorem Reads.slots_eq (r : X.Reads n E A leg num) :
    X.slots n = (X.slotL n num).map fun b => leg (A.slot b) := by
  unfold slots slotL
  rw [zip_flatMap (X.outs ++ X.ins), List.map_flatMap]
  refine List.flatMap_congr fun q hq => ?_
  rw [List.map_map]
  exact List.map_congr_left fun c hc => (r.slot q hq c hc).2.symm

theorem Reads.mem_B (r : X.Reads n E A leg num) {b : Lab} (hb : b ∈ X.slotL n num) : A.B b := by
  obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact (r.slot q hq c hc).1

/-- The value of the diagram is that of the family, slot `i` read at the label `i` of `slotL`. -/
theorem Reads.ev (r : X.Reads n E A leg num) (h : X.Good n) (σ : Lab → ℕ) :
    (X.fam E n).ev σ = A.ev fun b => σ (0, [(X.slotL n num).idxOf b], []) := by
  classical
  set f : Lab → Lab := fun p => (leg p).lab with hf
  set g : Lab → Lab := fun q => if h : ∃ p, A.S p ∧ f p = q then h.choose else q with hg
  have gf : ∀ p, A.S p → g (f p) = p := fun p hp => by
    have hx : ∃ p', A.S p' ∧ f p' = f p := ⟨p, hp, rfl⟩
    rw [hg]
    simp only [dif_pos hx]
    exact r.inj _ hx.choose_spec.1 _ hp (IEnd.lab_inj hx.choose_spec.2)
  have hl : (X.slots n).length = (X.slotL n num).length := by rw [r.slots_eq, List.length_map]
  have hsl : ∀ i (hi : i < (X.slots n).length),
      (X.slots n)[i] = leg (A.slot ((X.slotL n num)[i]'(hl ▸ hi))) := fun i hi => by
    simp only [r.slots_eq, List.getElem_map]
  have hnd : (X.slotL n num).Nodup := by
    have := (List.nodup_append.1 h.once).1
    rw [r.slots_eq] at this
    exact List.Nodup.of_map _ this
  set β : Lab → Lab := fun c => (X.slotL n num).getD (c.2.1.getD 0 0) (0, [], []) with hβ
  have hβi : ∀ i (hi : i < (X.slots n).length), β (0, [i], []) = (X.slotL n num)[i]'(hl ▸ hi) :=
    fun i hi => by
      have hi' : i < (X.slotL n num).length := hl ▸ hi
      simp [hβ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have hslot : ∀ i (hi : i < (X.slots n).length),
      (X.fam E n).slot (0, [i], []) = (X.slots n)[i].lab := fun i hi => by
    simp [fam, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have m : GFam.Map A (X.fam E n) f g id id β := by
    refine ⟨fun p hp => ?_, ?_, fun k hk => ?_, ?_, ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := r.port p hp
      refine ⟨⟨_, h1, rfl⟩, gf p hp, ?_, h3, ?_⟩
      · show E.dimv (X.legDim n (IEnd.of (leg p).lab)) = _
        rw [IEnd.of_lab, h2]
      · rw [← h4]
        show ((leg p).lab.2.1.getD 0 0 == 1) = _
        generalize leg p = e
        obtain ⟨t, c, o, k⟩ := e
        cases o <;> rfl
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨p, hp, rfl⟩ := r.onto e he
      exact ⟨by rw [show (leg p).lab = f p from rfl, gf p hp]; exact hp,
        by rw [show (leg p).lab = f p from rfl, gf p hp]⟩
    · obtain ⟨w, hw, s, hs, e1, e2⟩ := r.link k hk
      obtain ⟨l1, l2⟩ := A.link k hk
      exact .inl ⟨w, hw, s, hs, e1 ▸ (r.port _ l1).1, e2 ▸ (r.port _ l2).1, by rw [e1, e2]⟩
    · rintro _ ⟨w, hw, s, hs, -, -, rfl⟩
      obtain ⟨k, hk, e1, e2⟩ := r.link_onto w hw s hs
      obtain ⟨l1, l2⟩ := A.link k hk
      refine .inl ?_
      show A.K (g (w.a n s).lab, g (w.b n s).lab)
      rw [← e1, ← e2, show (leg k.1).lab = f k.1 from rfl, show (leg k.2).lab = f k.2 from rfl,
        gf _ l1, gf _ l2]
      exact hk
    · rintro _ ⟨i, hi, -, rfl⟩
      rw [hβi i hi]
      exact ⟨r.mem_B (List.getElem_mem _), by rw [hslot i hi, hsl i hi]⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (r.slot_onto b hb)
      have hi' : i < (X.slots n).length := hl ▸ hi
      exact ⟨(0, [i], []), ⟨i, hi', (h.legs _).1 (List.mem_append_left _ (List.getElem_mem hi')), rfl⟩,
        hβi i hi'⟩
    · exact ⟨(r.copy x hx).1, rfl, (r.copy x hx).2⟩
    · rintro _ ⟨x, t, hx, c, hc, rfl⟩
      exact ⟨r.copy_onto (x, t) (mem_zip.2 hx) c hc, rfl⟩
  rw [GFam.ev_map m]
  refine GFam.ev_congr ?_
  rintro _ ⟨i, hi, -, rfl⟩
  show σ (0, [i], []) = σ (0, [(X.slotL n num).idxOf (β (0, [i], []))], [])
  rw [hβi i hi, hnd.idxOf_getElem]

/-- An equation between two families is one between the diagrams they are. -/
theorem reads_equal {s t : ℂ} (h : X.Good n) (h' : Y.Good m) (r : X.Reads n E A leg num)
    (r' : Y.Reads m E C leg' num') (hb : X.slotL n num = Y.slotL m num')
    (hd : ∀ b, A.B b → X.legDim n (leg (A.slot b)) = Y.legDim m (leg' (C.slot b)))
    (e : ∀ σ, s * A.ev σ = t * C.ev σ) : DEqual E s (X.expand n) t (Y.expand m) := by
  refine idx_equal h h' ?_ fun σ => ?_
  · rw [r.slots_eq, r'.slots_eq, ← hb, List.map_map, List.map_map]
    exact List.map_congr_left fun b hb' => hd b (r.mem_B hb')
  · rw [r.ev h, r'.ev h', ← hb]
    exact e _

end IDiagram

end ArchytasZX
