/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeNet

/-!
# Diagrams with general boxes at given counts

A label `(i, t, w)` is the copy of the family `i` at the numbers `t` and the words `w`. An `RSet` lists the port copies `S`, the linked
pairs `K`, the boundary slots `B` with the port of each, and the node copies `N` with their
weights, all as finite sets of labels; `ev` is its value at the slot digits `σ`.

`ev_map` renames labels (tidy, relabel, join_items), `ev_cut` opens links, `ev_split` is the
product over places no link joins (parts, copies).
-/

namespace ArchytasZX

open Finset

/-- A family, and the numbers and the words of a copy of it. -/
abbrev Lab := ℕ × List ℕ × List (List ℕ)

/-- A diagram with general boxes at given counts. -/
structure RSet where
  S : Finset Lab
  dim : Lab → ℕ
  K : Finset (Lab × Lab)
  B : Finset Lab
  slot : Lab → Lab
  N : Finset Lab
  w : Lab → (Lab → ℕ) → ℂ

/-- Digits on the labels of `S`, 0 elsewhere. -/
def ext (S : Finset Lab) (ν : S → ℕ) : Lab → ℕ := fun p => if h : p ∈ S then ν ⟨p, h⟩ else 0

theorem ext_mem {S : Finset Lab} (ν : S → ℕ) {p : Lab} (h : p ∈ S) : ext S ν p = ν ⟨p, h⟩ :=
  dite_eq_left h

namespace RSet

variable (G H : RSet)

/-- Linked digits agree, slot digits are those of `σ`. -/
def Pins (σ ν : Lab → ℕ) : Prop :=
  (∀ k ∈ G.K, ν k.1 = ν k.2) ∧ ∀ b ∈ G.B, ν (G.slot b) = σ b

open Classical in
/-- The value at the slot digits `σ`. -/
noncomputable def ev (σ : Lab → ℕ) : ℂ :=
  ∑ ν ∈ digitsOver (fun p : G.S => G.dim p),
    if G.Pins σ (ext G.S ν) then ∏ n ∈ G.N, G.w n (ext G.S ν) else 0

/-- Links join ports, slots are at ports, and node weights read the ports only. -/
structure Ok : Prop where
  link : ∀ k ∈ G.K, k.1 ∈ G.S ∧ k.2 ∈ G.S
  slot : ∀ b ∈ G.B, G.slot b ∈ G.S
  node : ∀ n ∈ G.N, ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → G.w n ν = G.w n ν'

variable {G H}

/-- `f` renames the ports with inverse `g`, `fN` the nodes with inverse `gN`; `β` names the slot
of `G` at each slot of `H`. -/
structure Map (G H : RSet) (f g fN gN β : Lab → Lab) : Prop where
  into : ∀ p ∈ G.S, f p ∈ H.S ∧ g (f p) = p ∧ H.dim (f p) = G.dim p
  back : ∀ p ∈ H.S, g p ∈ G.S ∧ f (g p) = p
  link : ∀ k ∈ G.K, (f k.1, f k.2) ∈ H.K ∨ (f k.2, f k.1) ∈ H.K
  link_back : ∀ k ∈ H.K, (g k.1, g k.2) ∈ G.K ∨ (g k.2, g k.1) ∈ G.K
  slot : ∀ b ∈ H.B, β b ∈ G.B ∧ H.slot b = f (G.slot (β b))
  slot_onto : ∀ b ∈ G.B, ∃ c ∈ H.B, β c = b
  node : ∀ n ∈ G.N, fN n ∈ H.N ∧ gN (fN n) = n
  node_back : ∀ n ∈ H.N, gN n ∈ G.N ∧ fN (gN n) = n
  weight : ∀ n ∈ G.N, ∀ ν : Lab → ℕ, H.w (fN n) ν = G.w n fun p => ν (f p)

theorem ev_map (hG : G.Ok) (hH : H.Ok) {f g fN gN β : Lab → Lab} (m : Map G H f g fN gN β)
    (σ : Lab → ℕ) : G.ev σ = H.ev fun b => σ (β b) := by
  classical
  unfold ev
  refine Finset.sum_bij' (fun ν _ p => ext G.S ν (g p)) (fun ν _ p => ext H.S ν (f p)) ?_ ?_ ?_ ?_ ?_
  · intro ν h
    rw [mem_digitsOver] at h ⊢
    rintro ⟨p, hp⟩
    have h1 := m.back p hp
    have h2 := (m.into _ h1.1).2.2
    rw [h1.2] at h2
    simp only [ext_mem ν h1.1, h2]
    exact h ⟨_, h1.1⟩
  · intro ν h
    rw [mem_digitsOver] at h ⊢
    rintro ⟨p, hp⟩
    have h1 := m.into p hp
    simp only [ext_mem ν h1.1, ← h1.2.2]
    exact h ⟨_, h1.1⟩
  · intro ν _
    funext ⟨p, hp⟩
    have h1 := m.into p hp
    simp only [ext_mem _ h1.1, h1.2.1, ext_mem ν hp]
  · intro ν _
    funext ⟨p, hp⟩
    have h1 := m.back p hp
    simp only [ext_mem _ h1.1, h1.2, ext_mem ν hp]
  · intro ν _
    have key : ∀ p ∈ G.S, ext H.S (fun p => ext G.S ν (g p)) (f p) = ext G.S ν p := by
      intro p hp
      have h1 := m.into p hp
      rw [ext_mem _ h1.1]
      simp only [h1.2.1]
    have key' : ∀ p ∈ H.S, ext H.S (fun p => ext G.S ν (g p)) p = ext G.S ν (g p) :=
      fun p hp => ext_mem _ hp
    have hp : G.Pins σ (ext G.S ν) ↔
        H.Pins (fun b => σ (β b)) (ext H.S fun p => ext G.S ν (g p)) := by
      constructor
      · rintro ⟨hl, hb⟩
        refine ⟨fun k hk => ?_, fun b hb' => ?_⟩
        · rw [key' _ (hH.link k hk).1, key' _ (hH.link k hk).2]
          rcases m.link_back k hk with h | h
          · exact hl _ h
          · exact (hl _ h).symm
        · obtain ⟨h1, h2⟩ := m.slot b hb'
          rw [h2, key _ (hG.slot _ h1)]
          exact hb _ h1
      · rintro ⟨hl, hb⟩
        refine ⟨fun k hk => ?_, fun b hb' => ?_⟩
        · rw [← key _ (hG.link k hk).1, ← key _ (hG.link k hk).2]
          rcases m.link k hk with h | h
          · exact hl _ h
          · exact (hl _ h).symm
        · obtain ⟨c, hc, rfl⟩ := m.slot_onto b hb'
          have := hb c hc
          rw [(m.slot c hc).2, key _ (hG.slot _ hb')] at this
          exact this
    have hq : ∏ n ∈ G.N, G.w n (ext G.S ν) =
        ∏ n ∈ H.N, H.w n (ext H.S fun p => ext G.S ν (g p)) := by
      refine Finset.prod_bij' (fun n _ => fN n) (fun n _ => gN n) (fun n h => (m.node n h).1)
        (fun n h => (m.node_back n h).1) (fun n h => (m.node n h).2)
        (fun n h => (m.node_back n h).2) fun n hn => ?_
      rw [m.weight n hn]
      exact hG.node n hn _ _ fun p hp => (key p hp).symm
    simp only [hp, hq]

/-- `G` with other links and slots. -/
def withCut (G : RSet) (K : Finset (Lab × Lab)) (B : Finset Lab) (slot : Lab → Lab) : RSet :=
  { G with K := K, B := B, slot := slot }

/-- `G` is `withCut K B slot` with the slot pairs `R` joined. -/
structure Cut (G : RSet) (K : Finset (Lab × Lab)) (B : Finset Lab) (slot : Lab → Lab)
    (R : Finset (Lab × Lab)) : Prop where
  link : ∀ k ∈ G.K, k ∈ K ∨ ∃ r ∈ R, k = (slot r.1, slot r.2) ∨ k = (slot r.2, slot r.1)
  sub : ∀ k ∈ K, k ∈ G.K
  pair : ∀ r ∈ R, r.1 ∈ B ∧ r.2 ∈ B ∧
    ((slot r.1, slot r.2) ∈ G.K ∨ (slot r.2, slot r.1) ∈ G.K)
  old : ∀ b ∈ G.B, b ∈ B ∧ slot b = G.slot b
  port : ∀ b ∈ B, slot b ∈ G.S

open Classical in
theorem ev_cut {K : Finset (Lab × Lab)} {B : Finset Lab} {slot : Lab → Lab}
    {R : Finset (Lab × Lab)} (c : Cut G K B slot R) (σ : Lab → ℕ) :
    G.ev σ = ∑ τ ∈ digitsOver (fun b : B => G.dim (slot b)),
      if (∀ b ∈ G.B, ext B τ b = σ b) ∧ ∀ r ∈ R, ext B τ r.1 = ext B τ r.2 then
        (G.withCut K B slot).ev (ext B τ) else 0 := by
  unfold ev
  simp only [← Finset.sum_filter]
  change _ = ∑ τ ∈ (digitsOver fun b : B => G.dim (slot b)).filter fun τ =>
      (∀ b ∈ G.B, ext B τ b = σ b) ∧ ∀ r ∈ R, ext B τ r.1 = ext B τ r.2,
    ∑ ν ∈ (digitsOver fun p : G.S => G.dim p).filter fun ν =>
      (G.withCut K B slot).Pins (ext B τ) (ext G.S ν), ∏ n ∈ G.N, G.w n (ext G.S ν)
  refine ((Finset.sum_comm' (t' := digitsOver fun p : G.S => G.dim p)
    (s' := fun ν => (digitsOver fun b : B => G.dim (slot b)).filter fun τ =>
      ((∀ b ∈ G.B, ext B τ b = σ b) ∧ ∀ r ∈ R, ext B τ r.1 = ext B τ r.2) ∧
        (G.withCut K B slot).Pins (ext B τ) (ext G.S ν)) ?_).trans ?_).symm
  rotate_left
  · symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [mem_digitsOver] at hν
    have hu : ∀ τ, (G.withCut K B slot).Pins (ext B τ) (ext G.S ν) →
        τ = fun b : B => ext G.S ν (slot b) := by
      intro τ h
      funext ⟨b, hb⟩
      rw [← ext_mem τ hb]
      exact (h.2 b hb).symm
    by_cases h : G.Pins σ (ext G.S ν)
    · rw [ite_eq_left h]
      have hs : ∀ b ∈ B, ext B (fun b : B => ext G.S ν (slot b)) b = ext G.S ν (slot b) :=
        fun b hb => ext_mem _ hb
      have : ((digitsOver fun b : B => G.dim (slot b)).filter fun τ =>
          ((∀ b ∈ G.B, ext B τ b = σ b) ∧ ∀ r ∈ R, ext B τ r.1 = ext B τ r.2) ∧
            (G.withCut K B slot).Pins (ext B τ) (ext G.S ν)) =
          {fun b : B => ext G.S ν (slot b)} := by
        ext τ
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h' => hu τ h'.2.2, ?_⟩
        rintro rfl
        refine ⟨mem_digitsOver.2 fun b => ?_, ⟨fun b hb => ?_, fun r hr => ?_⟩, fun k hk => ?_,
          fun b hb => ?_⟩
        · rw [ext_mem ν (c.port b b.2)]
          exact hν _
        · rw [hs b (c.old b hb).1, (c.old b hb).2]
          exact h.2 b hb
        · obtain ⟨h1, h2, h3⟩ := c.pair r hr
          rw [hs _ h1, hs _ h2]
          rcases h3 with h3 | h3
          · exact h.1 _ h3
          · exact (h.1 _ h3).symm
        · exact h.1 k (c.sub k hk)
        · exact (hs b hb).symm
      rw [this, Finset.sum_singleton]
    · rw [ite_eq_right h, Finset.filter_false_of_mem, Finset.sum_empty]
      rintro τ _ ⟨⟨h1, h2⟩, h3⟩
      refine h ⟨fun k hk => ?_, fun b hb => ?_⟩
      · rcases c.link k hk with h' | ⟨r, hr, h'⟩
        · exact h3.1 k h'
        · have e1 := h3.2 _ (c.pair r hr).1
          have e2 := h3.2 _ (c.pair r hr).2.1
          have e3 := h2 r hr
          rcases h' with rfl | rfl
          · exact e1.trans (e3.trans e2.symm)
          · exact e2.trans (e3.symm.trans e1.symm)
      · rw [← h1 b hb, ← h3.2 b (c.old b hb).1]
        exact congrArg _ (c.old b hb).2.symm
  · intro τ ν
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2, h4⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- Two sides are equal when their cut forms are, the same slot pairs joined on both. -/
theorem cut_congr {KG KH : Finset (Lab × Lab)} {B : Finset Lab} {sG sH : Lab → Lab}
    {R : Finset (Lab × Lab)} (cG : Cut G KG B sG R) (cH : Cut H KH B sH R) (hB : G.B = H.B)
    (hd : ∀ b ∈ B, G.dim (sG b) = H.dim (sH b))
    (h : ∀ τ, (G.withCut KG B sG).ev τ = (H.withCut KH B sH).ev τ) (σ : Lab → ℕ) :
    G.ev σ = H.ev σ := by
  classical
  rw [ev_cut cG, ev_cut cH, hB,
    show (fun b : B => G.dim (sG b)) = fun b : B => H.dim (sH b) from funext fun b => hd b b.2]
  simp only [h]

/-- The part of `G` at the place `x`. -/
def at' (G : RSet) (π πB πN : Lab → Lab) (x : Lab) : RSet where
  S := G.S.filter fun p => π p = x
  dim := G.dim
  K := G.K.filter fun k => π k.1 = x
  B := G.B.filter fun b => πB b = x
  slot := G.slot
  N := G.N.filter fun n => πN n = x
  w := G.w

/-- Every port, slot and node has a place in `X`, and links, slots and nodes stay in theirs. -/
structure Split (G : RSet) (X : Finset Lab) (π πB πN : Lab → Lab) : Prop where
  port : ∀ p ∈ G.S, π p ∈ X
  link : ∀ k ∈ G.K, π k.1 = π k.2
  slot : ∀ b ∈ G.B, π (G.slot b) = πB b
  node : ∀ n ∈ G.N, πN n ∈ X ∧ ∀ ν ν' : Lab → ℕ,
    (∀ p ∈ G.S, π p = πN n → ν p = ν' p) → G.w n ν = G.w n ν'

theorem ev_split (hG : G.Ok) {X : Finset Lab} {π πB πN : Lab → Lab} (s : Split G X π πB πN)
    (σ : Lab → ℕ) : G.ev σ = ∏ x ∈ X, (G.at' π πB πN x).ev σ := by
  classical
  rw [← Finset.prod_coe_sort X]
  unfold ev
  rw [Finset.prod_univ_sum]
  have mem : ∀ (x : X) (p : Lab), p ∈ (G.at' π πB πN x).S ↔ p ∈ G.S ∧ π p = x :=
    fun x p => Finset.mem_filter
  have pl : ∀ p : G.S, (p : Lab) ∈ (G.at' π πB πN (⟨π p, s.port p p.2⟩ : X)).S :=
    fun p => (mem _ _).2 ⟨p.2, rfl⟩
  refine Finset.sum_bij' (fun ν _ (x : X) p => ν ⟨p, ((mem x p).1 p.2).1⟩)
    (fun ν _ p => ν ⟨π p, s.port p p.2⟩ ⟨p, pl p⟩) ?_ ?_ ?_ ?_ ?_
  · intro ν h
    rw [mem_digitsOver] at h
    exact Fintype.mem_piFinset.2 fun x => mem_digitsOver.2 fun p => h _
  · intro ν h
    rw [Fintype.mem_piFinset] at h
    exact mem_digitsOver.2 fun p => (mem_digitsOver.1 (h ⟨π p, s.port p p.2⟩)) ⟨p, pl p⟩
  · intro ν _
    rfl
  · intro ν _
    funext ⟨x, hx⟩ ⟨p, hp⟩
    have move : ∀ (y : X) (e : (⟨π p, s.port p ((mem _ p).1 hp).1⟩ : X) = y)
        (hq : p ∈ (G.at' π πB πN y).S), ν ⟨π p, s.port p ((mem _ p).1 hp).1⟩
          ⟨p, pl ⟨p, ((mem _ p).1 hp).1⟩⟩ = ν y ⟨p, hq⟩ := by
      rintro _ rfl _
      rfl
    exact move _ (Subtype.ext ((mem _ p).1 hp).2) hp
  · intro ν _
    have ex : ∀ (x : X) (p : Lab), p ∈ G.S → π p = x →
        ext (G.at' π πB πN x).S (fun p => ν ⟨p, ((mem x p).1 p.2).1⟩) p = ext G.S ν p := by
      intro x p hp hx
      rw [ext_mem _ ((mem x p).2 ⟨hp, hx⟩), ext_mem ν hp]
    have hw : ∏ n ∈ G.N, G.w n (ext G.S ν) = ∏ x : X, ∏ n ∈ (G.at' π πB πN x).N,
        (G.at' π πB πN x).w n
          (ext (G.at' π πB πN x).S fun p => ν ⟨p, ((mem x p).1 p.2).1⟩) := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := X) (g := πN) fun n hn => (s.node n hn).1,
        ← Finset.prod_coe_sort X]
      refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
      exact (s.node n h1).2 _ _ fun p hp h => (ex x p hp (h.trans h2)).symm
    have hp : G.Pins σ (ext G.S ν) ↔ ∀ x : X, (G.at' π πB πN x).Pins σ
        (ext (G.at' π πB πN x).S fun p => ν ⟨p, ((mem x p).1 p.2).1⟩) := by
      constructor
      · rintro ⟨hl, hb⟩ x
        refine ⟨fun k hk => ?_, fun b hb' => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
          rw [ex x _ (hG.link k h1).1 h2, ex x _ (hG.link k h1).2 ((s.link k h1).symm.trans h2)]
          exact hl k h1
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb'
          exact (ex x _ (hG.slot b h1) ((s.slot b h1).trans h2)).trans (hb b h1)
      · intro h
        refine ⟨fun k hk => ?_, fun b hb => ?_⟩
        · have hx := s.port _ (hG.link k hk).1
          have := (h ⟨_, hx⟩).1 k (Finset.mem_filter.2 ⟨hk, rfl⟩)
          rwa [ex _ _ (hG.link k hk).1 rfl, ex _ _ (hG.link k hk).2 (s.link k hk).symm] at this
        · have hx := s.port _ (hG.slot b hb)
          have := (h ⟨_, hx⟩).2 b (Finset.mem_filter.2 ⟨hb, (s.slot b hb).symm⟩)
          exact (ex ⟨_, hx⟩ _ (hG.slot b hb) rfl).symm.trans this
    by_cases h : G.Pins σ (ext G.S ν)
    · rw [ite_eq_left h, hw]
      exact Finset.prod_congr rfl fun x _ => (ite_eq_left (hp.1 h x)).symm
    · rw [ite_eq_right h]
      obtain ⟨x, hx⟩ := not_forall.1 fun h' => h (hp.2 h')
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

/-- Two sides are equal when they are at every place. -/
theorem split_congr (hG : G.Ok) (hH : H.Ok) {X : Finset Lab} {π πB πN ρ ρB ρN : Lab → Lab}
    (s : Split G X π πB πN) (t : Split H X ρ ρB ρN)
    (h : ∀ x ∈ X, ∀ σ, (G.at' π πB πN x).ev σ = (H.at' ρ ρB ρN x).ev σ) (σ : Lab → ℕ) :
    G.ev σ = H.ev σ := by
  rw [ev_split hG s, ev_split hH t]
  exact Finset.prod_congr rfl fun x hx => h x hx σ

/-- Equal sets and equal entries give equal values. -/
theorem ev_eq_of (hS : G.S = H.S) (hK : G.K = H.K) (hB : G.B = H.B) (hN : G.N = H.N)
    (hd : G.dim = H.dim) (hs : G.slot = H.slot) (hw : ∀ n ∈ H.N, G.w n = H.w n) (σ : Lab → ℕ) :
    G.ev σ = H.ev σ := by
  classical
  obtain ⟨S, dim, K, B, slot, N, w⟩ := G
  obtain ⟨S', dim', K', B', slot', N', w'⟩ := H
  simp only at hS hK hB hN hd hs hw
  subst hS hK hB hN hd hs
  unfold ev
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.prod_congr rfl fun n hn => congrFun (hw n hn) _]
  rfl

/-- Two sides are equal when their renamed forms are, the slots renamed alike. -/
theorem map_congr {G' H' : RSet} (hG : G.Ok) (hH : H.Ok) (hG' : G'.Ok) (hH' : H'.Ok)
    {f g fN gN f' g' fN' gN' β : Lab → Lab} (m : Map G G' f g fN gN β)
    (n : Map H H' f' g' fN' gN' β) (h : ∀ σ, G'.ev σ = H'.ev σ) (σ : Lab → ℕ) :
    G.ev σ = H.ev σ := by
  rw [ev_map hG hG' m, ev_map hH hH' n, h]

end RSet

end ArchytasZX
