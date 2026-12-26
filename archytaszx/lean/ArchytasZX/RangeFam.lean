/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeLeaf
import ArchytasZX.RangeWord
import ArchytasZX.Rules
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring

/-!
# Diagrams with general boxes by predicates on labels

A `GFam` gives the port copies, links, boundary slots and node copies of a diagram as predicates
on labels, the node of each port copy, and the kind of each node copy. `GFam.ev` is its value.

`step_congr` is the rule for renamed sides (relabel, tidy, join_items), `cut_congr` for opened
links, `place_congr` for parts and copies, and `net_congr` for sides without indices.
-/

namespace ArchytasZX

open Finset

/-- Closes a guard by linear arithmetic. -/
macro "gd" : tactic => `(tactic| first | trivial | omega | gwd | (simp <;> omega))

theorem cast_toNat {z : ℤ} (h : 0 ≤ z) : ((Int.toNat z : ℕ) : ℝ) = (z : ℝ) := by
  have := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h)
  exact_mod_cast this

/-- Closes an equation of real polynomials over natural numbers and `Int.toNat` terms. -/
macro "greal" : tactic =>
  `(tactic| first
    | rfl
    | (simp; done)
    | (push_cast; ring1)
    | (simp (disch := omega) only [cast_toNat]; push_cast; ring1))

/-- Two phases of one spider at equal indices. -/
macro "gphase" : tactic => `(tactic| first | greal | (split_ifs <;> greal))

/-- The kind of a node copy: a Z or X spider with its dimension and coefficients, an entry `g` of
the sum of the outputs, the sum of the inputs and the number of outputs that are not 0, or an entry
`g` at the ports `ls`. -/
inductive NK
  | Z (d : ℕ) (c : ℕ → ℂ)
  | X (d : ℕ) (c : ℕ → ℂ)
  | C (g : ℕ → ℕ → ℕ → ℂ)
  | L (ls : List Lab) (g : List ℕ → ℂ)

/-- The entry of a node copy with output ports `O` and input ports `I`. -/
noncomputable def NK.val : NK → Set Lab → Set Lab → (Lab → ℕ) → ℂ
  | .Z d c, O, I, ν => by
    classical exact ∑ k ∈ range d, if ∀ p, p ∈ O ∨ p ∈ I → ν p = k then c k else 0
  | .X d c, O, I, ν => ∑ k ∈ range d, c k * (∏ᶠ p ∈ O, fou d (ν p) k) *
      ∏ᶠ p ∈ I, (starRingEnd ℂ) (fou d (ν p) k)
  | .C g, O, I, ν => g (∑ᶠ p ∈ O, ν p) (∑ᶠ p ∈ I, ν p) (∑ᶠ p ∈ O, if ν p = 0 then 0 else 1)
  | .L ls g, _, _, ν => g (ls.map ν)

/-- The ports named in the kind. -/
def NK.legs : NK → List Lab
  | .L ls _ => ls
  | _ => []

/-- The kind with its ports renamed. -/
def NK.map (f : Lab → Lab) : NK → NK
  | .L ls g => .L (ls.map f) g
  | k => k

theorem NK.val_congr {k : NK} {O I : Set Lab} {ν ν' : Lab → ℕ}
    (h : ∀ p, p ∈ O ∨ p ∈ I ∨ p ∈ k.legs → ν p = ν' p) : k.val O I ν = k.val O I ν' := by
  classical
  cases k with
  | Z d c =>
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (∀ p, p ∈ O ∨ p ∈ I → ν p = j) ↔ ∀ p, p ∈ O ∨ p ∈ I → ν' p = j :=
      forall₂_congr fun p hp => by rw [h p (hp.elim Or.inl fun h => Or.inr (Or.inl h))]
    simp only [this]
  | X d c =>
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∀ p ∈ O, fou d (ν p) j = fou d (ν' p) j := fun p hp => by rw [h p (Or.inl hp)]
    have e2 : ∀ p ∈ I, (starRingEnd ℂ) (fou d (ν p) j) = (starRingEnd ℂ) (fou d (ν' p) j) :=
      fun p hp => by rw [h p (Or.inr (Or.inl hp))]
    change c j * _ * _ = c j * _ * _
    rw [finprod_mem_congr rfl e1, finprod_mem_congr rfl e2]
  | C g =>
    have e1 : ∀ p ∈ O, ν p = ν' p := fun p hp => h p (Or.inl hp)
    have e2 : ∀ p ∈ I, ν p = ν' p := fun p hp => h p (Or.inr (Or.inl hp))
    have e3 : ∀ p ∈ O, (if ν p = 0 then 0 else 1) = if ν' p = 0 then 0 else 1 :=
      fun p hp => by rw [e1 p hp]
    change g _ _ _ = g _ _ _
    rw [finsum_mem_congr rfl e1, finsum_mem_congr rfl e2, finsum_mem_congr rfl e3]
  | L ls g =>
    exact congrArg g (List.map_congr_left fun p hp => h p (Or.inr (Or.inr hp)))

theorem NK.val_map (k : NK) {O I : Set Lab} {f : Lab → Lab} (hO : Set.InjOn f O)
    (hI : Set.InjOn f I) (ν : Lab → ℕ) :
    (k.map f).val (f '' O) (f '' I) ν = k.val O I fun p => ν (f p) := by
  classical
  cases k with
  | Z d c =>
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (∀ p, p ∈ f '' O ∨ p ∈ f '' I → ν p = j) ↔ ∀ p, p ∈ O ∨ p ∈ I → ν (f p) = j := by
      constructor
      · intro h p hp
        exact h _ (hp.imp (Set.mem_image_of_mem f) (Set.mem_image_of_mem f))
      · rintro h _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact h p (Or.inl hp)
        · exact h p (Or.inr hp)
    simp only [this]
  | X d c =>
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finprod_mem_image hO, finprod_mem_image hI]
  | C g =>
    change g _ _ _ = g _ _ _
    rw [finsum_mem_image hO, finsum_mem_image hI, finsum_mem_image hO]
  | L ls g => exact congrArg g (by simp [List.map_map, Function.comp_def])

theorem lab_congr {i j : ℕ} {l m : List ℕ} {w v : List (List ℕ)} (h : i = j) (e : l = m)
    (e' : w = v) : ((i, l, w) : Lab) = (j, m, v) := by
  rw [h, e, e']

/-- Two labels of the same family with equal indices. -/
macro "glab" : tactic =>
  `(tactic| (refine lab_congr ?_ ?_ ?_ <;>
    [gom;
     ((repeat (first
        | rfl
        | (refine congrArg₂ List.cons ?_ ?_ <;> [gom; skip]))); done);
     ((repeat (first
        | rfl
        | (refine congrArg₂ List.cons ?_ ?_ <;> [gwext; skip]))); done)]))

theorem NK.kind_one (d : ℕ) : NK.Z d (fun _ => ex 0) = NK.Z d (fun _ => 1) := by
  simp [ex]

/-- Labels with bounded family, lengths and entries are finitely many. -/
theorem finite_labels (M L T : ℕ) {P : Lab → Prop}
    (h : ∀ p, P p → p.1 < M ∧ (p.2.1.length ≤ L ∧ ∀ x ∈ p.2.1, x < T) ∧
      p.2.2.length ≤ L ∧ ∀ w ∈ p.2.2, w.length ≤ L ∧ ∀ x ∈ w, x < T) : {p | P p}.Finite := by
  have h1 : {l : List ℕ | l.length ≤ L ∧ ∀ x ∈ l, x < T}.Finite :=
    (List.finite_length_le (Fin T) L).image (List.map Fin.val) |>.subset fun l hl =>
      ⟨l.pmap (fun x hx => (⟨x, hx⟩ : Fin T)) hl.2, by simpa using hl.1, by simp [List.map_pmap]⟩
  have h2 : {l : List (List ℕ) | l.length ≤ L ∧ ∀ w ∈ l, w ∈
      {l : List ℕ | l.length ≤ L ∧ ∀ x ∈ l, x < T}}.Finite := by
    have := h1.to_subtype
    refine ((List.finite_length_le {l : List ℕ | l.length ≤ L ∧ ∀ x ∈ l, x < T} L).image
      (List.map Subtype.val)).subset fun l hl => ?_
    obtain ⟨m, rfl⟩ : l ∈ Set.range (List.map (Subtype.val :
        {l : List ℕ | l.length ≤ L ∧ ∀ x ∈ l, x < T} → List ℕ)) := by
      rw [Set.range_list_map_coe]
      exact hl.2
    have h3 := hl.1
    rw [List.length_map] at h3
    exact ⟨m, h3, rfl⟩
  exact ((Set.finite_lt_nat M).prod (h1.prod h2)).subset fun p hp => h p hp

/-- A diagram with general boxes at given counts, by predicates on labels. -/
structure GFam where
  S : Lab → Prop
  K : Lab × Lab → Prop
  B : Lab → Prop
  N : Lab → Prop
  dim : Lab → ℕ
  own : Lab → Lab
  out : Lab → Bool
  slot : Lab → Lab
  kind : Lab → NK
  finS : {p | S p}.Finite
  finB : {p | B p}.Finite
  finN : {p | N p}.Finite
  link : ∀ k, K k → S k.1 ∧ S k.2
  held : ∀ b, B b → S (slot b)
  home : ∀ p, S p → N (own p)
  legs : ∀ n, N n → ∀ p ∈ (kind n).legs, S p

namespace GFam

/-- The ports of the node copy `n` on one side. -/
def side (A : GFam) (n : Lab) (o : Bool) : Set Lab := {p | A.S p ∧ A.own p = n ∧ A.out p = o}

theorem finK (A : GFam) : {k | A.K k}.Finite :=
  (A.finS.prod A.finS).subset fun k hk => A.link k hk

/-- The sets of `A`. -/
noncomputable def r (A : GFam) : RSet where
  S := A.finS.toFinset
  dim := A.dim
  K := A.finK.toFinset
  B := A.finB.toFinset
  slot := A.slot
  N := A.finN.toFinset
  w n := (A.kind n).val (A.side n true) (A.side n false)

/-- The value at the slot digits `σ`. -/
noncomputable def ev (A : GFam) (σ : Lab → ℕ) : ℂ := A.r.ev σ

@[simp] theorem mem_S {A : GFam} {p : Lab} : p ∈ A.r.S ↔ A.S p := A.finS.mem_toFinset
@[simp] theorem mem_K {A : GFam} {k : Lab × Lab} : k ∈ A.r.K ↔ A.K k := A.finK.mem_toFinset
@[simp] theorem mem_B {A : GFam} {b : Lab} : b ∈ A.r.B ↔ A.B b := A.finB.mem_toFinset
@[simp] theorem mem_N {A : GFam} {n : Lab} : n ∈ A.r.N ↔ A.N n := A.finN.mem_toFinset

theorem ok (A : GFam) : A.r.Ok where
  link k hk := by
    have := A.link k (mem_K.1 hk)
    exact ⟨mem_S.2 this.1, mem_S.2 this.2⟩
  slot b hb := mem_S.2 (A.held b (mem_B.1 hb))
  node n hn ν ν' h := NK.val_congr fun p hp => h p (mem_S.2 (by
    rcases hp with hp | hp | hp
    · exact hp.1
    · exact hp.1
    · exact A.legs n (mem_N.1 hn) p hp))

/-! ## Renaming -/

/-- `f` renames the port copies of `A` to those of `C` with inverse `g`, `fN` the node copies with
inverse `gN`; `β` names the slot of `A` at each slot of `C`. -/
structure Map (A C : GFam) (f g fN gN β : Lab → Lab) : Prop where
  into : ∀ p, A.S p → C.S (f p) ∧ g (f p) = p ∧ C.dim (f p) = A.dim p ∧ C.own (f p) = fN (A.own p) ∧
    C.out (f p) = A.out p
  back : ∀ p, C.S p → A.S (g p) ∧ f (g p) = p
  link : ∀ k, A.K k → C.K (f k.1, f k.2) ∨ C.K (f k.2, f k.1)
  link_back : ∀ k, C.K k → A.K (g k.1, g k.2) ∨ A.K (g k.2, g k.1)
  slot : ∀ b, C.B b → A.B (β b) ∧ C.slot b = f (A.slot (β b))
  slot_onto : ∀ b, A.B b → ∃ c, C.B c ∧ β c = b
  node : ∀ n, A.N n → C.N (fN n) ∧ gN (fN n) = n ∧ C.kind (fN n) = (A.kind n).map f
  node_back : ∀ n, C.N n → A.N (gN n) ∧ fN (gN n) = n

variable {A C A' C' : GFam}

theorem Map.side {f g fN gN β : Lab → Lab} (m : Map A C f g fN gN β) {n : Lab} (hn : A.N n)
    (o : Bool) : C.side (fN n) o = f '' A.side n o := by
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨b1, b2⟩ := m.back q h1
    obtain ⟨_, _, _, i4, i5⟩ := m.into _ b1
    rw [b2] at i4 i5
    refine ⟨g q, ⟨b1, ?_, i5 ▸ h3⟩, b2⟩
    rw [← (m.node _ (A.home _ b1)).2.1, ← i4, h2, (m.node n hn).2.1]
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨i1, _, _, i4, i5⟩ := m.into p h1
    exact ⟨i1, by rw [i4, h2], by rw [i5, h3]⟩

theorem ev_map {f g fN gN β : Lab → Lab} (m : Map A C f g fN gN β) (σ : Lab → ℕ) :
    A.ev σ = C.ev fun b => σ (β b) := by
  refine RSet.ev_map A.ok C.ok (f := f) (g := g) (fN := fN) (gN := gN) (β := β) ?_ σ
  constructor
  · intro p hp
    obtain ⟨h1, h2, h3, _⟩ := m.into p (mem_S.1 hp)
    exact ⟨mem_S.2 h1, h2, h3⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := m.back p (mem_S.1 hp)
    exact ⟨mem_S.2 h1, h2⟩
  · exact fun k hk => (m.link k (mem_K.1 hk)).imp mem_K.2 mem_K.2
  · exact fun k hk => (m.link_back k (mem_K.1 hk)).imp mem_K.2 mem_K.2
  · intro b hb
    obtain ⟨h1, h2⟩ := m.slot b (mem_B.1 hb)
    exact ⟨mem_B.2 h1, h2⟩
  · intro b hb
    obtain ⟨c, h1, h2⟩ := m.slot_onto b (mem_B.1 hb)
    exact ⟨c, mem_B.2 h1, h2⟩
  · intro n hn
    obtain ⟨h1, h2, _⟩ := m.node n (mem_N.1 hn)
    exact ⟨mem_N.2 h1, h2⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := m.node_back n (mem_N.1 hn)
    exact ⟨mem_N.2 h1, h2⟩
  · intro n hn ν
    have hn := mem_N.1 hn
    have inj : ∀ o, Set.InjOn f (A.side n o) := fun o p hp q hq e => by
      rw [← (m.into p hp.1).2.1, ← (m.into q hq.1).2.1, e]
    change (C.kind (fN n)).val (C.side (fN n) true) (C.side (fN n) false) ν = _
    rw [(m.node n hn).2.2, m.side hn, m.side hn, NK.val_map _ (inj _) (inj _)]
    rfl

/-- Two sides are equal when their renamed forms are, the slots renamed alike. -/
theorem step_congr {f g fN gN f' g' fN' gN' β : Lab → Lab} (m : Map A A' f g fN gN β)
    (n : Map C C' f' g' fN' gN' β) (h : ∀ σ, A'.ev σ = C'.ev σ) (σ : Lab → ℕ) :
    A.ev σ = C.ev σ := by
  rw [ev_map m, ev_map n, h]

/-! ## Opened links -/

/-- `A` is `A'` with the slot pairs `R` joined. -/
structure Cut (A A' : GFam) (R : Lab × Lab → Prop) : Prop where
  port : A'.S = A.S
  dim : A'.dim = A.dim
  own : A'.own = A.own
  out : A'.out = A.out
  node : A'.N = A.N
  kind : A'.kind = A.kind
  link : ∀ k, A.K k → A'.K k ∨
    ∃ r, R r ∧ (k = (A'.slot r.1, A'.slot r.2) ∨ k = (A'.slot r.2, A'.slot r.1))
  sub : ∀ k, A'.K k → A.K k
  pair : ∀ r, R r → A'.B r.1 ∧ A'.B r.2 ∧
    (A.K (A'.slot r.1, A'.slot r.2) ∨ A.K (A'.slot r.2, A'.slot r.1))
  old : ∀ b, A.B b → A'.B b ∧ A'.slot b = A.slot b

theorem Cut.r_eq {R : Lab × Lab → Prop} (c : Cut A A' R) :
    A'.r = A.r.withCut A'.r.K A'.r.B A'.slot := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _⟩ := c
  cases A
  cases A'
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- Two sides are equal when their opened forms are, the same slot pairs joined on both. -/
theorem cut_congr {R : Lab × Lab → Prop} (cA : Cut A A' R) (cC : Cut C C' R)
    (hB : ∀ b, A.B b ↔ C.B b) (hB' : ∀ b, A'.B b ↔ C'.B b)
    (hd : ∀ b, A'.B b → A'.dim (A'.slot b) = C'.dim (C'.slot b))
    (h : ∀ τ, A'.ev τ = C'.ev τ) (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  have fR : {r | R r}.Finite :=
    (A'.finB.prod A'.finB).subset fun r hr => ⟨(cA.pair r hr).1, (cA.pair r hr).2.1⟩
  have eB : A.r.B = C.r.B := Finset.ext fun b => by simp [hB]
  have eB' : C'.r.B = A'.r.B := Finset.ext fun b => by simp [hB']
  have mR : ∀ r, r ∈ fR.toFinset ↔ R r := fun r => fR.mem_toFinset
  have key : ∀ {D D' : GFam} (c : Cut D D' R),
      RSet.Cut D.r D'.r.K D'.r.B D'.slot fR.toFinset := by
    intro D D' c
    constructor
    · intro k hk
      rcases c.link k (mem_K.1 hk) with h | ⟨r, hr, h⟩
      · exact Or.inl (mem_K.2 h)
      · exact Or.inr ⟨r, (mR r).2 hr, h⟩
    · exact fun k hk => mem_K.2 (c.sub k (mem_K.1 hk))
    · intro r hr
      obtain ⟨h1, h2, h3⟩ := c.pair r ((mR r).1 hr)
      exact ⟨mem_B.2 h1, mem_B.2 h2, h3.imp mem_K.2 mem_K.2⟩
    · intro b hb
      obtain ⟨h1, h2⟩ := c.old b (mem_B.1 hb)
      exact ⟨mem_B.2 h1, h2⟩
    · intro b hb
      have := D'.held b (mem_B.1 hb)
      rw [c.port] at this
      exact mem_S.2 this
  have kC := key cC
  rw [eB'] at kC
  refine RSet.cut_congr (key cA) kC eB (fun b hb => ?_) (fun τ => ?_) σ
  · have := hd b (mem_B.1 hb)
    rwa [cA.dim, cC.dim] at this
  · have := h τ
    unfold ev at this
    rw [cA.r_eq, cC.r_eq, eB'] at this
    exact this

/-! ## Places -/

/-- The part of `A` at the place `x`: `π` is the place of a port copy, `πN` of a node copy. -/
def place (A : GFam) (π πN : Lab → Lab) (h : ∀ p, A.S p → π p = πN (A.own p))
    (hl : ∀ k, A.K k → π k.1 = π k.2)
    (hn : ∀ n, A.N n → ∀ p ∈ (A.kind n).legs, π p = πN n) (x : Lab) : GFam where
  S p := A.S p ∧ π p = x
  K k := A.K k ∧ π k.1 = x
  B b := A.B b ∧ π (A.slot b) = x
  N n := A.N n ∧ πN n = x
  dim := A.dim
  own := A.own
  out := A.out
  slot := A.slot
  kind := A.kind
  finS := A.finS.subset fun _ h => h.1
  finB := A.finB.subset fun _ h => h.1
  finN := A.finN.subset fun _ h => h.1
  link k hk := ⟨⟨(A.link k hk.1).1, hk.2⟩, (A.link k hk.1).2, (hl k hk.1).symm.trans hk.2⟩
  held b hb := ⟨A.held b hb.1, hb.2⟩
  home p hp := ⟨A.home p hp.1, (h p hp.1).symm.trans hp.2⟩
  legs n h' p hp := ⟨A.legs n h'.1 p hp, (hn n h'.1 p hp).trans h'.2⟩

/-- Every port and node copy has a place in `X`, and links and nodes stay in theirs. -/
structure Split (A : GFam) (X : Lab → Prop) (π πN : Lab → Lab) : Prop where
  own : ∀ p, A.S p → π p = πN (A.own p)
  link : ∀ k, A.K k → π k.1 = π k.2
  legs : ∀ n, A.N n → ∀ p ∈ (A.kind n).legs, π p = πN n
  node : ∀ n, A.N n → X (πN n)

theorem ev_place {X : Lab → Prop} (fX : {x | X x}.Finite) {π πN : Lab → Lab}
    (s : Split A X π πN) (σ : Lab → ℕ) :
    A.ev σ = ∏ x ∈ fX.toFinset, (A.place π πN s.own s.link s.legs x).ev σ := by
  classical
  have t : RSet.Split A.r fX.toFinset π (fun b => π (A.slot b)) πN := by
    refine ⟨fun p hp => ?_, fun k hk => s.link k (mem_K.1 hk), fun b _ => rfl, fun n hn => ?_⟩
    · rw [s.own p (mem_S.1 hp)]
      exact fX.mem_toFinset.2 (s.node _ (A.home p (mem_S.1 hp)))
    · refine ⟨fX.mem_toFinset.2 (s.node n (mem_N.1 hn)), fun ν ν' h => ?_⟩
      refine NK.val_congr fun p hp => ?_
      have : A.S p ∧ π p = πN n := by
        rcases hp with hp | hp | hp
        · exact ⟨hp.1, by rw [s.own p hp.1, hp.2.1]⟩
        · exact ⟨hp.1, by rw [s.own p hp.1, hp.2.1]⟩
        · exact ⟨A.legs n (mem_N.1 hn) p hp, s.legs n (mem_N.1 hn) p hp⟩
      exact h p (mem_S.2 this.1) this.2
  unfold ev
  rw [RSet.ev_split A.ok t]
  refine Finset.prod_congr rfl fun x _ => ?_
  set P := A.place π πN s.own s.link s.legs x
  have eS : (A.r.at' π (fun b => π (A.slot b)) πN x).S = P.r.S :=
    Finset.ext fun p => by simp [RSet.at', P, place]
  have eK : (A.r.at' π (fun b => π (A.slot b)) πN x).K = P.r.K :=
    Finset.ext fun p => by simp [RSet.at', P, place]
  have eB : (A.r.at' π (fun b => π (A.slot b)) πN x).B = P.r.B :=
    Finset.ext fun p => by simp [RSet.at', P, place]
  have eN : (A.r.at' π (fun b => π (A.slot b)) πN x).N = P.r.N :=
    Finset.ext fun p => by simp [RSet.at', P, place]
  refine RSet.ev_eq_of eS eK eB eN rfl rfl (fun n hn => ?_) σ
  have hn : A.N n ∧ πN n = x := by simpa [P, place] using hn
  have side : ∀ o, P.side n o = A.side n o := by
    intro o
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by rw [s.own p h1, h2, hn.2]⟩, h2, h3⟩
  change (A.kind n).val (A.side n true) (A.side n false) =
    (A.kind n).val (P.side n true) (P.side n false)
  rw [side, side]

/-- Two sides are equal when they are at every place. -/
theorem place_congr {X : Lab → Prop} (fX : {x | X x}.Finite) {π πN ρ ρN : Lab → Lab}
    (s : Split A X π πN) (t : Split C X ρ ρN)
    (h : ∀ x, X x → ∀ σ, (A.place π πN s.own s.link s.legs x).ev σ =
      (C.place ρ ρN t.own t.link t.legs x).ev σ) (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  rw [ev_place fX s, ev_place fX t]
  exact Finset.prod_congr rfl fun x hx => h x (fX.mem_toFinset.1 hx) σ

/-! ## Sides without indices -/

/-- `A` is the network `N`, its node copies listed by `ns` with the nodes `nd`. -/
structure Net (A : GFam) (E : Env) (N : ArchytasZX.Net) (lab : Lab → ℕ) (nd : Lab → Node)
    (ns : List Lab) : Prop where
  port : ∀ p, A.S p → (lab p ∈ N.int ∨ lab p ∈ N.bnd) ∧ A.dim p = labDim E (lab p)
  onto : ∀ l ∈ N.int, ∃ p, A.S p ∧ lab p = l
  link : ∀ k, A.K k → lab k.1 = lab k.2
  joined : ∀ p, A.S p → ∀ q, A.S q → lab p = lab q → p = q ∨ A.K (p, q) ∨ A.K (q, p)
  slot : ∀ b, A.B b → lab (A.slot b) ∈ N.bnd
  open_ : ∀ p, A.S p → lab p ∈ N.bnd → ∃ b, A.B b ∧ lab (A.slot b) = lab p
  int : N.int.Nodup
  apart : ∀ l ∈ N.int, l ∉ N.bnd
  list : ∀ n, A.N n ↔ n ∈ ns
  once : ns.Nodup
  nodes : ns.map nd = N.nodes
  weight : ∀ n, A.N n → ∀ τ : ℕ → ℕ,
    (A.kind n).val (A.side n true) (A.side n false) (fun p => τ (lab p)) = val E τ (nd n)

theorem Net.leaf {E : Env} {N : ArchytasZX.Net} {lab : Lab → ℕ} {nd : Lab → Node} {ns : List Lab}
    (h : Net A E N lab nd ns) : RSet.Leaf A.r E N lab nd where
  port p hp := h.port p (mem_S.1 hp)
  onto l hl := by
    obtain ⟨p, h1, h2⟩ := h.onto l hl
    exact ⟨p, mem_S.2 h1, h2⟩
  link k hk := h.link k (mem_K.1 hk)
  joined p hp q hq e :=
    (h.joined p (mem_S.1 hp) q (mem_S.1 hq) e).imp_right (Or.imp mem_K.2 mem_K.2)
  slot b hb := h.slot b (mem_B.1 hb)
  open_ p hp hl := by
    obtain ⟨b, h1, h2⟩ := h.open_ p (mem_S.1 hp) hl
    exact ⟨b, mem_B.2 h1, h2⟩
  int := h.int
  apart := h.apart
  nodes := by
    classical
    have : A.r.N = ns.toFinset := Finset.ext fun n => by simp [h.list]
    rw [this, List.toFinset_val, List.dedup_eq_self.2 h.once, Multiset.map_coe, h.nodes]
  weight n hn τ := h.weight n (mem_N.1 hn) τ

/-- Two sides without indices are equal when their networks are. -/
theorem net_congr {E : Env} {M N : ArchytasZX.Net} {lab lab' : Lab → ℕ} {nd nd' : Lab → Node}
    {ns ns' : List Lab} {s t : ℂ} (h : Net A E M lab nd ns) (h' : Net C E N lab' nd' ns')
    (hB : ∀ b, A.B b ↔ C.B b) (hs : ∀ b, A.B b → lab (A.slot b) = lab' (C.slot b))
    (hi : ∀ b, A.B b → ∀ c, A.B c → lab (A.slot b) = lab (A.slot c) → b = c)
    (ho : ∀ l ∈ M.bnd, ∃ b, A.B b ∧ lab (A.slot b) = l) (e : Equal E s M t N) (σ : Lab → ℕ) :
    s * A.ev σ = t * C.ev σ := by
  refine RSet.leaf_congr A.ok C.ok h.leaf h'.leaf (Finset.ext fun b => by simp [hB])
    (fun b hb => hs b (mem_B.1 hb)) (fun b hb c hc => hi b (mem_B.1 hb) c (mem_B.1 hc))
    (fun l hl => ?_) e σ
  obtain ⟨b, h1, h2⟩ := ho l hl
  exact ⟨b, mem_B.2 h1, h2⟩

/-- The networks of two sides without indices are equal when the sides are, seen through
renamings of both. -/
theorem net_equal {A' C' : GFam} {E : Env} {M N : ArchytasZX.Net} {lab lab' : Lab → ℕ}
    {nd nd' : Lab → Node} {ns ns' : List Lab} {s t : ℂ} {f g fN gN f' g' fN' gN' β δ : Lab → Lab}
    (m : Map A A' f g fN gN β) (m' : Map C C' f' g' fN' gN' β) (hδ : ∀ b, A'.B b → δ (β b) = b)
    (h : Net A' E M lab nd ns) (h' : Net C' E N lab' nd' ns') (hB : ∀ b, A'.B b ↔ C'.B b)
    (hs : ∀ b, A'.B b → lab (A'.slot b) = lab' (C'.slot b)) (hp : M.bnd.Perm N.bnd)
    (e : ∀ σ, s * A.ev σ = t * C.ev σ) : Equal E s M t N := by
  refine RSet.leaf_equal A'.ok C'.ok h.leaf h'.leaf (Finset.ext fun b => by simp [hB])
    (fun b hb => hs b (mem_B.1 hb)) hp fun σ => ?_
  have e1 := e (σ ∘ δ)
  rw [ev_map m, ev_map m'] at e1
  have back : ∀ b, A'.B b → (σ ∘ δ ∘ β) b = σ b := fun b hb => congrArg σ (hδ b hb)
  rw [show A'.r.ev σ = A'.r.ev (σ ∘ δ ∘ β) from
      RSet.ev_congr fun b hb => (back b (mem_B.1 hb)).symm,
    show C'.r.ev σ = C'.r.ev (σ ∘ δ ∘ β) from
      RSet.ev_congr fun b hb => (back b ((hB b).2 (mem_B.1 hb))).symm]
  exact e1

/-- The entry of a Z spider with the coefficients `c'`, the output ports `os` and the input ports
`is`. -/
theorem val_Zw {d : ℕ} {c c' : ℕ → ℂ} {O I : Set Lab} {os is : List Lab}
    (hc : ∀ k < d, c k = c' k) (hO : ∀ p, p ∈ O ↔ p ∈ os) (hI : ∀ p, p ∈ I ↔ p ∈ is)
    (ν : Lab → ℕ) : (NK.Z d c).val O I ν = tZw d c' (os.map ν ++ is.map ν) := by
  classical
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hc k (Finset.mem_range.1 hk)]
  have : (∀ p, p ∈ O ∨ p ∈ I → ν p = k) ↔ ∀ v ∈ os.map ν ++ is.map ν, v = k := by
    simp only [hO, hI, ← List.map_append, List.mem_map, List.mem_append]
    constructor
    · rintro h _ ⟨p, hp, rfl⟩
      exact h p hp
    · exact fun h p hp => h _ ⟨p, hp, rfl⟩
  simp only [this]

/-- The entry of a Z spider with the output ports `os` and the input ports `is`. -/
theorem val_Z {d : ℕ} {c : ℕ → ℂ} {φ : ℕ → ℝ} {O I : Set Lab} {os is : List Lab}
    (hc : ∀ k < d, c k = ex (φ k)) (hO : ∀ p, p ∈ O ↔ p ∈ os) (hI : ∀ p, p ∈ I ↔ p ∈ is)
    (ν : Lab → ℕ) : (NK.Z d c).val O I ν = tZ d φ (os.map ν ++ is.map ν) :=
  val_Zw (c' := fun k => ex (φ k)) hc hO hI ν

/-- Phases that differ by whole turns are equal. -/
theorem ex_turn {a b : ℝ} (z : ℤ) (h : a = b + z) : ex a = ex b := by rw [h, ex_int]

/-- The entry of an X spider with the coefficients `c'`, the output ports `os` and the input ports
`is`. -/
theorem val_Xw {d : ℕ} {c c' : ℕ → ℂ} {O I : Set Lab} {os is : List Lab}
    (hc : ∀ k < d, c k = c' k) (hO : ∀ p, p ∈ O ↔ p ∈ os) (hI : ∀ p, p ∈ I ↔ p ∈ is)
    (no : os.Nodup) (ni : is.Nodup) (ν : Lab → ℕ) :
    (NK.X d c).val O I ν = tXw d c' (os.map ν) (is.map ν) := by
  classical
  have eO : O = (os.toFinset : Set Lab) := Set.ext fun p => by simp [hO]
  have eI : I = (is.toFinset : Set Lab) := Set.ext fun p => by simp [hI]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hc k (Finset.mem_range.1 hk), eO, eI, finprod_mem_coe_finset, finprod_mem_coe_finset,
    List.prod_toFinset _ no, List.prod_toFinset _ ni, List.map_map, List.map_map]
  rfl

/-- The entry of an X spider with the output ports `os` and the input ports `is`. -/
theorem val_X {d : ℕ} {c : ℕ → ℂ} {φ : ℕ → ℝ} {O I : Set Lab} {os is : List Lab}
    (hc : ∀ k < d, c k = ex (φ k)) (hO : ∀ p, p ∈ O ↔ p ∈ os) (hI : ∀ p, p ∈ I ↔ p ∈ is)
    (no : os.Nodup) (ni : is.Nodup) (ν : Lab → ℕ) :
    (NK.X d c).val O I ν = tX d φ (os.map ν) (is.map ν) :=
  val_Xw (c' := fun k => ex (φ k)) hc hO hI no ni ν

theorem sum_filter_ne (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = 0
    · subst h
      simpa using ih
    · rw [List.filter_cons_of_pos (by simpa using h), List.sum_cons, List.sum_cons, ih]

theorem sum_ite_ne (l : List ℕ) :
    (l.map fun x => if x = 0 then 0 else 1).sum = (l.filter (· ≠ 0)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = 0
    · subst h
      simpa using ih
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih, ite_eq_right h,
        List.length_cons, Nat.add_comm]

/-- The entry of a node by sums, with the output ports `os` and the input ports `is`. -/
theorem val_C {g : ℕ → ℕ → ℕ → ℂ} {O I : Set Lab} {os is : List Lab}
    (hO : ∀ p, p ∈ O ↔ p ∈ os) (hI : ∀ p, p ∈ I ↔ p ∈ is) (no : os.Nodup) (ni : is.Nodup)
    (ν : Lab → ℕ) : (NK.C g).val O I ν =
      g (os.map ν).sum (is.map ν).sum ((os.map ν).filter (· ≠ 0)).length := by
  classical
  have eO : O = (os.toFinset : Set Lab) := Set.ext fun p => by simp [hO]
  have eI : I = (is.toFinset : Set Lab) := Set.ext fun p => by simp [hI]
  change g _ _ _ = _
  rw [eO, eI, finsum_mem_coe_finset, finsum_mem_coe_finset, finsum_mem_coe_finset,
    List.sum_toFinset _ no, List.sum_toFinset _ ni, List.sum_toFinset _ no, ← sum_ite_ne,
    List.map_map]
  rfl

/-- The entry of a W node by the sums of its legs and the number of outputs that are not 0. -/
noncomputable def gW (d s i c : ℕ) : ℂ :=
  if i = 0 then (if c = 0 then 1 else 0) else if i < d ∧ s = i ∧ c = 1 then 1 else 0

theorem tW_eq (d : ℕ) (l : List ℕ) (i : ℕ) :
    gW d l.sum i (l.filter (· ≠ 0)).length = tW d l i := by
  unfold gW tW
  have h0 : (l.filter (· ≠ 0)).length = 0 ↔ ∀ o ∈ l, o = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp
  have h1 : (l.sum = i ∧ (l.filter (· ≠ 0)).length = 1) ↔ l.filter (· ≠ 0) = [i] := by
    rw [← sum_filter_ne]
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 e
      rw [ha] at h ⊢
      simpa using h
    · intro h
      rw [h]
      simp
  simp only [h0, h1]

theorem val_W {d : ℕ} {O I : Set Lab} {os : List Lab} {i : Lab} (hO : ∀ p, p ∈ O ↔ p ∈ os)
    (hI : ∀ p, p ∈ I ↔ p ∈ [i]) (no : os.Nodup) (ν : Lab → ℕ) :
    (NK.C (gW d)).val O I ν = tW d (os.map ν) (ν i) := by
  rw [val_C hO hI no (List.nodup_singleton i), ← tW_eq]
  simp

/-- The entry of a node with one input port and one output port. -/
theorem val_M {g : ℕ → ℕ → ℂ} {O I : Set Lab} {o i : Lab} (hO : ∀ p, p ∈ O ↔ p ∈ [o])
    (hI : ∀ p, p ∈ I ↔ p ∈ [i]) (ν : Lab → ℕ) :
    (NK.C fun a b _ => g a b).val O I ν = g (ν o) (ν i) := by
  rw [val_C hO hI (List.nodup_singleton o) (List.nodup_singleton i)]
  simp

end GFam

end ArchytasZX
