/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeMore

/-!
# A diagram as two others joined at slots

`GFam.pair O R` is `O` beside `R`, `GFam.glue O R J j` the same with the slots `r` of `R` in `J`
joined to the slots `j r` of `O`, and `GFam.fuse` puts split Z spiders together again.
`glue_congr` and `fuse_congr` are the step of removal: `O` is the diagram at the smaller count
and `R` the rest.
-/

namespace ArchytasZX

/-- The label `p` of the first diagram of a pair. -/
def inl (p : Lab) : Lab := (2 * p.1, p.2)

/-- The label `p` of the second diagram of a pair. -/
def inr (p : Lab) : Lab := (2 * p.1 + 1, p.2)

/-- The label in the diagram it comes from. -/
def half (p : Lab) : Lab := (p.1 / 2, p.2)

@[simp] theorem half_inl (p : Lab) : half (inl p) = p := by
  simp [half, inl]

@[simp] theorem half_inr (p : Lab) : half (inr p) = p := by
  refine Prod.ext ?_ rfl
  change (2 * p.1 + 1) / 2 = p.1
  omega

@[simp] theorem inl_mod (p : Lab) : (inl p).1 % 2 = 0 := by
  change 2 * p.1 % 2 = 0
  omega

@[simp] theorem inr_mod (p : Lab) : (inr p).1 % 2 = 1 := by
  change (2 * p.1 + 1) % 2 = 1
  omega

theorem inl_half {p : Lab} (h : p.1 % 2 = 0) : inl (half p) = p := by
  refine Prod.ext ?_ rfl
  change 2 * (p.1 / 2) = p.1
  omega

theorem inr_half {p : Lab} (h : p.1 % 2 = 1) : inr (half p) = p := by
  refine Prod.ext ?_ rfl
  change 2 * (p.1 / 2) + 1 = p.1
  omega

theorem NK.legs_map (f : Lab → Lab) (k : NK) : (k.map f).legs = k.legs.map f := by
  cases k <;> rfl

theorem NK.map_back {f g : Lab → Lab} (h : ∀ p, g (f p) = p) (k : NK) : (k.map f).map g = k := by
  cases k with
  | Z d c => rfl
  | X d c => rfl
  | C g => rfl
  | L ls g' => simp [NK.map, List.map_map, Function.comp_def, h]

namespace GFam

/-- `O` beside `R`. -/
def pair (O R : GFam) : GFam where
  S p := p.1 % 2 = 0 ∧ O.S (half p) ∨ p.1 % 2 = 1 ∧ R.S (half p)
  K k := (k.1.1 % 2 = 0 ∧ k.2.1 % 2 = 0 ∧ O.K (half k.1, half k.2)) ∨
    (k.1.1 % 2 = 1 ∧ k.2.1 % 2 = 1 ∧ R.K (half k.1, half k.2))
  B b := b.1 % 2 = 0 ∧ O.B (half b) ∨ b.1 % 2 = 1 ∧ R.B (half b)
  N n := n.1 % 2 = 0 ∧ O.N (half n) ∨ n.1 % 2 = 1 ∧ R.N (half n)
  dim p := if p.1 % 2 = 0 then O.dim (half p) else R.dim (half p)
  own p := if p.1 % 2 = 0 then inl (O.own (half p)) else inr (R.own (half p))
  out p := if p.1 % 2 = 0 then O.out (half p) else R.out (half p)
  slot b := if b.1 % 2 = 0 then inl (O.slot (half b)) else inr (R.slot (half b))
  kind n := if n.1 % 2 = 0 then (O.kind (half n)).map inl else (R.kind (half n)).map inr
  finS := ((O.finS.image inl).union (R.finS.image inr)).subset fun _ h =>
    h.imp (fun h => ⟨_, h.2, inl_half h.1⟩) fun h => ⟨_, h.2, inr_half h.1⟩
  finB := ((O.finB.image inl).union (R.finB.image inr)).subset fun _ h =>
    h.imp (fun h => ⟨_, h.2, inl_half h.1⟩) fun h => ⟨_, h.2, inr_half h.1⟩
  finN := ((O.finN.image inl).union (R.finN.image inr)).subset fun _ h =>
    h.imp (fun h => ⟨_, h.2, inl_half h.1⟩) fun h => ⟨_, h.2, inr_half h.1⟩
  link k h := by
    rcases h with ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact ⟨Or.inl ⟨h1, (O.link _ h).1⟩, Or.inl ⟨h2, (O.link _ h).2⟩⟩
    · exact ⟨Or.inr ⟨h1, (R.link _ h).1⟩, Or.inr ⟨h2, (R.link _ h).2⟩⟩
  held b h := by
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
    · simp [h1, O.held _ h]
    · simp [h1, R.held _ h]
  home p h := by
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
    · simp [h1, O.home _ h]
    · simp [h1, R.home _ h]
  legs n h p hp := by
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
    · simp only [h1, ite_true, NK.legs_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inl ⟨inl_mod q, by simpa using O.legs _ h q hq⟩
    · have h0 : ¬n.1 % 2 = 0 := by omega
      simp only [h0, ite_false, NK.legs_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inr ⟨inr_mod q, by simpa using R.legs _ h q hq⟩

/-- Which diagram of a pair a label is of. -/
def which (p : Lab) : Lab := (p.1 % 2, [], [])

theorem which_inl (p : Lab) : which (inl p) = (0, [], []) := by simp [which]
theorem which_inr (p : Lab) : which (inr p) = (1, [], []) := by simp [which]

theorem which_zero {p : Lab} : which p = (0, [], []) ↔ p.1 % 2 = 0 := by simp [which]
theorem which_one {p : Lab} : which p = (1, [], []) ↔ p.1 % 2 = 1 := by simp [which]

theorem pair_split (O R : GFam) :
    Split (pair O R) (fun x => x = (0, [], []) ∨ x = (1, [], [])) which which := by
  constructor
  · intro p hp
    rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [pair, h1, ite_true, which_inl]
      exact which_zero.2 h1
    · have h0 : ¬p.1 % 2 = 0 := by omega
      simp only [pair, h0, ite_false, which_inr]
      exact which_one.2 h1
  · rintro k (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · rw [which_zero.2 h1, which_zero.2 h2]
    · rw [which_one.2 h1, which_one.2 h2]
  · intro n hn p hp
    rcases hn with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [pair, h1, ite_true, NK.legs_map, List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      rw [which_inl, which_zero.2 h1]
    · have h0 : ¬n.1 % 2 = 0 := by omega
      simp only [pair, h0, ite_false, NK.legs_map, List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      rw [which_inr, which_one.2 h1]
  · rintro n (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl (which_zero.2 h1)
    · exact Or.inr (which_one.2 h1)

theorem pair_first (O R : GFam) (s : Split (pair O R) (fun x => x = (0, [], []) ∨ x = (1, [], []))
    which which) :
    Map ((pair O R).place which which s.own s.link s.legs (0, [], [])) O half inl half inl inl := by
  have odd : ∀ {p : Lab}, which p = (0, [], []) → p.1 % 2 = 1 → False := fun h h' => by
    have := which_zero.1 h
    omega
  constructor
  · rintro p ⟨⟨h1, h⟩ | ⟨h1, _⟩, hx⟩
    · exact ⟨h, inl_half h1, by simp [place, pair, h1], by simp [place, pair, h1],
        by simp [place, pair, h1]⟩
    · exact (odd hx h1).elim
  · exact fun p hp => ⟨⟨Or.inl ⟨inl_mod p, by simpa using hp⟩, which_inl p⟩, half_inl p⟩
  · rintro k ⟨⟨_, _, h⟩ | ⟨h1, _⟩, hx⟩
    · exact Or.inl h
    · exact (odd hx h1).elim
  · exact fun k hk => Or.inl ⟨Or.inl ⟨inl_mod _, inl_mod _, by simpa using hk⟩, which_inl _⟩
  · intro b hb
    refine ⟨⟨Or.inl ⟨inl_mod b, by simpa using hb⟩, ?_⟩, ?_⟩
    · simp [pair, which_inl]
    · simp [place, pair]
  · rintro b ⟨h, hx⟩
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact ⟨half b, h, inl_half h1⟩
    · have h0 : ¬b.1 % 2 = 0 := by omega
      simp only [pair, h0, ite_false, which_inr] at hx
      simp at hx
  · rintro n ⟨⟨h1, h⟩ | ⟨h1, _⟩, hx⟩
    · exact ⟨h, inl_half h1, by simp [place, pair, h1, NK.map_back half_inl]⟩
    · exact (odd hx h1).elim
  · exact fun n hn => ⟨⟨Or.inl ⟨inl_mod n, by simpa using hn⟩, which_inl n⟩, half_inl n⟩

theorem pair_second (O R : GFam) (s : Split (pair O R) (fun x => x = (0, [], []) ∨ x = (1, [], []))
    which which) :
    Map ((pair O R).place which which s.own s.link s.legs (1, [], [])) R half inr half inr inr := by
  have even : ∀ {p : Lab}, which p = (1, [], []) → p.1 % 2 = 0 → False := fun h h' => by
    have := which_one.1 h
    omega
  have not : ∀ {p : Lab}, p.1 % 2 = 1 → ¬p.1 % 2 = 0 := fun h => by omega
  constructor
  · rintro p ⟨⟨h1, _⟩ | ⟨h1, h⟩, hx⟩
    · exact (even hx h1).elim
    · exact ⟨h, inr_half h1, by simp [place, pair, h1], by simp [place, pair, h1],
        by simp [place, pair, h1]⟩
  · exact fun p hp => ⟨⟨Or.inr ⟨inr_mod p, by simpa using hp⟩, which_inr p⟩, half_inr p⟩
  · rintro k ⟨⟨h1, _⟩ | ⟨_, _, h⟩, hx⟩
    · exact (even hx h1).elim
    · exact Or.inl h
  · exact fun k hk => Or.inl ⟨Or.inr ⟨inr_mod _, inr_mod _, by simpa using hk⟩, which_inr _⟩
  · intro b hb
    refine ⟨⟨Or.inr ⟨inr_mod b, by simpa using hb⟩, ?_⟩, ?_⟩
    · simp [pair, which_inr]
    · simp [place, pair]
  · rintro b ⟨h, hx⟩
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
    · simp only [pair, h1, ite_true, which_inl] at hx
      simp at hx
    · exact ⟨half b, h, inr_half h1⟩
  · rintro n ⟨⟨h1, _⟩ | ⟨h1, h⟩, hx⟩
    · exact (even hx h1).elim
    · exact ⟨h, inr_half h1, by simp [place, pair, h1, NK.map_back half_inr]⟩
  · exact fun n hn => ⟨⟨Or.inr ⟨inr_mod n, by simpa using hn⟩, which_inr n⟩, half_inr n⟩

theorem ev_pair (O R : GFam) (σ : Lab → ℕ) :
    (pair O R).ev σ = O.ev (fun b => σ (inl b)) * R.ev fun b => σ (inr b) := by
  classical
  have fX : {x : Lab | x = (0, [], []) ∨ x = (1, [], [])}.Finite :=
    (Set.toFinite {(0, [], []), (1, [], [])}).subset fun x h => h
  have s := pair_split O R
  rw [ev_place fX s]
  have : fX.toFinset = {(0, [], []), (1, [], [])} := by
    ext x
    simp [Set.Finite.mem_toFinset]
  rw [this, Finset.prod_pair (by simp), ev_map (pair_first O R s), ev_map (pair_second O R s)]

/-- `O` beside `R`, each slot `r` of `R` with `J r` joined to the slot `j r` of `O`. -/
def glue (O R : GFam) (J : Lab → Prop) (j : Lab → Lab) (hj : ∀ r, R.B r → J r → O.B (j r)) : GFam :=
  { pair O R with
    K := fun k => (pair O R).K k ∨
      ∃ r, R.B r ∧ J r ∧ k = (inl (O.slot (j r)), inr (R.slot r))
    B := fun b => b.1 % 2 = 0 ∧ O.B (half b) ∧ (∀ r, R.B r → J r → j r ≠ half b) ∨
      b.1 % 2 = 1 ∧ R.B (half b) ∧ ¬J (half b)
    finB := (pair O R).finB.subset fun _ h =>
      h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
    link := by
      rintro k (h | ⟨r, h1, h2, rfl⟩)
      · exact (pair O R).link k h
      · exact ⟨Or.inl ⟨inl_mod _, by simpa using O.held _ (hj r h1 h2)⟩,
          Or.inr ⟨inr_mod _, by simpa using R.held _ h1⟩⟩
    held := fun b h => (pair O R).held b
      (h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) }

theorem glue_cut {O R : GFam} {J : Lab → Prop} {j : Lab → Lab} (hj : ∀ r, R.B r → J r → O.B (j r))
    {P : Lab → Prop} (hP : ∀ r, R.B r ↔ P r) :
    Cut (glue O R J j hj) (pair O R) fun q => ∃ r, P r ∧ J r ∧ q = (inl (j r), inr r) := by
  have eo : ∀ r, (pair O R).slot (inl (j r)) = inl (O.slot (j r)) := fun r => by simp [pair]
  have er : ∀ r, (pair O R).slot (inr r) = inr (R.slot r) := fun r => by simp [pair]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun k h => Or.inl h, ?_, ?_⟩
  · rintro k (h | ⟨r, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨r, (hP r).1 h1, h2, rfl⟩, Or.inl (by rw [eo, er])⟩
  · rintro _ ⟨r, h1, h2, rfl⟩
    have h1 := (hP r).2 h1
    refine ⟨Or.inl ⟨inl_mod _, by simpa using hj r h1 h2⟩, Or.inr ⟨inr_mod _, by simpa using h1⟩,
      Or.inl (Or.inr ⟨r, h1, h2, ?_⟩)⟩
    rw [eo, er]
  · exact fun b h => ⟨h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩, rfl⟩

/-- Joining equal diagrams at the same slots gives equal diagrams. -/
theorem glue_congr {O R O' R' : GFam} {J : Lab → Prop} {j : Lab → Lab}
    (hj : ∀ r, R.B r → J r → O.B (j r)) (hj' : ∀ r, R'.B r → J r → O'.B (j r))
    (bO : ∀ b, O.B b ↔ O'.B b) (bR : ∀ b, R.B b ↔ R'.B b)
    (dO : ∀ b, O.B b → O.dim (O.slot b) = O'.dim (O'.slot b))
    (dR : ∀ b, R.B b → R.dim (R.slot b) = R'.dim (R'.slot b))
    (eO : ∀ σ, O.ev σ = O'.ev σ) (eR : ∀ σ, R.ev σ = R'.ev σ) (σ : Lab → ℕ) :
    (glue O R J j hj).ev σ = (glue O' R' J j hj').ev σ := by
  refine cut_congr (glue_cut hj fun _ => Iff.rfl) (glue_cut hj' fun r => (bR r).symm) ?_ ?_ ?_
    (fun τ => ?_) σ
  · intro b
    refine or_congr (and_congr_right fun _ => and_congr (bO _) ?_)
      (and_congr_right fun _ => and_congr_left fun _ => bR _)
    exact forall_congr' fun r => imp_congr_left (bR r)
  · exact fun b => or_congr (and_congr_right fun _ => bO _) (and_congr_right fun _ => bR _)
  · rintro b (⟨h1, h⟩ | ⟨h1, h⟩)
    · simpa [pair, h1] using dO _ h
    · simpa [pair, h1] using dR _ h
  · rw [ev_pair, ev_pair, eO, eR]

/-! ## Split spiders put together -/

/-- The Z spider copies `h` of `H` with the phaseless `c h`, linked at the ports `a h`, `b h`. -/
structure Hubs (U : GFam) (H : Lab → Prop) (a b c : Lab → Lab) : Prop where
  inj : ∀ h, H h → ∀ k, H k → (a h = a k → h = k) ∧ (b h = b k → h = k) ∧ (c h = c k → h = k)
  apart : ∀ h, H h → ∀ k, H k → a h ≠ b k
  hub : ∀ h, H h → U.N h ∧ ¬H (c h) ∧ U.S (a h) ∧ U.S (b h) ∧ U.K (a h, b h) ∧
    U.own (a h) = h ∧ U.own (b h) = c h
  kind : ∀ h, H h → ∃ d f, U.kind h = .Z d f ∧ U.kind (c h) = .Z d (fun _ => 1) ∧
    U.dim (a h) = d ∧ U.dim (b h) = d
  alone : ∀ k, U.K k → ∀ h, H h → k = (a h, b h) ∨
    ((k.1 ≠ a h ∧ k.1 ≠ b h) ∧ k.2 ≠ a h ∧ k.2 ≠ b h)
  free : ∀ s, U.B s → ∀ h, H h → U.slot s ≠ a h ∧ U.slot s ≠ b h
  named : ∀ n, U.N n → ∀ p ∈ (U.kind n).legs, ∀ h, H h → p ≠ a h ∧ p ≠ b h

variable {U : GFam} {H : Lab → Prop} {a b c : Lab → Lab}

open Classical in
/-- `U` with each `c h` put into `h`. -/
noncomputable def fuse (U : GFam) (H : Lab → Prop) (a b c : Lab → Lab) (u : Hubs U H a b c) :
    GFam where
  S p := U.S p ∧ ∀ h, H h → p ≠ a h ∧ p ≠ b h
  K k := U.K k ∧ ∀ h, H h → k ≠ (a h, b h)
  B := U.B
  N n := U.N n ∧ ∀ h, H h → n ≠ c h
  dim := U.dim
  own p := if e : ∃ h, H h ∧ U.own p = c h then e.choose else U.own p
  out := U.out
  slot := U.slot
  kind := U.kind
  finS := U.finS.subset fun _ h => h.1
  finB := U.finB
  finN := U.finN.subset fun _ h => h.1
  link k hk := by
    have := U.link k hk.1
    exact ⟨⟨this.1, fun h hh => ((u.alone k hk.1 h hh).resolve_left (hk.2 h hh)).1⟩,
      this.2, fun h hh => ((u.alone k hk.1 h hh).resolve_left (hk.2 h hh)).2⟩
  held s hs := ⟨U.held s hs, u.free s hs⟩
  home p hp := by
    by_cases e : ∃ h, H h ∧ U.own p = c h
    · rw [dite_eq_left e]
      exact ⟨(u.hub _ e.choose_spec.1).1, fun h hh e' => (u.hub h hh).2.1 (e' ▸ e.choose_spec.1)⟩
    · rw [dite_eq_right e]
      exact ⟨U.home p hp.1, fun h hh e' => e ⟨h, hh, e'⟩⟩
  legs n hn p hp := ⟨U.legs n hn.1 p hp, u.named n hn.1 p hp⟩

/-- The node of a port of `c h` in `fuse`. -/
theorem fuse_own_hub (u : Hubs U H a b c) {p h : Lab} (hh : H h) (e : U.own p = c h) :
    (fuse U H a b c u).own p = h := by
  have e' : ∃ k, H k ∧ U.own p = c k := ⟨h, hh, e⟩
  refine (dite_eq_left e').trans ?_
  exact (u.inj _ e'.choose_spec.1 h hh).2.2 (e'.choose_spec.2.symm.trans e)

/-- The node of any other port. -/
theorem fuse_own (u : Hubs U H a b c) {p : Lab} (e : ∀ h, H h → U.own p ≠ c h) :
    (fuse U H a b c u).own p = U.own p :=
  dite_eq_right fun h => e _ h.choose_spec.1 h.choose_spec.2

theorem fuse_unfuse (u : Hubs U H a b c) : Unfuse (fuse U H a b c u) U H a b c := by
  constructor
  · intro p
    constructor
    · intro hp
      by_cases e : ∃ h, H h ∧ (p = a h ∨ p = b h)
      · exact Or.inr e
      · exact Or.inl ⟨hp, fun h hh =>
          ⟨fun e' => e ⟨h, hh, Or.inl e'⟩, fun e' => e ⟨h, hh, Or.inr e'⟩⟩⟩
    · rintro (h | ⟨h, hh, rfl | rfl⟩)
      · exact h.1
      · exact (u.hub h hh).2.2.1
      · exact (u.hub h hh).2.2.2.1
  · exact fun h hh hp => (hp.2 h hh).1 rfl
  · exact fun h hh hp => (hp.2 h hh).2 rfl
  · exact u.apart
  · exact u.inj
  · exact fun _ _ => rfl
  · intro k
    constructor
    · intro hk
      by_cases e : ∃ h, H h ∧ k = (a h, b h)
      · exact Or.inr e
      · exact Or.inl ⟨hk, fun h hh e' => e ⟨h, hh, e'⟩⟩
    · rintro (h | ⟨h, hh, rfl⟩)
      · exact h.1
      · exact (u.hub h hh).2.2.2.2.1
  · exact fun _ => Iff.rfl
  · exact fun _ _ => rfl
  · intro n
    constructor
    · intro hn
      by_cases e : ∃ h, H h ∧ n = c h
      · exact Or.inr e
      · exact Or.inl ⟨hn, fun h hh e' => e ⟨h, hh, e'⟩⟩
    · rintro (h | ⟨h, hh, rfl⟩)
      · exact h.1
      · rw [← (u.hub h hh).2.2.2.2.2.2]
        exact U.home _ (u.hub h hh).2.2.2.1
  · exact fun h hh hn => hn.2 h hh rfl
  · intro h hh
    obtain ⟨h1, _, _, _, _, o1, o2⟩ := u.hub h hh
    obtain ⟨d, f, k1, k2, d1, d2⟩ := u.kind h hh
    exact ⟨⟨h1, fun k hk e => (u.hub k hk).2.1 (e ▸ hh)⟩, d, f, k1, k1, k2, d1, d2, o1, o2⟩
  · exact fun _ _ _ => rfl
  · intro p _
    by_cases e : ∃ h, H h ∧ U.own p = c h
    · obtain ⟨h, hh, e⟩ := e
      rw [fuse_own_hub u hh e]
      exact Or.inr ⟨hh, e⟩
    · exact Or.inl (fuse_own u fun h hh e' => e ⟨h, hh, e'⟩).symm
  · exact fun _ _ => rfl

theorem ev_fuse (u : Hubs U H a b c) (σ : Lab → ℕ) : (fuse U H a b c u).ev σ = U.ev σ :=
  ev_unfuse (fuse_unfuse u) σ

end GFam

end ArchytasZX
