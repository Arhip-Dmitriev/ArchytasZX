/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeGlue

/-!
# Taking a smaller diagram out of a larger one

`GFam.Remove G O R` states that `G`, the diagram at the larger count, is `O`, the one at the smaller
count, joined to the rest `R`: `gO` and `gR` give the port copy of `G` at each port copy of `O` and
`R`, `nO` and `nR` the node copy. `GFam.remove_congr` is the rule removal.
-/

namespace ArchytasZX

namespace GFam

/-- The data of a removal: the slots `r` of `R` in `J` are joined to the slots `j r` of `O`; the
copies `h` of `H` in `O` have new legs at `hub h` in `R`, moved over the port `s h` of `O` to the
port `t h` of `R`. -/
structure Moves where
  J : Lab → Prop
  j : Lab → Lab
  H : Lab → Prop
  s : Lab → Lab
  t : Lab → Lab
  hub : Lab → Lab

/-- `G` is `O` joined to `R`; `βO` and `βR` give the slot of `G` at each slot left open. -/
structure Remove (G O R : GFam) (m : Moves) (gO gR nO nR βO βR : Lab → Lab) : Prop where
  join : ∀ r, R.B r → m.J r → O.B (m.j r)
  hubs : ∀ h, m.H h → O.N h ∧ O.S (m.s h) ∧ O.own (m.s h) = h ∧ R.S (m.t h) ∧
    R.own (m.t h) = m.hub h ∧ nR (m.hub h) = nO h
  hub_inj : ∀ h, m.H h → ∀ k, m.H k → m.hub h = m.hub k → h = k
  hub_kind : ∀ h, m.H h → ∃ d f, O.kind h = .Z d f ∧ R.kind (m.hub h) = .Z d (fun _ => 1) ∧
    O.dim (m.s h) = d ∧ R.dim (m.t h) = d
  hub_join : ∀ h, m.H h → ∃ r, R.B r ∧ m.J r ∧ O.slot (m.j r) = m.s h ∧ R.slot r = m.t h
  free_O : ∀ b, O.B b → ∀ h, m.H h → O.slot b = m.s h → ∃ r, R.B r ∧ m.J r ∧ m.j r = b
  free_R : ∀ r, R.B r → ∀ h, m.H h → R.slot r = m.t h → m.J r ∧ O.slot (m.j r) = m.s h
  from_O : ∀ r, R.B r → m.J r → ∀ h, m.H h → O.slot (m.j r) = m.s h → R.slot r = m.t h
  alone_O : ∀ k, O.K k → ∀ h, m.H h → k.1 ≠ m.s h ∧ k.2 ≠ m.s h
  alone_R : ∀ k, R.K k → ∀ h, m.H h → k.1 ≠ m.t h ∧ k.2 ≠ m.t h
  named_O : ∀ n, O.N n → ∀ p ∈ (O.kind n).legs, ∀ h, m.H h → p ≠ m.s h
  named_R : ∀ n, R.N n → ∀ p ∈ (R.kind n).legs, ∀ h, m.H h → p ≠ m.t h
  port_O : ∀ q, O.S q → (∀ h, m.H h → q ≠ m.s h) →
    G.S (gO q) ∧ G.dim (gO q) = O.dim q ∧ G.own (gO q) = nO (O.own q) ∧ G.out (gO q) = O.out q
  port_R : ∀ q, R.S q → (∀ h, m.H h → q ≠ m.t h) →
    G.S (gR q) ∧ G.dim (gR q) = R.dim q ∧ G.own (gR q) = nR (R.own q) ∧ G.out (gR q) = R.out q
  port_onto : ∀ p, G.S p → (∃ q, O.S q ∧ (∀ h, m.H h → q ≠ m.s h) ∧ gO q = p) ∨
    ∃ q, R.S q ∧ (∀ h, m.H h → q ≠ m.t h) ∧ gR q = p
  inj_O : ∀ q, O.S q → ∀ q', O.S q' → gO q = gO q' → q = q'
  inj_R : ∀ q, R.S q → (∀ h, m.H h → q ≠ m.t h) → ∀ q', R.S q' → (∀ h, m.H h → q' ≠ m.t h) →
    gR q = gR q' → q = q'
  apart : ∀ q, O.S q → (∀ h, m.H h → q ≠ m.s h) → ∀ q', R.S q' → (∀ h, m.H h → q' ≠ m.t h) →
    gO q ≠ gR q'
  link_O : ∀ k, O.K k → G.K (gO k.1, gO k.2) ∨ G.K (gO k.2, gO k.1)
  link_R : ∀ k, R.K k → G.K (gR k.1, gR k.2) ∨ G.K (gR k.2, gR k.1)
  link_J : ∀ r, R.B r → m.J r → (∃ h, m.H h ∧ O.slot (m.j r) = m.s h) ∨
    G.K (gO (O.slot (m.j r)), gR (R.slot r)) ∨ G.K (gR (R.slot r), gO (O.slot (m.j r)))
  link_onto : ∀ k, G.K k →
    (∃ l, O.K l ∧ (k = (gO l.1, gO l.2) ∨ k = (gO l.2, gO l.1))) ∨
    (∃ l, R.K l ∧ (k = (gR l.1, gR l.2) ∨ k = (gR l.2, gR l.1))) ∨
    ∃ r, R.B r ∧ m.J r ∧ (∀ h, m.H h → O.slot (m.j r) ≠ m.s h) ∧
      (k = (gO (O.slot (m.j r)), gR (R.slot r)) ∨ k = (gR (R.slot r), gO (O.slot (m.j r))))
  slot_O : ∀ b, O.B b → (∀ r, R.B r → m.J r → m.j r ≠ b) →
    G.B (βO b) ∧ G.slot (βO b) = gO (O.slot b)
  slot_R : ∀ r, R.B r → ¬m.J r → G.B (βR r) ∧ G.slot (βR r) = gR (R.slot r)
  slot_onto : ∀ c, G.B c → (∃ b, O.B b ∧ (∀ r, R.B r → m.J r → m.j r ≠ b) ∧ βO b = c) ∨
    ∃ r, R.B r ∧ ¬m.J r ∧ βR r = c
  slot_inj_O : ∀ b, O.B b → (∀ r, R.B r → m.J r → m.j r ≠ b) → ∀ b', O.B b' →
    (∀ r, R.B r → m.J r → m.j r ≠ b') → βO b = βO b' → b = b'
  slot_inj_R : ∀ r, R.B r → ¬m.J r → ∀ r', R.B r' → ¬m.J r' → βR r = βR r' → r = r'
  slot_apart : ∀ b, O.B b → (∀ r, R.B r → m.J r → m.j r ≠ b) → ∀ r, R.B r → ¬m.J r → βO b ≠ βR r
  node_O : ∀ n, O.N n → G.N (nO n) ∧ G.kind (nO n) = (O.kind n).map gO
  node_R : ∀ n, R.N n → (∀ h, m.H h → n ≠ m.hub h) →
    G.N (nR n) ∧ G.kind (nR n) = (R.kind n).map gR
  node_onto : ∀ n, G.N n → (∃ l, O.N l ∧ nO l = n) ∨
    ∃ l, R.N l ∧ (∀ h, m.H h → l ≠ m.hub h) ∧ nR l = n
  node_inj_O : ∀ n, O.N n → ∀ n', O.N n' → nO n = nO n' → n = n'
  node_inj_R : ∀ n, R.N n → (∀ h, m.H h → n ≠ m.hub h) → ∀ n', R.N n' →
    (∀ h, m.H h → n' ≠ m.hub h) → nR n = nR n' → n = n'
  node_apart : ∀ n, O.N n → ∀ n', R.N n' → (∀ h, m.H h → n' ≠ m.hub h) → nO n ≠ nR n'

variable {G O R : GFam} {m : Moves} {gO gR nO nR βO βR : Lab → Lab}

/-- A map given on each of the two diagrams of a pair. -/
def two (f f' : Lab → Lab) (p : Lab) : Lab := if p.1 % 2 = 0 then f (half p) else f' (half p)

@[simp] theorem two_inl (f f' : Lab → Lab) (p : Lab) : two f f' (inl p) = f p := by simp [two]
@[simp] theorem two_inr (f f' : Lab → Lab) (p : Lab) : two f f' (inr p) = f' p := by simp [two]

theorem inl_inj {p q : Lab} (h : inl p = inl q) : p = q := by
  rw [← half_inl p, h, half_inl]

theorem inr_inj {p q : Lab} (h : inr p = inr q) : p = q := by
  rw [← half_inr p, h, half_inr]

theorem inl_ne_inr (p q : Lab) : inl p ≠ inr q := fun h => by
  have h1 := inl_mod p
  have h2 := inr_mod q
  rw [h] at h1
  omega

theorem cases_lab {P Q : Lab → Prop} {p : Lab}
    (h : p.1 % 2 = 0 ∧ P (half p) ∨ p.1 % 2 = 1 ∧ Q (half p)) :
    (∃ q, P q ∧ p = inl q) ∨ ∃ q, Q q ∧ p = inr q :=
  h.imp (fun h => ⟨_, h.2, (inl_half h.1).symm⟩) fun h => ⟨_, h.2, (inr_half h.1).symm⟩

theorem NK.map_two (f g : Lab → Lab) (k : NK) : (k.map g).map f = k.map fun p => f (g p) := by
  cases k with
  | Z d c => rfl
  | X d c => rfl
  | C g => rfl
  | L ls g' => simp [NK.map, List.map_map, Function.comp_def]

namespace Remove

/-- `O` joined to `R`, the spiders of `H` still split. -/
abbrev big (u : Remove G O R m gO gR nO nR βO βR) : GFam := glue O R m.J m.j u.join

theorem hubs' (u : Remove G O R m gO gR nO nR βO βR) :
    Hubs u.big (fun p => ∃ h, m.H h ∧ p = inl h) (fun p => inl (m.s (half p)))
      (fun p => inr (m.t (half p))) (fun p => inr (m.hub (half p))) := by
  constructor
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
    simp only [half_inl]
    obtain ⟨_, _, o1, _, o2, _⟩ := u.hubs h hh
    obtain ⟨_, _, o3, _, o4, _⟩ := u.hubs k hk
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [← o1, inl_inj e, o3]
    · rw [u.hub_inj h hh k hk (by rw [← o2, inr_inj e, o4])]
    · rw [u.hub_inj h hh k hk (inr_inj e)]
  · exact fun _ _ _ _ => inl_ne_inr _ _
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨h1, h2, o1, h3, o2, _⟩ := u.hubs h hh
    obtain ⟨r, r1, r2, e1, e2⟩ := u.hub_join h hh
    simp only [half_inl]
    refine ⟨Or.inl ⟨inl_mod _, by simpa using h1⟩, ?_, Or.inl ⟨inl_mod _, by simpa using h2⟩,
      Or.inr ⟨inr_mod _, by simpa using h3⟩, Or.inr ⟨r, r1, r2, by rw [e1, e2]⟩, ?_, ?_⟩
    · rintro ⟨k, _, e⟩
      exact inl_ne_inr _ _ e.symm
    · simp [glue, pair, o1]
    · simp [glue, pair, o2]
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨d, f, k1, k2, d1, d2⟩ := u.hub_kind h hh
    exact ⟨d, Or.inl ⟨f, by simp [glue, pair, k1, NK.map], by simp [glue, pair, k1, NK.map],
      by simp [glue, pair, k2, NK.map]⟩, by simp [glue, pair, d1], by simp [glue, pair, d2]⟩
  · rintro ⟨k1, k2⟩ hk _ ⟨h, hh, rfl⟩
    simp only [half_inl]
    rcases hk with (⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩) | ⟨r, r1, r2, e⟩
    · obtain ⟨n1, n2⟩ := u.alone_O _ hk h hh
      dsimp only at h1 h2 n1 n2
      rw [← inl_half h1, ← inl_half h2]
      exact Or.inr ⟨⟨fun e => n1 (inl_inj e), inl_ne_inr _ _⟩, fun e => n2 (inl_inj e),
        inl_ne_inr _ _⟩
    · obtain ⟨n1, n2⟩ := u.alone_R _ hk h hh
      dsimp only at h1 h2 n1 n2
      rw [← inr_half h1, ← inr_half h2]
      exact Or.inr ⟨⟨(inl_ne_inr _ _).symm, fun e => n1 (inr_inj e)⟩, (inl_ne_inr _ _).symm,
        fun e => n2 (inr_inj e)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      by_cases e1 : O.slot (m.j r) = m.s h
      · left
        rw [e1, u.from_O r r1 r2 h hh e1]
      · exact Or.inr ⟨⟨fun e => e1 (inl_inj e), inl_ne_inr _ _⟩, (inl_ne_inr _ _).symm,
          fun e => e1 (u.free_R r r1 h hh (inr_inj e)).2⟩
  · rintro b hb _ ⟨h, hh, rfl⟩
    simp only [half_inl]
    rcases hb with ⟨h1, hb, hj⟩ | ⟨h1, hb, hj⟩
    · have e : u.big.slot b = inl (O.slot (half b)) := by simp [glue, pair, h1]
      rw [e]
      refine ⟨fun e => ?_, inl_ne_inr _ _⟩
      obtain ⟨r, r1, r2, r3⟩ := u.free_O _ hb h hh (inl_inj e)
      exact hj r r1 r2 r3
    · have e : u.big.slot b = inr (R.slot (half b)) := by simp [glue, pair, h1]
      rw [e]
      exact ⟨(inl_ne_inr _ _).symm, fun e => hj (u.free_R _ hb h hh (inr_inj e)).1⟩
  · rintro n hn p hp _ ⟨h, hh, rfl⟩
    simp only [half_inl]
    rcases hn with ⟨h1, hn⟩ | ⟨h1, hn⟩
    · have e : u.big.kind n = (O.kind (half n)).map inl := by simp [glue, pair, h1]
      rw [e, NK.legs_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨fun e => u.named_O _ hn q hq h hh (inl_inj e), inl_ne_inr _ _⟩
    · have e : u.big.kind n = (R.kind (half n)).map inr := by simp [glue, pair, h1]
      rw [e, NK.legs_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨(inl_ne_inr _ _).symm, fun e => u.named_R _ hn q hq h hh (inr_inj e)⟩

/-- `O` joined to `R`. -/
noncomputable abbrev whole (u : Remove G O R m gO gR nO nR βO βR) : GFam :=
  fuse u.big _ _ _ _ u.hubs'

theorem S_iff (u : Remove G O R m gO gR nO nR βO βR) (p : Lab) : u.whole.S p ↔
    (∃ q, O.S q ∧ (∀ h, m.H h → q ≠ m.s h) ∧ p = inl q) ∨
    ∃ q, R.S q ∧ (∀ h, m.H h → q ≠ m.t h) ∧ p = inr q := by
  constructor
  · rintro ⟨h, hn⟩
    rcases cases_lab h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · refine Or.inl ⟨q, hq, fun h hh e => (hn (inl h) ⟨h, hh, rfl⟩).1 ?_, rfl⟩
      simp [e]
    · refine Or.inr ⟨q, hq, fun h hh e => (hn (inl h) ⟨h, hh, rfl⟩).2 ?_, rfl⟩
      simp [e]
  · rintro (⟨q, hq, hn, rfl⟩ | ⟨q, hq, hn, rfl⟩)
    · refine ⟨Or.inl ⟨inl_mod _, by simpa using hq⟩, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      simp only [half_inl]
      exact ⟨fun e => hn h hh (inl_inj e), inl_ne_inr _ _⟩
    · refine ⟨Or.inr ⟨inr_mod _, by simpa using hq⟩, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      simp only [half_inl]
      exact ⟨(inl_ne_inr _ _).symm, fun e => hn h hh (inr_inj e)⟩

theorem N_iff (u : Remove G O R m gO gR nO nR βO βR) (n : Lab) : u.whole.N n ↔
    (∃ l, O.N l ∧ n = inl l) ∨ ∃ l, R.N l ∧ (∀ h, m.H h → l ≠ m.hub h) ∧ n = inr l := by
  constructor
  · rintro ⟨h, hn⟩
    rcases cases_lab h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · refine Or.inr ⟨q, hq, fun h hh e => hn (inl h) ⟨h, hh, rfl⟩ ?_, rfl⟩
      simp [e]
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, hn, rfl⟩)
    · refine ⟨Or.inl ⟨inl_mod _, by simpa using hq⟩, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      exact inl_ne_inr _ _
    · refine ⟨Or.inr ⟨inr_mod _, by simpa using hq⟩, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      simp only [half_inl]
      exact fun e => hn h hh (inr_inj e)

theorem B_iff (u : Remove G O R m gO gR nO nR βO βR) (b : Lab) : u.whole.B b ↔
    (∃ q, (O.B q ∧ ∀ r, R.B r → m.J r → m.j r ≠ q) ∧ b = inl q) ∨
    ∃ q, (R.B q ∧ ¬m.J q) ∧ b = inr q := by
  constructor
  · intro h
    exact cases_lab (P := fun q => O.B q ∧ ∀ r, R.B r → m.J r → m.j r ≠ q)
      (Q := fun q => R.B q ∧ ¬m.J q) h
  · rintro (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
    · exact Or.inl ⟨inl_mod _, by simpa using h⟩
    · exact Or.inr ⟨inr_mod _, by simpa using h⟩

theorem own_inl (u : Remove G O R m gO gR nO nR βO βR) (q : Lab) :
    u.whole.own (inl q) = inl (O.own q) := by
  have e : u.big.own (inl q) = inl (O.own q) := by simp [glue, pair]
  refine (fuse_own u.hubs' ?_).trans e
  rintro _ ⟨h, hh, rfl⟩
  rw [e]
  exact inl_ne_inr _ _

theorem own_inr (u : Remove G O R m gO gR nO nR βO βR) (q : Lab) :
    two nO nR (u.whole.own (inr q)) = nR (R.own q) := by
  have e : u.big.own (inr q) = inr (R.own q) := by simp [glue, pair]
  by_cases hh : ∃ h, m.H h ∧ R.own q = m.hub h
  · obtain ⟨h, hh, e'⟩ := hh
    have : u.whole.own (inr q) = inl h :=
      fuse_own_hub u.hubs' ⟨h, hh, rfl⟩ (by rw [e, e', half_inl])
    rw [this, two_inl, e']
    exact (u.hubs h hh).2.2.2.2.2.symm
  · have : u.whole.own (inr q) = inr (R.own q) := by
      refine (fuse_own u.hubs' ?_).trans e
      rintro _ ⟨h, h1, rfl⟩
      rw [e, half_inl]
      exact fun e' => hh ⟨h, h1, inr_inj e'⟩
    rw [this, two_inr]

/-- Port copies of `G` from those of the join, one to one. -/
theorem port_inj (u : Remove G O R m gO gR nO nR βO βR) {p q : Lab} (hp : u.whole.S p)
    (hq : u.whole.S q) (e : two gO gR p = two gO gR q) : p = q := by
  rcases (u.S_iff p).1 hp with ⟨p, h1, n1, rfl⟩ | ⟨p, h1, n1, rfl⟩ <;>
    rcases (u.S_iff q).1 hq with ⟨q, h2, n2, rfl⟩ | ⟨q, h2, n2, rfl⟩ <;>
    simp only [two_inl, two_inr] at e
  · rw [u.inj_O p h1 q h2 e]
  · exact absurd e (u.apart p h1 n1 q h2 n2)
  · exact absurd e.symm (u.apart q h2 n2 p h1 n1)
  · rw [u.inj_R p h1 n1 q h2 n2 e]

theorem node_inj (u : Remove G O R m gO gR nO nR βO βR) {p q : Lab} (hp : u.whole.N p)
    (hq : u.whole.N q) (e : two nO nR p = two nO nR q) : p = q := by
  rcases (u.N_iff p).1 hp with ⟨p, h1, rfl⟩ | ⟨p, h1, n1, rfl⟩ <;>
    rcases (u.N_iff q).1 hq with ⟨q, h2, rfl⟩ | ⟨q, h2, n2, rfl⟩ <;>
    simp only [two_inl, two_inr] at e
  · rw [u.node_inj_O p h1 q h2 e]
  · exact absurd e (u.node_apart p h1 q h2 n2)
  · exact absurd e.symm (u.node_apart q h2 p h1 n1)
  · rw [u.node_inj_R p h1 n1 q h2 n2 e]

theorem slot_inj (u : Remove G O R m gO gR nO nR βO βR) {p q : Lab} (hp : u.whole.B p)
    (hq : u.whole.B q) (e : two βO βR p = two βO βR q) : p = q := by
  rcases (u.B_iff p).1 hp with ⟨p, ⟨h1, n1⟩, rfl⟩ | ⟨p, ⟨h1, n1⟩, rfl⟩ <;>
    rcases (u.B_iff q).1 hq with ⟨q, ⟨h2, n2⟩, rfl⟩ | ⟨q, ⟨h2, n2⟩, rfl⟩ <;>
    simp only [two_inl, two_inr] at e
  · rw [u.slot_inj_O p h1 n1 q h2 n2 e]
  · exact absurd e (u.slot_apart p h1 n1 q h2 n2)
  · exact absurd e.symm (u.slot_apart q h2 n2 p h1 n1)
  · rw [u.slot_inj_R p h1 n1 q h2 n2 e]

theorem slot_at (u : Remove G O R m gO gR nO nR βO βR) {b : Lab} (hb : u.whole.B b) :
    G.B (two βO βR b) ∧ G.slot (two βO βR b) = two gO gR (u.whole.slot b) := by
  rcases (u.B_iff b).1 hb with ⟨q, ⟨h1, n1⟩, rfl⟩ | ⟨q, ⟨h1, n1⟩, rfl⟩
  · have e : u.whole.slot (inl q) = inl (O.slot q) := by simp [fuse, glue, pair]
    rw [e, two_inl, two_inl]
    exact u.slot_O q h1 n1
  · have e : u.whole.slot (inr q) = inr (R.slot q) := by simp [fuse, glue, pair]
    rw [e, two_inr, two_inr]
    exact u.slot_R q h1 n1

open Classical in
/-- A label that `f` takes to `p` among those of `P`. -/
noncomputable def pre (P : Lab → Prop) (f : Lab → Lab) (p : Lab) : Lab :=
  if e : ∃ q, P q ∧ f q = p then e.choose else p

theorem pre_spec {P : Lab → Prop} {f : Lab → Lab} {p : Lab} (e : ∃ q, P q ∧ f q = p) :
    P (pre P f p) ∧ f (pre P f p) = p := by
  unfold pre
  rw [dite_eq_left e]
  exact e.choose_spec

theorem map (u : Remove G O R m gO gR nO nR βO βR) :
    Map u.whole G (two gO gR) (pre u.whole.S (two gO gR)) (two nO nR)
      (pre u.whole.N (two nO nR)) (pre u.whole.B (two βO βR)) := by
  have gf : ∀ q, u.whole.S q → pre u.whole.S (two gO gR) (two gO gR q) = q := fun q hq => by
    obtain ⟨h1, h2⟩ := pre_spec (P := u.whole.S) (f := two gO gR) ⟨q, hq, rfl⟩
    exact u.port_inj h1 hq h2
  have inO : ∀ q, O.S q → (∀ h, m.H h → q ≠ m.s h) → u.whole.S (inl q) := fun q h1 h2 =>
    (u.S_iff _).2 (Or.inl ⟨q, h1, h2, rfl⟩)
  have inR : ∀ q, R.S q → (∀ h, m.H h → q ≠ m.t h) → u.whole.S (inr q) := fun q h1 h2 =>
    (u.S_iff _).2 (Or.inr ⟨q, h1, h2, rfl⟩)
  have gO' : ∀ q, O.S q → (∀ h, m.H h → q ≠ m.s h) →
      pre u.whole.S (two gO gR) (gO q) = inl q := fun q h1 h2 => by
    simpa using gf _ (inO q h1 h2)
  have gR' : ∀ q, R.S q → (∀ h, m.H h → q ≠ m.t h) →
      pre u.whole.S (two gO gR) (gR q) = inr q := fun q h1 h2 => by
    simpa using gf _ (inR q h1 h2)
  have not_hub : ∀ k : Lab × Lab, (∀ h, m.H h → k ≠ (inl (m.s h), inr (m.t h))) →
      ∀ p, (∃ h, m.H h ∧ p = inl h) → k ≠ (inl (m.s (half p)), inr (m.t (half p))) := by
    rintro k hk _ ⟨h, hh, rfl⟩
    rw [half_inl]
    exact hk h hh
  have tie : ∀ r, R.B r → m.J r → (∀ h, m.H h → O.slot (m.j r) ≠ m.s h) →
      ∀ h, m.H h → R.slot r ≠ m.t h := fun r r1 _ n h hh e => n h hh (u.free_R r r1 h hh e).2
  constructor
  · intro p hp
    rcases (u.S_iff p).1 hp with ⟨q, h1, n1, rfl⟩ | ⟨q, h1, n1, rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := u.port_O q h1 n1
      refine ⟨by simpa using a1, gf _ hp, ?_, ?_, ?_⟩
      · rw [two_inl, a2]
        simp [fuse, glue, pair]
      · rw [two_inl, a3, own_inl, two_inl]
      · rw [two_inl, a4]
        simp [fuse, glue, pair]
    · obtain ⟨a1, a2, a3, a4⟩ := u.port_R q h1 n1
      refine ⟨by simpa using a1, gf _ hp, ?_, ?_, ?_⟩
      · rw [two_inr, a2]
        simp [fuse, glue, pair]
      · rw [two_inr, a3, own_inr]
      · rw [two_inr, a4]
        simp [fuse, glue, pair]
  · intro p hp
    refine pre_spec ?_
    rcases u.port_onto p hp with ⟨q, h1, n1, e⟩ | ⟨q, h1, n1, e⟩
    · exact ⟨_, inO q h1 n1, by rw [two_inl, e]⟩
    · exact ⟨_, inR q h1 n1, by rw [two_inr, e]⟩
  · rintro ⟨k1, k2⟩ ⟨hk, n⟩
    rcases hk with (⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩) | ⟨r, r1, r2, e⟩
    · have := u.link_O _ hk
      rw [← inl_half h1, ← inl_half h2]
      simpa only [two_inl] using this
    · have := u.link_R _ hk
      rw [← inr_half h1, ← inr_half h2]
      simpa only [two_inr] using this
    · rw [e]
      simp only [two_inl, two_inr]
      refine (u.link_J r r1 r2).resolve_left ?_
      rintro ⟨h, hh, e1⟩
      refine n (inl h) ⟨h, hh, rfl⟩ ?_
      rw [e]
      change _ = (inl (m.s (half (inl h))), inr (m.t (half (inl h))))
      rw [half_inl, e1, u.from_O r r1 r2 h hh e1]
  · intro k hk
    rcases u.link_onto k hk with ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | ⟨r, r1, r2, n, e⟩
    · have a1 := gO' _ (O.link l hl).1 fun h hh => (u.alone_O l hl h hh).1
      have a2 := gO' _ (O.link l hl).2 fun h hh => (u.alone_O l hl h hh).2
      have : u.whole.K (inl l.1, inl l.2) := by
        refine ⟨Or.inl (Or.inl ⟨inl_mod _, inl_mod _, by simpa using hl⟩), not_hub _ fun h _ e => ?_⟩
        exact inl_ne_inr _ _ (congrArg Prod.snd e)
      rcases e with rfl | rfl
      · exact Or.inl (by rw [a1, a2]; exact this)
      · exact Or.inr (by rw [a1, a2]; exact this)
    · have a1 := gR' _ (R.link l hl).1 fun h hh => (u.alone_R l hl h hh).1
      have a2 := gR' _ (R.link l hl).2 fun h hh => (u.alone_R l hl h hh).2
      have : u.whole.K (inr l.1, inr l.2) := by
        refine ⟨Or.inl (Or.inr ⟨inr_mod _, inr_mod _, by simpa using hl⟩), not_hub _ fun h _ e => ?_⟩
        exact inl_ne_inr _ _ (congrArg Prod.fst e).symm
      rcases e with rfl | rfl
      · exact Or.inl (by rw [a1, a2]; exact this)
      · exact Or.inr (by rw [a1, a2]; exact this)
    · have a1 := gO' _ (O.held _ (u.join r r1 r2)) n
      have a2 := gR' _ (R.held r r1) (tie r r1 r2 n)
      have : u.whole.K (inl (O.slot (m.j r)), inr (R.slot r)) := by
        refine ⟨Or.inr ⟨r, r1, r2, rfl⟩, not_hub _ fun h hh e => ?_⟩
        exact n h hh (inl_inj (congrArg Prod.fst e))
      rcases e with rfl | rfl
      · exact Or.inl (by rw [a1, a2]; exact this)
      · exact Or.inr (by rw [a1, a2]; exact this)
  · intro c hc
    have ex : ∃ b, u.whole.B b ∧ two βO βR b = c := by
      rcases u.slot_onto c hc with ⟨b, h1, n1, e⟩ | ⟨r, h1, n1, e⟩
      · exact ⟨inl b, (u.B_iff _).2 (Or.inl ⟨b, ⟨h1, n1⟩, rfl⟩), by rw [two_inl, e]⟩
      · exact ⟨inr r, (u.B_iff _).2 (Or.inr ⟨r, ⟨h1, n1⟩, rfl⟩), by rw [two_inr, e]⟩
    obtain ⟨h1, h2⟩ := pre_spec ex
    refine ⟨h1, ?_⟩
    rw [← (u.slot_at h1).2, h2]
  · intro b hb
    refine ⟨_, (u.slot_at hb).1, ?_⟩
    obtain ⟨h1, h2⟩ := pre_spec (P := u.whole.B) (f := two βO βR) ⟨b, hb, rfl⟩
    exact u.slot_inj h1 hb h2
  · intro n hn
    have back : pre u.whole.N (two nO nR) (two nO nR n) = n := by
      obtain ⟨h1, h2⟩ := pre_spec (P := u.whole.N) (f := two nO nR) ⟨n, hn, rfl⟩
      exact u.node_inj h1 hn h2
    refine ⟨?_, back, ?_⟩
    · rcases (u.N_iff n).1 hn with ⟨l, h1, rfl⟩ | ⟨l, h1, n1, rfl⟩
      · simpa using (u.node_O l h1).1
      · simpa using (u.node_R l h1 n1).1
    · rcases (u.N_iff n).1 hn with ⟨l, h1, rfl⟩ | ⟨l, h1, n1, rfl⟩
      · have e : u.whole.kind (inl l) = (O.kind l).map inl := by simp [fuse, glue, pair]
        rw [two_inl, (u.node_O l h1).2, e, NK.map_two]
        simp only [two_inl]
      · have e : u.whole.kind (inr l) = (R.kind l).map inr := by simp [fuse, glue, pair]
        rw [two_inr, (u.node_R l h1 n1).2, e, NK.map_two]
        simp only [two_inr]
  · intro n hn
    refine pre_spec ?_
    rcases u.node_onto n hn with ⟨l, h1, e⟩ | ⟨l, h1, n1, e⟩
    · exact ⟨_, (u.N_iff _).2 (Or.inl ⟨l, h1, rfl⟩), by rw [two_inl, e]⟩
    · exact ⟨_, (u.N_iff _).2 (Or.inr ⟨l, h1, n1, rfl⟩), by rw [two_inr, e]⟩

theorem ev_eq (u : Remove G O R m gO gR nO nR βO βR) (σ : Lab → ℕ) :
    G.ev σ = (glue O R m.J m.j u.join).ev fun b => σ (two βO βR b) := by
  rw [← ev_fuse u.hubs', ev_map u.map]
  refine RSet.ev_congr fun c hc => ?_
  have hc := mem_B.1 hc
  have ex : ∃ b, u.whole.B b ∧ two βO βR b = c := by
    rcases u.slot_onto c hc with ⟨b, h1, n1, e⟩ | ⟨r, h1, n1, e⟩
    · exact ⟨inl b, (u.B_iff _).2 (Or.inl ⟨b, ⟨h1, n1⟩, rfl⟩), by rw [two_inl, e]⟩
    · exact ⟨inr r, (u.B_iff _).2 (Or.inr ⟨r, ⟨h1, n1⟩, rfl⟩), by rw [two_inr, e]⟩
  exact congrArg σ (pre_spec ex).2.symm

end Remove

/-- Two diagrams at the larger count are equal when they are at the smaller one and the rests are,
both joined at the same slots. -/
theorem remove_congr {G' O' R' : GFam} {gO' gR' nO' nR' : Lab → Lab} {m' : Moves}
    (u : Remove G O R m gO gR nO nR βO βR) (u' : Remove G' O' R' m' gO' gR' nO' nR' βO βR)
    (hJ : m'.J = m.J) (hj : m'.j = m.j)
    (bO : ∀ b, O.B b ↔ O'.B b) (bR : ∀ b, R.B b ↔ R'.B b)
    (dO : ∀ b, O.B b → O.dim (O.slot b) = O'.dim (O'.slot b))
    (dR : ∀ b, R.B b → R.dim (R.slot b) = R'.dim (R'.slot b))
    (eO : ∀ σ, O.ev σ = O'.ev σ) (eR : ∀ σ, R.ev σ = R'.ev σ) (σ : Lab → ℕ) :
    G.ev σ = G'.ev σ := by
  obtain ⟨J, j, H, s, t, hub⟩ := m
  obtain ⟨J', j', H', s', t', hub'⟩ := m'
  simp only at hJ hj
  subst hJ hj
  rw [u.ev_eq, u'.ev_eq]
  exact glue_congr u.join u'.join bO bR dO dR eO eR _

end GFam

end ArchytasZX
