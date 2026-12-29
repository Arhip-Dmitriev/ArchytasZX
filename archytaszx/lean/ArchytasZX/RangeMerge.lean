/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeGlue
import ArchytasZX.RangeMatch
import ArchytasZX.Rules

/-!
# Fusion of a family of Z spiders into others

`GFam.ev_merge` puts every copy of one node family, phaseless Z spiders, into the Z spider at the
other end of one of its links; a spider can take many of them. `GFam.ev_slide` moves the phases of
a family over such links first, one copy for each spider.
-/

namespace ArchytasZX

open Finset

theorem prod_slide {N G : Finset Lab} {m : Lab → Lab} {u v : Lab → ℂ} (hG : G ⊆ N)
    (hm : ∀ g ∈ G, m g ∈ N ∧ m g ∉ G) (inj : ∀ g ∈ G, ∀ k ∈ G, m g = m k → g = k)
    (both : ∀ g ∈ G, u g * u (m g) = v g * v (m g))
    (rest : ∀ n ∈ N, n ∉ G → (∀ g ∈ G, m g ≠ n) → u n = v n) :
    ∏ n ∈ N, u n = ∏ n ∈ N, v n := by
  classical
  have sub : G ∪ G.image m ⊆ N := by
    intro n hn
    rcases Finset.mem_union.1 hn with h | h
    · exact hG h
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact (hm g hg).1
  have dis : Disjoint G (G.image m) := by
    refine Finset.disjoint_left.2 fun n h h' => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h'
    exact (hm g hg).2 h
  have part : ∀ w : Lab → ℂ, ∏ n ∈ N, w n =
      (∏ n ∈ N \ (G ∪ G.image m), w n) * ∏ g ∈ G, w g * w (m g) := by
    intro w
    rw [← Finset.prod_sdiff sub, Finset.prod_union dis,
      Finset.prod_image (fun g hg k hk e => inj g hg k hk e), Finset.prod_mul_distrib]
  rw [part u, part v]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun n hn => ?_) (Finset.prod_congr rfl both)
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hn
  refine rest n h1 (fun h => h2 (Finset.mem_union_left _ h)) fun g hg e => h2 ?_
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, e⟩)

theorem NK.map_id (k : NK) : k.map id = k := by
  cases k <;> simp [NK.map]

theorem NK.val_leg {d : ℕ} {c : ℕ → ℂ} {O I : Set Lab} {ν : Lab → ℕ} {p : Lab}
    (hp : p ∈ O ∨ p ∈ I) :
    (NK.Z d c).val O I ν = c (ν p) * (NK.Z d (fun _ => 1)).val O I ν := by
  classical
  simp only [NK.val]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : ∀ q, q ∈ O ∨ q ∈ I → ν q = k
  · rw [ite_eq_left h, ite_eq_left h, h p hp, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The coefficients of two phases on one spider. -/
theorem NK.kind_mul {d : ℕ} {u v w : ℕ → ℝ} (h : ∀ k, u k = v k + w k) :
    NK.Z d (fun k => ex (u k)) = NK.Z d (fun k => ex (v k) * ex (w k)) := by
  refine congrArg (NK.Z d) (funext fun k => ?_)
  rw [h k, ex_add]

/-- The coefficients of two phases on one spider, up to whole turns. -/
theorem NK.kind_mul_turns {d : ℕ} {u v w : ℕ → ℝ} (h : ∀ k, ∃ z : ℤ, u k = v k + w k + z) :
    NK.Z d (fun k => ex (u k)) = NK.Z d (fun k => ex (v k) * ex (w k)) := by
  refine congrArg (NK.Z d) (funext fun k => ?_)
  obtain ⟨z, hz⟩ := h k
  rw [hz, ex_int, ex_add]

namespace GFam

/-! ## Phases -/

/-- `C` is `A` with the phase of each copy `n` of the family `i` at the spider `m n`, which the
link of `b n` and `a n` joins to it. -/
structure Slide (A C : GFam) (i : ℕ) (m a b t : Lab → Lab) : Prop where
  ports : C.S = A.S
  links : C.K = A.K
  slots : C.B = A.B
  nodes : C.N = A.N
  dims : C.dim = A.dim
  owns : C.own = A.own
  outs : C.out = A.out
  places : C.slot = A.slot
  guest : ∀ n, A.N n → n.1 = i → ((m n).1 ≠ i ∧ t (m n) = n) ∧ (A.S (a n) ∧ A.S (b n) ∧
    A.Joined (a n) (b n) ∧ A.own (a n) = m n ∧ A.own (b n) = n) ∧
    ∃ d x e, A.kind n = .Z d e ∧ C.kind n = .Z d (fun _ => 1) ∧ A.kind (m n) = .Z d x ∧
      C.kind (m n) = .Z d (fun k => x k * e k)
  rest : ∀ n, A.N n → n.1 ≠ i → C.kind n = A.kind n ∨ ∃ g, (A.N g ∧ g.1 = i) ∧ m g = n

theorem ev_slide {A C : GFam} {i : ℕ} {m a b t : Lab → Lab} (s : Slide A C i m a b t)
    (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  classical
  obtain ⟨S, K, B, N, dim, own, out, slot, kind, h1, h2, h3, h4, h5, h6, h7⟩ := C
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, guest, rest⟩ := s
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 guest rest
  subst e1 e2 e3 e4 e5 e6 e7 e8
  have fG : {n | A.N n ∧ n.1 = i}.Finite := A.finN.subset fun _ h => h.1
  have mG : ∀ n, n ∈ fG.toFinset ↔ A.N n ∧ n.1 = i := fun n => fG.mem_toFinset
  change A.r.ev σ = RSet.ev
    { A.r with w := fun n => (kind n).val (A.side n true) (A.side n false) } σ
  unfold RSet.ev
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : A.r.Pins σ (ext A.r.S ν)
  · refine (ite_eq_left h).trans (Eq.trans ?_ (ite_eq_left h).symm)
    have side : ∀ p, A.S p → p ∈ A.side (A.own p) true ∨ p ∈ A.side (A.own p) false := by
      intro p hp
      cases e : A.out p
      · exact Or.inr ⟨hp, rfl, e⟩
      · exact Or.inl ⟨hp, rfl, e⟩
    refine prod_slide (G := fG.toFinset) (m := m) ?_ ?_ ?_ ?_ ?_
    · exact fun n hn => mem_N.2 ((mG n).1 hn).1
    · intro n hn
      obtain ⟨k1, k2⟩ := (mG n).1 hn
      obtain ⟨⟨g1, _⟩, ⟨g2, _, _, g3, _⟩, _⟩ := guest n k1 k2
      exact ⟨mem_N.2 (g3 ▸ A.home _ g2), fun h => g1 ((mG _).1 h).2⟩
    · intro n hn k hk e
      obtain ⟨n1, n2⟩ := (mG n).1 hn
      obtain ⟨k1, k2⟩ := (mG k).1 hk
      rw [← (guest n n1 n2).1.2, ← (guest k k1 k2).1.2, e]
    · intro n hn
      obtain ⟨k1, k2⟩ := (mG n).1 hn
      obtain ⟨_, ⟨a1, b1, j, a2, b2⟩, d, x, e, z1, z2, z3, z4⟩ := guest n k1 k2
      have same : ext A.r.S ν (a n) = ext A.r.S ν (b n) := by
        rcases j with j | j
        · exact h.1 _ (mem_K.2 j)
        · exact (h.1 _ (mem_K.2 j)).symm
      have sa := side _ a1
      have sb := side _ b1
      rw [a2] at sa
      rw [b2] at sb
      change (A.kind n).val _ _ _ * (A.kind (m n)).val _ _ _ =
        (kind n).val _ _ _ * (kind (m n)).val _ _ _
      rw [z1, z2, z3, z4, NK.val_leg (c := e) sb, NK.val_leg (c := x) sa,
        NK.val_leg (c := fun k => x k * e k) sa, same]
      ring
    · intro n hn hg no
      have hn := mem_N.1 hn
      have hi : n.1 ≠ i := fun e => hg ((mG n).2 ⟨hn, e⟩)
      rcases rest n hn hi with e | ⟨g, hg', e⟩
      · change (A.kind n).val _ _ _ = (kind n).val _ _ _
        rw [e]
      · exact absurd e (no g ((mG g).2 hg'))
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

/-! ## Many spiders at one -/

/-- The nodes of `H` are Z or X spiders or W nodes; the port `b n` of `n`, the only input of a W
node, is linked to the port `a n` of the spider `m n` of the same sort. -/
structure Guests (U : GFam) (H : Lab → Prop) (m a b : Lab → Lab) : Prop where
  hub : ∀ n, H n → ¬H (m n) ∧ U.S (a n) ∧ U.S (b n) ∧ U.K (a n, b n) ∧ U.own (a n) = m n ∧
    U.own (b n) = n
  kind : ∀ n, H n → ∃ d, Halves U U (m n) n (a n) (b n) d ∧ U.dim (a n) = d ∧ U.dim (b n) = d
  alone : ∀ k, U.K k → ∀ n, H n → k = (a n, b n) ∨
    ((k.1 ≠ a n ∧ k.1 ≠ b n) ∧ k.2 ≠ a n ∧ k.2 ≠ b n)
  free : ∀ s, U.B s → ∀ n, H n → U.slot s ≠ a n ∧ U.slot s ≠ b n
  named : ∀ k, U.N k → ∀ p ∈ (U.kind k).legs, ∀ n, H n → p ≠ a n ∧ p ≠ b n

variable {U : GFam} {H : Lab → Prop} {m a b : Lab → Lab}

open Classical in
/-- `U` with each `n` of `H` put into `m n`. -/
noncomputable def merged (u : Guests U H m a b) : GFam where
  S p := U.S p ∧ ∀ n, H n → p ≠ a n ∧ p ≠ b n
  K k := U.K k ∧ ∀ n, H n → k ≠ (a n, b n)
  B := U.B
  N n := U.N n ∧ ¬H n
  dim := U.dim
  own p := if H (U.own p) then m (U.own p) else U.own p
  out := U.out
  slot := U.slot
  kind := U.kind
  finS := U.finS.subset fun _ h => h.1
  finB := U.finB
  finN := U.finN.subset fun _ h => h.1
  link k hk := by
    have := U.link k hk.1
    exact ⟨⟨this.1, fun n hn => ((u.alone k hk.1 n hn).resolve_left (hk.2 n hn)).1⟩,
      this.2, fun n hn => ((u.alone k hk.1 n hn).resolve_left (hk.2 n hn)).2⟩
  held s hs := ⟨U.held s hs, u.free s hs⟩
  home p hp := by
    by_cases e : H (U.own p)
    · rw [ite_eq_left e]
      obtain ⟨h1, h2, _, _, h3, _⟩ := u.hub _ e
      exact ⟨h3 ▸ U.home _ h2, h1⟩
    · rw [ite_eq_right e]
      exact ⟨U.home p hp.1, e⟩
  legs n hn p hp := ⟨U.legs n hn.1 p hp, u.named n hn.1 p hp⟩

theorem own_merged (u : Guests U H m a b) {p : Lab} (h : H (U.own p)) :
    (merged u).own p = m (U.own p) :=
  ite_eq_left h

theorem own_merged_of_not (u : Guests U H m a b) {p : Lab} (h : ¬H (U.own p)) :
    (merged u).own p = U.own p :=
  ite_eq_right h

theorem Guests.ne (u : Guests U H m a b) {n k : Lab} (hn : H n) (hk : H k) : a n ≠ b k := by
  intro e
  obtain ⟨h1, _, _, _, h2, _⟩ := u.hub n hn
  exact h1 (by rw [← h2, e, (u.hub k hk).2.2.2.2.2]; exact hk)

theorem Guests.inj_b (u : Guests U H m a b) {n k : Lab} (hn : H n) (hk : H k) (e : b n = b k) :
    n = k := by
  rw [← (u.hub n hn).2.2.2.2.2, e, (u.hub k hk).2.2.2.2.2]

theorem Guests.inj_a (u : Guests U H m a b) {n k : Lab} (hn : H n) (hk : H k) (e : a n = a k) :
    n = k := by
  rcases u.alone _ (u.hub k hk).2.2.2.1 n hn with h | h
  · exact (u.inj_b hk hn (Prod.mk.inj h).2).symm
  · exact absurd e.symm h.1.1

theorem Guests.one (u : Guests U H m a b) {g : Lab} (hg : H g) :
    Hubs U (fun h => h = m g) (fun _ => a g) (fun _ => b g) (fun _ => g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := u.hub g hg
  constructor
  · rintro _ rfl _ rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact fun _ _ _ _ => u.ne hg hg
  · rintro _ rfl
    exact ⟨h5 ▸ U.home _ h2, fun e => h1 (e ▸ hg), h2, h3, h4, h5, h6⟩
  · rintro _ rfl
    exact u.kind g hg
  · exact fun k hk _ _ => u.alone k hk g hg
  · exact fun s hs _ _ => u.free s hs g hg
  · exact fun n hn p hp _ _ => u.named n hn p hp g hg

theorem Guests.others (u : Guests U H m a b) {g : Lab} (hg : H g) :
    Guests (fuse U _ _ _ _ (u.one hg)) (fun n => H n ∧ n ≠ g) m a b := by
  constructor
  · rintro n ⟨hn, ne⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := u.hub n hn
    refine ⟨fun h => h1 h.1, ⟨h2, fun _ _ => ⟨fun e => ne (u.inj_a hn hg e), u.ne hn hg⟩⟩,
      ⟨h3, fun _ _ => ⟨fun e => u.ne hg hn e.symm, fun e => ne (u.inj_b hn hg e)⟩⟩,
      ⟨h4, fun _ _ e => ne (u.inj_a hn hg (Prod.mk.inj e).1)⟩, ?_, ?_⟩
    · rw [fuse_own _ fun _ _ e => h1 (by rw [← h5, e]; exact hg), h5]
    · rw [fuse_own _ fun _ _ e => ne (by rw [← h6, e]), h6]
  · rintro n ⟨hn, ne⟩
    obtain ⟨d, k, e⟩ := u.kind n hn
    refine ⟨d, k.imp id (Or.imp (fun ⟨k1, k2, k3, k4, k5, k6, only⟩ =>
      ⟨k1, k2, k3, k4, k5, k6, fun p hp o => ?_⟩) id), e⟩
    by_cases h : U.own p = g
    · rw [fuse_own_hub (u.one hg) rfl h] at o
      exact absurd (o ▸ hn) (u.hub g hg).1
    · rw [fuse_own (u.one hg) fun _ _ => h] at o
      exact only p hp.1 o
  · exact fun k hk n hn => u.alone k hk.1 n hn.1
  · exact fun s hs n hn => u.free s hs n hn.1
  · exact fun k hk p hp n hn => u.named k hk.1 p hp n hn.1

theorem Guests.map (u : Guests U H m a b) {g : Lab} (hg : H g) :
    Map (merged (u.others hg)) (merged u) id id id id id := by
  have cases : ∀ {P : Lab → Prop}, P g → (∀ n, H n ∧ n ≠ g → P n) → ∀ n, H n → P n := by
    intro P h h' n hn
    by_cases e : n = g
    · exact e ▸ h
    · exact h' n ⟨hn, e⟩
  constructor
  · rintro p ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, cases (h2 _ rfl) h3⟩, rfl, rfl, ?_, rfl⟩
    change (merged u).own p = (merged (u.others hg)).own p
    by_cases e : U.own p = g
    · have e' := fuse_own_hub (u.one hg) rfl e
      rw [own_merged u (e ▸ hg), own_merged_of_not (u.others hg), e', e]
      rw [e']
      exact fun h => (u.hub g hg).1 h.1
    · have e' := fuse_own (u.one hg) (p := p) fun _ _ => e
      by_cases h : H (U.own p)
      · rw [own_merged u h, own_merged (u.others hg), e']
        rw [e']
        exact ⟨h, e⟩
      · rw [own_merged_of_not u h, own_merged_of_not (u.others hg), e']
        rw [e']
        exact fun h' => h h'.1
  · rintro p ⟨h1, h2⟩
    exact ⟨⟨⟨h1, fun _ _ => h2 g hg⟩, fun n hn => h2 n hn.1⟩, rfl⟩
  · rintro k ⟨⟨h1, h2⟩, h3⟩
    exact Or.inl ⟨h1, cases (h2 _ rfl) h3⟩
  · rintro k ⟨h1, h2⟩
    exact Or.inl ⟨⟨h1, fun _ _ => h2 g hg⟩, fun n hn => h2 n hn.1⟩
  · exact fun s hs => ⟨hs, rfl⟩
  · exact fun s hs => ⟨s, hs, rfl⟩
  · rintro n ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun h => h3 ⟨h, h2 _ rfl⟩⟩, rfl, (NK.map_id _).symm⟩
  · rintro n ⟨h1, h2⟩
    refine ⟨⟨⟨h1, fun _ _ e => h2 ?_⟩, fun h => h2 h.1⟩, rfl⟩
    have e : n = g := e
    exact e ▸ hg

theorem ev_merged (T : Finset Lab) : ∀ (U : GFam) (H : Lab → Prop) (u : Guests U H m a b),
    (∀ n, H n ↔ n ∈ T) → ∀ σ, U.ev σ = (merged u).ev σ := by
  classical
  refine Finset.induction_on T ?_ ?_
  · intro U H u e σ
    have no : ∀ n, ¬H n := fun n h => absurd ((e n).1 h) (Finset.notMem_empty n)
    refine ev_map (f := id) (g := id) (fN := id) (gN := id) (β := id) ?_ σ
    constructor
    · exact fun p hp => ⟨⟨hp, fun n hn => absurd hn (no n)⟩, rfl, rfl, own_merged_of_not u (no _), rfl⟩
    · exact fun p hp => ⟨hp.1, rfl⟩
    · exact fun k hk => Or.inl ⟨hk, fun n hn => absurd hn (no n)⟩
    · exact fun k hk => Or.inl hk.1
    · exact fun s hs => ⟨hs, rfl⟩
    · exact fun s hs => ⟨s, hs, rfl⟩
    · exact fun n hn => ⟨⟨hn, no n⟩, rfl, (NK.map_id _).symm⟩
    · exact fun n hn => ⟨hn.1, rfl⟩
  · intro g T hT ih U H u e σ
    have hg : H g := (e g).2 (Finset.mem_insert_self g T)
    refine (ev_fuse (u.one hg) σ).symm.trans ((ih _ _ (u.others hg) (fun n => ?_) σ).trans ?_)
    · constructor
      · exact fun h => (Finset.mem_insert.1 ((e n).1 h.1)).resolve_left h.2
      · exact fun h => ⟨(e n).2 (Finset.mem_insert_of_mem h), fun e' => hT (e' ▸ h)⟩
    · exact ev_map (u.map hg) σ

/-! ## One node family put into others -/

/-- `C` is `A` with each copy `n` of the family `i`, a phaseless Z spider or a W node, put into the
spider `m n` at the other end of the link of `b n` and `a n`; `t` finds `n` from `a n`. The other ports and
nodes are renamed by `f` and `fN`, with inverses `g` and `gN`; `f` leads to
the family `o`, which `C` lacks, at the ports `a n` and `b n`. -/
structure Merge (A C : GFam) (i o : ℕ) (f g fN gN m a b t : Lab → Lab) : Prop where
  inside : ∀ x, C.S x → x.1 ≠ o
  guest : ∀ n, A.N n → n.1 = i → ((m n).1 ≠ i ∧ t (a n) = n) ∧ (A.S (a n) ∧ A.S (b n) ∧
    A.Joined (a n) (b n) ∧ A.own (a n) = m n ∧ A.own (b n) = n) ∧
    ((f (a n)).1 = o ∧ (f (b n)).1 = o) ∧
    ∃ d, Halves A A (m n) n (a n) (b n) d ∧ A.dim (a n) = d ∧ A.dim (b n) = d
  into : ∀ x, A.S x → (∃ n, (A.N n ∧ n.1 = i) ∧ (x = a n ∨ x = b n)) ∨
    (C.S (f x) ∧ g (f x) = x ∧ C.dim (f x) = A.dim x ∧ C.out (f x) = A.out x) ∧
      ((A.own x).1 ≠ i ∧ C.own (f x) = fN (A.own x) ∨
        (A.own x).1 = i ∧ C.own (f x) = fN (m (A.own x)))
  back : ∀ x, C.S x → A.S (g x) ∧ f (g x) = x
  kept : ∀ n, A.N n → n.1 ≠ i → C.N (fN n) ∧ gN (fN n) = n ∧ C.kind (fN n) = (A.kind n).map f
  node_back : ∀ n, C.N n → A.N (gN n) ∧ (gN n).1 ≠ i ∧ fN (gN n) = n
  link : ∀ k, A.K k → (∃ n, (A.N n ∧ n.1 = i) ∧ (k = (a n, b n) ∨ k = (b n, a n))) ∨
    C.Joined (f k.1) (f k.2)
  link_back : ∀ k, C.K k → A.Joined (g k.1) (g k.2)
  slots : ∀ s, C.B s ↔ A.B s
  slot : ∀ s, A.B s → C.slot s = f (A.slot s)

variable {A C : GFam} {i o : ℕ} {f g fN gN t : Lab → Lab}

theorem Joined.held {x y : Lab} (h : C.Joined x y) : C.S x ∧ C.S y := by
  rcases h with h | h
  · exact C.link _ h
  · exact (C.link _ h).symm

/-- `A` with the links of `b n` and `a n` from `a n` on. -/
def turned (u : Merge A C i o f g fN gN m a b t) : GFam :=
  { A with
    K := fun k => (A.K k ∧ ¬∃ n, (A.N n ∧ n.1 = i) ∧ k = (b n, a n)) ∨
      ∃ n, (A.N n ∧ n.1 = i) ∧ k = (a n, b n)
    link := by
      rintro k (h | ⟨n, hn, rfl⟩)
      · exact A.link k h.1
      · obtain ⟨_, ⟨h1, h2, _⟩, _⟩ := u.guest n hn.1 hn.2
        exact ⟨h1, h2⟩ }

theorem turned_map (u : Merge A C i o f g fN gN m a b t) :
    Map A (turned u) id id id id id := by
  constructor
  · exact fun p hp => ⟨hp, rfl, rfl, rfl, rfl⟩
  · exact fun p hp => ⟨hp, rfl⟩
  · intro k hk
    by_cases h : ∃ n, (A.N n ∧ n.1 = i) ∧ k = (b n, a n)
    · obtain ⟨n, hn, rfl⟩ := h
      exact Or.inr (Or.inr ⟨n, hn, rfl⟩)
    · exact Or.inl (Or.inl ⟨hk, h⟩)
  · rintro k (h | ⟨n, hn, rfl⟩)
    · exact Or.inl h.1
    · exact (u.guest n hn.1 hn.2).2.1.2.2.1
  · exact fun s hs => ⟨hs, rfl⟩
  · exact fun s hs => ⟨s, hs, rfl⟩
  · exact fun n hn => ⟨hn, rfl, (NK.map_id _).symm⟩
  · exact fun n hn => ⟨hn, rfl⟩

theorem Merge.guests (u : Merge A C i o f g fN gN m a b t) :
    Guests (turned u) (fun n => A.N n ∧ n.1 = i) m a b := by
  have off : ∀ {x}, C.S (f x) → ∀ n, A.N n ∧ n.1 = i → x ≠ a n ∧ x ≠ b n := by
    intro x hx n hn
    obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := u.guest n hn.1 hn.2
    exact ⟨fun e => u.inside _ hx (e ▸ h1), fun e => u.inside _ hx (e ▸ h2)⟩
  have ne : ∀ n k, A.N n ∧ n.1 = i → A.N k ∧ k.1 = i → a n ≠ b k := by
    intro n k hn hk e
    obtain ⟨⟨h1, _⟩, ⟨_, _, _, h2, _⟩, _⟩ := u.guest n hn.1 hn.2
    obtain ⟨_, ⟨_, _, _, _, h3⟩, _⟩ := u.guest k hk.1 hk.2
    exact h1 (by rw [← h2, e, h3]; exact hk.2)
  have same : ∀ n k, A.N n ∧ n.1 = i → A.N k ∧ k.1 = i → a n = a k → n = k := by
    intro n k hn hk e
    rw [← (u.guest n hn.1 hn.2).1.2, e, (u.guest k hk.1 hk.2).1.2]
  have same' : ∀ n k, A.N n ∧ n.1 = i → A.N k ∧ k.1 = i → b n = b k → n = k := by
    intro n k hn hk e
    rw [← (u.guest n hn.1 hn.2).2.1.2.2.2.2, e, (u.guest k hk.1 hk.2).2.1.2.2.2.2]
  constructor
  · intro n hn
    obtain ⟨⟨h1, _⟩, ⟨h2, h3, _, h4, h5⟩, _⟩ := u.guest n hn.1 hn.2
    exact ⟨fun h => h1 h.2, h2, h3, Or.inr ⟨n, hn, rfl⟩, h4, h5⟩
  · exact fun n hn => (u.guest n hn.1 hn.2).2.2.2
  · intro k hk n hn
    have joint : ∀ j, A.N j ∧ j.1 = i → k = (a j, b j) → k = (a n, b n) ∨
        ((k.1 ≠ a n ∧ k.1 ≠ b n) ∧ k.2 ≠ a n ∧ k.2 ≠ b n) := by
      rintro j hj rfl
      by_cases e : j = n
      · exact Or.inl (by rw [e])
      · exact Or.inr ⟨⟨fun h => e (same j n hj hn h), ne j n hj hn⟩,
          fun h => ne n j hn hj h.symm, fun h => e (same' j n hj hn h)⟩
    rcases hk with ⟨hk, no⟩ | ⟨j, hj, e⟩
    · rcases u.link k hk with ⟨j, hj, e | e⟩ | h
      · exact joint j hj e
      · exact absurd ⟨j, hj, e⟩ no
      · exact Or.inr ⟨off h.held.1 n hn, off h.held.2 n hn⟩
    · exact joint j hj e
  · intro s hs n hn
    refine off ?_ n hn
    change C.S (f (A.slot s))
    rw [← u.slot s hs]
    exact C.held s ((u.slots s).2 hs)
  · intro k hk p hp n hn
    by_cases e : k.1 = i
    · obtain ⟨_, _, _, d, h, _⟩ := u.guest k hk e
      change p ∈ (A.kind k).legs at hp
      rw [h.legs.2] at hp
      exact absurd hp List.not_mem_nil
    · obtain ⟨h1, _, h2⟩ := u.kept k hk e
      refine off (C.legs _ h1 _ ?_) n hn
      rw [h2, NK.legs_map]
      exact List.mem_map_of_mem hp

theorem merged_map (u : Merge A C i o f g fN gN m a b t) :
    Map (merged u.guests) C f g fN gN id := by
  have off : ∀ {x}, C.S (f x) → ∀ n, A.N n ∧ n.1 = i → x ≠ a n ∧ x ≠ b n := by
    intro x hx n hn
    obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := u.guest n hn.1 hn.2
    exact ⟨fun e => u.inside _ hx (e ▸ h1), fun e => u.inside _ hx (e ▸ h2)⟩
  constructor
  · rintro x ⟨hx, free⟩
    rcases u.into x hx with ⟨n, hn, h⟩ | ⟨⟨h1, h2, h3, h4⟩, h⟩
    · exact (h.elim (free n hn).1 (free n hn).2).elim
    · refine ⟨h1, h2, h3, ?_, h4⟩
      change C.own (f x) = fN ((merged u.guests).own x)
      rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [own_merged_of_not u.guests fun h => k1 h.2]
        exact k2
      · rw [own_merged u.guests ⟨A.home x hx, k1⟩]
        exact k2
  · intro x hx
    obtain ⟨h1, h2⟩ := u.back x hx
    exact ⟨⟨h1, off (h2.symm ▸ hx)⟩, h2⟩
  · rintro k ⟨hk | ⟨n, hn, e⟩, no⟩
    · rcases u.link k hk.1 with ⟨n, hn, e | e⟩ | h
      · exact absurd e (no n hn)
      · exact absurd ⟨n, hn, e⟩ hk.2
      · exact h
    · exact absurd e (no n hn)
  · intro k hk
    have h1 := off (x := g k.1) ((u.back _ (C.link k hk).1).2.symm ▸ (C.link k hk).1)
    have h2 := off (x := g k.2) ((u.back _ (C.link k hk).2).2.symm ▸ (C.link k hk).2)
    have keep : ∀ x y, (∀ n, A.N n ∧ n.1 = i → x ≠ a n ∧ x ≠ b n) → A.K (x, y) →
        (merged u.guests).K (x, y) := fun x y h hk =>
      ⟨Or.inl ⟨hk, fun ⟨n, hn, e⟩ => (h n hn).2 (Prod.mk.inj e).1⟩,
        fun n hn e => (h n hn).1 (Prod.mk.inj e).1⟩
    exact (u.link_back k hk).imp (keep _ _ h1) (keep _ _ h2)
  · exact fun s hs => ⟨(u.slots s).1 hs, u.slot s ((u.slots s).1 hs)⟩
  · exact fun s hs => ⟨s, (u.slots s).2 hs, rfl⟩
  · exact fun n hn => u.kept n hn.1 fun e => hn.2 ⟨hn.1, e⟩
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := u.node_back n hn
    exact ⟨⟨h1, fun h => h2 h.2⟩, h3⟩

theorem ev_merge (u : Merge A C i o f g fN gN m a b t) (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  have fH : {n | A.N n ∧ n.1 = i}.Finite := A.finN.subset fun _ h => h.1
  exact (ev_map (turned_map u) σ).trans
    ((ev_merged fH.toFinset _ _ u.guests (fun _ => fH.mem_toFinset.symm) σ).trans
      (ev_map (merged_map u) σ))

end GFam

end ArchytasZX
