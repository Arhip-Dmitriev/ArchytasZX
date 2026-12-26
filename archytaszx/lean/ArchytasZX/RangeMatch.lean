/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeMore

/-!
# Identity spiders between links

`GFam.ev_bypass` takes out one family of phaseless spiders of two legs, each between two links,
and joins the two links; the other labels are renamed.
-/

namespace ArchytasZX

open Finset

namespace RSet

variable {G G' : RSet}

/-- `G'` is `G` with an identity node `c h`, its ports `a h` and `b h`, inside the link of the
ports `p h` and `q h`, for each `h ∈ H`. -/
structure Bypass (G G' : RSet) (H : Finset Lab) (a b c p q : Lab → Lab) : Prop where
  more : More G.S G'.S H a b
  dim : ∀ x ∈ G.S, G'.dim x = G.dim x
  dims : ∀ h ∈ H, G'.dim (a h) = G.dim (p h) ∧ G'.dim (b h) = G.dim (p h)
  ends : ∀ h ∈ H, p h ∈ G.S
  link : ∀ k ∈ G'.K, (k ∈ G.K ∨ (k.2, k.1) ∈ G.K) ∨ ∃ h ∈ H,
    k = (a h, p h) ∨ k = (p h, a h) ∨ k = (b h, q h) ∨ k = (q h, b h)
  link_back : ∀ k ∈ G.K, (k ∈ G'.K ∨ (k.2, k.1) ∈ G'.K) ∨ ∃ h ∈ H, k = (p h, q h) ∨ k = (q h, p h)
  one : ∀ h ∈ H, (a h, p h) ∈ G'.K ∨ (p h, a h) ∈ G'.K
  two : ∀ h ∈ H, (b h, q h) ∈ G'.K ∨ (q h, b h) ∈ G'.K
  both : ∀ h ∈ H, (p h, q h) ∈ G.K ∨ (q h, p h) ∈ G.K
  slots : G'.B = G.B
  slot : ∀ b ∈ G.B, G'.slot b = G.slot b
  node : ∀ n, n ∈ G'.N ↔ n ∈ G.N ∨ ∃ h ∈ H, n = c h
  c_new : ∀ h ∈ H, c h ∉ G.N
  c_inj : ∀ h ∈ H, ∀ k ∈ H, c h = c k → h = k
  same : ∀ n ∈ G.N, ∀ ν, G'.w n ν = G.w n ν
  weight : ∀ h ∈ H, ∀ ν : Lab → ℕ, ν (a h) < G'.dim (a h) →
    G'.w (c h) ν = if ν (a h) = ν (b h) then 1 else 0

theorem pinned {K : Finset (Lab × Lab)} {ν : Lab → ℕ} (h : ∀ k ∈ K, ν k.1 = ν k.2) {x y : Lab}
    (e : (x, y) ∈ K ∨ (y, x) ∈ K) : ν x = ν y :=
  e.elim (fun e => h _ e) fun e => (h _ e).symm

theorem ev_bypass (hG : G.Ok) {H : Finset Lab} {a b c p q : Lab → Lab}
    (u : Bypass G G' H a b c p q) (σ : Lab → ℕ) : G.ev σ = G'.ev σ := by
  classical
  let f : (Lab → ℕ) → ℂ := fun ν => if G.Pins σ ν then ∏ n ∈ G.N, G.w n ν else 0
  let t : Lab → (Lab → ℕ) → ℂ := fun h ν =>
    if ν (a h) = ν (p h) ∧ ν (b h) = ν (a h) then 1 else 0
  have hf : ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → f ν = f ν' := by
    intro ν ν' e
    have hp : G.Pins σ ν ↔ G.Pins σ ν' := by
      refine and_congr (forall₂_congr fun k hk => ?_) (forall₂_congr fun b hb => ?_)
      · rw [e _ (hG.link k hk).1, e _ (hG.link k hk).2]
      · rw [e _ (hG.slot b hb)]
    simp only [f, hp]
    rw [Finset.prod_congr rfl fun n hn => hG.node n hn ν ν' e]
  have ht : ∀ h ∈ H, ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → ν (a h) = ν' (a h) →
      ν (b h) = ν' (b h) → t h ν = t h ν' := by
    intro h hh ν ν' e ea eb
    simp only [t, ea, eb, e _ (u.ends h hh)]
  have key := sum_more u.more G'.dim f t hf ht
  have big : ∀ ν ∈ digitsOver (fun p : G'.S => G'.dim p),
      (if G'.Pins σ (ext G'.S ν) then ∏ n ∈ G'.N, G'.w n (ext G'.S ν) else 0) =
      f (ext G'.S ν) * ∏ h ∈ H, t h (ext G'.S ν) := by
    intro ν' hν
    have low : ∀ h ∈ H, ext G'.S ν' (a h) < G'.dim (a h) := by
      intro h hh
      have : a h ∈ G'.S := (u.more.port _).2 (Or.inr ⟨h, hh, Or.inl rfl⟩)
      rw [ext_mem ν' this]
      exact mem_digitsOver.1 hν ⟨_, this⟩
    generalize ext G'.S ν' = ν at low
    have hN : G'.N = G.N ∪ H.image c := by
      ext n
      simp only [u.node, Finset.mem_union, Finset.mem_image]
      exact or_congr_right ⟨fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩, fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩⟩
    have d : Disjoint G.N (H.image c) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hn'
      exact u.c_new h hh hn
    have hw : ∏ n ∈ G'.N, G'.w n ν =
        (∏ n ∈ G.N, G.w n ν) * ∏ h ∈ H, if ν (a h) = ν (b h) then 1 else 0 := by
      rw [hN, Finset.prod_union d, Finset.prod_image fun h hh k hk e => u.c_inj h hh k hk e,
        Finset.prod_congr rfl fun n hn => u.same n hn ν,
        Finset.prod_congr rfl fun h hh => u.weight h hh ν (low h hh)]
    by_cases h2 : ∀ h ∈ H, ν (a h) = ν (p h) ∧ ν (b h) = ν (a h)
    · have hp : G'.Pins σ ν ↔ G.Pins σ ν := by
        constructor
        · rintro ⟨h1, h3⟩
          refine ⟨fun k hk => ?_, fun b hb => ?_⟩
          · have near : ∀ h ∈ H, ν (p h) = ν (q h) := fun h hh => by
              rw [← (h2 h hh).1, ← (h2 h hh).2, pinned h1 (u.two h hh)]
            rcases u.link_back k hk with e | ⟨h, hh, rfl | rfl⟩
            · exact pinned h1 e
            · exact near h hh
            · exact (near h hh).symm
          · rw [← u.slot b hb]
            exact h3 b (u.slots ▸ hb)
        · rintro ⟨h1, h3⟩
          refine ⟨fun k hk => ?_, fun b hb => ?_⟩
          · have near : ∀ h ∈ H, ν (b h) = ν (q h) := fun h hh => by
              rw [(h2 h hh).2, (h2 h hh).1, pinned h1 (u.both h hh)]
            rcases u.link k hk with e | ⟨h, hh, rfl | rfl | rfl | rfl⟩
            · exact pinned h1 e
            · exact (h2 h hh).1
            · exact (h2 h hh).1.symm
            · exact near h hh
            · exact (near h hh).symm
          · rw [u.slots] at hb
            rw [u.slot b hb]
            exact h3 b hb
      have e1 : ∏ h ∈ H, t h ν = 1 := Finset.prod_eq_one fun h hh => ite_eq_left (h2 h hh)
      have e2 : (∏ h ∈ H, if ν (a h) = ν (b h) then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun h hh => ite_eq_left (h2 h hh).2.symm
      rw [hw, e1, e2, mul_one, mul_one]
      simp only [f, hp]
    · obtain ⟨h, h3⟩ := not_forall.1 h2
      obtain ⟨hh, h3⟩ := Classical.not_imp.1 h3
      rw [Finset.prod_eq_zero hh (show t h ν = 0 from ite_eq_right h3), mul_zero]
      by_cases hp : G'.Pins σ ν
      · rw [ite_eq_left hp, hw, Finset.prod_eq_zero hh, mul_zero]
        exact ite_eq_right fun e => h3 ⟨pinned hp.1 (u.one h hh), e.symm⟩
      · exact ite_eq_right hp
  have small : ∀ ν ∈ digitsOver (fun p : G.S => G.dim p),
      (if G.Pins σ (ext G.S ν) then ∏ n ∈ G.N, G.w n (ext G.S ν) else 0) =
      f (ext G.S ν) * ∏ h ∈ H, ∑ x ∈ range (G'.dim (a h)), ∑ y ∈ range (G'.dim (b h)),
        t h (put (ext G.S ν) (a h) x (b h) y) := by
    intro ν hν
    refine (mul_one (f (ext G.S ν))).symm.trans
      (congrArg (f (ext G.S ν) * ·) (Finset.prod_eq_one ?_).symm)
    intro h hh
    have hs := u.ends h hh
    have ne := u.more.apart h hh h hh
    have na : p h ≠ a h := fun e => u.more.a_new h hh (e ▸ hs)
    have nb : p h ≠ b h := fun e => u.more.b_new h hh (e ▸ hs)
    have low : ext G.S ν (p h) < G.dim (p h) := by
      rw [ext_mem ν hs]
      exact mem_digitsOver.1 hν ⟨_, hs⟩
    simp only [t, put_fst ne, put_snd, put_of na nb]
    rw [(u.dims h hh).1, (u.dims h hh).2,
      Finset.sum_eq_single (ext G.S ν (p h)) _ fun h => absurd (Finset.mem_range.2 low) h,
      Finset.sum_eq_single (ext G.S ν (p h)) _ fun h => absurd (Finset.mem_range.2 low) h]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · exact fun y _ hy => ite_eq_right fun e => hy e.2
    · exact fun x _ hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun e => hx e.1
  unfold ev
  rw [Finset.sum_congr rfl big, Finset.sum_congr rfl small, key]
  have : (fun p : G.S => G'.dim p) = fun p : G.S => G.dim p := funext fun p => u.dim p p.2
  rw [this]

end RSet

namespace GFam

variable {A C : GFam}

/-- Two ports joined by a link, in either order. -/
def Joined (A : GFam) (x y : Lab) : Prop := A.K (x, y) ∨ A.K (y, x)

theorem Joined.symm {x y : Lab} (h : A.Joined x y) : A.Joined y x := Or.symm h

/-- The images of the two ends of `k`, from other forms of its labels. -/
theorem joined_of {f : Lab → Lab} {k : Lab × Lab} {x y : Lab} (h1 : k.1 = x) (h2 : k.2 = y)
    (h : C.Joined (f x) (f y)) : C.Joined (f k.1) (f k.2) := by
  rw [h1, h2]
  exact h

/-- A label outside the families `i` and `j`. -/
def Off (i j : ℕ) (x : Lab) : Prop := x.1 ≠ i ∧ x.1 ≠ j

/-- `C` is `A` without the node family `i`, phaseless spiders with the ports `pa` and `pb` alone:
`p` and `q` give the ports these two are linked to. The other ports and nodes are renamed by `f`
and `fN`, with inverses `g` and `gN`. -/
structure Bypass (A C : GFam) (i pa pb : ℕ) (f g fN gN p q : Lab → Lab) : Prop where
  apart : pa ≠ pb
  into : ∀ x, A.S x → ((x.1 = pa ∨ x.1 = pb) ∧ A.N (i, x.2)) ∨ Off pa pb x ∧ (A.own x).1 ≠ i ∧
    C.S (f x) ∧ g (f x) = x ∧ C.dim (f x) = A.dim x ∧ C.own (f x) = fN (A.own x) ∧
    C.out (f x) = A.out x
  back : ∀ x, C.S x → A.S (g x) ∧ Off pa pb (g x) ∧ f (g x) = x
  kept : ∀ n, A.N n → n.1 ≠ i → C.N (fN n) ∧ gN (fN n) = n ∧ C.kind (fN n) = (A.kind n).map f ∧
    ∀ x ∈ (A.kind n).legs, Off pa pb x
  gone : ∀ n, A.N n → n.1 = i → (A.S (pa, n.2) ∧ A.S (pb, n.2) ∧ A.own (pa, n.2) = n ∧
    A.own (pb, n.2) = n) ∧ (A.kind n = .Z (A.dim (pa, n.2)) (fun _ => 1) ∧
    A.dim (pb, n.2) = A.dim (pa, n.2) ∧ A.dim (p n) = A.dim (pa, n.2)) ∧
    (A.S (p n) ∧ Off pa pb (p n)) ∧ (A.S (q n) ∧ Off pa pb (q n)) ∧
    A.Joined (pa, n.2) (p n) ∧ A.Joined (pb, n.2) (q n) ∧ C.Joined (f (p n)) (f (q n))
  node_back : ∀ n, C.N n → A.N (gN n) ∧ (gN n).1 ≠ i ∧ fN (gN n) = n
  link : ∀ k, A.K k → (Off pa pb k.1 ∧ Off pa pb k.2 ∧ C.Joined (f k.1) (f k.2)) ∨
    ∃ n, (A.N n ∧ n.1 = i) ∧ (k = ((pa, n.2), p n) ∨ k = (p n, (pa, n.2)) ∨
      k = ((pb, n.2), q n) ∨ k = (q n, (pb, n.2)))
  link_back : ∀ k, C.K k → A.Joined (g k.1) (g k.2) ∨ ∃ n, (A.N n ∧ n.1 = i) ∧
    ((g k.1 = p n ∧ g k.2 = q n) ∨ (g k.1 = q n ∧ g k.2 = p n))
  slots : ∀ b, C.B b ↔ A.B b
  slot : ∀ b, A.B b → C.slot b = f (A.slot b) ∧ Off pa pb (A.slot b)

/-- `A` without the node family `i`, with the links of `C`. -/
def rest {i pa pb : ℕ} {f g fN gN p q : Lab → Lab} (u : Bypass A C i pa pb f g fN gN p q) :
    GFam where
  S x := A.S x ∧ Off pa pb x
  K k := ∃ c, C.K c ∧ k = (g c.1, g c.2)
  B := A.B
  N n := A.N n ∧ n.1 ≠ i
  dim := A.dim
  own := A.own
  out := A.out
  slot := A.slot
  kind := A.kind
  finS := A.finS.subset fun _ h => h.1
  finB := A.finB
  finN := A.finN.subset fun _ h => h.1
  link := by
    rintro _ ⟨c, hc, rfl⟩
    have h1 := u.back _ (C.link c hc).1
    have h2 := u.back _ (C.link c hc).2
    exact ⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩
  held b hb := ⟨A.held b hb, (u.slot b hb).2⟩
  home x hx := by
    rcases u.into x hx.1 with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (not_or.2 hx.2)
    · exact ⟨A.home x hx.1, h⟩
  legs n hn x hx := ⟨A.legs n hn.1 x hx, (u.kept n hn.1 hn.2).2.2.2 x hx⟩

variable {i pa pb : ℕ} {f g fN gN p q : Lab → Lab}

theorem rest_joined (u : Bypass A C i pa pb f g fN gN p q) {x y : Lab} (hx : A.S x)
    (hy : A.S y) (ox : Off pa pb x) (oy : Off pa pb y) (h : C.Joined (f x) (f y)) :
    (rest u).Joined x y := by
  have e : ∀ z, A.S z → Off pa pb z → g (f z) = z := by
    intro z hz oz
    rcases u.into z hz with ⟨h, _⟩ | ⟨_, _, _, h, _⟩
    · exact absurd h (not_or.2 oz)
    · exact h
  rcases h with h | h
  · exact Or.inl ⟨_, h, by rw [e x hx ox, e y hy oy]⟩
  · exact Or.inr ⟨_, h, by rw [e x hx ox, e y hy oy]⟩

theorem rest_map (u : Bypass A C i pa pb f g fN gN p q) : Map (rest u) C f g fN gN id := by
  have off : ∀ x, (rest u).S x → (A.own x).1 ≠ i ∧ C.S (f x) ∧ g (f x) = x ∧
      C.dim (f x) = A.dim x ∧ C.own (f x) = fN (A.own x) ∧ C.out (f x) = A.out x := by
    intro x hx
    rcases u.into x hx.1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (not_or.2 hx.2)
    · exact h
  constructor
  · exact fun x hx => (off x hx).2
  · exact fun x hx => ⟨⟨(u.back x hx).1, (u.back x hx).2.1⟩, (u.back x hx).2.2⟩
  · rintro _ ⟨c, hc, rfl⟩
    refine Or.inl ?_
    change C.K (f (g c.1), f (g c.2))
    rw [(u.back _ (C.link c hc).1).2.2, (u.back _ (C.link c hc).2).2.2]
    exact hc
  · exact fun k hk => Or.inl ⟨k, hk, rfl⟩
  · exact fun b hb => ⟨(u.slots b).1 hb, (u.slot b ((u.slots b).1 hb)).1⟩
  · exact fun b hb => ⟨b, (u.slots b).2 hb, rfl⟩
  · exact fun n hn => ⟨(u.kept n hn.1 hn.2).1, (u.kept n hn.1 hn.2).2.1, (u.kept n hn.1 hn.2).2.2.1⟩
  · exact fun n hn => ⟨⟨(u.node_back n hn).1, (u.node_back n hn).2.1⟩, (u.node_back n hn).2.2⟩

theorem eq_pair {x : Lab} {j : ℕ} (h : x.1 = j) : x = (j, x.2) := by
  rw [← h]

theorem Bypass.port (u : Bypass A C i pa pb f g fN gN p q) {n : Lab} (hn : A.N n) (e : n.1 = i)
    (x : Lab) : (A.S x ∧ A.own x = n) ↔ x = (pa, n.2) ∨ x = (pb, n.2) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := u.gone n hn e
  constructor
  · rintro ⟨hx, ho⟩
    rcases u.into x hx with ⟨h, hN⟩ | ⟨_, h, _⟩
    · obtain ⟨⟨_, _, k3, k4⟩, _⟩ := u.gone _ hN rfl
      rcases h with h | h
      · rw [eq_pair h] at ho
        exact Or.inl (by rw [eq_pair h, ← ho, k3])
      · rw [eq_pair h] at ho
        exact Or.inr (by rw [eq_pair h, ← ho, k4])
    · exact absurd (ho ▸ e) h
  · rintro (rfl | rfl)
    · exact ⟨h1, h3⟩
    · exact ⟨h2, h4⟩

theorem ev_bypass (u : Bypass A C i pa pb f g fN gN p q) (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  classical
  refine Eq.trans ?_ (ev_map (rest_map u) σ)
  have fH : {n | A.N n ∧ n.1 = i}.Finite := A.finN.subset fun _ h => h.1
  have mH : ∀ n, n ∈ fH.toFinset ↔ A.N n ∧ n.1 = i := fun n => fH.mem_toFinset
  have inj : ∀ j, ∀ n ∈ fH.toFinset, ∀ m ∈ fH.toFinset, ((j, n.2) : Lab) = (j, m.2) → n = m := by
    intro j n hn m hm e
    rw [eq_pair ((mH n).1 hn).2, eq_pair ((mH m).1 hm).2, (Prod.mk.inj e).2]
  have join : ∀ {D : GFam} {x y : Lab}, D.Joined x y → (x, y) ∈ D.r.K ∨ (y, x) ∈ D.r.K :=
    fun h => h.imp mem_K.2 mem_K.2
  refine (RSet.ev_bypass (a := fun n => (pa, n.2)) (b := fun n => (pb, n.2)) (c := id) (p := p)
    (q := q) (rest u).ok (H := fH.toFinset) ?_ σ).symm
  constructor
  · constructor
    · intro x
      rw [mem_S, mem_S]
      constructor
      · intro hx
        rcases u.into x hx with ⟨h, hN⟩ | ⟨h, _⟩
        · refine Or.inr ⟨(i, x.2), (mH _).2 ⟨hN, rfl⟩, h.imp eq_pair eq_pair⟩
        · exact Or.inl ⟨hx, h⟩
      · rintro (h | ⟨n, hn, h⟩)
        · exact h.1
        · obtain ⟨h1, h2⟩ := (mH n).1 hn
          exact ((u.port h1 h2 x).2 h).1
    · exact fun n _ h => (mem_S.1 h).2.1 rfl
    · exact fun n _ h => (mem_S.1 h).2.2 rfl
    · exact fun n _ m _ e => u.apart (Prod.mk.inj e).1
    · exact inj pa
    · exact inj pb
  · exact fun _ _ => rfl
  · intro n hn
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    obtain ⟨_, ⟨_, h3, h4⟩, _⟩ := u.gone n h1 h2
    exact ⟨h4.symm, h3.trans h4.symm⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    exact mem_S.2 (u.gone n h1 h2).2.2.1
  · intro k hk
    have hk := mem_K.1 hk
    rcases u.link k hk with ⟨h1, h2, h3⟩ | ⟨n, hn, h⟩
    · exact Or.inl (join (rest_joined u (A.link k hk).1 (A.link k hk).2 h1 h2 h3))
    · exact Or.inr ⟨n, (mH n).2 hn, h⟩
  · intro k hk
    obtain ⟨c, hc, rfl⟩ := mem_K.1 hk
    rcases u.link_back c hc with h | ⟨n, hn, h⟩
    · exact Or.inl (join h)
    · refine Or.inr ⟨n, (mH n).2 hn, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by rw [h1, h2])
      · exact Or.inr (by rw [h1, h2])
  · intro n hn
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    exact join (u.gone n h1 h2).2.2.2.2.1
  · intro n hn
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    exact join (u.gone n h1 h2).2.2.2.2.2.1
  · intro n hn
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    obtain ⟨_, _, ⟨p1, p2⟩, ⟨q1, q2⟩, _, _, h⟩ := u.gone n h1 h2
    exact join (rest_joined u p1 q1 p2 q2 h)
  · rfl
  · exact fun _ _ => rfl
  · intro n
    rw [mem_N, mem_N]
    constructor
    · intro hn
      by_cases h : n.1 = i
      · exact Or.inr ⟨n, (mH n).2 ⟨hn, h⟩, rfl⟩
      · exact Or.inl ⟨hn, h⟩
    · rintro (h | ⟨m, hm, rfl⟩)
      · exact h.1
      · exact ((mH _).1 hm).1
  · exact fun n hn h => (mem_N.1 h).2 ((mH n).1 hn).2
  · exact fun _ _ _ _ e => e
  · intro n hn ν
    obtain ⟨h1, h2⟩ : A.N n ∧ n.1 ≠ i := mem_N.1 hn
    have side : ∀ o, A.side n o = (rest u).side n o := by
      intro o
      ext x
      constructor
      · rintro ⟨k1, k2, k3⟩
        rcases u.into x k1 with ⟨h, hN⟩ | ⟨h, _⟩
        · have := (u.port hN rfl x).2 (h.imp eq_pair eq_pair)
          exact absurd (congrArg Prod.fst (k2.symm.trans this.2)) h2
        · exact ⟨⟨k1, h⟩, k2, k3⟩
      · rintro ⟨k1, k2⟩
        exact ⟨k1.1, k2⟩
    change (A.kind n).val (A.side n true) (A.side n false) ν =
      (A.kind n).val ((rest u).side n true) ((rest u).side n false) ν
    rw [side, side]
  · intro n hn ν low
    obtain ⟨h1, h2⟩ := (mH n).1 hn
    have mem : ∀ x, (x ∈ A.side n true ∨ x ∈ A.side n false) ↔ x = (pa, n.2) ∨ x = (pb, n.2) := by
      intro x
      rw [← u.port h1 h2 x]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.1⟩
        · exact ⟨h.1, h.2.1⟩
      · rintro ⟨k1, k2⟩
        cases e : A.out x
        · exact Or.inr ⟨k1, k2, e⟩
        · exact Or.inl ⟨k1, k2, e⟩
    have low : ν (pa, n.2) < A.dim (pa, n.2) := low
    change (A.kind n).val (A.side n true) (A.side n false) ν = _
    rw [(u.gone n h1 h2).2.1.1]
    simp only [NK.val, mem]
    rw [Finset.sum_eq_single (ν (pa, n.2)) _ fun h => absurd (Finset.mem_range.2 low) h]
    · refine if_congr ⟨fun e => (e _ (Or.inr rfl)).symm, ?_⟩ rfl rfl
      rintro e p (rfl | rfl)
      · rfl
      · exact e.symm
    · exact fun k _ hk => ite_eq_right fun e => hk (e _ (Or.inl rfl)).symm

end GFam

end ArchytasZX
