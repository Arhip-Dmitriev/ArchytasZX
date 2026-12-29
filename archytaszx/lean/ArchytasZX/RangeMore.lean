/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RangeFam

/-!
# Spiders split in two and identity spiders on slots

`sum_more` sums over the digits of ports added in pairs. `GFam.ev_unfuse` splits Z spiders, a
phaseless one taking some of the legs (removal); `GFam.ev_wired` puts an identity spider on slots
(wires).
-/

namespace ArchytasZX

open Finset

/-- `ν` with the digits `x` at `p` and `y` at `q`. -/
def put (ν : Lab → ℕ) (p : Lab) (x : ℕ) (q : Lab) (y : ℕ) : Lab → ℕ :=
  Function.update (Function.update ν p x) q y

theorem put_fst {ν : Lab → ℕ} {p q : Lab} {x y : ℕ} (h : p ≠ q) : put ν p x q y p = x := by
  rw [put, Function.update_of_ne h, Function.update_self]

theorem put_snd {ν : Lab → ℕ} {p q : Lab} {x y : ℕ} : put ν p x q y q = y :=
  Function.update_self ..

theorem put_of {ν : Lab → ℕ} {p q r : Lab} {x y : ℕ} (h : r ≠ p) (h' : r ≠ q) :
    put ν p x q y r = ν r := by
  rw [put, Function.update_of_ne h', Function.update_of_ne h]

/-- Port pairs `a h`, `b h` for `h ∈ H` beside the ports `S`. -/
structure More (S S' H : Finset Lab) (a b : Lab → Lab) : Prop where
  port : ∀ p, p ∈ S' ↔ p ∈ S ∨ ∃ h ∈ H, p = a h ∨ p = b h
  a_new : ∀ h ∈ H, a h ∉ S
  b_new : ∀ h ∈ H, b h ∉ S
  apart : ∀ h ∈ H, ∀ k ∈ H, a h ≠ b k
  a_inj : ∀ h ∈ H, ∀ k ∈ H, a h = a k → h = k
  b_inj : ∀ h ∈ H, ∀ k ∈ H, b h = b k → h = k

theorem sum_more {S S' H : Finset Lab} {a b : Lab → Lab} (m : More S S' H a b) (dim : Lab → ℕ)
    (f : (Lab → ℕ) → ℂ) (t : Lab → (Lab → ℕ) → ℂ)
    (hf : ∀ ν ν' : Lab → ℕ, (∀ p ∈ S, ν p = ν' p) → f ν = f ν')
    (ht : ∀ h ∈ H, ∀ ν ν' : Lab → ℕ, (∀ p ∈ S, ν p = ν' p) → ν (a h) = ν' (a h) →
      ν (b h) = ν' (b h) → t h ν = t h ν') :
    ∑ ν ∈ digitsOver (fun p : S' => dim p), f (ext S' ν) * ∏ h ∈ H, t h (ext S' ν) =
      ∑ ν ∈ digitsOver (fun p : S => dim p), f (ext S ν) * ∏ h ∈ H,
        ∑ x ∈ range (dim (a h)), ∑ y ∈ range (dim (b h)), t h (put (ext S ν) (a h) x (b h) y) := by
  classical
  have e : ∀ ν : S → ℕ, f (ext S ν) * ∏ h ∈ H, ∑ x ∈ range (dim (a h)),
      ∑ y ∈ range (dim (b h)), t h (put (ext S ν) (a h) x (b h) y) =
      ∑ μ ∈ Fintype.piFinset (fun h : H => range (dim (a h)) ×ˢ range (dim (b h))),
        f (ext S ν) * ∏ h : H, t h (put (ext S ν) (a h) (μ h).1 (b h) (μ h).2) := by
    intro ν
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun h : H => range (dim (a h)) ×ˢ range (dim (b h)))
      (fun h z => t h (put (ext S ν) (a h) z.1 (b h) z.2)), ← Finset.prod_coe_sort H]
    simp only [Finset.sum_product]
  simp only [e]
  rw [← Finset.sum_product']
  symm
  let mk : (S → ℕ) → (H → ℕ × ℕ) → Lab → ℕ := fun ν μ p =>
    if p ∈ S then ext S ν p
    else if e : ∃ h ∈ H, a h = p then (μ ⟨e.choose, e.choose_spec.1⟩).1
    else if e : ∃ h ∈ H, b h = p then (μ ⟨e.choose, e.choose_spec.1⟩).2
    else 0
  have mS : ∀ ν μ, ∀ p ∈ S, mk ν μ p = ext S ν p := fun ν μ p hp => ite_eq_left hp
  have mA : ∀ ν μ, ∀ h : H, mk ν μ (a h) = (μ h).1 := by
    intro ν μ h
    have e : ∃ k ∈ H, a k = a h := ⟨h, h.2, rfl⟩
    have : (⟨e.choose, e.choose_spec.1⟩ : H) = h :=
      Subtype.ext (m.a_inj _ e.choose_spec.1 _ h.2 e.choose_spec.2)
    simp only [mk, m.a_new h h.2, ite_false, dite_eq_left e, this]
  have mB : ∀ ν μ, ∀ h : H, mk ν μ (b h) = (μ h).2 := by
    intro ν μ h
    have e0 : ¬∃ k ∈ H, a k = b h := fun ⟨k, hk, e⟩ => m.apart k hk h h.2 e
    have e : ∃ k ∈ H, b k = b h := ⟨h, h.2, rfl⟩
    have : (⟨e.choose, e.choose_spec.1⟩ : H) = h :=
      Subtype.ext (m.b_inj _ e.choose_spec.1 _ h.2 e.choose_spec.2)
    simp only [mk, m.b_new h h.2, ite_false, dite_eq_right e0, dite_eq_left e, this]
  have iS : ∀ p ∈ S, p ∈ S' := fun p hp => (m.port p).2 (Or.inl hp)
  have iA : ∀ h : H, a h ∈ S' := fun h => (m.port _).2 (Or.inr ⟨h, h.2, Or.inl rfl⟩)
  have iB : ∀ h : H, b h ∈ S' := fun h => (m.port _).2 (Or.inr ⟨h, h.2, Or.inr rfl⟩)
  refine Finset.sum_bij' (fun q _ p => mk q.1 q.2 p)
    (fun ν _ => (fun p => ext S' ν p, fun h => (ext S' ν (a h), ext S' ν (b h)))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ν, μ⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
    have h1 := mem_digitsOver.1 h1
    have h2 := Fintype.mem_piFinset.1 h2
    refine mem_digitsOver.2 ?_
    rintro ⟨p, hp⟩
    rcases (m.port p).1 hp with hp' | ⟨h, hh, rfl | rfl⟩
    · change mk ν μ p < _
      rw [mS ν μ p hp', ext_mem ν hp']
      exact h1 ⟨p, hp'⟩
    · change mk ν μ (a h) < _
      rw [mA ν μ ⟨h, hh⟩]
      exact Finset.mem_range.1 (Finset.mem_product.1 (h2 ⟨h, hh⟩)).1
    · change mk ν μ (b h) < _
      rw [mB ν μ ⟨h, hh⟩]
      exact Finset.mem_range.1 (Finset.mem_product.1 (h2 ⟨h, hh⟩)).2
  · intro ν h
    have h := mem_digitsOver.1 h
    have at' : ∀ p, p ∈ S' → ext S' ν p < dim p := fun p hp => by
      rw [ext_mem ν hp]
      exact h ⟨p, hp⟩
    refine Finset.mem_product.2 ⟨mem_digitsOver.2 fun p => at' _ (iS p p.2), ?_⟩
    exact Fintype.mem_piFinset.2 fun h => Finset.mem_product.2
      ⟨Finset.mem_range.2 (at' _ (iA h)), Finset.mem_range.2 (at' _ (iB h))⟩
  · rintro ⟨ν, μ⟩ _
    refine Prod.ext (funext fun p => ?_) (funext fun h => Prod.ext ?_ ?_)
    · change ext S' (fun p => mk ν μ p) p = ν p
      rw [ext_mem _ (iS p p.2)]
      exact (mS ν μ p p.2).trans (ext_mem ν p.2)
    · change ext S' (fun p => mk ν μ p) (a h) = (μ h).1
      rw [ext_mem _ (iA h)]
      exact mA ν μ h
    · change ext S' (fun p => mk ν μ p) (b h) = (μ h).2
      rw [ext_mem _ (iB h)]
      exact mB ν μ h
  · intro ν _
    funext ⟨p, hp⟩
    change mk _ _ p = ν ⟨p, hp⟩
    rw [← ext_mem ν hp]
    rcases (m.port p).1 hp with hp' | ⟨h, hh, rfl | rfl⟩
    · rw [mS _ _ p hp', ext_mem _ hp']
    · exact mA _ _ ⟨h, hh⟩
    · exact mB _ _ ⟨h, hh⟩
  · rintro ⟨ν, μ⟩ _
    have r : ∀ p (hp : p ∈ S'), ext S' (fun p => mk ν μ p) p = mk ν μ p := fun p hp => ext_mem _ hp
    refine congrArg₂ (· * ·) (hf _ _ fun p hp => ?_) ?_
    · rw [r p (iS p hp), mS ν μ p hp]
    · rw [← Finset.prod_coe_sort H]
      refine Finset.prod_congr rfl fun h _ => ht h h.2 _ _ (fun p hp => ?_) ?_ ?_
      · rw [r p (iS p hp), mS ν μ p hp, put_of]
        · rintro rfl
          exact m.a_new h h.2 hp
        · rintro rfl
          exact m.b_new h h.2 hp
      · rw [r _ (iA h), mA ν μ h, put_fst (m.apart h h.2 h h.2)]
      · rw [r _ (iB h), mB ν μ h, put_snd]

namespace RSet

variable {G G' : RSet}

/-- `G'` is `G` with each node `h ∈ H` split in `h` and `c h`, joined at the ports `a h`, `b h`. -/
structure Unfuse (G G' : RSet) (H : Finset Lab) (a b c : Lab → Lab) : Prop where
  more : More G.S G'.S H a b
  dim : ∀ p ∈ G.S, G'.dim p = G.dim p
  dims : ∀ h ∈ H, G'.dim (b h) = G'.dim (a h)
  link : ∀ k, k ∈ G'.K ↔ k ∈ G.K ∨ ∃ h ∈ H, k = (a h, b h)
  slots : G'.B = G.B
  slot : ∀ b ∈ G.B, G'.slot b = G.slot b
  sub : ∀ h ∈ H, h ∈ G.N
  node : ∀ n, n ∈ G'.N ↔ n ∈ G.N ∨ ∃ h ∈ H, n = c h
  c_new : ∀ h ∈ H, c h ∉ G.N
  c_inj : ∀ h ∈ H, ∀ k ∈ H, c h = c k → h = k
  same : ∀ n ∈ G.N, n ∉ H → ∀ ν, G'.w n ν = G.w n ν
  read : ∀ h ∈ H, ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → ν (a h) = ν' (a h) →
    ν (b h) = ν' (b h) → G'.w h ν = G'.w h ν' ∧ G'.w (c h) ν = G'.w (c h) ν'
  weight : ∀ h ∈ H, ∀ ν, G.w h ν = ∑ x ∈ range (G'.dim (a h)),
    G'.w h (put ν (a h) x (b h) x) * G'.w (c h) (put ν (a h) x (b h) x)

theorem ev_unfuse (hG : G.Ok) {H : Finset Lab} {a b c : Lab → Lab} (u : Unfuse G G' H a b c)
    (σ : Lab → ℕ) : G.ev σ = G'.ev σ := by
  classical
  let f : (Lab → ℕ) → ℂ := fun ν => if G.Pins σ ν then ∏ n ∈ G.N \ H, G.w n ν else 0
  let t : Lab → (Lab → ℕ) → ℂ := fun h ν =>
    if ν (a h) = ν (b h) then G'.w h ν * G'.w (c h) ν else 0
  have hf : ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → f ν = f ν' := by
    intro ν ν' e
    have hp : G.Pins σ ν ↔ G.Pins σ ν' := by
      refine and_congr (forall₂_congr fun k hk => ?_) (forall₂_congr fun b hb => ?_)
      · rw [e _ (hG.link k hk).1, e _ (hG.link k hk).2]
      · rw [e _ (hG.slot b hb)]
    simp only [f, hp]
    rw [Finset.prod_congr rfl fun n hn => hG.node n (Finset.mem_sdiff.1 hn).1 ν ν' e]
  have ht : ∀ h ∈ H, ∀ ν ν' : Lab → ℕ, (∀ p ∈ G.S, ν p = ν' p) → ν (a h) = ν' (a h) →
      ν (b h) = ν' (b h) → t h ν = t h ν' := by
    intro h hh ν ν' e ea eb
    obtain ⟨r1, r2⟩ := u.read h hh ν ν' e ea eb
    simp only [t, ea, eb, r1, r2]
  have key := sum_more u.more G'.dim f t hf ht
  have big : ∀ ν : Lab → ℕ, (if G'.Pins σ ν then ∏ n ∈ G'.N, G'.w n ν else 0) =
      f ν * ∏ h ∈ H, t h ν := by
    intro ν
    have hp : G'.Pins σ ν ↔ G.Pins σ ν ∧ ∀ h ∈ H, ν (a h) = ν (b h) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun k hk => h1 k ((u.link k).2 (Or.inl hk)), fun b hb => ?_⟩, fun h hh =>
          h1 _ ((u.link _).2 (Or.inr ⟨h, hh, rfl⟩))⟩
        rw [← u.slot b hb]
        exact h2 b (u.slots ▸ hb)
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun k hk => ?_, fun b hb => ?_⟩
        · rcases (u.link k).1 hk with hk | ⟨h, hh, rfl⟩
          · exact h1 k hk
          · exact h3 h hh
        · rw [u.slots] at hb
          rw [u.slot b hb]
          exact h2 b hb
    have hN : G'.N = (G.N \ H) ∪ (H ∪ H.image c) := by
      ext n
      simp only [u.node, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro (h | ⟨h, hh, rfl⟩)
        · by_cases hn : n ∈ H
          · exact Or.inr (Or.inl hn)
          · exact Or.inl ⟨h, hn⟩
        · exact Or.inr (Or.inr ⟨h, hh, rfl⟩)
      · rintro (h | h | ⟨h, hh, rfl⟩)
        · exact Or.inl h.1
        · exact Or.inl (u.sub _ h)
        · exact Or.inr ⟨h, hh, rfl⟩
    have d2 : Disjoint H (H.image c) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hn'
      exact u.c_new h hh (u.sub _ hn)
    have d1 : Disjoint (G.N \ H) (H ∪ H.image c) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rcases Finset.mem_union.1 hn' with h | h
      · exact (Finset.mem_sdiff.1 hn).2 h
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
        exact u.c_new l hl (Finset.mem_sdiff.1 hn).1
    have hw : ∏ n ∈ G'.N, G'.w n ν =
        (∏ n ∈ G.N \ H, G.w n ν) * ∏ h ∈ H, G'.w h ν * G'.w (c h) ν := by
      rw [hN, Finset.prod_union d1, Finset.prod_union d2,
        Finset.prod_image fun h hh k hk e => u.c_inj h hh k hk e, Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun n hn => ?_)
      exact u.same n (Finset.mem_sdiff.1 hn).1 (Finset.mem_sdiff.1 hn).2 ν
    by_cases h1 : G.Pins σ ν
    · by_cases h2 : ∀ h ∈ H, ν (a h) = ν (b h)
      · rw [ite_eq_left (hp.2 ⟨h1, h2⟩), hw]
        simp only [f, ite_eq_left h1]
        exact congrArg _ (Finset.prod_congr rfl fun h hh => (ite_eq_left (h2 h hh)).symm)
      · rw [ite_eq_right fun h => h2 (hp.1 h).2]
        obtain ⟨h, h2⟩ := not_forall.1 h2
        obtain ⟨hh, h2⟩ := Classical.not_imp.1 h2
        rw [Finset.prod_eq_zero hh (show t h ν = 0 from ite_eq_right h2), mul_zero]
    · rw [ite_eq_right fun h => h1 (hp.1 h).1]
      simp only [f, ite_eq_right h1, zero_mul]
  have small : ∀ ν : Lab → ℕ, (if G.Pins σ ν then ∏ n ∈ G.N, G.w n ν else 0) =
      f ν * ∏ h ∈ H, ∑ x ∈ range (G'.dim (a h)), ∑ y ∈ range (G'.dim (b h)),
        t h (put ν (a h) x (b h) y) := by
    intro ν
    have e : ∀ h ∈ H, ∑ x ∈ range (G'.dim (a h)), ∑ y ∈ range (G'.dim (b h)),
        t h (put ν (a h) x (b h) y) = G.w h ν := by
      intro h hh
      rw [u.weight h hh, u.dims h hh]
      refine Finset.sum_congr rfl fun x hx => ?_
      have ne := u.more.apart h hh h hh
      rw [Finset.sum_eq_single x]
      · simp only [t, put_fst ne, put_snd, ite_true]
      · intro y _ hy
        simp only [t, put_fst ne, put_snd]
        exact ite_eq_right fun e => hy e.symm
      · exact fun h => absurd hx h
    rw [Finset.prod_congr rfl e]
    by_cases h1 : G.Pins σ ν
    · simp only [f, ite_eq_left h1]
      rw [Finset.prod_sdiff fun h hh => u.sub h hh]
    · simp only [f, ite_eq_right h1, zero_mul]
  unfold ev
  simp only [big, small]
  rw [key]
  have : (fun p : G.S => G'.dim p) = fun p : G.S => G.dim p := funext fun p => u.dim p p.2
  rw [this]

/-- `G'` is `G` with an identity node `c h`, its ports `a h` and `b h`, on each slot `h ∈ H`. -/
structure Wired (G G' : RSet) (H : Finset Lab) (a b c : Lab → Lab) : Prop where
  more : More G.S G'.S H a b
  dim : ∀ p ∈ G.S, G'.dim p = G.dim p
  dims : ∀ h ∈ H, G'.dim (a h) = G.dim (G.slot h) ∧ G'.dim (b h) = G.dim (G.slot h)
  sub : ∀ h ∈ H, h ∈ G.B
  link : ∀ k, k ∈ G'.K ↔ k ∈ G.K ∨ ∃ h ∈ H, k = (a h, G.slot h)
  slots : G'.B = G.B
  slot : ∀ b ∈ G.B, b ∉ H → G'.slot b = G.slot b
  far : ∀ h ∈ H, G'.slot h = b h
  node : ∀ n, n ∈ G'.N ↔ n ∈ G.N ∨ ∃ h ∈ H, n = c h
  c_new : ∀ h ∈ H, c h ∉ G.N
  c_inj : ∀ h ∈ H, ∀ k ∈ H, c h = c k → h = k
  same : ∀ n ∈ G.N, ∀ ν, G'.w n ν = G.w n ν
  weight : ∀ h ∈ H, ∀ ν : Lab → ℕ, ν (a h) < G'.dim (a h) →
    G'.w (c h) ν = if ν (a h) = ν (b h) then 1 else 0

theorem ev_wired (hG : G.Ok) {H : Finset Lab} {a b c : Lab → Lab} (u : Wired G G' H a b c)
    (σ : Lab → ℕ) : G.ev σ = G'.ev σ := by
  classical
  let f : (Lab → ℕ) → ℂ := fun ν => if G.Pins σ ν then ∏ n ∈ G.N, G.w n ν else 0
  let t : Lab → (Lab → ℕ) → ℂ := fun h ν =>
    if ν (a h) = ν (G.slot h) ∧ ν (b h) = ν (a h) then 1 else 0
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
    simp only [t, ea, eb, e _ (hG.slot h (u.sub h hh))]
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
    by_cases h2 : ∀ h ∈ H, ν (a h) = ν (G.slot h) ∧ ν (b h) = ν (a h)
    · have hp : G'.Pins σ ν ↔ G.Pins σ ν := by
        constructor
        · rintro ⟨h1, h3⟩
          refine ⟨fun k hk => h1 k ((u.link k).2 (Or.inl hk)), fun b hb => ?_⟩
          have := h3 b (u.slots ▸ hb)
          by_cases hh : b ∈ H
          · rw [u.far b hh] at this
            rw [← (h2 b hh).1, ← (h2 b hh).2, this]
          · rwa [u.slot b hb hh] at this
        · rintro ⟨h1, h3⟩
          refine ⟨fun k hk => ?_, fun b hb => ?_⟩
          · rcases (u.link k).1 hk with hk | ⟨h, hh, rfl⟩
            · exact h1 k hk
            · exact (h2 h hh).1
          · rw [u.slots] at hb
            by_cases hh : b ∈ H
            · rw [u.far b hh, (h2 b hh).2, (h2 b hh).1, h3 b hb]
            · rw [u.slot b hb hh, h3 b hb]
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
        refine ite_eq_right fun e => h3 ⟨hp.1 _ ((u.link _).2 (Or.inr ⟨h, hh, rfl⟩)), e.symm⟩
      · exact ite_eq_right hp
  have small : ∀ ν ∈ digitsOver (fun p : G.S => G.dim p),
      (if G.Pins σ (ext G.S ν) then ∏ n ∈ G.N, G.w n (ext G.S ν) else 0) =
      f (ext G.S ν) * ∏ h ∈ H, ∑ x ∈ range (G'.dim (a h)), ∑ y ∈ range (G'.dim (b h)),
        t h (put (ext G.S ν) (a h) x (b h) y) := by
    intro ν hν
    refine (mul_one (f (ext G.S ν))).symm.trans
      (congrArg (f (ext G.S ν) * ·) (Finset.prod_eq_one ?_).symm)
    intro h hh
    have hs := hG.slot h (u.sub h hh)
    have ne := u.more.apart h hh h hh
    have na : G.slot h ≠ a h := fun e => u.more.a_new h hh (e ▸ hs)
    have nb : G.slot h ≠ b h := fun e => u.more.b_new h hh (e ▸ hs)
    have low : ext G.S ν (G.slot h) < G.dim (G.slot h) := by
      rw [ext_mem ν hs]
      exact mem_digitsOver.1 hν ⟨_, hs⟩
    simp only [t, put_fst ne, put_snd, put_of na nb]
    rw [(u.dims h hh).1, (u.dims h hh).2,
      Finset.sum_eq_single (ext G.S ν (G.slot h)) _ fun h => absurd (Finset.mem_range.2 low) h,
      Finset.sum_eq_single (ext G.S ν (G.slot h)) _ fun h => absurd (Finset.mem_range.2 low) h]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · exact fun y _ hy => ite_eq_right fun e => hy e.2
    · exact fun x _ hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun e => hx e.1
  unfold ev
  rw [Finset.sum_congr rfl big, Finset.sum_congr rfl small, key]
  have : (fun p : G.S => G'.dim p) = fun p : G.S => G.dim p := funext fun p => u.dim p p.2
  rw [this]

end RSet

namespace GFam

variable {A A' : GFam}

/-- The kinds of a spider `h` of `A` and of its two halves in `A'`, `h` with the port `a` and `c`
with the port `b`: Z spiders, the half `c` phaseless, or W nodes, `b` the only input of `c`, or X
spiders, one of `a` and `b` an output and the other an input. -/
def Halves (A A' : GFam) (h c a b : Lab) (d : ℕ) : Prop :=
  (∃ f, A.kind h = .Z d f ∧ A'.kind h = .Z d f ∧ A'.kind c = .Z d (fun _ => 1)) ∨
    (0 < d ∧ A.kind h = .C (gW d) ∧ A'.kind h = .C (gW d) ∧ A'.kind c = .C (gW d) ∧
      A'.out a = true ∧ A'.out b = false ∧
      ∀ p, A'.S p → A'.own p = c → A'.out p = false → p = b) ∨
    ∃ f e, A.kind h = .X d (fun k => f k * e k) ∧ A'.kind h = .X d f ∧ A'.kind c = .X d e ∧
      A'.out b = !A'.out a

theorem Halves.legs {A A' : GFam} {h c a b : Lab} {d : ℕ} (k : Halves A A' h c a b d) :
    (A'.kind h).legs = [] ∧ (A'.kind c).legs = [] := by
  rcases k with ⟨_, _, e1, e2⟩ | ⟨_, _, e1, e2, _⟩ | ⟨_, _, _, e1, e2, _⟩ <;>
    exact ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩

/-- An X spider and a phaseless one, joined from an output to an input, as halves of the first. -/
theorem Halves.ofX {A : GFam} {h c a b : Lab} {d : ℕ} {f : ℕ → ℂ} (k1 : A.kind h = .X d f)
    (k2 : A.kind c = .X d fun _ => ex 0) (o : A.out b = !A.out a) : Halves A A h c a b d := by
  refine Or.inr (Or.inr ⟨f, fun _ => ex 0, ?_, k1, k2, o⟩)
  rw [k1]
  exact congrArg (NK.X d) (funext fun k => by rw [ex_zero, mul_one])

/-- Two X spiders summed over one value, an output of the first and an input of the second, with
`P` and `Q` the factors of their other legs. -/
theorem gX_fuse (d : ℕ) (f e P Q : ℕ → ℂ) :
    ∑ k ∈ range d, f k * e k * (P k * Q k) =
      ∑ x ∈ range d, (∑ k ∈ range d, f k * (fou d x k * P k)) *
        ∑ k ∈ range d, e k * ((starRingEnd ℂ) (fou d x k) * Q k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  have one : ∀ j ∈ range d, ∑ x ∈ range d, f k * (fou d x k * P k) *
      (e j * ((starRingEnd ℂ) (fou d x j) * Q j)) =
      (if k = j then 1 else 0) * (f k * e j * (P k * Q j)) := by
    intro j hj
    rw [← fou_unitary d hd k j (Finset.mem_range.1 hk) (Finset.mem_range.1 hj), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl one]
  simp [Finset.sum_ite_eq, Finset.mem_range.1 hk]

/-- The entry of a W node whose output `x` meets the input of another one. -/
theorem gW_fuse {d s t i c e : ℕ} (hd : 0 < d) (h1 : c = 0 → s = 0) (h2 : e = 0 → t = 0) :
    gW d (s + t) i (c + e) =
      ∑ x ∈ range d, gW d (x + s) i ((if x = 0 then 0 else 1) + c) * gW d t x e := by
  have m0 : 0 ∈ range d := Finset.mem_range.2 hd
  unfold gW
  by_cases hi : i = 0
  · rw [Finset.sum_eq_single 0 _ fun h => absurd m0 h]
    · by_cases hc : c = 0 <;> by_cases he : e = 0 <;> simp [hi, hc, he]
    · intro x _ hx
      simp [hi, hx]
  · by_cases hc : c = 0
    · have hs := h1 hc
      subst hc hs
      by_cases hid : i < d
      · rw [Finset.sum_eq_single i _ fun h => absurd (Finset.mem_range.2 hid) h]
        · simp [hi, hid]
        · intro x _ hx
          by_cases x0 : x = 0 <;> simp [hi, hx, x0]
      · rw [Finset.sum_eq_zero]
        · simp [hi, hid]
        · intro x _
          simp [hi, hid]
    · rw [Finset.sum_eq_single 0 _ fun h => absurd m0 h]
      · by_cases he : e = 0
        · simp [hi, he, h2 he]
        · have : ¬c + e = 1 := by omega
          simp [hi, he, this]
      · intro x _ hx
        have : ¬1 + c = 1 := by omega
        rw [ite_eq_right hi, ite_eq_right hx, ite_eq_right fun h => this h.2.2, zero_mul]

theorem sum_of_count {P : Set Lab} (fP : P.Finite) (ν : Lab → ℕ)
    (h : (∑ᶠ p ∈ P, if ν p = 0 then 0 else 1) = 0) : ∑ᶠ p ∈ P, ν p = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ fP] at h ⊢
  refine Finset.sum_eq_zero fun p hp => ?_
  have := (Finset.sum_eq_zero_iff.1 h) p hp
  by_contra e
  rw [ite_eq_right e] at this
  exact one_ne_zero this

/-- `A'` is `A` with each Z spider copy `h` of `H` split: `h` keeps its coefficients and some
ports, the phaseless copy `c h` takes the others, and a link joins the ports `a h` and `b h`. -/
structure Unfuse (A A' : GFam) (H : Lab → Prop) (a b c : Lab → Lab) : Prop where
  port : ∀ p, A'.S p ↔ A.S p ∨ ∃ h, H h ∧ (p = a h ∨ p = b h)
  a_new : ∀ h, H h → ¬A.S (a h)
  b_new : ∀ h, H h → ¬A.S (b h)
  apart : ∀ h, H h → ∀ k, H k → a h ≠ b k
  inj : ∀ h, H h → ∀ k, H k → (a h = a k → h = k) ∧ (b h = b k → h = k) ∧ (c h = c k → h = k)
  dim : ∀ p, A.S p → A'.dim p = A.dim p
  link : ∀ k, A'.K k ↔ A.K k ∨ ∃ h, H h ∧ k = (a h, b h)
  slots : ∀ b, A'.B b ↔ A.B b
  slot : ∀ b, A.B b → A'.slot b = A.slot b
  node : ∀ n, A'.N n ↔ A.N n ∨ ∃ h, H h ∧ n = c h
  c_new : ∀ h, H h → ¬A.N (c h)
  hub : ∀ h, H h → A.N h ∧ ∃ d, Halves A A' h (c h) (a h) (b h) d ∧ A'.dim (a h) = d ∧ A'.dim (b h) = d ∧
    A'.own (a h) = h ∧ A'.own (b h) = c h
  kind : ∀ n, A.N n → ¬H n → A'.kind n = A.kind n
  own : ∀ p, A.S p → A'.own p = A.own p ∨ H (A.own p) ∧ A'.own p = c (A.own p)
  out : ∀ p, A.S p → A'.out p = A.out p

theorem Unfuse.finH {H : Lab → Prop} {a b c : Lab → Lab} (u : Unfuse A A' H a b c) :
    {h | H h}.Finite :=
  A.finN.subset fun h hh => (u.hub h hh).1

theorem ev_unfuse {H : Lab → Prop} {a b c : Lab → Lab} (u : Unfuse A A' H a b c)
    (σ : Lab → ℕ) : A.ev σ = A'.ev σ := by
  classical
  have mH : ∀ h, h ∈ u.finH.toFinset ↔ H h := fun h => u.finH.mem_toFinset
  have cH : ∀ h k, H h → H k → c h ≠ k := fun h k hh hk e =>
    u.c_new h hh (e.symm ▸ (u.hub k hk).1)
  have cinj : ∀ h k, H h → H k → c h = c k → h = k := fun h k hh hk => (u.inj h hh k hk).2.2
  refine RSet.ev_unfuse (a := a) (b := b) (c := c) A.ok (H := u.finH.toFinset) ?_ σ
  -- the ports at the two parts of a hub
  have old : ∀ h, H h → ∀ p, (∃ o, p ∈ A'.side h o) ↔ (A.S p ∧ A.own p = h ∧ A'.own p = h) ∨
      p = a h := by
    intro h hh p
    constructor
    · rintro ⟨o, h1, h2, _⟩
      rcases (u.port p).1 h1 with h1 | ⟨k, hk, rfl | rfl⟩
      · rcases u.own p h1 with e | ⟨hk, e⟩
        · exact Or.inl ⟨h1, e ▸ h2, h2⟩
        · exact absurd (e.symm.trans h2) (cH _ _ hk hh)
      · obtain ⟨_, _, _, _, _, e, _⟩ := u.hub k hk
        exact Or.inr (by rw [e.symm.trans h2])
      · obtain ⟨_, _, _, _, _, _, e⟩ := u.hub k hk
        exact absurd (e.symm.trans h2) (cH _ _ hk hh)
    · rintro (⟨h1, _, h2⟩ | rfl)
      · exact ⟨_, (u.port p).2 (Or.inl h1), h2, rfl⟩
      · obtain ⟨_, _, _, _, _, e, _⟩ := u.hub h hh
        exact ⟨_, (u.port _).2 (Or.inr ⟨h, hh, Or.inl rfl⟩), e, rfl⟩
  have new : ∀ h, H h → ∀ p, (∃ o, p ∈ A'.side (c h) o) ↔
      (A.S p ∧ A.own p = h ∧ A'.own p = c h) ∨ p = b h := by
    intro h hh p
    constructor
    · rintro ⟨o, h1, h2, _⟩
      rcases (u.port p).1 h1 with h1 | ⟨k, hk, rfl | rfl⟩
      · rcases u.own p h1 with e | ⟨hk, e⟩
        · exact absurd (A.home p h1) (by rw [← e, h2]; exact u.c_new h hh)
        · exact Or.inl ⟨h1, cinj _ _ hk hh (e.symm.trans h2), h2⟩
      · obtain ⟨_, _, _, _, _, e, _⟩ := u.hub k hk
        exact absurd (e.symm.trans h2) fun e => cH _ _ hh hk e.symm
      · obtain ⟨_, _, _, _, _, _, e⟩ := u.hub k hk
        exact Or.inr (by rw [cinj _ _ hk hh (e.symm.trans h2)])
    · rintro (⟨h1, _, h2⟩ | rfl)
      · exact ⟨_, (u.port p).2 (Or.inl h1), h2, rfl⟩
      · obtain ⟨_, _, _, _, _, _, e⟩ := u.hub h hh
        exact ⟨_, (u.port _).2 (Or.inr ⟨h, hh, Or.inr rfl⟩), e, rfl⟩
  have either : ∀ (X : GFam) n p (P : Prop), ((p ∈ X.side n true ∨ p ∈ X.side n false) → P) ↔
      ((∃ o, p ∈ X.side n o) → P) := by
    intro X n p P
    refine imp_congr ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), ?_⟩ Iff.rfl
    rintro ⟨_ | _, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have here : ∀ h p, (∃ o, p ∈ A.side h o) ↔ A.S p ∧ A.own p = h :=
    fun h p => ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨_, h1, h2, rfl⟩⟩
  constructor
  · constructor
    · intro p
      rw [mem_S, mem_S, u.port]
      simp only [mH]
    · exact fun h hh hp => u.a_new h ((mH h).1 hh) (mem_S.1 hp)
    · exact fun h hh hp => u.b_new h ((mH h).1 hh) (mem_S.1 hp)
    · exact fun h hh k hk => u.apart h ((mH h).1 hh) k ((mH k).1 hk)
    · exact fun h hh k hk => (u.inj h ((mH h).1 hh) k ((mH k).1 hk)).1
    · exact fun h hh k hk => (u.inj h ((mH h).1 hh) k ((mH k).1 hk)).2.1
  · exact fun p hp => u.dim p (mem_S.1 hp)
  · intro h hh
    obtain ⟨_, _, _, e1, e2, _⟩ := u.hub h ((mH h).1 hh)
    exact e2.trans e1.symm
  · intro k
    rw [mem_K, mem_K, u.link]
    simp only [mH]
  · exact Finset.ext fun b => by rw [mem_B, mem_B, u.slots]
  · exact fun b hb => u.slot b (mem_B.1 hb)
  · exact fun h hh => mem_N.2 (u.hub h ((mH h).1 hh)).1
  · intro n
    rw [mem_N, mem_N, u.node]
    simp only [mH]
  · exact fun h hh hn => u.c_new h ((mH h).1 hh) (mem_N.1 hn)
  · exact fun h hh k hk e => cinj h k ((mH h).1 hh) ((mH k).1 hk) e
  · intro n hn hh ν
    have hn := mem_N.1 hn
    have hh : ¬H n := fun h => hh ((mH n).2 h)
    have side : ∀ o, A'.side n o = A.side n o := by
      intro o
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases (u.port p).1 h1 with h1 | ⟨k, hk, rfl | rfl⟩
        · rcases u.own p h1 with e | ⟨hk, e⟩
          · exact ⟨h1, e ▸ h2, u.out p h1 ▸ h3⟩
          · exact absurd hn (by rw [← h2, e]; exact u.c_new _ hk)
        · obtain ⟨_, _, _, _, _, e, _⟩ := u.hub k hk
          exact absurd hk (e.symm.trans h2 ▸ hh)
        · obtain ⟨_, _, _, _, _, _, e⟩ := u.hub k hk
          exact absurd hn (by rw [← h2, e]; exact u.c_new _ hk)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(u.port p).2 (Or.inl h1), ?_, (u.out p h1).trans h3⟩
        rcases u.own p h1 with e | ⟨hk, _⟩
        · exact e.trans h2
        · exact absurd (h2 ▸ hk) hh
    change (A'.kind n).val (A'.side n true) (A'.side n false) ν =
      (A.kind n).val (A.side n true) (A.side n false) ν
    rw [side, side, u.kind n hn hh]
  · intro h hh ν ν' e ea eb
    have hh := (mH h).1 hh
    obtain ⟨k2, k3⟩ := (u.hub h hh).2.choose_spec.1.legs
    constructor
    · refine NK.val_congr fun p hp => ?_
      have hp : ∃ o, p ∈ A'.side h o := by
        rcases hp with hp | hp | hp
        · exact ⟨_, hp⟩
        · exact ⟨_, hp⟩
        · rw [k2] at hp
          exact absurd hp List.not_mem_nil
      rcases (old h hh p).1 hp with hp | rfl
      · exact e p (mem_S.2 hp.1)
      · exact ea
    · refine NK.val_congr fun p hp => ?_
      have hp : ∃ o, p ∈ A'.side (c h) o := by
        rcases hp with hp | hp | hp
        · exact ⟨_, hp⟩
        · exact ⟨_, hp⟩
        · rw [k3] at hp
          exact absurd hp List.not_mem_nil
      rcases (new h hh p).1 hp with hp | rfl
      · exact e p (mem_S.2 hp.1)
      · exact eb
  · intro h hh ν
    have hh := (mH h).1 hh
    obtain ⟨_, d, k, d1, _⟩ := u.hub h hh
    change (A.kind h).val (A.side h true) (A.side h false) ν = ∑ x ∈ range (A'.dim (a h)),
      (A'.kind h).val (A'.side h true) (A'.side h false) (put ν (a h) x (b h) x) *
      (A'.kind (c h)).val (A'.side (c h) true) (A'.side (c h) false) (put ν (a h) x (b h) x)
    rcases k with ⟨f, k1, k2, k3⟩ | ⟨hd, k1, k2, k3, oa, ob, only⟩ | ⟨f, e, k1, k2, k3, oab⟩
    rotate_left
    · rw [k1, k2, k3, d1]
      have nab := u.apart h hh h hh
      obtain ⟨_, _, _, _, _, wa, wb⟩ := u.hub h hh
      have at' : ∀ x p, A.S p → put ν (a h) x (b h) x p = ν p := fun x p hp =>
        put_of (fun e => u.a_new h hh (e ▸ hp)) fun e => u.b_new h hh (e ▸ hp)
      let P : Set Lab := {p | A.S p ∧ A.own p = h ∧ A'.own p = h ∧ A.out p = true}
      let Q : Set Lab := {p | A.S p ∧ A.own p = h ∧ A'.own p = c h ∧ A.out p = true}
      have fP : P.Finite := A.finS.subset fun _ hp => hp.1
      have fQ : Q.Finite := A.finS.subset fun _ hp => hp.1
      have dis : Disjoint P Q := Set.disjoint_left.2 fun p hp hq =>
        cH _ _ hh hh (hq.2.2.1.symm.trans hp.2.2.1)
      have naP : a h ∉ P := fun hp => u.a_new h hh hp.1
      have s1 : A.side h true = P ∪ Q := by
        ext p
        constructor
        · rintro ⟨q1, q2, q3⟩
          rcases u.own p q1 with e | ⟨_, e⟩
          · exact Or.inl ⟨q1, q2, e.trans q2, q3⟩
          · exact Or.inr ⟨q1, q2, by rw [e, q2], q3⟩
        · rintro (q | q)
          · exact ⟨q.1, q.2.1, q.2.2.2⟩
          · exact ⟨q.1, q.2.1, q.2.2.2⟩
      have s2 : A'.side h true = insert (a h) P := by
        ext p
        constructor
        · intro hp
          rcases (old h hh p).1 ⟨_, hp⟩ with q | q
          · exact Or.inr ⟨q.1, q.2.1, q.2.2, (u.out p q.1).symm.trans hp.2.2⟩
          · exact Or.inl q
        · rintro (rfl | q)
          · exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inl rfl⟩), wa, oa⟩
          · exact ⟨(u.port p).2 (Or.inl q.1), q.2.2.1, (u.out p q.1).trans q.2.2.2⟩
      have s3 : A'.side h false = A.side h false := by
        ext p
        constructor
        · intro hp
          rcases (old h hh p).1 ⟨_, hp⟩ with q | q
          · exact ⟨q.1, q.2.1, (u.out p q.1).symm.trans hp.2.2⟩
          · have e := hp.2.2
            rw [q, oa] at e
            exact absurd e (by decide)
        · rintro ⟨q1, q2, q3⟩
          have q4 := (u.port p).2 (Or.inl q1)
          have q5 := (u.out p q1).trans q3
          rcases u.own p q1 with e | ⟨_, e⟩
          · exact ⟨q4, e.trans q2, q5⟩
          · exact absurd (only p q4 (by rw [e, q2]) q5 ▸ q1) (u.b_new h hh)
      have s4 : A'.side (c h) true = Q := by
        ext p
        constructor
        · intro hp
          rcases (new h hh p).1 ⟨_, hp⟩ with q | q
          · exact ⟨q.1, q.2.1, q.2.2, (u.out p q.1).symm.trans hp.2.2⟩
          · have e := hp.2.2
            rw [q, ob] at e
            exact absurd e (by decide)
        · exact fun q => ⟨(u.port p).2 (Or.inl q.1), q.2.2.1, (u.out p q.1).trans q.2.2.2⟩
      have s5 : A'.side (c h) false = {b h} := by
        ext p
        constructor
        · exact fun hp => only p hp.1 hp.2.1 hp.2.2
        · rintro rfl
          exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inr rfl⟩), wb, ob⟩
      rw [s1, s2, s3, s4, s5]
      simp only [NK.val]
      rw [finsum_mem_union dis fP fQ, finsum_mem_union dis fP fQ,
        gW_fuse hd (sum_of_count fP ν) (sum_of_count fQ ν)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [finsum_mem_insert _ naP fP, finsum_mem_insert _ naP fP, finsum_mem_singleton,
        put_fst nab, put_snd]
      have e1 : ∀ p ∈ P, put ν (a h) x (b h) x p = ν p := fun p hp => at' x p hp.1
      have e2 : ∀ p ∈ Q, put ν (a h) x (b h) x p = ν p := fun p hp => at' x p hp.1
      have e3 : ∀ p ∈ A.side h false, put ν (a h) x (b h) x p = ν p := fun p hp => at' x p hp.1
      have e4 : ∀ p ∈ P, (if put ν (a h) x (b h) x p = 0 then 0 else 1) =
          if ν p = 0 then 0 else 1 := fun p hp => by rw [e1 p hp]
      have e5 : ∀ p ∈ Q, (if put ν (a h) x (b h) x p = 0 then 0 else 1) =
          if ν p = 0 then 0 else 1 := fun p hp => by rw [e2 p hp]
      rw [finsum_mem_congr rfl e1, finsum_mem_congr rfl e2, finsum_mem_congr rfl e3,
        finsum_mem_congr rfl e4, finsum_mem_congr rfl e5]
    · rw [k1, k2, k3, d1]
      have nab := u.apart h hh h hh
      obtain ⟨_, _, _, _, _, wa, wb⟩ := u.hub h hh
      let P : Bool → Set Lab := fun o => {p | A.S p ∧ A.own p = h ∧ A'.own p = h ∧ A.out p = o}
      let Q : Bool → Set Lab := fun o => {p | A.S p ∧ A.own p = h ∧ A'.own p = c h ∧ A.out p = o}
      have fP : ∀ o, (P o).Finite := fun o => A.finS.subset fun _ hp => hp.1
      have fQ : ∀ o, (Q o).Finite := fun o => A.finS.subset fun _ hp => hp.1
      have dis : ∀ o, Disjoint (P o) (Q o) := fun o => Set.disjoint_left.2 fun p hp hq =>
        cH _ _ hh hh (hq.2.2.1.symm.trans hp.2.2.1)
      have naP : ∀ o, a h ∉ P o := fun o hp => u.a_new h hh hp.1
      have nbQ : ∀ o, b h ∉ Q o := fun o hp => u.b_new h hh hp.1
      have s1 : ∀ o, A.side h o = P o ∪ Q o := by
        intro o
        ext p
        constructor
        · rintro ⟨q1, q2, q3⟩
          rcases u.own p q1 with e | ⟨_, e⟩
          · exact Or.inl ⟨q1, q2, e.trans q2, q3⟩
          · exact Or.inr ⟨q1, q2, by rw [e, q2], q3⟩
        · rintro (q | q)
          · exact ⟨q.1, q.2.1, q.2.2.2⟩
          · exact ⟨q.1, q.2.1, q.2.2.2⟩
      have s2 : ∀ o, A'.side h o = if A'.out (a h) = o then insert (a h) (P o) else P o := by
        intro o
        ext p
        have w : p ∈ A'.side h o ↔ p ∈ P o ∨ p = a h ∧ A'.out (a h) = o := by
          constructor
          · intro hp
            rcases (old h hh p).1 ⟨_, hp⟩ with q | q
            · exact Or.inl ⟨q.1, q.2.1, q.2.2, (u.out p q.1).symm.trans hp.2.2⟩
            · exact Or.inr ⟨q, q ▸ hp.2.2⟩
          · rintro (q | ⟨rfl, q⟩)
            · exact ⟨(u.port p).2 (Or.inl q.1), q.2.2.1, (u.out p q.1).trans q.2.2.2⟩
            · exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inl rfl⟩), wa, q⟩
        rw [w]
        split_ifs with z
        · simp only [z, and_true, Set.mem_insert_iff, or_comm]
        · simp only [z, and_false, or_false]
      have s3 : ∀ o, A'.side (c h) o = if A'.out (b h) = o then insert (b h) (Q o) else Q o := by
        intro o
        ext p
        have w : p ∈ A'.side (c h) o ↔ p ∈ Q o ∨ p = b h ∧ A'.out (b h) = o := by
          constructor
          · intro hp
            rcases (new h hh p).1 ⟨_, hp⟩ with q | q
            · exact Or.inl ⟨q.1, q.2.1, q.2.2, (u.out p q.1).symm.trans hp.2.2⟩
            · exact Or.inr ⟨q, q ▸ hp.2.2⟩
          · rintro (q | ⟨rfl, q⟩)
            · exact ⟨(u.port p).2 (Or.inl q.1), q.2.2.1, (u.out p q.1).trans q.2.2.2⟩
            · exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inr rfl⟩), wb, q⟩
        rw [w]
        split_ifs with z
        · simp only [z, and_true, Set.mem_insert_iff, or_comm]
        · simp only [z, and_false, or_false]
      have at' : ∀ x p, A.S p → put ν (a h) x (b h) x p = ν p := fun x p hp =>
        put_of (fun q => u.a_new h hh (q ▸ hp)) fun q => u.b_new h hh (q ▸ hp)
      have eP : ∀ x o k, ∏ᶠ p ∈ P o, fou d (put ν (a h) x (b h) x p) k =
          ∏ᶠ p ∈ P o, fou d (ν p) k :=
        fun x o k => finprod_mem_congr rfl fun p hp => by rw [at' x p hp.1]
      have eQ : ∀ x o k, ∏ᶠ p ∈ Q o, fou d (put ν (a h) x (b h) x p) k =
          ∏ᶠ p ∈ Q o, fou d (ν p) k :=
        fun x o k => finprod_mem_congr rfl fun p hp => by rw [at' x p hp.1]
      have cP : ∀ x o k, ∏ᶠ p ∈ P o, (starRingEnd ℂ) (fou d (put ν (a h) x (b h) x p) k) =
          ∏ᶠ p ∈ P o, (starRingEnd ℂ) (fou d (ν p) k) :=
        fun x o k => finprod_mem_congr rfl fun p hp => by rw [at' x p hp.1]
      have cQ : ∀ x o k, ∏ᶠ p ∈ Q o, (starRingEnd ℂ) (fou d (put ν (a h) x (b h) x p) k) =
          ∏ᶠ p ∈ Q o, (starRingEnd ℂ) (fou d (ν p) k) :=
        fun x o k => finprod_mem_congr rfl fun p hp => by rw [at' x p hp.1]
      rw [s1, s1, s2, s2, s3, s3, oab]
      simp only [NK.val]
      let U : ℕ → ℂ := fun k => (∏ᶠ p ∈ P true, fou d (ν p) k) *
        ∏ᶠ p ∈ P false, (starRingEnd ℂ) (fou d (ν p) k)
      let V : ℕ → ℂ := fun k => (∏ᶠ p ∈ Q true, fou d (ν p) k) *
        ∏ᶠ p ∈ Q false, (starRingEnd ℂ) (fou d (ν p) k)
      have left : ∀ k, f k * e k * (∏ᶠ p ∈ P true ∪ Q true, fou d (ν p) k) *
          ∏ᶠ p ∈ P false ∪ Q false, (starRingEnd ℂ) (fou d (ν p) k) = f k * e k * (U k * V k) := by
        intro k
        rw [finprod_mem_union (dis _) (fP _) (fQ _), finprod_mem_union (dis _) (fP _) (fQ _)]
        simp only [U, V]
        ring
      rw [Finset.sum_congr rfl fun k _ => left k]
      cases A'.out (a h)
      · have flip : ∀ k, f k * e k * (U k * V k) = e k * f k * (V k * U k) := fun k => by ring
        rw [Finset.sum_congr rfl fun k _ => flip k, gX_fuse]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm]
        refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun k _ => ?_)
          (Finset.sum_congr rfl fun k _ => ?_)
        · simp only [reduceCtorEq, Bool.false_eq_true, if_false, if_true]
          rw [finprod_mem_insert _ (naP _) (fP _), put_fst nab, eP, cP]
          simp only [U]
          ring
        · simp only [Bool.not_false, reduceCtorEq, if_false, if_true]
          rw [finprod_mem_insert _ (nbQ _) (fQ _), put_snd, eQ, cQ]
          simp only [V]
          ring
      · rw [gX_fuse]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun k _ => ?_)
          (Finset.sum_congr rfl fun k _ => ?_)
        · simp only [reduceCtorEq, if_false, if_true]
          rw [finprod_mem_insert _ (naP _) (fP _), put_fst nab, eP, cP]
          simp only [U]
          ring
        · simp only [Bool.not_true, reduceCtorEq, if_false, if_true]
          rw [finprod_mem_insert _ (nbQ _) (fQ _), put_snd, eQ, cQ]
          simp only [V]
          ring
    rw [k1, k2, k3, d1]
    simp only [NK.val, either, old h hh, new h hh, here]
    have nab := u.apart h hh h hh
    have at' : ∀ x p, A.S p → put ν (a h) x (b h) x p = ν p := fun x p hp =>
      put_of (fun e => u.a_new h hh (e ▸ hp)) fun e => u.b_new h hh (e ▸ hp)
    have one : ∀ x < d, (∑ k ∈ range d, if ∀ p, (A.S p ∧ A.own p = h ∧ A'.own p = h) ∨ p = a h →
        put ν (a h) x (b h) x p = k then f k else 0) =
        if ∀ p, A.S p ∧ A.own p = h ∧ A'.own p = h → ν p = x then f x else 0 := by
      intro x hx
      rw [Finset.sum_eq_single x _ fun h => absurd (Finset.mem_range.2 hx) h]
      · refine if_congr ⟨fun e p hp => ?_, ?_⟩ rfl rfl
        · rw [← at' x p hp.1]
          exact e p (Or.inl hp)
        · rintro e p (hp | rfl)
          · rw [at' x p hp.1]
            exact e p hp
          · exact put_fst nab
      · intro k _ hk
        refine ite_eq_right fun e => hk ?_
        rw [← e _ (Or.inr rfl), put_fst nab]
    have two : ∀ x < d, (∑ k ∈ range d, if ∀ p, (A.S p ∧ A.own p = h ∧ A'.own p = c h) ∨
        p = b h → put ν (a h) x (b h) x p = k then (1 : ℂ) else 0) =
        if ∀ p, A.S p ∧ A.own p = h ∧ A'.own p = c h → ν p = x then 1 else 0 := by
      intro x hx
      rw [Finset.sum_eq_single x _ fun h => absurd (Finset.mem_range.2 hx) h]
      · refine if_congr ⟨fun e p hp => ?_, ?_⟩ rfl rfl
        · rw [← at' x p hp.1]
          exact e p (Or.inl hp)
        · rintro e p (hp | rfl)
          · rw [at' x p hp.1]
            exact e p hp
          · exact put_snd
      · intro k _ hk
        refine ite_eq_right fun e => hk ?_
        rw [← e _ (Or.inr rfl), put_snd]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    refine Eq.trans ?_ (congrArg₂ (· * ·) (one x hx) (two x hx)).symm
    by_cases h1 : ∀ p, A.S p ∧ A.own p = h ∧ A'.own p = h → ν p = x
    · by_cases h2 : ∀ p, A.S p ∧ A.own p = h ∧ A'.own p = c h → ν p = x
      · rw [ite_eq_left h1, ite_eq_left h2, mul_one]
        refine ite_eq_left fun p hp => ?_
        rcases u.own p hp.1 with e | ⟨_, e⟩
        · exact h1 p ⟨hp.1, hp.2, e.trans hp.2⟩
        · exact h2 p ⟨hp.1, hp.2, by rw [e, hp.2]⟩
      · rw [ite_eq_right h2, mul_zero]
        exact ite_eq_right fun e => h2 fun p hp => e p ⟨hp.1, hp.2.1⟩
    · rw [ite_eq_right h1, zero_mul]
      exact ite_eq_right fun e => h1 fun p hp => e p ⟨hp.1, hp.2.1⟩

/-- `A'` is `A` with a phaseless spider `c h` on each slot `h` of `H`, its port `a h` linked to
the port of the slot and `b h` the new port of the slot; `g` takes them back to `h`. -/
structure Wired (A A' : GFam) (H : Lab → Prop) (a b c g : Lab → Lab) : Prop where
  port : ∀ p, A'.S p ↔ A.S p ∨ ∃ h, H h ∧ (p = a h ∨ p = b h)
  a_new : ∀ h, H h → ¬A.S (a h)
  b_new : ∀ h, H h → ¬A.S (b h)
  apart : ∀ h, H h → ∀ k, H k → a h ≠ b k
  back : ∀ h, H h → g (a h) = h ∧ g (b h) = h ∧ g (c h) = h
  dim : ∀ p, A.S p → A'.dim p = A.dim p
  link : ∀ k, A'.K k ↔ A.K k ∨ ∃ h, H h ∧ k = (a h, A.slot h)
  slots : ∀ b, A'.B b ↔ A.B b
  slot : ∀ b, A.B b → ¬H b → A'.slot b = A.slot b
  node : ∀ n, A'.N n ↔ A.N n ∨ ∃ h, H h ∧ n = c h
  c_new : ∀ h, H h → ¬A.N (c h)
  wire : ∀ h, H h → A.B h ∧ A'.slot h = b h ∧
    A'.kind (c h) = .Z (A.dim (A.slot h)) (fun _ => 1) ∧ A'.dim (a h) = A.dim (A.slot h) ∧
    A'.dim (b h) = A.dim (A.slot h) ∧ A'.own (a h) = c h ∧ A'.own (b h) = c h
  kind : ∀ n, A.N n → A'.kind n = A.kind n
  own : ∀ p, A.S p → A'.own p = A.own p
  out : ∀ p, A.S p → A'.out p = A.out p

theorem ev_wired {H : Lab → Prop} {a b c g : Lab → Lab} (u : Wired A A' H a b c g)
    (σ : Lab → ℕ) : A.ev σ = A'.ev σ := by
  classical
  have fH : {h | H h}.Finite := A.finB.subset fun h hh => (u.wire h hh).1
  have mH : ∀ h, h ∈ fH.toFinset ↔ H h := fun h => fH.mem_toFinset
  have cinj : ∀ h k, H h → H k → c h = c k → h = k := fun h k hh hk e => by
    rw [← (u.back h hh).2.2, e, (u.back k hk).2.2]
  refine RSet.ev_wired (a := a) (b := b) (c := c) A.ok (H := fH.toFinset) ?_ σ
  constructor
  · constructor
    · intro p
      rw [mem_S, mem_S, u.port]
      simp only [mH]
    · exact fun h hh hp => u.a_new h ((mH h).1 hh) (mem_S.1 hp)
    · exact fun h hh hp => u.b_new h ((mH h).1 hh) (mem_S.1 hp)
    · exact fun h hh k hk => u.apart h ((mH h).1 hh) k ((mH k).1 hk)
    · intro h hh k hk e
      rw [← (u.back h ((mH h).1 hh)).1, e, (u.back k ((mH k).1 hk)).1]
    · intro h hh k hk e
      rw [← (u.back h ((mH h).1 hh)).2.1, e, (u.back k ((mH k).1 hk)).2.1]
  · exact fun p hp => u.dim p (mem_S.1 hp)
  · intro h hh
    obtain ⟨_, _, _, e1, e2, _⟩ := u.wire h ((mH h).1 hh)
    exact ⟨e1, e2⟩
  · exact fun h hh => mem_B.2 (u.wire h ((mH h).1 hh)).1
  · intro k
    rw [mem_K, mem_K, u.link]
    simp only [mH]
    rfl
  · exact Finset.ext fun b => by rw [mem_B, mem_B, u.slots]
  · exact fun b hb hh => u.slot b (mem_B.1 hb) fun h => hh ((mH b).2 h)
  · exact fun h hh => (u.wire h ((mH h).1 hh)).2.1
  · intro n
    rw [mem_N, mem_N, u.node]
    simp only [mH]
  · exact fun h hh hn => u.c_new h ((mH h).1 hh) (mem_N.1 hn)
  · exact fun h hh k hk e => cinj h k ((mH h).1 hh) ((mH k).1 hk) e
  · intro n hn ν
    have hn := mem_N.1 hn
    have side : ∀ o, A'.side n o = A.side n o := by
      intro o
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases (u.port p).1 h1 with h1 | ⟨k, hk, rfl | rfl⟩
        · exact ⟨h1, u.own p h1 ▸ h2, u.out p h1 ▸ h3⟩
        · obtain ⟨_, _, _, _, _, e, _⟩ := u.wire k hk
          exact absurd hn (by rw [← h2, e]; exact u.c_new _ hk)
        · obtain ⟨_, _, _, _, _, _, e⟩ := u.wire k hk
          exact absurd hn (by rw [← h2, e]; exact u.c_new _ hk)
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(u.port p).2 (Or.inl h1), (u.own p h1).trans h2, (u.out p h1).trans h3⟩
    change (A'.kind n).val (A'.side n true) (A'.side n false) ν =
      (A.kind n).val (A.side n true) (A.side n false) ν
    rw [side, side, u.kind n hn]
  · intro h hh ν low
    have hh := (mH h).1 hh
    obtain ⟨_, _, k, d1, _, o1, o2⟩ := u.wire h hh
    have mem : ∀ p, (p ∈ A'.side (c h) true ∨ p ∈ A'.side (c h) false) ↔ p = a h ∨ p = b h := by
      intro p
      have : (p ∈ A'.side (c h) true ∨ p ∈ A'.side (c h) false) ↔ A'.S p ∧ A'.own p = c h := by
        constructor
        · rintro (h | h)
          · exact ⟨h.1, h.2.1⟩
          · exact ⟨h.1, h.2.1⟩
        · rintro ⟨h1, h2⟩
          cases e : A'.out p
          · exact Or.inr ⟨h1, h2, e⟩
          · exact Or.inl ⟨h1, h2, e⟩
      rw [this]
      constructor
      · rintro ⟨h1, h2⟩
        rcases (u.port p).1 h1 with h1 | ⟨k, hk, rfl | rfl⟩
        · exact absurd (A.home p h1) (by rw [← u.own p h1, h2]; exact u.c_new h hh)
        · obtain ⟨_, _, _, _, _, e, _⟩ := u.wire k hk
          exact Or.inl (by rw [cinj _ _ hk hh (e.symm.trans h2)])
        · obtain ⟨_, _, _, _, _, _, e⟩ := u.wire k hk
          exact Or.inr (by rw [cinj _ _ hk hh (e.symm.trans h2)])
      · rintro (rfl | rfl)
        · exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inl rfl⟩), o1⟩
        · exact ⟨(u.port _).2 (Or.inr ⟨h, hh, Or.inr rfl⟩), o2⟩
    change (A'.kind (c h)).val (A'.side (c h) true) (A'.side (c h) false) ν = _
    have low : ν (a h) < A.dim (A.slot h) := d1 ▸ low
    rw [k]
    simp only [NK.val, mem]
    rw [Finset.sum_eq_single (ν (a h)) _ fun h => absurd (Finset.mem_range.2 low) h]
    · refine if_congr ⟨fun e => (e _ (Or.inr rfl)).symm, ?_⟩ rfl rfl
      rintro e p (rfl | rfl)
      · rfl
      · exact e.symm
    · exact fun k _ hk => ite_eq_right fun e => hk (e _ (Or.inl rfl)).symm

/-! ## Phaseless X spiders of one input and one output -/

/-- The entry of a phaseless X spider with one output `x` and one input `y`. -/
theorem gX_wire {d x y : ℕ} (hx : x < d) (hy : y < d) :
    ∑ k ∈ range d, fou d x k * (starRingEnd ℂ) (fou d y k) = if x = y then 1 else 0 := by
  have sym : ∀ a b, fou d a b = fou d b a := fun a b => by simp [fou, Nat.mul_comm]
  rw [← fou_unitary d (by omega) x y hx hy]
  exact Finset.sum_congr rfl fun k _ => by rw [sym x k, sym y k]

/-- `C` is `A` with some phaseless X spiders written as Z spiders, each with the output `p`, the
input `q` and no other port. -/
structure Straight (A C : GFam) : Prop where
  ports : C.S = A.S
  links : C.K = A.K
  slots : C.B = A.B
  nodes : C.N = A.N
  dims : C.dim = A.dim
  owns : C.own = A.own
  outs : C.out = A.out
  places : C.slot = A.slot
  kinds : ∀ n, A.N n → C.kind n = A.kind n ∨ ∃ d p q, A.kind n = .X d (fun _ => ex 0) ∧
    C.kind n = .Z d (fun _ => ex 0) ∧ (A.S p ∧ A.own p = n ∧ A.out p = true ∧ A.dim p = d) ∧
    (A.S q ∧ A.own q = n ∧ A.out q = false ∧ A.dim q = d) ∧
    ∀ x, A.S x → A.own x = n → x = p ∨ x = q

theorem ev_straight {A C : GFam} (s : Straight A C) (σ : Lab → ℕ) : A.ev σ = C.ev σ := by
  classical
  obtain ⟨S, K, B, N, dim, own, out, slot, kind, h1, h2, h3, h4, h5, h6, h7⟩ := C
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, kinds⟩ := s
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 kinds
  subst e1 e2 e3 e4 e5 e6 e7 e8
  change A.r.ev σ = RSet.ev
    { A.r with w := fun n => (kind n).val (A.side n true) (A.side n false) } σ
  unfold RSet.ev
  refine Finset.sum_congr rfl fun ν hν => ?_
  have low : ∀ p, A.S p → ext A.r.S ν p < A.dim p := fun p hp => by
    have := mem_digitsOver.1 hν ⟨p, mem_S.2 hp⟩
    change ext A.r.S ν p < A.r.dim p
    simpa [ext, mem_S.2 hp] using this
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun n hn => ?_) rfl
  change (A.kind n).val (A.side n true) (A.side n false) (ext A.r.S ν) =
    (kind n).val (A.side n true) (A.side n false) (ext A.r.S ν)
  rcases kinds n (mem_N.1 hn) with e | ⟨d, p, q, k1, k2, ⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩, only⟩
  · rw [e]
  have s1 : A.side n true = {p} := by
    ext x
    refine ⟨fun h => (only x h.1 h.2.1).resolve_right fun e => ?_, ?_⟩
    · have := h.2.2
      rw [e, q3] at this
      exact absurd this (by decide)
    · rintro rfl
      exact ⟨p1, p2, p3⟩
  have s2 : A.side n false = {q} := by
    ext x
    refine ⟨fun h => (only x h.1 h.2.1).resolve_left fun e => ?_, ?_⟩
    · have := h.2.2
      rw [e, p3] at this
      exact absurd this (by decide)
    · rintro rfl
      exact ⟨q1, q2, q3⟩
  have lp := p4 ▸ low p p1
  have lq := q4 ▸ low q q1
  rw [k1, k2, s1, s2]
  simp only [NK.val, finprod_mem_singleton, ex_zero, one_mul]
  rw [gX_wire lp lq, Finset.sum_eq_single (ext A.r.S ν p) _
    fun h => absurd (Finset.mem_range.2 lp) h]
  · refine if_congr ⟨fun e => ?_, fun e => e _ (Or.inr rfl) |>.symm⟩ rfl rfl
    rintro x (rfl | rfl)
    · rfl
    · exact e.symm
  · exact fun k _ hk => ite_eq_right fun e => hk (e _ (Or.inl rfl)).symm

end GFam

end ArchytasZX
