/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamGhz

/-!
# The entries of the GHZ tree and of the spider

`evalL`, `evalR`: both are `1` when all `2 ^ n` digits agree and `0` otherwise. `famGhz`: the two
expansions are the same tensor with the scalar `1 / sqrt d` on each side.
-/

namespace ArchytasZX

namespace FamGhz

open IDiagram

/-- No phases. -/
noncomputable def E (d : ℕ) : Env := powE d fun _ _ => 0

theorem pow1 {d v : ℕ} (hv : v < d) : v < d ^ 1 := by rwa [pow_one]

theorem slotsL {n : ℕ} {e : IEnd} (he : e ∈ L.slots n) : (n = 0 ∧ e = ⟨1, [], true, 0⟩) ∨
    (n ≠ 0 ∧ ∃ p < 2 ^ (n - 1), e = ⟨3, [n - 1, p], true, 0⟩ ∨ e = ⟨4, [n - 1, p], true, 0⟩) := by
  obtain ⟨b, hb, hm⟩ := List.mem_flatMap.1 he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
  simp only [L, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs
    exact .inl ⟨h, rfl⟩
  · obtain ⟨h, p, hp, i, hi, rfl⟩ := mem_leavesOf.1 hs
    refine .inr ⟨h, p, hp, ?_⟩
    interval_cases i
    · exact .inl rfl
    · exact .inr rfl

theorem lengthL (n : ℕ) : (L.slots n).length = 2 ^ n := by
  rcases n with _ | n
  · rfl
  · simp [IDiagram.slots, L, ifNone, leavesOf, List.length_flatMap, pow_succ]

theorem lengthR (n : ℕ) : (R.slots n).length = 2 ^ n := by
  simp [IDiagram.slots, R, upto]

theorem dimL {n : ℕ} {e : IEnd} (he : e ∈ L.slots n) : L.legDim n e = 1 := by
  rcases slotsL he with ⟨-, rfl⟩ | ⟨-, p, -, rfl | rfl⟩ <;> rfl

theorem dimR {n : ℕ} {e : IEnd} (he : e ∈ R.slots n) : R.legDim n e = 1 := by
  obtain ⟨x, hx, hc, hk⟩ := ((goodR n).legs e).1 (List.mem_append_left _ he)
  refine legDim_all hx (fun y hy => ?_) hk
  have ht : e.node < 1 := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨t, c, o, k⟩ := e
  simp only at hx ht
  interval_cases t
  obtain rfl := Option.some.inj hx
  cases o
  · simp [INode.side] at hy
  · exact List.eq_of_mem_replicate hy

section Eval

variable {n d : ℕ} {σ : ℕ → ℕ}

/-- The values of the legs of `L`: `v` but on the new wires. -/
def VL (v : ℕ) (e : IEnd) : ℕ :=
  match e.node with
  | 0 => 0
  | 1 => bif e.out then v else 0
  | 2 => 0
  | 3 => v
  | _ => bif e.out then v else if e.pos = 0 then 0 else v

theorem new_val (hd : 0 < d) : tX d (fun _ => 0) [0] [] = rt d := by
  have h0 := rt_ne d hd
  rw [tX_flat d hd _ fun _ _ => ex_zero, if_pos (by simp), ← rt_sq d,
    show [0].length + ([] : List ℕ).length = 1 from rfl]
  field_simp

theorem add_val (hd : 0 < d) (v : ℕ) : tX d (fun _ => 0) [v] [0, v] = (rt d)⁻¹ := by
  have h0 := rt_ne d hd
  rw [tX_flat d hd _ fun _ _ => ex_zero, if_pos (by simp), ← rt_sq d,
    show [v].length + [0, v].length = 3 from rfl]
  field_simp

theorem weightL {v : ℕ} (hd : 0 < d) (hv : v < d) : L.weight n (E d) (VL v) = 1 := by
  have h0 := rt_ne d hd
  have c0 : L.col n (E d) (VL v) 0 = rt d := by
    show (one.map _).prod = _; rw [prod_one]
    show tX (d ^ 1) (fun _ => 0) [0] [] = _
    rw [pow_one, new_val hd]
  have c1 : L.col n (E d) (VL v) 1 = (rt d)⁻¹ := by
    show (one.map _).prod = _; rw [prod_one]
    show fou (d ^ 1) v 0 = _
    rw [pow_one, fou_zero]
  have c3 : L.col n (E d) (VL v) 3 = 1 := by
    show ((treeTo 2 n).map _).prod = _
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact z_val rfl (fun _ => rfl) (pow1 hv) (by simp) fun o k _ => rfl
  have c24 : L.col n (E d) (VL v) 2 * L.col n (E d) (VL v) 4 = 1 := by
    show ((treeTo 2 n).map _).prod * ((treeTo 2 n).map _).prod = _
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    show tX (d ^ 1) (fun _ => 0) [0] [] * tX (d ^ 1) (fun _ => 0) [v] [0, v] = 1
    rw [pow_one, new_val hd, add_val hd, mul_inv_cancel₀ h0]
  rw [weight_col, show L.nodes.length = 5 from rfl]
  simp only [Finset.prod_range_succ (fun t => L.col n (E d) (VL v) t), Finset.prod_range_zero, one_mul]
  rw [c0, c1, c3, mul_one, mul_assoc, c24, mul_one, mul_inv_cancel₀ h0]

/-- All digits agree. -/
def Same (n : ℕ) (σ : ℕ → ℕ) : Prop := ∀ i < 2 ^ n, σ i = σ 0

theorem consL (hd : 0 < d) (hσ : ∀ i < 2 ^ n, σ i < d) (h : Same n σ) :
    L.Cons n (E d) σ (VL (σ 0)) := by
  have hv : σ 0 < d := hσ 0 (by positivity)
  refine ⟨List.ext_getElem (by simp) fun i h1 h2 => ?_, fun w hw s hs => ?_⟩
  · have hi : i < (L.slots n).length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [h i (by rwa [lengthL] at hi)]
    rcases slotsL (List.getElem_mem hi) with ⟨-, e⟩ | ⟨-, p, -, e | e⟩ <;> rw [e] <;> rfl
  · simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, pow1 hd⟩
    · exact ⟨rfl, pow1 hv⟩
    · exact ⟨rfl, pow1 hd⟩
    · exact ⟨rfl, pow1 hv⟩
    · exact ⟨rfl, pow1 hv⟩
    · exact ⟨rfl, pow1 hv⟩

/-- A nonzero assignment is `VL`, and the digits agree. -/
theorem onlyL (hd : 0 < d) (hσ : ∀ i < 2 ^ n, σ i < d) {U : IEnd → ℕ} (hU : L.Cons n (E d) σ U)
    (hne : L.weight n (E d) U ≠ 0) : Same n σ ∧ ∀ e, L.Leg n e → U e = VL (σ 0) e := by
  have hd1 : 0 < d ^ 1 := by simpa using hd
  obtain ⟨r, hr⟩ : ∃ r, U ⟨1, [], true, 0⟩ = r := ⟨_, rfl⟩
  have low : ∀ {e}, e ∈ L.slots n → U e < d := fun {e} he => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [slot_val hU (List.getElem?_eq_getElem hi)]
    exact hσ i (by rwa [lengthL] at hi)
  have w0 : U ⟨0, [], true, 0⟩ = U ⟨1, [], false, 0⟩ := hU.at (i := 0) rfl m1
  have w1 : n ≠ 0 → U ⟨1, [], true, 0⟩ = U ⟨3, [0, 0], false, 0⟩ :=
    fun h => hU.at (i := 1) rfl (mem_ifSome.2 ⟨h, rfl⟩)
  have w2 : ∀ {c}, c ∈ treeTo 2 n → U ⟨2, c, true, 0⟩ = U ⟨4, c, false, 0⟩ :=
    fun hc => hU.at (i := 2) rfl hc
  have w3 : ∀ {c}, c ∈ treeTo 2 n → U ⟨3, c, true, 1⟩ = U ⟨4, c, false, 1⟩ :=
    fun hc => hU.at (i := 3) rfl hc
  have w4 : ∀ {l p}, [l, p] ∈ treeTo 2 (n - 1) →
      U ⟨3, [l, p], true, 0⟩ = U ⟨3, [l + 1, 2 * p], false, 0⟩ := fun hc => hU.at (i := 4) rfl hc
  have w5 : ∀ {l p}, [l, p] ∈ treeTo 2 (n - 1) →
      U ⟨4, [l, p], true, 0⟩ = U ⟨3, [l + 1, 2 * p + 1], false, 0⟩ := fun hc => hU.at (i := 5) rfl hc
  have x0 : U ⟨0, [], true, 0⟩ = 0 := by
    have l0 : U ⟨0, [], true, 0⟩ < d ^ 1 := hU.lt (i := 0) rfl m1
    have h := col_ne hne (t := 0) rfl m1
    change tX (d ^ 1) (fun _ => 0) [U ⟨0, [], true, 0⟩] [] ≠ 0 at h
    have h := tX_ne hd1 (fun _ => rfl) h
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_mod] at h
    rwa [Nat.mod_eq_of_lt l0] at h
  have x2 : ∀ {c}, c ∈ treeTo 2 n → U ⟨2, c, true, 0⟩ = 0 := fun {c} hc => by
    have l0 : U ⟨2, c, true, 0⟩ < d ^ 1 := hU.lt (i := 2) rfl hc
    have h := col_ne hne (t := 2) rfl hc
    change tX (d ^ 1) (fun _ => 0) [U ⟨2, c, true, 0⟩] [] ≠ 0 at h
    have h := tX_ne hd1 (fun _ => rfl) h
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_mod] at h
    rwa [Nat.mod_eq_of_lt l0] at h
  have z3 : ∀ {c}, c ∈ treeTo 2 n → ∀ {v}, U ⟨3, c, false, 0⟩ = v →
      U ⟨3, c, true, 0⟩ = v ∧ U ⟨3, c, true, 1⟩ = v := fun hc _ hv =>
    ⟨z_from hne (t := 3) rfl rfl hc hv (by simp [INode.side]) true 0 (by simp [INode.side]),
      z_from hne (t := 3) rfl rfl hc hv (by simp [INode.side]) true 1 (by simp [INode.side])⟩
  have o4 : ∀ {l p}, [l, p] ∈ treeTo 2 n → U ⟨4, [l, p], true, 0⟩ < d := fun {l p} hc => by
    obtain ⟨hl, hp⟩ := mem_tree.1 hc
    by_cases h : l + 1 = n
    · refine low (List.mem_flatMap.2 ⟨L.outs[1], by simp [L], List.mem_map.2 ⟨[n - 1, p, 1], ?_, ?_⟩⟩)
      · refine mem_leavesOf.2 ⟨by omega, p, ?_, 1, by omega, rfl⟩
        rwa [show n - 1 = l by omega]
      · rw [show n - 1 = l by omega]; rfl
    · have := hU.lt (i := 5) rfl (mem_tree.2 ⟨by omega, hp⟩ : [l, p] ∈ treeTo 2 (n - 1))
      simpa [IDiagram.legDim, L, INode.side, E, powE] using this
  have x4 : ∀ {l p}, [l, p] ∈ treeTo 2 n → ∀ {v}, U ⟨3, [l, p], false, 0⟩ = v → v < d →
      U ⟨4, [l, p], true, 0⟩ = v := fun {l p} hc {v} hv hvd => by
    have h := col_ne hne (t := 4) rfl hc
    change tX (d ^ 1) (fun _ => 0) [U ⟨4, [l, p], true, 0⟩]
      [U ⟨4, [l, p], false, 0⟩, U ⟨4, [l, p], false, 1⟩] ≠ 0 at h
    have h := tX_ne hd1 (fun _ => rfl) h
    rw [← w2 hc, x2 hc, ← w3 hc, (z3 hc hv).2] at h
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add] at h
    rwa [Nat.mod_eq_of_lt (pow1 (o4 hc)), Nat.mod_eq_of_lt (pow1 hvd)] at h
  have hrd : r < d := by
    by_cases h : n = 0
    · rw [← hr]
      exact low (List.mem_flatMap.2 ⟨L.outs[0], by simp [L], List.mem_map.2 ⟨[], mem_ifNone.2 ⟨h, rfl⟩, rfl⟩⟩)
    · have := hU.lt (i := 1) rfl (mem_ifSome.2 ⟨h, rfl⟩)
      rw [← hr]
      simpa [IDiagram.legDim, L, INode.side, E, powE] using this
  have i3 : ∀ l p, [l, p] ∈ treeTo 2 n → U ⟨3, [l, p], false, 0⟩ = r := by
    intro l
    induction l with
    | zero =>
      intro p hc
      obtain ⟨hl, hp⟩ := mem_tree.1 hc
      obtain rfl : p = 0 := by simpa using hp
      rw [← w1 (by omega), hr]
    | succ l ih =>
      intro p hc
      obtain ⟨hl, hp⟩ := mem_tree.1 hc
      have hq : p / 2 < 2 ^ l := by rw [pow_succ] at hp; omega
      have hm : [l, p / 2] ∈ treeTo 2 n := mem_tree.2 ⟨by omega, hq⟩
      have hm' : [l, p / 2] ∈ treeTo 2 (n - 1) := mem_tree.2 ⟨by omega, hq⟩
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [show p = 2 * (p / 2) by omega, ← w4 hm']
        exact (z3 hm (ih _ hm)).1
      · rw [show p = 2 * (p / 2) + 1 by omega, ← w5 hm']
        exact x4 hm (ih _ hm) hrd
  have out : ∀ e ∈ L.slots n, U e = r := fun e he => by
    rcases slotsL he with ⟨-, rfl⟩ | ⟨h, p, hp, rfl | rfl⟩
    · exact hr
    · have hm : [n - 1, p] ∈ treeTo 2 n := mem_tree.2 ⟨by omega, hp⟩
      exact (z3 hm (i3 _ _ hm)).1
    · have hm : [n - 1, p] ∈ treeTo 2 n := mem_tree.2 ⟨by omega, hp⟩
      exact x4 hm (i3 _ _ hm) hrd
  have hs : ∀ i < 2 ^ n, σ i = r := fun i hi => by
    have hi' : i < (L.slots n).length := by rwa [lengthL]
    rw [← slot_val hU (List.getElem?_eq_getElem hi')]
    exact out _ (List.getElem_mem hi')
  have h0 : σ 0 = r := hs 0 (by positivity)
  refine ⟨fun i hi => (hs i hi).trans h0.symm, ?_⟩
  rw [h0]
  rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
  have ht : t < 5 := (List.getElem?_eq_some_iff.1 hx).1
  simp only at hx hc hk
  interval_cases t <;> obtain rfl := Option.some.inj hx
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    subst hk
    exact x0
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact w0.symm.trans x0
    · exact hr
  · cases o <;> simp [INode.side] at hk
    subst hk
    exact x2 hc
  · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hc
    exact z_from hne (t := 3) rfl rfl hc (i3 l p hc) (by simp [INode.side]) o k hk
  · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hc
    cases o <;> simp [INode.side] at hk
    · by_cases h : k = 0
      · subst h; exact (w2 hc).symm.trans (x2 hc)
      · obtain rfl : k = 1 := by omega
        exact (w3 hc).symm.trans (z3 hc (i3 l p hc)).2
    · subst hk
      exact x4 hc (i3 l p hc) hrd

open Classical in
theorem evalL (hd : 0 < d) (hσ : ∀ i < 2 ^ n, σ i < d) :
    (L.expand n).eval (E d) σ = if Same n σ then 1 else 0 := by
  rw [idx_eval (goodL n) _ σ (if Same n σ then ({()} : Finset Unit) else ∅) fun _ => VL (σ 0)]
  · split_ifs with h
    · rw [Finset.sum_singleton, weightL hd (hσ 0 (by positivity))]
    · rw [Finset.sum_empty]
  · intro a ha
    split_ifs at ha with h
    · exact consL hd hσ h
    · simp at ha
  · intro U hU hne
    obtain ⟨h, h'⟩ := onlyL hd hσ hU hne
    exact ⟨(), by rw [if_pos h]; exact Finset.mem_singleton_self _, h'⟩
  · exact fun _ _ _ _ _ => rfl

theorem slotR (n i : ℕ) (hi : i < 2 ^ n) : (R.slots n)[i]? = some ⟨0, [], true, i⟩ := by
  simp [IDiagram.slots, R, upto, hi]

open Classical in
theorem evalR (hd : 0 < d) (hσ : ∀ i < 2 ^ n, σ i < d) :
    (R.expand n).eval (E d) σ = if Same n σ then 1 else 0 := by
  have hc : R.Cons n (E d) σ fun e => σ e.pos := by
    refine ⟨List.ext_getElem (by simp) fun i h1 h2 => ?_, fun w hw => ?_⟩
    · have hi : i < (R.slots n).length := by simpa using h1
      have := slotR n i (by rwa [lengthR] at hi)
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at this
      simp [this]
    · simp [R] at hw
  have hp : 0 < 2 ^ n := by positivity
  rw [idx_eval (goodR n) _ σ ({()} : Finset Unit) fun _ e => σ e.pos, Finset.sum_singleton]
  · split_ifs with h
    · rw [weight_col, show R.nodes.length = 1 from rfl, Finset.prod_range_one]
      show (one.map _).prod = _; rw [prod_one]
      refine z_val rfl (fun _ => rfl) (pow1 (hσ 0 hp)) (by simp) fun o k hk => ?_
      cases o <;> simp [INode.side] at hk
      exact h k hk
    · by_contra hne
      refine h fun i hi => ?_
      exact z_from hne (t := 0) (o' := true) (k' := 0) rfl rfl m1 rfl (by simp [INode.side]) true i
        (by simpa [INode.side] using hi)
  · exact fun _ _ => hc
  · intro U hU _
    refine ⟨(), Finset.mem_singleton_self _, ?_⟩
    rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 1 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t
    obtain rfl := Option.some.inj hx
    rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    exact slot_val hU (slotR n k hk)
  · exact fun _ _ _ _ _ => rfl

end Eval

/-- The Fourier gate and the tree of depth `n` are the spider with `2 ^ n` legs, both divided by
`sqrt d`. -/
theorem famGhz (d : ℕ) (hd : 0 < d) (n : ℕ) :
    DEqual (powE d fun _ _ => 0) (rt d)⁻¹ (L.expand n) (rt d)⁻¹ (R.expand n) := by
  refine idx_dequal (goodL n) (goodR n) ?_ fun σ hσ => ?_
  · rw [List.map_congr_left fun e he => dimL he, List.map_congr_left fun e he => dimR he]
    simp only [List.map_const', lengthL, lengthR]
  have hσ : ∀ i < 2 ^ n, σ i < d := fun i hi => by
    have h := hσ i (by rwa [lengthL])
    rw [dimL (List.getElem_mem _)] at h
    simpa [powE] using h
  have h1 := evalL hd hσ
  have h2 := evalR hd hσ
  unfold E at h1 h2
  rw [h1, h2]

end FamGhz

end ArchytasZX
