/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FoldFast

/-!
# Networks whose summed labels are all forced

Each label carries an entry of the table `R`: `r + 1` for the boundary label `r`, `0` for the
value `0`. `wit` marks every label that a Z spider ties to a label of smaller depth (table `T`)
or that is the leg of a one-legged phaseless X spider; when the boundary and the marked labels
are all labels, a nonzero product of the nodes has every summed label at its entry
(`side_eval`), and the network is one product, read off node by node by `go`: a power of `√d`,
one Fourier entry per edge, the edges listed as entries of the packed list `PA`, and the
remaining nodes renamed. `equal_collapse` compares two networks through their edge and node lists.
-/

namespace ArchytasZX
namespace Collapse

open DBridge Finset

/-- The value of the label `l` at the boundary values `σ`. -/
def rv (w R : ℕ) (σ : ℕ → ℕ) (l : ℕ) : ℕ :=
  match ent w R l with
  | 0 => 0
  | r + 1 => σ r

/-- The least depth of `ls` and `m`. -/
def minD (c T : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | l :: ls, m => minD c T ls (min m (ent c T l))

theorem minD_mem (c T : ℕ) : ∀ (ls : List ℕ) (m : ℕ),
    minD c T ls m = m ∨ ∃ l ∈ ls, ent c T l = minD c T ls m
  | [], _ => .inl rfl
  | l :: ls, m => by
    simp only [minD]
    rcases minD_mem c T ls (min m (ent c T l)) with h | ⟨x, hx, h⟩
    · rw [h]
      rcases min_choice m (ent c T l) with e | e
      · exact .inl e
      · exact .inr ⟨l, List.mem_cons_self, e.symm⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- `W` with the labels of `ls` deeper than `m`. -/
def deeper (c T m : ℕ) : List ℕ → ℕ → ℕ
  | [], W => W
  | l :: ls, W => if Nat.blt m (ent c T l) then deeper c T m ls (W ||| 2 ^ l) else deeper c T m ls W

theorem deeper_ok (c T m x : ℕ) : ∀ (ls : List ℕ) (W : ℕ), (deeper c T m ls W).testBit x = true →
    W.testBit x = true ∨ x ∈ ls ∧ m < ent c T x
  | [], _, h => .inl h
  | l :: ls, W, h => by
    simp only [deeper] at h
    split_ifs at h with hm
    · rcases deeper_ok c T m x ls _ h with h | h
      · rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr ⟨List.mem_cons_self, by simpa [Nat.blt] using hm⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rcases deeper_ok c T m x ls _ h with h | h
      · exact .inl h
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- `W` with the labels forced at `n`. -/
def wit1 (w R c T z : ℕ) (n : Node) (W : ℕ) : ℕ :=
  match n.kind with
  | .Z =>
    match n.labels with
    | [] => W
    | l :: ls => deeper c T (minD c T ls (ent c T l)) (l :: ls) W
  | .X =>
    match n.labels with
    | [l] => if Nat.beq n.dim 0 && Nat.beq n.ph z && Nat.beq (ent w R l) 0 then W ||| 2 ^ l else W
    | _ => W
  | _ => W

/-- `W` with the labels forced at a node of the list. -/
def wit (w R c T z : ℕ) : List Node → ℕ → ℕ
  | [], W => W
  | n :: ns, W =>
    match wit1 w R c T z n W with
    | 0 => wit w R c T z ns 0
    | m + 1 => wit w R c T z ns (m + 1)

/-- `n` forces its label `l`. -/
def Forces (w R c T z : ℕ) (n : Node) (l : ℕ) : Prop :=
  (n.kind = .Z ∧ l ∈ n.labels ∧ ∃ l' ∈ n.labels, ent c T l' < ent c T l) ∨
    (n.kind = .X ∧ n.dim = 0 ∧ n.ph = z ∧ n.labels = [l] ∧ ent w R l = 0)

theorem wit1_ok (w R c T z x W : ℕ) (n : Node) (h : (wit1 w R c T z n W).testBit x = true) :
    W.testBit x = true ∨ Forces w R c T z n x := by
  unfold wit1 at h
  split at h
  · next hk =>
    split at h
    · exact .inl h
    · next l ls hl =>
      rcases deeper_ok c T _ x _ W h with h | ⟨h1, h2⟩
      · exact .inl h
      · refine .inr (.inl ⟨hk, hl ▸ h1, ?_⟩)
        rcases minD_mem c T ls (ent c T l) with e | ⟨y, hy, e⟩
        · exact ⟨l, hl ▸ List.mem_cons_self, by omega⟩
        · exact ⟨y, hl ▸ List.mem_cons_of_mem _ hy, by omega⟩
  · next hk =>
    split at h
    · next l hl =>
      split_ifs at h with hc
      · rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact .inl h
        · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          exact .inr (.inr ⟨hk, hc.1.1, hc.1.2, hl, hc.2⟩)
      · exact .inl h
    · exact .inl h
  · exact .inl h

theorem wit_ok (w R c T z x : ℕ) : ∀ (ns : List Node) (W : ℕ),
    (wit w R c T z ns W).testBit x = true →
      W.testBit x = true ∨ ∃ n ∈ ns, Forces w R c T z n x
  | [], _, h => .inl h
  | n :: ns, W, h => by
    have h' : (wit w R c T z ns (wit1 w R c T z n W)).testBit x = true := by
      revert h
      simp only [wit]
      generalize wit1 w R c T z n W = m
      cases m <;> exact id
    rcases wit_ok w R c T z x ns _ h' with h | ⟨n', hn, h⟩
    · rcases wit1_ok w R c T z x W n h with h | h
      · exact .inl h
      · exact .inr ⟨n, List.mem_cons_self, h⟩
    · exact .inr ⟨n', List.mem_cons_of_mem _ hn, h⟩

/-! ## Factors -/

/-- A node's factor: `1`, `√d`, `1/√d`, the Fourier entry of an edge, a node over the boundary
labels, or none. -/
inductive Cls
  | one
  | up
  | dn
  | edge (k : ℕ)
  | keep (n : Node)
  | bad

/-- `n` renamed onto the boundary labels when no leg is at `0`. -/
def kp (w R : ℕ) (n : Node) : Cls :=
  if n.labels.all fun l => !Nat.beq (ent w R l) 0 then .keep (n.rename fun l => ent w R l - 1)
  else .bad

/-- `n`'s factor at the entries of its labels. -/
def cls (w R z : ℕ) (n : Node) : Cls :=
  match n.kind with
  | .Z =>
    match n.labels with
    | [] => .bad
    | l :: ls =>
      if Nat.beq n.dim 0 && ls.all fun x => Nat.beq (ent w R x) (ent w R l) then
        if Nat.beq n.ph z then .one
        else match ent w R l with
          | 0 => .bad
          | r + 1 => .keep ⟨.Z, [r], [], 0, n.ph⟩
      else .bad
  | .X =>
    match n.labels with
    | [l] =>
      if Nat.beq n.dim 0 && Nat.beq n.ph z && Nat.beq (ent w R l) 0 then .up else kp w R n
    | _ => kp w R n
  | .F =>
    match n.outs, n.ins with
    | [a], [b] =>
      if Nat.beq n.dim 0 then
        match ent w R a, ent w R b with
        | 0, _ => .dn
        | _ + 1, 0 => .dn
        | p + 1, q + 1 => if Nat.ble p q then .edge (p * 2 ^ w + q) else .edge (q * 2 ^ w + p)
      else kp w R n
    | _, _ => kp w R n
  | _ => kp w R n

/-- The Fourier entry of the edge `k` at `σ`. -/
noncomputable def edgeV (w d : ℕ) (σ : ℕ → ℕ) (k : ℕ) : ℂ := fou d (σ (k / 2 ^ w)) (σ (k % 2 ^ w))

/-- A factor's value; `0` for none. -/
noncomputable def cval (E : Env) (w : ℕ) (σ : ℕ → ℕ) : Cls → ℂ
  | .one => 1
  | .up => rt (E.dimv 0)
  | .dn => (rt (E.dimv 0))⁻¹
  | .edge k => edgeV w (E.dimv 0) σ k
  | .keep n => val E σ n
  | .bad => 0

theorem ent_lt (w R l : ℕ) : ent w R l < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem edge_val (w d p q : ℕ) (σ : ℕ → ℕ) (hq : q < 2 ^ w) :
    edgeV w d σ (p * 2 ^ w + q) = fou d (σ p) (σ q) := by
  have hw : 0 < 2 ^ w := by positivity
  rw [edgeV, Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hq, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem fou_comm (d a b : ℕ) : fou d a b = fou d b a := by simp [fou, Nat.mul_comm]

theorem kp_val (E : Env) (w R : ℕ) (σ : ℕ → ℕ) (n : Node) (h : kp w R n ≠ .bad) :
    val E (rv w R σ) n = cval E w σ (kp w R n) := by
  unfold kp at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [cval, val_rename]
    refine val_reads E n _ _ fun x hx => ?_
    have := List.all_eq_true.1 hc x hx
    simp only [rv, Function.comp]
    rcases hr : ent w R x with _ | r
    · rw [hr] at this; exact absurd this (by decide)
    · rfl
  · exact absurd rfl h

theorem ex_phase0 (φ : ℕ → ℝ) (h : ∀ k, φ k = 0) (k : ℕ) : ex (φ k) = 1 := by simp [ex, h k]

theorem cls_val (E : Env) (w R z : ℕ) (hd : 0 < E.dimv 0) (hz : ∀ k, E.phase z k = 0)
    (σ : ℕ → ℕ) (n : Node) (hr : ∀ l ∈ n.labels, rv w R σ l < E.dimv 0)
    (h : cls w R z n ≠ .bad) : val E (rv w R σ) n = cval E w σ (cls w R z n) := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  unfold cls at h ⊢
  split at h
  · next hk =>
    subst hk
    try simp only at h ⊢
    split at h
    · exact absurd rfl h
    · next l ls hl =>
      split_ifs at h ⊢ with hc hp
      · simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hc hp
        obtain ⟨rfl, hc⟩ := hc
        subst hp
        have hv : ∀ v ∈ (os ++ is).map (rv w R σ), v = rv w R σ l := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
          have hx' : x ∈ l :: ls := hl ▸ hx
          rcases List.mem_cons.1 hx' with rfl | hx'
          · rfl
          · simp only [rv, hc x hx']
        have hm : rv w R σ l ∈ (os ++ is).map (rv w R σ) :=
          List.mem_map_of_mem (show l ∈ os ++ is by rw [show os ++ is = l :: ls from hl]; exact List.mem_cons_self)
        have hlt := hr l (hl ▸ List.mem_cons_self)
        show tZ _ _ (os.map _ ++ is.map _) = 1
        rw [← List.map_append, tZ_at _ _ _ _ hm, ite_eq_left ⟨hlt, hv⟩, ex_phase0 _ hz]
      · simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hc
        obtain ⟨rfl, hc⟩ := hc
        split at h
        · exact absurd rfl h
        · next r he =>
          have hv : ∀ v ∈ (os ++ is).map (rv w R σ), v = rv w R σ l := by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
            have hx' : x ∈ l :: ls := hl ▸ hx
            rcases List.mem_cons.1 hx' with rfl | hx'
            · rfl
            · simp only [rv, hc x hx']
          have hm : rv w R σ l ∈ (os ++ is).map (rv w R σ) :=
            List.mem_map_of_mem (show l ∈ os ++ is by rw [show os ++ is = l :: ls from hl]; exact List.mem_cons_self)
          have hlt := hr l (hl ▸ List.mem_cons_self)
          have hs : rv w R σ l = σ r := by simp only [rv, he]
          show tZ _ _ (os.map _ ++ is.map _) = tZ _ _ [σ r]
          rw [← List.map_append, tZ_at _ _ _ _ hm, ite_eq_left ⟨hlt, hv⟩, hs,
            tZ_at _ _ [σ r] (σ r) (by simp), ite_eq_left ⟨hs ▸ hlt, by simp⟩]
      · exact absurd rfl h
  · next hk =>
    subst hk
    try simp only at h ⊢
    split at h
    · next l hl =>
      split_ifs at h ⊢ with hc
      · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
        have hs : rv w R σ l = 0 := by simp only [rv, hc]
        have hlen : (os.map (rv w R σ)).length + (is.map (rv w R σ)).length = 1 := by
          simpa using congrArg List.length (show os ++ is = [l] from hl)
        have hall : ∀ x ∈ os ++ is, rv w R σ x = 0 := by
          intro x hx
          rw [show os ++ is = [l] from hl, List.mem_singleton] at hx
          rw [hx, hs]
        have hso : (os.map (rv w R σ)).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hall y (List.mem_append_left _ hy)
        have hsi : (is.map (rv w R σ)).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hall y (List.mem_append_right _ hy)
        show tX _ _ _ _ = rt _
        rw [tX_flat _ hd _ fun k _ => ex_phase0 _ hz k, hlen, hso, hsi, ite_eq_left rfl, pow_one,
          ← rt_sq, ← mul_assoc, inv_mul_cancel₀ (rt_ne _ hd), one_mul]
      · exact kp_val E w R σ _ h
    · exact kp_val E w R σ _ h
  · next hk =>
    subst hk
    try simp only at h ⊢
    split at h
    · next a b =>
      split_ifs at h ⊢ with hc
      · simp only [Nat.beq_eq] at hc
        subst hc
        show fou _ (rv w R σ a) (rv w R σ b) = _
        rcases ha : ent w R a with _ | p
        · simp [rv, ha, cval, fou, rt]
        · rcases hb : ent w R b with _ | q
          · simp [rv, ha, hb, cval, fou, rt]
          · have h1 := ent_lt w R a
            have h2 := ent_lt w R b
            simp only
            split_ifs
            · simp only [cval, rv, ha, hb]
              rw [edge_val _ _ _ _ _ (by omega)]
            · simp only [cval, rv, ha, hb]
              rw [edge_val _ _ _ _ _ (by omega), fou_comm]
      · exact kp_val E w R σ _ h
    · exact kp_val E w R σ _ h
  · exact kp_val E w R σ _ h

/-- The nodes' factors are `u` times `√d`, `v` times `1/√d`, the edges at the positions `q` of `PA`
and the nodes `ks`. -/
def go (w R z b PA : ℕ) : List Node → List ℕ → List Node → ℕ → ℕ → Bool
  | [], q, ks, u, v => q.isEmpty && ks.isEmpty && Nat.beq u 0 && Nat.beq v 0
  | n :: ns, q, ks, u, v =>
    match cls w R z n with
    | .one => go w R z b PA ns q ks u v
    | .up => match u with
      | 0 => false
      | u' + 1 => go w R z b PA ns q ks u' v
    | .dn => match v with
      | 0 => false
      | v' + 1 => go w R z b PA ns q ks u v'
    | .edge k => match q with
      | [] => false
      | i :: q' => Nat.beq (ent b PA i) k && go w R z b PA ns q' ks u v
    | .keep n' => match ks with
      | [] => false
      | m :: ks' => decide (n' = m) && go w R z b PA ns q ks' u v
    | .bad => false

theorem go_ok (E : Env) (w R z b PA : ℕ) (hd : 0 < E.dimv 0) (hz : ∀ k, E.phase z k = 0)
    (σ : ℕ → ℕ) : ∀ (ns : List Node) (q : List ℕ) (ks : List Node) (u v : ℕ),
    (∀ n ∈ ns, ∀ l ∈ n.labels, rv w R σ l < E.dimv 0) → go w R z b PA ns q ks u v = true →
      prodVal E ns (rv w R σ) = rt (E.dimv 0) ^ u * (rt (E.dimv 0))⁻¹ ^ v *
        ((q.map fun i => edgeV w (E.dimv 0) σ (ent b PA i)).prod * prodVal E ks σ)
  | [], q, ks, u, v, _, h => by
    simp only [go, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    simp [prodVal]
  | n :: ns, q, ks, u, v, hr, h => by
    have hv := cls_val E w R z hd hz σ n (hr n List.mem_cons_self)
    have ih := fun q ks u v => go_ok E w R z b PA hd hz σ ns q ks u v
      fun n hn => hr n (List.mem_cons_of_mem _ hn)
    have hp : prodVal E (n :: ns) (rv w R σ) =
        val E (rv w R σ) n * prodVal E ns (rv w R σ) := by simp [prodVal]
    rw [hp]
    unfold go at h
    split at h
    · next hc => rw [hv (by simp [hc]), hc, ih _ _ _ _ h]; simp [cval]
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · rw [hv (by simp [hc]), hc, ih _ _ _ _ h]; simp only [cval, Nat.succ_eq_add_one, pow_succ]; ring
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · rw [hv (by simp [hc]), hc, ih _ _ _ _ h]; simp only [cval, Nat.succ_eq_add_one, pow_succ]; ring
    · next k hc =>
      split at h
      · exact absurd h (by simp)
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h
        rw [hv (by simp [hc]), hc, ih _ _ _ _ h.2, List.map_cons, List.prod_cons, h.1]
        simp only [cval]; ring
    · next n' hc =>
      split at h
      · exact absurd h (by simp)
      · next m ks' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [hv (by simp [hc]), hc, ih _ _ _ _ h.2, h.1]
        simp only [cval, prodVal, List.map_cons, List.prod_cons]; ring
    · exact absurd h (by simp)

/-! ## The sum -/

/-- A sum with every nonzero term at `v` on the summed labels is that term. -/
theorem sumOver_forced (D : ℕ → ℕ) (f : (ℕ → ℕ) → ℂ) (v : ℕ → ℕ) : ∀ (ls : List ℕ), ls.Nodup →
    (∀ l ∈ ls, v l < D l) → ∀ σ : ℕ → ℕ,
    (∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ ≠ 0 → ∀ l ∈ ls, τ l = v l) →
    sumOver D ls f σ = f fun x => if x ∈ ls then v x else σ x
  | [], _, _, σ, _ => by simp [sumOver]
  | l :: ls, hn, hv, σ, h => by
    obtain ⟨hl, hn'⟩ := List.nodup_cons.1 hn
    have hup : ∀ j < D l, ∀ τ, (∀ x ∉ ls, τ x = Function.update σ l j x) →
        (∀ x ∈ ls, τ x < D x) → f τ ≠ 0 → ∀ x ∈ l :: ls, τ x = v x := by
      intro j hj τ h1 h2 h3
      refine h τ (fun x hx => ?_) (fun x hx => ?_) h3
      · rw [h1 x fun e => hx (List.mem_cons_of_mem _ e),
          Function.update_of_ne fun e => hx (by rw [e]; exact List.mem_cons_self)]
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [h1 x hl, Function.update_self]; exact hj
        · exact h2 x hx
    simp only [sumOver]
    rw [Finset.sum_eq_single (v l)]
    · rw [sumOver_forced D f v ls hn' (fun x hx => hv x (List.mem_cons_of_mem _ hx)) _
        fun τ h1 h2 h3 x hx =>
          hup _ (hv l List.mem_cons_self) τ h1 h2 h3 x (List.mem_cons_of_mem _ hx)]
      congr 1
      funext x
      by_cases hx : x = l
      · subst hx; simp [hl]
      · simp [hx]
    · intro j hj hne
      have h0 : sumOver D ls f (Function.update σ l j) =
          sumOver D ls (fun _ => 0) (Function.update σ l j) := by
        refine sumOver_congr _ _ _ _ _ fun τ h1 h2 => ?_
        by_contra h3
        have := hup j (Finset.mem_range.1 hj) τ h1 h2 h3 l List.mem_cons_self
        rw [h1 l hl, Function.update_self] at this
        exact hne this
      rw [h0]
      have := mul_sumOver D 0 ls (fun _ => 0) (Function.update σ l j)
      simpa using this.symm
    · intro hx
      exact absurd (Finset.mem_range.2 (hv l List.mem_cons_self)) hx

/-- Every node read by `go` has a factor. -/
theorem go_ne {w R z b PA : ℕ} : ∀ (ns : List Node) (q : List ℕ) (ks : List Node) (u v : ℕ),
    go w R z b PA ns q ks u v = true → ∀ n ∈ ns, cls w R z n ≠ .bad
  | [], _, _, _, _, _, _, hn => absurd hn (by simp)
  | m :: ns, q, ks, u, v, h, n, hn => by
    unfold go at h
    have tl : ∀ {q ks u v}, go w R z b PA ns q ks u v = true → cls w R z m ≠ .bad →
        cls w R z n ≠ .bad := fun h' hm => by
      rcases List.mem_cons.1 hn with e | hn
      · rw [e]; exact hm
      · exact go_ne ns _ _ _ _ h' n hn
    split at h
    · next hc => exact tl h (by simp [hc])
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · exact tl h (by simp [hc])
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · exact tl h (by simp [hc])
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · exact tl ((Bool.and_eq_true _ _).mp h).2 (by simp [hc])
    · next hc =>
      split at h
      · exact absurd h (by simp)
      · exact tl ((Bool.and_eq_true _ _).mp h).2 (by simp [hc])
    · exact absurd h (by simp)

/-- A Z spider with a factor has its labels at one entry. -/
theorem cls_Z {w R z : ℕ} {n : Node} (hk : n.kind = .Z) (h : cls w R z n ≠ .bad) (l l' : ℕ)
    (hl : l ∈ n.labels) (hl' : l' ∈ n.labels) : ent w R l = ent w R l' := by
  unfold cls at h
  rw [hk] at h
  simp only at h
  split at h
  · exact absurd rfl h
  · next a ls he =>
    split_ifs at h with hc
    all_goals first
      | exact absurd rfl h
      | (simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hc
         have ha : ∀ x ∈ n.labels, ent w R x = ent w R a := by
           intro x hx
           rw [he] at hx
           rcases List.mem_cons.1 hx with rfl | hx
           · rfl
           · exact hc.2 x hx
         rw [ha l hl, ha l' hl'])

/-- Every check of one network. -/
def side (w R c T W nb off m z b PA : ℕ) (N : Net) (q : List ℕ) (ks : List Node) (u v : ℕ) : Bool :=
  N.bnd == List.range nb && (List.range nb).all (fun i => Nat.beq (ent w R i) (i + 1)) &&
    N.int == (List.range m).map (off + ·) &&
    N.int.all (fun l => Nat.ble nb l && Nat.ble (ent w R l) nb && W.testBit l) &&
    Nat.beq (wit w R c T z N.nodes 0) W && (Nat.beq (W % 2 ^ off) 0 && Nat.blt W (2 ^ (off + m))) &&
    N.nodes.all (fun n => n.labels.all fun l =>
      (Nat.blt l nb || W.testBit l) && Nat.ble (ent w R l) nb) &&
    go w R z b PA N.nodes q ks u v

/-- A Z spider's nonzero entry has its labels at one value. -/
theorem val_Z_ne (E : Env) (τ : ℕ → ℕ) (n : Node) (hk : n.kind = .Z) (h : val E τ n ≠ 0)
    (l l' : ℕ) (hl : l ∈ n.labels) (hl' : l' ∈ n.labels) : τ l = τ l' := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  simp only at hk; subst hk
  have hm : τ l' ∈ (os ++ is).map τ := List.mem_map_of_mem hl'
  change tZ _ _ (os.map τ ++ is.map τ) ≠ 0 at h
  rw [← List.map_append, tZ_at _ _ _ _ hm] at h
  split_ifs at h with hc
  · exact hc.2 _ (List.mem_map_of_mem hl)
  · exact absurd rfl h

/-- A one-legged phaseless X spider's nonzero entry has its label at `0`. -/
theorem val_X_ne (E : Env) (hd : 0 < E.dimv 0) (z : ℕ) (hz : ∀ k, E.phase z k = 0) (τ : ℕ → ℕ)
    (n : Node) (hk : n.kind = .X) (hdm : n.dim = 0) (hp : n.ph = z) (l : ℕ) (hl : n.labels = [l])
    (hr : τ l < E.dimv 0) (h : val E τ n ≠ 0) : τ l = 0 := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  simp only at hk hdm hp; subst hk hdm hp
  change tX _ _ (os.map τ) (is.map τ) ≠ 0 at h
  rw [tX_flat _ hd _ fun k _ => ex_phase0 _ hz k] at h
  have hs : (os.map τ).sum % E.dimv 0 = (is.map τ).sum % E.dimv 0 := by
    by_contra hs
    rw [ite_eq_right hs, mul_zero] at h
    exact h rfl
  rcases os with _ | ⟨o, os⟩
  · simp only [Node.labels, List.nil_append] at hl
    subst hl
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.add_zero,
      Nat.zero_mod, Nat.mod_eq_of_lt hr] at hs
    exact hs.symm
  · simp only [Node.labels, List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    simpa [Nat.mod_eq_of_lt hr] using hs

theorem side_eval (E : Env) (hd : 0 < E.dimv 0) (hL : E.labs.all (fun p => p.2 == 0) = true)
    {w R c T W nb off m z b PA : ℕ} (hz : ∀ k, E.phase z k = 0) {N : Net} {q : List ℕ} {ks : List Node}
    {u v : ℕ} (h : side w R c T W nb off m z b PA N q ks u v = true) (σ : ℕ → ℕ)
    (hσ : InRange E N.bnd σ) :
    eval E N σ = rt (E.dimv 0) ^ u * (rt (E.dimv 0))⁻¹ ^ v *
      ((q.map fun i => edgeV w (E.dimv 0) σ (ent b PA i)).prod * prodVal E ks σ) := by
  simp only [side, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.beq_eq, List.mem_range,
    Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, hR⟩, hnd⟩, hint⟩, hW⟩, hWI⟩, hlab⟩, hgo⟩ := h
  have hD : ∀ l, labDim E l = E.dimv 0 := by
    intro l
    unfold labDim
    cases hl : E.labs.lookup l with
    | none => rfl
    | some x =>
      have : ∀ L : List (ℕ × ℕ), L.lookup l = some x → (l, x) ∈ L := by
        intro L
        induction L with
        | nil => simp
        | cons p L ih =>
          intro h
          rw [List.lookup_cons] at h
          split at h
          · next e =>
            simp only [beq_iff_eq] at e
            simp only [Option.some.injEq] at h
            exact List.mem_cons.2 (.inl (by rw [e, ← h]))
          · exact List.mem_cons_of_mem _ (ih h)
      have h0 := List.all_eq_true.1 hL _ (this _ hl)
      simp only [beq_iff_eq] at h0
      simp [h0]
  have hσ' : ∀ r < nb, σ r < E.dimv 0 := fun r hr => by
    have := hσ r (by rw [hb]; exact List.mem_range.2 hr)
    rwa [hD] at this
  have hrv : ∀ l, ent w R l ≤ nb → rv w R σ l < E.dimv 0 := by
    intro l hl
    unfold rv
    split
    · exact hd
    · next r hr => exact hσ' r (by omega)
  have hrb : ∀ r < nb, rv w R σ r = σ r := fun r hr => by
    unfold rv; rw [hR r hr]
  have hwit : ∀ l, W.testBit l = true → ∃ n ∈ N.nodes, Forces w R c T z n l := fun l hl => by
    rcases wit_ok w R c T z l N.nodes 0 (by rw [hW]; exact hl) with h | h
    · simp at h
    · exact h
  have hmem : ∀ l, W.testBit l = true → l ∈ N.int := fun l hl => by
    have h1 : off ≤ l := by
      by_contra hlt
      have := Nat.testBit_mod_two_pow W off l
      rw [hWI.1, hl] at this
      simp [Nat.lt_of_not_le hlt] at this
    have h2 : l < off + m := by
      by_contra hge
      have hW2 : W < 2 ^ (off + m) := by simpa [Nat.blt] using hWI.2
      rw [Nat.testBit_lt_two_pow (hW2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at hl
      simp at hl
    rw [hnd]
    exact List.mem_map.2 ⟨l - off, List.mem_range.2 (by omega), by omega⟩
  have hnd' : N.int.Nodup := by
    rw [hnd]; exact List.nodup_range.map fun _ _ e => by simpa using e
  unfold eval
  rw [sumOver_forced _ _ (rv w R σ) N.int hnd'
    (fun l hl => by rw [hD]; exact hrv l (hint l hl).1.2) σ ?_]
  · rw [← go_ok E w R z b PA hd hz σ N.nodes q ks u v
      (fun n hn l hl => hrv l (hlab n hn l hl).2) hgo]
    refine prodVal_reads E N.nodes _ _ fun x hx => ?_
    obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 hx
    split_ifs with hi
    · rfl
    · have hxb : x < nb := by
        rcases (hlab n hn x hx).1 with h | h
        · simpa [Nat.blt] using h
        · exact absurd (hmem x h) hi
      exact (hrb x hxb).symm
  · intro τ h1 h2 h3
    have hval : ∀ n ∈ N.nodes, val E τ n ≠ 0 := fun n hn h0 =>
      h3 (List.prod_eq_zero (List.mem_map.2 ⟨n, hn, h0⟩))
    have hτb : ∀ x < nb, τ x = rv w R σ x := fun x hx => by
      rw [hrb x hx]
      exact h1 x fun hi => absurd (hint x hi).1.1 (by omega)
    have key : ∀ m l, W.testBit l = true → ent c T l = m → τ l = rv w R σ l := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro l hl hm
        obtain ⟨n, hn, hf⟩ := hwit l hl
        rcases hf with ⟨hk, hln, l', hl', hlt⟩ | ⟨hk, hdm, hp, hln, he⟩
        · have hl0 : τ l' = rv w R σ l' := by
            rcases (hlab n hn l' hl').1 with h | h
            · exact hτb l' (by simpa [Nat.blt] using h)
            · exact ih _ (hm ▸ hlt) l' h rfl
          have hcl : cls w R z n ≠ .bad := go_ne N.nodes q ks u v hgo n hn
          rw [val_Z_ne E τ n hk (hval n hn) l l' hln hl', hl0]
          simp only [rv, cls_Z hk hcl l l' hln hl']
        · have hr : τ l < E.dimv 0 := by rw [← hD l]; exact h2 l (hmem l hl)
          rw [val_X_ne E hd z hz τ n hk hdm hp l hln hr (hval n hn)]
          simp only [rv, he]
    exact fun l hl => key _ l (hint l hl).2 rfl

/-- Equality of two networks whose factors agree: the edges of the second are a permutation of the
first's, the other nodes too, and the scalars and powers of `√d` match. -/
theorem equal_collapse (E : Env) (hd : 0 < E.dimv 0) (hL : E.labs.all (fun p => p.2 == 0) = true)
    {w R₀ R₁ c T₀ T₁ W₀ W₁ nb o₀ m₀ o₁ m₁ z b PA : ℕ} (hz : ∀ k, E.phase z k = 0) {N₀ N₁ : Net}
    {q₀ q₁ : List ℕ} {ks₀ ks₁ : List Node} {u₀ v₀ u₁ v₁ : ℕ} {s₀ s₁ : ℂ}
    (h₀ : side w R₀ c T₀ W₀ nb o₀ m₀ z b PA N₀ q₀ ks₀ u₀ v₀ = true)
    (h₁ : side w R₁ c T₁ W₁ nb o₁ m₁ z b PA N₁ q₁ ks₁ u₁ v₁ = true)
    (hq : permM q₀ q₁ = true) (hk : ks₀.isPerm ks₁ = true)
    (hs : s₀ * rt (E.dimv 0) ^ (u₀ + v₁) = s₁ * rt (E.dimv 0) ^ (u₁ + v₀)) :
    Equal E s₀ N₀ s₁ N₁ := by
  have hb : N₀.bnd = N₁.bnd := by
    have a := h₀
    have b := h₁
    simp only [side, Bool.and_eq_true, beq_iff_eq] at a b
    rw [a.1.1.1.1.1.1.1, b.1.1.1.1.1.1.1]
  refine ⟨.of_eq hb, fun σ hσ => ?_⟩
  rw [side_eval E hd hL hz h₀ σ hσ, side_eval E hd hL hz h₁ σ (hb ▸ hσ)]
  have e1 := ((permM_ok hq).map fun i => edgeV w (E.dimv 0) σ (ent b PA i)).prod_eq
  have e2 : prodVal E ks₀ σ = prodVal E ks₁ σ :=
    ((List.isPerm_iff.1 hk).map (val E σ)).prod_eq
  rw [e1, e2]
  have hr := rt_ne _ hd
  have key : s₀ * (rt (E.dimv 0) ^ u₀ * (rt (E.dimv 0))⁻¹ ^ v₀) =
      s₁ * (rt (E.dimv 0) ^ u₁ * (rt (E.dimv 0))⁻¹ ^ v₁) := by
    simp only [inv_pow]
    field_simp
    rw [pow_add, pow_add] at hs
    linear_combination hs
  rw [← mul_assoc, ← mul_assoc s₁, key]

/-- The scalars of `equal_collapse` when the first side has `2 f` more factors `√d`. -/
theorem scal_up {d a b f : ℕ} {s₀ s₁ : ℂ} (hab : a = b + 2 * f) (h : s₀ * (d : ℂ) ^ f = s₁) :
    s₀ * rt d ^ a = s₁ * rt d ^ b := by
  rw [hab, pow_add, pow_mul, rt_sq', ← h]; ring

/-- The scalars of `equal_collapse` when the second side has `2 f` more factors `√d`. -/
theorem scal_dn {d a b f : ℕ} {s₀ s₁ : ℂ} (hab : b = a + 2 * f) (h : s₁ * (d : ℂ) ^ f = s₀) :
    s₀ * rt d ^ a = s₁ * rt d ^ b :=
  (scal_up hab h).symm

end Collapse
end ArchytasZX
