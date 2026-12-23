/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.SymLin

/-!
# Networks with their boundary behind two Fourier boxes

`detach n p N`, for a network with boundary labels below `n` and summed labels below `p`, renames
each boundary label `l` to `p + n + l` and joins it to a new boundary label `l` by the Fourier boxes
`F(l, p + l)` and `F(p + l, p + n + l)`. Its entry at `σ` is the entry of `N` at `-σ` modulo `d`
(`eval_detach`).
-/

namespace ArchytasZX
namespace SymLin

open Finset KRec

/-- The first Fourier box at each boundary label. -/
def boxA (n p : ℕ) : List Node := (List.range n).map fun l => ⟨.F, [l], [p + l], 0, 0⟩

/-- The second Fourier box at each boundary label. -/
def boxB (n p : ℕ) : List Node :=
  (List.range n).map fun l => ⟨.F, [p + l], [p + n + l], 0, 0⟩

/-- Boundary labels moved to `p + n, …`, labels from `p` on moved behind them. -/
def lift (n p l : ℕ) : ℕ := if l < n then p + n + l else if l < p then l else l + 2 * n

theorem lift_inj (n p : ℕ) : Function.Injective (lift n p) := fun a b e => by
  unfold lift at e
  split_ifs at e <;> omega

/-- `N` behind two Fourier boxes at each of its boundary labels `0, …, n - 1`. -/
def detach (n p : ℕ) (N : Net) : Net :=
  ⟨boxA n p ++ (boxB n p ++ N.nodes.map (Node.rename (lift n p))),
    N.int.map (lift n p) ++ ((List.range n).map (p + ·) ++ (List.range n).map (p + n + ·)),
    List.range n⟩

/-- `-σ` modulo `d` below `n`, `σ` elsewhere. -/
def neg (d n : ℕ) (σ : ℕ → ℕ) (l : ℕ) : ℕ := if l < n then (d - σ l) % d else σ l

theorem neg_neg (d n : ℕ) (σ : ℕ → ℕ) (h : ∀ l < n, σ l < d) : neg d n (neg d n σ) = σ := by
  funext l
  unfold neg
  split_ifs with hl
  · have := h l hl
    rcases Nat.eq_zero_or_pos (σ l) with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show d - σ l < d by omega), Nat.sub_sub_self this.le,
        Nat.mod_eq_of_lt this]
  · rfl

theorem mem_shift (n s x : ℕ) : x ∈ (List.range n).map (s + ·) ↔ s ≤ x ∧ x < s + n := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, h, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

theorem nodup_shift (n s : ℕ) : ((List.range n).map (s + ·)).Nodup :=
  List.nodup_range.map fun a b h => by simpa using h

theorem prod_boxes (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d) (n p : ℕ) (τ : ℕ → ℕ) :
    prodVal E (boxA n p) τ * prodVal E (boxB n p) τ = (d : ℂ)⁻¹ ^ n *
      om d ^ ((((List.range n).map (p + ·)).map fun u =>
        (τ u : ℤ) * ((τ (u - p) : ℤ) + τ (u + n))).sum + 0) := by
  have hz := om_ne_zero d hd
  have key : ∀ ls : List ℕ,
      (ls.map fun l => fou d (τ l) (τ (p + l))).prod *
        (ls.map fun l => fou d (τ (p + l)) (τ (p + n + l))).prod = (d : ℂ)⁻¹ ^ ls.length *
          om d ^ (ls.map fun l => (τ (p + l) : ℤ) * ((τ l : ℤ) + τ (p + n + l))).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have h2 : fou d (τ l) (τ (p + l)) * fou d (τ (p + l)) (τ (p + n + l)) =
          (d : ℂ)⁻¹ * om d ^ ((τ (p + l) : ℤ) * ((τ l : ℤ) + τ (p + n + l))) := by
        have e : (τ (p + l) : ℤ) * ((τ l : ℤ) + τ (p + n + l)) =
            ((τ l * τ (p + l) + τ (p + l) * τ (p + n + l) : ℕ) : ℤ) := by push_cast; ring
        rw [e, zpow_natCast, pow_add, ← rt_sq d, mul_inv]
        unfold fou
        ring
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      rw [zpow_add₀ hz, pow_succ', mul_mul_mul_comm, h2, ih]
      ring
  have hA : prodVal E (boxA n p) τ = ((List.range n).map fun l => fou d (τ l) (τ (p + l))).prod := by
    unfold prodVal boxA
    rw [List.map_map, ← hE]
    rfl
  have hB : prodVal E (boxB n p) τ =
      ((List.range n).map fun l => fou d (τ (p + l)) (τ (p + n + l))).prod := by
    unfold prodVal boxB
    rw [List.map_map, ← hE]
    rfl
  rw [hA, hB, key, List.length_range, add_zero, List.map_map]
  congr 3
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, Nat.add_sub_cancel_left]
  rw [show p + l + n = p + n + l by omega]

/-- The entry of `detach n p N` is that of `N` at the negated boundary values. -/
theorem eval_detach (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d)
    (hL : ∀ l, labDim E l = d) (n p : ℕ) (hp : n ≤ p)
    (N : Net)
    (hc : ∀ l ∈ labelsOf N.nodes, l ∈ N.int ∨ l < n) (hi : ∀ l ∈ N.int, n ≤ l)
    (σ : ℕ → ℕ) (hσ : ∀ l < n, σ l < d) :
    eval E (detach n p N) σ = eval E N (neg d n σ) := by
  classical
  have hf := lift_inj n p
  set X := (List.range n).map (p + ·)
  set Y := (List.range n).map (p + n + ·)
  set A : (ℕ → ℕ) → ℂ := fun τ => prodVal E (boxA n p) τ * prodVal E (boxB n p) τ
  set P : (ℕ → ℕ) → ℂ := prodVal E (N.nodes.map (Node.rename (lift n p)))
  set G : (ℕ → ℕ) → ℂ := fun τ => eval E N (τ ∘ lift n p)
  have hG : ∀ τ, sumOver (labDim E) (N.int.map (lift n p)) P τ = G τ := fun τ => by
    rw [show P = fun τ => prodVal E N.nodes (τ ∘ lift n p) from
      funext fun τ => prodVal_rename E _ τ N.nodes]
    exact sumOver_map _ _ hf N.int (fun x _ => by rw [hL, hL]) _ τ
  have hN : ∀ τ τ' : ℕ → ℕ, (∀ x < n, τ x = τ' x) → eval E N τ = eval E N τ' := fun τ τ' h =>
    sumOver_ext _ _ _ _ (prodVal_reads E N.nodes) τ τ' fun x hx hn =>
      h x ((hc x hx).resolve_left hn)
  have hGr : Reads Y G := fun τ τ' h => hN _ _ fun x hx =>
    h _ ((mem_shift n (p + n) _).2 (by unfold lift; rw [ite_eq_left hx]; omega))
  have hAr : Reads (List.range n ++ (X ++ Y)) A := by
    intro τ τ' h
    simp only [A]
    rw [prodVal_reads E (boxA n p) τ τ' fun x hx => h x ?_,
      prodVal_reads E (boxB n p) τ τ' fun x hx => h x ?_]
    · simp only [labelsOf, boxB, Node.labels, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨l, hl, rfl⟩, hx⟩ := hx
      rw [List.mem_append, List.mem_append, mem_shift, mem_shift, List.mem_range]
      simp at hx
      omega
    · simp only [labelsOf, boxA, Node.labels, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨l, hl, rfl⟩, hx⟩ := hx
      rw [List.mem_append, List.mem_append, mem_shift, mem_shift, List.mem_range]
      simp at hx
      omega
  have h1 : ∀ τ, sumOver (labDim E) (N.int.map (lift n p)) (fun τ => A τ * P τ) τ =
      A τ * G τ := fun τ => by
    rw [sumOver_const_mul _ _ _ A P hAr (fun x hx hm => ?_), hG]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    have hy := hi y hy
    rw [List.mem_append, List.mem_append, mem_shift, mem_shift, List.mem_range] at hx
    unfold lift at hx
    split_ifs at hx <;> omega
  have h2 : ∀ τ, sumOver (labDim E) X (fun τ => A τ * G τ) τ = G τ * ((d : ℂ)⁻¹ ^ n *
      if ∀ u ∈ X, (d : ℤ) ∣ (τ (u - p) : ℤ) + τ (u + n) then (d : ℂ) ^ n else 0) := fun τ => by
    rw [show (fun τ => A τ * G τ) = fun τ => G τ * A τ from funext fun τ => mul_comm _ _,
      sumOver_const_mul _ X Y G A hGr (fun x hx hm => by
        rw [mem_shift] at hx hm; omega)]
    congr 1
    rw [sumOver_congr _ X A (fun τ' => (d : ℂ)⁻¹ ^ n * om d ^ ((X.map fun u =>
      (τ' u : ℤ) * ((τ (u - p) : ℤ) + τ (u + n))).sum + 0)) τ fun τ' h _ => ?_, ← mul_sumOver,
      sum_char _ d hd (fun u => (τ (u - p) : ℤ) + τ (u + n)) X (nodup_shift _ _)
        (fun u _ => hL u) 0 τ, zpow_zero, one_mul, List.length_map, List.length_range]
    simp only [A]
    rw [prod_boxes E d hd hE n p τ']
    congr 4
    refine List.map_congr_left fun u hu => ?_
    rw [mem_shift] at hu
    rw [h (u - p) (by rw [mem_shift]; omega), h (u + n) (by rw [mem_shift]; omega)]
  set τ0 : ℕ → ℕ := fun x => if p + n ≤ x ∧ x < p + 2 * n then neg d n σ (x - (p + n)) else σ x
  have hneg : ∀ l < n, neg d n σ l < d := fun l hl => by
    simp only [neg, hl, ite_true]; exact Nat.mod_lt _ hd
  have t1 : ∀ l < n, τ0 (p + n + l) = neg d n σ l := fun l hl => by
    simp only [τ0]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hev : eval E (detach n p N) σ =
      sumOver (labDim E) (N.int.map (lift n p) ++ (X ++ Y)) (fun τ => A τ * P τ) σ := by
    unfold eval detach
    congr 1
    funext τ
    rw [prodVal_append, prodVal_append, ← mul_assoc]
  rw [hev, sumOver_perm _ (List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc X Y _)) |>.trans
      (List.perm_append_comm_assoc X Y _)), sumOver_append,
    show sumOver (labDim E) (X ++ N.int.map (lift n p)) (fun τ => A τ * P τ) =
      sumOver (labDim E) X (fun τ => A τ * G τ) from funext fun τ => by
        rw [sumOver_append]; exact sumOver_congr _ _ _ _ _ fun τ' _ _ => h1 τ',
    show sumOver (labDim E) X (fun τ => A τ * G τ) = _ from funext h2,
    sumOver_at _ Y (nodup_shift _ _) _ σ τ0 (fun x hx => ?_) (fun x hx => ?_) (fun τ h3 h4 h5 => ?_)]
  · rw [ite_eq_left fun u hu => ?_, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hd.ne')),
      mul_one]
    · refine hN _ _ fun x hx => ?_
      show τ0 (lift n p x) = _
      unfold lift
      rw [ite_eq_left hx, t1 x hx]
    · rw [mem_shift] at hu
      have hl : u - p < n := by omega
      rw [show u + n = p + n + (u - p) by omega, t1 _ hl]
      have e : τ0 (u - p) = σ (u - p) := by
        simp only [τ0]; rw [ite_eq_right (by omega)]
      rw [e]
      have := hσ _ hl
      simp only [neg, hl, ite_true]
      rw [← Nat.cast_add, Int.natCast_dvd_natCast]
      refine (Nat.dvd_add_right (Nat.dvd_refl d)).1 ?_
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod_left, Nat.add_mod_mod, Nat.add_sub_cancel' this.le, Nat.mod_self]
  · simp only [τ0]
    rw [mem_shift] at hx
    rw [ite_eq_right (by omega)]
  · rw [mem_shift] at hx
    rw [hL, show x = p + n + (x - (p + n)) by omega, t1 _ (by omega)]
    exact hneg _ (by omega)
  · intro x hx
    have hY := h4 x hx
    rw [hL] at hY
    have h6 : ∀ u ∈ X, (d : ℤ) ∣ (τ (u - p) : ℤ) + τ (u + n) := by
      by_contra hne
      rw [ite_eq_right hne, mul_zero, mul_zero] at h5
      exact h5 rfl
    rw [mem_shift] at hx
    have hl : x - (p + n) < n := by omega
    have h7 := h6 (x - n) (by rw [mem_shift]; omega)
    rw [show x - n - p = x - (p + n) by omega, show x - n + n = x by omega,
      h3 (x - (p + n)) (by rw [mem_shift]; omega), ← Nat.cast_add, Int.natCast_dvd_natCast] at h7
    rw [show x = p + n + (x - (p + n)) by omega, t1 _ hl, ← show x = p + n + (x - (p + n)) by omega]
    have := hσ _ hl
    simp only [neg, hl, ite_true]
    obtain ⟨k, hk⟩ := h7
    rcases Nat.eq_zero_or_pos (σ (x - (p + n))) with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      exact Nat.eq_zero_of_dvd_of_lt ⟨k, by omega⟩ hY
    · rw [Nat.mod_eq_of_lt (by omega)]
      have : k = 1 := by
        have h8 : d * k < d * 2 := by omega
        have h9 : d * 0 < d * k := by omega
        have := Nat.lt_of_mul_lt_mul_left h8
        have := Nat.lt_of_mul_lt_mul_left h9
        omega
      subst this
      omega

/-- An equality of the networks behind Fourier boxes gives that of the networks. -/
theorem Equal.of_detach {E : Env} {d : ℕ} (hd : 0 < d) (hE : E.dimv 0 = d)
    (hL : ∀ l, labDim E l = d) {n p q : ℕ} (hp : n ≤ p) (hq : n ≤ q) {s0 s1 : ℂ} {N0 N1 : Net}
    (hb0 : N0.bnd = List.range n) (hb1 : N1.bnd = List.range n)
    (hc0 : ∀ l ∈ labelsOf N0.nodes, l ∈ N0.int ∨ l < n) (hi0 : ∀ l ∈ N0.int, n ≤ l)
    (hc1 : ∀ l ∈ labelsOf N1.nodes, l ∈ N1.int ∨ l < n) (hi1 : ∀ l ∈ N1.int, n ≤ l)
    (h : Equal E s0 (detach n p N0) s1 (detach n q N1)) : Equal E s0 N0 s1 N1 := by
  refine ⟨by rw [hb0, hb1], fun σ hσ => ?_⟩
  have hr : ∀ l < n, σ l < d := fun l hl => by
    have := hσ l (by rw [hb0]; exact List.mem_range.2 hl)
    rwa [hL] at this
  have hn : ∀ l < n, neg d n σ l < d := fun l hl => by
    simp only [neg, hl, ite_true]; exact Nat.mod_lt _ hd
  have := h.2 (neg d n σ) fun l hl => by rw [hL]; exact hn l (List.mem_range.1 hl)
  rwa [eval_detach E d hd hE hL n p hp N0 hc0 hi0 _ hn,
    eval_detach E d hd hE hL n q hq N1 hc1 hi1 _ hn, neg_neg d n σ hr] at this

/-! ## The certificate behind the boxes -/

/-- `lift` in the kernel's operations. -/
noncomputable def liftK (n p l : ℕ) : ℕ :=
  ifK (Nat.blt l n) (Nat.add (Nat.add p n) l) (ifK (Nat.blt l p) l (Nat.add l (Nat.mul 2 n)))

theorem liftK_eq (n p l : ℕ) : liftK n p l = lift n p l := by
  unfold liftK lift
  rw [ifK_eq, ifK_eq]
  by_cases h : l < n
  · rw [ite_eq_left h, show Nat.blt l n = true by simpa [Nat.blt_eq] using h, Bool.cond_true]; rfl
  · rw [ite_eq_right h, show Nat.blt l n = false by
      rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h, Bool.cond_false]
    by_cases h' : l < p
    · rw [ite_eq_left h', show Nat.blt l p = true by simpa [Nat.blt_eq] using h', Bool.cond_true]
    · rw [ite_eq_right h', show Nat.blt l p = false by
        rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h', Bool.cond_false]
      rfl

/-- The node `i` of `detach n p` over the nodes `nd`. -/
noncomputable def dnd (n p : ℕ) (nd : ℕ → Node) (i : ℕ) : Node :=
  ifK (Nat.blt i n) ⟨.F, [i], [Nat.add p i], 0, 0⟩
    (ifK (Nat.blt i (Nat.mul 2 n)) ⟨.F, [Nat.add p (Nat.sub i n)], [Nat.add p i], 0, 0⟩
      (Node.rec (fun k os is dm ph =>
        ⟨k, List.rec [] (fun x _ ih => liftK n p x :: ih) os,
          List.rec [] (fun x _ ih => liftK n p x :: ih) is, dm, ph⟩)
        (nd (Nat.sub i (Nat.mul 2 n)))))

theorem dnd_eq (n p : ℕ) (nd : ℕ → Node) (i : ℕ) : dnd n p nd i =
    if i < n then ⟨.F, [i], [p + i], 0, 0⟩ else
      if i < 2 * n then ⟨.F, [p + (i - n)], [p + i], 0, 0⟩
        else (nd (i - 2 * n)).rename (lift n p) := by
  have hm : ∀ l : List ℕ, (List.rec [] (fun x _ ih => liftK n p x :: ih) l : List ℕ) =
      l.map (lift n p) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, ← ih, ← liftK_eq]
  unfold dnd
  rw [ifK_eq, ifK_eq, show Nat.mul 2 n = 2 * n from rfl]
  by_cases h : i < n
  · rw [ite_eq_left h, show Nat.blt i n = true by simpa [Nat.blt_eq] using h, Bool.cond_true]
    rfl
  · rw [ite_eq_right h, show Nat.blt i n = false by
      rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h, Bool.cond_false]
    by_cases h' : i < 2 * n
    · rw [ite_eq_left h', show Nat.blt i (2 * n) = true by simpa [Nat.blt_eq] using h',
        Bool.cond_true]
      rfl
    · rw [ite_eq_right h', show Nat.blt i (2 * n) = false by
        rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h', Bool.cond_false]
      show _ = (nd (Nat.sub i (2 * n))).rename (lift n p)
      generalize nd (Nat.sub i (2 * n)) = x
      obtain ⟨k, os, is, dm, ph⟩ := x
      simp only [hm, Node.rename]

/-- The certificate `c` over the nodes of `b` behind Fourier boxes. -/
noncomputable def Cert.back (c b : Cert) : Cert := { c with nd := dnd b.nb (b.off + b.W) b.nd }

/-- The sizes of `c` are those of `b` behind Fourier boxes. -/
def Cert.fits (c b : Cert) : Bool :=
  Nat.ble b.nb b.off && (Nat.beq c.nb b.nb && (Nat.beq c.off b.off &&
    (Nat.beq c.m (2 * b.nb + b.m) && Nat.beq c.W (b.W + 2 * b.nb))))

theorem Cert.back_net (c b : Cert) (h : c.fits b = true) :
    (c.back b).net = detach b.nb (b.off + b.W) b.net := by
  simp only [Cert.fits, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr : ∀ a k : ℕ, List.range' a k = (List.range k).map (a + ·) := fun a k => by
    rw [List.range'_eq_map_range]
  unfold Cert.net Cert.back detach
  simp only [h2, h3, h4, h5]
  congr 1
  · rw [two_mul, add_assoc, hr, List.range_add, List.range_add]
    simp only [List.map_append, List.map_map, boxA, boxB, hr]
    refine congrArg₂ _ (List.map_congr_left fun l hl => ?_)
      (congrArg₂ _ (List.map_congr_left fun l hl => ?_) (List.map_congr_left fun l hl => ?_))
    · have := List.mem_range.1 hl
      simp only [Function.comp, dnd_eq, Nat.zero_add]
      rw [ite_eq_left this]
    · have := List.mem_range.1 hl
      simp only [Function.comp, dnd_eq, Nat.zero_add]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, ← add_assoc]
    · simp only [Function.comp, dnd_eq, Nat.zero_add]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show b.nb + (b.nb + l) - 2 * b.nb = l by omega]
  · rw [two_mul, List.range_add, List.range_add]
    simp only [List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun l hl => ?_)
      (congrArg₂ _ (List.map_congr_left fun l _ => ?_) (List.map_congr_left fun l _ => ?_))
    · have := List.mem_range.1 hl
      simp only [Function.comp, lift]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · simp only [Function.comp]; omega
    · simp only [Function.comp]; omega

theorem Cert.back_labs (c b : Cert) (h : c.fits b = true) (hc : (c.back b).OK (c.back b).net) :
    (∀ l ∈ labelsOf b.net.nodes, l ∈ b.net.int ∨ l < b.nb) ∧ ∀ l ∈ b.net.int, b.nb ≤ l := by
  simp only [Cert.fits, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor
  · intro l hl
    obtain ⟨x, hx, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi : i < b.m := by simpa using hi
    have h6 := allR_ok _ _ _ hc.node (2 * b.nb + i) (Nat.zero_le _)
      (by show _ < 0 + c.m; omega)
    have h7 := (Cert.nodeB_ok (c.back b) (fun _ => 0) _ h6).labs (lift b.nb (b.off + b.W) l) (by
      show _ ∈ (dnd b.nb (b.off + b.W) b.nd (2 * b.nb + i)).outs ++
        (dnd b.nb (b.off + b.W) b.nd (2 * b.nb + i)).ins
      rw [dnd_eq, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp only [Node.rename, ← List.map_append]
      exact List.mem_map_of_mem hl)
    have h8 : lift b.nb (b.off + b.W) l < c.nb ∨ (c.off ≤ lift b.nb (b.off + b.W) l ∧
        lift b.nb (b.off + b.W) l < c.off + c.W) := Cert.inL_cases (c.back b) _ h7
    by_cases hn : l < b.nb
    · exact .inr hn
    · unfold lift at h8
      rw [ite_eq_right hn] at h8
      refine .inl (List.mem_map.2 ⟨l - b.off, ?_⟩)
      split_ifs at h8
      · exact ⟨List.mem_range.2 (by omega), by omega⟩
      · omega
  · intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    omega

/-- The networks of `b0` and `b1` are equal when their certified networks behind Fourier boxes
are. -/
theorem equal_back {E : Env} {d : ℕ} (hd : 0 < d) (hE : E.dimv 0 = d) (hL : ∀ l, labDim E l = d)
    {c0 b0 c1 b1 : Cert} {s0 s1 : ℂ} (f0 : c0.fits b0 = true) (f1 : c1.fits b1 = true)
    (hn : b0.nb = b1.nb) (h0 : (c0.back b0).OK (c0.back b0).net)
    (h1 : (c1.back b1).OK (c1.back b1).net)
    (h : Equal E s0 (c0.back b0).net s1 (c1.back b1).net) : Equal E s0 b0.net s1 b1.net := by
  obtain ⟨p0, q0⟩ := Cert.back_labs c0 b0 f0 h0
  obtain ⟨p1, q1⟩ := Cert.back_labs c1 b1 f1 h1
  rw [Cert.back_net c0 b0 f0, Cert.back_net c1 b1 f1, ← hn] at h
  rw [← hn] at p1 q1
  have g0 : b0.nb ≤ b0.off := by
    simp only [Cert.fits, Bool.and_eq_true, Nat.ble_eq] at f0; exact f0.1
  have g1 : b0.nb ≤ b1.off := by
    simp only [Cert.fits, Bool.and_eq_true, Nat.ble_eq] at f1; rw [hn]; exact f1.1
  exact Equal.of_detach hd hE hL (Nat.le_add_right_of_le g0) (Nat.le_add_right_of_le g1) rfl
    (by rw [hn]; rfl) p0 q0 p1 q1 h

end SymLin
end ArchytasZX
