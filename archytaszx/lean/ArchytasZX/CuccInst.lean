/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.CuccSpec
import ArchytasZX.NetRelabel

/-!
# Cuccaro instances from the chain

`cb n`: the chain of `n` cells with `|0⟩` on its carry-in and its identity base wire contracted
(label `1` renamed to `0`). `eval_cb`: its closed form.

`eval_match`: a network `M` whose nodes are, entry by entry, the nodes of `N` (taken in the order
`idx`) relabelled by an injective `f`, under phase tables `T`, `T'`, and whose summed labels are a
permutation of `N`'s relabelled, evaluates as `N` at `σ ∘ f`.
-/

namespace ArchytasZX.CuccInst

open ArchytasZX ArchytasZX.CuccChain ArchytasZX.CuccSpec Finset

/-- A node with its dimension value and phase table. -/
def nrm (D : ℕ → ℕ) (T : ℕ → List ℕ) (n : Node) : Kind × List ℕ × List ℕ × ℕ × List ℕ :=
  (n.kind, n.outs, n.ins, D n.dim, T n.ph)

theorem val_nrm (E E' : Env) (T T' : ℕ → List ℕ) (a b : Node)
    (hT : E.phase a.ph = phF (T a.ph)) (hT' : E'.phase b.ph = phF (T' b.ph))
    (ha : a.plainKind = true)
    (h : nrm E.dimv T a = nrm E'.dimv T' b) (σ : ℕ → ℕ) : val E σ a = val E' σ b := by
  obtain ⟨k, os, is, dm, ph⟩ := a
  obtain ⟨k', os', is', dm', ph'⟩ := b
  simp only [nrm, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hd, hp⟩ := h
  have hph : E.phase ph = E'.phase ph' := by rw [hT, hT', hp]
  have hk4 : k = .Z ∨ k = .X ∨ k = .F ∨ k = .I := by
    cases k <;> simp [Node.plainKind] at ha ⊢
  rcases hk4 with rfl | rfl | rfl | rfl <;> simp only [val, hd, hph] <;>
    (generalize List.map σ os = a; generalize List.map σ is = b
     rcases a with _ | ⟨o, _ | ⟨o', a⟩⟩ <;> rcases b with _ | ⟨i, _ | ⟨i', b⟩⟩ <;> rfl)

theorem prod_match (E E' : Env) (T T' : ℕ → List ℕ) (σ : ℕ → ℕ) :
    ∀ A B : List Node, (∀ a ∈ A, E.phase a.ph = phF (T a.ph)) →
      (∀ b ∈ B, E'.phase b.ph = phF (T' b.ph)) →
      A.all Node.plainKind = true → A.map (nrm E.dimv T) = B.map (nrm E'.dimv T') →
      prodVal E A σ = prodVal E' B σ
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a :: A, b :: B, hA, hB, hp, h => by
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons, List.cons.injEq] at hp h
    have e := val_nrm E E' T T' a b (hA a List.mem_cons_self) (hB b List.mem_cons_self) hp.1 h.1 σ
    have r := prod_match E E' T T' σ A B (fun x hx => hA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hp.2 h.2
    simp only [prodVal, List.map_cons, List.prod_cons] at r ⊢
    rw [e, r]

theorem perm_getD {α : Type} (l : List α) (d : α) (idx : List ℕ) (h : idx.Perm (List.range l.length)) :
    (idx.map fun i => l.getD i d).Perm l := by
  have hl : (List.range l.length).map (fun i => l.getD i d) = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  calc (idx.map fun i => l.getD i d).Perm ((List.range l.length).map fun i => l.getD i d) :=
        h.map _
    _ = l := hl

theorem prodVal_perm (E : Env) {A B : List Node} (h : A.Perm B) (σ : ℕ → ℕ) :
    prodVal E A σ = prodVal E B σ := by
  unfold prodVal; exact (h.map _).prod_eq

theorem mem_of_lookup {l : List (ℕ × ℕ)} {x v : ℕ} (h : l.lookup x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : x = a
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp [h]
    · simp only [List.lookup, beq_false_of_ne hx] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A table function: `x` to its entry, other labels shifted past `B`. -/
def tabF (tbl : List (ℕ × ℕ)) (B x : ℕ) : ℕ := (tbl.lookup x).getD (x + B)

theorem tabF_inj (tbl : List (ℕ × ℕ)) (B : ℕ) (hk : (tbl.map Prod.fst).Nodup)
    (hv : (tbl.map Prod.snd).Nodup) (hb : ∀ p ∈ tbl, p.2 < B) : Function.Injective (tabF tbl B) := by
  have look : ∀ x, (∃ v, tbl.lookup x = some v ∧ (x, v) ∈ tbl) ∨ tbl.lookup x = none := by
    intro x
    cases h : tbl.lookup x with
    | none => exact Or.inr rfl
    | some v => exact Or.inl ⟨v, rfl, mem_of_lookup h⟩
  intro x y hxy
  simp only [tabF] at hxy
  rcases look x with ⟨v, hv1, hv2⟩ | hn1 <;> rcases look y with ⟨w, hw1, hw2⟩ | hn2
  · rw [hv1, hw1] at hxy
    simp only [Option.getD_some] at hxy
    subst hxy
    have := List.inj_on_of_nodup_map hv hv2 hw2 rfl
    simpa using this
  · rw [hv1, hn2] at hxy
    have := hb _ hv2; simp at hxy; omega
  · rw [hn1, hw1] at hxy
    have := hb _ hw2; simp at hxy; omega
  · rw [hn1, hn2] at hxy
    simpa using hxy

theorem sumOver_fsum (D : ℕ → ℕ) (m : ℕ) (F : ℕ → (ℕ → ℕ) → ℂ) :
    ∀ (ls : List ℕ) (σ : ℕ → ℕ),
      ∑ j ∈ range m, sumOver D ls (F j) σ = sumOver D ls (fun ρ => ∑ j ∈ range m, F j ρ) σ
  | [], _ => rfl
  | l :: ls, σ => by
    simp only [sumOver]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sumOver_fsum D m F ls _

/-- Contracting a two-dimensional identity wire from summed `b` to summed `a`. -/
theorem sum_wire (D : ℕ → ℕ) (rest S : List ℕ) (P : (ℕ → ℕ) → ℂ) (hP : Reads S P) (a b : ℕ)
    (hab : a ≠ b) (ha : a ∈ rest) (hb : b ∉ rest) (hDa : D a = 2) (τ : ℕ → ℕ) :
    ∑ j ∈ range 2, sumOver D rest (fun ρ => P ρ * tI 2 (ρ b) (ρ a)) (Function.update τ b j) =
      sumOver D rest (fun ρ => P (Function.update ρ b (ρ a))) τ := by
  let H : ℕ → (ℕ → ℕ) → ℂ := fun j ρ => (if ρ a = j then 1 else 0) * P (Function.update ρ b j)
  have h1 : ∀ j ∈ range 2, sumOver D rest (fun ρ => P ρ * tI 2 (ρ b) (ρ a))
      (Function.update τ b j) = sumOver D rest (H j) τ := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [sumOver_congr D rest _ (H j) _ fun ρ hρ _ => by
      have hρb : ρ b = j := by rw [hρ b hb, Function.update_self]
      have hu : Function.update ρ b j = ρ := by rw [← hρb]; exact Function.update_eq_self b ρ
      simp only [H, hu, tI, hρb]
      by_cases h : ρ a = j
      · simp [h, hj]
      · simp [h, Ne.symm h]]
    refine sumOver_ext D rest (a :: S.filter (· ≠ b)) (H j) ?_ _ _ fun x hx _ => ?_
    · intro ρ ρ' hρ
      simp only [H]
      rw [hρ a List.mem_cons_self]
      congr 1
      refine hP _ _ fun x hx => ?_
      by_cases hxb : x = b
      · subst hxb; simp
      · rw [Function.update_of_ne hxb, Function.update_of_ne hxb]
        exact hρ x (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hx, by simpa using hxb⟩))
    · have : x ≠ b := by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hab
        · simpa using (List.mem_filter.1 hx).2
      exact Function.update_of_ne this _ _
  rw [Finset.sum_congr rfl h1, sumOver_fsum]
  refine sumOver_congr D rest _ _ τ fun ρ _ hr => ?_
  have hlt : ρ a < 2 := hDa ▸ hr a ha
  simp only [H]
  rw [Finset.sum_eq_single (ρ a) (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (Finset.mem_range.2 hlt) h)]
  simp

/-- Label `1` to `0`. -/
def rr (x : ℕ) : ℕ := if x = 1 then 0 else x

/-- The chain of `n` cells with `|0⟩` on its carry-in and its identity base contracted. -/
def cb (n : ℕ) : Net :=
  ⟨⟨.X, [n * 68], [], 1, 0⟩ :: ((ch n).nodes.dropLast).map (Node.rename rr),
    n * 68 :: (ch n).int.erase 1, (ch n).bnd⟩

/-- The finite side conditions of `eval_cb` at `n`. -/
def cbOK (n : ℕ) : Bool :=
  decide ((ch n).nodes.getLast? = some ⟨.I, [1], [0], 1, 0⟩) && decide (0 ∈ (ch n).int) &&
    decide (1 ∈ (ch n).int) && decide ((ch n).int.Nodup) && decide (n * 68 ∉ (ch n).int)

theorem phi0 : E2.phase 0 = fun _ => 0 := by
  funext v; simp [E2, phF, cellT]

theorem eval_cb (n : ℕ) (hn : 1 ≤ n) (hok : cbOK n = true) (τ : ℕ → ℕ)
    (hz' : τ (n * 68 + 1) < 2)
    (hd : ∀ j < n, τ (ai j) < 2 ∧ τ (ao j) < 2 ∧ τ (bi j) < 2 ∧ τ (bo j) < 2) :
    eval E2 (cb n) τ = rt 2 * (K ^ n * (if τ (n * 68 + 1) = 0 ∧ (∀ j < n, τ (ao j) = τ (ai j)) ∧
      digVal 2 (fun j => τ (bo j)) n =
        (digVal 2 (fun j => τ (ai j)) n + digVal 2 (fun j => τ (bi j)) n) % 2 ^ n
      then 1 else 0)) := by
  simp only [cbOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hlast, h0⟩, h1⟩, hnd⟩, hzin⟩ := hok
  set pre := (ch n).nodes.dropLast
  have hsplit : (ch n).nodes = pre ++ [⟨.I, [1], [0], 1, 0⟩] := by
    rw [← List.dropLast_append_getLast? _ hlast]
  set L' := (ch n).int.erase 1
  have h1L : 1 ∉ L' := hnd.not_mem_erase
  have h0L : 0 ∈ L' := (List.mem_erase_of_ne (by norm_num)).2 h0
  have hzL : n * 68 ∉ L' := fun h => hzin (List.mem_of_mem_erase h)
  have hch : ∀ ρ, eval E2 (ch n) ρ = sumOver (labDim E2) L' (prodVal E2
      (pre.map (Node.rename rr))) ρ := by
    intro ρ
    unfold eval
    rw [sumOver_perm _ (List.perm_cons_erase h1) _ ρ, hsplit]
    simp only [sumOver]
    rw [show labDim E2 1 = 2 from rfl]
    have := sum_wire (labDim E2) L' (labelsOf pre) (prodVal E2 pre) (prodVal_reads E2 pre) 0 1
      (by norm_num) h0L h1L rfl ρ
    have hP : prodVal E2 (pre ++ [⟨.I, [1], [0], 1, 0⟩]) =
        fun ξ => prodVal E2 pre ξ * tI 2 (ξ 1) (ξ 0) := funext fun ξ => by
      rw [prodVal_append]
      simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [hP, this]
    refine sumOver_congr _ _ _ _ _ fun ξ _ _ => ?_
    rw [prodVal_rename]
    congr 1
    funext x
    simp only [Function.comp_apply, rr, Function.update_apply]
    split_ifs <;> rfl
  unfold eval
  simp only [cb, sumOver]
  rw [show labDim E2 (n * 68) = 2 from rfl]
  have hX : ∀ z ∈ range 2, sumOver (labDim E2) L' (prodVal E2
      (⟨.X, [n * 68], [], 1, 0⟩ :: pre.map (Node.rename rr))) (Function.update τ (n * 68) z) =
      (if z = 0 then rt 2 else 0) * eval E2 (ch n) (Function.update τ (n * 68) z) := by
    intro z hz
    rw [Finset.mem_range] at hz
    rw [hch]
    have hc := sumOver_const_mul (labDim E2) L' [n * 68] (fun ρ => val E2 ρ ⟨.X, [n * 68], [], 1, 0⟩)
      (prodVal E2 (pre.map (Node.rename rr))) (fun ρ ρ' h => by
        simp only [val, List.map_cons, List.map_nil, h (n * 68) List.mem_cons_self])
      (fun x hx => by rw [List.mem_singleton.1 hx]; exact hzL) (Function.update τ (n * 68) z)
    rw [show prodVal E2 (⟨.X, [n * 68], [], 1, 0⟩ :: pre.map (Node.rename rr)) =
      fun ρ => val E2 ρ ⟨.X, [n * 68], [], 1, 0⟩ * prodVal E2 (pre.map (Node.rename rr)) ρ from
      funext fun ρ => by simp [prodVal], hc]
    congr 1
    simp only [val, List.map_cons, List.map_nil, Function.update_self]
    rw [show E2.dimv 1 = 2 from rfl, phi0, tX_flat 2 (by norm_num) _ (fun k _ => ex_zero)]
    interval_cases z
    · simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, Nat.zero_mod,
        ↓reduceIte, pow_one]
      have h3 : (rt 2)⁻¹ * 2 = rt 2 := by
        rw [show (2 : ℂ) = rt 2 * rt 2 by rw [rt_sq]; norm_num, ← mul_assoc,
          inv_mul_cancel₀ (rt_ne 2 (by norm_num)), one_mul]
      have := rt_sq 2
      have hne := rt_ne 2 (by norm_num)
      field_simp
      push_cast at this ⊢
      linear_combination h3
    · simp
  rw [Finset.sum_congr rfl hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
    one_ne_zero, zero_mul, add_zero]
  have hupd : ∀ x, x ≠ n * 68 → Function.update τ (n * 68) 0 x = τ x :=
    fun x hx => Function.update_of_ne hx _ _
  rw [ch_add n _ (Function.update_self _ _ _) (by rw [hupd _ (by omega)]; exact hz')
    (fun j hj => by
      simp only [ai, ao, bi, bo] at hd ⊢
      rw [hupd _ (by omega), hupd _ (by omega), hupd _ (by omega), hupd _ (by omega)]
      exact hd j hj)]
  rw [hupd _ (by omega)]
  have e : ∀ (r : ℕ → ℕ), (∀ j, r j % 68 ≥ 2) → (fun j => Function.update τ (n * 68) 0 (r j)) =
      fun j => τ (r j) := fun r hr => funext fun j => hupd _ (fun h => by have := hr j; omega)
  rw [e ai (fun j => by simp only [ai]; omega), e bi (fun j => by simp only [bi]; omega),
    e bo (fun j => by simp only [bo]; omega)]
  have e2 : (∀ j < n, Function.update τ (n * 68) 0 (ao j) = Function.update τ (n * 68) 0 (ai j))
      ↔ ∀ j < n, τ (ao j) = τ (ai j) := by
    simp only [ai, ao]
    constructor <;> intro h j hj <;> have := h j hj <;>
      rwa [hupd _ (by omega), hupd _ (by omega)] at *
  simp only [e2]

theorem rename_ph (f : ℕ → ℕ) (b : Node) : (b.rename f).ph = b.ph := rfl

/-- A network whose nodes are `N`'s relabelled by `f` in the order `idx`, entry by entry under
the phase tables, and whose summed labels are `N`'s relabelled, evaluates as `N` at `σ ∘ f`. -/
theorem eval_match (E E' : Env) (T T' : ℕ → List ℕ) (M N : Net) (f : ℕ → ℕ)
    (hf : Function.Injective f) (idx : List ℕ) (hidx : idx.Perm (List.range N.nodes.length))
    (hA : ∀ a ∈ M.nodes, E.phase a.ph = phF (T a.ph))
    (hB : ∀ b ∈ N.nodes, E'.phase b.ph = phF (T' b.ph))
    (hpl : M.nodes.all Node.plainKind = true)
    (hnodes : M.nodes.map (nrm E.dimv T) = (idx.map fun i =>
      (N.nodes.map (Node.rename f)).getD i ⟨.I, [], [], 0, 0⟩).map (nrm E'.dimv T'))
    (hint : M.int.Perm (N.int.map f)) (hd : ∀ x ∈ N.int, labDim E (f x) = labDim E' x)
    (σ : ℕ → ℕ) : eval E M σ = eval E' N (σ ∘ f) := by
  have hperm := perm_getD (N.nodes.map (Node.rename f)) ⟨.I, [], [], 0, 0⟩ idx
    (by rw [List.length_map]; exact hidx)
  have hp : ∀ τ, prodVal E M.nodes τ = prodVal E' N.nodes (τ ∘ f) := by
    intro τ
    rw [prod_match E E' T T' τ M.nodes _ hA (fun b hb => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hb)
        rw [rename_ph]; exact hB c hc) hpl hnodes,
      prodVal_perm E' hperm, prodVal_rename]
  unfold eval
  rw [sumOver_perm _ hint, show prodVal E M.nodes = fun τ => prodVal E' N.nodes (τ ∘ f) from
    funext hp]
  exact sumOver_map2 _ _ f hf _ hd _ σ

theorem digVal_inj {x y : ℕ → ℕ} : ∀ n, (∀ j < n, x j < 2) → (∀ j < n, y j < 2) →
    (digVal 2 x n = digVal 2 y n ↔ ∀ j < n, x j = y j)
  | 0, _, _ => by simp [digVal]
  | n + 1, hx, hy => by
    have ih := digVal_inj n (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))
    have h1 := hx n (by omega)
    have h2 := hy n (by omega)
    simp only [digVal]
    constructor
    · intro h j hj
      have e : digVal 2 x n = digVal 2 y n ∧ x n = y n := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih.1 e.1 j hj
      · exact e.2
    · intro h
      rw [ih.2 fun j hj => h j (by omega), h n (by omega)]

theorem rt_mul' (a b : ℕ) : rt (a * b) = rt a * rt b := by
  simp only [rt, Nat.cast_mul]
  rw [Real.sqrt_mul (by positivity)]
  push_cast; ring

theorem rt_four : rt 4 = 2 := by
  simp only [rt]
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem rt_pow2e : ∀ m : ℕ, rt (2 ^ (2 * m)) = 2 ^ m
  | 0 => by simp [rt]
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, rt_mul', rt_pow2e m,
      show (2 : ℕ) ^ 2 = 4 by norm_num, rt_four, pow_succ]

theorem rt_pow2o (m : ℕ) : rt (2 ^ (2 * m + 1)) = 2 ^ m * rt 2 := by
  rw [pow_succ, rt_mul', rt_pow2e]

theorem K_eq : K = (256 : ℂ)⁻¹ := by
  have h : (rt 2)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, rt_sq']; norm_num
  rw [K, show (rt 2)⁻¹ ^ 52 = ((rt 2)⁻¹ ^ 2) ^ 26 by ring, h]
  norm_num

theorem scal (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℂ) ^ (8 * n - 1) * rt 2 * (rt 2 * K ^ n) = rt (2 ^ (n - 1)) * (rt 2 * (rt (2 ^ n))⁻¹) := by
  have e1 : rt (2 ^ (n - 1)) * rt 2 = rt (2 ^ n) := by
    rw [← rt_mul', ← pow_succ, Nat.sub_add_cancel hn]
  have hR : rt (2 ^ (n - 1)) * (rt 2 * (rt (2 ^ n))⁻¹) = 1 := by
    rw [← mul_assoc, e1, mul_inv_cancel₀ (rt_ne _ (by positivity))]
  rw [hR, K_eq]
  have h2 : rt 2 * rt 2 = 2 := by rw [rt_sq]; norm_num
  calc (2 : ℂ) ^ (8 * n - 1) * rt 2 * (rt 2 * (256 : ℂ)⁻¹ ^ n)
      = (2 : ℂ) ^ (8 * n - 1) * (rt 2 * rt 2) * ((2 : ℂ) ^ (8 * n))⁻¹ := by
        rw [show (256 : ℂ) = 2 ^ 8 by norm_num, inv_pow, ← pow_mul]; ring
    _ = 1 := by
        rw [h2, ← pow_succ, Nat.sub_add_cancel (by omega)]
        exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- The left network equals the spec when it evaluates as the chain at the relabelled values. -/
theorem inst_eval (n : ℕ) (hn : 2 ≤ n) (E : Env) (NL NR : Net) (f : ℕ → ℕ)
    (hNR : NR = spec n) (hcb : cbOK n = true) (hsp : specOK n = true) (hpk : pinsOK n = true)
    (hE : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k) (hp0 : ∀ k, E.phase 0 k = 0)
    (hl : ∀ e ∈ pins n, labDim E e.1 = 2 ^ e.2.2)
    (heval : ∀ σ, eval E NL σ = eval E2 (cb n) (σ ∘ f))
    (hbnd : NL.bnd.Perm NR.bnd) (hb2 : ∀ x ∈ NL.bnd, labDim E x = 2)
    (hreg : ∀ r < 4, ∀ j < n, reg n r j ∈ NL.bnd) (h0 : 0 ∈ NL.bnd)
    (hf0 : f (n * 68 + 1) = 0)
    (hf : ∀ j < n, f (ai j) = reg n 2 j ∧ f (ao j) = reg n 0 j ∧
      f (bi j) = reg n 3 j ∧ f (bo j) = reg n 1 j) :
    Equal E ((2 : ℂ) ^ (8 * n - 1) * rt 2) NL (rt (2 ^ (n - 1))) NR := by
  refine ⟨hbnd, fun σ hσ => ?_⟩
  have bit : ∀ x ∈ NL.bnd, σ x < 2 := fun x hx => by have := hσ x hx; rwa [hb2 x hx] at this
  have hbits : ∀ r < 4, ∀ j < n, σ (reg n r j) < 2 := fun r hr j hj => bit _ (hreg r hr j hj)
  rw [heval σ]
  rw [eval_cb n (by omega) hcb (σ ∘ f) (by simp only [Function.comp_apply, hf0]; exact bit 0 h0)
    (fun j hj => by
      simp only [Function.comp_apply, (hf j hj).1, (hf j hj).2.1, (hf j hj).2.2.1, (hf j hj).2.2.2]
      exact ⟨hbits 2 (by norm_num) j hj, hbits 0 (by norm_num) j hj, hbits 3 (by norm_num) j hj,
        hbits 1 (by norm_num) j hj⟩)]
  rw [hNR, eval_spec E n hsp hpk hE hp0 hl σ (bit 0 h0) hbits]
  have ea : digVal 2 (fun j => (σ ∘ f) (ai j)) n = dv σ n 2 n :=
    CuccChain.digVal_congr 2 n fun j hj => by simp only [Function.comp_apply, (hf j hj).1]
  have eb : digVal 2 (fun j => (σ ∘ f) (bi j)) n = dv σ n 3 n :=
    CuccChain.digVal_congr 2 n fun j hj => by simp only [Function.comp_apply, (hf j hj).2.2.1]
  have es : digVal 2 (fun j => (σ ∘ f) (bo j)) n = dv σ n 1 n :=
    CuccChain.digVal_congr 2 n fun j hj => by simp only [Function.comp_apply, (hf j hj).2.2.2]
  have eo : (∀ j < n, (σ ∘ f) (ao j) = (σ ∘ f) (ai j)) ↔ dv σ n 0 n = dv σ n 2 n := by
    rw [dv, dv, digVal_inj n (fun j hj => hbits 0 (by norm_num) j hj)
      (fun j hj => hbits 2 (by norm_num) j hj)]
    constructor <;> intro h j hj <;> have := h j hj <;>
      simp only [Function.comp_apply, (hf j hj).1, (hf j hj).2.1] at this ⊢ <;> exact this
  have ez : (σ ∘ f) (n * 68 + 1) = σ 0 := by simp only [Function.comp_apply, hf0]
  rw [ea, eb, es, ez]
  simp only [eo]
  have hs := scal n (by omega)
  set I : ℂ := if σ 0 = 0 ∧ dv σ n 0 n = dv σ n 2 n ∧ dv σ n 1 n = (dv σ n 2 n + dv σ n 3 n) % 2 ^ n
    then 1 else 0
  linear_combination I * hs

/-- A cuccaro instance: the exported left network equals the spec, given the finite checks. -/
theorem inst_main (n : ℕ) (hn : 2 ≤ n) (E : Env) (T : ℕ → List ℕ) (NL NR : Net)
    (tbl : List (ℕ × ℕ)) (B : ℕ) (idx : List ℕ)
    (hNR : NR = spec n) (hcb : cbOK n = true) (hsp : specOK n = true) (hpk : pinsOK n = true)
    (hE : ∀ k, 1 ≤ k → k ≤ n → E.dimv k = 2 ^ k) (hp0 : ∀ k, E.phase 0 k = 0)
    (hl : ∀ e ∈ pins n, labDim E e.1 = 2 ^ e.2.2)
    (hk : (tbl.map Prod.fst).Nodup) (hv : (tbl.map Prod.snd).Nodup) (hb : ∀ p ∈ tbl, p.2 < B)
    (hidx : idx.Perm (List.range (cb n).nodes.length))
    (hA : ∀ a ∈ NL.nodes, E.phase a.ph = phF (T a.ph))
    (hpl : NL.nodes.all Node.plainKind = true)
    (hnodes : NL.nodes.map (nrm E.dimv T) = (idx.map fun i =>
      ((cb n).nodes.map (Node.rename (tabF tbl B))).getD i ⟨.I, [], [], 0, 0⟩).map
        (nrm E2.dimv cellT))
    (hint : NL.int.Perm ((cb n).int.map (tabF tbl B)))
    (hd : ∀ x ∈ (cb n).int, labDim E (tabF tbl B x) = 2)
    (hbnd : NL.bnd.Perm NR.bnd) (hb2 : ∀ x ∈ NL.bnd, labDim E x = 2)
    (hreg : ∀ r < 4, ∀ j < n, reg n r j ∈ NL.bnd) (h0 : 0 ∈ NL.bnd)
    (hf0 : tabF tbl B (n * 68 + 1) = 0)
    (hf : ∀ j < n, tabF tbl B (ai j) = reg n 2 j ∧ tabF tbl B (ao j) = reg n 0 j ∧
      tabF tbl B (bi j) = reg n 3 j ∧ tabF tbl B (bo j) = reg n 1 j) :
    Equal E ((2 : ℂ) ^ (8 * n - 1) * rt 2) NL (rt (2 ^ (n - 1))) NR :=
  inst_eval n hn E NL NR (tabF tbl B) hNR hcb hsp hpk hE hp0 hl
    (eval_match E E2 T cellT NL (cb n) (tabF tbl B) (tabF_inj tbl B hk hv hb) idx hidx hA
      (fun _ _ => rfl) hpl hnodes hint (fun x hx => by rw [hd x hx]; rfl))
    hbnd hb2 hreg h0 hf0 hf

end ArchytasZX.CuccInst
