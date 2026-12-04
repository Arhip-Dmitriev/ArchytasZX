/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RefuteMod

/-!
# Refutation by residues with an adjoined square root

Formal sums over `ζ = om M` and one atom `a` with `a ^ 2 = r`: `tmvA p w u` sends a formal
sum to `ZMod p` at `ζ ↦ w`, `a ↦ u`, where `u ^ 2 = r` mod `p`. When the sum vanishes at
`(om M, a)`, the product of its residues at `u` and at `-u` vanishes (`tmvA_pair_zero`).
`eval_WA` and `eval_resA` are `eval_W` and `eval_res` with the atom; `refute_resA` disproves
an equality whose two sides differ mod `p` at `u` and at `-u`.
-/

namespace ArchytasZX

open Complex Finset Polynomial

/-! ## The first atom -/

/-- The exponent of a term's first atom. -/
def tk (q : ℤ × ℕ × List ℤ) : ℤ := q.2.2.headD 0

theorem mono_one (a : ℂ) (ks : List ℤ) : mono [a] ks = a ^ ks.headD 0 := by
  cases ks with
  | nil => simp only [List.headD, zpow_zero]; rfl
  | cons k ks => show a ^ k * mono [] ks = a ^ k; rw [mono_nil_left, mul_one]

theorem kadd_headD (a b : List ℤ) : (kadd a b).headD 0 = a.headD 0 + b.headD 0 := by
  cases a <;> cases b <;> simp [kadd]

theorem tv_atoms_nil (z : ℂ) (xs : List ℂ) :
    ∀ t : Terms, (∀ q ∈ t, q.2.2 = []) → tv z xs t = tv z [] t
  | [], _ => rfl
  | q :: t, h => by
    rw [tv_cons, tv_cons, h q List.mem_cons_self, mono_nil, mono_nil,
      tv_atoms_nil z xs t fun q' hq' => h q' (List.mem_cons_of_mem _ hq')]

theorem ofCoeffs_atoms (k : List ℤ) : ∀ (l : List ℤ) (i : ℕ), ∀ q ∈ ofCoeffs k l i, q.2.2 = k
  | [], _, q, hq => by simp [ofCoeffs] at hq
  | c :: l, i, q, hq => by
    unfold ofCoeffs at hq
    split_ifs at hq
    · exact ofCoeffs_atoms k l (i + 1) q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · rfl
      · exact ofCoeffs_atoms k l (i + 1) q hq

theorem tv_vtermsA (z a : ℂ) (f : List ℤ) : tv z [a] (vterms f) = cvz z f := by
  have h := tv_vterms z f
  unfold vterms at h ⊢
  rw [tv_atoms_nil z [a] _ (ofCoeffs_atoms [] f 0)]
  exact h

/-! ## Residues at the atom -/

section field

variable (p : ℕ) [Fact p.Prime]

/-- A formal sum at `ζ ↦ w` and first atom `↦ u` in `ZMod p`, other atoms read as `1`. -/
noncomputable def tmvA (w u : ℕ) (t : Terms) : ZMod p :=
  (t.map fun q => (q.1 : ZMod p) * (w : ZMod p) ^ q.2.1 * (u : ZMod p) ^ tk q).sum

theorem tmvA_append (w u : ℕ) (a b : Terms) :
    tmvA p w u (a ++ b) = tmvA p w u a + tmvA p w u b := by
  simp [tmvA]

theorem tmvA_flatMap {α : Type*} (w u : ℕ) (l : List α) (f : α → Terms) :
    tmvA p w u (l.flatMap f) = (l.map fun x => tmvA p w u (f x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, tmvA_append, ih, List.map_cons, List.sum_cons]

theorem tmvA_tc (w u : ℕ) (c : ℤ) : tmvA p w u (tc c) = c := by simp [tmvA, tc, tk]

theorem tmvA_mul (w u : ℕ) (hu : (u : ZMod p) ≠ 0) (a b : Terms) :
    tmvA p w u (tmul a b) = tmvA p w u a * tmvA p w u b := by
  induction a with
  | nil => simp [tmul, tmvA]
  | cons q a ih =>
    have : tmul (q :: a) b =
        (b.map fun r => (q.1 * r.1, q.2.1 + r.2.1, kadd q.2.2 r.2.2)) ++ tmul a b := by
      simp [tmul, List.flatMap_cons]
    rw [this, tmvA_append, ih]
    simp only [tmvA, List.map_cons, List.sum_cons, List.map_map, add_mul]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, tk, kadd_headD, Int.cast_mul, pow_add, zpow_add₀ hu]
    ring

theorem tmvA_tneg (w u : ℕ) (t : Terms) : tmvA p w u (tneg t) = -tmvA p w u t := by
  induction t with
  | nil => simp [tneg, tmvA]
  | cons q t ih =>
    have e1 : tneg (q :: t) = (-q.1, q.2) :: tneg t := rfl
    have e2 : ∀ (r : ℤ × ℕ × List ℤ) (v : Terms), tmvA p w u (r :: v) =
        (r.1 : ZMod p) * (w : ZMod p) ^ r.2.1 * (u : ZMod p) ^ tk r + tmvA p w u v :=
      fun r v => by simp [tmvA]
    rw [e1, e2, e2, ih]
    simp only [tk, Int.cast_neg]
    ring

theorem tmvA_vterms (w u : ℕ) (f : List ℤ) : tmvA p w u (vterms f) = tmv p w (vterms f) := by
  have h := ofCoeffs_atoms [] f 0
  unfold vterms at h ⊢
  generalize ofCoeffs [] f 0 = t at h ⊢
  induction t with
  | nil => rfl
  | cons q t ih =>
    have hq : tk q = 0 := by simp [tk, h q List.mem_cons_self]
    simp only [tmvA, tmv, List.map_cons, List.sum_cons, hq, zpow_zero, mul_one] at ih ⊢
    rw [ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')]

theorem tmvA_sumLT (w u : ℕ) (D : ℕ → ℕ) (f : (ℕ → ℕ) → Terms) (ls : List ℕ) (σ : ℕ → ℕ) :
    tmvA p w u (sumLT D ls f σ) = sumR D ls (fun τ => tmvA p w u (f τ)) σ := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih => simp only [sumLT, sumR, tmvA_flatMap, ih, fsum_listR]

theorem tmvA_prodW (w u : ℕ) (hu : (u : ZMod p) ≠ 0) (E : Shape) (M : ℕ)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (ns : List Node) (σ : ℕ → ℕ) :
    tmvA p w u (prodW E M P C ns σ) = (ns.map fun n => tmvA p w u (valW E M P C σ n)).prod := by
  induction ns with
  | nil => simp [prodW, tmvA_tc]
  | cons n ns ih =>
    simp only [prodW, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [tmvA_mul p w u hu, ih]

end field

/-- `u ^ k` mod `p`, a negative `k` through `ui`. -/
def apow (p u ui : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then u ^ k.toNat % p else ui ^ (-k).toNat % p

/-- A formal sum at `ζ ↦ w` and first atom `↦ u` mod `p`, `ui` the inverse of `u`. -/
def tmNA (p w M u ui : ℕ) (t : Terms) : ℕ :=
  t.foldr (fun q acc =>
    ((q.1 % (p : ℤ)).toNat * pm p M w (q.2.1 % M) * apow p u ui (tk q) + acc) % p) 0

theorem apow_cast (p : ℕ) [Fact p.Prime] (u ui : ℕ) (hui : (u : ZMod p) * ui = 1) (k : ℤ) :
    (apow p u ui k : ZMod p) = (u : ZMod p) ^ k := by
  unfold apow
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.toNat_natCast, ZMod.natCast_mod, Nat.cast_pow, zpow_natCast]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    have hinv : (ui : ZMod p) = (u : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right hui
    simp only [neg_neg, Int.toNat_natCast, ZMod.natCast_mod, Nat.cast_pow, hinv, zpow_neg,
      zpow_natCast, inv_pow]

theorem tmNA_cast (p : ℕ) [Fact p.Prime] (w M u ui : ℕ) (hw : (w : ZMod p) ^ M = 1)
    (hM0 : 0 < M) (hui : (u : ZMod p) * ui = 1) (t : Terms) :
    (tmNA p w M u ui t : ZMod p) = tmvA p w u t := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction t with
  | nil => simp [tmNA, tmvA]
  | cons q t ih =>
    simp only [tmNA, List.foldr_cons] at ih ⊢
    rw [pm_eq p M w _ ((Nat.mod_lt _ hM0).trans M.lt_two_pow_self)]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [ih, apow_cast p u ui hui]
    have h1 : (((q.1 % (p : ℤ)).toNat : ℕ) : ZMod p) = (q.1 : ZMod p) := by
      have hnn : 0 ≤ q.1 % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp)
      rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
    have h2 : (w : ZMod p) ^ (q.2.1 % M) = (w : ZMod p) ^ q.2.1 := by
      conv_rhs => rw [← Nat.div_add_mod q.2.1 M, pow_add, pow_mul, hw, one_pow, one_mul]
    rw [h1, h2]
    simp [tmvA]

/-! ## Leaves with the atom -/

/-- `leafR` with the first atom read as `u`. -/
def leafRA (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w u ui : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) : Bool :=
  (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x) &&
    (assigns S.dim F.scope).all fun τ => F.at τ == tmNA p w M u ui (valW S M P C (pin U σ τ) n)

theorem leafRA_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p : ℕ) [Fact p.Prime] (w u ui : ℕ) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (hui : (u : ZMod p) * ui = 1) (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac)
    (h : leafRA S M P C p w u ui U σ n F = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmvA p w u (valW S M P C τ n) = (F.at τ : ZMod p) := by
  simp only [leafRA, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover S.dim F.scope τ hτ
  rw [F.at_congr τ ρ fun l hl => (hρτ l hl).symm, h.2 ρ hρ, tmNA_cast p w M u ui hw hM0 hui]
  congr 1
  refine valW_congr S M P C n τ (pin U σ ρ) fun l hl => ?_
  unfold pin
  by_cases hu : l ∈ U
  · simp [hu, hU l hu]
  · have hF : l ∈ F.scope := (h.1 l hl).resolve_right hu
    simp [hu, hρτ l hF]

theorem prod_leavesRA (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p : ℕ) [Fact p.Prime] (w u ui : ℕ) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (hui : (u : ZMod p) * ui = 1) (U : List ℕ) (σ : ℕ → ℕ) :
    ∀ (ns : List Node) (leaves : List RFac), leaves.length = ns.length →
      (ns.zip leaves).all (fun q => leafRA S M P C p w u ui U σ q.1 q.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) → (∀ x ∈ U, τ x = σ x) →
        (ns.map fun n => tmvA p w u (valW S M P C τ n)).prod = rprod p leaves τ := by
  intro ns
  induction ns with
  | nil => intro leaves hlen _ τ _ _; cases leaves <;> simp_all [rprod]
  | cons n ns ih =>
    intro leaves hlen hleaf τ hτ hU
    cases leaves with
    | nil => simp at hlen
    | cons F Fs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hleaf
      have h1 := ih Fs (by simpa using hlen) hleaf.2 τ (fun F hF => hτ F (by simp [hF])) hU
      simp only [rprod, List.map_cons, List.prod_cons] at h1 ⊢
      rw [h1, leafRA_val S M P C p w u ui hw hM0 hui U σ n F hleaf.1 τ (hτ F (by simp)) hU]

/-- `eval_res` with the first atom read as `u`. -/
theorem eval_resA (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p : ℕ) [Fact p.Prime] (w u ui : ℕ) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (hui : (u : ZMod p) * ui = 1) (N : Net) (σ : ℕ → ℕ) (leaves : List RFac)
    (hlen : leaves.length = N.nodes.length)
    (hleaf : (N.nodes.zip leaves).all (fun q => leafRA S M P C p w u ui N.bnd σ q.1 q.2) = true)
    (steps : List (ℕ × RFac)) (final : List RFac)
    (hperm : N.int.Perm (steps.map Prod.fst).reverse)
    (hchain : chainR p S.dim leaves steps final = true)
    (hscope : scopesR N.bnd leaves steps = true)
    (hdis : N.bnd.all (fun x => !(steps.map Prod.fst).contains x) = true)
    (hσ : ∀ x ∈ N.bnd, σ x < S.dim x) :
    tmvA p w u (sumLT S.dim N.int (prodW S M P C N.nodes) σ) = (rfold p final σ : ZMod p) := by
  have hu : (u : ZMod p) ≠ 0 := left_ne_zero_of_mul_eq_one hui
  rw [tmvA_sumLT, sumR_perm _ hperm, rfold_cast]
  simp only [List.all_eq_true, Bool.not_eq_true'] at hdis
  rw [← chainR_val p S.dim N.bnd steps leaves final hchain hscope σ hσ]
  apply sumR_congr
  intro τ hτ hr
  show tmvA p w u (prodW S M P C N.nodes τ) = rprod p leaves τ
  rw [tmvA_prodW p w u hu]
  refine prod_leavesRA S M P C p w u ui hw hM0 hui N.bnd σ N.nodes leaves hlen hleaf τ ?_ ?_
  · intro F hF x hxF
    rcases scopesR_leaves N.bnd leaves steps hscope F hF x hxF with hb | hs
    · by_cases hm : x ∈ (steps.map Prod.fst).reverse
      · exact hr x hm
      · rw [hτ x hm]; exact hσ x hb
    · exact hr x (by simpa using hs)
  · intro x hx
    apply hτ x
    have := hdis x hx
    simpa using this

/-! ## Entries with the atom -/

theorem phok_atoms {E : Env} {M : ℕ} {P : ℕ → ℕ → ℕ × List ℤ} (xs : List ℂ) :
    ∀ (keys : List (ℕ × ℕ)), PhOK E M [] P keys →
      keys.all (fun e => (P e.1 e.2).2.isEmpty) = true →
      ∀ e ∈ keys, ex (E.phase e.1 e.2) = om M ^ (P e.1 e.2).1 * mono xs (P e.1 e.2).2
  | [], _, _, e, he => by simp at he
  | a :: l, h, hall, e, he => by
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at hall
    rcases List.mem_cons.1 he with rfl | he
    · have h1 := h.1
      rw [hall.1, mono_nil] at h1 ⊢
      exact h1
    · exact phok_atoms xs l h.2 hall.2 e he

theorem val_cycA (E : Env) (M : ℕ) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ))
    (fs : List ℕ) (hM : 0 < M)
    (hph : ∀ e ∈ keys, ex (E.phase e.1 e.2) = om M ^ (P e.1 e.2).1 * mono xs (P e.1 e.2).2)
    (hco : CoefOK E M xs C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono xs (P i k).2)
    (σ : ℕ → ℕ) (n : Node) (hok : nodeOKW E.shape M keys ckeys fs n = true) :
    val E σ n = (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n * ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n *
      tv (om M) xs (valW E.shape M P C σ n) := by
  obtain ⟨kind, outs, ins, dim, ph⟩ := n
  by_cases hb : kind = .B ∨ kind = .S
  · have : isBS ⟨kind, outs, ins, dim, ph⟩ = true := by
      rcases hb with rfl | rfl <;> rfl
    simp only [valW, sqNW, qNW, this, ite_true, pow_zero, one_mul]
    dsimp only [Env.shape]
    rcases hb with rfl | rfl <;> simp only [val, valBS, Env.shape] <;>
      generalize outs.map σ = A <;> generalize ins.map σ = B <;>
      rcases A with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      rcases B with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      simp [tv, tc, tB, mono_nil, Int.cast_ite, Env.shape]
  · have hb' : kind ≠ .B ∧ kind ≠ .S := by tauto
    have hn : isBS ⟨kind, outs, ins, dim, ph⟩ = false := by
      simp [isBS, hb'.1, hb'.2]
    simp only [nodeOKW, hn, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Env.shape] at hok
    obtain ⟨hmod, hkeys'⟩ := hok
    have hkeys0 : kind.phased = true → (kind.noZW = true ∧ ph ∈ fs) ∨ ∀ j < E.dimv dim,
        (if kind.noZW = true then keys.contains (ph, j) else ckeys.contains (ph, j)) = true := by
      intro hph'
      simp only [hph', Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        List.contains_iff_mem, List.all_eq_true, List.mem_range] at hkeys'
      exact hkeys'
    have hd : 0 < E.dimv dim := by
      rcases Nat.eq_zero_or_pos (E.dimv dim) with h0 | h0
      · rw [h0, Nat.mod_zero] at hmod; omega
      · exact h0
    have hp : kind.phased = true → kind.noZW = true → ∀ j < E.dimv dim,
        ex (E.phase ph j) = om M ^ (P ph j).1 * mono xs (P ph j).2 := by
      intro hph' hk j hj
      rcases hkeys0 hph' with ⟨_, hzs⟩ | hall
      · exact hf ph hzs j
      have := hall j hj
      rw [if_pos hk, List.contains_iff_mem] at this
      exact hph (ph, j) this
    have hc : kind.noZW = false → (Q ph : ℂ) ≠ 0 ∧ ∀ j < E.dimv dim,
        (Q ph : ℂ) * E.coef ph j = tv (om M) xs (C ph j) := by
      intro hk
      have key : ∀ j < E.dimv dim, (ph, j) ∈ ckeys := by
        intro j hj
        rcases hkeys0 (Kind.phased_of_noZW kind hk) with ⟨h1, _⟩ | hall
        · rw [hk] at h1; exact absurd h1 (by simp)
        have := hall j hj
        rw [if_neg (by simp [hk]), List.contains_iff_mem] at this
        exact this
      exact ⟨(hco.get (e := (ph, 0)) (key 0 hd)).1, fun j hj => (hco.get (e := (ph, j)) (key j hj)).2⟩
    rw [val_tensor E σ kind hb', tensorW_cyc E M xs hx P C Q hM kind _ ph
      (Nat.dvd_of_mod_eq_zero hmod) hp hc]
    simp [valW, sqNW, qNW, hn, Env.shape]

theorem prodVal_A (E : Env) (M : ℕ) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ))
    (fs : List ℕ) (hM : 0 < M)
    (hph : ∀ e ∈ keys, ex (E.phase e.1 e.2) = om M ^ (P e.1 e.2).1 * mono xs (P e.1 e.2).2)
    (hco : CoefOK E M xs C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono xs (P i k).2)
    (ns : List Node) (hok : ns.all (nodeOKW E.shape M keys ckeys fs) = true) (σ : ℕ → ℕ) :
    prodVal E ns σ = (ns.map fun n => (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n *
      ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n).prod * tv (om M) xs (prodW E.shape M P C ns σ) := by
  induction ns with
  | nil => simp [prodVal, prodW, tv_tc]
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have := ih hok.2
    simp only [prodVal, List.map_cons, List.prod_cons, prodW, List.foldr_cons] at this ⊢
    rw [tv_mul _ _ hx, val_cycA E M xs hx P C Q keys ckeys fs hM hph hco hf σ n hok.1, this]
    ring

/-- `eval_W` over the atoms `xs`. -/
theorem eval_WA (E : Env) (M : ℕ) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ))
    (fs : List ℕ) (N : Net) (σ : ℕ → ℕ) (hM : 0 < M)
    (hok : N.nodes.all (nodeOKW E.shape M keys ckeys fs) = true)
    (hph : ∀ e ∈ keys, ex (E.phase e.1 e.2) = om M ^ (P e.1 e.2).1 * mono xs (P e.1 e.2).2)
    (hco : CoefOK E M xs C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono xs (P i k).2) :
    eval E N σ = KW E.shape Q N *
      tv (om M) xs (sumLT E.shape.dim N.int (prodW E.shape M P C N.nodes) σ) := by
  unfold eval KW
  have : ((sqLW E.shape Q N).map fun t => (rt t.1)⁻¹ ^ t.2.1 * ((t.2.2.1 : ℂ))⁻¹ ^ t.2.2.2) =
      N.nodes.map fun n => (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n *
        ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n := by simp [sqLW, Env.shape]
  rw [this, show E.shape.dim = labDim E from rfl]
  exact sumOver_sumLT M _ _ _ _ _
    (prodVal_A E M xs hx P C Q keys ckeys fs hM hph hco hf N.nodes hok) _ _

/-! ## The pair of residues -/

theorem split_pow {K : Type*} [Field K] (x : K) (r : ℤ) (hx : x ^ 2 = r) (hx0 : x ≠ 0) (N : ℕ)
    (k : ℤ) (hN : 0 ≤ k / 2 + N) :
    (r : K) ^ N * x ^ k = (((if k % 2 = 0 then r ^ (k / 2 + N).toNat else 0 : ℤ)) : K) +
      x * (((if k % 2 = 0 then 0 else r ^ (k / 2 + N).toNat : ℤ)) : K) := by
  have hr : (r : K) ≠ 0 := by rw [← hx]; exact pow_ne_zero 2 hx0
  have hpow : (r : K) ^ (k / 2 + N).toNat = (r : K) ^ N * (r : K) ^ (k / 2) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hN, zpow_add₀ hr, zpow_natCast]
    ring
  have hxk : x ^ k = (r : K) ^ (k / 2) * x ^ (k % 2) := by
    have hk : k = 2 * (k / 2) + k % 2 := by omega
    conv_lhs => rw [hk]
    rw [zpow_add₀ hx0, zpow_mul, ← hx, zpow_ofNat]
  have h01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · have e1 : (if k % 2 = 0 then r ^ (k / 2 + N).toNat else 0 : ℤ) = r ^ (k / 2 + N).toNat := by
      simp [h0]
    have e2 : (if k % 2 = 0 then 0 else r ^ (k / 2 + N).toNat : ℤ) = 0 := by simp [h0]
    rw [e1, e2, hxk, h0, zpow_zero, Int.cast_pow, Int.cast_zero, hpow]
    ring
  · have e1 : (if k % 2 = 0 then r ^ (k / 2 + N).toNat else 0 : ℤ) = 0 := by simp [h1]
    have e2 : (if k % 2 = 0 then 0 else r ^ (k / 2 + N).toNat : ℤ) = r ^ (k / 2 + N).toNat := by
      simp [h1]
    rw [e1, e2, hxk, h1, zpow_one, Int.cast_pow, Int.cast_zero, hpow]
    ring

/-- The terms of even first-atom exponent `2j` as atom-free terms with coefficient `c r^(j+N)`. -/
def tEven (r : ℤ) (N : ℕ) (t : Terms) : Terms :=
  t.map fun q => (q.1 * (if tk q % 2 = 0 then r ^ (tk q / 2 + N).toNat else 0), q.2.1, [])

/-- The terms of odd first-atom exponent `2j + 1` as atom-free terms with coefficient
`c r^(j+N)`. -/
def tOdd (r : ℤ) (N : ℕ) (t : Terms) : Terms :=
  t.map fun q => (q.1 * (if tk q % 2 = 0 then 0 else r ^ (tk q / 2 + N).toNat), q.2.1, [])

theorem tv_split (z a : ℂ) (r : ℤ) (ha : a ^ 2 = r) (ha0 : a ≠ 0) (N : ℕ) :
    ∀ t : Terms, (∀ q ∈ t, 0 ≤ tk q / 2 + N) →
      (r : ℂ) ^ N * tv z [a] t = tv z [] (tEven r N t) + a * tv z [] (tOdd r N t)
  | [], _ => by simp [tv, tEven, tOdd]
  | q :: t, h => by
    have ih := tv_split z a r ha ha0 N t fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    have hq := split_pow a r ha ha0 N (tk q) (h q List.mem_cons_self)
    simp only [tEven, tOdd, List.map_cons, tv_cons, mono_one, mono_nil, Int.cast_mul, tk]
      at hq ih ⊢
    linear_combination ((q.1 : ℂ) * z ^ q.2.1) * hq + ih

theorem tmvA_split (p : ℕ) [Fact p.Prime] (w u : ℕ) (r : ℤ) (hu : (u : ZMod p) ^ 2 = r)
    (hu0 : (u : ZMod p) ≠ 0) (N : ℕ) :
    ∀ t : Terms, (∀ q ∈ t, 0 ≤ tk q / 2 + N) →
      (r : ZMod p) ^ N * tmvA p w u t = tmv p w (tEven r N t) + u * tmv p w (tOdd r N t)
  | [], _ => by simp [tmvA, tmv, tEven, tOdd]
  | q :: t, h => by
    have ih := tmvA_split p w u r hu hu0 N t fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    have hq := split_pow (u : ZMod p) r hu hu0 N (tk q) (h q List.mem_cons_self)
    simp only [tmvA, tmv, tEven, tOdd, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    linear_combination ((q.1 : ZMod p) * (w : ZMod p) ^ q.2.1) * hq + ih

/-- A bound `N` with `0 ≤ j + N` for every first-atom exponent `2j` or `2j + 1` of `t`. -/
def tBound (t : Terms) : ℕ := (t.map fun q => (-(tk q / 2)).toNat).sum

theorem tBound_le (t : Terms) : ∀ q ∈ t, 0 ≤ tk q / 2 + tBound t := by
  intro q hq
  have h1 : (-(tk q / 2)).toNat ≤ tBound t :=
    List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)
  have h2 : -(tk q / 2) ≤ ((-(tk q / 2)).toNat : ℤ) := Int.self_le_toNat _
  omega

/-- A formal sum vanishing at `(om M, a)` has residues at `u` and `-u` with product `0`. -/
theorem tmvA_pair_zero (p : ℕ) [Fact p.Prime] (w M : ℕ) (hM : 0 < M)
    (hw : IsPrimitiveRoot (w : ZMod p) M) (a : ℂ) (r : ℤ) (ha : a ^ 2 = r) (u u' : ℕ)
    (hu : (u : ZMod p) ^ 2 = r) (hu0 : (u : ZMod p) ≠ 0) (hu' : (u' : ZMod p) = -u)
    (t : Terms) (h : tv (om M) [a] t = 0) : tmvA p w u t * tmvA p w u' t = 0 := by
  have hrp : (r : ZMod p) ≠ 0 := by rw [← hu]; exact pow_ne_zero 2 hu0
  have hr : r ≠ 0 := by rintro rfl; exact hrp (by simp)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hr (by exact_mod_cast (by rw [← ha]; ring : (r : ℂ) = 0))
  have hu'2 : (u' : ZMod p) ^ 2 = r := by rw [hu', neg_sq, hu]
  have hu'0 : (u' : ZMod p) ≠ 0 := by rw [hu']; exact neg_ne_zero.2 hu0
  set N := tBound t
  have hb := tBound_le t
  have hc := tv_split (om M) a r ha ha0 N t hb
  rw [h, mul_zero] at hc
  have hnil : ∀ x ∈ ([] : List ℂ), x ≠ 0 := by simp
  have hR : tv (om M) [] (tmul (tEven r N t) (tEven r N t) ++
      tneg (tmul (tc r) (tmul (tOdd r N t) (tOdd r N t)))) = 0 := by
    simp only [tv_append, tv_tneg, tv_mul _ _ hnil, tv_tc]
    have e : tv (om M) [] (tEven r N t) = -(a * tv (om M) [] (tOdd r N t)) := by
      linear_combination -hc
    rw [e, ← ha]
    ring
  have hz := tmv_eq_zero p w M hM hw _ hR
  simp only [tmv_append, tmv_tneg, tmv_mul, tmv_tc] at hz
  have s1 := tmvA_split p w u r hu hu0 N t hb
  have s2 := tmvA_split p w u' r hu'2 hu'0 N t hb
  rw [hu'] at s2
  have hprod : (r : ZMod p) ^ N * (r : ZMod p) ^ N * (tmvA p w u t * tmvA p w u' t) = 0 := by
    linear_combination (tmvA p w u' t * (r : ZMod p) ^ N) * s1 +
      (tmv p w (tEven r N t) + u * tmv p w (tOdd r N t)) * s2 + hz -
      (tmv p w (tOdd r N t)) ^ 2 * hu
  rcases mul_eq_zero.1 hprod with h0 | h0
  · exact absurd h0 (mul_ne_zero (pow_ne_zero _ hrp) (pow_ne_zero _ hrp))
  · exact h0

theorem hf_atoms {E : Env} {M : ℕ} {P : ℕ → ℕ → ℕ × List ℤ} (xs : List ℂ) (fs : List ℕ)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono (([] : List ℝ).map ex) (P i k).2)
    (he : ∀ i ∈ fs, ∀ k, (P i k).2 = []) :
    ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono xs (P i k).2 := by
  intro i hi k
  have h := hf i hi k
  rw [he i hi k, mono_nil] at h ⊢
  exact h

theorem rt_sqZ (x : ℕ) : rt x ^ 2 = (((x : ℕ) : ℤ) : ℂ) := by rw [rt_sq', Int.cast_natCast]

/-- The facts on `u`, `u' = -u` and their inverses `ui`, `ui'` mod `p` from `Nat` residues. -/
theorem root_facts (p u u' ui ui' r : ℕ) (h1 : u * u % p = r % p) (h2 : u % p ≠ 0)
    (h3 : (u' + u) % p = 0) (h4 : u * ui % p = 1 % p) (h5 : u' * ui' % p = 1 % p) :
    (u : ZMod p) ^ 2 = (((r : ℕ) : ℤ) : ZMod p) ∧ (u : ZMod p) ≠ 0 ∧ (u' : ZMod p) = -u ∧
      (u : ZMod p) * ui = 1 ∧ (u' : ZMod p) * ui' = 1 := by
  have c : ∀ a b : ℕ, a % p = b % p → (a : ZMod p) = b := fun a b h =>
    (ZMod.natCast_eq_natCast_iff' a b p).2 h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sq, Int.cast_natCast, ← Nat.cast_mul]; exact c _ _ h1
  · intro h
    apply h2
    have := (ZMod.natCast_eq_natCast_iff' u 0 p).1 (by rw [h, Nat.cast_zero])
    simpa using this
  · apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, ← Nat.cast_zero]
    exact c _ _ (by rw [h3, Nat.zero_mod])
  · rw [← Nat.cast_mul, ← Nat.cast_one]; exact c _ _ h4
  · rw [← Nat.cast_mul, ← Nat.cast_one]; exact c _ _ h5

/-- The terms with their atoms dropped. -/
def strip (t : Terms) : Terms := t.map fun q => (q.1, q.2.1, [])

theorem tv_strip (z a : ℂ) : ∀ t : Terms, tv z [a] (strip t) = tv z [] t
  | [] => rfl
  | q :: t => by
    show tv z [a] ((q.1, q.2.1, []) :: strip t) = tv z [] (q :: t)
    simp only [tv_cons, mono_nil, mono_nil_left, tv_strip z a t]

theorem tmvA_strip (p : ℕ) [Fact p.Prime] (w u : ℕ) (t : Terms) :
    tmvA p w u (strip t) = tmv p w t := by
  simp [tmvA, tmv, strip, tk, Function.comp_def]

/-- An atom-free entry and residue as the entry over the atom `a` and its residues at `u`, `u'`. -/
theorem strip_pair (p : ℕ) [Fact p.Prime] (w u u' M : ℕ) (a : ℂ) {e K : ℂ} {T : Terms} {r : ℕ}
    (h : e = K * tv (om M) [] T ∧ tmv p w T = r) :
    e = K * tv (om M) [a] (strip T) ∧ tmvA p w u (strip T) = r ∧ tmvA p w u' (strip T) = r := by
  rw [tv_strip, tmvA_strip, tmvA_strip]
  exact ⟨h.1, h.2, h.2⟩

/-- `refute_res` over `ζ = om M` and an atom `a` with `a ^ 2 = r`: the two sides differ mod `p`
at `a ↦ u` and at `a ↦ u'`, where `u ^ 2 = r` and `u' = -u`. -/
theorem refute_resA {E : Env} {s₁ s₂ : ℂ} {N₁ N₂ : Net} (σ : ℕ → ℕ)
    (hin : InRange E N₁.bnd σ) (M p w : ℕ) [Fact p.Prime] (hM : 0 < M)
    (hw : IsPrimitiveRoot (w : ZMod p) M) (a : ℂ) (r : ℤ) (ha : a ^ 2 = r) (u u' : ℕ)
    (hu : (u : ZMod p) ^ 2 = r) (hu0 : (u : ZMod p) ≠ 0) (hu' : (u' : ZMod p) = -u)
    (K₁ K₂ : ℂ) (T₁ T₂ : Terms) (r₁ r₂ r₁' r₂' : ℕ)
    (h₁ : eval E N₁ σ = K₁ * tv (om M) [a] T₁ ∧ tmvA p w u T₁ = r₁ ∧ tmvA p w u' T₁ = r₁')
    (h₂ : eval E N₂ σ = K₂ * tv (om M) [a] T₂ ∧ tmvA p w u T₂ = r₂ ∧ tmvA p w u' T₂ = r₂')
    (he : Equal E s₁ N₁ s₂ N₂) (L : ℂ) (f₁ f₂ : List ℤ)
    (hf₁ : L * (s₁ * K₁) = cvz (om M) f₁) (hf₂ : L * (s₂ * K₂) = cvz (om M) f₂)
    (hne : tmN p w M (vterms f₁) * r₁ % p ≠ tmN p w M (vterms f₂) * r₂ % p)
    (hne' : tmN p w M (vterms f₁) * r₁' % p ≠ tmN p w M (vterms f₂) * r₂' % p) : False := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hwM : (w : ZMod p) ^ M = 1 := hw.pow_eq_one
  have hrp : (r : ZMod p) ≠ 0 := by rw [← hu]; exact pow_ne_zero 2 hu0
  have hr : r ≠ 0 := by rintro rfl; exact hrp (by simp)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hr (by exact_mod_cast (by rw [← ha]; ring : (r : ℂ) = 0))
  have hu'0 : (u' : ZMod p) ≠ 0 := by rw [hu']; exact neg_ne_zero.2 hu0
  have h0 := he.2 σ hin
  simp only [h₁.1, h₂.1] at h0
  have hx : ∀ x ∈ [a], x ≠ 0 := by simpa using ha0
  have hR : tv (om M) [a] (tmul (vterms f₁) T₁ ++ tneg (tmul (vterms f₂) T₂)) = 0 := by
    simp only [tv_append, tv_tneg, tv_mul _ _ hx, tv_vtermsA]
    linear_combination L * h0 - tv (om M) [a] T₁ * hf₁ + tv (om M) [a] T₂ * hf₂
  have hz := tmvA_pair_zero p w M hM hw a r ha u u' hu hu0 hu' _ hR
  simp only [tmvA_append, tmvA_tneg, tmvA_mul p w u hu0, tmvA_mul p w u' hu'0, tmvA_vterms,
    h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2] at hz
  simp only [← tmN_castW p w M hp0 hwM hM (vterms f₁),
    ← tmN_castW p w M hp0 hwM hM (vterms f₂)] at hz
  rcases mul_eq_zero.1 hz with hz | hz
  · apply hne
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    linear_combination hz
  · apply hne'
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    linear_combination hz

end ArchytasZX
