/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Contract

/-!
# Refutation by residues

`tensorW` extends `tensorT` to weighted spiders: a coefficient entry is `(Q ph)⁻¹` times a
formal sum `C ph k`. `tmv p w` sends a formal sum to `ZMod p` at `ζ ↦ w`; when `p` is prime
and `w` has order `M`, it vanishes on every formal sum vanishing at `om M` (`tmv_eq_zero`).
A residue factor holds one residue mod `p` per assignment of its scope; `eval_res` proves
that a checked contraction of residue factors gives a network's formal entry mod `p`, and
`refute_res` disproves an equality whose two sides differ mod `p`.
-/

namespace ArchytasZX

open Complex Finset Polynomial

/-! ## Weighted generators -/

/-- The weighted Z spider's entry as a formal sum. -/
def tZWT (C : ℕ → Terms) (d : ℕ) (vs : List ℕ) : Terms :=
  (List.range d).flatMap fun k => if vs.all (· == k) then C k else []

/-- A formal sum times `ζ^e`. -/
def tshift (e : ℕ) (t : Terms) : Terms := t.map fun q => (q.1, q.2.1 + e, q.2.2)

/-- The weighted X spider's entry without its `(√d)⁻¹` factors as a formal sum. -/
def tXWT (M : ℕ) (C : ℕ → Terms) (d : ℕ) (os is : List ℕ) : Terms :=
  (List.range d).flatMap fun k =>
    tshift (M / d * (k * os.sum) + M / d * ((d - 1) * (k * is.sum))) (C k)

/-- A generator's entry without its `(√d)⁻¹` and `(Q ph)⁻¹` factors as a formal sum. -/
def tensorW (E : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) :
    Kind → ℕ → ℕ → List ℕ → List ℕ → Terms
  | .ZW, d, ph, os, is => tZWT (C ph) d (os ++ is)
  | .XW, d, ph, os, is => tXWT M (C ph) d os is
  | .Bun m b, d, ph, os, is => ((List.range (E.mult m)).map fun i =>
      tensorW E M P C b d ph (copyLegs E.mult d i (b.outCs os.length) os)
        (copyLegs E.mult d i (b.inCs is.length) is)).foldr tmul (tc 1)
  | .Z, d, ph, os, is => tensorT E M P .Z d ph os is
  | .X, d, ph, os, is => tensorT E M P .X d ph os is
  | .F, d, ph, os, is => tensorT E M P .F d ph os is
  | .T, d, ph, os, is => tensorT E M P .T d ph os is
  | .Ti, d, ph, os, is => tensorT E M P .Ti d ph os is
  | .W, d, ph, os, is => tensorT E M P .W d ph os is
  | .B, d, ph, os, is => tensorT E M P .B d ph os is
  | .S, d, ph, os, is => tensorT E M P .S d ph os is
  | .I, d, ph, os, is => tensorT E M P .I d ph os is
  | .ZB cs, d, ph, os, is => tensorT E M P (.ZB cs) d ph os is
  | .XB co ci, d, ph, os, is => tensorT E M P (.XB co ci) d ph os is
  | .WB cs, d, ph, os, is => tensorT E M P (.WB cs) d ph os is
  | .ZP dx dy c, d, ph, os, is => tensorT E M P (.ZP dx dy c) d ph os is
  | .G, d, ph, [], [i] => if i < d then C ph i else []
  | .G, _, _, _, _ => []

/-- The number of `(√d)⁻¹` factors of a generator with `no` outputs and `ni` inputs. -/
def sqcW (E : Shape) : Kind → ℕ → ℕ → ℕ → ℕ
  | .XW, _, no, ni => no + ni
  | .Bun m b, d, no, ni => E.mult m * sqcW E b d no ni
  | k, d, no, ni => sqc E k d no ni

/-- The number of `(Q ph)⁻¹` factors of a generator. -/
def qcW (E : Shape) : Kind → ℕ
  | .ZW => 1
  | .XW => 1
  | .G => 1
  | .Bun m b => E.mult m * qcW E b
  | _ => 0

/-- A kind that reads a phase or coefficient vector. -/
def Kind.phased : Kind → Bool
  | .Z => true
  | .X => true
  | .ZB _ => true
  | .XB _ _ => true
  | .ZW => true
  | .XW => true
  | .G => true
  | .Bun _ b => b.phased
  | _ => false

theorem Kind.phased_of_noZW : ∀ k : Kind, k.noZW = false → k.phased = true
  | .ZW, _ => rfl
  | .XW, _ => rfl
  | .G, _ => rfl
  | .Bun _ b, h => Kind.phased_of_noZW b h
  | .Z, h | .X, h | .F, h | .T, h | .Ti, h | .W, h | .B, h | .S, h | .I, h | .ZB _, h
  | .XB _ _, h | .WB _, h | .ZP _ _ _, h => by simp [Kind.noZW] at h

theorem tv_tshift (z : ℂ) (xs : List ℂ) (e : ℕ) (t : Terms) :
    tv z xs (tshift e t) = z ^ e * tv z xs t := by
  induction t with
  | nil => simp [tshift, tv]
  | cons q t ih =>
    simp only [tshift, List.map_cons] at ih ⊢
    simp only [tv_cons, ih, pow_add]
    ring

theorem tZw_cyc (M d : ℕ) (xs : List ℂ) (C : ℕ → Terms) (c : ℕ → ℂ) (q : ℂ) (hq : q ≠ 0)
    (hc : ∀ k < d, q * c k = tv (om M) xs (C k)) (vs : List ℕ) :
    tZw d c vs = q⁻¹ * tv (om M) xs (tZWT C d vs) := by
  unfold tZw tZWT
  rw [fsum_list, tv_flatMap, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.1 hk
  have hck : c k = q⁻¹ * tv (om M) xs (C k) := by
    rw [← hc k hk', ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  by_cases h : ∀ v ∈ vs, v = k
  · have : vs.all (· == k) = true := List.all_eq_true.2 fun v hv => by simp [h v hv]
    rw [ite_eq_left h, if_pos this, hck]
  · have : vs.all (· == k) = false := by
      rw [Bool.eq_false_iff]; intro h'
      exact h fun v hv => by simpa using List.all_eq_true.1 h' v hv
    rw [ite_eq_right h, if_neg (by simp [this])]; simp [tv]

theorem tXw_cyc (M d : ℕ) (hM : 0 < M) (hdM : d ∣ M) (xs : List ℂ) (C : ℕ → Terms)
    (c : ℕ → ℂ) (q : ℂ) (hq : q ≠ 0) (hc : ∀ k < d, q * c k = tv (om M) xs (C k))
    (os is : List ℕ) :
    tXw d c os is = (rt d)⁻¹ ^ (os.length + is.length) * q⁻¹ * tv (om M) xs (tXWT M C d os is) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
  obtain ⟨r, hr⟩ := hdM
  have hMd : M / d = r := by rw [hr, Nat.mul_div_cancel_left _ hd]
  have hom : om d = om M ^ r := om_sub M d r hM hr
  unfold tXw tXWT
  rw [fsum_list, tv_flatMap, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hck : c k = q⁻¹ * tv (om M) xs (C k) := by
    rw [← hc k (List.mem_range.1 hk), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  rw [hck, prod_fou, prod_conj_fou, conj_om_pow d hd, hMd, hom, tv_tshift]
  simp only [← pow_mul, pow_add]
  ring

theorem tensorW_cyc (E : Env) (M : ℕ) (xs : List ℂ) (hx : ∀ x ∈ xs, x ≠ 0)
    (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (hM : 0 < M) (k : Kind)
    (d ph : ℕ) (hdM : d ∣ M)
    (hφ : k.phased = true → k.noZW = true →
      ∀ j < d, ex (E.phase ph j) = om M ^ (P ph j).1 * mono xs (P ph j).2)
    (hC : k.noZW = false →
      (Q ph : ℂ) ≠ 0 ∧ ∀ j < d, (Q ph : ℂ) * E.coef ph j = tv (om M) xs (C ph j))
    (os is : List ℕ) :
    tensor E k d ph os is = (rt d)⁻¹ ^ sqcW E.shape k d os.length is.length *
      ((Q ph : ℂ)⁻¹) ^ qcW E.shape k * tv (om M) xs (tensorW E.shape M P C k d ph os is) := by
  induction k generalizing os is with
  | ZW =>
    obtain ⟨hq, hc⟩ := hC rfl
    show tZw d (E.coef ph) (os ++ is) = (rt d)⁻¹ ^ 0 * ((Q ph : ℂ)⁻¹) ^ 1 *
      tv (om M) xs (tZWT (C ph) d (os ++ is))
    rw [pow_zero, pow_one, one_mul]
    exact tZw_cyc M d xs (C ph) _ _ hq hc _
  | XW =>
    obtain ⟨hq, hc⟩ := hC rfl
    show tXw d (E.coef ph) os is = (rt d)⁻¹ ^ (os.length + is.length) * ((Q ph : ℂ)⁻¹) ^ 1 *
      tv (om M) xs (tXWT M (C ph) d os is)
    rw [pow_one]
    exact tXw_cyc M d hM hdM xs (C ph) _ _ hq hc os is
  | G =>
    obtain ⟨hq, hc⟩ := hC rfl
    rcases os with _ | ⟨_, _⟩ <;> rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorW, sqcW, sqc, qcW, pow_zero, pow_one, one_mul]
    all_goals first
      | simp [tv]; done
      | split_ifs with hi
        · rw [← hc _ hi, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
        · simp [tv]
  | Bun m b ih =>
    simp only [tensor, tensorW, sqcW, qcW, tv_foldr_tmul _ _ hx, List.map_map, copyOuts,
      copyIns, Env.shape]
    have : ∀ i, tensor E b d ph (copyLegs E.mult d i (b.outCs os.length) os)
        (copyLegs E.mult d i (b.inCs is.length) is) =
        (rt d)⁻¹ ^ sqcW E.shape b d os.length is.length *
          (((Q ph : ℂ)⁻¹) ^ qcW E.shape b *
          tv (om M) xs (tensorW E.shape M P C b d ph (copyLegs E.mult d i (b.outCs os.length) os)
            (copyLegs E.mult d i (b.inCs is.length) is))) := by
      intro i
      rw [← mul_assoc, ih hφ hC, show (copyLegs E.mult d i (b.outCs os.length) os).length =
        os.length from copyOuts_length E b d i os, show (copyLegs E.mult d i (b.inCs is.length)
        is).length = is.length from copyIns_length E b d i is]
    simp only [this, prod_pow_mul, List.length_range, mul_assoc]
    all_goals rfl
  | Z =>
    have h := tensor_cyc E M xs hx P hM .Z rfl d ph hdM (hφ rfl rfl) os is
    rw [show qcW E.shape .Z = 0 from rfl, pow_zero, mul_one]
    exact h
  | X =>
    have h := tensor_cyc E M xs hx P hM .X rfl d ph hdM (hφ rfl rfl) os is
    rw [show qcW E.shape .X = 0 from rfl, pow_zero, mul_one]
    exact h
  | F =>
    rw [show qcW E.shape .F = 0 from rfl, pow_zero, mul_one]
    show tensor E .F d ph os is = (rt d)⁻¹ ^ sqc E.shape .F d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .F d ph os is)
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
    obtain ⟨q, hq⟩ := hdM
    have hMd : M / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
    rcases os with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [fou, hMd, om_sub M d q hM hq, ← pow_mul, rt, div_eq_mul_inv, mul_comm, mono_nil]
  | T =>
    rw [show qcW E.shape .T = 0 from rfl, pow_zero, mul_one]
    show tensor E .T d ph os is = (rt d)⁻¹ ^ sqc E.shape .T d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .T d ph os is)
    rcases os with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [tc, tT, mono_nil]
  | Ti =>
    rw [show qcW E.shape .Ti = 0 from rfl, pow_zero, mul_one]
    show tensor E .Ti d ph os is = (rt d)⁻¹ ^ sqc E.shape .Ti d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .Ti d ph os is)
    rcases os with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [tc, tTi, mono_nil]
  | W =>
    rw [show qcW E.shape .W = 0 from rfl, pow_zero, mul_one]
    show tensor E .W d ph os is = (rt d)⁻¹ ^ sqc E.shape .W d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .W d ph os is)
    rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [tc, tWZ_eq, mono_nil, Env.shape]
  | B =>
    rw [show qcW E.shape .B = 0 from rfl, pow_zero, mul_one]
    show tensor E .B d ph os is = (rt d)⁻¹ ^ sqc E.shape .B d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .B d ph os is)
    simp [tensor, tensorT, tv]
  | S =>
    rw [show qcW E.shape .S = 0 from rfl, pow_zero, mul_one]
    show tensor E .S d ph os is = (rt d)⁻¹ ^ sqc E.shape .S d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .S d ph os is)
    simp [tensor, tensorT, tv]
  | I =>
    rw [show qcW E.shape .I = 0 from rfl, pow_zero, mul_one]
    show tensor E .I d ph os is = (rt d)⁻¹ ^ sqc E.shape .I d os.length is.length *
      tv (om M) xs (tensorT E.shape M P .I d ph os is)
    rcases os with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [tc, tI, mono_nil]
  | ZP dx dy c =>
    rw [show qcW E.shape (.ZP dx dy c) = 0 from rfl, pow_zero, mul_one]
    show tensor E (.ZP dx dy c) d ph os is =
      (rt d)⁻¹ ^ sqc E.shape (.ZP dx dy c) d os.length is.length *
      tv (om M) xs (tensorT E.shape M P (.ZP dx dy c) d ph os is)
    simp only [tensor, tensorT, sqc, pow_zero, one_mul]
    exact tP_cyc M d c xs hM hdM (os ++ is)
  | ZB cs =>
    have h := tensor_cyc E M xs hx P hM (.ZB cs) rfl d ph hdM (hφ rfl rfl) os is
    rw [show qcW E.shape (.ZB cs) = 0 from rfl, pow_zero, mul_one]
    exact h
  | XB co ci =>
    have h := tensor_cyc E M xs hx P hM (.XB co ci) rfl d ph hdM (hφ rfl rfl) os is
    rw [show qcW E.shape (.XB co ci) = 0 from rfl, pow_zero, mul_one]
    exact h
  | WB cs =>
    rw [show qcW E.shape (.WB cs) = 0 from rfl, pow_zero, mul_one]
    show tensor E (.WB cs) d ph os is = (rt d)⁻¹ ^ sqc E.shape (.WB cs) d os.length is.length *
      tv (om M) xs (tensorT E.shape M P (.WB cs) d ph os is)
    rcases is with _ | ⟨i, _ | ⟨_, _⟩⟩ <;>
      simp only [tensor, tensorT, sqc, tv, List.map_nil, List.sum_nil, mul_zero]
    simp [tc, tWZ_eq, mono_nil, Env.shape]

/-- A node's entry without its `(√d)⁻¹` and `(Q ph)⁻¹` factors as a formal sum. -/
def valW (E : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (σ : ℕ → ℕ)
    (n : Node) : Terms :=
  if isBS n then valBS E σ n
  else tensorW E M P C n.kind (E.dimv n.dim) n.ph (n.outs.map σ) (n.ins.map σ)

/-- A node's number of `(√d)⁻¹` factors. -/
def sqNW (E : Shape) (n : Node) : ℕ :=
  if isBS n then 0 else sqcW E n.kind (E.dimv n.dim) n.outs.length n.ins.length

/-- A node's number of `(Q ph)⁻¹` factors. -/
def qNW (E : Shape) (n : Node) : ℕ := if isBS n then 0 else qcW E n.kind

/-- `M` is a multiple of the node's dimension; its phase vector is among the vectors `fs`
known at every index, or `keys` lists its phase entries, or `ckeys` its coefficient entries. -/
def nodeOKW (E : Shape) (M : ℕ) (keys ckeys : List (ℕ × ℕ)) (fs : List ℕ) (n : Node) : Bool :=
  isBS n || (M % E.dimv n.dim == 0 && (!n.kind.phased || (n.kind.noZW && fs.contains n.ph) ||
    (List.range (E.dimv n.dim)).all fun j =>
      if n.kind.noZW then keys.contains (n.ph, j) else ckeys.contains (n.ph, j)))

/-- The pairs `(i, j)` with `j < d` for each block `(i, d)`. -/
def kgen (bl : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bl.flatMap fun b => (List.range b.2).map fun j => (b.1, j)

/-- Some block `(i, d')` of `bl` has `i = ph` and `d ≤ d'`. -/
def blOK (bl : List (ℕ × ℕ)) (ph d : ℕ) : Bool := bl.any fun b => b.1 == ph && decide (d ≤ b.2)

/-- `nodeOKW` with the key lists given by blocks. -/
def nodeOKWB (E : Shape) (M : ℕ) (bl cbl : List (ℕ × ℕ)) (fs : List ℕ) (n : Node) : Bool :=
  isBS n || (M % E.dimv n.dim == 0 && (!n.kind.phased || (n.kind.noZW && fs.contains n.ph) ||
    if n.kind.noZW then blOK bl n.ph (E.dimv n.dim) else blOK cbl n.ph (E.dimv n.dim)))

theorem blOK_range (bl : List (ℕ × ℕ)) (ph d : ℕ) (h : blOK bl ph d = true) :
    (List.range d).all (fun j => (kgen bl).contains (ph, j)) = true := by
  simp only [blOK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨b, hb, rfl, hd⟩ := h
  simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem, kgen, List.mem_flatMap,
    List.mem_map]
  exact fun j hj => ⟨b, hb, j, by omega, rfl⟩

theorem nodeOKWB_ok (E : Shape) (M : ℕ) (bl cbl : List (ℕ × ℕ)) (fs : List ℕ) (n : Node)
    (h : nodeOKWB E M bl cbl fs n = true) : nodeOKW E M (kgen bl) (kgen cbl) fs n = true := by
  unfold nodeOKWB at h
  unfold nodeOKW
  by_cases hz : n.kind.noZW = true
  · have k := blOK_range bl n.ph (E.dimv n.dim)
    simp only [hz, if_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h k ⊢
    tauto
  · have k := blOK_range cbl n.ph (E.dimv n.dim)
    simp only [hz, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h k ⊢
    tauto

theorem allOKWB (E : Shape) (M : ℕ) (keys ckeys bl cbl : List (ℕ × ℕ)) (fs : List ℕ)
    (ns : List Node) (h : ns.all (nodeOKWB E M bl cbl fs) = true) (hk : kgen bl = keys)
    (hc : kgen cbl = ckeys) : ns.all (nodeOKW E M keys ckeys fs) = true := by
  subst hk hc
  simp only [List.all_eq_true] at h ⊢
  exact fun n hn => nodeOKWB_ok E M bl cbl fs n (h n hn)

/-- Each listed coefficient entry is `(Q ph)⁻¹` times its formal sum. -/
def CoefOK (E : Env) (M : ℕ) (xs : List ℂ) (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) :
    List (ℕ × ℕ) → Prop
  | [] => True
  | e :: l => (Q e.1 : ℂ) ≠ 0 ∧ (Q e.1 : ℂ) * E.coef e.1 e.2 = tv (om M) xs (C e.1 e.2) ∧
      CoefOK E M xs C Q l

theorem CoefOK.get {E : Env} {M : ℕ} {xs : List ℂ} {C : ℕ → ℕ → Terms} {Q : ℕ → ℕ}
    {keys : List (ℕ × ℕ)} (h : CoefOK E M xs C Q keys) {e : ℕ × ℕ} (he : e ∈ keys) :
    (Q e.1 : ℂ) ≠ 0 ∧ (Q e.1 : ℂ) * E.coef e.1 e.2 = tv (om M) xs (C e.1 e.2) := by
  induction keys with
  | nil => simp at he
  | cons a l ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h.1, h.2.1⟩
    · exact ih h.2.2 he

theorem val_cycW (E : Env) (M : ℕ) (gs : List ℝ) (P : ℕ → ℕ → ℕ × List ℤ)
    (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ)) (fs : List ℕ) (hM : 0 < M)
    (hph : PhOK E M gs P keys) (hco : CoefOK E M (gs.map ex) C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono (gs.map ex) (P i k).2)
    (σ : ℕ → ℕ) (n : Node) (hok : nodeOKW E.shape M keys ckeys fs n = true) :
    val E σ n = (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n * ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n *
      tv (om M) (gs.map ex) (valW E.shape M P C σ n) := by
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
        ex (E.phase ph j) = om M ^ (P ph j).1 * mono (gs.map ex) (P ph j).2 := by
      intro hph' hk j hj
      rcases hkeys0 hph' with ⟨_, hzs⟩ | hall
      · exact hf ph hzs j
      have := hall j hj
      rw [if_pos hk, List.contains_iff_mem] at this
      exact hph.get (e := (ph, j)) this
    have hc : kind.noZW = false → (Q ph : ℂ) ≠ 0 ∧ ∀ j < E.dimv dim,
        (Q ph : ℂ) * E.coef ph j = tv (om M) (gs.map ex) (C ph j) := by
      intro hk
      have key : ∀ j < E.dimv dim, (ph, j) ∈ ckeys := by
        intro j hj
        rcases hkeys0 (Kind.phased_of_noZW kind hk) with ⟨h1, _⟩ | hall
        · rw [hk] at h1; exact absurd h1 (by simp)
        have := hall j hj
        rw [if_neg (by simp [hk]), List.contains_iff_mem] at this
        exact this
      exact ⟨(hco.get (e := (ph, 0)) (key 0 hd)).1, fun j hj => (hco.get (e := (ph, j)) (key j hj)).2⟩
    rw [val_tensor E σ kind hb', tensorW_cyc E M (gs.map ex) (ex_atoms_ne gs) P C Q hM kind _ ph
      (Nat.dvd_of_mod_eq_zero hmod) hp hc]
    simp [valW, sqNW, qNW, hn, Env.shape]

/-! ## Formal entries -/

/-- The product of the node entries as one formal sum. -/
def prodW (E : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (ns : List Node)
    (σ : ℕ → ℕ) : Terms :=
  ns.foldr (fun n acc => tmul (valW E M P C σ n) acc) (tc 1)

/-- The sum over the labels `ls` of formal sums. -/
def sumLT (D : ℕ → ℕ) : List ℕ → ((ℕ → ℕ) → Terms) → (ℕ → ℕ) → Terms
  | [], f, σ => f σ
  | l :: ls, f, σ => (List.range (D l)).flatMap fun j => sumLT D ls f (Function.update σ l j)

/-- Each node's dimension, number of `(√d)⁻¹` factors, denominator and number of
denominator factors. -/
def sqLW (E : Shape) (Q : ℕ → ℕ) (N : Net) : List (ℕ × ℕ × ℕ × ℕ) :=
  N.nodes.map fun n => (E.dimv n.dim, sqNW E n, Q n.ph, qNW E n)

/-- The product of a network's `(√d)⁻¹` and denominator factors. -/
noncomputable def KW (E : Shape) (Q : ℕ → ℕ) (N : Net) : ℂ :=
  ((sqLW E Q N).map fun t => (rt t.1)⁻¹ ^ t.2.1 * ((t.2.2.1 : ℂ))⁻¹ ^ t.2.2.2).prod

/-- The unpaired roots `√d` and the denominator of a `sqLW` list, from the roots `o` and the
denominator `D` so far; two factors `(√d)⁻¹` pair to `d⁻¹`. -/
def kwAcc : List (ℕ × ℕ × ℕ × ℕ) → List ℕ → ℕ → List ℕ × ℕ
  | [], o, D => (o, D)
  | (d, c, q, k) :: t, o, D =>
    if c % 2 = 0 then kwAcc t o (D * d ^ (c / 2) * q ^ k)
    else if d ∈ o then kwAcc t (o.erase d) (D * d ^ (c / 2) * q ^ k * d)
    else kwAcc t (d :: o) (D * d ^ (c / 2) * q ^ k)

/-- The unpaired roots and the denominator of a `sqLW` list. -/
def kwNF (sq : List (ℕ × ℕ × ℕ × ℕ)) : List ℕ × ℕ := kwAcc sq [] 1

/-- The product of `(√d)⁻¹` over `o`. -/
noncomputable def rtInv (o : List ℕ) : ℂ := (o.map fun d => (rt d)⁻¹).prod

theorem rt_inv_pow (d c : ℕ) :
    (rt d)⁻¹ ^ c = (rt d)⁻¹ ^ (c % 2) * (((d ^ (c / 2) : ℕ) : ℂ))⁻¹ := by
  conv_lhs => rw [← Nat.div_add_mod c 2, pow_add, pow_mul, inv_pow (rt d) 2, rt_sq']
  push_cast
  ring

theorem kwAcc_val : ∀ (sq : List (ℕ × ℕ × ℕ × ℕ)) (o : List ℕ) (D : ℕ),
    rtInv o * ((D : ℂ))⁻¹ *
        (sq.map fun t => (rt t.1)⁻¹ ^ t.2.1 * ((t.2.2.1 : ℂ))⁻¹ ^ t.2.2.2).prod =
      rtInv (kwAcc sq o D).1 * (((kwAcc sq o D).2 : ℂ))⁻¹
  | [], o, D => by simp [kwAcc]
  | (d, c, q, k) :: t, o, D => by
    have ih := kwAcc_val t
    set P := (t.map fun t => (rt t.1)⁻¹ ^ t.2.1 * ((t.2.2.1 : ℂ))⁻¹ ^ t.2.2.2).prod
    rw [List.map_cons, List.prod_cons, rt_inv_pow d c]
    simp only [kwAcc]
    split_ifs with h1 h2
    · rw [← ih, h1]
      push_cast
      ring
    · rw [← ih, show c % 2 = 1 by omega]
      have hp : rtInv o = (rt d)⁻¹ * rtInv (o.erase d) :=
        (List.prod_map_erase (fun d => (rt d)⁻¹) h2).symm
      have hs : (rt d)⁻¹ * (rt d)⁻¹ = ((d : ℂ))⁻¹ := by rw [← mul_inv, rt_sq]
      rw [hp]
      push_cast
      linear_combination (rtInv (o.erase d) * ((D : ℂ))⁻¹ * (((d : ℂ) ^ (c / 2)))⁻¹ *
        ((q : ℂ))⁻¹ ^ k * P) * hs
    · rw [← ih, show c % 2 = 1 by omega]
      simp only [rtInv, List.map_cons, List.prod_cons]
      push_cast
      ring

theorem KW_nf (E : Shape) (Q : ℕ → ℕ) (N : Net) (o : List ℕ) (D : ℕ)
    (h : kwNF (sqLW E Q N) = (o, D)) : KW E Q N = rtInv o * ((D : ℂ))⁻¹ := by
  unfold kwNF at h
  have := kwAcc_val (sqLW E Q N) [] 1
  rw [h] at this
  rw [KW, ← this]
  simp [rtInv]

theorem prodVal_W (E : Env) (M : ℕ) (gs : List ℝ) (P : ℕ → ℕ → ℕ × List ℤ)
    (C : ℕ → ℕ → Terms) (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ)) (fs : List ℕ) (hM : 0 < M)
    (hph : PhOK E M gs P keys) (hco : CoefOK E M (gs.map ex) C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono (gs.map ex) (P i k).2)
    (ns : List Node) (hok : ns.all (nodeOKW E.shape M keys ckeys fs) = true) (σ : ℕ → ℕ) :
    prodVal E ns σ = (ns.map fun n => (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n *
      ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n).prod * tv (om M) (gs.map ex) (prodW E.shape M P C ns σ) := by
  induction ns with
  | nil => simp [prodVal, prodW, tv_tc]
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have := ih hok.2
    simp only [prodVal, List.map_cons, List.prod_cons, prodW, List.foldr_cons] at this ⊢
    rw [tv_mul _ _ (ex_atoms_ne gs), val_cycW E M gs P C Q keys ckeys fs hM hph hco hf σ n hok.1, this]
    ring

theorem sumOver_sumLT (M : ℕ) (xs : List ℂ) (D : ℕ → ℕ) (K : ℂ) (g : (ℕ → ℕ) → ℂ)
    (f : (ℕ → ℕ) → Terms) (hf : ∀ τ, g τ = K * tv (om M) xs (f τ)) (ls : List ℕ)
    (σ : ℕ → ℕ) : sumOver D ls g σ = K * tv (om M) xs (sumLT D ls f σ) := by
  induction ls generalizing σ with
  | nil => exact hf σ
  | cons l ls ih =>
    simp only [sumOver, sumLT, tv_flatMap, fsum_list, ih, List.sum_map_mul_left]

/-- A network's entry as `KW` times a formal sum. -/
theorem eval_W (E : Env) (M : ℕ) (gs : List ℝ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (Q : ℕ → ℕ) (keys ckeys : List (ℕ × ℕ)) (fs : List ℕ) (N : Net) (σ : ℕ → ℕ) (hM : 0 < M)
    (hok : N.nodes.all (nodeOKW E.shape M keys ckeys fs) = true) (hph : PhOK E M gs P keys)
    (hco : CoefOK E M (gs.map ex) C Q ckeys)
    (hf : ∀ i ∈ fs, ∀ k, ex (E.phase i k) = om M ^ (P i k).1 * mono (gs.map ex) (P i k).2) :
    eval E N σ = KW E.shape Q N *
      tv (om M) (gs.map ex) (sumLT E.shape.dim N.int (prodW E.shape M P C N.nodes) σ) := by
  unfold eval KW
  have : ((sqLW E.shape Q N).map fun t => (rt t.1)⁻¹ ^ t.2.1 * ((t.2.2.1 : ℂ))⁻¹ ^ t.2.2.2) =
      N.nodes.map fun n => (rt (E.dimv n.dim))⁻¹ ^ sqNW E.shape n *
        ((Q n.ph : ℂ)⁻¹) ^ qNW E.shape n := by simp [sqLW, Env.shape]
  rw [this, show E.shape.dim = labDim E from rfl]
  exact sumOver_sumLT M _ _ _ _ _ (prodVal_W E M gs P C Q keys ckeys fs hM hph hco hf N.nodes hok) _ _

/-- A phase `n / den` in turns as a power of `om M` when `M = den q`. -/
theorem ex_tab (M den q : ℕ) (hM : 0 < M) (hq : M = den * q) (n : ℤ) (dr : ℝ)
    (hdr : dr = den) : ex ((n : ℝ) / dr) = om M ^ ((n * q) % (M : ℤ)).toNat := by
  have hd : (den : ℝ) ≠ 0 := by
    rintro h
    have : den = 0 := by exact_mod_cast h
    subst this; simp at hq; omega
  have hMr : (M : ℝ) = den * q := by exact_mod_cast hq
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hnn : 0 ≤ n * q % (M : ℤ) := Int.emod_nonneg _ hM0
  have h2 : (n * q : ℤ) = M * (n * q / M) + n * q % M := by
    exact (Int.mul_ediv_add_emod (n * q) M).symm
  have h2r : (n : ℝ) * q = (M : ℝ) * ((n * q / M : ℤ) : ℝ) + ((n * q % M : ℤ) : ℝ) := by
    exact_mod_cast h2
  apply ex_of M ((n * q) % (M : ℤ)).toNat (n * q / M) hM
  rw [show (((n * q % (M : ℤ)).toNat : ℕ) : ℝ) = ((n * q % (M : ℤ) : ℤ) : ℝ) by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hnn], hdr]
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  rw [hMr] at h2r ⊢
  linear_combination (den : ℝ) * h2r

/-! ## Residues -/

/-- A formal sum at `ζ ↦ w` in `ZMod p`, atoms read as `1`. -/
def tmv (p w : ℕ) (t : Terms) : ZMod p :=
  (t.map fun q => (q.1 : ZMod p) * (w : ZMod p) ^ q.2.1).sum

theorem tmv_append (p w : ℕ) (a b : Terms) : tmv p w (a ++ b) = tmv p w a + tmv p w b := by
  simp [tmv]

theorem tmv_flatMap {α : Type*} (p w : ℕ) (l : List α) (f : α → Terms) :
    tmv p w (l.flatMap f) = (l.map fun x => tmv p w (f x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, tmv_append, ih, List.map_cons, List.sum_cons]

theorem tmv_tc (p w : ℕ) (c : ℤ) : tmv p w (tc c) = c := by simp [tmv, tc]

theorem tmv_mul (p w : ℕ) (a b : Terms) : tmv p w (tmul a b) = tmv p w a * tmv p w b := by
  induction a with
  | nil => simp [tmul, tmv]
  | cons q a ih =>
    have : tmul (q :: a) b =
        (b.map fun r => (q.1 * r.1, q.2.1 + r.2.1, kadd q.2.2 r.2.2)) ++ tmul a b := by
      simp [tmul, List.flatMap_cons]
    rw [this, tmv_append, ih]
    simp only [tmv, List.map_cons, List.sum_cons, List.map_map, add_mul]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, Int.cast_mul, pow_add]
    ring

/-- A formal sum as an integer polynomial, atoms read as `1`. -/
noncomputable def tpoly (t : Terms) : ℤ[X] := (t.map fun q => C q.1 * X ^ q.2.1).sum

theorem mono_nil_left (ks : List ℤ) : mono [] ks = 1 := by cases ks <;> rfl

theorem aeval_tpoly (z : ℂ) (t : Terms) : aeval z (tpoly t) = tv z [] t := by
  induction t with
  | nil => simp [tpoly, tv]
  | cons q t ih =>
    simp only [tpoly, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, tv_cons, mono_nil_left]
    simp

theorem eval₂_tpoly (p w : ℕ) (t : Terms) :
    (tpoly t).eval₂ (Int.castRingHom (ZMod p)) (w : ZMod p) = tmv p w t := by
  induction t with
  | nil => simp [tpoly, tmv]
  | cons q t ih =>
    simp only [tpoly, tmv, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval₂_add, ih]
    simp

/-- A formal sum vanishing at `om M` vanishes mod `p` at an element of order `M`. -/
theorem tmv_eq_zero (p w M : ℕ) [Fact p.Prime] (hM : 0 < M)
    (hw : IsPrimitiveRoot (w : ZMod p) M) (t : Terms) (h : tv (om M) [] t = 0) :
    tmv p w t = 0 := by
  have hp := om_prim M hM
  have hroot : aeval (om M) (tpoly t) = 0 := by rw [aeval_tpoly]; exact h
  have hdvd := minpoly.isIntegrallyClosed_dvd (hp.isIntegral hM) hroot
  rw [← cyclotomic_eq_minpoly hp hM] at hdvd
  obtain ⟨g, hg⟩ := hdvd
  rw [← eval₂_tpoly, hg, eval₂_mul, eval₂_eq_eval_map, map_cyclotomic,
    (hw.isRoot_cyclotomic hM).eq_zero, zero_mul]

/-- `b ^ e % p` by squaring, `k` bits of `e`. -/
def pm (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | k + 1, b, e =>
    if e = 0 then 1 % p
    else if e % 2 = 1 then pm p k (b * b % p) (e / 2) * b % p else pm p k (b * b % p) (e / 2)

theorem pm_eq (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k → pm p k b e = b ^ e % p := by
  intro k
  induction k with
  | zero => intro b e h; simp at h; subst h; simp [pm]
  | succ k ih =>
    intro b e h
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      rw [ih _ _ hlt, ← Nat.pow_mod, Nat.mod_mul_mod]
      congr 1
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega]
      ring
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      rw [ih _ _ hlt, ← Nat.pow_mod]
      congr 1
      conv_rhs => rw [show e = 2 * (e / 2) by omega]
      ring

theorem prime_mem_of_dvd (q : ℕ) (hq : q.Prime) :
    ∀ (ps : List (ℕ × ℕ)), (∀ x ∈ ps, x.1.Prime) → q ∣ (ps.map fun x => x.1 ^ x.2).prod →
      ∃ x ∈ ps, x.1 = q := by
  intro ps
  induction ps with
  | nil => intro _ h; simp at h; exact absurd h hq.ne_one
  | cons a ps ih =>
    intro hps h
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hps a (by simp))).1 (hq.dvd_of_dvd_pow h1)
      exact ⟨a, by simp, this.symm⟩
    · obtain ⟨x, hx, e⟩ := ih (fun x hx => hps x (by simp [hx])) h1
      exact ⟨x, by simp [hx], e⟩

/-- `w` has order `M` mod the prime `p`, from the prime factors `ps` of `M` and powers by
`b`-bit square-and-multiply. -/
theorem prim_ofB (b p w M : ℕ) [Fact p.Prime] (hM : 0 < M) (hMb : M < 2 ^ b)
    (ps : List (ℕ × ℕ)) (hfac : (ps.map fun x => x.1 ^ x.2).prod = M)
    (hps : ∀ x ∈ ps, x.1.Prime) (h1 : pm p b w M = 1)
    (h2 : ps.all (fun x => pm p b w (M / x.1) != 1) = true) :
    IsPrimitiveRoot (w : ZMod p) M := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have key : ∀ l, l < 2 ^ b → ((w : ZMod p) ^ l = 1 ↔ pm p b w l = 1) := by
    intro l hl
    rw [pm_eq p b w l hl, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp1]
  have ho : orderOf (w : ZMod p) = M := by
    refine orderOf_eq_of_pow_and_pow_div_prime hM ((key M hMb).2 h1) ?_
    intro q hq hqM
    obtain ⟨x, hx, rfl⟩ := prime_mem_of_dvd q hq ps hps (hfac ▸ hqM)
    have := List.all_eq_true.1 h2 x hx
    simp only [bne_iff_ne, ne_eq] at this
    exact fun h => this ((key _ (lt_of_le_of_lt (Nat.div_le_self _ _) hMb)).1 h)
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

/-- `w` has order `M` mod the prime `p`, from the prime factors `ps` of `M`. -/
theorem prim_of (p w M : ℕ) [Fact p.Prime] (hM : 0 < M) (hMb : M < 2 ^ 64)
    (ps : List (ℕ × ℕ)) (hfac : (ps.map fun x => x.1 ^ x.2).prod = M)
    (hps : ∀ x ∈ ps, x.1.Prime) (h1 : pm p 64 w M = 1)
    (h2 : ps.all (fun x => pm p 64 w (M / x.1) != 1) = true) :
    IsPrimitiveRoot (w : ZMod p) M :=
  prim_ofB 64 p w M hM hMb ps hfac hps h1 h2

theorem pow_eq_one_of (p w M : ℕ) (h1 : w ^ M % p = 1) : (w : ZMod p) ^ M = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]

/-- A formal sum at `ζ ↦ w` mod `p`, atoms read as `1`. -/
def tmN (p w M : ℕ) (t : Terms) : ℕ :=
  t.foldr (fun q acc => ((q.1 % (p : ℤ)).toNat * pm p M w (q.2.1 % M) + acc) % p) 0

/-- `tmN_cast` for every `M`. -/
theorem tmN_castW (p w M : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (t : Terms) : (tmN p w M t : ZMod p) = tmv p w t := by
  induction t with
  | nil => simp [tmN, tmv]
  | cons q t ih =>
    simp only [tmN, List.foldr_cons] at ih ⊢
    rw [pm_eq p M w _ ((Nat.mod_lt _ hM0).trans M.lt_two_pow_self)]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [ih]
    have h1 : (((q.1 % (p : ℤ)).toNat : ℕ) : ZMod p) = (q.1 : ZMod p) := by
      have hnn : 0 ≤ q.1 % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp)
      rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
    have h2 : (w : ZMod p) ^ (q.2.1 % M) = (w : ZMod p) ^ q.2.1 := by
      conv_rhs => rw [← Nat.div_add_mod q.2.1 M, pow_add, pow_mul, hw, one_pow, one_mul]
    rw [h1, h2]
    simp [tmv]

theorem tmN_cast (p w M : ℕ) (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M)
    (hMb : M ≤ 2 ^ 64) (t : Terms) : (tmN p w M t : ZMod p) = tmv p w t :=
  tmN_castW p w M hp hw hM0 t

/-! ## Sums over labels in a commutative ring -/

section sums

variable {R : Type*} [CommRing R] (D : ℕ → ℕ)

/-- The sum over the labels `ls`, each over its dimension, of `f`. -/
def sumR : List ℕ → ((ℕ → ℕ) → R) → (ℕ → ℕ) → R
  | [], f, σ => f σ
  | l :: ls, f, σ => ∑ j ∈ range (D l), sumR ls f (Function.update σ l j)

theorem sumR_congr (ls : List ℕ) (f g : (ℕ → ℕ) → R) (σ : ℕ → ℕ)
    (h : ∀ τ, (∀ x ∉ ls, τ x = σ x) → (∀ x ∈ ls, τ x < D x) → f τ = g τ) :
    sumR D ls f σ = sumR D ls g σ := by
  induction ls generalizing σ with
  | nil => exact h σ (fun _ _ => rfl) (by simp)
  | cons l ls ih =>
    refine Finset.sum_congr rfl fun j hj => ih _ fun τ hτ hr => h τ ?_ ?_
    · intro x hx
      rw [hτ x (fun h' => hx (List.mem_cons_of_mem _ h'))]
      exact Function.update_of_ne (by rintro rfl; exact hx List.mem_cons_self) _ _
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · by_cases hm : x ∈ ls
        · exact hr x hm
        · rw [hτ x hm, Function.update_self]; exact Finset.mem_range.1 hj
      · exact hr x hx'

theorem sumR_append (a b : List ℕ) (f : (ℕ → ℕ) → R) (σ : ℕ → ℕ) :
    sumR D (a ++ b) f σ = sumR D a (sumR D b f) σ := by
  induction a generalizing σ with
  | nil => rfl
  | cons l a ih => exact Finset.sum_congr rfl fun j _ => ih _

theorem sumR_perm {a b : List ℕ} (h : a.Perm b) (f : (ℕ → ℕ) → R) (σ : ℕ → ℕ) :
    sumR D a f σ = sumR D b f σ := by
  induction h generalizing σ with
  | nil => rfl
  | cons l _ ih => exact Finset.sum_congr rfl fun j _ => ih _
  | swap x y l =>
    simp only [sumR]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Function.update_comm hxy]
  | trans _ _ ih₁ ih₂ => exact (ih₁ σ).trans (ih₂ σ)

end sums

theorem fsum_listR {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d : ℕ) :
    ∑ k ∈ range d, f k = ((List.range d).map f).sum := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem tmv_sumLT (p w : ℕ) (D : ℕ → ℕ) (f : (ℕ → ℕ) → Terms) (ls : List ℕ) (σ : ℕ → ℕ) :
    tmv p w (sumLT D ls f σ) = sumR D ls (fun τ => tmv p w (f τ)) σ := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih => simp only [sumLT, sumR, tmv_flatMap, ih, fsum_listR]

theorem tmv_prodW (p w : ℕ) (E : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (ns : List Node) (σ : ℕ → ℕ) :
    tmv p w (prodW E M P C ns σ) = (ns.map fun n => tmv p w (valW E M P C σ n)).prod := by
  induction ns with
  | nil => simp [prodW, tmv_tc]
  | cons n ns ih =>
    simp only [prodW, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [tmv_mul, ih]

/-! ## Residue factors -/

/-- A table of residues, nested one level per label. -/
inductive RT where
  | leaf : ℕ → RT
  | nil : RT
  | cons : RT → RT → RT
  deriving DecidableEq, Repr

/-- The level of subtables `cs`. -/
def RT.node (cs : List RT) : RT := cs.foldr RT.cons RT.nil

/-- The `k`-th subtable of a level; a leaf is its own subtable. -/
def RT.child : RT → ℕ → RT
  | .cons h _, 0 => h
  | .cons _ t, k + 1 => RT.child t k
  | .leaf v, _ => .leaf v
  | .nil, _ => .leaf 0

/-- The entry of a table at `σ`, its levels read at the labels `ls` in order. -/
def RT.get (σ : ℕ → ℕ) : List ℕ → RT → ℕ
  | [], .leaf v => v
  | [], _ => 0
  | l :: ls, T => RT.get σ ls (T.child (σ l))

/-- A scope of labels and a residue table with one level per label of it. -/
structure RFac where
  scope : List ℕ
  table : RT
  deriving DecidableEq, Repr

/-- A residue factor's entry at an assignment. -/
def RFac.at (F : RFac) (σ : ℕ → ℕ) : ℕ := F.table.get σ F.scope

/-- The product of factor entries in `ZMod p`. -/
def rprod (p : ℕ) (Fs : List RFac) (σ : ℕ → ℕ) : ZMod p := (Fs.map fun F => (F.at σ : ZMod p)).prod

/-- The product of factor entries mod `p`. -/
def rfold (p : ℕ) (Fs : List RFac) (σ : ℕ → ℕ) : ℕ := Fs.foldr (fun F acc => F.at σ * acc % p) 1

theorem rfold_cast (p : ℕ) (Fs : List RFac) (σ : ℕ → ℕ) : (rfold p Fs σ : ZMod p) = rprod p Fs σ := by
  induction Fs with
  | nil => simp [rfold, rprod]
  | cons F Fs ih =>
    simp only [rfold, rprod, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ZMod.natCast_mod, Nat.cast_mul, ih]

theorem RT.get_congr (σ τ : ℕ → ℕ) : ∀ (ls : List ℕ) (T : RT), (∀ l ∈ ls, σ l = τ l) →
    T.get σ ls = T.get τ ls := by
  intro ls
  induction ls with
  | nil => intro T _; cases T <;> rfl
  | cons l ls ih =>
    intro T h
    simp only [RT.get, h l List.mem_cons_self]
    exact ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem RFac.at_congr (F : RFac) (σ τ : ℕ → ℕ) (h : ∀ l ∈ F.scope, σ l = τ l) :
    F.at σ = F.at τ := RT.get_congr σ τ F.scope F.table h

theorem rprod_congr (p : ℕ) (Fs : List RFac) (σ τ : ℕ → ℕ)
    (h : ∀ F ∈ Fs, ∀ l ∈ F.scope, σ l = τ l) : rprod p Fs σ = rprod p Fs τ := by
  unfold rprod
  congr 1
  exact List.map_congr_left fun F hF => by rw [F.at_congr σ τ (h F hF)]

theorem rprod_filter (p : ℕ) (q : RFac → Bool) (Fs : List RFac) (σ : ℕ → ℕ) :
    rprod p Fs σ = rprod p (Fs.filter fun F => !q F) σ * rprod p (Fs.filter q) σ := by
  induction Fs with
  | nil => simp [rprod]
  | cons F Fs ih =>
    simp only [rprod, List.filter_cons] at ih ⊢
    cases q F <;> simp [ih] <;> ring

/-- A node's factor holds its residues with its labels in `U` read from `σ`, and covers its
other labels. -/
def leafR (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) : Bool :=
  (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x) &&
    (assigns S.dim F.scope).all fun τ => F.at τ == tmN p w M (valW S M P C (pin U σ τ) n)

theorem valW_congr (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (n : Node)
    (σ τ : ℕ → ℕ) (h : ∀ l ∈ n.outs ++ n.ins, σ l = τ l) : valW S M P C σ n = valW S M P C τ n := by
  have ho : n.outs.map σ = n.outs.map τ :=
    List.map_congr_left fun l hl => h l (List.mem_append_left _ hl)
  have hi : n.ins.map σ = n.ins.map τ :=
    List.map_congr_left fun l hl => h l (List.mem_append_right _ hl)
  simp only [valW, valBS, ho, hi]

/-- `leafR_val` for every `M`. -/
theorem leafR_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac)
    (h : leafR S M P C p w U σ n F = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) := by
  simp only [leafR, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover S.dim F.scope τ hτ
  rw [F.at_congr τ ρ fun l hl => (hρτ l hl).symm, h.2 ρ hρ, tmN_castW p w M hp hw hM0]
  congr 1
  refine valW_congr S M P C n τ (pin U σ ρ) fun l hl => ?_
  unfold pin
  by_cases hu : l ∈ U
  · simp [hu, hU l hu]
  · have hF : l ∈ F.scope := (h.1 l hl).resolve_right hu
    simp [hu, hρτ l hF]

theorem leafR_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac)
    (h : leafR S M P C p w U σ n F = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) :=
  leafR_valW S M P C p w hp hw hM0 U σ n F h τ hτ hU

/-- Summing `l` out of the factors of `Fs` containing it gives `new`. -/
def elimR (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) : Bool :=
  let ins := Fs.filter fun F => F.scope.contains l
  !new.scope.contains l &&
    (new.scope.all fun x => ins.any fun F => F.scope.contains x) &&
    (ins.all fun F => F.scope.all fun x => x == l || new.scope.contains x) &&
    (assigns D new.scope).all fun τ => new.at τ ==
      ((List.range (D l)).map fun j => rfold p ins (Function.update τ l j)).sum % p

/-- The scope conditions of `elimR`. -/
def elimS (l : ℕ) (Fs : List RFac) (new : RFac) : Bool :=
  let ins := Fs.filter fun F => F.scope.contains l
  !new.scope.contains l &&
    (new.scope.all fun x => ins.any fun F => F.scope.contains x) &&
    (ins.all fun F => F.scope.all fun x => x == l || new.scope.contains x)

/-- The entry condition of `elimR` at `τ`. -/
def elimV (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (τ : ℕ → ℕ) : Bool :=
  new.at τ == ((List.range (D l)).map fun j =>
    rfold p (Fs.filter fun F => F.scope.contains l) (Function.update τ l j)).sum % p

theorem elimR_split (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) :
    elimR p D l Fs new = (elimS l Fs new && (assigns D new.scope).all (elimV p D l Fs new)) :=
  rfl

/-- `τ` with the labels `ls` set to the values `vs`, the first label set last. -/
def setL : List ℕ → List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | l :: ls, v :: vs, τ => Function.update (setL ls vs τ) l v
  | _, _, τ => τ

/-- Every list of values of the labels `ls` below their dimensions. -/
def combos (D : ℕ → ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | l :: ls => (combos D ls).flatMap fun vs => (List.range (D l)).map fun j => j :: vs

theorem assigns_append_mem (D : ℕ → ℕ) (rest : List ℕ) :
    ∀ (pre : List ℕ) (τ' : ℕ → ℕ), τ' ∈ assigns D (pre ++ rest) →
      ∃ vs ∈ combos D pre, ∃ τ ∈ assigns D rest, τ' = setL pre vs τ := by
  intro pre
  induction pre with
  | nil => intro τ' h; exact ⟨[], by simp [combos], τ', by simpa using h, rfl⟩
  | cons l ls ih =>
    intro τ' h
    simp only [List.cons_append, assigns, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨τ1, h1, j, hj, rfl⟩ := h
    obtain ⟨vs, hvs, τ, hτ, rfl⟩ := ih τ1 h1
    refine ⟨j :: vs, ?_, τ, hτ, rfl⟩
    simp only [combos, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨vs, hvs, j, hj, rfl⟩

/-- The entry conditions of `elimR` at the assignments of `rest` with `pre` set to `vs`. -/
def elimC (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (pre rest vs : List ℕ) :
    Bool :=
  (assigns D rest).all fun τ => elimV p D l Fs new (setL pre vs τ)

theorem elimR_chunks (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (pre rest : List ℕ) (hs : new.scope = pre ++ rest) (h0 : elimS l Fs new = true)
    (vss : List (List ℕ)) (hv : combos D pre = vss)
    (h : vss.all (fun vs => elimC p D l Fs new pre rest vs) = true) :
    elimR p D l Fs new = true := by
  rw [elimR_split, h0, Bool.true_and, hs, List.all_eq_true]
  intro τ' hτ'
  obtain ⟨vs, hvs, τ, hτ, rfl⟩ := assigns_append_mem D rest pre τ' hτ'
  rw [hv] at hvs
  have := (List.all_eq_true.1 h) vs hvs
  exact (List.all_eq_true.1 this) τ hτ

/-! ## Eliminations by descent through the tables -/

/-- A cursor's scope after reading the label `x`. -/
def advS (x : ℕ) : List ℕ → List ℕ
  | y :: ys => if y = x then ys else y :: ys
  | [] => []

/-- A cursor after reading the label `x` at the value `v`. -/
def adv1 (x v : ℕ) (c : List ℕ × RT) : List ℕ × RT :=
  match c.1 with
  | y :: ys => if y = x then (ys, c.2.child v) else c
  | [] => c

/-- Cursors after reading the labels `xs` at their values in `σ`. -/
def advAll (σ : ℕ → ℕ) : List ℕ → List (List ℕ × RT) → List (List ℕ × RT)
  | [], cs => cs
  | x :: xs, cs => advAll σ xs (cs.map (adv1 x (σ x)))

/-- Scopes after reading the labels `xs`. -/
def advSAll : List ℕ → List (List ℕ) → List (List ℕ)
  | [], ss => ss
  | x :: xs, ss => advSAll xs (ss.map (advS x))

/-- The product mod `p` of the cursors' leaf values. -/
def rfoldL (p : ℕ) (cs : List (List ℕ × RT)) : ℕ :=
  cs.foldr (fun c acc => RT.get (fun _ => 0) [] c.2 * acc % p) 1

/-- Every entry of a level is the leaf `v`. -/
def RT.allLeaf (v : ℕ) : RT → Bool
  | .nil => true
  | .cons (.leaf u) t => u == v && RT.allLeaf v t
  | _ => false

/-- A level whose entries are all one leaf, as that leaf. -/
def RT.pack : RT → RT
  | .cons (.leaf v) t => if RT.allLeaf v t then .leaf v else .cons (.leaf v) t
  | T => T

/-- The table is the leaf `0`. -/
def RT.isZ : RT → Bool
  | .leaf 0 => true
  | _ => false

/-- A level without its first subtable; a leaf is itself. -/
def RT.rest : RT → RT
  | .cons _ t => t
  | T => T

theorem RT.child_rest : ∀ (T : RT) (k : ℕ), (RT.rest T).child k = T.child (k + 1)
  | .cons _ _, _ => rfl
  | .leaf _, _ => rfl
  | .nil, _ => rfl

/-- A cursor whose next label is `x` moved to the next subtable. -/
def adv1R (x : ℕ) (c : List ℕ × RT) : List ℕ × RT :=
  match c.1 with
  | y :: _ => if y = x then (c.1, c.2.rest) else c
  | [] => c

theorem adv1_adv1R (x v : ℕ) (c : List ℕ × RT) : adv1 x v (adv1R x c) = adv1 x (v + 1) c := by
  obtain ⟨s, T⟩ := c
  cases s with
  | nil => rfl
  | cons y ys =>
    by_cases h : y = x
    · simp [adv1R, adv1, h, RT.child_rest]
    · simp [adv1R, adv1, h]

/-- The sum mod `p` over the first `n` values of `l` of the cursors' products, the cursors
moved one subtable per value. -/
def botS (p l : ℕ) : ℕ → List (List ℕ × RT) → ℕ
  | 0, _ => 0
  | n + 1, cs => (rfoldL p (cs.map (adv1 l 0)) + botS p l n (cs.map (adv1R l))) % p

theorem botS_eq (p l : ℕ) : ∀ (n : ℕ) (cs : List (List ℕ × RT)),
    botS p l n cs = ((List.range n).map fun v => rfoldL p (cs.map (adv1 l v))).sum % p := by
  intro n
  induction n with
  | zero => intro cs; simp [botS]
  | succ n ih =>
    intro cs
    have hm : ∀ v, (cs.map (adv1R l)).map (adv1 l v) = cs.map (adv1 l (v + 1)) := fun v => by
      rw [List.map_map]
      exact List.map_congr_left fun c _ => adv1_adv1R l v c
    rw [botS, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, hm]
    rw [Nat.add_mod_mod]

/-- The table over the labels `xs` of the sum over `l` of the cursors' products, read by
descending through their tables; a level whose entries are one leaf is that leaf, and a
subtable is the leaf `0` once a cursor is. -/
def descR (p : ℕ) (D : ℕ → ℕ) (l : ℕ) : List ℕ → List (List ℕ × RT) → RT
  | [], cs => .leaf (botS p l (D l) cs)
  | x :: xs, cs => if cs.any (fun c => c.2.isZ) then .leaf 0 else
      RT.pack (RT.node ((List.range (D x)).map fun v => descR p D l xs (cs.map (adv1 x v))))

/-- Equality of tables as a `Bool` by structural recursion. -/
def RT.beq : RT → RT → Bool
  | .leaf a, .leaf b => a == b
  | .nil, .nil => true
  | .cons a s, .cons b t => RT.beq a b && RT.beq s t
  | _, _ => false

theorem RT.eq_of_beq : ∀ a b : RT, RT.beq a b = true → a = b
  | .leaf a, .leaf b, h => by simp only [RT.beq, beq_iff_eq] at h; rw [h]
  | .nil, .nil, _ => rfl
  | .cons a s, .cons b t, h => by
    simp only [RT.beq, Bool.and_eq_true] at h
    rw [RT.eq_of_beq a b h.1, RT.eq_of_beq s t h.2]
  | .leaf _, .nil, h | .leaf _, .cons _ _, h | .nil, .leaf _, h | .nil, .cons _ _, h
  | .cons _ _, .leaf _, h | .cons _ _, .nil, h => by simp [RT.beq] at h

/-- `elimR` checked by one descent: the scope conditions, every scope of a factor with `l`
read off by `new.scope` then `l`, and `new.table` the descent's table. -/
def elimT (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) : Bool :=
  let ins := Fs.filter fun F => F.scope.contains l
  elimS l Fs new && (advSAll (new.scope ++ [l]) (ins.map RFac.scope)).all (· == []) &&
    RT.beq new.table (descR p D l new.scope (ins.map fun F => (F.scope, F.table)))

theorem RT.child_node (L : List RT) : ∀ k (h : k < L.length), (RT.node L).child k = L[k]'h := by
  induction L with
  | nil => intro k h; simp at h
  | cons a L ih =>
    intro k h
    cases k with
    | zero => rfl
    | succ k =>
      show (RT.node L).child k = _
      rw [ih k (by simpa using h)]
      rfl

theorem adv1_get (σ : ℕ → ℕ) (x : ℕ) (c : List ℕ × RT) :
    RT.get σ (adv1 x (σ x) c).1 (adv1 x (σ x) c).2 = RT.get σ c.1 c.2 := by
  obtain ⟨s, T⟩ := c
  cases s with
  | nil => rfl
  | cons y ys =>
    by_cases h : y = x
    · subst h; simp [adv1, RT.get]
    · simp [adv1, h]

theorem adv1_fst (x v : ℕ) (c : List ℕ × RT) : (adv1 x v c).1 = advS x c.1 := by
  obtain ⟨s, T⟩ := c
  cases s with
  | nil => rfl
  | cons y ys => by_cases h : y = x <;> simp [adv1, advS, h]

theorem advAll_get (σ : ℕ → ℕ) : ∀ (xs : List ℕ) (cs : List (List ℕ × RT)),
    (advAll σ xs cs).map (fun c => RT.get σ c.1 c.2) = cs.map fun c => RT.get σ c.1 c.2 := by
  intro xs
  induction xs with
  | nil => intro cs; rfl
  | cons x xs ih =>
    intro cs
    simp only [advAll, ih, List.map_map]
    exact List.map_congr_left fun c _ => adv1_get σ x c

theorem advAll_fst (σ : ℕ → ℕ) : ∀ (xs : List ℕ) (cs : List (List ℕ × RT)),
    (advAll σ xs cs).map Prod.fst = advSAll xs (cs.map Prod.fst) := by
  intro xs
  induction xs with
  | nil => intro cs; rfl
  | cons x xs ih =>
    intro cs
    simp only [advAll, advSAll, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => adv1_fst x (σ x) c

theorem advAll_congr (σ τ : ℕ → ℕ) : ∀ (xs : List ℕ) (cs : List (List ℕ × RT)),
    (∀ x ∈ xs, σ x = τ x) → advAll σ xs cs = advAll τ xs cs := by
  intro xs
  induction xs with
  | nil => intro cs _; rfl
  | cons x xs ih =>
    intro cs h
    simp only [advAll, h x List.mem_cons_self]
    exact ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem advAll_append (σ : ℕ → ℕ) : ∀ (xs ys : List ℕ) (cs : List (List ℕ × RT)),
    advAll σ (xs ++ ys) cs = advAll σ ys (advAll σ xs cs) := by
  intro xs
  induction xs with
  | nil => intro ys cs; rfl
  | cons x xs ih => intro ys cs; exact ih ys _

theorem RT.get_leaf (σ : ℕ → ℕ) (v : ℕ) : ∀ ls : List ℕ, RT.get σ ls (.leaf v) = v
  | [] => rfl
  | _ :: ls => by simp only [RT.get, RT.child]; exact RT.get_leaf σ v ls

theorem RT.allLeaf_child (v : ℕ) : ∀ (L : List RT) (k : ℕ), k < L.length →
    RT.allLeaf v (RT.node L) = true → (RT.node L).child k = .leaf v := by
  intro L
  induction L with
  | nil => intro k h; simp at h
  | cons a L ih =>
    intro k hk ha
    have hn : RT.node (a :: L) = .cons a (RT.node L) := rfl
    rw [hn] at ha ⊢
    cases a with
    | leaf u =>
      simp only [RT.allLeaf, Bool.and_eq_true, beq_iff_eq] at ha
      cases k with
      | zero => simp only [RT.child, ha.1]
      | succ k => exact ih k (by simpa using hk) ha.2
    | nil => simp [RT.allLeaf] at ha
    | cons _ _ => simp [RT.allLeaf] at ha

theorem RT.pack_get (σ : ℕ → ℕ) (x : ℕ) (ls : List ℕ) (L : List RT) (h : σ x < L.length) :
    RT.get σ (x :: ls) (RT.pack (RT.node L)) = RT.get σ (x :: ls) (RT.node L) := by
  cases L with
  | nil => simp at h
  | cons a L =>
    have hn : RT.node (a :: L) = .cons a (RT.node L) := rfl
    rw [hn]
    cases a with
    | leaf v =>
      by_cases ha : RT.allLeaf v (RT.node L) = true
      · have hl : RT.allLeaf v (RT.node (.leaf v :: L)) = true := by
          rw [hn]; simp [RT.allLeaf, ha]
        have hc := RT.allLeaf_child v (.leaf v :: L) (σ x) h hl
        rw [hn] at hc
        simp only [RT.pack, ha, ite_true, RT.get, RT.child, hc]
      · simp only [RT.pack, ha, Bool.false_eq_true, ite_false]
    | nil => rfl
    | cons _ _ => rfl

theorem RT.isZ_eq : ∀ T : RT, T.isZ = true → T = .leaf 0
  | .leaf 0, _ => rfl
  | .leaf (_ + 1), h => by simp [RT.isZ] at h
  | .nil, h => by simp [RT.isZ] at h
  | .cons _ _, h => by simp [RT.isZ] at h

theorem adv1_leaf (x v u : ℕ) (c : List ℕ × RT) (h : c.2 = .leaf u) :
    (adv1 x v c).2 = .leaf u := by
  obtain ⟨s, T⟩ := c
  simp only at h
  subst h
  cases s with
  | nil => rfl
  | cons y ys => by_cases e : y = x <;> simp [adv1, e, RT.child]

theorem zero_map (x v : ℕ) (cs : List (List ℕ × RT)) (h : ∃ c ∈ cs, c.2 = .leaf 0) :
    ∃ c ∈ cs.map (adv1 x v), c.2 = .leaf 0 := by
  obtain ⟨c, hc, h0⟩ := h
  exact ⟨adv1 x v c, List.mem_map_of_mem hc, adv1_leaf x v 0 c h0⟩

theorem zero_advAll (σ : ℕ → ℕ) : ∀ (xs : List ℕ) (cs : List (List ℕ × RT)),
    (∃ c ∈ cs, c.2 = .leaf 0) → ∃ c ∈ advAll σ xs cs, c.2 = .leaf 0 := by
  intro xs
  induction xs with
  | nil => intro cs h; exact h
  | cons x xs ih => intro cs h; exact ih _ (zero_map x (σ x) cs h)

theorem rfoldL_zero (p : ℕ) : ∀ cs : List (List ℕ × RT), (∃ c ∈ cs, c.2 = .leaf 0) →
    rfoldL p cs = 0 := by
  intro cs
  induction cs with
  | nil => intro h; simp at h
  | cons c cs ih =>
    intro h
    obtain ⟨d, hd, h0⟩ := h
    simp only [rfoldL, List.foldr_cons]
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [h0, RT.get_leaf]; simp
    · have := ih ⟨d, hd, h0⟩
      simp only [rfoldL] at this
      rw [this]; simp

theorem descR_get (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (τ : ℕ → ℕ) : ∀ (xs : List ℕ)
    (cs : List (List ℕ × RT)), (∀ x ∈ xs, τ x < D x) →
    RT.get τ xs (descR p D l xs cs) =
      ((List.range (D l)).map fun v => rfoldL p ((advAll τ xs cs).map (adv1 l v))).sum % p := by
  intro xs
  induction xs with
  | nil => intro cs _; exact botS_eq p l (D l) cs
  | cons x xs ih =>
    intro cs h
    by_cases hz : cs.any (fun c => c.2.isZ) = true
    · obtain ⟨c, hc, hcz⟩ := List.any_eq_true.1 hz
      have hz0 : ∃ c ∈ cs, c.2 = .leaf 0 := ⟨c, hc, RT.isZ_eq _ hcz⟩
      have h0 : ∀ v, rfoldL p ((advAll τ (x :: xs) cs).map (adv1 l v)) = 0 := fun v =>
        rfoldL_zero p _ (zero_map l v _ (zero_advAll τ _ cs hz0))
      simp only [descR, hz, ite_true, RT.get_leaf, h0, List.map_const', List.sum_replicate,
        smul_eq_mul, mul_zero, Nat.zero_mod]
    · have hd : τ x < ((List.range (D x)).map fun v =>
          descR p D l xs (cs.map (adv1 x v))).length := by
        simpa using h x List.mem_cons_self
      simp only [descR, hz, Bool.false_eq_true, ite_false]
      rw [RT.pack_get _ _ _ _ hd]
      simp only [RT.get, advAll]
      rw [RT.child_node _ _ hd]
      simp only [List.getElem_map, List.getElem_range]
      exact ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem assigns_lt (D : ℕ → ℕ) : ∀ (ls : List ℕ) (τ : ℕ → ℕ), τ ∈ assigns D ls →
    ∀ x ∈ ls, τ x < D x := by
  intro ls
  induction ls with
  | nil => intro τ _ x hx; simp at hx
  | cons l ls ih =>
    intro τ hτ x hx
    simp only [assigns, List.mem_flatMap, List.mem_map, List.mem_range] at hτ
    obtain ⟨τ1, h1, j, hj, rfl⟩ := hτ
    by_cases e : x = l
    · subst e; simpa using hj
    · rw [Function.update_of_ne e]
      exact ih τ1 h1 x ((List.mem_cons.1 hx).resolve_left e)

theorem rfold_eq_foldr (p : ℕ) (Fs : List RFac) (σ : ℕ → ℕ) :
    rfold p Fs σ = (Fs.map fun F => F.at σ).foldr (fun a acc => a * acc % p) 1 := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp only [rfold, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

theorem rfoldL_eq (p : ℕ) (σ : ℕ → ℕ) (cs : List (List ℕ × RT)) (h : ∀ c ∈ cs, c.1 = []) :
    rfoldL p cs = (cs.map fun c => RT.get σ c.1 c.2).foldr (fun a acc => a * acc % p) 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [rfoldL, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'), h c List.mem_cons_self]
    obtain ⟨s, T⟩ := c
    cases T <;> rfl

theorem elimT_ok (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (h : elimT p D l Fs new = true) : elimR p D l Fs new = true := by
  simp only [elimT, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hS, hE⟩, hT⟩ := h
  have hT := RT.eq_of_beq _ _ hT
  rw [elimR_split, hS, Bool.true_and, List.all_eq_true]
  intro τ hτ
  have hl : l ∉ new.scope := by
    simp only [elimS, Bool.and_eq_true, Bool.not_eq_true'] at hS
    simpa using hS.1.1
  simp only [elimV, beq_iff_eq, RFac.at]
  rw [hT, descR_get p D l τ _ _ (assigns_lt D _ τ hτ)]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  set ins := Fs.filter fun F => F.scope.contains l
  set σ := Function.update τ l j
  have hc : advAll τ new.scope (ins.map fun F => (F.scope, F.table)) =
      advAll σ new.scope (ins.map fun F => (F.scope, F.table)) :=
    advAll_congr τ σ _ _ fun x hx =>
      (Function.update_of_ne (show x ≠ l from fun e => hl (by rw [← e]; exact hx)) _ _).symm
  have hfin : (advAll σ new.scope (ins.map fun F => (F.scope, F.table))).map (adv1 l j) =
      advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)) := by
    rw [advAll_append]
    simp [advAll, σ]
  rw [hc, hfin, rfold_eq_foldr]
  have hnil : ∀ c ∈ advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)),
      c.1 = [] := by
    intro c hc'
    have hm : c.1 ∈ (advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table))).map
        Prod.fst := List.mem_map_of_mem hc'
    rw [advAll_fst, List.map_map] at hm
    exact hE _ hm
  rw [rfoldL_eq p σ _ hnil, advAll_get, List.map_map]
  rfl

theorem tmN_map_congr (p w M : ℕ) (l : List ℕ) (f g : ℕ → ℤ × ℕ × List ℤ)
    (h : ∀ k ∈ l, (f k).1 = (g k).1 ∧ (f k).2.1 % M = (g k).2.1 % M) :
    tmN p w M (l.map f) = tmN p w M (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [tmN, List.map_cons, List.foldr_cons] at ih' ⊢
    rw [ih', (h a List.mem_cons_self).1, (h a List.mem_cons_self).2]

/-- The X spider's residue reads its legs only through `(Σ os + (d - 1) Σ is) % d`. -/
theorem tmN_tXT (p w M d : ℕ) (P : ℕ → ℕ × List ℤ) (hd : 0 < d) (hdM : d ∣ M)
    (os is : List ℕ) :
    tmN p w M (tXT M P d os is) =
      tmN p w M (tXT M P d [(os.sum + (d - 1) * is.sum) % d] []) := by
  unfold tXT
  apply tmN_map_congr
  intro k _
  refine ⟨rfl, ?_⟩
  obtain ⟨r, rfl⟩ := hdM
  rw [Nat.mul_div_cancel_left _ hd]
  simp only [List.sum_cons, List.sum_nil, add_zero, mul_zero]
  set x := os.sum + (d - 1) * is.sum
  have hx : r * (k * os.sum) + r * ((d - 1) * (k * is.sum)) =
      r * (k * (x % d)) + d * r * (k * (x / d)) := by
    have e := Nat.mod_add_div x d
    calc r * (k * os.sum) + r * ((d - 1) * (k * is.sum)) = r * k * x := by
          simp only [x]; ring
      _ = r * k * (x % d + d * (x / d)) := by rw [e]
      _ = _ := by ring
  rw [add_assoc, hx, ← add_assoc, Nat.add_mul_mod_self_left]

/-- `Σ cs[i] z ^ i` mod `p` by Horner's rule. -/
def hor (p z : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => (c + z * hor p z cs) % p

theorem hor_cast (p z : ℕ) : ∀ (d : ℕ) (c : ℕ → ℕ),
    (hor p z ((List.range d).map c) : ZMod p) = ∑ k ∈ range d, (c k : ZMod p) * (z : ZMod p) ^ k := by
  intro d
  induction d with
  | zero => intro c; simp [hor]
  | succ d ih =>
    intro c
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hor, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, ih, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply]
    ring

/-- The residues of an X spider with the one output `s` are `f s` for `s < d`, by Horner's rule. -/
def xHor (p w M : ℕ) (P : ℕ → ℕ × List ℤ) (d : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range d).all fun s =>
    f s == hor p (pm p M w (M / d * s % M)) ((List.range d).map fun k => pm p M w ((P k).1 % M))

/-- The `a` with `P 1 = P 0 + M / d * a` mod `M`, when there is one. -/
def xSl (M : ℕ) (P : ℕ → ℕ × List ℤ) (d : ℕ) : ℕ :=
  ((P 1).1 % M + (M - (P 0).1 % M)) % M / (M / d)

/-- `xHor` for phases `P 0 + M / d * a * k`: `d` times the unit `P 0` where `d ∣ a + s`, else 0. -/
def xLin (p w M : ℕ) (P : ℕ → ℕ × List ℤ) (d a : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range d).all (fun k => (P k).1 % M == ((P 0).1 + M / d * (a * k)) % M) &&
    (List.range d).all fun s =>
      if (a + s) % d = 0 then f s == d * pm p M w ((P 0).1 % M) % p
      else f s == 0 && Nat.gcd (pm p M w (M / d * (a + s) % M) + (p - 1)) p == 1

/-- The residues of an X spider with the one output `s` are `f s` for `s < d`: by `xLin` or
`xHor` when `w ^ M = 1` mod `p`, else each by its own sum. -/
def xAll (p w M : ℕ) (P : ℕ → ℕ × List ℤ) (d : ℕ) (f : ℕ → ℕ) : Bool :=
  (0 < p && 0 < M && pm p M w M == 1 % p &&
    (xLin p w M P d (xSl M P d) f || xHor p w M P d f)) ||
  (List.range d).all fun s => f s == tmN p w M (tXT M P d [s] [])

theorem tmv_tXT (p w M : ℕ) (P : ℕ → ℕ × List ℤ) (d s : ℕ) :
    tmv p w (tXT M P d [s] []) =
      ∑ k ∈ range d, (w : ZMod p) ^ ((P k).1 + M / d * (k * s)) := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp [tmv, tXT, List.map_map, Function.comp_def]

theorem tmN_lt (p w M : ℕ) (hp : p ≠ 0) (t : Terms) : tmN p w M t < p := by
  cases t with
  | nil => simpa [tmN] using Nat.pos_of_ne_zero hp
  | cons q t => exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp)

theorem pow_modM {p w M : ℕ} (hw : (w : ZMod p) ^ M = 1) (e : ℕ) :
    (w : ZMod p) ^ (e % M) = (w : ZMod p) ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e M, pow_add, pow_mul, hw, one_pow, one_mul]

theorem pm_cast {p w M : ℕ} (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (e : ℕ) :
    (pm p M w (e % M) : ZMod p) = (w : ZMod p) ^ e := by
  rw [pm_eq p M w _ ((Nat.mod_lt _ hM0).trans M.lt_two_pow_self), ZMod.natCast_mod, Nat.cast_pow,
    pow_modM hw]

theorem xAll_eq (p w M : ℕ)
    (P : ℕ → ℕ × List ℤ) (d : ℕ) (hd : 0 < d) (hdM : d ∣ M) (f : ℕ → ℕ)
    (h : xAll p w M P d f = true) (s : ℕ) (hs : s < d) :
    f s = tmN p w M (tXT M P d [s] []) := by
  simp only [xAll, Bool.or_eq_true (_ && _), Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hp0, hM0⟩, hw1⟩, h⟩ | h
  swap
  · simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h s hs
  have hp : p ≠ 0 := hp0.ne'
  have hw : (w : ZMod p) ^ M = 1 := by
    have e := beq_iff_eq.1 hw1
    rw [pm_eq p M w M M.lt_two_pow_self] at e
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, e, ZMod.natCast_mod, Nat.cast_one]
  have hcast : ∀ x, x < p → (x : ZMod p) = tmv p w (tXT M P d [s] []) →
      x = tmN p w M (tXT M P d [s] []) := by
    intro x hx e
    rw [← tmN_castW p w M hp hw hM0, ZMod.natCast_eq_natCast_iff'] at e
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (tmN_lt p w M hp _)] at e
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · generalize xSl M P d = a at h
    simp only [xLin, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    obtain ⟨hP, hf⟩ := h
    have hfs := hf s hs
    obtain ⟨q, rfl⟩ := hdM
    rw [Nat.mul_div_cancel_left _ hd] at hP hfs
    have hS : tmv p w (tXT (d * q) P d [s] []) =
        (w : ZMod p) ^ (P 0).1 * ∑ k ∈ range d, ((w : ZMod p) ^ (q * (a + s))) ^ k := by
      rw [tmv_tXT, Finset.mul_sum, Nat.mul_div_cancel_left _ hd]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [pow_add, ← pow_modM hw (P k).1, hP k (Finset.mem_range.1 hk), pow_modM hw, ← pow_add,
        ← pow_mul, ← pow_add]
      congr 1
      ring
    split_ifs at hfs with hz
    · simp only [beq_iff_eq] at hfs
      refine hcast _ (hfs ▸ Nat.mod_lt _ hp0) ?_
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hz
      have h1 : (w : ZMod p) ^ (q * (a + s)) = 1 := by
        rw [hr, show q * (d * r) = d * q * r by ring, pow_mul, hw, one_pow]
      rw [hfs, hS, h1, ZMod.natCast_mod, Nat.cast_mul, pm_cast hw hM0]
      simp [mul_comm]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfs
      refine hcast _ (hfs.1 ▸ hp0) ?_
      rw [hfs.1, hS]
      set z := (w : ZMod p) ^ (q * (a + s)) with hzdef
      have hu : IsUnit (z - 1) := by
        have hc := (ZMod.isUnit_iff_coprime _ p).2 hfs.2
        have e : ((pm p (d * q) w (q * (a + s) % (d * q)) + (p - 1) : ℕ) : ZMod p) = z - 1 := by
          rw [Nat.cast_add, pm_cast hw hM0, Nat.cast_sub hp0, ZMod.natCast_self, Nat.cast_one]
          ring
        rwa [e] at hc
      have hzd : z ^ d = 1 := by
        rw [hzdef, ← pow_mul, show q * (a + s) * d = d * q * (a + s) by ring, pow_mul, hw, one_pow]
      have hg := geom_sum_mul z d
      rw [hzd, sub_self] at hg
      rw [hu.mul_left_eq_zero.1 hg, mul_zero, Nat.cast_zero]
  · simp only [xHor, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hfs := h s hs
    refine hcast _ ?_ ?_
    · rw [hfs]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [List.range_succ_eq_map, List.map_cons]
      exact Nat.mod_lt _ hp0
    · rw [hfs, hor_cast, tmv_tXT]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pm_cast hw hM0, pm_cast hw hM0, ← pow_mul, ← pow_add]
      congr 1
      ring

/-- An X node's factor holds the entry of `g` at `(Σ outs + (d - 1) Σ ins) % d`, with its labels
in `U` read from `σ`, and covers its other labels; `g` holds the residue of the node's entry with
the one output `s` and no inputs at each `s < d`. -/
def leafXR (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p w : ℕ) (U : List ℕ) (σ : ℕ → ℕ)
    (n : Node) (F : RFac) (g : RT) : Bool :=
  let d := S.dimv n.dim
  (n.kind == .X && M % d == 0 && 0 < d) &&
    (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x) &&
    xAll p w M (P n.ph) d (fun s => g.get (fun _ => s) [0]) &&
    (assigns S.dim F.scope).all fun τ => F.at τ == g.get (fun _ =>
      ((n.outs.map (pin U σ τ)).sum + (d - 1) * (n.ins.map (pin U σ τ)).sum) % d) [0]

/-- `leafXR_val` for every `M`. -/
theorem leafXR_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : RT)
    (h : leafXR S M P p w U σ n F g = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) := by
  simp only [leafXR, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hk, hmod⟩, hd⟩, hcov⟩, hg⟩, hF⟩ := h
  obtain ⟨ρ, hρ, hρτ⟩ := assigns_cover S.dim F.scope τ hτ
  have hdM : S.dimv n.dim ∣ M := Nat.dvd_of_mod_eq_zero hmod
  have hval : valW S M P C τ n = valW S M P C (pin U σ ρ) n := by
    refine valW_congr S M P C n τ (pin U σ ρ) fun l hl => ?_
    unfold pin
    by_cases hu : l ∈ U
    · simp [hu, hU l hu]
    · have hF' : l ∈ F.scope := (hcov l hl).resolve_right hu
      simp [hu, hρτ l hF']
  have hbs : isBS n = false := by simp [isBS, hk]
  rw [F.at_congr τ ρ fun l hl => (hρτ l hl).symm, hF ρ hρ, hval, ← tmN_castW p w M hp hw hM0]
  congr 1
  simp only [valW, hbs, Bool.false_eq_true, ite_false, hk, tensorW, tensorT]
  rw [tmN_tXT p w M _ (P n.ph) hd hdM]
  exact (xAll_eq p w M _ _ hd hdM _ hg _ (Nat.mod_lt _ hd)).symm

theorem leafXR_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : RT)
    (h : leafXR S M P p w U σ n F g = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) :=
  leafXR_valW S M P C p w hp hw hM0 U σ n F g h τ hτ hU

/-- The table over `xs` of the entry of the packed table `G` (`b` bits each) at `s` plus the
weighted sum of the labels mod `d`; a level whose entries are one leaf is that leaf. -/
def xdesc (D : ℕ → ℕ) (d G b : ℕ) (cf : ℕ → ℕ) : List ℕ → ℕ → RT
  | [], s => .leaf ((G >>> (b * (s % d))) % 2 ^ b)
  | x :: xs, s => RT.pack (RT.node ((List.range (D x)).map fun v => xdesc D d G b cf xs (s + cf x * v)))

theorem xdesc_get (D : ℕ → ℕ) (d G b : ℕ) (cf : ℕ → ℕ) (τ : ℕ → ℕ) : ∀ (xs : List ℕ) (s : ℕ),
    (∀ x ∈ xs, τ x < D x) → RT.get τ xs (xdesc D d G b cf xs s) =
      (G >>> (b * ((s + (xs.map fun x => cf x * τ x).sum) % d))) % 2 ^ b := by
  intro xs
  induction xs with
  | nil => intro s _; simp [xdesc, RT.get]
  | cons x xs ih =>
    intro s h
    have hd : τ x < ((List.range (D x)).map fun v => xdesc D d G b cf xs (s + cf x * v)).length := by
      simpa using h x List.mem_cons_self
    simp only [xdesc]
    rw [RT.pack_get _ _ _ _ hd]
    simp only [RT.get]
    rw [RT.child_node _ _ hd]
    simp only [List.getElem_map, List.getElem_range, List.map_cons, List.sum_cons]
    rw [ih _ fun y hy => h y (List.mem_cons_of_mem _ hy), Nat.add_assoc]

/-- An X node's factor over exactly its legs, none in `U`, is the table of `G` read at
`(Σ outs + (d - 1) Σ ins) mod d`, and `G` holds the residue of the node's entry with the one
output `s` and no inputs at each `s < d`, `b` bits each. -/
def leafXD (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p w : ℕ) (U : List ℕ) (n : Node)
    (F : RFac) (G b : ℕ) : Bool :=
  let d := S.dimv n.dim
  (n.kind == .X && M % d == 0 && 0 < d) && (n.outs ++ n.ins).Nodup &&
    (n.outs ++ n.ins).isPerm F.scope && (n.outs ++ n.ins).all (fun x => !U.contains x) &&
    xAll p w M (P n.ph) d (fun s => (G >>> (b * s)) % 2 ^ b) &&
    RT.beq F.table (xdesc S.dim d G b
      (fun x => (if n.outs.contains x then 1 else 0) + (if n.ins.contains x then d - 1 else 0))
      F.scope 0)

theorem sum_cf (d : ℕ) (os is : List ℕ) (hnd : (os ++ is).Nodup) (τ : ℕ → ℕ) :
    ((os ++ is).map fun x => ((if os.contains x then 1 else 0) +
      (if is.contains x then d - 1 else 0)) * τ x).sum = (os.map τ).sum + (d - 1) * (is.map τ).sum := by
  rw [List.nodup_append] at hnd
  obtain ⟨_, _, hdis⟩ := hnd
  rw [List.map_append, List.sum_append, ← List.sum_map_mul_left]
  congr 1
  · congr 1
    refine List.map_congr_left fun x hx => ?_
    have : x ∉ is := fun h => hdis x hx x h rfl
    simp [hx, this]
  · congr 1
    refine List.map_congr_left fun x hx => ?_
    have : x ∉ os := fun h => hdis x h x hx rfl
    simp [hx, this]

/-- `leafXD_val` for every `M`. -/
theorem leafXD_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (n : Node) (F : RFac) (G b : ℕ)
    (h : leafXD S M P p w U n F G b = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l) :
    tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) := by
  simp only [leafXD, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range, List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hmod⟩, hd⟩, hnd⟩, hperm⟩, _⟩, hG⟩, hT⟩ := h
  have hT := RT.eq_of_beq _ _ hT
  have hdM : S.dimv n.dim ∣ M := Nat.dvd_of_mod_eq_zero hmod
  have hbs : isBS n = false := by simp [isBS, hk]
  rw [← tmN_castW p w M hp hw hM0]
  simp only [valW, hbs, Bool.false_eq_true, ite_false, hk, tensorW, tensorT]
  have key : ∀ f : ℕ → ℕ, (F.scope.map f).sum = ((n.outs ++ n.ins).map f).sum :=
    fun f => ((hperm.map f).sum_eq).symm
  rw [tmN_tXT p w M _ (P n.ph) hd hdM, ← xAll_eq p w M _ _ hd hdM _ hG _ (Nat.mod_lt _ hd), RFac.at, hT,
    xdesc_get _ _ _ _ _ τ _ _ hτ, Nat.zero_add, key, sum_cf _ _ _ hnd τ]

theorem leafXD_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (n : Node) (F : RFac) (G b : ℕ)
    (h : leafXD S M P p w U n F G b = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l) :
    tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) :=
  leafXD_valW S M P C p w hp hw hM0 U n F G b h τ hτ

/-! ## Leaves from closed forms -/

/-- Entry `s` of the packed table `G` of `b`-bit entries. -/
def gb (G b s : ℕ) : ℕ := (G >>> (b * s)) % 2 ^ b

/-- The table over the labels `xs` of `f` at the values `acc` followed by the labels' values;
a level whose entries are one leaf is that leaf. -/
def vdesc (D : ℕ → ℕ) (f : List ℕ → ℕ) : List ℕ → List ℕ → RT
  | [], acc => .leaf (f acc)
  | x :: xs, acc => RT.pack (RT.node ((List.range (D x)).map fun v => vdesc D f xs (acc ++ [v])))

theorem vdesc_get (D : ℕ → ℕ) (f : List ℕ → ℕ) (τ : ℕ → ℕ) : ∀ (xs acc : List ℕ),
    (∀ x ∈ xs, τ x < D x) → RT.get τ xs (vdesc D f xs acc) = f (acc ++ xs.map τ) := by
  intro xs
  induction xs with
  | nil => intro acc _; simp [vdesc, RT.get]
  | cons x xs ih =>
    intro acc h
    have hd : τ x < ((List.range (D x)).map fun v => vdesc D f xs (acc ++ [v])).length := by
      simpa using h x List.mem_cons_self
    simp only [vdesc]
    rw [RT.pack_get _ _ _ _ hd]
    simp only [RT.get]
    rw [RT.child_node _ _ hd]
    simp only [List.getElem_map, List.getElem_range, List.map_cons]
    rw [ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

theorem getD_idxOf (τ : ℕ → ℕ) (sc : List ℕ) (x : ℕ) (hx : x ∈ sc) :
    (sc.map τ).getD (sc.idxOf x) 0 = τ x := by
  have hl : sc.idxOf x < sc.length := List.idxOf_lt_length_of_mem hx
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_idxOf hl]

/-- The value of the label `x`: `σ x` for `x ∈ U`, else the entry of `vs` at `x`'s index in
`sc`. -/
def lv (U : List ℕ) (σ : ℕ → ℕ) (sc vs : List ℕ) (x : ℕ) : ℕ :=
  if U.contains x then σ x else vs.getD (sc.idxOf x) 0

theorem lv_eq (U : List ℕ) (σ τ : ℕ → ℕ) (sc : List ℕ) (hU : ∀ l ∈ U, τ l = σ l) (x : ℕ)
    (hx : x ∈ sc ∨ x ∈ U) : lv U σ sc (sc.map τ) x = τ x := by
  unfold lv
  by_cases hu : x ∈ U
  · simp [hu, hU x hu]
  · simp only [List.contains_iff_mem, hu, ite_false]
    simpa using getD_idxOf τ sc x (hx.resolve_right hu)

/-- A node's residue in closed form: a Z spider's, an X spider's or a Fourier node's through
the packed table `G` of `b`-bit entries, or the residue of its entry. -/
inductive NF where
  | z : ℕ → ℕ → NF
  | x : ℕ → ℕ → NF
  | f : ℕ → ℕ → NF
  | raw : NF

/-- `G`'s entry at the common value of `vs` when it is below `d`, else `0`. -/
def zcell (d G b : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => if (vs.all (· == v) && decide (v < d)) = true then gb G b v else 0

/-- The closed-form residue of `n` with its labels' values read from `ρ`. -/
def nfVal (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (n : Node) (ρ : ℕ → ℕ) : NF → ℕ
  | .z G b => zcell (S.dimv n.dim) G b ((n.outs ++ n.ins).map ρ)
  | .x G b => gb G b (((n.outs.map ρ).sum + (S.dimv n.dim - 1) * (n.ins.map ρ).sum) %
      S.dimv n.dim)
  | .f G b => gb G b ((n.outs.map ρ).prod * (n.ins.map ρ).prod % S.dimv n.dim)
  | .raw => tmN p w M (valW S M P C ρ n)

/-- The conditions of `nfVal`: the node's kind and `G` holding the residues of its entries. -/
def nfOK (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (p w : ℕ) (n : Node) : NF → Bool
  | .z G b => n.kind == .Z && !(n.outs ++ n.ins).isEmpty &&
      (List.range (S.dimv n.dim)).all fun k =>
        gb G b k == tmN p w M [(1, (P n.ph k).1, (P n.ph k).2)]
  | .x G b => n.kind == .X && M % S.dimv n.dim == 0 && 0 < S.dimv n.dim &&
      xAll p w M (P n.ph) (S.dimv n.dim) (gb G b)
  | .f G b => n.kind == .F && n.outs.length == 1 && n.ins.length == 1 &&
      M % S.dimv n.dim == 0 && 0 < S.dimv n.dim &&
      (List.range (S.dimv n.dim)).all fun s =>
        gb G b s == tmN p w M [(1, M / S.dimv n.dim * s, [])]
  | .raw => true

theorem tZT_cons (P : ℕ → ℕ × List ℤ) (d v : ℕ) (vs : List ℕ) :
    tZT P d (v :: vs) =
      if (vs.all (· == v) && decide (v < d)) = true then [(1, (P v).1, (P v).2)] else [] := by
  unfold tZT
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rcases Nat.lt_trichotomy v d with hlt | rfl | hgt
    · have e1 : (v == d) = false := by simp; omega
      have e2 : decide (v < d + 1) = true := by simp; omega
      have e3 : decide (v < d) = true := by simp; omega
      simp only [List.all_cons, e1, Bool.false_and, e2, e3, Bool.false_eq_true, ite_false,
        List.append_nil]
    · have e2 : decide (v < v + 1) = true := by simp
      have e3 : decide (v < v) = false := by simp
      cases ha : vs.all (· == v) <;>
        simp only [List.all_cons, beq_self_eq_true, ha, e2, e3, Bool.and_false,
          Bool.and_true, Bool.false_eq_true, ite_false, ite_true, List.nil_append]
    · have e1 : (v == d) = false := by simp; omega
      have e2 : decide (v < d + 1) = false := by simp; omega
      have e3 : decide (v < d) = false := by simp; omega
      simp only [List.all_cons, e1, Bool.false_and, e2, e3, Bool.and_false, Bool.false_eq_true,
        ite_false, List.append_nil]

theorem nfVal_eq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (n : Node) (g : NF) (h : nfOK S M P p w n g = true) (ρ : ℕ → ℕ) :
    nfVal S M P C p w n ρ g = tmN p w M (valW S M P C ρ n) := by
  cases g with
  | raw => rfl
  | z G b =>
    simp only [nfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hk, hne⟩, hG⟩ := h
    obtain ⟨kind, outs, ins, dim, ph⟩ := n
    simp only at hk hne hG
    subst hk
    have hbs : isBS ⟨.Z, outs, ins, dim, ph⟩ = false := by simp [isBS]
    simp only [nfVal, valW, hbs, Bool.false_eq_true, ite_false, tensorW, tensorT,
      ← List.map_append]
    obtain ⟨v, vs, hvs⟩ := List.exists_cons_of_ne_nil hne
    rw [hvs, List.map_cons, tZT_cons]
    simp only [zcell]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hG _ hc.2
    · rfl
  | x G b =>
    simp only [nfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hmod⟩, hd⟩, hG⟩ := h
    have hdM : S.dimv n.dim ∣ M := Nat.dvd_of_mod_eq_zero hmod
    have hbs : isBS n = false := by simp [isBS, hk]
    simp only [nfVal, valW, hbs, Bool.false_eq_true, ite_false, hk, tensorW, tensorT]
    rw [tmN_tXT p w M _ (P n.ph) hd hdM, xAll_eq p w M _ _ hd hdM _ hG _ (Nat.mod_lt _ hd)]
  | f G b =>
    simp only [nfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hk, ho⟩, hi⟩, hmod⟩, hd⟩, hG⟩ := h
    obtain ⟨kind, outs, ins, dim, ph⟩ := n
    simp only at hk ho hi hmod hd hG
    subst hk
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 ho
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hi
    have hbs : isBS ⟨.F, [o], [i], dim, ph⟩ = false := by simp [isBS]
    simp only [nfVal, valW, hbs, Bool.false_eq_true, ite_false, tensorW, tensorT,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    set d := S.dimv dim
    rw [hG _ (Nat.mod_lt _ hd)]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hMd : M / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
    have hx : q * (ρ o * ρ i) = q * (ρ o * ρ i % d) + M * (ρ o * ρ i / d) := by
      rw [hq]
      calc q * (ρ o * ρ i) = q * (ρ o * ρ i % d + d * (ρ o * ρ i / d)) := by
            rw [Nat.mod_add_div]
        _ = _ := by ring
    simp only [tmN, List.foldr_cons, List.foldr_nil, hMd]
    rw [hx, Nat.add_mul_mod_self_left]

/-- A factor whose table is `vdesc` over its scope of the closed-form residue `g` of `n`, the
labels of `n` in its scope or in `U`, those in `U` read from `σ`. -/
def leafV (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : NF) : Bool :=
  nfOK S M P p w n g && (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x) &&
    RT.beq F.table (vdesc S.dim (fun vs => nfVal S M P C p w n (lv U σ F.scope vs) g) F.scope [])

theorem leafV_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : NF)
    (h : leafV S M P C p w U σ n F g = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) := by
  simp only [leafV, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true] at h
  obtain ⟨⟨hok, hcov⟩, hT⟩ := h
  rw [RFac.at, RT.eq_of_beq _ _ hT, vdesc_get _ _ τ _ _ hτ, List.nil_append,
    nfVal_eq S M P C p w n g hok, tmN_castW p w M hp hw hM0]
  refine (congrArg (tmv p w) (valW_congr S M P C n _ _ fun l hl => ?_))
  exact (lv_eq U σ τ F.scope hU l (hcov l hl)).symm

theorem RT.beq_refl : ∀ t : RT, RT.beq t t = true
  | .leaf a => by simp [RT.beq]
  | .nil => rfl
  | .cons a s => by simp only [RT.beq, RT.beq_refl a, RT.beq_refl s, Bool.and_self]

theorem leafV_of (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : NF)
    (h : (nfOK S M P p w n g &&
      (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x)) = true)
    (sc : List ℕ)
    (hF : F = ⟨sc, vdesc S.dim (fun vs => nfVal S M P C p w n (lv U σ sc vs) g) sc []⟩) :
    leafV S M P C p w U σ n F g = true := by
  subst hF
  simp only [leafV, h, Bool.true_and]
  exact RT.beq_refl _

/-- How a leaf is checked: by `leafR`, by `leafXR` with the table `g`, by `leafXD` with
the packed table `G` of `b`-bit entries, or by `leafV` with the closed form `g`. -/
inductive LeafH where
  | plain : LeafH
  | x : RT → LeafH
  | xd : ℕ → ℕ → LeafH
  | v : NF → LeafH

/-- A leaf check as its `LeafH` says. -/
def leafG (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) : LeafH → Bool
  | .plain => leafR S M P C p w U σ n F
  | .x g => leafXR S M P p w U σ n F g
  | .xd G b => leafXD S M P p w U n F G b
  | .v g => leafV S M P C p w U σ n F g

/-- `leafG_val` for every `M`. -/
theorem leafG_valW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : LeafH)
    (h : leafG S M P C p w U σ n F g = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) := by
  cases g with
  | plain => exact leafR_valW S M P C p w hp hw hM0 U σ n F h τ hτ hU
  | x g => exact leafXR_valW S M P C p w hp hw hM0 U σ n F g h τ hτ hU
  | xd G b => exact leafXD_valW S M P C p w hp hw hM0 U n F G b h τ hτ
  | v g => exact leafV_valW S M P C p w hp hw hM0 U σ n F g h τ hτ hU

theorem leafG_val (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) (n : Node) (F : RFac) (g : LeafH)
    (h : leafG S M P C p w U σ n F g = true) (τ : ℕ → ℕ) (hτ : ∀ l ∈ F.scope, τ l < S.dim l)
    (hU : ∀ l ∈ U, τ l = σ l) : tmv p w (valW S M P C τ n) = (F.at τ : ZMod p) :=
  leafG_valW S M P C p w hp hw hM0 U σ n F g h τ hτ hU

/-- A factor whose table is one leaf, with no scope; any other factor unchanged. -/
def RFac.trim (F : RFac) : RFac :=
  match F.table with
  | .leaf v => ⟨[], .leaf v⟩
  | _ => F

theorem RFac.at_trim (F : RFac) (σ : ℕ → ℕ) : F.trim.at σ = F.at σ := by
  obtain ⟨sc, T⟩ := F
  cases T <;> simp [RFac.trim, RFac.at, RT.get_leaf]

theorem RFac.scope_trim (F : RFac) : ∀ x ∈ F.trim.scope, x ∈ F.scope := by
  obtain ⟨sc, T⟩ := F
  cases T <;> simp [RFac.trim]

/-- The factors of `Fs` without `l`, then `new` trimmed. -/
def elimStepR (l : ℕ) (Fs : List RFac) (new : RFac) : List RFac :=
  Fs.filter (fun F => !F.scope.contains l) ++ [new.trim]

theorem elimR_val (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (h : elimR p D l Fs new = true) (σ : ℕ → ℕ) (hσ : ∀ x ∈ new.scope, σ x < D x) :
    ∑ j ∈ range (D l), rprod p Fs (Function.update σ l j) = rprod p (elimStepR l Fs new) σ := by
  unfold elimR at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
  set ins := Fs.filter fun F => F.scope.contains l
  set outs := Fs.filter fun F => !F.scope.contains l
  have hnl : l ∉ new.scope := by simpa using h2
  have hout : ∀ j, rprod p outs (Function.update σ l j) = rprod p outs σ := by
    intro j
    refine rprod_congr _ _ _ _ fun F hF x hxF => ?_
    have : l ∉ F.scope := by
      have := (List.mem_filter.1 hF).2; simpa using this
    have hxl : x ≠ l := fun e => this (e ▸ hxF)
    exact Function.update_of_ne hxl _ _
  have split : ∀ τ, rprod p Fs τ = rprod p outs τ * rprod p ins τ := by
    intro τ
    have := rprod_filter p (fun F => F.scope.contains l) Fs τ
    simpa [outs, ins] using this
  simp only [split, hout, ← Finset.mul_sum]
  unfold elimStepR
  simp only [rprod, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, RFac.at_trim]
  congr 1
  obtain ⟨τ, hτ, hτσ⟩ := assigns_cover D new.scope σ hσ
  rw [new.at_congr σ τ fun x hx => (hτσ x hx).symm, h5 τ hτ, ZMod.natCast_mod,
    Nat.cast_list_sum, List.map_map, ← fsum_listR]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, rfold_cast]
  refine rprod_congr _ _ _ _ fun F hF x hxF => ?_
  rcases h4 F hF x hxF with e | e
  · subst e; simp
  · have hxl : x ≠ l := fun e' => hnl (e' ▸ e)
    rw [Function.update_of_ne hxl, Function.update_of_ne hxl]
    exact (hτσ x e).symm

/-- A chain of eliminations from `Fs` ending at `final`, each step its label and new factor. -/
def chainR (p : ℕ) (D : ℕ → ℕ) : List RFac → List (ℕ × RFac) → List RFac → Bool
  | Fs, [], final => Fs == final
  | Fs, (l, new) :: st, final => elimR p D l Fs new && chainR p D (elimStepR l Fs new) st final

theorem chainR_nil (p : ℕ) (D : ℕ → ℕ) (Fs : List RFac) : chainR p D Fs [] Fs = true := by
  simp [chainR]

theorem chainR_step (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs Fs' : List RFac) (new : RFac)
    (st : List (ℕ × RFac)) (final : List RFac) (h1 : elimR p D l Fs new = true)
    (hs : elimStepR l Fs new = Fs') (h2 : chainR p D Fs' st final = true) :
    chainR p D Fs ((l, new) :: st) final = true := by
  subst hs
  simp only [chainR, h1, h2, Bool.and_self]

/-- `chainR` on scopes only: each step its label, new factor and the factors of the current list
containing the label. -/
def schedR : List RFac → List (ℕ × RFac × List RFac) → List RFac → Prop
  | Fs, [], final => Fs = final
  | Fs, (l, new, ins) :: st, final =>
    Fs.filter (fun F => F.scope.contains l) = ins ∧ schedR (elimStepR l Fs new) st final

theorem schedR_nil (Fs final : List RFac) (h : Fs = final) : schedR Fs [] final := h

theorem schedR_cons (l : ℕ) (new : RFac) (ins : List RFac) (st : List (ℕ × RFac × List RFac))
    (Fs final : List RFac) (h1 : Fs.filter (fun F => F.scope.contains l) = ins)
    (h2 : schedR (elimStepR l Fs new) st final) : schedR Fs ((l, new, ins) :: st) final :=
  ⟨h1, h2⟩

theorem schedR_eq (Fs Fs' : List RFac) (st : List (ℕ × RFac × List RFac)) (final : List RFac)
    (h : Fs = Fs') (h2 : schedR Fs' st final) : schedR Fs st final := h ▸ h2

theorem dim_uniform (S : Shape) (h : S.labs.all (fun p => p.2 == 0) = true) :
    S.dim = fun _ => S.dimv 0 := by
  funext l
  suffices hs : ∀ L : List (ℕ × ℕ), L.all (fun p => p.2 == 0) = true → (L.lookup l).getD 0 = 0 by
    simp only [Shape.dim, hs _ h]
  intro L hL
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
    simp only [List.lookup]
    split
    · simp [hL.1]
    · exact ih hL.2

theorem elimR_filter (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) :
    elimR p D l (Fs.filter fun F => F.scope.contains l) new = elimR p D l Fs new := by
  simp only [elimR, List.filter_filter, Bool.and_self]

theorem allR_cons {α : Type} (P : α → Bool) (s : α) (st : List α) (h1 : P s = true)
    (h2 : st.all P = true) : (s :: st).all P = true := by
  simp [h1, h2]

theorem schedR_chain (p : ℕ) (D : ℕ → ℕ) :
    ∀ (st : List (ℕ × RFac × List RFac)) (Fs final : List RFac), schedR Fs st final →
      (st.all fun s => elimR p D s.1 s.2.2 s.2.1) = true →
        chainR p D Fs (st.map fun s => (s.1, s.2.1)) final = true := by
  intro st
  induction st with
  | nil => intro Fs final h _; simp only [schedR] at h; simp [chainR, h]
  | cons s st ih =>
    obtain ⟨l, new, ins⟩ := s
    intro Fs final h he
    simp only [schedR] at h
    simp only [List.all_cons, Bool.and_eq_true] at he
    simp only [List.map_cons, chainR, Bool.and_eq_true]
    refine ⟨?_, ih _ final h.2 he.2⟩
    rw [← elimR_filter, h.1]
    exact he.1

/-- Every label of every factor lies in `U` or is eliminated later. -/
def scopesR (U : List ℕ) : List RFac → List (ℕ × RFac) → Bool
  | Fs, [] => Fs.all fun F => F.scope.all (U.contains ·)
  | Fs, (l, new) :: st =>
    (Fs.all fun F => F.scope.all fun x => U.contains x || x == l ||
      (st.map Prod.fst).contains x) && scopesR U (elimStepR l Fs new) st

theorem scopesR_leaves (U : List ℕ) (Fs : List RFac) (st : List (ℕ × RFac))
    (h : scopesR U Fs st = true) :
    ∀ F ∈ Fs, ∀ x ∈ F.scope, x ∈ U ∨ x ∈ st.map Prod.fst := by
  cases st with
  | nil =>
    simp only [scopesR, List.all_eq_true, List.contains_iff_mem] at h
    exact fun F hF x hx => Or.inl (h F hF x hx)
  | cons s rest =>
    obtain ⟨l, new⟩ := s
    simp only [scopesR, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, beq_iff_eq] at h
    intro F hF x hx
    rcases h.1 F hF x hx with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (by simp [h1])
    · exact Or.inr (by simp [h1])

theorem elimR_scope (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (h : elimR p D l Fs new = true) (x : ℕ) (hx : x ∈ new.scope) :
    x ≠ l ∧ ∃ F ∈ Fs, x ∈ F.scope := by
  unfold elimR at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h2, h3⟩, _⟩, _⟩ := h
  have hnl : l ∉ new.scope := by simpa using h2
  refine ⟨fun e => hnl (e ▸ hx), ?_⟩
  obtain ⟨F, hF, hxF⟩ := h3 x hx
  exact ⟨F, (List.mem_filter.1 hF).1, hxF⟩

theorem scopesR_sched_mem (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) :
    ∀ (st : List (ℕ × RFac × List RFac)) (Fs final : List RFac), schedR Fs st final →
      (st.all fun s => elimR p D s.1 s.2.2 s.2.1) = true →
      (∀ F ∈ Fs, ∀ x ∈ F.scope, x ∈ U ∨ x ∈ st.map Prod.fst) →
        scopesR U Fs (st.map fun s => (s.1, s.2.1)) = true := by
  intro st
  induction st with
  | nil =>
    intro Fs final _ _ hU
    simp only [List.map_nil, scopesR, List.all_eq_true, List.contains_iff_mem]
    intro F hF x hx
    simpa using hU F hF x hx
  | cons s st ih =>
    obtain ⟨l, new, ins⟩ := s
    intro Fs final h he hU
    simp only [schedR] at h
    simp only [List.all_cons, Bool.and_eq_true] at he
    simp only [List.map_cons, scopesR, Bool.and_eq_true]
    have hfst : ((st.map fun s => (s.1, s.2.1)).map Prod.fst) = st.map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    refine ⟨?_, ih _ final h.2 he.2 ?_⟩
    · simp only [hfst, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
      intro F hF x hx
      rcases hU F hF x hx with hu | hs
      · exact Or.inl (Or.inl hu)
      · simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with e | e
        · exact Or.inl (Or.inr e)
        · exact Or.inr e
    · intro F hF x hx
      simp only [elimStepR, List.mem_append, List.mem_filter, List.mem_singleton] at hF
      rcases hF with ⟨hF, hl⟩ | rfl
      · rcases hU F hF x hx with hu | hs
        · exact Or.inl hu
        · simp only [List.map_cons, List.mem_cons] at hs
          rcases hs with e | e
          · subst e; simp [hx] at hl
          · exact Or.inr e
      · have hx' := RFac.scope_trim new x hx
        obtain ⟨hxl, G, hG, hxG⟩ := elimR_scope p D l ins new he.1 x hx'
        rw [← h.1] at hG
        rcases hU G (List.mem_filter.1 hG).1 x hxG with hu | hs
        · exact Or.inl hu
        · simp only [List.map_cons, List.mem_cons] at hs
          rcases hs with e | e
          · exact absurd e hxl
          · exact Or.inr e

/-- The bit mask of a list of labels. -/
def labMask : List ℕ → ℕ
  | [] => 0
  | x :: l => 2 ^ x ||| labMask l

theorem testBit_labMask (x : ℕ) : ∀ l : List ℕ, (labMask l).testBit x = decide (x ∈ l)
  | [] => by simp [labMask]
  | y :: l => by
    rw [labMask, Nat.testBit_lor, Nat.testBit_two_pow, testBit_labMask x l]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]

/-- `scopesR` of the steps of a `schedR` chain from its leaves' labels: each in the mask of the
steps' labels or in `U`. -/
theorem scopesR_sched (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (st : List (ℕ × RFac × List RFac))
    (Fs final : List RFac) (h : schedR Fs st final)
    (he : (st.all fun s => elimR p D s.1 s.2.2 s.2.1) = true)
    (hU : (Fs.all fun F => F.scope.all fun x =>
      (labMask (st.map Prod.fst)).testBit x || U.contains x) = true) :
    scopesR U Fs (st.map fun s => (s.1, s.2.1)) = true := by
  refine scopesR_sched_mem p D U st Fs final h he fun F hF x hx => ?_
  have := List.all_eq_true.1 (List.all_eq_true.1 hU F hF) x hx
  simp only [Bool.or_eq_true, testBit_labMask, decide_eq_true_eq, List.contains_iff_mem] at this
  exact this.symm

/-- `scopesR_sched` with the step labels and `U` read from the mask `m`. -/
theorem scopesR_schedM (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (st : List (ℕ × RFac × List RFac))
    (Fs final : List RFac) (h : schedR Fs st final)
    (he : (st.all fun s => elimR p D s.1 s.2.2 s.2.1) = true) (m : ℕ)
    (hm : labMask (st.map Prod.fst) ||| labMask U = m)
    (hU : (Fs.all fun F => F.scope.all fun x => m.testBit x) = true) :
    scopesR U Fs (st.map fun s => (s.1, s.2.1)) = true := by
  refine scopesR_sched p D U st Fs final h he ?_
  subst hm
  simp only [List.all_eq_true, Nat.testBit_or, testBit_labMask] at hU ⊢
  intro F hF x hx
  simpa [List.contains_iff_mem] using hU F hF x hx

/-- No label of `S` is in `U`, from the mask `m` of `S`. -/
theorem dis_mask (U S : List ℕ) (m : ℕ) (hm : labMask S = m)
    (h : U.all (fun x => !m.testBit x) = true) : U.all (fun x => !S.contains x) = true := by
  subst hm
  simp only [List.all_eq_true, testBit_labMask] at h ⊢
  intro x hx
  simpa [List.contains_iff_mem] using h x hx

theorem chainR_val (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) : ∀ (st : List (ℕ × RFac)) (Fs final : List RFac),
    chainR p D Fs st final = true → scopesR U Fs st = true →
    ∀ σ, (∀ x ∈ U, σ x < D x) →
      sumR D (st.map Prod.fst).reverse (rprod p Fs) σ = rprod p final σ := by
  intro st
  induction st with
  | nil =>
    intro Fs final h _ σ _
    simp only [chainR, beq_iff_eq] at h
    subst h; rfl
  | cons s st ih =>
    obtain ⟨l, new⟩ := s
    intro Fs final h hs σ hσ
    simp only [chainR, Bool.and_eq_true] at h
    have hs' := hs
    simp only [scopesR, Bool.and_eq_true] at hs'
    simp only [List.map_cons, List.reverse_cons]
    rw [sumR_append]
    have inner : ∀ τ, (∀ x ∈ U, τ x < D x) → (∀ x ∈ st.map Prod.fst, τ x < D x) →
        sumR D [l] (rprod p Fs) τ = rprod p (elimStepR l Fs new) τ := by
      intro τ hU hS
      simp only [sumR]
      apply elimR_val p D l Fs new h.1 τ
      intro x hx
      obtain ⟨hxl, F, hF, hxF⟩ := elimR_scope p D l Fs new h.1 x hx
      have hx' := List.all_eq_true.1 (List.all_eq_true.1 hs'.1 F hF) x hxF
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hx'
      rcases hx' with (hu | e) | hs
      · exact hU x hu
      · exact absurd e hxl
      · exact hS x hs
    calc sumR D (st.map Prod.fst).reverse (sumR D [l] (rprod p Fs)) σ
        = sumR D (st.map Prod.fst).reverse (rprod p (elimStepR l Fs new)) σ := by
          apply sumR_congr
          intro τ hτ hr
          apply inner τ
          · intro x hxU
            by_cases hm : x ∈ (st.map Prod.fst).reverse
            · exact hr x hm
            · rw [hτ x hm]; exact hσ x hxU
          · intro x hx; exact hr x (by simpa using hx)
      _ = rprod p final σ := ih _ final h.2 hs'.2 σ hσ

/-- `prod_leavesR` for every `M`. -/
theorem prod_leavesRW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) :
    ∀ (ns : List Node) (leaves : List RFac), leaves.length = ns.length →
      (ns.zip leaves).all (fun q => leafR S M P C p w U σ q.1 q.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) → (∀ x ∈ U, τ x = σ x) →
        (ns.map fun n => tmv p w (valW S M P C τ n)).prod = rprod p leaves τ := by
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
      rw [h1, leafR_valW S M P C p w hp hw hM0 U σ n F hleaf.1 τ (hτ F (by simp)) hU]

theorem prod_leavesR (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) :
    ∀ (ns : List Node) (leaves : List RFac), leaves.length = ns.length →
      (ns.zip leaves).all (fun q => leafR S M P C p w U σ q.1 q.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) → (∀ x ∈ U, τ x = σ x) →
        (ns.map fun n => tmv p w (valW S M P C τ n)).prod = rprod p leaves τ :=
  prod_leavesRW S M P C p w hp hw hM0 U σ

/-- A chain's value and its leaves' labels: the sum of the leaves' product over `labs` (last
label innermost) is the product of `final`, and each leaf label lies in `U` or `labs`. -/
def ChainV (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (leaves : List RFac) (labs : List ℕ)
    (final : List RFac) : Prop :=
  (∀ σ, (∀ x ∈ U, σ x < D x) → sumR D labs.reverse (rprod p leaves) σ = rprod p final σ) ∧
    ∀ F ∈ leaves, ∀ x ∈ F.scope, x ∈ U ∨ x ∈ labs

theorem chainV_of_chainR (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (leaves : List RFac)
    (steps : List (ℕ × RFac)) (final : List RFac) (hchain : chainR p D leaves steps final = true)
    (hscope : scopesR U leaves steps = true) :
    ChainV p D U leaves (steps.map Prod.fst) final :=
  ⟨chainR_val p D U steps leaves final hchain hscope, scopesR_leaves U leaves steps hscope⟩

theorem chainV_D {p : ℕ} {D D' : ℕ → ℕ} {U : List ℕ} {leaves : List RFac} {labs : List ℕ}
    {final : List RFac} (h : D = D') (hc : ChainV p D' U leaves labs final) :
    ChainV p D U leaves labs final := h ▸ hc

theorem rprod_perm (p : ℕ) (g : ℕ → RFac) {a b : List ℕ} (h : a.Perm b) (σ : ℕ → ℕ) :
    rprod p (a.map g) σ = rprod p (b.map g) σ := by
  unfold rprod
  rw [List.map_map, List.map_map]
  exact (h.map _).prod_eq

/-- The label checks of an indexed chain from step index `k`, the labels before it in the
mask `P`: each factor summed at a step holds its label, is older than the step and holds no
earlier label; each final factor holds no label. -/
def chkI (g : ℕ → RFac) : ℕ → ℕ → List (ℕ × RFac × List ℕ) → List ℕ → Bool
  | _, P, [], fin => fin.all fun i => labMask (g i).scope &&& P == 0
  | k, P, (l, _, idx) :: st, fin =>
    (idx.all fun i => decide (i < k) && (g i).scope.contains l &&
      (labMask (g i).scope &&& P == 0)) && chkI g (k + 1) (P ||| 2 ^ l) st fin

theorem not_mem_of_mask (F : RFac) (P x : ℕ) (h : (labMask F.scope &&& P == 0) = true)
    (hx : P.testBit x = true) : x ∉ F.scope := by
  intro hm
  have h0 : labMask F.scope &&& P = 0 := by simpa using h
  have := congrArg (fun n => n.testBit x) h0
  simp [Nat.testBit_and, testBit_labMask, hx, hm] at this

theorem chkI_bit (g : ℕ → RFac) : ∀ (st : List (ℕ × RFac × List ℕ)) (k P : ℕ) (fin : List ℕ),
    chkI g k P st fin = true → ∀ i ∈ st.flatMap (fun s => s.2.2) ++ fin, ∀ x,
      P.testBit x = true → x ∉ (g i).scope := by
  intro st
  induction st with
  | nil =>
    intro k P fin h i hi x hx
    simp only [chkI, List.all_eq_true] at h
    simp only [List.flatMap_nil, List.nil_append] at hi
    exact not_mem_of_mask _ P x (h i hi) hx
  | cons s st ih =>
    obtain ⟨l, new, idx⟩ := s
    intro k P fin h i hi x hx
    simp only [chkI, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.flatMap_cons, List.append_assoc, List.mem_append] at hi
    rcases hi with hi | hi
    · exact not_mem_of_mask _ P x (h.1 i hi).2 hx
    · refine ih (k + 1) (P ||| 2 ^ l) fin h.2 i (List.mem_append.2 hi) x ?_
      simp [Nat.testBit_or, hx]

theorem chainI_core (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (g : ℕ → RFac) :
    ∀ (st : List (ℕ × RFac × List ℕ)) (c P : ℕ) (S fin : List ℕ),
      (∀ k (h : k < st.length), g (c + k) = (st[k]).2.1.trim) →
      (st.all fun s => elimR p D s.1 (s.2.2.map g) s.2.1) = true →
      (st.flatMap (fun s => s.2.2) ++ fin).Perm (S ++ (List.range st.length).map (c + ·)) →
      (∀ i ∈ S, i < c) →
      chkI g c P st fin = true →
      (∀ i ∈ S, ∀ x ∈ (g i).scope, x ∈ U ∨ x ∈ st.map Prod.fst) →
      ∀ σ, (∀ x ∈ U, σ x < D x) →
        sumR D (st.map Prod.fst).reverse (rprod p (S.map g)) σ = rprod p (fin.map g) σ := by
  intro st
  induction st with
  | nil =>
    intro c P S fin _ _ hP _ _ _ σ _
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, List.range_zero,
      List.map_nil, List.append_nil] at hP
    simp only [List.map_nil, List.reverse_nil, sumR]
    exact (rprod_perm p g hP σ).symm
  | cons s st ih =>
    obtain ⟨l, new, idx⟩ := s
    intro c P S fin hN hE hP hS hchk hU σ hσ
    simp only [List.all_cons, Bool.and_eq_true] at hE
    simp only [chkI, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hidx, hchk'⟩ := hchk
    have hc : g c = new.trim := hN 0 (by simp)
    have hN' : ∀ k (h : k < st.length), g (c + 1 + k) = (st[k]).2.1.trim := by
      intro k h
      have := hN (k + 1) (by simpa using h)
      rw [show c + (k + 1) = c + 1 + k by omega] at this
      simpa using this
    have hr : List.range (st.length + 1) = 0 :: (List.range st.length).map Nat.succ :=
      List.range_succ_eq_map
    have hnews : (List.range (st.length + 1)).map (c + ·) =
        c :: (List.range st.length).map (c + 1 + ·) := by
      rw [hr, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left; intro k _; simp; omega
    simp only [List.length_cons, hnews, List.flatMap_cons, List.append_assoc] at hP
    have hsub : idx.Subperm S := by
      have h1 : idx.Subperm (S ++ c :: (List.range st.length).map (c + 1 + ·)) :=
        (List.sublist_append_left _ _).subperm.trans hP.subperm
      have h2 := h1.filter (fun i => decide (i < c))
      rwa [List.filter_eq_self.2 (fun i hi => by simpa using (hidx i hi).1.1),
        List.filter_append, List.filter_eq_self.2 (fun i hi => by simpa using hS i hi),
        List.filter_eq_nil_iff.2 (by intro i hi; simp at hi ⊢; omega), List.append_nil] at h2
    obtain ⟨l0, hp0, hs0⟩ := id hsub
    obtain ⟨R, hR0⟩ := hs0.exists_perm_append
    have hR : S.Perm (idx ++ R) := hR0.trans (hp0.append_right R)
    have hP' : (st.flatMap (fun s => s.2.2) ++ fin).Perm
        ((R ++ [c]) ++ (List.range st.length).map (c + 1 + ·)) := by
      have := hP.trans (hR.append_right _)
      rw [List.append_assoc] at this
      have := (List.perm_append_left_iff idx).1 this
      simpa using this
    have hRS : ∀ i ∈ R, i ∈ S := fun i hi => hR.symm.subset (List.mem_append_right _ hi)
    have hRl : ∀ i ∈ R, l ∉ (g i).scope := by
      intro i hi
      refine chkI_bit g st (c + 1) (P ||| 2 ^ l) fin hchk' i ?_ l (by simp [Nat.testBit_or])
      exact hP'.symm.subset (List.mem_append_left _ (List.mem_append_left _ hi))
    have hnew : ∀ x ∈ new.scope, x ≠ l ∧ (x ∈ U ∨ x ∈ st.map Prod.fst) := by
      intro x hx
      obtain ⟨hxl, F, hF, hxF⟩ := elimR_scope p D l _ new hE.1 x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hF
      refine ⟨hxl, ?_⟩
      rcases hU j (hsub.subset hj) x hxF with h | h
      · exact Or.inl h
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h hxl
        · exact Or.inr h
    have hU' : ∀ i ∈ R ++ [c], ∀ x ∈ (g i).scope, x ∈ U ∨ x ∈ st.map Prod.fst := by
      intro i hi x hx
      rcases List.mem_append.1 hi with hi | hi
      · rcases hU i (hRS i hi) x hx with h | h
        · exact Or.inl h
        · simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · exact absurd (h ▸ hx) (hRl i hi)
          · exact Or.inr h
      · rw [List.mem_singleton.1 hi, hc] at hx
        exact (hnew x (RFac.scope_trim new x hx)).2
    have hS' : ∀ i ∈ R ++ [c], i < c + 1 := by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact Nat.lt_succ_of_lt (hS i (hRS i hi))
      · simp [List.mem_singleton.1 hi]
    have IH := ih (c + 1) (P ||| 2 ^ l) (R ++ [c]) fin hN' hE.2 hP' hS' hchk' hU'
    simp only [List.map_cons, List.reverse_cons]
    rw [sumR_append]
    have inner : ∀ τ, (∀ x ∈ U, τ x < D x) → (∀ x ∈ st.map Prod.fst, τ x < D x) →
        sumR D [l] (rprod p (S.map g)) τ = rprod p ((R ++ [c]).map g) τ := by
      intro τ hτU hτS
      have hb : ∀ x ∈ new.scope, τ x < D x := by
        intro x hx
        rcases (hnew x hx).2 with h | h
        · exact hτU x h
        · exact hτS x h
      have hv := elimR_val p D l _ new hE.1 τ hb
      have hfil : (idx.map g).filter (fun F => !F.scope.contains l) = [] := by
        rw [List.filter_eq_nil_iff]
        intro F hF
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hF
        simpa using (hidx j hj).1.2
      rw [elimStepR, hfil, List.nil_append] at hv
      have hsplit : ∀ τ', rprod p (S.map g) τ' =
          rprod p (R.map g) τ' * rprod p (idx.map g) τ' := by
        intro τ'
        rw [rprod_perm p g hR τ']
        simp only [rprod, List.map_append, List.prod_append]
        ring
      have hRc : ∀ j, rprod p (R.map g) (Function.update τ l j) = rprod p (R.map g) τ := by
        intro j
        refine rprod_congr _ _ _ _ fun F hF x hxF => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
        have hxl : x ≠ l := fun e => hRl i hi (e ▸ hxF)
        exact Function.update_of_ne hxl _ _
      simp only [sumR, hsplit, hRc, ← Finset.mul_sum, hv]
      simp only [rprod, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, hc]
    calc sumR D (st.map Prod.fst).reverse (sumR D [l] (rprod p (S.map g))) σ
        = sumR D (st.map Prod.fst).reverse (rprod p ((R ++ [c]).map g)) σ := by
          apply sumR_congr
          intro τ hτ hr
          apply inner τ
          · intro x hxU
            by_cases hm : x ∈ (st.map Prod.fst).reverse
            · exact hr x hm
            · rw [hτ x hm]; exact hσ x hxU
          · intro x hx; exact hr x (by simpa using hx)
      _ = rprod p (fin.map g) σ := IH σ hσ

theorem chainI_val (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (g : ℕ → RFac) (L : List RFac)
    (st : List (ℕ × RFac × List ℕ)) (fin : List ℕ)
    (hL : (List.range L.length).map g = L)
    (hN : ∀ k (h : k < st.length), g (L.length + k) = (st[k]).2.1.trim)
    (hE : (st.all fun s => elimR p D s.1 (s.2.2.map g) s.2.1) = true)
    (hP : (st.flatMap (fun s => s.2.2) ++ fin).Perm (List.range (L.length + st.length)))
    (hchk : chkI g L.length 0 st fin = true) (m : ℕ)
    (hm : labMask (st.map Prod.fst) ||| labMask U = m)
    (hU : (L.all fun F => F.scope.all fun x => m.testBit x) = true) :
    ChainV p D U L (st.map Prod.fst) (fin.map g) := by
  have hU' : ∀ F ∈ L, ∀ x ∈ F.scope, x ∈ U ∨ x ∈ st.map Prod.fst := by
    subst hm
    simp only [List.all_eq_true, Nat.testBit_or, testBit_labMask, Bool.or_eq_true,
      decide_eq_true_eq] at hU
    exact fun F hF x hx => (hU F hF x hx).symm
  refine ⟨fun σ hσ => ?_, hU'⟩
  rw [← hL]
  refine chainI_core p D U g st L.length 0 (List.range L.length) fin hN hE
    (by rw [List.range_add] at hP; exact hP) (fun i hi => List.mem_range.1 hi) hchk ?_ σ hσ
  intro i hi x hx
  refine hU' _ ?_ x hx
  rw [← hL]
  exact List.mem_map_of_mem hi

/-- Entry `i` of the concatenation of chunks of length `B`. -/
def chunkGet {α : Type} (B : ℕ) (d : α) (CS : List (List α)) (i : ℕ) : α :=
  (CS.getD (i / B) []).getD (i % B) d

/-- Every chunk at most `B` long, every chunk but the last exactly `B`. -/
def chunksOK {α : Type} (B : ℕ) (CS : List (List α)) : Bool :=
  CS.all (fun c => decide (c.length ≤ B)) && CS.dropLast.all (fun c => c.length == B)

theorem chunksOK_tail {α : Type} (B : ℕ) (c : List α) (rest : List (List α))
    (h : chunksOK B (c :: rest) = true) : chunksOK B rest = true := by
  cases rest with
  | nil => simp [chunksOK]
  | cons c' cs =>
    simp only [chunksOK, List.all_cons, List.dropLast_cons_cons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.2, h.2.2⟩

theorem chunkGet_eq {α : Type} (B : ℕ) (hB : 0 < B) (d : α) :
    ∀ (CS : List (List α)), chunksOK B CS = true →
      ∀ i, chunkGet B d CS i = CS.flatten.getD i d
  | [], _, i => by simp [chunkGet]
  | [c], h, i => by
    simp only [chunksOK, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
      List.dropLast_singleton] at h
    simp only [chunkGet, List.flatten_cons, List.flatten_nil, List.append_nil]
    by_cases hi : i < B
    · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · have h1 : 1 ≤ i / B := (Nat.one_le_div_iff hB).2 (by omega)
      have e1 : [c].getD (i / B) [] = [] := List.getD_eq_default _ _ (by simp; omega)
      have e2 : c.getD i d = d := List.getD_eq_default _ _ (by omega)
      rw [e1, e2]; simp
  | c :: c' :: cs, h, i => by
    have h' := chunksOK_tail B c (c' :: cs) h
    have hc : c.length = B := by
      simp only [chunksOK, List.all_cons, List.dropLast_cons_cons, Bool.and_eq_true,
        beq_iff_eq] at h
      exact h.2.1
    have ih := chunkGet_eq B hB d (c' :: cs) h'
    simp only [List.flatten_cons] at ih ⊢
    by_cases hi : i < B
    · simp only [chunkGet, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega), hc, ← ih]
      have e1 : i / B = (i - B) / B + 1 := Nat.div_eq_sub_div hB (by omega)
      have e2 : i % B = (i - B) % B := Nat.mod_eq_sub_mod (by omega)
      simp only [chunkGet, e1, e2, List.getD_cons_succ]

/-- The factor with index `i`: leaf `i` below `nL`, else step `i - nL`'s new factor trimmed. -/
def gI (B nL : ℕ) (LC : List (List RFac)) (SC : List (List (ℕ × RFac × List ℕ))) (i : ℕ) :
    RFac :=
  if i < nL then chunkGet B ⟨[], .leaf 0⟩ LC i
  else (chunkGet B (0, ⟨[], .leaf 0⟩, []) SC (i - nL)).2.1.trim

theorem all_flatten_of {α : Type} (P : α → Bool) (CS : List (List α))
    (h : (CS.all fun c => c.all P) = true) : CS.flatten.all P = true := by
  simpa [List.all_eq_true] using h

/-- `chainI_val` over the leaves `LC` and steps `SC` in chunks of `B`, the factors read by
`gI`. -/
theorem chainI_chunks (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (B nL : ℕ) (LC : List (List RFac))
    (SC : List (List (ℕ × RFac × List ℕ))) (fin : List ℕ) (hB : 0 < B)
    (hok : (chunksOK B LC && chunksOK B SC && LC.flatten.length == nL) = true)
    (hE : (SC.flatten.all fun s => elimR p D s.1 (s.2.2.map (gI B nL LC SC)) s.2.1) = true)
    (hP : (SC.flatten.flatMap (fun s => s.2.2) ++ fin).Perm
      (List.range (nL + SC.flatten.length)))
    (hchk : chkI (gI B nL LC SC) nL 0 SC.flatten fin = true) (m : ℕ)
    (hm : labMask (SC.flatten.map Prod.fst) ||| labMask U = m)
    (hU : (LC.flatten.all fun F => F.scope.all fun x => m.testBit x) = true) :
    ChainV p D U LC.flatten (SC.flatten.map Prod.fst) (fin.map (gI B nL LC SC)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hL, hS⟩, hn⟩ := hok
  subst hn
  refine chainI_val p D U _ LC.flatten SC.flatten fin ?_ ?_ hE hP hchk m hm hU
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, gI, if_pos h2,
      chunkGet_eq B hB _ LC hL, List.getD_eq_getElem _ _ h2]
  · intro k h
    simp only [gI, if_neg (by omega : ¬ (LC.flatten.length + k < LC.flatten.length)),
      Nat.add_sub_cancel_left, chunkGet_eq B hB _ SC hS, List.getD_eq_getElem _ _ h]

/-- `chainI_chunks` onto the leaves `L`, the labels `labs` and the final factors `final`, the
eliminations checked per chunk. -/
theorem chainI_out (p : ℕ) (D : ℕ → ℕ) (U : List ℕ) (B nL : ℕ) (LC : List (List RFac))
    (SC : List (List (ℕ × RFac × List ℕ))) (fin : List ℕ) (L : List RFac) (labs : List ℕ)
    (final : List RFac) (hB : 0 < B)
    (hok : (chunksOK B LC && chunksOK B SC && LC.flatten.length == nL) = true)
    (hLC : LC.flatten = L) (hlabs : SC.flatten.map Prod.fst = labs)
    (hfin : fin.map (gI B nL LC SC) = final)
    (hE : (SC.all fun c => c.all fun s => elimR p D s.1 (s.2.2.map (gI B nL LC SC)) s.2.1) =
      true)
    (hP : (SC.flatten.flatMap (fun s => s.2.2) ++ fin).Perm
      (List.range (nL + SC.flatten.length)))
    (hchk : chkI (gI B nL LC SC) nL 0 SC.flatten fin = true) (m : ℕ)
    (hm : labMask labs ||| labMask U = m)
    (hU : (L.all fun F => F.scope.all fun x => m.testBit x) = true) :
    ChainV p D U L labs final := by
  subst hLC hlabs hfin
  exact chainI_chunks p D U B nL LC SC fin hB hok (all_flatten_of _ _ hE) hP hchk m hm hU

/-- `eval_res` for every `M`. -/
theorem eval_resW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (N : Net)
    (σ : ℕ → ℕ) (leaves : List RFac)
    (hlen : leaves.length = N.nodes.length)
    (hleaf : (N.nodes.zip leaves).all (fun q => leafR S M P C p w N.bnd σ q.1 q.2) = true)
    (labs : List ℕ) (final : List RFac)
    (hperm : N.int.Perm labs.reverse)
    (hc : ChainV p S.dim N.bnd leaves labs final)
    (hdis : N.bnd.all (fun x => !labs.contains x) = true)
    (hσ : ∀ x ∈ N.bnd, σ x < S.dim x) :
    tmv p w (sumLT S.dim N.int (prodW S M P C N.nodes) σ) = (rfold p final σ : ZMod p) := by
  rw [tmv_sumLT, sumR_perm _ hperm, rfold_cast]
  simp only [List.all_eq_true, Bool.not_eq_true'] at hdis
  rw [← hc.1 σ hσ]
  apply sumR_congr
  intro τ hτ hr
  show tmv p w (prodW S M P C N.nodes τ) = rprod p leaves τ
  rw [tmv_prodW]
  refine prod_leavesRW S M P C p w hp hw hM0 N.bnd σ N.nodes leaves hlen hleaf τ ?_ ?_
  · intro F hF x hxF
    rcases hc.2 F hF x hxF with hb | hs
    · by_cases hm : x ∈ labs.reverse
      · exact hr x hm
      · rw [hτ x hm]; exact hσ x hb
    · exact hr x (by simpa using hs)
  · intro x hx
    apply hτ x
    have := hdis x hx
    simpa using this

/-- A network's formal entry mod `p` at `σ` by a checked contraction of residue factors whose
leaves read the boundary labels from `σ`. -/
theorem eval_res (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (N : Net)
    (σ : ℕ → ℕ) (leaves : List RFac)
    (hlen : leaves.length = N.nodes.length)
    (hleaf : (N.nodes.zip leaves).all (fun q => leafR S M P C p w N.bnd σ q.1 q.2) = true)
    (labs : List ℕ) (final : List RFac)
    (hperm : N.int.Perm labs.reverse)
    (hc : ChainV p S.dim N.bnd leaves labs final)
    (hdis : N.bnd.all (fun x => !labs.contains x) = true)
    (hσ : ∀ x ∈ N.bnd, σ x < S.dim x) :
    tmv p w (sumLT S.dim N.int (prodW S M P C N.nodes) σ) = (rfold p final σ : ZMod p) :=
  eval_resW S M P C p w hp hw hM0 N σ leaves hlen hleaf labs final hperm hc hdis hσ

/-- `prod_leavesG` for every `M`. -/
theorem prod_leavesGW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (U : List ℕ)
    (σ : ℕ → ℕ) :
    ∀ (ns : List Node) (leaves : List RFac) (gs : List LeafH), leaves.length = ns.length →
      gs.length = ns.length →
      (ns.zip (leaves.zip gs)).all (fun q => leafG S M P C p w U σ q.1 q.2.1 q.2.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) → (∀ x ∈ U, τ x = σ x) →
        (ns.map fun n => tmv p w (valW S M P C τ n)).prod = rprod p leaves τ := by
  intro ns
  induction ns with
  | nil => intro leaves gs hlen _ _ τ _ _; cases leaves <;> simp_all [rprod]
  | cons n ns ih =>
    intro leaves gs hlen hglen hleaf τ hτ hU
    cases leaves with
    | nil => simp at hlen
    | cons F Fs =>
      cases gs with
      | nil => simp at hglen
      | cons g gs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hleaf
        have h1 := ih Fs gs (by simpa using hlen) (by simpa using hglen) hleaf.2 τ
          (fun F hF => hτ F (by simp [hF])) hU
        simp only [rprod, List.map_cons, List.prod_cons] at h1 ⊢
        rw [h1, leafG_valW S M P C p w hp hw hM0 U σ n F g hleaf.1 τ (hτ F (by simp)) hU]

theorem prod_leavesG (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (U : List ℕ)
    (σ : ℕ → ℕ) :
    ∀ (ns : List Node) (leaves : List RFac) (gs : List LeafH), leaves.length = ns.length →
      gs.length = ns.length →
      (ns.zip (leaves.zip gs)).all (fun q => leafG S M P C p w U σ q.1 q.2.1 q.2.2) = true →
      ∀ τ, (∀ F ∈ leaves, ∀ x ∈ F.scope, τ x < S.dim x) → (∀ x ∈ U, τ x = σ x) →
        (ns.map fun n => tmv p w (valW S M P C τ n)).prod = rprod p leaves τ :=
  prod_leavesGW S M P C p w hp hw hM0 U σ

/-- `eval_resG` for every `M`. -/
theorem eval_resGW (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (N : Net)
    (σ : ℕ → ℕ) (leaves : List RFac) (gs : List LeafH)
    (hlen : leaves.length = N.nodes.length ∧ gs.length = N.nodes.length)
    (hleaf : (N.nodes.zip (leaves.zip gs)).all
      (fun q => leafG S M P C p w N.bnd σ q.1 q.2.1 q.2.2) = true)
    (labs : List ℕ) (final : List RFac)
    (hperm : N.int.Perm labs.reverse)
    (hc : ChainV p S.dim N.bnd leaves labs final)
    (hdis : N.bnd.all (fun x => !labs.contains x) = true)
    (hσ : ∀ x ∈ N.bnd, σ x < S.dim x) :
    tmv p w (sumLT S.dim N.int (prodW S M P C N.nodes) σ) = (rfold p final σ : ZMod p) := by
  rw [tmv_sumLT, sumR_perm _ hperm, rfold_cast]
  simp only [List.all_eq_true, Bool.not_eq_true'] at hdis
  rw [← hc.1 σ hσ]
  apply sumR_congr
  intro τ hτ hr
  show tmv p w (prodW S M P C N.nodes τ) = rprod p leaves τ
  rw [tmv_prodW]
  refine prod_leavesGW S M P C p w hp hw hM0 N.bnd σ N.nodes leaves gs hlen.1 hlen.2 hleaf τ
    ?_ ?_
  · intro F hF x hxF
    rcases hc.2 F hF x hxF with hb | hs
    · by_cases hm : x ∈ labs.reverse
      · exact hr x hm
      · rw [hτ x hm]; exact hσ x hb
    · exact hr x (by simpa using hs)
  · intro x hx
    apply hτ x
    have := hdis x hx
    simpa using this

/-- `eval_res` with each leaf checked by `leafG` and its table in `gs`. -/
theorem eval_resG (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (hp : p ≠ 0) (hw : (w : ZMod p) ^ M = 1) (hM0 : 0 < M) (hMb : M ≤ 2 ^ 64) (N : Net)
    (σ : ℕ → ℕ) (leaves : List RFac) (gs : List LeafH)
    (hlen : leaves.length = N.nodes.length ∧ gs.length = N.nodes.length)
    (hleaf : (N.nodes.zip (leaves.zip gs)).all
      (fun q => leafG S M P C p w N.bnd σ q.1 q.2.1 q.2.2) = true)
    (labs : List ℕ) (final : List RFac)
    (hperm : N.int.Perm labs.reverse)
    (hc : ChainV p S.dim N.bnd leaves labs final)
    (hdis : N.bnd.all (fun x => !labs.contains x) = true)
    (hσ : ∀ x ∈ N.bnd, σ x < S.dim x) :
    tmv p w (sumLT S.dim N.int (prodW S M P C N.nodes) σ) = (rfold p final σ : ZMod p) :=
  eval_resGW S M P C p w hp hw hM0 N σ leaves gs hlen hleaf labs final hperm hc hdis hσ

/-- The `all` of a zipped pair of lists from `k` on, from its entry at `k` and its rest. -/
theorem zipAll_drop {α β : Type*} (g : α × β → Bool) (ns : List α) (ls : List β) (k : ℕ)
    (h1 : (((ns.drop k).zip (ls.drop k)).take 1).all g = true)
    (h2 : ((ns.drop (k + 1)).zip (ls.drop (k + 1))).all g = true) :
    ((ns.drop k).zip (ls.drop k)).all g = true := by
  rw [show ns.drop (k + 1) = (ns.drop k).drop 1 by simp [List.drop_drop],
    show ls.drop (k + 1) = (ls.drop k).drop 1 by simp [List.drop_drop]] at h2
  generalize ns.drop k = A at *
  generalize ls.drop k = B at *
  rcases A with _ | ⟨a, as⟩ <;> rcases B with _ | ⟨b, bs⟩ <;> simp_all

/-- The mask with the bits `l`. -/
def rpBits : List ℕ → ℕ
  | [] => 0
  | x :: xs => rpBits xs ||| 2 ^ x

theorem testBit_rpBits (y : ℕ) : ∀ l : List ℕ, (rpBits l).testBit y = true ↔ y ∈ l
  | [] => by simp [rpBits]
  | x :: xs => by
    simp only [rpBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      testBit_rpBits y xs, decide_eq_true_eq, List.mem_cons]
    tauto

/-- `l` has no repeated entry and none among the bits of `m`. -/
def rpNodup : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, m => !m.testBit x && rpNodup xs (m ||| 2 ^ x)

theorem rpNodup_ok : ∀ (l : List ℕ) (m : ℕ), rpNodup l m = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], _, _ => by simp
  | x :: xs, m, h => by
    simp only [rpNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := rpNodup_ok xs _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun hx => ?_, h1⟩, ?_⟩
    · have := h2 x hx
      simp [Nat.testBit_or, Nat.testBit_two_pow] at this
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h.1
      · have := h2 y hy
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

/-- `a` is a permutation of `b`, checked by masks. -/
def permB (a b : List ℕ) : Bool :=
  a.length == b.length && rpNodup a 0 && a.all (rpBits b).testBit

theorem perm_of_permB (a b : List ℕ) (h : permB a b = true) : a.Perm b := by
  simp only [permB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, ha⟩, hs⟩ := h
  have hsub : a ⊆ b := fun x hx => (testBit_rpBits x b).1 (hs x hx)
  exact ((rpNodup_ok a 0 ha).1.subperm hsub).perm_of_length_le (by omega)

theorem zip_drop'{α β : Type*} : ∀ (c : ℕ) (A : List α) (B : List β),
    (A.zip B).drop c = (A.drop c).zip (B.drop c)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | c + 1, _ :: A, _ :: B => by simp [zip_drop' c A B]

theorem zipAll_dropN {α β : Type*} (g : α × β → Bool) (ns : List α) (ls : List β) (k c : ℕ)
    (h1 : (((ns.drop k).zip (ls.drop k)).take c).all g = true)
    (h2 : ((ns.drop (k + c)).zip (ls.drop (k + c))).all g = true) :
    ((ns.drop k).zip (ls.drop k)).all g = true := by
  rw [show ns.drop (k + c) = (ns.drop k).drop c by simp [List.drop_drop, Nat.add_comm],
    show ls.drop (k + c) = (ls.drop k).drop c by simp [List.drop_drop, Nat.add_comm],
    ← zip_drop'] at h2
  rw [← List.take_append_drop c ((ns.drop k).zip (ls.drop k)), List.all_append, h1, h2]
  rfl

/-- `leafR` with the dimension function `D` in place of `S.dim`. -/
def leafRD (S : Shape) (D : ℕ → ℕ) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U : List ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) : Bool :=
  (n.outs ++ n.ins).all (fun x => F.scope.contains x || U.contains x) &&
    (assigns D F.scope).all fun τ => F.at τ == tmN p w M (valW S M P C (pin U σ τ) n)

theorem leafR_D (S : Shape) (D : ℕ → ℕ) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U : List ℕ) (σ : ℕ → ℕ) (hD : S.dim = D) (ns : List Node) (ls : List RFac)
    (h : (ns.zip ls).all (fun q => leafRD S D M P C p w U σ q.1 q.2) = true) :
    (ns.zip ls).all (fun q => leafR S M P C p w U σ q.1 q.2) = true := by
  subst hD
  exact h

/-- `pin` with the membership in `U` read from the mask `m`. -/
def pinM (m : ℕ) (σ τ : ℕ → ℕ) (x : ℕ) : ℕ := if m.testBit x then σ x else τ x

/-- `leafRD` with the membership in `U` read from the mask `m`, boundary values from `σ`. -/
def leafRM (S : Shape) (D : ℕ → ℕ) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (m : ℕ) (σ : ℕ → ℕ) (n : Node) (F : RFac) : Bool :=
  (n.outs ++ n.ins).all (fun x => F.scope.contains x || m.testBit x) &&
    (assigns D F.scope).all fun τ => F.at τ == tmN p w M (valW S M P C (pinM m σ τ) n)

theorem leafR_M (S : Shape) (D : ℕ → ℕ) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U : List ℕ) (σ σP : ℕ → ℕ) (m : ℕ) (hD : S.dim = D) (hm : rpBits U = m)
    (hσ : U.all (fun x => σ x == σP x) = true) (ns : List Node) (ls : List RFac)
    (h : (ns.zip ls).all (fun q => leafRM S D M P C p w m σP q.1 q.2) = true) :
    (ns.zip ls).all (fun q => leafR S M P C p w U σ q.1 q.2) = true := by
  subst hD
  have hb : ∀ x, m.testBit x = U.contains x := by
    intro x
    subst hm
    rw [Bool.eq_iff_iff, testBit_rpBits, List.contains_iff_mem]
  have hp : ∀ τ, pin U σ τ = pinM m σP τ := by
    intro τ
    funext x
    simp only [pin, pinM, hb]
    split
    · next hx =>
      simp only [List.all_eq_true, beq_iff_eq] at hσ
      exact hσ x (List.contains_iff_mem.1 hx)
    · rfl
  have e : (fun q : Node × RFac => leafR S M P C p w U σ q.1 q.2) =
      fun q => leafRM S S.dim M P C p w m σP q.1 q.2 := by
    funext q
    simp only [leafR, leafRM, hb, hp]
  rw [e]
  exact h

/-- The first entry of the zip of `ns` and `ls` from `k` on, from their entries at `k`. -/
theorem take1_of {α β : Type*} (g : α × β → Bool) (ns : List α) (ls : List β) (k : ℕ) (a : α)
    (b : β) (ha : ns[k]? = some a) (hb : ls[k]? = some b) (h : g (a, b) = true) :
    (((ns.drop k).zip (ls.drop k)).take 1).all g = true := by
  induction k generalizing ns ls with
  | zero =>
    rcases ns with _ | ⟨x, xs⟩ <;> rcases ls with _ | ⟨y, ys⟩ <;> simp_all
  | succ k ih =>
    rcases ns with _ | ⟨x, xs⟩ <;> rcases ls with _ | ⟨y, ys⟩
    · simp at ha
    · simp at ha
    · simp at hb
    · exact ih xs ys (by simpa using ha) (by simpa using hb)

/-! ## Refutation -/

/-- The formal sum of an integer vector. -/
def vterms (f : List ℤ) : Terms := ofCoeffs [] f 0

theorem tv_vterms (z : ℂ) (f : List ℤ) : tv z [] (vterms f) = cvz z f := by
  simp [vterms, tv_ofCoeffs, mono_nil]

/-- A formal sum negated. -/
def tneg (t : Terms) : Terms := t.map fun q => (-q.1, q.2)

theorem tv_tneg (z : ℂ) (xs : List ℂ) (t : Terms) : tv z xs (tneg t) = -tv z xs t := by
  induction t with
  | nil => simp [tneg, tv]
  | cons q t ih =>
    have e1 : tneg (q :: t) = (-q.1, q.2) :: tneg t := rfl
    rw [e1, tv_cons, tv_cons, ih]
    push_cast
    ring

theorem tmv_tneg (p w : ℕ) (t : Terms) : tmv p w (tneg t) = -tmv p w t := by
  induction t with
  | nil => simp [tneg, tmv]
  | cons q t ih =>
    have e1 : tneg (q :: t) = (-q.1, q.2) :: tneg t := rfl
    have e2 : ∀ (r : ℤ × ℕ × List ℤ) (u : Terms), tmv p w (r :: u) =
        (r.1 : ZMod p) * (w : ZMod p) ^ r.2.1 + tmv p w u := fun r u => by simp [tmv]
    rw [e1, e2, e2, ih]
    push_cast
    ring

/-- `refute_resW` with `L s K` written as the formal sums `f₁`, `f₂`. -/
theorem refute_resT {E : Env} {s₁ s₂ : ℂ} {N₁ N₂ : Net} (σ : ℕ → ℕ) (hin : InRange E N₁.bnd σ)
    (M p w : ℕ) [Fact p.Prime] (hM : 0 < M) (hw : IsPrimitiveRoot (w : ZMod p) M)
    (K₁ K₂ : ℂ) (T₁ T₂ : Terms) (r₁ r₂ : ℕ)
    (h₁ : eval E N₁ σ = K₁ * tv (om M) [] T₁ ∧ tmv p w T₁ = r₁)
    (h₂ : eval E N₂ σ = K₂ * tv (om M) [] T₂ ∧ tmv p w T₂ = r₂)
    (he : Equal E s₁ N₁ s₂ N₂) (L : ℂ) (f₁ f₂ : Terms)
    (hf₁ : L * (s₁ * K₁) = tv (om M) [] f₁) (hf₂ : L * (s₂ * K₂) = tv (om M) [] f₂)
    (hne : tmN p w M f₁ * r₁ % p ≠ tmN p w M f₂ * r₂ % p) : False := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hwM : (w : ZMod p) ^ M = 1 := hw.pow_eq_one
  have h0 := he.2 σ hin
  simp only [h₁.1, h₂.1] at h0
  have hnil : ∀ x ∈ ([] : List ℂ), x ≠ 0 := by simp
  have hR : tv (om M) [] (tmul f₁ T₁ ++ tneg (tmul f₂ T₂)) = 0 := by
    simp only [tv_append, tv_tneg, tv_mul _ _ hnil]
    linear_combination L * h0 - tv (om M) [] T₁ * hf₁ + tv (om M) [] T₂ * hf₂
  have hz := tmv_eq_zero p w M hM hw _ hR
  simp only [tmv_append, tmv_tneg, tmv_mul] at hz
  simp only [h₁.2, h₂.2] at hz
  simp only [← tmN_castW p w M hp0 hwM hM f₁, ← tmN_castW p w M hp0 hwM hM f₂]
    at hz
  apply hne
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  linear_combination hz

/-- `refute_res` for every `M`. -/
theorem refute_resW {E : Env} {s₁ s₂ : ℂ} {N₁ N₂ : Net} (σ : ℕ → ℕ) (hin : InRange E N₁.bnd σ)
    (M p w : ℕ) [Fact p.Prime] (hM : 0 < M) (hw : IsPrimitiveRoot (w : ZMod p) M)
    (K₁ K₂ : ℂ) (T₁ T₂ : Terms) (r₁ r₂ : ℕ)
    (h₁ : eval E N₁ σ = K₁ * tv (om M) [] T₁ ∧ tmv p w T₁ = r₁)
    (h₂ : eval E N₂ σ = K₂ * tv (om M) [] T₂ ∧ tmv p w T₂ = r₂)
    (he : Equal E s₁ N₁ s₂ N₂) (L : ℂ) (f₁ f₂ : List ℤ)
    (hf₁ : L * (s₁ * K₁) = cvz (om M) f₁) (hf₂ : L * (s₂ * K₂) = cvz (om M) f₂)
    (hne : tmN p w M (vterms f₁) * r₁ % p ≠ tmN p w M (vterms f₂) * r₂ % p) : False :=
  refute_resT σ hin M p w hM hw K₁ K₂ T₁ T₂ r₁ r₂ h₁ h₂ he L (vterms f₁) (vterms f₂)
    (hf₁.trans (tv_vterms _ _).symm) (hf₂.trans (tv_vterms _ _).symm) hne

/-- Two scaled networks whose entries at `σ` are `K` times formal sums with residues `r₁`,
`r₂` are not equal when `L s K` are the integer vectors `f₁`, `f₂` and
`f₁(w) r₁ ≠ f₂(w) r₂` mod `p`. -/
theorem refute_res {E : Env} {s₁ s₂ : ℂ} {N₁ N₂ : Net} (σ : ℕ → ℕ) (hin : InRange E N₁.bnd σ)
    (M p w : ℕ) [Fact p.Prime] (hM : 0 < M) (hMb : M ≤ 2 ^ 64) (hw : IsPrimitiveRoot (w : ZMod p) M)
    (K₁ K₂ : ℂ) (T₁ T₂ : Terms) (r₁ r₂ : ℕ)
    (h₁ : eval E N₁ σ = K₁ * tv (om M) [] T₁ ∧ tmv p w T₁ = r₁)
    (h₂ : eval E N₂ σ = K₂ * tv (om M) [] T₂ ∧ tmv p w T₂ = r₂)
    (he : Equal E s₁ N₁ s₂ N₂) (L : ℂ) (f₁ f₂ : List ℤ)
    (hf₁ : L * (s₁ * K₁) = cvz (om M) f₁) (hf₂ : L * (s₂ * K₂) = cvz (om M) f₂)
    (hne : tmN p w M (vterms f₁) * r₁ % p ≠ tmN p w M (vterms f₂) * r₂ % p) : False :=
  refute_resW σ hin M p w hM hw K₁ K₂ T₁ T₂ r₁ r₂ h₁ h₂ he L f₁ f₂ hf₁ hf₂ hne

/-! ## Eliminations on packed numbers -/

/-- `Σ_{v < n} f (T.child v) 2^(s v)`. -/
def pkS (f : RT → ℕ) (s : ℕ) : ℕ → RT → ℕ
  | 0, _ => 0
  | n + 1, T => Nat.add (f (T.child 0)) (Nat.shiftLeft (pkS f s n T.rest) s)

/-- A cursor's entries mod `p` at `l = j`, packed by the levels `(x, d, s)`: `x` read at `s`
when `d = 0`, else its `d` subtables `s` bits apart. -/
def pkH (p l j : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ × RT → ℕ
  | [], c => Nat.mod (RT.get (fun _ => 0) [] (adv1 l j c).2) p
  | (x, d, s) :: L, c => if c.2.isZ then 0 else
      match c.1 with
      | [] => pkH p l j L c
      | y :: ys => if y = x then
            match d with
            | 0 => pkH p l j L (ys, c.2.child s)
            | d + 1 => pkS (fun T => pkH p l j L (ys, T)) s (d + 1) c.2
          else pkH p l j L c

/-- The product over the cursors `cs` of `f`. -/
def pkP (f : List ℕ × RT → ℕ) : List (List ℕ × RT) → ℕ
  | [] => 1
  | c :: cs => Nat.mul (f c) (pkP f cs)

/-- `f` on every subtable of a level; a leaf is itself. -/
def RT.mp (f : RT → RT) : RT → RT
  | .cons h t => .cons (f h) (RT.mp f t)
  | T => T

/-- A table with one level per label of the scope, its levels at `l` without their first
subtable. -/
def RT.nx (l : ℕ) : List ℕ → RT → RT
  | [], T => T
  | y :: ys, T => if y = l then T.rest else RT.mp (RT.nx l ys) T

/-- The sum over the first `n` values of `l` of the product of the packed cursors, the
cursors' tables moved one value of `l` at a time. -/
def pkJ (p l : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ → List (List ℕ × RT) → ℕ
  | 0, _ => 0
  | n + 1, cs => Nat.add (pkP (pkH p l 0 L) cs)
      (pkJ p l L n (cs.map fun c => (c.1, RT.nx l c.1 c.2)))

/-- `f` holds of the first `n` subtables, each with its `s` bits of the number. -/
def rdS (f : RT → ℕ → Bool) (s : ℕ) : ℕ → RT → ℕ → Bool
  | 0, _, _ => true
  | k + 1, T, n => f (T.child 0) (Nat.mod n (Nat.pow 2 s)) &&
      rdS f s k T.rest (Nat.shiftRight n s)

/-- A table's entries are the fields mod `p` of a number packed by the levels. -/
def rdH (p : ℕ) : List (ℕ × ℕ × ℕ) → RT → ℕ → Bool
  | [], T, n => Nat.beq (RT.get (fun _ => 0) [] T) (Nat.mod n p)
  | (_, 0, s) :: L, T, n => rdH p L (T.child s) n
  | (_, d + 1, s) :: L, T, n => (T.isZ && Nat.beq n 0) || rdS (rdH p L) s (d + 1) T n

/-- The bits of a number packed by the levels with fields of `w` bits. -/
def lvW (w : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => w
  | (_, 0, _) :: L => lvW w L
  | (_, d + 1, _) :: L => lvW w L * (d + 1)

/-- Every free level's shift is the width of the levels after it, and its label is next in
exactly one scope. -/
def lvOk (w : ℕ) : List (ℕ × ℕ × ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | (x, 0, _) :: L, ss => lvOk w L (ss.map (advS x))
  | (x, _ + 1, s) :: L, ss => s == lvW w L &&
      (ss.filter fun t => t.head? == some x).length == 1 && lvOk w L (ss.map (advS x))

/-- `elimV` at the assignments of the levels `L`, all entries in one number of `w`-bit
fields: per value of `l` the product of the factors' packed tables. -/
def elimP (p w : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (L : List (ℕ × ℕ × ℕ)) : Bool :=
  let ins := Fs.filter fun F => F.scope.contains l
  let cs := ins.map fun F => (F.scope, F.table)
  !new.scope.contains l && (advSAll (new.scope ++ [l]) (ins.map RFac.scope)).all (· == []) &&
    L.map Prod.fst == new.scope && lvOk w L (ins.map RFac.scope) && Nat.ble 1 p &&
    Nat.ble (p ^ ins.length * D l) (2 ^ w - 1) &&
    rdH p L new.table (pkJ p l L (D l) cs)

/-- `τ` is an assignment of the levels: read values at the fixed ones, below `d` at the free. -/
def inLv (τ : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (x, 0, s) :: L => τ x = s ∧ inLv τ L
  | (x, d + 1, _) :: L => τ x < d + 1 ∧ inLv τ L

open Finset in
/-- The function `b` of the cursors, packed over the levels. -/
def pkG (b : List (List ℕ × RT) → ℕ) : List (ℕ × ℕ × ℕ) → List (List ℕ × RT) → ℕ
  | [], cs => b cs
  | (x, 0, s) :: L, cs => pkG b L (cs.map (adv1 x s))
  | (x, d + 1, s) :: L, cs => ∑ v ∈ range (d + 1), pkG b L (cs.map (adv1 x v)) * 2 ^ (s * v)

open Finset in
theorem pkS_eq (f : RT → ℕ) (s : ℕ) : ∀ (n : ℕ) (T : RT),
    pkS f s n T = ∑ v ∈ range n, f (T.child v) * 2 ^ (s * v) := by
  intro n
  induction n with
  | zero => intro T; rfl
  | succ n ih =>
    intro T
    have h : pkS f s (n + 1) T = f (T.child 0) + (pkS f s n T.rest) <<< s := rfl
    rw [h, ih, Nat.shiftLeft_eq, sum_range_succ', Finset.sum_mul, add_comm]
    simp only [RT.child_rest, mul_zero, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [mul_assoc, ← pow_add]
    congr 2

theorem pkP_eq (f : List ℕ × RT → ℕ) : ∀ cs, pkP f cs = (cs.map f).prod := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.prod_cons, ← ih]; rfl

theorem pkH_zero (p l j : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (s : List ℕ),
    pkH p l j L (s, .leaf 0) = 0
  | [], s => by
    have h : pkH p l j [] (s, .leaf 0) = RT.get (fun _ => 0) [] (adv1 l j (s, .leaf 0)).2 % p := rfl
    rw [h, adv1_leaf l j 0 _ rfl]
    simp [RT.get]
  | (x, d, t) :: L, s => by simp [pkH, RT.isZ]

/-- A level whose label is not next leaves the cursor. -/
theorem pkH_skip (p l j x d s : ℕ) (L : List (ℕ × ℕ × ℕ)) (c : List ℕ × RT)
    (h : c.1.head? ≠ some x) : pkH p l j ((x, d, s) :: L) c = pkH p l j L c := by
  obtain ⟨t, T⟩ := c
  by_cases hz : T.isZ = true
  · have := RT.isZ_eq _ hz
    subst this
    rw [pkH_zero, pkH_zero]
  · cases t with
    | nil => simp [pkH, hz]
    | cons y ys =>
      have hy : y ≠ x := fun e => h (by simp [e])
      simp [pkH, hz, hy]

theorem adv1_skip (x v : ℕ) (c : List ℕ × RT) (h : c.1.head? ≠ some x) : adv1 x v c = c := by
  obtain ⟨t, T⟩ := c
  cases t with
  | nil => rfl
  | cons y ys =>
    have hy : y ≠ x := fun e => h (by simp [e])
    simp [adv1, hy]

theorem pkH_fix (p l j x s : ℕ) (L : List (ℕ × ℕ × ℕ)) (c : List ℕ × RT) :
    pkH p l j ((x, 0, s) :: L) c = pkH p l j L (adv1 x s c) := by
  by_cases h : c.1.head? = some x
  · obtain ⟨t, T⟩ := c
    cases t with
    | nil => simp at h
    | cons y ys =>
      have hy : y = x := by simpa using h
      subst hy
      by_cases hz : T.isZ = true
      · have := RT.isZ_eq _ hz
        subst this
        rw [pkH_zero]
        simp [adv1, RT.child, pkH_zero]
      · simp [pkH, hz, adv1]
  · rw [pkH_skip _ _ _ _ _ _ _ _ h, adv1_skip _ _ _ h]

open Finset in
theorem pkH_free (p l j x d s : ℕ) (L : List (ℕ × ℕ × ℕ)) (c : List ℕ × RT)
    (h : c.1.head? = some x) : pkH p l j ((x, d + 1, s) :: L) c =
      ∑ v ∈ range (d + 1), pkH p l j L (adv1 x v c) * 2 ^ (s * v) := by
  obtain ⟨t, T⟩ := c
  cases t with
  | nil => simp at h
  | cons y ys =>
    have hy : y = x := by simpa using h
    subst hy
    by_cases hz : T.isZ = true
    · have := RT.isZ_eq _ hz
      subst this
      rw [pkH_zero]
      simp [adv1, RT.child, pkH_zero]
    · have e : pkH p l j ((y, d + 1, s) :: L) (y :: ys, T) =
          pkS (fun T => pkH p l j L (ys, T)) s (d + 1) T := by simp [pkH, hz]
      rw [e, pkS_eq]
      simp [adv1]

theorem RT.nx_leaf (l v : ℕ) : ∀ ys : List ℕ, RT.nx l ys (.leaf v) = .leaf v
  | [] => rfl
  | y :: ys => by by_cases h : y = l <;> simp [RT.nx, h, RT.rest, RT.mp]

theorem RT.child_mp (l : ℕ) (ys : List ℕ) : ∀ (T : RT) (k : ℕ),
    (RT.mp (RT.nx l ys) T).child k = RT.nx l ys (T.child k)
  | .cons _ _, 0 => rfl
  | .cons _ t, k + 1 => RT.child_mp l ys t k
  | .leaf v, k => by simp [RT.mp, RT.child, RT.nx_leaf]
  | .nil, k => by simp [RT.mp, RT.child, RT.nx_leaf]

theorem adv1_nx (l x v : ℕ) (hx : x ≠ l) (c : List ℕ × RT) :
    adv1 x v (c.1, RT.nx l c.1 c.2) = ((adv1 x v c).1, RT.nx l (adv1 x v c).1 (adv1 x v c).2) := by
  obtain ⟨t, T⟩ := c
  cases t with
  | nil => rfl
  | cons y ys =>
    by_cases hy : y = x
    · have hl : y ≠ l := by rw [hy]; exact hx
      simp [adv1, hy, RT.nx, hx, RT.child_mp]
    · simp [adv1, hy]

/-- Moving the table by one value of `l` moves the packed cursor by one. -/
theorem pkH_nx (p l j : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (c : List ℕ × RT),
    l ∉ L.map Prod.fst → pkH p l j L (c.1, RT.nx l c.1 c.2) = pkH p l (j + 1) L c := by
  intro L
  induction L with
  | nil =>
    intro c _
    obtain ⟨t, T⟩ := c
    show RT.get (fun _ => 0) [] (adv1 l j (t, RT.nx l t T)).2 % p =
      RT.get (fun _ => 0) [] (adv1 l (j + 1) (t, T)).2 % p
    cases t with
    | nil => rfl
    | cons y ys =>
      by_cases hy : y = l
      · simp [adv1, RT.nx, hy, RT.child_rest]
      · simp only [adv1, RT.nx, hy, ite_false]
        cases T <;> rfl
  | cons a L ih =>
    intro c hl
    obtain ⟨x, d, s⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    obtain ⟨hx, hL⟩ := hl
    cases d with
    | zero => rw [pkH_fix, pkH_fix, adv1_nx l x s (Ne.symm hx), ih _ hL]
    | succ d =>
      by_cases h : c.1.head? = some x
      · rw [pkH_free p l j x d s L (c.1, RT.nx l c.1 c.2) h, pkH_free p l (j + 1) x d s L c h]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [adv1_nx l x v (Ne.symm hx), ih _ hL]
      · rw [pkH_skip p l j x _ s L (c.1, RT.nx l c.1 c.2) h, pkH_skip p l (j + 1) x _ s L c h,
          ih _ hL]

open Finset in
theorem pkJ_eq (p l : ℕ) (L : List (ℕ × ℕ × ℕ)) (hl : l ∉ L.map Prod.fst) :
    ∀ (n : ℕ) (cs : List (List ℕ × RT)),
      pkJ p l L n cs = ∑ j ∈ range n, (cs.map (pkH p l j L)).prod := by
  intro n
  induction n with
  | zero => intro cs; rfl
  | succ n ih =>
    intro cs
    have h : pkJ p l L (n + 1) cs = pkP (pkH p l 0 L) cs +
        pkJ p l L n (cs.map fun c => (c.1, RT.nx l c.1 c.2)) := rfl
    rw [h, ih, pkP_eq, sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => pkH_nx p l j L c hl

theorem prod_skip (x : ℕ) (A : List ℕ × RT → ℕ) (B : List ℕ × RT → ℕ) :
    ∀ cs : List (List ℕ × RT), (∀ c, c.1.head? ≠ some x → A c = B c) →
      ((cs.map Prod.fst).filter fun t => t.head? == some x).length = 0 →
      (cs.map A).prod = (cs.map B).prod := by
  intro cs hA
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    by_cases hc : c.1.head? = some x
    · simp [hc] at h
    · have hc' : (c.1.head? == some x) = false := by simpa using hc
      simp only [List.map_cons, List.filter_cons, hc', Bool.false_eq_true, ite_false] at h
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hA c hc, ih h]

open Finset in
theorem prod_one (x n s : ℕ) (A : List ℕ × RT → ℕ) (B : ℕ → List ℕ × RT → ℕ)
    (h0 : ∀ v c, c.1.head? ≠ some x → A c = B v c)
    (h1 : ∀ c, c.1.head? = some x → A c = ∑ v ∈ range n, B v c * 2 ^ (s * v)) :
    ∀ cs : List (List ℕ × RT),
      ((cs.map Prod.fst).filter fun t => t.head? == some x).length = 1 →
      (cs.map A).prod = ∑ v ∈ range n, (cs.map (B v)).prod * 2 ^ (s * v) := by
  intro cs
  induction cs with
  | nil => intro h; simp at h
  | cons c cs ih =>
    intro h
    by_cases hc : c.1.head? = some x
    · have hc' : (c.1.head? == some x) = true := by simpa using hc
      simp only [List.map_cons, List.filter_cons, hc', ite_true, List.length_cons] at h
      rw [List.map_cons, List.prod_cons, h1 c hc, Finset.sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [List.map_cons, List.prod_cons,
        prod_skip x A (B v) cs (h0 v) (by omega)]
      ring
    · have hc' : (c.1.head? == some x) = false := by simpa using hc
      simp only [List.map_cons, List.filter_cons, hc', Bool.false_eq_true, ite_false] at h
      rw [List.map_cons, List.prod_cons, ih h, Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [List.map_cons, List.prod_cons, h0 v c hc]
      ring

theorem map_adv1_fst (x v : ℕ) (cs : List (List ℕ × RT)) :
    (cs.map (adv1 x v)).map Prod.fst = (cs.map Prod.fst).map (advS x) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun c _ => adv1_fst x v c

/-- The product of packed cursors is the packed product. -/
theorem prod_pkH (p w l j : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (cs : List (List ℕ × RT)),
    lvOk w L (cs.map Prod.fst) = true →
    (cs.map (pkH p l j L)).prod = pkG (fun cs => (cs.map (pkH p l j [])).prod) L cs := by
  intro L
  induction L with
  | nil => intro cs _; rfl
  | cons a L ih =>
    intro cs h
    obtain ⟨x, d, s⟩ := a
    cases d with
    | zero =>
      simp only [lvOk] at h
      simp only [pkG]
      rw [← ih _ (by rw [map_adv1_fst]; exact h), List.map_map]
      congr 1
      exact List.map_congr_left fun c _ => pkH_fix p l j x s L c
    | succ d =>
      simp only [lvOk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨_, h1⟩, h2⟩ := h
      rw [prod_one x (d + 1) s _ (fun v c => pkH p l j L (adv1 x v c))
        (fun v c hc => by rw [pkH_skip _ _ _ _ _ _ _ _ hc, adv1_skip _ _ _ hc])
        (fun c hc => pkH_free p l j x d s L c hc) cs h1]
      simp only [pkG]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← ih _ (by rw [map_adv1_fst]; exact h2), List.map_map]
      rfl

open Finset in
theorem pkG_sum (n : ℕ) (b : ℕ → List (List ℕ × RT) → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (cs : List (List ℕ × RT)),
      ∑ j ∈ range n, pkG (b j) L cs = pkG (fun cs => ∑ j ∈ range n, b j cs) L cs := by
  intro L
  induction L with
  | nil => intro cs; rfl
  | cons a L ih =>
    intro cs
    obtain ⟨x, d, s⟩ := a
    cases d with
    | zero => exact ih _
    | succ d =>
      simp only [pkG]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← ih, Finset.sum_mul]

open Finset in
theorem fields_lt (s : ℕ) (a : ℕ → ℕ) : ∀ n, (∀ v < n, a v < 2 ^ s) →
    ∑ v ∈ range n, a v * 2 ^ (s * v) < 2 ^ (s * n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih fun v hv => h v (by omega)
    have h2 : (a n + 1) * 2 ^ (s * n) ≤ 2 ^ s * 2 ^ (s * n) :=
      Nat.mul_le_mul_right _ (h n (by omega))
    rw [sum_range_succ, Nat.mul_succ, pow_add, mul_comm (2 ^ (s * n))]
    nlinarith

theorem pkG_lt (w N : ℕ) (b : List (List ℕ × RT) → ℕ)
    (hb : ∀ cs, cs.length = N → b cs < 2 ^ w) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (ss : List (List ℕ)) (cs : List (List ℕ × RT)), lvOk w L ss = true →
      cs.length = N → pkG b L cs < 2 ^ lvW w L := by
  intro L
  induction L with
  | nil => intro ss cs _ h; exact hb cs h
  | cons a L ih =>
    intro ss cs h hN
    obtain ⟨x, d, s⟩ := a
    cases d with
    | zero => exact ih _ _ h (by simpa using hN)
    | succ d =>
      simp only [lvOk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h0, _⟩, h2⟩ := h
      simp only [pkG, lvW]
      rw [← h0]
      exact fields_lt s _ (d + 1) fun v _ => by
        rw [h0]; exact ih _ _ h2 (by simpa using hN)

open Finset in
theorem rdS_get (f : RT → ℕ → Bool) (s : ℕ) : ∀ (n : ℕ) (T : RT) (a : ℕ → ℕ),
    (∀ v < n, a v < 2 ^ s) → rdS f s n T (∑ v ∈ range n, a v * 2 ^ (s * v)) = true →
    ∀ v < n, f (T.child v) (a v) = true := by
  intro n
  induction n with
  | zero => intro T a _ _ v hv; omega
  | succ n ih =>
    intro T a ha h v hv
    have e : ∑ v ∈ range (n + 1), a v * 2 ^ (s * v) =
        a 0 + 2 ^ s * ∑ v ∈ range n, a (v + 1) * 2 ^ (s * v) := by
      rw [sum_range_succ', Finset.mul_sum, add_comm]
      simp only [mul_zero, pow_zero, mul_one]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [Nat.mul_succ, pow_add]
      ring
    have h0 := ha 0 (by omega)
    have hm : (∑ v ∈ range (n + 1), a v * 2 ^ (s * v)) % 2 ^ s = a 0 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hs : (∑ v ∈ range (n + 1), a v * 2 ^ (s * v)) >>> s =
        ∑ v ∈ range n, a (v + 1) * 2 ^ (s * v) := by
      rw [e, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h0, zero_add]
    have hr : rdS f s (n + 1) T (∑ v ∈ range (n + 1), a v * 2 ^ (s * v)) =
        (f (T.child 0) ((∑ v ∈ range (n + 1), a v * 2 ^ (s * v)) % 2 ^ s) &&
          rdS f s n T.rest ((∑ v ∈ range (n + 1), a v * 2 ^ (s * v)) >>> s)) := rfl
    rw [hr, hm, hs, Bool.and_eq_true] at h
    cases v with
    | zero => exact h.1
    | succ v =>
      have := ih T.rest (fun v => a (v + 1)) (fun v hv => ha _ (by omega)) h.2 v (by omega)
      rwa [RT.child_rest] at this

theorem pkG_zero (b : List (List ℕ × RT) → ℕ) (τ : ℕ → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (cs : List (List ℕ × RT)), inLv τ L → pkG b L cs = 0 →
      b (advAll τ (L.map Prod.fst) cs) = 0 := by
  intro L
  induction L with
  | nil => intro cs _ h; exact h
  | cons a L ih =>
    intro cs hτ h
    obtain ⟨x, d, s⟩ := a
    cases d with
    | zero =>
      obtain ⟨h1, h2⟩ := hτ
      subst h1
      exact ih _ h2 h
    | succ d =>
      obtain ⟨h1, h2⟩ := hτ
      simp only [pkG, Finset.sum_eq_zero_iff, Finset.mem_range] at h
      have := h (τ x) h1
      exact ih _ h2 ((Nat.mul_eq_zero.1 this).resolve_right (by positivity))

/-- A table read against a packed function holds its values mod `p`. -/
theorem rdH_get (p w N : ℕ) (b : List (List ℕ × RT) → ℕ)
    (hb : ∀ cs, cs.length = N → b cs < 2 ^ w) (τ : ℕ → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (ss : List (List ℕ)) (T : RT) (cs : List (List ℕ × RT)),
      lvOk w L ss = true → cs.length = N → inLv τ L → rdH p L T (pkG b L cs) = true →
      T.get τ (L.map Prod.fst) = b (advAll τ (L.map Prod.fst) cs) % p := by
  intro L
  induction L with
  | nil =>
    intro ss T cs _ _ _ h
    have h : RT.get (fun _ => 0) [] T = b cs % p := Nat.eq_of_beq_eq_true h
    simp only [List.map_nil, advAll]
    rw [← h]
    cases T <;> rfl
  | cons a L ih =>
    intro ss T cs hL hN hτ h
    obtain ⟨x, d, s⟩ := a
    cases d with
    | zero =>
      obtain ⟨h1, h2⟩ := hτ
      subst h1
      exact ih _ _ _ hL (by simpa using hN) h2 h
    | succ d =>
      have hG := pkG_zero b τ ((x, d + 1, s) :: L) cs hτ
      obtain ⟨h1, h2⟩ := hτ
      simp only [rdH, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hz, hn⟩ | h
      · rw [hG (Nat.eq_of_beq_eq_true hn), RT.isZ_eq _ hz, RT.get_leaf, Nat.zero_mod]
      · simp only [lvOk, Bool.and_eq_true, beq_iff_eq] at hL
        obtain ⟨⟨h0, _⟩, hL⟩ := hL
        have := rdS_get (rdH p L) s (d + 1) T _ (fun v _ => by
          rw [h0]; exact pkG_lt w N b hb L _ _ hL (by simpa using hN)) h (τ x) h1
        exact ih _ _ _ hL (by simpa using hN) h2 this

theorem prod_mod_lt (p : ℕ) (hp : 0 < p) (g : List ℕ × RT → ℕ) :
    ∀ cs : List (List ℕ × RT), (cs.map fun c => g c % p).prod ≤ p ^ cs.length := by
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul ih (Nat.mod_lt _ hp).le

theorem rfoldL_mod (p : ℕ) (cs : List (List ℕ × RT)) : rfoldL p cs % p =
    (cs.map fun c => RT.get (fun _ => 0) [] c.2 % p).prod % p := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [rfoldL, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [Nat.mod_mod, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_mod, ← Nat.mod_mod (RT.get _ _ _),
      ← Nat.mul_mod, Nat.mod_mod]

theorem sum_mod_congr (p : ℕ) (f g : ℕ → ℕ) : ∀ n, (∀ j < n, f j % p = g j % p) →
    ((List.range n).map f).sum % p = (∑ j ∈ Finset.range n, g j) % p := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.add_mod,
      ih fun j hj => h j (by omega), Nat.add_mod (∑ j ∈ Finset.range n, g j)]
    simp [h n (by omega)]

/-- `elimV` from the descent's sum at `τ`. -/
theorem elimV_botS (p : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac) (τ : ℕ → ℕ)
    (hl : l ∉ new.scope)
    (hE : ∀ x ∈ advSAll (new.scope ++ [l])
      ((Fs.filter fun F => F.scope.contains l).map RFac.scope), x = [])
    (hT : new.at τ = botS p l (D l) (advAll τ new.scope
      ((Fs.filter fun F => F.scope.contains l).map fun F => (F.scope, F.table)))) :
    elimV p D l Fs new τ = true := by
  simp only [elimV, beq_iff_eq]
  rw [hT, botS_eq]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  set ins := Fs.filter fun F => F.scope.contains l
  set σ := Function.update τ l j
  have hc : advAll τ new.scope (ins.map fun F => (F.scope, F.table)) =
      advAll σ new.scope (ins.map fun F => (F.scope, F.table)) :=
    advAll_congr τ σ _ _ fun x hx =>
      (Function.update_of_ne (show x ≠ l from fun e => hl (by rw [← e]; exact hx)) _ _).symm
  have hfin : (advAll σ new.scope (ins.map fun F => (F.scope, F.table))).map (adv1 l j) =
      advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)) := by
    rw [advAll_append]
    simp [advAll, σ]
  rw [hc, hfin, rfold_eq_foldr]
  have hnil : ∀ c ∈ advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table)),
      c.1 = [] := by
    intro c hc'
    have hm : c.1 ∈ (advAll σ (new.scope ++ [l]) (ins.map fun F => (F.scope, F.table))).map
        Prod.fst := List.mem_map_of_mem hc'
    rw [advAll_fst, List.map_map] at hm
    exact hE _ hm
  rw [rfoldL_eq p σ _ hnil, advAll_get, List.map_map]
  rfl

theorem elimP_ok (p w : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (L : List (ℕ × ℕ × ℕ)) (h : elimP p w D l Fs new L = true) (τ : ℕ → ℕ) (hτ : inLv τ L) :
    elimV p D l Fs new τ = true := by
  simp only [elimP, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hE⟩, hS⟩, hL⟩, hp⟩, hw⟩, hR⟩ := h
  have hp : 0 < p := Nat.le_of_ble_eq_true hp
  have hw := Nat.le_of_ble_eq_true hw
  refine elimV_botS p D l Fs new τ (by simpa using hl) hE ?_
  set ins := Fs.filter fun F => F.scope.contains l
  set cs := ins.map fun F => (F.scope, F.table) with hcs
  have hfst : cs.map Prod.fst = ins.map RFac.scope := by rw [hcs, List.map_map]; rfl
  rw [← hfst] at hL
  let b : ℕ → List (List ℕ × RT) → ℕ := fun j cs => (cs.map (pkH p l j [])).prod
  have e : pkJ p l L (D l) cs =
      pkG (fun cs => ∑ j ∈ Finset.range (D l), b j cs) L cs := by
    rw [pkJ_eq p l L (by rw [hS]; simpa using hl), ← pkG_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [prod_pkH p w l j L cs hL]
  rw [e] at hR
  have hb : ∀ cs' : List (List ℕ × RT), cs'.length = ins.length →
      ∑ j ∈ Finset.range (D l), b j cs' < 2 ^ w := by
    intro cs' hc
    have h1 : ∑ j ∈ Finset.range (D l), b j cs' ≤ ∑ _j ∈ Finset.range (D l), p ^ ins.length :=
      Finset.sum_le_sum fun j _ => by
        rw [← hc]
        exact prod_mod_lt p hp (fun c => RT.get (fun _ => 0) [] (adv1 l j c).2) cs'
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at h1
    have : 0 < 2 ^ w := by positivity
    omega
  have := rdH_get p w ins.length _ hb τ L _ new.table cs hL (by rw [hcs, List.length_map]) hτ hR
  rw [hS] at this
  rw [RFac.at, this, botS_eq]
  refine (sum_mod_congr p _ _ (D l) fun j _ => ?_).symm
  rw [rfoldL_mod, List.map_map]
  rfl

/-- The levels of the labels `xs`: `(x, 0, v)` at a pair `(x, v)` of `fx`, else `(x, D x, s)`
with `s` the width of the levels after it. -/
def mkLv (w : ℕ) (D : ℕ → ℕ) (fx : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs => match fx.lookup x with
    | some v => (x, 0, v) :: mkLv w D fx xs
    | none => (x, D x, lvW w (mkLv w D fx xs)) :: mkLv w D fx xs

theorem inLv_mkLv (w : ℕ) (D : ℕ → ℕ) (fx : List (ℕ × ℕ)) (τ : ℕ → ℕ)
    (hf : ∀ x v, fx.lookup x = some v → τ x = v) :
    ∀ xs : List ℕ, (∀ x ∈ xs, τ x < D x) → inLv τ (mkLv w D fx xs) := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons x xs ih =>
    intro h
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x List.mem_cons_self
    simp only [mkLv]
    cases e : fx.lookup x with
    | some v => exact ⟨hf x v e, h2⟩
    | none =>
      simp only
      cases hD : D x with
      | zero => omega
      | succ d => rw [hD] at h1; exact ⟨h1, h2⟩

theorem mem_combos (D : ℕ → ℕ) (τ : ℕ → ℕ) : ∀ ls : List ℕ, (∀ x ∈ ls, τ x < D x) →
    ls.map τ ∈ combos D ls := by
  intro ls
  induction ls with
  | nil => intro _; simp [combos]
  | cons l ls ih =>
    intro h
    simp only [combos, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, ih fun x hx => h x (List.mem_cons_of_mem _ hx), τ l, h l List.mem_cons_self, rfl⟩

theorem lookup_zip (τ : ℕ → ℕ) (x v : ℕ) : ∀ ls : List ℕ,
    (ls.zip (ls.map τ)).lookup x = some v → τ x = v := by
  intro ls
  induction ls with
  | nil => intro h; simp at h
  | cons l ls ih =>
    intro h
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
    by_cases e : x = l
    · subst e; simpa using h
    · have e' : (x == l) = false := by simpa using e
      rw [e'] at h
      exact ih h

theorem packs_cons {α : Type} {f : α → Bool} {K : List α} {Ks : List (List α)}
    (h : K.all f = true) (t : Ks.all (fun K => K.all f) = true) :
    (K :: Ks).all (fun K => K.all f) = true := by rw [List.all_cons, h, t]; rfl

/-- `elimR` from packed checks covering every value list of the labels `fx`. -/
theorem elimR_packs (p w : ℕ) (D : ℕ → ℕ) (l : ℕ) (Fs : List RFac) (new : RFac)
    (fx : List ℕ) (h0 : elimS l Fs new = true) (hx : fx.all (new.scope.contains ·) = true)
    (Ls : List (List (List (ℕ × ℕ × ℕ))))
    (hc : (combos D fx).map (fun vs => mkLv w D (fx.zip vs) new.scope) = Ls.flatten)
    (h : Ls.all (fun K => K.all (elimP p w D l Fs new)) = true) :
    elimR p D l Fs new = true := by
  rw [elimR_split, h0, Bool.true_and, List.all_eq_true]
  intro τ hτ
  have hd := assigns_lt D new.scope τ hτ
  have hm := mem_combos D τ fx fun x hx' =>
    hd x (by simpa using (List.all_eq_true.1 hx) x hx')
  have hL : mkLv w D (fx.zip (fx.map τ)) new.scope ∈ Ls.flatten := by
    rw [← hc]
    exact List.mem_map.2 ⟨_, hm, rfl⟩
  obtain ⟨K, hK, hLK⟩ := List.mem_flatten.1 hL
  exact elimP_ok p w D l Fs new _ ((List.all_eq_true.1 ((List.all_eq_true.1 h) K hK)) _ hLK) τ
    (inLv_mkLv w D _ τ (fun x v => lookup_zip τ x v fx) _ hd)

end ArchytasZX
