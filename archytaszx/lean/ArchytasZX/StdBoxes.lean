/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdMeaning

/-!
# One generator

`box` is the diagram of one node with every leg on the boundary. The `mat_*` lemmas give its matrix
for each generator as the matrix of StdMatrices.lean. `eval_net_eq_sum` is a network's value as a
plain sum, `digsC_eq` a bundled leg as base-`d` digits.
-/

namespace ArchytasZX

open Finset

namespace Diagram

/-- One node, its outputs and inputs the boundary in order. -/
def box (k : Kind) (dim ph : ℕ) (os is : List ℕ) : Diagram :=
  { nodes := [⟨0, k, dim, ph, os, is⟩]
    wires := []
    outs := (List.range os.length).map (⟨0, true, ·⟩)
    ins := (List.range is.length).map (⟨0, false, ·⟩) }

variable {E : Env} {k : Kind} {dim ph : ℕ} {os is : List ℕ}

theorem box_good : (box k dim ph os is).Good := by
  refine ⟨by simp [box], ?_⟩
  simp [box, DBridge.ends, bnd, legs, DNode.legs]

theorem box_shape {n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (ho : os.map E.dimv = List.ofFn a)
    (hi : is.map E.dimv = List.ofFn b) : (box k dim ph os is).HasShape E a b := by
  constructor
  · rw [← ho]
    refine List.ext_getElem (by simp [box]) fun i h1 h2 => ?_
    have : i < os.length := by simpa using h2
    simp [box, portDim, List.getD_eq_getElem?_getD, this]
  · rw [← hi]
    refine List.ext_getElem (by simp [box]) fun i h1 h2 => ?_
    have : i < is.length := by simpa using h2
    simp [box, portDim, List.getD_eq_getElem?_getD, this]

theorem box_eval (σ : ℕ → ℕ) : (box k dim ph os is).eval E σ =
    val E id ⟨k, (List.range os.length).map σ,
      (List.range is.length).map fun l => σ (os.length + l), dim, ph⟩ := by
  have hg := (box_good (k := k) (dim := dim) (ph := ph) (os := os) (is := is)).nodup
  have he : (box k dim ph os is).eval E σ =
      val E id ((⟨0, k, dim, ph, os, is⟩ : DNode).node
        ((box k dim ph os is).value σ fun _ => 0)) := by
    simp [eval, box, sumOver]
  rw [he]
  congr 1
  unfold DNode.node
  congr 1
  · refine List.map_congr_left fun l hl => ?_
    have := List.mem_range.1 hl
    exact value_bnd_at hg _ _ (by simp [box, bnd, List.getElem?_append_left, this])
  · refine List.map_congr_left fun l hl => ?_
    have := List.mem_range.1 hl
    exact value_bnd_at hg _ _ (by simp [box, bnd, this])

theorem mat_box {n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (ho : os.length = n)
    (hi : is.length = m) (o : (l : Fin n) → Fin (a l)) (i : (l : Fin m) → Fin (b l)) :
    mat E (box k dim ph os is) a b o i =
      val E id ⟨k, List.ofFn fun l => (o l : ℕ), List.ofFn fun l => (i l : ℕ), dim, ph⟩ := by
  subst ho hi
  refine (box_eval _).trans ?_
  congr 2
  · refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have h : l < os.length := by simpa using h1
    simp [slots_out h]
  · refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have h : l < is.length := by simpa using h1
    simp [slots_in h]

end Diagram

/-! ## Entries -/

theorem ketAll_apply {n d : ℕ} (k : Fin d) (o : Fin n → Fin d) :
    Std.ketAll n k o = if ∀ l, (o l : ℕ) = k then 1 else 0 := by
  unfold Std.ketAll
  rw [Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [funext_iff]
  exact forall_congr' fun l => Fin.ext_iff

theorem tZw_std (n m d : ℕ) (c : ℕ → ℂ) (o : Fin n → Fin d) (i : Fin m → Fin d) :
    tZw d c (List.ofFn (fun l => (o l : ℕ)) ++ List.ofFn fun l => (i l : ℕ)) =
      Std.Z n m d (fun k => c k) o i := by
  unfold tZw Std.Z
  rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
    (fun k => if ∀ v ∈ List.ofFn (fun l => (o l : ℕ)) ++ List.ofFn fun l => (i l : ℕ), v = k then
      c k else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, ketAll_apply, ketAll_apply]
  rw [smul_eq_mul]
  by_cases h1 : ∀ l, (o l : ℕ) = k <;> by_cases h2 : ∀ l, (i l : ℕ) = k
  · rw [ite_eq_left, ite_eq_left h1, ite_eq_left h2]; · ring
    intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hv
    exacts [h1 l, h2 l]
  · rw [ite_eq_right (fun h => h2 fun l => h _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨l, rfl⟩))),
      ite_eq_right h2]; ring
  · rw [ite_eq_right (fun h => h1 fun l => h _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨l, rfl⟩))),
      ite_eq_right h1]; ring
  · rw [ite_eq_right (fun h => h1 fun l => h _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨l, rfl⟩))),
      ite_eq_right h1]; ring

theorem fou_std (d : ℕ) (j k : Fin d) : fou d j k = Std.F d j k := by
  unfold fou om Std.F
  rw [Matrix.of_apply, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem tXw_std (n m d : ℕ) (c : ℕ → ℂ) (o : Fin n → Fin d) (i : Fin m → Fin d) :
    tXw d c (List.ofFn fun l => (o l : ℕ)) (List.ofFn fun l => (i l : ℕ)) =
      Std.X n m d (fun k => c k) o i := by
  unfold tXw Std.X Std.Z
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
    (fun k => c k * ((List.ofFn fun l => (o l : ℕ)).map fun o => fou d o k).prod *
      ((List.ofFn fun l => (i l : ℕ)).map fun i => (starRingEnd ℂ) (fou d i k)).prod)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
  unfold Std.ketAll
  rw [Matrix.mulVec_single_one, Matrix.single_one_vecMul]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, fou_std, Matrix.col_apply,
    Matrix.row_apply, Matrix.conjTranspose_apply, Std.tensorPow, Matrix.of_apply, star_prod]
  rfl

theorem tT_std (d : ℕ) (o i : Fin d) : tT o i = Std.T d o i := by
  unfold tT Std.T Std.row0
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  simp only [Fin.ext_iff]
  by_cases h1 : (o : ℕ) = 0 <;> by_cases h2 : (o : ℕ) = i <;> by_cases h3 : (i : ℕ) = 0 <;>
    simp_all

theorem tTi_std (d : ℕ) (o i : Fin d) : tTi o i = Std.Ti d o i := by
  unfold tTi Std.Ti Std.row0
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  simp only [Fin.ext_iff, Nat.one_le_iff_ne_zero]
  by_cases h1 : (o : ℕ) = 0 <;> by_cases h2 : (o : ℕ) = i <;> by_cases h3 : (i : ℕ) = 0 <;>
    simp_all

theorem filter_single (i : ℕ) (hi : i ≠ 0) : ∀ (n : ℕ) (o : Fin n → ℕ),
    (List.ofFn o).filter (· ≠ 0) = [i] ↔ ∃ l, ∀ j, o j = if j = l then i else 0 := by
  intro n
  induction n with
  | zero => intro o; simp
  | succ n ih =>
    intro o
    rw [List.ofFn_succ]
    by_cases h0 : o 0 = 0
    · rw [List.filter_cons_of_neg (by simpa using h0), ih]
      constructor
      · rintro ⟨l, hl⟩
        refine ⟨l.succ, fun j => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [h0, ite_eq_right (Fin.succ_ne_zero l).symm]
        · rw [hl j]; simp
      · rintro ⟨l, hl⟩
        refine Fin.cases (fun hl => ?_) (fun l hl => ⟨l, fun j => ?_⟩) l hl
        · exact absurd ((hl 0).symm.trans h0) (by simpa using hi)
        · rw [hl j.succ]; simp
    · rw [List.filter_cons_of_pos (by simpa using h0), List.cons.injEq, List.filter_eq_nil_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨0, fun j => ?_⟩
        refine Fin.cases (by simpa using h1) (fun j => ?_) j
        rw [ite_eq_right (Fin.succ_ne_zero j)]
        simpa using h2 (o j.succ) (List.mem_ofFn.2 ⟨j, rfl⟩)
      · rintro ⟨l, hl⟩
        have : l = 0 := by
          by_contra hne
          exact h0 (by rw [hl 0, ite_eq_right (Ne.symm hne)])
        subst this
        refine ⟨by simpa using hl 0, fun x hx => ?_⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        simp [hl j.succ, Fin.succ_ne_zero]

theorem tW_std (n d : ℕ) (o : Fin n → Fin d) (i : Fin d) :
    tW d (List.ofFn fun l => (o l : ℕ)) i = Std.W n d o i := by
  unfold Std.W
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one]
    unfold tW Std.wKet
    by_cases h0 : (i : ℕ) = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ketAll_apply]
      simp [List.mem_ofFn, h0]
    · rw [ite_eq_right h0, ite_eq_right h0, Finset.sum_apply]
      have hu : ∀ l, (Pi.single (Function.update (fun _ => (⟨0, i.pos⟩ : Fin d)) l i) (1 : ℂ) :
          (Fin n → Fin d) → ℂ) o =
            if ∀ j, (o j : ℕ) = if j = l then (i : ℕ) else 0 then 1 else 0 := by
        intro l
        rw [Pi.single_apply]
        refine if_congr ?_ rfl rfl
        rw [funext_iff]
        refine forall_congr' fun j => ?_
        rw [Fin.ext_iff]
        by_cases hj : j = l
        · subst hj; simp
        · simp [hj]
      simp only [hu, i.2, true_and, filter_single i h0]
      by_cases hex : ∃ l, ∀ j, (o j : ℕ) = if j = l then (i : ℕ) else 0
      · rw [ite_eq_left hex]
        obtain ⟨l, hl⟩ := hex
        rw [Finset.sum_eq_single l, ite_eq_left hl]
        · intro l' _ hne
          refine ite_eq_right fun h => h0 ?_
          have := (hl l).symm.trans (h l)
          rwa [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at this
        · simp
      · rw [ite_eq_right hex]
        exact (Finset.sum_eq_zero fun l _ => ite_eq_right fun h => hex ⟨l, h⟩).symm
  · intro j _ hj
    rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hj), mul_zero]
  · simp

theorem tB_std (s t : ℕ) (k : Fin (s * t)) (a : Fin s) (b : Fin t) :
    tB s t k a b = Std.B s t k (a, b) := by
  unfold tB Std.B
  simp [a.2, b.2]

theorem tI_std (d : ℕ) (a b : Fin d) : tI d a b = (1 : Matrix (Fin d) (Fin d) ℂ) a b := by
  unfold tI
  rw [Matrix.one_apply]
  simp [Fin.ext_iff]

theorem tP_std (M : ℕ) (c : ℤ) (dx dy : ℕ) (x : Fin dx) (y : Fin dy) :
    tP M c [(x : ℕ), (y : ℕ)] = Std.P M c dx dy x y := by
  unfold tP ex Std.P
  rw [Matrix.of_apply]
  push_cast
  rfl

/-! ## Boxes -/

namespace Diagram

variable {E : Env} {dim ph : ℕ} {os is : List ℕ} {n m : ℕ}

theorem val_Z (os is : List ℕ) : val E id ⟨.Z, os, is, dim, ph⟩ =
    tZw (E.dimv dim) (fun k => ex (E.phase ph k)) (os ++ is) := by simp only [val, List.map_id]; rfl

theorem val_ZW (os is : List ℕ) : val E id ⟨.ZW, os, is, dim, ph⟩ =
    tZw (E.dimv dim) (E.coef ph) (os ++ is) := by simp only [val, List.map_id]

theorem val_X (os is : List ℕ) : val E id ⟨.X, os, is, dim, ph⟩ =
    tXw (E.dimv dim) (fun k => ex (E.phase ph k)) os is := by simp only [val, List.map_id]; rfl

theorem val_XW (os is : List ℕ) : val E id ⟨.XW, os, is, dim, ph⟩ =
    tXw (E.dimv dim) (E.coef ph) os is := by simp only [val, List.map_id]

theorem val_W (os : List ℕ) (i : ℕ) : val E id ⟨.W, os, [i], dim, ph⟩ = tW (E.dimv dim) os i := by
  simp only [val, List.map_id, List.map_cons, List.map_nil, id]

theorem mat_Z (ho : os.length = n) (hi : is.length = m) :
    mat E (box .Z dim ph os is) (fun _ : Fin n => E.dimv dim) (fun _ : Fin m => E.dimv dim) =
      Std.Z n m (E.dimv dim) (Std.turns fun k => E.phase ph k) := by
  ext o i
  rw [mat_box ho hi, val_Z]
  exact tZw_std n m _ (fun k => ex (E.phase ph k)) o i

theorem mat_ZW (ho : os.length = n) (hi : is.length = m) :
    mat E (box .ZW dim ph os is) (fun _ : Fin n => E.dimv dim) (fun _ : Fin m => E.dimv dim) =
      Std.Z n m (E.dimv dim) fun k => E.coef ph k := by
  ext o i
  rw [mat_box ho hi, val_ZW]
  exact tZw_std n m _ _ o i

theorem mat_X (ho : os.length = n) (hi : is.length = m) :
    mat E (box .X dim ph os is) (fun _ : Fin n => E.dimv dim) (fun _ : Fin m => E.dimv dim) =
      Std.X n m (E.dimv dim) (Std.turns fun k => E.phase ph k) := by
  ext o i
  rw [mat_box ho hi, val_X]
  exact tXw_std n m _ (fun k => ex (E.phase ph k)) o i

theorem mat_XW (ho : os.length = n) (hi : is.length = m) :
    mat E (box .XW dim ph os is) (fun _ : Fin n => E.dimv dim) (fun _ : Fin m => E.dimv dim) =
      Std.X n m (E.dimv dim) fun k => E.coef ph k := by
  ext o i
  rw [mat_box ho hi, val_XW]
  exact tXw_std n m _ _ o i

theorem mat_F (x y : ℕ) :
    mat E (box .F dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim) (fun _ : Fin 1 => E.dimv dim) =
      (Std.F (E.dimv dim)).submatrix (· 0) (· 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact fou_std _ (o 0) (i 0)

theorem mat_T (x y : ℕ) :
    mat E (box .T dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim) (fun _ : Fin 1 => E.dimv dim) =
      (Std.T (E.dimv dim)).submatrix (· 0) (· 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact tT_std _ (o 0) (i 0)

theorem mat_Ti (x y : ℕ) :
    mat E (box .Ti dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim) (fun _ : Fin 1 => E.dimv dim) =
      (Std.Ti (E.dimv dim)).submatrix (· 0) (· 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact tTi_std _ (o 0) (i 0)

theorem mat_I (x y : ℕ) :
    mat E (box .I dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim) (fun _ : Fin 1 => E.dimv dim) =
      1 := by
  ext o i
  rw [mat_box rfl rfl]
  refine (tI_std _ (o 0) (i 0)).trans ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [funext_iff, Fin.forall_fin_one]

theorem mat_W (ho : os.length = n) (x : ℕ) :
    mat E (box .W dim ph os [x]) (fun _ : Fin n => E.dimv dim) (fun _ : Fin 1 => E.dimv dim) =
      (Std.W n (E.dimv dim)).submatrix id (· 0) := by
  ext o i
  rw [mat_box ho rfl, List.ofFn_succ, List.ofFn_zero, val_W]
  exact tW_std n _ o (i 0)

theorem mat_B (x y z : ℕ) :
    mat E (box .B dim ph [x] [y, z]) (fun _ : Fin 1 => E.dimv dim * E.dimv ph)
      ![E.dimv dim, E.dimv ph] =
      (Std.B (E.dimv dim) (E.dimv ph)).submatrix (· 0) (fun i => (i 0, i 1)) := by
  ext o i
  rw [mat_box rfl rfl]
  exact tB_std _ _ (o 0) (i 0) (i 1)

theorem mat_S (x y z : ℕ) :
    mat E (box .S dim ph [y, z] [x]) ![E.dimv dim, E.dimv ph]
      (fun _ : Fin 1 => E.dimv dim * E.dimv ph) =
      (Std.B (E.dimv dim) (E.dimv ph)).transpose.submatrix (fun o => (o 0, o 1)) (· 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact tB_std _ _ (i 0) (o 0) (o 1)

theorem mat_ZP (p q : ℕ) (c : ℤ) (x y dx dy : ℕ) :
    mat E (box (.ZP p q c) dim ph [x] [y]) (fun _ : Fin 1 => dx) (fun _ : Fin 1 => dy) =
      (Std.P (E.dimv dim) c dx dy).submatrix (· 0) (· 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact tP_std _ _ _ _ (o 0) (i 0)

theorem mat_G (x : ℕ) :
    mat E (box .G dim ph [] [x]) (![] : Fin 0 → ℕ) (fun _ : Fin 1 => E.dimv dim) =
      Matrix.of fun _ i => E.coef ph (i 0) := by
  ext o i
  rw [mat_box rfl rfl]
  exact ite_eq_left (i 0).2

/-- Two bare wires, the outputs exchanged. -/
def cross (x y : ℕ) : Diagram :=
  { nodes := [⟨0, .I, x, 0, [x], [x]⟩, ⟨1, .I, y, 0, [y], [y]⟩]
    wires := []
    outs := [⟨1, true, 0⟩, ⟨0, true, 0⟩]
    ins := [⟨0, false, 0⟩, ⟨1, false, 0⟩] }

theorem mat_cross (x y : ℕ) :
    mat E (cross x y) ![E.dimv y, E.dimv x] ![E.dimv x, E.dimv y] =
      (Std.swap (E.dimv x) (E.dimv y)).submatrix (fun o => (o 0, o 1)) (fun i => (i 0, i 1)) := by
  ext o i
  show tI (E.dimv x) (o 1) (i 0) * (tI (E.dimv y) (o 0) (i 1) * 1) = _
  have key : ∀ (s t : ℕ) (p : Fin t) (q : Fin s) (u : Fin s) (v : Fin t),
      tI s q u * (tI t p v * 1) = Std.swap s t (p, q) (u, v) := by
    intro s t p q u v
    rw [tI_std, tI_std, Matrix.one_apply, Matrix.one_apply]
    unfold Std.swap
    by_cases h1 : q = u <;> by_cases h2 : p = v <;> simp [h1, h2]
  exact key _ _ (o 0) (o 1) (i 0) (i 1)

end Diagram

/-! ## Networks -/

theorem range_mul_flat (a b : ℕ) : List.range (a * b) =
    (List.range a).flatMap fun i => (List.range b).map (b * i + ·) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp [Nat.mul_comm]

/-- A leg bundled along the chain `c` is its base-`d` digits, least significant first. -/
theorem digsC_eq (mult : ℕ → ℕ) (d : ℕ) (hd : 0 < d) : ∀ (c : List ℕ) (v : ℕ),
    v < d ^ (c.map mult).prod →
      digsC mult d c v = (List.range (c.map mult).prod).map fun i => v / d ^ i % d
  | [], v, hv => by
    simp only [List.map_nil, List.prod_nil, pow_one] at hv
    simp [digsC, Nat.mod_eq_of_lt hv]
  | m :: c, v, _ => by
    simp only [digsC, List.map_cons, List.prod_cons, digs]
    rw [List.flatMap_map, range_mul_flat, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    show digsC mult d c (v / (d ^ (c.map mult).prod) ^ i % d ^ (c.map mult).prod) = _
    rw [digsC_eq mult d hd c _ (Nat.mod_lt _ (pow_pos hd _)), List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    simp only [Function.comp]
    rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
    generalize v / (d ^ (c.map mult).prod) ^ i = w
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hj'
    rw [hr, show j + r + 1 = j + (r + 1) by ring, pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self d (by omega))]

theorem eval_net_eq_sum (E : Env) (N : Net) (hnd : N.int.Nodup) (σ : ℕ → ℕ) :
    eval E N σ = ∑ x : (k : Fin N.int.length) → Fin (labDim E N.int[k]),
      ∏ j : Fin N.nodes.length, val E (onLabels N.int σ fun k => x k) N.nodes[j] := by
  refine (sumOver_labels _ _ _ hnd _).trans (Finset.sum_congr rfl fun x _ => ?_)
  unfold prodVal
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem onLabels_int (ls : List ℕ) (hnd : ls.Nodup) (σ : ℕ → ℕ) (x : Fin ls.length → ℕ)
    (k : Fin ls.length) : onLabels ls σ x ls[k] = x k := by
  unfold onLabels
  have h : ls.idxOf ls[k] = k := hnd.idxOf_getElem k.val k.2
  rw [dite_eq_left (by rw [h]; exact k.2)]
  congr 1
  exact Fin.ext h

theorem onLabels_bnd (ls : List ℕ) (σ : ℕ → ℕ) (x : Fin ls.length → ℕ) (l : ℕ) (h : l ∉ ls) :
    onLabels ls σ x l = σ l :=
  dite_eq_right fun h' => h (List.idxOf_lt_length_iff.1 h')

end ArchytasZX
