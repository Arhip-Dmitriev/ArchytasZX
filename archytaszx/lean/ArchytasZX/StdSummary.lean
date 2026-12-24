/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdBoxes
import ArchytasZX.StdBundle
import ArchytasZX.StdCompose
import ArchytasZX.StdExpand
import ArchytasZX.StdOpen
import ArchytasZX.StdPair
import ArchytasZX.StdFam
import ArchytasZX.FamDraperSpec
import ArchytasZX.FamFcaExpand
import ArchytasZX.FamFcaSpec

/-!
# What the final theorems mean

Reading order: the usual matrices (section 1), a diagram's matrix (2), each generator (3), wires,
composition and side by side (4), diagrams as plain sums (5), networks (6), the final statement of
an export as an equation of matrices (7), diagrams with boxes at every copy count (8), and chain
boxes, pair boxes and families at every copy count (9). Every `example` in section 1 is the full
definition.

Conventions. Rows are outputs, columns are inputs, leg `0` first. Phases are in turns: `α` is
`e^{2πiα}`. `F_{jk} = e^{+2πi jk/d}/√d`, `F` on the outputs of an X spider and `F†` on its inputs.
No other factor is on a Z or X spider, and none is on the W node. A pair `(a, b)` of dimensions `s`,
`t` is the index `a t + b`.
-/

namespace ArchytasZX.StdSummary

open Matrix Diagram

variable {E : Env}

/-! ## 1. The usual matrices -/

/-- Z spider: `Σ_k c_k |k…k⟩⟨k…k|`. -/
example (n m d : ℕ) (c : Fin d → ℂ) : Std.Z n m d c =
    ∑ k, c k • vecMulVec (Pi.single (fun _ => k) 1) (Pi.single (fun _ => k) 1) := rfl

/-- Its coefficients for phases `α` in turns. -/
example (d : ℕ) (α : Fin d → ℝ) (k : Fin d) :
    Std.turns α k = Complex.exp (2 * Real.pi * Complex.I * α k) := rfl

/-- Fourier matrix. -/
example (d : ℕ) (j k : Fin d) : Std.F d j k =
    Complex.exp (2 * Real.pi * Complex.I * (j * k) / d) / (Real.sqrt d : ℂ) := rfl

/-- X spider: `F ⊗ … ⊗ F · Z · F† ⊗ … ⊗ F†`. -/
example (n m d : ℕ) (c : Fin d → ℂ) : Std.X n m d c =
    (of fun o i => ∏ l, Std.F d (o l) (i l)) * Std.Z n m d c *
      (of fun o i => ∏ l, Std.F d (o l) (i l))ᴴ := rfl

/-- The X spider's entry: `Σ_k c_k e^{2πi k (Σ o - Σ i) / d} / √d^{n+m}`. -/
theorem X_entry (n m d : ℕ) (c : Fin d → ℂ) (o : Fin n → Fin d) (i : Fin m → Fin d) :
    Std.X n m d c o i = (∑ k, c k * Complex.exp (2 * Real.pi * Complex.I *
      ((k : ℕ) * ((∑ l, ((o l : ℕ) : ℂ)) - ∑ l, ((i l : ℕ) : ℂ)) / d))) /
        (Real.sqrt d : ℂ) ^ (n + m) := by
  have hF : ∀ (p : ℕ) (x : Fin p → Fin d) (k : Fin d), ∏ l, Std.F d (x l) k =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (∑ l, ((x l : ℕ) : ℂ)) / d)) /
        (Real.sqrt d : ℂ) ^ p := by
    intro p x k
    simp only [Std.F, Matrix.of_apply]
    rw [Finset.prod_div_distrib, ← Complex.exp_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hG : ∀ (p : ℕ) (x : Fin p → Fin d) (k : Fin d), ∏ l, star (Std.F d (x l) k) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℕ) * (∑ l, ((x l : ℕ) : ℂ)) / d))) /
        (Real.sqrt d : ℂ) ^ p := by
    intro p x k
    rw [← star_prod, hF]
    simp only [Complex.star_def, map_div₀, map_pow, ← Complex.exp_conj, Complex.conj_ofReal,
      map_mul, map_sum, map_natCast, Complex.conj_I, map_ofNat]
    congr 2
    ring
  unfold Std.X Std.Z Std.ketAll
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec_single_one,
    Matrix.single_one_vecMul]
  simp only [Matrix.col_apply, Matrix.row_apply, Matrix.conjTranspose_apply, Std.tensorPow,
    Matrix.of_apply, star_prod]
  rw [hF, hG, div_mul_div_comm, ← Complex.exp_add, ← pow_add, ← mul_div_assoc]
  congr 3
  ring

/-- Triangle: `1 + Σ_{i ≥ 1} |0⟩⟨i|`. -/
example (d : ℕ) : Std.T d = 1 + of fun o i => if o.val = 0 ∧ i.val ≠ 0 then 1 else 0 := rfl

/-- The inverse triangle is the inverse matrix. -/
theorem triangle_inverse (d : ℕ) : Std.Ti d * Std.T d = 1 := by
  have h : Std.row0 d * Std.row0 d = 0 := by
    ext o i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold Std.row0
    by_cases hk : k.val = 0 <;> simp [hk]
  unfold Std.Ti Std.T
  rw [sub_mul, mul_add, mul_add, h]
  simp

/-- W node: `|0…0⟩⟨0| + Σ_{i ≥ 1} Σ_l |0…i…0⟩⟨i|`, `i` on leg `l`. -/
example (n d : ℕ) : Std.W n d = ∑ i : Fin d, vecMulVec
    (if i.val = 0 then Pi.single (fun _ => i) 1
      else ∑ l : Fin n, Pi.single (Function.update (fun _ => ⟨0, i.pos⟩) l i) 1)
    (Pi.single i 1) := rfl

/-- Binder: `Σ |a t + b⟩⟨a, b|`; the splitter is its transpose. -/
example (s t : ℕ) (k : Fin (s * t)) (a : Fin s) (b : Fin t) :
    Std.B s t k (a, b) = if k.val = a.val * t + b.val then 1 else 0 := rfl

/-- Pair phase. -/
example (M : ℕ) (c : ℤ) (dx dy : ℕ) (x : Fin dx) (y : Fin dy) :
    Std.P M c dx dy x y = Complex.exp (2 * Real.pi * Complex.I * (c * x * y / M)) := rfl

/-- Two exchanged legs. -/
example (s t : ℕ) (o : Fin t × Fin s) (i : Fin s × Fin t) :
    Std.swap s t o i = if o.1 = i.2 ∧ o.2 = i.1 then 1 else 0 := rfl

/-! ## 2. The matrix of a diagram

`mat E D a b` has rows `o` (a value below `a l` for output `l`) and columns `i` (below `b l` for
input `l`). Its entry is `D.eval` with `o`, then `i`, on the boundary slots. -/

theorem mat_entry (D : Diagram) {n m : ℕ} (a : Fin n → ℕ) (b : Fin m → ℕ)
    (o : (l : Fin n) → Fin (a l)) (i : (l : Fin m) → Fin (b l)) :
    ∃ σ : ℕ → ℕ, mat E D a b o i = D.eval E σ ∧
      (∀ l : Fin n, σ l = o l) ∧ ∀ l : Fin m, σ (n + l) = i l :=
  ⟨_, rfl, fun l => slots_out l.2, fun l => slots_in l.2⟩

/-! ## 3. Every generator

`box k dim ph os is` is one node of kind `k` with every leg on the boundary; its dimension is
`E.dimv dim`, its phases `E.phase ph`, its coefficients `E.coef ph`. -/

section generators

variable (dim ph : ℕ) (os is : List ℕ) (x y z : ℕ)

theorem Z_spider : mat E (box .Z dim ph os is) (fun _ : Fin os.length => E.dimv dim)
    (fun _ : Fin is.length => E.dimv dim) =
      Std.Z os.length is.length (E.dimv dim) (Std.turns fun k => E.phase ph k) := mat_Z rfl rfl

theorem Z_weighted : mat E (box .ZW dim ph os is) (fun _ : Fin os.length => E.dimv dim)
    (fun _ : Fin is.length => E.dimv dim) =
      Std.Z os.length is.length (E.dimv dim) fun k => E.coef ph k := mat_ZW rfl rfl

theorem X_spider : mat E (box .X dim ph os is) (fun _ : Fin os.length => E.dimv dim)
    (fun _ : Fin is.length => E.dimv dim) =
      Std.X os.length is.length (E.dimv dim) (Std.turns fun k => E.phase ph k) := mat_X rfl rfl

theorem X_weighted : mat E (box .XW dim ph os is) (fun _ : Fin os.length => E.dimv dim)
    (fun _ : Fin is.length => E.dimv dim) =
      Std.X os.length is.length (E.dimv dim) fun k => E.coef ph k := mat_XW rfl rfl

theorem fourier_box : mat E (box .F dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim)
    (fun _ : Fin 1 => E.dimv dim) = (Std.F (E.dimv dim)).submatrix (· 0) (· 0) := mat_F x y

theorem triangle : mat E (box .T dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim)
    (fun _ : Fin 1 => E.dimv dim) = (Std.T (E.dimv dim)).submatrix (· 0) (· 0) := mat_T x y

theorem triangle_inv : mat E (box .Ti dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim)
    (fun _ : Fin 1 => E.dimv dim) = (Std.Ti (E.dimv dim)).submatrix (· 0) (· 0) := mat_Ti x y

theorem W_node : mat E (box .W dim ph os [x]) (fun _ : Fin os.length => E.dimv dim)
    (fun _ : Fin 1 => E.dimv dim) =
      (Std.W os.length (E.dimv dim)).submatrix id (· 0) := mat_W rfl x

theorem binder : mat E (box .B dim ph [x] [y, z]) (fun _ : Fin 1 => E.dimv dim * E.dimv ph)
    ![E.dimv dim, E.dimv ph] =
      (Std.B (E.dimv dim) (E.dimv ph)).submatrix (· 0) (fun i => (i 0, i 1)) := mat_B x y z

theorem splitter : mat E (box .S dim ph [y, z] [x]) ![E.dimv dim, E.dimv ph]
    (fun _ : Fin 1 => E.dimv dim * E.dimv ph) =
      (Std.B (E.dimv dim) (E.dimv ph))ᵀ.submatrix (fun o => (o 0, o 1)) (· 0) := mat_S x y z

theorem pair_phase (p q : ℕ) (c : ℤ) (dx dy : ℕ) :
    mat E (box (.ZP p q c) dim ph [x] [y]) (fun _ : Fin 1 => dx) (fun _ : Fin 1 => dy) =
      (Std.P (E.dimv dim) c dx dy).submatrix (· 0) (· 0) := mat_ZP p q c x y dx dy

/-- The discard is read as the row `Σ_i c_i ⟨i|` of its coefficient vector. -/
theorem discard : mat E (box .G dim ph [] [x]) ![] (fun _ : Fin 1 => E.dimv dim) =
    of fun _ i => E.coef ph (i 0) := mat_G x

end generators

/-! ## 4. Wires, composition, side by side

`Good` is: node ids differ, and every leg is one wire end or one boundary port, once. `HasShape E D
a b` is: the outputs have dimensions `a` and the inputs `b`. `s` is above every node id of `D₁`. -/

theorem wire (dim ph x y : ℕ) : mat E (box .I dim ph [x] [y]) (fun _ : Fin 1 => E.dimv dim)
    (fun _ : Fin 1 => E.dimv dim) = 1 := mat_I x y

theorem crossing (x y : ℕ) : mat E (cross x y) ![E.dimv y, E.dimv x] ![E.dimv x, E.dimv y] =
    (Std.swap (E.dimv x) (E.dimv y)).submatrix (fun o => (o 0, o 1)) (fun i => (i 0, i 1)) :=
  mat_cross x y

section compose

variable {D₁ D₂ : Diagram} {s : ℕ}

/-- `D₁`, then `D₂`: the matrix product. The result is `Good` and has the expected shape. -/
theorem composition {n k m : ℕ} {a : Fin n → ℕ} {b : Fin k → ℕ} {c : Fin m → ℕ} (h₁ : D₁.Good)
    (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s) (t₁ : D₁.HasShape E b c)
    (t₂ : D₂.HasShape E a b) :
    mat E (seq s D₁ D₂) a c = mat E D₂ a b * mat E D₁ b c ∧
      (seq s D₁ D₂).Good ∧ (seq s D₁ D₂).HasShape E a c :=
  ⟨mat_seq h₁ h₂ hs t₁ t₂, seq_good h₁ h₂ hs (t₁.lens.1.trans t₂.lens.2.symm),
    seq_shape h₁ hs t₁ t₂⟩

/-- `D₁` left of `D₂`: the kronecker product, the legs of `D₁` first. -/
theorem side_by_side {n₁ n₂ m₁ m₂ : ℕ} {a₁ : Fin n₁ → ℕ} {a₂ : Fin n₂ → ℕ} {b₁ : Fin m₁ → ℕ}
    {b₂ : Fin m₂ → ℕ} (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (t₁ : D₁.HasShape E a₁ b₁) (t₂ : D₂.HasShape E a₂ b₂) :
    mat E (par s D₁ D₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
        reindex (joinLegs a₁ a₂) (joinLegs b₁ b₂)
          (kroneckerMap (· * ·) (mat E D₁ a₁ b₁) (mat E D₂ a₂ b₂)) ∧
      (par s D₁ D₂).Good ∧ (par s D₁ D₂).HasShape E (Fin.append a₁ a₂) (Fin.append b₁ b₂) :=
  ⟨mat_par h₁ h₂ hs t₁ t₂, par_good h₁ h₂ hs, par_shape h₁ hs t₁ t₂⟩

/-- `joinLegs` lists the values of the first group, then those of the second. -/
theorem joinLegs_val {n₁ n₂ : ℕ} (a₁ : Fin n₁ → ℕ) (a₂ : Fin n₂ → ℕ)
    (x : ((l : Fin n₁) → Fin (a₁ l)) × ((l : Fin n₂) → Fin (a₂ l))) (l : Fin (n₁ + n₂)) :
    (joinLegs a₁ a₂ x l : ℕ) = Fin.append (fun l => (x.1 l : ℕ)) (fun l => (x.2 l : ℕ)) l := rfl

/-- A single generator is `Good` and has the dimensions of its legs. -/
theorem generator_ok (k : Kind) (dim ph : ℕ) (os is : List ℕ) : (box k dim ph os is).Good ∧
    (box k dim ph os is).HasShape E (fun l => E.dimv (os.get l)) (fun l => E.dimv (is.get l)) :=
  ⟨box_good, box_shape (by simp [List.ofFn_getElem_eq_map]) (by simp [List.ofFn_getElem_eq_map])⟩

end compose

/-! ## 5. Any diagram: the sum over all wire values of the product of the node entries -/

theorem diagram_sum (D : Diagram) (σ : ℕ → ℕ) : D.eval E σ =
    ∑ x : (j : Fin D.wires.length) → Fin (E.dimv (D.wireDim j)),
      ∏ n : Fin D.nodes.length, val E id (D.nodes[n].node (D.value σ (ext0 fun j => x j))) :=
  eval_eq_sum D E σ

/-- A boundary port has its slot's value. -/
theorem value_at_boundary {D : Diagram} (h : D.Good) (σ : ℕ → ℕ) (x : Fin D.wires.length → ℕ)
    (i : Fin D.bnd.length) : D.value σ (ext0 x) D.bnd[i] = σ i :=
  value_bnd_at h.nodup _ _ (List.getElem?_eq_getElem i.2)

/-- Both ends of a wire have the wire's value. -/
theorem value_at_wire {D : Diagram} (h : D.Good) (σ : ℕ → ℕ) (x : Fin D.wires.length → ℕ)
    (j : Fin D.wires.length) :
    D.value σ (ext0 x) D.wires[j].1 = x j ∧ D.value σ (ext0 x) D.wires[j].2 = x j := by
  have e : ext0 x j = x j := by simp [ext0]
  exact ⟨(value_wire_at h.nodup _ _ (List.getElem?_eq_getElem j.2) (.inl rfl)).trans e,
    (value_wire_at h.nodup _ _ (List.getElem?_eq_getElem j.2) (.inr rfl)).trans e⟩

/-! ## 6. Networks: the sum over all summed labels of the product of the node entries -/

theorem network_sum (N : Net) (hnd : N.int.Nodup) (σ : ℕ → ℕ) : eval E N σ =
    ∑ x : (k : Fin N.int.length) → Fin (labDim E N.int[k]),
      ∏ j : Fin N.nodes.length, val E (onLabels N.int σ fun k => x k) N.nodes[j] :=
  eval_net_eq_sum E N hnd σ

/-- A summed label has its summation value, any other label the value of `σ`. -/
theorem label_values (ls : List ℕ) (hnd : ls.Nodup) (σ : ℕ → ℕ) (x : Fin ls.length → ℕ) :
    (∀ k : Fin ls.length, onLabels ls σ x ls[k] = x k) ∧ ∀ l ∉ ls, onLabels ls σ x l = σ l :=
  ⟨onLabels_int ls hnd σ x, onLabels_bnd ls σ x⟩

/-- A node of a network has the entry of the one-generator diagram at its legs' values. -/
theorem network_node (nd : Node) (σ : ℕ → ℕ) {a : Fin nd.outs.length → ℕ}
    {b : Fin nd.ins.length → ℕ} (ha : ∀ l, σ nd.outs[l] < a l) (hb : ∀ l, σ nd.ins[l] < b l) :
    val E σ nd = mat E (box nd.kind nd.dim nd.ph nd.outs nd.ins) a b
      (fun l => ⟨σ nd.outs[l], ha l⟩) (fun l => ⟨σ nd.ins[l], hb l⟩) := by
  rw [mat_box rfl rfl]
  simp only [val, List.map_id]
  rw [show nd.outs.map σ = List.ofFn fun l : Fin nd.outs.length => σ nd.outs[l] by
      simp [List.ofFn_getElem_eq_map],
    show nd.ins.map σ = List.ofFn fun l : Fin nd.ins.length => σ nd.ins[l] by
      simp [List.ofFn_getElem_eq_map]]

/-- A bundled leg is its base-`d` digits, least significant first. -/
theorem bundled_legs (mult : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (vs : List ℕ) (cs : List (List ℕ))
    (h : ∀ q ∈ (vs.drop (vs.length - cs.length)).zip cs, q.1 < d ^ (q.2.map mult).prod) :
    bundled mult d vs cs = vs.take (vs.length - cs.length) ++
      ((vs.drop (vs.length - cs.length)).zip cs).flatMap fun q =>
        (List.range (q.2.map mult).prod).map fun i => q.1 / d ^ i % d :=
  bundled_eq mult d hd vs cs h

/-- `k` copies of a generator `b`: the product over the copies, copy `c` at digit `c` of
each leg. -/
theorem copies (m : ℕ) (b : Kind) (d ph p q : ℕ) (ho : b.outCs p = List.replicate p [])
    (hi : b.inCs q = List.replicate q []) (o : Fin p → Fin (d ^ E.mult m))
    (i : Fin q → Fin (d ^ E.mult m)) :
    tensor E (.Bun m b) d ph (List.ofFn fun l => (o l : ℕ)) (List.ofFn fun l => (i l : ℕ)) =
      ∏ c : Fin (E.mult m), tensor E b d ph
        (List.ofFn fun l => (finFunctionFinEquiv.symm (o l) c : ℕ))
        (List.ofFn fun l => (finFunctionFinEquiv.symm (i l) c : ℕ)) :=
  tensor_Bun E m b d ph p q ho hi o i

open Classical in
/-- Linked diagrams: the sum over every digit of every leg, restricted to agreeing joined digits. -/
theorem linked_sum (L : LDiagram) (hid : (L.base.nodes.map (·.id)).Nodup) (ks : ℕ → ℕ)
    (σ : ℕ → List ℕ → ℕ) : L.evalL E ks σ =
      ∑ x : (k : Fin (L.base.dlabs ks).length) →
          Fin (E.dimv (L.base.portDim (dport (L.base.dlabs ks)[k]))),
        if L.pinsL ks (onLabels (L.base.dlabs ks) (slotsD σ) fun k => x k) then
          L.prodL E ks (onLabels (L.base.dlabs ks) (slotsD σ) fun k => x k) else 0 :=
  evalL_eq_sum L hid E ks σ

/-! ## 7. The final statement of an export

`DEqual` compares the two lists "outputs, then inputs". It does not compare the number of outputs;
here that is the assumption that both diagrams have the shape `a`, `b`. -/

theorem final_statement {D₁ D₂ : Diagram} {s₁ s₂ : ℂ} {n m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}
    (h₁ : D₁.HasShape E a b) (h₂ : D₂.HasShape E a b) (hb : D₁.bdims = D₂.bdims) :
    DEqual E s₁ D₁ s₂ D₂ ↔ s₁ • mat E D₁ a b = s₂ • mat E D₂ a b := DEqual_iff_mat h₁ h₂ hb

/-- The assumption is needed: a wire and a bent wire are `DEqual`. -/
theorem outputs_not_compared (s : ℂ) :
    DEqual E s (box .Z 0 0 [0] [0]) s (box .Z 0 0 [0, 0] []) := by
  refine ⟨rfl, fun σ _ => ?_⟩
  rw [box_eval, box_eval]
  rfl

/-- The same for networks, the boundary labels split into `rows` and `cols`. -/
theorem network_statement {s₁ s₂ : ℂ} {N₁ N₂ : Net} {rows cols : List ℕ}
    (hr : N₁.bnd.Perm (rows ++ cols)) (hp : N₁.bnd.Perm N₂.bnd) (h₁ : N₁.Closed)
    (h₂ : N₂.Closed) :
    Equal E s₁ N₁ s₂ N₂ ↔ s₁ • netMat E N₁ rows cols = s₂ • netMat E N₂ rows cols :=
  Equal_iff_netMat hr hp h₁ h₂

/-- `rt d` in the scalars is the real square root. -/
theorem root_scalar (d : ℕ) : rt d = ((Real.sqrt d : ℝ) : ℂ) ∧ rt d ^ 2 = d := ⟨rfl, rt_sq' d⟩

/-! ## 8. Boxes at every copy count

A box of multiplicity index `m` stands for `E.mult m` copies of its nodes. `Copies ks c` holds one
copy number for each box of the chain `c`, outermost first. A wire inside boxes has one value per
copy, any other wire one value; so has a slot. -/

example (ks : ℕ → ℕ) (c : List ℕ) : Copies ks c = {t : List ℕ // t ∈ cidx ks c} := rfl

theorem copy_numbers (ks : ℕ → ℕ) (c t : List ℕ) :
    t ∈ cidx ks c ↔ List.Forall₂ (fun i m => i < ks m) t c := mem_cidx ks c t

/-- The diagram at `E.mult` copies: the sum over one value per wire and copy of the product over
every node and copy of the node's entry. Slot `i`, copy `t` stands at the place of `(i, t)` in
`D.SL`. -/
theorem every_count {D : Diagram} (hD : D.WFb) (σ : ℕ → ℕ)
    (hσ : (D.expandK E.mult).InRange E σ) : (D.expandK E.mult).eval E σ =
      ∑ x : (w : D.WireCopy E.mult) → Fin (E.dimv (D.wireDim w.1)),
        ∏ n : Fin D.nodes.length, ∏ t : Copies E.mult (D.nodeChain D.nodes[n].id),
          val E id (D.copyNode E.mult D.nodes[n] t.1
            (D.copyVal (fun i t => σ ((D.SL E.mult).idxOf (i, t))) (D.wireVals x))) :=
  expandKs_sum (WF_of_WFb hD) D.keySig E σ hσ

/-- The same in the slot order of `sg`. -/
theorem every_count_ordered {D : Diagram} (hD : D.WFb) (sg : List (List ℕ × List ℕ)) (σ : ℕ → ℕ)
    (hσ : (D.expandKs sg E.mult).InRange E σ) : (D.expandKs sg E.mult).eval E σ =
      ∑ x : (w : D.WireCopy E.mult) → Fin (E.dimv (D.wireDim w.1)),
        ∏ n : Fin D.nodes.length, ∏ t : Copies E.mult (D.nodeChain D.nodes[n].id),
          val E id (D.copyNode E.mult D.nodes[n] t.1
            (D.copyVal (fun i t => σ ((D.SLs sg E.mult).idxOf (i, t))) (D.wireVals x))) :=
  expandKs_sum (WF_of_WFb hD) sg E σ hσ

/-- Copy `t` of a port has the value of its slot's or its wire's copy `t`. -/
theorem copy_value (D : Diagram) (σ x : ℕ → List ℕ → ℕ) (p : Port) (t : List ℕ) :
    D.copyVal σ x p t = D.value (fun i => σ i t) (fun j => x j t) p := rfl

theorem wire_copy_value {D : Diagram} {ks : ℕ → ℕ} {b : D.WireCopy ks → ℕ}
    (x : (w : D.WireCopy ks) → Fin (b w)) (w : D.WireCopy ks) : D.wireVals x w.1 w.2.1 = x w :=
  wireVals_at x w.1 w.1.2 w.2.1 w.2.2

/-- A node whose legs leave no further box: copy `t` reads copy `t` of each leg. -/
theorem copy_node {D : Diagram} (ks : ℕ → ℕ) (n : DNode) (t : List ℕ) (v : Port → List ℕ → ℕ)
    (h : ∀ out i, D.tail ⟨n.id, out, i⟩ = []) : D.copyNode ks n t v = n.node fun p => v p t := by
  simp [copyNode, DNode.node, h, rcidx, cidx, List.map_eq_flatMap]

/-- Every slot and copy once, at the dimension of the slot, sorted by key. -/
theorem slot_order {D : Diagram} (hD : D.WFb) (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) :
    (D.SLs sg ks).Perm (D.SDom ks) ∧
      (D.expandKs sg ks).bdims = (D.SLs sg ks).map (fun x => D.bdims.getD x.1 0) ∧
      (D.SLs sg ks).Pairwise fun x y => lexLe (keyOf (sg.getD x.1 ([], [])) x.1 x.2)
        (keyOf (sg.getD y.1 ([], [])) y.1 y.2) = true := by
  refine ⟨SLs_perm sg ks, (bdims_expandKs (WF_of_WFb hD) sg ks).trans ?_, ?_⟩
  · refine List.map_congr_left fun x hx => ?_
    obtain ⟨hi, -⟩ := (mem_SDom D ks x).1 ((SLs_perm sg ks).mem_iff.1 hx)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa [bdims] using hi)]
    simp [bdims]
  · exact sorted_SLs D sg ks

/-- One box holding the whole boundary: the outputs copy by copy, then the inputs copy by copy. -/
theorem slot_order_box {D : Diagram} {b : DBox} (hb : D.boxes = [b]) (hp : b.parent = none)
    (hq : b.ports = []) (hin : ∀ p ∈ D.bnd, p.node ∈ b.nodes) (ks : ℕ → ℕ) : D.SL ks =
      ((List.range (ks b.mult)).flatMap fun j => (List.range D.outs.length).map fun i => (i, [j])) ++
        (List.range (ks b.mult)).flatMap fun j =>
          (List.range D.ins.length).map fun i => (D.outs.length + i, [j]) :=
  SL_box hb hp hq hin ks

/-- `expand` has the nodes and wires of `expandK` and the same slots in another order. -/
theorem expand_reordered {D : Diagram} (hD : D.WFb) (ks : ℕ → ℕ) :
    (D.expandK ks).nodes = (D.expand ks).nodes ∧ (D.expandK ks).wires = (D.expand ks).wires ∧
      (D.expandK ks).bnd.Perm (D.expand ks).bnd :=
  ⟨rfl, rfl, by
    rw [show (D.expandK ks).bnd = (D.SL ks).map fun x =>
      (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt from List.take_append_drop _ _]
    exact L_perm (WF_of_WFb hD) ks⟩

open Classical in
/-- `DEqualL` compares the sums of `linked_sum` at every slot value in range. -/
theorem linked_statement {ks : ℕ → ℕ} {s₁ s₂ : ℂ} {L₁ L₂ : LDiagram}
    (h₁ : (L₁.base.nodes.map (·.id)).Nodup) (h₂ : (L₂.base.nodes.map (·.id)).Nodup) :
    LDiagram.DEqualL E ks s₁ L₁ s₂ L₂ ↔ L₁.base.bndData = L₂.base.bndData ∧ ∀ σ : ℕ → List ℕ → ℕ,
      (∀ i (hi : i < L₁.base.bnd.length), ∀ t ∈ cidx ks (L₁.base.legChain L₁.base.bnd[i]),
        σ i t < E.dimv (L₁.base.portDim L₁.base.bnd[i])) →
      (s₁ * ∑ x : (k : Fin (L₁.base.dlabs ks).length) →
          Fin (E.dimv (L₁.base.portDim (dport (L₁.base.dlabs ks)[k]))),
        if L₁.pinsL ks (onLabels (L₁.base.dlabs ks) (slotsD σ) fun k => x k) then
          L₁.prodL E ks (onLabels (L₁.base.dlabs ks) (slotsD σ) fun k => x k) else 0) =
      s₂ * ∑ x : (k : Fin (L₂.base.dlabs ks).length) →
          Fin (E.dimv (L₂.base.portDim (dport (L₂.base.dlabs ks)[k]))),
        if L₂.pinsL ks (onLabels (L₂.base.dlabs ks) (slotsD σ) fun k => x k) then
          L₂.prodL E ks (onLabels (L₂.base.dlabs ks) (slotsD σ) fun k => x k) else 0 := by
  simp only [← evalL_eq_sum _ h₁, ← evalL_eq_sum _ h₂]
  rfl

/-! ## 9. Chain boxes, pair boxes and families at every copy count

`ChainFit`, `OpenFit` and `FamFit` are decidable conditions on the template; the examples at the end
check them on templates in use. -/

section chain

variable {D : Diagram} {c : DChain}

/-- One copy of the box as a matrix: rows the links' outputs `l.1`, columns their inputs `l.2`. -/
example : D.copyMat E c = mat E (D.body c) (D.linkDims E c) (D.linkDims E c) := rfl

/-- The part outside the box at the slot values `σ`: rows the links' first ends, columns their last
ends. -/
example (σ : ℕ → ℕ) : D.frameMat E c σ = of fun s t => (D.frame c).eval E
    (glue D.bnd.length σ (Diagram.slots (fun i => s i) fun i => t i)) := rfl

/-- `copyMat` reads the box with the dimensions of its links. -/
theorem copy_shape (h : D.ChainFit c) : (D.body c).HasShape E (D.linkDims E c) (D.linkDims E c) :=
  body_shape h E

/-- A chain box at `k` copies: `trace (A_σ M ^ k)`. -/
theorem chain_every_count (h : D.ChainFit c) (σ : ℕ → ℕ) (k : ℕ) :
    (D.expandChain c k).eval E σ = trace (D.frameMat E c σ * D.copyMat E c ^ k) :=
  eval_expandChain h E σ k

/-- An outside that splits into an end `a` and a start `b`: `a M ^ k b`. -/
theorem chain_split (h : D.ChainFit c) (σ : ℕ → ℕ) (k : ℕ) (a b : D.LinkVals E c → ℂ)
    (hs : ∀ s t, D.frameMat E c σ s t = a t * b s) :
    (D.expandChain c k).eval E σ = a ⬝ᵥ (D.copyMat E c ^ k) *ᵥ b :=
  eval_expandChain_split h E σ k a b hs

/-- The slots of a chain box are the template's, in the template's order. -/
theorem chain_slots (h : D.ChainFit c) (k : ℕ) : (D.expandChain c k).bnd = D.bnd :=
  h.closed.bnd_expand k

/-- A chain with open links: the same power for the template with a wire in front of each open
link. -/
theorem open_chain_every_count (h : D.OpenFit c) (hφ : ∀ j, E.phase 0 j = 0) (σ : ℕ → ℕ) (k : ℕ)
    (hσ : (D.expandOpen c k).InRange E σ) : (D.expandOpen c k).eval E σ =
      trace ((D.hold c).frameMat E c σ * (D.hold c).copyMat E c ^ k) :=
  eval_expandOpen h E hφ σ k hσ

/-- Its slots are the template's, in the template's order. -/
theorem open_chain_slots (h : D.OpenFit c) (hφ : ∀ j, E.phase 0 j = 0) (k : ℕ) :
    (D.expandOpen c k).bdims = (D.hold c).bdims := by
  rw [bdims_expandOpen h E hφ k]
  exact List.ext_getElem (by simp [bdims, chain_slots h.1]) fun i h1 h2 => by
    simp only [bdims, chain_slots h.1, List.getElem_map]
    refine chain_portDim_frame h.1 k (h.1.legs_frame (.inl ?_))
    rw [frame_bnd]
    exact List.mem_append_left _ (List.getElem_mem _)

/-- `ChainNode`, the template in use whose box also carries a wire of its own per copy: `k + 1` wires
side by side. -/
theorem wires_every_count (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) (k : ℕ)
    (σ : ℕ → ℕ) (hσ : (ChainNode.L.expandOpen ChainNode.cL k).InRange E σ) :
    (ChainNode.L.expandOpen ChainNode.cL k).eval E σ =
      if σ k = σ (k + 1) ∧ ∀ j < k, σ j = σ (k + 2 + j) then 1 else 0 :=
  eval_wires E hE hφ k σ hσ

end chain

/-- A pair box at `K` copies: one template entry per copy times `ω^{lr}/√d` for each two copies
`j < k`, `l` the value at copy `j`'s left slot, `r` at copy `k`'s right slot. The template has
outputs only, one dimension on every leg; output `x` of copy `j` is slot `j m + x`, `m` outputs. -/
theorem pair_every_count {D : Diagram} {p : DPair} {b : DBox} (h : D.PairOK p b = true)
    (hz : D.legsZero) (hE : ∀ x, labDim E x = E.dimv 0) (K : ℕ) (cl cr : List (ℕ × ℕ))
    (sL sR : ℕ) (hcl : D.pinOK p p.left cl sL = true) (hcr : D.pinOK p p.right cr sR = true)
    (σ : ℕ → ℕ) (hσ : (D.expandPair p K).InRange E σ) : (D.expandPair p K).eval E σ =
      (∏ j ∈ Finset.range K, ArchytasZX.eval E (D.tmpl p) fun x => σ (j * D.outs.length + x)) *
        ∏ j ∈ Finset.range K, ∏ k ∈ Finset.Ioo j K,
          fou (E.dimv 0) (σ (k * D.outs.length + sR)) (σ (j * D.outs.length + sL)) :=
  eval_expandPair h hz E hE K cl cr sL sR hcl hcr σ hσ

section family

variable {F : FamDiagram}

/-- The wires of a family at `n` copies: copy `j` of each template wire, the `n + 1` pieces of each
link, the two wires at the node of each pair of copies. -/
example (n : ℕ) : F.wireKeys n =
    F.base.wires.flatMap (fun w => (cps n (F.base.boxed w.1.node)).map (.wire w)) ++
      F.links.flatMap (fun l => (List.range (n + 1)).map (.link l)) ++
      F.pairs.zipIdx.flatMap fun q => (FamDiagram.jk n).flatMap fun r =>
        [.pairIn q.2 q.1 r.1 r.2, .pairOut q.2 q.1 r.1 r.2] := rfl

/-- The legs a wire joins, `.at q j t` leg `t` of copy `j` of the template leg `q`: a link goes from
its first end through copies `0`, `1`, … to its last end; the pair `(j, k)` has copy `j` at its
input and copy `k` at its output. -/
example (n : ℕ) (w : Port × Port) (l : FLink) (p : DPair) (a t j k : ℕ) :
    FWire.ends n (.wire w j) = (.at w.1 j 0, .at w.2 j 0) ∧
    FWire.ends n (.link l t) = (if t = 0 then .at l.e2 0 0 else .at l.l1 (t - 1) 0,
      if t = n then .at l.e1 0 0 else .at l.l2 t 0) ∧
    FWire.ends n (.pairIn a p j k) = (.at p.left j (k - j - 1), .pair a j k false) ∧
    FWire.ends n (.pairOut a p j k) = (.pair a j k true, .at p.right k j) := ⟨rfl, rfl, rfl, rfl⟩

/-- A leg has the value of its wire, else of its slot. -/
example (n : ℕ) (σ : ℕ → ℕ) (v : FWire → ℕ) (l : FLeg) : F.legVal n σ v l =
    match (F.wireKeys n).find? fun k => decide ((FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l) with
    | some k => v k
    | none => σ ((F.slots n).idxOf l) := rfl

/-- The slot order: that of `SL` in section 8, slot `i` of copy `j` at the place of `(i, [j])`. -/
example (n : ℕ) : F.slots n = (F.base.SL fun _ => n).map fun x =>
    .at (F.base.bnd.getD x.1 Port.dflt) (x.2.headD 0) 0 := rfl

/-- The family at `n` copies: the sum over one value per wire of the product over the copies of the
template nodes and over the pairs of copies. -/
theorem family_every_count (h : F.FamFit) (σ : ℕ → ℕ) (n : ℕ) : (F.famExpand n).eval E σ =
    ∑ x : (k : {k // k ∈ F.wireKeys n}) → Fin (E.dimv (F.keyDim n k)),
      (F.base.nodes.map fun y => ((cps n (F.base.boxed y.id)).map fun j =>
        val E id (F.nodeAt n (F.legVal n σ (F.onKeys n E x)) j y)).prod).prod *
      (F.pairs.zipIdx.map fun q => ((FamDiagram.jk n).map fun r =>
        val E id (F.pairAt n (F.legVal n σ (F.onKeys n E x)) q.2 q.1 r.1 r.2)).prod).prod :=
  FamDiagram.eval_famExpand h E σ n

/-- No leg is left out: each is on a wire or a slot. -/
theorem family_legs (h : F.FamFit) (n : ℕ) {l : FLeg} (hl : F.Valid n l) :
    l ∈ F.slots n ∨ ∃ k ∈ F.wireKeys n, (FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l :=
  FamDiagram.cover h hl

end family

example : ChainFamExample.D.ChainFit ChainFamExample.c := by decide

example : (⟨[⟨1, .Z, 0, 0, [0], [0]⟩], [], [⟨1, true, 0⟩], [⟨1, false, 0⟩],
    [⟨0, 0, none, [1], []⟩]⟩ : Diagram).OpenFit
      ⟨⟨0, 0, none, [1], []⟩, [(⟨1, true, 0⟩, ⟨1, false, 0⟩)]⟩ := by decide

example : FamDraper.D0.FamFit ∧ FamDraper.D1.FamFit ∧ FamFca.D0.FamFit ∧ FamFca.D1.FamFit := by decide

end ArchytasZX.StdSummary
