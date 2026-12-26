/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.IdxHub
import ArchytasZX.Closed

/-!
# One box beside single nodes at one dimension

At a dimension `d` the entries of `F`, of a phase-free X spider and of a Z spider with phases in
multiples of `1 / N` are a constant times `0` or a power of `ζ = om N`. The Z spiders whose phase index
is in `sy`, and the weighted ones, stay symbolic. `table τ` lists, for the boundary values `τ`, rows of
the values at the symbolic nodes, the numbers of copy values with each power of `ζ`, and the numbers of
outside values with each power. `num_eval`: the entry at `n` copies is the constant of the outside part
times the sum over the rows of `sym * pv outside * (constant of a copy * pv copy) ^ n`.
-/

namespace ArchytasZX

open Diagram

/-! ## Words -/

/-- All words of length `m` below `d`. -/
def words (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range d).flatMap fun x => (words d m).map (x :: ·)

theorem list_sum_range {d : ℕ} (f : ℕ → ℂ) : ((List.range d).map f).sum = ∑ x : Fin d, f x := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem sum_flat {α β : Type} (g : α → List β) (f : β → ℂ) : ∀ l : List α,
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => rfl
  | a :: l => by simp [sum_flat g f l]

theorem sum_words {d : ℕ} : ∀ {m : ℕ} (f : (ℕ → ℕ) → ℂ),
    (∑ b : Fin m → Fin d, f fun c => if h : c < m then b ⟨c, h⟩ else 0) =
      ((words d m).map fun w => f fun c => w.getD c 0).sum
  | 0, f => by
    rw [Fintype.sum_unique]
    simp [words]
  | m + 1, f => by
    rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
    unfold words
    rw [sum_flat, list_sum_range fun x =>
      (((words d m).map (x :: ·)).map fun w => f fun c => w.getD c 0).sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [List.map_map]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      (sum_words fun g => f fun c => if c = 0 then (x : ℕ) else g (c - 1)) |>.trans ?_
    · congr 1
      funext c
      cases c with
      | zero => simp [Fin.consEquiv]
      | succ c =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.add_lt_add_iff_right]
        split_ifs with hc
        · exact congrArg Fin.val (Fin.cons_succ (α := fun _ => Fin d) x b ⟨c, hc⟩)
        · rfl
    · refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
      rw [Function.comp_apply]
      congr 1
      funext c
      cases c <;> simp

theorem mem_words {d : ℕ} : ∀ {m : ℕ} {w : List ℕ}, w ∈ words d m ↔ w.length = m ∧ ∀ x ∈ w, x < d
  | 0, w => by
    simp only [words, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | m + 1, w => by
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := mem_words.1 hv
      refine ⟨by simp [h1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons x v =>
        exact ⟨x, h2 x (by simp), v, mem_words.2 ⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩,
          rfl⟩

/-! ## Powers of one root -/

/-- `0` or a power of `z`. -/
def mv (z : ℂ) : Option ℕ → ℂ
  | none => 0
  | some k => z ^ k

/-- The product of two. -/
def madd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

theorem mv_add (z : ℂ) (a b : Option ℕ) : mv z (madd a b) = mv z a * mv z b := by
  cases a <;> cases b <;> simp [mv, madd, pow_add]

/-- The polynomial with coefficients `l` at `z`. -/
noncomputable def pv (z : ℂ) (l : List ℕ) : ℂ := (l.zipIdx.map fun q => (q.1 : ℂ) * z ^ q.2).sum

/-- One more of the power `k`. -/
def bump (l : List ℕ) (k : ℕ) : List ℕ := l.modify k (· + 1)

theorem pv_bump_aux (z : ℂ) : ∀ (l : List ℕ) (k s : ℕ), k < l.length →
    (((l.modify k (· + 1)).zipIdx s).map fun q => (q.1 : ℂ) * z ^ q.2).sum =
      ((l.zipIdx s).map fun q => (q.1 : ℂ) * z ^ q.2).sum + z ^ (s + k)
  | [], k, s, h => by simp at h
  | x :: l, 0, s, _ => by simp; ring
  | x :: l, k + 1, s, h => by
    have := pv_bump_aux z l k (s + 1) (by simpa using h)
    simp only [List.modify_succ_cons, List.zipIdx_cons, List.map_cons, List.sum_cons, this]
    rw [show s + 1 + k = s + (k + 1) by omega]
    ring

theorem pv_bump (z : ℂ) {l : List ℕ} {k : ℕ} (h : k < l.length) :
    pv z (bump l k) = pv z l + z ^ k := by
  unfold pv bump
  rw [pv_bump_aux z l k 0 h, Nat.zero_add]

/-- The numbers of each power below `N`. -/
def tally (N : ℕ) : List (Option ℕ) → List ℕ
  | [] => List.replicate N 0
  | none :: l => tally N l
  | some k :: l => bump (tally N l) (k % N)

theorem tally_len (N : ℕ) : ∀ l, (tally N l).length = N
  | [] => by simp [tally]
  | none :: l => tally_len N l
  | some k :: l => by simp [tally, bump, tally_len N l]

theorem pv_zero (z : ℂ) (N : ℕ) : pv z (List.replicate N 0) = 0 := by
  unfold pv
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have := (List.mem_replicate.1 (List.fst_mem_of_mem_zipIdx hq)).2
  simp [this]

theorem pv_tally {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) : ∀ l,
    pv z (tally N l) = (l.map (mv z)).sum
  | [] => by simp [tally, pv_zero]
  | none :: l => by simp [tally, mv, pv_tally hN hz l]
  | some k :: l => by
    rw [tally, pv_bump z (by rw [tally_len]; exact Nat.mod_lt _ hN), pv_tally hN hz l]
    have : z ^ k = z ^ (k % N) := by
      conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hz, one_pow, one_mul]
    simp [mv, this, add_comm]

/-! ## Rows -/

/-- A row: values at the symbolic nodes, numbers of one copy, numbers outside. -/
abbrev HRow := List ℕ × List ℕ × List ℕ

/-- One more outside value with the power `k` in the row of its key. -/
def addRow (N : ℕ) (y t : List ℕ) (k : ℕ) : List HRow → List HRow
  | [] => [(y, t, bump (List.replicate N 0) (k % N))]
  | r :: rs => if r.1 = y ∧ r.2.1 = t then (y, t, bump r.2.2 (k % N)) :: rs else r :: addRow N y t k rs

/-- The rows of a list of keys and powers. -/
def rows (N : ℕ) : List (List ℕ × List ℕ × Option ℕ) → List HRow
  | [] => []
  | (_, _, none) :: l => rows N l
  | (y, t, some k) :: l => addRow N y t k (rows N l)

theorem addRow_len {N : ℕ} {y t : List ℕ} {k : ℕ} : ∀ {rs : List HRow},
    (∀ r ∈ rs, r.2.2.length = N) → ∀ r ∈ addRow N y t k rs, r.2.2.length = N
  | [], _, r, hr => by
    obtain rfl := List.mem_singleton.1 hr
    simp [bump]
  | q :: rs, h, r, hr => by
    unfold addRow at hr
    split_ifs at hr
    · rcases List.mem_cons.1 hr with rfl | hr
      · simp [bump, h q (by simp)]
      · exact h r (by simp [hr])
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact h _ (by simp)
      · exact addRow_len (fun r hr => h r (by simp [hr])) r hr

theorem rows_len {N : ℕ} : ∀ l, ∀ r ∈ rows N l, r.2.2.length = N
  | [], r, hr => by simp [rows] at hr
  | (_, _, none) :: l, r, hr => rows_len l r hr
  | (_, _, some _) :: l, r, hr => addRow_len (rows_len l) r hr

theorem sum_addRow {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) (f : List ℕ → List ℕ → ℂ)
    (y t : List ℕ) (k : ℕ) : ∀ rs : List HRow, (∀ r ∈ rs, r.2.2.length = N) →
      ((addRow N y t k rs).map fun r => f r.1 r.2.1 * pv z r.2.2).sum =
        (rs.map fun r => f r.1 r.2.1 * pv z r.2.2).sum + f y t * z ^ k := by
  have hk : z ^ (k % N) = z ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hz, one_pow, one_mul]
  intro rs
  induction rs with
  | nil =>
    intro _
    simp [addRow, pv_bump z (l := List.replicate N 0) (by simpa using Nat.mod_lt k hN), pv_zero, hk]
  | cons r rs ih =>
    intro h
    unfold addRow
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      simp only [List.map_cons, List.sum_cons]
      rw [pv_bump z (by rw [h r (by simp)]; exact Nat.mod_lt _ hN), hk]
      ring
    · simp only [List.map_cons, List.sum_cons, ih fun r hr => h r (by simp [hr])]
      ring

theorem sum_rows {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) (f : List ℕ → List ℕ → ℂ) :
    ∀ l, ((rows N l).map fun r => f r.1 r.2.1 * pv z r.2.2).sum =
      (l.map fun q => f q.1 q.2.1 * mv z q.2.2).sum
  | [] => by simp [rows]
  | (y, t, none) :: l => by simp [rows, mv, sum_rows hN hz f l]
  | (y, t, some k) :: l => by
    rw [rows, sum_addRow hN hz f y t k _ (rows_len l), sum_rows hN hz f l]
    simp [mv, add_comm]

namespace HDiagram

variable {X : HDiagram} {n : ℕ} {cls : HEnd → ℕ} {root : ℕ → HEnd} {par : HEnd → HEnd}
  {K mo mi : ℕ}

/-! ## One node -/

/-- Whether the entry of a node stays symbolic. -/
def isSym (sy : List ℕ) (x : HNode) : Bool := x.kind = .ZW || (x.kind = .Z && sy.contains x.ph)

/-- The power of `om N` in the entry of node `t` at the class values `s`. -/
def mono (N d : ℕ) (P : ℕ → ℕ → ℕ) (sy : List ℕ) (cls : HEnd → ℕ) (s : ℕ → ℕ) (x : HNode) (t : ℕ) :
    Option ℕ :=
  if isSym sy x then some 0
  else if x.kind = .Z then some (P x.ph (s (cls (head x t))))
  else if x.kind = .F then some (N / d * (s (cls ⟨t, true, 0⟩) * s (cls ⟨t, false, 0⟩)))
  else if ((List.range x.outs.length).map fun k => s (cls ⟨t, true, k⟩)).sum % d =
      ((List.range x.ins.length).map fun k => s (cls ⟨t, false, k⟩)).sum % d then some 0 else none

/-- The constant of a node: powers of `d` and `1 / √d`. -/
def cst (x : HNode) : ℕ × ℕ :=
  if x.kind = .F then (0, 1) else if x.kind = .X then (1, x.outs.length + x.ins.length) else (0, 0)

/-- The value of a constant. -/
noncomputable def conv (d : ℕ) (c : ℕ × ℕ) : ℂ := (d : ℂ) ^ c.1 * ((Real.sqrt d : ℝ) : ℂ)⁻¹ ^ c.2

/-- The entry of a symbolic node at the value `v`. -/
noncomputable def symV (E : Env) (x : HNode) (v : ℕ) : ℂ :=
  if x.kind = .ZW then E.coef x.ph v else ex (E.phase x.ph v)

/-- The conditions of the numeric part. -/
structure NumOK (X : HDiagram) (E : Env) (N d : ℕ) (P : ℕ → ℕ → ℕ) (sy : List ℕ) : Prop where
  dim : E.dimv 0 = d
  pos : 0 < d
  root : 0 < N
  dvd : d ∣ N
  kinds : ∀ x ∈ X.nodes, x.kind = .Z ∨ x.kind = .ZW ∨ x.kind = .F ∨ x.kind = .X
  phZ : ∀ x ∈ X.nodes, x.kind = .Z → x.ph ∉ sy → ∀ v < d, ex (E.phase x.ph v) = om N ^ P x.ph v
  phX : ∀ x ∈ X.nodes, x.kind = .X → ∀ v < d, ex (E.phase x.ph v) = 1
  out : ∀ x ∈ X.nodes, isSym sy x = true → x.boxed = false

theorem node_mono {E : Env} {N d : ℕ} {P : ℕ → ℕ → ℕ} {sy : List ℕ} (o : X.NumOK E N d P sy)
    {x : HNode} (hx : x ∈ X.nodes) (hf : x.fits) {t : ℕ} {s : ℕ → ℕ} (hs : x.kind = .Z → s (cls (head x t)) < d) :
    nodeV E cls s x t = conv d (cst x) * mv (om N) (mono N d P sy cls s x t) *
      if isSym sy x then symV E x (s (cls (head x t))) else 1 := by
  rcases o.kinds x hx with hk | hk | hk | hk
  · by_cases hy : x.ph ∈ sy
    · have : isSym sy x = true := by simp [isSym, hk, hy]
      simp [nodeV, hk, cst, conv, mono, this, mv, symV]
    · have : isSym sy x = false := by simp [isSym, hk, hy]
      simp [nodeV, hk, cst, conv, mono, this, mv, o.phZ x hx hk hy _ (hs hk)]
  · have : isSym sy x = true := by simp [isSym, hk]
    simp [nodeV, hk, cst, conv, mono, this, mv, symV]
  · have hi : isSym sy x = false := by simp [isSym, hk]
    obtain ⟨h1, h2⟩ := hf.1 (by simp [hk])
    have hom : om d = om N ^ (N / d) := om_sub N d (N / d) o.root (Nat.mul_div_cancel' o.dvd).symm
    simp only [nodeV, hk, h1, h2, cst, conv, mono, hi, mv, val, List.length_singleton, List.range_one,
      List.map_cons, List.map_nil, id_eq, o.dim, fou, hom, ← pow_mul]
    simp
    ring
  · have hi : isSym sy x = false := by simp [isSym, hk]
    simp only [nodeV, hk, cst, conv, mono, hi, val, List.map_id, o.dim]
    rw [tX_flat d o.pos _ (o.phX x hx hk)]
    simp only [List.length_map, List.length_range, reduceCtorEq, ite_false, ite_true, pow_one, rt,
      Bool.false_eq_true, mul_one]
    split_ifs <;> simp [mv, mul_comm]

/-! ## The entry -/

/-- The class values from the outside values `A` and the copy values `B`. -/
def sv (mo : ℕ) (A B : ℕ → ℕ) (c : ℕ) : ℕ := if c < mo then A c else B (c - mo)

theorem av_eq {d : ℕ} (a : Fin mo → Fin d) (g : ℕ → ℕ) :
    av a g = sv mo (fun c => if h : c < mo then a ⟨c, h⟩ else 0) g := by
  funext c
  unfold av sv
  split_ifs with h
  · simp [h]
  · rfl

/-- The product of the powers of the nodes in (`bx`) or outside the box. -/
def monoL (N d : ℕ) (P : ℕ → ℕ → ℕ) (sy : List ℕ) (cls : HEnd → ℕ) (s : ℕ → ℕ) (bx : Bool) :
    List (HNode × ℕ) → Option ℕ
  | [] => some 0
  | q :: l => if q.1.boxed = bx then madd (mono N d P sy cls s q.1 q.2) (monoL N d P sy cls s bx l)
    else monoL N d P sy cls s bx l

/-- The constants of the nodes in (`bx`) or outside the box. -/
def cstL (bx : Bool) : List (HNode × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | q :: l => if q.1.boxed = bx then ((cst q.1).1 + (cstL bx l).1, (cst q.1).2 + (cstL bx l).2)
    else cstL bx l

/-- The symbolic nodes. -/
def syms (sy : List ℕ) (l : List (HNode × ℕ)) : List (HNode × ℕ) := l.filter fun q => isSym sy q.1

/-- The entries of the symbolic nodes `l` at the values `y`. -/
noncomputable def symR (E : Env) (l : List (HNode × ℕ)) (y : List ℕ) : ℂ :=
  ((l.zip y).map fun q => symV E q.1.1 q.2).prod

theorem symR_map (E : Env) (g : HNode × ℕ → ℕ) : ∀ l, symR E l (l.map g) =
    (l.map fun q => symV E q.1 (g q)).prod
  | [] => rfl
  | q :: l => by
    have := symR_map E g l
    unfold symR at this ⊢
    simp [this]

theorem conv_add (d : ℕ) (a b : ℕ × ℕ) : conv d (a.1 + b.1, a.2 + b.2) = conv d a * conv d b := by
  simp only [conv, pow_add]
  ring

theorem prod_nodes {E : Env} {N d : ℕ} {P : ℕ → ℕ → ℕ} {sy : List ℕ} (o : X.NumOK E N d P sy)
    {s : ℕ → ℕ} (bx : Bool) : ∀ l : List (HNode × ℕ), (∀ q ∈ l, q.1 ∈ X.nodes ∧ q.1.fits ∧
      (q.1.kind = .Z → s (cls (head q.1 q.2)) < d)) →
    (l.map fun q => if q.1.boxed = bx then nodeV E cls s q.1 q.2 else 1).prod =
      conv d (cstL bx l) * mv (om N) (monoL N d P sy cls s bx l) *
        (l.map fun q => if q.1.boxed = bx ∧ isSym sy q.1 = true then
          symV E q.1 (s (cls (head q.1 q.2))) else 1).prod
  | [], _ => by simp [cstL, monoL, conv, mv]
  | q :: l, h => by
    have ih := prod_nodes o (s := s) bx l fun r hr => h r (by simp [hr])
    obtain ⟨h1, h2, h3⟩ := h q (by simp)
    simp only [List.map_cons, List.prod_cons, ih, cstL, monoL]
    by_cases hb : q.1.boxed = bx
    · simp only [hb, ite_true, true_and, conv_add, mv_add, node_mono o h1 h2 h3]
      ring
    · simp [hb]

/-! ### The template read once -/

/-- A node by the classes of its legs: `0` symbolic, `1` Z, `2` F, `3` X. -/
structure CNode where
  tag : ℕ
  ph : ℕ
  hd : ℕ
  os : List ℕ
  is : List ℕ
  deriving DecidableEq

/-- The node `t` by its classes. -/
def comp (sy : List ℕ) (cls : HEnd → ℕ) (q : HNode × ℕ) : CNode :=
  ⟨if isSym sy q.1 then 0 else if q.1.kind = .Z then 1 else if q.1.kind = .F then 2 else 3, q.1.ph,
    cls (head q.1 q.2), (List.range q.1.outs.length).map fun k => cls ⟨q.2, true, k⟩,
    (List.range q.1.ins.length).map fun k => cls ⟨q.2, false, k⟩⟩

/-- The power of `om N` in the entry of a node. -/
def CNode.pow (N d : ℕ) (P : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (q : CNode) : Option ℕ :=
  if q.tag = 0 then some 0
  else if q.tag = 1 then some (P q.ph (s q.hd))
  else if q.tag = 2 then some (N / d * (s (q.os.headD 0) * s (q.is.headD 0)))
  else if (q.os.map s).sum % d = (q.is.map s).sum % d then some 0 else none

/-- The power of a product of nodes. -/
def powL (N d : ℕ) (P : ℕ → ℕ → ℕ) (s : ℕ → ℕ) : List CNode → Option ℕ
  | [] => some 0
  | q :: l => madd (q.pow N d P s) (powL N d P s l)

theorem pow_comp {N d : ℕ} {P : ℕ → ℕ → ℕ} {sy : List ℕ} {s : ℕ → ℕ} {q : HNode × ℕ} (hf : q.1.fits) :
    (comp sy cls q).pow N d P s = mono N d P sy cls s q.1 q.2 := by
  unfold CNode.pow comp mono
  cases h0 : isSym sy q.1
  · by_cases h1 : q.1.kind = .Z
    · simp [h1]
    · by_cases h2 : q.1.kind = .F
      · obtain ⟨g1, g2⟩ := hf.1 (.inl h2)
        simp [h2, g1, g2]
      · simp [h1, h2, List.map_map, Function.comp_def]
  · simp

/-- The nodes in (`bx`) or outside the box. -/
def part (sy : List ℕ) (cls : HEnd → ℕ) (bx : Bool) (l : List (HNode × ℕ)) : List CNode :=
  (l.filter fun q => q.1.boxed = bx).map (comp sy cls)

theorem powL_part {N d : ℕ} {P : ℕ → ℕ → ℕ} {sy : List ℕ} {s : ℕ → ℕ} {bx : Bool} :
    ∀ l : List (HNode × ℕ), (∀ q ∈ l, q.1.fits) →
      powL N d P s (part sy cls bx l) = monoL N d P sy cls s bx l
  | [], _ => rfl
  | q :: l, h => by
    have ih := powL_part (N := N) (d := d) (P := P) (sy := sy) (s := s) (bx := bx) l
      fun r hr => h r (by simp [hr])
    unfold part at ih ⊢
    by_cases hb : q.1.boxed = bx
    · simp [hb, monoL, powL, ih, pow_comp (h q (by simp))]
    · simp [hb, monoL, ih]

/-- The classes of a node. -/
def CNode.all (q : CNode) : List ℕ := q.hd :: q.os.headD 0 :: q.is.headD 0 :: (q.os ++ q.is)

theorem pow_congr {N d : ℕ} {P : ℕ → ℕ → ℕ} {s u : ℕ → ℕ} {q : CNode} (h : ∀ c ∈ q.all, s c = u c) :
    q.pow N d P s = q.pow N d P u := by
  unfold CNode.pow
  rw [h q.hd (by simp [CNode.all]), h (q.os.headD 0) (by simp [CNode.all]),
    h (q.is.headD 0) (by simp [CNode.all]),
    List.map_congr_left (l := q.os) fun c hc => h c (by simp [CNode.all, hc]),
    List.map_congr_left (l := q.is) fun c hc => h c (by simp [CNode.all, hc])]

theorem powL_congr {N d : ℕ} {P : ℕ → ℕ → ℕ} {s u : ℕ → ℕ} : ∀ {l : List CNode},
    (∀ q ∈ l, ∀ c ∈ q.all, s c = u c) → powL N d P s l = powL N d P u l
  | [], _ => rfl
  | q :: l, h => by
    rw [powL, powL, pow_congr (h q (by simp)), powL_congr fun r hr => h r (by simp [hr])]

/-- The outside classes the nodes read. -/
def live (mo : ℕ) (l : List CNode) : List ℕ := ((l.flatMap CNode.all).filter (· < mo)).dedup

/-- The values `v` of the classes `lv`. -/
def atL (lv v : List ℕ) (c : ℕ) : ℕ := v.getD (lv.idxOf c) 0

/-- The numbers of copy values with each power at the values `v` of the classes `lv`. -/
def copyN (N d : ℕ) (P : ℕ → ℕ → ℕ) (mo mi : ℕ) (cb : List CNode) (lv v : List ℕ) : List ℕ :=
  tally N ((words d mi).map fun b => powL N d P (sv mo (atL lv v) fun c => b.getD c 0) cb)

theorem copyN_live {N d : ℕ} {P : ℕ → ℕ → ℕ} {cb : List CNode} (A : ℕ → ℕ) :
    copyN N d P mo mi cb (live mo cb) ((live mo cb).map A) =
      tally N ((words d mi).map fun b => powL N d P (sv mo A fun c => b.getD c 0) cb) := by
  unfold copyN
  refine congrArg _ (List.map_congr_left fun b _ => powL_congr fun q hq c hc => ?_)
  unfold sv
  split_ifs with hm
  · have hl : c ∈ live mo cb := by
      unfold live
      exact List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨q, hq, hc⟩, by simpa using hm⟩)
    have hi := List.idxOf_lt_length_iff.2 hl
    unfold atL
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf hi]
  · rfl

/-- The rows at the boundary values `τ`, from the nodes `cb` in the box, `co` outside it, the classes
`lv` the box reads, `ks` of the symbolic nodes and `bs` of the boundary. -/
def tableC (N d : ℕ) (P : ℕ → ℕ → ℕ) (mo mi : ℕ) (cb co : List CNode) (lv ks bs τ : List ℕ) : List HRow :=
  (rows N (((words d mo).filter fun a => bs.map (sv mo (fun c => a.getD c 0) fun _ => 0) = τ).map
    fun a => (ks.map (sv mo (fun c => a.getD c 0) fun _ => 0), lv.map fun c => a.getD c 0,
      powL N d P (sv mo (fun c => a.getD c 0) fun _ => 0) co))).map
    fun r => (r.1, copyN N d P mo mi cb lv r.2.1, r.2.2)

/-- The classes of the symbolic nodes. -/
def keys (sy : List ℕ) (cls : HEnd → ℕ) (l : List (HNode × ℕ)) : List ℕ :=
  (syms sy l).map fun q => cls (head q.1 q.2)

/-- The rows at the boundary values `τ`. -/
def table (X : HDiagram) (N d : ℕ) (P : ℕ → ℕ → ℕ) (sy : List ℕ) (cls : HEnd → ℕ) (mo mi : ℕ)
    (τ : List ℕ) : List HRow :=
  tableC N d P mo mi (part sy cls true X.nodes.zipIdx) (part sy cls false X.nodes.zipIdx)
    (live mo (part sy cls true X.nodes.zipIdx)) (keys sy cls X.nodes.zipIdx) (X.bnd.map cls) τ

theorem sum_filter_list {α : Type} (p : α → Prop) [DecidablePred p] (g : α → ℂ) : ∀ l : List α,
    (l.map fun a => if p a then g a else 0).sum = ((l.filter fun a => p a).map g).sum
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [h, sum_filter_list p g l]

theorem getD_lt {d m : ℕ} (hd : 0 < d) {w : List ℕ} (hw : w ∈ words d m) (c : ℕ) : w.getD c 0 < d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[c]? with
  | none => simpa using hd
  | some x => exact (mem_words.1 hw).2 x (List.mem_of_getElem? h)

/-- The entry at `n` copies from the rows. -/
theorem Fit.num_eval (h : X.Fit cls root par K mo mi) {E : Env} {N d : ℕ} {P : ℕ → ℕ → ℕ}
    {sy : List ℕ} (o : X.NumOK E N d P sy) {σ : ℕ → ℕ} (hσ : ∀ i < X.bnd.length, σ i < d) :
    (X.toI.expand n).eval E σ = conv d (cstL false X.nodes.zipIdx) *
      ((X.table N d P sy cls mo mi ((List.range X.bnd.length).map σ)).map fun r =>
        symR E (syms sy X.nodes.zipIdx) r.1 *
          (conv d (cstL true X.nodes.zipIdx) * pv (om N) r.2.1) ^ n * pv (om N) r.2.2).sum := by
  obtain rfl := o.dim
  have hz : om N ^ N = 1 := om_pow_self N o.root
  have hnode : ∀ s : ℕ → ℕ, (∀ c, s c < E.dimv 0) → ∀ q ∈ X.nodes.zipIdx, q.1 ∈ X.nodes ∧ q.1.fits ∧
      (q.1.kind = .Z → s (cls (head q.1 q.2)) < E.dimv 0) := fun s hs q hq => by
    have := List.fst_mem_of_mem_zipIdx hq
    exact ⟨this, h.fits _ this, fun _ => hs _⟩
  have hsv : ∀ A B : ℕ → ℕ, (∀ c, A c < E.dimv 0) → (∀ c, B c < E.dimv 0) → ∀ c, sv mo A B c < E.dimv 0 :=
    fun A B hA hB c => by unfold sv; split_ifs; exacts [hA _, hB _]
  rw [h.hub_eval hσ]
  unfold Reads W T lift
  simp only [av_eq]
  have hT : ∀ A : ℕ → ℕ, (∀ c, A c < E.dimv 0) →
      (∑ b : Fin mi → Fin (E.dimv 0), (X.nodes.zipIdx.map fun q => if q.1.boxed then nodeV E cls
        (sv mo A fun c => if h : c < mi then (b ⟨c, h⟩ : ℕ) else 0) q.1 q.2 else 1).prod) =
      conv (E.dimv 0) (cstL true X.nodes.zipIdx) *
        pv (om N) (copyN N (E.dimv 0) P mo mi (part sy cls true X.nodes.zipIdx)
          (live mo (part sy cls true X.nodes.zipIdx))
          ((live mo (part sy cls true X.nodes.zipIdx)).map A)) := fun A hA => by
    rw [sum_words fun B => (X.nodes.zipIdx.map fun q => if q.1.boxed then nodeV E cls
      (sv mo A B) q.1 q.2 else 1).prod]
    have hfit : ∀ q ∈ X.nodes.zipIdx, q.1.fits := fun q hq =>
      h.fits _ (List.fst_mem_of_mem_zipIdx hq)
    rw [copyN_live, pv_tally o.root hz, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    rw [Function.comp_apply, powL_part _ hfit,
      prod_nodes o true _ (hnode _ (hsv _ _ hA (getD_lt o.pos hb)))]
    rw [show ((X.nodes.zipIdx.map fun q => if q.1.boxed = true ∧ isSym sy q.1 = true then symV E q.1
      (sv mo A (fun c => b.getD c 0) (cls (head q.1 q.2))) else 1).prod) = 1 from
        List.prod_eq_one fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          refine ite_eq_right fun g => ?_
          have := o.out _ (List.fst_mem_of_mem_zipIdx hq) g.2
          simp [this] at g]
    simp
  have hW : ∀ A : ℕ → ℕ, (∀ c, A c < E.dimv 0) →
      (X.nodes.zipIdx.map fun q => if q.1.boxed then 1 else nodeV E cls
        (sv mo A fun _ => 0) q.1 q.2).prod = conv (E.dimv 0) (cstL false X.nodes.zipIdx) *
      mv (om N) (monoL N (E.dimv 0) P sy cls (sv mo A fun _ => 0) false X.nodes.zipIdx) *
        symR E (syms sy X.nodes.zipIdx) ((keys sy cls X.nodes.zipIdx).map (sv mo A fun _ => 0)) :=
    fun A hA => by
    have := prod_nodes o (cls := cls) false _ (hnode _ (hsv A (fun _ => 0) hA fun _ => o.pos))
    rw [show (X.nodes.zipIdx.map fun q => if q.1.boxed then 1 else nodeV E cls
        (sv mo A fun _ => 0) q.1 q.2) = X.nodes.zipIdx.map fun q => if q.1.boxed = false then
          nodeV E cls (sv mo A fun _ => 0) q.1 q.2 else 1 from List.map_congr_left fun q _ => by
        cases q.1.boxed <;> simp, this]
    congr 1
    unfold keys syms
    rw [List.map_map, symR_map]
    have hall : ∀ q ∈ X.nodes.zipIdx, isSym sy q.1 = true → q.1.boxed = false := fun q hq =>
      o.out _ (List.fst_mem_of_mem_zipIdx hq)
    generalize X.nodes.zipIdx = l at hall
    induction l with
    | nil => rfl
    | cons q l ih =>
      have ih := ih fun r hr => hall r (by simp [hr])
      cases hq : isSym sy q.1
      · simp [hq, ih]
      · simp [hq, hall q (by simp) hq, ih]
  rw [sum_words fun A => if X.bnd.map (fun p => sv mo A (fun _ => 0) (cls p)) =
      (List.range X.bnd.length).map σ then
    (X.nodes.zipIdx.map fun q => if q.1.boxed then 1 else nodeV E cls
      (sv mo A fun _ => 0) q.1 q.2).prod *
    (∑ b : Fin mi → Fin (E.dimv 0), (X.nodes.zipIdx.map fun q => if q.1.boxed then nodeV E cls
      (sv mo A fun c => if h : c < mi then (b ⟨c, h⟩ : ℕ) else 0) q.1 q.2 else 1).prod) ^ n else 0,
    sum_filter_list]
  unfold table tableC
  rw [List.map_map]
  simp only [Function.comp_def, List.map_map]
  rw [sum_rows o.root hz fun y t => symR E (syms sy X.nodes.zipIdx) y *
    (conv (E.dimv 0) (cstL true X.nodes.zipIdx) * pv (om N) (copyN N (E.dimv 0) P mo mi
      (part sy cls true X.nodes.zipIdx) (live mo (part sy cls true X.nodes.zipIdx)) t)) ^ n,
    List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  have ha := getD_lt o.pos (List.mem_filter.1 ha).1
  rw [hT _ ha, hW _ ha]
  simp only [Function.comp_apply, powL_part _ fun q hq => h.fits _ (List.fst_mem_of_mem_zipIdx hq)]
  ring

/-- The entry at the boundary values `τ` from the rows. -/
noncomputable def entry (X : HDiagram) (E : Env) (N d : ℕ) (sy : List ℕ) (n : ℕ) (t : List HRow) : ℂ :=
  conv d (cstL false X.nodes.zipIdx) * (t.map fun r => symR E (syms sy X.nodes.zipIdx) r.1 *
    (conv d (cstL true X.nodes.zipIdx) * pv (om N) r.2.1) ^ n * pv (om N) r.2.2).sum

theorem bdims_toI : (X.toI.expand n).bdims = X.bnd.map fun _ => 0 := by
  unfold Diagram.bdims
  rw [IDiagram.bnd_eq, Fit.slots_eq, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  unfold Diagram.portDim
  cases hy : (X.toI.expand n).nodes.find? fun m => m.id = (X.leg n p 0).port.node with
  | none => rfl
  | some y =>
    obtain ⟨x, t, hx, c, -, rfl⟩ := IDiagram.mem_nodes.1 (List.mem_of_find?_eq_some hy)
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    cases (X.leg n p 0).port.out <;>
      simp [INode.node, node, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;>
      split_ifs <;> rfl

/-- Two diagrams at `n` copies are equal when the entries of their rows are. -/
theorem hub_equal {Y : HDiagram} {cls1 : HEnd → ℕ} {root1 : ℕ → HEnd} {par1 : HEnd → HEnd}
    {K1 mo1 mi1 : ℕ} (h : X.Fit cls root par K mo mi) (h1 : Y.Fit cls1 root1 par1 K1 mo1 mi1)
    {E : Env} {N N1 d b : ℕ} {P P1 : ℕ → ℕ → ℕ} {sy sy1 : List ℕ} (o : X.NumOK E N d P sy)
    (o1 : Y.NumOK E N1 d P1 sy1) (hb : X.bnd.length = b) (hb1 : Y.bnd.length = b) {a c : ℂ}
    (e : ∀ τ ∈ words d b, a * X.entry E N d sy n (X.table N d P sy cls mo mi τ) =
      c * Y.entry E N1 d sy1 n (Y.table N1 d P1 sy1 cls1 mo1 mi1 τ)) :
    DEqual E a (X.toI.expand n) c (Y.toI.expand n) := by
  refine ⟨by rw [bdims_toI, bdims_toI, List.map_const', List.map_const', hb, hb1], fun σ hσ => ?_⟩
  have hl : (X.toI.expand n).bnd.length = b := by
    rw [IDiagram.bnd_eq, Fit.slots_eq, List.length_map, List.length_map, hb]
  have hs : ∀ i < b, σ i < d := fun i hi => by
    have := hσ i (by rw [hl]; exact hi)
    rw [bdims_toI] at this
    have g : (X.bnd.map fun _ => 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hb, hi]
    rwa [g, o.dim] at this
  rw [h.num_eval o (by rwa [hb]), h1.num_eval o1 (by rwa [hb1]), hb, hb1]
  exact e _ (mem_words.2 ⟨by simp, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hs i (List.mem_range.1 hi)⟩)

end HDiagram

end ArchytasZX
