/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.OpenOps

/-!
# Families of bounded width on one wire of any dimension

A family diagram over one dimension `d` whose nodes lie on one wire, at most two chains of `n`
copies among them (`Word`, `okW`), has the entries of `M P^n M' Q^n M''` (`word_eval`).
`open_width`: two such families are equal at every `d ≥ lo` and every `n` when their operators pass
`agree` at every `d ≥ B`, `B` above every difference of two labels, and their matrices do at each
`d < B` (`agreeAt`).
-/

namespace ArchytasZX

open Finset FamDiagram Diagram

namespace OW

open BW

section mat

variable {d : ℕ} [NeZero d]

/-! ## The entry of a wire through chains -/

/-- Where the value at a leg is read: an inner wire, the first or the last cut, a slot. -/
inductive Src
  | u (i : ℕ)
  | a (i : ℕ)
  | z (i : ℕ)
  | s (i : ℕ)
  deriving DecidableEq, Repr

/-- The source of the leg `q` in `loc`. -/
def src (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (q : Port) : Src :=
  match W.findIdx? fun w => decide (w.1 = q ∨ w.2 = q) with
  | some i => .u i
  | none => match A.findIdx? fun p => decide (p = q) with
    | some i => .a i
    | none => match Z.findIdx? fun p => decide (p = q) with
      | some i => .z i
      | none => .s (F.base.bnd.findIdx fun p => decide (p = q))

/-- The value of a source. -/
def Src.rd (u a z s : List ℕ) : Src → ℕ
  | .u i => u.getD i 0
  | .a i => a.getD i 0
  | .z i => z.getD i 0
  | .s i => s.getD i 0

theorem loc_src (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (u a z s : List ℕ)
    (q : Port) : loc F W A Z u a z s q = (src F W A Z q).rd u a z s := by
  unfold loc src
  cases W.findIdx? fun w => decide (w.1 = q ∨ w.2 = q) with
  | some i => rfl
  | none =>
    cases A.findIdx? fun p => decide (p = q) with
    | some i => rfl
    | none =>
      cases Z.findIdx? fun p => decide (p = q) with
      | some i => rfl
      | none => rfl

/-- A kind and a phase vector's index. -/
abbrev NK := Kind × ℕ

/-- Nodes on a wire from its last to its first, and the sources at both ends. -/
abbrev Seg := List NK × Src × Src

/-- The nodes of a segment with the sources of their output and input, inner wires from `t`. -/
def lay : List NK → Src → Src → ℕ → List (NK × Src × Src)
  | [], _, _, _ => []
  | [x], o, i, _ => [(x, o, i)]
  | x :: y :: r, o, i, t => (x, o, .u t) :: lay (y :: r) (.u t) i (t + 1)

/-- The nodes of several segments. -/
def layAll : List Seg → ℕ → List (NK × Src × Src)
  | [], _ => []
  | (l, o, i) :: r, t => lay l o i t ++ layAll r (t + (l.length - 1))

/-- The number of inner wires. -/
def inner (g : List Seg) : ℕ := (g.map fun s => s.1.length - 1).sum

/-- The matrix of a run of nodes. -/
noncomputable def path (E : Env) (d : ℕ) [NeZero d] (l : List NK) : Mt d := (l.map (nk E d)).prod

/-- The entry of a node with one output and one input. -/
noncomputable def nv (E : Env) (x : NK) (o i : ℕ) : ℂ := val E id ⟨x.1, [o], [i], 0, x.2⟩

omit [NeZero d] in
theorem nv_eq (E : Env) (x : NK) {o i : ℕ} (ho : o < d) (hi : i < d) :
    nv E x o i = nk E d x (o : ZMod d) (i : ZMod d) := by
  rw [nk, ZMod.val_natCast_of_lt ho, ZMod.val_natCast_of_lt hi, nv]

theorem list_range (f : ℕ → ℂ) : ((List.range d).map f).sum = ∑ v : ZMod d, f v.val := by
  rw [← sum_range_list, ← sum_zmod, Finset.sum_range]

/-- Whether `x` is read before the inner wire `pre.length`, at a value below `d`. -/
def Fits (d : ℕ) (pre a z s : List ℕ) (x : Src) : Prop :=
  (∀ j, x = .u j → j < pre.length) ∧ x.rd pre a z s < d

omit [NeZero d] in
theorem Fits.append {pre a z s : List ℕ} {x : Src} (h : Fits d pre a z s x) (u : List ℕ) :
    x.rd (pre ++ u) a z s = x.rd pre a z s := by
  cases x with
  | u i => simp [Src.rd, List.getElem?_append_left (h.1 i rfl)]
  | a i => rfl
  | z i => rfl
  | s i => rfl

omit [NeZero d] in
theorem Fits.more {pre a z s : List ℕ} {x : Src} (h : Fits d pre a z s x) (v : ℕ) :
    Fits d (pre ++ [v]) a z s x :=
  ⟨fun j hj => by rw [List.length_append]; exact Nat.lt_add_right _ (h.1 j hj),
    by rw [h.append]; exact h.2⟩

theorem layAll_sum (E : Env) (a z s : List ℕ) : ∀ (g : List Seg) (pre : List ℕ),
    (∀ t ∈ g, t.1 ≠ [] ∧ Fits d pre a z s t.2.1 ∧ Fits d pre a z s t.2.2) →
    ((vecs (List.replicate (inner g) d)).map fun u => ((layAll g pre.length).map fun t =>
      nv E t.1 (t.2.1.rd (pre ++ u) a z s) (t.2.2.rd (pre ++ u) a z s)).prod).sum =
    (g.map fun t => path E d t.1 (t.2.1.rd pre a z s : ZMod d) (t.2.2.rd pre a z s : ZMod d)).prod
  | [], pre, _ => by simp [inner, vecs, layAll]
  | (l, o, i) :: r, pre, h => by
    have hr : ∀ t ∈ r, t.1 ≠ [] ∧ Fits d pre a z s t.2.1 ∧ Fits d pre a z s t.2.2 :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨hl, ho, hi⟩ := h _ List.mem_cons_self
    simp only at hl ho hi
    clear h
    induction l generalizing o pre with
    | nil => exact absurd rfl hl
    | cons x l ih =>
      cases l with
      | nil =>
        have e := layAll_sum E a z s r pre hr
        rw [List.map_cons, List.prod_cons, ← e, ← List.sum_map_mul_left]
        have hin : inner (([x], o, i) :: r) = inner r := by simp [inner]
        rw [hin]
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        simp only [layAll, lay, List.length_singleton, Nat.sub_self, Nat.add_zero,
          List.singleton_append, List.map_cons, List.prod_cons]
        rw [ho.append, hi.append, nv_eq E x ho.2 hi.2]
        simp [path]
      | cons y l =>
        have hin : inner ((x :: y :: l, o, i) :: r) = inner ((y :: l, Src.u pre.length, i) :: r) + 1 := by
          simp [inner]; omega
        rw [hin, List.replicate_succ, vecs, sum_flatMap', list_range]
        have step : ∀ v : ZMod d, (((vecs (List.replicate
            (inner ((y :: l, Src.u pre.length, i) :: r)) d)).map (v.val :: ·)).map fun u =>
            ((layAll ((x :: y :: l, o, i) :: r) pre.length).map fun t =>
              nv E t.1 (t.2.1.rd (pre ++ u) a z s) (t.2.2.rd (pre ++ u) a z s)).prod).sum =
            nk E d x (o.rd pre a z s : ZMod d) v * (path E d (y :: l) v (i.rd pre a z s : ZMod d) *
              (r.map fun t => path E d t.1 (t.2.1.rd pre a z s : ZMod d)
                (t.2.2.rd pre a z s : ZMod d)).prod) := by
          intro v
          have hv : Fits d (pre ++ [v.val]) a z s (.u pre.length) :=
            ⟨fun j hj => by cases hj; simp, by simp [Src.rd, ZMod.val_lt]⟩
          have e := ih (Src.u pre.length) (pre ++ [v.val])
            (fun t ht => ⟨(hr t ht).1, (hr t ht).2.1.more _, (hr t ht).2.2.more _⟩)
            (List.cons_ne_nil _ _) hv (hi.more _)
          rw [List.map_cons, List.prod_cons, hi.append] at e
          have hvv : (Src.u pre.length).rd (pre ++ [v.val]) a z s = v.val := by simp [Src.rd]
          have hrest : (r.map fun t => path E d t.1 (t.2.1.rd (pre ++ [v.val]) a z s : ZMod d)
              (t.2.2.rd (pre ++ [v.val]) a z s : ZMod d)) = r.map fun t =>
              path E d t.1 (t.2.1.rd pre a z s : ZMod d) (t.2.2.rd pre a z s : ZMod d) :=
            List.map_congr_left fun t ht => by rw [(hr t ht).2.1.append, (hr t ht).2.2.append]
          rw [hvv, ZMod.natCast_zmod_val, hrest] at e
          rw [← e, ← List.sum_map_mul_left, List.map_map]
          refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
          have hlen : (pre ++ [v.val]).length = pre.length + 1 := by simp
          have hoff : pre.length + ((x :: y :: l).length - 1) =
              pre.length + 1 + ((y :: l).length - 1) := by simp; omega
          simp only [Function.comp_apply, layAll, lay, List.cons_append, List.map_cons,
            List.prod_cons, hoff, hlen]
          have happ : pre ++ v.val :: u = pre ++ [v.val] ++ u := by simp
          rw [happ, hv.append, hvv, List.append_assoc, ho.append, nv_eq E x ho.2 (ZMod.val_lt v),
            ZMod.natCast_zmod_val]
        have hp : path E d (x :: y :: l) = nk E d x * path E d (y :: l) := by simp [path]
        rw [Finset.sum_congr rfl fun v _ => step v, List.map_cons, List.prod_cons, hp,
          Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm

/-- Whether the nodes of `F` inside, or outside, its boxes are the segments `g`. -/
def okPart (F : FamDiagram) (b : Bool) (A Z : List Port) (g : List Seg) : Bool :=
  decide ((nodesOf F b).map (fun x => ((x.kind, x.ph), src F (wiresOf F b) A Z ⟨x.id, true, 0⟩,
    src F (wiresOf F b) A Z ⟨x.id, false, 0⟩)) = layAll g 0) &&
  (nodesOf F b).all (fun x => decide (x.outs.length = 1 ∧ x.ins.length = 1 ∧ x.dim = 0)) &&
  decide ((wiresOf F b).map (fun w => F.base.portDim w.1) = List.replicate (inner g) 0)

theorem part_sum {F : FamDiagram} {b : Bool} {A Z : List Port} {g : List Seg} (E : Env)
    (hE : E.dimv 0 = d) (hph : F.ph = []) (h : okPart F b A Z g = true) (n j : ℕ)
    (a z s : List ℕ) (hg : ∀ t ∈ g, t.1 ≠ [] ∧ Fits d [] a z s t.2.1 ∧ Fits d [] a z s t.2.2) :
    ((vecs (wd F E b)).map fun u => (((nodesOf F b).map (nodeOf F n j
      (loc F (wiresOf F b) A Z u a z s))).map (val E id)).prod).sum =
    (g.map fun t => path E d t.1 (t.2.1.rd [] a z s : ZMod d) (t.2.2.rd [] a z s : ZMod d)).prod := by
  simp only [okPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hw : wd F E b = List.replicate (inner g) d := by
    have : wd F E b = ((wiresOf F b).map fun w => F.base.portDim w.1).map E.dimv := by
      simp [wd, List.map_map, Function.comp_def]
    rw [this, h3, List.map_replicate, hE]
  rw [hw, ← layAll_sum E a z s g [] hg]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [List.length_nil, ← h1, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
  obtain ⟨ho, hi, hdim⟩ := h2 x hx
  simp only [Function.comp_apply, nodeOf, ho, hi, hdim, hph, loc_src, List.nil_append, nv]
  rfl

/-! ## The three shapes of a side -/

/-- The nodes outside the chains, from the output to the input, and those of each chain. -/
structure Word where
  outs : List (List NK)
  boxes : List (List NK)
  deriving DecidableEq, Repr

/-- The segments outside the boxes. -/
def Word.segO (w : Word) : List Seg := w.outs.zipIdx.map fun x =>
  (x.1, if x.2 = 0 then .s 0 else .a (x.2 - 1), if x.2 = w.boxes.length then .s 1 else .z x.2)

/-- The segments of a copy. -/
def Word.segB (w : Word) : List Seg := w.boxes.zipIdx.map fun x => (x.1, .z x.2, .a x.2)

/-- Whether `F` is the wire `w`: at most two chains, no empty segment, every leg of the dimension
`0`, and one output and one input outside the boxes. -/
def okW (F : FamDiagram) (w : Word) : Bool :=
  okPart F false (F.links.map (·.e2)) (F.links.map (·.e1)) w.segO &&
  okPart F true (F.links.map (·.l2)) (F.links.map (·.l1)) w.segB &&
  decide (w.outs.length = w.boxes.length + 1 ∧ w.boxes.length ≤ 2 ∧ [] ∉ w.outs ∧ [] ∉ w.boxes) &&
  decide (F.links.map (fun l => F.base.portDim l.l1) = List.replicate w.boxes.length 0) &&
  decide (F.base.bnd.length = 2 ∧ F.base.portDim (F.base.bnd.getD 0 Port.dflt) = 0 ∧
    F.base.portDim (F.base.bnd.getD 1 Port.dflt) = 0 ∧
    F.base.boxed (F.base.bnd.getD 0 Port.dflt).node = false ∧
    F.base.boxed (F.base.bnd.getD 1 Port.dflt).node = false)

/-- The matrix of the wire with `n` copies in every chain. -/
noncomputable def Word.mat (E : Env) (d : ℕ) [NeZero d] (w : Word) (n : ℕ) : Mt d :=
  match w.outs, w.boxes with
  | [m], [] => path E d m
  | [m, m'], [x] => path E d m * path E d x ^ n * path E d m'
  | [m, m', m''], [x, y] => path E d m * path E d x ^ n * path E d m' * path E d y ^ n * path E d m''
  | _, _ => 0

theorem vecs_one (f : List ℕ → ℂ) : ((vecs [d]).map f).sum = ∑ x : ZMod d, f [x.val] := by
  rw [vecs, sum_flatMap', list_range]
  simp [vecs]

theorem vecs_two (f : List ℕ → ℂ) :
    ((vecs [d, d]).map f).sum = ∑ x : ZMod d, ∑ y : ZMod d, f [x.val, y.val] := by
  rw [vecs, sum_flatMap', list_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [List.map_map, vecs_one]
  rfl

theorem prodL_one (T : ℕ → List ℕ → List ℕ → ℂ) (A : Mt d)
    (hT : ∀ j (x y : ZMod d), T j [x.val] [y.val] = A y x) (n : ℕ) (x y : ZMod d) :
    prodL (vecs [d]) T n [x.val] [y.val] = (A ^ n) y x := by
  induction n generalizing y with
  | zero =>
    rw [prodL, pow_zero, Matrix.one_apply]
    simp [ZMod.val_injective d |>.eq_iff, eq_comm]
  | succ n ih =>
    rw [prodL, vecs_one, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun v _ => by rw [ih, hT, mul_comm]

theorem prodL_two (T : ℕ → List ℕ → List ℕ → ℂ) (A B : Mt d)
    (hT : ∀ j (x x' y y' : ZMod d), T j [x.val, x'.val] [y.val, y'.val] = A y x * B y' x')
    (n : ℕ) (x x' y y' : ZMod d) :
    prodL (vecs [d, d]) T n [x.val, x'.val] [y.val, y'.val] = (A ^ n) y x * (B ^ n) y' x' := by
  induction n generalizing y y' with
  | zero =>
    rw [prodL, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : x = y
    · by_cases h2 : x' = y'
      · simp [h1, h2]
      · have : ¬ x'.val = y'.val := fun h => h2 (ZMod.val_injective d h)
        simp [h1, Ne.symm h2, this]
    · have : ¬ x.val = y.val := fun h => h1 (ZMod.val_injective d h)
      simp [Ne.symm h1, this]
  | succ n ih =>
    rw [prodL, vecs_two, pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by rw [ih, hT]; ring

omit [NeZero d] in
theorem fits_a {v : ℕ} {a z s : List ℕ} (i : ℕ) (h : a.getD i 0 = v) (hv : v < d) :
    Fits d [] a z s (.a i) :=
  ⟨fun _ e => (nomatch e), by change a.getD i 0 < d; rw [h]; exact hv⟩

omit [NeZero d] in
theorem fits_z {v : ℕ} {a z s : List ℕ} (i : ℕ) (h : z.getD i 0 = v) (hv : v < d) :
    Fits d [] a z s (.z i) :=
  ⟨fun _ e => (nomatch e), by change z.getD i 0 < d; rw [h]; exact hv⟩

omit [NeZero d] in
theorem fits_s {v : ℕ} {a z s : List ℕ} (i : ℕ) (h : s.getD i 0 = v) (hv : v < d) :
    Fits d [] a z s (.s i) :=
  ⟨fun _ e => (nomatch e), by change s.getD i 0 < d; rw [h]; exact hv⟩

/-- The entry of a side that is the wire `w`, its two boundary values `x` and `y`. -/
theorem word_eval {F : FamDiagram} {w : Word} (E : Env) (hE : E.dimv 0 = d) (hP : Plain F)
    (hph : F.ph = []) (h : okW F w = true)
    (hS : ∀ n, (F.base.SL fun _ => n) = [(0, []), (1, [])]) (n : ℕ) (σ : ℕ → ℕ) (x y : ZMod d)
    (hx : σ 0 = x.val) (hy : σ 1 = y.val) : (F.famExpand n).eval E σ = w.mat E d n x y := by
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hO, hB⟩, hlen, hle, hno, hnb⟩, hdim⟩, hbl, -, -, hb0, hb1⟩ := h
  have p0 : posn F n 0 0 = 0 := by rw [posn, hS]; rfl
  have p1 : posn F n 1 0 = 1 := by rw [posn, hS]; rfl
  have hs0 : (slotV F n σ false 0).getD 0 0 = x.val := by
    rw [slotV, hbl]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.getD_cons_zero, hb0, p0]
    simpa using hx
  have hs1 : (slotV F n σ false 0).getD 1 0 = y.val := by
    rw [slotV, hbl]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, hb1, p1]
    simpa using hy
  have hcd : cd F E = List.replicate w.boxes.length d := by
    have : cd F E = (F.links.map fun l => F.base.portDim l.l1).map E.dimv := by
      simp [cd, List.map_map, Function.comp_def]
    rw [this, hdim, List.map_replicate, hE]
  have hout : ∀ a z : List ℕ, (∀ t ∈ w.segO, t.1 ≠ [] ∧
      Fits d [] a z (slotV F n σ false 0) t.2.1 ∧ Fits d [] a z (slotV F n σ false 0) t.2.2) →
      outV F E n σ a z = (w.segO.map fun t => path E d t.1
        (t.2.1.rd [] a z (slotV F n σ false 0) : ZMod d)
        (t.2.2.rd [] a z (slotV F n σ false 0) : ZMod d)).prod := fun a z hg =>
    part_sum E hE hph hO n 0 a z _ hg
  have hstep : ∀ (j : ℕ) (c c' : List ℕ), (∀ t ∈ w.segB, t.1 ≠ [] ∧
      Fits d [] c c' (slotV F n σ true j) t.2.1 ∧ Fits d [] c c' (slotV F n σ true j) t.2.2) →
      stepV F E n σ j c c' = (w.segB.map fun t => path E d t.1
        (t.2.1.rd [] c c' (slotV F n σ true j) : ZMod d)
        (t.2.2.rd [] c c' (slotV F n σ true j) : ZMod d)).prod := fun j c c' hg =>
    part_sum E hE hph hB n j c c' _ hg
  rw [entry hP E σ n, hcd]
  obtain ⟨outs, boxes⟩ := w
  simp only at hlen hle hno hnb hout hstep ⊢
  match boxes, outs, hlen, hle with
  | [], [m], _, _ =>
    have hm : m ≠ [] := fun h => hno (by simp [h])
    have e := hout [] [] (by
      intro t ht
      simp only [Word.segO, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.mem_singleton] at ht
      subst ht
      exact ⟨hm, fits_s 0 hs0 (ZMod.val_lt x), fits_s 1 hs1 (ZMod.val_lt y)⟩)
    have hp : ∀ n', prodL (vecs []) (stepV F E n σ) n' [] [] = 1 := by
      intro n'
      induction n' with
      | zero => simp [prodL]
      | succ n' ih =>
        have e1 := hstep n' [] [] (by simp [Word.segB])
        simp only [Word.segB, List.zipIdx_nil, List.map_nil, List.prod_nil] at e1
        simpa [prodL, vecs, e1] using ih
    simp only [List.length_nil, List.replicate_zero, vecs, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hp' := hp n
    simp only [vecs] at hp'
    have so : Word.segO ⟨[m], []⟩ = [(m, .s 0, .s 1)] := rfl
    rw [hp', mul_one, e, so]
    simp only [Src.rd, hs0, hs1, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ZMod.natCast_zmod_val,
      Word.mat]
  | [b], [m, m'], _, _ =>
    have hm : m ≠ [] := fun h => hno (by simp [h])
    have hm' : m' ≠ [] := fun h => hno (by simp [h])
    have hb : b ≠ [] := fun h => hnb (by simp [h])
    have e : ∀ a z : ZMod d, outV F E n σ [a.val] [z.val] = path E d m x z * path E d m' a y := by
      intro a z
      rw [hout [a.val] [z.val] (by
        intro t ht
        simp only [Word.segO, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨hm, fits_s 0 hs0 (ZMod.val_lt x), fits_z 0 rfl (ZMod.val_lt z)⟩
        · exact ⟨hm', fits_a 0 rfl (ZMod.val_lt a), fits_s 1 hs1 (ZMod.val_lt y)⟩)]
      have so : Word.segO ⟨[m, m'], [b]⟩ = [(m, .s 0, .z 0), (m', .a 0, .s 1)] := rfl
      rw [so]
      simp only [Src.rd, hs0, hs1, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ZMod.natCast_zmod_val]
    have e' : ∀ j (a z : ZMod d), stepV F E n σ j [a.val] [z.val] = path E d b z a := by
      intro j a z
      rw [hstep j [a.val] [z.val] (by
        intro t ht
        simp only [Word.segB, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.mem_singleton] at ht
        subst ht
        exact ⟨hb, fits_z 0 rfl (ZMod.val_lt z), fits_a 0 rfl (ZMod.val_lt a)⟩)]
      have sb : Word.segB ⟨[m, m'], [b]⟩ = [(b, .z 0, .a 0)] := rfl
      rw [sb]
      simp only [Src.rd, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ZMod.natCast_zmod_val]
    have hr : List.replicate [b].length d = [d] := rfl
    simp only [hr, vecs_one, prodL_one _ _ e', e]
    rw [Word.mat]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  | [b, b'], [m, m', m''], _, _ =>
    have hm : m ≠ [] := fun h => hno (by simp [h])
    have hm' : m' ≠ [] := fun h => hno (by simp [h])
    have hm'' : m'' ≠ [] := fun h => hno (by simp [h])
    have hb : b ≠ [] := fun h => hnb (by simp [h])
    have hb' : b' ≠ [] := fun h => hnb (by simp [h])
    have e : ∀ a a' z z' : ZMod d, outV F E n σ [a.val, a'.val] [z.val, z'.val] =
        path E d m x z * (path E d m' a z' * path E d m'' a' y) := by
      intro a a' z z'
      rw [hout [a.val, a'.val] [z.val, z'.val] (by
        intro t ht
        simp only [Word.segO, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨hm, fits_s 0 hs0 (ZMod.val_lt x), fits_z 0 rfl (ZMod.val_lt z)⟩
        · exact ⟨hm', fits_a 0 rfl (ZMod.val_lt a), fits_z 1 rfl (ZMod.val_lt z')⟩
        · exact ⟨hm'', fits_a 1 rfl (ZMod.val_lt a'), fits_s 1 hs1 (ZMod.val_lt y)⟩)]
      have so : Word.segO ⟨[m, m', m''], [b, b']⟩ =
        [(m, .s 0, .z 0), (m', .a 0, .z 1), (m'', .a 1, .s 1)] := rfl
      rw [so]
      simp only [Src.rd, hs0, hs1, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ZMod.natCast_zmod_val]
    have e' : ∀ j (a a' z z' : ZMod d), stepV F E n σ j [a.val, a'.val] [z.val, z'.val] =
        path E d b z a * path E d b' z' a' := by
      intro j a a' z z'
      rw [hstep j [a.val, a'.val] [z.val, z'.val] (by
        intro t ht
        simp only [Word.segB, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨hb, fits_z 0 rfl (ZMod.val_lt z), fits_a 0 rfl (ZMod.val_lt a)⟩
        · exact ⟨hb', fits_z 1 rfl (ZMod.val_lt z'), fits_a 1 rfl (ZMod.val_lt a')⟩)]
      have sb : Word.segB ⟨[m, m', m''], [b, b']⟩ = [(b, .z 0, .a 0), (b', .z 1, .a 1)] := rfl
      rw [sb]
      simp only [Src.rd, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ZMod.natCast_zmod_val]
    have hr : List.replicate [b, b'].length d = [d, d] := rfl
    simp only [hr, vecs_two, prodL_two _ _ _ e', e]
    rw [Word.mat]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun z _ => by ring

/-! ## Checked pairs -/

/-- A node as an operator. -/
def Md.nd (m : Md) (B : Bd) (phi : List ℤ) : NK → Op
  | (.F, _) => m.fo
  | (.Z, j) => m.zo j
  | (.X, j) => (m.fo.mul B phi (m.zo j)).mul B phi m.fi
  | _ => { ok := false, t := [] }

/-- A run of nodes as an operator. -/
def Md.word (m : Md) (B : Bd) (phi : List ℤ) (l : List NK) : Op :=
  l.foldr (fun x a => (m.nd B phi x).mul B phi a) m.one

/-- A power. -/
def Md.powr (m : Md) (B : Bd) (phi : List ℤ) (x : Op) : ℕ → Op
  | 0 => m.one
  | k + 1 => x.mul B phi (m.powr B phi x k)

/-- Without the zero terms. -/
def Op.cl (phi : List ℤ) (x : Op) : Op := { x with t := x.t.filter fun p => !isZ phi p.2 }

/-- Times the number `g.1 / g.2`. -/
def Op.sc (phi : List ℤ) (g : El × ℕ) (x : Op) : Op where
  ok := x.ok
  D := g.2 * x.D
  t := x.t.map fun p => (p.1, BW.mul phi g.1 p.2)

/-- The copies `a n + b` of a side at the count `n`, and its scalar `g0 g1^n`. -/
structure Cn where
  a : ℕ := 1
  b : ℕ := 0
  g0 : El × ℕ := (cst 1, 1)
  g1 : El × ℕ := (cst 1, 1)
  deriving DecidableEq, Repr

/-- The wire `w` with its copies and scalar as `c0 P^n c1 Q^n c2`. -/
def side (m : Md) (B : Bd) (phi : List ℤ) (w : Word) (c : Cn) : Sd :=
  match w.outs, w.boxes with
  | [u], [] => ⟨((m.word B phi u).sc phi c.g0).cl phi, (m.one.sc phi c.g1).cl phi, m.one, m.one, m.one⟩
  | [u, v], [x] =>
    let X := (m.word B phi x).cl phi
    ⟨((m.word B phi u).sc phi c.g0).cl phi, ((m.powr B phi X c.a).sc phi c.g1).cl phi,
      ((m.powr B phi X c.b).mul B phi (m.word B phi v)).cl phi, m.one, m.one⟩
  | [u, v, t], [x, y] =>
    let X := (m.word B phi x).cl phi
    let Y := (m.word B phi y).cl phi
    ⟨((m.word B phi u).sc phi c.g0).cl phi, ((m.powr B phi X c.a).sc phi c.g1).cl phi,
      (((m.powr B phi X c.b).mul B phi (m.word B phi v)).mul B phi (m.powr B phi Y c.b)).cl phi,
      (m.powr B phi Y c.a).cl phi, (m.word B phi t).cl phi⟩
  | _, _ => ⟨⟨false, 1, []⟩, ⟨false, 1, []⟩, ⟨false, 1, []⟩, ⟨false, 1, []⟩, ⟨false, 1, []⟩⟩

/-- No product of a side compared labels that may agree mod `d`. -/
def Sd.ok (x : Sd) : Bool := x.c0.ok && x.p.ok && x.c1.ok && x.q.ok && x.c2.ok

/-- The check of two wires by the recurrence `D`, `cs`. -/
def agree (m : Md) (B : Bd) (phi : List ℤ) (wl wr : Word) (cl cr : Cn) (D : ℕ)
    (cs : List El) : Bool :=
  (side m B phi wl cl).ok && (side m B phi wr cr).ok &&
    check B phi (side m B phi wl cl) (side m B phi wr cr) D cs

/-- The scalar of a side at the count `n`. -/
noncomputable def sca (C : Cal) (d : ℕ) (gs : List ℝ) (c : Cn) (n : ℕ) : ℂ :=
  ev (om C.M) (vals d gs) c.g0.1 / c.g0.2 * (ev (om C.M) (vals d gs) c.g1.1 / c.g1.2) ^ n

omit [NeZero d] in
theorem sca_one {C : Cal} {gs : List ℝ} {c : Cn} {n : ℕ} (h0 : c.g0 = (cst 1, 1))
    (h1 : c.g1 = (cst 1, 1)) : sca C d gs c n = 1 := by
  simp [sca, h0, h1, ev_cst]

section final

variable {C : Cal} {gs : List ℝ} {m : Md} {B : Bd}

theorem mul_ok {phi : List ℤ} {a b : Op} (h : (Op.mul B phi a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  simp only [Op.mul, Bool.and_eq_true] at h
  exact h.1

variable (hphi : cvz (om C.M) C.phi = 0) (hB : B.Ok d) (hm : m.Holds C d gs)

theorem cl_ok (phi : List ℤ) (x : Op) : (x.cl phi).ok = x.ok := rfl

theorem sc_ok (phi : List ℤ) (g : El × ℕ) (x : Op) : (x.sc phi g).ok = x.ok := rfl

include hphi in
theorem cl_rep (x : Op) : (x.cl C.phi).rep d (om C.M) (vals d gs) = x.rep d (om C.M) (vals d gs) := by
  rw [Op.rep, Op.rep, Op.cl]
  congr 1
  generalize x.t = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filter_cons, sm_cons]
    split
    · rw [sm_cons, ih]
    · next h =>
      rw [ih, ev_isZ hphi (by simpa using h), zero_smul, zero_add]

include hphi in
theorem sc_rep (g : El × ℕ) (x : Op) : (x.sc C.phi g).rep d (om C.M) (vals d gs) =
    (ev (om C.M) (vals d gs) g.1 / g.2) • x.rep d (om C.M) (vals d gs) := by
  have h : sm d (om C.M) (vals d gs) (x.t.map fun p => (p.1, BW.mul C.phi g.1 p.2)) =
      ev (om C.M) (vals d gs) g.1 • sm d (om C.M) (vals d gs) x.t := by
    generalize x.t = l
    induction l with
    | nil => simp [sm]
    | cons p l ih =>
      rw [List.map_cons, sm_cons, sm_cons, ih, ev_mul hphi (xs_ne ex_ne'), smul_add, smul_smul]
  rw [Op.rep, Op.rep, Op.sc, h, smul_smul, smul_smul, Nat.cast_mul, mul_inv]
  congr 1
  ring

include hphi hB hm in
theorem nd_rep {x : NK} (h : (m.nd B C.phi x).ok = true) :
    (m.nd B C.phi x).rep d (om C.M) (vals d gs) = nk (env C d gs) d x := by
  obtain ⟨-, hf, hi, hz⟩ := hm
  obtain ⟨k, j⟩ := x
  cases k with
  | F => rw [Md.nd, hf, nk_F]
  | Z => rw [Md.nd, hz, nk_Z]
  | X =>
    rw [Md.nd] at h ⊢
    rw [rep_mul hphi ex_ne' hB h, rep_mul hphi ex_ne' hB (mul_ok h).1, hf, hi, hz, nk_X]
  | _ => simp [Md.nd] at h

include hphi hB hm in
theorem word_rep : ∀ {l : List NK}, (m.word B C.phi l).ok = true →
    (m.word B C.phi l).rep d (om C.M) (vals d gs) = path (env C d gs) d l
  | [], _ => hm.1.trans (by simp [path])
  | x :: l, h => by
    rw [Md.word, List.foldr_cons] at h ⊢
    rw [rep_mul hphi ex_ne' hB h, nd_rep hphi hB hm (mul_ok h).1, path, List.map_cons, List.prod_cons]
    exact congrArg _ (word_rep (mul_ok h).2)

include hphi hB hm in
theorem pow_rep {x : Op} : ∀ {k : ℕ}, (m.powr B C.phi x k).ok = true →
    (m.powr B C.phi x k).rep d (om C.M) (vals d gs) = x.rep d (om C.M) (vals d gs) ^ k
  | 0, _ => hm.1.trans (pow_zero _).symm
  | k + 1, h => by
    rw [Md.powr] at h ⊢
    rw [rep_mul hphi ex_ne' hB h, pow_rep (mul_ok h).2, pow_succ']

theorem powr_ok {phi : List ℤ} {x : Op} (h1 : x.ok = false) : ∀ {k : ℕ}, 0 < k →
    (m.powr B phi x k).ok = false
  | 0, h => absurd h (lt_irrefl _)
  | k + 1, _ => by
    cases h : (m.powr B phi x (k + 1)).ok with
    | false => rfl
    | true => rw [Md.powr] at h; rw [(mul_ok h).1] at h1; exact absurd h1 (by decide)

include hphi hB hm in
theorem side_rep {w : Word} {c : Cn} (ha : 0 < c.a) (h : (side m B C.phi w c).ok = true) (n : ℕ) :
    (side m B C.phi w c).rep d (om C.M) (vals d gs) n =
      sca C d gs c n • w.mat (env C d gs) d (c.a * n + c.b) := by
  obtain ⟨outs, boxes⟩ := w
  have xok : ∀ {x : Op}, (m.powr B C.phi x c.a).ok = true → x.ok = true := by
    intro x hx
    cases h : x.ok with
    | true => rfl
    | false => rw [powr_ok h ha] at hx; exact absurd hx (by decide)
  match outs, boxes with
  | [u], [] =>
    simp only [Sd.ok, side, cl_ok, sc_ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩ := h
    simp only [Sd.rep, side, cl_rep hphi, sc_rep hphi, word_rep hphi hB hm h0, hm.1, Word.mat,
      smul_pow, one_pow, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sca]
    congr 1
    exact mul_comm _ _
  | [u, v], [x] =>
    simp only [Sd.ok, side, cl_ok, sc_ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, -⟩ := h
    have hx := word_rep hphi hB hm (xok (x := (m.word B C.phi x).cl C.phi) h1)
    simp only [Sd.rep, side, cl_rep hphi, sc_rep hphi, word_rep hphi hB hm h0, hm.1, Word.mat,
      pow_rep hphi hB hm h1, rep_mul hphi ex_ne' hB h2, pow_rep hphi hB hm (mul_ok h2).1,
      word_rep hphi hB hm (mul_ok h2).2, hx, smul_pow, one_pow, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sca, pow_add, pow_mul, mul_assoc]
    congr 1
    exact mul_comm _ _
  | [u, v, t], [x, y] =>
    simp only [Sd.ok, side, cl_ok, sc_ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hx := word_rep hphi hB hm (xok (x := (m.word B C.phi x).cl C.phi) h1)
    have hy := word_rep hphi hB hm (xok (x := (m.word B C.phi y).cl C.phi) h3)
    have comm : ∀ (Y : Mt d), Y ^ (c.a * n + c.b) = Y ^ c.b * (Y ^ c.a) ^ n := fun Y => by
      rw [add_comm, pow_add, pow_mul]
    simp only [Sd.rep, side, cl_rep hphi, sc_rep hphi, word_rep hphi hB hm h0, Word.mat,
      pow_rep hphi hB hm h1, rep_mul hphi ex_ne' hB h2, rep_mul hphi ex_ne' hB (mul_ok h2).1,
      pow_rep hphi hB hm (mul_ok (mul_ok h2).1).1, pow_rep hphi hB hm (mul_ok h2).2,
      pow_rep hphi hB hm h3, word_rep hphi hB hm h4, word_rep hphi hB hm (mul_ok (mul_ok h2).1).2]
    rw [comm (path (env C d gs) d y)]
    simp only [hx, hy, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sca,
      pow_add, pow_mul, mul_assoc]
    congr 1
    exact mul_comm _ _
  | [], _ => simp [Sd.ok, side] at h
  | [_], _ :: _ => simp [Sd.ok, side] at h
  | [_, _], [] => simp [Sd.ok, side] at h
  | [_, _], _ :: _ :: _ => simp [Sd.ok, side] at h
  | [_, _, _], [] => simp [Sd.ok, side] at h
  | [_, _, _], [_] => simp [Sd.ok, side] at h
  | [_, _, _], _ :: _ :: _ :: _ => simp [Sd.ok, side] at h
  | _ :: _ :: _ :: _ :: _, _ => simp [Sd.ok, side] at h

/-- What a checked pair of families and wires must satisfy. -/
structure Fit (F : FamDiagram) (w : Word) : Prop where
  plain : Plain F
  ph : F.ph = []
  word : okW F w = true
  slots : ∀ n, (F.base.SL fun _ => n) = [(0, []), (1, [])]

include hphi hB hm in
/-- Two families on one wire of dimension `d` that pass `agree` are equal at every count. -/
theorem agree_sound {FL FR : FamDiagram} {wl wr : Word} (hl : Fit FL wl) (hr : Fit FR wr)
    {cl cr : Cn} (al : 0 < cl.a) (ar : 0 < cr.a) {D : ℕ} {cs : List El}
    (h : agree m B C.phi wl wr cl cr D cs = true) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  simp only [agree, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have dims : ∀ {F : FamDiagram} {w : Word}, Fit F w → ∀ k, (F.famExpand k).bdims = [0, 0] := by
    intro F w hF k
    have hw := hF.word
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [bdims_eq hF.plain, hF.slots]
    simp only [List.map_cons, List.map_nil, hw.2.2.1, hw.2.2.2.1]
  refine ⟨(dims hl _).trans (dims hr _).symm, fun σ hσ => ?_⟩
  have hlen : (FL.famExpand (cl.a * n + cl.b)).bnd.length = 2 := by
    have := congrArg List.length (dims hl (cl.a * n + cl.b))
    simpa [Diagram.bdims] using this
  have s0 : σ 0 < d := by
    have := hσ 0 (by rw [hlen]; norm_num)
    rwa [dims hl] at this
  have s1 : σ 1 < d := by
    have := hσ 1 (by rw [hlen]; norm_num)
    rwa [dims hl] at this
  have e := check_sound (d := d) hphi ex_ne' (ps := gs.map ex) hB h3 n
  rw [side_rep hphi hB hm al h1, side_rep hphi hB hm ar h2] at e
  have e2 := congrFun (congrFun e (σ 0 : ZMod d)) (σ 1 : ZMod d)
  have v0 := (ZMod.val_natCast_of_lt s0).symm
  have v1 := (ZMod.val_natCast_of_lt s1).symm
  rw [word_eval (d := d) (env C d gs) rfl hl.plain hl.ph hl.word hl.slots _ σ _ _ v0 v1,
    word_eval (d := d) (env C d gs) rfl hr.plain hr.ph hr.word hr.slots _ σ _ _ v0 v1]
  simpa [Matrix.smul_apply] using e2

end final

end mat

/-! ## The same numbers over a larger root of unity -/

/-- The table over `e^(2πi/(M r))`. -/
def fine (C : Cal) (r : ℕ) (phi : List ℤ) : Cal where
  dims := C.dims
  tab := C.tab.map fun t => t.map fun x => (x.1 * r, x.2)
  M := C.M * r
  phi := phi

theorem fine_at (C : Cal) (r : ℕ) (phi : List ℤ) (i v : ℕ) :
    (fine C r phi).at_ i v = ((C.at_ i v).1 * r, (C.at_ i v).2) := by
  simp only [Cal.at_, fine, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C.tab[i]? with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases t[v]? with
    | none => simp
    | some x => simp

theorem env_fine (C : Cal) {r : ℕ} (hr : 0 < r) (phi : List ℤ) (d : ℕ) (gs : List ℝ) :
    env (fine C r phi) d gs = env C d gs := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h : (fine C r phi).env gs = C.env gs := by
    unfold Cal.env
    congr 1
    funext i v
    rw [fine_at]
    simp only [fine, Nat.cast_mul]
    rw [mul_div_mul_right _ _ hr']
  rw [env, env, h]

/-- A vector over the powers of `z^r` as one over those of `z`. -/
def spread (r : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: l => a :: (List.replicate (r - 1) 0 ++ spread r l)

theorem cvz_spread (z : ℂ) {r : ℕ} (hr : 0 < r) (l : List ℤ) : cvz z (spread r l) = cvz (z ^ r) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [spread, cvz, cvz, cvz_append_replicate, ih, Nat.add_sub_cancel, pow_succ]
    ring

/-- The numbers of a side over the powers of `z`. -/
def Cn.fine (c : Cn) (r : ℕ) : Cn where
  a := c.a
  b := c.b
  g0 := (c.g0.1.map fun t => (t.1, spread r t.2), c.g0.2)
  g1 := (c.g1.1.map fun t => (t.1, spread r t.2), c.g1.2)

theorem sca_fine (C : Cal) {r : ℕ} (hr : 0 < r) (phi : List ℤ) (d : ℕ) [NeZero d] (gs : List ℝ)
    (c : Cn) (n : ℕ) : sca (fine C r phi) d gs (c.fine r) n = sca C d gs c n := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hom : om (C.M * r) ^ r = om C.M := by
    rw [om, om, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [← mul_div_assoc, mul_comm (r : ℂ), mul_div_mul_right _ _ hr']
  have h : ∀ a : El, ev (om (C.M * r)) (vals d gs) (a.map fun t => (t.1, spread r t.2)) =
      ev (om C.M) (vals d gs) a := by
    intro a
    rw [ev, ev, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [Function.comp_apply, cvz_spread _ hr, hom]
  simp only [sca, Cn.fine]
  rw [show (OW.fine C r phi).M = C.M * r from rfl, h, h]

/-- The recurrence `D`, `cs` at one dimension, `(k, l)` with `√d = k √(Π l)`, and the numbers over
the root of unity of the order `M r` with its polynomial `phi` (`phiOK`); `op` for the check by
operators. -/
structure AtD where
  op : Bool := false
  r : ℕ := 1
  phi : List ℤ := []
  f : List ℤ := []
  g : List ℤ := []
  ps : List ℕ := []
  k : ℕ := 1
  l : List ℕ := []
  D : ℕ := 1
  cs : List El := []
  deriving DecidableEq, Repr

/-- The check at the dimension `d` by matrices, over the numbers of `C`. -/
def matAt (C : Cal) (wl wr : Word) (cl cr : Cn) (d : ℕ) (c : AtD) : Bool :=
  (decide (c.k * c.k * c.l.prod = d ∧ d ∣ C.M) && c.l.all (okP C) &&
    (scl c.k (prodE C.phi (c.l.map (rootP C)))).all fun t => decide (t.1 = [])) &&
  agree (small C d c.k c.l) ⟨d, 0⟩ C.phi wl wr cl cr c.D c.cs

theorem matAt_sound {C : Cal} (gs : List ℝ) (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0)
    {FL FR : FamDiagram} {wl wr : Word} (hl : Fit FL wl) (hr : Fit FR wr) {cl cr : Cn}
    (al : 0 < cl.a) (ar : 0 < cr.a) {d : ℕ} [NeZero d] {c : AtD}
    (h : matAt C wl wr cl cr d c = true) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  rw [matAt, Bool.and_eq_true] at h
  exact agree_sound (B := ⟨d, 0⟩) hphi ⟨le_rfl, .inl rfl⟩ (small_holds hM hphi h.1) hl hr al ar h.2 n

/-- The check at the dimension `d`: by operators with their labels mod `d`, or by matrices. -/
def agreeAt (C : Cal) (wl wr : Word) (cl cr : Cn) (d : ℕ) (c : AtD) : Bool :=
  match c.op with
  | true => agree (large C) ⟨d, d⟩ C.phi wl wr cl cr c.D c.cs
  | false => decide (0 < c.r) && phiOK (C.M * c.r) c.phi c.f c.g c.ps &&
    matAt (fine C c.r c.phi) wl wr (cl.fine c.r) (cr.fine c.r) d c

theorem agreeAt_sound {C : Cal} (gs : List ℝ) (hphi : cvz (om C.M) C.phi = 0)
    {FL FR : FamDiagram} {wl wr : Word} (hl : Fit FL wl) (hr : Fit FR wr) {cl cr : Cn}
    (al : 0 < cl.a) (ar : 0 < cr.a) {d : ℕ} [NeZero d] (big : (large C).Holds C d gs) {c : AtD}
    (h : agreeAt C wl wr cl cr d c = true) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  cases ho : c.op with
  | true =>
    have h : agree (large C) ⟨d, d⟩ C.phi wl wr cl cr c.D c.cs = true := by
      rw [agreeAt, ho] at h
      exact h
    exact agree_sound (m := large C) (B := ⟨d, d⟩) hphi ⟨le_rfl, .inr rfl⟩ big hl hr al ar h n
  | false =>
    have h : (decide (0 < c.r) && phiOK (C.M * c.r) c.phi c.f c.g c.ps &&
        matAt (fine C c.r c.phi) wl wr (cl.fine c.r) (cr.fine c.r) d c) = true := by
      rw [agreeAt, ho] at h
      exact h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    obtain ⟨hM', hphi'⟩ := phi_zero h1
    have e := matAt_sound (C := fine C c.r c.phi) gs hM' hphi' hl hr
      (cl := cl.fine c.r) (cr := cr.fine c.r) al ar h2 n
    rw [env_fine C h0, sca_fine C h0, sca_fine C h0] at e
    exact e

/-- Two families on one wire are equal at every dimension `d ≥ lo` and every count: `big` is the
check of the operators, whose labels differ by less than `B`, and `fin` that at each `d < B`. -/
theorem open_width {C : Cal} (gs : List ℝ) {f g : List ℤ} {ps : List ℕ}
    (hC : phiOK C.M C.phi f g ps = true) {FL FR : FamDiagram} {wl wr : Word} (hl : Fit FL wl)
    (hr : Fit FR wr) {cl cr : Cn} (al : 0 < cl.a) (ar : 0 < cr.a) {lo B : ℕ} (hlo : 0 < lo)
    (htab : (C.tab.all fun t => decide (t.length ≤ lo)) = true) {D : ℕ} {cs : List El}
    (big : agree (large C) ⟨B, 0⟩ C.phi wl wr cl cr D cs = true) (c : ℕ → AtD)
    (fin : ∀ d < B, lo ≤ d → agreeAt C wl wr cl cr d (c d) = true) (d : ℕ) (hd : lo ≤ d) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  obtain ⟨hM, hphi⟩ := phi_zero hC
  have : NeZero d := ⟨by omega⟩
  have big_holds : (large C).Holds C d gs := large_holds hM hphi fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hi : C.tab[i]? with
    | none => simp
    | some t =>
      rw [List.all_eq_true] at htab
      exact (of_decide_eq_true (htab t (List.mem_of_getElem? hi))).trans hd
  rcases Nat.lt_or_ge d B with h | h
  · exact agreeAt_sound gs hphi hl hr al ar big_holds (fin d h hd) n
  · exact agree_sound (m := large C) (B := ⟨B, 0⟩) hphi ⟨h, .inl rfl⟩ big_holds hl hr al ar big n

end OW

end ArchytasZX
