/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Closed
import ArchytasZX.IdxDiagram
import ArchytasZX.RadixNet

/-!
# Index words of boxes, and entries of the templates over them

`one`, `upto N`, `pairsTo N`, `treeTo b N`, `leavesOf b N`: the copies of a free node, a box, a pair
box, a tree box and of the last level of a tree. `ifSome N`, `ifNone N`: the empty word when `N` is not
`0`, or when it is. `powE d φ`: dimension index `i` stands for `d ^ i`.
-/

namespace ArchytasZX

/-- Dimension index `i` is `d ^ i`, phase index `i` is `φ i`. -/
def powE (d : ℕ) (φ : ℕ → ℕ → ℝ) : Env := { dimv := fun i => d ^ i, phase := φ, labs := [] }

namespace IDiagram

def one : List (List ℕ) := [[]]

def upto (N : ℕ) : List (List ℕ) := (List.range N).map fun j => [j]

def pairsTo (N : ℕ) : List (List ℕ) :=
  (List.range N).flatMap fun j => (List.range (N - (j + 1))).map fun i => [j, j + 1 + i]

def treeTo (b N : ℕ) : List (List ℕ) :=
  (List.range N).flatMap fun l => (List.range (b ^ l)).map fun p => [l, p]

def leavesOf (b N : ℕ) : List (List ℕ) :=
  if N = 0 then [] else
    (List.range (b ^ (N - 1))).flatMap fun p => (List.range b).map fun i => [N - 1, p, i]

/-- The words of `w` behind every number below `M`: the copies of a box in a box. -/
def over (M : ℕ) (w : List (List ℕ)) : List (List ℕ) := (List.range M).flatMap fun v => w.map (v :: ·)

def ifSome (N : ℕ) : List (List ℕ) := if N = 0 then [] else [[]]

def ifNone (N : ℕ) : List (List ℕ) := if N = 0 then [[]] else []

theorem mem_one {c : List ℕ} : c ∈ one ↔ c = [] := by simp [one]

theorem mem_upto {c : List ℕ} {N : ℕ} : c ∈ upto N ↔ ∃ j < N, c = [j] := by
  simp [upto, eq_comm]

theorem mem_pairsTo {c : List ℕ} {N : ℕ} : c ∈ pairsTo N ↔ ∃ j k, j < k ∧ k < N ∧ c = [j, k] := by
  simp only [pairsTo, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    exact ⟨j, j + 1 + i, by omega, by omega, rfl⟩
  · rintro ⟨j, k, h1, h2, rfl⟩
    exact ⟨j, by omega, k - (j + 1), by omega, by congr 2; omega⟩

theorem mem_treeTo {c : List ℕ} {b N : ℕ} : c ∈ treeTo b N ↔ ∃ l < N, ∃ p < b ^ l, c = [l, p] := by
  simp only [treeTo, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm]

theorem mem_leavesOf {c : List ℕ} {b N : ℕ} :
    c ∈ leavesOf b N ↔ N ≠ 0 ∧ ∃ p < b ^ (N - 1), ∃ i < b, c = [N - 1, p, i] := by
  unfold leavesOf
  split_ifs with h <;> simp [h, eq_comm]

theorem mem_ifSome {c : List ℕ} {N : ℕ} : c ∈ ifSome N ↔ N ≠ 0 ∧ c = [] := by
  unfold ifSome; split_ifs with h <;> simp [h]

theorem mem_ifNone {c : List ℕ} {N : ℕ} : c ∈ ifNone N ↔ N = 0 ∧ c = [] := by
  unfold ifNone; split_ifs with h <;> simp [h]

theorem nodup_one : one.Nodup := by simp [one]

theorem nodup_upto (N : ℕ) : (upto N).Nodup :=
  List.nodup_range.map fun a b h => by simpa using h

theorem nodup_pairsTo (N : ℕ) : (pairsTo N).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_range (n := N)).imp fun {a b} h c hc hc' => ?_
  simp only [List.mem_map] at hc hc'
  obtain ⟨i, -, rfl⟩ := hc
  obtain ⟨i', -, e⟩ := hc'
  simp only [List.cons.injEq] at e
  exact h e.1.symm

theorem nodup_treeTo (b N : ℕ) : (treeTo b N).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_range (n := N)).imp fun {a b} h c hc hc' => ?_
  simp only [List.mem_map] at hc hc'
  obtain ⟨i, -, rfl⟩ := hc
  obtain ⟨i', -, e⟩ := hc'
  simp only [List.cons.injEq] at e
  exact h e.1.symm

theorem nodup_leavesOf (b N : ℕ) : (leavesOf b N).Nodup := by
  unfold leavesOf
  split_ifs
  · exact List.nodup_nil
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_range (n := b ^ (N - 1))).imp fun {a b} h c hc hc' => ?_
  simp only [List.mem_map] at hc hc'
  obtain ⟨i, -, rfl⟩ := hc
  obtain ⟨i', -, e⟩ := hc'
  simp only [List.cons.injEq] at e
  exact h e.2.1.symm

theorem nodup_ifSome (N : ℕ) : (ifSome N).Nodup := by unfold ifSome; split_ifs <;> simp

theorem nodup_ifNone (N : ℕ) : (ifNone N).Nodup := by unfold ifNone; split_ifs <;> simp

theorem prod_list_range (N : ℕ) (f : ℕ → ℂ) :
    ((List.range N).map f).prod = ∏ j ∈ Finset.range N, f j := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem prod_one (f : List ℕ → ℂ) : (one.map f).prod = f [] := by simp [one]

theorem prod_upto (N : ℕ) (f : List ℕ → ℂ) :
    ((upto N).map f).prod = ∏ j ∈ Finset.range N, f [j] := by
  rw [upto, List.map_map, prod_list_range]
  rfl

theorem mem_over {c : List ℕ} {M : ℕ} {w : List (List ℕ)} :
    c ∈ over M w ↔ ∃ v < M, ∃ s ∈ w, c = v :: s := by
  simp only [over, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm]

theorem nodup_over (M : ℕ) {w : List (List ℕ)} (h : w.Nodup) : (over M w).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => h.map fun a b e => by simpa using e, ?_⟩
  refine (List.nodup_range (n := M)).imp fun {a b} hab c hc hc' => ?_
  simp only [List.mem_map] at hc hc'
  obtain ⟨s, -, rfl⟩ := hc
  obtain ⟨s', -, e⟩ := hc'
  simp only [List.cons.injEq] at e
  exact hab e.1.symm

theorem prod_over (M : ℕ) (w : List (List ℕ)) (f : List ℕ → ℂ) :
    ((over M w).map f).prod = ∏ v ∈ Finset.range M, (w.map fun s => f (v :: s)).prod := by
  rw [over, prod_flat, prod_list_range]
  simp only [List.map_map]
  rfl

theorem prod_pairsTo (N : ℕ) (f : List ℕ → ℂ) :
    ((pairsTo N).map f).prod = ∏ k ∈ Finset.range N, ∏ j ∈ Finset.range k, f [j, k] := by
  rw [pairsTo, prod_flat]
  simp only [List.map_map]
  have h : ∀ j, ((List.range (N - (j + 1))).map (f ∘ fun i => [j, j + 1 + i])).prod =
      ∏ k ∈ Finset.Ico (j + 1) N, f [j, k] := fun j => by
    rw [Finset.prod_Ico_eq_prod_range, prod_list_range]
    rfl
  simp only [h]
  rw [prod_list_range]
  refine Finset.prod_comm' fun j k => ?_
  simp only [Finset.mem_range, Finset.mem_Ico]
  omega

/-! ## Entries by template -/

variable {X : IDiagram} {n : ℕ} {E : Env}

/-- The product of the entries of the copies of template `t`. -/
noncomputable def col (X : IDiagram) (n : ℕ) (E : Env) (V : IEnd → ℕ) (t : ℕ) : ℂ :=
  match X.nodes[t]? with
  | some x => ((x.idx n).map (x.val E n t V)).prod
  | none => 1

theorem weight_col (V : IEnd → ℕ) :
    X.weight n E V = ∏ t ∈ Finset.range X.nodes.length, X.col n E V t := by
  unfold weight
  rw [← prod_list_range]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have hi : i < X.nodes.length := by simpa using h1
  simp [col, List.getElem?_eq_getElem hi]

theorem col_ne {V : IEnd → ℕ} (h : X.weight n E V ≠ 0) {t : ℕ} {x : INode}
    (hx : X.nodes[t]? = some x) {c : List ℕ} (hc : c ∈ x.idx n) : x.val E n t V c ≠ 0 := by
  intro h0
  rw [weight_col] at h
  have ht := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := Finset.prod_ne_zero_iff.1 h t (Finset.mem_range.2 ht)
  rw [col, hx] at h1
  exact h1 (List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩))

/-- The legs of a Z spider with a nonzero entry have one value. -/
theorem z_legs {V : IEnd → ℕ} (h : X.weight n E V ≠ 0) {t : ℕ} {x : INode}
    (hx : X.nodes[t]? = some x) (hk : x.kind = .Z) {c : List ℕ} (hc : c ∈ x.idx n) :
    ∃ v < E.dimv (x.dim n c), ∀ o k, k < (x.side n c o).length → V ⟨t, c, o, k⟩ = v := by
  have hv := col_ne h hx hc
  unfold INode.val at hv
  rw [hk] at hv
  obtain ⟨v, hv, hl⟩ := RadixNet.tZ_ne (D := E.dimv (x.dim n c)) (φ := E.phase (x.ph n c)) hv
  refine ⟨v, hv, fun o k hk => hl _ ?_⟩
  simp only [List.map_id, List.mem_append, List.mem_map, List.mem_range]
  cases o
  · exact .inr ⟨k, hk, rfl⟩
  · exact .inl ⟨k, hk, rfl⟩

theorem z_val {V : IEnd → ℕ} {x : INode} {t : ℕ} {c : List ℕ} (hk : x.kind = .Z)
    (hp : ∀ k, E.phase (x.ph n c) k = 0) {v : ℕ} (hv : v < E.dimv (x.dim n c))
    (h0 : 0 < (x.outs n c).length + (x.ins n c).length)
    (hl : ∀ o k, k < (x.side n c o).length → V ⟨t, c, o, k⟩ = v) : x.val E n t V c = 1 := by
  unfold INode.val
  rw [hk]
  refine RadixNet.tZ_at (D := E.dimv (x.dim n c)) (φ := E.phase (x.ph n c)) hv hp (fun h => ?_) fun w hw => ?_
  · have := congrArg List.length h
    simp only [List.map_id, List.length_append, List.length_map, List.length_range, List.length_nil]
      at this
    omega
  · simp only [List.map_id, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hl true k hk
    · exact hl false k hk

/-- The legs of a Z spider have the value of one of them. -/
theorem z_from {V : IEnd → ℕ} (h : X.weight n E V ≠ 0) {t : ℕ} {x : INode}
    (hx : X.nodes[t]? = some x) (hk : x.kind = .Z) {c : List ℕ} (hc : c ∈ x.idx n) {o' : Bool} {k' v : ℕ}
    (hv : V ⟨t, c, o', k'⟩ = v) (hk' : k' < (x.side n c o').length) (o : Bool) (k : ℕ)
    (hl : k < (x.side n c o).length) : V ⟨t, c, o, k⟩ = v := by
  obtain ⟨w, -, hw⟩ := z_legs h hx hk hc
  rw [hw o k hl, ← hw o' k' hk', hv]

theorem Cons.at {σ : ℕ → ℕ} {V : IEnd → ℕ} (h : X.Cons n E σ V) {i : ℕ} {w : IWire}
    (hw : X.wires[i]? = some w) {s : List ℕ} (hs : s ∈ w.idx n) : V (w.a n s) = V (w.b n s) :=
  (h.wire w (List.mem_of_getElem? hw) s hs).1

theorem Cons.lt {σ : ℕ → ℕ} {V : IEnd → ℕ} (h : X.Cons n E σ V) {i : ℕ} {w : IWire}
    (hw : X.wires[i]? = some w) {s : List ℕ} (hs : s ∈ w.idx n) :
    V (w.a n s) < E.dimv (X.legDim n (w.a n s)) :=
  (h.wire w (List.mem_of_getElem? hw) s hs).2

theorem tX_ne {D : ℕ} (hD : 0 < D) {φ : ℕ → ℝ} (hφ : ∀ k, φ k = 0) {os is : List ℕ}
    (h : tX D φ os is ≠ 0) : os.sum % D = is.sum % D := by
  by_contra hne
  rw [tX_flat D hD φ (fun k _ => by rw [hφ, ex_zero]), if_neg hne, mul_zero] at h
  exact h rfl

/-- A property of both ends of every wire and of every slot holds for every leg. -/
theorem Good.leg_ind (h : X.Good n) {P : IEnd → Prop} (ho : ∀ b ∈ X.outs, ∀ s ∈ b.idx n, P (b.leg n s))
    (hi : ∀ b ∈ X.ins, ∀ s ∈ b.idx n, P (b.leg n s))
    (hw : ∀ w ∈ X.wires, ∀ s ∈ w.idx n, P (w.a n s) ∧ P (w.b n s)) (e : IEnd) (he : X.Leg n e) : P e := by
  rcases List.mem_append.1 ((h.legs e).2 he) with hm | hm
  · obtain ⟨b, hb, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    exact (List.mem_append.1 hb).elim (fun hb => ho b hb s hs) fun hb => hi b hb s hs
  · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨w, hw', s, hs, rfl⟩ := mem_links.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (hw w hw' s hs).1
    · exact (hw w hw' s hs).2

theorem slot_val {σ : ℕ → ℕ} {V : IEnd → ℕ} (h : X.Cons n E σ V) {i : ℕ} {e : IEnd}
    (he : (X.slots n)[i]? = some e) : V e = σ i := by
  have hi := (List.getElem?_eq_some_iff.1 he).1
  have := congrArg (fun l => l[i]?) h.slot
  simpa [he, List.getElem?_range hi] using this

theorem legDim_all {e : IEnd} {x : INode} (hx : X.nodes[e.node]? = some x) {a : ℕ}
    (ha : ∀ y ∈ x.side n e.copy e.out, y = a) (hk : e.pos < (x.side n e.copy e.out).length) :
    X.legDim n e = a := by
  unfold legDim
  rw [hx]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact ha _ (List.getElem_mem hk)

/-- Two diagrams with equal entries at every slot digits below the dimensions. -/
theorem idx_dequal {Y : IDiagram} {m : ℕ} {s t : ℂ} (h : X.Good n) (h' : Y.Good m)
    (hd : (X.slots n).map (X.legDim n) = (Y.slots m).map (Y.legDim m))
    (e : ∀ σ : ℕ → ℕ, (∀ i (hi : i < (X.slots n).length), σ i < E.dimv (X.legDim n (X.slots n)[i])) →
      s * (X.expand n).eval E σ = t * (Y.expand m).eval E σ) :
    DEqual E s (X.expand n) t (Y.expand m) := by
  have hb : ∀ {Z : IDiagram} {k : ℕ}, Z.Good k → (Z.expand k).bdims = (Z.slots k).map (Z.legDim k) :=
    fun {Z k} g => by
      unfold Diagram.bdims
      rw [bnd_eq, List.map_map]
      exact List.map_congr_left fun e he => portDim_eq g ((g.legs e).1 (List.mem_append_left _ he))
  refine ⟨by rw [hb h, hb h', hd], fun σ hσ => e σ fun i hi => ?_⟩
  have := hσ i (by rw [bnd_eq]; simpa using hi)
  rw [hb h] at this
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

/-- The value of copy `j`, `z` past the copies. -/
def ofCopy {n : ℕ} {P : Type} (z : P) (a : Fin n → P) (j : ℕ) : P := if h : j < n then a ⟨j, h⟩ else z

theorem ofCopy_lt {n : ℕ} {P : Type} (z : P) (a : Fin n → P) (j : Fin n) : ofCopy z a j = a j := by
  simp [ofCopy]

/-- A sum over one value per copy of a product over the copies. -/
theorem sum_copies {P : Type} [DecidableEq P] (n : ℕ) (z : P) (B : Finset P) (g : ℕ → P → ℂ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => B), ∏ j ∈ Finset.range n, g j (ofCopy z a j) =
      ∏ j ∈ Finset.range n, ∑ b ∈ B, g j b := by
  rw [Finset.prod_range, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun j _ => by rw [ofCopy_lt]

end IDiagram

end ArchytasZX
