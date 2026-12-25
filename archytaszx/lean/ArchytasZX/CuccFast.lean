/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.CuccInst
import ArchytasZX.FoldFast

/-!
# The chain of adder cells written out

`cellN`, `cellI`: the cell's nodes and summed labels relabelled by `g`, written out. `ordN m n`:
the nodes of `cb n`, the first `m` of every copy from the last copy down, then the rest from copy
`0` up. `eval_perm`: the value of a relabelled network from its nodes in any order.
-/

namespace ArchytasZX.CuccInst

open ArchytasZX ArchytasZX.CuccChain ArchytasZX.CuccSpec ArchytasZX.DBridge Finset

/-- The cell's nodes relabelled by `g`. -/
def cellN : List Node :=
  [⟨.Z, [74, 75], [70], 1, 0⟩, ⟨.X, [76], [72, 75], 1, 0⟩, ⟨.Z, [77, 78], [74], 1, 0⟩, ⟨.X,
   [79], [68, 78], 1, 0⟩, ⟨.F, [80], [77], 1, 0⟩, ⟨.Z, [81, 82], [76], 1, 0⟩, ⟨.X, [83], [80,
   82], 1, 0⟩, ⟨.Z, [84], [83], 1, 1⟩, ⟨.Z, [85, 86], [79], 1, 0⟩, ⟨.X, [87], [84, 86], 1, 0⟩,
   ⟨.Z, [88], [87], 1, 2⟩, ⟨.Z, [89, 90], [81], 1, 0⟩, ⟨.X, [91], [88, 90], 1, 0⟩, ⟨.Z, [92],
   [91], 1, 3⟩, ⟨.Z, [93, 94], [85], 1, 0⟩, ⟨.X, [95], [92, 94], 1, 0⟩, ⟨.Z, [96], [89], 1, 4⟩,
   ⟨.Z, [97], [95], 1, 5⟩, ⟨.Z, [98, 99], [93], 1, 0⟩, ⟨.X, [100], [96, 99], 1, 0⟩, ⟨.Z, [101],
   [98], 1, 6⟩, ⟨.Z, [102], [100], 1, 7⟩, ⟨.Z, [103, 104], [101], 1, 0⟩, ⟨.X, [105], [102, 104],
   1, 0⟩, ⟨.F, [0], [97], 1, 0⟩, ⟨.F, [106], [1], 1, 0⟩, ⟨.Z, [107, 108], [105], 1, 0⟩, ⟨.X,
   [109], [106, 108], 1, 0⟩, ⟨.Z, [110], [109], 1, 8⟩, ⟨.Z, [111, 112], [103], 1, 0⟩, ⟨.X,
   [113], [110, 112], 1, 0⟩, ⟨.Z, [114], [113], 1, 9⟩, ⟨.Z, [115, 116], [107], 1, 0⟩, ⟨.X,
   [117], [114, 116], 1, 0⟩, ⟨.Z, [118], [117], 1, 10⟩, ⟨.Z, [119, 120], [111], 1, 0⟩, ⟨.X,
   [121], [118, 120], 1, 0⟩, ⟨.Z, [122], [115], 1, 11⟩, ⟨.Z, [123], [121], 1, 12⟩, ⟨.Z, [124,
   125], [119], 1, 0⟩, ⟨.X, [126], [122, 125], 1, 0⟩, ⟨.Z, [127], [124], 1, 13⟩, ⟨.Z, [128],
   [126], 1, 14⟩, ⟨.Z, [129, 130], [127], 1, 0⟩, ⟨.X, [131], [128, 130], 1, 0⟩, ⟨.F, [132],
   [123], 1, 0⟩, ⟨.Z, [71, 133], [132], 1, 0⟩, ⟨.X, [134], [129, 133], 1, 0⟩, ⟨.Z, [69, 135],
   [134], 1, 0⟩, ⟨.X, [73], [131, 135], 1, 0⟩]

/-- The cell's summed labels relabelled by `g`. -/
def cellI : List ℕ :=
  [74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
   134, 135]

theorem cellN_eq : CuccCell.NL.nodes.map (Node.rename g) = cellN := by decide +kernel

theorem cellI_eq : CuccCell.NL.int.map g = cellI := by decide +kernel

/-- The nodes of copy `k`, the base wire contracted. -/
def blk (k : ℕ) : List Node := cellN.map (Node.rename fun x => rr (x + k * 68))

/-- The summed labels of the chain of `k` cells. -/
def chI : ℕ → List ℕ
  | 0 => []
  | k + 1 => cellI.map (· + k * 68) ++ [k * 68, 1 + k * 68] ++ chI k

theorem ch_nodes : ∀ k, (ch k).nodes = ((List.range k).reverse.flatMap fun j =>
    cellN.map (Node.rename (· + j * 68))) ++ [⟨.I, [1], [0], 1, 0⟩]
  | 0 => rfl
  | k + 1 => by
    have ih := ch_nodes k
    rw [ch] at ih ⊢
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.append_assoc, ← ih, ← cellN_eq]
    rfl

theorem ch_int : ∀ k, (ch k).int = chI k
  | 0 => rfl
  | k + 1 => by
    have ih := ch_int k
    rw [ch] at ih ⊢
    rw [chI, ← ih, ← cellI_eq, ← Nat.zero_add (k * 68)]
    simp only [chainNet, copy, Net.mapL, List.map_cons, List.map_nil, Nat.zero_add]

theorem rename_comp (f h : ℕ → ℕ) (n : Node) : (n.rename f).rename h = n.rename (h ∘ f) := by
  simp [Node.rename]

theorem cb_nodes (n : ℕ) : (cb n).nodes =
    ⟨.X, [n * 68], [], 1, 0⟩ :: (List.range n).reverse.flatMap blk := by
  simp only [cb, ch_nodes, List.dropLast_concat, List.map_flatMap, List.map_map]
  congr 2

/-- The nodes of `cb n`, `m` of each copy first. -/
def ordN (m n : ℕ) : List Node :=
  ⟨.X, [n * 68], [], 1, 0⟩ :: (((List.range n).reverse.flatMap fun k => (blk k).take m) ++
    (List.range n).flatMap fun k => (blk k).drop m)

theorem ordN_perm (m n : ℕ) : (ordN m n).Perm (cb n).nodes := by
  rw [cb_nodes, ordN]
  refine List.Perm.cons _ ?_
  refine ((List.Perm.refl _).append
    ((List.reverse_perm (List.range n)).symm.flatMap_right _)).trans ?_
  refine (List.flatMap_append_perm _ _ _).trans (List.Perm.of_eq ?_)
  simp only [List.take_append_drop]

/-- The summed labels of `cb n`. -/
def intF (n : ℕ) : List ℕ := n * 68 :: (chI n).erase 1

theorem cb_int (n : ℕ) : (cb n).int = intF n := by rw [intF, ← ch_int]; rfl

/-- `specOK` through a mask. -/
def specF (n : ℕ) : Bool :=
  decide (2 ≤ n) && permM (List.range' CuccSpec.base (4 * n - 3)) ((pins n).map Prod.fst) &&
    decide (4 * n + 1 ≤ CuccSpec.base)

theorem reg_lt {n r j : ℕ} (hr : r < 4) (hj : j < n) : reg n r j < 4 * n + 1 := by
  have : n * r ≤ n * 3 := Nat.mul_le_mul_left _ (by omega)
  unfold reg; omega

theorem specF_ok {n : ℕ} (h : specF n = true) : specOK n = true := by
  simp only [specF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hp⟩, hb⟩ := h
  simp only [specOK, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff, List.all_eq_true,
    List.mem_range, List.mem_range'_1, not_and, not_lt]
  exact ⟨⟨⟨⟨h2, permM_ok hp⟩, fun r hr j hj h => by have := reg_lt hr hj; omega⟩,
    fun h => by omega⟩, hb⟩

/-- `xs` is a sublist of the keys of `L`. -/
def keysIn : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, q :: L => if q.1 == x then keysIn xs L else keysIn (x :: xs) L

theorem keysIn_ok : ∀ (xs : List ℕ) (L : List (ℕ × ℕ)), keysIn xs L = true →
    ∀ x ∈ xs, x ∈ L.map Prod.fst
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [keysIn] at h
  | y :: ys, q :: L, h => by
    rw [keysIn] at h
    intro x hx
    rw [List.map_cons, List.mem_cons]
    split_ifs at h with hq
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl (beq_iff_eq.1 hq).symm
      · exact Or.inr (keysIn_ok ys L h x hx)
    · exact Or.inr (keysIn_ok (y :: ys) L h x hx)

/-- Every key of `L` below `C` has the value `1`, `xs` are such keys in `L`'s order. -/
def onesF (C : ℕ) (L : List (ℕ × ℕ)) (xs : List ℕ) : Bool :=
  L.all (fun q => decide (C ≤ q.1) || q.2 == 1) && xs.all (fun x => decide (x < C)) && keysIn xs L

theorem onesF_ok {E : Env} {C : ℕ} {xs : List ℕ} (h2 : E.dimv 1 = 2)
    (h : onesF C E.labs xs = true) : ∀ x ∈ xs, labDim E x = 2 := by
  intro x hx
  simp only [onesF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨h1, hC⟩, hk⟩ := h
  have hm := keysIn_ok xs _ hk x hx
  cases hl : E.labs.lookup x with
  | none =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    simpa using List.lookup_eq_none_iff.1 hl q hq
  | some v =>
    have hv := (h1 _ (mem_of_lookup hl)).resolve_left (by have := hC x hx; simp only; omega)
    rw [labDim, hl]
    simpa [show v = 1 from hv] using h2

/-- `eval_match` with `N`'s nodes in another order `P`. -/
theorem eval_perm (E E' : Env) (T T' : ℕ → List ℕ) (M N : Net) (f : ℕ → ℕ)
    (hf : Function.Injective f) (P : List Node) (hP : P.Perm N.nodes)
    (hA : ∀ a ∈ M.nodes, E.phase a.ph = phF (T a.ph))
    (hB : ∀ b, E'.phase b = phF (T' b)) (hpl : M.nodes.all Node.plainKind = true)
    (hnodes : M.nodes.map (nrm E.dimv T) = (P.map (Node.rename f)).map (nrm E'.dimv T'))
    (hint : M.int.Perm (N.int.map f)) (hd : ∀ x ∈ N.int, labDim E (f x) = labDim E' x)
    (σ : ℕ → ℕ) : eval E M σ = eval E' N (σ ∘ f) := by
  have hp : ∀ τ, prodVal E M.nodes τ = prodVal E' N.nodes (τ ∘ f) := by
    intro τ
    rw [prod_match E E' T T' τ M.nodes _ hA (fun b _ => hB b.ph) hpl hnodes,
      prodVal_perm E' (hP.map _), prodVal_rename]
  unfold eval
  rw [sumOver_perm _ hint, show prodVal E M.nodes = fun τ => prodVal E' N.nodes (τ ∘ f) from
    funext hp]
  exact sumOver_map2 _ _ f hf _ hd _ σ

end ArchytasZX.CuccInst
