/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Bundle

/-!
# Chain families by induction on the copy count

`chainNet W cut base copy k` is the network of a chain box at multiplicity `k`: `base` at
`k = 0`, and at `k + 1` copy `k` (`copy k` shifted by `k W`) plugged onto the network at `k`
through the labels `cut` shifted by `k W`, which become summed. `chain_equal` proves both
families equal at every `k` from the base case and the equation of each copy pair, the scalars
multiplied over the copies; `perIdx` reads copy `i` from a table of period `|tab|`. `RenT.app` is a
relabelling read from a search tree.
-/

namespace ArchytasZX

open Complex Finset

/-- A network with every label mapped through `f`. -/
def Net.mapL (f : ℕ → ℕ) (N : Net) : Net :=
  ⟨N.nodes.map (Node.rename f), N.int.map f, N.bnd.map f⟩

theorem eval_mapL (E : Env) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hd : ∀ x, labDim E (f x) = labDim E x) (N : Net) (σ : ℕ → ℕ) :
    eval E (N.mapL f) σ = eval E N (σ ∘ f) := by
  simp only [eval, Net.mapL]
  rw [show prodVal E (N.nodes.map (Node.rename f)) = fun τ => prodVal E N.nodes (τ ∘ f) from
    funext fun τ => prodVal_rename E f τ N.nodes]
  exact sumOver_map _ f hf N.int (fun x _ => hd x) _ σ

theorem Equal.mapL (E : Env) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hd : ∀ x, labDim E (f x) = labDim E x) {s s' : ℂ} {A B : Net} (h : Equal E s A s' B) :
    Equal E s (A.mapL f) s' (B.mapL f) := by
  refine ⟨by simpa [Net.mapL] using h.1.map f, fun σ hσ => ?_⟩
  rw [eval_mapL E f hf hd, eval_mapL E f hf hd]
  refine h.2 _ fun l hl => ?_
  have := hσ (f l) (by simp only [Net.mapL, List.mem_map]; exact ⟨l, hl, rfl⟩)
  simpa [Function.comp, hd] using this

/-- `Equal.mapL` with one renaming per side, the two agreeing on the boundary labels. -/
theorem Equal.mapL2 (E : Env) (f g : ℕ → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) (hdf : ∀ x, labDim E (f x) = labDim E x)
    (hdg : ∀ x, labDim E (g x) = labDim E x) {s s' : ℂ} {A B : Net} (h : Equal E s A s' B)
    (hfg : ∀ x ∈ A.bnd, f x = g x) (hcB : ∀ l ∈ labelsOf B.nodes, l ∈ B.int ∨ l ∈ B.bnd) :
    Equal E s (A.mapL f) s' (B.mapL g) := by
  have hmap : A.bnd.map f = A.bnd.map g := List.map_congr_left hfg
  refine ⟨?_, fun σ hσ => ?_⟩
  · simp only [Net.mapL]
    rw [hmap]
    exact h.1.map g
  rw [eval_mapL E f hf hdf, eval_mapL E g hg hdg]
  have hσA : InRange E A.bnd (σ ∘ f) := fun l hl => by
    have := hσ (f l) (by simp only [Net.mapL, List.mem_map]; exact ⟨l, hl, rfl⟩)
    simpa [Function.comp, hdf] using this
  rw [h.2 _ hσA]
  congr 1
  unfold eval
  apply sumOver_ext (labDim E) B.int (labelsOf B.nodes) _ (prodVal_reads E B.nodes)
  intro x hx hn
  rcases hcB x hx with hi | hb
  · exact absurd hi hn
  · simp only [Function.comp]
    rw [hfg x (h.1.mem_iff.2 hb)]

theorem labelsOf_rename (f : ℕ → ℕ) (ns : List Node) :
    labelsOf (ns.map (Node.rename f)) = (labelsOf ns).map f := by
  simp [labelsOf, Node.labels, Node.rename, List.map_flatMap, List.flatMap_map]

theorem eval_perm_net (E : Env) (A B : Net) (hn : A.nodes.Perm B.nodes) (hi : A.int.Perm B.int)
    (σ : ℕ → ℕ) : eval E A σ = eval E B σ := by
  unfold eval
  rw [sumOver_perm _ hi]
  congr 1
  funext τ
  exact (hn.map _).prod_eq

theorem Equal.reorder (E : Env) {s s' : ℂ} {A B B' : Net} (h : Equal E s A s' B)
    (hn : B.nodes.Perm B'.nodes) (hi : B.int.Perm B'.int) (hb : B.bnd.Perm B'.bnd) :
    Equal E s A s' B' :=
  ⟨h.1.trans hb, fun σ hσ => by rw [h.2 σ hσ, eval_perm_net E B B' hn hi σ]⟩

theorem Equal.reorderL (E : Env) {s s' : ℂ} {A A' B : Net} (h : Equal E s A s' B)
    (hn : A.nodes.Perm A'.nodes) (hi : A.int.Perm A'.int) (hb : A.bnd.Perm A'.bnd) :
    Equal E s A' s' B :=
  (h.symm.reorder E hn hi hb).symm

theorem Equal.congr_scalar {E : Env} {a a' b b' : ℂ} {X Y : Net} (h : Equal E a X b Y)
    (ha : a = a') (hb : b = b') : Equal E a' X b' Y := ha ▸ hb ▸ h

/-- Every label has dimension 2 when `Δ k = 2 ^ max k 1` and every listed digit count is at
most 1. -/
theorem labDim_two (E : Env) (hE : ∀ k, E.dimv k = 2 ^ max k 1)
    (h : E.labs.all (fun p => decide (p.2 ≤ 1)) = true) : ∀ x y, labDim E x = labDim E y := by
  have key : ∀ x, labDim E x = 2 := by
    intro x
    unfold labDim
    rw [hE]
    have hle : (E.labs.lookup x).getD 0 ≤ 1 := by
      cases hl : E.labs.lookup x with
      | none => simp
      | some v =>
        have := List.all_eq_true.1 h _ (lookup_mem hl)
        simpa using this
    rw [Nat.max_eq_right hle]
    norm_num
  intro x y
  rw [key, key]

/-! ## The family -/

/-- The network of a chain at `k` copies, copy `i` at level `i`. -/
def chainNet (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net) : ℕ → Net
  | 0 => base
  | k + 1 =>
    let C := (copy k).mapL (· + k * W)
    let cs := cut.map (· + k * W)
    ⟨C.nodes ++ (chainNet W cut base copy k).nodes,
      C.int ++ cs ++ (chainNet W cut base copy k).int,
      (chainNet W cut base copy k).bnd.filter (· ∉ cs) ++ C.bnd.filter (· ∉ cs)⟩

/-- Every base label below `W`, the cut labels below `W` and not summed. -/
def baseOK (W : ℕ) (cut : List ℕ) (base : Net) : Bool :=
  (labelsOf base.nodes ++ base.int ++ base.bnd).all (fun x => decide (x < W)) &&
    cut.all (fun x => decide (x < W)) && base.int.all (fun x => decide (x ∉ cut))

/-- Every copy label a cut label or in `[W, 2 W)`, the summed ones off the cut labels and their
shifts by `W`. -/
def copyOK (W : ℕ) (cut : List ℕ) (copy : Net) : Bool :=
  (labelsOf copy.nodes ++ copy.int ++ copy.bnd).all
      (fun x => decide (x ∈ cut ∨ (W ≤ x ∧ x < 2 * W))) &&
    copy.int.all (fun x => decide (W ≤ x ∧ x ∉ cut.map (· + W)))

/-- Entry `i mod |tab|` of a table. -/
def perIdx {α : Type} (tab : List α) (d : α) (i : ℕ) : α := tab.getD (i % tab.length) d

theorem perIdx_all {α : Type} (tab : List α) (d : α) (P : α → Prop) (hn : 0 < tab.length)
    (h : ∀ j < tab.length, P (tab.getD j d)) : ∀ i, P (perIdx tab d i) :=
  fun i => h _ (Nat.mod_lt _ hn)

/-- The product of `|tab| q + r` periodic entries. -/
theorem prod_perIdx (tab : List ℂ) (q r : ℕ) (hr : r < tab.length) :
    ∏ i ∈ range (tab.length * q + r), perIdx tab 1 i = tab.prod ^ q * (tab.take r).prod := by
  have part : ∀ m s, s ≤ tab.length →
      ∏ i ∈ range s, perIdx tab 1 (tab.length * m + i) = (tab.take s).prod := by
    intro m s hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ, ih (by omega), List.prod_take_succ _ _ (by omega)]
      congr 1
      unfold perIdx
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [Finset.prod_range_add, part q r hr.le]
  congr 1
  clear hr
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, part q _ le_rfl, List.take_length, pow_succ]

theorem mem_labels_mapL (f : ℕ → ℕ) (N : Net) (x : ℕ)
    (h : x ∈ labelsOf (N.mapL f).nodes ++ (N.mapL f).int ++ (N.mapL f).bnd) :
    ∃ y ∈ labelsOf N.nodes ++ N.int ++ N.bnd, x = f y := by
  simp only [Net.mapL, labelsOf_rename, List.mem_append, List.mem_map] at h
  rcases h with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact ⟨y, by simp [hy], rfl⟩
  · exact ⟨y, by simp [hy], rfl⟩
  · exact ⟨y, by simp [hy], rfl⟩

theorem mem_all_of_nodes {N : Net} {x : ℕ} (h : x ∈ labelsOf N.nodes) :
    x ∈ labelsOf N.nodes ++ N.int ++ N.bnd := List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_all_of_int {N : Net} {x : ℕ} (h : x ∈ N.int) :
    x ∈ labelsOf N.nodes ++ N.int ++ N.bnd := List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_all_of_bnd {N : Net} {x : ℕ} (h : x ∈ N.bnd) :
    x ∈ labelsOf N.nodes ++ N.int ++ N.bnd := List.mem_append_right _ h

theorem mem_chain_succ (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net) (k x : ℕ)
    (hx : x ∈ labelsOf (chainNet W cut base copy (k + 1)).nodes ++
      (chainNet W cut base copy (k + 1)).int ++ (chainNet W cut base copy (k + 1)).bnd) :
    x ∈ labelsOf ((copy k).mapL (· + k * W)).nodes ++ ((copy k).mapL (· + k * W)).int ++
        ((copy k).mapL (· + k * W)).bnd ∨ x ∈ cut.map (· + k * W) ∨
      x ∈ labelsOf (chainNet W cut base copy k).nodes ++ (chainNet W cut base copy k).int ++
        (chainNet W cut base copy k).bnd := by
  simp only [chainNet, labelsOf, List.flatMap_append, List.mem_append, List.mem_filter] at hx ⊢
  tauto

/-- Every label of the network at `k` is below `k W + W`; no summed one is a cut label
shifted by `k W`. -/
theorem chain_bounds (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ) :
    (∀ x ∈ labelsOf (chainNet W cut base copy k).nodes ++ (chainNet W cut base copy k).int ++
      (chainNet W cut base copy k).bnd, x < k * W + W) ∧
      ∀ x ∈ (chainNet W cut base copy k).int, ∀ c ∈ cut, x ≠ c + k * W := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hbl, hcut⟩, hbi⟩ := hb
  induction k with
  | zero =>
    refine ⟨fun x hx => by simpa using hbl x hx, fun x hx c hcm e => ?_⟩
    simp only [zero_mul, add_zero] at e
    exact hbi x hx (e ▸ hcm)
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hck := hc k
    simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
    obtain ⟨hcl, hci⟩ := hck
    have hsucc : (k + 1) * W = k * W + W := by rw [Nat.succ_mul]
    refine ⟨fun x hx => ?_, fun x hx c hcm e => ?_⟩
    · rw [hsucc]
      rcases mem_chain_succ W cut base copy k x hx with h | h | h
      · obtain ⟨y, hy, rfl⟩ := mem_labels_mapL (· + k * W) (copy k) x h
        rcases hcl y hy with h' | ⟨_, h'⟩
        · have := hcut y h'; omega
        · omega
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
        have := hcut c' hc'; omega
      · have := ih1 x h; omega
    · rw [hsucc] at e
      have hcW := hcut c hcm
      simp only [chainNet, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ (copy k).int.map (· + k * W) from hx)
        obtain ⟨_, hy2⟩ := hci y hy
        exact hy2 (List.mem_map.2 ⟨c, hcm, by omega⟩)
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
        have := hcut c' hc'; omega
      · have := ih1 x (mem_all_of_int hx); omega

theorem copy_off (W k : ℕ) (cut : List ℕ) (N cp : Net)
    (h1N : ∀ x ∈ labelsOf N.nodes ++ N.int ++ N.bnd, x < k * W + W)
    (h2N : ∀ x ∈ N.int, ∀ c ∈ cut, x ≠ c + k * W)
    (hl : ∀ x ∈ labelsOf cp.nodes ++ cp.int ++ cp.bnd, x ∈ cut ∨ (W ≤ x ∧ x < 2 * W)) :
    ∀ x ∈ labelsOf (cp.mapL (· + k * W)).nodes, x ∉ N.int := by
  intro x hx hxi
  obtain ⟨y, hy, rfl⟩ := mem_labels_mapL (· + k * W) cp x (mem_all_of_nodes hx)
  rcases hl y hy with h | ⟨h, _⟩
  · exact h2N _ hxi y h rfl
  · have := h1N _ (mem_all_of_int hxi); omega

theorem net_off (W k : ℕ) (cut : List ℕ) (N cp : Net)
    (h1N : ∀ x ∈ labelsOf N.nodes ++ N.int ++ N.bnd, x < k * W + W)
    (hci : ∀ x ∈ cp.int, W ≤ x ∧ x ∉ cut.map (· + W)) :
    ∀ x ∈ labelsOf N.nodes, x ∉ (cp.mapL (· + k * W)).int := by
  intro x hx hxi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ cp.int.map (· + k * W) from hxi)
  have := h1N _ (mem_all_of_nodes hx)
  have := (hci y hy).1
  omega

theorem face_left (A : List ℕ) (cs : List ℕ) (iC B : List ℕ) :
    ∀ x ∈ A, x ∈ iC ++ cs ∨ x ∈ A.filter (· ∉ cs) ++ B := by
  intro x hx
  by_cases hm : x ∈ cs
  · exact Or.inl (List.mem_append_right _ hm)
  · exact Or.inr (List.mem_append_left _ (List.mem_filter.2 ⟨hx, by simpa using hm⟩))

theorem face_right (A : List ℕ) (cs : List ℕ) (iC B : List ℕ) :
    ∀ x ∈ A, x ∈ cs ++ iC ∨ x ∈ B ++ A.filter (· ∉ cs) := by
  intro x hx
  by_cases hm : x ∈ cs
  · exact Or.inl (List.mem_append_left _ hm)
  · exact Or.inr (List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simpa using hm⟩))

/-- Two chain families agree at every `k` from the base case and the equation of each copy
pair, copy `i` scaled by `a i` and `b i`. -/
theorem chain_equal (E : Env) (W : ℕ) (cut : List ℕ) (bO : Net) (cO : ℕ → Net) (bX : Net)
    (cX : ℕ → Net) (hD : ∀ x y, labDim E x = labDim E y)
    (hbO : baseOK W cut bO = true) (hcO : ∀ i, copyOK W cut (cO i) = true)
    (hbX : baseOK W cut bX = true) (hcX : ∀ i, copyOK W cut (cX i) = true)
    (s t : ℂ) (a b : ℕ → ℂ) (h0 : Equal E s bO t bX) (h1 : ∀ i, Equal E (a i) (cO i) (b i) (cX i)) :
    ∀ k, Equal E (s * ∏ i ∈ range k, a i) (chainNet W cut bO cO k)
      (t * ∏ i ∈ range k, b i) (chainNet W cut bX cX k) := by
  intro k
  induction k with
  | zero => simpa [chainNet] using h0
  | succ k ih =>
    have bO' := chain_bounds W cut bO cO hbO hcO k
    have bX' := chain_bounds W cut bX cX hbX hcX k
    have hcOk := hcO k
    have hcXk := hcX k
    simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcOk hcXk
    have hinj : Function.Injective (· + k * W) := fun x y h => by simpa using h
    have hcc : Equal E (a k) ((cO k).mapL (· + k * W)) (b k) ((cX k).mapL (· + k * W)) :=
      Equal.mapL E _ hinj (fun x => hD _ _) (h1 k)
    have A1 := plug E ((cO k).mapL (· + k * W)).nodes (chainNet W cut bO cO k).nodes
      (chainNet W cut bX cX k).nodes (((cO k).mapL (· + k * W)).int ++ cut.map (· + k * W))
      (chainNet W cut bO cO k).int (chainNet W cut bX cX k).int
      ((chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
        ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W)))
      (chainNet W cut bO cO k).bnd _ _ (Equal.toLocal E _ _ ih)
      (copy_off W k cut _ (cO k) bO'.1 bO'.2 hcOk.1) (copy_off W k cut _ (cO k) bX'.1 bX'.2 hcOk.1)
      (face_left _ _ _ _)
    have A2 := plug E (chainNet W cut bX cX k).nodes ((cO k).mapL (· + k * W)).nodes
      ((cX k).mapL (· + k * W)).nodes (cut.map (· + k * W) ++ (chainNet W cut bX cX k).int)
      ((cO k).mapL (· + k * W)).int ((cX k).mapL (· + k * W)).int
      ((chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
        ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W)))
      ((cO k).mapL (· + k * W)).bnd _ _ (Equal.toLocal E _ _ hcc)
      (net_off W k cut _ (cO k) bX'.1 hcOk.2) (net_off W k cut _ (cX k) bX'.1 hcXk.2)
      (face_right _ _ _ _)
    have hn : ∀ (A B : List Node), (A ++ B).Perm (B ++ A) := fun A B => List.perm_append_comm
    have hi : ∀ (A B C : List ℕ), (A ++ B ++ C).Perm (C ++ A ++ B) := fun A B C =>
      List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _).symm)
    have A2' : Equal E (a k)
        ⟨((cO k).mapL (· + k * W)).nodes ++ (chainNet W cut bX cX k).nodes,
          ((cO k).mapL (· + k * W)).int ++ cut.map (· + k * W) ++ (chainNet W cut bX cX k).int,
          (chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
            ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W))⟩ (b k)
        ⟨((cX k).mapL (· + k * W)).nodes ++ (chainNet W cut bX cX k).nodes,
          ((cX k).mapL (· + k * W)).int ++ cut.map (· + k * W) ++ (chainNet W cut bX cX k).int,
          (chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
            ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W))⟩ :=
      (A2.reorderL E (A' := ⟨((cO k).mapL (· + k * W)).nodes ++ (chainNet W cut bX cX k).nodes,
          ((cO k).mapL (· + k * W)).int ++ cut.map (· + k * W) ++ (chainNet W cut bX cX k).int,
          (chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
            ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W))⟩)
        (hn _ _) (hi _ _ _) (List.Perm.refl _)).reorder E
        (B' := ⟨((cX k).mapL (· + k * W)).nodes ++ (chainNet W cut bX cX k).nodes,
          ((cX k).mapL (· + k * W)).int ++ cut.map (· + k * W) ++ (chainNet W cut bX cX k).int,
          (chainNet W cut bO cO k).bnd.filter (· ∉ cut.map (· + k * W)) ++
            ((cO k).mapL (· + k * W)).bnd.filter (· ∉ cut.map (· + k * W))⟩)
        (hn _ _) (hi _ _ _) (List.Perm.refl _)
    have hb := (ih.1.filter (fun x => decide (x ∉ cut.map (· + k * W)))).append
      (hcc.1.filter (fun x => decide (x ∉ cut.map (· + k * W))))
    have A3 := (A1.mul_trans A2').reorder E (B' := chainNet W cut bX cX (k + 1))
      (List.Perm.refl _) (List.Perm.refl _) hb
    exact A3.congr_scalar (a' := s * ∏ i ∈ range (k + 1), a i)
      (b' := t * ∏ i ∈ range (k + 1), b i)
      (by rw [Finset.prod_range_succ]; ring) (by rw [Finset.prod_range_succ]; ring)

/-- A search tree of relabelling pairs. -/
inductive RenT
  | nil
  | node (l : RenT) (k v : ℕ) (r : RenT)

/-- The value at a key. -/
def RenT.get : RenT → ℕ → Option ℕ
  | .nil, _ => none
  | .node l k v r, x => bif x.blt k then l.get x else bif k.blt x then r.get x else some v

/-- The relabelling of a tree, a label without a pair kept. -/
def RenT.app (t : RenT) (x : ℕ) : ℕ := (t.get x).getD x

/-- Every pair satisfies `p`. -/
def RenT.all (p : ℕ → ℕ → Bool) : RenT → Bool
  | .nil => true
  | .node l k v r => p k v && (l.all p && r.all p)

theorem RenT.all_get {p : ℕ → ℕ → Bool} {t : RenT} (h : t.all p = true) {x v : ℕ}
    (hx : t.get x = some v) : p x v = true := by
  induction t with
  | nil => simp [RenT.get] at hx
  | node l k w r ihl ihr =>
    simp only [RenT.all, Bool.and_eq_true] at h
    by_cases h1 : x < k
    · have e : x.blt k = true := by simpa [Nat.blt_eq] using h1
      simp only [RenT.get, e, Bool.cond_true] at hx
      exact ihl h.2.1 hx
    · have e : x.blt k = false := by simpa [← Bool.not_eq_true, Nat.blt_eq] using h1
      by_cases h2 : k < x
      · have e' : k.blt x = true := by simpa [Nat.blt_eq] using h2
        simp only [RenT.get, e, e', Bool.cond_true, Bool.cond_false] at hx
        exact ihr h.2.2 hx
      · have e' : k.blt x = false := by simpa [← Bool.not_eq_true, Nat.blt_eq] using h2
        simp only [RenT.get, e, e', Bool.cond_false, Option.some.injEq] at hx
        obtain rfl : x = k := by omega
        exact hx ▸ h.1

/-- A tree relabelling is injective when `u` maps each value back and has keys of `t` only. -/
theorem RenT.app_injective (t u : RenT) (h : t.all (fun a b => u.app b == a) = true)
    (h' : u.all (fun b _ => (t.get b).isSome) = true) : Function.Injective t.app := by
  have key : ∀ x, u.app (t.app x) = x := by
    intro x
    rcases hx : t.get x with _ | b
    · have e : t.app x = x := by simp [RenT.app, hx]
      rcases hu : u.get x with _ | c
      · rw [e]
        simp [RenT.app, hu]
      · have := RenT.all_get h' hu
        simp [hx] at this
    · have e : t.app x = b := by simp [RenT.app, hx]
      simpa [e] using RenT.all_get h hx
  exact Function.LeftInverse.injective key

/-! ## The boundary in one pass -/

/-- The boundary of a chain at `k` copies off the next cut labels, before `acc`. -/
def chainBnd (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net) : ℕ → List ℕ → List ℕ
  | 0, acc => base.bnd.filter (· ∉ cut.map (· + 0 * W)) ++ acc
  | k + 1, acc => chainBnd W cut base copy k
      ((((copy k).bnd.map (· + k * W)).filter (· ∉ cut.map (· + k * W))).filter
        (· ∉ cut.map (· + (k + 1) * W)) ++ acc)

theorem chain_bnd_lt (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ) :
    ∀ x ∈ (chainNet W cut base copy k).bnd, x < (k + 1) * W := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  induction k with
  | zero =>
    intro x hx
    simpa using hb.1.1 x (List.mem_append_right _ hx)
  | succ k ih =>
    intro x hx
    simp only [chainNet, Net.mapL, List.mem_append, List.mem_filter, List.mem_map] at hx
    rcases hx with ⟨hx, _⟩ | ⟨⟨y, hy, rfl⟩, _⟩
    · have := ih x hx
      nlinarith
    · have hck := hc k
      simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
      have h2 : y < 2 * W := by
        rcases hck.1 y (List.mem_append_right _ hy) with h | h
        · have := hb.1.2 y h
          omega
        · exact h.2
      show y + k * W < (k + 1 + 1) * W
      nlinarith

theorem chainBnd_eq (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ) :
    ∀ acc, chainBnd W cut base copy k acc =
      (chainNet W cut base copy k).bnd.filter (· ∉ cut.map (· + k * W)) ++ acc := by
  induction k with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    rw [chainBnd, ih]
    simp only [chainNet, Net.mapL, List.filter_append, List.append_assoc]
    congr 1
    symm
    apply List.filter_eq_self.2
    intro x hx
    have hx' := chain_bnd_lt W cut base copy hb hc k x (List.mem_filter.1 hx).1
    simp only [decide_eq_true_eq, List.mem_map, not_exists, not_and]
    intro y _ h
    omega

/-- `chainNet` with its boundary by `chainBnd`. -/
def chainFast (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net) : ℕ → Net
  | 0 => base
  | k + 1 => ⟨(chainNet W cut base copy (k + 1)).nodes, (chainNet W cut base copy (k + 1)).int,
      chainBnd W cut base copy k
        (((copy k).bnd.map (· + k * W)).filter (· ∉ cut.map (· + k * W)))⟩

theorem chainNet_eq_fast (W : ℕ) (cut : List ℕ) (base : Net) (copy : ℕ → Net)
    (hb : baseOK W cut base = true) (hc : ∀ i, copyOK W cut (copy i) = true) (k : ℕ) :
    chainNet W cut base copy k = chainFast W cut base copy k := by
  cases k with
  | zero => rfl
  | succ k => rw [chainFast, chainBnd_eq W cut base copy hb hc]; rfl

end ArchytasZX
