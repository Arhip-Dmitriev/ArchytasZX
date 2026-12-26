/-
Copyright (c) 2026 Arkhip A. Dmitriev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchytasZX.ChainOpen

/-!
# Chains that cancel, and chains regrouped

* `famX`: `famNet` with copy `j` its own network `cp j`.
* `famX_cells`: each copy exchanged for an equal one.
* `famX_group`: `k * p` copies as `k` blocks of `p`, at the label stride `p W`.
* `meet_diagrams`: a chain box whose block of `p` copies against its head is the head, equal to
  a box-free diagram at `k * p + r` copies for every `k`.
* `regroup_diagrams`: `k * p` copies of one chain box and `k * q` copies of another equal at
  every `k`, from the equation of `p` copies with `q` copies.
-/

namespace ArchytasZX

open Finset

/-- `n` with its phase index read by `g`. -/
def Node.reph (g : ℕ → ℕ) (n : Node) : Node := { n with ph := g n.ph }

/-- `N` with its phase indices read by `g`. -/
def Net.reph (g : ℕ → ℕ) (N : Net) : Net := ⟨N.nodes.map (Node.reph g), N.int, N.bnd⟩

theorem val_reph (E E' : Env) (g : ℕ → ℕ) (σ : ℕ → ℕ) (n : Node) (hk : n.plainKind = true)
    (hd : E'.dimv n.dim = E.dimv n.dim) (hp : E'.phase (g n.ph) = E.phase n.ph) :
    val E' σ (n.reph g) = val E σ n := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  simp only at hd hp
  have hk4 : k = .Z ∨ k = .X ∨ k = .F ∨ k = .I := by
    cases k <;> simp [Node.plainKind] at hk ⊢
  rcases hk4 with rfl | rfl | rfl | rfl <;> simp only [Node.reph, val, hd, hp] <;>
    (generalize List.map σ os = a; generalize List.map σ is = b
     rcases a with _ | ⟨o, _ | ⟨o', a⟩⟩ <;> rcases b with _ | ⟨i, _ | ⟨i', b⟩⟩ <;> rfl)

/-- An equation over Z, X, F and identity nodes of dimension index `0` holds in every
environment reading the phase index `g i` as `i`. -/
theorem Equal.reph {E E' : Env} (g : ℕ → ℕ) {s t : ℂ} {A B : Net} (h : Equal E s A t B)
    (hl : ∀ x, labDim E' x = labDim E x)
    (hk : (A.nodes ++ B.nodes).all (fun n => n.plainKind && n.dim == 0) = true)
    (hd : E'.dimv 0 = E.dimv 0) (P : ℕ)
    (hP : (A.nodes ++ B.nodes).all (fun n => decide (n.ph < P)) = true)
    (hp : ∀ i < P, E'.phase (g i) = E.phase i) : Equal E' s (A.reph g) t (B.reph g) := by
  have he : ∀ N : Net, (∀ n ∈ N.nodes, n ∈ A.nodes ++ B.nodes) →
      ∀ σ, eval E' (N.reph g) σ = eval E N σ := by
    intro N hN σ
    unfold eval
    rw [show labDim E' = labDim E from funext hl]
    congr 1
    funext τ
    unfold prodVal
    simp only [Net.reph, List.map_map]
    congr 1
    refine List.map_congr_left fun n hm => ?_
    have h1 := List.all_eq_true.1 hk n (hN n hm)
    have h2 := List.all_eq_true.1 hP n (hN n hm)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
    exact val_reph E E' g τ n h1.1 (by rw [h1.2]; exact hd) (hp _ h2)
  refine ⟨h.1, fun σ hσ => ?_⟩
  rw [he A (fun n hm => List.mem_append_left _ hm), he B (fun n hm => List.mem_append_right _ hm)]
  exact h.2 σ fun l hm => by rw [← hl l]; exact hσ l hm

/-- `famNet` with copy `j` the network `cp j`. -/
def famX (W : ℕ) (u : List ℕ) (tl : Net) (cp : ℕ → Net) (hd : Net) (bd : List ℕ) (k : ℕ) : Net :=
  ⟨tl.nodes ++ (List.range k).flatMap (fun j => ((cp j).mapL (sh W j)).nodes) ++
      (hd.mapL (sh W k)).nodes,
    tl.int ++ u.filter (· ∉ bd) ++
      (List.range k).flatMap (fun j => (cp j).int.map (sh W j) ++ u.map (sh W (j + 1))) ++
      hd.int,
    bd⟩

theorem famX_const (W : ℕ) (u : List ℕ) (tl cp hd : Net) (bd : List ℕ) (k : ℕ) :
    famX W u tl (fun _ => cp) hd bd k = famNet W u tl cp hd bd k := rfl

/-- A copy open on `u` and `u` one level up. -/
def cellNet (W : ℕ) (u : List ℕ) (cp : Net) : Net := ⟨cp.nodes, cp.int, u ++ u.map (· + W)⟩

section fam

variable {W : ℕ} {u : List ℕ} {tl hd : Net} {bd : List ℕ}

theorem sh_up {x : ℕ} (h : W ≤ x) (m : ℕ) : sh W m (x + W) = sh W (m + 1) x := by
  rw [sh_ge (by omega), sh_ge h]; ring

/-- A label of the family's nodes off copy `m` is no summed label of copy `m`. -/
theorem famX_off {c : ℕ → Net} (h : ∀ j, famOK W u tl (c j) hd bd = true) (k m x y : ℕ) (hm : m < k)
    {d : Net} (hd' : famOK W u tl d hd bd = true) (hy : y ∈ d.int)
    (hx : x ∈ labelsOf tl.nodes ∨ (∃ j, j ≠ m ∧ ∃ z ∈ labelsOf (c j).nodes, x = sh W j z) ∨
      ∃ z ∈ labelsOf hd.nodes, x = sh W k z) : x ≠ sh W m y := by
  obtain ⟨hu, -, -, hhl, -, htl, -⟩ := famOK_spec (h 0)
  obtain ⟨-, hdi, -⟩ := famOK_spec hd'
  obtain ⟨y1, y2, y3⟩ := hdi y hy
  rw [sh_ge y1]
  rcases hx with hx | ⟨j, hj, z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · intro he
    rcases (htl x (List.mem_append_left _ hx)).1 with hxu | hxw
    · have := lev_eq (j := 0) (m := m) (hu x hxu) ⟨y1, y2⟩ (by rw [← he]; ring)
      exact y3 (this.2 ▸ hxu)
    · omega
  · intro he
    obtain ⟨-, hci, hcl, -⟩ := famOK_spec (h j)
    rcases hcl z hz with hzu | hzw | hzc
    · obtain ⟨z1, z2⟩ := hu z hzu
      rw [sh_ge z1] at he
      exact hj (lev_eq ⟨z1, z2⟩ ⟨y1, y2⟩ he).1
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hzw
      obtain ⟨v1, v2⟩ := hu v hv
      rw [sh_up v1, sh_ge v1] at he
      exact y3 ((lev_eq ⟨v1, v2⟩ ⟨y1, y2⟩ he).2 ▸ hv)
    · obtain ⟨z1, z2, -⟩ := hci z hzc
      rw [sh_ge z1] at he
      exact hj (lev_eq ⟨z1, z2⟩ ⟨y1, y2⟩ he).1
  · intro he
    rcases hhl z hz with hzu | hzw
    · obtain ⟨z1, z2⟩ := hu z hzu
      rw [sh_ge z1] at he
      have := (lev_eq ⟨z1, z2⟩ ⟨y1, y2⟩ he).1
      omega
    · rw [sh_lt hzw] at he; omega

theorem labels_mapL (f : ℕ → ℕ) (N : Net) :
    labelsOf (N.mapL f).nodes = (labelsOf N.nodes).map f := by
  simp only [labelsOf, Net.mapL, List.flatMap_map, List.map_flatMap]
  congr 1
  funext n
  simp [Node.labels, Node.rename]

/-- Copy `m` of a family exchanged for an equal one. -/
theorem famX_swap (E : Env) (hD : ∀ x y, labDim E x = labDim E y) {c c' : ℕ → Net} {k m : ℕ}
    (h : ∀ j, famOK W u tl (c j) hd bd = true) (h' : famOK W u tl (c' m) hd bd = true)
    (hm : m < k) (he : ∀ j, j ≠ m → c j = c' j) {a b : ℂ}
    (hc : Equal E a (cellNet W u (c m)) b (cellNet W u (c' m))) :
    Equal E a (famX W u tl c hd bd k) b (famX W u tl c' hd bd k) := by
  obtain ⟨hu, -⟩ := famOK_spec (h 0)
  obtain ⟨R, hRd⟩ : ∃ R, R = (List.range k).filter (· ≠ m) := ⟨_, rfl⟩
  have hR : (List.range k).Perm (m :: R) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range ?_).2 fun x => ?_
    · exact List.nodup_cons.2 ⟨by simp [hRd], hRd ▸ List.nodup_range.filter _⟩
    · simp only [hRd, List.mem_range, List.mem_cons, List.mem_filter, decide_eq_true_eq]
      by_cases hx : x = m
      · subst hx; simp [hm]
      · simp [hx]
  have hmem : ∀ j ∈ R, j ≠ m := fun j hj => by
    rw [hRd] at hj; simpa using (List.mem_filter.1 hj).2
  obtain ⟨C, hCd⟩ : ∃ C, C = tl.nodes ++ R.flatMap (fun j => ((c j).mapL (sh W j)).nodes) ++
    (hd.mapL (sh W k)).nodes := ⟨_, rfl⟩
  obtain ⟨iC, hiC⟩ : ∃ iC, iC = tl.int ++ u.filter (· ∉ bd) ++
    R.flatMap (fun j => (c j).int.map (sh W j) ++ u.map (sh W (j + 1))) ++ hd.int ++
      u.map (sh W (m + 1)) := ⟨_, rfl⟩
  have key : ∀ d : ℕ → Net, (∀ j, j ≠ m → c j = d j) →
      (C ++ ((d m).mapL (sh W m)).nodes).Perm (famX W u tl d hd bd k).nodes ∧
      (iC ++ (d m).int.map (sh W m)).Perm (famX W u tl d hd bd k).int := by
    intro d hdj
    have e1 : R.flatMap (fun j => ((c j).mapL (sh W j)).nodes) =
        R.flatMap (fun j => ((d j).mapL (sh W j)).nodes) :=
      List.flatMap_congr fun j hj => by rw [hdj j (hmem j hj)]
    have e2 : R.flatMap (fun j => (c j).int.map (sh W j) ++ u.map (sh W (j + 1))) =
        R.flatMap (fun j => (d j).int.map (sh W j) ++ u.map (sh W (j + 1))) :=
      List.flatMap_congr fun j hj => by rw [hdj j (hmem j hj)]
    constructor
    · have p := hR.flatMap_right (fun j => ((d j).mapL (sh W j)).nodes)
      rw [List.flatMap_cons] at p
      simp only [hCd, famX, e1]
      refine List.Perm.trans ?_ ((p.symm.append_left tl.nodes).append_right _)
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      abel
    · have p := hR.flatMap_right
        (fun j => (d j).int.map (sh W j) ++ u.map (sh W (j + 1)))
      rw [List.flatMap_cons] at p
      simp only [hiC, famX, e2]
      refine List.Perm.trans ?_ ((p.symm.append_left (tl.int ++ u.filter (· ∉ bd))).append_right _)
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      abel
  have hctx : ∀ x ∈ labelsOf C, x ∈ labelsOf tl.nodes ∨
      (∃ j, j ≠ m ∧ ∃ z ∈ labelsOf (c j).nodes, x = sh W j z) ∨
      ∃ z ∈ labelsOf hd.nodes, x = sh W k z := by
    intro x hx
    simp only [hCd, labelsOf, List.flatMap_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, hj, hn⟩ := List.mem_flatMap.1 hn
      have hx' : x ∈ labelsOf ((c j).mapL (sh W j)).nodes := List.mem_flatMap.2 ⟨n, hn, hx⟩
      rw [labels_mapL] at hx'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx'
      exact Or.inr (Or.inl ⟨j, hmem j hj, z, hz, rfl⟩)
    · have hx' : x ∈ labelsOf (hd.mapL (sh W k)).nodes := hx
      rw [labels_mapL] at hx'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx'
      exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
  have hk := Equal.toLocal E _ _ (Equal.mapL E (sh W m) (sh_inj W m) (fun x => hD _ _) hc)
  have hp := plug E C _ _ iC _ _ bd _ a b hk
    (fun x hx hi => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      exact famX_off h k m _ y hm (h m) hy (hctx _ hx) rfl)
    (fun x hx hi => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      exact famX_off h k m _ y hm h' hy (hctx _ hx) rfl)
    (fun x hx => by
      simp only [cellNet, Net.mapL, List.map_append, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [sh_zero]
          by_cases hb : v ∈ bd
          · exact Or.inr hb
          · left; simp [hiC, hv, hb]
        · left
          obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
          have hi : i ∈ R := hRd ▸ List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp⟩
          simp only [hiC, List.mem_append]
          refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, hi, ?_⟩)))
          exact List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        left
        rw [sh_up (hu v hv).1, hiC]
        exact List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩))
  obtain ⟨n1, i1⟩ := key c fun _ _ => rfl
  obtain ⟨n2, i2⟩ := key c' he
  exact (hp.reorderL E (A' := famX W u tl c hd bd k) n1 i1 (List.Perm.refl _)).reorder E
    (B' := famX W u tl c' hd bd k) n2 i2 (List.Perm.refl _)

/-- Every copy of a family exchanged for an equal one. -/
theorem famX_cells (E : Env) (hD : ∀ x y, labDim E x = labDim E y) {c c' : ℕ → Net}
    (h : ∀ j, famOK W u tl (c j) hd bd = true) (h' : ∀ j, famOK W u tl (c' j) hd bd = true)
    (a b : ℕ → ℂ) (hc : ∀ j, Equal E (a j) (cellNet W u (c j)) (b j) (cellNet W u (c' j)))
    (k : ℕ) : Equal E (∏ j ∈ range k, a j) (famX W u tl c hd bd k) (∏ j ∈ range k, b j)
      (famX W u tl c' hd bd k) := by
  have key : ∀ m ≤ k, Equal E (∏ j ∈ range m, a j) (famX W u tl c hd bd k)
      (∏ j ∈ range m, b j) (famX W u tl (fun j => if j < m then c' j else c j) hd bd k) := by
    intro m
    induction m with
    | zero => intro _; simpa using Equal.refl E 1 (famX W u tl c hd bd k)
    | succ m ih =>
      intro hm
      rw [prod_range_succ, prod_range_succ]
      refine (ih (by omega)).mul_trans (famX_swap E hD (m := m) (fun j => ?_) ?_ (by omega) ?_ ?_)
      · split_ifs
        · exact h' j
        · exact h j
      · simpa using h' m
      · intro j hj
        by_cases hl : j < m
        · simp [hl, Nat.lt_succ_of_lt hl]
        · have : ¬ j < m + 1 := by omega
          simp [hl, this]
      · simpa using hc m
  have e := key k le_rfl
  refine e.reorder E ?_ ?_ (List.Perm.refl _) <;> apply List.Perm.of_eq
  · simp only [famX]
    congr 2
    exact List.flatMap_congr fun j hj => by simp [List.mem_range.1 hj]
  · simp only [famX]
    congr 2
    exact List.flatMap_congr fun j hj => by simp [List.mem_range.1 hj]

/-- `k * p` numbers as `k` blocks of `p`. -/
theorem range_mul_flatMap {α : Type} (p : ℕ) (f : ℕ → List α) (k : ℕ) :
    (List.range (k * p)).flatMap f =
      (List.range k).flatMap fun q => (List.range p).flatMap fun r => f (q * p + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

theorem sh_group {p : ℕ} (hp : 0 < p) (q r x : ℕ) :
    sh W (p - 1) (sh W (q * p + r) x) = sh (p * W) q (sh W (p - 1 + r) x) := by
  rcases Nat.lt_or_ge x W with hx | hx
  · have : W ≤ p * W := Nat.le_mul_of_pos_left W hp
    rw [sh_lt hx, sh_lt hx, sh_lt hx, sh_lt (by omega)]
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [sh_ge hx, sh_ge hx, sh_ge (by omega),
      sh_ge (by nlinarith [Nat.zero_le (r * W)])]
    ring

/-- Block `q` of `p` copies at the stride `p W`. -/
def grpNet (W : ℕ) (u : List ℕ) (cp : ℕ → Net) (p q : ℕ) : Net :=
  ⟨(List.range p).flatMap (fun r => ((cp (q * p + r)).mapL (sh W (p - 1 + r))).nodes),
    (List.range p).flatMap (fun r => (cp (q * p + r)).int.map (sh W (p - 1 + r))) ++
      (List.range (p - 1)).flatMap (fun r => u.map (sh W (p + r))), []⟩

/-- Every leg of the tail and the head lies on a link, a summed label or the boundary. -/
def famCl (u : List ℕ) (tl hd : Net) (bd : List ℕ) : Bool :=
  (labelsOf tl.nodes).all (fun x => decide (x ∈ tl.int ∨ x ∈ u ∨ x ∈ bd)) &&
    (labelsOf hd.nodes).all fun x => decide (x ∈ hd.int ∨ x ∈ u ∨ x ∈ bd)

/-- Every label of the family is summed or on the boundary. -/
theorem famX_closed {c : ℕ → Net} (h : ∀ j, famOK W u tl (c j) hd bd = true)
    (hcl : famCl u tl hd bd = true) (hbd : ∀ x ∈ bd, x < W) (k : ℕ) :
    ∀ x ∈ labelsOf (famX W u tl c hd bd k).nodes,
      x ∈ (famX W u tl c hd bd k).int ∨ x ∈ (famX W u tl c hd bd k).bnd := by
  obtain ⟨hu, -, -, -, hhb, -, -⟩ := famOK_spec (h 0)
  simp only [famCl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcl
  have lev : ∀ v ∈ u, ∀ j ≤ k, sh W j v ∈ (famX W u tl c hd bd k).int ∨ sh W j v ∈ bd := by
    intro v hv j hj
    rcases j with _ | j
    · rw [sh_zero]
      by_cases hb : v ∈ bd
      · exact Or.inr hb
      · left; simp [famX, hv, hb]
    · left
      simp only [famX, List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega),
        List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)⟩))
  intro x hx
  simp only [famX, labelsOf, List.flatMap_append, List.mem_append] at hx
  show _ ∨ x ∈ bd
  rcases hx with (hx | hx) | hx
  · rcases hcl.1 x hx with h1 | h1 | h1
    · left; simp [famX, h1]
    · have := lev x h1 0 (Nat.zero_le _); rwa [sh_zero] at this
    · exact Or.inr h1
  · obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hn⟩ := List.mem_flatMap.1 hn
    have hx' : x ∈ labelsOf ((c j).mapL (sh W j)).nodes := List.mem_flatMap.2 ⟨n, hn, hx⟩
    rw [labels_mapL] at hx'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx'
    have hjk := List.mem_range.1 hj
    obtain ⟨-, -, hcc, -⟩ := famOK_spec (h j)
    rcases hcc z hz with h1 | h1 | h1
    · exact lev z h1 j hjk.le
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
      rw [sh_up (hu v hv).1]
      exact lev v hv (j + 1) hjk
    · left
      simp only [famX, List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, hj,
        List.mem_append_left _ (List.mem_map.2 ⟨z, h1, rfl⟩)⟩))
  · have hx' : x ∈ labelsOf (hd.mapL (sh W k)).nodes := hx
    rw [labels_mapL] at hx'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx'
    rcases hcl.2 z hz with h1 | h1 | h1
    · rw [sh_lt (hhb z (List.mem_append_left _ h1))]
      left; simp [famX, h1]
    · exact lev z h1 k le_rfl
    · rw [sh_lt (hbd z h1)]; exact Or.inr h1

/-- `k * p` copies are `k` blocks of `p` copies at the stride `p W`. -/
theorem famX_group (E : Env) (hD : ∀ x y, labDim E x = labDim E y) {c : ℕ → Net}
    (h : ∀ j, famOK W u tl (c j) hd bd = true) (hcl : famCl u tl hd bd = true)
    (hbd : ∀ x ∈ bd, x < W) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Equal E 1 (famX W u tl c hd bd (k * p)) 1
      (famX (p * W) (u.map (sh W (p - 1))) (tl.mapL (sh W (p - 1))) (grpNet W u c p)
        (hd.mapL (sh W (p - 1))) bd k) := by
  obtain ⟨hu, -⟩ := famOK_spec (h 0)
  have h0 := Equal.mapL2 E id (sh W (p - 1)) Function.injective_id (sh_inj W _) (fun _ => rfl)
    (fun _ => hD _ _) (Equal.refl E 1 (famX W u tl c hd bd (k * p)))
    (fun x hx => (sh_lt (hbd x hx)).symm) (famX_closed h hcl hbd _)
  rw [mapL_id] at h0
  have hg : ∀ q r, sh W (p - 1) ∘ sh W (q * p + r) = sh (p * W) q ∘ sh W (p - 1 + r) :=
    fun q r => funext (sh_group hp q r)
  have hW : ∀ v ∈ u, W ≤ v := fun v hv => (hu v hv).1
  refine h0.reorder E ?_ ?_ ?_
  · apply List.Perm.of_eq
    have hk := hg k 0
    simp only [Nat.add_zero] at hk
    simp only [famX, Net.mapL, List.map_append, List.map_flatMap, range_mul_flatMap, grpNet,
      List.map_map]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) ?_
    · refine List.flatMap_congr fun q _ => List.flatMap_congr fun r _ => ?_
      refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp_apply, rename_rename]
      rw [hg q r]
    · refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp_apply, rename_rename]
      rw [hk]
  · simp only [famX, Net.mapL, List.map_append, List.map_flatMap, range_mul_flatMap, grpNet,
      List.map_map]
    refine ((List.Perm.of_eq ?_).append ?_).append (List.Perm.refl _)
    · congr 1
      rw [List.filter_eq_self.2 fun v hv => ?_, List.filter_eq_self.2 fun v hv => ?_]
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
        rw [sh_ge (hW w hw)]
        simp only [decide_eq_true_eq]
        intro hb
        have h1 := hbd _ hb
        have h2 := hW w hw
        have := Nat.zero_le ((p - 1) * W)
        omega
      · simp only [decide_eq_true_eq]
        intro hb
        have h1 := hbd _ hb
        have h2 := hW v hv
        omega
    · refine List.Perm.flatMap_left _ fun q _ => ?_
      refine (Diagram.flatMap_append_perm _ _ _).trans ?_
      rw [List.append_assoc]
      refine List.Perm.append (List.Perm.of_eq ?_) ?_
      · exact List.flatMap_congr fun r _ => by rw [hg q r]
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [List.range_succ, List.flatMap_append]
        refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.of_eq ?_)
        · refine List.flatMap_congr fun r _ => ?_
          have := hg q (r + 1)
          rw [show q * (p' + 1) + r + 1 = q * (p' + 1) + (r + 1) by ring, this,
            show p' + 1 - 1 + (r + 1) = p' + 1 + r by omega]
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have := hg (q + 1) 0
          simp only [Nat.add_zero] at this
          rw [show q * (p' + 1) + p' + 1 = (q + 1) * (p' + 1) by ring, this]
  · refine List.Perm.of_eq ((List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _))
    exact sh_lt (hbd x hx)

/-- `fam_stepR` with the head scaled too. -/
theorem fam_stepRS (E : Env) (hD : ∀ x y, labDim E x = labDim E y) {cp : Net}
    (h : famOK W u tl cp hd bd = true) (p : ℕ) (r s : ℂ)
    (h0 : Equal E r (blkNet W u cp hd p) s (headNet u hd)) (k : ℕ) :
    Equal E r (famNet W u tl cp hd bd (k + p)) s (famNet W u tl cp hd bd k) := by
  obtain ⟨hu, -, -, -, -, -, hbd⟩ := famOK_spec h
  have hk := Equal.mapL E (sh W k) (sh_inj W k) (fun x => hD _ _) h0
  rw [blk_mapL h k p, head_mapL h k] at hk
  rw [famNet_add]
  refine plug E _ _ _ _ _ _ bd _ r s (Equal.toLocal E _ _ hk) (fun x hx => ctx_off_blk h k p x hx)
    (fun x hx => ctx_off_head h k x hx) fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    cases k with
    | zero =>
      rw [sh_zero]
      by_cases hb : v ∈ bd
      · exact Or.inr hb
      · left; simp [hv, hb]
    | succ k =>
      left
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨k, by omega, Or.inr ⟨v, hv, rfl⟩⟩
  · exact Or.inr (hbd x hx)

end fam

namespace Diagram

/-- `DEqual` read from the right. -/
theorem DEqual_symm {E : Env} {s t : ℂ} {A B : Diagram} (h : DEqual E s A t B) :
    DEqual E t B s A := by
  refine ⟨h.1.symm, fun σ hσ => (h.2 σ ?_).symm⟩
  have hl : A.bnd.length = B.bnd.length := by simpa [bdims] using congrArg List.length h.1
  intro i hi
  rw [h.1]
  exact hσ i (hl ▸ hi)

/-- The network of `meet_diagrams` at `k * p + r` copies. -/
theorem meet_chFam {D : Diagram} {c : DChain} {W : ℕ} (p r : ℕ) {E : Env}
    (hD : ∀ x y, labDim E x = labDim E y)
    (hf : famOK W (chU c W) (D.chTl c W) (D.chCp c W) (D.chHdN c W)
      (List.range D.bnd.length) = true) {ra rb a b : ℂ} {G : Net}
    (st : Equal E ra (blkNet W (chU c W) (D.chCp c W) (D.chHdN c W) p) rb
      (headNet (chU c W) (D.chHdN c W)))
    (b0 : Equal E a (D.chFam c W r) b G) (k : ℕ) :
    Equal E (a * ra ^ k) (D.chFam c W (k * p + r)) (b * rb ^ k) G := by
  induction k with
  | zero => simpa using b0
  | succ k ih =>
    have hst : Equal E ra (D.chFam c W ((k + 1) * p + r)) rb (D.chFam c W (k * p + r)) := by
      rw [show (k + 1) * p + r = k * p + r + p by ring]
      exact fam_stepRS E hD hf p ra rb st (k * p + r)
    exact (hst.mul_trans ih).congr_scalar (by ring) (by ring)

/-- A chain box whose head takes back a block of `p` copies, and that equals the box-free `G` at
`r` copies, equals `G` at `k * p + r` copies for every `k`, the scalars growing by `ra` and `rb`
per block. -/
theorem meet_diagrams {D G : Diagram} {c : DChain} {W : ℕ} (p r : ℕ) (h : ChainFamOK D c W)
    {es : List (Port × Port)} (hs : D.heldOK c es = true) (zD : D.legsZero) (zG : G.legsZero)
    (pG : G.portsOK) (hm : G.bnd.length = D.bnd.length) {E : Env}
    (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) {o : ℕ}
    (ho : D.bnd.length ≤ o)
    (hf : famOK W (chU c W) (D.chTl c W) (D.chCp c W) (D.chHdN c W)
      (List.range D.bnd.length) = true) {ra rb a b : ℂ}
    (st : Equal E ra (blkNet W (chU c W) (D.chCp c W) (D.chHdN c W) p) rb
      (headNet (chU c W) (D.chHdN c W)))
    (b0 : Equal E a (D.chFam c W r) b (G.toNet o)) (k : ℕ) :
    DEqual E (a * ra ^ k) ((D.expandChain c (k * p + r)).dropEnds es) (b * rb ^ k) G := by
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  have hk := meet_chFam p r hD hf st b0
  obtain ⟨pA, lA, nA⟩ := dropEnds_toNet h hs E (fun x => hE x 0) hφ (k * p + r) o ho
  have e := (expand_chFam h E hD o ho (k * p + r)).mul_trans (hk k)
  have e' := (nA.symm.mul_trans e).congr_scalar (by ring : _ = a * ra ^ k)
    (by ring : _ = b * rb ^ k)
  exact DEqual_of_toNet hE (legsZero_dropEnds es (legsZero_expandChain zD c (k * p + r))) zG
    (by rw [lA, hm]) (by rw [lA]; exact ho) pA pG e'

/-- `k * p` copies of one chain box equal `k * q` copies of another at every `k`, from the
equation of `p` copies with `q` copies, the tails and heads alike up to order. -/
theorem regroup_diagrams {DA DB : Diagram} {cA cB : DChain} {WA WB V p q : ℕ}
    (hA : ChainFamOK DA cA WA) (hB : ChainFamOK DB cB WB) {eA eB : List (Port × Port)}
    (sA : DA.heldOK cA eA = true) (sB : DB.heldOK cB eB = true) (zA : DA.legsZero)
    (zB : DB.legsZero) (hm : DB.bnd.length = DA.bnd.length) (hp : 0 < p) (hq : 0 < q)
    (hVA : p * WA = V) (hVB : q * WB = V) {E : Env}
    (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) {o : ℕ}
    (ho : DA.bnd.length ≤ o)
    (fA : famOK WA (chU cA WA) (DA.chTl cA WA) (DA.chCp cA WA) (DA.chHdN cA WA)
      (List.range DA.bnd.length) = true)
    (fB : famOK WB (chU cB WB) (DB.chTl cB WB) (DB.chCp cB WB) (DB.chHdN cB WB)
      (List.range DA.bnd.length) = true)
    (gA : famCl (chU cA WA) (DA.chTl cA WA) (DA.chHdN cA WA) (List.range DA.bnd.length) = true)
    (gB : famCl (chU cB WB) (DB.chTl cB WB) (DB.chHdN cB WB) (List.range DA.bnd.length) = true)
    (hu : (chU cB WB).map (sh WB (q - 1)) = (chU cA WA).map (sh WA (p - 1)))
    (tN : (((DA.chTl cA WA).mapL (sh WA (p - 1))).nodes.isPerm
      ((DB.chTl cB WB).mapL (sh WB (q - 1))).nodes) = true)
    (tI : (((DA.chTl cA WA).mapL (sh WA (p - 1))).int.isPerm
      ((DB.chTl cB WB).mapL (sh WB (q - 1))).int) = true)
    (hN : (((DA.chHdN cA WA).mapL (sh WA (p - 1))).nodes.isPerm
      ((DB.chHdN cB WB).mapL (sh WB (q - 1))).nodes) = true)
    (hI : (((DA.chHdN cA WA).mapL (sh WA (p - 1))).int.isPerm
      ((DB.chHdN cB WB).mapL (sh WB (q - 1))).int) = true)
    (kA : famOK V ((chU cA WA).map (sh WA (p - 1))) ((DA.chTl cA WA).mapL (sh WA (p - 1)))
      (grpNet WA (chU cA WA) (fun _ => DA.chCp cA WA) p 0) ((DA.chHdN cA WA).mapL (sh WA (p - 1)))
      (List.range DA.bnd.length) = true)
    (kB : famOK V ((chU cA WA).map (sh WA (p - 1))) ((DA.chTl cA WA).mapL (sh WA (p - 1)))
      (grpNet WB (chU cB WB) (fun _ => DB.chCp cB WB) q 0) ((DA.chHdN cA WA).mapL (sh WA (p - 1)))
      (List.range DA.bnd.length) = true) {a r s : ℂ}
    (st : Equal E r (cellNet V ((chU cA WA).map (sh WA (p - 1)))
        (grpNet WA (chU cA WA) (fun _ => DA.chCp cA WA) p 0)) s
      (cellNet V ((chU cA WA).map (sh WA (p - 1)))
        (grpNet WB (chU cB WB) (fun _ => DB.chCp cB WB) q 0))) (k : ℕ) :
    DEqual E (a * r ^ k) ((DA.expandChain cA (k * p)).dropEnds eA) (a * s ^ k)
      ((DB.expandChain cB (k * q)).dropEnds eB) := by
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  have wA := hA.wOK
  have wB := hB.wOK
  have e1 := famX_group E hD (c := fun _ => DA.chCp cA WA) (fun _ => fA) gA
    (fun x hx => by have := List.mem_range.1 hx; omega) hp k
  have e2 := famX_group E hD (c := fun _ => DB.chCp cB WB) (fun _ => fB) gB
    (fun x hx => by have := List.mem_range.1 hx; omega) hq k
  have e3 := famX_cells E hD (c := grpNet WA (chU cA WA) (fun _ => DA.chCp cA WA) p)
    (c' := grpNet WB (chU cB WB) (fun _ => DB.chCp cB WB) q) (fun _ => kA) (fun _ => kB)
    (fun _ => r) (fun _ => s) (fun _ => st) k
  rw [hVA] at e1
  rw [hVB, hu] at e2
  have e4 := e2.reorder E (B' := famX V ((chU cA WA).map (sh WA (p - 1)))
      ((DA.chTl cA WA).mapL (sh WA (p - 1))) (grpNet WB (chU cB WB) (fun _ => DB.chCp cB WB) q)
      ((DA.chHdN cA WA).mapL (sh WA (p - 1))) (List.range DA.bnd.length) k)
    (((List.isPerm_iff.1 tN).symm.append_right _).append
      ((List.isPerm_iff.1 hN).symm.map _))
    ((((List.isPerm_iff.1 tI).symm.append_right _).append_right _).append
      (List.isPerm_iff.1 hI).symm) (List.Perm.refl _)
  have xA := expand_chFam hA E hD o ho (k * p)
  have xB := expand_chFam hB E hD o (by rw [hm]; exact ho) (k * q)
  rw [show DB.chFam cB WB (k * q) = famX WB (chU cB WB) (DB.chTl cB WB) (fun _ => DB.chCp cB WB)
    (DB.chHdN cB WB) (List.range DA.bnd.length) (k * q) by simp only [chFam, famX_const, hm]] at xB
  simp only [prod_const, card_range] at e3
  have e := ((((xA.mul_trans e1).mul_trans e3).mul_trans e4.symm).mul_trans xB.symm)
  have e' : Equal E (a * r ^ k) ((DA.expandChain cA (k * p)).toNet o) (a * s ^ k)
      ((DB.expandChain cB (k * q)).toNet o) := by
    refine ⟨e.1, fun σ hσ => ?_⟩
    have := e.2 σ hσ
    simp only [one_mul, mul_one] at this
    rw [mul_assoc, this, mul_assoc]
  obtain ⟨pA, lA, nA⟩ := dropEnds_toNet hA sA E (fun x => hE x 0) hφ (k * p) o ho
  obtain ⟨pB, lB, nB⟩ := dropEnds_toNet hB sB E (fun x => hE x 0) hφ (k * q) o (hm ▸ ho)
  exact DEqual_of_toNet hE (legsZero_dropEnds eA (legsZero_expandChain zA cA (k * p)))
    (legsZero_dropEnds eB (legsZero_expandChain zB cB (k * q))) (by rw [lA, lB, hm])
    (by rw [lA]; exact ho) pA pB (e'.close nA nB)

end Diagram

end ArchytasZX
