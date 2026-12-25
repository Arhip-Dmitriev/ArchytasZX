/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamExpandEq
import ArchytasZX.ChainForm
import ArchytasZX.FamDiagram

/-!
# The expansion of a flat boxed diagram

`FlatD B`: every box of `B` is a parentless node box, the boxes disjoint, no wire between a box and
a node outside it, every boundary leg on a boxed node, at most one output and one input per box.

`St I S n B rest`: `B` with every node `x` of `S` replaced by `n` copies of ids `I x j`, wires and
boundary legs copied with it, the boxes `rest` left. `expandK_flat`: for `FlatD B` the expansion in key
order is `St I S n B []` with `S` the boxed nodes and `I` injective, away from the other ids (`IdOK`).
-/

namespace ArchytasZX

namespace Diagram

open List

/-- The node `x` in one of the boxes `bs`. -/
def inBoxes (bs : List DBox) (x : ℕ) : Bool := bs.any fun b => decide (x ∈ b.nodes)

/-- A diagram of disjoint parentless node boxes, wires inside a box or outside all of them, the
boundary on boxed nodes, one output and one input per box at most. -/
structure FlatD (B : Diagram) : Prop where
  ids : (B.nodes.map (·.id)).Nodup
  par : ∀ b ∈ B.boxes, b.parent = none
  ports : ∀ b ∈ B.boxes, b.ports = []
  ne : ∀ b ∈ B.boxes, b.nodes ≠ []
  sub : ∀ b ∈ B.boxes, ∀ x ∈ b.nodes, x ∈ B.nodes.map (·.id)
  incr : B.boxes.Pairwise fun b c => b.id < c.id
  disj : B.boxes.Pairwise fun b c => ∀ x ∈ b.nodes, x ∉ c.nodes
  wire : ∀ w ∈ B.wires, ∀ b ∈ B.boxes, (w.1.node ∈ b.nodes ↔ w.2.node ∈ b.nodes)
  outs1 : ∀ b ∈ B.boxes, (B.outs.filter (inS b)).length ≤ 1
  ins1 : ∀ b ∈ B.boxes, (B.ins.filter (inS b)).length ≤ 1
  chain : ∀ p ∈ B.bnd, B.legChain p = [0]
  key : ∀ i < B.bnd.length, B.keySig.getD i ([], []) = ([], [0])
  bnd_in : ∀ p ∈ B.bnd, inBoxes B.boxes p.node = true
  bnd_nd : B.bnd.Nodup

/-- Copy `j` of the leg `p` under the ids `I`. -/
def cpP (I : ℕ → ℕ → ℕ) (p : Port) (j : ℕ) : Port := ⟨I p.node j, p.out, p.pos⟩

/-- The legs `p` becomes. -/
def im (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (n : ℕ) (p : Port) : List Port :=
  if S p.node then (range n).map (cpP I p) else [p]

/-- `B` with the nodes of `S` copied `n` times under the ids `I`, boxes `rest` left. -/
def St (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (n : ℕ) (B : Diagram) (rest : List DBox) : Diagram :=
  { nodes := B.nodes.flatMap fun x =>
      if S x.id then (range n).map fun j => { x with id := I x.id j } else [x],
    wires := B.wires.flatMap fun w =>
      if S w.1.node then (range n).map fun j => (cpP I w.1 j, cpP I w.2 j) else [w],
    outs := B.outs.flatMap (im I S n), ins := B.ins.flatMap (im I S n), boxes := rest }

/-- Copy ids distinct from each other and from the ids of the nodes outside `S`. -/
structure IdOK (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (n : ℕ) (B : Diagram) : Prop where
  inj : ∀ x y j k, S x → S y → j < n → k < n → I x j = I y k → x = y ∧ j = k
  off : ∀ x j, S x → j < n → ∀ y ∈ B.nodes.map (·.id), S y = false → I x j ≠ y

variable {B : Diagram} {I : ℕ → ℕ → ℕ} {S : ℕ → Bool} {n : ℕ}

theorem pick_head {D : Diagram} {b : DBox} {rest : List DBox} (hD : D.boxes = b :: rest)
    (hp : ∀ c ∈ D.boxes, c.parent = none) (hi : ∀ c ∈ rest, b.id < c.id) : D.pick = some b := by
  have hl : D.boxes.filter (fun b => !D.boxes.any (·.parent = some b.id)) = b :: rest := by
    rw [List.filter_eq_self.2, hD]
    intro c _
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    intro e he
    rw [hp e he]; simp
  unfold pick
  rw [hl, List.foldr_cons]
  cases h : rest.foldr (fun b acc => match acc with
      | none => some b
      | some c => if b.id < c.id then some b else some c) none with
  | none => rfl
  | some c => simp only [hi c (foldr_pick_mem rest h), ite_true]

theorem fresh_gt (D : Diagram) {x : ℕ} (h : x ∈ D.nodes.map (·.id)) : x < D.fresh := lt_fresh D h

/-- The ids after the box `c` is copied. -/
def nextI (I : ℕ → ℕ → ℕ) (D : Diagram) (c : DBox) (x j : ℕ) : ℕ :=
  if x ∈ c.nodes then D.cpId c j x else I x j

/-- The copied nodes after the box `c` is copied. -/
def nextS (S : ℕ → Bool) (c : DBox) (x : ℕ) : Bool := S x || decide (x ∈ c.nodes)

/-- What a stage of the expansion satisfies before the box `c`. -/
structure StepOK (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (n : ℕ) (B : Diagram) (c : DBox)
    (rest : List DBox) : Prop where
  idok : IdOK I S n B
  sub : ∀ x, S x → x ∈ B.nodes.map (·.id)
  csub : ∀ x ∈ c.nodes, x ∈ B.nodes.map (·.id)
  cS : ∀ x ∈ c.nodes, S x = false
  wS : ∀ w ∈ B.wires, S w.1.node = S w.2.node
  wc : ∀ w ∈ B.wires, (w.1.node ∈ c.nodes ↔ w.2.node ∈ c.nodes)
  o1 : (B.outs.filter (inS c)).length ≤ 1
  i1 : (B.ins.filter (inS c)).length ≤ 1
  rid : ∀ d ∈ rest, d.id ≠ c.id
  rdis : ∀ d ∈ rest, ∀ x ∈ d.nodes, x ∉ c.nodes
  rne : ∀ d ∈ rest, d.nodes ≠ []
  rpt : ∀ d ∈ rest, d.ports = []

section step

variable {c : DBox} {rest : List DBox} (h : StepOK I S n B c rest)

include h

theorem StepOK.copy_out {x j : ℕ} (hx : S x) (hj : j < n) : I x j ∉ c.nodes := fun hm =>
  h.idok.off x j hx hj _ (h.csub _ hm) (h.cS _ hm) rfl

theorem StepOK.copy_inS {p : Port} {j : ℕ} (hx : S p.node) (hj : j < n) :
    inS c (cpP I p j) = false := by
  unfold inS cpP
  exact decide_eq_false (h.copy_out hx hj)

theorem StepOK.crossP (rest' : List DBox) (p : Port) : (St I S n B rest').crossP c p = false := by
  unfold Diagram.crossP
  rcases hp : inS c p with _ | _
  · simp only [Bool.not_false, Bool.true_and, List.any_eq_false]
    intro w hw
    simp only [St, List.mem_flatMap] at hw
    obtain ⟨v, hv, hw⟩ := hw
    have hs := h.wS v hv
    split_ifs at hw with hS
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hj := List.mem_range.1 hj
      have h1 : inS c (cpP I v.1 j) = false := h.copy_inS hS hj
      have h2 : inS c (cpP I v.2 j) = false := h.copy_inS (hs ▸ hS) hj
      simp [h1, h2]
    · rw [List.mem_singleton.1 hw]
      have hc := h.wc v hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
      refine ⟨fun e h' => ?_, fun e h' => ?_⟩
      · subst e
        have : inS c v.1 = true := by simpa [inS] using hc.2 (by simpa [inS] using h')
        rw [this] at hp; exact absurd hp (by simp)
      · subst e
        have : inS c v.2 = true := by simpa [inS] using hc.1 (by simpa [inS] using h')
        rw [this] at hp; exact absurd hp (by simp)
  · rfl

theorem StepOK.nimg_im (rest' : List DBox) (p : Port) :
    (im I S n p).flatMap ((St I S n B rest').nimg c n) =
      im (nextI I (St I S n B rest') c) (nextS S c) n p := by
  have hoff : ∀ q, inS c q = false → (St I S n B rest').nimg c n q = [q] := fun q hq => by
    have hc : (St I S n B rest').crossP c = fun _ => false := funext (h.crossP rest')
    simp [nimg, hq, hc, growImg, shiftPos]
  unfold im
  by_cases hS : S p.node
  · have h1 : p.node ∉ c.nodes := fun hm => by rw [h.cS _ hm] at hS; exact absurd hS (by simp)
    simp only [hS, ite_true, nextS, Bool.true_or, List.flatMap_map]
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    rw [hoff _ (h.copy_inS hS (List.mem_range.1 hj))]
    simp [cpP, nextI, h1]
  · simp only [hS, Bool.false_eq_true, ite_false, nextS, Bool.false_or, List.flatMap_singleton,
      decide_eq_true_eq]
    split_ifs with hc
    · simp only [nimg, inS, hc, decide_true, ite_true]
      refine List.map_congr_left fun j _ => ?_
      simp [cpP, nextI, hc]
    · exact hoff _ (by simpa [inS] using hc)

theorem StepOK.filter_im (refs : List Port) :
    (refs.flatMap (im I S n)).filter (inS c) = refs.filter (inS c) := by
  induction refs with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    unfold im
    by_cases hS : S p.node
    · have h1 : inS c p = false := by
        simp only [inS, decide_eq_false_iff_not]
        exact fun hm => by rw [h.cS _ hm] at hS; exact absurd hS (by simp)
      rw [if_pos hS, h1, List.filter_eq_nil_iff.2]
      · simp
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        simp [h.copy_inS hS (List.mem_range.1 hj)]
    · rw [if_neg hS]
      rcases hc : inS c p with _ | _ <;> simp [hc]

theorem spliceN_one (D : Diagram) (k : ℕ) (refs : List Port) (h1 : (refs.filter (inS c)).length ≤ 1) :
    D.spliceN c k refs = refs.flatMap (D.nimg c k) := by
  unfold spliceN
  simp only
  split_ifs with h0
  · rfl
  obtain ⟨p, hp⟩ : ∃ p, refs.filter (inS c) = [p] := by
    match hr : refs.filter (inS c), h0, h1 with
    | [], h0, _ => exact absurd rfl h0
    | [p], _, _ => exact ⟨p, rfl⟩
    | _ :: _ :: _, _, h1 => simp at h1
  clear h0 h1 h
  rw [hp]
  induction refs with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.filter_cons] at hp
    rcases hq : inS c q with _ | _
    · rw [hq] at hp
      simp only [Bool.false_eq_true, ite_false] at hp
      have := ih hp
      rw [List.findIdx_cons, hq]
      simp only [Bool.false_eq_true, ite_false, List.take_succ_cons, List.drop_succ_cons,
        List.flatMap_cons]
      rw [← this]
      simp only [List.append_assoc]
    · rw [hq] at hp
      simp only [ite_true, List.cons.injEq] at hp
      obtain ⟨rfl, hl⟩ := hp
      have hl' : l.filter (fun x => !inS c x) = l := List.filter_eq_self.2 fun x hx => by
        have := List.filter_eq_nil_iff.1 hl x hx
        simpa using this
      rw [List.findIdx_cons, hq]
      simp only [ite_true, List.take_zero, List.drop_zero, List.flatMap_nil, List.nil_append,
        List.filter_cons, hq, Bool.not_true, Bool.false_eq_true, ite_false, hl', List.flatMap_cons]
      congr 1
      simp only [nimg, hq, ite_true, List.map_cons, List.map_nil]
      exact List.map_eq_flatMap.symm

/-- One box copied. -/
theorem StepOK.copy : (St I S n B (c :: rest)).copyNodes c n =
    St (nextI I (St I S n B (c :: rest)) c) (nextS S c) n B rest := by
  set D := St I S n B (c :: rest) with hD
  have hc : D.crossP c = fun _ => false := funext (h.crossP _)
  have hg : ∀ k x out (ds : List ℕ), growSide (fun _ => false) k x out ds = ds :=
    fun k x out ds => growSide_off _ k x out ds fun _ => rfl
  have hsp : ∀ refs : List Port, (refs.filter (inS c)).length ≤ 1 →
      D.spliceN c n (refs.flatMap (im I S n)) =
        refs.flatMap (im (nextI I D c) (nextS S c) n) := fun refs h1 => by
    rw [spliceN_one h D n _ (by rw [h.filter_im]; exact h1), List.flatMap_assoc]
    exact List.flatMap_congr fun p _ => h.nimg_im _ p
  unfold copyNodes
  rw [St, Diagram.mk.injEq]
  refine ⟨?_, ?_, hsp B.outs h.o1, hsp B.ins h.i1, ?_⟩
  · rw [show D.nodes = B.nodes.flatMap fun x =>
      if S x.id then (range n).map fun j => { x with id := I x.id j } else [x] from rfl,
      List.flatMap_assoc]
    refine List.flatMap_congr fun x _ => ?_
    simp only [hc, hg]
    by_cases hS : S x.id
    · have h1 : x.id ∉ c.nodes := fun hm => by rw [h.cS _ hm] at hS; exact absurd hS (by simp)
      simp only [hS, ite_true, nextS, Bool.true_or, List.flatMap_map]
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun j hj => ?_
      have h2 := h.copy_out hS (List.mem_range.1 hj)
      simp [h2, nextI, h1]
    · simp only [hS, Bool.false_eq_true, ite_false, nextS, Bool.false_or, List.flatMap_singleton,
        decide_eq_true_eq]
      split_ifs with hx
      · refine List.map_congr_left fun j _ => ?_
        simp [nextI, hx]
      · rfl
  · rw [show D.wires = B.wires.flatMap fun w =>
      if S w.1.node then (range n).map fun j => (cpP I w.1 j, cpP I w.2 j) else [w] from rfl,
      List.flatMap_assoc]
    refine List.flatMap_congr fun w hw => ?_
    have hs := h.wS w hw
    have hcw := h.wc w hw
    by_cases hS : S w.1.node
    · have h1 : w.1.node ∉ c.nodes := fun hm => by rw [h.cS _ hm] at hS; exact absurd hS (by simp)
      have h2 : w.2.node ∉ c.nodes := fun hm => h1 (hcw.2 hm)
      have hn1 : ∀ q, inS c q = false → D.nimg c n q = [q] := fun q hq => by
        simp [nimg, hq, hc, growImg, shiftPos]
      simp only [hS, ite_true, nextS, Bool.true_or, List.flatMap_map]
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun j hj => ?_
      have hj := List.mem_range.1 hj
      rw [hn1 _ (h.copy_inS hS hj),
        hn1 _ (h.copy_inS (hs ▸ hS) hj)]
      simp [cpP, nextI, h1, h2]
    · have hS2 : ¬ S w.2.node := hs ▸ hS
      have hn : ∀ q : Port, ¬ S q.node → D.nimg c n q = im (nextI I D c) (nextS S c) n q :=
        fun q hq => by
          have := h.nimg_im (c :: rest) q
          rw [im, if_neg hq, List.flatMap_singleton] at this
          exact this
      simp only [hS, Bool.false_eq_true, ite_false, List.flatMap_singleton]
      rw [hn _ hS, hn _ hS2]
      simp only [im, nextS, hS, hS2, Bool.false_or, decide_eq_true_eq]
      by_cases hx : w.1.node ∈ c.nodes
      · simp only [hx, hcw.1 hx, ite_true]
        rw [List.zip_map']
      · have hx2 : w.2.node ∉ c.nodes := fun hm => hx (hcw.2 hm)
        simp [hx, hx2]
  · have hr : (c :: rest).filter (fun d => decide (d.id ≠ c.id)) = rest := by
      rw [List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.2 fun d hd => by simpa using h.rid d hd
    rw [show D.boxes = c :: rest from rfl, hr]
    have hm : ∀ d ∈ rest, ({ d with
        nodes := d.nodes.filter (· ∉ c.nodes) ++ (if d.nodes.any (· ∈ c.nodes) then
          (List.range n).flatMap fun j => (c.nodes.insertionSort (· ≤ ·)).map (D.cpId c j) else []),
        ports := d.ports.flatMap (D.nimg c n) } : DBox) = d := fun d hd => by
      have e1 : d.nodes.filter (· ∉ c.nodes) = d.nodes :=
        List.filter_eq_self.2 fun x hx => by simpa using h.rdis d hd x hx
      have e2 : d.nodes.any (· ∈ c.nodes) = false := by
        rw [List.any_eq_false]; intro x hx; simpa using h.rdis d hd x hx
      have hp := h.rpt d hd
      rw [e1, e2]
      cases d; simp_all
    rw [List.map_congr_left hm, List.map_id', List.filter_eq_self.2]
    intro d hd
    simp [h.rne d hd]

theorem StepOK.next : IdOK (nextI I (St I S n B (c :: rest)) c) (nextS S c) n B := by
  set D := St I S n B (c :: rest) with hD
  have hid : ∀ x j, S x → j < n → I x j ∈ D.nodes.map (·.id) := fun x j hx hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (h.sub x hx)
    refine List.mem_map.2 ⟨{ y with id := I y.id j }, List.mem_flatMap.2 ⟨y, hy, ?_⟩, rfl⟩
    rw [if_pos hx]
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  have hid0 : ∀ x ∈ B.nodes.map (·.id), S x = false → x ∈ D.nodes.map (·.id) := fun x hx hS => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨y, hy, ?_⟩, rfl⟩
    simp [hS]
  have hge : ∀ x j, D.fresh ≤ D.cpId c j x := fun x j => by unfold cpId; omega
  refine ⟨fun x y j k hx hy hj hk e => ?_, fun x j hx hj y hy hSy => ?_⟩
  · unfold nextI at e
    simp only [nextS, Bool.or_eq_true, decide_eq_true_eq] at hx hy
    split_ifs at e with h1 h2 h2
    · exact (cpId_inj D c h1 h2 e).symm
    · have := fresh_gt D (hid y k (hy.resolve_right h2) hk)
      have := hge x j; omega
    · have := fresh_gt D (hid x j (hx.resolve_right h1) hj)
      have := hge y k; omega
    · exact h.idok.inj x y j k (hx.resolve_right h1) (hy.resolve_right h2) hj hk e
  · simp only [nextS, Bool.or_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hx hSy
    unfold nextI
    split_ifs with h1
    · have := fresh_gt D (hid0 y hy hSy.1)
      have := hge x j; omega
    · exact h.idok.off x j (hx.resolve_right h1) hj y hy hSy.1

end step

end Diagram

end ArchytasZX
