/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.IdxDiagram
import ArchytasZX.FamFlatNode

/-!
# One box beside single nodes

An `HDiagram` holds nodes in one box and nodes outside it, every leg of dimension index `0`. An outside
spider may have legs with one copy per copy of the box (`true` in its leg list). `toI` is its
`IDiagram`. `Fit cls root par K mo mi`: `cls` names the wire value a leg carries, `0 … mo - 1` the
values outside the box and `mo … mo + mi - 1` those of one copy; `K + 1` steps of `par` lead from a leg
to the root of its class. `hub_eval`: the entry at `n` copies is
`∑ a, W a * (∑ b, T a b) ^ n`, over the outside values `a` that read the boundary.
-/

namespace ArchytasZX

open Diagram

/-- A template leg: node, side and position in the leg list. -/
structure HEnd where
  node : ℕ
  out : Bool
  pos : ℕ
  deriving DecidableEq

/-- A template node: in the box or not, generator, phase index, and for each leg whether it has one
copy per copy of the box. -/
structure HNode where
  boxed : Bool
  kind : Kind
  ph : ℕ
  outs : List Bool
  ins : List Bool

/-- A diagram with one box. -/
structure HDiagram where
  nodes : List HNode
  wires : List (HEnd × HEnd)
  outs : List HEnd
  ins : List HEnd

/-- The legs of one side. -/
def HNode.side (x : HNode) (o : Bool) : List Bool := if o then x.outs else x.ins

/-- The copies of a leg. -/
def wid (n : ℕ) (b : Bool) : ℕ := if b then n else 1

/-- The place of the first copy of leg `k`. -/
def off (n : ℕ) (fl : List Bool) (k : ℕ) : ℕ := ((fl.take k).map (wid n)).sum

theorem off_succ {n : ℕ} {fl : List Bool} {k : ℕ} (h : k < fl.length) :
    off n fl (k + 1) = off n fl k + wid n (fl.getD k false) := by
  unfold off
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem off_le {n : ℕ} {fl : List Bool} {k k' : ℕ} (h : k < k') (h' : k' ≤ fl.length) :
    off n fl k + wid n (fl.getD k false) ≤ off n fl k' := by
  induction k' with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | rfl
    · have := ih h1 (by omega)
      rw [off_succ (by omega)]
      omega
    · rw [off_succ (by omega)]

theorem off_inj {n : ℕ} {fl : List Bool} {k k' j j' : ℕ} (hk : k < fl.length) (hk' : k' < fl.length)
    (hj : j < wid n (fl.getD k false)) (hj' : j' < wid n (fl.getD k' false))
    (e : off n fl k + j = off n fl k' + j') : k = k' ∧ j = j' := by
  rcases Nat.lt_trichotomy k k' with h | rfl | h
  · have := off_le (n := n) h hk'.le
    omega
  · exact ⟨rfl, by omega⟩
  · have := off_le (n := n) h hk.le
    omega

theorem off_split {n : ℕ} {fl : List Bool} : ∀ {m p : ℕ}, m ≤ fl.length → p < off n fl m →
    ∃ k < m, ∃ j < wid n (fl.getD k false), off n fl k + j = p
  | 0, p, _, hp => by simp [off] at hp
  | m + 1, p, hm, hp => by
    by_cases h : p < off n fl m
    · obtain ⟨k, hk, j, hj, e⟩ := off_split (by omega) h
      exact ⟨k, by omega, j, hj, e⟩
    · rw [off_succ (by omega)] at hp
      exact ⟨m, by omega, p - off n fl m, by omega, by omega⟩

namespace HDiagram

variable (X : HDiagram) (n : ℕ)

/-- The node `t`. -/
def nd (t : ℕ) : HNode := X.nodes.getD t ⟨false, .Z, 0, [], []⟩

/-- Whether the leg's node is in the box. -/
def boxed (p : HEnd) : Bool := (X.nd p.node).boxed

/-- Whether the leg has one copy per copy of the box. -/
def fan (p : HEnd) : Bool := ((X.nd p.node).side p.out).getD p.pos false

/-- Whether the leg occurs once per copy of the box. -/
def many (p : HEnd) : Bool := X.boxed p || X.fan p

/-- The leg `p` at copy `j`. -/
def leg (p : HEnd) (j : ℕ) : IEnd :=
  ⟨p.node, if X.boxed p then [j] else [], p.out,
    off n ((X.nd p.node).side p.out) p.pos + if X.fan p then j else 0⟩

/-- The index words of a node or wire. -/
def cps (b : Bool) : List (List ℕ) := if b then (List.range n).map fun j => [j] else [[]]

/-- The template node as one of an `IDiagram`. -/
def node (x : HNode) : INode :=
  ⟨"", fun n => cps n x.boxed, x.kind, fun _ _ => 0, fun _ _ => x.ph,
    fun n _ => List.replicate (off n x.outs x.outs.length) 0,
    fun n _ => List.replicate (off n x.ins x.ins.length) 0⟩

/-- The diagram listed by templates. -/
def toI : IDiagram where
  nodes := X.nodes.map node
  wires := X.wires.map fun w => ⟨"", fun n => cps n (X.many w.1), fun n c => X.leg n w.1 (c.headD 0),
    fun n c => X.leg n w.2 (c.headD 0)⟩
  outs := X.outs.map fun p => ⟨"", fun _ => [[]], fun n _ => X.leg n p 0⟩
  ins := X.ins.map fun p => ⟨"", fun _ => [[]], fun n _ => X.leg n p 0⟩

/-- The boundary legs. -/
def bnd : List HEnd := X.outs ++ X.ins

/-- The legs at a slot or a wire end. -/
def used : List HEnd := X.bnd ++ X.wires.flatMap fun w => [w.1, w.2]

/-- One value on all legs. -/
def _root_.ArchytasZX.Kind.spider (k : Kind) : Bool := k = .Z || k = .ZW

/-- The leg lists a generator needs. -/
def _root_.ArchytasZX.HNode.fits (x : HNode) : Prop :=
  ((x.kind = .F ∨ x.kind = .T ∨ x.kind = .Ti) → x.outs = [false] ∧ x.ins = [false]) ∧
    (x.kind = .W → x.ins = [false])

instance (x : HNode) : Decidable x.fits := by unfold HNode.fits; infer_instance

/-- Both ends of a wire, or two legs of a spider, or one leg. -/
def Near (p q : HEnd) : Prop :=
  p = q ∨ (p, q) ∈ X.wires ∨ (q, p) ∈ X.wires ∨
    (p.node = q.node ∧ (X.nd p.node).kind.spider = true)

instance (p q : HEnd) : Decidable (X.Near p q) := by unfold Near; infer_instance

/-- The conditions on a diagram with one box, each decided on the template. -/
structure Fit (cls : HEnd → ℕ) (root : ℕ → HEnd) (par : HEnd → HEnd) (K mo mi : ℕ) : Prop where
  nodup : X.used.Nodup
  valid : ∀ p ∈ X.used, p.node < X.nodes.length ∧ p.pos < ((X.nd p.node).side p.out).length
  cover : ∀ t < X.nodes.length, ∀ o ∈ [true, false], ∀ k < ((X.nd t).side o).length,
    (⟨t, o, k⟩ : HEnd) ∈ X.used
  bfan : ∀ p ∈ X.used, X.boxed p = true → X.fan p = false
  fits : ∀ x ∈ X.nodes, x.fits
  wire : ∀ w ∈ X.wires, X.many w.1 = X.many w.2 ∧ cls w.1 = cls w.2
  slot : ∀ p ∈ X.bnd, X.many p = false
  fank : ∀ p ∈ X.used, X.fan p = true → (X.nd p.node).kind.spider = true
  zcls : ∀ p ∈ X.used, ∀ q ∈ X.used, p.node = q.node → (X.nd p.node).kind.spider = true →
    cls p = cls q
  zleg : ∀ t < X.nodes.length, (X.nd t).kind.spider = true →
    ∃ p ∈ X.used, p.node = t ∧ X.fan p = false
  clt : ∀ p ∈ X.used, cls p < mo + mi
  outer : ∀ p ∈ X.used, X.boxed p = false → cls p < mo
  near : ∀ p ∈ X.used, X.Near p (par p) ∧ par p ∈ X.used ∧
    (p.node = (par p).node → X.fan (par p) = false)
  reach : ∀ p ∈ X.used, par^[K + 1] p = root (cls p)
  rootu : ∀ c < mo + mi, root c ∈ X.used ∧ cls (root c) = c ∧ X.fan (root c) = false ∧
    X.boxed (root c) = decide (mo ≤ c)

/-- `Fit` of a literal. -/
macro "hubFit" : tactic => `(tactic| exact
  { nodup := by decide +kernel, valid := by decide +kernel, cover := by decide +kernel,
    bfan := by decide +kernel, fits := by decide +kernel, wire := by decide +kernel,
    slot := by decide +kernel, fank := by decide +kernel, zcls := by decide +kernel,
    zleg := by decide +kernel, clt := by decide +kernel, outer := by decide +kernel,
    near := by decide +kernel, reach := by decide +kernel, rootu := by decide +kernel })

variable {X n} {cls : HEnd → ℕ} {root : ℕ → HEnd} {par : HEnd → HEnd} {K mo mi : ℕ}

theorem mem_cps {b : Bool} {c : List ℕ} : c ∈ cps n b ↔
    ∃ j, (b = true → j < n) ∧ c = if b then [j] else [] := by
  cases b
  · simp [cps]
  · simp only [cps, ite_true, List.mem_map, List.mem_range, true_imp_iff]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩

theorem cps_nodup (b : Bool) : (cps n b).Nodup := by
  cases b
  · simp [cps]
  · exact List.nodup_range.map fun a b e => by simpa using e

theorem leg_one {p : HEnd} (h : X.many p = false) (j : ℕ) : X.leg n p j = X.leg n p 0 := by
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
  simp [leg, h1, h2]

theorem nodes_get {t : ℕ} (h : t < X.nodes.length) : X.toI.nodes[t]? = some (node (X.nd t)) := by
  simp [toI, nd, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

theorem side_len (x : HNode) (c : List ℕ) (o : Bool) :
    ((node x).side n c o).length = off n (x.side o) (x.side o).length := by
  cases o <;> simp [INode.side, node, HNode.side]

theorem jlt {p : HEnd} {j : ℕ} (hj : X.many p = true → j < n) :
    (if X.fan p then j else 0) < wid n (((X.nd p.node).side p.out).getD p.pos false) := by
  change _ < wid n (X.fan p)
  cases h : X.fan p
  · simp [wid]
  · simpa [wid] using hj (by simp [many, h])

namespace Fit

variable (h : X.Fit cls root par K mo mi)
include h

theorem leg_ok {p : HEnd} (hp : p ∈ X.used) {j : ℕ} (hj : X.many p = true → j < n) :
    X.toI.Leg n (X.leg n p j) := by
  obtain ⟨h1, h2⟩ := h.valid p hp
  refine ⟨_, nodes_get h1, mem_cps.2 ⟨j, fun e => hj (Bool.or_eq_true_iff.2 (.inl e)), rfl⟩, ?_⟩
  rw [side_len]
  have := jlt hj
  have h3 := off_le (n := n) (Nat.lt_succ_self p.pos) (Nat.succ_le_of_lt h2)
  have h4 : off n ((X.nd p.node).side p.out) (p.pos + 1) ≤
      off n ((X.nd p.node).side p.out) ((X.nd p.node).side p.out).length := by
    rcases Nat.lt_or_ge (p.pos + 1) ((X.nd p.node).side p.out).length with h5 | h5
    · exact le_trans (Nat.le_add_right _ _) (off_le h5 le_rfl)
    · rw [show p.pos + 1 = ((X.nd p.node).side p.out).length by omega]
  simp only [leg]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem leg_ex {e : IEnd} (he : X.toI.Leg n e) :
    ∃ p ∈ X.used, ∃ j, (X.many p = true → j < n) ∧ X.leg n p j = e := by
  obtain ⟨t, c, o, k⟩ := e
  obtain ⟨x, hx, hc, hk⟩ := he
  simp only at hx hc hk
  have ht : t < X.nodes.length := by
    have := (List.getElem?_eq_some_iff.1 hx).1
    simpa [toI] using this
  rw [nodes_get ht] at hx
  obtain rfl := Option.some.inj hx
  rw [side_len] at hk
  obtain ⟨i, hi, j, hj, e⟩ := off_split le_rfl hk
  have hu := h.cover t ht o (by cases o <;> simp) i hi
  obtain ⟨m, hm, rfl⟩ := mem_cps.1 hc
  have hf : X.fan ⟨t, o, i⟩ = ((X.nd t).side o).getD i false := rfl
  have hb : X.boxed ⟨t, o, i⟩ = (X.nd t).boxed := rfl
  rw [← hf] at hj
  cases hb' : X.boxed ⟨t, o, i⟩
  · refine ⟨_, hu, j, fun g => ?_, ?_⟩
    · have : X.fan ⟨t, o, i⟩ = true := by simpa [many, hb'] using g
      simpa [this, wid] using hj
    · have h0 : (if X.fan ⟨t, o, i⟩ then j else 0) = j := by
        cases hf' : X.fan ⟨t, o, i⟩
        · have : j < 1 := by simpa [hf', wid] using hj
          simp; omega
        · rfl
      simp only [leg, h0, hb', ← hb, e]
      rfl
  · have hf' := h.bfan _ hu hb'
    have : j < 1 := by simpa [hf', wid] using hj
    refine ⟨_, hu, m, fun _ => hm (hb ▸ hb'), ?_⟩
    simp only [leg, hf', hb', ← hb]
    simp only [IEnd.mk.injEq, true_and]
    simp only [Bool.false_eq_true, ite_false]
    omega

theorem leg_inj {p q : HEnd} (hp : p ∈ X.used) (hq : q ∈ X.used) {i j : ℕ}
    (hi : X.many p = true → i < n) (hj : X.many q = true → j < n)
    (e : X.leg n p i = X.leg n q j) : p = q ∧ (X.many p = true → i = j) := by
  have li := jlt hi
  have lj := jlt hj
  have vp := (h.valid p hp).2
  have vq := (h.valid q hq).2
  obtain ⟨t, o, k⟩ := p
  obtain ⟨t', o', k'⟩ := q
  simp only [leg, IEnd.mk.injEq] at e li lj vp vq
  obtain ⟨rfl, e1, rfl, e2⟩ := e
  obtain ⟨rfl, e3⟩ := off_inj vp vq li lj e2
  refine ⟨rfl, fun hm => ?_⟩
  cases hb : X.boxed ⟨t, o, k⟩
  · have hf : X.fan ⟨t, o, k⟩ = true := by simpa [many, hb] using hm
    simpa [hf] using e3
  · simpa [hb] using e1

omit h in
theorem bnd_used {p : HEnd} (hp : p ∈ X.bnd) : p ∈ X.used := List.mem_append_left _ hp

omit h in
theorem wire_used {w : HEnd × HEnd} (hw : w ∈ X.wires) : w.1 ∈ X.used ∧ w.2 ∈ X.used :=
  ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩),
    List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩)⟩

omit h in
theorem slots_eq : X.toI.slots n = X.bnd.map fun p => X.leg n p 0 := by
  unfold IDiagram.slots toI bnd
  simp only [List.flatMap_append, List.flatMap_map, List.map_append, List.map_cons, List.map_nil,
    ← List.map_eq_flatMap]

omit h in
theorem links_eq : X.toI.links n = X.wires.flatMap fun w => (cps n (X.many w.1)).map fun c =>
    (X.leg n w.1 (c.headD 0), X.leg n w.2 (c.headD 0)) := by
  unfold IDiagram.links toI
  simp only [List.flatMap_map]

/-- The copies of a leg. -/
def _root_.ArchytasZX.HDiagram.copies (X : HDiagram) (n : ℕ) (p : HEnd) : List IEnd :=
  (cps n (X.many p)).map fun c => X.leg n p (c.headD 0)

omit h in
theorem mem_copies {p : HEnd} {e : IEnd} : e ∈ X.copies n p ↔
    ∃ j, (X.many p = true → j < n) ∧ X.leg n p j = e := by
  unfold copies
  simp only [List.mem_map, mem_cps]
  constructor
  · rintro ⟨c, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    cases hm : X.many p
    · simp [leg_one hm j]
    · simp
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
    cases hm : X.many p
    · simp [leg_one hm j]
    · simp

theorem ends_perm : (X.toI.ends n).Perm (X.used.flatMap (X.copies n)) := by
  unfold IDiagram.ends used
  rw [slots_eq, links_eq, List.flatMap_append]
  refine List.Perm.append (List.Perm.of_eq ?_) ?_
  · rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    simp [copies, h.slot p hp, cps]
  · rw [List.flatMap_assoc, List.flatMap_assoc]
    refine List.Perm.flatMap_left _ fun w hw => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, copies, ← (h.wire w hw).1]
    generalize cps n (X.many w.1) = l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      refine List.Perm.cons _ (List.Perm.trans (List.Perm.cons _ ih) ?_)
      exact List.perm_middle.symm

omit h in
theorem dim0 {e : IEnd} : X.toI.legDim n e = 0 := by
  unfold IDiagram.legDim
  cases hx : X.toI.nodes[e.node]? with
  | none => rfl
  | some x =>
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    cases e.out <;> simp [INode.side, node, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;>
      split_ifs <;> rfl

theorem good : X.toI.Good n where
  copies x hx := by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact cps_nodup _
  once := by
    rw [h.ends_perm.nodup_iff, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, h.nodup.imp_of_mem fun {p q} hp hq hne e he he' => ?_⟩
    · refine (List.nodup_map_iff_inj_on (cps_nodup _)).2 fun c hc c' hc' e => ?_
      obtain ⟨i, hi, rfl⟩ := mem_cps.1 hc
      obtain ⟨j, hj, rfl⟩ := mem_cps.1 hc'
      cases hm : X.many p
      · rfl
      · simp only [hm, ite_true, List.headD_cons] at e
        rw [(h.leg_inj hp hp hi hj e).2 hm]
    · obtain ⟨i, hi, rfl⟩ := mem_copies.1 he
      obtain ⟨j, hj, e⟩ := mem_copies.1 he'
      exact hne (h.leg_inj hq hp hj hi e).1.symm
  legs e := by
    rw [h.ends_perm.mem_iff, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨j, hj, rfl⟩ := mem_copies.1 he
      exact h.leg_ok hp hj
    · intro he
      obtain ⟨p, hp, j, hj, e⟩ := h.leg_ex he
      exact ⟨p, hp, mem_copies.2 ⟨j, hj, e⟩⟩
  dims w hw s hs := by rw [dim0, dim0]
  fits x hx c hc := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨f1, f2⟩ := h.fits y hy
    simp only [node, List.length_replicate]
    cases hk : y.kind <;> simp only [Kind.fits] <;> simp only [hk] at f1 f2 <;>
      simp_all [off, wid]

end Fit

/-! ## The entry -/

theorem sum_all {d v : ℕ} (c : ℕ → ℂ) {L : List ℕ} (hL : L ≠ []) (h : ∀ x ∈ L, x = v) (hv : v < d) :
    (∑ k ∈ Finset.range d, if ∀ x ∈ L, x = k then c k else 0) = c v := by
  rw [Finset.sum_eq_single v, ite_eq_left h]
  · intro k _ hk
    refine ite_eq_right fun h1 => hk ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hL
    rw [← h1 x hx, h x hx]
  · intro h1
    exact absurd (Finset.mem_range.2 hv) h1

theorem sum_ne {d : ℕ} {c : ℕ → ℂ} {L : List ℕ}
    (h : (∑ k ∈ Finset.range d, if ∀ x ∈ L, x = k then c k else 0) ≠ 0) : ∃ k, ∀ x ∈ L, x = k := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_contra hn
  exact hk (ite_eq_right fun g => hn ⟨k, g⟩)

/-- A leg of node `t`. -/
def head (x : HNode) (t : ℕ) : HEnd := if x.outs = [] then ⟨t, false, 0⟩ else ⟨t, true, 0⟩

/-- The entry of node `t` at the class values `s`. -/
noncomputable def nodeV (E : Env) (cls : HEnd → ℕ) (s : ℕ → ℕ) (x : HNode) (t : ℕ) : ℂ :=
  if x.kind = .Z then ex (E.phase x.ph (s (cls (head x t))))
  else if x.kind = .ZW then E.coef x.ph (s (cls (head x t)))
  else ArchytasZX.val E id ⟨x.kind, (List.range x.outs.length).map fun k => s (cls ⟨t, true, k⟩),
    (List.range x.ins.length).map fun k => s (cls ⟨t, false, k⟩), 0, x.ph⟩

theorem off_id {fl : List Bool} (hf : ∀ k < fl.length, fl.getD k false = false) :
    ∀ {k : ℕ}, k ≤ fl.length → off n fl k = k
  | 0, _ => by simp [off]
  | k + 1, hk => by rw [off_succ (by omega), off_id hf (by omega), hf k (by omega)]; rfl

/-- The class values from the outside values `a` and those of one copy. -/
def av {d : ℕ} (a : Fin mo → Fin d) (b : ℕ → ℕ) (c : ℕ) : ℕ :=
  if h : c < mo then a ⟨c, h⟩ else b (c - mo)

/-- The values of one copy, `0` past the last. -/
def lift {d : ℕ} (b : Fin mi → Fin d) (c : ℕ) : ℕ := if h : c < mi then b ⟨c, h⟩ else 0

/-- The values of copy `j`. -/
def fv {d : ℕ} (f : Fin n → Fin mi → Fin d) (j : ℕ) : ℕ → ℕ :=
  if h : j < n then lift (f ⟨j, h⟩) else fun _ => 0

theorem prod_split {α : Type} (l : List α) (B : α → Bool) (g : α → ℕ → ℂ) (k : α → ℂ) :
    (l.map fun q => if B q then ((List.range n).map (g q)).prod else k q).prod =
      (l.map fun q => if B q then 1 else k q).prod *
        ∏ j ∈ Finset.range n, (l.map fun q => if B q then g q j else 1).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Finset.prod_mul_distrib]
    cases B q
    · simp only [Bool.false_eq_true, ite_false, Finset.prod_const_one]
      ring
    · have : ((List.range n).map (g q)).prod = ∏ j ∈ Finset.range n, g q j := by
        rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
      simp only [ite_true, this]
      ring

open Classical in
/-- The assignment of the values `a`, `f`. -/
noncomputable def asg (X : HDiagram) (n : ℕ) (cls : HEnd → ℕ) {d : ℕ}
    (q : (Fin mo → Fin d) × (Fin n → Fin mi → Fin d)) (e : IEnd) : ℕ :=
  if g : ∃ r : HEnd × ℕ, r.1 ∈ X.used ∧ (X.many r.1 = true → r.2 < n) ∧ X.leg n r.1 r.2 = e then
    av q.1 (fv q.2 g.choose.2) (cls g.choose.1) else 0

/-- The part outside the box at the values `a`. -/
noncomputable def W (X : HDiagram) (E : Env) (cls : HEnd → ℕ) {d : ℕ} (a : Fin mo → Fin d) : ℂ :=
  (X.nodes.zipIdx.map fun q => if q.1.boxed then 1 else nodeV E cls (av a fun _ => 0) q.1 q.2).prod

/-- One copy at the outside values `a` and the copy values `b`. -/
noncomputable def T (X : HDiagram) (E : Env) (cls : HEnd → ℕ) {d : ℕ} (a : Fin mo → Fin d)
    (b : Fin mi → Fin d) : ℂ :=
  (X.nodes.zipIdx.map fun q => if q.1.boxed then nodeV E cls (av a (lift b)) q.1 q.2 else 1).prod

/-- The outside values read the boundary values `σ`. -/
def Reads (X : HDiagram) (cls : HEnd → ℕ) (σ : ℕ → ℕ) {d : ℕ} (a : Fin mo → Fin d) : Prop :=
  X.bnd.map (fun p => av a (fun _ => 0) (cls p)) = (List.range X.bnd.length).map σ

instance {σ : ℕ → ℕ} {d : ℕ} (a : Fin mo → Fin d) : Decidable (X.Reads cls σ a) := by
  unfold Reads; infer_instance

namespace Fit

variable (h : X.Fit cls root par K mo mi)
include h

theorem mem_used {t : ℕ} (ht : t < X.nodes.length) {o : Bool} {k : ℕ}
    (hk : k < ((X.nd t).side o).length) : (⟨t, o, k⟩ : HEnd) ∈ X.used :=
  h.cover t ht o (by cases o <;> simp) k hk

/-- The value of a leg of copy `j` of node `t`. -/
theorem vals_at {t : ℕ} (ht : t < X.nodes.length) {V : IEnd → ℕ} {s : ℕ → ℕ} {j : ℕ}
    (hj : (X.nd t).boxed = true → j < n)
    (hV : ∀ p ∈ X.used, p.node = t → ∀ i, (X.many p = true → i < n) →
      ((X.nd t).boxed = true → i = j) → V (X.leg n p i) = s (cls p)) {o : Bool} {k : ℕ}
    (hk : k < off n ((X.nd t).side o) ((X.nd t).side o).length) :
    ∃ p ∈ X.used, p.node = t ∧ V ⟨t, if (X.nd t).boxed then [j] else [], o, k⟩ = s (cls p) := by
  obtain ⟨p, hp, i, hi, e⟩ := h.leg_ex (n := n) (e := ⟨t, if (X.nd t).boxed then [j] else [], o, k⟩)
    ⟨_, nodes_get ht, mem_cps.2 ⟨j, hj, rfl⟩, by rw [side_len]; exact hk⟩
  have e1 : p.node = t := congrArg IEnd.node e
  refine ⟨p, hp, e1, ?_⟩
  rw [← e]
  refine hV p hp e1 i hi fun hb => ?_
  have := congrArg IEnd.copy e
  subst e1
  simpa [leg, boxed, hb] using this

theorem head_used {t : ℕ} (ht : t < X.nodes.length) (hk : (X.nd t).kind.spider = true) :
    head (X.nd t) t ∈ X.used := by
  obtain ⟨p, hp, e, -⟩ := h.zleg t ht hk
  have hv := (h.valid p hp).2
  unfold head
  split_ifs with ho
  · refine h.mem_used ht ?_
    rw [e] at hv
    cases hp : p.out
    · rw [hp] at hv; omega
    · rw [hp] at hv; simp [HNode.side, ho] at hv
  · exact h.mem_used ht (by simpa [HNode.side] using List.length_pos_iff.2 ho)

omit h in
theorem head_node (x : HNode) (t : ℕ) : (head x t).node = t := by unfold head; split_ifs <;> rfl

theorem node_val {t : ℕ} (ht : t < X.nodes.length) {E : Env} {V : IEnd → ℕ} {s : ℕ → ℕ} {j : ℕ}
    (hj : (X.nd t).boxed = true → j < n)
    (hV : ∀ p ∈ X.used, p.node = t → ∀ i, (X.many p = true → i < n) →
      ((X.nd t).boxed = true → i = j) → V (X.leg n p i) = s (cls p))
    (hs : ∀ p ∈ X.used, p.node = t → s (cls p) < E.dimv 0) :
    (node (X.nd t)).val E n t V (if (X.nd t).boxed then [j] else []) = nodeV E cls s (X.nd t) t := by
  have key := fun o k => h.vals_at ht hj hV (o := o) (k := k)
  set c := if (X.nd t).boxed then [j] else [] with hc
  have hlen : ∀ o, ((node (X.nd t)).side n c o).length =
      off n ((X.nd t).side o) ((X.nd t).side o).length := side_len _ _
  have l1 : ((node (X.nd t)).outs n c).length = off n (X.nd t).outs (X.nd t).outs.length := hlen true
  have l2 : ((node (X.nd t)).ins n c).length = off n (X.nd t).ins (X.nd t).ins.length := hlen false
  unfold INode.val
  rw [l1, l2]
  by_cases hk : (X.nd t).kind.spider = true
  · have hu := h.head_used ht hk
    have hn := head_node (X.nd t) t
    set L := ((List.range (off n (X.nd t).outs (X.nd t).outs.length)).map fun k => V ⟨t, c, true, k⟩) ++
      (List.range (off n (X.nd t).ins (X.nd t).ins.length)).map fun k => V ⟨t, c, false, k⟩ with hL
    have hall : ∀ x ∈ L, x = s (cls (head (X.nd t) t)) := by
      intro x hx
      have : ∃ p ∈ X.used, p.node = t ∧ x = s (cls p) := by
        rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        · exact key true k (List.mem_range.1 hk)
        · exact key false k (List.mem_range.1 hk)
      obtain ⟨p, hp, e, rfl⟩ := this
      rw [h.zcls p hp _ hu (by rw [e, hn]) (by rw [e]; exact hk)]
    have hne : L ≠ [] := by
      obtain ⟨p, hp, e, hf⟩ := h.zleg t ht hk
      have hm : X.many p = true → j < n := fun g => hj (by
        have : X.boxed p = true := by simpa [many, hf] using g
        rwa [boxed, e] at this)
      obtain ⟨x, hx, -, hl⟩ := h.leg_ok hp hm
      have hx : X.toI.nodes[p.node]? = some x := hx
      rw [e, nodes_get ht] at hx
      obtain rfl := Option.some.inj hx
      rw [side_len] at hl
      have hl : _ < off n ((X.nd t).side p.out) ((X.nd t).side p.out).length := hl
      intro h0
      have h1 := congrArg List.length h0
      simp only [hL, List.length_append, List.length_map, List.length_range, List.length_nil] at h1
      cases ho : p.out <;> rw [ho] at hl <;>
        simp only [HNode.side, ite_true, Bool.false_eq_true, ite_false] at hl <;> omega
    have hlt := hs _ hu hn
    unfold nodeV
    rcases (by simpa [Kind.spider] using hk : (X.nd t).kind = .Z ∨ (X.nd t).kind = .ZW) with hz | hz
    · rw [ite_eq_left hz]
      simp only [node, hz, val, List.map_id, tZ]
      exact sum_all (fun k => ex (E.phase (X.nd t).ph k)) hne hall hlt
    · rw [ite_eq_right (by rw [hz]; decide), ite_eq_left hz]
      simp only [node, hz, val, List.map_id, tZw]
      exact sum_all (fun k => E.coef (X.nd t).ph k) hne hall hlt
  · have hf : ∀ o, ∀ k < ((X.nd t).side o).length, ((X.nd t).side o).getD k false = false :=
      fun o k hk1 => by
        by_contra hne
        exact hk (h.fank _ (h.mem_used ht hk1) (by simpa [fan] using hne))
    have hz : (X.nd t).kind ≠ .Z ∧ (X.nd t).kind ≠ .ZW := by simpa [Kind.spider] using hk
    have side : ∀ o, ((List.range (off n ((X.nd t).side o) ((X.nd t).side o).length)).map
        fun k => V ⟨t, c, o, k⟩) = (List.range ((X.nd t).side o).length).map
          fun k => s (cls ⟨t, o, k⟩) := fun o => by
      rw [off_id (hf o) le_rfl]
      refine List.map_congr_left fun k hk1 => ?_
      have hk1 := List.mem_range.1 hk1
      have hu := h.mem_used ht hk1
      have hfan : X.fan ⟨t, o, k⟩ = false := hf o k hk1
      rw [← hV _ hu rfl j (fun g => hj (by
        rwa [many, hfan, Bool.or_false] at g)) fun _ => rfl]
      congr 1
      simp only [leg, hfan, off_id (hf o) hk1.le, hc]
      rfl
    unfold nodeV
    rw [ite_eq_right hz.1, ite_eq_right hz.2]
    have s1 := side true
    have s2 := side false
    simp only [HNode.side, ite_true, Bool.false_eq_true, ite_false] at s1 s2
    rw [s1, s2]
    rfl

variable {E : Env} {σ : ℕ → ℕ} {u : IEnd → ℕ}

theorem wire_at (hc : X.toI.Cons n E σ u) {w : HEnd × HEnd} (hw : w ∈ X.wires) {j : ℕ}
    (hj : X.many w.1 = true → j < n) : u (X.leg n w.1 j) = u (X.leg n w.2 j) ∧
      u (X.leg n w.1 j) < E.dimv 0 := by
  have := hc.wire _ (List.mem_map.2 ⟨w, hw, rfl⟩) _ (mem_cps.2 ⟨j, hj, rfl⟩)
  rw [dim0] at this
  have hm := (h.wire w hw).1
  cases hb : X.many w.1
  · simp only [hb] at this
    rw [leg_one hb j, leg_one (hm ▸ hb) j]
    simpa using this
  · simpa [hb] using this

omit h in
theorem slot_at (hc : X.toI.Cons n E σ u) (i : ℕ) (hi : i < X.bnd.length) :
    u (X.leg n X.bnd[i] 0) = σ i := by
  have := congrArg (fun l => l[i]?) hc.slot
  simpa [slots_eq, hi] using this

theorem lt_at (hc : X.toI.Cons n E σ u) (hσ : ∀ i < X.bnd.length, σ i < E.dimv 0) {p : HEnd}
    (hp : p ∈ X.used) {j : ℕ} (hj : X.many p = true → j < n) : u (X.leg n p j) < E.dimv 0 := by
  rcases List.mem_append.1 hp with hb | hb
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [leg_one (h.slot _ hb), slot_at hc i hi]
    exact hσ i hi
  · obtain ⟨w, hw, hb⟩ := List.mem_flatMap.1 hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (h.wire_at hc hw hj).2
    · obtain ⟨e, l⟩ := h.wire_at hc hw (j := j) (by rw [(h.wire w hw).1]; exact hj)
      rwa [e] at l

omit h in
theorem node_ne (hw : X.toI.weight n E u ≠ 0) {t : ℕ} (ht : t < X.nodes.length) {c : List ℕ}
    (hc : c ∈ cps n (X.nd t).boxed) : (node (X.nd t)).val E n t u c ≠ 0 := by
  intro h0
  refine hw (List.prod_eq_zero (List.mem_map.2 ⟨(node (X.nd t), t), IDiagram.mem_zip.2 (nodes_get ht),
    List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩)⟩))

theorem spider_at (hw : X.toI.weight n E u ≠ 0) {p q : HEnd} (hp : p ∈ X.used) (hq : q ∈ X.used)
    (e : p.node = q.node) (hk : (X.nd p.node).kind.spider = true) (hf : X.fan q = false) {j : ℕ}
    (hj : X.many p = true → j < n) : u (X.leg n p j) = u (X.leg n q j) := by
  have ht := (h.valid p hp).1
  have hb : X.boxed q = X.boxed p := by unfold boxed; rw [e]
  have hq' : X.many q = true → j < n := fun g => hj (by
    have : X.boxed q = true := by simpa [many, hf] using g
    simp [many, ← hb, this])
  have hne := node_ne hw ht (c := if X.boxed p then [j] else [])
    (mem_cps.2 ⟨j, fun g => hj (Bool.or_eq_true_iff.2 (.inl g)), rfl⟩)
  have mem : ∀ r ∈ X.used, r.node = p.node → (X.many r = true → j < n) → u (X.leg n r j) ∈
      ((List.range ((node (X.nd p.node)).outs n (if X.boxed p then [j] else [])).length).map
        fun k => u ⟨p.node, if X.boxed p then [j] else [], true, k⟩) ++
      (List.range ((node (X.nd p.node)).ins n (if X.boxed p then [j] else [])).length).map
        fun k => u ⟨p.node, if X.boxed p then [j] else [], false, k⟩ := by
    intro r hr er hjr
    obtain ⟨x, hx, -, hl⟩ := h.leg_ok hr hjr
    have hx : X.toI.nodes[r.node]? = some x := hx
    rw [er, nodes_get ht] at hx
    obtain rfl := Option.some.inj hx
    have hbr : X.boxed r = X.boxed p := by unfold boxed; rw [er]
    obtain ⟨t, o, k⟩ := r
    simp only at er
    subst er
    simp only [leg, hbr] at hl ⊢
    cases o
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hl, rfl⟩)
  have m1 := mem p hp rfl hj
  have m2 := mem q hq e.symm hq'
  unfold INode.val at hne
  rcases (by simpa [Kind.spider] using hk : (X.nd p.node).kind = .Z ∨ (X.nd p.node).kind = .ZW)
    with hz | hz
  · rw [show (node (X.nd p.node)).kind = .Z from hz] at hne
    simp only [val, List.map_id, tZ] at hne
    obtain ⟨v, hv⟩ := sum_ne hne
    rw [hv _ m1, hv _ m2]
  · rw [show (node (X.nd p.node)).kind = .ZW from hz] at hne
    simp only [val, List.map_id, tZw] at hne
    obtain ⟨v, hv⟩ := sum_ne hne
    rw [hv _ m1, hv _ m2]

theorem step (hc : X.toI.Cons n E σ u) (hw : X.toI.weight n E u ≠ 0) {p : HEnd} (hp : p ∈ X.used)
    {j : ℕ} (hj : X.many p = true → j < n) : u (X.leg n p j) = u (X.leg n (par p) j) ∧
      (X.many (par p) = true → j < n) := by
  obtain ⟨hn, hq, hf⟩ := h.near p hp
  rcases hn with e | e | e | ⟨e, hk⟩
  · rw [← e]; exact ⟨rfl, hj⟩
  · have hm : X.many p = X.many (par p) := (h.wire _ e).1
    exact ⟨(h.wire_at hc e hj).1, by rw [← hm]; exact hj⟩
  · have hm : X.many (par p) = X.many p := (h.wire _ e).1
    exact ⟨(h.wire_at hc e (by rw [hm]; exact hj)).1.symm, by rw [hm]; exact hj⟩
  · refine ⟨h.spider_at hw hp hq e hk (hf e) hj, fun g => hj ?_⟩
    have : X.boxed (par p) = true := by simpa [many, hf e] using g
    have hb : X.boxed p = X.boxed (par p) := by unfold boxed; rw [e]
    simp [many, hb, this]

theorem walk (hc : X.toI.Cons n E σ u) (hw : X.toI.weight n E u ≠ 0) {j : ℕ} (k : ℕ) {p : HEnd}
    (hp : p ∈ X.used) (hj : X.many p = true → j < n) :
    u (X.leg n p j) = u (X.leg n (par^[k] p) j) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨e, hj1⟩ := h.step hc hw hp hj
    rw [e, Function.iterate_succ_apply]
    exact ih (h.near p hp).2.1 hj1

theorem at_root (hc : X.toI.Cons n E σ u) (hw : X.toI.weight n E u ≠ 0) {p : HEnd} (hp : p ∈ X.used)
    {j : ℕ} (hj : X.many p = true → j < n) : u (X.leg n p j) = u (X.leg n (root (cls p)) j) := by
  rw [h.walk hc hw (K + 1) hp hj, h.reach p hp]

theorem root_many {c : ℕ} (hc : c < mo + mi) : X.many (root c) = decide (mo ≤ c) := by
  obtain ⟨-, -, h1, h2⟩ := h.rootu c hc
  simp [many, h1, h2]

theorem asg_leg {d : ℕ} (q : (Fin mo → Fin d) × (Fin n → Fin mi → Fin d)) {p : HEnd} (hp : p ∈ X.used)
    {j : ℕ} (hj : X.many p = true → j < n) :
    X.asg n cls q (X.leg n p j) = av q.1 (fv q.2 j) (cls p) := by
  have g : ∃ r : HEnd × ℕ, r.1 ∈ X.used ∧ (X.many r.1 = true → r.2 < n) ∧
      X.leg n r.1 r.2 = X.leg n p j := ⟨(p, j), hp, hj, rfl⟩
  unfold asg
  rw [dite_eq_left g]
  obtain ⟨g1, g2, g3⟩ := g.choose_spec
  obtain ⟨e1, e2⟩ := h.leg_inj g1 hp g2 hj g3
  rw [e1] at e2 ⊢
  cases hm : X.many p
  · have : cls p < mo := h.outer p hp (Bool.or_eq_false_iff.1 hm).1
    simp [av, this]
  · rw [e2 hm]

omit h in
theorem av_lt {d : ℕ} (q : (Fin mo → Fin d) × (Fin n → Fin mi → Fin d)) {c j : ℕ}
    (hc : c < mo + mi) (hj : mo ≤ c → j < n) : av q.1 (fv q.2 j) c < d := by
  unfold av
  split_ifs with h1
  · exact (q.1 _).2
  · have h2 : c - mo < mi := by omega
    have h3 := hj (by omega)
    simp only [fv, dite_eq_left h3, lift, dite_eq_left h2]
    exact (q.2 _ _).2

theorem weight_asg (q : (Fin mo → Fin (E.dimv 0)) × (Fin n → Fin mi → Fin (E.dimv 0))) :
    X.toI.weight n E (X.asg n cls q) = X.W E cls q.1 * ∏ j : Fin n, X.T E cls q.1 (q.2 j) := by
  have hbox : ∀ {t : ℕ}, t < X.nodes.length → (X.nd t).boxed = true → ∀ j < n,
      (node (X.nd t)).val E n t (X.asg n cls q) [j] =
        nodeV E cls (av q.1 (fv q.2 j)) (X.nd t) t := fun {t} ht hb j hj => by
    have := h.node_val ht (E := E) (V := X.asg n cls q) (s := av q.1 (fv q.2 j)) (j := j)
      (fun _ => hj) (fun p hp _ i hi hij => by rw [h.asg_leg q hp hi, hij hb])
      fun p hp _ => av_lt q (h.clt p hp) fun _ => hj
    simpa [hb] using this
  have hout : ∀ {t : ℕ}, t < X.nodes.length → (X.nd t).boxed = false →
      (node (X.nd t)).val E n t (X.asg n cls q) [] =
        nodeV E cls (av q.1 fun _ => 0) (X.nd t) t := fun {t} ht hb => by
    have hc : ∀ p ∈ X.used, p.node = t → cls p < mo := fun p hp e =>
      h.outer p hp (by unfold boxed; rw [e]; exact hb)
    have := h.node_val ht (E := E) (V := X.asg n cls q) (s := av q.1 fun _ => 0) (j := 0)
      (by simp [hb]) (fun p hp e i hi _ => by rw [h.asg_leg q hp hi]; simp [av, hc p hp e])
      fun p hp e => by simp [av, hc p hp e]
    simpa [hb] using this
  have hq : X.toI.weight n E (X.asg n cls q) = (X.nodes.zipIdx.map fun r => if r.1.boxed then
      ((List.range n).map fun j => nodeV E cls (av q.1 (fv q.2 j)) r.1 r.2).prod else
        nodeV E cls (av q.1 fun _ => 0) r.1 r.2).prod := by
    unfold IDiagram.weight
    rw [show X.toI.nodes = X.nodes.map node from rfl, List.zipIdx_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hr)
    obtain ⟨x, t⟩ := r
    simp only at h2 h3
    have hx : x = X.nd t := by rw [nd, List.getD_eq_getElem _ _ h2, h3]
    subst hx
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (node (X.nd t)).idx n = cps n (X.nd t).boxed from rfl]
    cases hb : (X.nd t).boxed
    · simp [cps, hout h2 hb]
    · simp only [cps, ite_true, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j hj => hbox h2 hb j (List.mem_range.1 hj))
  rw [hq, prod_split X.nodes.zipIdx (fun r => r.1.boxed)
    (fun r j => nodeV E cls (av q.1 (fv q.2 j)) r.1 r.2), Finset.prod_range]
  unfold W T
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [fv, dite_eq_left j.2]

theorem cons_asg
    (q : (Fin mo → Fin (E.dimv 0)) × (Fin n → Fin mi → Fin (E.dimv 0))) (hq : X.Reads cls σ q.1) :
    X.toI.Cons n E σ (X.asg n cls q) where
  slot := by
    rw [slots_eq, List.map_map, List.length_map, ← hq]
    refine List.map_congr_left fun p hp => ?_
    have h1 := h.slot p hp
    have : cls p < mo := h.outer p (bnd_used hp) (Bool.or_eq_false_iff.1 h1).1
    rw [Function.comp_apply, h.asg_leg q (bnd_used hp) (by simp [h1])]
    simp [av, this]
  wire w hw s hs := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    obtain ⟨j, hj, rfl⟩ := mem_cps.1 hs
    obtain ⟨hm, hcl⟩ := h.wire v hv
    obtain ⟨u1, u2⟩ := wire_used hv
    rw [dim0]
    have e : ∀ p, X.many p = X.many v.1 →
        X.leg n p ((if X.many v.1 then [j] else []).headD 0) = X.leg n p j := fun p hp => by
      cases hb : X.many v.1
      · simp [leg_one (hp.trans hb) j]
      · simp
    simp only [e v.1 rfl, e v.2 hm.symm]
    rw [h.asg_leg q u1 hj, h.asg_leg q u2 (by rw [← hm]; exact hj), hcl]
    refine ⟨rfl, av_lt q (h.clt _ u2) fun h1 => hj ?_⟩
    have := h.outer _ u1
    rw [hcl] at this
    cases hb : X.boxed v.1
    · exact absurd (this hb) (by omega)
    · simp [many, hb]

/-- The entry at `n` copies. -/
theorem hub_eval (hσ : ∀ i < X.bnd.length, σ i < E.dimv 0) :
    (X.toI.expand n).eval E σ = ∑ a : Fin mo → Fin (E.dimv 0), if X.Reads cls σ a then
      X.W E cls a * (∑ b : Fin mi → Fin (E.dimv 0), X.T E cls a b) ^ n else 0 := by
  classical
  rw [IDiagram.idx_eval h.good E σ (Finset.univ.filter fun q : (Fin mo → Fin (E.dimv 0)) ×
    (Fin n → Fin mi → Fin (E.dimv 0)) => X.Reads cls σ q.1) (X.asg n cls)]
  · simp only [h.weight_asg]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · change ∑ x : Fin n → Fin mi → Fin (E.dimv 0), X.W E cls a * ∏ j, X.T E cls a (x j) = _
      rw [← Finset.mul_sum, Fintype.sum_pow]
    · simp
  · exact fun q hq => h.cons_asg q (Finset.mem_filter.1 hq).2
  · intro u hc hw
    have hr : ∀ c (hc' : c < mo + mi) j, (mo ≤ c → j < n) → u (X.leg n (root c) j) < E.dimv 0 :=
      fun c hc' j hj => h.lt_at hc hσ (h.rootu c hc').1 (by
        rw [h.root_many hc']; simpa using hj)
    refine ⟨(fun c => ⟨u (X.leg n (root c) 0), hr c (by omega) 0 (by omega)⟩,
      fun j c => ⟨u (X.leg n (root (mo + c)) j), hr _ (by omega) j fun _ => j.2⟩), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
      have hi : i < X.bnd.length := by simpa using h1
      have hb := List.getElem_mem hi
      have h3 := h.slot _ hb
      have : cls X.bnd[i] < mo := h.outer _ (bnd_used hb) (Bool.or_eq_false_iff.1 h3).1
      simp only [List.getElem_map, List.getElem_range, av, dite_eq_left this]
      rw [← slot_at hc i hi, h.at_root hc hw (bnd_used hb) (by simp [h3])]
    · intro e he
      obtain ⟨p, hp, j, hj, rfl⟩ := h.leg_ex he
      rw [h.asg_leg _ hp hj, h.at_root hc hw hp hj]
      have hcp := h.clt p hp
      unfold av
      split_ifs with h1
      · have : X.many (root (cls p)) = false := by rw [h.root_many hcp]; simpa using h1
        rw [leg_one this]
      · have hb : X.boxed p = true := by
          by_contra g
          exact h1 (h.outer p hp (by simpa using g))
        have h2 := hj (by simp [many, hb])
        have h3 : cls p - mo < mi := by omega
        simp only [fv, dite_eq_left h2, lift, dite_eq_left h3]
        rw [show mo + (cls p - mo) = cls p by omega]
  · intro q _ r _ he
    refine Prod.ext (funext fun c => Fin.ext ?_) (funext fun j => funext fun c => Fin.ext ?_)
    · obtain ⟨h1, h2, -⟩ := h.rootu c (by omega)
      have hm : X.many (root c) = true → 0 < n := by
        rw [h.root_many (by omega)]; intro g; simp at g; omega
      have := he _ (h.leg_ok h1 hm)
      rw [h.asg_leg q h1 hm, h.asg_leg r h1 hm, h2] at this
      simpa [av] using this
    · obtain ⟨h1, h2, -⟩ := h.rootu (mo + c) (by omega)
      have hm : X.many (root (mo + c)) = true → (j : ℕ) < n := fun _ => j.2
      have := he _ (h.leg_ok h1 hm)
      rw [h.asg_leg q h1 hm, h.asg_leg r h1 hm, h2] at this
      simpa [av, fv, lift] using this

end Fit

end HDiagram

end ArchytasZX
