/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdFamForm

/-!
# The entry of a family diagram at every copy count

`FLeg` names the legs of the expansion through the template, `FWire` its wires, `ends` the two legs
of a wire, `slots` the legs on the boundary in slot order. `eval_famExpand`: the entry is the sum
over one value per wire of the product of the node entries, each leg reading its wire or slot.
-/

namespace ArchytasZX

open Finset

theorem two_flatMap_nodup {α β : Type} {l : List α} {f g : α → β}
    (h : (l.flatMap fun a => [f a, g a]).Nodup) : ∀ a ∈ l, ∀ b ∈ l, f a ≠ g b := by
  have h' : (l.flatMap (fun a => [f a]) ++ l.flatMap fun a => [g a]).Nodup :=
    (List.flatMap_append_perm l (fun a => [f a]) fun a => [g a]).nodup_iff.2 h
  intro a ha b hb e
  exact (List.nodup_append.1 h').2.2 (f a) (List.mem_flatMap.2 ⟨a, ha, by simp⟩) (g b)
    (List.mem_flatMap.2 ⟨b, hb, by simp⟩) e

theorem length_two {α β γ : Type} {l : List α} {f : α → List β} {g : α → List γ}
    (h : ∀ a ∈ l, (g a).length = 2 * (f a).length) :
    (l.flatMap g).length = 2 * (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
      h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb), Nat.mul_add]

theorem length_swap {α β γ : Type} (l : List α) (m : List β) (F : α → β → List γ) :
    (l.flatMap fun a => m.flatMap fun b => F a b).length =
      (m.flatMap fun b => l.flatMap fun a => F a b).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, ← List.length_append]
    exact (List.flatMap_append_perm m (fun b => F a b) fun b => l.flatMap fun a => F a b).length_eq

theorem sum_gauss (n : ℕ) :
    ((List.range n).map fun j => n - 1 - j).sum = ((List.range n).map fun j => j).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : ((List.range (n + 1)).map fun j => n + 1 - 1 - j).sum =
        n + ((List.range n).map fun j => n - 1 - j).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      refine congrArg (n + ·) (congrArg List.sum (List.map_congr_left fun j _ => ?_))
      simp only [Function.comp_apply]
      omega
    have b : ((List.range (n + 1)).map fun j => j).sum = ((List.range n).map fun j => j).sum + n := by
      rw [List.range_succ]
      simp
    rw [a, b, ih, Nat.add_comm]

theorem wsum_lt {c : ℕ → ℕ} {i t : ℕ} (ht : t < c i) : ∀ {L : ℕ}, i < L → wsum c i + t < wsum c L
  | 0, h => by omega
  | L + 1, h => by
    rw [wsum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := wsum_lt ht h
      omega
    · omega

/-- The entry of a grown list at place `t` of the block of `i`. -/
theorem getD_blocks {c v : ℕ → ℕ} {i t : ℕ} (ht : t < c i) : ∀ {L : ℕ}, i < L →
    ((List.range L).flatMap fun i => List.replicate (c i) (v i)).getD (wsum c i + t) 0 = v i
  | 0, h => by omega
  | L + 1, h => by
    have hl : ((List.range L).flatMap fun i => List.replicate (c i) (v i)).length = wsum c L := by
      simp [List.length_flatMap, wsum]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact wsum_lt ht h)]
      exact getD_blocks ht h
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      simp [ht]

/-- A leg of the expansion: leg `t` of copy `j` of the template leg `q`, or a leg of the node of the
pair `(j, k)` of the `a`-th pair box. -/
inductive FLeg where
  | at (q : Port) (j t : ℕ)
  | pair (a j k : ℕ) (out : Bool)
  deriving DecidableEq

/-- A wire of the expansion: copy `j` of a template wire, piece `t` of a link, the wire into and the
wire out of the node of the pair `(j, k)` of the `a`-th pair box. -/
inductive FWire where
  | wire (w : Port × Port) (j : ℕ)
  | link (l : FLink) (t : ℕ)
  | pairIn (a : ℕ) (p : DPair) (j k : ℕ)
  | pairOut (a : ℕ) (p : DPair) (j k : ℕ)
  deriving DecidableEq

/-- The two legs of a wire. -/
def FWire.ends (n : ℕ) : FWire → FLeg × FLeg
  | .wire w j => (.at w.1 j 0, .at w.2 j 0)
  | .link l t => (if t = 0 then .at l.e2 0 0 else .at l.l1 (t - 1) 0,
      if t = n then .at l.e1 0 0 else .at l.l2 t 0)
  | .pairIn a p j k => (.at p.left j (k - j - 1), .pair a j k false)
  | .pairOut a p j k => (.pair a j k true, .at p.right k j)

namespace FamDiagram

open Diagram

variable (F : FamDiagram) (n : ℕ)

/-- The wires of the expansion. -/
def wireKeys : List FWire :=
  F.base.wires.flatMap (fun w => (cps n (F.base.boxed w.1.node)).map (.wire w)) ++
    F.links.flatMap (fun l => (List.range (n + 1)).map (.link l)) ++
    F.pairs.zipIdx.flatMap fun q => (jk n).flatMap fun r =>
      [.pairIn q.2 q.1 r.1 r.2, .pairOut q.2 q.1 r.1 r.2]

/-- The legs on the boundary in slot order. -/
def slots : List FLeg :=
  (F.base.SL fun _ => n).map fun x => .at (F.base.bnd.getD x.1 Port.dflt) (x.2.headD 0) 0

/-- The dimension index of the template leg `q` in copy `j`. -/
def legDim (q : Port) (j : ℕ) : ℕ := ixAt n F.legs q j (F.base.portDim q)

/-- The dimension index of a wire. -/
def keyDim : FWire → ℕ
  | .wire w j => F.legDim n w.1 j
  | .link l t => if t = 0 then F.legDim n l.e2 0 else F.legDim n l.l1 (t - 1)
  | .pairIn _ p j _ => F.legDim n p.left j
  | .pairOut _ p _ _ => p.node.outs.getD 0 0

/-- The value at a leg: that of its wire, else that of its slot. -/
def legVal (σ : ℕ → ℕ) (v : FWire → ℕ) (l : FLeg) : ℕ :=
  match (F.wireKeys n).find? fun k => decide ((FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l) with
  | some k => v k
  | none => σ ((F.slots n).idxOf l)

/-- The legs of copy `j` of a side of `len` template legs of the node `x`. -/
def sideLegs (j x : ℕ) (out : Bool) (len : ℕ) : List FLeg :=
  (List.range len).flatMap fun i => (List.range (F.cnt n j ⟨x, out, i⟩)).map (.at ⟨x, out, i⟩ j)

/-- Copy `j` of the template node `x` with the leg values `v`. -/
def nodeAt (v : FLeg → ℕ) (j : ℕ) (x : DNode) : Node :=
  ⟨x.kind, (F.sideLegs n j x.id true x.outs.length).map v,
    (F.sideLegs n j x.id false x.ins.length).map v, ixAt n F.dim x.id j x.dim,
    ixAt n F.ph x.id j x.ph⟩

/-- The node of the pair `(j, k)` of the `a`-th pair box `p` with the leg values `v`. -/
def pairAt (v : FLeg → ℕ) (a : ℕ) (p : DPair) (j k : ℕ) : Node :=
  ⟨p.node.kind, [v (.pair a j k true)], [v (.pair a j k false)],
    ixAt n F.dim p.node.id (k - j) p.node.dim, ixAt n F.ph p.node.id (k - j) p.node.ph⟩

/-- Values on the wires, `0` off them. -/
def onKeys (E : Env) (x : (k : {k // k ∈ F.wireKeys n}) → Fin (E.dimv (F.keyDim n k))) (k : FWire) : ℕ :=
  if h : k ∈ F.wireKeys n then x ⟨k, h⟩ else 0

/-- The port of a leg, copies named by `f`. -/
def place (f : ℕ → ℕ → ℕ) : FLeg → Port
  | .at q j t => F.leg n f j q t
  | .pair a j k o => ⟨F.pid n a j k, o, 0⟩

/-- The legs of the expansion. -/
def Valid : FLeg → Prop
  | .at q j t => q ∈ F.places ∧ j ∈ cps n (F.base.boxed q.node) ∧ t < F.cnt n j q
  | .pair a j k _ => ∃ p, (p, a) ∈ F.pairs.zipIdx ∧ (j, k) ∈ jk n

/-- The copies of the template leg `q`. -/
def copiesOf (q : Port) : List FLeg :=
  (cps n (F.base.boxed q.node)).flatMap fun j => (List.range (F.cnt n j q)).map (.at q j)

variable {F} {n} {f : ℕ → ℕ → ℕ}

/-! ## Leg counts -/

theorem cnt_one (h : F.FamFit) {q : Port}
    (hq : q ∈ F.base.wires.flatMap (fun w => [w.1, w.2]) ++ F.base.bnd ++
      F.links.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]) (j : ℕ) : F.cnt n j q = 1 := by
  have hd := (List.nodup_append.1 (places_nodup h)).2.2 q hq
  unfold cnt
  rw [ite_eq_right, ite_eq_right]
  · intro hp
    obtain ⟨p, hp, e⟩ := List.any_eq_true.1 hp
    exact hd _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩) (of_decide_eq_true e).symm
  · intro hp
    obtain ⟨p, hp, e⟩ := List.any_eq_true.1 hp
    exact hd _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩) (of_decide_eq_true e).symm

theorem cnt_left {p : DPair} (hp : p ∈ F.pairs) (j : ℕ) : F.cnt n j p.left = n - 1 - j := by
  unfold cnt
  exact ite_eq_left (List.any_eq_true.2 ⟨p, hp, decide_eq_true rfl⟩)

theorem cnt_right (h : F.FamFit) {p : DPair} (hp : p ∈ F.pairs) (j : ℕ) :
    F.cnt n j p.right = j := by
  have hd := two_flatMap_nodup (List.nodup_append.1 (places_nodup h)).2.1
  unfold cnt
  rw [ite_eq_right, ite_eq_left (List.any_eq_true.2 ⟨p, hp, decide_eq_true rfl⟩)]
  intro hp'
  obtain ⟨p', hp', e⟩ := List.any_eq_true.1 hp'
  exact hd p' hp' p hp (of_decide_eq_true e)

theorem boxed_wire (h : F.FamFit) {w : Port × Port} (hw : w ∈ F.base.wires) :
    F.base.boxed w.1.node = F.base.boxed w.2.node := by
  unfold boxed
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact exists_congr fun b => and_congr_right fun hb => (h.2.1.2.2.1 w hw).2 b hb

theorem one_wire (h : F.FamFit) {w : Port × Port} (hw : w ∈ F.base.wires) {q : Port}
    (hq : q ∈ [w.1, w.2]) (j : ℕ) : F.cnt n j q = 1 :=
  cnt_one h (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, hq⟩))) j

theorem one_bnd (h : F.FamFit) {q : Port} (hq : q ∈ F.base.bnd) (j : ℕ) : F.cnt n j q = 1 :=
  cnt_one h (List.mem_append_left _ (List.mem_append_right _ hq)) j

theorem one_link (h : F.FamFit) {l : FLink} (hl : l ∈ F.links) {q : Port}
    (hq : q ∈ [l.l1, l.l2, l.e1, l.e2]) (j : ℕ) : F.cnt n j q = 1 :=
  cnt_one h (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hq⟩)) j

/-! ## Every leg on one slot or wire -/

theorem mem_keys_wire {w : Port × Port} (hw : w ∈ F.base.wires) {j : ℕ}
    (hj : j ∈ cps n (F.base.boxed w.1.node)) : FWire.wire w j ∈ F.wireKeys n :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨w, hw, List.mem_map_of_mem hj⟩))

theorem mem_keys_link {l : FLink} (hl : l ∈ F.links) {t : ℕ} (ht : t < n + 1) :
    FWire.link l t ∈ F.wireKeys n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem (List.mem_range.2 ht)⟩))

theorem mem_keys_pair {p : DPair} {a : ℕ} (hp : (p, a) ∈ F.pairs.zipIdx) {j k : ℕ}
    (hr : (j, k) ∈ jk n) : FWire.pairIn a p j k ∈ F.wireKeys n ∧
      FWire.pairOut a p j k ∈ F.wireKeys n :=
  ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hp, List.mem_flatMap.2 ⟨_, hr, by simp⟩⟩),
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hp, List.mem_flatMap.2 ⟨_, hr, by simp⟩⟩)⟩

/-- A slot digit of the template. -/
theorem mem_slots (h : F.FamFit) {q : Port} (hq : q ∈ F.base.bnd) {j : ℕ}
    (hj : j ∈ cps n (F.base.boxed q.node)) : FLeg.at q j 0 ∈ F.slots n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  have hd : ∀ t, t ∈ cidx (fun _ => n) (F.base.legChain F.base.bnd[i]) → t.headD 0 = j →
      FLeg.at F.base.bnd[i] j 0 ∈ F.slots n := fun t ht e =>
    List.mem_map.2 ⟨(i, t), (SL_perm _).mem_iff.2 ((mem_SDom _ _ _).2 ⟨hi, ht⟩), by
      simp only [List.getD_eq_getElem _ _ hi, e]⟩
  rw [h.2.1.legChain_bnd hq, nodeChain] at hd
  cases hb : F.base.boxed F.base.bnd[i].node with
  | true =>
    obtain ⟨b, hb', hm⟩ := List.any_eq_true.1 hb
    rw [h.2.1.nodeBoxes hb' (of_decide_eq_true hm)] at hd
    have hj : j < n := by simpa [cps, hb] using hj
    exact hd [j] (by simpa [cidx] using hj) rfl
  | false =>
    rw [h.2.1.nodeBoxes_out fun b hb' hm => by
      have : F.base.boxed F.base.bnd[i].node = true :=
        List.any_eq_true.2 ⟨b, hb', decide_eq_true hm⟩
      rw [hb] at this
      simp at this] at hd
    have hj : j = 0 := by simpa [cps, hb] using hj
    exact hd [] (by simp [cidx]) hj.symm

theorem cover (h : F.FamFit) {l : FLeg} (hl : F.Valid n l) :
    l ∈ F.slots n ∨ ∃ k ∈ F.wireKeys n, (FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l := by
  cases l with
  | pair a j k o =>
    obtain ⟨p, hp, hr⟩ := hl
    obtain ⟨h1, h2⟩ := mem_keys_pair hp hr
    cases o
    · exact .inr ⟨_, h1, .inr rfl⟩
    · exact .inr ⟨_, h2, .inl rfl⟩
  | «at» q j t =>
    obtain ⟨hq, hj, ht⟩ := hl
    rcases List.mem_append.1 hq with hq | hq
    · rw [cnt_one h hq] at ht
      obtain rfl : t = 0 := by omega
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨w, hw, hq⟩ := List.mem_flatMap.1 hq
          have hb := boxed_wire h hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact .inr ⟨_, mem_keys_wire hw hj, .inl rfl⟩
          · exact .inr ⟨_, mem_keys_wire hw (hb ▸ hj), .inr rfl⟩
        · exact .inl (mem_slots h hq hj)
      · obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨b1, b2, b3, b4⟩ := h.2.2.2.1 l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · have hj : j < n := by simpa [cps, b1] using hj
          exact .inr ⟨.link l (j + 1), mem_keys_link hl (by omega), .inl (by simp [FWire.ends])⟩
        · have hj : j < n := by simpa [cps, b2] using hj
          exact .inr ⟨.link l j, mem_keys_link hl (by omega), .inr (by simp [FWire.ends, hj.ne])⟩
        · obtain rfl : j = 0 := by simpa [cps, b3] using hj
          exact .inr ⟨.link l n, mem_keys_link hl (by omega), .inr (by simp [FWire.ends])⟩
        · obtain rfl : j = 0 := by simpa [cps, b4] using hj
          exact .inr ⟨.link l 0, mem_keys_link hl (by omega), .inl (by simp [FWire.ends])⟩
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨b1, b2, -⟩ := h.2.2.2.2 p hp
      obtain ⟨a, ha⟩ : ∃ a, (p, a) ∈ F.pairs.zipIdx := by
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hp
        exact ⟨a, List.mem_iff_getElem.2 ⟨a, by simpa using ha, by simp⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [cnt_left hp] at ht
        refine .inr ⟨_, (mem_keys_pair ha (j := j) (k := j + 1 + t)
          (mem_jk.2 ⟨by simp only; omega, by simp only; omega⟩)).1, .inl ?_⟩
        simp only [FWire.ends, FLeg.at.injEq, true_and]
        omega
      · rw [cnt_right h hp] at ht
        have hj : j < n := by simpa [cps, b2] using hj
        exact .inr ⟨_, (mem_keys_pair ha (j := t) (k := j) (mem_jk.2 ⟨ht, hj⟩)).2, .inr rfl⟩

/-! ## The number of legs -/

theorem length_copies {q : Port} (hc : ∀ j, F.cnt n j q = 1) :
    (F.copiesOf n q).length = (cps n (F.base.boxed q.node)).length := by
  unfold copiesOf
  rw [List.length_flatMap]
  simp [hc]

theorem length_jk : (jk n).length = ((List.range n).map fun j => n - 1 - j).sum := by
  simp [jk, later, List.length_flatMap]

theorem length_places (h : F.FamFit) : ((F.places.flatMap (F.copiesOf n))).length +
      2 * (F.pairs.zipIdx.flatMap fun _ => jk n).length =
    (F.slots n).length + 2 * (F.wireKeys n).length := by
  have hc : ∀ s, (cps n s).length = if s then n else 1 := fun s => by cases s <;> simp [cps]
  have e1 : ((F.base.wires.flatMap fun w => [w.1, w.2]).flatMap (F.copiesOf n)).length =
      2 * (F.base.wires.flatMap fun w => (cps n (F.base.boxed w.1.node)).map (FWire.wire w)).length := by
    rw [List.flatMap_assoc]
    refine length_two fun w hw => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_map]
    rw [length_copies (one_wire h hw (by simp)), length_copies (one_wire h hw (by simp)),
      boxed_wire h hw]
    omega
  have e2 : (F.base.bnd.flatMap (F.copiesOf n)).length = (F.slots n).length := by
    unfold slots
    rw [List.length_map, (SL_perm _).length_eq, SDom, List.length_flatMap, List.length_flatMap]
    conv_lhs => rw [show F.base.bnd = (List.range F.base.bnd.length).map
      fun i => F.base.bnd.getD i Port.dflt from List.ext_getElem (by simp) fun i h1 h2 => by
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.1 hi
    have hm : F.base.bnd.getD i Port.dflt ∈ F.base.bnd := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    simp only [Function.comp_apply, List.length_map]
    rw [length_copies (one_bnd h hm), h.2.1.legChain_bnd hm, nodeChain, hc]
    cases hb : F.base.boxed (F.base.bnd.getD i Port.dflt).node with
    | true =>
      obtain ⟨b, hb', hx⟩ := List.any_eq_true.1 hb
      rw [h.2.1.nodeBoxes hb' (of_decide_eq_true hx)]
      simp [cidx, List.length_flatMap]
    | false =>
      rw [h.2.1.nodeBoxes_out fun b hb' hx => by
        have : F.base.boxed (F.base.bnd.getD i Port.dflt).node = true :=
          List.any_eq_true.2 ⟨b, hb', decide_eq_true hx⟩
        rw [hb] at this
        simp at this]
      simp [cidx]
  have e3 : ((F.links.flatMap fun l => [l.l1, l.l2, l.e1, l.e2]).flatMap (F.copiesOf n)).length =
      2 * (F.links.flatMap fun l => (List.range (n + 1)).map (FWire.link l)).length := by
    rw [List.flatMap_assoc]
    refine length_two fun l hl => ?_
    obtain ⟨b1, b2, b3, b4⟩ := h.2.2.2.1 l hl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_map, List.length_range]
    rw [length_copies (one_link h hl (by simp)), length_copies (one_link h hl (by simp)),
      length_copies (one_link h hl (by simp)), length_copies (one_link h hl (by simp)),
      b1, b2, b3, b4]
    simp only [hc, ite_true, Bool.false_eq_true, ite_false]
    omega
  have e4 : ((F.pairs.flatMap fun p => [p.left, p.right]).flatMap (F.copiesOf n)).length =
      2 * (F.pairs.zipIdx.flatMap fun _ => jk n).length := by
    rw [List.flatMap_assoc]
    conv_lhs => rw [show F.pairs = F.pairs.zipIdx.map Prod.fst from (List.zipIdx_map_fst _ _).symm,
      List.flatMap_map]
    refine length_two fun q hq => ?_
    have hp : q.1 ∈ F.pairs := List.fst_mem_of_mem_zipIdx hq
    obtain ⟨b1, b2, -⟩ := h.2.2.2.2 _ hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have l1 : (F.copiesOf n q.1.left).length = (jk n).length := by
      rw [length_jk]
      simp [copiesOf, cps, b1, List.length_flatMap, cnt_left hp]
    have l2 : (F.copiesOf n q.1.right).length = (jk n).length := by
      rw [length_jk, sum_gauss]
      simp [copiesOf, cps, b2, List.length_flatMap, cnt_right h hp]
    omega
  have e5 : (F.pairs.zipIdx.flatMap fun q => (jk n).flatMap fun r =>
      [FWire.pairIn q.2 q.1 r.1 r.2, .pairOut q.2 q.1 r.1 r.2]).length =
      2 * (F.pairs.zipIdx.flatMap fun _ => jk n).length := by
    refine length_two fun q _ => ?_
    rw [List.length_flatMap]
    simp [Nat.mul_comm]
  unfold places wireKeys
  simp only [List.flatMap_append, List.length_append]
  rw [e1, e2, e3, e4, e5]
  omega

/-! ## The nodes -/

theorem side_length (x j : ℕ) (out : Bool) (ds : List ℕ) :
    (F.side n x j out ds).length = wsum (fun i => F.cnt n j ⟨x, out, i⟩) ds.length := by
  unfold side
  rw [length_growC]
  simp [wsum]

/-- The legs of a grown side, block by block. -/
theorem side_legs (g : Port → ℕ) (f : ℕ → ℕ → ℕ) (x j : ℕ) (out : Bool) (ds : List ℕ) :
    (List.range (F.side n x j out ds).length).map (fun i => g ⟨f x j, out, i⟩) =
      (F.sideLegs n j x out ds.length).map fun l => g (F.place n f l) := by
  rw [side_length, ← range_blocks, List.map_flatMap]
  unfold sideLegs
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_map, List.map_map]
  rfl

theorem node_copy (g : Port → ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) :
    (F.copyOf n f j x).node g = F.nodeAt n (fun l => g (F.place n f l)) j x := by
  unfold DNode.node nodeAt copyOf
  simp only [side_legs]

theorem legs_copy (f : ℕ → ℕ → ℕ) (j : ℕ) (x : DNode) : (F.copyOf n f j x).legs =
    (F.sideLegs n j x.id true x.outs.length ++ F.sideLegs n j x.id false x.ins.length).map
      (F.place n f) := by
  have key : ∀ out (ds : List ℕ), (List.range (F.side n x.id j out ds).length).map
      (fun i => (⟨f x.id j, out, i⟩ : Port)) =
        (F.sideLegs n j x.id out ds.length).map (F.place n f) := by
    intro out ds
    rw [side_length, ← range_blocks, List.map_flatMap]
    unfold sideLegs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    rfl
  unfold DNode.legs copyOf
  rw [List.map_append]
  exact congrArg₂ (· ++ ·) (key _ _) (key _ _)

theorem valid_side (h : F.FamFit) {x : DNode} (hx : x ∈ F.base.nodes) {j : ℕ}
    (hj : j ∈ cps n (F.base.boxed x.id)) {l : FLeg}
    (hl : l ∈ F.sideLegs n j x.id true x.outs.length ∨
      l ∈ F.sideLegs n j x.id false x.ins.length) : F.Valid n l := by
  have key : ∀ out len, (∀ i < len, (⟨x.id, out, i⟩ : Port) ∈ x.legs) →
      l ∈ F.sideLegs n j x.id out len → F.Valid n l := by
    intro out len hi hl
    obtain ⟨i, hi', hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    exact ⟨h.2.2.1.mem_iff.2 (List.mem_flatMap.2 ⟨x, hx, hi i (List.mem_range.1 hi')⟩), hj,
      List.mem_range.1 ht⟩
  rcases hl with hl | hl
  · exact key _ _ (fun i hi => List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))) hl
  · exact key _ _ (fun i hi => List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi))) hl

theorem mem_pairNodes {a : ℕ} {p : DPair} {y : DNode} (hy : y ∈ F.pairNodes n a p) :
    ∃ j k, (j, k) ∈ jk n ∧ y.id = F.pid n a j k ∧ y.outs = p.node.outs ∧ y.ins = p.node.ins := by
  obtain ⟨⟨j, k⟩, hr, rfl⟩ := List.mem_map.1 hy
  exact ⟨j, k, hr, rfl, rfl, rfl⟩

theorem one_side {l : List ℕ} (h : l.length = 1) : l = [l.getD 0 0] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
  rfl

/-! ## The expansion under one naming -/

/-- `X` is the family diagram, its copies named by `f`. -/
structure Read (F : FamDiagram) (n : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  named : F.Named n f
  nodes : (F.famExpand n).nodes = (F.base.nodes.flatMap fun x =>
    (cps n (F.base.boxed x.id)).map fun j => F.copyOf n f j x) ++
      F.pairs.zipIdx.flatMap fun q => F.pairNodes n q.2 q.1
  wires : (F.famExpand n).wires =
    (F.wireKeys n).map fun k => (F.place n f (FWire.ends n k).1, F.place n f (FWire.ends n k).2)
  bnd : (F.famExpand n).bnd = (F.slots n).map (F.place n f)

theorem exists_read (h : F.FamFit) (n : ℕ) : ∃ f, F.Read n f := by
  obtain ⟨f, hf, h1, h2, h3⟩ := fam_named h n
  refine ⟨f, hf, h1, ?_, ?_⟩
  · rw [h2]
    unfold wireKeys
    simp only [List.map_append, List.map_flatMap, List.map_map]
    congr 1
    congr 1
    refine List.flatMap_congr fun l _ => List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, linkPiece, FWire.ends]
    split_ifs <;> rfl
  · rw [h3]
    unfold slots
    rw [List.map_map]
    rfl

namespace Read

variable (R : F.Read n f) (h : F.FamFit)

include R

theorem ids (h : F.FamFit) : ((F.famExpand n).nodes.map (·.id)).Nodup := by
  rw [R.nodes, List.map_append]
  have hP : ∀ q ∈ F.pairs.zipIdx, ∀ y ∈ F.pairNodes n q.2 q.1, ∃ j k, y.id = F.pid n q.2 j k :=
    fun q _ y hy => let ⟨j, k, _, e, _⟩ := mem_pairNodes hy; ⟨j, k, e⟩
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun x hx => ?_, ?_⟩
    · rw [List.map_map]
      refine List.Nodup.map_on (fun j hj j' hj' e => ?_) ?_
      · exact (R.named.inj _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hx) j hj j' hj' e).2
      · unfold cps
        split_ifs
        exacts [List.nodup_range, List.nodup_singleton _]
    · refine (List.pairwise_map.1 h.1).imp_of_mem fun {x x'} hx hx' hne => ?_
      intro y hy hy'
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hy hy'
      obtain ⟨j, hj, rfl⟩ := hy
      obtain ⟨j', hj', e⟩ := hy'
      exact hne (R.named.inj _ (List.mem_map_of_mem hx') _ (List.mem_map_of_mem hx) j' hj' j hj
        e).1.symm
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun q _ => ?_, ?_⟩
    · unfold pairNodes
      rw [List.map_map]
      refine List.Nodup.map_on (fun r _ r' _ e => ?_) ?_
      · simp only [Function.comp_apply, pid, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at e
        exact Prod.ext e.2.1 e.2.2
      · unfold jk
        refine List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩
        · exact (List.nodup_range' (step := 1)).map fun _ _ e => (Prod.mk.inj e).2
        · refine List.nodup_range.imp fun {j j'} hne => ?_
          intro r hr hr'
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr
          obtain ⟨_, -, e⟩ := List.mem_map.1 hr'
          exact hne (Prod.mk.inj e).1.symm
    · have hz : (F.pairs.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' (step := 1)
      refine (List.pairwise_map.1 hz).imp_of_mem fun {q q'} hq hq' hne => ?_
      intro y hy hy'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      obtain ⟨m', hm', e⟩ := List.mem_map.1 hy'
      obtain ⟨j, k, e1⟩ := hP q hq m hm
      obtain ⟨j', k', e2⟩ := hP q' hq' m' hm'
      rw [e1, e2] at e
      simp only [pid, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at e
      exact hne e.1.symm
  · intro a ha b hb e
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hb
    obtain ⟨q, hq, hm'⟩ := List.mem_flatMap.1 hm'
    obtain ⟨j', k', e'⟩ := hP q hq m' hm'
    have h1 : f x.id j < (F.X n).fresh := R.named.low _ (List.mem_map_of_mem hx) j hj
    have h2 : f x.id j = m'.id := e
    rw [e', pid] at h2
    omega

theorem leg_place (h : F.FamFit) {y : DNode} (hy : y ∈ (F.famExpand n).nodes) {p : Port}
    (hp : p ∈ y.legs) : ∃ l, F.Valid n l ∧ F.place n f l = p := by
  rw [R.nodes] at hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    rw [legs_copy] at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
    exact ⟨l, valid_side h hx hj (List.mem_append.1 hl), rfl⟩
  · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨j, k, hr, e1, e2, e3⟩ := mem_pairNodes hy
    obtain ⟨-, -, o1, i1⟩ := h.2.2.2.2 _ (List.fst_mem_of_mem_zipIdx hq)
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp <;>
      have hi := List.mem_range.1 hi
    · rw [e2, o1] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨.pair q.2 j k true, ⟨q.1, hq, hr⟩, by simp [place, e1]⟩
    · rw [e3, i1] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨.pair q.2 j k false, ⟨q.1, hq, hr⟩, by simp [place, e1]⟩

theorem good (h : F.FamFit) : (F.famExpand n).Good := by
  refine good_of_count (R.ids h) (fun p hp => ?_) ?_
  · obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨l, hl, rfl⟩ := R.leg_place h hy hp
    rw [mem_ends, R.bnd, R.wires]
    rcases cover h hl with hs | ⟨k, hk, hs⟩
    · exact .inl (List.mem_map_of_mem hs)
    · refine .inr ⟨_, List.mem_map_of_mem hk, ?_⟩
      rcases hs with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  · rw [R.bnd, R.wires, List.length_map, List.length_map, ← length_places h]
    unfold Diagram.legs
    rw [R.nodes, List.flatMap_append, List.length_append]
    apply le_of_eq
    congr 1
    · rw [(h.2.2.1.flatMap_right _).length_eq]
      unfold Diagram.legs
      rw [List.flatMap_assoc, List.flatMap_assoc, List.length_flatMap, List.length_flatMap]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hn : ∀ q ∈ x.legs, q.node = x.id := by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq <;> rfl
      have e : x.legs.flatMap (F.copiesOf n) = x.legs.flatMap fun q =>
          (cps n (F.base.boxed x.id)).flatMap fun j => (List.range (F.cnt n j q)).map (.at q j) :=
        List.flatMap_congr fun q hq => by unfold copiesOf; rw [hn q hq]
      rw [e, length_swap, List.flatMap_map, List.length_flatMap, List.length_flatMap]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      rw [legs_copy, List.length_map]
      unfold DNode.legs sideLegs
      rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
    · rw [List.flatMap_assoc]
      refine (length_two fun q hq => ?_).symm
      obtain ⟨-, -, o1, i1⟩ := h.2.2.2.2 _ (List.fst_mem_of_mem_zipIdx hq)
      unfold pairNodes
      rw [List.flatMap_map, List.length_flatMap]
      simp [DNode.legs, o1, i1, Nat.mul_comm]

/-- The value read at a leg of the expansion. -/
theorem value (h : F.FamFit) {E : Env}
    (x : (k : {k // k ∈ F.wireKeys n}) → Fin (E.dimv (F.keyDim n k)))
    (g : Port → ℕ) (σ : ℕ → ℕ)
    (hw : ∀ k : {k // k ∈ F.wireKeys n}, g (F.place n f (FWire.ends n k).1) = x k ∧
      g (F.place n f (FWire.ends n k).2) = x k)
    (hb : ∀ j (hj : j < (F.famExpand n).bnd.length), g (F.famExpand n).bnd[j] = σ j)
    {l : FLeg} (hl : F.Valid n l) :
    g (F.place n f l) = F.legVal n σ (F.onKeys n E x) l := by
  unfold legVal
  cases hk : (F.wireKeys n).find? fun k => decide ((FWire.ends n k).1 = l ∨ (FWire.ends n k).2 = l) with
  | some k =>
    have hm := List.mem_of_find?_eq_some hk
    have e := List.find?_some hk
    simp only [onKeys, hm, dite_true]
    rcases of_decide_eq_true e with rfl | rfl
    exacts [(hw ⟨k, hm⟩).1, (hw ⟨k, hm⟩).2]
  | none =>
    have hs : l ∈ F.slots n := by
      refine (cover h hl).resolve_right ?_
      rintro ⟨k, hk', e⟩
      exact List.find?_eq_none.1 hk k hk' (decide_eq_true e)
    have hi := List.idxOf_lt_length_iff.2 hs
    have := hb ((F.slots n).idxOf l) (by rw [R.bnd, List.length_map]; exact hi)
    simp only [R.bnd, List.getElem_map, List.getElem_idxOf] at this
    exact this

theorem dim_at (h : F.FamFit) {q : Port} (hq : q ∈ F.places) {j t : ℕ}
    (hj : j ∈ cps n (F.base.boxed q.node)) (ht : t < F.cnt n j q) :
    (F.famExpand n).portDim (F.leg n f j q t) = F.legDim n q j := by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 (h.2.2.1.mem_iff.1 hq)
  have key : ∀ out (ds : List ℕ) i, i < ds.length → q = ⟨x.id, out, i⟩ →
      (F.side n x.id j out ds).getD (posC (F.cnt n j) q + t) 0 = ixAt n F.legs q j (ds.getD i 0) := by
    rintro out ds i hi rfl
    unfold side growC
    rw [List.length_map, List.length_range]
    refine (getD_blocks (c := fun i => F.cnt n j ⟨x.id, out, i⟩)
      (v := fun i => ((List.range ds.length).map fun i =>
        ixAt n F.legs ⟨x.id, out, i⟩ j (ds.getD i 0)).getD i 0) ht hi).trans ?_
    simp [hi]
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp <;>
    have hi := List.mem_range.1 hi <;>
    have hX : F.copyOf n f j x ∈ (F.famExpand n).nodes := by
      rw [R.nodes]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hj⟩)
  · refine (portDim_leg (R.ids h) hX true _).trans ?_
    unfold legDim
    rw [portDim_leg h.1 hx]
    exact key _ _ _ hi rfl
  · refine (portDim_leg (R.ids h) hX false _).trans ?_
    unfold legDim
    rw [portDim_leg h.1 hx]
    exact key _ _ _ hi rfl

theorem dim_key (h : F.FamFit) {k : FWire} (hk : k ∈ F.wireKeys n) :
    (F.famExpand n).portDim (F.place n f (FWire.ends n k).1) = F.keyDim n k := by
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
      exact R.dim_at h (mem_places_wire hw (by simp)) hj (by rw [one_wire h hw (by simp)]; omega)
    · obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
      have ht := List.mem_range.1 ht
      obtain ⟨b1, -, -, b4⟩ := h.2.2.2.1 l hl
      simp only [FWire.ends, keyDim]
      split_ifs with h0
      · exact R.dim_at h (mem_places_link hl (by simp)) (by simp [cps, b4])
          (by rw [one_link h hl (by simp)]; omega)
      · exact R.dim_at h (mem_places_link hl (by simp)) (by simp [cps, b1]; omega)
          (by rw [one_link h hl (by simp)]; omega)
  · obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk
    have hp := List.fst_mem_of_mem_zipIdx hq
    obtain ⟨b1, -, o1, -⟩ := h.2.2.2.2 _ hp
    obtain ⟨r1, r2⟩ := mem_jk.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact R.dim_at h (mem_places_pair hp (by simp)) (by simp [cps, b1]; omega)
        (by rw [cnt_left hp]; omega)
    · obtain ⟨y, hy, e1, e2⟩ : ∃ y ∈ F.pairNodes n q.2 q.1, y.id = F.pid n q.2 r.1 r.2 ∧
          y.outs = q.1.node.outs := ⟨_, List.mem_map_of_mem hr, rfl, rfl⟩
      have hX : y ∈ (F.famExpand n).nodes := by
        rw [R.nodes]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, hy⟩)
      have := portDim_leg (R.ids h) hX true 0
      rw [e1, e2] at this
      exact this

end Read

/-- The entry of the family diagram: the sum over one value per wire of the product of the entries
of the template nodes' copies and of the pair boxes' nodes. -/
theorem eval_famExpand (h : F.FamFit) (E : Env) (σ : ℕ → ℕ) (n : ℕ) : (F.famExpand n).eval E σ =
    ∑ x : (k : {k // k ∈ F.wireKeys n}) → Fin (E.dimv (F.keyDim n k)),
      (F.base.nodes.map fun y => ((cps n (F.base.boxed y.id)).map fun j =>
        val E id (F.nodeAt n (F.legVal n σ (F.onKeys n E x)) j y)).prod).prod *
      (F.pairs.zipIdx.map fun q => ((jk n).map fun r =>
        val E id (F.pairAt n (F.legVal n σ (F.onKeys n E x)) q.2 q.1 r.1 r.2)).prod).prod := by
  obtain ⟨f, R⟩ := exists_read h n
  have hG := R.good h
  have hnd : (F.wireKeys n).Nodup := List.Nodup.of_map _ (R.wires ▸ hG.wires_nodup)
  refine eval_index hG E (fun k : {k // k ∈ F.wireKeys n} =>
    (F.place n f (FWire.ends n k).1, F.place n f (FWire.ends n k).2)) ?_ (fun w => ?_)
    (fun k => E.dimv (F.keyDim n k)) (fun k => congrArg E.dimv (R.dim_key h k.2)) σ _
    fun x g hw hb => ?_
  · rw [R.wires, List.length_map, Fintype.card_of_subtype (F.wireKeys n).toFinset fun k => by simp,
      List.toFinset_card_of_nodup hnd]
  · rw [R.wires, List.mem_map]
    exact ⟨fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩, fun ⟨k, e⟩ => ⟨k, k.2, e⟩⟩
  · have hv : ∀ {l}, F.Valid n l → g (F.place n f l) = F.legVal n σ (F.onKeys n E x) l := fun hl =>
      R.value h x g σ hw hb hl
    rw [R.nodes, List.map_append, List.prod_append]
    congr 1
    · rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
      simp only [Function.comp_apply, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
      simp only [Function.comp_apply, node_copy, nodeAt]
      rw [List.map_congr_left fun l hl => hv (valid_side h hy hj (.inl hl)),
        List.map_congr_left fun l hl => hv (valid_side h hy hj (.inr hl))]
    · rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨-, -, o1, i1⟩ := h.2.2.2.2 _ (List.fst_mem_of_mem_zipIdx hq)
      simp only [Function.comp_apply, pairNodes, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
      have h1 := hv (l := .pair q.2 r.1 r.2 true) ⟨q.1, hq, hr⟩
      have h2 := hv (l := .pair q.2 r.1 r.2 false) ⟨q.1, hq, hr⟩
      simp only [Function.comp_apply, DNode.node, pairAt, o1, i1, List.range_one, List.map_cons,
        List.map_nil, ← h1, ← h2]
      rfl

end FamDiagram

end ArchytasZX
