/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.EvalParam
import ArchytasZX.RangeFam
import Mathlib.Logic.Encodable.Basic

/-!
# Diagrams listed by functions of a count

An `IDiagram` lists its nodes, wires and boundary slots by templates: at the count `n` a template
stands for one item per index word of `idx n`, its dimension, phase and legs functions of `n` and the
word. Boxes with any count, pair boxes, chains, tree boxes and boxes inside boxes have this form.
`expand n` is the ordinary diagram.

`Good n`: every leg is at exactly one slot or wire end. `idx_eval`: the entry of `expand n` as a sum
over any set of assignments that holds the nonzero ones. `fam E n` is the diagram as a `GFam`: the port
at position `k` of copy `c` of template `t` is `(t, o :: k :: c, [])`, `o` being `1` for an output, the
copy is `(t, c, [])`, and slot `i` is `(0, [i], [])`. `idx_equal`: an equation between two such families
is one between the expansions.
-/

namespace ArchytasZX

open Diagram

/-- A leg: node template, index word of the copy, side and position. -/
structure IEnd where
  node : ℕ
  copy : List ℕ
  out : Bool
  pos : ℕ
  deriving DecidableEq

/-- A node template: name, copies, generator, and dimension index, phase index and the legs'
dimension indices of each copy. -/
structure INode where
  name : String
  idx : ℕ → List (List ℕ)
  kind : Kind
  dim : ℕ → List ℕ → ℕ
  ph : ℕ → List ℕ → ℕ
  outs : ℕ → List ℕ → List ℕ
  ins : ℕ → List ℕ → List ℕ

/-- A wire template: name, copies and both ends of each. -/
structure IWire where
  name : String
  idx : ℕ → List (List ℕ)
  a : ℕ → List ℕ → IEnd
  b : ℕ → List ℕ → IEnd

/-- A boundary template: name, copies and the leg of each. -/
structure ISlot where
  name : String
  idx : ℕ → List (List ℕ)
  leg : ℕ → List ℕ → IEnd

/-- A diagram listed by templates. -/
structure IDiagram where
  nodes : List INode
  wires : List IWire
  outs : List ISlot
  ins : List ISlot

/-- The id of copy `c` of the node template `t`. -/
def nid (t : ℕ) (c : List ℕ) : ℕ := Encodable.encode (t, c)

theorem nid_inj {t t' : ℕ} {c c' : List ℕ} : nid t c = nid t' c' ↔ t = t' ∧ c = c' := by
  unfold nid
  rw [Encodable.encode_inj, Prod.mk.injEq]

/-- The port of a leg in the expansion. -/
def IEnd.port (e : IEnd) : Port := ⟨nid e.node e.copy, e.out, e.pos⟩

theorem IEnd.port_inj : Function.Injective IEnd.port := by
  rintro ⟨t, c, o, k⟩ ⟨t', c', o', k'⟩ h
  simp only [port, Port.mk.injEq, nid_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

/-- A leg's label. -/
def IEnd.lab (e : IEnd) : Lab := (e.node, e.out.toNat :: e.pos :: e.copy, [])

/-- The leg of a label. -/
def IEnd.of (p : Lab) : IEnd := ⟨p.1, p.2.1.drop 2, p.2.1.getD 0 0 == 1, p.2.1.getD 1 0⟩

theorem IEnd.of_lab (e : IEnd) : IEnd.of e.lab = e := by
  obtain ⟨t, c, o, k⟩ := e
  cases o <;> rfl

theorem IEnd.lab_inj : Function.Injective IEnd.lab := fun a b h => by
  rw [← of_lab a, ← of_lab b, h]

namespace INode

/-- Copy `c` of the template `t`. -/
def node (x : INode) (n t : ℕ) (c : List ℕ) : DNode :=
  ⟨nid t c, x.kind, x.dim n c, x.ph n c, x.outs n c, x.ins n c⟩

/-- The legs of one side of copy `c`. -/
def side (x : INode) (n : ℕ) (c : List ℕ) (o : Bool) : List ℕ := if o then x.outs n c else x.ins n c

/-- The entry of copy `c` at the leg values `V`. -/
noncomputable def val (x : INode) (E : Env) (n t : ℕ) (V : IEnd → ℕ) (c : List ℕ) : ℂ :=
  ArchytasZX.val E id ⟨x.kind, (List.range (x.outs n c).length).map fun k => V ⟨t, c, true, k⟩,
    (List.range (x.ins n c).length).map fun k => V ⟨t, c, false, k⟩, x.dim n c, x.ph n c⟩

end INode

namespace IDiagram

variable (X : IDiagram) (n : ℕ)

/-- The legs at the boundary, in slot order. -/
def slots : List IEnd := (X.outs ++ X.ins).flatMap fun b => (b.idx n).map (b.leg n)

/-- The wires, as pairs of legs. -/
def links : List (IEnd × IEnd) := X.wires.flatMap fun w => (w.idx n).map fun s => (w.a n s, w.b n s)

/-- The diagram at the count `n`. -/
def expand : Diagram where
  nodes := X.nodes.zipIdx.flatMap fun q => (q.1.idx n).map (q.1.node n q.2)
  wires := (X.links n).map fun w => (w.1.port, w.2.port)
  outs := (X.outs.flatMap fun b => (b.idx n).map (b.leg n)).map IEnd.port
  ins := (X.ins.flatMap fun b => (b.idx n).map (b.leg n)).map IEnd.port

/-- Every leg at a slot or a wire. -/
def ends : List IEnd := X.slots n ++ (X.links n).flatMap fun w => [w.1, w.2]

/-- The leg `e` is one of a copy at `n`. -/
def Leg (e : IEnd) : Prop :=
  ∃ x, X.nodes[e.node]? = some x ∧ e.copy ∈ x.idx n ∧ e.pos < (x.side n e.copy e.out).length

/-- The dimension index of a leg. -/
def legDim (e : IEnd) : ℕ :=
  match X.nodes[e.node]? with
  | some x => (x.side n e.copy e.out).getD e.pos 0
  | none => 0

/-- The product of the entries of all copies. -/
noncomputable def weight (E : Env) (V : IEnd → ℕ) : ℂ :=
  (X.nodes.zipIdx.map fun q => ((q.1.idx n).map (q.1.val E n q.2 V)).prod).prod

/-- Slots read `σ`, the ends of a wire agree and are below its dimension. -/
structure Cons (E : Env) (σ : ℕ → ℕ) (V : IEnd → ℕ) : Prop where
  slot : (X.slots n).map V = (List.range (X.slots n).length).map σ
  wire : ∀ w ∈ X.wires, ∀ s ∈ w.idx n, V (w.a n s) = V (w.b n s) ∧
    V (w.a n s) < E.dimv (X.legDim n (w.a n s))

/-- The numbers of outputs and inputs a generator needs. -/
def _root_.ArchytasZX.Kind.fits : Kind → ℕ → ℕ → Prop
  | .F, a, b | .T, a, b | .Ti, a, b => a = 1 ∧ b = 1
  | .W, _, b => b = 1
  | _, _, _ => True

/-- The copies differ, every leg of a copy is at one slot or wire end and nothing else is, both ends
of a wire have one dimension index, and one-input generators have one input. -/
structure Good : Prop where
  copies : ∀ x ∈ X.nodes, (x.idx n).Nodup
  once : (X.ends n).Nodup
  legs : ∀ e, e ∈ X.ends n ↔ X.Leg n e
  dims : ∀ w ∈ X.wires, ∀ s ∈ w.idx n, X.legDim n (w.a n s) = X.legDim n (w.b n s)
  fits : ∀ x ∈ X.nodes, ∀ c ∈ x.idx n, x.kind.fits (x.outs n c).length (x.ins n c).length

variable {X n}

theorem mem_zip {x : INode} {t : ℕ} : (x, t) ∈ X.nodes.zipIdx ↔ X.nodes[t]? = some x := by
  rw [List.mem_zipIdx_iff_getElem?]

theorem mem_links {w : IEnd × IEnd} : w ∈ X.links n ↔
    ∃ v ∈ X.wires, ∃ s ∈ v.idx n, (v.a n s, v.b n s) = w := by
  simp only [links, List.mem_flatMap, List.mem_map]

theorem bnd_eq : (X.expand n).bnd = (X.slots n).map IEnd.port := by
  simp only [Diagram.bnd, expand, slots, List.flatMap_append, List.map_append]

theorem endsL_eq : (X.expand n).endsL = (X.ends n).map IEnd.port := by
  unfold Diagram.endsL ends
  rw [bnd_eq, List.map_append, List.map_flatMap]
  simp only [expand, List.flatMap_map]
  rfl

theorem mem_nodes {y : DNode} : y ∈ (X.expand n).nodes ↔
    ∃ (x : INode) (t : ℕ), X.nodes[t]? = some x ∧ ∃ c ∈ x.idx n, x.node n t c = y := by
  simp only [expand, List.mem_flatMap, List.mem_map, Prod.exists, mem_zip]

theorem portDim_eq (h : X.Good n) {e : IEnd} (he : X.Leg n e) :
    (X.expand n).portDim e.port = X.legDim n e := by
  obtain ⟨x, hx, hc, hk⟩ := he
  have hf : ∃ y, (X.expand n).nodes.find? (fun m => m.id = e.port.node) = some y := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨_, mem_nodes.2 ⟨x, e.node, hx, e.copy, hc, rfl⟩, by simp [INode.node, IEnd.port]⟩
  obtain ⟨y, hy⟩ := hf
  obtain ⟨x', t', hx', c', hc', rfl⟩ := mem_nodes.1 (List.mem_of_find?_eq_some hy)
  have hid := List.find?_some hy
  simp only [INode.node, IEnd.port, decide_eq_true_eq, nid_inj] at hid
  obtain ⟨rfl, rfl⟩ := hid
  obtain rfl : x' = x := by rw [hx] at hx'; exact (Option.some.inj hx').symm
  unfold Diagram.portDim legDim
  rw [hy, hx]
  cases ho : e.out <;> simp [INode.node, IEnd.port, INode.side, ho]

/-- The values of the ports, from the values of the legs. -/
noncomputable def onPort (V : IEnd → ℕ) : Port → ℕ := Function.extend IEnd.port V 0

theorem onPort_port (V : IEnd → ℕ) (e : IEnd) : onPort V e.port = V e :=
  IEnd.port_inj.extend_apply V 0 e

theorem prod_nodes (E : Env) (U : Port → ℕ) :
    ((X.expand n).nodes.map fun y => val E id (y.node U)).prod = X.weight n E fun e => U e.port := by
  unfold weight expand
  simp only [List.map_flatMap, List.map_map]
  generalize X.nodes.zipIdx = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]
    rfl

theorem consD_iff (h : X.Good n) (E : Env) (σ : ℕ → ℕ) (U : Port → ℕ) :
    ConsD (X.expand n) E σ U ↔ X.Cons n E σ fun e => U e.port := by
  have hs : (∀ i (hi : i < (X.expand n).bnd.length), U (X.expand n).bnd[i] = σ i) ↔
      (X.slots n).map (fun e => U e.port) = (List.range (X.slots n).length).map σ := by
    constructor
    · intro g
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have := g i (by rw [bnd_eq]; simpa using h1)
      simpa [bnd_eq] using this
    · intro g i hi
      have h1 : i < (X.slots n).length := by simpa [bnd_eq] using hi
      have := congrArg (fun l => l[i]?) g
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_range h1,
        Option.map_some, Option.some.injEq] at this
      simpa [bnd_eq] using this
  have hd : ∀ w ∈ X.links n, (X.expand n).portDim w.1.port = X.legDim n w.1 := fun w hw =>
    portDim_eq h ((h.legs _).1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩)))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hs.1 h1, fun w hw s hs' => ?_⟩
    have hl : (w.a n s, w.b n s) ∈ X.links n := mem_links.2 ⟨w, hw, s, hs', rfl⟩
    have := h2 _ (List.mem_map.2 ⟨_, hl, rfl⟩)
    rwa [hd _ hl] at this
  · rintro ⟨h1, h2⟩
    refine ⟨hs.2 h1, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    rw [hd _ hv]
    obtain ⟨w', hw', s, hs', rfl⟩ := mem_links.1 hv
    exact h2 w' hw' s hs'

/-- The entry of the expansion as the sum over `S` of the products at the assignments `V a`. -/
theorem idx_eval (h : X.Good n) (E : Env) (σ : ℕ → ℕ) {α : Type} (S : Finset α) (V : α → IEnd → ℕ)
    (hc : ∀ a ∈ S, X.Cons n E σ (V a))
    (hs : ∀ U, X.Cons n E σ U → X.weight n E U ≠ 0 → ∃ a ∈ S, ∀ e, X.Leg n e → U e = V a e)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (∀ e, X.Leg n e → V a e = V b e) → a = b) :
    (X.expand n).eval E σ = ∑ a ∈ S, X.weight n E (V a) := by
  have hv : ∀ a, (fun e : IEnd => onPort (V a) e.port) = V a := fun a =>
    funext fun e => onPort_port (V a) e
  have hm : ∀ p, p ∈ (X.expand n).endsL ↔ ∃ e, X.Leg n e ∧ e.port = p := fun p => by
    rw [endsL_eq, List.mem_map]
    simp only [h.legs]
  have hnd : (X.expand n).endsL.Nodup := by
    rw [endsL_eq]
    exact h.once.map IEnd.port_inj
  rw [eval_param hnd E σ S (fun a => onPort (V a))]
  · exact Finset.sum_congr rfl fun a _ => by rw [prod_nodes, hv]
  · intro y hy
    obtain ⟨x, t, hx, c, hc, rfl⟩ := mem_nodes.1 hy
    exact ⟨fun k hk => (hm _).2 ⟨⟨t, c, true, k⟩, ⟨x, hx, hc, hk⟩, rfl⟩,
      fun k hk => (hm _).2 ⟨⟨t, c, false, k⟩, ⟨x, hx, hc, hk⟩, rfl⟩⟩
  · exact fun a ha => (consD_iff h E σ _).2 (by rw [hv]; exact hc a ha)
  · intro U hU hne
    rw [prod_nodes] at hne
    obtain ⟨a, ha, e⟩ := hs _ ((consD_iff h E σ U).1 hU) hne
    refine ⟨a, ha, fun p hp => ?_⟩
    obtain ⟨e', he, rfl⟩ := (hm p).1 hp
    rw [onPort_port]
    exact e e' he
  · intro a ha b hb e
    refine hinj a ha b hb fun e' he => ?_
    have := e _ ((hm _).2 ⟨e', he, rfl⟩)
    rwa [onPort_port, onPort_port] at this

/-! ## Good diagrams from the place of each leg -/

/-- The place of a leg: slot or wire template, with the index word. -/
inductive Place where
  | out (t : ℕ) (s : List ℕ)
  | inp (t : ℕ) (s : List ℕ)
  | fst (t : ℕ) (s : List ℕ)
  | snd (t : ℕ) (s : List ℕ)

/-- The leg at a place. -/
def At (X : IDiagram) (n : ℕ) (e : IEnd) : Place → Prop
  | .out t s => ∃ b, X.outs[t]? = some b ∧ s ∈ b.idx n ∧ b.leg n s = e
  | .inp t s => ∃ b, X.ins[t]? = some b ∧ s ∈ b.idx n ∧ b.leg n s = e
  | .fst t s => ∃ w, X.wires[t]? = some w ∧ s ∈ w.idx n ∧ w.a n s = e
  | .snd t s => ∃ w, X.wires[t]? = some w ∧ s ∈ w.idx n ∧ w.b n s = e

theorem zip_flatMap {α β : Type} (l : List α) (g : α → List β) :
    l.flatMap g = l.zipIdx.flatMap fun q => g q.1 := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 l]
  rw [List.flatMap_map]

/-- Lists tagged by their template's number have no repeats when none has one. -/
theorem nodup_tmpl {α β : Type} {l : List α} {g : α × ℕ → List β} (tag : β → ℕ)
    (h1 : ∀ q ∈ l.zipIdx, (g q).Nodup) (h2 : ∀ q ∈ l.zipIdx, ∀ y ∈ g q, tag y = q.2) :
    (l.zipIdx.flatMap g).Nodup := by
  have hn : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.nodup_flatMap.2 ⟨h1, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.1 hn)
  intro a b ha hb hne y hy hy'
  exact hne ((h2 a ha y hy).symm.trans (h2 b hb y hy'))

/-- The places in the order of `ends`. -/
def places (X : IDiagram) (n : ℕ) : List Place :=
  ((X.outs.zipIdx.flatMap fun q => (q.1.idx n).map (Place.out q.2)) ++
    X.ins.zipIdx.flatMap fun q => (q.1.idx n).map (Place.inp q.2)) ++
    X.wires.zipIdx.flatMap fun q => (q.1.idx n).flatMap fun s => [Place.fst q.2 s, Place.snd q.2 s]

/-- The template of a place. -/
def Place.tmpl : Place → ℕ
  | .out t _ | .inp t _ | .fst t _ | .snd t _ => t

/-- A good diagram, from the place `loc e` of each leg. -/
theorem Good.of_places (loc : IEnd → Place) (hn : ∀ x ∈ X.nodes, (x.idx n).Nodup)
    (hou : ∀ b ∈ X.outs, (b.idx n).Nodup) (hiu : ∀ b ∈ X.ins, (b.idx n).Nodup)
    (hwu : ∀ w ∈ X.wires, (w.idx n).Nodup)
    (ho : ∀ q ∈ X.outs.zipIdx, ∀ s ∈ q.1.idx n, X.Leg n (q.1.leg n s) ∧
      loc (q.1.leg n s) = .out q.2 s)
    (hi : ∀ q ∈ X.ins.zipIdx, ∀ s ∈ q.1.idx n, X.Leg n (q.1.leg n s) ∧ loc (q.1.leg n s) = .inp q.2 s)
    (hw : ∀ q ∈ X.wires.zipIdx, ∀ s ∈ q.1.idx n, (X.Leg n (q.1.a n s) ∧ loc (q.1.a n s) = .fst q.2 s) ∧
      (X.Leg n (q.1.b n s) ∧ loc (q.1.b n s) = .snd q.2 s) ∧
        X.legDim n (q.1.a n s) = X.legDim n (q.1.b n s))
    (hc : ∀ e, X.Leg n e → X.At n e (loc e))
    (hf : ∀ x ∈ X.nodes, ∀ c ∈ x.idx n, x.kind.fits (x.outs n c).length (x.ins n c).length) :
    X.Good n := by
  have fst_mem : ∀ {α : Type} {l : List α} {q : α × ℕ}, q ∈ l.zipIdx → q.1 ∈ l := fun h =>
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)
  have hmap : (X.ends n).map loc = X.places n := by
    unfold ends slots links places
    rw [List.map_append, List.flatMap_append, List.map_append, zip_flatMap X.outs, zip_flatMap X.ins,
      zip_flatMap X.wires]
    simp only [List.map_flatMap, List.flatMap_assoc, List.map_map, List.flatMap_map]
    congr 1
    · congr 1
      · exact List.flatMap_congr fun q hq => List.map_congr_left fun s hs => (ho q hq s hs).2
      · exact List.flatMap_congr fun q hq => List.map_congr_left fun s hs => (hi q hq s hs).2
    · refine List.flatMap_congr fun q hq => List.flatMap_congr fun s hs => ?_
      simp only [List.map_cons, List.map_nil, (hw q hq s hs).1.2, (hw q hq s hs).2.1.2]
  have hpl : (X.places n).Nodup := by
    unfold places
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine nodup_tmpl Place.tmpl (fun q hq => (hou _ (fst_mem hq)).map fun _ _ e => ?_)
        fun q hq y hy => ?_
      · injection e
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy; rfl
    · refine nodup_tmpl Place.tmpl (fun q hq => (hiu _ (fst_mem hq)).map fun _ _ e => ?_)
        fun q hq y hy => ?_
      · injection e
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy; rfl
    · intro a ha b hb e
      obtain ⟨q, -, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q', -, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨s', -, rfl⟩ := List.mem_map.1 hb
      cases e
    · refine nodup_tmpl Place.tmpl (fun q hq => List.nodup_flatMap.2 ⟨fun s _ => by simp, ?_⟩)
        fun q hq y hy => ?_
      · refine (hwu _ (fst_mem hq)).imp fun {s s'} hne y hy hy' => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hy'
        rcases hy with rfl | rfl <;> rcases hy' with e | e <;> cases e <;> exact hne rfl
      · obtain ⟨s, -, hy⟩ := List.mem_flatMap.1 hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
    · intro a ha b hb e
      obtain ⟨q', -, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨s', -, hb⟩ := List.mem_flatMap.1 hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨q, -, ha⟩ := List.mem_flatMap.1 ha <;>
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha <;> rcases hb with rfl | rfl <;> cases e
  have zip : ∀ {α : Type} {l : List α} {x : α}, x ∈ l → ∃ t, (x, t) ∈ l.zipIdx := fun {α l x} h => by
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 h
    exact ⟨t, List.mem_zipIdx_iff_getElem?.2 ht⟩
  refine ⟨hn, List.Nodup.of_map loc (by rw [hmap]; exact hpl), fun e => ⟨fun he => ?_, fun he => ?_⟩,
    fun w hw' s hs => ?_, hf⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨b, hb, he⟩ := List.mem_flatMap.1 he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
      rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨t, ht⟩ := zip hb
      · exact (ho _ ht s hs).1
      · exact (hi _ ht s hs).1
    · obtain ⟨w, hw', he⟩ := List.mem_flatMap.1 he
      obtain ⟨v, hv, s, hs, rfl⟩ := mem_links.1 hw'
      obtain ⟨t, ht⟩ := zip hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hw _ ht s hs).1.1
      · exact (hw _ ht s hs).2.1.1
  · have h := hc e he
    unfold ends slots
    cases hl : loc e with
    | out t s =>
      rw [hl] at h
      obtain ⟨b, hb, hs, rfl⟩ := h
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨b, List.mem_append_left _
        (List.mem_of_getElem? hb), List.mem_map.2 ⟨s, hs, rfl⟩⟩)
    | inp t s =>
      rw [hl] at h
      obtain ⟨b, hb, hs, rfl⟩ := h
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨b, List.mem_append_right _
        (List.mem_of_getElem? hb), List.mem_map.2 ⟨s, hs, rfl⟩⟩)
    | fst t s =>
      rw [hl] at h
      obtain ⟨w, hb, hs, rfl⟩ := h
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_links.2 ⟨w, List.mem_of_getElem? hb, s,
        hs, rfl⟩, by simp⟩)
    | snd t s =>
      rw [hl] at h
      obtain ⟨w, hb, hs, rfl⟩ := h
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_links.2 ⟨w, List.mem_of_getElem? hb, s,
        hs, rfl⟩, by simp⟩)
  · obtain ⟨t, ht⟩ := zip hw'
    exact (hw _ ht s hs).2.2

/-! ## The diagram as a family by predicates -/

/-- The kind of copy `c` of the template `t`. -/
noncomputable def famKind (E : Env) (x : INode) (n t : ℕ) (c : List ℕ) : NK :=
  match x.kind with
  | .Z => .Z (E.dimv (x.dim n c)) fun k => ex (E.phase (x.ph n c) k)
  | .X => .X (E.dimv (x.dim n c)) fun k => ex (E.phase (x.ph n c) k)
  | .ZW => .Z (E.dimv (x.dim n c)) (E.coef (x.ph n c))
  | .XW => .X (E.dimv (x.dim n c)) (E.coef (x.ph n c))
  | .W => .C (GFam.gW (E.dimv (x.dim n c)))
  | .F => .C fun a b _ => fou (E.dimv (x.dim n c)) a b
  | .T => .C fun a b _ => tT a b
  | .Ti => .C fun a b _ => tTi a b
  | k => .L (((List.range (x.outs n c).length).map fun i => (⟨t, c, true, i⟩ : IEnd).lab) ++
      (List.range (x.ins n c).length).map fun i => (⟨t, c, false, i⟩ : IEnd).lab) fun vs =>
        ArchytasZX.val E id ⟨k, vs.take (x.outs n c).length, vs.drop (x.outs n c).length, x.dim n c,
          x.ph n c⟩

/-- Every leg of every copy. -/
def legsL (X : IDiagram) (n : ℕ) : List IEnd := X.nodes.zipIdx.flatMap fun q =>
  (q.1.idx n).flatMap fun c => [true, false].flatMap fun o =>
    (List.range (q.1.side n c o).length).map fun k => ⟨q.2, c, o, k⟩

theorem mem_legsL {e : IEnd} : e ∈ X.legsL n ↔ X.Leg n e := by
  obtain ⟨t, c, o, k⟩ := e
  simp only [legsL, List.mem_flatMap, Prod.exists, mem_zip, List.mem_map, List.mem_range, Leg,
    IEnd.mk.injEq]
  constructor
  · rintro ⟨x, t', hx, c', hc, o', -, k', hk, rfl, rfl, rfl, rfl⟩
    exact ⟨x, hx, hc, hk⟩
  · rintro ⟨x, hx, hc, hk⟩
    exact ⟨x, t, hx, c, hc, o, by cases o <;> simp, k, hk, rfl, rfl, rfl, rfl⟩

theorem prod_flat {α β : Type} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The labels of the copies. -/
def nodeL (X : IDiagram) (n : ℕ) : List Lab :=
  X.nodes.zipIdx.flatMap fun q => (q.1.idx n).map fun c => (q.2, c, [])

theorem mem_nodeL {m : Lab} : m ∈ X.nodeL n ↔
    ∃ (x : INode) (t : ℕ), X.nodes[t]? = some x ∧ ∃ c ∈ x.idx n, (t, c, []) = m := by
  simp only [nodeL, List.mem_flatMap, List.mem_map, Prod.exists, mem_zip]

/-- The diagram as a `GFam` (labels in the module text). -/
noncomputable def fam (X : IDiagram) (E : Env) (n : ℕ) : GFam where
  S p := ∃ e, X.Leg n e ∧ e.lab = p
  K k := ∃ w ∈ X.wires, ∃ s ∈ w.idx n, X.Leg n (w.a n s) ∧ X.Leg n (w.b n s) ∧
    ((w.a n s).lab, (w.b n s).lab) = k
  B b := ∃ i, ∃ h : i < (X.slots n).length, X.Leg n (X.slots n)[i] ∧ (0, [i], []) = b
  N m := ∃ (x : INode) (t : ℕ), X.nodes[t]? = some x ∧ ∃ c ∈ x.idx n, (t, c, []) = m
  dim p := E.dimv (X.legDim n (IEnd.of p))
  own p := (p.1, p.2.1.drop 2, [])
  out p := p.2.1.getD 0 0 == 1
  slot b := ((X.slots n).getD (b.2.1.getD 0 0) ⟨0, [], true, 0⟩).lab
  kind m := match X.nodes[m.1]? with
    | some x => famKind E x n m.1 m.2.1
    | none => .L [] fun _ => 0
  finS := ((X.legsL n).map IEnd.lab).toFinset.finite_toSet.subset fun p ⟨e, he, h⟩ => by
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨e, mem_legsL.2 he, h⟩
  finB := ((List.range (X.slots n).length).map fun i => ((0, [i], []) : Lab)).toFinset.finite_toSet.subset
    fun p ⟨i, hi, _, h⟩ => by
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨i, List.mem_range.2 hi, h⟩
  finN := (X.nodeL n).toFinset.finite_toSet.subset fun p h => by
    simp only [Finset.mem_coe, List.mem_toFinset]
    exact mem_nodeL.2 h
  link := by
    rintro _ ⟨w, hw, s, hs, h1, h2, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  held := by
    rintro _ ⟨i, hi, h, rfl⟩
    exact ⟨_, h, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩
  home := by
    rintro _ ⟨e, ⟨x, hx, hc, hk⟩, rfl⟩
    exact ⟨x, e.node, hx, e.copy, hc, rfl⟩
  legs := by
    rintro _ ⟨x, t, hx, c, hc, rfl⟩ p hp
    have key : ∀ o k, k < (x.side n c o).length → ∃ e, X.Leg n e ∧ e.lab = (⟨t, c, o, k⟩ : IEnd).lab :=
      fun o k hk => ⟨_, ⟨x, hx, hc, hk⟩, rfl⟩
    simp only [hx] at hp
    unfold famKind at hp
    split at hp <;> simp only [NK.legs, List.not_mem_nil, List.mem_append, List.mem_map,
      List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact key true i hi
    · exact key false i hi

section Fam

variable {E : Env}

theorem fam_side {x : INode} {t : ℕ} (hx : X.nodes[t]? = some x) {c : List ℕ} (hc : c ∈ x.idx n)
    (o : Bool) (p : Lab) : p ∈ (X.fam E n).side (t, c, []) o ↔
      p ∈ (List.range (x.side n c o).length).map fun k => (⟨t, c, o, k⟩ : IEnd).lab := by
  simp only [GFam.side, Set.mem_setOf_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨⟨t', c', o', k⟩, ⟨x', hx', -, hk⟩, rfl⟩, h2, h3⟩
    simp only [fam, IEnd.lab, List.drop_succ_cons, List.drop_zero, Prod.mk.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain rfl : x' = x := by
      simp only at hx'
      rw [hx] at hx'; exact (Option.some.inj hx').symm
    have : o' = o := by
      rw [← h3]
      cases o' <;> rfl
    subst this
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨_, ⟨x, hx, hc, hk⟩, rfl⟩, rfl, by cases o <;> rfl⟩

theorem lab_nodup (t : ℕ) (c : List ℕ) (o : Bool) (l : ℕ) :
    ((List.range l).map fun k => (⟨t, c, o, k⟩ : IEnd).lab).Nodup :=
  List.nodup_range.map fun a b h => by simpa using IEnd.lab_inj h

theorem range_one' {l : ℕ} (h : l = 1) (f : ℕ → Lab) (p : Lab) :
    p ∈ (List.range l).map f ↔ p ∈ [f 0] := by subst h; simp

theorem val_zw {d : ℕ} {c : ℕ → ℂ} {O I : Set Lab} {os is : List Lab} (hO : ∀ p, p ∈ O ↔ p ∈ os)
    (hI : ∀ p, p ∈ I ↔ p ∈ is) (ν : Lab → ℕ) :
    (NK.Z d c).val O I ν = tZw d c (os.map ν ++ is.map ν) := by
  classical
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (∀ p, p ∈ O ∨ p ∈ I → ν p = k) ↔ ∀ v ∈ os.map ν ++ is.map ν, v = k := by
    simp only [hO, hI, ← List.map_append, List.mem_map, List.mem_append]
    constructor
    · rintro h _ ⟨p, hp, rfl⟩
      exact h p hp
    · exact fun h p hp => h _ ⟨p, hp, rfl⟩
  simp only [this]

theorem val_xw {d : ℕ} {c : ℕ → ℂ} {O I : Set Lab} {os is : List Lab} (hO : ∀ p, p ∈ O ↔ p ∈ os)
    (hI : ∀ p, p ∈ I ↔ p ∈ is) (no : os.Nodup) (ni : is.Nodup) (ν : Lab → ℕ) :
    (NK.X d c).val O I ν = tXw d c (os.map ν) (is.map ν) := by
  classical
  have eO : O = (os.toFinset : Set Lab) := Set.ext fun p => by simp [hO]
  have eI : I = (is.toFinset : Set Lab) := Set.ext fun p => by simp [hI]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eO, eI, finprod_mem_coe_finset, finprod_mem_coe_finset, List.prod_toFinset _ no,
    List.prod_toFinset _ ni, List.map_map, List.map_map]
  rfl

theorem fam_weight {x : INode} {t : ℕ} (hx : X.nodes[t]? = some x) {c : List ℕ} (hc : c ∈ x.idx n)
    (hf : x.kind.fits (x.outs n c).length (x.ins n c).length) (ν : Lab → ℕ) :
    (X.fam E n).r.w (t, c, []) ν = x.val E n t (fun e => ν e.lab) c := by
  have hO := fam_side (E := E) hx hc true
  have hI := fam_side (E := E) hx hc false
  have nO := lab_nodup t c true (x.outs n c).length
  have nI := lab_nodup t c false (x.ins n c).length
  simp only [INode.side, ite_true, Bool.false_eq_true, ite_false] at hO hI
  show ((X.fam E n).kind (t, c, [])).val _ _ ν = _
  have hk : (X.fam E n).kind (t, c, []) = famKind E x n t c := by simp only [fam, hx]
  rw [hk]
  unfold INode.val famKind
  split
  · rename_i h; rw [h] at hf ⊢
    rw [GFam.val_Z (fun _ _ => rfl) hO hI ν]
    simp [val, List.map_map, Function.comp_def]
  · rename_i h; rw [h] at hf ⊢
    rw [GFam.val_X (fun _ _ => rfl) hO hI nO nI ν]
    simp [val, List.map_map, Function.comp_def]
  · rename_i h; rw [h] at hf ⊢
    rw [val_zw hO hI ν]
    simp [val, List.map_map, Function.comp_def]
  · rename_i h; rw [h] at hf ⊢
    rw [val_xw hO hI nO nI ν]
    simp [val, List.map_map, Function.comp_def]
  · rename_i h; rw [h] at hf ⊢
    have h1 : (x.ins n c).length = 1 := hf
    rw [GFam.val_W hO (fun p => (hI p).trans (range_one' h1 _ p)) nO ν]
    simp [val, h1, List.map_map, Function.comp_def]
  · rename_i h; rw [h] at hf ⊢
    obtain ⟨h1, h2⟩ : (x.outs n c).length = 1 ∧ (x.ins n c).length = 1 := hf
    rw [GFam.val_M (fun p => (hO p).trans (range_one' h1 _ p)) (fun p => (hI p).trans (range_one' h2 _ p))]
    simp [val, h1, h2]
  · rename_i h; rw [h] at hf ⊢
    obtain ⟨h1, h2⟩ : (x.outs n c).length = 1 ∧ (x.ins n c).length = 1 := hf
    rw [GFam.val_M (fun p => (hO p).trans (range_one' h1 _ p)) (fun p => (hI p).trans (range_one' h2 _ p))]
    simp [val, h1, h2]
  · rename_i h; rw [h] at hf ⊢
    obtain ⟨h1, h2⟩ : (x.outs n c).length = 1 ∧ (x.ins n c).length = 1 := hf
    rw [GFam.val_M (fun p => (hO p).trans (range_one' h1 _ p)) (fun p => (hI p).trans (range_one' h2 _ p))]
    simp [val, h1, h2]
  · show ArchytasZX.val E id _ = _
    rw [List.map_append, List.take_left' (by simp), List.drop_left' (by simp)]
    simp only [List.map_map, Function.comp_def]

/-- The value of the family at slot digits below the dimensions is the entry of the expansion. -/
theorem fam_ev (h : X.Good n) (σ : Lab → ℕ)
    (hσ : ∀ i (hi : i < (X.slots n).length), σ (0, [i], []) < E.dimv (X.legDim n (X.slots n)[i])) :
    (X.expand n).eval E (fun i => σ (0, [i], [])) = (X.fam E n).ev σ := by
  classical
  set A := X.fam E n with hA
  have hS : ∀ e, X.Leg n e → e.lab ∈ A.r.S := fun e he => GFam.mem_S.2 ⟨e, he, rfl⟩
  have hsl : ∀ i (hi : i < (X.slots n).length), X.Leg n (X.slots n)[i] := fun i hi =>
    (h.legs _).1 (List.mem_append_left _ (List.getElem_mem hi))
  have hwl : ∀ w ∈ X.wires, ∀ s ∈ w.idx n, X.Leg n (w.a n s) ∧ X.Leg n (w.b n s) := fun w hw s hs => by
    have hl : (w.a n s, w.b n s) ∈ X.links n := mem_links.2 ⟨w, hw, s, hs, rfl⟩
    exact ⟨(h.legs _).1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl, by simp⟩)),
      (h.legs _).1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl, by simp⟩))⟩
  have hslot : ∀ i (hi : i < (X.slots n).length), A.slot (0, [i], []) = (X.slots n)[i].lab :=
    fun i hi => by simp [hA, fam, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hdim : ∀ e : IEnd, A.dim e.lab = E.dimv (X.legDim n e) := fun e => by
    simp only [hA, fam, IEnd.of_lab]
  -- the digits below the dimensions that agree with the slots and wires
  have hcons : ∀ V : IEnd → ℕ, ∀ ν : Lab → ℕ, (∀ e, X.Leg n e → V e = ν e.lab) →
      (∀ e, X.Leg n e → V e < E.dimv (X.legDim n e)) →
      (A.r.Pins σ ν ↔ X.Cons n E (fun i => σ (0, [i], [])) V) := fun V ν hV hb => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨List.ext_getElem (by simp) fun i hi _ => ?_, fun w hw s hs => ?_⟩
      · have hi : i < (X.slots n).length := by simpa using hi
        have := h2 (0, [i], []) (GFam.mem_B.2 ⟨i, hi, hsl i hi, rfl⟩)
        rw [show A.r.slot = A.slot from rfl, hslot i hi, ← hV _ (hsl i hi)] at this
        simpa using this
      · obtain ⟨l1, l2⟩ := hwl w hw s hs
        refine ⟨?_, hb _ l1⟩
        rw [hV _ l1, hV _ l2]
        exact h1 ((w.a n s).lab, (w.b n s).lab) (GFam.mem_K.2 ⟨w, hw, s, hs, l1, l2, rfl⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk => ?_, fun b hb => ?_⟩
      · obtain ⟨w, hw, s, hs, l1, l2, rfl⟩ := GFam.mem_K.1 hk
        rw [← hV _ l1, ← hV _ l2]
        exact (h2 w hw s hs).1
      · obtain ⟨i, hi, hl, rfl⟩ := GFam.mem_B.1 hb
        rw [show A.r.slot = A.slot from rfl, hslot i hi, ← hV _ hl]
        have := congrArg (fun l => l[i]?) h1
        simpa [List.getElem?_eq_getElem hi, List.getElem?_range hi] using this
  have hext : ∀ (ν : A.r.S → ℕ) (e : IEnd) (he : X.Leg n e), ext A.r.S ν e.lab = ν ⟨e.lab, hS e he⟩ :=
    fun ν e he => ext_mem ν (hS e he)
  have hlt : ∀ ν ∈ digitsOver (fun p : A.r.S => A.r.dim p), ∀ e, X.Leg n e →
      ext A.r.S ν e.lab < E.dimv (X.legDim n e) := fun ν hν e he => by
    rw [hext ν e he, ← hdim]
    exact mem_digitsOver.1 hν _
  rw [idx_eval h E _ ((digitsOver fun p : A.r.S => A.r.dim p).filter fun ν => A.r.Pins σ (ext A.r.S ν))
    (fun ν e => ext A.r.S ν e.lab)]
  · unfold GFam.ev RSet.ev
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    have hN : A.r.N = (X.nodeL n).toFinset := Finset.ext fun m => by
      rw [List.mem_toFinset, mem_nodeL]
      exact GFam.mem_N
    have hnd : (X.nodeL n).Nodup := by
      refine nodup_tmpl Prod.fst (fun q hq => ?_) fun q hq y hy => ?_
      · refine (h.copies q.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))).map fun a b e => ?_
        simpa using e
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; rfl
    rw [hN, List.prod_toFinset _ hnd]
    unfold weight nodeL
    rw [prod_flat]
    refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    have hx := List.mem_zipIdx_iff_getElem?.1 hq
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun c hc =>
      (fam_weight hx hc (h.fits _ (List.mem_of_getElem? hx) c hc) _).symm)
  · intro ν hν
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hν
    exact (hcons _ _ (fun e _ => rfl) (hlt ν h1)).1 h2
  · intro U hU _
    have hb : ∀ e, X.Leg n e → U e < E.dimv (X.legDim n e) := fun e he => by
      rcases List.mem_append.1 ((h.legs e).2 he) with hm | hm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have := congrArg (fun l => l[i]?) hU.slot
        have : U (X.slots n)[i] = σ (0, [i], []) := by
          simpa [List.getElem?_eq_getElem hi, List.getElem?_range hi] using this
        rw [this]
        exact hσ i hi
      · obtain ⟨w', hw', he'⟩ := List.mem_flatMap.1 hm
        obtain ⟨w, hw, s, hs, rfl⟩ := mem_links.1 hw'
        have := hU.wire w hw s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · exact this.2
        · rw [← h.dims w hw s hs, ← this.1]
          exact this.2
    have hag : ∀ e, X.Leg n e → U e = ext A.r.S (fun p => U (IEnd.of p)) e.lab := fun e he => by
      rw [hext _ e he]
      simp only [IEnd.of_lab]
    refine ⟨fun p => U (IEnd.of p), Finset.mem_filter.2 ⟨mem_digitsOver.2 fun p => ?_, ?_⟩, hag⟩
    · obtain ⟨p, hp⟩ := p
      obtain ⟨e, he, rfl⟩ := GFam.mem_S.1 hp
      show U (IEnd.of e.lab) < A.dim e.lab
      rw [IEnd.of_lab, hdim]
      exact hb e he
    · exact (hcons U _ hag hb).2 hU
  · intro ν _ μ _ e
    funext ⟨p, hp⟩
    obtain ⟨e', he, rfl⟩ := GFam.mem_S.1 hp
    have := e e' he
    simpa only [hext ν e' he, hext μ e' he] using this

end Fam

/-- An equation between two diagrams as families is one between their expansions. -/
theorem idx_equal {Y : IDiagram} {m : ℕ} {E : Env} {s t : ℂ} (h : X.Good n) (h' : Y.Good m)
    (hd : (X.slots n).map (X.legDim n) = (Y.slots m).map (Y.legDim m))
    (e : ∀ σ, s * (X.fam E n).ev σ = t * (Y.fam E m).ev σ) :
    DEqual E s (X.expand n) t (Y.expand m) := by
  have hb : ∀ {Z : IDiagram} {k : ℕ}, Z.Good k → (Z.expand k).bdims = (Z.slots k).map (Z.legDim k) :=
    fun {Z k} g => by
      unfold Diagram.bdims
      rw [bnd_eq, List.map_map]
      exact List.map_congr_left fun e he => portDim_eq g ((g.legs e).1 (List.mem_append_left _ he))
  refine ⟨by rw [hb h, hb h', hd], fun σ hσ => ?_⟩
  have hl : (X.slots n).length = (Y.slots m).length := by simpa using congrArg List.length hd
  have hx : ∀ i (hi : i < (X.slots n).length), σ i < E.dimv (X.legDim n (X.slots n)[i]) := fun i hi => by
    have := hσ i (by rw [bnd_eq]; simpa using hi)
    rw [hb h] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  have hy : ∀ i (hi : i < (Y.slots m).length), σ i < E.dimv (Y.legDim m (Y.slots m)[i]) := fun i hi => by
    have h1 := hx i (by omega)
    have := congrArg (fun l => l[i]?) hd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < (X.slots n).length by omega), Option.map_some,
      Option.some.injEq] at this
    rwa [this] at h1
  have := e fun l => σ (l.2.1.getD 0 0)
  rw [← fam_ev h _ (by simpa using hx), ← fam_ev h' _ (by simpa using hy)] at this
  simpa using this

end IDiagram

end ArchytasZX
