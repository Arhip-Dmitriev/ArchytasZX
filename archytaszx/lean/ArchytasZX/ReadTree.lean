/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadSym
import ArchytasZX.IdxCount

/-!
# Texts with a tree

`tree B: r <- p, q` hangs copies of the box `B` from each other: the copy at place `x` of level `l` has
its children at the places `2 x` and `2 x + 1` of level `l + 1`, the leg `p` or `q` of the parent wired
to the leg `r` of the child. The line is read as the links `p -> r, q -> r` of `B` (`ReadTree`).
`Src.byWords` is the diagram of such a text, a copy named by an index word: `[j]` in a plain box,
`[l, x]` in a tree. `SameTree` is `SameAt` for such texts, and `sideT_ok` proves a side of it from an
`IDiagram`.
-/

namespace ArchytasZX.Read

open Diagram DBridge

/-! ## Reading -/

/-- `p, q, …` as `p -> r, q -> r, …`. -/
def kidsTo (r : List Tok) : List Tok → List Tok
  | [] => .p 45 :: .p 62 :: r
  | .p 44 :: l => .p 45 :: .p 62 :: (r ++ .p 44 :: kidsTo r l)
  | a :: l => a :: kidsTo r l

/-- `tree B: r <- p, q, …` as `chain B: p -> r, q -> r, …`; another line as it is. -/
def asLinks : List Tok → List Tok
  | .w c s k :: b :: .p 58 :: g :: .p 46 :: i :: .p 60 :: .p 45 :: l =>
    if Nat.beq c (code ['t', 'r', 'e', 'e']) then
      lex ['c', 'h', 'a', 'i', 'n'] 0 0 0 ++ b :: .p 58 :: kidsTo [g, .p 46, i] l
    else .w c s k :: b :: .p 58 :: g :: .p 46 :: i :: .p 60 :: .p 45 :: l
  | l => l

/-- `S` is the text `t`, each `tree` line read by `asLinks`. -/
def ReadTree (vs : List (String × ℕ)) (t : String) (S : Src) : Prop :=
  (gaps t.toList 0).isSome = true ∧ ∃ t' : String,
    lines (lex t'.toList 0 0 0) = (lines (lex t.toList 0 0 0)).map asLinks ∧ readAt vs t' = some S

/-! ## Meaning -/

/-- The box that repeats the node `g`. -/
def Src.boxOf (s : Src) (g : ℕ) : Option DBox := s.boxes.find? (·.nodes.contains g)

/-- The legs of a tree box that its children hang from; none for a plain box. -/
def Src.kids (s : Src) (b : DBox) : List Port := (s.links.filter (Nat.beq ·.1 b.id)).map (·.2.1)

/-- The leg by which a copy of a tree box hangs. -/
def Src.root (s : Src) (b : DBox) : Option Port := (s.links.find? (Nat.beq ·.1 b.id)).map (·.2.2)

/-- The copies of a node in the box `b`. -/
def Src.wordsIn (s : Src) (b : DBox) : List (List ℕ) :=
  if s.kids b = [] then IDiagram.upto b.mult else IDiagram.treeTo (s.kids b).length b.mult

/-- The copies of the node `g`. -/
def Src.words (s : Src) (g : ℕ) : List (List ℕ) :=
  match s.boxOf g with
  | none => IDiagram.one
  | some b => s.wordsIn b

/-- How many legs stand for `p`: one for each copy of a plain box that repeats `p` or a node wired to it
from outside, else one. -/
def Src.fan (s : Src) (p : Port) : ℕ :=
  let on (b : DBox) (q r : Port) : Bool := decide (q = p) && b.nodes.contains r.node
  match s.boxes.find? fun b => b.ports.contains p || (!b.nodes.contains p.node && (s.kids b).isEmpty &&
      s.wires.any fun w => on b w.1 w.2 || on b w.2 w.1) with
  | some b => b.mult
  | none => 1

/-- Leg `j` of those that stand for `p`, on copy `c`. -/
def Src.leg (s : Src) (p : Port) (c : List ℕ) (j : ℕ) : IEnd :=
  ⟨p.node, c, p.out, j + ((List.range p.pos).map fun i => s.fan { p with pos := i }).sum⟩

/-- The copies of a node. -/
def Src.inode (s : Src) (n : DNode) : INode :=
  let legs (l : List ℕ) (o : Bool) := l.zipIdx.flatMap fun q => List.replicate (s.fan ⟨n.id, o, q.2⟩) q.1
  ⟨"", fun _ => s.words n.id, n.kind, fun _ _ => n.dim, fun _ _ => n.ph, fun _ _ => legs n.outs true,
    fun _ _ => legs n.ins false⟩

/-- The end `p` of the wire from `p` to `q` for the copy `c`: leg `j` of a leg outside for copy `[j]` of a
plain box, the first copy of a tree box from outside, else the leg of `c`. -/
def Src.wireEnd (s : Src) (p q : Port) (c : List ℕ) : IEnd :=
  match s.boxOf p.node, s.boxOf q.node with
  | none, none => s.leg p c 0
  | none, some b => s.leg p [] (if s.kids b = [] then c.getD 0 0 else 0)
  | some b, none => s.leg p (if s.kids b = [] then c else [0, 0]) 0
  | some _, some _ => s.leg p c 0

/-- The copies of a wire: those of its box; a wire from outside to a tree is there if the tree has a
copy. -/
def Src.iwire (s : Src) (w : Port × Port) : IWire :=
  let from_ (b : DBox) := if s.kids b = [] then s.wordsIn b else IDiagram.ifSome b.mult
  ⟨"", fun _ => match s.boxOf w.1.node, s.boxOf w.2.node with
    | none, none => IDiagram.one
    | none, some b => from_ b
    | some b, none => from_ b
    | some b, some _ => s.wordsIn b,
    fun _ => s.wireEnd w.1 w.2, fun _ => s.wireEnd w.2 w.1⟩

/-- The wires of a tree box from each copy to its children. -/
def Src.branches (s : Src) (b : DBox) : List IWire :=
  match s.root b with
  | none => []
  | some r => (s.kids b).zipIdx.map fun q =>
      ⟨"", fun _ => IDiagram.treeTo (s.kids b).length (b.mult - 1), fun _ c => s.leg q.1 c 0,
        fun _ c => s.leg r [c.getD 0 0 + 1, (s.kids b).length * c.getD 1 0 + q.2] 0⟩

/-- Entry `i` of `a :: l`. -/
def pick {α : Type} (a : α) : List α → ℕ → α
  | [], _ => a
  | b :: l, i => if i = 0 then a else pick b l (i - 1)

/-- The boundary places of the leg `p`: one for each copy, the last level of a tree copy by copy, and in
place of a tree without copies the leg that it hangs from. -/
def Src.places (s : Src) (p : Port) : List ISlot :=
  match s.boxOf p.node with
  | none => [⟨"", fun _ => if s.boxes.any (·.ports.contains p) then IDiagram.upto (s.fan p) else IDiagram.one,
      fun _ c => s.leg p [] (c.getD 0 0)⟩]
  | some b => match s.kids b with
    | [] => [⟨"", fun _ => s.wordsIn b, fun _ c => s.leg p c 0⟩]
    | k :: ks => if k ≠ p then [] else
      ((s.root b).bind s.dia.partner).toList.map (fun q => ⟨"", fun _ => IDiagram.ifNone b.mult, fun _ _ => s.leg q [] 0⟩) ++
      [⟨"", fun _ => IDiagram.leavesOf (ks.length + 1) b.mult,
        fun _ c => pick (s.leg k [c.getD 0 0, c.getD 1 0] 0) (ks.map (s.leg · [c.getD 0 0, c.getD 1 0] 0)) (c.getD 2 0)⟩]

/-- The text by index words. -/
def Src.idx (s : Src) : IDiagram where
  nodes := s.nodes.map s.inode
  wires := s.srt.wires.map s.iwire ++ s.boxes.flatMap s.branches
  outs := s.outs.flatMap s.places
  ins := s.ins.flatMap s.places

/-- The diagram without boxes. The counts are in the text, so the count of `expand` is not read. -/
def Src.byWords (s : Src) : Diagram := s.idx.expand 0

/-- A tree box: at least two children, all outputs of the text side by side and the only boundary legs of
the box; one other leg that they hang from, on the one wire that leaves the box; no copy scalar. -/
def Src.treeFit (s : Src) (b : DBox) : Bool :=
  let inB (p : Port) : Bool := b.nodes.contains p.node
  match s.links.filter (Nat.beq ·.1 b.id) with
  | [] => true
  | l :: ls => !ls.isEmpty && ls.all (fun k => decide (k.2.2 = l.2.2)) && decide (s.kids b).Nodup &&
      (s.kids b).all (fun p => inB p && p.out) && inB l.2.2 && !l.2.2.out &&
      decide (s.kids b <:+: s.outs) && (s.outs ++ s.ins).all (fun p => !inB p || (s.kids b).contains p) &&
      s.wires.all (fun w => inB w.1 == inB w.2 || decide (w.1 = l.2.2 ∨ w.2 = l.2.2)) &&
      s.wires.any (fun w => inB w.1 != inB w.2) && s.each.all fun e => !Nat.beq e.1 b.id

/-- The boxes share no node, a wire joins no two of them, a plain box has at most one boundary leg,
trees are in order, and the text without its trees is. -/
def Src.fitT (s : Src) : Bool :=
  decide (s.boxes.flatMap (·.nodes)).Nodup && s.loops.isEmpty &&
  s.links.all (fun l => s.boxes.any (Nat.beq ·.id l.1)) &&
  s.wires.all (fun w => s.boxes.all fun b => s.boxes.all fun c =>
    !(b.nodes.contains w.1.node && c.nodes.contains w.2.node) || Nat.beq b.id c.id) &&
  s.boxes.all (fun b => s.treeFit b && (!(s.kids b).isEmpty ||
    Nat.ble ((s.outs ++ s.ins).countP (b.nodes.contains ·.node)) 1)) &&
  ({ s with links := [], boxes := s.boxes.map fun b =>
      if s.kids b = [] then b else { b with nodes := [] } } : Src).fit

/-- `Src.good` for a text with trees. -/
def Src.goodT (s : Src) : Prop :=
  (∀ w ∈ s.wires, s.env.dimv (s.dia.portDim w.1) = s.env.dimv (s.dia.portDim w.2)) ∧
  (∀ l ∈ s.links, s.env.dimv (s.dia.portDim l.2.1) = s.env.dimv (s.dia.portDim l.2.2)) ∧
  (∀ p ∈ s.outs, p.out = true) ∧ (∀ p ∈ s.ins, p.out = false) ∧ s.fitT = true

/-- `SameAt` for texts without discards that may have trees. -/
def SameTree (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧ ∃ a b : Src, ReadTree vs L a ∧ ReadTree vs R b ∧
    a.Once ∧ b.Once ∧ a.goodT ∧ b.goodT ∧ a.mixed = false ∧ b.mixed = false ∧
    Placed a.byWords ∧ Placed b.byWords ∧ a.byWords.outs.length = b.byWords.outs.length ∧
    a.byWords.bdims.map a.env.dimv = b.byWords.bdims.map b.env.dimv ∧
    ∀ σ, a.byWords.InRange a.env σ → a.tot * a.byWords.eval a.env σ = b.tot * b.byWords.eval b.env σ

/-! ## Good diagrams of templates -/

section Good

variable {X : IDiagram} {n : ℕ}

theorem mem_legs_expand {p : Port} : p ∈ (X.expand n).legs ↔ ∃ e, X.Leg n e ∧ e.port = p := by
  unfold Diagram.legs DNode.legs
  constructor
  · intro h
    obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨x, t, hx, c, hc, rfl⟩ := IDiagram.mem_nodes.1 hy
    simp only [List.mem_append, List.mem_map, List.mem_range, INode.node] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨⟨t, c, true, k⟩, ⟨x, hx, hc, by simpa [INode.side] using hk⟩, rfl⟩
    · exact ⟨⟨t, c, false, k⟩, ⟨x, hx, hc, by simpa [INode.side] using hk⟩, rfl⟩
  · rintro ⟨⟨t, c, o, k⟩, ⟨x, hx, hc, hk⟩, rfl⟩
    refine List.mem_flatMap.2 ⟨x.node n t c, IDiagram.mem_nodes.2 ⟨x, t, hx, c, hc, rfl⟩, ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, INode.node]
    cases o
    · exact Or.inr ⟨k, by simpa [INode.side] using hk, rfl⟩
    · exact Or.inl ⟨k, by simpa [INode.side] using hk, rfl⟩

theorem good_expand (h : X.Good n) : (X.expand n).Good := by
  have hid : ((X.expand n).nodes.map (·.id)).Nodup := by
    simp only [IDiagram.expand, List.map_flatMap, List.map_map]
    refine IDiagram.nodup_tmpl (fun i => (Encodable.decode (α := ℕ × List ℕ) i).elim 0 Prod.fst)
      (fun q hq => ?_) fun q _ y hy => ?_
    · refine (h.copies q.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))).map fun a b e => ?_
      exact (nid_inj.1 e).2
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      simp [INode.node, nid]
  refine ⟨hid, ?_⟩
  have he : DBridge.ends (X.expand n) = (X.ends n).map IEnd.port := IDiagram.endsL_eq
  rw [he]
  refine (List.perm_ext_iff_of_nodup (h.once.map IEnd.port_inj) (DBridge.legs_nodup _ hid)).2 fun p => ?_
  change _ ↔ p ∈ (X.expand n).legs
  rw [mem_legs_expand, List.mem_map]
  exact ⟨fun ⟨e, a, b⟩ => ⟨e, (h.legs e).1 a, b⟩, fun ⟨e, a, b⟩ => ⟨e, (h.legs e).2 a, b⟩⟩

end Good

/-! ## Nodes alike, dimension by dimension -/

section
variable {E' E : Env} {X D : Diagram} (S : Sim E' E X D) (hD : D.Good)
include S hD

theorem Sim.portDim_leg {p : Port} (hp : p ∈ D.legs) : E'.dimv (X.portDim p) = E.dimv (D.portDim p) := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have hid : n.id = p.node := by
    simp only [DNode.legs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> rfl
  have hlen : p.pos < (if p.out then n.outs else n.ins).length := by
    simp only [DNode.legs, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simpa using hk
  have h1 := hD.1
  unfold Diagram.portDim
  have := S.nodes
  generalize X.nodes = a, D.nodes = b at this hn h1
  induction this with
  | nil => simp at hn
  | @cons m k _ _ h _ ih =>
    simp only [List.find?_cons, nodeR_id h]
    by_cases hk : k.id = p.node
    · have : k = n := by
        rcases List.mem_cons.1 hn with rfl | hn
        · rfl
        · rw [List.map_cons, List.nodup_cons] at h1
          exact absurd (List.mem_map.2 ⟨n, hn, hid.trans hk.symm⟩) h1.1
      subst this
      simp only [hk, decide_true]
      cases ho : p.out
      · exact getD_rel h.ins (by simpa [ho] using hlen)
      · exact getD_rel h.outs (by simpa [ho] using hlen)
    · simp only [hk, decide_false]
      rw [List.map_cons, List.nodup_cons] at h1
      refine ih ?_ h1.2
      rcases List.mem_cons.1 hn with rfl | hn
      · exact absurd hid hk
      · exact hn

theorem Sim.bdims_good : X.bdims.map E'.dimv = D.bdims.map E.dimv := by
  unfold Diagram.bdims
  rw [S.bnd, List.map_map, List.map_map]
  exact List.map_congr_left fun p hp => S.portDim_leg hD (hD.2.mem_iff.1 (List.mem_append_left _ hp))

theorem Sim.eval_good (σ : ℕ → ℕ) : X.eval E' σ = D.eval E σ := by
  have hd : ∀ j ∈ List.range D.wires.length, E'.dimv (X.wireDim j) = E.dimv (D.wireDim j) := fun j hj => by
    have hj := List.mem_range.1 hj
    unfold Diagram.wireDim
    rw [S.wires, List.getElem?_eq_getElem hj]
    exact S.portDim_leg hD (hD.2.mem_iff.1 (wire_ends_mem D j hj).1)
  have hv : ∀ τ, X.value σ τ = D.value σ τ := fun τ => by
    funext p
    simp only [Diagram.value, Diagram.locate, S.bnd, S.wires]
  unfold Diagram.eval
  rw [S.wires, sumOver_congr_dim _ _ _ hd]
  simp only [hv]
  congr 1
  funext τ
  congr 1
  refine forall₂_map_eq (R := NodeR id E' E) (fun m n h => ?_) S.nodes
  exact val_match h _ _ fun o k _ => by rw [nodeR_id h]

end

/-! ## Templates alike -/

/-- The copies of `x` over `E'` are those of `y` at the count `n` over `E`. -/
structure NodeT (E' E : Env) (n : ℕ) (x y : INode) : Prop where
  idx : x.idx 0 = y.idx n
  kind : x.kind = y.kind
  dim : ∀ c, E'.dimv (x.dim 0 c) = E.dimv (y.dim n c)
  outs : ∀ c, (x.outs 0 c).map E'.dimv = (y.outs n c).map E.dimv
  ins : ∀ c, (x.ins 0 c).map E'.dimv = (y.ins n c).map E.dimv
  ph : ∀ c, PhR E' E (x.node 0 0 c) (y.node n 0 c)

theorem NodeT.node {E' E : Env} {n : ℕ} {x y : INode} (h : NodeT E' E n x y) (t : ℕ) (c : List ℕ) :
    NodeR id E' E (x.node 0 t c) (y.node n t c) :=
  ⟨rfl, h.kind, h.dim c, h.outs c, h.ins c, h.ph c⟩

theorem nodes_alike {E' E : Env} {X Y : IDiagram} {n : ℕ} (h : List.Forall₂ (NodeT E' E n) X.nodes Y.nodes) :
    List.Forall₂ (NodeR id E' E) (X.expand 0).nodes (Y.expand n).nodes := by
  have key : ∀ (a b : List INode), List.Forall₂ (NodeT E' E n) a b → ∀ k, List.Forall₂ (NodeR id E' E)
      ((a.zipIdx k).flatMap fun q => (q.1.idx 0).map (q.1.node 0 q.2))
      ((b.zipIdx k).flatMap fun q => (q.1.idx n).map (q.1.node n q.2)) := by
    intro a b h
    induction h with
    | nil => intro k; exact .nil
    | @cons x y _ _ h _ ih =>
      intro k
      simp only [List.zipIdx_cons, List.flatMap_cons]
      refine List.rel_append ?_ (ih (k + 1))
      rw [h.idx]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun c _ => h.node k c))
  exact key _ _ h 0

/-! ## Sides -/

/-- What a text with trees must be. -/
structure OwnT (S : Src) (sc : List Ex) (ec : List (Ex × ℕ)) : Prop where
  once : S.onceb = true
  mixed : S.mixed = false
  typed : S.wires.map (fun w => S.dia.portDim w.1) = S.wires.map fun w => S.dia.portDim w.2
  linked : S.links.map (fun l => S.dia.portDim l.2.1) = S.links.map fun l => S.dia.portDim l.2.2
  fit : (S.outs.all (·.out) && S.ins.all (!·.out) && S.fitT) = true
  scalar : S.scalar = sc
  copies : S.eachC = ec

theorem OwnT.good {S : Src} {sc : List Ex} {ec : List (Ex × ℕ)} (h : OwnT S sc ec) : S.goodT := by
  have h5 := h.fit
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
  exact ⟨fun w hw => congrArg _ (List.map_inj_left.1 h.typed w hw),
    fun l hl => congrArg _ (List.map_inj_left.1 h.linked l hl), h5.1.1, h5.1.2, h5.2⟩

theorem OwnT.tot {S : Src} {sc : List Ex} {ec : List (Ex × ℕ)} (h : OwnT S sc ec) : S.tot = totL sc ec := by
  rw [← h.scalar, ← h.copies]
  simp [Src.tot, totL, Src.eachC, Function.comp_def]

/-- The text `t` is read at `vs` as `D` over `E` with the scalar `s`. -/
def SideT (vs : List (String × ℕ)) (t : String) (E : Env) (s : ℂ) (D : Diagram) : Prop :=
  ∃ S : Src, ReadTree vs t S ∧ S.Once ∧ S.goodT ∧ S.mixed = false ∧ Placed S.byWords ∧ S.tot = s ∧
    S.byWords.outs = D.outs ∧ S.byWords.bdims.map S.env.dimv = D.bdims.map E.dimv ∧
    ∀ σ, S.byWords.eval S.env σ = D.eval E σ

theorem sameTree_of {vs : List (String × ℕ)} {L R : String} {E : Env} {s s' t t' : ℂ} {D D' : Diagram}
    {ns : List String} (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (h : DEqual E s D s' D') (hi : D.ins.length = D'.ins.length) (a : SideT vs L E t D)
    (b : SideT vs R E t' D') (h1 : t = 1 * s) (h2 : t' = 1 * s') : SameTree vs L R := by
  rw [one_mul] at h1 h2
  obtain ⟨S, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨S', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hl := congrArg List.length h.1
  simp only [Diagram.bdims, Diagram.bnd, List.length_map, List.length_append] at hl
  refine ⟨uses_of hn hu, S, S', a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, by rw [a7, b7]; omega,
    by rw [a8, b8, h.1], fun σ hσ => ?_⟩
  rw [a6, b6, h1, h2, a9, b9]
  exact h.2 σ ((inRange_iff a8 σ).1 hσ)

/-- The conditions of `ReadTree` by the characters. -/
theorem readTree_of {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} {t t' : String} {l l' : List Char}
    {S : Src} (hv : codes vs = some cs) (ht : t = String.ofList l) (ht' : t' = String.ofList l')
    (hg : (gaps l 0).isSome = true) (hb : lines (lex l' 0 0 0) = (lines (lex l 0 0 0)).map asLinks)
    (hr : readC cs l' = some S) : ReadTree vs t S := by
  refine ⟨by rw [ht, String.toList_ofList]; exact hg, t', ?_, by rw [ht', readAt_ofList hv]; exact hr⟩
  rw [ht, ht', String.toList_ofList, String.toList_ofList]
  exact hb

theorem map_dims (S : Src) (l : List ℕ) (h : ∀ a ∈ l, 0 < a) : l.map S.env.dimv = l :=
  (List.map_congr_left fun a ha => env_dimv S a (h a ha)).trans (List.map_id _)

/-- Proves the templates of a text's nodes alike to an export's, each dimension a power of a number
`d + 1`, by the reading. -/
macro "alike_by" : tactic => `(tactic| (
  repeat' first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons ⟨rfl, rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ ?_
  all_goals first
    | exact fun _ _ => rfl
    | exact trivial
    | exact env_dimv _ _ (Nat.pow_pos (Nat.succ_pos _))
    | rfl
    | (refine (map_dims _ _ ?_).trans ?_
       · simp [Src.inode]; intros; exact Nat.pow_pos (Nat.succ_pos _)
       · first
         | rfl
         | (refine (List.append_nil _).trans (Eq.symm ?_); exact List.map_replicate))))

/-- A text with trees against `Y.expand n`. -/
theorem sideT_ok {vs : List (String × ℕ)} {t : String} {S : Src} {Y : IDiagram} {n : ℕ} {E : Env}
    {sc : List Ex} {ec : List (Ex × ℕ)} (hS : ReadTree vs t S) (ho : OwnT S sc ec) (hY : Y.Good n)
    (hn : List.Forall₂ (NodeT S.env E n) S.idx.nodes Y.nodes)
    (hw : S.byWords.wires = (Y.expand n).wires) (h1 : S.byWords.outs = (Y.expand n).outs)
    (h2 : S.byWords.ins = (Y.expand n).ins) : SideT vs t E (totL sc ec) (Y.expand n) := by
  have R : Sim S.env E S.byWords (Y.expand n) := ⟨nodes_alike hn, hw, h1, h2⟩
  have hG := good_expand hY
  exact ⟨S, hS, once_ok ho.once, ho.good, ho.mixed, placed_of (R.good hG), ho.tot, h1, R.bdims_good hG,
    fun σ => R.eval_good hG σ⟩

end ArchytasZX.Read
