/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadTree
import ArchytasZX.ReadCopy

/-!
# Texts with pairs, chains and boxes in boxes

A copy is named by an index word: `[j]` in a box, `[i, j]` in a box in a box, `[i, j]` with `i < j` in
`pairs P of B`. The sizes and phases of a copy are those of the text read at its own word (`ReadWords`):
the index of a box as its place, that of a box in a box as the second. `Nested.byWords` is the diagram,
`SameWords` is `SameAt` for such texts, and `sideWords_ok` proves a side of it from an `IDiagram`.
-/

namespace ArchytasZX.Read

open Diagram DBridge

/-! ## Reading -/

/-- The word behind the word `w` in a line, before the colon. -/
def behind (w : List Char) (l : List Tok) : Option ℕ :=
  match (upto l).dropWhile (!isWord? (code w) ·) with
  | _ :: .w c _ _ :: _ => some c
  | _ => none

/-- Whether a line is a statement `w …`. -/
def stmt (w : List Char) : List Tok → Bool
  | .w _ _ _ :: .p 61 :: _ => false
  | .w c _ _ :: _ => Nat.beq c (code w)
  | _ => false

/-- The name of the box that a `repeat` or `pairs` line makes, the name of the box that it is in or
pairs, and whether it is `pairs`. -/
def boxLine (l : List Tok) : Option (Option ℕ × Option ℕ × Bool) :=
  if stmt ['r', 'e', 'p', 'e', 'a', 't'] l then some (behind ['a', 's'] l, behind ['i', 'n'] l, false)
  else if stmt ['p', 'a', 'i', 'r', 's'] l then
    some (behind ['p', 'a', 'i', 'r', 's'] l, behind ['o', 'f'] l, true)
  else none

/-- `g.out0, …` as `g.out0 -> g.out0, …`, for the ports `a` so far. -/
def twice (a : List Tok) : List Tok → List Tok
  | [] => a ++ .p 45 :: .p 62 :: a
  | .p 44 :: l => a ++ .p 45 :: .p 62 :: (a ++ .p 44 :: twice [] l)
  | x :: l => twice (a ++ [x]) l

/-- A line without what `Nested` keeps apart: a box in a box as a box, `pairs P of B: …` as a box, `left
P: p` as the link `p -> p` of `P`, `right P: p` as the link `p -> p` of `B`, no `align` line. -/
def plainLine (ls : List (List Tok)) (l : List Tok) : List Tok :=
  let rest := l.drop (upto l).length
  if stmt ['r', 'e', 'p', 'e', 'a', 't'] l then
    (upto l).takeWhile (fun t =>
      !(isWord? (code ['i', 'n', 'd', 'e', 'x']) t || isWord? (code ['i', 'n']) t)) ++ rest
  else if stmt ['p', 'a', 'i', 'r', 's'] l then
    lex ['r', 'e', 'p', 'e', 'a', 't', ' ', '0', ' ', 'a', 's'] 0 0 0 ++ (l.drop 1).take 1 ++ rest
  else if stmt ['l', 'e', 'f', 't'] l then
    lex ['c', 'h', 'a', 'i', 'n'] 0 0 0 ++ (l.drop 1).take 1 ++ .p 58 :: twice [] (rest.drop 1)
  else if stmt ['r', 'i', 'g', 'h', 't'] l then
    let of := (ls.find? fun m => stmt ['p', 'a', 'i', 'r', 's'] m &&
      decide (behind ['p', 'a', 'i', 'r', 's'] m = behind ['r', 'i', 'g', 'h', 't'] l)).getD []
    lex ['c', 'h', 'a', 'i', 'n'] 0 0 0 ++ (((upto of).dropWhile (!isWord? (code ['o', 'f']) ·)).drop 1).take 1 ++
      .p 58 :: twice [] (rest.drop 1)
  else if stmt ['a', 'l', 'i', 'g', 'n'] l then [] else l

/-- The index that a line names. -/
def indexIn (l : List Tok) : Option ℕ :=
  if (boxLine l).isSome then behind ['i', 'n', 'd', 'e', 'x'] l else none

/-- A text by copies: `src i j` is the text read at the word `[i, j]`; for each box the box that it is
in or pairs, and whether it is `pairs`; the boxes named by `align`. -/
structure Nested where
  src : ℕ → ℕ → Src
  up : List (Option ℕ)
  pair : List Bool
  align : List (ℕ × ℕ)

/-- An index is used only in a node that its box repeats, that of `pairs` in no node, and none in a count
or a scalar. -/
def inBoxes (ls : List (List Tok)) : Bool :=
  let J := ls.filterMap indexIn
  (ls.flatMap reads).all (fun q => q.2.all fun u => !J.any (Nat.beq u.2) ||
    ls.any fun l => !stmt ['p', 'a', 'i', 'r', 's'] l && decide (indexIn l = some u.2) &&
      (reads l).any fun p => Nat.beq p.1 q.1) &&
  ls.all fun l => (names l).all (fun u => !J.any (Nat.beq u.2) || !Nat.beq u.1 3) &&
    (!(stmt ['s', 'c', 'a', 'l', 'a', 'r'] l || stmt ['c', 'o', 'p', 'y'] l) ||
      l.all fun t => !J.any (isWord? · t))

/-- `T` is the text `t`: the lines by `plainLine`, read with the indices of boxes `js` at `i` and those of
boxes in boxes `ks` at `j`. The index of `pairs` is used nowhere. -/
def ReadWords (vs : List (String × ℕ)) (t : String) (T : Nested) : Prop :=
  let ls := lines (lex t.toList 0 0 0)
  let bs := ls.filterMap boxLine
  let at_ (c : Option ℕ) : Option ℕ := c.bind fun c => (bs.map (·.1)).idxOf? (some c)
  let named (p : List Tok → Bool) := ((ls.filter p).filterMap indexIn).dedup
  (gaps t.toList 0).isSome = true ∧ inBoxes ls = true ∧
  T.up = bs.map (at_ ·.2.1) ∧ T.pair = bs.map (·.2.2) ∧
  (bs.all fun b => b.2.1.isNone || (at_ b.2.1).isSome) = true ∧
  (ls.filter (stmt ['a', 'l', 'i', 'g', 'n'])).map (fun l => (at_ (behind ['a', 'l', 'i', 'g', 'n'] l),
    at_ (behind ['w', 'i', 't', 'h'] l))) = T.align.map (fun a => (some a.1, some a.2)) ∧
  ∃ (js ks : List String) (t' : String),
    js.map (fun j => code j.toList) =
      named (fun l => stmt ['r', 'e', 'p', 'e', 'a', 't'] l && (behind ['i', 'n'] l).isNone) ∧
    ks.map (fun j => code j.toList) = named (fun l => (behind ['i', 'n'] l).isSome) ∧
    lines (lex t'.toList 0 0 0) = ls.map (plainLine ls) ∧
    ∀ i j, readAt (vs ++ js.map (·, i) ++ ks.map (·, j)) t' = some (T.src i j)

/-! ## Meaning -/

namespace Nested

variable (T : Nested)

/-- The text; its wires, boxes and links are the same at every copy. -/
def base : Src := T.src 0 0

/-- The text at the copy `c`. -/
def at_ (c : List ℕ) : Src := T.src (c.getD 0 0) (c.getD 1 0)

/-- The box that the box `b` is in or pairs. -/
def outer (b : ℕ) : Option ℕ := (T.up[b]?).join

def isPair (b : ℕ) : Bool := (T.pair[b]?).getD false

/-- How often the box `b` stmt it is repeated. -/
def count (b : ℕ) : ℕ := ((T.base.boxes[b]?).map (·.mult)).getD 0

/-- The innermost box with the node `g`. -/
def home (g : ℕ) : Option ℕ :=
  let bs := (T.base.boxes.filter (·.nodes.contains g)).map (·.id)
  (bs.find? fun b => (T.outer b).isSome) <|> bs.head?

/-- `w` for each copy of the box around `b`, if there is one. -/
def around (b : ℕ) (w : List (List ℕ)) : List (List ℕ) :=
  match T.outer b with
  | none => w
  | some a => IDiagram.over (T.count a) w

/-- The copies of a node in the box `b`, or in none. -/
def words : Option ℕ → List (List ℕ)
  | none => IDiagram.one
  | some b => if T.isPair b then IDiagram.pairsTo (((T.outer b).map T.count).getD 0)
      else T.around b (IDiagram.upto (T.count b))

/-- Whether each copy of `P` meets several of `Q`: `Q` is in `P`, pairs `P`, or is in another box and
aligned with `P`; or `P` is no box. -/
def finer (P : Option ℕ) : Option ℕ → Bool
  | none => false
  | some q => match P with
    | none => (T.outer q).isNone
    | some p => decide (T.outer q = some p) || T.align.any fun a => Nat.beq a.1 q && Nat.beq a.2 p

/-- For copy `c` of `Q`, finer than `P`: the copy of `P` that it meets, and as which of those that meet it;
`left` for a leg of `P` that meets the pairs in which its copy is the first. -/
def meet (P Q : Option ℕ) (left : Bool) (c : List ℕ) : List ℕ × ℕ :=
  let i := c.getD 0 0
  let j := c.getD 1 0
  match P, Q with
  | some p, some q =>
    if T.isPair q then if left then ([i], j - (i + 1)) else ([j], i)
    else if decide (T.outer q = some p) then ([i], j) else ([j], i)
  | _, _ => ([], i)

/-- How many copies of `Q`, finer than `P`, meet the copy `c` of `P`. -/
def many (P Q : Option ℕ) (left : Bool) (c : List ℕ) : ℕ :=
  match P, Q with
  | some p, some q =>
    if T.isPair q then if left then T.count p - (c.getD 0 0 + 1) else c.getD 0 0
    else if decide (T.outer q = some p) then T.count q else ((T.outer q).map T.count).getD 0
  | _, some q => T.count q
  | _, _ => 1

/-- Whether the leg `p` is on a `left` line. -/
def onLeft (p : Port) : Bool := T.base.links.any fun l => T.isPair l.1 && decide (l.2.1 = p)

/-- The links of chains. -/
def chains : List (ℕ × Port × Port) := T.base.links.filter fun l => decide (l.2.1 ≠ l.2.2)

/-- Whether the leg `p` is an end of a chain. -/
def isEnd (p : Port) : Bool := T.chains.any fun l => decide (l.2.1 = p ∨ l.2.2 = p)

/-- How many legs stand for `p` at copy `c` of its node. -/
def fan (p : Port) (c : List ℕ) : ℕ :=
  match T.base.dia.partner p with
  | some q => if !T.isEnd q && T.finer (T.home p.node) (T.home q.node) then
      T.many (T.home p.node) (T.home q.node) (T.onLeft p) c else 1
  | none => 1

/-- Leg `j` of those that stand for `p` at copy `c`. -/
def leg (p : Port) (c : List ℕ) (j : ℕ) : IEnd :=
  ⟨p.node, c, p.out, j + ((List.range p.pos).map fun i => T.fan { p with pos := i } c).sum⟩

/-- Copy `i` in the box `b` of the word `c`. -/
def nth (b : ℕ) (c : List ℕ) (i : ℕ) : List ℕ := if (T.outer b).isNone then [i] else [c.getD 0 0, i]

/-- Wires alike: their words, and for each the copy and the leg at both ends. -/
structure Join where
  a : Port
  b : Port
  idx : List (List ℕ)
  ca : List ℕ → List ℕ × ℕ
  cb : List ℕ → List ℕ × ℕ

/-- The end `p` of the wire to `q` for the word `c`. -/
def meets (p q : Port) (c : List ℕ) : List ℕ × ℕ :=
  let P := T.home p.node
  let Q := T.home q.node
  match T.chains.find? fun l => decide (l.2.1 = p ∨ l.2.2 = p) with
  | some l => (T.nth l.1 c (if l.2.1 = p then T.count l.1 - 1 else 0), 0)
  | none => if !T.isEnd q && T.finer P Q then T.meet P Q (T.onLeft p) c else (c, 0)

/-- The copies of a wire: one at the end of a chain, which is there if the chain has a copy, else those
of the finer end. -/
def join (w : Port × Port) : Join :=
  let P := T.home w.1.node
  let Q := T.home w.2.node
  ⟨w.1, w.2, match T.chains.find? fun l => decide (l.2.1 = w.1 ∨ l.2.2 = w.1 ∨ l.2.1 = w.2 ∨ l.2.2 = w.2) with
    | some l => T.around l.1 (IDiagram.ifSome (T.count l.1))
    | none => T.words (if T.finer P Q then Q else P), T.meets w.1 w.2, T.meets w.2 w.1⟩

/-- The wires of a chain from each copy to the next, and, for a chain without copies, the one from
what it starts at to what it ends at. -/
def link (l : ℕ × Port × Port) : List Join :=
  ⟨l.2.1, l.2.2, T.around l.1 (IDiagram.upto (T.count l.1 - 1)), fun c => (c, 0),
    fun c => (T.nth l.1 c ((c.getD (if (T.outer l.1).isNone then 0 else 1) 0) + 1), 0)⟩ ::
  match T.base.dia.partner l.2.2, T.base.dia.partner l.2.1 with
  | some p, some q => [⟨p, q, T.around l.1 (IDiagram.ifNone (T.count l.1)), fun c => (c, 0), fun c => (c, 0)⟩]
  | _, _ => []

def joins : List Join := T.base.srt.wires.map T.join ++ T.chains.flatMap T.link

/-- The copies of the node in place `g`; the phase index is the node with its copy. -/
def inode (g : ℕ) (n : DNode) : INode :=
  let m (c : List ℕ) : DNode := ((T.at_ c).nodes[g]?).getD n
  let legs (c : List ℕ) (o : Bool) := (if o then (m c).outs else (m c).ins).zipIdx.flatMap fun q =>
    List.replicate (T.fan ⟨g, o, q.2⟩ c) q.1
  ⟨"", fun _ => T.words (T.home g), n.kind, fun _ c => (m c).dim,
    fun _ c => if n.kind = .B ∨ n.kind = .S then (m c).ph
      else Nat.pair (m c).ph (Nat.pair (c.getD 0 0) (c.getD 1 0)),
    fun _ c => legs c true, fun _ c => legs c false⟩

/-- The text by index words. -/
def idx : IDiagram where
  nodes := T.base.nodes.zipIdx.map fun q => T.inode q.2 q.1
  wires := T.joins.map fun j => ⟨"", fun _ => j.idx, fun _ c => T.leg j.a (j.ca c).1 (j.ca c).2,
    fun _ c => T.leg j.b (j.cb c).1 (j.cb c).2⟩
  outs := T.base.outs.map fun p => ⟨"", fun _ => T.words (T.home p.node), fun _ c => T.leg p c 0⟩
  ins := T.base.ins.map fun p => ⟨"", fun _ => T.words (T.home p.node), fun _ c => T.leg p c 0⟩

/-- The diagram without boxes. The counts are in the text, so the count of `expand` is not read. -/
def byWords : Diagram := T.idx.expand 0

/-- Dimension indices are dimensions; phase `pair g (pair i j)` is phase `g` of the text at the copy
`[i, j]`. -/
noncomputable def env : Env :=
  { dimv := fun i => i, labs := [],
    phase := fun i => (T.src i.unpair.2.unpair.1 i.unpair.2.unpair.2).env.phase i.unpair.1 }

/-- What the boxes may be. A box in another one or of pairs belongs to a plain box, a node to one box
and the box around it. `align` names a box in a box and another plain box. A wire joins nodes of one box, or
a leg of a spider to a finer box; at pairs that leg is on `left` or `right`, not both. A box has at
most one link; it joins legs of the two sides, of the box itself, each wired to the box around it. An open
leg is on a node outside or in a plain box, one a side for each box. No legs are repeated, no copy scalars, no
weights. -/
def fit : Bool :=
  let s := T.base
  let ids := s.boxes.map (·.id)
  let plain (b : ℕ) : Bool := (T.outer b).isNone && !T.isPair b
  let spider (p : Port) : Bool := s.nodes.any fun n => Nat.beq n.id p.node && decide (n.kind = .Z ∨ n.kind = .X)
  let sides (p : Port) : List ℕ := (s.links.filter fun l => decide (l.2.1 = p ∧ l.2.2 = p)).map (·.1)
  let ok (p q : Port) : Bool := T.finer (T.home p.node) (T.home q.node) && spider p && !T.isEnd p && !T.isEnd q &&
    match T.home p.node, T.home q.node with
    | some a, some b => if T.isPair b then decide (sides p = [a] ∨ sides p = [b]) else true
    | _, _ => true
  let far (b : ℕ) (p : Port) : Bool := match s.dia.partner p with
    | some q => decide (T.home q.node = T.outer b) && !T.isEnd q
    | none => false
  s.loops.isEmpty && s.each.isEmpty && s.boxes.all (·.ports.isEmpty) &&
  s.nodes.all (fun n => decide (n.kind ≠ .ZW ∧ n.kind ≠ .G)) &&
  s.boxes.all (fun b => match T.outer b.id with
    | none => !T.isPair b.id
    | some a => plain a && ids.any (Nat.beq a) && (T.isPair b.id || b.nodes.all fun g => s.boxes.any fun c =>
        Nat.beq c.id a && c.nodes.contains g)) &&
  s.boxes.all (fun b => decide b.nodes.Nodup && s.boxes.all fun c => Nat.beq b.id c.id ||
    decide ((T.outer b.id = some c.id ∧ T.isPair b.id = false) ∨
      (T.outer c.id = some b.id ∧ T.isPair c.id = false)) ||
    b.nodes.all fun g => !c.nodes.contains g) &&
  T.align.all (fun a => (T.outer a.1).isSome && !T.isPair a.1 && plain a.2 && decide (T.outer a.1 ≠ some a.2)) &&
  s.wires.all (fun w => decide (T.home w.1.node = T.home w.2.node) || ok w.1 w.2 || ok w.2 w.1 ||
    T.isEnd w.1 != T.isEnd w.2) &&
  decide (T.chains.map (·.1)).Nodup &&
  T.chains.all (fun l => !T.isPair l.1 && l.2.1.out != l.2.2.out && decide (T.home l.2.1.node = some l.1) &&
    decide (T.home l.2.2.node = some l.1) && far l.1 l.2.1 && far l.1 l.2.2) &&
  s.links.all (fun l => decide (l.2.1 ≠ l.2.2) || match s.dia.partner l.2.1 with
    | some q => (T.home q.node).any T.isPair && decide (T.home l.2.1.node = (T.home q.node).bind T.outer)
    | none => false) &&
  [s.outs, s.ins].all fun ps => decide (ps.filterMap fun p => T.home p.node).Nodup &&
    ps.all fun p => (T.home p.node).all plain

/-- The boxes are as they may be, aligned boxes have one count, each wire joins one dimension at the
copies of its ends, outputs are outputs and inputs inputs. -/
def good : Prop :=
  T.fit = true ∧ (∀ a ∈ T.align, T.count a.1 = T.count a.2) ∧
  (∀ j ∈ T.joins, ∀ c ∈ j.idx, (T.at_ (j.ca c).1).dia.portDim j.a = (T.at_ (j.cb c).1).dia.portDim j.b) ∧
  (∀ p ∈ T.base.outs, p.out = true) ∧ ∀ p ∈ T.base.ins, p.out = false

end Nested

/-- `SameAt` for texts without discards that may have pairs, chains and boxes in boxes. -/
def SameWords (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧ ∃ a b : Nested, ReadWords vs L a ∧ ReadWords vs R b ∧
    a.base.Once ∧ b.base.Once ∧ a.good ∧ b.good ∧ Placed a.byWords ∧ Placed b.byWords ∧
    a.byWords.outs.length = b.byWords.outs.length ∧
    a.byWords.bdims.map a.env.dimv = b.byWords.bdims.map b.env.dimv ∧
    ∀ σ, a.byWords.InRange a.env σ → a.base.tot * a.byWords.eval a.env σ = b.base.tot * b.byWords.eval b.env σ

/-! ## Templates alike -/

/-- The copies of `x` over `E'` are those of `y` at the count `n` over `E`. -/
structure NodeW (E' E : Env) (n : ℕ) (x y : INode) : Prop where
  idx : x.idx 0 = y.idx n
  node : ∀ c ∈ y.idx n, NodeR id E' E (x.node 0 0 c) (y.node n 0 c)

theorem nodeR_moved {E' E : Env} {x y : INode} {n t : ℕ} {c : List ℕ}
    (h : NodeR id E' E (x.node 0 0 c) (y.node n 0 c)) : NodeR id E' E (x.node 0 t c) (y.node n t c) :=
  ⟨rfl, h.kind, h.dim, h.outs, h.ins, h.ph⟩

theorem nodes_words {E' E : Env} {X Y : IDiagram} {n : ℕ} (h : List.Forall₂ (NodeW E' E n) X.nodes Y.nodes) :
    List.Forall₂ (NodeR id E' E) (X.expand 0).nodes (Y.expand n).nodes := by
  unfold IDiagram.expand
  have key : ∀ (a b : List INode), List.Forall₂ (NodeW E' E n) a b → ∀ k, List.Forall₂ (NodeR id E' E)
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
        (List.forall₂_same.2 fun c hc => nodeR_moved (h.node c hc)))
  exact key _ _ h 0

/-- The wires of the templates `a` are those of `b` at the count `n`, templates without copies left out. -/
inductive WiresW (n : ℕ) : List IWire → List IWire → Prop
  | nil : WiresW n [] []
  | skip {x a b} : x.idx 0 = [] → WiresW n a b → WiresW n (x :: a) b
  | cons {x y a b} : x.idx 0 = y.idx n → (∀ c ∈ y.idx n, x.a 0 c = y.a n c ∧ x.b 0 c = y.b n c) →
      WiresW n a b → WiresW n (x :: a) (y :: b)

theorem WiresW.eq {n : ℕ} {a b : List IWire} (h : WiresW n a b) :
    (a.flatMap fun w => (w.idx 0).map fun s => ((w.a 0 s).port, (w.b 0 s).port)) =
      b.flatMap fun w => (w.idx n).map fun s => ((w.a n s).port, (w.b n s).port) := by
  induction h with
  | nil => rfl
  | skip h _ ih => rw [List.flatMap_cons, h, ih]; rfl
  | cons h h' _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih, h]
    congr 1
    exact List.map_congr_left fun c hc => by rw [(h' c hc).1, (h' c hc).2]

/-! ## Sides -/

/-- The text `t` is read at `vs` as `D` over `E` with the scalar `s`. -/
def SideWords (vs : List (String × ℕ)) (t : String) (E : Env) (s : ℂ) (D : Diagram) : Prop :=
  ∃ T : Nested, ReadWords vs t T ∧ T.base.Once ∧ T.good ∧ Placed T.byWords ∧ T.base.tot = s ∧
    T.byWords.outs = D.outs ∧ T.byWords.bdims.map T.env.dimv = D.bdims.map E.dimv ∧
    ∀ σ, T.byWords.eval T.env σ = D.eval E σ

theorem sameWords_of {vs : List (String × ℕ)} {L R : String} {E : Env} {s s' t t' : ℂ} {D D' : Diagram}
    {ns : List String} (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (h : DEqual E s D s' D') (hi : D.ins.length = D'.ins.length) (a : SideWords vs L E t D)
    (b : SideWords vs R E t' D') (h1 : t = 1 * s) (h2 : t' = 1 * s') : SameWords vs L R := by
  rw [one_mul] at h1 h2
  obtain ⟨S, a1, a2, a3, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨S', b1, b2, b3, b5, b6, b7, b8, b9⟩ := b
  have hl := congrArg List.length h.1
  simp only [Diagram.bdims, Diagram.bnd, List.length_map, List.length_append] at hl
  refine ⟨uses_of hn hu, S, S', a1, b1, a2, b2, a3, b3, a5, b5, by rw [a7, b7]; omega,
    by rw [a8, b8, h.1], fun σ hσ => ?_⟩
  rw [a6, b6, h1, h2, a9, b9]
  exact h.2 σ ((inRange_iff a8 σ).1 hσ)

/-- What `ReadWords` asks of the characters `l` of the text and `l'` of its plain lines. -/
structure WordsOf (l l' : List Char) (js ks : List String) (up : List (Option ℕ)) (pair : List Bool)
    (align : List (ℕ × ℕ)) (ls : List (List Tok)) (bs : List (Option ℕ × Option ℕ × Bool)) : Prop where
  lines : lines (lex l 0 0 0) = ls
  boxes : ls.filterMap boxLine = bs
  gaps : (gaps l 0).isSome = true
  scope : inBoxes ls = true
  up : up = bs.map (fun b => b.2.1.bind fun c => (bs.map (·.1)).idxOf? (some c))
  pair : pair = bs.map (·.2.2)
  known : (bs.all fun b => b.2.1.isNone || (b.2.1.bind fun c => (bs.map (·.1)).idxOf? (some c)).isSome) = true
  align : (ls.filter (stmt ['a', 'l', 'i', 'g', 'n'])).map (fun l =>
      ((behind ['a', 'l', 'i', 'g', 'n'] l).bind fun c => (bs.map (·.1)).idxOf? (some c),
        (behind ['w', 'i', 't', 'h'] l).bind fun c => (bs.map (·.1)).idxOf? (some c))) =
    align.map (fun a => (some a.1, some a.2))
  js : js.map (fun j => code j.toList) = ((ls.filter fun l => stmt ['r', 'e', 'p', 'e', 'a', 't'] l &&
    (behind ['i', 'n'] l).isNone).filterMap indexIn).dedup
  ks : ks.map (fun j => code j.toList) = ((ls.filter fun l => (behind ['i', 'n'] l).isSome).filterMap indexIn).dedup
  plain : Read.lines (lex l' 0 0 0) = ls.map (plainLine ls)

theorem readWords_of {vs : List (String × ℕ)} {js ks : List String} {cs : ℕ → ℕ → List (ℕ × ℕ)}
    {t t' : String} {l l' : List Char} {T : Nested} {ls : List (List Tok)}
    {bs : List (Option ℕ × Option ℕ × Bool)} (ht : t = String.ofList l) (ht' : t' = String.ofList l')
    (h : WordsOf l l' js ks T.up T.pair T.align ls bs)
    (hv : ∀ i j, codes (vs ++ js.map (·, i) ++ ks.map (·, j)) = some (cs i j))
    (hr : ∀ i j, readC (cs i j) l' = some (T.src i j)) : ReadWords vs t T := by
  have e : t.toList = l := by rw [ht, String.toList_ofList]
  have e' : t'.toList = l' := by rw [ht', String.toList_ofList]
  unfold ReadWords
  rw [e]
  simp only [h.lines, h.boxes]
  exact ⟨h.gaps, h.scope, h.up, h.pair, h.known, h.align, js, ks, t', h.js, h.ks, by rw [e']; exact h.plain,
    fun i j => by rw [ht', readAt_ofList (hv i j)]; exact hr i j⟩

/-- A text with pairs, chains or boxes in boxes against `Y.expand n`. -/
theorem sideWords_ok {vs : List (String × ℕ)} {t : String} {T : Nested} {Y : IDiagram} {n : ℕ} {E : Env}
    {sc : List Ex} (hT : ReadWords vs t T) (ho : T.base.onceb = true) (hg : T.good) (hY : Y.Good n)
    (hn : List.Forall₂ (NodeW T.env E n) T.idx.nodes Y.nodes) (hw : WiresW n T.idx.wires Y.wires)
    (h1 : T.byWords.outs = (Y.expand n).outs) (h2 : T.byWords.ins = (Y.expand n).ins)
    (hs : T.base.scalar = sc) (he : T.base.each = []) : SideWords vs t E (totL sc []) (Y.expand n) := by
  have R : Sim T.env E T.byWords (Y.expand n) := ⟨nodes_words hn, by
    simpa [Nested.byWords, IDiagram.expand, IDiagram.links, List.map_flatMap, Function.comp_def] using hw.eq, h1, h2⟩
  have hG := good_expand hY
  refine ⟨T, hT, once_ok ho, hg, placed_of (R.good hG), ?_, h1, R.bdims_good hG, fun σ => R.eval_good hG σ⟩
  simp [Src.tot, totL, hs, he]

/-! ## Forms that the tactics close -/

theorem dims_front {f g : ℕ → ℕ} {m a b a' b' : ℕ} (h : f a = g a') (h' : f b = g b') :
    (a :: (List.replicate m b ++ [])).map f = ([a'] ++ List.replicate m b').map g := by
  simp [h, h']

theorem dims_back {f g : ℕ → ℕ} {m a b a' b' : ℕ} (h : f a = g a') (h' : f b = g b') :
    (List.replicate m a ++ [b]).map f = (List.replicate m a' ++ [b']).map g := by
  simp [h, h']

theorem phR_words {T : Nested} {E : Env} {m n : DNode} {g i j : ℕ} (hm : m.ph = Nat.pair g (Nat.pair i j))
    (hk : n.kind = .Z ∨ n.kind = .X)
    (h : ∀ k < E.dimv n.dim, ex ((T.src i j).env.phase g k) = ex (E.phase n.ph k)) : PhR T.env E m n := by
  unfold PhR
  rcases hk with hk | hk <;> rw [hk] <;> simpa [Nested.env, hm] using h

theorem phR_zero {T : Nested} {E : Env} {m n : DNode} {i j : ℕ} (hm : m.ph = Nat.pair 0 (Nat.pair i j))
    (hk : n.kind = .Z ∨ n.kind = .X) (hs : (T.src i j).phases.lookup 0 = none)
    (h : ∀ k, E.phase n.ph k = 0) : PhR T.env E m n :=
  phR_words hm hk fun k _ => by simp [Src.env, hs, h, phaseAt, at_]

theorem end_first {g p : ℕ} {c : List ℕ} {o : Bool} : (⟨g, c, o, 0 + p⟩ : IEnd) = ⟨g, c, o, p⟩ := by
  rw [Nat.zero_add]

theorem end_pair {g n : ℕ} {c d : List ℕ} {o : Bool} (h : c ∈ IDiagram.pairsTo n) :
    (⟨g, d, o, c.getD 1 0 - (c.getD 0 0 + 1) + 1⟩ : IEnd) = ⟨g, d, o, c.getD 1 0 - c.getD 0 0⟩ := by
  have : c.getD 0 0 < c.getD 1 0 := by
    obtain ⟨i, j, hi, _, rfl⟩ := IDiagram.mem_pairsTo.1 h
    exact hi
  congr 1; omega

/-- Closes the counts of aligned boxes of `Nested.good`. -/
macro "aligned_alike" : tactic => `(tactic| (
  repeat' first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
  all_goals rfl))

theorem dims_twice {f g : ℕ → ℕ} {m : ℕ} (h : f (2 * 2 ^ m) = 2 * 2 ^ m) (h' : g (m + 1) = 2 ^ (m + 1)) :
    [2 * 2 ^ m].map f = [m + 1].map g := by
  simp [h, h', pow_succ']

theorem two_twice {m : ℕ} : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm

theorem of_one {α : Type} {f g : List ℕ → α} {c : List ℕ} (h : c ∈ [([] : List ℕ)]) (e : f [] = g []) :
    f c = g c := by
  rw [List.mem_singleton.1 h]; exact e

theorem of_over {α : Type} {f g : List ℕ → α} {c : List ℕ} {n : ℕ} (h : c ∈ IDiagram.over n [([] : List ℕ)])
    (e : ∀ i, f [i] = g [i]) : f c = g c := by
  obtain ⟨i, _, s, hs, rfl⟩ := IDiagram.mem_over.1 h
  rw [List.mem_singleton.1 hs]; exact e i

theorem not_over {c : List ℕ} {n : ℕ} : ¬ c ∈ IDiagram.over n [] := by simp [IDiagram.over]

/-- Closes one join of `Nested.good`. -/
macro "join_alike" : tactic => `(tactic| first
  | exact fun _ _ => rfl
  | exact fun _ h => absurd h List.not_mem_nil
  | exact fun _ h => absurd h not_over
  | exact fun _ _ => two_twice
  | exact fun _ _ => two_twice.symm)

/-- Closes the joins of `Nested.good`. -/
macro "joins_alike" : tactic => `(tactic|
  repeat' first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨by join_alike, ?_⟩)

/-- The phase of a node is the table in place `r`, `es`. -/
theorem phR_table {T : Nested} {E : Env} {m n : DNode} {g i j k : ℕ} {es : List (Tok × Ex)} (r : ℕ)
    (hk : n.kind = .Z ∨ n.kind = .X) (hr : (T.src i j).phases[r]? = some (k, es))
    (hs : (T.src i j).phases.lookup k = some es) (hm : m.ph = Nat.pair g (Nat.pair i j)) (hg : g = 4 * k)
    (h : ∀ x, phaseAt es x = E.phase n.ph x) : PhR T.env E m n :=
  phR_words hm hk fun x _ => by simp [Src.env, hs, hg, h]

theorem entry {c s m x : ℕ} {e : Ex} {r : ℝ} (hs : s ≠ 0)
    (h : e.val (fun y => if y = c then (x : ℂ) else 0) = (r : ℂ)) : phaseAt [(.w c s m, e)] x = r := by
  simp [phaseAt, at_, isAt, hs, h]

/-- The phases `k / 2 ^ n`, `v k / 2 ^ n` and `-v k / 2 ^ n`. -/
theorem frac {c s m n x : ℕ} (hs : s ≠ 0) (h : c ≠ 28777) (h' : c ≠ 73) :
    phaseAt [(.w c s m, .div (.var c) (.pow (.num 2) (.num n)))] x = (x : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
  entry hs (by simp [Ex.val_div, Ex.val_pow, Ex.val_num, Ex.val, code, h, h'])

theorem frac_mul {c s m n v x : ℕ} (hs : s ≠ 0) (h : c ≠ 28777) (h' : c ≠ 73) :
    phaseAt [(.w c s m, .div (.mul (.num v) (.var c)) (.pow (.num 2) (.num n)))] x =
      (v : ℝ) * x / ((2 ^ n : ℕ) : ℝ) :=
  entry hs (by simp [Ex.val_div, Ex.val_mul, Ex.val_pow, Ex.val_num, Ex.val, code, h, h'])

theorem frac_neg {c s m n v x : ℕ} (hs : s ≠ 0) (h : c ≠ 28777) (h' : c ≠ 73) :
    phaseAt [(.w c s m, .div (.mul (.neg (.num v)) (.var c)) (.pow (.num 2) (.num n)))] x =
      -((v : ℝ) * x / ((2 ^ n : ℕ) : ℝ)) :=
  entry hs (by simp [Ex.val_div, Ex.val_mul, Ex.val_neg, Ex.val_pow, Ex.val_num, Ex.val, code, h, h', neg_div])

theorem neg_frac {c s m n v x : ℕ} (hs : s ≠ 0) (h : c ≠ 28777) (h' : c ≠ 73) :
    phaseAt [(.w c s m, .neg (.div (.mul (.num v) (.var c)) (.pow (.num 2) (.num n))))] x =
      -((v : ℝ) * x / ((2 ^ n : ℕ) : ℝ)) :=
  entry hs (by simp [Ex.val_div, Ex.val_mul, Ex.val_neg, Ex.val_pow, Ex.val_num, Ex.val, code, h, h'])

theorem frac_neg' {c s m n v x : ℕ} (hs : s ≠ 0) (h : c ≠ 28777) (h' : c ≠ 73) :
    phaseAt [(.w c s m, .div (.neg (.mul (.num v) (.var c))) (.pow (.num 2) (.num n)))] x =
      -((v : ℝ) * x / ((2 ^ n : ℕ) : ℝ)) :=
  entry hs (by simp [Ex.val_div, Ex.val_mul, Ex.val_neg, Ex.val_pow, Ex.val_num, Ex.val, code, h, h', neg_div])

/-- Half a turn at the level `m`. -/
theorem half_at {c m x : ℕ} :
    phaseAt [(.w c 0 m, .div (.num 1) (.num 2))] x = if x = m then 1 / 2 else 0 := by
  by_cases h : x = m
  · subst h; simp [phaseAt, at_, isAt, Ex.val_div, Ex.val_num]
  · simp [phaseAt, at_, isAt, h, Ne.symm h]

/-- A power of a power whose exponent is a power, as a power of `√2`. -/
theorem tower {a b : ℂ} {n : ℕ} (h : a + (2 : ℂ) ^ (n : ℂ) * b = (2 : ℂ) ^ (n : ℂ) * (1 / 2)) :
    (2 : ℂ) ^ a * ((2 : ℂ) ^ b) ^ ((2 : ℂ) ^ (n : ℂ)) = rt 2 ^ 2 ^ n := by
  have e : (2 : ℂ) ^ (n : ℂ) = ((2 ^ n : ℕ) : ℂ) := by rw [Complex.cpow_natCast]; push_cast; rfl
  have r : (2 : ℂ) ^ (1 / 2 : ℂ) = rt 2 := by rw [← half_one]; norm_num
  rw [e] at h ⊢
  rw [Complex.cpow_natCast, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ two_ne_zero, h,
    Complex.cpow_nat_mul, r]

/-- Closes the reading of a scalar by `tower`. -/
macro "scal_tower" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_neg, Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map,
    List.prod_cons, List.prod_nil, mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat]
  exact tower (by ring)))

/-- Proves the nodes alike; `ls` unfolds the text and the phases. -/
macro "words_nodes " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons ⟨rfl, fun _ _ => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩ ?_
  all_goals first
    | exact trivial
    | exact dims_front rfl rfl
    | exact dims_back rfl rfl
    | exact phR_zero rfl (.inl rfl) rfl fun _ => rfl
    | exact phR_zero rfl (.inr rfl) rfl fun _ => rfl
    | rfl
    | exact dims_twice rfl rfl
    | (first
        | refine phR_table 0 (.inl rfl) rfl rfl rfl rfl fun x => ?_
        | refine phR_table 1 (.inl rfl) rfl rfl rfl rfl fun x => ?_
        | refine phR_table 2 (.inl rfl) rfl rfl rfl rfl fun x => ?_
        | refine phR_table 0 (.inr rfl) rfl rfl rfl rfl fun x => ?_
        | refine phR_table 1 (.inr rfl) rfl rfl rfl rfl fun x => ?_
        | refine phR_table 2 (.inr rfl) rfl rfl rfl rfl fun x => ?_
       first
         | exact (frac (by decide) (by decide) (by decide)).trans rfl
         | exact half_at.trans rfl
         | (first
             | refine half_at.trans ?_
             | refine (frac_mul (by decide) (by decide) (by decide)).trans ?_
             | refine (frac_neg (by decide) (by decide) (by decide)).trans ?_
             | refine (neg_frac (by decide) (by decide) (by decide)).trans ?_
             | refine (frac_neg' (by decide) (by decide) (by decide)).trans ?_
            simp [$ls,*, powE, INode.node]; done))))

/-- Proves the wires alike. -/
macro "words_wires" : tactic => `(tactic| (
  repeat' first
    | exact WiresW.nil
    | refine WiresW.cons rfl (fun _ h => absurd h List.not_mem_nil) ?_
    | refine WiresW.cons rfl (fun _ h => absurd h not_over) ?_
    | refine WiresW.cons rfl (fun _ h => ⟨?_, ?_⟩) ?_
    | refine WiresW.skip rfl ?_
  all_goals first
    | rfl
    | exact end_first
    | exact end_pair (by assumption)
    | exact of_one (by assumption) rfl
    | exact of_over (by assumption) fun _ => rfl))

end ArchytasZX.Read
